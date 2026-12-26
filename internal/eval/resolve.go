package eval

import (
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"math/big"
	"slices"

	"github.com/ymmt2005/goint/internal/ir"
	"github.com/ymmt2005/goint/internal/syntax"
	"github.com/ymmt2005/goint/internal/value"
)

type kind int

const (
	kLit   kind = iota
	kSlot       // a parameter, or a value that nondet chose
	kLocal      // a definition inside an expression
	kVar        // a state variable
	kDef        // a definition of the module
	kLambda
	kLet
	kNondet
	kInline // the body of a definition, in place of its call
	kCall   // calls a definition, a local one, or a parameter
	kOp     // calls a built-in operator
)

// node is an expression whose names are resolved. An expression keeps the values of
// its names in the slots of a frame, and a definition of the module has one frame for
// each call. The lambdas and lets inside it use slots of the same frame.
type node struct {
	kind kind
	lit  value.Value
	// pos is the place in the source, and name what a call calls or a nondet chooses. names
	// are those of args in a call. Only the explaining mode needs them.
	pos   syntax.Pos
	name  string
	names []string
	// slot is the number of a slot, or of a state variable.
	slot  int
	def   *def
	local *local
	fn    *lambda
	op    string
	args  []*node
	// params are the slots for args in an inline.
	params []int
	// body is the body of a let, a nondet or an inline, and what a call calls.
	body *node
	// again says that the body of an inline also stands in other places.
	again bool

	// action says that the expression can assign to a variable or choose a value. It is
	// also true if that depends on an operator that is only known later. acts is false then.
	action, acts bool
	// reads are the state variables that the value or the action depends on. An
	// assignment x' = x does not count. It is in copies.
	reads, copies bits
	// partial says that the evaluation can fail, such as a read of a missing key.
	partial bool
	// weight estimates how much work the evaluation is.
	weight int
	// free are the slots that the expression reads and does not set itself.
	free bits

	expr expr
	act  action
}

// lambda is an operator without a name, or the body of a definition.
type lambda struct {
	source source
	params []int
	body   *node
}

// local is a definition inside an expression. Without parameters, its slot keeps the
// value once something needed it.
type local struct {
	*lambda
	slot int
	// name is empty for a lambda that a parameter stands for.
	name string
}

// def is a definition of the module.
type def struct {
	*lambda
	name      string
	slots     int
	index     int
	resolving bool
	cell      cell
}

// binding is what a name stands for: a slot, or one of the others.
type binding struct {
	slot  int
	local *local
	def   *def
	node  *node
}

type resolver struct {
	vars  map[string]int
	defs  map[string]*def
	raw   map[string]*ir.Def
	order []*def

	// These belong to the definition that is resolved now.
	scope map[string]binding
	next  int
	// inlined counts the calls that inline expanded, and depth those around this one.
	inlined, depth int
	// targets has the results of assigned.
	targets map[*ir.Expr][]bool
}

// def returns a definition, and resolves it on its first use.
func (r *resolver) def(name string) (*def, error) {
	if d, ok := r.defs[name]; ok {
		if d.resolving {
			return nil, fmt.Errorf("%s calls itself, which Quint does not allow", ir.Bare(name))
		}
		return d, nil
	}
	raw := r.raw[name]
	d := &def{name: name, resolving: true}
	r.defs[name] = d
	scope, next := r.scope, r.next
	r.scope, r.next = map[string]binding{}, 0
	var err error
	d.lambda, err = r.lambda(raw.Expr)
	if err != nil {
		return nil, inside(name, err)
	}
	d.slots = r.next
	r.scope, r.next = scope, next
	d.resolving = false
	d.index = len(r.order)
	r.order = append(r.order, d)
	return d, nil
}

// defError says where in a spec an error is. Its fields are empty as long as nothing has noted them.
type defError struct {
	// name is the innermost definition, and pos the innermost place.
	name string
	pos  syntax.Pos
	err  error
}

func (e *defError) Error() string {
	s := e.err.Error()
	if e.name != "" {
		s = ir.Bare(e.name) + ": " + s
	}
	if e.pos.File != nil {
		s = fmt.Sprintf("%v: %s", e.pos, s)
	}
	return s
}
func (e *defError) Unwrap() error { return e.err }

// asDefError returns the defError in an error, or one around it.
func asDefError(err error) *defError {
	if d := (*defError)(nil); errors.As(err, &d) {
		return d
	}
	return &defError{err: err}
}

// at notes the innermost place of an error.
func at(pos syntax.Pos, err error) error {
	d := asDefError(err)
	if d.pos.File == nil {
		d.pos = pos
	}
	return d
}

// inside notes the innermost definition of an error.
func inside(name string, err error) error {
	d := asDefError(err)
	if d.name == "" {
		d.name = name
	}
	return d
}

func (r *resolver) slot() int {
	r.next++
	return r.next - 1
}

// bind gives a name a meaning, and returns a function that takes it back.
func (r *resolver) bind(name string, b binding) func() {
	old, had := r.scope[name]
	r.scope[name] = b
	return func() {
		if had {
			r.scope[name] = old
		} else {
			delete(r.scope, name)
		}
	}
}

// lambda resolves an operator. An expression that is no lambda gives one without
// parameters.
func (r *resolver) lambda(e *ir.Expr) (*lambda, error) {
	l := &lambda{}
	body := e
	if e.Kind == "lambda" {
		l.source = source{expr: e, scope: maps.Clone(r.scope)}
		body = e.Expr
		for _, p := range e.Params {
			s := r.slot()
			l.params = append(l.params, s)
			defer r.bind(p.Name, binding{slot: s})()
		}
	}
	var err error
	l.body, err = r.expr(body)
	return l, err
}

func (r *resolver) exprs(es []*ir.Expr) ([]*node, error) {
	ns := make([]*node, len(es))
	for i, e := range es {
		var err error
		if ns[i], err = r.expr(e); err != nil {
			return nil, err
		}
	}
	return ns, nil
}

func (r *resolver) expr(e *ir.Expr) (*node, error) {
	n, err := r.resolve(e)
	if err != nil {
		return nil, err
	}
	n.analyze()
	return n, nil
}

func (r *resolver) resolve(e *ir.Expr) (*node, error) {
	n, err := r.node(e)
	if err != nil {
		return nil, at(e.Pos, err)
	}
	if n.pos.File == nil {
		n.pos = e.Pos
		if n.name == "" {
			n.name = ir.Bare(e.Name + e.Opcode)
		}
	}
	return n, nil
}

func (r *resolver) node(e *ir.Expr) (*node, error) {
	switch e.Kind {
	case "bool", "int", "str":
		v, err := literal(e)
		return &node{kind: kLit, lit: v}, err
	case "name":
		return r.name(e.Name)
	case "lambda":
		l, err := r.lambda(e)
		return &node{kind: kLambda, fn: l}, err
	case "let":
		return r.let(e)
	case "app":
		args, err := r.exprs(e.Args)
		if err != nil {
			return nil, err
		}
		_, bound := r.scope[e.Opcode]
		if !bound && r.raw[e.Opcode] == nil {
			if err := checkOperator(e.Opcode, args); err != nil {
				return nil, err
			}
			return &node{kind: kOp, op: e.Opcode, args: args}, nil
		}
		called := r.called(e.Opcode)
		if n, err := r.inline(e.Opcode, args); n != nil || err != nil {
			if n != nil {
				n.name = called
			}
			return n, err
		}
		callee, err := r.name(e.Opcode)
		if err != nil {
			return nil, err
		}
		callee.analyze()
		n := &node{kind: kCall, body: callee, args: args, name: called}
		if src := r.source(e.Opcode); src.expr != nil {
			for _, p := range src.expr.Params {
				n.names = append(n.names, ir.Bare(p.Name))
			}
		}
		var params []int
		switch callee.kind {
		case kDef:
			params = callee.def.params
		case kLocal:
			params = callee.local.params
		}
		if len(params) > 0 && len(params) != len(args) {
			return nil, fmt.Errorf("%s has %d parameters, and gets %d", ir.Bare(e.Opcode), len(params), len(args))
		}
		return n, nil
	}
	return nil, fmt.Errorf("unknown expression %q", e.Kind)
}

// maxInlined limits how many bodies are put in place of their calls just because it is
// faster. Only tests change it.
var maxInlined = 1 << 12

// maxExpanded limits it for all calls, so that a spec cannot use up the memory. Only tests
// change it.
var maxExpanded = 1 << 20

// maxDepth limits how deep such calls can be inside each other. Only tests change it.
var maxDepth = 1 << 10

// isOperator reports whether an argument is an operator, and not a value.
func isOperator(n *node) bool {
	return n.kind == kLambda || n.kind == kDef && len(n.def.params) > 0 || n.kind == kLocal && len(n.local.params) > 0
}

// called returns the name of what a call calls. If that is a parameter, it is the name of the
// definition that the parameter stands for, if there is one.
func (r *resolver) called(name string) string {
	switch b := r.scope[name]; {
	case b.def != nil:
		name = b.def.name
	case b.local != nil && b.local.name != "":
		name = b.local.name
	}
	return ir.Bare(name)
}

// source is the text of an operator with parameters, and the names around it.
type source struct {
	expr  *ir.Expr
	scope map[string]binding
}

// source returns the text of an operator. It has no expr if the name is a parameter whose
// operator is only known when the spec runs.
func (r *resolver) source(name string) source {
	b, bound := r.scope[name]
	switch {
	case bound && b.local != nil:
		return b.local.source
	case bound && b.def != nil:
		return b.def.source
	case !bound && r.raw[name] != nil:
		return source{expr: r.raw[name].Expr}
	}
	return source{}
}

// inline puts the body of an operator in place of its call, if that is useful or even
// necessary. Otherwise it returns nil.
//
// Most arguments are values, which the call evaluates first. But these are not:
//
//   - An action, as in keep(x' = 1). It must run where the body uses the parameter.
//   - A variable that the body assigns to, as in def set(v, e) = v' = e.
//   - An operator. A call could pass it as a value, but when it is known what the parameter
//     does, the analysis is better, and the calls are faster.
func (r *resolver) inline(name string, args []*node) (*node, error) {
	src := r.source(name)
	if src.expr == nil || src.expr.Kind != "lambda" || len(src.expr.Params) != len(args) {
		return nil, nil
	}
	target := r.assigned(src.expr)
	useful, necessary := false, false
	for i, a := range args {
		useful = useful || isOperator(a)
		necessary = necessary || a.acts || a.kind == kVar && target[i]
	}
	if !necessary && (!useful || r.inlined >= maxInlined) {
		return nil, nil
	}
	r.inlined++
	r.depth++
	defer func() { r.depth-- }()
	if r.inlined > maxExpanded || r.depth > maxDepth {
		return nil, fmt.Errorf("%s calls itself, or the spec is too large after expanding the calls with operators and actions", ir.Bare(name))
	}

	n := &node{kind: kInline}
	// The body sees the names around the definition, and not those around the call.
	scope := map[string]binding{}
	maps.Copy(scope, src.scope)
	for i, p := range src.expr.Params {
		a := args[i]
		switch {
		case a.kind == kLambda:
			scope[p.Name] = binding{local: &local{lambda: a.fn, slot: r.slot()}}
		case isOperator(a):
			scope[p.Name] = binding{local: a.local, def: a.def}
		case a.acts || a.kind == kVar && target[i]:
			scope[p.Name] = binding{node: a}
		default:
			s := r.slot()
			n.params = append(n.params, s)
			n.args = append(n.args, a)
			n.names = append(n.names, ir.Bare(p.Name))
			scope[p.Name] = binding{slot: s}
		}
	}
	outer := r.scope
	r.scope = scope
	var err error
	n.body, err = r.expr(src.expr.Expr)
	r.scope = outer
	if err != nil {
		return nil, inside(name, err)
	}
	return n, nil
}

// assigned returns for each parameter of a lambda whether the body may assign to it. If
// that is not clear, it says yes, which only matters for an argument that is a variable.
func (r *resolver) assigned(l *ir.Expr) []bool {
	if out, ok := r.targets[l]; ok {
		return out
	}
	out := make([]bool, len(l.Params))
	// Quint has no recursion. If there is one after all, this ends it.
	r.targets[l] = out
	mark := func(e *ir.Expr) {
		for i, p := range l.Params {
			if e.Kind == "name" && e.Name == p.Name {
				out[i] = true
			}
		}
	}
	var walk func(e *ir.Expr)
	walk = func(e *ir.Expr) {
		if e == nil {
			return
		}
		if e.Kind == "app" {
			callee := r.raw[e.Opcode]
			for i, a := range e.Args {
				switch {
				case e.Opcode == "assign":
					if i == 0 {
						mark(a)
					}
				case callee != nil && callee.Expr.Kind == "lambda":
					if t := r.assigned(callee.Expr); i < len(t) && t[i] {
						mark(a)
					}
				case callee == nil && operators[e.Opcode].compile == nil:
					// A parameter, or a definition inside the body.
					mark(a)
				}
				walk(a)
			}
		}
		if e.Opdef != nil {
			walk(e.Opdef.Expr)
		}
		walk(e.Expr)
	}
	walk(l.Expr)
	return out
}

func (r *resolver) name(name string) (*node, error) {
	if b, ok := r.scope[name]; ok {
		switch {
		case b.local != nil:
			return &node{kind: kLocal, local: b.local}, nil
		case b.def != nil:
			return &node{kind: kDef, def: b.def}, nil
		case b.node != nil:
			if b.node.acts {
				return &node{kind: kInline, body: b.node, again: true}, nil
			}
			return b.node, nil
		}
		return &node{kind: kSlot, slot: b.slot}, nil
	}
	if i, ok := r.vars[name]; ok {
		return &node{kind: kVar, slot: i}, nil
	}
	if r.raw[name] != nil {
		d, err := r.def(name)
		return &node{kind: kDef, def: d}, err
	}
	switch name {
	case "Bool":
		return &node{kind: kLit, lit: value.NewSet(value.Bool(false), value.Bool(true))}, nil
	case "Int":
		return &node{kind: kLit, lit: value.Integers}, nil
	case "Nat":
		return &node{kind: kLit, lit: value.Naturals}, nil
	}
	return r.operatorValue(name)
}

// operatorValue returns a built-in operator that is passed by its name, as a lambda.
func (r *resolver) operatorValue(name string) (*node, error) {
	o, ok := operators[name]
	if !ok || o.args <= 0 {
		return nil, fmt.Errorf("unknown name %s", name)
	}
	if name == "field" || name == "with" || name == "assign" {
		return nil, fmt.Errorf("the operator %s cannot be passed by its name", name)
	}
	l := &lambda{}
	call := &node{kind: kOp, op: name}
	for range o.args {
		s := r.slot()
		l.params = append(l.params, s)
		arg := &node{kind: kSlot, slot: s}
		arg.analyze()
		call.args = append(call.args, arg)
	}
	call.analyze()
	l.body = call
	return &node{kind: kLambda, fn: l}, nil
}

func (r *resolver) let(e *ir.Expr) (*node, error) {
	d := e.Opdef
	if d.Qualifier == "nondet" {
		if d.Expr.Kind != "app" || d.Expr.Opcode != "oneOf" || len(d.Expr.Args) != 1 {
			return nil, fmt.Errorf("nondet %s must be the oneOf of a set", ir.Bare(d.Name))
		}
		set, err := r.expr(d.Expr.Args[0])
		if err != nil {
			return nil, err
		}
		s := r.slot()
		defer r.bind(d.Name, binding{slot: s})()
		body, err := r.expr(e.Expr)
		return &node{kind: kNondet, slot: s, args: []*node{set}, body: body, name: ir.Bare(d.Name)}, err
	}
	fn, err := r.lambda(d.Expr)
	if err != nil {
		return nil, err
	}
	l := &local{lambda: fn, slot: r.slot(), name: d.Name}
	defer r.bind(d.Name, binding{local: l})()
	body, err := r.expr(e.Expr)
	return &node{kind: kLet, local: l, body: body}, err
}

func literal(e *ir.Expr) (value.Value, error) {
	switch e.Kind {
	case "bool":
		var b bool
		err := json.Unmarshal(e.Value, &b)
		return value.Bool(b), err
	case "str":
		var s string
		err := json.Unmarshal(e.Value, &s)
		return value.NewStr(s), err
	}
	i, ok := new(big.Int).SetString(string(e.Value), 10)
	if !ok {
		return nil, fmt.Errorf("%s is no integer", e.Value)
	}
	return value.FromBig(i), nil
}

// analyze sets action, reads, copies, partial, weight and free. The parts of the
// node have them already.
func (n *node) analyze() {
	n.weight = 1
	add := func(m *node) {
		n.weight = min(n.weight+m.weight, maxWeight)
		n.action = n.action || m.action
		n.acts = n.acts || m.acts
		n.reads = n.reads.union(m.reads)
		n.copies = n.copies.union(m.copies)
		n.partial = n.partial || m.partial
		n.free = n.free.union(m.free)
	}
	inner := func(l *lambda) {
		add(l.body)
		n.free = n.free.without(l.params...)
	}
	if n.kind == kOp && n.op == "assign" && n.args[0].kind == kVar && n.args[1].kind == kVar && n.args[1].slot == n.args[0].slot {
		n.action, n.acts = true, true
		n.copies = n.copies.with(n.args[0].slot)
		return
	}
	for i, a := range n.args {
		if i > 0 || n.op != "assign" {
			add(a)
		}
	}
	switch n.kind {
	case kSlot:
		n.free = n.free.with(n.slot)
	case kVar:
		n.reads = n.reads.with(n.slot)
	case kLocal:
		inner(n.local.lambda)
		if len(n.local.params) == 0 {
			n.free = n.free.with(n.local.slot)
		}
	case kDef:
		b := n.def.body
		n.action, n.acts = b.action, b.acts
		n.reads, n.copies, n.partial = b.reads, b.copies, b.partial
		n.weight = b.weight
	case kLambda:
		inner(n.fn)
	case kLet:
		inner(n.local.lambda)
		// Only the body can make the whole an action.
		n.action, n.acts = false, false
		add(n.body)
		n.free = n.free.without(n.local.slot)
	case kNondet:
		add(n.body)
		n.free = n.free.without(n.slot)
		n.action, n.acts = true, true
	case kInline:
		add(n.body)
		n.free = n.free.without(n.params...)
	case kCall:
		add(n.body)
		// What a parameter does shows only when it is called.
		n.action = n.action || n.body.kind == kSlot
		n.partial = n.partial || n.body.kind == kSlot
	case kOp:
		switch n.op {
		case "assign", "actionAll", "actionAny":
			n.action, n.acts = true, true
		}
		n.partial = n.partial || !total[n.op]
		if slices.ContainsFunc(n.args, func(a *node) bool { return a.kind == kLambda }) && n.op != "matchVariant" {
			// This is a loop.
			n.weight = min(8*n.weight, maxWeight)
		}
	}
}

// closed reports whether the value of the node is always the same.
func (n *node) closed() bool { return n.reads.empty() && !n.action && n.free.empty() }
