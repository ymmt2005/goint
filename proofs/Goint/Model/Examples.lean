import Goint.Model.Test

/-!
# Examples

The first part has facts about Go where a mistake in the definition is likely. proofs/gofacts_test.go asks Go about the same ones. The second part is about package spec, and the third is the example of docs/gointml.md.
-/

namespace Goint.Model.Examples

/-! ## Short forms -/

instance : OfNat Expr n := ⟨.lit (.int n)⟩
instance : Coe Bool Expr := ⟨fun b => .lit (.bool b)⟩

def args : List Expr → Args := List.foldr (.cons "") .nil
def op (p : Prim) (es : List Expr) : Expr := .prim p (args es)
def neg (n : Nat) : Expr := .lit (.int (-n))
def var : String → Expr := .var
def put (p : Place) (e : Expr) : Stmt := .assign (.cons p e .nil)
def set (x : String) (e : Expr) : Stmt := put (.var x) e
def block : List Stmt → Stmt := List.foldr .seq .skip
def anyOf : List Stmt → Stmt := List.foldr .any .never
def ints (is : List Int) : List Value := is.map .int
/-- The value of an expression with no variables. -/
def value (e : Expr) : Option Value := e.eval ⟨.struct [], []⟩
/-- The variable x after some statements, for each way in which they can end. -/
def x (body : List Stmt) : List (Option Value) := ((block body).run ⟨.struct [], []⟩).map fun
  | .next σ | .ret _ σ => σ.vars.lookup "x"
  | .mistake => none

/-! ## Facts about Go -/

-- x, x = 1, 2
#guard x [.assign (.cons (.var "x") 1 (.cons (.var "x") 2 .nil))] = [some (.int 2)]
-- a, x = x, a
#guard x [set "a" 1, set "x" 2, .assign (.cons (.var "a") (var "x") (.cons (.var "x") (var "a") .nil))] = [some (.int 1)]
-- func swap(a, b int) (int, int) { return b, a }. Several results are a struct with the fields 1, 2 and so on.
def swap (a b : Expr) : Expr := .call (.cons "a" a (.cons "b" b .nil)) (.give (.struct (.cons "1" (var "b") (.cons "2" (var "a") .nil))))
def results (p q : String) (call : Expr) : Stmt := block [set "r" call, .assign (.cons (.var p) (.field (var "r") "1") (.cons (.var q) (.field (var "r") "2") .nil))]
-- x, y = swap(x, y)
#guard x [set "x" 1, set "y" 2, results "x" "y" (swap (var "x") (var "y"))] = [some (.int 2)]
-- x, x = swap(1, 2)
#guard x [results "x" "x" (swap 1 2)] = [some (.int 1)]
-- x, _ := half(7, zero), with func half(n, by int) (int, int) { return n, n / by }
#guard x [results "x" "_" (.call (.cons "n" 7 (.cons "by" 0 .nil)) (.give (.struct (.cons "1" (var "n") (.cons "2" (op .quo [var "n", var "by"]) .nil)))))] = [none]
-- a := x; a.F = 2
#guard x [set "x" (.lit (.struct [("F", .int 1)])), set "a" (var "x"), put (.field (.var "a") "F") 2] = [some (.struct [("F", .int 1)])]
-- x.G.F = 2
#guard x [set "x" (.lit (.struct [("G", .struct [("F", .int 1), ("E", .int 3)])])), put (.field (.field (.var "x") "G") "F") 2]
  = [some (.struct [("G", .struct [("F", .int 2), ("E", .int 3)])])]
-- Division and remainder
#guard [(-7, 2), (7, -2)].map (fun (a, b) => (Prim.quo.apply [.int a, .int b], Prim.rem.apply [.int a, .int b]))
  = [(some (.int (-3)), some (.int (-1))), (some (.int (-3)), some (.int 1))]
-- A division by zero whose result nobody uses
#guard x [set "x" 0, set "n" (op .quo [7, var "x"]), set "n" 0] = [none]
-- x := zero != 0 && 7/zero > 0
#guard x [set "zero" 0, set "x" (.and (op .not [op .eq [var "zero", 0]]) (op .lt [0, op .quo [7, var "zero"]]))] = [some (.bool false)]
-- for range -3
#guard x [set "x" 0, .range "_" (neg 3) (set "x" 1)] = [some (.int 0)]
-- for i := range n { n = 9; i += 5; x += i }
#guard x [set "x" 0, set "n" 3, .range "i" (var "n") (block [set "n" 9, set "i" (op .add [var "i", 5]), set "x" (op .add [var "x", var "i"])])] = [some (.int 18)]
-- The smallest number % -1
#guard Prim.rem.apply [.int (-2 ^ 63), .int (-1)] = some (.int 0)
-- Here, goint gives no answer, and Go goes on with the smallest number.
#guard Prim.add.apply [.int (2 ^ 63 - 1), .int 1] = none
#guard Prim.quo.apply [.int (-2 ^ 63), .int (-1)] = none
-- min(7, -2) and max(7, -2)
#guard [Prim.min, Prim.max].map (·.apply [.int 7, .int (-2)]) = [some (.int (-2)), some (.int 7)]
-- "" < "B", "B" < "a", "a" < "ab", "ab" < "b", "z" < "é", "é" < "日"
#guard let ss := ["", "B", "a", "ab", "b", "z", "é", "日"]; (ss.zip ss.tail).all fun (a, b) => (Value.string a).code < (Value.string b).code
-- switch 7 / zero { default: }, as v := 7 / zero and no if
#guard x [set "zero" 0, set "v" (op .quo [7, var "zero"])] = [none]

/-! ### Functions as values

The body of a function stands where it is called, and the variables around it are further arguments. -/

-- n := 1; f := func(a int) int { return a + n }; n = 5; x := f(2). It reads n when it is called.
#guard x [set "n" 1, set "n" 5, set "x" (.call (.cons "a" 2 (.cons "n" (var "n") .nil)) (.give (op .add [var "a", var "n"])))] = [some (.int 7)]
-- n := 5; x := twice(2, func(a int) int { return a + n }), and twice has a variable n of its own: func twice(n int, f func(int) int) int { return f(f(n)) }
def plusN (a : Expr) : Expr := .call (.cons "a" a (.cons "n" (var "n") .nil)) (.give (op .add [var "a", var "n"]))
#guard x [set "n" 5, set "x" (.call (.cons "n'" 2 (.cons "n" (var "n") .nil)) (.give (plusN (plusN (var "n'")))))] = [some (.int 12)]
-- v := approved{1}; f := v.user; v.User = 2; x := f(). The receiver gets its value with f.
#guard x [set "v" (.lit (.struct [("User", .int 1)])), set "f.v" (var "v"), put (.field (.var "v") "User") 2, set "x" (.call (.cons "v" (var "f.v") .nil) (.give (.field (var "v") "User")))] = [some (.int 1)]
-- p := func(g func(h func(int) int) int, n int) int { x := n; return g(func(y int) int { return x + y }) }
-- x := p(func(h func(int) int) int { return p(func(k func(int) int) int { return h(10)*1000 + k(100) }, 2) }, 1)
-- Both calls of p are active at once, so each has its own n and x.
def plusX (x : String) (y : Expr) : Expr := .call (.cons "y" y (.cons x (var x) .nil)) (.give (op .add [var x, var "y"]))
#guard x [set "x" (.call (.cons "n1" 1 .nil) (.seq (set "x1" (var "n1")) (.give
    (.call (.cons "n2" 2 (.cons "x1" (var "x1") .nil)) (.seq (set "x2" (var "n2")) (.give (op .add [op .mul [plusX "x1" 10, 1000], plusX "x2" 100])))))))]
  = [some (.int 11102)]
-- never(none[0].user), for a list without an element, and never does not call its argument: func never(f func() int) int { return 0 }
#guard value (.call (.cons "r" (op .elemAt [op .listOf [], 0]) .nil) (.give (.call .nil (.give 0)))) = none
-- f := s.get; s.N = 5; x := f(). The state is the same one for both.
#guard ((block [put (.field .self "N") 5, set "x" (.call .nil (.give (.field .self "N")))]).run ⟨.struct [("N", .int 1)], []⟩).map (fun | .next σ => σ.vars.lookup "x" | _ => none) = [some (.int 5)]

/-! ### Interfaces -/

/-- `Approved{User: user}` as a `Phase`. Its only field is User. -/
def approved (user : Int) : Value := .case "Approved" (.struct [("User", .int user)])
def redeemed (user : Int) : Value := .case "Redeemed" (.struct [("User", .int user)])
def noUser : Value := .struct [("User", .int 0)]
/-- `v, ok := from.(Approved)`, and then x is v.User, or -1 if ok is false. -/
def user (v : Value) : List (Option Value) := x [
  .assign (.cons (.var "v") (op (.unwrap "Approved") [.lit v, .lit noUser]) (.cons (.var "ok") (op (.is "Approved") [.lit v]) .nil)),
  .ite (var "ok") (set "x" (.field (var "v") "User")) (.seq (set "y" (.field (var "v") "User")) (set "x" (op .sub [var "y", 1])))]

#guard user (approved 5) = [some (.int 5)]
#guard user (redeemed 5) = [some (.int (-1))]
#guard user .nil = [some (.int (-1))]
-- Two cases with the same data are not equal.
#guard [approved 5, redeemed 5, approved 6, .nil].map (fun v => Prim.eq.apply [approved 5, v]) = [true, false, false, false].map fun b => some (.bool b)
-- switch v := from.(type) { case Approved: x = v.User; case Redeemed: x = -v.User }. For nil, Go goes on. Here, it is a mistake.
def sign (v : Value) : List (Option Value) := x [set "t" (.lit v), set "x" 0,
  .ite (op (.is "Approved") [var "t"]) (.seq (set "v" (op (.unwrap "Approved") [var "t", .lit noUser])) (set "x" (.field (var "v") "User")))
    (.ite (op (.is "Redeemed") [var "t"]) (.seq (set "v" (op (.unwrap "Redeemed") [var "t", .lit noUser])) (set "x" (op .neg [.field (var "v") "User"]))) .mistake)]
#guard [approved 5, redeemed 5, .nil].map sign = [[some (.int 5)], [some (.int (-5))], [none]]
-- func narrow(n int) (int, approved) { return n, approved{n} }; func wide(n int) (int, phase) { return narrow(n) }; _, x := wide(5). The result of wide is a value of the interface.
def narrow : Expr := .call (.cons "n" 5 .nil) (.give (.struct (.cons "1" (var "n") (.cons "2" (.struct (.cons "User" (var "n") .nil)) .nil))))
#guard x [results "_" "x" (.call .nil (.seq (results "a" "b" narrow) (.give (.struct (.cons "1" (var "a") (.cons "2" (op (.wrap "Approved") [var "b"]) .nil))))))] = [some (approved 5)]
-- switch v := from.(type) { default: x = v; case redeemed: x = nil }. Here, v is from itself.
#guard [approved 5, redeemed 5, .nil].map (fun from' => x [set "t" (.lit from'), .ite (op (.is "Redeemed") [var "t"]) (.seq (set "v" (op (.unwrap "Redeemed") [var "t", .lit noUser])) (set "x" (.lit .nil))) (.seq (set "v" (var "t")) (set "x" (var "v")))])
  = [[some (approved 5)], [some .nil], [some .nil]]
-- switch from.(type) { case nil: x = 1; default: x = 2 }
#guard x [.ite (op .eq [.lit .nil, .lit .nil]) (set "x" 1) (set "x" 2)] = [some (.int 1)]

/-! ## Package spec -/

def list (is : List Int) : Expr := .lit (.list (ints is))

-- a := x; a.Append(3)
#guard x [set "x" (list [1, 2]), set "a" (var "x"), set "a" (op .append [var "a", 3])] = [some (.list (ints [1, 2]))]
-- x.Append(3)
#guard x [set "x" (list [1, 2]), set "x" (op .append [var "x", 3])] = [some (.list (ints [1, 2, 3]))]
#guard value (op .elemAt [list [4, 5], 1]) = some (.int 5)
#guard [value (op .elemAt [list [4, 5], 2]), value (op .elemAt [list [4, 5], neg 1]), value (op .setAt [list [4, 5], 2, 0])] = [none, none, none]
#guard value (op .setAt [list [4, 5], 0, 6]) = some (.list (ints [6, 5]))
#guard value (op .slice [list [1, 2, 3], 1, 3]) = some (.list (ints [2, 3]))
#guard value (op .slice [list [1, 2, 3], 3, 3]) = some (.list [])
#guard [value (op .slice [list [1, 2, 3], 2, 1]), value (op .slice [list [1, 2, 3], 0, 4])] = [none, none]
-- The order in which something came into a set or a map does not matter, also in another set.
#guard value (op .eq [op .setOf [2, 1, 2], op .setOf [1, 2]]) = some (.bool true)
#guard value (op .len [op .setOf [op .setOf [2, 1], op .setOf [1, 2]]]) = some (.int 1)
#guard value (op .eq [op .put [op .put [.lit (.map []), 1, 5], 2, 6], op .put [op .put [.lit (.map []), 2, 6], 1, 5]]) = some (.bool true)
-- Set replaces a value, Delete of a key that is not there does nothing, and At then has the zero value.
#guard value (op .put [op .put [.lit (.map []), 1, 5], 1, 7]) = some (.map [(.int 1, .int 7)])
#guard value (op .delete [op .put [.lit (.map []), 1, 5], 2]) = some (.map [(.int 1, .int 5)])
#guard value (op .atKey [op .put [.lit (.map []), 1, 5], 2, 0]) = some (.int 0)
-- A key with the zero value is not the same as no key.
#guard value (op .eq [op .put [.lit (.map []), 1, 0], .lit (.map [])]) = some (.bool false)
-- A message with a list in it, which comes into a set twice
def message (log : List Int) : Expr := .struct (.cons "To" 1 (.cons "Log" (list log) .nil))
#guard value (op .len [op .setOf [message [1, 2], message [1], message [1, 2]]]) = some (.int 2)
#guard value (op .has [op .setOf [message [1, 2]], message [1, 2]]) = some (.bool true)
-- for i, v := range x.All() { x.Append(v) }, which ends, since the loop has the list from before
#guard x [set "x" (list [1, 2]), set "l" (var "x"), .range "i" (op .len [var "l"]) (block [set "v" (op .elemAt [var "l", var "i"]), set "x" (op .append [var "x", var "v"])])]
  = [some (.list (ints [1, 2, 1, 2]))]
-- The order of a set: numbers go up, and lists, structs and sets go by the first difference.
#guard value (op .all [op .setOf [10, 9, neg 1, neg 2, 0]]) = some (.list (ints [-2, -1, 0, 9, 10]))
#guard value (op .all [op .setOf [list [2], list [1, 5], list [], list [1]]]) = some (.list [.list [], .list (ints [1]), .list (ints [1, 5]), .list (ints [2])])
#guard value (op .all [op .setOf [message [1, 2], message [1]]]) = some (.list ([[1], [1, 2]].map fun l => .struct [("To", .int 1), ("Log", .list (ints l))]))
#guard value (op .all [op .setOf [op .setOf [3, 1], op .setOf [2], op .setOf [1, 2]]]) = some (.list ([[1, 2], [1, 3], [2]].map fun s => .set (ints s)))
-- A map goes by its first entry that differs: first the key, and then the value.
#guard (Value.map [(.int 1, .int 9)]).code < (Value.map [(.int 2, .int 0)]).code ∧ (Value.map [(.int 1, .int 1), (.int 3, .int 0)]).code < (Value.map [(.int 1, .int 2)]).code
#guard (Value.bool false).code < (Value.bool true).code
-- nil, and then the names of the cases, and then their data
#guard value (op .all [op .setOf ([redeemed 1, approved 2, .nil, approved 1].map .lit)]) = some (.list [.nil, approved 1, approved 2, redeemed 1])
-- spec.Exists(spec.SetOf(1, 0), func(y int) bool { return 1/y == 1 }). 1 decides, but 0 is a mistake.
#guard value (.each .exists "y" (op .setOf [1, 0]) (.give (op .eq [op .quo [1, var "y"], 1]))) = none
-- members := spec.SetOf(1, 2); t := spec.SetOf(1); x := count(members, t.Has), with func count(s spec.Set[int], is func(int) bool) int { return spec.Filter(s, is).Len() }
-- The outer call has t as r, and also members, which the inner call reads.
#guard x [set "members" (op .setOf [1, 2]), set "t" (op .setOf [1]), set "x" (.call (.cons "r" (var "t") (.cons "members" (var "members") .nil))
    (.give (.call (.cons "s" (var "members") (.cons "r" (var "r") .nil)) (.give (op .len [.each .filter "m" (var "s") (.give (op .has [var "r", var "m"]))])))))]
  = [some (.int 1)]
-- x := spec.OneOf(spec.Below(3)); spec.Require(x != 1)
#guard x [.oneOf "x" (op .below [3]), .require (op .not [op .eq [var "x", 1]])] = [some (.int 0), some (.int 2)]
-- for i := range spec.Below(2).All() { in := spec.OneOf(spec.SetOf(true, false)); if in { x.Add(i) } }. This is every subset.
#guard x [set "x" (op .setOf []), .range "i" 2 (block [.oneOf "in" (op .setOf [.lit (.bool true), .lit (.bool false)]), .ite (var "in") (set "x" (op .add1 [var "x", var "i"])) .skip])]
  = [[], [1], [0], [0, 1]].map fun s => some (.set (ints s))
-- Without an element, and without a function
#guard x [.oneOf "x" (op .setOf [])] = []
#guard x [anyOf []] = []
-- What follows an Any follows each of its ways, and a return ends only the function literal.
#guard x [set "x" 0, anyOf [.seq (set "x" 1) (.seq .ret (set "x" 7)), .require (.lit (.bool false)), set "x" 2], set "x" (op .add [var "x", 10])]
  = [some (.int 11), some (.int 12)]
-- A mistake in one way, although another one is possible
#guard x [set "x" 0, anyOf [set "x" (op .quo [1, var "x"]), set "x" 2]] = [none, some (.int 2)]
-- What comes after an impossible step cannot be a mistake.
#guard x [set "x" 0, .require (.lit (.bool false)), set "x" (op .quo [1, var "x"])] = []

/-! ## The ticket shop of the document -/

def state (f : String) : Expr := .field .self f
def page (buyer : Expr) : Expr := op .atKey [state "Page", buyer, .lit (.string "")]
def text (s : String) : Expr := .lit (.string s)
def seats : Expr := .field (state "Setting") "Seats"
/-- `s.Page.Set(buyer, to)` -/
def setPage (buyer : Expr) (to : String) : Stmt := put (.field .self "Page") (op .put [state "Page", buyer, text to])
def refuseIf (c : Expr) : Stmt := .require (op .not [c])

/-- `func (s *Shop) Choose(buyer string)` -/
def choose : Stmt := block [
  refuseIf (op .not [op .eq [page (var "buyer"), text "Choosing"]]),
  refuseIf (op .le [seats, state "Sold"]),
  setPage (var "buyer") "Paying"]

/-- `func (s *Shop) Pay(buyer string) bool`. The condition is that of `if s.Sold >= s.Setting.Seats { return false }`. -/
def pay (soldOut : Expr) : Stmt := block [
  refuseIf (op .not [op .eq [page (var "buyer"), text "Paying"]]),
  setPage (var "buyer") "Done",
  .ite soldOut (.give (.lit (.bool false))) .skip,
  put (.field .self "Sold") (op .add [state "Sold", 1]),
  .give (.lit (.bool true))]

/-- The model in a setting: `Init` has it as its argument. -/
def shop (soldOut : Expr) (setting : Int) : Model where
  zero := (Ty.struct [("Setting", .struct [("Seats", .int)]), ("Sold", .int), ("Page", .map .string .string)]).zero
  init := block [
    set "setting" (.lit (.struct [("Seats", .int setting)])),
    put (.field .self "Setting") (var "setting"),
    setPage (text "ann") "Choosing",
    setPage (text "bob") "Choosing"]
  step := block [
    .oneOf "buyer" (op .keys [state "Page"]),
    anyOf [.call "Choose" (.cons "buyer" (var "buyer") .nil) choose, .call "Pay" (.cons "buyer" (var "buyer") .nil) (pay soldOut)]]
  -- return s.Sold <= s.Setting.Seats
  invariants := [.call .nil (.give (op .le [state "Sold", seats]))]
  -- spec.MustObserve(s.Sold == s.Setting.Seats)
  observations := [op .eq [state "Sold", seats]]

def tickets : Int → Model := shop (op .le [seats, state "Sold"])

-- goint finds as many states for manual/examples/tickets/tickets.qnt.
#guard ((tickets 1).states 4).length = 9

theorem one_seat_ok : (tickets 1).Ok := Model.ok_of_closed (Model.reachable_of_states 4) (by decide +kernel) (by decide +kernel) (by simp [tickets, shop])
theorem two_seats_ok : (tickets 2).Ok := Model.ok_of_closed (Model.reachable_of_states 4) (by decide +kernel) (by decide +kernel) (by simp [tickets, shop])

-- Two buyers never buy three seats. So the observation is false in every state, and goint may not say that all is well.
#guard (tickets 3).closed ((tickets 3).states 4)
#guard (tickets 3).observes ((tickets 3).states 4) = false

-- A test tries both calls for both buyers in each state. In the first state, Pay is refused.
#guard (((tickets 1).states 4).map fun s => ((tickets 1).calls s).length).all (· = 4)
#guard (((tickets 1).states 0).flatMap (tickets 1).calls).map (fun c => (c.name, c.args.map (·.2), c.allowed))
  = [("Choose", [.string "ann"], true), ("Pay", [.string "ann"], false), ("Choose", [.string "bob"], true), ("Pay", [.string "bob"], false)]

-- The mutant does not look for a seat. With one seat, the shop sells it twice. With two seats, nothing is wrong.
def mutant : Int → Model := shop (.lit (.bool false))
#guard ((mutant 1).states 4).any fun s => ((mutant 1).invariants.any fun i => i.eval ⟨s, []⟩ = some (.bool false))
#guard (mutant 2).closed ((mutant 2).states 4)

/-! ## The printer of the document -/

def people : List String := ["ann", "bob"]
def waits (p : Expr) : Expr := op .has [state "Waiting", p]
-- The functions in `Served`. They read the variable `person` around them, so it is their argument.
def asks : Expr := .call (.cons "person" (var "person") .nil) (.give (waits (var "person")))
def served : Expr := .call (.cons "person" (var "person") .nil) (.give (op .not [waits (var "person")]))

/-- The printer, with a mark or without. The variable of `spec.WeakFair(person)` is `fair`. -/
def printer (isFair : Bool) : Model where
  zero := (Ty.struct [("Waiting", .set .string)]).zero
  init := .skip
  step := block [
    .oneOf "person" (.lit (.set (people.map .string))),
    anyOf [
      .call "Ask" (.cons "person" (var "person") .nil) (block [refuseIf (waits (var "person")), put (.field .self "Waiting") (op .add1 [state "Waiting", var "person"])]),
      block [
        set "fair" (.struct (.cons "1" (var "person") .nil)),
        .call "Print" (.cons "person" (var "person") .nil) (block [refuseIf (op .not [waits (var "person")]), put (.field .self "Waiting") (op .remove [state "Waiting", var "person"])])]]]
  invariants := []
  -- return next.Waiting.Minus(p.Waiting).Len()+p.Waiting.Minus(next.Waiting).Len() == 1
  steps := [.call (.cons "next" (var "next") .nil) (.give (op .eq [op .add [
    op .len [op .minus [.field (var "next") "Waiting", state "Waiting"]],
    op .len [op .minus [state "Waiting", .field (var "next") "Waiting"]]], 1]))]
  fair := if isFair then [("fair", false)] else []
  temporal := [.forEach "person" (.lit (.set (people.map .string))) (.leadsTo asks served)]

-- goint finds as many states for manual/examples/temporal/printer.qnt.
#guard ((printer true).states 2).length = 4

def mark (p : String) : Value := .struct [("1", .string p)]
def waiting (ps : List String) : Value := .struct [("Waiting", .set (ps.map .string))]
-- The step that prints for Ann has her mark, and not that of Bob. The step in which she asks has none.
#guard (printer true).marks "fair" (mark "ann") (waiting ["ann", "bob"]) (waiting ["bob"])
#guard !(printer true).marks "fair" (mark "bob") (waiting ["ann", "bob"]) (waiting ["bob"])
#guard !(printer true).marks "fair" (mark "ann") (waiting []) (waiting ["ann"])

theorem printer_state {isFair} (b : Model.Behavior (printer isFair)) (n : Nat) : b.state n ∈ (printer true).states 2 :=
  Model.all_of_closed (m := printer isFair) (by cases isFair <;> decide +kernel) _ (b.reachable n)

/-- Whoever waits gets a page at some time, since the printer forgets nobody. -/
theorem printer_ok : (printer true).Ok := by
  refine Model.ok_of_closed (Model.reachable_of_states 2) (by decide +kernel) (by decide +kernel) ?_
  intro t ht b
  simp only [printer, List.mem_singleton] at ht
  subst ht
  have mem := printer_state b
  -- What follows is about all four states, or all steps between two of them.
  have defined : ∀ p ∈ people, ∀ s ∈ (printer true).states 2, asks.eval ⟨s, [("person", .string p)]⟩ ≠ none ∧
      served.eval ⟨s, [("person", .string p)]⟩ ≠ none := by decide +kernel
  have can : ∀ p ∈ people, ∀ s ∈ (printer true).states 2, served.eval ⟨s, [("person", .string p)]⟩ ≠ some (.bool true) →
      ∃ t ∈ (printer true).states 2, (printer true).marks "fair" (mark p) s t := by decide +kernel
  have prints : ∀ p ∈ people, ∀ s ∈ (printer true).states 2, ∀ t ∈ (printer true).states 2, (printer true).marks "fair" (mark p) s t →
      served.eval ⟨t, [("person", .string p)]⟩ = some (.bool true) := by decide +kernel
  refine ⟨⟨_, rfl, fun v hv n => ?_⟩, fun fair elems he v hv n _ => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact defined p hp _ (mem n)
  · cases he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    apply Classical.byContradiction; intro never
    have never : ∀ k, n ≤ k → served.eval ⟨b.state k, [("person", .string p)]⟩ ≠ some (.bool true) := fun k hk h => never ⟨k, hk, h⟩
    obtain ⟨k, hk, h⟩ := fair "fair" false (by simp [printer]) (mark p) (by
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨n, fun k hk => let ⟨t, _, h⟩ := can p hp _ (mem k) (never k hk); ⟨t, h⟩⟩) n
    exact never (k + 1) (by omega) (prints p hp _ (mem k) _ (mem (k + 1)) h)

/-- Without the mark, Ann asks, and then nothing happens any more. -/
theorem printer_can_stop : ¬ (printer false).Ok := by
  intro ok
  let b : Model.Behavior (printer false) := {
    state := fun n => if n = 0 then waiting [] else waiting ["ann"]
    init := by decide +kernel
    step := fun n => by
      cases n with
      | zero => exact .inr (by decide +kernel)
      | succ n => exact .inl (by simp) }
  have := (ok.temporal _ (by simp [printer]; rfl) b).2 (by simp [Model.Fair, printer])
  obtain ⟨k, hk, h⟩ := this _ rfl (.string "ann") (by decide +kernel) 1 (by decide +kernel)
  have : b.state k = waiting ["ann"] := by simp [b]; omega
  rw [Temporal.valueAt, this] at h
  exact absurd h (by decide +kernel)

/-! ## A door, for which weak fairness is not enough -/

section
open Model

/-- The door opens and closes. Ann can pay only while it is open, and then it stays open. -/
def door (strong : Bool) : Model where
  zero := (Ty.struct [("Open", .bool), ("Paid", .bool)]).zero
  init := .skip
  step := anyOf [
    block [set "turn" (.struct .nil), .call "Turn" .nil (block [refuseIf (state "Paid"), put (.field .self "Open") (op .not [state "Open"])])],
    block [set "pay" (.struct .nil), .call "Pay" .nil (block [refuseIf (op .not [state "Open"]), refuseIf (state "Paid"), put (.field .self "Paid") (.lit (.bool true))])]]
  invariants := []
  fair := [("turn", false), ("pay", strong)]
  temporal := [.eventuallyAlways (state "Paid")]

def doorIs (o p : Bool) : Value := .struct [("Open", .bool o), ("Paid", .bool p)]
def doors : List Value := [doorIs false false, doorIs true false, doorIs true true]

/-- With weak fairness, the door opens and closes forever. This run is fair, since nobody can pay all the time. -/
theorem door_weak : ¬ (door false).Ok := by
  intro ok
  have turns : ∀ n, (door false).marks "turn" (.struct []) (doorIs (n % 2 = 1) false) (doorIs ((n + 1) % 2 = 1) false) := by
    intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      rw [h, h']; decide +kernel
    · have h' : (n + 1) % 2 = 0 := by omega
      rw [h, h']; decide +kernel
  let b : Behavior (door false) := {
    state := fun n => doorIs (n % 2 = 1) false
    init := by decide +kernel
    step := fun n => by
      right
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have h' : (n + 1) % 2 = 1 := by omega
        simp only [h, h']; decide +kernel
      · have h' : (n + 1) % 2 = 0 := by omega
        simp only [h, h']; decide +kernel }
  have fair : (door false).Fair b := by
    intro x strong hx v can
    simp only [door, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Bool.false_eq_true, ite_false] at can <;> obtain ⟨n, can⟩ := can
    · -- Each step of this run has the mark of Turn, and v can only be the value of this mark.
      obtain ⟨t, ht⟩ := can n (Nat.le_refl n)
      have only : ∀ s ∈ doors, ((door false).step.run ⟨s, []⟩).all (fun | .next σ | .ret _ σ => σ.vars.lookup "turn" = none ∨ σ.vars.lookup "turn" = some (.struct []) | .mistake => true) := by decide +kernel
      have mem : b.state n ∈ doors := by
        rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [b, h, doors]
      simp only [marks, Bool.and_eq_true, List.any_eq_true] at ht
      obtain ⟨_, e, he, h⟩ := ht
      have := List.all_eq_true.mp (only _ mem) e he
      have hv : v = .struct [] := by cases e <;> simp_all
      subst hv
      exact fun m => ⟨m, Nat.le_refl m, turns m⟩
    · -- At every second time, it is closed.
      exfalso
      obtain ⟨t, ht⟩ := can (2 * n) (by omega)
      have closed : b.state (2 * n) = doorIs false false := by simp [b]
      rw [closed] at ht
      have none_ : ((door false).step.run ⟨doorIs false false, []⟩).all (fun | .next σ | .ret _ σ => σ.vars.lookup "pay" = none | .mistake => true) := by decide +kernel
      simp only [marks, Bool.and_eq_true, List.any_eq_true] at ht
      obtain ⟨_, e, he, h⟩ := ht
      have := List.all_eq_true.mp none_ e he
      cases e <;> simp_all
  obtain ⟨n, h⟩ := (ok.temporal _ (by simp [door]; rfl) b).2 fair
  have h := h n (Nat.le_refl n)
  revert h
  simp only [Temporal.valueAt, b]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide +kernel

/-- With strong fairness, Ann pays, and that stays. -/
theorem door_strong : (door true).Ok := by
  have closed : (door true).closed doors := by decide +kernel
  refine ok_of_closed (states := doors) (fun s h => reachable_of_states 2 s (by revert s; decide +kernel)) closed (by decide +kernel) ?_
  intro t ht b
  simp only [door, List.mem_singleton] at ht
  subst ht
  have mem := fun n => all_of_closed closed _ (b.reachable n)
  have defined : ∀ s ∈ doors, (state "Paid").eval ⟨s, []⟩ ≠ none := by decide +kernel
  refine ⟨fun n => defined _ (mem n), fun fair => ?_⟩
  apply Classical.byContradiction; intro never
  have stays : ∀ s ∈ doors, ∀ t ∈ doors, (t = s ∨ some t ∈ (door true).step.after s) → (state "Paid").eval ⟨s, []⟩ = some (.bool true) →
      (state "Paid").eval ⟨t, []⟩ = some (.bool true) := by decide +kernel
  have later : ∀ n, (state "Paid").eval ⟨b.state n, []⟩ = some (.bool true) → ∀ i, (state "Paid").eval ⟨b.state (n + i), []⟩ = some (.bool true) := by
    intro n h i
    induction i with
    | zero => exact h
    | succ i ih => exact stays _ (mem (n + i)) _ (mem (n + i + 1)) (b.step (n + i)) ih
  have unpaid : ∀ n, (state "Paid").eval ⟨b.state n, []⟩ ≠ some (.bool true) := fun n h => never ⟨n, fun k hk => by
    have := later n h (k - n)
    rwa [Nat.add_sub_cancel' hk] at this⟩
  have canTurn : ∀ s ∈ doors, (state "Paid").eval ⟨s, []⟩ ≠ some (.bool true) → ∃ t ∈ doors, (door true).marks "turn" (.struct []) s t := by decide +kernel
  have canPay : ∀ s ∈ doors, ∀ t ∈ doors, (door true).marks "turn" (.struct []) s t → (∃ u ∈ doors, (door true).marks "pay" (.struct []) s u) ∨ (∃ u ∈ doors, (door true).marks "pay" (.struct []) t u) := by decide +kernel
  have pays : ∀ s ∈ doors, ∀ t ∈ doors, (door true).marks "pay" (.struct []) s t → (state "Paid").eval ⟨t, []⟩ = some (.bool true) := by decide +kernel
  have turn := fair "turn" false (by simp [door]) (.struct []) (by
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨0, fun k _ => let ⟨t, _, h⟩ := canTurn _ (mem k) (unpaid k); ⟨t, h⟩⟩)
  obtain ⟨k, _, h⟩ := fair "pay" true (by simp [door]) (.struct []) (by
    simp only [ite_true]
    intro n
    obtain ⟨k, hk, h⟩ := turn n
    rcases canPay _ (mem k) _ (mem (k + 1)) h with ⟨u, _, h⟩ | ⟨u, _, h⟩
    · exact ⟨k, hk, u, h⟩
    · exact ⟨k + 1, by omega, u, h⟩) 0
  exact unpaid (k + 1) (pays _ (mem k) _ (mem (k + 1)) h)


end

end Goint.Model.Examples
