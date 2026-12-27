package specgen

import "strings"

// table has the constructs with a fixed type: the name, the type of the result, the arguments, and the ways to write it. $0 is the first
// argument, %x a new name, and $1<%x> the body of the operator $1 with this name for its parameter. An argument with ~ is a set with few elements, and # a small positive number in digits. The name of a construct
// that can fail ends in !. All others give a value for every argument.
const table = `
iadd      | int  | int; int | ($0 + $1) ¦ iadd($0, $1) ¦ $0.iadd($1)
isub      | int  | int; int | ($0 - $1) ¦ isub($0, $1) ¦ $0.isub($1)
imul      | int  | int; # | ($0 * $1) ¦ imul($0, $1) ¦ $0.imul($1)
idiv      | int  | Set[a]; # | (size($0) / $1) ¦ idiv(size($0), $1) ¦ $0.size().idiv($1)
imod      | int  | Set[a]; # | (size($0) % $1) ¦ imod(size($0), $1) ¦ $0.size().imod($1)
ipow      | int  | #; # | ($0 ^ $1) ¦ ipow($0, $1) ¦ $0.ipow($1)
iuminus   | int  | int | (-$0) ¦ iuminus($0) ¦ $0.iuminus()
size      | int  | Set[a] | size($0) ¦ $0.size()
length    | int  | List[a] | length($0) ¦ $0.length()
idiv!     | int  | Set[a]; Set[b] | (size($0) / size($1)) ¦ idiv(size($0), $1.size())
imod!     | int  | Set[a]; Set[b] | (size($0) % size($1)) ¦ $0.size().imod($1.size())

ilt       | bool | int; int | ($0 < $1) ¦ ilt($0, $1) ¦ $0.ilt($1)
igt       | bool | int; int | ($0 > $1) ¦ igt($0, $1) ¦ $0.igt($1)
ilte      | bool | int; int | ($0 <= $1) ¦ ilte($0, $1) ¦ $0.ilte($1)
igte      | bool | int; int | ($0 >= $1) ¦ igte($0, $1) ¦ $0.igte($1)
eq        | bool | a; a | ($0 == $1) ¦ eq($0, $1) ¦ $0.eq($1)
neq       | bool | a; a | ($0 != $1) ¦ neq($0, $1) ¦ $0.neq($1)
not       | bool | bool | not($0) ¦ $0.not()
and       | bool | bool; bool | ($0 and $1) ¦ and { $0, $1 } ¦ and($0, $1) ¦ $0.and($1) ¦ and { $0, $1, }
or        | bool | bool; bool | ($0 or $1) ¦ or { $0, $1 } ¦ or($0, $1) ¦ $0.or($1) ¦ or { $0, $1, }
and3      | bool | bool; bool; bool | and { $0, $1, $2 } ¦ ($0 and $1 and $2)
or3       | bool | bool; bool; bool | or { $0, $1, $2 } ¦ ($0 or $1 or $2)
iff       | bool | bool; bool | ($0 iff $1) ¦ iff($0, $1) ¦ $0.iff($1)
implies   | bool | bool; bool | ($0 implies $1) ¦ implies($0, $1) ¦ $0.implies($1)
exists    | bool | Set[a]; (a) => bool | exists($0, $1) ¦ $0.exists($1)
forall    | bool | Set[a]; (a) => bool | forall($0, $1) ¦ $0.forall($1)
in        | bool | a; Set[a] | in($0, $1) ¦ $0.in($1)
contains  | bool | Set[a]; a | contains($0, $1) ¦ $0.contains($1)
subseteq  | bool | Set[a]; Set[a] | subseteq($0, $1) ¦ $0.subseteq($1)
isFinite  | bool | Set[a] | isFinite($0) ¦ $0.isFinite()
assert    | bool | bool | assert(($0 or true)) ¦ ($0 or true).assert()
assert!   | bool | bool | assert($0) ¦ $0.assert()
inInt     | bool | int | Int.contains($0) ¦ $0.in(Int)
inNat     | bool | int | Nat.contains($0) ¦ $0.in(Nat)
inBool    | bool | bool | Bool.contains($0) ¦ $0.in(Bool)
inPowerset | bool | Set[a]; Set[a] | $0.in(powerset($1)) ¦ $1.powerset().contains($0)
inTuples  | bool | a; b; Set[a]; Set[b] | ($0, $1).in(tuples($2, $3))
inMaps    | bool | Map[a, b]; Set[a]; Set[b] | $0.in($1.setOfMaps($2))
inLists   | bool | List[a]; Set[a]; # | $0.in($1.allListsUpTo($2))
inRange   | bool | int; int; int | $0.in(to($1, $2)) ¦ $1.to($2).contains($0)

Set0      | Set[a] | | Set()
Set1      | Set[a] | a | Set($0) ¦ Set($0,)
Set2      | Set[a] | a; a | Set($0, $1)
Set3      | Set[a] | a; a; a | Set($0, $1, $2)
to        | Set[int] | #; # | $0.to($1) ¦ to($0, $1)
Bool      | Set[bool] | | Bool
union     | Set[a] | Set[a]; Set[a] | union($0, $1) ¦ $0.union($1)
intersect | Set[a] | Set[a]; Set[a] | intersect($0, $1) ¦ $0.intersect($1)
exclude   | Set[a] | Set[a]; Set[a] | exclude($0, $1) ¦ $0.exclude($1)
filter    | Set[a] | Set[a]; (a) => bool | filter($0, $1) ¦ $0.filter($1)
map       | Set[b] | Set[a]; (a) => b | map($0, $1) ¦ $0.map($1)
flatten   | Set[a] | Set[Set[a]] | flatten($0) ¦ $0.flatten()
powerset  | Set[Set[a]] | ~a | powerset($0) ¦ $0.powerset()
tuples2   | Set[(a, b)] | ~a; ~b | tuples($0, $1) ¦ $0.tuples($1)
tuples3   | Set[(a, b, c)] | ~a; ~b; ~c | tuples($0, $1, $2)
setOfMaps | Set[Map[a, b]] | ~a; ~b | setOfMaps($0, $1) ¦ $0.setOfMaps($1)
allListsUpTo | Set[List[a]] | ~a; # | allListsUpTo($0, $1) ¦ $0.allListsUpTo($1)
keys      | Set[a] | Map[a, b] | keys($0) ¦ $0.keys()
indices   | Set[int] | List[a] | indices($0) ¦ $0.indices()

getOnlyElement  | a | a | getOnlyElement(Set($0)) ¦ Set($0).getOnlyElement()
getOnlyElement! | a | Set[a] | getOnlyElement($0) ¦ $0.getOnlyElement()
fold      | int  | Set[a]; int; (a) => int | $0.fold($1, (%c, %x) => (%c + $2<%x>)) ¦ fold($0, $1, (%c, %x) => ($2<%x> + %c))
foldOr    | bool | Set[a]; bool; (a) => bool | $0.fold($1, (%c, %x) => (%c or $2<%x>))
foldSet   | Set[b] | Set[a]; Set[b]; (a) => b | $0.fold($1, (%c, %x) => %c.union(Set($2<%x>)))
foldl     | b | List[a]; b; (b, a) => b | foldl($0, $1, $2) ¦ $0.foldl($1, $2)
foldr     | b | List[a]; b; (a, b) => b | foldr($0, $1, $2) ¦ $0.foldr($1, $2)

List0     | List[a] | | [] ¦ List()
List1     | List[a] | a | [$0] ¦ List($0) ¦ [$0,]
List2     | List[a] | a; a | [$0, $1] ¦ List($0, $1)
append    | List[a] | List[a]; a | append($0, $1) ¦ $0.append($1)
concat    | List[a] | List[a]; List[a] | concat($0, $1) ¦ $0.concat($1)
tail      | List[a] | List[a]; a | $0.append($1).tail() ¦ tail([$1].concat($0))
tail!     | List[a] | List[a] | tail($0) ¦ $0.tail()
head      | a | List[a]; a | $0.append($1).head() ¦ head($0.append($1))
head!     | a | List[a] | head($0) ¦ $0.head()
nth       | a | List[a]; a | { val %l = $0; %l.append($1)[%l.length()] } ¦ { val %l = $0; nth(%l.append($1), %l.length()) } ¦ [$1].concat($0)[0]
nth!      | a | List[a]; int | $0[$1] ¦ nth($0, $1) ¦ $0.nth($1)
select    | List[a] | List[a]; (a) => bool | select($0, $1) ¦ $0.select($1)
replaceAt | List[a] | List[a]; a; a | $0.append($1).replaceAt(0, $2) ¦ replaceAt([$1].concat($0), 0, $2)
replaceAt! | List[a] | List[a]; int; a | $0.replaceAt($1, $2)
slice     | List[a] | List[a] | { val %l = $0; %l.slice(0, %l.length()) } ¦ { val %l = $0; slice(%l, %l.length(), %l.length()) }
slice!    | List[a] | List[a]; int; int | $0.slice($1, $2)
range     | List[int] | #; # | { val %v = $0; range(%v, (%v + $1)) } ¦ { val %v = $0; %v.range((%v + $1)) }

Map0      | Map[a, b] | | Map()
Map1      | Map[a, b] | a; b | Map($0 -> $1) ¦ Map(($0, $1))
Map2      | Map[int, b] | b; b | Map(1 -> $0, 2 -> $1) ¦ Map((1, $0), (2, $1))
mapBy     | Map[a, b] | Set[a]; (a) => b | mapBy($0, $1) ¦ $0.mapBy($1)
setToMap  | Map[a, b] | Set[a]; (a) => b | $0.map(%k => (%k, $1<%k>)).setToMap() ¦ setToMap($0.map(%k => (%k -> $1<%k>)))
setToMap! | Map[a, b] | Set[(a, b)] | setToMap($0)
put       | Map[a, b] | Map[a, b]; a; b | put($0, $1, $2) ¦ $0.put($1, $2)
set       | Map[a, b] | Map[a, b]; a; b; b | { val %k = $1; $0.put(%k, $2).set(%k, $3) }
set!      | Map[a, b] | Map[a, b]; a; b | $0.set($1, $2) ¦ set($0, $1, $2)
setBy     | Map[a, b] | Map[a, b]; a; b; (b) => b | { val %k = $1; $0.put(%k, $2).setBy(%k, $3) }
setBy!    | Map[a, b] | Map[a, b]; a; (b) => b | $0.setBy($1, $2)
get       | b | Map[a, b]; a; b | { val %k = $1; $0.put(%k, $2).get(%k) } ¦ { val %k = $1; get($0.put(%k, $2), %k) }
get!      | b | Map[a, b]; a | $0.get($1) ¦ get($0, $1)

tuple2    | (a, b) | a; b | ($0, $1) ¦ Tup($0, $1) ¦ ($0 -> $1) ¦ ($0, $1,)
tuple3    | (a, b, c) | a; b; c | ($0, $1, $2)
item1     | a | (a, b) | $0._1
item2     | b | (a, b) | $0._2
item3     | c | (a, b, c) | $0._3
withItem  | a | a; b | ($0, $1)._1
unpack    | c | (a, b); (a, b) => c | { val (%p, %q) = $0; $1<%p, %q> }

ite       | a | bool; a; a | (if ($0) $1 else $2) ¦ { if ($0) { $1 } else { $2 } } ¦ ite($0, $1, $2)
braces    | a | a | { $0 } ¦ ($0)
val       | b | a; (a) => b | { val %v = $0; $1<%v> } ¦ { def %v = $0; $1<%v> } ¦ { def %f = $1; %f($0) } ¦ { def %f = $1; def %g = %f; %g($0) }
Some      | Opt[a] | a | Some($0)
None      | Opt[a] | | None
matchOpt  | b | Opt[a]; b; (a) => b | (match $0 { | Some(%x) => $2<%x> | None => $1 }) ¦ (match $0 { Some(%x) => $2<%x> | _ => $1 }) ¦ (match $0 { | None => $1 | Some(%x) => $2<%x> })

identity  | a | a | identity($0) ¦ $0.identity() ¦ again($0)
apply     | b | (a) => b; a | apply($0, $1)
second    | b | a; b | second($0, $1) ¦ $0.second($1)
twice     | a | (a) => a; a | twice($0, $1)
flip      | c | (a, b) => c; a; b | flip($0, $2, $1)
orElse    | a | Opt[a]; a | orElse($0, $1) ¦ $0.orElse($1)
both      | (b, c) | a; (a) => b; (a) => c | both($0, $1, $2)
`

// prelude has the helpers in the table.
const prelude = `  type Opt[a] = Some(a) | None
  pure def identity(x: a): a = x
  pure def again(x) = identity(x)
  def apply(f, x) = f(x)
  def second(x, y) = y
  def twice(f, x) = f(f(x))
  def flip(f, y, x) = f(x, y)
  pure def orElse(o: Opt[a], x: a): a = match o { | Some(y) => y | None => x }
  def both(x, f, g) = (f(x), g(x))
`

// slot is what a construct needs in one place.
type slot struct {
	of *typ
	// few is for a set with few elements, and digits for a number like 2.
	few, digits bool
}

type construct struct {
	name   string
	result *typ
	slots  []slot
	forms  []string
	// fails says that it is not possible for every argument.
	fails bool
	// userOperator says that it calls a definition with an operator as its argument.
	userOperator bool
	// special makes the slots for a type, if the table cannot say what they are. It returns no form if the construct cannot have this type.
	special func(g *generator, t *typ) (slots []slot, form string)
}

func constructs() []*construct {
	var out []*construct
	for l := range strings.Lines(table) {
		if strings.TrimSpace(l) == "" {
			continue
		}
		parts := strings.SplitN(strings.TrimSpace(l), "|", 4)
		c := &construct{name: strings.TrimSpace(parts[0]), result: parse(parts[1])}
		c.name, c.fails = strings.CutSuffix(c.name, "!")
		if c.fails {
			c.name += "!"
		}
		for s := range strings.SplitSeq(parts[2], ";") {
			switch s = strings.TrimSpace(s); {
			case s == "":
			case s == "#":
				c.slots = append(c.slots, slot{of: intType, digits: true})
			case s[0] == '~':
				c.slots = append(c.slots, slot{of: &typ{kind: "Set", args: []*typ{parse(s[1:])}}, few: true})
			default:
				c.slots = append(c.slots, slot{of: parse(s)})
			}
		}
		for f := range strings.SplitSeq(parts[3], "¦") {
			c.forms = append(c.forms, strings.TrimSpace(f))
		}
		switch c.name {
		case "apply", "twice", "flip", "both":
			c.userOperator = true
		}
		out = append(out, c)
	}
	return append(out, specials()...)
}
