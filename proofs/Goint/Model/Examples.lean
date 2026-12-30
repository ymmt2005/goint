import Goint.Model.Test

/-!
# Examples

The first part has facts about Go where a mistake in the definition is likely. proofs/gofacts_test.go asks Go about the same ones. The second part is the example of docs/go-models.md.
-/

namespace Goint.Model.Examples

/-! ## Short forms -/

instance : OfNat Expr n := ⟨.lit (.int n)⟩
instance : Coe Bool Expr := ⟨fun b => .lit (.bool b)⟩

def args : List Expr → Args := List.foldr (.cons "") .nil
def op (p : Prim) (es : List Expr) : Expr := .prim p (args es)
def neg (n : Nat) : Expr := .lit (.int (-n))
def var : String → Expr := .var
def set (x : String) (e : Expr) : Stmt := .assign (.cons (.var x) e .nil)
def put (p : Place) (e : Expr) : Stmt := .assign (.cons p e .nil)
def block : List Stmt → Stmt := List.foldr .seq .skip
def anyOf : List Stmt → Stmt := List.foldr .any .never
def ints (es : List (Int × Value)) : Value := .map (es.map fun (k, v) => (.int k, v))
/-- `make(map[K]V)`. -/
def made : Expr := .lit (ints [])
/-- The variable x after some statements, for each way in which they can end. -/
def x (body : List Stmt) : List (Option Value) := ((block body).run ⟨.struct [], []⟩).map fun
  | .next σ | .ret _ σ => σ.vars.lookup "x"
  | .mistake => none

/-! ## Facts about Go -/

-- i, x[i] = 1, 5
#guard x [set "i" 0, set "x" made, .assign (.cons (.var "i") 1 (.cons (.key (.var "x") (var "i")) 5 .nil))] = [some (ints [(0, .int 5)])]
-- x, x = 1, 2
#guard x [.assign (.cons (.var "x") 1 (.cons (.var "x") 2 .nil))] = [some (.int 2)]
-- a, x = x, a
#guard x [set "a" 1, set "x" 2, .assign (.cons (.var "a") (var "x") (.cons (.var "x") (var "a") .nil))] = [some (.int 1)]
-- A write to a nil map
#guard x [set "x" (.lit .nil), put (.key (.var "x") 1) 1] = [none]
-- x[1]++ without the key
#guard x [set "x" made, put (.key (.var "x") 1) (op .add [.index (var "x") 1 (.int 0), 1])] = [some (ints [(1, .int 1)])]
-- A read from a nil map
#guard x [set "x" (.index (.lit .nil) 1 (.int 0))] = [some (.int 0)]
-- A delete from a nil map
#guard x [set "x" (.lit .nil), .delete (.var "x") 1] = [some .nil]
-- x[1][2] = 3 without x[1]
#guard x [set "x" made, put (.key (.key (.var "x") 1) 2) 3] = [none]
-- x[1].M[2] = 3 without x[1]
#guard x [set "x" made, put (.key (.field (.key (.var "x") 1) "M") 2) 3] = [none]
-- x[1].M[2] = 3
#guard x [set "x" (.lit (ints [(1, .struct [("M", ints [])])])), put (.key (.field (.key (.var "x") 1) "M") 2) 3]
  = [some (ints [(1, .struct [("M", ints [(2, .int 3)])])])]
-- delete(x[1], 2) without x[1]
#guard x [set "x" made, .delete (.key (.var "x") 1) 2] = [some (ints [])]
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
-- Here, goint gives no answer, and Go goes on with the smallest number.
#guard Prim.add.apply [.int (2 ^ 63 - 1), .int 1] = none
#guard Prim.quo.apply [.int (-2 ^ 63), .int (-1)] = none
#guard Prim.rem.apply [.int (-2 ^ 63), .int (-1)] = some (.int 0)

-- switch 7 / zero { default: }, as v := 7 / zero and no if
#guard x [set "zero" 0, set "v" (op .quo [7, var "zero"])] = [none]
-- map[int]int{y: 10, 1: 20} with y = 1. In Go, the key that is not constant wins. For a model, it is a mistake.
#guard x [set "y" 1, set "x" (op .put [op .put [made, var "y", 10], 1, 20])] = [none]
#guard x [set "y" 2, set "x" (op .put [op .put [made, var "y", 10], 1, 20])] = [some (ints [(1, .int 20), (2, .int 10)])]

/-! ## What package spec adds -/

-- x := spec.OneOf(spec.Below(3)); spec.Require(x != 1)
#guard x [.oneOf "x" (op .below [3]), .require (op .not [op .eq [var "x", 1]])] = [some (.int 0), some (.int 2)]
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
def page (buyer : Expr) : Expr := .index (state "Page") buyer (.string "")
def text (s : String) : Expr := .lit (.string s)

/-- `func (s *Shop) Choose(buyer string)` -/
def choose : Stmt := block [
  .require (op .eq [page (var "buyer"), text "Choosing"]),
  .require (op .lt [state "Sold", 1]),
  put (.key (.field .self "Page") (var "buyer")) (text "Paying")]

def sell : Stmt := put (.field .self "Sold") (op .add [state "Sold", 1])

/-- `func (s *Shop) Pay(buyer string) bool`. The check is `if s.Sold >= Seats { return false }`. -/
def pay (check : Stmt) : Stmt := block [
  .require (op .eq [page (var "buyer"), text "Paying"]),
  put (.key (.field .self "Page") (var "buyer")) (text "Done"),
  check,
  sell,
  .give (.lit (.bool true))]

def shop (check : Stmt) : Model where
  zero := (Ty.struct [("Sold", .int), ("Page", .map .string .string)]).zero
  init := put (.field .self "Page") (op .put [op .put [made, text "ann", text "Choosing"], text "bob", text "Choosing"])
  step := block [
    .oneOf "buyer" (op .setOf [text "ann", text "bob"]),
    anyOf [.call "Choose" (.cons "buyer" (var "buyer") .nil) choose, .call "Pay" (.cons "buyer" (var "buyer") .nil) (pay check)]]
  -- return s.Sold <= Seats
  invariants := [.call .nil (.give (op .le [state "Sold", 1]))]

def tickets : Model := shop (.ite (op .le [1, state "Sold"]) (.give (.lit (.bool false))) .skip)

-- goint finds as many states for manual/examples/tickets/tickets.qnt.
#guard (tickets.states 4).length = 9

theorem tickets_right : tickets.Right := Model.right_of_closed (states := tickets.states 4) (by decide +kernel)

-- A test tries both calls for both buyers in each state. In the first state, Pay is refused.
#guard ((tickets.states 4).map fun s => (tickets.calls s).length).all (· = 4)
#guard ((tickets.states 0).flatMap tickets.calls).map (fun c => (c.name, c.args.map (·.2), c.allowed))
  = [("Choose", [.string "ann"], true), ("Pay", [.string "ann"], false), ("Choose", [.string "bob"], true), ("Pay", [.string "bob"], false)]

-- Without the check for a seat, the shop sells it twice.
#guard (shop .skip).closed ((shop .skip).states 4) = false
#guard ((shop .skip).states 4).any fun s => ((shop .skip).invariants.any fun i => i.eval ⟨s, []⟩ = some (.bool false))

end Goint.Model.Examples
