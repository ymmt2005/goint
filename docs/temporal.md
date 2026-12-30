# Temporal properties: what they mean, and why the answers are right

A checker that says `[ok]` by mistake is worse than none, and for a temporal property such a mistake is easy to make and hard to see. This document says what a property means, how goint decides it, and why the decision is right.
`goint verify --temporal` and the key `temporal` of a `goint.yaml` check temporal properties. [The manual](https://ymmt2005.github.io/goint/temporal.html) shows how to use them.

**The idea:** the search returns a loop that breaks the property, or a proof that there is none. Separate code checks either of them on every run. So the search can be fast and complicated, and no `[ok]` depends on it.

Lean, a proof assistant, has checked [all lemmas and theorems](../proofs/README.md) in this document. Theorems 6 and 7 are about the search. Lean has checked them for simple models of it, without pauses and without the limit for the memory.

## Behaviors

A spec has finitely many states that can be reached, some of them initial. A **step** is a pair of states (s, t), where `step` can lead from s to t. For each state s, the pair (s, s) is a step too, even if `step` does not allow it: nothing happens, or something that the spec does not talk about.

A **behavior** is an infinite sequence of states. It begins in an initial state, and each state and the next one are a step. So a system may stop at any time, unless a property assumes that it goes on. Every finite run is the start of a behavior.

This is the meaning in TLA+, and that of TLC.

## Formulas

A formula is true or false at each place of a behavior. A property holds if it is true at the first place of every behavior. In this table, *here* is a place, and *from here on* is this place and all later ones.

| Formula | True here if |
|---|---|
| a condition on the state | It is true in the state here |
| `not(p)`, `p and q`, `p or q`, `p implies q`, `p iff q` | As usual, with p and q here |
| `if (c) p else q` | c and p are true here, or c is false and q is true |
| `S.forall(x => p)`, `S.exists(x => p)` | As usual. S must not read a variable |
| `always(p)` | p is true from here on |
| `eventually(p)` | p is true somewhere from here on |
| `p leadsTo q` | `always(p implies eventually(q))` |
| `always(A.orKeep(e))` | Each step from here on fits A, or does not change e |
| `eventually(A.mustChange(e))` | Some step from here on fits A, and changes e |
| `weakFair(A, e)` | `always(eventually(not(can) or takes))` |
| `strongFair(A, e)` | `always(eventually(can)) implies always(eventually(takes))` |

In the last two, *can* is true in a state if A **can be taken** there: there is a next state that fits A and in which e has another value. *takes* is true for a step that **takes** A: it fits A and changes e.

**An action is a relation between two states.** The step (s, t) fits A if A allows t after s. It does not matter which action of `step` led there. A can leave a variable open, and then t can have any value for it. `x' = e` says that x has the value of e in t, `any` is
an "or", `all` is an "and", and `nondet` is an "exists". `next(e)` is the value of e in t.

**Whether A can be taken is a question about A alone.** `step` need not allow it, and the state after it need not be one that can be reached. `enabled(A)` is the same without e.

**A name stands for its expression**, as in TLA+. With `temporal reach(v) = eventually(v == 3)`, the formula `reach(x + 1)` is `eventually(x + 1 == 3)`, and not a comparison with the value of x at the start. This is also so for a `val` inside a temporal definition.
Inside of a condition, a call works as in an invariant: its arguments get their values first, also those that the definition does not use. But an argument that a `next` in the definition uses gets its values, the current one and the next one, only where the definition needs them. This matters only if there is a mistake in one of them.

**e is a variable, or a tuple of variables.** A tuple can be in another one, and `Set(x)` with one variable is the same as x. e changes if one of the variables does. For a step that does not change e, the action or the condition is not looked at, so it need
not have a value there.

### What goint refuses

| Refused | Why |
|---|---|
| `orKeep` anywhere but directly under `always`, and `mustChange` anywhere but directly under `eventually` | TLA+ has no such formulas. For `always(c implies A.orKeep(e))`, write `always((c implies A).orKeep(e))` |
| `next` and actions, except inside `orKeep` and `mustChange`, and actions in `enabled` and fairness | As TLC. Such a formula could tell a step that changes nothing from no step |
| `enabled` and fairness of something that is no action for the manual of Quint, such as `a or b`, `S.exists(x => a(x))`, one with `next` or `enabled` in it, or a `temporal` definition | Write `any`, `all`, `if` and `nondet`, which say the same, and `action` in place of `temporal` |
| `enabled`, another temporal operator or a `temporal` definition in anything but a `temporal` definition | The manual of Quint says that these are for temporal formulas only |
| One of these after a `nondet`, as in `{ nondet i = S.oneOf()  enabled(a(i)) }` | The manual says that an action must follow. Write `exists` or `forall` |
| A set of several variables as e | The manual of Quint does not allow it. A step that swaps x and y does not change `Set(x, y)` |
| `weakFair(A, e)` and `strongFair(A, e)` if A leaves a variable of e open | TLC fails here, and it is most likely a mistake |
| A quantifier with a temporal formula, over a set that reads a variable | TLC fails here, and it is easy to misread: S would be the set at one place, and p about later ones |
| A property without any temporal operator, also `enabled(A)` alone | It would say something only about the first state. It is most likely meant as an invariant |
| `guarantees` | The manual of Quint describes it, but Quint does not have it either |
| A temporal formula in any other place, such as in `==` or in `orKeep` | It is a formula, and not a value |

If a condition or an action has a mistake in some state that can be reached, such as a read of a missing key, goint reports the mistake and gives no answer. Only `enabled(A)` finds none after the first way in which A is possible, as in TLC.
This counts for each **condition** alone. A condition is a part of the property without temporal operators that is as large as possible, and goint evaluates it in all states. So `m.keys().contains(0) leadsTo m.get(0) == 0` is a mistake if some state does not have the key, although the left side is false there.

## From a property to a search

Everything that follows works on formulas from conditions, `not`, `and`, `or`, `always` and `eventually`. The table above writes all others with these. A condition is about a step here, and one about a state is the same for all steps from it. At the
first place, only conditions on the state occur.

A behavior is **bad** if the property is false at its first place. goint looks for a bad behavior.

### Conditions with the same value

A property can have the same definition in several places, or a condition that is always true. This would only make more cases. So before the search, goint looks at the values that the conditions have for each step:

- A condition that is false for all steps becomes `false`, and one that is true for all steps becomes `true`.
- Of conditions that have the same value as each other for all steps, only the first one stays.

**Theorem 8.** The new property has the same value as the old one at each place of each behavior.

*Proof.* A condition at a place is about the step from there. This is one of the steps that goint has looked at, so what takes the place of the condition has the same value. The value of any other formula depends only on the values of its parts at some places. So it stays the same, too.

### Steady formulas

A formula is **steady** if it is

- true, false, `always(eventually(a))` or `eventually(always(a))`, or
- `not`, `and` or `or` of steady formulas.

**Lemma 1.** In every behavior, a steady formula is true at all places or at none.

*Proof.* Adding or removing a finite start does not change whether a is true infinitely often, or whether it is false only finitely often. The rest is by induction.

So if c is steady, `always(c)` and `eventually(c)` are the same as c. And in every behavior, either c is true everywhere, and can be replaced by true wherever it occurs, or it is false everywhere, and can be replaced by false.

### Cases

A **problem** is a list of formulas, each with the truth value that it should have. A behavior solves it if they all have these values at the first place. The first problem is that the property is false.

goint always simplifies a problem, which does not change its solutions:

- `not(a)` with a value is a with the other value. `a and b` that should be true is a and b, both of which should be true. `a or b` that should be false is a and b, both of which should be false.
- True and false disappear from `and`, `or` and `not`. `always(c)` and `eventually(c)` become c if c is steady, `always(always(a))` becomes `always(a)`, and `eventually(eventually(a))` becomes `eventually(a)`.
- `always(not(a))` becomes `not(eventually(a))`, and `eventually(not(a))` becomes `not(always(a))`. So `eventually(not(a)) or b` and `always(a) implies b` are the same formula.

Simplifying puts the known values of true and false together, and knows nothing else: `p or not(p)` stays as it is.

A problem is done if a formula cannot have its value, or should have both. These rules turn any other problem into several, so that a behavior solves it if and only if it solves one of these:

- **Either.** If `a or b` should be true, there is one problem for each part. The same goes for `a and b` that should be false, for `eventually(a or b)` that should be true, and for `always(a and b)` that should be false. The last two are `eventually(a) or eventually(b)` and `always(a) and always(b)`. So for
  `fair implies (p and q)`, there is one search for p and one for q.
- **Steady.** If a steady formula c occurs below a temporal operator, there is one problem in which c should be true and is replaced by true elsewhere, and one in which it should be false and is replaced by false. c is the largest part that is steady directly below that operator. If there is another one inside of c, that one comes first.

If a part of the `or` demands only what is in the rest of the problem already, "either" leaves one problem: the rest without the `or`, since that is true anyway.

**Only the first part counts.** A behavior for which several parts of an `or` are true solves several of these problems, and one is enough. So in "either", the problem for a part gets a **note** for each part before it: everything about behaviors for which that one is true is shown elsewhere. A note is a list of formulas with the values that make the part true.
A behavior **matters** for a problem if it is not one for which all formulas of a note have their values. A new problem keeps the notes of the one that it comes from. So a behavior solves a problem and matters for it if and only if it solves and matters for one of the new ones: with "either", this is the one for the first part that is true.

A note is not a demand, which could need more bits. It only says when a problem is done: if all formulas of a note are in the problem, with the same values, then no behavior that matters solves it. An example is an assumption that at most one process ever crashes, as `P.forall(p => P.forall(q => p != q implies always(up(p)) or always(up(q))))`.
For n processes, there are n ways to make it true, one for each process that may crash. With notes, there are n problems left at the end. Without them, there would be 2^(n-1), most of which demand more than another one.

Both rules are right for any such formula. For a steady `or` that should be true, or a steady `and` that should be false, the rule "choose" below has the same cases, so goint uses "either" there only if this saves enough bits.

Both rules together end, although simplifying can make another formula steady. To see it, say that a temporal operator is n deep if it is below n others. Take these numbers for a problem: the sum of these depths for all temporal operators in it, and the number of all operators and conditions in it. A formula that occurs twice counts twice.
"Steady" takes c from below another operator to the outside, so the first number gets smaller. "Either" keeps only a part of a formula or nothing of it, so the second one gets smaller, and the first one does not grow. Simplifying never makes one of them larger.

In the end, each formula of a problem has no temporal operator, or is steady, or begins with `always` or `eventually`. No steady formula is below a temporal operator.

### Bits

The **parts** of a problem are all formulas in it that begin with `always` or `eventually`, also those inside of others. But the two operators of a steady `always(eventually(a))` or `eventually(always(a))` are no parts, unless they also occur elsewhere. A **node** is a state with one bit for each part. A step from (s, L) to (t, M) is allowed if (s, t) is a step, and if for each part:

- `always(a)` has the bit true in L if and only if a is true here and the bit is true in M.
- `eventually(a)` has the bit true in L if and only if a is true here or the bit is true in M.

Whether a is true here follows from the conditions of the step (s, t) and the bits in L, since every temporal formula in a is a part itself.

Some bits need no place in a node. If `always(a)` should be true at the first place, it is true everywhere, and if `eventually(a)` should be false there, it is false everywhere. So such a part is **fixed**: its bit has the same value in all nodes, and only the other bits are free. Each fixed bit halves the number of nodes.

These rules alone would allow a bit that promises something forever and never delivers. So each part has a **mark**, which some steps have:

- For `eventually(a)`, the steps where a is true or the bit is false.
- For `always(a)`, the steps where a is false or the bit is true.

All allowed steps have the mark of a fixed part, so goint needs marks only for the others.

**Lemma 2.** For a behavior, let each bit be true where its part is true. Then all steps are allowed, and each of these marks occurs infinitely often.

*Proof.* The rules for the steps are the meaning of `always` and `eventually`. If the mark of `eventually(a)` occurred only finitely often, then from some place on, a would be false and `eventually(a)` true, which contradict each other. For `always(a)`, a would be
true from some place on, and `always(a)` false.

**Lemma 3.** If the steps of an infinite path of nodes are allowed and each of these marks occurs infinitely often, then every bit is true exactly where its part is true.

*Proof.* By induction, for the smaller parts first. So we can assume that a has the right value everywhere. If the bit of `eventually(a)` is true somewhere, then a is true there, or the bit is true at the next place, and so on. So a is true at some later place, or
it is false forever while the bit is true, and then the mark does not occur any more. If the bit is false, a is false there and the bit is false at the next place, and so on, so a is false forever. For `always(a)`, exchange true and false.

### The condition of a loop

For each steady formula in the problem there is another mark:

- For `always(eventually(a))`, the steps where a is true. The formula is true if and only if the mark occurs infinitely often.
- For `eventually(always(a))`, the steps where a is false. The formula is true if and only if the mark does **not** occur infinitely often.

A **start** is a node with an initial state in which the conditions and the parts of the problem have the values that they should have. What remains only says which marks occur infinitely often. So from now on, write i for "the mark i occurs infinitely often", and a steady formula is made of marks with `not`, `and` and `or`.
The **condition** φ of the problem is a list of such formulas, all of which should be true. We call them its **demands**. They are the steady formulas of the problem, with the value that they should have, and i for the mark of each part that is not fixed. The condition is the same for all starts.

A demand `a and b` is the same as the two demands a and b, `not(a and b)` is the same as `not(a) or not(b)`, and so on. So we can assume that a demand is true, false, a mark i, `not(i)`, or an `or`.

**Theorem 1.** A problem has a solution if and only if there is an infinite path of nodes from some start that meets the condition of the problem.

*Proof.* From left to right with Lemma 2, from right to left with Lemma 3.

### Conditions that never come back

These assumptions are usual for a system in which some of the processes can crash:

- `P.forall(p => always(up(p)) implies strongFair(act(p), vars))`: one that never crashes is fair.
- `P.forall(p => P.forall(q => p != q implies always(up(p)) or always(up(q))))`: at most one crashes.

Each `or` in them has a part that is not steady, so the rule "either" makes cases, and in the first example there would be 2^n problems. With `eventually(always(up(p)))` in place of `always(up(p))`, each `or` would be steady, and there would be one problem. This is another property, unless a process that has crashed stays so.

Here, a condition c is about the state: for each state, it has the same value for all steps from there. It can also be made of others, with `not`, `and` and `or`. c **never comes back** if no step leads from a state in which c is false to one in which it is true.

**Theorem 5.** At each place of each behavior:

1. If c never comes back, `always(c)` is true if and only if `eventually(always(c))` is.
2. If `not(c)` never comes back, `eventually(c)` is true if and only if `always(eventually(c))` is.
3. If neither of them ever comes back, c is true if and only if `always(eventually(c))` is.

*Proof.* If c never comes back and is false at a place, it is false at the next one, since a step leads there, and so at all later places.

1. From left to right, this is so for every c. From right to left, say that `always(c)` is true at some place from here on. If c were false somewhere from here on, it would be false at all places after that, also at some where `always(c)` is true. So c is true everywhere from here on.
2. This is 1 for `not(c)`, with `not` around both sides.
3. If c is true here, it is true at all later places, since `not(c)` never comes back. If c is false here, it is false at all later places. In both cases, both sides have the same value.

The two sides have the same value at each place of each behavior. So one can take the place of the other anywhere in the property, and the value stays the same for each behavior.

So there is one more rule for problems:

- **Settle.** Each `or` and `eventually` that should be true, and each `and` and `always` that should be false, gets a steady formula in its place, if there is one: each part of it is steady, or becomes so with Theorem 5. This leaves one problem, with the same notes.

All formulas have the same values as before, so a behavior solves the new problem and matters for it if and only if this is so for the old one. An `always(c)` that should be true and an `eventually(c)` that should be false stay as they are, since a fixed bit is better than a mark. The other two would need a free bit. With this rule, too, the rules come to an end: take the two numbers from above first for the formulas of the problem that are not steady, and then for the steady ones, and compare them in this order. With each rule, the first number that changes gets smaller. "Settle" takes something from the formulas that are not steady, and adds something only to the steady ones. "Either" and "steady" can also move something there, but nothing goes the other way, since no rule makes a formula that is not steady from a steady one.

**The order of the rules** makes no difference for the answer: they are right in any order. But the number of problems can depend on it very much, and nobody can tell the best one without trying. So the search tries more than one, and takes a quick look at the small problems first, since a violation is often in one of them. A guess must never cost an answer, so there is more than one turn, see [Turns](#turns). How it chooses is in the code of the package [search](../internal/temporal/search), and the [benchmark](../benchmark/README.md#two-versions-of-goint) compares the effects.

To see which conditions never come back, the search looks at each step of the graph. The checker does the same with code of its own, so a mistake in one of the two cannot give a wrong answer. Both do this only for the conditions in the property itself, and not for those that simplifying can make. An example is `eventually(c or always(r))`, in which `not(c)` never comes back, such as "a process has crashed, or r is true from here on". Its steady form would need `c or r` as a condition, so goint gives it a free bit or cases. `eventually(c) or eventually(always(r))` means the same, and becomes steady.

## The proof that there is no such path

Let E be a set of steps between nodes, and φ a condition. At first, E has all allowed steps between the nodes to which a path from a start leads, and φ is the condition of the problem. A path is a **witness** for φ in E if it is infinite, uses only steps in E, and φ is true for the marks that occur infinitely often on it.

Often it is enough to know which marks the steps in E have. Give each mark one of the values true, false and unknown:

- If φ has the demand i, i is true. If φ has the demand `not(i)`, i is false.
- If no step in E has the mark i, i is false. If each step has it, i is true.
- All other marks are unknown.

**E rules out φ** if a mark gets both values, or if a demand is false with these values. Here `not`, `and` and `or` are as usual where the known values decide, such as "false and unknown", which is false. Everything else is unknown.

An example is a state in which a behavior can only stay. There is only one step, so each mark is true or false, and nothing is left to show or to search. In a large graph, there can be millions of these.

A condition can have notes, too, for the same reason as a problem. Here, a note is a list of demands, and a path **matters** for a condition if there is no note of which all demands are true for it. At first, there is no note.

"E has no witness for φ that matters" can be shown with these rules:

| Rule | What is enough to show that E has no witness for φ that matters |
|---|---|
| **Marks** | E rules out φ |
| **Elsewhere** | φ has all demands of one of its notes |
| **Order** | Every node has a number, and no step in E leads to a higher one. For each number n, there are no steps in E between nodes with this number, or they have no witness for φ that matters |
| **Avoid** | H is a set of marks that is not empty. For each i in H, E rules out φ with the demand i added. The steps in E that have none of the marks in H have no witness for φ that matters |
| **Choose** | φ has the demand `a or b or …`. For each part of it, E has no witness that matters for φ with this part in place of the demand, and with a note for each part before it |

**Theorem 2.** If the rules show that E has no witness for φ that matters, then this is so. Without notes, there is no witness at all.

*Proof.* Assume that there is a witness that matters, and look at the last rule.

- *Marks:* The path has infinitely many steps, all of them in E. A mark that no step in E has does not occur infinitely often, and one that each step has does. And φ is true for the path, so a demand i or `not(i)` is. So each value above that is not unknown is the right one for this path. So no mark has both, and no demand is false.
- *Elsewhere:* All demands of φ are true for the path, and so are all those of this note. So the path does not matter.
- *Order:* The numbers on the path never go up, so from some place on they stay the same, and there are steps in E between nodes with this number. The rest of the path from there on has the same marks infinitely often, so it is a witness that matters and uses only these steps.
- *Avoid:* If a mark i in H occurred infinitely often on the path, the path would be a witness for φ with the demand i. But E rules this out, and we have just seen that there is no witness then. So none of the marks in H occurs infinitely often. There are only finitely many of them, so from some place on, none occurs at all. The rest of the path from there on uses only steps without them,
  and is a witness for φ that matters.
- *Choose:* Some part of the `or` is true for the path. Take the first one. The path is a witness for φ with this part in place of the demand, and no part before it is true, so it matters with the new notes, too.

In each case, this contradicts what the rule needs.

**Theorem 3.** For a finite E and any φ, there is a witness that is a loop, or the rules show that there is none.

*Proof.* A note only makes it easier to show something, so we can leave out all notes. By induction, first on the number of different marks that steps in E have, and then on the number of `and` and `or` in φ. Here φ has `not` only in front of marks, which does not change the number of `and` and `or`.

Let the numbers of "order" be those of the strongly connected components, in an order in which no step leads to a higher one. Take a component with at least one step in it, and let K be the steps between its nodes. We need a loop in K that is a witness, or a proof for K. If no component gives a loop, all these proofs together are a proof for E.

There is a loop through all steps of K, and exactly the marks that a step in K has occur infinitely often on it. If φ is true for these, this loop is a witness. If not, some demand of φ is false for these. These are the cases:

- The demand is false, or it is i, and no step in K has i. So K rules out φ.
- It is `not(i)`, and some step in K has i. With the demand i, i has both values, so K rules out this condition. So "avoid" can take the set with only i. The steps in K without i have fewer different marks. By induction, there is a loop among them that is a witness for φ, or a proof.
- It is `a or b or …`. Then use "choose". Each part has fewer `and` and `or` than the whole demand. By induction, there is a loop in K that is a witness for one of the new conditions, or a proof for each of them. With one of its parts, the demand is true as well, so such a loop is a witness for φ, too.

### The search

This proof is also the algorithm of the search. None of it is new. The parts with their bits are a *tableau*, as in other checkers for linear temporal logic. To look for components again without some marks is the way of Emerson and Lei. For a condition with any `and` and `or`, the search is close to the one of Baier and others in
["Generic Emptiness Check for Fun and Profit"](https://doi.org/10.1007/978-3-030-31784-3_26).

For the usual properties, there is little to choose. `weakFair` and `strongFair` need no choice, whatever their number: for `strongFair`, the demand `not(can) or takes` is only false for all marks of K if K has *can* and not *takes*, so *can* must be avoided.
For `S.forall(p => always(eventually(waits(p))) implies always(eventually(enters(p))))`, a violation needs *some* p, so there is one choice for each component, with a case for each p.

With notes, the search has less to do: it leaves out a problem or a condition that has everything in one of its notes. This does not lose a loop: for a loop that is a violation, follow the first part that is true at each `or`. This leads to a problem, and then to a condition, for which the loop matters. So it never has everything in one of its notes, and is not left out.

There can be conditions with an exponential number of choices, and no method is known that is always fast: whether there is a loop that meets such a condition is an NP-complete question. The search still ends, but maybe not in our lifetime.

A path from a start leads to each node of E, and what comes before a loop does not change which marks occur infinitely often. So with Theorem 1, a loop that is a witness gives a solution of the problem. Theorems 1 to 3 together say that the search always ends, if it reaches no limit: with a loop that solves a problem, or with a proof for each of them.

## The checks

**The checker of a proof** gets the steps between states, the values of the conditions, the property and the proof. It does not get anything else from the search. It accepts a proof only if

1. the cases are those of the rules "either" and "steady", and none is missing. For "settle", it works out by itself which conditions never come back, and what the steady formulas are. A problem is done without nodes only if a formula in it cannot have its value, or should have both, or if all formulas of a note are in it. The notes are those of the rules above,
2. each formula of a problem has no temporal operator, or is steady, or is a part. Each `always` and `eventually` that occurs somewhere in the problem is a part, too, unless this place is one of the two operators of an `always(eventually(a))` or `eventually(always(a))` that is outside of all other temporal operators. A part is fixed only if it is itself a formula of the problem,
   as an `always` that should be true, or an `eventually` that should be false,
3. each start has a number, for all ways to set the free bits,
4. each allowed step from a node with a number leads to a node with a number that is not higher, for all ways to set the free bits, and
5. for each number, the steps between its nodes have no witness for the condition of the problem.

For point 5, let K be the steps between the nodes with one number. If K is empty or rules out φ, nothing is left to show. Otherwise the proof says how to go on, and gives nothing but one of these:

- A set H of marks, and new numbers for the nodes. The checker tests that K rules out φ with the demand i, for each i in H. No step in K that has none of the marks in H may lead to a higher new number. Then point 5 must be true for each of the new numbers, with these steps.
- One of the demands, which must be an `or`. Then point 5 must be true for K with each part of it in place of this demand, but not if this condition has all demands of a part before it, or of an earlier note.

It works out the bits, the marks and the conditions by itself. A condition outside of all temporal operators must have the same value for all steps from an initial state, since the start does not know which step comes first.

**Theorem 4.** If the checker accepts, the property holds for all behaviors with these steps.

*Proof.* Assume that there is a bad behavior. It solves the first problem, which has no notes. So by 1, it also solves some case of each rule and matters for it. A problem that is done without nodes has no solution that matters, so in the end there is one with nodes. Its notes are not used any more. By 2, start and condition are defined for it. By Theorem 1, there is an infinite path of nodes from a start that meets the condition, and the bits of the fixed parts have their values
everywhere. By 3 and 4, all nodes of the path have numbers. So let E be the allowed steps between nodes with a number. Points 4 and 5 are what "order" needs for E, and point 5 follows from the rules for it. So by Theorem 2, there is no such path.

**The checker of a loop** gets a path of states, the place to which it goes back, and the property. The first state must be an initial one, and each state and the next one must be a step, also from the last state back. Then it works out for each place whether each formula is true there, from the table at the top and without bits or marks. goint reports a violation only if the property is false at the first place.

**That no step is missing** follows from how the steps are found: goint runs `step` again in every state, and each state that it leads to must be one of the known ones. It runs `init` again, too, and each state from there must be a known initial one. So the known states are all that can be reached.

What has to be trusted is therefore:

- that `step`, the conditions and the actions of fairness are evaluated correctly,
- that a property in Quint becomes the right formula, and
- the two checkers, what puts [conditions with the same value](#conditions-with-the-same-value) together, and the few lines that give the property and each answer to one of the checkers. Nearly all of this is in the package `temporal` of goint. The search is not in it.

The first two are compared with a second implementation that reads the source, and with TLC. TLC has no answer for some formulas that goint accepts, such as `eventually(A.mustChange(e))` without an `always` around it. Only the second implementation looks at these. The checker of a proof and what puts conditions together are compared with programs for which [Lean has checked Theorems 4 and 8](../proofs/README.md). A loop has to go through its checker with the old property, too.

The checker gets a proof piece by piece while the search goes on, and each piece can be forgotten after that. The checker itself remembers only what is still to be shown: some conditions, which nodes they are about, and the formulas in them.

## Turns

The search takes shortcuts that nobody has proved. For example, it guesses the better order of the rules, and it skips most cases of a problem that is too large, to come to the next goal. These cannot make an answer wrong, since the checkers look at each one. But they can use up a limit, or skip the only case with a solution. Then there would be no answer, although there could be one.

So there is more than one way to search. Some of them guess, some do not, and some skip nothing. The code of the package [search](../internal/temporal/search/ways.go) has the list. Each way gets turns. Nobody can tell before which one has an answer, or how long it takes. So there are rounds, with more and more work for each turn. A way that comes to a limit is out. The first one that is not out gets the most work, and each other one a fixed part of this. The first one does not begin again in each round, but pauses while the others have their turns. All other turns are from the start. goint gives up when all of them are out.

**Theorem 6.** If one of these ways alone has an answer within the limits, goint has the same answer. The work until then is at most a constant, or a constant times the work of the fastest way that has one, whatever the others do. Work is what goint counts, and not time.

*Proof.* A turn gets nothing but the graph, the property and the limits. No turn changes these, and no turn sees what another one has done. So in a round with enough work for it, each way does the same as it does alone.

Let k be the number of ways and w the work of the fastest way that has an answer. In the first round, a turn can do at most the work b. In each later round, this is at least twice and at most r times as much as in the one before. Each turn can do at least a part 1/s of it. No limit takes the fastest way out. So goint has an answer at the latest in the first round in which each turn can do w. In this round, a turn can do at most max(b, rsw). The rounds before it have at most as much together. So all of them need at most 2 · k · max(b, rsw).

The first way does the same with its pauses as it does in one long turn. What it does depends on the graph, the property, the limits, and whether it may go on. The turns in a pause change none of these. So it has done as much after a round as in a turn from the start with all the work until then, and the proof above counts it like that.

But it holds its memory in a pause. So if the memory is not enough for the turn of another way, this says nothing about that way, and it is not out. Then goint begins this round again and does without pauses from there on. This happens at most once each time goint decides the property, so it at most doubles the work. If the memory is not enough for the first way itself, no other one is active, and this is the limit that it has alone.

Each answer has gone through a checker. So by Theorem 4 and the checker of a loop, it is right, and all ways with an answer have the same one.

A turn that would only repeat another one is left out. The ways differ in two settings: the order of the rules, and whether the search skips anything. The search notes when it comes to a place where a setting makes a difference. Only the first way has a quick look before the search. This leaves nothing behind but what it has found out about the graph, and the search also notes when it comes to a place where that makes a difference.

**Theorem 7.** Let a turn of one way end without a violation, and let another way, which is not the first one, differ from it only in what the search has not noted. If the turn came to a limit of the search, the other way alone comes to the same one. If it used up its work, and it is not one of the first way, the other one uses up the same work, too.

*Proof.* Compare the searches of both ways step by step, that of the first way after its quick look. At the start, both have the same problem and the same limits. What a step does depends only on the state of the search, the graph and the limits, on the settings, and after a quick look on what that has found out. The search notes each place at which one of the last two makes a difference, before it goes on, with one exception: if the quick look has gone through the graph, the search does not have to, and it does not note this. There was no such place, or only for something in which the two do not differ. So by induction, each step does the same in both, and they end in the same way. The other way has no quick look, so it can need more work than the first way did, but it comes to the same end when it can do enough. Between two ways without a quick look, there is no exception, and the work is the same, too.

So a way that would come to the same limit is out without a turn. A way that would use up its work in the same way waits for the next round. This takes no answer away: the first kind has none, and the second one would have none in this round. So Theorem 6 still holds. A turn that ended because of the limit for the memory says nothing about any other way, since that limit is not one of the search.

Some notes:

- **The behavior can differ:** two ways can show different behaviors for the same violation. The clock is of no matter for this, since goint counts the work. But the limit for the memory, which is 4 GB without `--max-memory`, can take one way out by chance, and then another one answers.
- **A mistake ends all turns.** If a checker refuses what a way has found, this is a bug of goint. Then goint reports it, and does not ask the other ways.
- **The limit for the memory** takes out only the way that comes to it, and none if another one is in a pause. If no way has an answer, the property stays open, and goint goes on with the next one. In `goint check`, models that run at the same time share the memory. If it is not enough for one of them, goint checks this one again alone, and only then it tries the other ways.
- **It can take long until goint says that a property is too large,** since all ways have to come to a limit first, except those that would only repeat another one.

## Limits

| Limit | Why |
|---|---|
| 1,000 elements in a `forall` or `exists` over temporal formulas, and 10,000 elements and conditions in the whole property | The formula is written out for each element |
| 10,000 problems | The rules "either" and "steady" can multiply them. A problem that is done at once does not count, but one that "either" or "steady" turns into others does. This is for the whole property |
| 16 free bits | Each of them doubles the number of nodes |
| 2^31 nodes | A node has a number of 32 bits |
| 2^26 different steps, times the number of ways to set the free bits. With 1000 marks, a quarter of this | There is a table of them with their marks. This is its size in memory |

A property that needs more is an error, and gets no answer. There is one exception: if only the question whether [the fairness can be kept](#fairness-that-cannot-be-kept) is too large, the answer stays, with a warning. But if one of its problems is too large and another one has a solution, goint reports this violation if one of its [ways to search](#turns) comes to it. Otherwise, the answer is an error as well.

- **Name each goal alone:** `fair implies p` and `fair implies q` in place of `fair implies (p and q)`. Together they can be too large, although each of them alone is not.
- **Avoid long chains of definitions that use the one before twice.** Outside of a condition, a name stands for its expression, so goint writes it out, and the size doubles with each of them, as in `{ val a = x + x  val b = a + a  val c = b + b  always(c >= 0) }`. More than about 20 are too much. The same goes for definitions with both parameters and a `next`. With one of these, only the time doubles, and from much less. Inside of a condition, a `val` has a value, and nothing doubles.

**Memory.** goint checks that a large block still fits into `--max-memory` before it asks the system for it. If it does not, the turn ends, see [Turns](#turns). If only the question is left whether the fairness can be kept, the property holds, with a warning that names the limit.

**Fairness and `leadsTo`.** The number of marks has no limit of its own: `weakFair` needs one, and `strongFair` two, so there can be hundreds of actions that are fair. An assumed `p leadsTo q` needs one free bit in every problem.
What must hold needs its bits, too, but only in its own problem: none for `always(eventually(q))`, one for `always(p)`, and two for another `p leadsTo q`. So 16, 15 or 14 assumed `leadsTo` are the limit, or fewer if there are many states or many different steps.

**A fairness under a condition**, as in `P.forall(p => always(up(p)) implies weakFair(act(p), vars))`, needs only marks if the condition is an `always(c)` like this one, and [c never comes back](#conditions-that-never-come-back). Otherwise, each process doubles the number of problems, and 13 are too many. The same goes for a condition that can have no steady form, as in `P.forall(p => always(up(p)) implies always(not(late(p))))`.
If an assumption says that at most one process or a few of them can crash, there are only as many problems as there are ways to crash.

## Fairness that cannot be kept

With `fair implies p`, a behavior that is not fair says nothing about p. If the system can get into a state after which no behavior is fair, everything that leads through this state is not checked. In the worst case, no behavior is fair at all.

So goint looks at the `weakFair` and `strongFair` that the property assumes: those that are the left side of an `implies` or a `leadsTo`, or a part of an `and` or a `forall` there. It does not look at one in an `or`, an `exists`, an `if`, an `iff` or another `implies` on that side. If the right side is an `implies`, too, its left side counts as well.
It warns if there is a state that can be reached and from which no path meets them all. If `step` allows everything that the actions of the fairness allow, this cannot happen: a behavior can always go on, and take each of them in turn whenever this is possible. So the warning means that an action of the fairness does something that `step` does not.

The search for such a state is that of Theorem 3. It does not stop at the first component with a witness, and collects the states of all of them. A state is fine if a path leads from it to one of these. If one is left, goint asks once more whether a behavior from there can be fair, this time with a proof. So **a warning is always right**. But nothing checks that a warning
is not missing, since it never changes an answer. If this search is too large, goint says in a warning that it does not know.
