# Temporal properties: what they mean, and why the answers are right

A checker that says `[ok]` by mistake is worse than none, and for a temporal property such a mistake is easy to make and hard to see. This document says what a property means, how goint decides it, and why the decision is right.
`goint verify --temporal` and the key `temporal` of a `goint.yaml` check temporal properties. [The manual](https://ymmt2005.github.io/goint/temporal.html) shows how to use them.

**The idea:** the search returns a loop that breaks the property, or a proof that there is none. Separate code checks either of them on every run. So the search can be fast and complicated, and only the small checks have to be right.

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

If a condition or an action has a mistake in some state that can be reached, such as a read of a missing key, goint reports the mistake and gives no answer.
There is one exception: `enabled(A)` ends with the first way in which A is possible, as in TLC, and so finds no mistake in a later one. In `orKeep` and `mustChange`, this is only so for the parts of an `any`, and not for the elements of a `nondet`: A is a condition there, and a `nondet` in it is an `exists`, which looks at all elements like everywhere in goint. The action of a fairness is not evaluated like this, since goint needs all of its ways.
This counts for each **condition** alone. A condition is a part of the property without temporal operators that is as large as possible, and goint evaluates it in all states. So `m.keys().contains(0) leadsTo m.get(0) == 0` is a mistake if some state does not have the key, although the left side is false there.

## From a property to a search

Everything that follows works on formulas from conditions, `not`, `and`, `or`, `always` and `eventually`. The table above writes all others with these. A condition is about a step here, and one about a state is the same for all steps from it. At the
first place, only conditions on the state occur.

A behavior is **bad** if the property is false at its first place. goint looks for a bad behavior.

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
For this, goint begins with the `or` that has the fewest parts left, without those that cannot be true: the rest of the problem demands the opposite, or already has everything else in a note. Otherwise, the number would depend even more on how somebody writes the assumptions.

Both rules are right for any such formula. goint uses "either" only where a formula has a temporal operator and is not steady, and in `eventually(a or b)` and `always(a and b)`, a or b has one. Otherwise, one bit is enough for all parts.

For a steady `or` that should be true, or a steady `and` that should be false, "either" is right as well, but most often it is not necessary: the rule "choose" below has the same cases, and does the work before them only once. goint uses "either" only in these cases:

- All cases together have fewer nodes than one problem, since each case needs fewer bits. (The next section says what these are.) An example is `S.forall(p => eventually(always(asks(p) implies eventually(gets(p)))))`, in which each p has a bit of its own.
- The problem needs more bits than there can be, and there is a case that needs fewer. Then goint first counts the problems that come from it, which usually takes far less time than to solve them. If this is more than the limit, the problem is too large, and goint looks only for a violation in some of its cases.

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

goint uses it last, when "either" has nothing to do but for such formulas, and before "steady". A formula with only one case left, or none, gets "either" all the same, since this makes the problem smaller and can decide others. If nothing in the problem would change, goint does not use the rule. It is tempting to do it first, but the cases of one formula often decide others. An example is "at most one crashes" together with `always(up(p)) implies always(not(late(p)))` for each process, if a process can be late again and again. The second assumption needs cases. In the case in which one process crashes, the first assumption says that all others are up,
so only a few cases are left. If `eventually(always(up(p)))` stood in the first assumption from the start, nothing would connect the two, and there would be 2^n problems.

But sometimes the cases of a formula with a steady form decide many others. An example is that all processes crash or none does, together with `always(not(late(p))) or always(eventually(gets(p)))` for each process that stays up. Then it is better to begin with the first one.
Nobody can tell without trying. So if the two orders begin with different formulas, goint tries both of them with the same budget, and doubles it until one of them can do with it. The budget is for work, and not for the number of problems, since a few problems with very many nodes can take longer than thousands of small ones. An attempt first only splits the problems and adds up their nodes, which takes far less time than to solve them.
Then goint looks for a solution, too: one of the first problems can have one, however many or large the others are. If "settle" alone leaves problems that are small enough, goint does not try anything else. The checker does not care: the rules are right in any order.

Before all of this, goint takes a quick look at the small problems, with both orders and with small budgets that do not depend on the model. A violation is often in one of them, but a proof has to go through all problems, so the best order for a proof can put a very large one first. The quick look skips each problem that needs more than 1/32 of the budget. It only looks for a violation. If it finds none, the search goes on as described above.

Each change of these rules makes some properties faster and others slower. So `TestBalance` in [internal/temporal/search](../internal/temporal/search) has the work for a sample of combinations of assumptions and goals, and `go run ./benchmark -against` [compares the times](../benchmark/README.md#two-versions-of-goint).

To see which conditions never come back, the search looks at each step of the graph once for every 64 conditions, when each formula with cases has two or more of them left, or when more than one formula needs a free bit that a steady one would save. The checker does the same with code of its own at the first "settle" of a proof, so a mistake in one of the two cannot give a wrong answer. Both do this only for the conditions in the property itself, and not for those that simplifying can make. An example is `eventually(c or always(r))`, in which `not(c)` never comes back, such as "a process has crashed, or r is true from here on". Its steady form would need `c or r` as a condition, so goint gives it a free bit or cases. `eventually(c) or eventually(always(r))` means the same, and becomes steady.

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

The search does a little more than the proof needs, to save work. It takes *all* marks i into H that some step in K has, and for which K rules out φ with the demand i. So each "avoid" still leaves fewer different marks. Only if there is no such i, it uses "choose". For the usual properties, there is little to choose:

- With `weakFair`, a mark is demanded. If no step in K has it, K rules out φ at once.
- With `strongFair`, the demand is `not(can) or takes`. It is false for all marks of K only if K has *can* and not *takes*. So *takes* is false, and *can* must be avoided. No choice is necessary, whatever the number of these. The same is true if `always(eventually(a)) iff always(eventually(b))` is assumed.
- For `S.forall(p => always(eventually(waits(p))) implies always(eventually(enters(p))))`, a violation needs *some* p. So this is one choice for each component, with a case for each p. In each case, *enters* must be avoided, and *waits* must stay.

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
- the two checkers, and the few lines that give each answer to one of the checkers. They are the package `temporal` of goint. The search is not in it.

The first two are compared with a second implementation that reads the source, and with TLC. TLC has no answer for some formulas that goint accepts, such as `eventually(A.mustChange(e))` without an `always` around it. Only the second implementation looks at these.

The checker gets a proof piece by piece while the search goes on, and each piece can be forgotten after that. The checker itself remembers only what is still to be shown: some conditions, which nodes they are about, and the formulas in them.

## Limits

| Limit | Why |
|---|---|
| 1,000 elements in a `forall` or `exists` over temporal formulas, and 10,000 elements and conditions in the whole property | The formula is written out for each element |
| 10,000 problems | The rules "either" and "steady" can multiply them. A problem that is done at once does not count, but one that "either" or "steady" turns into others does. "Settle" only writes a problem in another way, so it does not count. This is for the whole property: if one part of `p and q` needs them all, goint does not come to the other one. So name them as two properties |
| 16 free bits | Each of them doubles the number of nodes |
| 2^31 nodes | A node has a number of 32 bits |
| 2^26 different steps, times the number of ways to set the free bits. With 1000 marks, a quarter of this | There is a table of them with their marks. This is its size in memory |

A property that needs more is an error, and gets no answer. There is one exception: if only the question whether [the fairness can be kept](#fairness-that-cannot-be-kept) is too large, the answer stays, with a warning. But if one of its problems is too large and another one has a solution, goint often reports this violation. Not always, since it does not try all cases of a problem that is too large. Then the answer is an error as well.

These parts of the limits are not as good as they could be:

- goint takes a problem apart if it has too many free bits, but not if its table is too large. With a dozen assumed `leadsTo` and thousands of different steps, it can help to write several properties with one goal each.
- goint takes one order of the cases for all goals of a property that it splits after it has chosen. If one goal needs the other order, the property can be too large, although each goal alone is not. So name them as two properties.
- Outside of a condition, a name stands for its expression, so goint writes it out. If each definition of a chain uses the one before twice, this doubles with each of them, as in `{ val a = x + x  val b = a + a  val c = b + b  always(c >= 0) }`. More than about 20 of them are too much. Inside of the condition, as in `always({ val a = x + x  val b = a + a  b >= 0 })`, a `val` has a value, and nothing doubles. This is also so for definitions of the module, if they have no parameters and no `next` in them. With parameters or a `next`, the time still doubles, but from much less: a chain of 19 takes 8 ms, and one of 40 would take hours.
- Each call of a definition that has both parameters and a `next` is written out as well. So a chain of these is as bad as one outside of a condition: 19 of them take 0.9 s and 380 MB.
- The checker keeps two sets of marks for each number that nodes with different steps share. With many fair actions and about ten or more assumed `leadsTo`, this is most of the memory. `--max-memory` counts it as well.

**Memory.** Some of the tables are one block for all nodes. Before goint asks the system for a large block, it checks that the block still fits into `--max-memory`, and stops at this limit otherwise. All answers up to then stay, also one that goint has found and checked but not yet shown: what shows it, such as the trace, can need more memory than the limit. If a property is already proved, and only the question is left whether the fairness can be kept, it holds, with a warning that names the limit. The memory for this question is free again then, so goint goes on with the next property.

The number of marks has no limit of its own: `weakFair` needs one, and `strongFair` two, so there can be hundreds of actions that are fair. If `p leadsTo q` is assumed, it needs one free bit in every problem. So each such assumption doubles the number of nodes.
What must hold needs its bits, too, but only in its own problem: none for `always(eventually(q))`, one for `always(p)`, and two for another `p leadsTo q`. So 16, 15 or 14 of them are the limit, or fewer if there are many states or many different steps.

**A fairness under a condition**, as in `P.forall(p => always(up(p)) implies weakFair(act(p), vars))`, needs only marks if the condition is an `always(c)` like this one, and [c never comes back](#conditions-that-never-come-back). With `c` alone, `c and always(c)`, or `always(not(c) or …)`, there are cases for each process. If a process that has crashed can come back, each process doubles the number of problems, and needs a free bit in the largest of them. 13 of them are too many problems, and if there are many states, the memory ends before that. If at most one process or a few of them can crash, and an assumption says so, there are only as many problems as there are ways to crash. The same goes for a condition that can have no steady form, as in `P.forall(p => always(up(p)) implies always(not(late(p))))`.

### Many marks

With many fair actions, almost every step has another set of marks, and there can be more sets than states. goint keeps a bit for each mark all the same: in the model `grid` of the [benchmark](../benchmark) with 2 processes and 250 places, there are 63,500 different sets with 502 marks, and they
take 4 of the 417 MB that goint needs. We have tried to keep only the unusual marks, to keep each different word once, a succinct form, and a Bloom filter in front. None was faster, and there is little memory to save. These things matter more:

- A search does not look at the sets of each step, but at the number of the set. Each set remembers the last answer.
- goint works out the marks of 64 different steps at once, with a word for each formula.
- For the rule "avoid", the search and the checker ask for each mark whether the steps rule out the condition with this mark. They look only at the demands that contain the mark, since nothing else can change. With `strongFair` for n actions, this is one demand, and not n of them. They begin with the small ones, since a single one can be enough for the answer. If many demands share a large part, the search asks the whole condition in place of the last ones, since it has this part only once.

## Fairness that cannot be kept

With `fair implies p`, a behavior that is not fair says nothing about p. If the system can get into a state after which no behavior is fair, everything that leads through this state is not checked. In the worst case, no behavior is fair at all.

So goint looks at the `weakFair` and `strongFair` that the property assumes: those that are the left side of an `implies` or a `leadsTo`, or a part of an `and` or a `forall` there. It does not look at one in an `or`, an `exists`, an `if`, an `iff` or another `implies` on that side. If the right side is an `implies`, too, its left side counts as well.
It warns if there is a state that can be reached and from which no path meets them all. If `step` allows everything that the actions of the fairness allow, this cannot happen: a behavior can always go on, and take each of them in turn whenever this is possible. So the warning means that an action of the fairness does something that `step` does not.

The search for such a state is that of Theorem 3. It does not stop at the first component with a witness, and collects the states of all of them. A state is fine if a path leads from it to one of these. If one is left, goint asks once more whether a behavior from there can be fair, this time with a proof. So **a warning is always right**. But nothing checks that a warning
is not missing, since it never changes an answer. If this search is too large, goint says in a warning that it does not know.
