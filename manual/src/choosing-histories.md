# How goint chooses histories

This page has the exact rules. [Working with histories](histories.md) explains the idea, and what to do in practice.
The choice depends only on the spec, and is the same on every computer.

## What a step is

The test must repeat each step, so the histories say what it was: the name of the action, and its data. In this spec, the actions are `send` and `enter`, and `enter` has the data `what`:

```quint
action step = any {
  send,
  nondet what = Set("last", "old", "guess").oneOf()
  enter(what),
}
```

**The action** is the first `action` that the chosen alternative of the innermost `any` calls.

- If the alternative calls none, it is the action around the `any`.
- If there is no `any`, it is the first action that `step` calls.
- If there is none at all, the name is `step`, or `historyStep` if goint takes that.
- A definition with another word, such as `def`, gives a step no name. Neither does a condition in an `if` or a `val`.
- If an action gets another one as an argument, as `send` in `tick(send)`, the one in the argument counts.

**Its data** are its arguments, and the choices with `nondet` that it makes itself.

- These arguments are not in the data: one without a name, `_`; an operator; an action; a variable that the action assigns to.
- An argument that JSON cannot hold, such as the set `Nat`, is an error. Call the parameter `_` to leave it out.
- Two values with the same name in one step are an error.

**Give each alternative an action of its own.** A test cannot tell two steps with the same name and data apart. If they lead from one state to different ones, goint says so.

**The names are a part of the test.** If you rename an action, a parameter or a choice, the test must change, too.

## Which steps they have

goint takes each state apart into **facts**, such as `sold = 1` and `page.get("ann") = Paying`. The data of an action are facts, too. Together, the histories have, wherever the spec allows such a step:

1. each fact with each action
2. **each pair of facts with each action**
3. a step that notices each [mutant](mutants.md) of the modules that the histories use: with the mutant, this step leads to another state, has another answer, or is not there, or the code need not refuse it any more

Many mutants only allow more than the design, such as one that takes a check away. Only a call that the code must refuse can notice these. So put a [`//goint:refuses`](#refusals-and-answers) above the check. goint lists the mutants that no step can notice in a note.

The mutants are a part of what a file depends on. If you change one, run `goint generate` again.

These are the facts:

| Part of the state | Facts |
|---|---|
| A field, an entry of a map, a place in a list or a tuple | Those of its value |
| A variant | Which one it is, and those of its value |
| A set | Its size, and each element as a whole |
| A list, a map | Its size, and each key of a map |
| [The reasons](#refusals-and-answers) to refuse a call | How many there are, also if there is none, and each reason. Only for a spec that has such reasons |
| The answer of a step | Those of its value |

They are about the state before the step. But if no step reads a variable, such as a count that only an invariant looks at, they are about its value after the step.

goint chooses the histories like this:

1. **It goes to what is new.** For each fact, pair or mutant, it looks for the nearest step that has it. Of these steps, it takes the nearest one that has something new, and a shortest way to it.
   If there are several shortest ways, the choice looks like chance, but is always the same for a step. So the histories come to the same state on different ways, and code can remember more about the way than the spec does.
2. **It goes on.** While a next step has something new, too, the history goes on with the one that has the most of it. So a history can be long.
3. **It leaves out** the histories that add nothing.
   Then it does all this once more, but begins with the farthest one of these steps. It takes the choice with fewer steps.
4. **It looks at what the last step has done.** Code can break something inside of it in one step, and only a later step shows that. So goint adds up to three more steps to each of the other histories, if [the limit](#the-limit) has room for them.
   The first two change a variable that some step reads. Each time, goint takes the action with the data that the histories have the least.

The short histories come first, so that the first one that fails is easy to read.

## Refusals and answers

[Working with histories](histories.md#what-the-code-must-refuse) introduces these comments. Only histories use them. Each needs a line of its own.

**`//goint:refuses REASON`** stands above a condition in the `all { ... }` of an action. If the condition is false, the code must refuse the call.

- The histories have a call that the code must refuse if a condition with this comment is false, and all others without it are true. The step changes nothing.
- A call is refused only if nothing allows it. If the action has an `any`, and one of its alternatives allows the call, the step is that alternative.
- A step has all reasons: of each false condition with the comment, and of each alternative that refuses the call. They have no order.
- Without a text, the reason is the condition itself. A text has no `"` and no `//` in it. Spaces do not matter.
- What has the comment is only a condition, also if it is written as an `action`. So it does not give the step its name.
- If the condition is in an action that another one calls, the whole step is refused. So the comment can be at one place for several actions.
- goint looks at the conditions in their order. After a false one with the comment, a mistake such as a missing key is none, since the code need not come so far. goint goes on without what has no value:
  - A condition with a mistake in it forbids nothing, and is no reason. All others count as always.
  - If the condition of an `if` has a mistake, both sides count.
  - If a `nondet` has nothing to choose from, the call lacks this choice. For example, a library without books must refuse to lend one, and there is no book to name.
    If one of the alternatives allows a call with the same data and some choice, the step is that one.
  - If an argument of the action has a mistake, there is no such call, since a test could not make it.
- After a false one with the comment, goint still looks at all choices that follow. So a call that the code must refuse costs about as much time as one that it allows.
- If the spec has such a comment, goint lists all conditions in the steps that have none, and each comment in them that refuses no call. It says nothing about an action that no step uses. For example, a condition can always be true, or stand in an `all { ... }` that is only a value, such as in a `def`.
- The comment must not stand above an assignment, or above a part of an `and` or `or`.

**`//goint:answer EXPRESSION`** stands above what an action does, such as an `all { ... }`. The value is what the code must answer.

- It is a value in the state before the step. It can have all names that are known at this place, such as parameters and a `val` above it.
- goint evaluates it only if the spec allows the step. A condition after the action counts, too. A refused step has no answer.
- A step can have only one answer. Different alternatives of an `any` or an `if` can each have one.
- It is on one line, and has no comment in it.

A comment in a wrong place is an error, also for `goint check` and `goint typecheck`.
Some mistakes show only when goint makes histories: wrong types or names in an answer, a `//goint:refuses` above an assignment, and a `//goint:answer` above something that only has conditions.
A module with a [variable `kind`](#with-a-variable-kind) cannot have these comments.
goint uses names such as `goint_r1` and `goint_a1` for them inside, so no spec can have such a name.

## The limit

All histories of a module together have at most 100,000 steps, or as many as `maxSteps` in [`goint.yaml`](goint-yaml.md#test-data) or `MaxSteps` in `mbt.Spec` says.
[When the histories get too long](histories.md#when-the-histories-get-too-long) says what you can do if that is not enough. These are the rules:

- goint takes the steps with each fact and those that notice a mutant first, and then fills the rest with pairs from all parts of the model. A history for these goes on for at most 100 steps.
- If there is no room for each fact and each mutant once, it is an error.
- If pairs are missing and nobody has set a limit, `goint generate` warns, and a test with `mbt.Spec` fails.
- With a limit of yours, there is no warning, and no test fails. goint still says how much is missing. For a test in Go, that is in its log (`go test -v`).
- The message has the number of steps for all pairs. It has no room for the extra steps of rule 4. goint looks for it up to 2,000,000 steps, or up to 20 times a larger limit, and then gives up.

## If the model is too large

goint must visit every state to know which pairs of facts there are. If a model has too many states for that, or the choice needs more memory than there is, `goint generate` uses random runs instead, and warns. With `mbt.Spec`, the test fails until you set `MaxStates`.
[When the model is too large](histories.md#when-the-model-is-too-large) shows the message, and says what you can do.

It chooses them like this:

1. It makes 10 random runs.
   - Each step is one of those that are possible in the state, all with the same chance. But if the code must refuse some of them, and others not, one step of four is a refusal. Otherwise, a model with a hundred wrong calls for each right one would come nowhere.
   - A run takes a step that changes nothing, such as a call that the code refuses, only once from the same state.
   - It ends after 100 steps, or when no other step is left.
2. It keeps one of the 10: the one that notices the most mutants that no run before it has noticed. Of several, it is the one with the most new pairs of facts for each of its steps, and then the longest one. It never keeps the same run twice.
3. It does this again until the histories have 40,000 steps, or `maxSteps`. The last run ends there. It also stops when 1,000 runs in a row are all in the histories already.

The choice depends only on the spec, too, and has no seed. But whether a model fits into the memory can depend on the computer. So set `maxStates` for such a model, in [`goint.yaml`](goint-yaml.md#test-data) or as `MaxStates` in `mbt.Spec`:

```yaml
testdata:
  - module: large_histories
    histories: true
    maxStates: 1000000
    out: raft/testdata/large.json
```

If the model has more states than that, goint uses random runs. This also saves the time to search up to the limit of the memory.

- **A pair of facts that is missing is not reported.** goint does not know which ones there are.
- **goint checks the invariants only in the states of its random runs**, also of those that it does not keep. Check the model with `goint verify` or `goint run`.
  If goint meets a false invariant while it searches up to `maxStates`, that is an error, too. Which states of the last level it still looks at depends on chance.
- **Mutants that no kept run notices are in a note**, and so are actions and reasons to refuse that no history has. All steps have the same chance, so an action without a choice is rare beside one with a thousand.
- **It can take minutes.** Each step looks at all that are possible next. With thousands of them, or values with hundreds of parts, choose a smaller `maxSteps`.
- **More steps find more.** 40,000 is a default, and not a number that is right for every model.
- **Test a small model, too**, with a second entry. Its histories have every pair of facts, and the large one has situations that need more of everything.
- A module with a [variable `kind`](#with-a-variable-kind) has no random runs. If it is too large, that is an error.

## What they do not promise

- A mistake that needs three circumstances at once can stay hidden.
- So can one whose damage shows only after more than three other steps, or only if the same step comes twice in a row.
- They have no call that the spec leaves out. So let it say [what the code must refuse](histories.md#what-the-code-must-refuse).
- That an element is *not* in a set is no fact.
- They do not have every way to a state. Code that remembers more than the spec can go wrong on another one.

## Why these steps

Many mistakes in code need two circumstances at once: the show is sold out, and somebody pays. Each of them alone works, so a test that tries them one after another passes.
A model has far too many states to try each of them, but the pairs of facts need far fewer steps, since one step has many pairs at the same time.

- **goint looks at every state first, and then chooses.** So it knows which pairs the spec allows, and can say that none is missing. A random run cannot.
- **A history goes on while there is something new.** The way to a rare state is long. So a history that is already there tries what else is new, and the next one need not go the same way again.
- **It does not stop at the interesting step.** If that step breaks something inside of the code, its own answer can still be right. The steps after it show the damage.

**We measured this** with models of others and real code: the Raft library of etcd, the transactions of TiKV, the consumer groups of Kafka, and MongoDB's model of its storage with a small storage of our own.
For example, of 40 planted mistakes in the storage, the histories of goint found 37, and random runs with as many steps 23 to 26. In Raft and TiKV, random runs are about as good if they have as many steps. Nobody knows beforehand which kind a model is.
If a model is too large to visit, the choice from random runs found as many mistakes as other random runs, or more: with five Raft servers, 39 of 40, and not 33 to 35.
[All figures](https://github.com/ymmt2005/goint/tree/main/oss), and how we got them, are in the repository.

## With a variable `kind`

If the module has a variable with the name `kind`, you choose the steps yourself, as in older versions of goint. Then the histories only have every value that `kind` gets in some state, and each step has only the state after it.
So a second variable, often `did`, must tell the test what to do. There is no limit on the steps, and `maxSteps` is an error.

**We do not recommend this.** If `kind` lacks something that matters, some steps are never tried, and nothing says so. For example, with only the name of the action in `kind`, an entry of a code comes once, and not
after each number of wrong entries. A server that locks a code too late then passes.

To change such a module, delete `kind` and `did`, and take the action and its data from the step.

This is the rule for `kind`:

1. A history starts in the initial state.
2. It goes on to the nearest state with a value of `kind` that no history has yet, again and again, until it can reach none.
3. If a state with a new value can still be reached from the initial state, another history starts.
