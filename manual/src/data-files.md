# Data files

This page has the exact rules for the test data that a spec gives. [Testing Go code against a spec](go.md) and [Testing code in other languages](other-languages.md) introduce it with an example.

These are the kinds:

| | What it is | What it is for |
|---|---|---|
| **Cases** | Inputs with their answers | Code that decides something. The test asks the code for each input, and compares the answer |
| **Histories** | Runs of the spec, with the state after each step | Rules that hold across several steps. The test makes each step happen in the code, and compares the code with the state |

`goint generate` writes them as JSON. For tests in Go, there is also the package [mbt](https://pkg.go.dev/github.com/ymmt2005/goint/mbt), which reads these files or the spec itself, and has rules of its own. [examples/login](https://github.com/ymmt2005/goint/tree/main/examples/login) has both kinds, with a
small server and its tests.

## What a module provides

**Cases:** a definition `pure val cases`. Its value is usually a table, such as a set of records:

```quint
pure val cases = tuples(Set(Open, Used), Set(true, false)).map(((s, right)) => { state: s, right: right, want: decide(s, right) })
```

A set, a list and a map are tables, and each element or entry is a case. Several tables can stand side by side in a record, also with values that are no tables, such as a limit that the code has,
too. No table may be empty, since a test would then test nothing, and nobody would notice. In a case, everything is allowed: an empty set can be an answer.

**Histories:** the actions `init` and `step`. The histories are then runs of the design itself. `init` must allow exactly one state.
If a test needs others than the design, define `historyInit` and `historyStep`. If one of these is there, goint takes them, and needs both.

goint visits every state, and checks the invariants of the module on the way. If one is false, there are no histories. An invariant that an import hides or gives a prefix, as in
`import design as d`, is not checked, and `goint generate` names it. A model in `goint.yaml` should check it. The limits are those of `goint verify`, and that on the memory
also covers the histories themselves.

## Histories

### What a step is

The test must repeat each step, so the histories say what it was:

- **The action** is the first `action` that the chosen alternative of the innermost `any` calls. If that calls none, it is the action around the `any`. If there is no `any`, it is the first one that `step` calls. If there is none at all, the name is `step`, or `historyStep` if goint takes that.
- **Its data** are its arguments, and the choices with `nondet` that it makes itself.

A definition with another word, such as `def`, gives a step no name, and neither does a condition in an `if` or a `val`. If an action gets another one as an argument, as `send` in `tick(send)` or `pay` in `logged(pay, 3)`, the one in the argument counts.

These arguments are not in the data: one without a name, `_`; an operator; an action; a variable that the action assigns to. An argument that JSON cannot hold, such as the set `Nat`, is an error. Call the parameter `_` to leave it out.

In this step, the actions are `send` and `enter`, and `enter` has the data `what`:

```quint
action step = any {
  send,
  nondet what = Set("last", "old", "guess").oneOf()
  enter(what),
}
```

- Give each alternative an action of its own. A test cannot tell two steps with the same name and data apart. If they lead from one state to different ones, goint says so.
- The names of the actions, of their parameters and of the choices are a part of the test. If you rename one, the test must change, too.
- Two values with the same name in one step are an error.

### Which steps they have

goint takes each state apart into **facts**, such as `sold = 1` and `page.get("ann") = Paying`. The data of an action are facts, too. Together, the histories have, wherever the spec allows such a step:

1. each fact with each action
2. **each pair of facts with each action**
3. a step that notices each [mutant](mutants.md) of the modules that the histories use: with the mutant, this step leads to another state, has another answer, or is not there, or the code need not refuse it any more

So there is a step for each combination of two circumstances, although nobody has thought of it: a payment of Bob while the show is sold out, and an old code after a wrong entry.

Many mutants only allow more than the design, such as one that takes a check away. Only a call that the code must refuse can notice these. So put a [`//goint:refuses`](#refusals-and-answers) above the check. goint lists the mutants that no step can notice in a note.
So the mutants are a part of what the file depends on: if you change one, run `goint generate` again.

These are the facts:

| Part of the state | Facts |
|---|---|
| A field, an entry of a map, a place in a list or a tuple | Those of its value |
| A variant | Which one it is, and those of its value |
| A set | Its size, and each element as a whole |
| A list, a map | Its size, and each key of a map |
| [The reasons](#refusals-and-answers) to refuse a call | How many there are, also if there is none, and each reason. Only for a spec that has such reasons |
| The answer of a step | Those of its value |

They are about the state before the step. But if no step reads a variable, they are about its value after the step. Such a variable is only for the test, for example with the answer that the code must give.

goint chooses the histories like this:

1. For each fact, pair or mutant, it looks for the nearest step that has it. Of these steps, it takes the nearest one that has something new, and a shortest way to it. There can be several shortest ways. Then the choice looks like chance, but is always
   the same for a step. So the histories come to the same state on different ways, and code can remember more about the way than the spec does.
2. The history goes on while a next step has something new, too. Each time, goint takes the one with the most of it, and the first of several. So a history can be long.
3. When nothing is missing any more, goint leaves out the histories that add nothing.
   Then it does all this once more, but begins with the farthest one of these steps. It takes the choice with fewer steps.
4. It adds up to three more steps to each of the others, if [the limit](#the-limit) has room for them. Code can break something inside of it in one step, and only a later step shows that. The first two change a variable that some step
   reads. The last one changes only others, such as one with the answer that the test expects. Each time, goint takes the action with the data that the histories have the least, and the first of several.

The short histories come first, so that the first one that fails is easy to read. The choice depends only on the spec, and is the same on every computer.
Where several steps are equally good, the first one in a breadth-first search counts, or the last one if goint begins with the farthest step. From a state, it goes to the next states in the order of their values, one variable after another by name, and then by the action and its data.

### Why these steps

Many mistakes in code need two circumstances at once: the show is sold out, and somebody pays. Each of them alone works, so a test that tries them one after another passes.
A model has far too many states to try each of them, but the pairs of facts need far fewer steps, since one step has many pairs at the same time.

- **goint looks at every state first, and then chooses.** So it knows which pairs the spec allows, and can say that none is missing. A random run cannot.
- **A history goes on while there is something new.** The way to a rare state is long. So a history that is already there tries what else is new, and the next one need not go the same way again.
- **It does not stop at the interesting step.** If that step breaks something inside of the code, its own answer can still be right. The steps after it show the damage.

[We measured this](https://github.com/ymmt2005/goint/tree/main/oss) with models of others and real code: the Raft library of etcd, the transactions of TiKV, the consumer groups of Kafka, and MongoDB's model of its storage with a small storage of our own.
AI agents that did not know how goint chooses planted mistakes in the code, and others put back bugs that the projects once had. Nobody looked at the *unseen* mistakes before the rules were fixed:

| System | Mistakes | Steps | Found by goint | Found by random runs |
|---|---|--:|--:|--:|
| MongoDB | 40 planted, unseen | 8,064 | **37** | 23–26 |
| Raft, 3 servers | 120 planted | 100,000 | **90** | 88–93 |
| Raft, 3 servers | 20 real bugs | 100,000 | **20** | 20 |
| TiKV | 40 planted, unseen | 75,386 | **35** | 33–35 |
| TiKV | 32 real bugs | 75,386 | **31** | 30–31 |
| Kafka, 2 topics | 40 planted | 17,944 | **40** | 35–39 |
| Kafka, 3 members | 40 planted | 12,954 | **32** | 27–29 |

With a model that is too large to visit, both have 40,000 steps. goint then chooses from random runs, too:

| System | Mistakes | Steps | Found by goint | Found by random runs |
|---|---|--:|--:|--:|
| Raft, 5 servers | 40 planted, unseen | 40,000 | **39** | 33–35 |
| TiKV, larger | 40 planted, unseen | 40,000 | **38** | 36–37 |
| Kafka, larger | 40 planted | 40,000 | **39** | 39–40 |

- **Random runs are strong, too.** In Raft and TiKV, they find about as many mistakes if they have as many steps. In the models of MongoDB and Kafka, they miss more. Nobody knows beforehand which kind a model is.
- **If goint can visit every state, it knows what is missing.** A random run that never came to a situation says nothing about it. So in the second table, goint does not know it either.

### Refusals and answers

[Working with histories](histories.md#what-the-code-must-refuse) introduces these comments. Only histories use them. Each needs a line of its own.

**`//goint:refuses REASON`** stands above a condition in the `all { ... }` of an action. If the condition is false, the code must refuse the call.

- The histories have a call that the code must refuse if a condition with this comment is false, and all others without it are true. The step changes nothing.
- A call is refused only if nothing allows it. If the action has an `any`, and one of its alternatives allows the call, the step is that alternative.
- A step has all reasons: of each false condition with the comment, and of each alternative that refuses the call. They have no order.
- Without a text, the reason is the condition itself. A text has no `"` and no `//` in it. Spaces do not matter.
- If the condition is in an action that another one calls, the whole step is refused. So the comment can be at one place for several actions.
- goint looks at the conditions in their order. After a false one with the comment, a mistake such as a missing key in another one with it is no reason, and no mistake either. In a condition without the comment, it is a mistake in the spec.
- If the spec has such a comment, goint lists all conditions in the steps that have none.
- The comment must not stand above an assignment, or above a part of an `and` or `or`.

**`//goint:answer EXPRESSION`** stands above what an action does, such as an `all { ... }`. The value is what the code must answer.

- It is a value in the state before the step. It can have all names that are known at this place, such as parameters and a `val` above it.
- goint evaluates it only for steps that the spec allows. A refused step has no answer.
- A step can have only one answer. Different alternatives of an `any` or an `if` can each have one.
- It is on one line, and has no comment in it.

A comment in a wrong place is an error, also for `goint check` and `goint typecheck`. Whether the types are right, goint only sees when it makes histories.
A module with a [variable `kind`](#with-a-variable-kind) cannot have these comments.
goint uses names such as `goint_r1` and `goint_a1` for them inside, so no spec can have such a name.

### The limit

All histories of a module together have at most 100,000 steps. If they need more, goint takes the steps with each fact and those that notice a mutant, and then fills the rest with pairs from all parts of the model. A history for these goes on for at most 100 steps.
`goint generate` then warns:

```text
[ok] grid.json: 404 histories with 100000 steps, from 40401 states, 5 MB, written
  [warning] 39% of the pairs of facts do not fit into 100000 steps. Set maxSteps to 120200 to have all of them, or to 100000 to accept this.
  Most facts come from a (201), b (201).
```

With `mbt.Spec`, the test fails with this message until you set `MaxSteps`. A warning would be only in the log of the test, and nobody reads that if the test passes.

The number of steps for all pairs, 120200 in this example, has no room for the extra steps of rule 4. goint looks for it up to 2,000,000 steps, or up to 20 times a larger limit, and then gives up. You can do this:

- **Set the limit yourself**, with `maxSteps` in [`goint.yaml`](goint-yaml.md#test-data) or `MaxSteps` in `mbt.Spec`. It depends on how fast your code is. Then there is no warning any more, and no test fails. If something is missing, goint still says how much, and with a test in Go, the log of the test does (`go test -v`).
- **Make the model smaller.** The number of the steps grows with the number of different facts.

If there is no room for each fact and each mutant once, it is an error.

### If the model is too large

goint must visit every state to know which pairs of facts there are. If a model has too many states for that, or the choice needs more memory than there is, `goint generate` uses random runs instead, and warns:

```text
[ok] raft.json: 638 histories with 40000 steps, from random runs, 27 MB, written
  [warning] The model is too large to choose from all of its steps. These histories are 638 random runs, chosen from 6380.
  What happens only in other runs is not tested.
```

It chooses them like this:

1. It makes 10 random runs. Each step is one of those that are possible in the state, all with the same chance. But a run takes a step that changes nothing, such as a call that the system refuses, only once from the same state. It ends after 100 steps, or when no other step is left.
2. It keeps one of the 10: the one that notices the most mutants that no run before it has noticed, and of several, the one with the most new pairs of facts for each of its steps, and then the longest one. It never keeps the same run twice.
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

With `mbt.Spec`, a test of such a model fails without `MaxStates`, as with [the limit](#the-limit) on the steps.

- **A pair of facts that is missing is not reported.** goint does not know which ones there are.
- **goint checks the invariants only in the states of its random runs**, also of those that it does not keep. Check the model with `goint verify` or `goint run`.
  If goint meets a false invariant while it searches up to `maxStates`, that is an error, too. Which states of the last level it still looks at depends on chance.
- **Mutants that no kept run notices are in a note**, and so are actions that no history has. All steps have the same chance, so an action without a choice is rare beside one with a thousand.
- **It can take minutes.** Each step looks at all that are possible next. With thousands of them, or values with hundreds of parts, choose a smaller `maxSteps`.
- **More steps find more.** 40,000 is a default, and not a number that is right for every model.
- **Test a small model, too**, with a second entry. Its histories have every pair of facts, and the large one has situations that need more of everything.
- A module with a [variable `kind`](#with-a-variable-kind) has no random runs. If it is too large, that is an error.

### What they do not promise

- A mistake that needs three circumstances at once can stay hidden.
- So can one whose damage shows only after more than three other steps, or only if the same step comes twice in a row.
- They have no call that the spec leaves out. So let it say [what the code must refuse](histories.md#what-the-code-must-refuse).
- That an element is *not* in a set is no fact.
- They do not have every way to a state. Code that remembers more than the spec can go wrong on another one.

### With a variable `kind`

If the module has a variable with the name `kind`, you choose the steps yourself, as in older versions of goint. Then the histories only have every value that `kind` gets in some state, and each step has only the state after it.
So a second variable, often `did`, must tell the test what to do. There is no limit on the steps, and `maxSteps` is an error.

**We do not recommend this.** If `kind` lacks something that matters, some steps are never tried, and nothing says so. For example, with only the name of the action in `kind`, an entry of a code comes once, and not
after each number of wrong entries. A server that locks a code too late then passes.

To change such a module, delete `kind` and `did`, and take the action and its data from the step.

This is the rule for `kind`:

1. A history starts in the initial state.
2. It goes on to the nearest state with a value of `kind` that no history has yet, again and again, until it can reach none.
3. If a state with a new value can still be reached from the initial state, another history starts.

## `goint generate`

The key `testdata` of a `goint.yaml` lists the files. `out` is a path from the root of the repository, which is the nearest directory with a `.git`, or `--root`.

```yaml
testdata:
  - module: login_cases
    out: examples/login/testdata/quint/cases.json
  - module: login_design
    histories: true
    out: examples/login/testdata/quint/histories.json
```

- The names between the slashes have only the characters `A-Z a-z 0-9 . _ -`. They do not end in a dot, and are none that Windows keeps for devices, such as `con.json`. So every system can have
  the file.
- No two entries can write the same file. Names that differ only in the case of letters count as the same, since they are one file on Windows and macOS.
- goint runs no other programs. So it refuses an entry with the key `program`, which the list of another tool can have.

The list can also have `models`, which `goint check` checks.

`goint generate ./...` writes the files of all lists in a repository. `goint generate -check ./...` writes nothing, and fails if a file is not up to date. Run it in CI: a test that reads a file
cannot know that the spec has changed.

`goint check` does not check the entries of `testdata`, and they do not have to be models. But an invariant or an observation needs a model, also if it is in a module that is only for histories. If that has `historyInit` and `historyStep`,
the model has `init: historyInit` and `step: historyStep`, and a mutant that breaks the invariant.

GitHub shows such files in every pull request, unless a `.gitattributes` says that they are generated, such as with `**/testdata/quint/*.json linguist-generated`.

### Limitations

- goint does not know a file that it wrote for an entry that is gone. Delete the file with the entry, since a test that still reads it would pass for ever.
- goint writes through symbolic links. If two entries lead to one file that way, both are written, and then `-check` fails.
- A string that goes over two lines of a spec has the line ends that Git gives the spec, as in Quint. If a spec has one, put `*.qnt text eol=lf` into `.gitattributes`.
- An entry of a repository can lead into another repository in it. goint does not notice if both write the same file. `-check` does, if it sees both.

## The format, version 1

A file has an object with `version`, and either `cases` or `histories`:

```json
{"version": 1, "cases": [
{"right": true, "state": "Open", "want": "SignedIn"},
{"right": true, "state": "Used", "want": {"Refused": "used"}}
]}
```

```json
{"version": 1, "histories": [
[{"sent": 1, "wrong": 0},
 {"step": {"action": "enter", "with": {"what": "guess"}, "answer": "Wrong"}, "wrong": 1},
 {"step": {"action": "enter", "with": {"what": "guess"}, "answer": "Wrong"}, "wrong": 2}],
[{"sent": 1, "wrong": 0},
 {"step": {"action": "send", "with": {}}, "sent": 2},
 {"step": {"action": "send", "with": {}, "refused": ["too many codes"]}}]
]}
```

`cases` is the value of the definition.

`histories` is a list of histories, and a history is a list of states, which are objects. The first state has every variable of the module. Each other one has only those that the step
changed, and `step` with the name of the action and its data. If the code must refuse the step, `step` has the key `refused` with the reasons, and nothing changes. If the step has an answer, `step` has the key `answer`. A variable has the name of its declaration, without the names of modules or instances. If two variables have the same name, or one has the name `step` in a file with steps, goint refuses to write the file.

If the histories are [random runs](#if-the-model-is-too-large), the object has the key `sample`, too, such as `"sample": {"from": 6380}`. The number says from how many runs goint chose.
If pairs of facts are missing because of [the limit](#the-limit), it has the key `missing`, such as `"missing": {"pairs": 31595, "of": 80400}`. Otherwise, a file has none of these keys.

For a module with a variable `kind`, there is no `step`, and the states do not have `kind`.

| Quint | JSON |
|---|---|
| `bool`, `str` | The same |
| `int` | A number with all its digits. Some languages lose digits after 2^53 when they read a large one |
| Set | An array with each element once. Its order is always the same for the same set, but means nothing |
| List, tuple | An array |
| Record | An object |
| Variant of a sum type | Its name, such as `"Open"`. If it carries a value, an object with the name as the only key, such as `{"Refused": "used"}` |
| Map | An object. The keys must be strings, integers, or variants without a value: `{"1": true, "2": false}`. goint refuses to write a map with other keys |

White space and the order of the keys in an object are not a part of the format. goint puts each case and each state on a line of its own, so that people can read a change.

A reader should fail if the data has a field that the test does not know, and if a field that it needs is not there. Otherwise, a change of the spec can stay unnoticed.

### What stays the same

- `version` goes up with every change that a reader could misread. A reader must refuse a version that it does not know.
- goint can add a key beside `version` without a new version. A reader must ignore one that it does not know.
- `refused` and `answer` are only in the file if the spec has the comments for them. So a file from an older spec stays as it was.
- A file is the same on every system, unless the memory decides [whether a model is too large](#if-the-model-is-too-large).
- Another version of goint can choose other histories for the same spec. They still follow the rules [above](#which-steps-they-have).
