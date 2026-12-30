# Where goint differs from Quint on purpose

goint is compared with Quint 0.35.1, and with TLC behind `quint verify --backend=tlc`. The cases and what Quint says about them are in
`internal/conformance`. A name such as `pick` stands for a case there. `go test ./...` fails if goint gives another result than Quint for one of
the cases, unless it is in this list. If you find a difference that is not here, please report it.

Many of these are bugs of Quint. `quint-issues.md` has them with their causes.

## The command line

These are calls of `goint verify` and `quint verify --backend=tlc` with `internal/conformance/verify.qnt`.

| Flags | Quint | goint |
|---|---|---|
| `--main=counter --invariant=` | Checks nothing, and says `[ok]` | Refuses it |
| `--main=counter --invariants ""` | The same | Refuses it |
| `--main=plain`, a module without invariants | Checks nothing, and says `[ok]` | Refuses it, unless there is `--no-invariant` |
| `--main=prefixed`, `--main=hidden`, `--main=mistaken_observation`: there are invariants only behind a prefix, hidden ones, or none | The same | The same |
| `--main=counter --invariant=positive --invariant=small` | Refuses the second one | Checks both |
| `--main=counter --invariant=positive --observation=two --search-observations` | Refuses the two together | Looks for the observation |
| `--main=counter --invariant=positive --max-steps=1` | TLC ignores the limit | Stops there, and says `[incomplete]` |
| `--main=counter --step="1 > 2"` | TLC refuses a constant | Warns that no step is possible |
| `--main=no_initial_state`: the initial action allows no state, for instance since a constant is too small | Says `[ok]`, with 0 states | An error, since nothing was checked |
| `--main=member`, with an instance in an instance | TLC stops, since a copy of a variable has no value | Finds the violation |
| `--main=mistaken_observation --no-invariant` | Says `[ok]` | Always looks for the observations, so it finds the mistake |
| `--main=mistaken_observation --no-invariant --search-observations` | Says `[ok]`, and then finds the mistake | Finds the mistake |
| `--temporal=p,q` | Joins them into one formula. The answer does not say which one is false | Has an answer for each |
| `--temporal=p --temporal=q` | Refuses it | Checks both |

The exit code of `goint verify` is 1 only for a violation, or if no state reaches an `--observation`. For the observations of the module itself, there is only a
warning. A mistake in the arguments or the spec gives 2, and a search that stopped at a limit gives 3. Quint gives 1 for all that it does not call
`[ok]` or `[observed]`.

goint does not have these flags:

- About Java, servers and Apalache's own checking: `--server-endpoint`, `--tlc-config`, `--apalache-version`, `--apalache-config`,
  `--random-transitions`, `--inductive-invariant`.
- About output: `--verbosity`, `--out`.
- For the backend Veil: `--proofs`, `--trust-smt`, `--synthesize-invariant`, `--symbolic`, `--mbt`, `--state-constraints`.

The section about temporal properties has the differences of `--temporal`.

goint stops at 100 million states or 4 GB of memory, unless `--max-states` and `--max-memory` say something else. TLC goes on, and keeps what
does not fit into the memory on the disk.

goint does not have these operators, and says so if a spec uses one: `allLists` and `apalache::generate`.
`chooseSome` can give another element than TLC for a set of anything but integers. So a result should not depend on which one it is.
`then`, `expect`, `reps` and `fail` are only for `goint test`. A definition that nothing uses may have any of them.

## Random runs

`goint run` is compared with `quint run`, for nearly the same calls as in the first table. `goint test` and `goint run` choose in the same way: `any` takes
the first possible one of its parts in a random order. If the rest is not possible with the element that `nondet` took, it tries the others, but only if each
part of an element has fewer than 100 possible values: `tuples(1.to(99), 1.to(99))` has two such parts, and `1.to(100)` is too large. The parts of a map are its
values, so `1.to(3).setOfMaps(S)` is too large if `S` has 100 elements or more, whatever they are made of. goint ignores the variable `QUINT_RETRY_NONDET_SMALLER_THAN`, which changes this number in Quint. Both commands of goint always show the first sample that fails, whatever the
number of processors is.

Where the two evaluators of Quint differ, goint does as the one in TypeScript. `quint run` and `quint test` use the one in Rust, unless there is
`--backend=typescript`. These are different from TypeScript:

| Flags | Quint | goint |
|---|---|---|
| `--main=counter --invariant="positive, small"`: a list in one flag, or the flag several times | Refuses it, though `quint verify` takes a list | Checks all |
| `--main=plain`, `--main=prefixed`, `--main=hidden`, `--main=mistaken_observation`: there is no invariant to check | Checks nothing, and says `[ok]` | Refuses it, unless there is `--no-invariant` |
| `--main=no_initial_state`: the initial action is not possible in any sample | TypeScript says `[ok]`, and Rust `[violation]` | An error, since nothing was checked |
| `--main=unbounded`: an `assume` that is false. The same for `goint test` | Ignores it, and says `[ok]` | Refuses it, as `goint verify` does |
| `--main=random --init=mayFail`: it is not possible in some samples | Rust stops there with `[violation]`. TypeScript goes on | Goes on, and says how many there were |
| `--main=counter --step="stay.then(stay)"`: `then`, `reps`, `expect` and `fail` in the initial action or the step | Goes through a state in which it does not check the invariants | Refuses it. They are only for `goint test` |
| `--main=counter --invariants "1 / (n - 2) < 9" "n < 2"`: a mistake in one invariant, while another one is false. The same for an observation with a mistake | It depends on their order. For an observation, the mistake | The violation |
| `--main=forgets`: an action that leaves out a variable, which nothing reads | Says nothing | Goes on, and warns, since it is a mistake for `verify`. A read of such a variable is a mistake, as in Quint. If it is only an argument that nothing reads, goint may go on, and Quint does not |
| `tutorials/coin.qnt` of Quint's examples: a range of numbers that do not fit in 64 bits, such as `0.to(2^256 - 1)`, in a `nondet` or elsewhere. The same for `goint test` and `goint verify` | TypeScript takes it, and Rust stops with an error | An error. In a condition, write `0 <= x and x < 2^256`. In a `nondet`, `Int` and `Nat` are possible, and give numbers of up to 256 bits |
| `--main=choose`: `chooseSome` | An error, since the simulators do not have it. `quint verify` does | Gives the first element in goint's order. For integers it is the smallest one, as in TLC |
| `--main=ring`, `--main=first_in_line`, `--main=exported_instance` | | See the sections about `/` and `fold`, and [a bug of Quint](quint-issues.md#28-an-exported-instance-loses-its-constants) |

`goint run` does not have these flags: `--out`, `--verbosity` and `--hide` for the output, `--n-threads`, `--mbt`, and `--witnesses`,
which is deprecated. The same `--seed` gives other choices than in Quint.

## Tests

`goint test` is compared with `quint test`, for `internal/conformance/tests.qnt` and for all examples of Quint that have tests. A test passes or fails for the same
reason as with `--backend=typescript`, except for these:

| Case | Quint | goint |
|---|---|---|
| `passedTest`: an action that is an argument, as in `action twice(a) = a.then(a)` | Runs the argument first, and only once. So it fails ([11](quint-issues.md#11-an-action-that-is-an-argument-runs-only-once-before-the-body)) | Runs it where the body uses it, as `quint verify` does |
| `targetTest`, `targetInsideTest`, `targetKeptTest`, `targetNamesTest`, `targetLocalNamesTest`: a parameter that stands for a variable, as in `action change(v, e) = v' = e` | An error, "Variable n not set". The same in `quint run` ([11](quint-issues.md#11-an-action-that-is-an-argument-runs-only-once-before-the-body)) | Assigns to the variable, as `quint verify` does |
| `nestTest`, `mapToFewPairsTest`: `nondet` with a set of tuples of tuples, of tuples of maps, or of maps to tuples | An error. For maps to tuples, only with TypeScript ([40](quint-issues.md#40-nondet-with-a-set-of-tuples-of-tuples-fails)) | Passes |
| `mapToPairsTest`, `pairOfMapsTest`, `pairOfPairsTest`: the same, or tuples of maps, if a part has 100 possible values or more | An error. For maps to tuples, Rust tries all elements | Tries one element, as for other large sets |
| `emptyMapTest`, `emptyLargeMapTest`: `nondet` with a set of tuples with a part such as `S.setOfMaps(V)`, where `S` is empty | Never chooses another element of the next part than the first. So a test can fail, and `quint run` can miss a violation ([18](quint-issues.md#18-nondet-never-chooses-some-elements-beside-a-map-without-keys)) | Chooses any |
| `andRunTest`, `andLastTest`, `orRunTest`, `impliesRunTest`, `iffRunTest`, `equalRunTest`, `notEqualRunTest`, `notRunTest`, `notActionRunTest`, `ifRunTest`, `forallRunTest`, `existsRunTest`, `setRunTest`: a run or an action where an operator needs a value, such as in `and`, `not`, `==`, `forall` or the condition of `if` | Runs it, and takes its result for a value ([64](quint-issues.md#64-a-run-can-be-part-of-a-condition)) | An error, since the manual allows only values there. Use `expect`, `all` or `any`, and `anAction.fail()` in place of `not(anAction)` (`failRunTest`). In place of `S.forall(k => aRun)`, write `{ nondet k = S.oneOf() aRun }` (`nondetRunTest`) |
| `hiddenIntTest`: `exists` or `forall` where an element that is not needed any more goes through `Int` or `Nat`, as in `Set(1, 2).exists(k => k == 1 or Int.exists(j => j > k))`. The same for `goint run` | An error, since it evaluates the condition for each element, and `Int` has too many | Can stop at the element that decides the result, as TLC does. If it comes to `Int` first, an error, too |
| `argumentCoinTest`, `argumentActionCoinTest`, `argumentLocalCoinTest`, `argumentOfOtherTest`, `lambdaCoinTest`: an action with a `nondet` that is an argument and is used several times | Makes the choice once ([11](quint-issues.md#11-an-action-that-is-an-argument-runs-only-once-before-the-body)) | Makes one in each use, as if the action stood there |
| `localRunTest`, `localRunCoinTest`: a local `run` that sets a variable or has a `nondet`, and is used twice, as in `{ run go = inc init.then(go).then(go) }` | Runs it only once | Runs it each time, as a local `action` |
| `placeValueTest`, `laterUseTest`, `unusedValueTest`, `earlyValueTest`: a local value that is first used in a later state, as in `init.then({ val old = n inc.then(assert(old == 0)) })` | Has the value of that later state, so `old` is 1 ([9](quint-issues.md#9-a-local-value-that-is-first-used-in-a-later-state-has-the-value-of-that-state)) | Has the value of the state at its place, so `old` is 0 |
| `anyLeavesTest`: a way of `any` with a `then` whose second part is not possible | Goes on with the next way in the state after the first part, so the result depends on the seed ([17](quint-issues.md#17-quint-test-a-way-of-any-that-fails-after-then-leaves-its-state-behind)) | Goes back to the state before `any` |
| `innerInstanceTest`: a definition of one instance of a module that calls an operator from another instance of the same module | TypeScript goes on with the constants of the other instance ([16](quint-issues.md#16-typescript-a-call-into-another-instance-of-the-same-module-changes-the-constants)). Rust is right | Goes on with its own constants |
| `nameTest`: another name for a built-in operator, as in `def top = head` | An error, "Unknown builtin head" ([26](quint-issues.md#26-a-built-in-operator-cannot-be-passed-by-its-name)) | Works as the operator |
| `laterValueTest`, `laterBlockTest`, `laterLocalTest`, `laterElementTest`, `instanceBlockTest`: a block that gives an operator and has a value in it, as in `def plus = { val z = n (k) => k + z }` or `S.map({ val z = n (k) => k + z })`, if it is evaluated several times | Keeps the first value of `z` for all later times, also in other states and other instances of the module ([5](quint-issues.md#5-a-value-inside-a-block-that-gives-an-operator-keeps-its-first-value)). `quint run` does so, too, and can say `[violation]` for an invariant that holds | Takes the value of each time |
| `setInRecordTest`: `nondet` with a set from inside another value, such as a record, a tuple, a map, a list or a variant, if there are 100 elements or more and only some are possible | Tries them all if the set is made of small ones, such as `tuples(1.to(50), 1.to(50))` | Tries one |
| `paramTest`, `defTest`, `tempTest`: a definition with a name like that of a test, but with parameters or no Boolean value, or a temporal one | Fails, crashes or ignores it ([43](quint-issues.md#43-quint-test-in-rust-crashes-for-a-test-without-a-boolean-value)) | Says that it does not run it |

Rust, which `quint test` uses without a flag, gives another result than TypeScript and goint for these:

| Case | Rust | TypeScript and goint |
|---|---|---|
| `localActionTest`, `localCoinTest`, `actionAgainTest`, `actionCallAgainTest`: a local `action` that is used twice | Runs it only once, so `localCoinTest` passes and the others fail ([12](quint-issues.md#12-quint-test-in-rust-runs-a-local-action-only-once)) | Run it each time |
| `setInSetTest`: `nondet` with a set from inside another set, as in the table above | Tries all elements | Try one |
| `mapToFewMapsTest`: `nondet` with a set of maps to maps, if there are fewer than 100 of the inner maps and only some elements are possible | Finds none, since its random maps of maps are not random enough ([19](quint-issues.md#19-rust-the-parts-of-a-random-map-of-maps-depend-on-each-other)) | Try them all |
| `simulationTest` in Quint's example `cosmos/ics20/denomTrace.qnt`, with `--main=randomChannelsTests` | Passes, since its random maps of maps are not random enough ([19](quint-issues.md#19-rust-the-parts-of-a-random-map-of-maps-depend-on-each-other)) | Fail, as the comment in the example says |

**A test from an instance has a shorter name.** Where Quint says `m::V1::innerTest` for a test of the main module `m`, goint says `V1::innerTest`. If the import has no
prefix, goint says `innerTest`. `--match` looks at these names. Its expressions are those of Go, which have no lookahead such as `(?!slow)`.

**A test needs a value for each constant that it mentions.** Quint only misses the value when the test comes to the constant, for example in one branch of an `if`.

**The same `--seed` gives other choices than in Quint.** The two evaluators of Quint also differ in this. In goint, a seed gives the same choices on Linux, Windows
and macOS.

goint does not have the flags `--out` and `--verbosity` of `quint test`, which are about output. `--backend` changes nothing.

## Messages of `q::debug`

`goint run` and `goint test` run many samples at the same time, and show the messages of only one: the sample that fails, or else the first one. Quint shows those of all samples. So no message does not mean that no
sample came there. `goint verify` shows none, as with Quint.

A message stands below the state to which the step was going, also if the step turned out to be impossible there. The messages and their order are those of the TypeScript evaluator (`traces.qnt`), except for one point: a `val`
that reads no variable, and is not a `pure val`, has only one message, and in Quint one for each state.

An `exists` or `forall` with a `q::debug` in it goes through all elements, as in Quint. So the check of a very large range can take long.

## Traces in the format ITF

The files of `--out-itf` have the same states as those of `quint test` (`internal/conformance/traces.qnt`), except for these points:

- If a step of a test fails, as in `assertTest`, Quint adds a state without variables. goint ends the trace before it.
- If a `nondet` or an `any` stands around a whole test, as in `takenBackTest`, it takes the states back when a later step is not possible. Quint keeps them. goint still shows the messages from there.
- For a test from an instance, `{test}` has `_` in place of `::`, since Windows allows no colon in the name of a file. Two tests with names that differ only in this, or on Windows and macOS only in capital letters, write the same file, unless there is a `{seq}`.
- A mistake before the first state gives a file without states.
- There is no time in the file, so the same call writes the same file.
- `status` says how the trace ends: `ok`, `violation`, `observed` or `failure`, and `passed` or `failed` for a test.
- Without `{seq}` in the name, goint puts the number of a trace before the first dot of the file's name. Quint takes the first dot of the whole path, so `./a.json` does not work ([58](quint-issues.md#58---out-itf-with-several-traces-a-dot-in-a-directory-breaks-the-name)).
- `goint verify` writes a file, too. `quint verify --backend=tlc` does not, though it takes the flag.
- With `--n-traces=2` or more, the files of `goint run` always have a number. A violation ends the run, so there is only the file with the number 0. An older file with another number stays.
- If `goint verify` finds several traces, the first one gets the name as it is, and the others their number.
- A set that is infinite is `#unserializable`, and so is one with more than 4,096 elements if goint did not have to list them, such as `1.to(5000)`. A string that is no text in UTF-8 is an error.

## The examples of Quint

All examples of Quint are in `internal/conformance/testdata/quint-examples`, with the flags of Quint's own script. Their types are correct for goint, too. `goint test` gives the results of
`quint test`, except for the differences above. `goint run` and the TypeScript evaluator of `quint run` agree on all but these:

| Example | Quint | goint |
|---|---|---|
| `language-features/sets.qnt` | An error, since it has no `chooseSome` | Works |
| `tutorials/coin.qnt` | TypeScript works. Rust stops with an error | An error, since the numbers of a range do not fit in 64 bits |
| `language-features/generate.qnt` | TypeScript works. Rust did not end within two minutes | Refuses `apalache::generate` |

Some examples are only libraries, without an `init` and a `step`. Some have a mistake that both find: `ReadersWriters.qnt`, `denomTrace.qnt` and `integers.qnt`. `Lightclient.qnt` does not end in any of them.

Quint's table says that `quint verify`, with Apalache and three steps, works for nearly all of them. Apalache does not visit each state, and goint does. The test of goint does the same three steps, but stops at 20,000 states, to be fast.
It does not come to the end for these. With its usual limits, goint searches `ewd426.qnt` and `ics23.qnt` [completely](../benchmark/README.md#the-examples-of-quint), and `teaching.qnt` for the three steps:

| Example | Why |
|---|---|
| `classic/distributed/ClockSync/clockSync6.qnt`, `cosmos/ics20/bank.qnt`, `cosmos/lightclient/Lightclient.qnt` | A `nondet` takes any integer or an element of a huge set |
| `cosmos/tendermint/TendermintModels.qnt` | It needs a powerset that is too large |
| `classic/distributed/TeachingConcurrency/teaching.qnt`, `classic/distributed/ConsensusAlgorithm/KSetAgreementConsensus.qnt`, `classic/distributed/ewd426/ewd426.qnt`, `cosmos/ics23/ics23.qnt` | Too many initial states |
| `classic/distributed/ConsensusAlgorithm/ConsensusAlg.qnt`, `cosmos/bank/bankTest.qnt`, `cosmwasm/zero-to-hero/vote.qnt`, `cryptography/utxo/utxo.qnt`, `solidity/ERC20/erc20.qnt`, `solidity/SimplePonzi/simplePonzi.qnt` | Too many states after one or two steps |
| `solidity/GradualPonzi/gradualPonzi.qnt` | Too many values for a `nondet` that lead nowhere |
| `tutorials/coin.qnt`, `language-features/generate.qnt` | As above |

The table also has checks of `--inductive-invariant`, which goint does not have. The next section has those of `--temporal`.

## Temporal properties

goint is compared with `quint verify --backend=tlc --temporal` for the questions in `internal/conformance/temporal.qnt`, the temporal properties of Quint's own examples, and random ones.
[temporal.md](temporal.md) says what a property means, which is the same as for TLC, and what goint refuses.

goint accepts these, and Quint or TLC does not:

- A name for a temporal formula, and one as an argument, wherever the formula itself could stand (`p_temporal_arguments`).
- `iff` between temporal formulas (`p_iff`).
- `eventually(A.mustChange(e))` by itself (`p_change_once`), and `orKeep` in more places inside other formulas. TLC accepts only a few forms with an action in them.

goint refuses these, and Quint and TLC do not:

- `Set(x, y)` as the last argument of `weakFair`, `strongFair`, `orKeep` and `mustChange` (`p_set`, `p_keep_set`). The manual of Quint wants a variable or a tuple of variables. TLC compares the two sets, so a
  step that exchanges x and y does not count as a change ([68](quint-issues.md#68-orkeep-and-fairness-with-a-set-of-variables-miss-steps)). `Set(x)` is fine.
- Another expression there, such as `x + 1` (`p_expression`).
- `enabled` and `temporal` definitions where the manual of Quint wants a value or an action. See [below](#effects).
- An action in a fairness that leaves a variable of the last argument open (`p_mistake_open_variable`). TLC stops at the first state in which it is possible.
- A property without a temporal operator (`p_first_state`, `p_first_state_false`, `p_enabled_though_never_taken`). It says something only about the first state, and is most likely meant as an invariant.
- The properties of an instance with an `assume` that is false (`broken_ewd426`). TLC does not see it ([2](quint-issues.md#2-assume-is-ignored-in-an-instance)).

A mistake, such as a missing key, counts in every state that can be reached, for each part of a property without temporal operators. TLC stops as soon as it knows the answer, so it finds some of them only by chance.
On the other hand, goint does not evaluate `A` in `A.orKeep(e)` for a step that does not change e. TLC does, so it can report a mistake where goint has none.
`enabled` ends with the first way in which its action is possible, as in TLC, so neither of them finds a mistake in a later one (`p_one_way_is_enough`).
A condition evaluates the arguments of a call first, as in an invariant, but for an argument that a `next` in the definition uses. TLC evaluates them where the definition needs them. The manual of Quint says that a call puts the expression of each argument in the place of its parameter, so an argument that nothing uses could not be a mistake. `quint run` evaluates the arguments first, too.

### What each checker can do

| | goint | Quint with TLC | Quint with Apalache |
|---|---|---|---|
| Temporal operators | All that Quint has | All but `iff` | Experimental: Quint warns that it "might give incorrect results", and asks before it goes on |
| `weakFair`, `strongFair` | Yes | Yes | No: "Handling fairness is not supported yet!" |
| `[ok]` means | True for every behavior | True for every behavior | No violation that goes back to an earlier state within `--max-steps` |
| Is the answer checked a second time? | Yes: a violation against the property, and an `[ok]` by a proof. [Lean has checked](../proofs/README.md) that the rules for such a proof are right | We know of no such check | We know of no such check |
| Several properties | An answer for each | One answer for all of them together | One answer for all of them together |
| An assumption that no behavior can meet | A warning, for fairness | `[ok]` | |
| All steps must fit into memory | Yes | No, TLC can use the disk | It does not visit the states one by one |

Quint's third checker, Veil, takes a temporal property only with a proof in Lean that you write yourself. Such a proof is then for every value of the constants, which no other checker here can say.

Both goint and TLC refuse a property that is too large, and never give a wrong answer for that reason. These are the largest that worked in [a small model](../benchmark/README.md#temporal-properties):

| Many of these as assumptions | goint | Quint with TLC |
|---|--:|--:|
| `weakFair` | 1000 or more | 1000 or more |
| `strongFair` | **1000 or more** | 22. With 24, it ran out of memory |
| `p leadsTo q` | **16** | 5. With 6, there was no answer after two minutes |
| "A process that never crashes is fair" | **300 or more** | 8. With 12, there was no answer after two minutes |

- Each action counts with each of its arguments: 8 processes with 8 messages are 64 actions that are fair.
- As something to show, and not to assume, `weakFair`, `strongFair` and `leadsTo` can be there 300 times without any effort, for both tools.

[temporal.md](temporal.md#limits) has all limits of goint, and where they come from.

## Modules and names

These calls are for `internal/conformance/verify.qnt`, too.

| Flags | Quint with TLC | goint |
|---|---|---|
| `--main=unbounded`: an instance for which an `assume` of its module is false | Ignores the `assume`, and says `[ok]` | Refuses it. It checks every `assume` of the modules that the program uses |
| An `assume` that reads a variable, such as `assume positive = x > 0` | Ignores it | An error, since an assumption is about constants, and there is no state yet |
| `--main=leak`: an instance has a variable that it does not export, and there is another one with the same name | Takes one for the other, and finds a violation. `quint run` does not | `[ok]` |
| `--main=exported_instance`: a module exports an instance with a constant | An error, since the constant has no value | `[ok]` |

If two imports have the same prefix, `export` of that prefix exports both (`export_prefix_of_two`). Quint exports only one. An exported prefix that can be an instance or
the module without values for its constants is a mistake where it is used (`export_instance_named_like_its_module_and_import`). Quint takes the module, and stops
when it runs.

goint reads this valid text, and Quint refuses it: `def g(x: b): Box[b] = Set(x) [1]`. Quint takes the `[b]` for the start of the next expression.
It is similar with an expression in parentheses on the line after a definition, if an `and` or `or` with a `-` follows. A semicolon after the
definition helps.

## Types

`goint typecheck` is `quint typecheck`, for one file or several. `goint typecheck` does not have the flag `--out` of `quint typecheck`.

Its exit code is 1 for a mistake in a spec, as in Quint, also for an import of a file that is not there. It is 2 if the arguments are wrong, or if one of the files in them is not there.

goint reports only the first mistake in the syntax of a file, all mistakes in the names, and one mistake in the types and one in the effects for each definition. It looks at these one after another: while there is a mistake in the
syntax, or an import of a file that is not there, it says nothing about the names, and so on.

goint accepts these, and Quint refuses them:

- An operator inside an expression with an annotation, used with two types (`inner_annotated_generic`):

  ```quint
  module main {
    val t = { pure def id(x: a): a = x
      (id(1), id("s")) }
  }
  ```
- Two types whose constructors have the same names, in two modules (`same_variants_result`, `same_variants_result_fixed`).
- A constant with the type of another module, which has two names (`import_no_definition`).
- A type with a parameter that stands for another type by its name (`alias_of_name_with_parameter`).
- An operator that is a parameter, as a case of `matchVariant` (`match_built_in`).

goint refuses these, since they are wrong, and Quint accepts them:

- A product with a string, through two fields of a record (`inner_values_of_record`):

  ```quint
  module main {
    pure def f(r) = { val n = r.a
      val m = r.b
      n * m }
    val t = f({ a: 1, b: "s" })
  }
  ```
- A set that has strings in one place, and numbers in another (`state_generic_wrong_use`).
- A parameter that is any type at first, and a number later (`too_general_after_inner_value`, `too_general_type_known_later`).
- An assumption that is no boolean, if it is the last definition (`assume_no_boolean`).
- A `match` with a case that the type does not have, if the type has only one (`match_one_variant_other_case`).
- A record with the same field twice (`more_field_twice_in_call`, `record_type_double_field_wrong`, `alias_row_other_field`).
- Two types without a definition that have the same name (`import_no_definition_two`).
- A type of a record with the same field twice, `type T = { a: int, a: bool }`.
- An instance that gives a constant two values, `import lib(N = 1, N = 2) as L`. The TypeScript evaluator takes 2, and the one in Rust 1.

Both accept these, but Quint finds a more general type than the right one, or another one: `match_case_twice`, `inner_of_generic_value`,
`inner_same_name_as_result`, `value_of_two_fields`, `state_variable_name_shared_right`, `state_generic_later`.

## Effects

These are the rules about which variables an action reads and sets.

goint accepts these correct actions, and Quint refuses them:

- An operator that takes several actions (`pick`, `guarded`, `guarded_swapped`):

  ```quint
  module main {
    var x: int
    var y: int
    action pick(a, b, c, d) = any { all { a, b }, all { c, d } }
    action s = pick(x' = 1, y' = 1, x' = 2, y' = 2)
  }
  ```
- An operator that takes an operator for actions (`chain_of_calls`, `operators_for_operator`, `built_in_for_operator`,
  `typed_operators_for_operator`, `parameter_applied_to_its_result`).
- A value of a type that can hold an operator (`option_none`, `set_param`).
- An action that nothing uses, inside another one (`unused_inner_binds_parameter`).

goint refuses these, since they are wrong, and Quint accepts them:

- An action that sets a variable only in one branch (`parameter_in_both_branches`, `operators_for_operator_inside_wrong`):

  ```quint
  module main {
    var x: int
    var y: int
    action f(a) = any { a, all { a, y' = 1 } }
    action s = f(x' = 1)
  }
  ```
- An action that sets a variable twice, in a part that nothing uses or inside `enabled` (`twice_in_unused_inner`, `twice_in_unused_argument`,
  `twice_in_enabled`).
- A definition without effects that reads or sets a variable after all (`option_some_reads_inside`, `override_assigns_parameter`,
  `override_next_of_parameter`, `branch_assigns_parameter`).
- An operator that gives an operator. The manual of Quint says that lambdas "cannot be freely assigned to values or returned as a result of an operator". Quint checks this
  for a lambda and for the name of a definition, but not if the operator comes from a parameter ([65](quint-issues.md#65-an-operator-can-give-an-operator-if-that-comes-from-a-parameter)). goint refuses it everywhere:

  ```quint
  module main {
    pure def isBig(k: int): bool = k > 1
    pure def named(name, f) = { pure val shown = name f }
    pure val big = Set(1, 2).filter(named("big", isBig))
  }
  ```

  Pass the operator itself, or a lambda that calls it: `filter(isBig)`. A definition without parameters can still be an operator, and so can a block:
  `pure def plus = { pure val z = 1 k => k + z }`.
  The cases are `gives_back_parameter`, `identity`, `identity_reads`, `operator_beside_a_text`, `operator_beside_unused_argument`, `operator_beside_unused_value`,
  `operator_beside_unused_value_in_fold`, `operator_from_annotated`, `operator_from_block`, `operator_from_constant`, `operator_from_fold`,
  `operator_from_given_builtin`, `operator_from_if`, `operator_from_if_of_names`, `operator_from_lambda`, `operator_from_match`, `operator_from_name`,
  `operator_from_parameter`, `operator_from_parameter_again`, `operator_from_parameter_again_twice`, `operator_from_parameter_in_condition`,
  `operator_from_parameter_in_pure`, `operator_from_parameter_in_val`, `operator_from_parameter_of_other`, `operator_from_parameter_other_variable`,
  `operator_from_parameter_reads`, `operator_from_parameter_twice`, `operator_from_reps`, `operator_in_if`, `operator_through_generic_only`,
  `result_operator`.
- **Something in the Temporal mode where the manual of Quint wants a value or an action.** For the manual, all temporal operators are in this mode, `enabled` too, and so is each `temporal` definition, even if it only has a value or an action in it.
  Only another `temporal` definition can use these. Quint checks this only through the variables, so it accepts all of the following ([69](quint-issues.md#69-enabled-and-temporal-definitions-are-accepted-in-actions)).
  Write `temporal can = enabled(up)`, and `val` or `action` in place of `temporal` for what is no temporal formula. goint refuses
  - `enabled` in another definition (`enabled`, `enabled_in_action`, `enabled_in_def_of_action`, `enabled_as_argument_of_action`, `assume_enabled`), also as an argument that nothing uses (`enabled_in_ignored_argument`, `enabled_in_ignored_operator`), and in the calls `enabled 0 reads`, `enabled 0 updates`, `enabled_assign` and `enabled_assign 0 reads`
  - another temporal operator there, if there is no variable in it (`always_of_constant_in_val`, and the calls `always`, `eventually`, `next`, `orKeep`, `mustChange`, `weakFair`, `strongFair` and `leadsTo`), if it is in a `run` (`run_temporal`, `nondet_in_or_keep_of_run`), or if a `match` takes its value (`match_of_next_in_action`). For the manual, `orKeep` has the mode Run, too, but no command of Quint can execute such a run: `quint test` ends with an error, such as `Variable x not set` for `init.orKeep(x)`
  - a `temporal` definition in an action (`action_is_temporal_definition`, `all_with_temporal_definition`, `any_with_temporal_definition`, `temporal_name_for_action`), a value (`val_is_temporal_definition`, `invariant_is_temporal_definition`), a run (`run_expects_temporal_definition`), an assumption (`assume_temporal_definition`) or a constant (`constant_is_temporal_definition`, `constant_is_temporal_operator`), and on the command line, as in `--invariant` and `--step`
  - any of these in the argument of `enabled` or in the action of a fairness, which "must be in the Action mode" (`enabled_of_enabled`, `enabled_of_enabled_argument`, `enabled_of_enabled_element`, `enabled_in_ignored_argument_of_enabled`, `fold_start_in_enabled`, `fold_result_in_enabled`, `strong_fairness_of_enabled`, `match_of_next_in_enabled`, `enabled_of_temporal_definition`, `enabled_of_temporal_operator`, `enabled_of_local_temporal_definition`, `local_temporal_definition_twice`, `enabled_of_local_temporal_operator`, `enabled_of_temporal_argument`, `temporal_name_for_action_in_enabled`, `fairness_of_temporal_definition`, and the calls `enabled 0 temporal`, `enabled_assign 0 temporal`, `weakFair 0 temporal` and `strongFair 0 temporal`)
  - any of these in the set of a `nondet`, or in what follows it, which must be an action (`nondet_from_temporal_definition`, `nondet_before_enabled`, `nondet_before_next`)

  Only what is written in the action counts for a `nondet`. A caller can give something in the Temporal mode to an action, such as `next(x)`, and the manual has an example of this (`nondet_in_action_with_next`).
  A local `temporal` definition that nothing uses does not count, and neither does an argument that only a definition of this kind has. Nor does a local definition of any kind that gets something in the Temporal mode through a parameter, and that nothing uses. This changes no answer. Here goint accepts more than the manual, which says that the mode of an inner definition should not be more general than that of the outer one.
- `oneOf` without a `nondet` of its own (`oneof_after_nondet`).
- A `nondet` in a value. The manual of Quint says that what follows a `nondet` is an action, and that an action cannot be a part of a value or a condition. But
  Quint does not check this, and `quint verify` and `quint run` can then give opposite results ([10](quint-issues.md#10-a-nondet-in-a-value-is-accepted-and-then-the-commands-disagree)). So these are mistakes
  (`nondet_that_differs_from_itself`):

  ```quint
  module main {
    pure def lost = { nondet x = 1.to(200).oneOf() x <= 100 }
    invariant same = lost == lost
  }
  ```

  goint refuses a `nondet` in a `val`, a `def` or a property (`nondet_in_val`, `nondet_in_pure`, `nondet_in_def`, `nondet_in_invariant`, `nondet_in_local_val`), also if it
  comes from an operator that is an argument (`nondet_in_val_of_parameter`, `nondet_through_other_name`). It also refuses it in the arguments of operators that need a value, such as `and`, `or`, `implies`, `not` and `==` (`nondet_in_and`,
  `nondet_in_or`, `nondet_in_implies`, `nondet_in_not`, `nondet_in_equality`, `nondet_in_condition_of_run`, `nondet_in_not_of_run`), `exists` and `assert` (`nondet_in_exists`,
  `nondet_in_assert`), the condition of `if` and of `expect` (`nondet_in_if`, `nondet_in_if_of_actions`, `nondet_in_expect`), and the value of `match` (`nondet_in_match`,
  `nondet_in_match_of_invariant`, `nondet_in_match_of_parameter`). A `temporal` definition can have an action with a `nondet`, but no action can use it as a value
  (`nondet_in_temporal_of_action`). Nor can the value of a constant depend on a `nondet` (`nondet_in_constant`). It must be pure, also for Quint, which
  does not see that for the built-in operator in `import lib(F = assign).*` (`constant_that_assigns`).

  goint finds these also where nothing uses the value (`nondet_in_unused_argument`), and before it is known what an operator does with it
  (`nondet_in_argument_of_operator`, `nondet_in_unused_name_for_operator`, `nondet_in_unused_local_operator`, `nondet_that_unused_value_makes`). There is one
  exception: it says nothing about an operator that gets its `nondet` from an argument and that nothing calls, since this has no effect on any result.

  A `def` without parameters that is a name for the call of a parameter, as `p` in `def f(g) = { def p = g(1) all { p, x' = 1 } }`, is what the call gives. If this is an action
  with a `nondet`, `p` can stand wherever an action can.

  In place of `x > 0 and { nondet ... }`, write `all { x > 0, { nondet ... } }`, and put the `nondet` before an `if` or a `match`. An `action` or a `run` can have a `nondet` without an assignment: `all { { nondet x = S.oneOf() x > 1 }, n' = 1 }`.

The manual of Quint does not allow these, but Quint accepts them, and its own examples use most of them. So goint accepts them too: `all` in a `val`, `assert` in a `pure val`,
an `action` with a `then`, a `nondet` in front of a `then`, and `all` or `any` in a temporal formula, as in a `temporal` definition that calls an action with `next(x)`.

Both refuse these, but for another reason: `option_none_reads`, `chain_of_calls_wrong`, `operator_through_two_twice`, `nondet_in_assume`, `built_ins_for_operator_wrong`. In `then`, `reps` and
`reps_uses`, Quint finds more mistakes: it says that every `then` and `reps` reads the state. For `oneOf` and `apalache_generate`, goint finds more (also for
`oneOf 0 reads` and `apalache_generate 0 reads`), since a `nondet` stands in a `def` there.

## Values

The names stand for definitions in `internal/conformance/operators.qnt`.

### `fold` over a set

**The result can depend on the order of the elements, and each tool has its own order.** An example is a list made of a set, or the first
node with the most votes. Then goint can say `[ok]` where TLC finds a violation, or the other way round (`--main=first_in_line` of `verify.qnt`).
Each tool looks at one order only, so no result says anything about the others.

Quint leaves the order open, and says that the operator of `fold` must be associative and commutative. A sum, a union or a maximum is
fine. To choose any element, use `nondet` and `oneOf`, which look at each choice.

| | Order |
|---|---|
| goint | Sorted. Strings and the names of variants go by the alphabet, and records by their fields in the order of the alphabet |
| TLC | Sorted, but names go by their first appearance in the program. For numbers it is the same as in goint |
| `quint run` | Each of its two evaluators has another one, even for numbers |

The cases are `c_fold_names`, `c_fold_variants`, `c_fold_records` and `c_fold_numbers`.

### Compared with TLC

goint reports a mistake here, and TLC does not:

| What | TLC | Cases |
|---|---|---|
| A mistake in an argument or an element that cannot change the result, such as `Set(1, 2).exists(k => m.get(k) == 5)` with `m = Map(1 -> 5)`. `quint run` reports most of them, too | Does not evaluate it | `c_arg_strict`, `c_exists_assert`, `c_exists_call`, `c_exists_get`, `c_exists_head`, `c_exists_named`, `c_exists_nth`, `c_exists_passed`, `c_exists_strict`, `c_forall_strict`, and `--main=lazy` of `verify.qnt` |
| `set` or `setBy` for a key that the map does not have | Leaves the map as it is | `c_map_set_missing`, `c_set_by_missing` |
| `replaceAt` for a place that the list does not have | Leaves the list as it is | `c_replace_after`, `c_replace_before` |
| `slice` with an end before its start | An empty list | `c_slice_reversed` |
| `assert` of something false | The value `false` | `c_assert_false` |
| A key with several values, in `Map` and `setToMap` | Takes the first value in its own order, which is the smallest one for numbers | `c_mk_map_twice`, `c_mk_map_twice_name`, `c_set_to_map_again` |
| `intersect` and `exclude` of a finite set with `Int` | The value | `c_int_exclude`, `c_int_intersect`, `c_int_intersect2` |
| `Int.powerset().isFinite()` | `false` | `c_infinite_powerset` |
| A set with a billion elements as a part of another value | The value | `c_huge_in_tuple`, `c_huge_keys` |

TLC stops here, and goint gives the value:

| What | Cases |
|---|---|
| Numbers of more than 32 bits | `c_add_big`, `c_big_back`, `c_big_eq`, `c_calls_huge`, `c_div_edge`, `c_gte`, `c_lt`, `c_mul_big`, `c_mul_edge`, `c_neg_big`, `c_pow_big`, `c_pow_of_one`, `c_powerset_size`, `c_range_big`, `c_range_bigger`, `c_sub_big`, `c_to_huge_in`, and `--main=large` of `verify.qnt` |
| Comparing some infinite sets | `c_infinite_in_maps`, `c_infinite_in_powerset`, `c_infinite_in_tuples`, `c_infinite_maps`, `c_infinite_subset`, `c_infinite_tuples`, `c_int_eq` |
| A built-in operator that `foldl` gets by its name | `c_name_fold` |
| A field with a comma in its name | `c_field_comma` |

Both give a value, but not the same: `tuples(Int, Set(1)).isFinite()` is `true` in goint and in `quint run`, and `false` in TLC, which is right
(`c_tuples_finite`).

### Compared with `quint run` and `quint repl`

These have two evaluators, one in Rust and one in TypeScript. Where the two differ, goint does as one of them. Here, it differs from both:

| Case | Quint | goint |
|---|---|---|
| `c_div_neg`, `c_div_neg2`, `c_mod_neg`, `c_mod_ring`: `/` and `%` with a negative number, such as `-7 / 2` and `-7 % 3` | Rounds towards zero: -3 and -1 | Rounds down, as TLC does: -4 and 2 |
| `c_mod_neg2`: `%` with a negative number on the right side | A value | An error, as in TLC |
| `c_twice_nested`, `c_local_nested`: a nested call of an operator with an operator as its argument | A wrong value. TLC has the right one | The right value |
| `c_fold_numbers`, `c_fold_variants`: `fold` over a set, if the result depends on the order | See above | Goes through the set in sorted order |
| `c_mk_map_twice`, `c_mk_map_twice_name`, `c_set_to_map_again`: several values for one key in `Map` or `setToMap` | One of them | An error |
| `c_infinite_finite`: `isFinite` of `Int` and `Nat` | `true` | `false`, as in TLC |
| `c_infinite_powerset`: `Int.powerset().isFinite()` | `true` | An error |
| `c_infinite_in_tuples`, `c_infinite_in_maps`, `c_infinite_in_powerset`, `c_infinite_exclude`, `c_infinite_intersect`: comparing an infinite set with a finite one | An error | The value |
| `c_infinite_one_map`, `c_infinite_times_none`, `c_infinite_no_lists`: a set that is finite, although it is made of `Int` | An error | The value |
| `c_huge_in_tuple`, `c_huge_keys`: a set with a billion elements as a part of another value | The value | An error, since goint would have to list it |
| `c_name_map`, `c_name_fold`: a built-in operator that is passed by its name | An error | The value |

A few mistakes are reported at another place than in Quint, or in another order. This list does not have them.
