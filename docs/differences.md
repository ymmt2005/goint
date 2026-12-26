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

The exit code of goint is 1 only for a violation, or if no state reaches an `--observation`. For the observations of the module itself, there is only a
warning. A mistake in the arguments or the spec gives 2, and a search that stopped at a limit gives 3. Quint gives 1 for all that it does not call
`[ok]` or `[observed]`.

goint does not have these flags:

- About Java, servers and Apalache's own checking: `--server-endpoint`, `--tlc-config`, `--apalache-version`, `--apalache-config`,
  `--random-transitions`, `--inductive-invariant`.
- About output: `--verbosity`, `--out`, `--out-itf`.
- For the backend Veil: `--proofs`, `--trust-smt`, `--synthesize-invariant`, `--symbolic`, `--mbt`, `--state-constraints`.

It refuses `--temporal`, since it does not check temporal properties.

goint stops at 10 million states or 4 GB of memory, unless `--max-states` and `--max-memory` say something else. TLC goes on, and keeps what
does not fit into the memory on the disk.

goint does not have these operators, and says so if a spec uses one: `chooseSome`, `allLists`, `q::debug`, `apalache::generate`, and the temporal ones.
Those of `run` tests, such as `then` and `expect`, are planned. A definition that nothing uses may have any of them.

## Modules and names

These calls are for `internal/conformance/verify.qnt`, too.

| Flags | Quint with TLC | goint |
|---|---|---|
| `--main=unbounded`: an instance for which an `assume` of its module is false | Ignores the `assume`, and says `[ok]` | Refuses it. It checks every `assume` of the modules that the program uses |
| `--main=leak`: an instance has a variable that it does not export, and there is another one with the same name | Takes one for the other, and finds a violation. `quint run` does not | `[ok]` |
| `--main=exported_instance`: a module exports an instance with a constant | An error, since the constant has no value | `[ok]` |

goint reads this valid text, and Quint refuses it: `def g(x: b): Box[b] = Set(x) [1]`. Quint takes the `[b]` for the start of the next expression.
It is similar with an expression in parentheses on the line after a definition, if an `and` or `or` with a `-` follows. A semicolon after the
definition helps.

## Types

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
- `oneOf` without a `nondet` of its own (`oneof_after_nondet`).

Both refuse these, but for another reason: `option_none_reads`, `chain_of_calls_wrong`, `operator_through_two_twice`. In `then`, `reps` and
`reps_uses`, Quint finds more mistakes: it says that every `then` and `reps` reads the state.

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
