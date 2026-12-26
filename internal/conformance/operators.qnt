/// The cases of the conformance suite for expressions. Each definition c_* is a case.
/// `go run ./internal/conformance/gen` records what Quint gives for it.
module operators {
  type Vote = Yes(int) | No(int)
  type T = A(int) | B | C({ x: int, y: (int, str) })
  type R = { a: int, b: str }

  var n: int

  pure val r: R = { a: 1, b: "x" }
  pure val m = Map(1 -> "one", 2 -> "two")
  pure val l = [10, 20, 30]
  pure def bad(x: int): bool = x / 0 == x
  pure def ignore(x: int): int = 7
  pure def twice(f: int => int, x: int): int = f(f(x))
  pure def inc(x: int): int = x + 1
  pure def isA(t: T): bool = match t { | A(_) => true | _ => false }

  // ---- Integers ----
  def c_add = 2 + 3
  def c_add_big = 9223372036854775807 + 1
  def c_sub_big = -9223372036854775807 - 2
  def c_big_back = 9223372036854775808 - 1
  def c_mul_big = 4294967296 * 4294967296
  def c_mul_edge = -9223372036854775807 * -1
  def c_neg_big = -(-9223372036854775807 - 1)
  def c_div = 7 / 2
  def c_div_neg = -7 / 2
  def c_div_neg2 = 7 / -2
  def c_div_neg3 = -7 / -2
  def c_div_zero = 7 / 0
  def c_div_edge = (-9223372036854775807 - 1) / -1
  def c_mod = 7 % 3
  def c_mod_neg = -7 % 3
  def c_mod_neg2 = 7 % -3
  def c_mod_zero = 7 % 0
  def c_mod_ring = (1 - 2) % 5
  def c_mod_exact = -6 % 3
  def c_div_exact = -6 / 3
  def c_pow = 2^10
  def c_pow_big = 2^256
  def c_pow_zero = 5^0
  def c_pow_zero_zero = 0^0
  def c_pow_neg = 2^(-1)
  def c_neg = -(3)
  def c_lt = (1 < 2, 2 < 2, 9223372036854775808 < 1)
  def c_lte = (1 <= 2, 2 <= 2, 3 <= 2)
  def c_gt = (1 > 2, 2 > 2, 3 > 2)
  def c_gte = (1 >= 2, 2 >= 2, 9223372036854775808 >= 2)
  def c_big_eq = (2^70 == 2^70, 2^70 == 2^70 + 1, 2^70 - 2^70 == 0)

  // ---- Booleans, and what is evaluated ----
  def c_and = (and { true, true }, and { true, false }, true and false)
  def c_or = (or { false, false }, or { false, true }, false or true)
  def c_iff = (true iff true, true iff false, false iff false)
  def c_implies = (false implies false, true implies false, true implies true)
  def c_not = (not(true), not(false))
  def c_and_lazy = false and bad(1)
  def c_and_strict = bad(1) and false
  def c_or_lazy = true or bad(1)
  def c_or_strict = bad(1) or true
  def c_implies_lazy = false implies bad(1)
  def c_iff_strict = false iff bad(1)
  def c_ite_lazy = if (true) 1 else 1 / 0
  def c_ite_cond = if (bad(1)) 1 else 2
  def c_let_lazy = { val x = 1 / 0 5 }
  def c_let_used = { val x = 1 / 0 x + 1 }
  def c_let_def = { def f(x) = x * 2 f(4) }
  def c_let_shadow = { val x = 1 { val y = x + 1 { val z = y + x z * 10 } } }
  def c_arg_strict = ignore(1 / 0)
  def c_twice = twice(inc, 5)
  def c_twice_lambda = twice(x => x * 3, 5)
  def c_twice_nested = twice(x => twice(y => y + x, x), 1)

  // ---- Sets ----
  def c_set = Set(3, 1, 2, 3, 1)
  def c_set_empty = Set(1).exclude(Set(1))
  def c_set_nested = Set(Set(1, 2), Set(2, 1), Set())
  def c_set_eq = (Set(1, 2) == Set(2, 1), Set(1) == Set(1, 2), Set(1) != Set(2))
  def c_to = 1.to(4)
  def c_to_one = 4.to(4)
  def c_to_empty = 4.to(1)
  def c_to_empty_eq = 4.to(1) == 9.to(2)
  def c_to_eq = (1.to(3) == Set(1, 2, 3), Set(1.to(3)) == Set(Set(3, 2, 1)))
  def c_to_size = 1.to(1000000000).size()
  def c_to_empty_size = 5.to(1).size()
  def c_to_huge_in = 7.in(1.to(2^60))
  def c_in = (1.in(Set(1, 2)), 3.in(Set(1, 2)), 1.in(Set()))
  def c_contains = (Set(1, 2).contains(1), 1.to(3).contains(4), 1.to(3).contains(0))
  def c_contains_set = Set(Set(1, 2)).contains(1.to(2))
  def c_union = Set(1, 3).union(Set(2, 3))
  def c_union_to = 1.to(2).union(4.to(5))
  def c_intersect = Set(1, 2, 3).intersect(2.to(9))
  def c_exclude = 1.to(5).exclude(Set(2, 4, 9))
  def c_subseteq = (Set(1).subseteq(Set(1, 2)), Set(3).subseteq(1.to(2)), Set().subseteq(Set(1)), 1.to(3).subseteq(1.to(3)))
  def c_size = (Set(1, 1).size(), Set().size())
  def c_filter = 1.to(6).filter(x => x % 2 == 0)
  def c_filter_none = 1.to(6).filter(x => x > 9)
  def c_map = 1.to(4).map(x => x / 2)
  def c_map_set = Set(1, 2).map(x => 1.to(x))
  def c_exists = (Set(1, 2).exists(x => x == 2), Set(1).exists(x => x > 5), Set().exists(x => x > 5))
  def c_forall = (Set(1, 2).forall(x => x > 0), Set(1, 2).forall(x => x > 1), Set().forall(x => x > 5))
  def c_exists_strict = Set(1, 2).exists(x => if (x == 1) true else bad(x))
  def c_exists_strict2 = Set(1, 2).exists(x => if (x == 2) true else bad(x))
  def c_forall_strict = Set(1, 2).forall(x => if (x == 1) false else bad(x))
  def c_forall_strict2 = Set(1, 2).forall(x => if (x == 2) false else bad(x))
  def c_fold = 1.to(4).fold(0, (acc, x) => acc + x)
  def c_fold_names = Set("zed", "bob").fold([], (acc, x) => acc.append(x))
  def c_fold_variants = Set(Yes(1), No(2)).fold([], (acc, x) => acc.append(x))
  def c_fold_records = Set({ zz: 1, aa: 2 }, { zz: 2, aa: 1 }).fold([], (acc, x) => acc.append(x.zz))
  def c_fold_numbers = Set(3, 10, -2).fold([], (acc, x) => acc.append(x))
  def c_fold_empty = Set().fold(9, (acc, x) => acc + x)
  def c_flatten = Set(Set(1, 2), Set(2, 3), Set()).flatten()
  def c_flatten_to = Set(1.to(2), 4.to(5)).flatten()
  def c_powerset = 1.to(3).powerset()
  def c_powerset_empty = Set(1).filter(x => x > 1).powerset()
  def c_powerset_size = 1.to(70).powerset().size()
  def c_powerset_in = (Set(1, 2).in(1.to(3).powerset()), Set(4).in(1.to(3).powerset()), Set(1).in(1.to(70).powerset()))
  def c_powerset_eq = Set(1).powerset() == Set(Set(), Set(1))
  def c_tuples = tuples(Set(1, 2), Set("a", "b"))
  def c_tuples3 = tuples(Set(1, 2), Set(true), 1.to(2)).size()
  def c_tuples_empty = tuples(Set(1, 2), Set(1).filter(x => x > 1))
  def c_tuples_in = ((1, 2).in(tuples(1.to(3), 1.to(3))), (1, 7).in(tuples(1.to(3), 1.to(3))))
  def c_tuples_eq = tuples(Set(1), Set(2)) == Set((1, 2))
  def c_destructure = tuples(Set(1, 2), Set(3)).map(((a, b)) => a * b)
  def c_only = Set(5).getOnlyElement()
  def c_only_none = Set(5).filter(x => x > 5).getOnlyElement()
  def c_only_two = Set(5, 6).getOnlyElement()
  def c_lists_up_to = Set(1, 2).allListsUpTo(2)
  def c_lists_up_to_zero = Set(1, 2).allListsUpTo(0)
  def c_is_finite = Set(1).isFinite()
  def c_int_in = (3.in(Int), (-3).in(Int), 3.in(Nat), (-3).in(Nat), 0.in(Nat))
  def c_int_size = Int.size()
  def c_int_map = Int.map(x => x)
  def c_bool = Bool

  // ---- Maps ----
  def c_mk_map = Map(2 -> "b", 1 -> "a")
  def c_mk_map_twice = Map(1 -> "a", 1 -> "b")
  def c_mk_map_twice_name = Map(1 -> "zed", 1 -> "bob")
  def c_map_eq = (Map(1 -> 2, 3 -> 4) == Map(3 -> 4, 1 -> 2), Map(1 -> 2) == Map(1 -> 3))
  def c_map_empty_eq = Map(1 -> 2).keys().exclude(Set(1)).mapBy(x => x) == Set(9).filter(x => x < 1).mapBy(x => x)
  def c_get = m.get(2)
  def c_get_missing = m.get(3)
  def c_get_set_key = Map(Set(1, 2) -> "x").get(1.to(2))
  def c_keys = m.keys()
  def c_map_set_op = m.set(1, "uno")
  def c_map_set_missing = m.set(3, "tres")
  def c_put = m.put(3, "three")
  def c_put_old = m.put(1, "uno")
  def c_put_middle = Map(1 -> 1, 3 -> 3).put(2, 2)
  def c_set_by = Map(1 -> 5).setBy(1, x => x + 1)
  def c_set_by_missing = Map(1 -> 5).setBy(2, x => x + 1)
  def c_map_by = 1.to(3).mapBy(x => x * x)
  def c_set_to_map = Set((1, "a"), (2, "b")).setToMap()
  def c_set_of_maps = Set(1, 2).setOfMaps(Set("a", "b"))
  def c_set_of_maps_size = 1.to(10).setOfMaps(1.to(3)).size()
  def c_set_of_maps_no_key = Set(1).filter(x => x > 1).setOfMaps(Set(1, 2))
  def c_set_of_maps_no_value = Set(1, 2).setOfMaps(Set(1).filter(x => x > 1))
  def c_set_of_maps_nothing = Set(1).filter(x => x > 1).setOfMaps(Set(1).filter(x => x > 1))
  def c_set_of_maps_in = (Map(1 -> 5).in(Set(1).setOfMaps(5.to(6))), Map(1 -> 7).in(Set(1).setOfMaps(5.to(6))), Map(2 -> 5).in(Set(1).setOfMaps(5.to(6))))

  // ---- Lists ----
  def c_list = [3, 1, 3]
  def c_list_eq = ([1, 2] == [1, 2], [1, 2] == [2, 1], [1] == [1, 1])
  def c_nth = (l[0], l[2])
  def c_nth_after = l[3]
  def c_nth_before = l[-1]
  def c_head = l.head()
  def c_head_empty = l.slice(0, 0).head()
  def c_tail = l.tail()
  def c_tail_one = [1].tail()
  def c_tail_empty = l.slice(0, 0).tail()
  def c_length = (l.length(), l.slice(0, 0).length())
  def c_append = l.append(40)
  def c_concat = l.concat([1])
  def c_indices = l.indices()
  def c_indices_empty = l.slice(0, 0).indices()
  def c_slice = l.slice(1, 3)
  def c_slice_empty = l.slice(3, 3)
  def c_slice_after = l.slice(1, 4)
  def c_slice_before = l.slice(-1, 2)
  def c_slice_reversed = l.slice(2, 1)
  def c_replace_at = l.replaceAt(1, 99)
  def c_replace_after = l.replaceAt(3, 99)
  def c_replace_before = l.replaceAt(-1, 99)
  def c_range = range(1, 4)
  def c_range_empty = range(3, 3)
  def c_range_reversed = range(4, 1)
  def c_select = [1, 2, 3, 4].select(x => x > 2)
  def c_foldl = [1, 2, 3].foldl([], (acc, x) => acc.append(x * 2))
  def c_foldl_order = [8, 4, 2].foldl(64, (acc, x) => acc / x)
  def c_foldr = [1, 2, 3].foldr([], (x, acc) => acc.append(x))
  def c_foldr_order = [100, 7, 3].foldr(1, (x, acc) => x - acc)

  // ---- Tuples, records and variants ----
  def c_tuple = (1, "a", true)
  def c_tuple_item = ((1, "a")._1, (1, "a")._2)
  def c_tuple_eq = ((1, 2) == (1, 2), (1, 2) == (2, 1))
  def c_unit = ()
  def c_record = { b: 1, a: "x" }
  def c_record_eq = ({ a: 1, b: 2 } == { b: 2, a: 1 }, { a: 1, b: 2 } == { a: 2, b: 1 })
  def c_field = (r.a, r.b)
  def c_with = r.with("a", 5)
  def c_spread = { ...r, a: 5 }
  def c_spread_two = { ...r, b: "y", a: 5 }
  def c_spread_twice = { ...{ ...r, a: 5 }, a: r.a + 7 }
  def c_field_names = r.fieldNames()
  def c_variant = (A(1), B, C({ x: 1, y: (2, "z") }))
  def c_variant_eq = (A(1) == A(1), A(1) == A(2), A(1) == B, B == B)
  def c_variant_set = Set(A(2), B, A(1), A(2))
  def c_match = [A(3), B, C({ x: 9, y: (1, "") })].foldl([], (acc, t) => acc.append(match t { | A(i) => i | B => 0 | C(c) => c.x }))
  def c_match_other = (isA(A(1)), isA(B))
  def c_match_nested = match A(3) { | A(i) => match A(i + 1) { | A(j) => i * 10 + j | _ => 0 } | _ => 1 }
  def c_string_eq = ("a" == "a", "a" == "b")
  def c_string_set = Set("b", "a", "")
  def c_nested = Map((1, { a: Set(B) }) -> [Set(Set(1)), Set()])

  // ---- Operators that are passed by name ----
  def c_assert = assert(1 + 1 == 2)
  def c_assert_false = assert(1 + 1 == 3)

  // Many calls of a costly definition, with the same arguments and with others.
  pure def weigh(n: int): int = 1.to(3).map(x => x * n).fold(0, (a, b) => a + b)
  pure def weighOnce(n: int): int = 1.to(3).map(x => x * n).fold(0, (a, b) => a + b)
  pure def weighAll(s: Set[int], r: { by: int }): Set[int] = s.map(x => x * r.by).filter(x => x > 2)
  def c_calls_again = 0.to(5999).fold(0, (sum, i) => sum + weigh(i % 100) + weigh(i))
  def c_calls_once = 0.to(8999).filter(i => weighOnce(i) != 6 * i)
  def c_calls_sets = 0.to(99).map(i => weighAll(1.to(i % 3), { by: i % 2 + 1 }))
  // A definition inside an expression, whose operator argument calls it again.
  def c_local_nested = { def f(x: int, h: int => int): int = h(x + 1) + x f(1, y => f(y * 10, z => z)) }
  def c_local_twice = { def f(h: int => int, x: int): int = h(h(x)) f(x => x + 1, f(x => x * 2, 3)) }
  def c_local_capture = 1.to(3).map(i => { def f(x: int): int = x * i { val y = f(2) f(y) + f(i) } })
  def c_local_name = { def f(x: int): int = x + 1 [1, 2].foldl(0, (a, b) => a + f(b)) + Set(1, 2).map(f).size() }

  // Sets that are too large to list, or infinite.
  def c_in_maps_to_int = (Map("a" -> 5).in(Set("a").setOfMaps(Int)), Map("a" -> -5).in(Set("a").setOfMaps(Nat)))
  def c_in_tuples_of_int = ((1, -1).in(tuples(Int, Int)), (1, -1).in(tuples(Int, Nat)))
  def c_tuples_finite = tuples(Int, Set(1)).isFinite()
  def c_tuples_no_size = tuples(Set(1).filter(x => x > 1), 1.to(1073741824)).size()
  def c_to_huge_eq = (1.to(1073741824) == 1.to(1073741824), 1.to(1073741824) == 1.to(1073741825))
  def c_int_eq = (Int == Nat, Int == Int, Int == Set(1), Set(1) == Nat, Int != Set(1))
  def c_int_intersect = Int.intersect(Set(1))
  def c_int_intersect2 = Set(1).intersect(Int)
  def c_int_exclude = Set(1).exclude(Int)
  def c_huge_in_tuple = (1, 1.to(1073741824))._1

  def c_range_big = range(4294967296, 4294967298)
  def c_range_bigger = range(9223372036854775806, 9223372036854775809)
  def c_pow_of_one = (1^4294967296, 0^4294967296, (-1)^4294967296, (-1)^4294967297)

  def c_set_to_map_again = Set((1, 9), (1, 3), (1, 5)).setToMap()
  def c_slice_far = l.slice(0, 1099511627776)
  def c_nth_far = l[1099511627776]

  def c_infinite_subset = (Nat.subseteq(Int), Int.subseteq(Int), Int.subseteq(Nat), Nat.subseteq(Set(1)), Set(1, -1).subseteq(Nat), 1.to(9).subseteq(Nat))
  def c_infinite_maps = (Set(1).setOfMaps(Int) == Set(1).setOfMaps(Int), Set(1).setOfMaps(Nat) == Set(1).setOfMaps(Int), Set(1).setOfMaps(Int).subseteq(Set(1).setOfMaps(Int)))
  def c_infinite_tuples = (tuples(Int, Set(1)) == tuples(Int, Set(1)), tuples(Nat, Set(1)).subseteq(tuples(Int, Set(1))))
  def c_infinite_finite = (Int.isFinite(), Nat.isFinite())
  def c_infinite_powerset = Int.powerset().isFinite()
  def c_infinite_in_tuples = tuples(Int, Set(1)).subseteq(Set((1, 1)))
  def c_infinite_in_maps = Set(1).setOfMaps(Nat).subseteq(Set(Map(1 -> 1)))
  def c_infinite_times_none = tuples(Int, Set(1).filter(x => x > 1)).size()
  def c_infinite_in_powerset = Int.in(Set(1).powerset())
  def c_infinite_exclude = Set((1, 1)).exclude(tuples(Int, Set(1)))
  def c_infinite_intersect = Set((1, 1)).intersect(tuples(Int, Set(1)))
  def c_infinite_no_lists = Int.allListsUpTo(0)
  def c_huge_keys = 1.to(1073741824).setOfMaps(Set(1)).size()
  def c_infinite_one_map = Set(1).filter(x => x > 1).setOfMaps(Int).size()
  def c_huge_in_powerset = 1.to(1073741824).in(Set(1, 2).powerset())
  // The fields must not be taken for those of another record.
  def c_field_comma = (Rec("a", 1, "b", 2).b, Rec("a,b", 1) == Rec("a,b", 1))
  // An error for a later element counts, also after a hit.
  def c_exists_get = Set(1, 2).exists(x => Map(1 -> true).get(x))
  def c_exists_nth = Set(0, 1).exists(x => [true].nth(x))
  def c_exists_head = Set(0, 1).exists(x => (if (x == 0) [true] else []).head())
  def c_exists_assert = Set(1, 2).exists(x => assert(x == 1))
  def someOf(f: int => bool): bool = Set(1, 2).exists(x => f(x))
  def someOfNamed(f: int => bool): bool = Set(1, 2).exists(x => Set(x).exists(f))
  def someOfPassed(f: int => bool): bool = Set(1, 2).exists(f)
  def c_exists_passed = someOfPassed(x => 10 / (2 - x) > 5)
  def c_exists_call = someOf(x => 10 / (2 - x) > 5)
  def c_exists_named = someOfNamed(x => 10 / (2 - x) > 5)
  // A definition whose results are kept, with an argument that is too large to list.
  pure def countIn(s: Set[int], n: int): int = 0.to(9).filter(x => (x * n).in(s)).map(x => x + n).fold(0, (a, b) => a + b)
  def c_calls_huge = countIn(1.to(1099511627776), 3) + countIn(1.to(1099511627776), 4)

  def c_name_map = Set(Set(1), Set(2)).map(getOnlyElement)
  def c_name_fold = [1, 2, 3].foldl(0, iadd)
  def c_name_def = Set(1, 2).map(inc)

  // CASES
  action step = n' = n
}
