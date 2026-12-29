/// Questions about the meaning of temporal properties. Each one is a definition that starts with p_, on one line. TLC gets the module with only one of them, since one that it refuses
/// makes it refuse the whole module. TLC should stop with a mistake for those that start with p_mistake_.

/// The step exchanges x and y, so it never changes the set of both.
module swap {
  var x: int
  var y: int
  action init = all { x' = 1, y' = 2 }
  action swap = all { x' = y, y' = x }
  action step = swap
  action onlyX = all { x == 1, x' = 2 }
  action never = all { x == 1, x' = 7, y' = 7 }
  temporal p_no_fairness = eventually(x == 2)
  temporal p_tuple = weakFair(step, (x, y)) implies eventually(x == 2)
  temporal p_set = weakFair(step, Set(x, y)) implies eventually(x == 2)
  temporal p_set_of_one = weakFair(step, Set(x)) implies eventually(x == 2)
  temporal p_nested_tuple = weakFair(step, ((x, y), x)) implies eventually(x == 2)
  temporal p_keep_set = always((x > 5).orKeep(Set(x, y)))
  temporal p_keep_tuple = always((x > 5).orKeep((x, y)))
  temporal p_mistake_open_variable = weakFair(onlyX, (x, y)) implies eventually(x == 2)
  temporal p_other_variable = weakFair(onlyX, x) implies eventually(x == 2)
  temporal p_takes_by_another_action = weakFair(onlyX, x) implies always(eventually(x == 1))
  temporal p_action_that_never_happens = weakFair(never, (x, y)) implies false
  temporal p_strong_that_never_happens = strongFair(never, (x, y)) and weakFair(step, (x, y)) implies false
  temporal p_enabled_though_never_taken = enabled(never)
  temporal p_action_alone = swap
  temporal p_strong = strongFair(swap, (x, y)) implies always(eventually(x == 2))
  temporal p_must_change = always(eventually(swap.mustChange((x, y))))
  temporal p_fairness_as_goal = weakFair(step, (x, y))
  temporal p_strong_implies_weak = strongFair(swap, (x, y)) implies weakFair(swap, (x, y))
  temporal p_next_alone = eventually(next(x) == 2)
  temporal p_next_under_always = always(next(x) != x)
}

/// It counts to 3 and can go back, or do nothing.
module counter {
  var x: int
  var s: Set[int]
  action init = all { x' = 0, s' = Set(1) }
  action up = all { x < 3, x' = x + 1, s' = s }
  action reset = all { x == 3, x' = 0, s' = s }
  action same = all { x' = x, s' = s }
  action jump(i) = all { x == i, x' = 0, s' = s }
  action nothing = { nondet i = Set(1).filter(j => j > 1).oneOf()  all { x' = i, s' = s } }
  action bad = all { List(1, 2, 3).nth(x - 1) > 0, up }
  action step = any { up, reset, same }
  val vars = (x, s)
  val n = x + 1
  def isAt(v, k) = v == k
  temporal fairUp = weakFair(up, vars)
  temporal goesOn = fairUp and weakFair(reset, vars)
  temporal reach(v, k) = eventually(v == k)
  temporal both(p, q) = eventually(p) and eventually(q)
  temporal grows(v) = always((next(v) == v + 1).orKeep(vars))
  temporal p_step_that_changes_nothing = weakFair(same, vars) implies eventually(x == 3)
  temporal p_enabled_without_change = always(enabled(same))
  temporal p_enabled_iff = always(enabled(up) iff x < 3)
  temporal p_enabled_with_condition = Set(0, 1).forall(i => always(eventually(enabled(all { x == i, up }))))
  temporal p_fairness_for_all = Set(1, 2).forall(i => weakFair(jump(i), vars)) and fairUp implies eventually(x == 3)
  temporal p_strong_reset = strongFair(reset, vars) and fairUp implies always(eventually(x == 0))
  temporal p_no_reset = fairUp implies always(eventually(x == 0))
  temporal p_goes_on = goesOn implies always(eventually(x == 0)) and always(eventually(x == 3))
  temporal p_each_goal = goesOn implies Set(0, 1, 2, 3).forall(i => always(eventually(x == i)))
  temporal p_some_goal_fails = goesOn implies Set(0, 1, 5).forall(i => always(eventually(x == i)))
  temporal p_leads_to = goesOn implies (x == 1 leadsTo x == 0)
  temporal p_leads_to_unfair = x == 1 leadsTo x == 2
  temporal p_chain = always(x == 1 implies eventually(x == 2 and eventually(x == 3)))
  temporal p_fair_chain = fairUp implies always(x == 1 implies eventually(x == 2 and eventually(x == 3)))
  temporal p_expression = weakFair(up, x + 1) implies eventually(x == 1)
  temporal p_argument_by_name = goesOn implies reach(x, 2)
  temporal p_expression_by_name = goesOn implies reach(x + 1, 3)
  temporal p_value_by_name = goesOn implies { val m = x + 1  eventually(m == 3) }
  temporal p_value_not_kept = eventually(always({ val m = x  m == 0 }))
  temporal p_next_by_name = grows(x)
  temporal p_next_of_expression = grows(x + 1)
  temporal p_next_of_local = { val m = x  always((next(m) == m + 1 or next(m) == 0).orKeep(vars)) }
  temporal p_next_of_definition = always((next(n) <= 4).orKeep(vars))
  temporal p_operators_as_arguments = goesOn implies both(isAt(x, 1), isAt(x, 2))
  temporal p_temporal_arguments = goesOn implies both(always(eventually(x == 1)), x == 2)
  temporal p_first_state = x == 0
  temporal p_first_state_false = x == 1
  temporal p_exists = Set(1, 2).exists(i => always(x != i))
  temporal p_exists_eventually = goesOn implies Set(7, 2).exists(i => eventually(x == i))
  temporal p_forall_state = s.forall(i => eventually(x == i))
  temporal p_forall_state_condition = always(s.forall(i => x >= i - 1))
  temporal p_iff = eventually(x == 1) iff eventually(x == 2)
  temporal p_iff_written_out = (eventually(x == 1) implies eventually(x == 2)) and (eventually(x == 2) implies eventually(x == 1))
  temporal p_mutual = (always(eventually(up.mustChange(x))) implies always(eventually(reset.mustChange(x)))) and (always(eventually(reset.mustChange(x))) implies always(eventually(up.mustChange(x))))
  temporal p_if = if (x == 0) always(x >= 0) else false
  temporal p_if_state = always(if (x == 0) x < 1 else x > 0)
  temporal p_fairness_below = always(fairUp) implies eventually(x == 3)
  temporal p_not_fair = not(fairUp) implies eventually(always(x != 3))
  temporal p_persists = goesOn implies eventually(always(x > 0))
  temporal p_keep_forever = eventually(always((next(x) >= x).orKeep(vars)))
  temporal p_keep_below_and = always((next(x) >= 0).orKeep(vars) and x >= 0)
  temporal p_keep_below_or = always((next(x) == x + 1).orKeep(vars) or x == 3)
  temporal p_keep_below_implies = always(x == 0 implies (next(x) == 1).orKeep(vars))
  temporal p_keep_for_all = always(Set(0, 1).forall(i => (next(x) != i + 5).orKeep(vars)))
  temporal p_keep_all_inside = always((Set(0, 1).forall(i => next(x) != i + 5)).orKeep(vars))
  temporal p_keep_under_eventually = eventually((next(x) == 1).orKeep(vars))
  temporal p_change_under_always = always(up.mustChange(vars))
  temporal p_change_leads_to = up.mustChange(vars) leadsTo x == 0
  temporal p_not_keep = eventually(not((next(x) == x + 1).orKeep(vars)))
  temporal p_change_once = goesOn implies eventually(reset.mustChange(x))
  temporal p_not_action = always(not(reset).orKeep(vars))
  temporal p_action_implies = always((reset implies next(x) == 0).orKeep(vars))
  temporal p_tautology = always(x == 0) implies always(x == 0)
  temporal p_leads_to_itself = x == 1 leadsTo x == 1
  temporal p_choice_from_nothing = always(nothing.orKeep(vars))
  temporal p_condition_changes = goesOn implies always(eventually((x == 0).mustChange(vars)))
  temporal p_condition_without_change = goesOn implies always(eventually((x == 0).mustChange(s)))
  temporal p_guarded = always(x == 0 or List(1, 2, 3).nth(x - 1) == x)
  temporal p_mistake_guard_outside = x == 0 or always(List(1, 2, 3).nth(x - 1) == x)
  temporal p_mistake_in_a_part = always(x == 0 or eventually(List(1, 2, 3).nth(x - 1) == x))
  temporal p_mistake_in_state = always(List(1, 2, 3).nth(x - 1) == x)
  temporal p_mistake_in_fairness = weakFair(any { bad, up }, vars) implies eventually(x == 3)
  temporal p_mistake_in_strong_fairness = strongFair(any { bad, up }, vars) implies eventually(x == 3)
  temporal p_mistake_in_enabled = always(enabled(bad) implies x < 3)
  temporal p_one_way_is_enough = always(enabled(any { up, bad }) implies x < 3)
  temporal p_mistake_in_keep = always((List(1, 2, 3).nth(x - 1) == x).orKeep(vars))
  temporal p_mistake_in_change = always(eventually((List(1, 2, 3).nth(x - 1) == x).mustChange(vars)))
}

/// The step stops at 2, and an initial state is a choice.
module stops {
  var x: int
  action init = { nondet i = Set(0, 1).oneOf()  x' = i }
  action step = all { x < 2, x' = x + 1 }
  action pick = { nondet i = Set(0, 1, 2).oneOf()  x' = i }
  temporal p_reaches_end = weakFair(step, x) implies eventually(always(x == 2))
  temporal p_starts_twice = eventually(x == 0)
  temporal p_step_is_pick = always(pick.orKeep(x))
  temporal p_pick_enabled = always(enabled(pick))
  temporal p_fair_pick = weakFair(pick, x) implies always(eventually(x == 0))
  temporal p_no_step_at_end = always(enabled(step))
}

/// Two processes can crash, and are fair only while they are up.
module crashes {
  const COME_BACK: bool
  var up: int -> bool
  var turns: int -> int
  val vars = (up, turns)
  pure val P = Set(0, 1)
  action init = all { up' = P.mapBy(p => true), turns' = P.mapBy(p => 0) }
  action work(p) = all { up.get(p), turns' = turns.set(p, 1 - turns.get(p)), up' = up }
  action crash(p) = all { up.get(p), up' = up.set(p, false), turns' = turns }
  action back(p) = all { COME_BACK, not(up.get(p)), up' = up.set(p, true), turns' = turns }
  action step = { nondet p = P.oneOf()  any { work(p), crash(p), back(p) } }
  def worked(p) = turns.get(p) == 1
  temporal fair = P.forall(p => always(up.get(p)) implies strongFair(work(p), vars))
  temporal fairInTheEnd = P.forall(p => eventually(always(up.get(p))) implies strongFair(work(p), vars))
  temporal works = fair implies P.forall(p => always(up.get(p)) implies always(eventually(worked(p))))
  temporal worksOrDown = P.forall(p => eventually(not(up.get(p))) or strongFair(work(p), vars)) implies P.forall(p => always(eventually(worked(p))) or eventually(not(up.get(p))))
  temporal worksAnyway = fair implies P.forall(p => always(eventually(worked(p))))
  temporal upInTheEnd = fair implies P.forall(p => eventually(always(up.get(p))) implies always(eventually(worked(p))))
  temporal fairUpInTheEnd = fairInTheEnd implies P.forall(p => eventually(always(up.get(p))) implies always(eventually(worked(p))))
  temporal oneStays = fair and (always(up.get(0)) or always(up.get(1))) implies P.exists(p => always(eventually(worked(p))))
}

/// goint can say eventually(always(up)) in place of always(up) here.
module stay_down {
  import crashes(COME_BACK = false).*
  temporal p_works = works
  temporal p_works_or_down = worksOrDown
  temporal p_works_anyway = worksAnyway
  temporal p_up_in_the_end = upInTheEnd
  temporal p_fair_up_in_the_end = fairUpInTheEnd
  temporal p_one_stays = oneStays
}

/// Here, these are not the same.
module come_back {
  import crashes(COME_BACK = true).*
  temporal p_works = works
  temporal p_works_or_down = worksOrDown
  temporal p_works_anyway = worksAnyway
  temporal p_up_in_the_end = upInTheEnd
  temporal p_fair_up_in_the_end = fairUpInTheEnd
  temporal p_one_stays = oneStays
}
