module jobs {
  var job: str
  var failures: int
  val vars = (job, failures)

  action init = all { job' = "waiting", failures' = 0 }
  action start = all { job == "waiting", job' = "running", failures' = failures }
  action finish = all { job == "running", job' = "done", failures' = failures }
  action crash = all { job == "running", failures < 2, job' = "waiting", failures' = failures + 1 }
  action another = all { job == "done", job' = "waiting", failures' = 0 }
  action step = any { start, finish, crash, another }
  // No step does this.
  action cancel = all { job == "running", job' = "cancelled", failures' = failures }

  invariant few = failures <= 2
  observation failed = failures == 2

  temporal fair = weakFair(start, vars) and weakFair(finish, vars)
  temporal answered = fair implies (job == "waiting" leadsTo job == "done")
  temporal may_stop = job == "waiting" leadsTo job == "done"
  temporal goes_wrong = weakFair(step, vars) implies eventually(failures == 2)
  temporal says_little = weakFair(step, vars) and strongFair(cancel, vars) implies eventually(job == "cancelled")
  temporal mistaken = always([1, 1][failures] > 0)
  temporal too_large = 0.to(1000).forall(i => always(failures <= 2 + i))
}
