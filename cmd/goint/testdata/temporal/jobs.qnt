module jobs {
  const MAX: int
  var job: str
  var failures: int
  val vars = (job, failures)
  action init = all { job' = "waiting", failures' = 0 }

  //goint:mutant a job never starts
  //@breaks answered, says_little, assumes_too_much
  //@- job == "waiting", job'
  //@+ job == "nobody", job'
  action start = all { job == "waiting", job' = "running", failures' = failures }

  //goint:mutant a job waits again after it is done
  //@breaks ends
  //@- job == "running", job' = "done"
  //@+ job == "running", job' = "waiting"
  action finish = all { job == "running", job' = "done", failures' = failures }

  //goint:mutant a job can fail more often
  //@breaks few
  //@- failures < MAX
  //@+ failures < 4
  action crash = all { job == "running", failures < MAX, job' = "waiting", failures' = failures + 1 }
  action step = any { start, finish, crash }
  action retire = all { job == "done", job' = "retired", failures' = 0 }
  action cancel = all { job == "running", job' = "cancelled", failures' = 0 }

  invariant few = failures <= 2
  temporal fair = weakFair(start, vars) and weakFair(finish, vars)
  temporal answered = fair implies (job == "waiting" leadsTo job == "done")
  temporal ends = fair implies eventually(always(job == "done"))
  temporal may_stop = eventually(job == "done")
  temporal assumes_too_much = weakFair(retire, vars) and fair implies eventually(job == "retired")
  temporal says_little = strongFair(cancel, vars) and fair implies eventually(job == "done")
}

module two_failures { import jobs(MAX = 2).* }
module any_failures {
  import jobs(MAX = 2).*
  action crash_again = all { job == "running", job' = "waiting", failures' = 1 }
  action careless = any { step, crash_again }
}
