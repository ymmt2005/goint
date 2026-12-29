// A lock that processes take without a queue.
module lock {
  // ANCHOR: model
  val Processes = Set("us", "others")

  // The process that has the lock, or "" if it is free.
  var holder: str

  action init = holder' = ""
  action enter(p) = all { holder == "", holder' = p }
  action leave = all { holder != "", holder' = "" }
  action step = any {
    leave,
    { nondet p = Processes.oneOf() enter(p) },
  }
  // ANCHOR_END: model

  // ANCHOR: weak
  temporal weak = weakFair(leave, holder) and weakFair(enter("us"), holder)
    implies always(eventually(holder == "us"))
  // ANCHOR_END: weak

  // ANCHOR: strong
  temporal strong = weakFair(leave, holder) and strongFair(enter("us"), holder)
    implies always(eventually(holder == "us"))
  // ANCHOR_END: strong
}
