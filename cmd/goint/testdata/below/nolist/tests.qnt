module tests {
  import only_tested.* from "only_tested"
  run oneTest = assert(ONE == 1)
}
