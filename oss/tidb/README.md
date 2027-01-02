# TiDB: the transactions of TiKV

`tikv.qnt` is a model of the transactions of TiKV, and `tikv_test.go` runs a real storage engine through its histories: `mocktikv`, the mock of TiKV in [tikv/client-go](https://github.com/tikv/client-go), with which TiDB's client is tested.
The model is derived from `DistributedTransaction.tla` of [pingcap/tla-plus](https://github.com/pingcap/tla-plus) (by PingCAP, Apache License 2.0). The top of the file says what is changed.

After each step, the test compares the answer of the engine, all locks and all records.

The model leaves two calls out, since the answer of the mock looks like a mistake, and is not that of TiKV: a lock request that comes once more after the prewrite of the key, and the prewrite of a key that somebody else has written after the transaction
began and before it got its pessimistic lock. `tikv.qnt` says what happens there. So nothing here tests them.

On macOS, the library needs a C compiler.

| Module | Clients | Keys | States |
|---|---|--:|--:|
| `test4` | one pessimistic, one optimistic | 1 | 3,026 |
| `mixed` | two pessimistic, one optimistic | 2 | 2,729,042 |
| `test1` | two pessimistic, one optimistic, which writes both keys | 2 | too many to visit |

| Setting and mistakes | Steps | Mistakes | Found by goint | Found by random runs |
|---|--:|--:|--:|--:|
| `mixed`, unseen | 75,386 | 40 | **35** | 33–35 |
| `mixed`, the others | 75,386 | 40 | **39** | 37–38 |
| `mixed`, real bugs | 75,386 | 32 | **31** | 30–31 |
| `test1`, unseen | 40,000 | 40 | **38** | 36–37 |
| `test1`, the others | 40,000 | 40 | **39** | 35–38 |

`mistakes/` has 80 planted mistakes, and 46 bugs that TiKV or one of its two mocks once had. The model can show 32 of these, and `mixed` 31.

`model/` has the same model and test for [an experiment with models in Go](../../docs/gointml.md). The figures here are not from it.
