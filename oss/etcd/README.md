# etcd: the Raft library

`raft.qnt` is a model of the [Raft library of etcd](https://github.com/etcd-io/raft), and `raft_test.go` runs the real library through its histories.
The model is derived from `tla/etcdraft.tla` in the repository of the library (Copyright 2024 The etcd Authors, Apache License 2.0). The top of the file says what is changed.

After each step, the test compares the term, the vote, the role, the leader, the terms in the log and the commit index of every server, what a leader knows about the others, the messages, and which committed entries the library has given to the application. Two things about messages:

- A leader sends entries whenever it likes, so the spec chooses when, and which. The test makes these messages itself. Those that the library sends only have to be some that the spec allows. So a leader that never sends anything would pass.
- A refusal of entries has a hint for the leader, which only saves time. The test does not look at it.

The model has only the terms of the entries, so the test does not look at their data.

| Module | Servers | Terms | Entries | Messages at a time | States |
|---|--:|--:|--:|--:|--:|
| `s3t2l1m2` | 3 | 2 | 1 | 2 | 307,769 |
| `s3t2l2m2` | 3 | 2 | 2 | 2 | 10,171,391 |
| `s5c2t3l3m8` | 5 | 3 | 3 | 8 | too many to visit |

| Setting and mistakes | Steps | Mistakes | Found by goint | Found by random runs |
|---|--:|--:|--:|--:|
| `s3t2l1m2`, unseen | 41,997 | 40 | **32** | 32–33 |
| `s3t2l1m2`, the others | 41,997 | 80 | **40** | 36–37 |
| `s3t2l2m2`, all | 100,000 | 120 | **90** | 88–93 |
| `s3t2l2m2`, real bugs | 100,000 | 20 | **20** | 20 |
| `s5c2t3l3m8`, unseen | 40,000 | 40 | **39** | 33–35 |
| `s5c2t3l3m8`, the others | 40,000 | 80 | **63** | 47–54 |

`mistakes/` has 120 planted mistakes, and 33 bugs that the library once had. The model can show 20 of these.

`model/` has the same model and test for [an experiment with models in Go](../../docs/gointml.md). The figures here are not from it.
