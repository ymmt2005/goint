# Do the histories find mistakes in real systems?

[`goint generate`](https://ymmt2005.github.io/goint/data-files.html) chooses histories from a spec, and a test runs the code through them.
Here we measure how many mistakes in the code such a test finds, with models and code that others have written.

| Directory | Code | Model |
|---|---|---|
| [etcd](etcd) | The Raft library of etcd | From the TLA+ model in the repository of the library |
| [tidb](tidb) | The storage engine of the mock of TiKV, which TiDB's client uses for its tests | From PingCAP's TLA+ model of the transactions |
| [kafka](kafka) | The coordinator of consumer groups in kfake, a Kafka cluster for tests | From Jack Vanlightly's TLA+ model of KIP-848 |
| [mongodb](mongodb) | Our own code | MongoDB's TLA+ model of its storage. Only the figures are here |

## How we measure

- **The code is the real one, except for MongoDB, and passes all histories.** Where the source of a model says something else than the code, the model here follows the code or leaves the call out, and a comment says so.
- **A mistake is one wrong idea, in one file.** Some need several edits there. AI agents planted them. They knew the code and the model, but not how goint chooses histories. No mistake was taken out later. Some may never show in any run of the model, so not even all states and all ways would find every one.
- **Some lists were a real test, and others not.** We developed the choice with most of them. Those in `etcd/mistakes/planted3.json` and `tidb/mistakes/planted2.json`, and 40 for MongoDB, were planted later, and nobody looked at them before all rules were
  fixed. The tables call them *unseen*. After that, we changed how goint chooses between equally good steps, for speed and for a limit that failed too early, and not to find more. The figures are those of the code in this repository.
- **Planted mistakes are often easier than real ones.** So `mistakes/real.json` of etcd and TiDB has bugs that the projects once had, with links to the fixes. Agents put them back into the code of today. Where the code has changed since, the bug is adapted (`"how": "adapted"`).
  `"visible": false` marks those that no run of the model can show, since the model leaves out what they need. An agent decided this from the code, before we measured, and the script leaves them out. In each of the two systems, four of the real bugs were also planted by chance.
- **It counts as found if the test fails.**
- **Random runs are the measure.** They have as many steps in all, and up to 100 steps each. For the two smaller Kafka models, it is 25, since everything has happened there early, and longer runs found less. Each step is one of those that are possible in the state, all with the same chance. We made them five times, and give the lowest and the highest number. goint has no command that writes such runs, so this part needs a program of your own.

## What we found

| System | Mistakes | Steps | Found by goint | Found by random runs |
|---|---|--:|--:|--:|
| MongoDB | 40 planted, unseen | 8,064 | **37** | 23–26 |
| Raft, 3 servers | 120 planted | 100,000 | **90** | 88–93 |
| Raft, 3 servers | 20 real bugs | 100,000 | **20** | 20 |
| TiKV | 40 planted, unseen | 75,386 | **35** | 33–35 |
| TiKV | 32 real bugs | 75,386 | **31** | 30–31 |
| Kafka, 2 topics | 40 planted | 17,944 | **40** | 35–39 |
| Kafka, 3 members | 40 planted | 12,954 | **32** | 27–29 |

With a model that is too large to visit, both have 40,000 steps. goint then chooses from random runs, too:

| System | Mistakes | Steps | Found by goint | Found by random runs |
|---|---|--:|--:|--:|
| Raft, 5 servers | 40 planted, unseen | 40,000 | **39** | 33–35 |
| TiKV, larger | 40 planted, unseen | 40,000 | **38** | 36–37 |
| Kafka, larger | 40 planted | 40,000 | **39** | 39–40 |

- **In the models of MongoDB and Kafka, goint finds more** if it can visit all states.
- **In Raft and TiKV, random runs with as many steps are about as good.** Most of these mistakes show in many runs, and what is left hardly shows at all.
- **In models that are too large, it helps to keep the best of 10 random runs**: clearly in Raft, a little in TiKV, and not in Kafka, where nearly everything is found anyway.
- **Real bugs are not harder than planted ones here.** Both ways find nearly all that the models can show.
- **Only goint knows what is missing.** It has visited every state, so it can say that every pair of facts is there, or how many are not. After random runs, nobody knows whether a situation has come up. The results of random runs also differ from try to try.

The README of each directory has all figures.

## Try it

Each directory with code is a Go module of its own, so goint does not depend on these systems. Run this in the root of the repository:

```console
$ (cd oss/etcd && go test .)
$ go run ./cmd/goint generate oss/etcd/goint.yaml
$ python3 oss/measure.py oss/etcd oss/etcd/histories.json
```

- The first command tests the unchanged code with a small setting.
- The second one writes `histories.json` for the largest setting that goint can visit, and `large.json` with random runs for one that is too large. This can take some minutes, and 3 GB of memory.
- The last one tries a file on each mistake. This takes minutes, too.

`go run ./cmd/goint verify --main=s3t2l1m2 oss/etcd/raft.qnt` checks the invariants of a model. Each setting is a module at the end of its file.
