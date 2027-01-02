# Kafka: consumer groups

`consumergroup.qnt` is a model of the protocol for consumer groups of KIP-848, and `consumergroup_test.go` runs a real coordinator through its histories: that of
`kfake`, the Kafka cluster for tests in [franz-go](https://github.com/twmb/franz-go) (Copyright Travis Bischel, BSD 3-Clause License).
The model is derived from `consumer_group_protocol.tla` of [Vanlightly/kafka-tlaplus](https://github.com/Vanlightly/kafka-tlaplus) (Copyright 2022 Jack Vanlightly, MIT License). The top of the file says what is changed.
The licenses of the two are in [LICENSE-kafka-tlaplus](LICENSE-kafka-tlaplus) and [LICENSE-franz-go](LICENSE-franz-go). The second one is for the pieces of code in `mistakes/`.

After each step, the test compares the answer of the coordinator, the state and epoch of the group, and what each member has, shall have and must still give up.

| Module | Members | Topics | States |
|---|--:|--:|--:|
| `m2p34e6` | 2 | 1 | 48,523 |
| `m2t2e4` | 2 | 2 | 1,397,364 |
| `m3p3e5` | 3 | 1 | 1,326,663 |
| `m3t2e6` | 3 | 2 | too many to visit |

| Setting | Steps | Mistakes | Found by goint | Found by random runs |
|---|--:|--:|--:|--:|
| `m2t2e4` | 17,944 | 40 | **40** | 35–39 |
| `m3p3e5` | 12,954 | 40 | **32** | 27–29 |
| `m3t2e6` | 40,000 | 40 | **39** | 39–40 |

`mistakes/` has 40 planted mistakes, and none that kfake once had.

`model/` has the same model and test for [an experiment with models in Go](../../docs/gointml.md). The figures here are not from it. Its settings "one topic", "two topics", "three members" and "large" are `m2p34e6`, `m2t2e4`, `m3p3e5` and `m3t2e6`.
