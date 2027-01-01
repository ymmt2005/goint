# MongoDB: the model of the storage

William Schultz and Murat Demirbas describe a TLA+ model of MongoDB's distributed transactions, and how they test the storage engine WiredTiger against a part of it: *Design and Modular Verification of Distributed Transactions in MongoDB*, PVLDB 18(12): 5045–5058, 2025.
Their code is in [mongodb-labs/vldb25-dist-txns](https://github.com/mongodb-labs/vldb25-dist-txns). It has no license, so we do not publish our translation of the model. Only our figures are here.

Their method takes the graph of all states that TLC writes, and covers its states with paths. We did this with our translation, which has the same 490,360 states as their setting with two transactions, two keys and three timestamps.
goint and the paths had to find mistakes in a small storage in memory that we wrote for this. It is not WiredTiger.

With 40 unseen mistakes:

| Method | Steps | Found | Within 5,000 steps |
|---|--:|--:|--:|
| goint | 8,064 | **37** | **31** |
| Paths, 3 tries | 3,068,523 | 35 | 9–12 |
| Random runs, 5 tries | 8,060 | 23–26 | 22–25 |

With the 127 that we developed the choice with, goint finds 112, and random runs 71–84.

- **Paths** go from the start to a state. The longest ones come first, and only those that have a new state count, as in their `testgen.py`. Their script looks for the ways with a function of `networkx`, whose choice depends on the order of the graph. We used it with one
  order, and it found 28 of the 40 mistakes with 3,056,043 steps. The table has something better: a shortest way to each state, chosen by chance.
  Of states that differ only in the names of transactions and keys, their script needs one. We took them all, so there are more steps than with their script. This is in favour of the paths.
- **Within 5,000 steps** counts the mistakes that show in the first 5,000 steps.
