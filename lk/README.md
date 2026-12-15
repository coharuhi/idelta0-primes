# Relativized weak pigeonhole principle (WPHP)

**[Read the exact statements the checker verifies](STATEMENTS.md)** · [Check the formulas in Python](statements.py)

**Main theorem.** In $I\Delta_0(R)$, suppose $n>0$ and each of $2n$ inputs is related by $R$ to at least one of $n$ outputs. Then two distinct inputs share an output. The relation $R$ is arbitrary. It may occur in bounded induction formulas. This is the **doubling** form of WPHP.

**Application.** A second proof in $I\Delta_0$ gives a prime above every number and a prime in $(a,a^{11}]$ whenever $a\ge 6$. It includes the needed pigeonhole argument in the language of arithmetic. [How WPHP yields primes](PRIMES.md)

## Quick start

From the repository root, run the following with Python 3.11 or later and g++ with C++17 support. Allow about 2 GiB of disk space and several GiB of RAM.

```sh
cd lk
python3 verify.py targets
python3 restore.py
python3 verify.py
```

The first check compares the small goal files and the [displayed mathematics](STATEMENTS.md) with the same Python specification. Restoration unpacks the two proof files and checks their SHA-256 digests. The last command checks the full WPHP proof first, then the prime proof.

To check just one result after restoration, use the corresponding command from `lk/`.

| Command | What it checks | Certificate |
| --- | --- | --- |
| `python3 verify.py wphp` | Relativized $2n$-to-$n$ WPHP for arbitrary $R$ | `certs/wphp.lk` |
| `python3 verify.py primes` | Both prime statements and their conjunction, with no $R$ | `certs/unbounded.lk` |

The stronger [quantitative WPHP schema](../lean/BoundedPrimes/Relativized/Main.lean) is proved in the Lean project. The WPHP certificate here proves doubling.

## What the checker does

The [C++ checker](prime_verify.cpp) builds the expected formulas independently of the proof writers. It checks the inferences in order and requires the selected sequent to contain exactly the expected formula. In the WPHP proof, `end 47053` selects that sequent after the last `keep`. The [proof format](FORMAT.md) explains how references work.

Both certificates use one-sided LK with shared subproofs, arithmetic axioms, bounded induction and [two derived rules for bounded summation](admissibility.md). The default replay checks five LK templates and derives the rule patterns before using them. The files retain the two derived rules. The checkers and their expansion procedure have no formal verification in Lean or PRA.

| | Relativized WPHP | Primes |
| --- | ---: | ---: |
| Shared proof inferences | 25,545,588 | 26,209,275 |
| Bounded induction instances | 2,681 | 2,733 |
| Syntax declarations | 9,373,184 | 9,541,405 |
| Short / wide summation uses | 3,087 / 32 | 3,087 / 32 |
| Declarations of $R$ | 124 | 0 |
| Proof bytes | 822,334,725 | 843,552,623 |

## Other checks

- `python3 verify.py wphp-python` and `python3 verify.py python` replay the respective final sequents with the separate Python implementation of the surface rules. The latter selects unboundedness. Use `primes` to check both projections.
- `python3 verify.py negative` tests rejection of changed statements and invalid inferences.
- `sha256sum -c SHA256SUMS` checks the [file digests](SHA256SUMS) after restoration.

The two proofs share most of their text. To save space, [restore.py](restore.py) first unpacks the prime certificate, then [recovers](relay.cpp) the original WPHP certificate using the stored differences. This is a storage dependency only. Once restored, the WPHP replay reads its own proof and goal. It needs no prime theorem or proof as a premise.
