# Removing summation rules from the free-relation proof

Research snapshot of 28 December 2026. **The requested unrestricted primitive proof remains incomplete.** Two levels of short sums have been expanded inside the actual proof. The wide replacement has its own primitive proofs of the counter, the numerical bounds, the sampling argument under local hypotheses, and the interval rules under a flatness hypothesis. The specialization linking those hypotheses is still missing.

## Which theorem?

Write $[n]=\{0,\ldots,n-1\}$. The goal in `certs/wphp.goal` is exactly

$$
\forall n>0\,\left[(\forall x<2n\,\exists y<n\ R(x,y))
\longrightarrow \exists x,z<2n\,\exists y<n\,
(R(x,y)\land R(z,y)\land x\ne z)\right].
$$

$R$ is a free binary predicate in the language of induction. A row may contain many values. We use ordinary one-sided classical LK with equality, arithmetic axioms, bounded induction, cuts and reuse of earlier sequents. Expressions can share syntax. There is no cost model in which one application of a summation schema counts as a primitive inference. The intended endpoint is a digital proof of this one sentence accepted by the small checker.

## What was replayed

| Goal | Inferences | Bounded inductions | Short calls | Wide calls |
|---|---:|---:|---:|---:|
| Original unrestricted WPHP | 25,532,571 | 2,681 | 3,087 | 32 |
| Unrestricted WPHP after the first level | 98,953,444 | 2,724 | 2,917 | 32 |
| Unrestricted WPHP after the second level | 175,625,973 | 2,767 | 2,849 | 32 |
| Prototype, one arbitrary weight predicate | 65,464,954 | 41 | 0 | 0 |
| First 170 short instances together | 69,825,467 | 42 | 0 | 0 |
| First 238 short instances together | 150,110,623 | 86 | 0 | 0 |
| WPHP under the fixed size guard below | 665,198 | 58 | 0 | 0 |

Only the first three rows use the extended checker. The rows overlap, so their counts should not be added. In the first two layers, 238 theorem applications, 11,664 graph declarations, 10,271 identity uses and 106 equality transports were dealt with. Incorporation in the original suffix is crucial. A proof of general summation laws alone would leave open whether the graphs agree with the uses under binders, negation, substitution and induction.

The strict C++ checker accepted the joint proof in 6 min 27 s from plain files. The extended checker accepted the two-level WPHP stream in 7 min 19 s. The unchanged Python primitive checker accepted the prototype in 11 min 16 s and the first level in 16 min 3 s. A second Python replay of the joint proof with shared masks and memoized substitution was killed under memory pressure after 22 million syntax nodes. It ran concurrently with an interval check. That run supplies no final verdict. Timings are observations on this worker. They exclude proof generation and decompression. Independent implementations can have independent bugs.

## The guarded results

The small package contains two direct WPHP theorems with the exact same free $R$. Write $L(x)=\lfloor\log_2 x\rfloor$ for $x>0$.

* `wphp_size.lk` gives WPHP for every positive $n\le y$ whenever $y,X>0$ and $(L(y)+3)^2\le L(X)$. It proves totality, uniqueness and the binary recursion equations of the arithmetic log graph in the same conclusion. Its 565,414 primitive inferences use 58 bounded inductions.
* `wphp_range.lk` specializes this to $0<n\le 2^{2^{128}}$. The upper endpoint is a concrete term formed by 128 successive squarings starting at 2. A very large numeral does not discharge the universal quantifier over all sizes. The proof uses no assumption of total variable exponentiation.

The arithmetic witnesses make the short injection-iteration and path-diagonalization records fit. `tiny.lk` is the underlying theorem with the explicit tape conditions. The extra files on primes are independent applications carried along for reference. For example, `finite.lk` derives a prime in $(a,a^{11}]$ when $6\le a\le 2^{2^{128}}$. These arithmetic applications do not address the missing universal step.

## Two methods and the outstanding work

1. [Stabilization and specialization](Stabilization.md) explains how one proof of growth can serve all heights, then many actual predicates. A straightforward next experiment would cover the 184 third-level short uses. The present generator handles exactly the first two levels. In the original proof the maximum nesting depth is 12. The first wide graph enters at depth 4.
2. [The interval construction](FlatAverages.md) explains how to replace the specific wide averages by counts on a much shorter product sample. It gives the mathematical specialization and identifies each missing LK argument. [Prediction](Prediction.md) and [weighted thinning](Thinning.md) document the primitive selection bounds.

The two methods are complementary. The wide result would change some of the weight expressions. The actual tagged catalogues would then have to be regenerated. The number of layers alone gives no reliable final inference count or memory bound.

## How to check

In the research bundle change to the `lk` directory. Python 3 and the standard library suffice for the following checks.

```sh
python3 -m leanless.audit wphp_range wphp_size
python3 -m leanless.audit product
python3 -m leanless.audit interval
python3 -m leanless.audit
```

The last command checks the regular suite. The larger interval replay is a separate command to keep memory low. The audit reconstructs the mathematical targets using only `check.py` constructors, checks equality to the supplied goals and replays the proofs. For arithmetic logs it extracts only the bounded, oracle-free definition and requires the specified characterizing laws as proven conjuncts. Uncached substitution can be very slow on shared terms. For direct inspection start with the following small example.

```sh
python3 check.py certs/narrow/lifts.goal certs/narrow/lifts.lk
g++ -std=c++17 -O3 leanless/strict.cpp -o strict
./strict certs/narrow/interval.goal certs/narrow/interval.lk
```

The unrestricted proof necessarily fails at the first unexpanded derived instruction under either strict checker. As a different negative test, checking the range proof against `certs/wphp.goal` fails at the end because the guarded formula is different.

Run `python3 -m leanless.controls` to test both checkers on valid and invalid inferences, including capture, the eigenvariable condition, illegal induction and the guarded goal mismatch. The Python check uses a substitution cache for the last large comparison. The freshly extracted large archive also passed the strict joint replay from its compressed stream in 5 min 58 s.

See [reproduction instructions](Reproduce.md) for regeneration from upstream and the distinction between the stand-alone proofs and the patch. No Lean kernel or tactic engine is part of these replays.
