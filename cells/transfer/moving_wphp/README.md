# The moving-digit proof of WPHP in strict LK

[Statement](statement.goal) · [Generator](../moving_wphp.py) · [Statement audit](../audit_moving_wphp.py) · [Checker](../../../lk/leanless/orbit/linecheck.cpp) · [Calculus](../../../primitive/strict/Calculus.md)

The conclusion is the [original WPHP goal](../../../lk/certs/wphp.goal), byte for byte.
For every $n>0$, if each $x<2n$ is related to some $y<n$, then two distinct
inputs below $2n$ are related to the same $y<n$. The predicate $R$ is free.
It can appear in bounded induction. There are no assumptions about a field,
a choice function, auxiliary tables or numerical witnesses.

The strict checker accepted the untrimmed proof with the following counts.

| Quantity | Count |
| --- | ---: |
| Inferences | 18,370,463 |
| Bounded inductions | 3,860 |
| Syntax declarations | 2,256,071 |
| ASCII proof bytes | 499,383,996 |

## Replay

From the repository root on Linux, with Bash, Python 3, xz and a C++17 compiler, run

```bash
bash cells/transfer/replay.sh moving_wphp
```

The optional native writer uses the Python development headers.
The script rebuilds the binary polynomial lemmas, expands the primitive
counter inputs, checks the intermediate targets, generates the combined
proof and checks its last sequent. The proof uses shared formulas and
previously derived sequents. The checker receives just the goal and one
ordinary ASCII proof. It has no counting rule or polynomial axioms.

To keep the stream for a separate check, pass a fresh output directory.

```bash
bash cells/transfer/replay.sh moving_wphp ../moving-lk
cmp lk/certs/wphp.goal ../moving-lk/short/padded.goal
../moving-lk/check lk/certs/wphp.goal ../moving-lk/short/padded.lk
```

## Independent check

The separate [Python checker](../../../primitive/decoder/check.py) also accepted
all 18,370,463 steps against the published goal. With the retained output
directory above, run

```bash
ulimit -s 262144
python3 lk/leanless/orbit/claim.py ../moving-lk/short/padded.goal
python3 primitive/decoder/check.py lk/certs/wphp.goal ../moving-lk/short/padded.lk
```

This Python replay used about 3.8 GiB of resident memory. Two builds produced
identical proof bytes. The SHA-256 digest of the stream checked here is
`3dc4d7be72d6615329f1df7a344f9ffdfd1c2c48a28a5917ec7548650c46003d`.
The digest identifies this build. The checkers verify the inferences directly.

## How the proof closes

1. The [collision construction](../collision/README.md) keeps the original
   relation on inputs below $2n$. It builds the [sample and comparison rows](../comparison_merge/README.md)
   and the [signed tests](../query_merge/README.md). [Packed columns](../long_assignment_merge/README.md)
   determine the long bits. A [bounded history](../short_assignment_merge/README.md)
   then chooses the short bits in order.
2. The [quotient field](../residue_field/README.md) and its [binary digits](../binary_field/README.md)
   supply the arithmetic for those tests. At that stage [one irreducible](../irreducible_merge/README.md)
   is the only outstanding mathematical assumption.
3. For $m=H^4$, count primary divisors by [row](../primary_rows/README.md)
   and by [column](../primary_columns/README.md). Comparing [two bands](../primary_mass/README.md)
   forces at least $m$ primary labels. If all their supporting primes were proper,
   each label would have a distinct code below $2H^3<m$. This proves
   [the required irreducible exists](../primary_prime/README.md).
4. The [parameter construction](../tuned_merge.py) supplies all 76 numerical
   facts for a common choice. Existential elimination removes the witnesses.
   The remaining unused universal parameters are instantiated at zero.
   The final universal quantifier binds $n$.

This is the moving-digit implementation with $p^2$ sample indices and guarded
readers. Section 11 of the [revised paper](../../../paper/idelta0-primes-v2.pdf)
describes the differences from its exposition. The target here is doubling
for the free relation. The arithmetic applications are separate.
