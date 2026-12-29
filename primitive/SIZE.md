# How much could the one-shear argument save?

These are estimates for **strict multiset LK** with explicit structural steps and reuse. No complete certificate for the [new argument](../idelta0-primes-proof.pdf) exists yet.

## Measure the part that changes

The old proof has 115,472,649 inferences. The [per-fragment counts](strict/profile.txt) give 92,508,411 in the first fifteen fragments and 22,964,238 in the last. Fragments 4, 9 and 11 are the three interval groups, with 10,810,272 steps combined. The other twelve groups cover short exact sums. These totals include the work of selecting different weights and instantiating the results.

The new sample has $q^{96}<H^{192}$ entries. Its exact counts fit a construction reaching $H^{256}$ using 2,048 literal levels instead of 131,072. To estimate the effect, generate the same single-relation prefix lemma with different depths through [context.py](../lk/leanless/orbit/context.py). Each row below passed the plain strict checker. These counts include the shared setup of this lemma. They exclude the work of specializing it to the actual families of predicates.

| Depth parameter | Literal levels | Inferences |
| ---: | ---: | ---: |
| 9 | 512 | 193,793 |
| 10 | 1,024 | 212,814 |
| 11 | 2,048 | 249,243 |
| 12 | 4,096 | 320,488 |
| 13 | 8,192 | 461,365 |
| 14 | 16,384 | 743,661 |
| 15 | 32,768 | 1,303,994 |
| 17 | 131,072 | 4,659,540 |

To reproduce after installing the generator inputs described in [README.md](README.md), run from lk/ with a new output directory.

```bash
set -euo pipefail
ulimit -s 262144
mkdir calibration
export ORBIT_TOOLS="$PWD/calibration/tools"
bash leanless/orbit/buildtools.sh "$ORBIT_TOOLS"
for d in 9 10 11 12 13 14 15 17; do
    python3 -m leanless.orbit.context "calibration/d$d.lk" "$d"
    "$ORBIT_TOOLS/linecheck" "calibration/d$d.goal" "calibration/d$d.lk"
done
```

## Estimate by differences

Using the measured difference for each of the twelve short-sum groups gives

$$
115{,}472{,}649 - 12(4{,}659{,}540 - 249{,}243) = 62{,}549{,}085.
$$

This holds the remaining work fixed. It assumes that the cost difference survives sharing and pruning in the combined derivation. As a cross-check, the measured difference is about 34.18 steps per level removed, close to the 34-step repeated transition in the strict construction.

If the new sampler removes all three old interval groups, the same calculation leaves 51,738,813 steps **before charging any replacement for those groups**. The second calculation is a way of organizing the estimate. It is neither an upper nor a lower bound. For example, allowing a net saving of 10 million steps elsewhere or a net cost of 20 million steps moves the estimate to roughly 42–72 million. A planning figure of 50–60 million seems plausible if specialization stays cheap. A factor of 64 in literal levels does not scale the whole proof by 64.

The chief unknown is how many separate groups are needed to count the new menus, their translates and the local records used by the decoder. The 1,902,475-step unconditional prefix theorem includes padding, and the 123,707-step reading lemma assumes records. Adding those two counts does not implement a menu. The most useful next measurement would be a full expansion of the estimates for one pair of sections, including the construction of the record tables. The set-sequent translation can save a different fraction here, so no fixed conversion ratio is assumed.
