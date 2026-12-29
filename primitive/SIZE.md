# How much could the one-shear argument save?

The estimates below distinguish **strict multiset LK** from **set LK**. Both editions reuse previously proved sequents. No complete certificate for the [new argument](../idelta0-primes-proof.pdf) exists yet.

The [measured symbol counts of the existing proofs](size/README.md) answer a separate question. Reducing the number of literal levels can have a much larger effect on depth than on step count.

## Updated estimate with 512 levels

The [new counter](size/COUNTER.md) reaches $H^{192}$ at 512 levels. The original 2,048-level experiment and the projection method are preserved below. Replacing the standalone counter frame in the same twelve-group model gives the following estimates.

| Quantity | Strict LK | Set LK |
| --- | ---: | ---: |
| Pruned standalone 512-level frame, measured | 87,854 | 35,615 |
| Projected total with other costs fixed | 61,909,677 | 14,200,270 |
| Projected residual if the old interval groups disappear, before paying for replacements | 51,099,405 | 10,192,070 |

A path through twelve old blocks accounts for $12\cdot131{,}072=1{,}572{,}864$ quantifiers out of the measured maximum matrix rank of 1,575,790, **if** it traverses each block in full. Replacing only those levels in this model gives $2{,}926+12\cdot512=9{,}070$. This illustrates the potential saving on that path. Other paths, including interval groups, could become deeper, and the new proof may have different dependencies. No complete rank or expanded symbol count follows from this calculation.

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

## Repeat after proof pruning

From the repository root with the same inputs installed, run `bash primitive/calibrate.sh`. This [experiment](calibrate.sh) builds a fresh counter, measures the original proof, prunes it in two different ways and verifies both outputs against its goal. The set edition uses the same general identity and set contexts as the complete set proof. The tables count inferences, not syntax declarations or references.

| Depth | Levels | Strict before pruning | Strict after pruning | Set after pruning |
| ---: | ---: | ---: | ---: | ---: |
| 11 | 2,048 | 249,243 | 142,714 | 64,413 |
| 15 | 32,768 | 1,303,994 | 1,196,479 | 620,228 |
| 17 | 131,072 | 4,659,540 | 4,551,435 | 2,390,910 |
| Difference, 17 minus 11 | 129,024 | 4,410,297 | 4,408,721 | 2,326,497 |

The difference per level removed is 34.17 steps in strict LK and 18.03 in set LK. The two 2,048-level projections below use the respective measured differences, without assuming the two editions shrink in the same proportion.

## Estimate the effect on doubling

Suppose twelve short-sum groups survive, each saving about as much as the standalone lemma. Hold all other costs fixed for the moment. For strict LK this gives

$$
115{,}472{,}649 - 12(4{,}551{,}435 - 142{,}714) = 62{,}567{,}997.
$$

For set LK the corresponding [fragment counts](set/profile.txt) give a much smaller residual.

| Calculation | Strict LK | Set LK |
| --- | ---: | ---: |
| Existing proof, measured | 115,472,649 | 42,463,810 |
| Projected saving in the twelve groups | 52,904,652 | 27,917,964 |
| Projected size with everything else fixed | 62,567,997 | 14,545,846 |
| Present interval groups, measured | 10,810,272 | 4,008,200 |
| Projected size if those groups disappear, **before paying for replacements** | 51,757,725 | 10,537,646 |

A planning estimate is **50–60 million strict steps or around 15 million set steps** if the number of groups stays comparable and the new interval and sampling work fits roughly within the previous cost. These figures are sensitive to specialization, sharing and how the work is grouped. Neither column is a bound.

The most promising saving comes from the smaller exact counts. The new decoder and fold can affect the remaining proof in either direction. A factor of 64 in literal levels does not scale the whole proof by 64. The main unknown is the cost of constructing the records for menus of many tests and their translates. The 1,902,475-step unconditional prefix theorem includes padding. The 123,707-step reading lemma assumes records. Adding their counts does not implement a menu.

A useful next measurement would be a full expansion for one pair of sections, including the construction of the record tables.
