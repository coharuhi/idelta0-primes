# A missed prefix edit for the moving-digit decoder

[Goal](statement.goal) · [Strict measurements](strict.txt) · [Set measurements](set.txt) · [Specialization](../missed.py) · [Statement audit](../../Two-ranks/tools/audit_reader.py)

The reader has $N=2^b>1$ states. Its slots are numbered $1,2,4,\ldots,L$, where $L>1$ is a power of two and $b<L$. Write $D(c,k,y)$ for the guarded decoder at address $kN+c$ answering $y<N$. A prefix edit at slot $k$ asks for a state that answers a prescribed value there and keeps every defined earlier answer.

**Theorem.** For some $c,u<N$ and some dyadic $k\le L$ there is no $z<N$ satisfying both

* $D(z,k,u)$, and
* for every dyadic $j<k$ and $w<N$, if $D(c,j,w)$ then $D(z,j,w)$.

Without the guard a raw answer predicate may allow several answers. The guard checks uniqueness in the answer range. The LK proof establishes functionality for the guarded graph and applies the [general reader theorem](../../Two-ranks/proofs/reader/statement.goal). It allows undefined slots.

The [generator](../missed.py) installs the direct [moving-digit test](../digit.py) inside the long decoder. The general derivation is specialized throughout, including inside the bounded inductions. The statement audit checks the numerical hypotheses, the log graph, the guards, all occurrences of the same two bounded predicates and the conclusion. It leaves 17 decoder parameters universally quantified. To use the result in the [final induction](../moved/assumption.goal), we still need the agreement and recovery arguments that give the predicates their intended meaning and turn a missed edit into a sampling bound.

## Check the proof

From the repository root run `bash cells/check.sh`. This reads the two small local `.lk.xz` files, uses the [strict](../../../lk/leanless/orbit/linecheck.cpp) and [set](../../../primitive/set/setcheck.cpp) checkers and compares each conclusion with the same goal. No external data are required.

| Edition | Inferences | Bounded inductions | Shared expressions | Reused premises |
| --- | ---: | ---: | --- | --- |
| Strict | 108,565 | 14 | Yes | Yes |
| Set | 52,809 | 14 | Yes | No |

In both editions the largest induction matrix has 12,781,583 symbols at quantifier depth 91. The largest formula has 51,126,341 symbols when written out.

**Estimate for a different, fully written strict proof.** Trimming the set tree and counting the steps of the strict conversion gives 174,043,650 inferences, 278,394,884,099 sequent tokens and 132,801,050,180 argument tokens. At two bytes per token this would take 822,391,868,558 bytes before record framing. This conversion has only been costed. The verified strict proof above uses sharing. Section 16 of [the paper](../Moving-digit.pdf) reports these figures. The [separate large replay](../../Two-ranks/README.md#re-export-a-literal-proof) used the earlier cell predicate.

## Can we shorten the induction?

The [reversed records construction](../../Two-ranks/notes/path.md) also works as a way to *write down candidate formulas* for this decoder. The record runs backwards so a new transition extends the prefix by one entry. A single universally quantified request checks all three reads needed at each step. The [measurements](path.tsv) use the actual answer predicate extracted from this goal.

| Candidate matrix | Symbols | Quantifier depth |
| --- | ---: | ---: |
| Edit | 30,269 | 94 |
| Diagonal | 32,143 | 103 |
| Edit with grouped quantifiers | 66,723 | 40 |
| Diagonal with grouped quantifiers | 79,264 | 40 |

These are the direct and level-40 rows for the completed reader. The strict literal checker accepted the induction axioms for both rows of each construction, including the two other grouping levels in the table of measurements. **This checks admissibility only.** We still need the base and successor derivations and the connection to the stated theorem. These measurements do not bound the eventual proof size.

To reproduce the syntax checks from the repository root, use a temporary directory.

```bash
set -euo pipefail
ulimit -s 262144
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++17 -O3 -DSTRICT_LK cells/Two-ranks/literal/flatcheck.cpp -o "$tmp/check"
python3 -B cells/Two-ranks/experiments/path.py \
    --source cells/Moving-digit/reader/statement.goal --checker "$tmp/check"
```

## Optional regeneration

After the [upstream rebuild](../../Two-ranks/README.md#rebuild-from-the-arithmetic-project), run these commands from the directory containing `rebuilt` and the two assembled kits. The destination `new-reader` must be fresh.

```bash
set -euo pipefail
ulimit -s 262144
export TWO_RANKS="$PWD/Two-ranks"
export PYTHONPATH="$PWD/rebuilt/prefix/lk"
export ORBIT_TOOLS="$PWD/rebuilt/prefix/tools"
export WPHP_WORK="$PWD/rebuilt/objects"
d="$PWD/new-reader"
mkdir "$d" "$d/short"
python3 -B Moving-digit/missed.py rebuilt/reader/short "$d/short/padded.lk"
cmp "$d/short/padded.goal" Moving-digit/reader/statement.goal
bash "$TWO_RANKS/lk/countsize.sh" "$d" padded
bash "$TWO_RANKS/lk/treelike.sh" "$d"
xz -dc Moving-digit/reader/strict.lk.xz | cmp "$d/padded-strict.lk" -
xz -dc Moving-digit/reader/set.lk.xz | cmp "$d/tree.lk" -
```

The following counts the proposed strict conversion without emitting its records.

```bash
PYTHONPATH="$TWO_RANKS/literal" python3 -B - "$d" <<'PY'
from emit import Proof, small
import strict, sys, trim
d = sys.argv[1]
proof = Proof(d + '/tree.trace', d + '/tree.lk')
trim.run(proof)
print(strict.expand(proof, None, None, {}, small, stats_only=True))
PY
```
