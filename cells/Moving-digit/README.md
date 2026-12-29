# The moving digit

Addendum to [Two ranks suffice](../Two-ranks/Two-ranks.pdf), 29 December 2026. Start with [The moving digit](Moving-digit.pdf). The generator and the two final inductions use the new moving digit. The [new missed-edit proof](reader/README.md) specializes the reader to this version of the cell test. Both editions of the reader can be checked directly from the repository.

**Both implications are conditional.** Their antecedents require the existence of parameters meeting the eight conditions. Each consequent is precisely the free-relation doubling statement. There are no rules for sampling, counting, fields or games in the checker. A proof of the antecedent in primitive LK is still needed.

## Standalone check

For the four literal streams, [assemble the kits](../README.md#optional-literal-proof-kits) first and change to the assembled `Moving-digit` directory.

Use 64-bit little-endian Linux, a C++17 compiler, Bash, Python 3.10 or later and the Zstandard command line tool. From this directory use

```bash
sha256sum --strict -c SHA256SUMS
bash replay.sh
python3 tools/look.py moved/target.bin --consequent
```

The replay tests the small digit configurations, reconstructs the form of both implications, checks the expanded binary goals and checks four proof trees. The code giving the formal rules is `literal/flatcheck.cpp` from the main kit. The same account of the checker is included in `Format.md`. Here the two directories are `moved` for the direct version and `movedpack` for the grouped one. The entries `set.txt` and `strict.txt` are expected replay reports. All comparisons use complete syntax. The files with suffix `.zst` are compressed for storage. To see the text of the antecedent in declaration form, open `assumption.goal`. The additional raw tree and trace files are for optional regeneration.

## Coding changes

Start from the parameters of `notes/Encoding.md` in the primary kit. Set $k=\log_2 K$, $q=K^2$ and $J$ as in the addendum. The following variable indices have new values or interpretations.

* Index 8 is $q=K^2$. The numerical parameters at 11 and 12 are computed with this radix.
* Index 13 is $2k(J+1)$, the bit position at which the field pairs start.
* Index 14 is $6v$, the number of ticks for replacing one shift by the next. The design row width at 16 remains $3v$.
* Index 34 is a list of $J+1$ masks of width $3v$. Mask $l<J$ addresses $x_l,x_{l+1},b_l,c_l$ in this order. Padding bits are zero. The final mask has zero bits except possibly in its first $2k$ positions.

The first $3v$ ticks remove the incoming mask, the next $3v$ apply the outgoing mask. The rule costs $C=KU/(16H)$ in the scaled comparison. Here $U=p^2$. The list and the old description at the two scales must be constructed for this family of tests. The witness for success guesses $m<K$, checks $m^2\le x_j$ and requires $K-m$ colors. For the source index, the place $K^2q^j$ in the original implementation is already the correct $q^{j+1}$. The formula building code is in `digit.py`.

## Optional regeneration

After following the primary kit's optional `rebuild.sh` instructions, set `TWO_RANKS` to the absolute path of the primary kit and `PYTHONPATH` to the absolute path of `rebuilt/prefix/lk`. From the addendum directory, these commands rebuild and compare the arithmetic statements.

```bash
ulimit -s 262144
python3 -B digit.py ../new-digit/short
python3 -B digit.py --level 42 ../new-grouped-digit/short
cmp moved/statement.goal ../new-digit/short/padded.goal
cmp movedpack/statement.goal ../new-grouped-digit/short/padded.goal
```

For the unshared proof files the primary kit's `literal/emit.py` takes the same four arguments for each of the two cases. For example, take `d=moved` and run

```bash
set -eo pipefail
d=moved
python3 -B "$TWO_RANKS/literal/emit.py" --strict --trim "$d/tree.trace" "$d/tree.lk" "$d/statement.goal" ../digit.bin | zstd -3 --long=24 -T2 -c > ../digit-strict.zst
cmp "$d/target.bin" ../digit.bin
```

For the set version omit both options. Regenerated compressed bytes may depend on the compressor. The expansion, goal and primitive checker are what matter.
