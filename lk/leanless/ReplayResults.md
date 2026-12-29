# Six levels

This add-on needs the first part in the same WPHP-LK folder. After extraction run

```sh
bash prepare.sh
bash replay.sh joint6
bash replay.sh wphp6
```

The two targets are different. The first is a strict conjunction proof for the 918 short applications whose weights have purely short dependencies. The second is the original unguarded doubling theorem in the extended calculus. The remaining 2,169 short applications depend on wide graphs, directly or indirectly, and all 32 wide calls remain.

## Completed replays

Both streams reached their declared goals on 28 December 2026.

| Goal | Checker | Inferences | Bounded inductions | Declarations | Keep lists | Short rules | Wide rules |
|---|---|---:|---:|---:|---:|---:|---:|
| joint6 | strict | 454,420,765 | 268 | 125,549,952 | 385 | 0 | 0 |
| wphp6 | extended | 479,847,523 | 2,949 | 134,875,315 | 555 | 2,169 | 32 |

The proof of joint6 is shared inside wphp6 up to the final conjunction steps. Do not add the two sizes. The unguarded primitive proof remains open in this extraction project.

## Where the dependencies meet

The optional diagnostic `python3 scope.py path/to/original/wphp.lk` produces the included scope.txt from the original upstream LK stream, before the replacements. The original stream is unnecessary for either replay. Depth counts nested short and wide graph constructors in the original syntax.

All 2,169 remaining short rule weights contain a wide graph at depth 4. In 1,179 of them all wide graphs have depth 4. Another 200 also contain depth 8, and the other 790 also contain depth 9. There are 16 wide calls at depth 4, using eight distinct literal weight references twice each. The 16 deeper calls also depend on depth 4. The table counts syntax, without asserting that every occurrence of a graph is identical to a graph at a rule site.

A useful next target is therefore a uniform arithmetic replacement for the depth-four wide graphs including translated arguments, together with a proof of the required laws for the eight pairs of sites. Simply deleting the 16 calls would leave graph occurrences throughout the remaining formulas.
