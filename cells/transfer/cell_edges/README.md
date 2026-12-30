# The two endpoints of a cell test

[Exact goal](statement.goal) · [Statement audit](../audit_cell_edges.py) · [Generator](../cell_edges.py)

Work in the [short counting frame](../../Two-ranks/README.md). Write $X$ for its size parameter and $H$ for its logarithmic parameter. Assume $n,K>0$, $Q>1$ a power of two, $A\le H^{12}$ and

$$KQ+2n\le 2AQ.$$

Suppose each input below $2n$ has a hole below $n$ and different inputs have disjoint sets of holes. In this standalone lemma the input relation is $R(o+i,h)$ for an arbitrary offset $o$. The [padding argument](../padded_rows/README.md) supplies $KQ$ rows with holes below $AQ$.

## What passes

Fix a word $y$, block number $b$, scale $t$ and digit $d$. Take the holes reached from pigeons in $[Ktb,Kt(b+1))$. Apply the [dyadic choices](../survivors/README.md) for $y$ at widths below $t$. A slot $i$ needs one of these surviving holes $h<AQ$. The slot must mark $h$ and no earlier slot may mark $h$.

- At $t=1$, slot $i$ marks every hole reached by the padded pigeon $Kb+i$.
- At $t>1$, slot $i$ marks $h$ if $R(T+(uK+i),h)$ holds. Here $T$ is a table base and the same index $u\le X^4$ is used for all slots of this test.

The test passes if some $r<K$, $l\le K$ and $u\le X^4$ satisfy $r^2\le d$ and $K\le l+r$, and every slot below $l$ has such a hole. All witnesses are bounded. The definition does not quantify over lists.

## What the proof derives

**First scale.** For every $b<Q$ the test passes at $t=1$ for every word and digit. Use $r=0$, $l=K$ and $u=0$. Each of the $K$ pigeons supplies a hole. No earlier pigeon can have the same hole.

**Last scale.** If the test passes at $t=Q$, $b=0$, then some $r<K$ satisfies $r^2\le d$ and $K\le A+r$. Each slot has a surviving hole with quotient below $A$ upon division by $Q$. An earlier slot marking a survivor in that quotient would mark this very hole, by uniqueness of the survivor. Counting occupied quotients along the slots now gives $l\le A$. Only the range of quotients needs to be short.

These implications hold for arbitrary dyadic choices and marks. Proving a lower bound after a merge still requires suitable choices and marks.

## Replay

Run `bash cells/transfer/replay.sh cell_edges`. The raw check uses 430,712 inferences and 76 bounded inductions. Trimming gives [215,189 strict inferences](padded-strict.txt) or [84,783 set inferences](padded-set.txt), both with 31 inductions. These counts allow shared syntax and reuse of earlier lines.

## Removing reuse

The [local cut construction](../collision/README.md#leaving-hypotheses-in-context) gives a [one-use tree](local-tree-cost.txt) of 124,081 steps. After [reduction](local-reduced-cost.txt), the [literal set checker](literal-set.txt) accepted **102,297 steps and 31 inductions**. It read 400,262,705 sequent tokens and 155,713,863 argument tokens, with every occurrence written in full. This is about 1.11 GB before framing.

The [literal strict checker](strict.txt) accepted **4,082,116 steps and 31 inductions**, exactly matching the [projection](local-paired-cost.txt) with shorter identities. The strict stream includes explicit structural rules and expands compound identities down to atoms. It contains 4,500,037,111 sequent tokens and 1,878,841,035 rule argument tokens, about 12.76 GB before framing.

Run `bash cells/transfer/cell_edges/literal.sh` to check the strict proof from the [compressed input](tree.lk.xz). The converter streams the full proof to the checker, so it needs no 13 GB file. The timed check took 56 seconds here with optimized compilation, large I/O buffers and the checker already built. Allow extra time for the script to build tools and for differences in buffering and machine speed.

To regenerate the input, compare it with the archive and stream the literal set proof, use a fresh directory and run

```bash
bash cells/transfer/replay.sh cell_edges /tmp/cell-proof
bash cells/transfer/project.sh cell_edges /tmp/cell-proof
```
