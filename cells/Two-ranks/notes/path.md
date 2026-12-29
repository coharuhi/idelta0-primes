# Two smaller matrices for a missed prefix edit

Appendix B of [the paper](../../Moving-digit/Moving-digit.pdf) uses the [moving-digit reader](../../Moving-digit/reader/README.md#can-we-shorten-the-induction). The default experiment here extracts the earlier graph from the `decoded` proof. In both cases the experiment checks formulas and induction axioms. The base and successor proofs remain to be supplied.

## How to measure

Run these commands from the kit root. The optional directory in the first command must be new.

```bash
python3 -B experiments/path.py --save ../path-formulas --test
g++ -std=c++17 -O3 -DSTRICT_LK literal/flatcheck.cpp -o ../path-check
python3 -B experiments/path.py --checker ../path-check
```

The first command reads `proofs/decoded/statement.goal`, extracts the actual graph $D$ and the middle conjunct $W$, and writes 26 formulas using only primitive expressions. The reference counts for the formulas are in `path.tsv`. These are open formulas, written in the text declaration format. They are separate from the closed theorems under `proofs/`. The measured sizes count every occurrence in full.

The second run constructs the bounded induction axiom for each of the eight rows `decoded-total` beginning with `edit` or `diagonal`, universally closes the free parameters, emits each inference as a strict literal stream and has the checker validate it. This is a way of testing legality of the matrices. These temporary checks are excluded from `counts.tsv`. For a matrix $A(t)$, the only thing established before universal closure is
$$
 A(0)\to\big(\forall t\,(A(t)\to A(t+1))\to\forall t\,A(t)\big).
$$
All programming assertions must be enabled.

## What changes

The slot number $k$ is a power of two. At state $c<N$ it has address $kN+c$. For the extracted graph the answer $y<N$ is required to satisfy
$$
 \operatorname{Allowed}(kN+c)\land W(kN+c,y)
 \land\forall z<N\,(W(kN+c,z)\to y=z).
$$
At a defined slot the set of answers to $W$ is therefore a singleton. To obtain a total reader, set bit $d$ of a word to one if some answer to $W$ has bit $d$ equal to one. Here $d$ denotes a dyadic place below $N$. With no answer, every bit is zero. This uses one positive and one negative copy of $W$ when the equality of bits is expanded. It works for all parameter values satisfying the numerical hypotheses of the checked missed edit, whatever the meaning of the field expressions.

To justify existence of the word, fill its bits in order up to each dyadic place $d\le N$. Maintain a number below $d$ realizing the required bits at all lower places. At the step to $2d$ add $d$ if required. The addition preserves the lower bits since $2e$ divides $d$ at every earlier place $e$. Uniqueness follows by halving or by induction on the highest place. This uses the conditional test directly without counting answers.

For `free` and `decoded` the program also gives a first version for partial readers. In that version each path is single-valued where defined. A represented state must give an actual answer for every index of its block. In the first induction that answer agrees with each old answer before the edited slot and realizes the replacement there. In the second induction it must differ from every answer given on the diagonal, which is possible at a singleton because there is at most one. These are the individual dyadic assertions prior to passing to all widths up to the induction index. They use two path occurrences. The matrices in the paper instead use the completed reader. The group `free-total` applies completion to a free relation with no internal decoding expressions.

## Merging requests

A path from the initial state to the final state is recorded backwards. At every place $k$ one checks the two adjacent entries of the record and one transition. Give a universally quantified address and answer. If this pair equals any of those three requests, require the reader to give this answer there. Every request lies below the bounds $(L+1)N,N$ respectively, including $k=L$ in the record. At the second stage, the reader at slot $k$ becomes a lower path on the argument $\log_2 k<L$. Its request is a triple bounded by $N,L,N$. There is one lower path test.

For the comparison in each completed-reader induction, the desired relation between answers $v,w$ is only required when *both* path tests hold. A universally quantified tuple equal to either of the two test inputs must pass the path test. Both widths are bounded by the terminal width inclusive, and both states and answers are below $N$. These observations justify the replacement even when two requests coincide. Existence of the answers is important. With a partial reader this implication alone would be insufficient.

## Induction and packing

The ordinary induction variable has index 7010. For every dyadic width $m$ up to the terminal width, require the block assertion if $m$ is at most the induction index. All $h$ below the terminal width are covered, using the intersection of $[hm,(h+1)m)$ with the full interval. Empty blocks cause no difficulty since $N>0$. At an even dyadic width larger than one the two subblocks have indices $2h$ and $2h+1$. If either lies beyond the index bound its block is empty. The proof fills the two transition slots with the two child states, preserving just the earlier slots. The cutoff itself never enters the bound of a quantifier.

The rows with suffixes `40`, `50` or `60` use the grouping algorithm of `cells/low.py`. The suffix is the requested depth in the grouping algorithm. The actual depth is measured afterwards and may differ. Let $Y\ge2$ dominate the free inputs other than the induction index. Every original quantifier limit, on legitimate prior choices, is at most $Y^{128}$. The check in `range_exponents` bounds an addition by one plus the larger exponent and a multiplication by the sum of exponents, retaining the numerical input parameters of the checked decoder as independent variables. It also checks that no guard term contains the cutoff. Take variable 4 to be $Y^{128}$ and variables 35 through 50 to be powers 1 through 16 of its square. These are extra parameters of this experiment, disjoint from the decoder variables whose indices have been shifted by 5000. The guards in the original formula are retained. The mathematical equivalence of the packed matrices to the original ones has not been proved in the checker.
