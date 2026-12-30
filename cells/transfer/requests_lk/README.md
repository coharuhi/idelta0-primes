# Six reads, one predicate

[Exact goal](statement.goal) · [Generator](../requests_lk.py) · [Independent goal description](../audit_requests_lk.py)

A path uses a table at six places. The table for the upper path is itself defined using lower paths. If every place gets a separate copy of the definition, even a small change in the definition gets repeated across the entire proof.

## Record the requests first

Write $S(c,h,u)$ for the slot with address $hB+c$ and answer $u$ at the lower layer. At the upper layer use the original coded slot. The original path with parameters $(k,s,x,w)$ chooses $c<B$ and requires the first two reads below. At every dyadic $t<k$ it chooses $u,v<B$ and requires the other reads as indicated. The bit test is the original test that $x$ lies in the lower half of a block of length $2t$.

| Triple | When requested |
| --- | --- |
| $(c,k,s)$ | Always |
| $(c,1,w)$ | Always |
| $(c,2t,u)$ | Active step |
| $(c,t,v)$ | Active step |
| $(u,1,v)$ | Active step, lower half |
| $(u,2,v)$ | Active step, upper half |

Keep $c$ fixed. For every $t\le k$, choose $u,v\le B$, with strict bounds on active steps. Universally quantify a triple and require $S$ of that triple if it matches any requested row of the table. Each coordinate is bounded strictly by one plus the sum of its six candidate values. The test now contains **one occurrence** of $S$.

The original path supplies the witnesses on active steps. Use $u=v=0$ elsewhere and prove the query implication by cases on the six rows. Conversely, instantiate at $t=0$ for both endpoints, even when $k=0$. On an active step instantiate at the four possible edge requests with their guards. This argument needs neither totality nor uniqueness of $S$.

The generator proves both implications at each layer and inserts cuts where a path quantifier is introduced. It checks the full pattern before changing an occurrence. There is no new predicate in the certificate. The [combined proof](../compact_paths/README.md) benefits because substituting a large definition for $R$ now costs much less.

## Checks

Run `bash cells/transfer/replay.sh requests_lk` to regenerate the proof. Its target is byte-identical to [the original reader goal](../inputs/reader.goal). The raw proof has 141,938 strict inferences, including 15 inductions. Trimming leaves [114,046 strict](padded-strict.txt) or [35,979 set](padded-set.txt) inferences with 14 inductions. The maximum trimmed induction matrix has 13,959 symbols and depth 26.

Run `bash cells/transfer/requests_lk/literal.sh` to expand the [one-use set tree](tree.lk.xz) into the literal strict checker. The [checked result](strict.txt) has 1,039,034 inferences, 14 inductions, 478,265,608 sequent tokens and 196,757,314 argument tokens. This check covers the reader lemma in isolation.

## A shorter literal replay

Run `bash cells/transfer/requests_lk/literal.sh --pair-first`. The [second strict replay](paired.txt) uses the same tree and literal checker. It takes 896,330 steps, including the same 14 inductions. For the identity on $F=X\lor Y$, start from the two component identities and weaken each to contain both $X,Y$. Introduce $\neg X\land\neg Y$ while the common context is still $X,Y$. Finish with a single disjunction introduction. This saves one step per disjunction in each expanded identity and preserves multiplicities even when $X=Y$.
