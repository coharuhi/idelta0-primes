# The local table conditions lead to a contradiction

[Exact goal](statement.goal) · [Statement audit](../audit_conflict.py) · [Proof](../conflict.py) · [Recovery](../through/README.md) · [Paper](../../Moving-digit/Moving-digit.pdf)

**This is a conditional theorem in ordinary LK.** A single proof goes from the local data, via counting, a biased choice, isolation and recovery, to the impossible edit of an actual guarded reader on the same tables. Its conclusion under the assumptions is $0<0$. No sampling estimate, counting rule, existence of a missed edit, or ability to decode a successful description is assumed.

The free relation here represents a collection of finite tables. The [unconditional WPHP proof](../../../primitive/README.md) uses the earlier argument. To complete this newer route one needs a bounded interpretation of the tables in terms of the free pigeon relation and proofs of the numerical and local conditions under the assumption of no collision. That includes the actual fields, cells, sample construction and ordering of the edits. The theorem does not assert that these interpretations have been constructed. The separate [final induction](../../Moving-digit/README.md) retains its eight conditions.

## From columns to a word

Use the [local hypotheses through column recovery](../through/README.md). Append two groups $(N,L,b,O)$ of numerical parameters, long then short. In each group $N,L$ are powers of two greater than one and $b=\lfloor\log_2 N\rfloor<L$. The state space is $[0,N)$ and the slots are the dyadics $1\le t\le L$. There is one long reader and a short reader for each level $i<T$. The arithmetic bounds and logarithm graph are those of the [generic missed-prefix theorem](../../Two-ranks/proofs/reader/statement.goal).

The readers are [specified here](../prefix_edit.py). At address $tN+e$, parse $e=Mk+c<N$ with $c<M$. These are actual bounded tests of the two integer equalities. A word $x<N$ is returned only when it passes and no other word passes. There is no functionality premise on these readers.

* **Long.** $M=BX$ and $k<U$ is the long test. For each column $j<J'$ there must be a fitting candidate vector $a<U$ passing the tape test for that column. It must satisfy $R(O+(tJ'+j)U+a,x)$. This says that the component of the vector at slot $t$ gives that coefficient of $x$.
* **Short.** $M=p^2$ and $k=2g$ or $2g+1$ chooses one of the two tests for $i,g$. Here $k<2U$. The code $c$ specifies the evaluation and value. Some polynomial $a<U$ must pass the single test and satisfy $R(O+tU+a,x)$. This says the slot of that polynomial gives $x$.

The tests use the actual prefix graph on correctness bits. They do not consult any flag naming the intended polynomial or vector. These are table-based readers. The [specialized reader](../../Moving-digit/reader/README.md) that inlines a particular moving-digit cell predicate is a separate proof.

## The five remaining premises of this implication

1. At a long slot any two different words disagree in some column. No vector projects to both words in that column.
2. Each marked long test has $M(k+1)\le N$.
3. At the lexicographically first missed long edit, every intended vector projects to the prescribed coefficient of the requested word and of every earlier defined word.
4. The short projection gives at most one word for each slot and polynomial.
5. For each marked short pair, both orientations have $M(k+1)\le N$ and every flagged target polynomial projects correctly at the first missed edit for that short level, as in item 3.

The lexicographic order is on old state, slot and requested word. A missed edit means that no new state gives the requested word there and preserves every earlier defined answer. No condition is imposed on later slots. The requirements on the intended vectors and targets concern the **contents of the row**. They do not say there is a state describing it.

## Derivation

The [generic arithmetic proof](../inputs/reader.lk.xz) is copied twice with the complete guarded formulas substituted into its primitive lines. The guard proves functionality even for arbitrary tables. The proof [chooses the first missed edit](../choose_edit.py) by three bounded minimizations for each reader.

The [last step](../whole.py) takes the successful control and advice and forms $Mk+c$. Uniqueness of quotient and remainder fixes the slot, control and advice in every rival reading. The projection conditions and unique recovery now force the right word in the chosen slot and preserve the earlier defined slots. This contradicts the missed edit. The [standalone goal](../whole/statement.goal) states this last implication in negative form.

## Checking and sizes

Run from the repository root.

```bash
bash cells/transfer/replay.sh whole
bash cells/transfer/replay.sh conflict
```

The combined generated strict proof has 5,719,101 inferences, 1,165 bounded inductions and 150,732,573 bytes of text. A local run with the native writer took about 42 seconds to generate and 11 seconds to check. Trimmed editions reuse premises. Sequent totals count each formula in full and omit rule arguments.

| Derivation | Steps | Bounded inductions | Expanded sequent symbols |
| --- | ---: | ---: | ---: |
| [Last step, strict](../whole/padded-strict.txt) | 292,243 | 39 | 38,052,941,602 |
| [Last step, set](../whole/padded-set.txt) | 104,191 | 39 | 12,545,648,065 |
| [Combined, strict](padded-strict.txt) | 1,961,225 | 270 | 143,536,380,138 |
| [Combined, set](padded-set.txt) | 545,030 | 270 | 43,273,708,362 |

The largest formula is 20,286,917 symbols and the largest induction matrix is 5,071,727 symbols. Maximum quantifier depths are 221 overall and 217 for an induction matrix. Directly copying the trimmed strict proof at each premise reuse would give 503,479,652,492,087,266 sequent symbols. This is a calculation of one expansion, with no claim of optimality or literal replay.
