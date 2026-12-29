# From the local merge data to recovery of every column

[Combined statement](statement.goal) · [Proof](../through.py) · [Audit](../audit_through.py) · [Paper](../../Moving-digit/Moving-digit.pdf)

This single strict LK derivation joins the [merge through isolation](../route/README.md), [packed identifying triples](../selector/README.md) and [column recovery](../recover.py). The conclusion either identifies the unique short polynomial or gives a single tape from which each of the long coefficient columns can be recovered uniquely. The number of columns is arbitrary. No tuple of all the columns is formed.

The bound $U$ replaces $X$ for candidate indices, marked pairs and banks from the freeing step onwards. $X$ still controls the arithmetic tapes. The parameters of the route proof are followed by $V,U$ from the packing proof and then $J',A,F,G$ below. Require $(r+1)^2\le H$ in addition to the earlier numerical assumptions.

## How to read the last three hypotheses

A column index $j<J'$ is a coefficient position of the slice polynomial. The intended vector at $j$ contains one field element from each of the $r+1$ words. Write $a<U$ for a candidate vector, $y<p$ for the slice, $u<U$ for a polynomial index and $k$ for a marked long test.

1. For each column there is an intended vector, flagged by $R(A+j,a)$.
2. Say that $a$ fits $(j,y,u)$ when $R(F+(jU+a)p+y,u)$. The intended vector fits every marked target polynomial at the corresponding slice of each long test. In the application this says that evaluating the vector at $y$ gives coefficient $j$ of the target polynomial.
3. For any distinct $a,w$ and fixed $j$, each $y$ where the two vectors fit a common $u$ gets a fresh label below $r$. Use the [freshness convention](../packing/README.md) with offset $G+((jU+a)U+w)p$. This is where the root bound for a nonzero difference polynomial is needed.

## Reading the tape

The reader uses just the test index, the tape, the evaluation and correctness data and the fit predicate. To try vector $a$ in column $j$, check each of the $r+1$ slots. Its triple $(y,s,z)$ must admit a passing polynomial $u$ that fits $a$ at $(j,y)$. This is a separate bounded existential for each slot. Intended-vector flags, root flags and ranks play no role in the test. The short reader decodes $ps+z$ and tries a single polynomial.

The [recovery proof alone](../recover/statement.goal) starts with the packed advice. It checks uniqueness of a triple by the digit lemma and two divisions with remainder. The intended vector passes. If a second vector passed, at each slot it would fit the same polynomial by isolation. This gives a fresh label below $r$ in **field order**. The slots occur in a possibly different order. A label that was fresh at two readings must have come from the same $y$. Such readings have the same rank by uniqueness of the certified prefix count. Consequently the label is also fresh in **slot order** when we allow only labels fresh at their source. Counting occupied labels now gives $r+1\le r$.

## Checking

Run these commands from the repository root.

```bash
bash cells/transfer/replay.sh recover
bash cells/transfer/replay.sh through
```

The combined generated proof has 5,473,488 strict steps, 1,131 bounded inductions and 144,427,663 bytes of text. Trimmed proofs reuse premises. The last column writes all formula occurrences in full and omits rule arguments.

| Proof | Strict steps | Set steps | Inductions | Strict sequent symbols |
| --- | ---: | ---: | ---: | ---: |
| [Recovery](../recover/padded-strict.txt) | 437,497 | [149,861](../recover/padded-set.txt) | 54 | 8,322,230,701 |
| [Combined](padded-strict.txt) | 1,875,130 | [521,903](padded-set.txt) | 259 | 106,763,347,331 |

The largest formula in the combined proof still has 2,722,653 symbols. The maximum quantifier depth is 221 overall and 217 for an induction matrix. A direct tree expansion would have about $5.03\cdot 10^{17}$ strict sequent symbols.

This theorem uses a free relation for the finite tables. The interpretation of those tables in the actual field and sample, and the connection with an edit of a whole word, are further steps. The unconditional WPHP proof in the repository uses the earlier argument.
