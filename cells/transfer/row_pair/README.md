# Both words in the free-row comparison

[Exact goal](statement.goal) · [Proof](../row_pair.py) · [Statement audit](../audit_neighbours.py) · [Literal strict result](strict.txt) · [Paper, Section 5](../../../paper/idelta0-primes-v2.pdf)

The long test first builds an $H$-bit word, then applies $F$ to it. This lemma covers the first operation. It proves that the two inputs to $F$ are exactly the generated word and the word with bit $i$ flipped. The proof includes the [neighbour table construction](../neighbours/README.md).

## Which words?

Take $d,w>0$, $H\le d^3$, $X=2^H$ and $U=2^w$. The last two conditions use least positive numbers of the given floor logarithms. A row is a triple $B$ of digits below $d$, with $B(t)=B_0+t(B_1+tB_2)$. Fix a row $A$ with $i=A(d)<H$.

Let $x<U$ replace the bits of row $A$. For each row $B$, form $u_B(x)$ by using $x_t$ at each intersection $A(t)=B(t)$ and the background bit $R(t,B(t))$ elsewhere. The rule $\beta(u)=R(w,u)$ uses a separate part of the auxiliary relation. The proof constructs these patched words and proves uniqueness. Define $G_x$ by giving its bit at $j<H$ the value $\beta(u_B(x))$ for the triple with $B(d)=j$.

The reader takes a code $C<X^4$, the free input $x<U$ and a bit $b<2$. It writes $b$ at $i$ and reads the four-bit table at each other position. Write $T_C(x,b)$ for the resulting word. The formal theorem spells out these graphs in arithmetic.

1. For **every** $C,x,b$ in these ranges there is a unique $z<X$ with $z=T_C(x,b)$. This entire clause contains no $R$. In particular the reader is defined even for arbitrary tables picked before choosing $\beta$.
2. There is **one** $C<X^4$ such that for every $x<U$,

$$
  T_C(x,\beta(x))=G_x,\qquad
  T_C(x,1-\beta(x))=G_x\mathbin{\mathrm{xor}} e_i.
$$

More precisely, for every $x,b,z$ in range, the graph of $T_C$ is equivalent to the graph of $G_x$ if $(b=1)\leftrightarrow\beta(x)$, and to the graph of its flip if $(b=1)\leftrightarrow\neg\beta(x)$. The same code works for both choices. Neither $G$ nor a word-building function is added to the checker.

## The step at the free row

The [lookup proof](../neighbours/README.md) already handles $j\ne i$. At $j=i$, uniqueness of the base-$d$ digits forces $B=A$. Every position of $A$ meets itself, so $u_A(x)$ agrees with $x$ on every bit. Binary uniqueness gives $u_A(x)=x$. This identifies the inserted bit with the actual bit or its complement. The two pointwise equivalences lift to equivalences of the whole word graphs by bounded universal quantification.

Consequently any fixed test $F$ receives the intended input in either order. The formal conclusion stops at the word graphs. To use it in the [combined proof](../unshift/README.md) one must still encode the row, test and orientation with $C$ in the allowed range, relate the test values to the prediction tables and prove the other local conditions for the original pigeon relation.

## Replay and size

Choose one command from the repository root. The first generates the strict proof and checks it against the audited goal. The second checks the one-use set tree and counts the strict expansion without writing the stream. The third streams the full expansion to the strict literal checker.

```bash
bash cells/transfer/neighbours/check.sh --pair
bash cells/transfer/neighbours/check.sh --pair --size
bash cells/transfer/neighbours/check.sh --pair --literal
```

| Edition | Inferences | Bounded inductions | Sequent symbols |
| --- | ---: | ---: | ---: |
| [Trimmed strict with reuse](padded-strict.txt) | 106,560 | 20 | 1,153,366,477 |
| [Trimmed set with reuse](padded-set.txt) | 46,998 | 20 | 448,355,052 |
| [One-use set tree](tree.txt) | 89,104 | 20 | 1,284,578,666 |
| [Literal strict tree](strict.txt) | 7,831,894 | 20 | 5,855,913,672 |

The fully written strict proof also contains 2,503,645,100 rule-argument tokens. The literal stream uses two bytes per token plus framing. The [compressed tree](tree.lk.xz) is the input to the converter. The full stream passes through a pipe. One expansion and check took 52 seconds on the development machine with an optimized build of the stock checker, excluding compilation.

The strict proof with reuse has maximum quantifier depth 40. Its largest induction matrix is 141,200 symbols at depth 33. These counts include the neighbour construction. With the [orbit tools](../../Two-ranks/README.md#rebuild-from-the-arithmetic-project) available, `bash cells/transfer/neighbours/check.sh --pair --rebuild` regenerates the checked tree and compares it byte for byte.
