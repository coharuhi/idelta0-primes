# The endpoint from the actual last digit

The [checked statement](statement.goal) removes the extra matching required on the last $q$ masks in the [ordered merge proof](../ordered/README.md). Write $K$ for the cutoff, $q=K^2=2^r$ for the digit range and $A$ for the bound on final quotient labels, with $4A\le 3K$.

## The remaining endpoint premise

For a word $y<X$ passing the final test $F_J$, let $d<q$ be its digit at positions $JD$ through $JD+r-1$. There must be a shortfall $z<K$ and a length $l\le K$ with $z^2\le d$, $K\le l+z$, and a row giving each of the $l$ positions a fresh label below $A$. This [local condition](../audit_terminal.py) is about a single word. It has no reference to sample indices or mask matchings.

The labels witness distinct quotients at the last stage. Their construction still has to be proved from the original pigeon relation. The checked finite injection estimate gives $l\le A$, hence $(K-A)^2\le d$.

## Counting the masks

Fix a sample. The [last-digit proof](../last_digit/README.md) chooses one $m<q$ from its generated word before all $q$ trials. For $a,d<q$ with $d=a\mathbin{\mathrm{xor}}m$, a hit at $a$ forces the actual final digit to be $d$. This uses the window of the first order. Only its low digit is needed.

Set $c=(K-A)^2$. By the [final interval comparison](../tail_shift/README.md), the number $u$ of hits in the sample row satisfies $u+c\le q$. Since $4(K-A)\ge K$, this gives $16u+q\le16q$. The existing horizontal count and last-mask argument now apply.

The combined proof remains conditional. For example, it still needs the stage and sample tables, incidence and field data, reader interpretations and numerical bounds. Its windows interleave the field pairs with the digits and allow space past the last digit. It uses the construction with $p^2$ samples described in the project notes.

## Replay

Run `bash cells/transfer/replay.sh terminal` for the [independent statement audit](../audit_terminal.py) and the raw proof of 6,432,625 strict steps with 1,267 bounded inductions.

| Edition | Steps | Inductions | Sequent symbols with reuse |
| --- | ---: | ---: | ---: |
| [Strict](padded-strict.txt) | 2,228,663 | 299 | 158,267,406,142 |
| [Set](padded-set.txt) | 655,817 | 299 | 48,028,914,860 |

The maximum depths are 221 overall and 217 in induction matrices. The largest matrix has 5,071,727 symbols. These are measurements with sharing. The [literal replay](../last_digit/strict.txt) checks the last-digit lemma separately.
