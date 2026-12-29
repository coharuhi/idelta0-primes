# Reading the six outer implications

The tests use only $0,1,+,\cdot,<,=,R$ and first-order logic. A name in a Python script is a way of building a formula from those symbols. There is no field symbol, sum, array lookup, function variable or game instruction in the checked language.

The [paper](../../Moving-digit/Moving-digit.pdf) gives the moving-digit proof. For its two final inductions, apply the [updated entries](../../Moving-digit/README.md#parameters-of-the-moving-digit-proof) to the dictionary below. The six earlier implications in this directory use the values below unchanged. The formulas assert existence of parameters meeting eight clauses. They do not assume axioms giving names to these numbers or to the intended operations. To finish a primitive proof one would have to exhibit parameters and prove the clauses for the actual formulas.

## Parameter dictionary

Use $H=2^h$, $4\mid h$, $h\ge512$, and denote the field size by $p$. Each variable token in a binary goal is 256 plus its index. The formulas before the final renaming in `cells/deduce.py` use index 1 for the original number of holes. All six final statements use index 141 to match the supplied doubling goal.

| Variable index | Intended value |
|---|---|
| 141 | $n$, number of holes |
| 142,143,144 | Two pigeons and one hole in the unpadded target |
| 2,3,4 | $H$, $X=2^H$, $X^{1024}$ |
| 5,6 | $p=H^4$, $v=4h$ |
| 7,8 | $h$, $q=H$ |
| 9,10 | $K$ the largest dyadic with $Kv\le H$, and $\log_2 K$ |
| 11,12 | $A=Kq^J$, $J$ least positive giving $A\ge4n$ |
| 13,14 | $Jh$ source bits, $2v+h$ bits per label |
| 15,16 | $d_0=\lceil(2H)^{1/3}\rceil$, $w=3v$ bits per design row |
| 17,18 | $t=d_0 w^3$, $2^t$ |
| 19,20 | $r,r_0$ for the long and short messages, respectively |
| 21,22 | $B/v,B_0/v$ with $B=v\lceil16H/v\rceil$ and $B_0=2t$ |
| 23 | $\eta^{-1}=H^{3/2}$, redundant when an advice threshold is used |
| 24,27 | The spaced polynomial defining the field and the digit bound $(p^2)^v$ in [spread.md](spread.md) |
| 25,26 | Tape height $H^{3/4}$ for the even games, and digit radix $p^8$ for all games. The odd game uses index 9 directly. |
| 28,29,30 | Old description, changed slot, replacement word for the long choice |
| 31 | Packed rows for the short choices |
| 32,33 | $C=KU/(16H)$ and $g=K/16$ in Section 13 |
| 34 | The list of selected masks |
| 35–50 | Only for `shallow` and `pair`. Consecutive powers 1 through 16 of $X^{2048}$ |
| 100,101 | Stage $j$ and tick $i$ |
| 105,106 | Count witnesses used in the invariant and transfer rules |

Here $r=\lceil\log_2(B+1)\rceil$ and $r_0=\lceil\log_2(B_0+1)\rceil$. A few parameters are redundant. Vacuous quantification has no effect on the conclusion.

## Layout of a sample

Read every word low end first. A sample word contains two ranks of $\log_2 K$ bits each, then $J$ consecutive $h$-bit source digits, then $J$ labels. A label contains $b,c$ in $v$ bits each followed by $d$ in $h$ bits. Remaining bits are ignored by the cell. The formula for one successful cell is in `cells/spread.py`. It asks for an ascending list of colors through position $\min(r_1,r_2)$, with an independent existential witness of membership for each color.

A mask has $3v$ bits. The two ranks come first, then the label field, then a source digit field. The latter two fields refer to the current merge when it is selected. At the final stage only the two ranks are used. The rank bits are replaced first. Turning off the preceding label and turning on the next source digit use disjoint ranges of the tick variable. The mixed mask therefore changes at most one bit at a time. The list takes $(J+1)3v<H$ bits. See `cells/route.py`.

For the long choice the bit layout inside a description is as follows.

* The first $H$ bits include the stage and live output position in the first two field digits, an orientation bit at offset $3v$, and a reserved zero-row mode at offset $4v$.
* The next $H$ bits describe an arbitrary mask. The following four groups of $H$ bits are the truth tables of the other outputs. The two table arguments read the first and last common positions. With no intersection use two zeros. At a single intersection the two arguments agree.
* At bit offset $15H$ take $H$ bits of advice. Each slice supplies three field digits $y,s,Q_y(s)$, and a threshold in three more digits. The sign of each comparison is determined by the orientation. See [one.md](one.md).

The $w$-bit row is $x+py+p^2u$. In the seed, row $(a,b,c)$ reads the bit at $k+w(a+bk+ck^2)$ for $k<w$, using ordinary integer arithmetic. The bounded decoder for the long bit uses its own success test on the forced word. In the actual sample test the same cell predicate must also apply to the masked word. The selector in `cells/positive.py` keeps one positive occurrence of $R$. In the odd games the selector asks $H$ questions about the output bits and one last question about the masked cell. The last question is active only if the proposed weight is one. When this branch is selected the other conditions on the unique path to the oracle are disabled and its quantifier domains made nonempty.

For the square sample (`square` and `pair`), write the index $x+pu$. Let $d=(r_0+1)B_0/v$. The $i$th short choice uses the $i$th consecutive block of $d$ field coefficients from the short-row code, as one polynomial $Q_i$. The bit is the low bit of $uQ_i(x)$ in the chosen binary basis. The total storage is $tdv\le H/2$ by Section 8, so the powers used to extract each block are strictly below $X$. Section 7.1 explains why a pin identifies the whole polynomial in this case. For the other four variants the sample index has three field components and both choices use bivariate slices.

## The specialized edit theorem

In `reader` let $C$ denote the number of descriptions and $L$ a dyadic upper slot address. Both are dyadic and greater than one. The other numeric assumptions are that the displayed graph gives $\log_2 C=b$ and that $b<L$. The address of a slot is $kC+c$ for $c<C$ and dyadic $1\le k\le L$. Assume that each address has at most one answer below $C$. Some triple $(c,k,u)$ admits no description $z<C$ that gives $u$ at $k$ and preserves every earlier **defined** answer of $c$. The mathematical application sets $C=2^B$ and $L=2^r$.

In `decoded` the same conclusion is proved with an explicit bounded graph, at arbitrary values of 18 additional parameters. The inputs have been renamed by adding 5000 to their indices. The graph requires uniqueness where a coefficient answer exists, and a witness for every coefficient, checking the digits of the requested word at the chosen slot. It also excludes a second distinct word at this address. The proof checks functionality without using any field assumptions. At the intended parameters every regular description gives exactly one answer in every slot. An irregular description has no defined slot. In the latter case the old description can be replaced by a reserved all-zero row, since no edit of even the empty prefix to the requested value was possible.

`tools/audit_reader.py` checks both outer statements, including the numeric guards, use of a common graph at every address and absence of a functionality premise for the specialized theorem. The two inner predicates are extracted as bounded formulas. Their correctness as field computations and decoding tests is a further obligation. The specialized theorem uses the even tape game for goodness. Applying its result to a version with odd tapes would also need the mathematical game equivalence.

## Grouping quantifiers

Along a deepest path group consecutive bounded quantifiers of the same kind. Keep their guards. For example, to replace two existential choices, take one code below $D^2$, extract two digits below $D$, and insist on both original inequalities in their original scopes. For two universal choices keep each original inequality as a premise. Each tuple has a code. Reading a digit by an existential with a unique answer works for either kind of choice. When moving a variable through an adjacent Boolean operation it must be absent from the other branch. The new code has a nonempty domain. In a branch that does not need some of the digits they may be omitted.

Here $D=X^{2048}$. The check in `experiments/encoding_test.py` walks the original bounded formula. With every free input at most $X$ except the old and replacement descriptions below $X^{17}$ and the large bound $X^{1024}$, it finds every original quantifier limit at most $X^{1026}$. This calculation concerns valid earlier choices, which is enough since the original guards are retained. The powers used for the grouped codes are either terms in `bundle` or additional parameters in `shallow` and `pair`. They are fixed powers, independent of $n$. An audit of the implication does not prove equivalence of the packed and unpacked tests.
