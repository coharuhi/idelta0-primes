# One arithmetic test for a field multiply and add

This version keeps the field elements in the ordinary binary polynomial basis for the degree-$v$ irreducible $f$. It changes the arithmetic for computing $ax+c$ in the literal formula. See cells/spread.py, which uses the game and positive selectors of notes/game.md and notes/one.md.

Put $L=p^2$, $D=L^v$. A binary polynomial with coefficients $a_i$ can be read as a spaced integer $\bar a=\sum a_i L^i$. For $a<p$ we recognize it by the following two tests on $\bar a<D$.

* Every base-$L$ digit is 0 or 1.
* $\bar a\equiv a\bmod(L-2)$.

Indeed $L$ reduces to 2, and the value of the binary polynomial at 2 is below $p<L-2$. Read $\bar f$ with the leading term $L^v$ included, as an extra fixed parameter.

The field assertion $ax+c=b$ is equivalent to the existence of the four spaced inputs and a further digit-limited $\bar Q<D$ such that
$$
          \bar a\bar x + \bar f\bar Q + \bar c + \bar b
$$
has only even digits in base $L$. There are no carries since the largest coefficient is at most $2v+2<L$. Thus we test the zero polynomial over the binary field. The quotient in the reduction modulo $f$ always has degree less than $v$. It suffices to recognize unindexed powers of $L$ by dyadicity and reduction to 1 modulo $L-1$. Given such a power $d$, evenness of the digit is exactly $\exists u,\ 2du\le z<d(2u+1)$. These small integer computations have $O(v^2)$ bits. In this formula the structure and predecessor variables mean $\bar f$ and $D$ respectively.

For an indexed power $d=A^i$ use dyadicity and
$$
         d=1+(A-1)i+(A-1)^2 k .
$$
Here $A$ is $q$ or $p$, $i<A-1$, and the available exponent is below $A-1$. For $A=p$ this holds throughout the ambient bound $2^{1024H}$. For $A=q$ the uses are bounded by $2^H$ and $h>1$. The residue of $(d-1)/(A-1)$ modulo $A-1$ is precisely the exponent, by the usual multiplication-by-$A$ step. For arbitrary bit positions use $i=av+j$, $j<v$, and $p^j 2^j\equiv1\bmod(2p-1)$. There is a unique solution for $2^j$ below $p$ since $p$ and $2p-1$ are coprime. The arithmetic for the field, dyadics and the choice of parameters must still be justified by LK derivations.

The sign formula now supplies the whole polynomial $Q_y$ as a witness, checks the final evaluation and separately verifies each coefficient with a short column. This keeps the Horner arithmetic off the path to the oracle. The source and label positions are read by powers of $q$ directly since $p=q^4$. The occupied-color test is still positive, using the least significant two ranks and $q$-ary source digits starting at position $K^2$ in the word. The one-call selector construction preserves this positivity through the threshold games.
