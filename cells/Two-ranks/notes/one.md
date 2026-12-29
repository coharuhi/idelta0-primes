# One positive occurrence

The ordinary induction matrix uses $R$ twice for each indicator and four more times in a sign. Here is a different matrix, used by cells/positive.py and cells/game.py. It uses $R$ once, positively. This is a property of the main induction matrix. It puts no positivity restriction on the other inductions in the argument. In particular we use negation in choosing a missed edit. The distinction matters for reasoning about a free relation.

## Counts from below suffice

Instead of the graph of an exact count of a predicate $F$, ask for a certified lower bound. Let each entry take a value $a$ in $\{0,1\}$ with $a=1\implies F$. The tape graph described in the counter section of the README is positive in its single weight atom. By an external induction over its fixed number of levels, no accepted total exceeds the actual count. The exact total is attainable. For the first fact use the selected entry for each actual address $S+jq$ and sum the inequalities, using the endpoints of the tape. For the second use the true weights and true tapes. The extra addresses in this graph can also be answered with their true sums. The same two facts apply when summing on two indices in succession. These statements about nonunique weights are mathematical extensions of the argument for the checked single-valued graph. The alternative in notes/game.md has a direct threshold interpretation.

Consequently any certified lower bound at the start of a step is at most the true value. For the successor, supply the true value itself. The upper endpoint remains valid for every certificate. The exact form of the implication used by the final proof was chosen to allow this interpretation.

## Replace two tests by one

For the long sign let $A_0,A_1$ be the two forced readings on $\omega=(x,y,u)$. An orientation $a\in\{0,1\}$ gives $g=(-1)^a(A_0-A_1)/2$. For a candidate $Q$ let $H_Q=(-1)^{\lambda(uQ(x))}$ and put $\ell=a\oplus\lambda(uQ(x))$. Then
$$
      2H_Qg=2A_\ell-A_0-A_1.
$$
On one slice, let $k$ be the least integer with
$$
      2\eta^{-1} k\ge\eta^{-1}\sum_{x,u}(A_0+A_1)+p^2 .
$$
This integer is independent of the candidate. A good slice for $Q$ means exactly $\sum_{x,u} A_\ell\ge k$. Put $k$ into the advice for that slice. It fits in three field digits, even when it would be too high for any candidate. Thus the stored record uses six digits, including the original triple. For successful advice all the stored thresholds are the true ones. The decoder only asks for a positive certificate. It never needs to check where the threshold came from.

## Read the word with a positive graph

For each coefficient position $j$ search for a column of $r+1$ entries, giving a requested value at row $i$. For every advice record require some good polynomial through its pin whose $j$th coefficient equals the column evaluation at that record's slice index. This is a positive predicate of the test. For a successfully recovered row the pin and distinct slice indices force exactly one answer $(i,j)\mapsto z$. To make the reader total on every description, send any description failing this totality and uniqueness test to the zero row. Reserve a mode bit giving an explicit positive description of the zero row, whether or not a malformed input exists.

When choosing a missed edit we may always choose an old description with a total unique graph. If the chosen description is malformed, replace it by the reserved description of its row. Therefore the formula actually used in the induction needs only the positive graph. There is no need to test regularity again or to reconstruct the bits by an equivalence. The sign is produced by computing with these coefficients.

## Use the cell test once

In the sample calculation the cell test is needed inside the sign and at the final sampled word. Use a universally quantified selector. In the first branch require the generator to give its proposed word. In the second branch, activated only for requested weight one, require the cell test on the supplied word.

Here is the literal implementation. Follow the unique positive path to the test inside the generator, putting negations on the appropriate subformulas. For the second selector neutralize the sibling of a conjunction to true and of a disjunction to false. Change every traversed bound $x<t$ to $x<t+1$, requiring the original guard only for the first selector, as a conjunct for an existential and a premise for a universal. In the second branch all domains are nonempty and the continuation test is independent of their variables. At the leaf select the arguments of the test using two bounded existential variables. The original generator is recovered on the first branch. On the second the single call is the desired test on external arguments. All uses of this transformation have the external stage at most $J$ and word below $2^H$.

All matrix and polarity checks and the outer implication can be replayed. The semantic arguments for this section have not been compiled to LK.
