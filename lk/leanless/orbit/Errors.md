# A missed edit despite small error estimates

These three auxiliary results are about the mathematics in Sections 6–8 of the one-shear draft. Neither is used by the full WPHP proof. Each is a closed first-order statement over the one binary predicate R. Run `bash replay.sh edit` to reconstruct the three goals independently and check the ordinary LK derivations.

| File | Inferences | Bounded inductions | Syntax declarations |
| --- | ---: | ---: | ---: |
| orderedrow.goal | 32,979 | 6 | 7,670 |
| editing.goal | 80,389 | 14 | 34,577 |
| reading.goal | 123,707 | 20 | 41,742 |

The second file contains the first argument with a changed coding of R, plus the eight-induction argument of the common-point theorem in estimates/Row-sums.md. The sizes are separate totals.

## Ordered addresses

For M,H dyadic and greater than 1, use states below M and slots at dyadic k ≤ H. The predicate Dy(k) means k > 0 and every divisor greater than 1 is even. A decoder D(c,k,w) can read at most one w < M at each state and slot. Some entries may be undefined. Assume a relation λ names a unique label below H for each dyadic argument up to M, strictly increasing on those arguments. In the first file use

    D(c,k,w) = R(kM+c,w),    λ(k,i) = R(k,M+i).

The conclusion is that some state c < M, slot k and word u < M have no replacement state z < M satisfying the following two conditions.

1. D(z,k,u).
2. Whenever j is dyadic, j < k, w < M and D(c,j,w), one has D(z,j,w).

No logarithm is built into this goal. The proof uses the address map only to transfer slots through M to a larger set of addresses available from the tree construction. See row/Row.md for the argument and for a separate, longer certificate using an explicit arithmetic graph for the logarithm.

For M = 2^b in the application, take H to be the least power of two greater than b. Give each dyadic k the label log₂ k. There are exactly 1 + ceil(log₂(b+1)) slots through H.

## Candidate rows with local error bounds

In the second file replace R(x,y) in D and λ by R(2x,y). Use the same hypotheses as above, and assume each dyadic j ≤ H also has a label i < L under λ. This is automatic in the application with L = 1 + ceil(log₂(b+1)). The second file additionally has natural parameters B,p,s,d,Q of the common-point theorem. The radix B for records plays a different role from the state count M. Assume

    s > 0,    2L²dQ² < p.

**The conclusion.** There is an edit (c,k,u) for which every index a fails to give both a total family of candidate states over the p points and valid local error estimates. There is no upper bound on a. More precisely, for each fixed edit and index a, interpret the following conditions.

* At every t < p the family offers at least one z < M.
* Mark (i,t) if some state z < M offered at t fails at a required slot labelled i. A failure at k means that λ(k,i) holds and D(z,k,u) fails. A failure earlier means that some dyadic j < k and w < M satisfy λ(j,i) and D(c,j,w), but D(z,j,w) fails.
* Require the seven record hypotheses of the common-point theorem after its two numerical inequalities. Use precisely these failure marks. They enter only as lower bounds on increments. A table counting a larger set of bad points will also work if it meets the upper bounds.

Then the first and third conditions cannot both hold for the chosen edit, for any index a. Indeed the common-point theorem yields a t with no mark in any of the L rows. Every offered state at t realizes the edit, contrary to the first derivation.

## Coding in the second file

Write ⟨x,y⟩ = (x+y)²+x. With h = ⟨⟨c,k⟩,⟨u,a⟩⟩ use

    offer(t,z) = R(2⟨h,2t⟩+1,z),
    records(x,y) = R(2⟨h,2x+1⟩+1,y).

Every record atom in the common-point hypotheses uses the second line. The mark is the explicit bounded formula above, in place of its original R atom. All these conventions are syntactic abbreviations. There is no coding or counting primitive in the checker.

## How to apply this

For a fixed predictor, offer the description containing its index, the point t and the true evaluations at t. A uniquely determined good word is then read correctly. Every failure is therefore an ambiguity in the sense of Section 8. Use counts of ambiguous points for the totals and the graph indicators of chosen competitors in the two estimates. The application still needs the polynomial root bound, the correlation estimate of Section 7, the construction of the record tables and the coding of the advice. These obligations remain outside this particular certificate.


## Deriving the score bound inside the proof

The third file, reading.goal, replaces the two global score inequalities in the outer grid by local inequalities from another collection of grids. Its standalone proof has **123,707 inferences, 20 bounded inductions and 41,742 syntax declarations**. It includes both the address argument and the common-point argument. The full certificate is checked in the same `edit` mode.

Fix a row i. A state at stage x consists of three numbers (m,e,b) below B. The outer grid condition at the endpoint in Row-sums.md now requires the state (m,e,b) at x = p in place of its two scalar inequalities. Every initial state has m = b = 0. For every state at x+1 require a predecessor (m₀,e₀,b₀) at x and one of the following alternatives.

* m ≤ m₀ and e₀ ≤ e.
* m ≤ m₀+1 and Qe₀+ps ≤ Qe.

For this same step, require an inner diagonal grid record (w,w,B₁,B₂,Y,Z) and an inner signed record (a,u,c,h) with all their indices and fields below B. Take the inner budget to be Lp². The seven local hypotheses of the combined theorem hold for the inner grid at every i,x. The extra conditions are

    Z+a = Y,     h+w = c,     up² ≤ s²,     b ≤ b₀+w.

The inner estimate yields w² ≤ u · Lp² · w ≤ Ls²w. Thus w ≤ Ls², including the zero case. One induction on x gives both

    mps ≤ Qe,     b ≤ Lxs².

The endpoint yields the two inequalities used by the outer estimate. This additional derivation has no hypothesis asserting the sum-of-squares bound for the score table.

Use the same notation as the second file. In the following coding all addresses are relative to its records relation. Place the outer records with address (r,v) at (2r,v). Write T(i,x,r,v) for the record at (2⟨⟨i,x⟩,r⟩+1,v). A state is T(i,x,0,(mB+e)B+b). The inner grid and signed records with local address (r,v) use T(i,x,r+1,v).

### Reading these records in the sign lemma

Suppose the predictor has denominator S and values in [−1,1]. Take s = Sp². At column x the inner vectors are the maximizing sign tables of Section 7, one for each possible word value z, with arbitrary consistent choices at zero weight. Use unnormalized sums over (y,u) and multiply the predictor by S. Use the nonnegative integer weights s Wᵢ(x,z). The diagonal weight total w is their sum of squares. Their combined vector has inner product w with the scaled predictor, since each positive weight equals the corresponding correlation. The predictor's squared norm is at most S²p². The sign overlaps have a row bound of Lp². These are precisely the inner data above.

At step x add w to the running square norm b. If x is ambiguous, add one to m and add to e the correlation of the chosen competitor with the whole scaled score table. Goodness gives an increment of at least ps/Q. Otherwise keep m,e fixed. At the endpoint the three values match the outer grid and signed record. The index x serves two purposes, as an evaluation argument in the table norm and as a possible point of ambiguity. No assertion identifies these two contributions.

The remaining application obligations include constructing the tables, verifying their local transitions, deriving the overlap budgets from polynomial agreement, and proving that successful prediction supplies the stated candidates. The certificate proves the consequence of these conditions for arbitrary record relations.
