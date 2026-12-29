# A common row sum estimate in primitive LK

Sections 4, 7 and 8 of the one-shear draft use the same calculation. Suppose a short finite family of vectors has a symmetric table of nonnegative upper bounds on their pairwise inner products, each row summing to at most K. For nonnegative weights wᵢ and any test g,

    (Σᵢ wᵢ ⟨g,Vᵢ⟩)² ≤ ‖g‖² · K · Σᵢ wᵢ².

The LK results give the arithmetic of this estimate from **local conditions on partial sums**. No exact summation operation is available to the verifier. These results do not construct the required histories for particular prediction or shear formulas. The coding argument for short histories in the draft is a separate step. The four certificates do not enter the main WPHP proof.

## Files and trust

| Goal | Inferences | Bounded inductions | Syntax declarations |
| --- | ---: | ---: | ---: |
| cs.goal | 16,248 | 1 | 11,160 |
| gram.goal | 16,621 | 4 | 8,223 |
| bessel.goal | 34,719 | 5 | 20,085 |
| pivot.goal | 46,193 | 8 | 26,420 |

The combined derivation contains both calculations. Do not add these counts. Each file has a closed goal over one free binary relation R. The Python scripts claimcs.py, claimgram.py and claimpivot.py reconstruct the formulas without using the proof writers. The proof checker reads exactly the elementary rules in Calculus.md. The equations below are mathematical explanations of the literal integer inequalities. They use subtraction for readability. In the actual syntax all negative terms are moved to the opposite side.

## Signed Cauchy inequality

Fix a radix B. Each field in a record is less than B. At stage k write (a,b,c,d) for a record with

    R((kB+a)B+b,cB+d).

At stage zero require c = d. For every admitted record at stage k+1 require at least one record (a₀,b₀,c₀,d₀) at stage k and magnitudes x,y < B such that

    a = a₀ + x²,   b = b₀ + y²,

and either c increases by xy and d is unchanged, or d increases by xy and c is unchanged. For example, take x,y to be absolute values of two signed coordinates, and charge agreement to c and disagreement to d. The conclusion at every stage is

    c²+d² ≤ ab+2cd.

Indeed, for arbitrary u,v carry the two inequalities ±2uv(c−d) ≤ u²a+v²b by one bounded induction on the stage. A step uses 2(ux)(vy) ≤ (ux)²+(vy)². Put e = |c−d|. When e > 0 substitute u = b+e and v = a+e in the appropriate sign. Rearrangement gives

    (a+b+2e)e² ≤ (a+b+2e)ab.

Cancel the positive factor. If e = 0 the result holds immediately. This choice handles zero squared norms without division.

## Rectangular table

A grid record at i,j has six fields (A,D,B₁,B₂,P,N), all less than B. Set G = P−N. Its address in R is

    R(2((i+j)²+i)+1, baseB(A,D,B₁,B₂,P,N)),

where the first field is most significant and baseB is repeated multiplication by B and addition. Parameters B,K are arbitrary naturals. There is no assumption of uniqueness or totality of records.

1. On either axis the last four fields are zero.
2. Every record at i+1,j has some predecessor at i,j with B₁′−B₁ ≤ K(A′−A). Primes denote the values at the later point. Every record at i,j+1 has a predecessor at i,j with B₂′−B₂ ≤ K(D′−D).
3. For each admitted pair of adjacent records at i,j+1 and i+1,j+1, there is a lower pair at i,j and i+1,j and h,x,y < B. Write Δ for upper right plus lower left minus upper left minus lower right. The four records satisfy

       ΔB₁ ≥ hx²,   ΔB₂ ≥ hy²,   ΔG ≤ hxy.

Then at every diagonal record with A = D one has P ≤ N + KA.

Two inductions along the axes give B₁ ≤ KA and B₂ ≤ KD. Put U = B₁+B₂−2G. From the mixed difference conditions and h(x²+y²) ≥ 2hxy we get ΔU ≥ 0. Induct on j to show U is nondecreasing from each column to the next for any admitted adjacent pair. The bottom row is zero. Another induction, now on i, gives U ≥ 0 from the left edge. Together these prove the diagonal bound. Only local predecessors are needed for these inductions.

## How to instantiate the grid

Clear denominators. For a finite vector family set Yᵢ = Σₛ<ᵢ wₛ Vₛ and let the upper bounds be Hₛₜ. Use

    A = Σₛ<ᵢ wₛ²,                  D = Σₜ<ⱼ wₜ²,
    B₁ = Σₛ<ᵢ Σₜ<ⱼ wₛ² Hₛₜ,       B₂ = Σₛ<ᵢ Σₜ<ⱼ wₜ² Hₛₜ,
    G = ⟨Yᵢ,Yⱼ⟩.

Use positive and negative contributions for P,N. At the square with lower left corner i,j take h = Hᵢⱼ, x = wᵢ and y = wⱼ. Symmetry gives both the row and column budgets. It is also enough to have separate row and column bounds K without symmetry. Outside the finite table take no grid records. All these conditions are local equalities and inequalities between short sums.

In the combined theorem the signed Cauchy records use the original address with the first argument doubled. The even and odd regions are disjoint. At a diagonal grid record and an arbitrary Cauchy record suppose A = D and P = N+a. The conclusion is

    c²+d² ≤ b · (K · A) + 2cd.

For the estimate take a = ‖Yᵢ‖², b = ‖g‖² and c−d = ⟨g,Yᵢ⟩. The inner product is an ordinary sum after clearing common normalization factors. The combined result follows by the two arguments above and monotonicity of multiplication. In all three derivations, R occurs in the bounded induction matrices.


## One point avoiding all ambiguities

The fourth file, pivot.goal, applies both estimates and proves a common unmarked point. It also checks the union argument using local hypotheses, with no rule counting a set or summing a row. Its parameters are a record radix B, a number L of rows, a number p of columns, a denominator s, a degree bound d and a reciprocal threshold Q. In Section 8 take L = r+1, the columns to be field elements, and Q = q^15. Put K = 2dp and C = 2LdQ². The theorem assumes s > 0 and LC < p. No primality or finite field axiom is used.

For clarity write J(i,t) = 2((i+t)²+i). A total record W(i,t,x) is the atom R(J(i,t),x) for x < B. The mark at i,t is A(i,t) = R(J(i,t),B). For every i use a copy of the seven local hypotheses of the combined theorem with K as above. Its atoms R(u,v) become R(J(i,u)+1,v). These addresses are disjoint from the total records and from the marks.

Impose the following conditions on the total records. All their values are below B. The clauses with i or t free hold for all natural indices. Outside the intended rectangle take no total records. A well-formed instance can have empty grids for unused row indices.

1. W(0,t,x) and W(L,0,x) each imply x = 0. Some W(L,p,x) exists. Each W(L,t+1,y) has a predecessor W(L,t,x).
2. From W(i+1,t,x) and W(i+1,t+1,y) obtain W(i,t,u) and W(i,t+1,v) with x+v ≤ y+u. If A(i,t) then x+v+1 ≤ y+u.
3. For each W(i+1,p,x) there is W(i,p,u) and a diagonal grid record (m,m,B₁,B₂,P,N) in copy i, at some index n < B. There is also a signed record (a,b,c,f) in that copy at some stage k < B and a number e < B. Require

       x ≤ u+m,   N+a = P,   f+e = c,
       mps ≤ Qe,  b ≤ Lps².

The conclusion is that some t < p satisfies ¬A(i,t) for every i < L.

The combined theorem gives e² ≤ bKm, hence (mps)² ≤ Q²Lps²Km. If m is positive, cancel m(ps)² to obtain m ≤ C. When m is zero the same bound holds. Induction now gives W(i,p,x) → x ≤ iC.

Independently, fix t and compare adjacent total records x,y at columns t,t+1 of row i. Induct on i to prove x ≤ y, with x+1 ≤ y if any row j < i marks t. This uses precisely condition 2. A final induction on t shows that if the first t columns all have a mark, every W(L,t,x) satisfies t ≤ x. Apply both bounds to the endpoint at p. A fully marked rectangle would give p ≤ LC, a contradiction.

### Instantiation in Section 8

Take W(i,t,x) to record the total number of marks among rows below i and columns below t. A mark denotes an ambiguous evaluation point. For row i take one competing polynomial for each marked point and the graph indicators as vectors. In the grid one can use all p vectors in order, giving unmarked positions weight zero and vector zero. The other weights are one. Thus m is exactly the number of marks in row i. For a nonzero vector the sum of unnormalized overlaps is at most dp+md ≤ 2dp. Use the actual overlaps as H. In the signed calculation use ordinary, unnormalized sums over pairs of field elements, and take g to be s times the score table. This gives b ≤ Lps² by Section 7. A good competitor contributes at least ps/Q, giving mps ≤ Qe. Choose B large enough to hold indices and all intermediate values.

The certificate includes the two estimates and the three inductions for the rectangle. It does not construct the records from the field operations or derive the score bound for a particular predictor. The arguments for those steps in the draft remain mathematical.
