# Statements and conventions

## Which arithmetic?

[Foundation](https://github.com/FormalizedFormalLogic/Foundation) supplies the syntax, structures, theories and proof relation. Its [earlier Arithmetization repository](https://github.com/FormalizedFormalLogic/Arithmetization) was integrated into Foundation. Another Lean development, [ruplet's bounded arithmetic](https://github.com/ruplet/formalization-of-bounded-arithmetic/blob/main/BoundedArithmetic/IDelta0.lean), uses a class called `IDelta0Model`. The two projects use different APIs. This project imports Foundation only. No translation between the two libraries is asserted.

Foundation has two presentations of bounded induction. See [Schemata](https://github.com/FormalizedFormalLogic/Foundation/blob/14119ba5988abb0b18853362c94f7cde76673b50/Foundation/FirstOrder/Arithmetic/Schemata.lean) and [DeltaInduction](https://github.com/FormalizedFormalLogic/Foundation/blob/14119ba5988abb0b18853362c94f7cde76673b50/Foundation/FirstOrder/Arithmetic/Schema/DeltaInduction.lean). The second file proves `IDeltaZero_equiv_ISigmaZero`. Our `idelta0_iff_isigma0` specializes this equivalence to any arithmetic sentence.

The original definition `Target` remains unchanged. The theorem `idelta0_iff_target` proves

```lean
(𝗜𝚫₀ ⊢ unboundedPrimes) ↔ Target
```

[Target.lean](BoundedPrimes/Target.lean) uses Foundation's `isPrime` formula. It says that a number exceeds one and that each divisor at most that number is one or the number itself. This is the bounded divisibility convention in the paper. The project makes no appeal to a general unique factorization theorem.

For arithmetic schemas we work in arbitrary models of `𝗜𝚺₀`. For the expanded language we also require bounded induction with the new predicate. Induction on an element of the model requires an explicit proof of definability. A second theorem relates the first-order sentence to the model statement. Foundation's completeness theorem then yields provability. Formula variables in the schema are external Lean parameters. Free number variables of an input formula are universally closed in each derived sentence. This is one theorem per bounded formula, with no internal truth predicate.

## Summation in the LK certificates

The generated files use two derived inference schemas, `sum` and `wide`, and the corresponding graph abbreviations `S` and `G`. Neither certificate is a pure LK derivation. The results here concern the schemas themselves. The main WPHP and prime proofs in Lean are independent of the LK files.

Fix a bounded weight formula $W(i,r)$ with any additional number parameters. Let $p_0=h$ and $p_{d+1}=p_d^2$. The [precise hypotheses](../lk/admissibility.md#2-open-interval-invariant) give room for the code and a unique weight below $B$ at every index, bounded by $K$. Assume also $p_d K<B$ and $N\le p_d$. For every $t$ the [constructed graph](BoundedPrimes/LK/Formulas.lean) has a unique value $v<B$, with $v\le NK$. Below $B$ the value at zero is zero, the value at $t+1$ adds the weight at $t$ for $t<N$, and the graph definition returns zero for $t>N$.

In namespace `LKSum`, [Provability.lean](BoundedPrimes/LK/Provability.lean) proves the following statements with all number parameters closed universally.

```lean
provable {W : Semiformula lang ℕ 2} (hw : ℬ[<, lang].Hierarchy 𝚺 0 W) (d : ℕ) :
    theory ⊢ sentence W d

idelta0 {W : ArithmeticSemiformula ℕ 2} (hw : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 W) (d : ℕ) :
    𝗜𝚫₀ ⊢ sentence W d
```

The external inputs are $W$ and $d$. The specializations `sum_and_wide` and `sum_and_wide_idelta0` take $d=17,42$. The theorem `graph_bounded` ensures that these formulas may themselves occur in bounded induction. The [comparison test and limits of verification](../lk/admissibility.md#5-what-lean-verifies) distinguish these results from verification of an LK proof expander.

## Relativized WPHP

[Language.lean](BoundedPrimes/Relativized/Language.lean) defines $I\Delta_0(R)$ by adding a binary predicate, including its equality axioms, and allowing it in bounded induction with parameters. [Targets.lean](BoundedPrimes/Relativized/Targets.lean) uses the predicate itself. There is no assumption that its interpretation has a bounded definition in arithmetic.

```lean
Relativized.doubling_provable : Relativized.theory ⊢ Relativized.doubling
Relativized.quantitative_provable : ∀ a : ℕ, Relativized.theory ⊢ Relativized.quantitative a
```

The first sentence says that for $b>0$, any total relation from $[2b]$ to $[b]$ has a collision. For each fixed $a$, the second sentence quantifies over independent $m,b,X$ with $X>1$. If a total relation from $[m]$ to $[b]$ has no collision then $H^a m\le (H^a+1)b$, where $H=\lfloor\log_2 X\rfloor$. A collision uses distinct inputs with a common output. Neither statement assumes unique outputs.

[Recovery.lean](BoundedPrimes/Relativized/Recovery.lean) specializes these results to bounded arithmetic formulas with parameters. The original conclusions use Foundation's $I\Delta_0$ and cover the additional cases $X=0,1$. See the [proof guide](BoundedPrimes/Relativized/) for the checks and the scope of the formalization.

## Four squares

[FourSquares/Main.lean](BoundedPrimes/FourSquares/Main.lean) proves `four_squares_idelta0` and `four_squares_bounded_idelta0`. The latter states

$$
I\Delta_0 \vdash \forall n\,\exists a < n+1\,\exists b < n+1\,\exists c < n+1\,\exists d < n+1\;(n=a^2+b^2+c^2+d^2).
$$

The former drops all four witness bounds. Both are individual sentences. The [proof guide](BoundedPrimes/FourSquares/) describes the single use of weak pigeonhole in the modular step.

## Reading the module links

The [paper](../revision-17/idelta0-primes-proof.md) and [proof overview](BoundedPrimes/Relativized/) follow one expanded-language argument. The links below use Lean section names, several of which can occur in a single module. The initial arithmetic syntax and short computations also provide separate arithmetic schemas. From the running-sum calculus through the interval induction, the construction is in `Relativized.Proof`. All bounded-definability and induction hypotheses in this construction permit the added predicate. Numerical bounds remain arithmetic terms.

## The update lemma and message

* [Paths](BoundedPrimes/Paths.lean) defines a digit by looking for a power of two no larger than the input word. A witness for a higher power supplies each lower power. Paths read the bottom j bits most significant first.
* [Transcript](BoundedPrimes/Transcript.lean) uses the update hypothesis to record a path. [Update](BoundedPrimes/Update.lean) proves representability by bounded induction. The prefix above the final j bits of x is the quotient of x by the available power 2^j. The diagonal relation asks the output to differ from every diagonal run. Two distinct candidate outputs suffice because runs agree.
* [Schema](BoundedPrimes/Schema.lean) contains `updateFormula` and `models_updateSentence_iff`. A bounded formula F(y,c,i) gives the output y of decoder c at position i. For 0 < b and B = 2^b, assume exactly one y < B for each c < B and i ≤ b. The conclusion supplies a triple c,i,w in these bounds for which no d < B has entry w at i and preserves every other entry. Values of F outside the rectangle are irrelevant. The auxiliary globally bounded decoder is constructed with default zero.
* [Message](BoundedPrimes/Message.lean) and [MessageSchema](BoundedPrimes/MessageSchema.lean) construct the first such triple, ordered by c, i, w. The output formula `messageFormula φ` has arguments B,b,y,j and the free parameters of φ. Lean proves it is bounded and proves that, on j ≤ b, it gives exactly one value y, with y < B. Every code d < B fails on some entry. The result gives the message used in (11). The reconstruction implication (10) now follows from the local coding input described below.

## Short computation

[Block](BoundedPrimes/Block.lean), [Iteration](BoundedPrimes/Iteration.lean), [IterationFormula](BoundedPrimes/IterationFormula.lean) and [IterationSchema](BoundedPrimes/IterationSchema.lean) establish the following.

For a fixed bounded transition formula R(t,x,y), let h be positive. Suppose S = 2^k and K = 2^(k h) exist. If for every t and x < S there is exactly one y < S with R(t,x,y), the constructed bounded graph computes every length j ≤ h^(d+1), from every starting time a and every starting state x < S. It has a unique output in [0,S), returns x at time zero, and advances according to R(a+j,y,z). The depth d is a standard natural number. The quantities h,k,S,K,a,j are model elements. The graph takes all eight arguments k,S,K,h,a,j,x,y explicitly.

A block records at most h+1 states below K S. The next level records only the boundary states and checks the partial final block. Only the same two power witnesses are used at each depth. To apply this theorem to a transition initially specified only on a time interval one must give a default step outside the interval.

[Packing](BoundedPrimes/Packing.lean) packs values supplied by a bounded relation at every word position and proves that equal slots give equal codes. [PackingSchema](BoundedPrimes/PackingSchema.lean) proves that a bounded predicate on the first n positions determines exactly one c < K when K = 2^n is given. There is no assumption of total exponentiation.

## Short sums in pure IΔ₀

[PolySchema](BoundedPrimes/PolySchema.lean) contains the provability statement `poly_sum_idelta0`. For every fixed bounded arithmetic formula φ(t,v) with arbitrary free parameters and for standard naturals a and c, Lean proves

```lean
𝗜𝚫₀ ⊢ polySentence φ a c
```

[PolySum](BoundedPrimes/PolySum.lean) constructs the graph ψ(X,m,y) and proves its boundedness in `poly_bounded`. The two induction presentations are related by `idelta0_iff_isigma0`. The semantic interpretation is `models_polySentence_iff`. In an arbitrary model put H = ⌊log₂ X⌋, L = X^(c+1), p = 4a+8. The hypotheses are

* X > 0 and H ≥ (p(2p+4) + 2)² + 2(c+1).
* N ≤ H^a.
* For every t < N there is exactly one v < L satisfying φ(t,v). Other values outside the range are ignored.

Then there is exactly one y satisfying ψ(X,m,y) at each m ≤ N. At m = 0 its value is zero. At m < N, going to m+1 adds the unique v for t = m. Every output satisfies y ≤ mL. The sentence universally closes the free number parameters. The auxiliary power witnesses in the lower-level theorem `sum_idelta0` have been eliminated from the hypotheses of this version.

### Why these sums fit

1. [BitCount](BoundedPrimes/BitCount.lean) uses a saturating transition. The count is bounded by the prefix length, so saturation cannot occur in a step of interest. [Column](BoundedPrimes/Column.lean) exposes the column number as an argument of a bounded formula.
2. [Carry](BoundedPrimes/Carry.lean) computes the carry at any requested column and packs the low bits. [CarryLaw](BoundedPrimes/CarryLaw.lean) proves that, on appending v, the bottom j bits plus 2^j times the carry into position j increase by v modulo 2^j. At the full width this gives the exact recurrence. [Sum](BoundedPrimes/Sum.lean), [SumFormula](BoundedPrimes/SumFormula.lean) and [SumSchema](BoundedPrimes/SumSchema.lean) supply the graph, evaluation and first-order schema with explicit witnesses.
3. [Growth](BoundedPrimes/Growth.lean) and [Sizes](BoundedPrimes/Sizes.lean) justify the numerical choices inside the model. Put q = ⌊√H⌋. Both short computations use state width q and block length q. The witnesses 2^H, 2^q and 2^(q²) are all bounded by X. A single block fits below 2^(q²)·2^q ≤ X². The summand width is (c+1)(H+1), with radix bound (2·2^H)^(c+1). Only standard exponents occur in the polynomial terms.

The [expanded summation schema](BoundedPrimes/Relativized/PolySum.lean) permits a bounded oracle formula for each entry. [Sums](BoundedPrimes/Relativized/Sums.lean) uses it to form prefix graphs with bounded definitions in the expanded language.

## Rules for sums in arbitrary models

[SumFamily](BoundedPrimes/Relativized/Sums.lean) constructs one bounded-definable function U(t,i) for all prefixes of every row of a uniformly bounded-definable table. The number of rows can be arbitrary. The column length and entries obey the short-sum bounds. [SumRules](BoundedPrimes/Relativized/Sums.lean) uses `Sums n f y` to express existence of a bounded-definable running sum ending at y. This is a Lean predicate about the model. The induction in uniqueness and monotonicity uses the graphs of the running sums.

[Rectangle](BoundedPrimes/Relativized/Sums.lean) proves that both orders of a short double sum agree. For dimensions ≤ H^a and entries below X^(c+1), it uses the larger cutoff for c+1 to sum the partial totals. [Reindex](BoundedPrimes/Relativized/Sums.lean) inserts the graph of a bijection into that rectangle and evaluates singleton fibers. [Union](BoundedPrimes/Relativized/Sums.lean) bounds the sum of any covered weights and extracts a common zero column when total mass is below the number of columns.

[Cauchy](BoundedPrimes/Relativized/Sums.lean) uses the weighted inequality 2st∑fg ≤ s²∑f²+t²∑g² in the ordered semiring. For ∑f² > 0 choose s = ∑fg and t = ∑f² and cancel. The proof handles the opposite orientation and the all-zero case separately. This establishes Cauchy–Schwarz for three given nonnegative sums. Revision 7 treats the signed decoder scores by comparing two nonnegative counts.

## Seed averages and equation (2)

Use the binary tree with root 1, children 2z and 2z+1, and leaves B+y for y < B = 2^t. An integer numerator p on a common scale D represents p/D. For `AverageTree B e p` the local inequality is |2p(z) − p(2z) − p(2z+1)| ≤ 2e. The node bound p ≤ D is a separate hypothesis. Signed differences are represented by two nonnegative numerators.

* [Level](BoundedPrimes/Level.lean) and [Exact](BoundedPrimes/Relativized/Trees.lean) compute a node from two prefix sums. At width W each node covers B/W consecutive leaves. Its numerator is W times the count over that interval. [Seed](BoundedPrimes/Relativized/Trees.lean) produces one uniform family for any bounded predicate P(i,y) when B ≤ H^a. The denominator is B, the leaves are 0 or B and the error is zero.
* [Tree](BoundedPrimes/Relativized/Trees.lean) propagates a leaf bound by bounded induction. [Forest](BoundedPrimes/Relativized/Trees.lean) sums a short family of trees at each node. [Mask](BoundedPrimes/Relativized/Trees.lean) handles local child exchanges and the coefficients 1, −1/2, −1/2. [Xor](BoundedPrimes/Relativized/Trees.lean) constructs the actual operation and checks its bits and child action.
* [Discrepancy](BoundedPrimes/Relativized/Trees.lean) handles arbitrary short families of masks, including repetitions. [Subcube](BoundedPrimes/Relativized/Trees.lean) constructs the concrete coordinate masks and proves the subcube bijection. The ordered positions s(k) for k < w must be distinct and below t, with s bounded-definable. The two powers B = 2^t and N = 2^w must be available. Only N must be short.

For the coordinate version `subcube_discrepancy`, assume N ≤ H^a, the cutoff for a,c, 2D < X^(c+1), and three bounded-definable trees p,q,r of error e with all numerators ≤ D. On the common scale put F(z) = 2p(z) − q(z) − r(z). If |F(1)| > 2(d+2te), the conclusion gives some y < B with

$$
\left|\sum_{j<N} F\bigl(B+(y\mathbin{\mathrm{xor}} M(j))\bigr)\right| > 2Nd.
$$

Here M(j) places bit k of j at position s(k) and is zero elsewhere. For each fixed y, the words y XOR M(j) run exactly once over the words that agree with y outside those positions. Taking d/D = δ and e/D = η for positive D recovers the paper's threshold. The proof does not sum over all B leaves or all outside fixings. The approximate transfer in §6 uses this calculation with a scaled denominator.

## First design in §3

[PassSchema](BoundedPrimes/PassSchema.lean) gives `first_design_idelta0 (K : ℕ) : 𝗜𝚫₀ ⊢ passSentence K`. The external number K is fixed. [PassFormula](BoundedPrimes/PassFormula.lean) retains the arithmetic syntax of the design and uses the empty interpretation of the extra predicate to reuse the general construction. The equivalence `models_passSentence_iff` and the definition of `PassStatement` specify the content without expanding first-order syntax.

Take H = ⌊log₂ X⌋, L = ⌈log₂ H⌉, k = 8(K+2), Q = 2^k, p = KQ and e = ⌊L/4⌋. The hypotheses are H ≥ firstThreshold(K), L ≤ w ≤ KL, 1 ≤ n and n³ ≤ H. The threshold is a standard number defined in [FirstPass](BoundedPrimes/Relativized/Designs.lean). It is deliberately conservative.

* The seed length is t = wQ ≤ pL. The power 2^t exists and is at most H^(2p).
* E = 2^e exists with (nE)³ ≤ H². This is the table estimate in (3).
* There is a unique selected pair B,z. Here B = Q^w ≤ X and z is the least passing code below T = B^n ≤ X. The j-th word is the j-th base-B digit of z. Its i-th symbol is read in base Q. Its position in the seed is iQ plus that symbol. Every pair of distinct rows has fewer than e common positions. [ListFormula](BoundedPrimes/Relativized/Schedules.lean) proves equivalence between the arithmetic agreement test and this intersection property. [PositionFormula](BoundedPrimes/Relativized/Schedules.lean) queries one position using bounded witnesses for the selected pair.

[Counting](BoundedPrimes/Relativized/Trees.lean) counts definable images and in particular the subcubes of §2. [Rank](BoundedPrimes/Relativized/Designs.lean) proves that the number of earlier free coordinates bijects selected positions with an initial segment. [Completions](BoundedPrimes/Relativized/Designs.lean) packs whole symbols using these ranks. With c free positions there are exactly Q^c completions. [Forbidden](BoundedPrimes/Relativized/Designs.lean) allows every mask with at most w−e free positions and uses the disagreement mask to detect all words with at least e agreements. The union bound is 2^w Q^(w−e) per previous word. [Greedy](BoundedPrimes/Relativized/Designs.lean) applies bounded induction to construct a packed list.

The proof of [FirstSizes](BoundedPrimes/Relativized/Designs.lean) includes the strict inequality n·2^w·Q^(w−e) < Q^w and the storage estimate kwn ≤ H. The only internal powers used are witnessed. The counting formula itself is checked in [CountFormula](BoundedPrimes/Relativized/Schedules.lean). The bounded selection test in [ChooseDesign](BoundedPrimes/Relativized/Schedules.lean) does not take a rank function or a pre-existing list as a parameter.

## Exact first generator pass through the outside fixing

[FirstHybrid](BoundedPrimes/Relativized/Predictors.lean) proves `first_hybrid_pass` for any bounded-definable source bit predicate P and test A. It makes no hardness assumption. A stage j is indexed by the number of output bits already generated. These occupy the low j positions. The suffix word supplies all remaining bits. The index of a test in the uniform family is jN+y with N = 2^n and y < N. For each stage and suffix the root T(jN+y,1) counts accepting seeds among S = 2^t choices. At stage zero the count is S times the bit A(y).

Fix a stage j < n and force position j of y to 0 and to 1, obtaining y₀,y₁. Write F,G,H' for the three Boolean tests at (j+1,y), (j,y₀) and (j,y₁). If their counts are f,g,h and W ≤ X, the failure hypothesis is

$$
  W\,|2f-g-h| > 2S.
$$

The formal conclusion gives one fixing outside the current set of w positions. With M = 2^w, the local counts satisfy the same strict inequality with 2M on the right, and each compatible seed is visited exactly once. [ScaledTree](BoundedPrimes/Relativized/Predictors.lean) and [LocalGap](BoundedPrimes/Relativized/Predictors.lean) carry out this comparison entirely with nonnegative sums. [HybridFailure](BoundedPrimes/Relativized/Predictors.lean) transfers it to the generator. [Earlier](BoundedPrimes/Relativized/Predictors.lean) proves the forced-bit identity and shows that a preceding output bit at a fixed outside assignment depends only on the intersection with the current set, whose size is below e.

## The predictor in §6.1

[Overlap](BoundedPrimes/Relativized/Predictors.lean) packs the common coordinates in increasing order and pads the address with zeros. Two current words with the same address give the same earlier bit at a fixed outside assignment. [Lookup](BoundedPrimes/Relativized/Predictors.lean) builds one string of nE bits with E = 2^e. A bit is set precisely when a realizing seed exists with the corresponding earlier output. The bounded predicate `Supplied` uses only the string, the design and ranks, the test A, the stage, input and suffix. It can evaluate arbitrary supplied data.

[CubeInputs](BoundedPrimes/Relativized/Predictors.lean) inserts any current word into the fixed outside assignment. This gives a bijection for the change of variables, so sums transfer by `sum_reindex`. [Advantage](BoundedPrimes/Relativized/Predictors.lean) represents the signed predictor by two predicates G and H. If u counts the chosen test (G on P = 0, H on P = 1) and v counts the opposite choice, `Advantage P G H M W k` asserts

$$
                 Wv + kM < Wu .
$$

Thus for positive W and M the correlation of the difference of the two tests with the sign of P is strictly greater than k/W. [FixedSample](BoundedPrimes/Relativized/Predictors.lean) and [Predictor](BoundedPrimes/Relativized/Predictors.lean) encode the sign by ordering the two forced suffix words. The range is N²·n·B, with N = 2^n and B = 2^(nE). This uses a second suffix slot in place of a separate sign bit. The predictor pair is fixed before the source. A genuine failure gives a description with the claimed advantage.

[FirstPredictor](BoundedPrimes/Relativized/Passes.lean) gives k = 2 under exact averaging. [ErrorBudget](BoundedPrimes/Relativized/Passes.lean) and [ApproxSample](BoundedPrimes/Relativized/Passes.lean) give k = 1 under approximate averaging when 4tWη ≤ D for numerator error η and seed denominator D. The proof multiplies the tree by 2W before applying (2), allowing all thresholds to stay integral. [SeedOracle](BoundedPrimes/Relativized/Passes.lean) makes stage zero exact, and [SecondPredictor](BoundedPrimes/Relativized/Passes.lean) gives the second reduction. Neither reduction assumes the existence of a coded truth table for P.

## The second design without a field

[Cubic](BoundedPrimes/Relativized/CubicDesign.lean) proves uniqueness from four distinct evaluations by cancelling positive differences between successive points. [FourHits](BoundedPrimes/Relativized/CubicDesign.lean) extracts four ordered positions from any bounded count of at least four. [IntegerDesign](BoundedPrimes/Relativized/CubicDesign.lean) and [CubicSizes](BoundedPrimes/Relativized/CubicDesign.lean) then give a replacement for (4).

Take L = ⌈log₂ H⌉, v = 2^⌊L/4⌋ and B = 2Cv. Then n ≤ CH ≤ B⁴. Express the row number in base B using four digits a,b,c,d, and use the graph of

$$
                     a+x(b+x(c+xd)),\qquad 0\le x<w.
$$

Every value is below Bw³, so the seed length is t = Bw⁴. At most three evaluations agree between distinct rows. Thus e = 4 and E = 16. In particular 16n bits suffice for the earlier tables. Under the explicit cutoff, w ≤ L², C ≤ L, t ≤ L¹⁰v and v⁴ ≤ 2H. Since L¹²⁴ ≤ 2H and L ≥ 2, the proof gives t¹² ≤ H⁴ and hence t³ ≤ H. The construction replaces the use of fields in §3 only. The fields for §5 are constructed below.

## From a local guarantee to (9)

[SingleDecoder](BoundedPrimes/Relativized/Passes.lean) constructs the word decoder for a fixed bounded candidate test and a predicate for reading a one at zero. Each bit requires a unique passing candidate with that output. It is zero on ties, no match or an out-of-range description. The proof uses bit comprehension for the whole word. [Reconstruction](BoundedPrimes/Relativized/Passes.lean) derives a single shared key by a short union bound and packs it with the predictor. Applying the missed edit to this decoder yields hardness conditional on the local guarantee. The decoder never queries the message.

The interface for the local guarantee is [Pointwise](BoundedPrimes/Relativized/Hardness.lean). For every fixed pair of bounded tests G,H, the candidate check and the predicate for reading its answer must be fixed before the message. Every bounded message of b+1 words, where b = 2²⁰(C+1)H, must have a bounded source P fixed before a predictor description is selected. If a description attains advantage greater than 1/W, the following must hold.

* There is a nonempty sample interval of size R ≤ H^a with a valid short-count cutoff, keys below X, and a bounded failure relation on locations and samples.
* For every location, if v is its failure count then H¹²v ≤ R. At a successful sample the test has exactly one passing candidate below X, with the correct message bit.
* The interface permits any construction meeting these conditions. The construction supplies a specific score test and reduces the work to the two hypotheses below.

[MessageSizes](BoundedPrimes/Relativized/Hardness.lean) proves the location and storage estimates. [FirstOracle](BoundedPrimes/Relativized/Passes.lean) includes the row index in the first predictor code so that one source works for all rows. [BatchTrees](BoundedPrimes/Relativized/Passes.lean) uses one formula for all their stages and suffixes. [NodeWord](BoundedPrimes/Relativized/Passes.lean) and [EstimateTree](BoundedPrimes/Relativized/Passes.lean) translate the suffix recurrence into the tree convention in §2. [TwoPass](BoundedPrimes/Relativized/Passes.lean) verifies the transfer of precision from d+10 to d. [DescriptionBounds](BoundedPrimes/Relativized/Hardness.lean) bounds the first description count including its row index by X^(4+2C), and the second by X^(19C).

The theorem `section_six_from_pointwise` assumes the two versions of `HasPointCode` at these capacities, the explicit cutoffs, C ≥ 1 and n ≤ CH. It supplies N = 2^n and one positive denominator D ≤ H^(d+10+2·firstScale K) before quantifying over the predicate A. A single bounded-definable function r gives the numerators at all stages and padded suffixes. Its values lie between 0 and D, its leaves are exact, and its averaging errors are at most H^(-d). [UniformSix](BoundedPrimes/Relativized/Hardness.lean) also proves a family version for m+n ≤ CH. One test on the concatenated word yields one formula for all 2^m rows. [Subtree](BoundedPrimes/Relativized/Hardness.lean) extracts those rows without changing the error. The tree form uses denominator H^d·D and numerator error D.

These are results in arbitrary models. The quantifiers over predicates and standard constants are external to arithmetic. No uniform assertion over a satisfaction predicate occurs inside a model. The project does not yet include a syntactic derivation of the full counting lemma.

## The field, polynomials and decoder

The following proofs work in every model of Foundation's 𝗜𝚺₀. Word counts and vector lengths are model elements. No total integer exponentiation or external enumeration of an interval is used. The output of `binary_field` is a package of bounded definable operations and their laws on an interval. A separate syntactic derivation of the full counting theorem remains open.

### The field tower

Let w be a power of two and p = 2^w. [WordField](BoundedPrimes/Relativized/Fields.lean) needs the additional witness 2^(4(w+1)w³) for the multiplication certificates. [FieldSizes](BoundedPrimes/Relativized/Polynomials.lean) derives that witness from the standard threshold for the decoder. The certificate is a list of at most w³ numerical claims. Each claim occupies 4(w+1) bits. A base claim is checked directly. A larger claim must cite five products at half the bit width, including multiplication by the extension constant. [ProductTotal](BoundedPrimes/Relativized/Fields.lean) combines the five lists into one and adds the conclusion. [ProductUnique](BoundedPrimes/Relativized/Fields.lean) proves uniqueness by bounded induction on the interval size. The order of the records carries no logical force.

[Quadratic](BoundedPrimes/Quadratic.lean) proves a useful simplification of §1.3. If c is outside the image of x²+x, adjoin T with T²=T+c. The T coefficient of (a+bT)²+(a+bT) is b²+b. Consequently cT is outside the next image. Starting at 1 in the two-element field, the distinguished word always has only its top bit set. At alphabet size p its numerical value is p/2. [Tower](BoundedPrimes/Relativized/Fields.lean) verifies the induction in the model. This avoids any search for successive extension constants.

### Grid and polynomial agreement

[DecoderScale](BoundedPrimes/Relativized/Grid.lean) supplies the sizes under one explicit lower bound on H = log X. Write L = ⌈log₂ H⌉ and a = 2d+20. The field width is between aL and 2aL. The grid side s is the least integer with H ≤ s¹⁰. All (b+1)b locations fit into s³² points. The degree bound h is 64(s−1). The coefficient length satisfies (w(h+1))³ ≤ H. The canonical coefficient interval has size K = 2^(w(h+1)) ≤ X. Here K denotes the number of polynomial codes, separate from the width constant in the older §6 statements. The predictor input interval has size p³³, the sample interval p⁶⁴ and the key interval p⁶⁵ < X.

[Horner](BoundedPrimes/Relativized/Polynomials.lean) reads coefficients in descending order, allowing leading zeroes. A trace starts at zero and appends the next value after each coefficient. At an agreement point t, the first h noninitial values give the quotient coefficients. [Synthetic](BoundedPrimes/Relativized/Polynomials.lean) proves the division identity at every stage. [CommonReduction](BoundedPrimes/Relativized/Polynomials.lean) proves that distinct inputs give distinct quotients when their final values agree at t. Every other agreement persists. [RootCover](BoundedPrimes/Relativized/Polynomials.lean) constructs a code for h slots covering the agreement set by bounded induction. [PolynomialAgreement](BoundedPrimes/Relativized/Polynomials.lean) uses a short union bound on singleton sets. The result at the actual parameters is `decoder_polynomials` in [DecoderBounds](BoundedPrimes/Relativized/Grid.lean).

### Characters and changes of variables

The construction uses the character family now described in §5.1 of the revised paper. Its sign is (−1) raised to the low bit of the field product uv. [CharacterBalance](BoundedPrimes/Relativized/CharacterSums.lean) proves that two distinct u give matching signs on exactly p/2 choices of v by parametrizing the even products of the difference. [CharacterCorrelation](BoundedPrimes/Relativized/Analysis.lean) proves 2U = (p−1)p + pr, where U counts matching signs for nonzero t and all v and r counts nonzero agreement points. Thus r ≤ h gives the required upper bound. This proof uses a double sum. The score uses a single packed index. Revision 7 proves the reindexing in `DecoderScale.packed_correlation`.

[CurvePermutation](BoundedPrimes/Relativized/Curves.lean) proves that (A,B) ↦ (C(t),C(t′)) and (A,B) ↦ (C(t),B) are definable permutations for the corresponding distinct nonzero parameters. It also proves count transfer. [CurveScale](BoundedPrimes/Relativized/Curves.lean) and [PolynomialScale](BoundedPrimes/Relativized/Curves.lean) verify (A,B) ↦ (cA,c²B) and Q(t) ↦ Q(ct) for nonzero c. [CurveScore](BoundedPrimes/Relativized/Curves.lean) reindexes the two unsigned counts that express the signed score. [CompetitorChange](BoundedPrimes/Relativized/Curves.lean) identifies the event at c with the event at one on the rescaled curve for the correspondingly transformed polynomial. Revision 7 uses this equivalence in the numerical estimate.

### Inputs to the reconstruction

[Candidate](BoundedPrimes/Relativized/Candidates.lean) defines the bounded test at a location y. A sample z encodes the anchor point and B. The key appends the field value of the encoder at the anchor. The test inverts the anchor change of variables, checks the candidate at one, and applies the score threshold 1/(4H^d). [CurveFailure](BoundedPrimes/Relativized/Candidates.lean) describes a failure as a true restriction failing the score or a distinct passing candidate matching it at one. [CurveRecovery](BoundedPrimes/Relativized/Analysis.lean) proves correctness off this event.

[LocalAnalysis](BoundedPrimes/Relativized/Analysis.lean) and [SectionSixCurves](BoundedPrimes/Relativized/Analysis.lean) state the inputs discharged in revision 7. For each decoder scale and field there must be a fixed bounded definable location map satisfying both conditions.

1. `WordField.Interpolation` asks for a bounded definable encoder for each word table. It must take the correct bits at the locations, stay in the field and have a coded polynomial restriction to every required curve.
2. `WordField.RateBound` asks that for each such encoder and predictor meeting the advantage threshold, each location has a failure count v satisfying H¹²v ≤ p⁶⁴. Both estimates are proved below.

`DecoderScale.point_code` turns these inputs into `HasPointCode` for every predictor capacity exponent and a sufficiently large width constant. `section_six_from_curves` gives (9) with an explicit standard cutoff, conditional on `CurveInputs` at d and d+10. The predicate `CurveInputs` quantifies over all fields satisfying the stated laws at a decoder scale. For a proof specialized to a specific field, `DecoderScale.point_code` also applies directly to a chosen field.

## Additive counting and its use

[UniformCounting](BoundedPrimes/Relativized/Supply.lean) gives the main results. For standard integers C ≥ 1 and d ≥ 0 let H = log X. In any model of the indicated bounded induction theory, assume H ≥ curveThreshold C d and n ≤ CH. The cutoff is a standard natural number, possibly very large. The proof constructs N = 2ⁿ ≤ X^C and a common positive D bounded by H raised to the standard exponent d+10+2·firstScale(decoderWidth(d+10)). Both precede the choice of predicate. For every bounded-definable A the theorem `suffix_counting` supplies a bounded-definable function r on levels and words.

* Every entry lies in [0,D]. At level zero r(0,y) equals D times the indicator of A.
* At level j the result depends only on positions j through n−1. For the two words l and h obtained by forcing bit j of y to zero and one, the absolute difference between 2Hᵈr(j+1,y) and Hᵈ(r(j,l)+r(j,h)) is at most 2D. Dividing by 2DHᵈ gives exactly (9).
* For n+k ≤ CH, `uniform_counting` gives one graph for all parameters t below 2ᵏ, by packing t in the high bits. A parameter belonging to the definition of the predicate itself can have arbitrary size. There is no quantifier in the arithmetic language over all functions or all formulas. This result is semantic and does not produce a single first-order syntax transformation for (9).

### How the assumptions are discharged

1. [Represents](BoundedPrimes/Relativized/Restrictions.lean) proves linear operations on descending coefficient slots. [TensorStep](BoundedPrimes/Relativized/Interpolation.lean) extends one grid coordinate at a time. At each coordinate the new bound on degree grows by 2(s−1). [Interpolation](BoundedPrimes/Relativized/Interpolation.lean) constructs the encoder and proves the correct locations and curve restrictions. There is no predictor in this construction.
2. [ShortIntervals](BoundedPrimes/ShortIntervals.lean), [TotalFamily](BoundedPrimes/Relativized/Totals.lean) and [PackSum](BoundedPrimes/Relativized/PackSum.lean) give exact short sums with free parameters, a bounded formula for a sum with a varying row and a packed rectangle identity. The value of `total` is used with evidence of a running sum. Its default value outside this domain plays no mathematical role. A `Brief` interval is bounded by a fixed power of the logarithm of an available model element.
3. [CurveVariance](BoundedPrimes/Relativized/Moments.lean) bounds deficient rows using the first two moments. [TrueEvent](BoundedPrimes/Relativized/Moments.lean) identifies the packed tests. [MissBound](BoundedPrimes/Relativized/Moments.lean) proves the estimate for the actual score. The signed point score is shifted by p and the square is expanded with nonnegative terms on both sides. [TailSquare](BoundedPrimes/Relativized/Moments.lean) records the inequality.
4. [LeastCompetitor](BoundedPrimes/Relativized/Lists.lean) selects one polynomial for each bad parameter. [Repetitions](BoundedPrimes/Relativized/Lists.lean) uses the agreement count to charge repetitions. [ListInequality](BoundedPrimes/Relativized/Lists.lean) and [ListBound](BoundedPrimes/Relativized/Lists.lean) handle signed correlations by counting the two signs separately. No enumeration of the coefficient space occurs.
5. [RivalAverage](BoundedPrimes/Relativized/Failure.lean) transfers the rival bound to the anchor. [FailureUnion](BoundedPrimes/Relativized/Failure.lean) identifies the actual union on the sample space. [SectionSixBounds](BoundedPrimes/Relativized/Failure.lean) applies the two bounds and the numerical budget to the reduction. [AdditiveCounting](BoundedPrimes/Relativized/Supply.lean) supplies both bounds at both precisions. The resulting `additive_counting` has only the displayed size and model hypotheses.
6. [SuffixTree](BoundedPrimes/Relativized/Averaging.lean) clears the low bits to obtain exact suffix dependence. [ParameterTree](BoundedPrimes/Relativized/Averaging.lean) treats the parameter as fixed high bits. [MeanComparison](BoundedPrimes/Relativized/Averaging.lean) accumulates errors linearly in the level. [MeanSum](BoundedPrimes/Relativized/Averaging.lean) handles short weighted families and [GridAverage](BoundedPrimes/Relativized/Comparison.lean) handles nonnegative grid tests through threshold indicators. Signed comparisons can be expressed by placing separate sums on opposite sides.

## XOR comparison and shear orthogonality

[PairComparison](BoundedPrimes/Relativized/Comparison.lean) supplies a short proof of the required invariance. Compare the sum of each tree and its translate by a fixed mask. The root is doubled, and a pointwise equality of pair sums gives a root comparison with error n(E+F) in numerator units. This avoids rearranging levels of a tree. [SwapMean](BoundedPrimes/Relativized/Comparison.lean) applies this to an arbitrary transposition. [ShearCounting](BoundedPrimes/Relativized/Comparison.lean) proves existence and the quantitative bound for indicators for a block controlled by its complementary coordinates, when the combined test and parameter length fits in CH. For independent choices of endpoint estimates the comparison in [ShearComparison](BoundedPrimes/Relativized/Comparison.lean) costs at most 2n(n+2)/W after normalization.

[SectionAverage](BoundedPrimes/Relativized/Reveals.lean) compares a tree with the average over the sections at any ordered selection of positions with short block size. The section tests are still applied to full-length words. The positions that are overwritten become dummy arguments. [ExactComparison](BoundedPrimes/Relativized/Reveals.lean) uses any given running count as the exact reference, without assuming that all long counts exist. [InitialDensity](BoundedPrimes/Relativized/Reveals.lean) obtains both the initial-interval and subsingleton estimates.

[RevealDifference](BoundedPrimes/Relativized/Reveals.lean) represents a signed difference by a pair of components, using the value at a word and the value at its sibling. [Telescope](BoundedPrimes/Relativized/Energy.lean) bounds the difference between their summed differences and twice the leaf-minus-root value by 2nE. [ShiftSupport](BoundedPrimes/Relativized/Reveals.lean), [ShiftOdd](BoundedPrimes/Relativized/Reveals.lean) and [ShiftEven](BoundedPrimes/Relativized/Reveals.lean) work with the interleaved, reversed reveal ranks in [RevealOrder](BoundedPrimes/Relativized/Reveals.lean). [ShiftCancellation](BoundedPrimes/Relativized/Reveals.lean) treats every pair of distinct terms. If their final positions coincide, the flip at the larger source position exchanges one pair of components and fixes the other.

[GridFamily](BoundedPrimes/Relativized/Energy.lean) produces one uniform graph of trees for many nonnegative grid tests. [OrthogonalSum](BoundedPrimes/Relativized/Energy.lean) sums the off-diagonal error over all ordered pairs of a short family of k terms, with a bound k²n(2E) in the common numerator units. This compares the square of the sum with the sum of squares. [Reveals](BoundedPrimes/Relativized/Energy.lean) applies it to the original differences. [ShiftEnergy](BoundedPrimes/Relativized/Energy.lean) applies it to the 4(l−2) interior terms after the four actual shears on two l-bit words. Its hypotheses include a family of trees, bounded components, a short threshold interval and room for the packed threshold and pair index. [ShiftFamily](BoundedPrimes/Relativized/Energy.lean) constructs the shear maps. The quantitative result compares with the diagonal of the moved terms. Revision 9 continues from this comparison.

## A combined spectral inequality

[ShiftDiagonal](BoundedPrimes/Relativized/Moves.lean) groups the squared components before changing variables. [InteriorEnergy](BoundedPrimes/Relativized/Moves.lean) proves that the shifted square compares with twice the original interior diagonal. [RevealFrame](BoundedPrimes/Relativized/Moves.lean) handles definable subfamilies. The original signed sum splits exactly at four boundary coordinates in [ReverseInterior](BoundedPrimes/Relativized/Moves.lean).

[MeanLE](BoundedPrimes/Relativized/Moves.lean) gives the meaning of the conclusion. For `MeanLE n N w a p q`, two auxiliary nonnegative trees with common step error E witness a pointwise upper bound on w(p−q). If their roots differ in the indicated direction by at most c, the charged cost is a = c + 2nE. For any two endpoint trees with leaves wp and wq and errors F and G, `MeanLE.bound` gives the root inequality with additive error a + n(F+G). All these expressions are implemented without signed subtraction. The auxiliary functions need not be chosen canonically.

[GapSquares](BoundedPrimes/Relativized/Moves.lean), [PayForms](BoundedPrimes/Relativized/Moves.lean) and [CombinedMoves](BoundedPrimes/Relativized/Gap.lean) prove the two group estimates and add them before using orthogonality. [GapAssembly](BoundedPrimes/Relativized/Gap.lean) replaces both squared terms by the full reveal energy. [GapResidual](BoundedPrimes/Relativized/Gap.lean) controls the telescoping error. See §7.2 of the paper for the algebra.

[SpectralGap](BoundedPrimes/Relativized/Gap.lean) proves `spectral_gap` on n = 2l bits for l ≥ 2. The inputs are an exponential witness, a family as in §6, a suffix mean tree with step error E and values bounded by a short b, the space inequality below, and a shift family. The latter is constructed by `shift_family`. For leaf f and root m let x = 2f, c = 2m. The signed difference of the two concluding tests is

    2(x − c)² − 16 Σ_shear (x − x∘S)² − 2 Σ_flip (x − x∘F)².

The scale is WD. Divide by 8WD and by the square of the input denominator to obtain coefficients 8 for shears and 1 for flips. The error in numerator units is `spectralError l b D W E`, plus propagation for the endpoint trees. No positivity of WD is needed until division. The parameter capacity is chosen separately from the size of the cube.

## From the spectral bound to variance decay

[WideSupply](BoundedPrimes/Relativized/Gap.lean) proves `arbitrary_supply`. Given N = 2ⁿ, any short requested precision and any model element R, there is a uniform family of trees with R parameter values. Increase the auxiliary bound in (9) to dominate both N and twice R. The threshold is chosen before the predicate. Both resulting scales are short. [GridFamily](BoundedPrimes/Relativized/Energy.lean) now uses `TestSupply n N R D W`. In `spectral_gap` the space inequality is 18(nb)²(n+1) ≤ R.

[SpectralRate](BoundedPrimes/Relativized/Gap.lean) gives the numerical error bound after the spectral estimate. The capacity and precision are chosen before the bounded test. All estimates are cleared comparisons of nonnegative terms in the model.

[LazyDrop](BoundedPrimes/Relativized/Walk.lean) uses the square inequality on just the eight moved neighbors. [Recenter](BoundedPrimes/Relativized/Walk.lean) recenters at the next tree's root. [LazyContraction](BoundedPrimes/Relativized/Walk.lean) proves the cleared 512 to 510 inequality, which gives (13). [LazyRate](BoundedPrimes/Relativized/Walk.lean) bounds its error. [VarianceStep](BoundedPrimes/Relativized/Walk.lean) propagates the comparison to endpoint trees and takes the positive part of their root difference.

[DecayBlock](BoundedPrimes/Relativized/Walk.lean) and [DyadicDecay](BoundedPrimes/Relativized/Walk.lean) use bounded induction on blocks of 256 steps. Given 512v(i+1) ≤ 510v(i)+E, one obtains 2v(i+256) ≤ v(i)+E. Consequently K v(256J) ≤ v(0)+KE when K = 2^J. Only the supplied power and its initial segment are used.

[WalkCounting](BoundedPrimes/Relativized/Walk.lean) proves `walk_counting`. Assume 2l bits with l ≥ 2, a short K = 2^J, a short grid bound b, and L ≥ 256J. The conclusion chooses four positive short parameters d, e, D, W and the actual shear family T. For every bounded-definable family P(i,y) ≤ b satisfying the exact lazy recurrence through L, one obtains three uniform graphs H, A₁, A₂ for the means and both square components. [WalkBounds](BoundedPrimes/Relativized/Walk.lean) specifies their leaves and errors. The clipped difference of the two square trees’ root values is `varRoot`, where both roots are at the same time and vertex zero. In ordinary notation v(i) = max(A₁(i,n,0) − A₂(i,n,0), 0). For n = 2l the theorem gives

    K v(256J) ≤ 9 (edb)² WD
    |H(j,n,0) − H(0,n,0)| ≤ j n(n+3) bd   for j ≤ L.

Here e and W are each at least 49680 n⁴ K. For b positive, dividing by 4(edb)²WD in the first estimate and edb in the second gives variance at most 9/(4K) and drift at most j n(n+3)/e. This is a result about any sequence satisfying the recurrence. Revision 12 constructs this family below.

## The intersection estimate and simulation

[CurveMixing](BoundedPrimes/Relativized/Mixing.lean) proves `curve_mixing`. On 2l bits with l ≥ 2, take a power of two J with short K = 2^J. Put L = 256J. There is a field with b = 2^(4L) elements and an explicit shear family. Any two distinct block indices below c < b give a permutation of ordered pairs of walk words as the label runs through b² values. [CurveLabels](BoundedPrimes/Relativized/Mixing.lean) proves this using the two-point interpolation lemma of §5. Each of the two input sequences must satisfy [WalkTest](BoundedPrimes/Relativized/Mixing.lean), begin at b times its indicator and end at the exact count of its bounded word test. Write B = edb. For initial roots R, S and intersection roots G(z), the cleared estimate is

    K B² Σ_z G(z) ≤ σ b² (K R S + (12+2L) B²).

The initial trees have scale B and error bd. A common family of intersection trees has scale σ and inverse precision ρ ≥ 2lK. The theorem constructs the trees. It requires the recurrence and terminal count identities.

[ColumnSetup](BoundedPrimes/Relativized/ColumnsLong.lean) gives a field of size p = 2^w, a capacity K = 2^(w(h+1)), a state bound S = 2^(w²) and a legal two-level iteration for any n for which 2^n exists. Here h < p and n < w(h+1). For each field point t, pack the evaluations of the w coefficient columns (15). The states together determine the long input by [ColumnState](BoundedPrimes/Relativized/ColumnsLong.lean). [ColumnPair](BoundedPrimes/Relativized/ColumnsLong.lean) gives a bounded formula for running both words. [ColumnSimulation](BoundedPrimes/Relativized/ColumnsLong.lean) proves existence and uniqueness up to L ≤ n if the bounded invariant holds initially and each allowed long state has a successor preserving the invariant and realizing the prescribed short transition at every point.

## Concrete paths and the averaged intersection bound

[ColumnTransport](BoundedPrimes/Relativized/ColumnsLong.lean) projects the graph of a long transition to each field point. Agreement at that point is a congruence for XOR, and for left shift when the top bit has room. The projected graph uses zero as the default on unreachable short states. [MovePlan](BoundedPrimes/Relativized/ColumnsLong.lean) proves the invariant that the degree budget grows by two per step. [IndexedRun](BoundedPrimes/Relativized/PathsLong.lean) pairs the word parameter with the field point to get one bounded graph.

[ReadMove](BoundedPrimes/Relativized/PathsLong.lean) proves the actual eight nontrivial moves and the idle move agree with the low coefficients of the update. [WordPaths](BoundedPrimes/Relativized/PathsLong.lean) gives a single bounded-definable W(z,i,y) with values in the cube, the identity at time zero and the exact successor equation for every word z. The inputs are the cube power, a shear family and the power b = 2^(4L). [PathPermutation](BoundedPrimes/Relativized/PathsLong.lean) proves the graph obtained by swapping starting and ending vertices is a permutation. Its image of A has the predicate A(W(z,i,y)).

[PathCount](BoundedPrimes/Relativized/PathsLong.lean) proves the exact lazy recurrence by summing over 16b words. One decomposition repeats the same count sixteen times. The other splits off the first symbol. [WalkMixing](BoundedPrimes/Relativized/Projections.lean) proves the cleared inequality displayed above for every two bounded-definable predicates, now with no assumptions on paths, terminal counts or the recurrence. Read the quantifiers in [verification.txt](verification.txt). The field, paths and scales precede the predicates.

## Composing projections and the density step

[ProjectionTotal](BoundedPrimes/Relativized/Projections.lean) proves `shrinking_projections`. Use two l-bit words, dropping u bits from each for J projections, and assume 2+uJ ≤ l. The field has b = 2^(4s) elements, and the power D = 2^(4sJ) is supplied. The witnesses for projections are words below D. Labels are packed below D². Each stage computes the low bits of the prescribed walk on the largest cube. [ReverseSegment](BoundedPrimes/Relativized/Projections.lean) checks a reversed block of symbols. [ProjectionStep](BoundedPrimes/Relativized/Projections.lean) proves that every additional label can be appended uniformly for all inputs, with exactly the prescribed projection.

[SharedMixing](BoundedPrimes/Relativized/Density.lean) transfers (14) to a common field and any trees at the required precision. [Marginal](BoundedPrimes/Relativized/Density.lean) uses a complement and the full cube for the lower bound on the average moved density. [LabelUnion](BoundedPrimes/Relativized/Density.lean) sums over the labels and the ordered pairs of blocks. [HighTree](BoundedPrimes/Relativized/Density.lean) compares the q high-bit sections with the large tree using a short sum. With K = 2^h, s = 256h and H = 22+2s, [ProjectionDensity](BoundedPrimes/Relativized/Density.lean) gives

    K B q v ≤ K B a + K q² a² + densityLoss(q,H) B².

Here B is the numerator scale, v is the large root and a bounds all image roots. In [DensityStep](BoundedPrimes/Relativized/Density.lean), let M be the planned smallest cube size, B = Z E, 8 Z q² ≤ M² and 2 Z densityLoss(q,H) ≤ K. Then M a ≤ 2B gives q v ≤ a+E. Inspect `DensityData` for the precision, power, and uniform tree-supply conditions. Its structure is an explicit hypothesis of this theorem.

## The interval induction and weak pigeonhole theorem

[IntervalInduction](BoundedPrimes/Relativized/Intervals.lean) proves (17) using bounded induction. [IntervalConclusion](BoundedPrimes/Relativized/Intervals.lean) compares the root with an initial segment. [PigeonScale](BoundedPrimes/Relativized/Pigeonhole.lean) constructs the uniform supply for all parameters and [PigeonInstance](BoundedPrimes/Relativized/Pigeonhole.lean) discharges the numerical conditions.

[Pigeonhole](BoundedPrimes/Relativized/Pigeonhole.lean) handles the general model inequality, bounded choice and total relations in the expansion. [Main](BoundedPrimes/Relativized/Main.lean) applies this to the atom itself. [Specialization](BoundedPrimes/Relativized/Specialization.lean) transfers the result to the original arithmetic [sentences and model hypotheses](BoundedPrimes/PigeonStatements.lean).

For model elements m, p and r, [WeakPigeonhole](BoundedPrimes/WeakPigeonhole.lean) proves

    Compression m p f → Brief r → r*m ≤ (r+1)*p.

Compression requires a bounded-definable total function f with range below p and injectivity on the inputs below m. Brief r means that r is bounded by a fixed standard power of the logarithm of some model element, with room for the counting construction. The latter condition can be supplied by enlarging that element. [RelationalPigeonhole](BoundedPrimes/RelationalPigeonhole.lean) proves (A) for arbitrary bounded relations total below m into p whose different inputs have disjoint possible outputs. These are semantic statements with no standardness assumption on the interval sizes.

## First-order conclusions

[PigeonSchema](BoundedPrimes/PigeonSchema.lean) gives the arithmetic specialization of (A), with any fixed standard exponent d and any binary bounded formula φ with parameters. It requires that every input have an output in range. The second condition says that two inputs sharing an in-range output must be equal. The result is the cleared inequality, also when the input length or target length is zero. The theorem double_pigeonhole_idelta0 proves the separate collision statement for each such φ.

For §1.2 the [prime powers](BoundedPrimes/PrimePowers.lean) are characterized by their prime divisors. [PrimeCut](BoundedPrimes/PrimeCut.lean) uses two bounded minima to cover bit positions. [PrimeSlots](BoundedPrimes/PrimeSlots.lean) gives an injection from the transported triples to the doubled bit positions of a distance. [PrimeRouting](BoundedPrimes/PrimeRouting.lean) combines the marked rows with the transported slots. [PrimeCompression](BoundedPrimes/PrimeCompression.lean) proves a prime exists in (a, a¹¹] for a ≥ 6 in an arbitrary model.

[UnboundedPrimes](BoundedPrimes/UnboundedPrimes.lean) applies this last result to x+6 for every x. It proves AllModels, then Target by completeness, then 𝗜𝚫₀ ⊢ unboundedPrimes using the equivalence of the two presentations of bounded induction. [PrimeStatements](BoundedPrimes/PrimeStatements.lean) gives a second proof of provability with the primality predicate written out and a separate derivation of the interval bound. All these endpoints are unconditional. The semantic counting lemmas they use do not need separate first-order counting schemata.

## Audit boundary

See [verification.txt](verification.txt) for the combined build, checks of the public statements, dependency checks and Nanoda output. The ten principal conclusions are listed in [scripts/nanoda.json](scripts/nanoda.json). Section 11 of the [paper](../revision-17/idelta0-primes-proof.md) concerns propositional proof complexity. This translation and explicit first-order proof extraction are outside the Lean development.
