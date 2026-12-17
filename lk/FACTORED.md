# Checking both summation proofs inside the certificate

The full proofs can be checked without any instruction specific to summation. The writer puts the derivations of both running-total theorems in the same file as their uses. The reader knows how to check proofs with **bounded definitions and uniform substitution**. It has no list of accepted theorems or formulas for summation.

**This still falls short of a full primitive LK file.** The original [check.py](check.py) reads neither the default certificates nor these factored certificates. It checks the [small literal expansions](#literal-expansions) below. The [indexed expansion](REPEATED.md) also provides a streaming primitive checker and a full-depth short example. The full factored replay uses additional, general proof operations. Lean proves the two [provability statements](../lean/BoundedPrimes/LK/Provability.lean) independently. It does not certify any of the programs below.

## Reproduce the full checks

Run from `lk/` with Python 3.12 and a C++17 compiler. The first command builds the original proofs from source, checks them and keeps the inputs for the next commands. Skip it if those inputs are already present. Choose fresh paths for the two outputs.

```sh
python3 prove.py --emit --jobs 2
python3 factor.py certs/wphp.lk certs/wphp.flk
python3 factored_check.py certs/wphp.goal certs/wphp.flk
python3 factor.py certs/unbounded.lk certs/unbounded.flk
python3 factored_check.py --arithmetic \
  --also 616350 certs/joint.goal --also 616353 certs/bound.goal \
  certs/unbounded.goal certs/unbounded.flk
```

[The writer](factor.py) reads the old proof, the five templates and the trace. To check a resulting file separately, take just that file, the indicated goals and three Python files, [factored_check.py](factored_check.py), [bounded_syntax.py](bounded_syntax.py) and [check.py](check.py). The goals specify [the actual theorems](STATEMENTS.md). The optional `--also` checks select two more singletons from the last proof table. The `end` instruction selects unboundedness.

## Where the proofs live

Each file starts with the same library. The first five derivations give the length-one interval, growth by a factor of $h$, composition of two growth implications, application to the initial interval and restriction to the requested length. See [the invariant and hypotheses](admissibility.md#2-open-interval-invariant). The library proves these on predicate letters. It derives the two final implications by cuts and the other LK rules, with definitions and substitutions recorded explicitly.

For example, suppose a proof takes the invariant for length $L$ to the invariant for length $pL$. Use it once on the current graph. Use that same proof again with the resulting graph as input and $pL$ as starting length. Composition then gives length $(pp)L$. Storing both substitutions only requires references to the original proof. Writing the formula out puts one copy **inside** the other. The number of nested growth steps doubles at every stage.

In the default replay the checker passes two proved patterns from a separate trace to the main verifier. In the factored replay the declarations, proof steps and exports are all in the input stream. Replacing a definition changes the actual formulas that later steps have to prove. Removing a proof leaves its references undefined.

## Additional syntax and checks

The [one-sided LK rules](FORMAT.md) use the same signed references, arithmetic axioms, eigenvariable test and bounded induction test throughout. All references are backwards. The library uses independent ternary predicate parameters and a formal binary letter. These have no axioms. The following operations are general.

| Instruction | What the reader checks |
| --- | --- |
| `param`, `fn`, `call` | Select a formal predicate or an earlier definition, supply parameters and apply it at the declared arity. |
| `def` | The body is bounded. It uses only the declared free variables and predicate parameters, besides the binary letter. Only earlier definitions are available. |
| `fold` | Unfolding one named definition in the proposed replacement recovers exactly the old formula in the sequent. |
| `subst` | Instantiate an earlier singleton theorem by simultaneous, capture-free substitution of terms and ternary graphs. |
| `lemma` | Export a proved singleton. List its numerical parameters and check binder renaming. All ternary predicate parameters must have been eliminated. |
| `body` | Start fresh syntax and proof numbering, retaining the definitions and proved exports. |
| `D` | Supply numerical arguments and a bounded formula for the binary letter. The definition has no remaining ternary parameters. Two distinct variables bind its argument places only in that formula. |
| `copy` | Instantiate a proved export with terms and a bounded binary formula. The checker constructs the conclusion itself and checks for capture. |

The arithmetic flag excludes oracle declarations in the goals and body. The library may use the formal binary letter because every use in the body supplies a bounded arithmetic formula. An abbreviation can occur in an induction matrix or in the literal positions of identity and equality. Its expansion is bounded. The [elimination argument](admissibility.md#1-substitution-facts) gives the identity and equality derivations for compound formulas, and explains how to rename variables when expanding a shared proof. The mathematical argument permits fresh names beyond the implementation's 4096 names.

## What was counted

Both libraries contain 151,868 LK inferences, including 42 inductions, and 136 folds and substitutions. They declare 46 bounded definitions and export two theorems. Each reference in the body supplies its own arguments. Counts are for the written proof with sharing.

| Body only | WPHP | Primes |
| --- | ---: | ---: |
| LK inferences excluding references | 25,529,452 | 26,193,151 |
| Bounded inductions | 2,681 | 2,733 |
| References to the two proved theorems | 3,119 | 3,119 |
| Whole file in bytes, including library | 825,712,688 | 846,818,282 |

One can also count the inductions that **one specified expansion strategy** would write. Copy each template once per application, retaining the sharing inside each copy. At depth $d$ the composition tree has $2^d$ growth leaves and $2^d-1$ internal nodes. The seed, growth, composition, application and restriction templates use 7, 21, 1, 1 and 12 inductions respectively. The logical steps connecting them and the expansions of identity and equality add none. Thus a single use costs

$$
7 + 21 \cdot 2^d + (2^d-1) + 1 + 12 = 19 + 22 \cdot 2^d.
$$

At depth 17 this gives 2,883,603 inductions. At depth 42 it gives 96,757,023,244,307. Copying separately for all 3,087 short and 32 wide uses, plus the 2,733 inductions in the arithmetic body, would give 3,096,233,645,503,018 induction lines. This is a calculation for that strategy. It is neither a lower bound on possible proofs nor a measured count from a full expansion. Even one expanded depth-42 graph has $2^{42}$ nested growth layers.

## Literal expansions

[flat.py](flat.py) constructs a fresh LK proof at small depth directly from the five template proofs. It replaces each predicate by its formula, expands compound identities and equalities into ordinary inferences, and joins the proofs by logical steps. The writer accepts depths 0 through 42 and alternates two sets of binders. Its in-memory expansion is practical only at small depths. The independent small-goal comparison below accepts 0 through 6. The original templates can be built separately. From `lk/` run

```sh
python3 prove.py rules --emit
python3 flat.py certs/small.lk --depth 5 --arithmetic
python3 flat_target.py certs/small.goal --depth 5 --arithmetic
python3 check.py certs/small.goal certs/small.lk
python3 test_factored.py
```

The example uses the arithmetic weight $w(i)=1$ for $i=0$ and zero otherwise. Omitting `--arithmetic` from both commands gives the conditional theorem for a free binary relation. [flat_target.py](flat_target.py) constructs the expected statement independently of the proof writer and compares it up to renaming of bound variables. Only the goal and proof files go to the primitive checker.

| Depth | Growth steps | Weight | Checked LK inferences | Checked inductions |
| ---: | ---: | --- | ---: | ---: |
| 0 | 1 | Arithmetic | 128,228 | 41 |
| 1 | 2 | Free relation | 199,370 | 63 |
| 3 | 8 | Free relation | 627,943 | 195 |
| 5 | 32 | Arithmetic | 2,342,979 | 723 |

These are literal proofs of smaller summation implications. Neither final theorem follows by simply replacing 17 and 42 by these test depths. The [workflow](../.github/workflows/lk.yml) regenerates both full proofs, checks the separate reduction, runs the small examples and rejection tests, and replays both complete factored certificates.
