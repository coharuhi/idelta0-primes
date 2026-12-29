# Reading the proof

The checked object is one stream of ASCII lines. No earlier theorem files are read. The separate target file has its own declarations starting at 1. Its last line must be `goal f` for a closed formula. The proof must finish with `end p`, where line p proves exactly the one-formula sequent containing this target. It is not sufficient to derive a sequent with additional assumptions. The checker verifies every inference even when its result is discarded.

## Syntax

Each declaration creates the next positive number. Inputs refer to earlier declarations. A negative reference is the negation of the corresponding formula, with double negation cancelled. Terms never have negative references. Equality of expressions includes the actual names of bound variables. A DAG allows identical subexpressions to be written once.

| Declaration | Meaning |
| --- | --- |
| `0`, `1`, `v n` | Constants and numerical variable names, with 0 ≤ n < 8192 |
| `+ a b`, `* a b` | Sum and product of terms |
| `= a b`, `< a b`, `R a b` | Atomic formulas |
| `\| a b` | Disjunction |
| `E x f` | Existential quantification over the variable x |

Conjunction, implication and universal quantification abbreviate ¬(¬A ∨ ¬B), ¬A ∨ B and ¬∃x ¬A. Bounded existential quantification is ∃x (x < t ∧ A) with no free x in t. All substitutions are capture-avoiding. The checker rejects substitutions requiring a change of bound names. Alpha conversion is not an implicit rule.

## Sequents

Sequents are sets of formulas interpreted disjunctively. Proof line numbers are separate from declaration numbers. Within an epoch they start at 1. A `keep` record with a list of line numbers copies precisely those proved sequents into the next epoch, numbered in list order starting at 1. This changes neither syntax numbering nor the content of any retained sequent. Earlier results can be used repeatedly. The inference count excludes declarations, keep lists and the final pointer.

| Line | Premises | Conclusion |
| --- | --- | --- |
| `id f` | any formula f | f, ¬f |
| `refl t` | | t = t |
| `eq x s t f` | f atomic, either polarity | ¬(s=t), ¬f[s/x], f[t/x] |
| `cut p q a` | p proves Γ, a and q proves Δ, ¬a | Γ, Δ |
| `or p a b` | p proves Γ with a, b, or both added | Γ, a ∨ b |
| `and p q a b` | p proves Γ, a and q proves Δ, b | Γ, Δ, a ∧ b |
| `ex p x f t` | p proves Γ, f[t/x] | Γ, ∃x f |
| `all p x f y` | p proves Γ, f[y/x] and y is a variable not free in the conclusion | Γ, ∀x f |

In the table Γ and Δ denote the exact remainders after removing the indicated principal formulas. Both cut principals and both conjunction principals must be present in their respective premises. A disjunction step deletes every member of {a,b} present in its premise and must delete at least one member. The two quantifier rules require and delete the indicated instance. Merge contexts by set union. Every result is a set. No separate weakening or contraction instruction exists.

These are standard structural choices for a one-sided classical calculus. In the multiset presentation one can weaken both contexts to a common context before a conjunction step, add a missing disjunct by weakening, and contract duplicates. Identity on a composite formula is derivable by induction on its construction. An unrestricted supply of fresh variable names is available mathematically. Both digital editions impose the listed finite bound on names and have been constructed separately.

## Arithmetic

`ind x f` introduces the single formula

    f[0/x] → ((∀x (f → f[x+1/x])) → ∀x f).

The matrix f is checked syntactically. Atomic formulas may use R. Negation and disjunction preserve boundedness. Every existential in f must have the guarded shape described above and a bounded matrix. This also handles the dual bounded universal. Other formulas, including cut formulas, can contain unbounded quantifiers.

`pa k a b c` introduces one of these ordinary axioms of discretely ordered nonnegative arithmetic. The three arguments are terms. An unused argument has no effect. In axiom 4 the third argument is a variable fresh for the first two.

| k | Formula |
| --- | --- |
| 1 | a + 0 = a |
| 2 | (a + b) + c = a + (b + c) |
| 3 | a + b = b + a |
| 4 | a < b → ∃c (c < b + 1 ∧ a + c = b) |
| 5 | 0 = a ∨ 0 < a |
| 6 | 0 < 1 |
| 7 | 0 < a → (1 = a ∨ 1 < a) |
| 8 | a < b → a + c < b + c |
| 9 | a · 0 = 0 |
| 10 | a · 1 = a |
| 11 | (a · b) · c = a · (b · c) |
| 12 | a · b = b · a |
| 13 | (a < b ∧ 0 < c) → a · c < b · c |
| 14 | a · (b + c) = a · b + a · c |
| 15 | ¬(a < a) |
| 16 | (a < b ∧ b < c) → a < c |
| 17 | a < b ∨ (a = b ∨ b < a) |

All formulas other than the external goal are produced by reading the proof and applying these rules. In particular there is no axiom for counting, coded sequences, logarithms, exponentiation, interpolation, or any particular property of R.

## What is trusted

The ordinary checker reads the statement and the text proof. It can be audited without reading any proof generation code. Its hash tables compare complete keys. The free variables of each expression form an exact finite set. Hash collisions affect lookup time only. Logical acceptance depends on the code implementing this calculus and its execution, including the compiler and runtime. These are executable checks, not a formal soundness proof of the programs.

The storage filter just expands integer records. A bad writer, optimizer or decompressor must still supply an actual derivation to pass. Checking against the separate statement matters because a proof of some other theorem would be useless here. Inspect the 28 declarations in wphp.goal or independently compare them with the formula built by claim.py.
