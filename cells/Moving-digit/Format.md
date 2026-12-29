# Literal proof format and calculus

An independent implementation needs the binary goal, the bytes obtained by decompressing one proof, and a choice of set or strict calculus. No generator, declaration file or text trace is consulted. The file names in this note are relative to the root of the replay kit.

## Integers and expressions

All integers are unsigned and little endian. A token is a 16-bit integer. An expression has a 32-bit length in tokens followed by exactly those tokens. Use prefix order. The length does not include itself. Tokens are given here by their ASCII characters, except for variables.

| Syntax | Contents |
|---|---|
| Variable | One token in 256 through 8447, encoding the variable index plus 256 |
| Constant | `0` or `1` |
| Binary term | `+` or `*` followed by two terms |
| Atom | `=`, `<` or `R` followed by two terms |
| Negation | `!` followed by a formula without an initial `!` |
| Disjunction | `\|` followed by two formulas |
| Existential | `E` followed by a variable and a formula |

There are no inner lengths, references, abbreviations or names for repeated subformulas. Negating a negation removes it. Conjunction is the negation of the disjunction of the negations, implication is disjunction with the left side negated and a universal is the negation of an existential of a negation. Equality of expressions includes all bound variable names. An empty expression is invalid. The C++ checker limits expression lengths to less than $2^{26}$ tokens and parse recursion depth to less than 16,384. These are implementation limits.

The binary goal contains exactly one closed formula in this format. Its companion `statement.goal` is a plain-text presentation. Each line except the last declares the next positive integer starting at 1. The line gives the operator, then earlier signed references to its children. The exception is `v i` for variable number $i$. A negative reference negates the referenced formula. The final line names a formula using `goal` and its signed reference. The separate `tools/audit_binary.py` expands the text and compares bytes.

## Postorder stream

An inference is a 16-bit opcode, the arguments in the table below, a 16-bit count of the expressions in its conclusion, then each conclusion formula in full. An argument is one length-prefixed expression, except that the axiom number of `p` is a bare 16-bit integer. A variable argument has expression length one. There is no premise identifier. Pop the indicated number of conclusions from a stack, right premise first, then push the new conclusion. The order of formulas in a sequent is irrelevant. Check the printed conclusion exactly, including its length. End with the single 16-bit integer zero and immediate end of file. At that point exactly one sequent must remain and must consist solely of the external goal.

Sequents are one-sided, interpreted disjunctively. Write $-a$ for normalized negation, and $\Gamma,a$ for adjoining one formula. Substitution for a variable changes free occurrences only. If any inserted variable would become bound, reject the substitution. Rebinding the source variable stops substitution within that scope.

| Opcode and arguments | Premises | Conclusion or condition |
|---|---|---|
| `i a` | none | $a,-a$. In strict mode $a$ is an atom or negated atom. |
| `r t` | none | $t=t$ |
| `q x s t a` | none | $-(s=t),-a[s/x],a[t/x]$ with $a$ atomic or negated atomic |
| `p k s t u` | none | Axiom $k$ below |
| `d x f` | none | Bounded induction below |
| `c a` | $\Gamma,a$ and $\Delta,-a$ | $\Gamma,\Delta$ |
| `o a b` | $\Gamma,a,b$ | $\Gamma,a\lor b$ |
| `a f g` | $\Gamma,f$ and $\Gamma,g$ | $\Gamma,f\land g$ |
| `e x f t` | $\Gamma,f[t/x]$ | $\Gamma,\exists x\,f$ |
| `u x f y` | $\Gamma,f[y/x]$ | $\Gamma,\forall x\,f$, $y$ a variable absent from the free variables of the conclusion |
| `w f` | $\Gamma$ | $\Gamma,f$, strict only |
| `k f` | $\Gamma,f,f$ | $\Gamma,f$, strict only |

In strict mode use multisets. Remove exactly one instance for each indicated principal, including two copies for `o` when $a=b$. In set mode use sets, take the union of the two residual contexts for conjunction, and remove every occurrence of the designated disjuncts for `o`, requiring at least one of them to be present. Those conventions are justified by weakening and contraction. A set-mode conclusion must still be printed without duplicated entries.

## Bounded induction and arithmetic

The `d x f` conclusion is the one formula
$$
 f[0/x]\ \longrightarrow\
 \big((\forall x\,(f\longrightarrow f[x+1/x]))\longrightarrow\forall x\,f\big).
$$
Every existential in $f$ must be exactly of the guarded form $\exists y (y<t\land g)$, after expanding conjunction and cancelling double negations. Require $y$ absent from the term $t$ and recurse on $g$. This also checks the dual universal guard. The other cases are atoms, negation and disjunction with bounded arguments. The binary relation is free. Cut and other formulas outside an induction matrix may have unbounded quantifiers.

For `p` the three expressions are terms $s,t,u$. All three are present even when some are unused. In axiom 4, $u$ must be a variable absent from both earlier terms.

| Number | Formula |
|---|---|
| 1 | $s+0=s$ |
| 2 | $(s+t)+u=s+(t+u)$ |
| 3 | $s+t=t+s$ |
| 4 | $s<t\to\exists u\,(u<t+1\land s+u=t)$ |
| 5 | $0=s\lor 0<s$ |
| 6 | $0<1$ |
| 7 | $0<s\to(1=s\lor 1<s)$ |
| 8 | $s<t\to s+u<t+u$ |
| 9 | $s\cdot 0=0$ |
| 10 | $s\cdot 1=s$ |
| 11 | $(st)u=s(tu)$ |
| 12 | $st=ts$ |
| 13 | $(s<t\land0<u)\to su<tu$ |
| 14 | $s(t+u)=st+su$ |
| 15 | $\neg(s<s)$ |
| 16 | $(s<t\land t<u)\to s<u$ |
| 17 | $s<t\lor(s=t\lor t<s)$ |

## Measurement

`counts.tsv` counts only expression tokens, separately in printed conclusions and rule arguments. The binder and its variable occupy two tokens. Lengths, opcodes, list sizes, the index number for a basic axiom, end marker, and separate goal file are outside those two counts. To include all framing bytes, run `zstd -qdc proofs/square/strict.zst | wc -c`. The checker's only access to earlier work is its current stack of full premise sequents. The optional Linux decompression adapter supplies the same bytes via a file stream.

`trees.tsv` measures the one-use set trees before optional identity trimming. A derivation with shared formulas may be used to generate a stream. The regenerated stream must still contain the full text of every expression and every line. `literal/trim.py` attempts to commute a cut past rules along a single branch and remove an identity. `literal/strict.py` constructs a multiset proof, expands compound identities recursively, and emits all structural rules. Neither translation is trusted by the checker.
