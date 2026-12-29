# How big is the WPHP proof?

The set certificate has **42,463,810 inferences**. One of its formulas would need about **$2.17\times 10^{241}$ symbols** if written as a tree. The published verifier can replay the shared representation. Printing even this one formula in full is infeasible.

[Exact set results](set.txt) · [Exact strict results](strict.txt) · [Direct count of a largest formula](largest-set-cut.txt) · [A shorter auxiliary counter](COUNTER.md) · [Reducing repeated predicates](TERMINALS.md)

## Two kinds of sharing

A declaration can point twice to the same subterm. For instance, starting with one variable and squaring 512 times needs just 512 more declarations, but the result has $2^{513}-1$ symbols in prefix notation. A second kind of sharing occurs when several inferences cite the same previously proved sequent.

The table first expands formula syntax while preserving references to earlier inferences. Only the last two rows also copy the subproof at each use. The numbers are rounded here, with exact integers in the linked reports.

| Measurement | Set LK | Strict multiset LK |
| --- | ---: | ---: |
| Inferences in the file | 42,463,810 | 115,472,649 |
| Formula occurrences in the sequents | 147,740,941 | 424,415,526 |
| Maximum quantifier depth | 1,575,864 | 1,575,864 |
| Maximum depth of an induction matrix | 1,575,790 | 1,575,790 |
| Largest induction matrix, symbols | $3.616\times10^{240}$ | $3.616\times10^{240}$ |
| Largest induction axiom, symbols | $1.446\times10^{241}$ | $1.446\times10^{241}$ |
| Largest formula, symbols | $2.170\times10^{241}$ | $2.170\times10^{241}$ |
| Largest sequent, symbols | $4.339\times10^{241}$ | $4.339\times10^{241}$ |
| All sequents, one copy per inference | $1.125\times10^{246}$ | $3.416\times10^{246}$ |
| Inferences after copying subproofs | $2.582\times10^{198}$ | $9.521\times10^{198}$ |
| Sequent symbols after copying subproofs | $2.422\times10^{259}$ | $1.227\times10^{271}$ |

The largest set formula first occurs at inference 40,547,180. Its quantifier depth is 1,575,794. A deeper formula can be smaller. The [cut](largest-set-cut.txt) three inferences later uses a formula of this maximum size, declaration −67,245,985. It reaches 6,075,176 syntax declarations. Writing that formula out gives about $2.456\times10^{107}$ quantifiers and $1.768\times10^{103}$ occurrences of $R$ alone. The very large terms account for most of the symbols. Even a notation charging one token per term leaves an enormous logical formula.

Across the set proof, treating each entire arithmetic term as a single token gives a [largest formula](set-flat.txt) of $3.893\times10^{108}$ symbols. Counting only the [occurrences of $R$](set-R.txt) gives $9.165\times10^{107}$ over all inference conclusions with proof lines reusable. These two counts motivate a [formula experiment](TERMINALS.md) that changes how a finished interval is handled.

## What counts as a symbol?

We count the actual primitive syntax after cancelling double negations, as in the [calculus](../strict/Calculus.md). Each variable name, constant, arithmetic operator, relation symbol, disjunction, existential quantifier and remaining negation costs one token. A quantifier also has its bound variable. We use prefix notation without delimiters, and treat a numerical variable name as one symbol regardless of its index. We omit punctuation, inference labels, references, declaration records and auxiliary rule arguments. This measures the formula text in the sequents. The byte count would depend on the encoding.

Each leaf has size one. A constructor with two children costs one plus the sum of their sizes, even when both references point to the same child. A negative reference adds one. The rank is the maximum child rank, plus one at an existential. No recursion on the expanded tree is needed.

[trace.py](trace.py) inserts output calls into a **temporary copy** of the chosen checker. It records new syntax nodes, the premises of each inference, its resulting sequent and the administrative operations. In particular this counts formulas the checker constructs itself, including induction axioms and results of substitution. For the set edition it records sequents after duplicate removal. In the multiset edition it counts each occurrence. A matrix is the bounded formula supplied to the induction rule, before construction of the induction axiom.

[measure.cpp](measure.cpp) uses arbitrary-precision integer arithmetic. It sums the sizes of all formulas of each sequent. For the tree measurement, each inference receives the size of its own sequent plus the tree totals of its premises, counted with multiplicity. A keep list renumbers the stored values and contributes no symbols. The last selected sequent gives the tree total. The tree inference counts agree with the separate packed-stream profiles for [set](../set/profile.txt) and [strict](../strict/profile.txt).

The reports use one-based inference ordinals across all fragments. The term row instead gives the index of the largest term in the internal syntax table, which includes the goal and intermediate constructions. The optional modes `flat` and `R` charge one token for each whole term, or count just occurrences of the predicate symbol, respectively.

## Reproduce the measurements

Use the [pinned proof data](../README.md) and run from the source repository root on Linux. In addition to the replay dependencies, install zstd and the GMP C++ development library. The compressed temporary traces use roughly 515 MiB and 1.03 GiB respectively and can be discarded. They contain native-endian 32-bit words. Use the same architecture for both passes.

~~~bash
set -euo pipefail
m=primitive/size
d=$(mktemp -d)
bash "$m/test.sh"
g++ -std=c++17 -O3 "$m/measure.cpp" -lgmpxx -lgmp -o "$d/measure"
for ed in set strict; do
    bash "$m/trace.sh" ../wphp-data/certificates "$ed" "$d/$ed.zst"
    zstd -dc "$d/$ed.zst" | "$d/measure" full > "$d/$ed.txt"
    diff -u "$m/$ed.txt" "$d/$ed.txt"
done
for mode in flat R; do
    zstd -dc "$d/set.zst" | "$d/measure" "$mode" > "$d/set-$mode.txt"
    diff -u "$m/set-$mode.txt" "$d/set-$mode.txt"
done
~~~

There is a second way to count the particular cut formula. [one.cpp](one.cpp) reads the compressed declarations directly with the storage filter's integer reader. It starts with a single occurrence of the specified cut formula and propagates occurrence counts **backwards** along the syntax edges. Each repeated child contributes twice. The sum of the constructor counts agrees exactly with the forward maximum. This checks a concrete witness for the maximum independently of the verifier code. The comparison against every other formula still relies on the forward trace.

~~~bash
set -euo pipefail
m=primitive/size
d=$(mktemp -d)
g++ -std=c++17 -O3 "$m/one.cpp" -lgmpxx -lgmp -o "$d/one"
(
    cd ../wphp-data/certificates/set
    for part in {01..15}.sxz; do
        xz -dc "$part"
        printf '\377'
    done
    cat 16.sxz.[0-9][0-9][0-9] | xz -dc
    printf '\377'
) | "$d/one" 40547183 > "$d/cut.txt"
diff -u "$m/largest-set-cut.txt" "$d/cut.txt"
diff <(awk '/^symbols /{print $2}' "$d/cut.txt") <(awk '/^formula /{print $2}' "$m/set.txt")
~~~

These are measurement tools. Use the [plain replay](../check.sh) for proof checking. A verifier implemented independently from the written calculus would address a different question about the correctness of the checkers.
