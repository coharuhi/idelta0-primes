# Building the primitive derivation

The target in `certs/wphp.goal` has 28 syntax declarations. Read it directly, or run `python3 -m leanless.orbit.claim certs/wphp.goal`. It asserts that if each of 2n inputs is related to some output below n, for n positive, then two distinct inputs are related to the same output. There is no functionality hypothesis. R is a binary predicate symbol. Induction admits bounded formulas in the language with R.

For a Git checkout, start with the [repository replay instructions](../../../primitive/README.md). They include the pinned data commit and the generator inputs. The descriptions of the standalone kits below refer to the original archive distributions.

## Which files establish the theorem?

The self-contained certificate distributions include the proof bytes, an external goal, the exact checker sources and a replay command. They are the quickest way to check the theorem. No generator, precompiled binary, preverified lemma database, external numerical computation or Lean installation is needed for replay. Read `Calculus.md` before auditing a checker. Files in other directories describing partial progress concern earlier builds.

The default proof uses multiset sequents. Every weakening and contraction is explicit and identity is atomic. The optional set edition changes only the logical presentation and has its own checkers. It allows identity on any formula, combines contexts by union, and allows introduction of a disjunction from one or both disjuncts. It has no structural opcodes. See below for the precise comparison.

In both presentations an earlier sequent can be used several times. A `keep` record selects an ordered list of sequents already proved. The final statement must be the sole member of the last selected sequent. The syntax declarations and proof lines are numbered separately. The calculus has no facilities for summation, definition of a new predicate, schematic substitution of a predicate, or iteration by a numerical instruction.

## Generating everything again

The source distribution includes the LK project, extra proof inputs in `certs/` and two in `seeds/`. Start in its `lk/` directory on 64-bit Linux. Use Python 3.11 or later with development headers, python3-config, GNU C++17, GNU core utilities, xz, gzip and Bash. Use a fresh output directory with room for intermediate proofs. A full rebuild can use many gigabytes. The checkers and compressed proof distributions are far smaller.

```sh
bash leanless/orbit/regenerate.sh "$PWD/experiment" columns
```

This command uses a new directory, compiles the tools, checks the two tiny control suites, builds the interval proof, builds the proof library, expands the counting arguments, prunes redundant inferences, and runs the compact checker. To read the same proof with the checker that keeps all syntax, run

```sh
set -eo pipefail
ulimit -s 262144
export ORBIT_TOOLS="$PWD/experiment/tools"
bash leanless/orbit/stream.sh experiment/trim |
  "$ORBIT_TOOLS/linecheck" certs/wphp.goal /dev/stdin
```

For the separate JDK 21 implementation use the same environment and run

```sh
bash leanless/orbit/stream.sh experiment/trim |
  java -Dsets=false -XX:ActiveProcessorCount=2 -XX:+UseSerialGC \
  -XX:NewSize=64m -XX:MaxNewSize=96m -Xss128m -Xmx2700m \
  leanless/orbit/Replay.java certs/wphp.goal /dev/stdin
```

For the optional set version, keep the same environment and run

```sh
bash leanless/orbit/setedition.sh experiment/trim experiment/set
```

For the standalone prefix-edit lemma from Section 6 of the new mathematical draft, run

```sh
mkdir -p experiment/row
python3 -m leanless.orbit.logmono experiment/row/mono.lk
python3 -m leanless.orbit.liftrow experiment/row/logrow.lk
"$ORBIT_TOOLS/linecheck" experiment/row/logrow.{goal,lk}
```

See `Row.md` for this lemma's exact scope. It is an additional result. The LK proof of WPHP uses the older update argument.

## How the counting instructions disappear

1. `impact.py` prepares 65 interfaces using the existing project's dependency graph. This involves 496 modules. `compile.py` changes the price argument and propagates two extra bounds through the 95 affected modules, in a separate build directory. The private intermediate still requests 3,087 short sums and 16 interval laws.
2. `outline.cpp` puts these requests in dependence order. Each family of weights has a concrete bounded formula with a numerical selector and parameters. `packed.py`, `freecols.py` and `bridge.py` expand each family once, prove the decoder equations and specialize by ordinary first-order inferences. There are 12 short-sum groups and three interval groups. Applications of the selectors do not appear as logical rules in the certificate.
3. For an exact sum, `tape.py` gives a position as a candidate history of the boundary values of short blocks. A locally valid history can be challenged at a row whose increment disagrees with a valid child. `reply.py` packs the response into one number. In the repeated formula each step introduces just one occurrence of the preceding test, negatively. Winning means that no legal challenge has a winning reply. A rank bounds the remaining length of a disputed block. Each challenge reduces that bound by a factor h.
4. Adjacent formulas agree on sufficiently short problems. Prove the two directions of agreement together, reversing them on each move. `spine.py` carries a product without reassociating it at every step. `context.py` leaves the legal-move premise in the sequent while specializing the rank. The 131,072 logical layers of an exact sum are literal formula and proof lines. The stabilized formula can now serve as input to the arithmetic growth argument. Seventeen compositions by cuts suffice to carry the growth laws up to the required length.
5. The three interval groups use `shortindex.py` and `leanless/smooth/`. At long intervals a canonical score needs only the indicated unit, join, uniqueness, totality and constant laws. A sequence of small lists supplies those laws without summing a long predicate exactly. These groups use exact shorter sums internally.
6. `wire.sh` links the main proof by referring only to earlier ordinary syntax declarations and derived sequents. `shrink.cpp` is a reversible integer codec. The .sxz files are consecutive portions of the same proof. The checker receives the ordinary lines after decoding.
7. `redirect.py` finds equal sequents. `slice.cpp` follows uses backwards from the last line, through each keep list and across file boundaries. It renumbers both syntax and proof references in a forward pass. `collector.py` and the resulting hints allow one verifier to reclaim syntax. The other two verifiers read no hints and retain all syntax. None accepts generator claims about the validity of an inference.

The generators use caches and some private Python serialization. They are build tools for a local source tree. No such input is read by a proof checker.

## Optional set presentation

Write a sequent as a finite set interpreted by disjunction. Identity gives the set containing A and its negation for every formula A. The equality substitution axiom remains atomic. For conjunction, delete A from the first premise and B from the second. Both deletions must succeed. Take the union of the remainders and add their conjunction. The same procedure for a cut deletes A and its negation, with no added conclusion. For disjunction delete the members of the pair A, B that are present, requiring at least one, and add their disjunction. For a quantifier delete the required instance, again requiring its presence, and introduce the quantified formula with the same capture and eigenvariable checks. All other rules are unchanged. Duplicates are identified after each step.

These changes admit ordinary derivations in the multiset presentation. Conjunction can first weaken each context to the union. One-disjunct introduction can first supply the other by weakening. Duplicates can be contracted. The general identities follow by induction on formulas, using the quantifier rules on a fresh variable at each quantifier. In this distribution the original multiset proof is independently available.

`setwise.py` builds an untrusted converter and emits two independent verifier sources. The converter keeps a subset of each original sequent. It skips structural steps, redirects an introduction to a stronger premise if that premise already suffices, and replaces some subderivations by direct identities. This can change reachability substantially. `settests.py` exercises both success and failure cases for the new rules.


## The shared estimate

To regenerate the smaller derivations for the row sum argument in the draft, use the same environment as above.

```sh
mkdir -p experiment/estimates
for m in cs gram bessel pivot; do
    case "$m" in
      cs) obj=cauchy; args=() ;;
      gram) obj=gram; args=() ;;
      bessel) obj=gram; args=(combine) ;;
      pivot) obj=pivot; args=() ;;
    esac
    python3 -m "leanless.orbit.$obj" "experiment/estimates/$m.lk" "${args[@]}"
    python3 -m "leanless.orbit.claim${obj/cauchy/cs}" "experiment/estimates/$m.goal" "${args[@]}"
    "$ORBIT_TOOLS/linecheck" "experiment/estimates/$m.goal" "experiment/estimates/$m.lk"
done
```

The last command in this loop checks a single common unmarked point for an entire rectangle. It includes the signed row estimate and three more inductions on the record table. See `Row-sums.md` for the precise hypotheses. The additional finite diagnostics in `python3 -m leanless.orbit.directions`, `python3 -m leanless.orbit.wordtest` and `python3 -m leanless.orbit.common` are checks on small examples, separate from the LK proofs. The command `python3 -m leanless.orbit.scales` checks the parameter margins at dyadic jumps and the base and ratio for the growth bound.


## Measuring an existing proof

Each proof kit includes the command `bash profile.sh`. The source `profile.cpp` uses the line format of `shrink.cpp`, with one extra 0xff separator after each decoded fragment. It counts inferences, ranks of bounded induction matrices and occurrences of the predicate symbol, and computes the exact number of inference nodes after unfolding all shared subproofs. The recurrence counts a leaf as one and any other inference as one plus the counts of its premises, with multiplicity. A keep copies the data of the referenced proofs. The tool uses fixed-size integers with an explicit overflow check. It measures the derivation and makes no decision about validity.

## Candidate rows

With the same tools set up, regenerate the ordered-address lemma and its combination with the common-point proof as follows.

```sh
mkdir -p experiment/candidates
cp experiment/estimates/bessel.{lk,goal} experiment/candidates/
for name in orderedrow editing reading; do
    python3 -m "leanless.orbit.$name" "experiment/candidates/$name.lk"
    "$ORBIT_TOOLS/linecheck" "experiment/candidates/$name.goal" "experiment/candidates/$name.lk"
done
python3 -m leanless.orbit.claimedit experiment/candidates/{orderedrow,editing}.goal
python3 -m leanless.orbit.claimreading experiment/candidates/reading.goal
```

See `Errors.md` for the precise indexing assumptions, the error theorem and its relationship to the sign lemma.


## The updated geometry

The current OneShear.tex uses a single direction for all sections of a fold. The relative map between sections s and t has coefficients (s+t)a and (s+t)b, so any distinct pair yields a uniform move. The working field for these maps has size q^16. The test in common.py verifies composition on affine bases, the mask counting identity for partial blocks, the second moment calculation on point indicators and nonconstant examples of the overlap equation. The test in directions.py also covers the two-direction identity from the previous draft. The separate file labels.py concerns an earlier alternative label, superseded in the paper. These tests are separate from the primitive derivation.

## Exact counts for the new sample sizes

The additional kits in the source archive contain literal copies of the proofs for exact counts and the decoder. See [Counts.md](Counts.md) for precise statements, guards and sizes. The direct counting theorem covers the 256th power of the bit length without a size restriction. Regenerate the short counters, including the padding and specialization proofs, from the lk directory with

```sh
bash leanless/orbit/counters.sh "$PWD/rebuilt-counts"
```

If ORBIT_TOOLS is set, the script reuses the tools already compiled by buildtools.sh. The script otherwise makes a new copy. No part of the proof of WPHP depends on these later auxiliary certificates.

## Independent text expansion

There is also a replay path requiring only Bash, xz and JDK 21 on 64-bit Linux. Read the goal in the chosen certificate before running it. Supply the path of its extracted directory to these scripts from lk/.

```sh
bash leanless/orbit/jdk-replay.sh /path/to/WPHP-LK
bash leanless/orbit/jdk-replay.sh /path/to/WPHP-set-LK set
```

The optional mode `text` writes only ASCII lines. Expand.java reads directly from xz. It uses no C++ source, ignores the reclamation hints and supplies ordinary text to Replay.java. The stages are separate processes. The first is a storage decoder. The second decides whether to accept the proof. An abnormal exit from either stage fails the command.

Each fragment begins with two unsigned variable-length integers for the number of earlier syntax declarations and available proved sequents. The argument n of an instruction is stored as a sign bit (n mod 2), an origin (the next radix-3 digit) and an unsigned distance floor(n/6). Origin zero adds to zero. Origin one adds to the initial syntax count for a syntax field, or to zero for a proof field. Origin two subtracts from the current count of that kind. A keep record specifies its own field count in unsigned form. Integers consist of groups of seven bits starting with the low bits and a continuation bit in every non-final byte. The reader needs no arithmetic proof rules to recover the input.
