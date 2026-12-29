# Two bounds from one construction

In the standalone WPHP-cap-LK.zip, run `python3 replay.py`. In the source tree, run `python3 -m leanless.zero_cap` and then `python3 -m leanless.cap_replay` from lk. It rebuilds the exact target using the upstream 42-squaring schema with two alternative interpretations of the graph. The original small checker verifies all 2,052 ordinary inferences. The generator is optional. To use it, put zero_cap.py in the research bundle's lk/leanless directory and run `python3 -m leanless.zero_cap` from lk.

## What this saves

Write L(G,K) for the implication in wide_schema.py with weight W and prefix graph G. Its premises include totality, boundedness by K and uniqueness for the weight. Its conclusion gives the five prefix laws. For each fixed frame and N the primitive statement is

    L(G,1) implies L(G*,1) and L(G*,0).

Use the even addresses of R for W(t,x) and the odd addresses for G(t,x). Define Z by requiring that for every t below N, every value of W at t below B equals zero. The new graph G* returns exactly zero on every input if Z holds. Otherwise it is G. The test Z is bounded, so the wrapper preserves bounded formulas under substitution with fresh binders.

If Z holds, every increment in the recurrence vanishes. The constant graph then works at both bounds. If Z fails, the premise requiring the weight bound zero fails too, and the bound-one theorem follows from that of G. This avoids inferring the size hypothesis for bound one from its weaker bound-zero counterpart.

The original 32 wide instructions are 16 pairs. All arguments except the bound agree literally in each pair. The first two syntax references in the input denote 0 and 1, respectively. In the standalone archive run `python3 pairs.py /path/to/original/wphp.lk` to check this. The output is included as pairs.txt. The optional scope.py diagnostic records their nesting.

This is a conditional reduction. It leaves the construction of the bound-one prefix graph and consistent substitution at every occurrence of the graph, including transported terms. The archived full WPHP replay still has all 32 wide calls. There is no claim that their combined cost halves.
