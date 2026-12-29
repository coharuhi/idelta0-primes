# Exact short counts without a counting instruction

This directory contains three ordinary LK proofs in the language with R. The most useful one is padded.goal. It has no hypotheses. It is an auxiliary result for the one-shear approach. The unrestricted WPHP proof has its own distribution.

From the repository root run `bash primitive/auxiliary.sh DATA/certificates` as described in the [replay guide](../README.md). To use this directory by itself, copy the three .lk.xz files from `DATA/certificates/extras/counters/` into it. Then run `bash replay.sh` here on 64-bit Linux with Python 3, xz, Bash and a C++17 compiler. Run `bash replay.sh plain padded` for the unconditional theorem alone. The extra command `bash replay.sh python padded` uses the small Python checker on precisely the same ASCII proof. The two verifiers have no graph definitions built in.

| Target | Inferences | Bounded inductions | Syntax declarations |
| --- | ---: | ---: | ---: |
| weights.goal | 1,142,212 | 102 | 306,093 |
| count.goal | 1,169,154 | 103 | 306,599 |
| padded.goal | 1,902,475 | 142 | 412,166 |

The files share substantial parts of their proofs. Each can be checked in isolation. claimcount.py checks the logical structure of the targets using no part of the proof generator. It extracts the graph from the existence conjunct, checks the boundedness of its syntax and verifies the uses of exactly that graph in the remaining clauses. It matches the logarithm with the graph in log_total_full.goal up to a change of variable names. All actual proof checking is done by a separate verifier. That verifier reads one .goal file and the matching decompressed proof, with no imported theorems.

## What is actually proved

Write L(x,j) for the concrete bounded arithmetic graph of the binary logarithm, intended as floor(log₂ x) on positive arguments. Write r = u+1, M = 2r³, h = 3M + r(r+1) + 2. These are ordinary terms. All powers with fixed exponents below are terms written using shared syntax.

For **padded.goal** take any natural n and any a. There are j < n+1, H < Y, u < H, B < Y and b ≤ B, where

    Y = (2(n+1))^(2^512),

such that L(n+1,j), L(Y,H), h ≤ H and 1 < B. For every N ≤ (j+1)^256 the displayed prefix laws below hold for a particular bounded formula S(t,v) with the parameters just chosen and N. The predicate of interest is R(t,a). The weights are 1 when R(t,a) holds and 0 otherwise. There is no assumption on R. The huge constant exponent in Y is represented by 512 squarings. No integer with that many bits is evaluated in the replay.

For **count.goal** take X > 0, L(X,H), H ≥ 2^512 and arbitrary a. There are u < H, B < X and b ≤ B with h ≤ H and 1 < B giving these same laws for all N ≤ H^256.

For **weights.goal** take X,H with the same three conditions, and K ≤ H^65536. Suppose R(t,w) gives a total, single-valued weight w ≤ K for every t. Then analogous witnesses with K < B give these laws with weight R and all N ≤ H^256. The indicator cases above have K = 1.

## The prefix laws

1. For every t there is a v < B satisfying S(t,v).
2. Every such v is at most N·K.
3. Two such values at the same t agree.
4. Any value at t = 0 is zero.
5. For t < N, suppose S(t+1,p), S(t,q), and w is the indicated weight at t, with p,q,w < B. Then p = q+w.

Only values up to N are specified by the zero and successor equations. A graph may depend on N. The logical content of a certificate is the explicit first-order formula in its .goal file. In particular there is no quantifier over graphs. The conventional reading of the logarithm can be inspected separately in the log sources and the included reference formula. Logarithm facts used for any proof are proved in the same stream.

## Why this length is available

The storage proof finds r with r⁸ ≤ H ≤ r¹⁶. The choice of h gives r² ≤ h ≤ H, hence

    H^256 ≤ r^4096 ≤ h^2048.

The machine-checked proof chooses a dyadic radix B and proves space for the boundary records as well as h^2048 · H^65536 < B. The counter formula has 2,048 actual layers. The cutoff and rank arguments use the same method as the larger proof. In the padding proof, nine rounds of composing a product inequality cover the 512 squarings. The logarithm is at least 2^512 times the initial bit length. This permits even n = 0.

In OneShear.tex the notation H denotes the bit length of X. Take n+1 = X in the padded theorem or replace the input to the other two theorems by 2X. The sample has p³ = q^96 < H^192 entries. The length bound covers that range with room to spare. Applying this graph to the various predicate formulas, proving the necessary changes in summation order and connecting the resulting records to the decoder and geometry remain separate obligations in an LK proof of that draft.
