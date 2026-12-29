# Eight pieces of the one-shear argument

These are small, self-contained proofs in one-sided LK with bounded induction in the language of arithmetic and a free binary relation. They concern the new mathematical draft. The [complete proof of WPHP(R)](../README.md) uses the earlier argument.

From the repository root, run `bash primitive/auxiliary.sh DATA/certificates` as described in the [replay guide](../README.md). To run the commands below individually, first copy the corresponding compressed files from `DATA/certificates/extras/decoder/` into the matching subdirectories here. Use Python 3.11 or newer. The second command reproduces the worked example over the field of order 64.

    python3 -B smallcheck.py
    python3 -B records.py

To inspect just one proof, try `python3 -B smallcheck.py reading`. The program first compares seven targets with separately constructed statements. It then checks the requested proofs against their .goal files, including logrow when selected. The target of logrow is supplied directly.

| Name | Inferences | Bounded inductions | Conclusion |
| --- | ---: | ---: | --- |
| orderedrow | 32,979 | 6 | A missed edit from a chart of addresses |
| logrow | 490,219 | 44 | The logarithmic row version with arithmetic addresses |
| cs | 16,248 | 1 | Signed Cauchy inequality from prefix data |
| gram | 16,621 | 4 | Quadratic bound from a grid of partial sums |
| bessel | 34,719 | 5 | The combined row bound |
| pivot | 46,193 | 8 | One point avoids every marked row |
| editing | 80,389 | 14 | An edit missed by the given families of candidates |
| reading | 123,707 | 20 | The same conclusion with the column energy bound derived |

The proofs overlap. Their sizes should not be added to estimate the size of a combined proof. Start with row/Errors.md and follow the definitions in estimates/Row-sums.md and row/Row.md. Calculus.md describes the checker. The small Python verifier is enough for all eight proofs. The independent C++ verifier is optional.

The local transition and overlap hypotheses are part of the checked formulas. Instantiating them for all the sign and polynomial tables in the draft remains work. records.py exercises those hypotheses on one concrete example. It has no role in proof checking.
