# Primitive LK certificates for WPHP(R)

This branch holds proof data. Use the [instructions and checkers on main](https://github.com/coharuhi/idelta0-primes/tree/main/primitive) with the commit pinned there. The code at the root of this data branch is an earlier snapshot.

* strict contains the 115,472,649-inference multiset proof.
* set contains the 42,463,810-inference set proof.
* extras contains the inputs for the generator and eleven separate auxiliary proofs for the one-shear draft.
* [expanded](expanded/) contains the 33 literal streams and the optional tree inputs for *Two ranks suffice* and *The moving digit*. Use the [cell proof scripts on main](https://github.com/coharuhi/idelta0-primes/tree/main/cells) for assembly, checksums and replay. These are separate results and include conditional final inductions. Neither new argument has a complete LK certificate.

In both large proofs, concatenate the numbered parts of 16.sxz in order before applying xz. The reader on main handles this automatically. The live.txt.xz hints are only for the optional compact checkers. The plain checkers need no hints. No programs on this branch are executed by the primitive workflow.
