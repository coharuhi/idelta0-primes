# The field of binary polynomial residues

[Statement](statement.goal) · [Generator](../residue_field.py) · [Audit](../audit_residue_field.py) · [Polynomial inputs](../poly_kit.py)

Take a monic irreducible binary polynomial with leading mask \(p>1\). Use the integers below \(p\) for residues. Addition is coefficientwise exclusive or. Multiplication forms the binary convolution and divides the result by the modulus. The [binary polynomial proofs](../../../lk/proof/binary/) of the ring laws and division with unique remainder are rebuilt and linked by ordinary cuts.

The proof evaluates each side of a field identity together with its quotient. The polynomial ring identity and uniqueness of the remainder finish the calculation. For inverses it chooses the smallest positive residue of a multiple of the given nonzero element. Dividing the modulus by this residue produces a smaller remainder that is again a residue of a multiple. Minimality forces the remainder to vanish. Irreducibility then makes the least positive residue one.

Run `bash cells/transfer/replay.sh residue_field` for 2,428,131 inferences and 561 bounded inductions.
