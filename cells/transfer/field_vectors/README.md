# Read and update a vector of field elements

[Statement](statement.goal) · [Generator](../field_vectors.py) · [Audit](../audit_field_vectors.py)

Take $p=2^v$, $U=2^d$, $v>0$ and $vc<d$. The first $c$ blocks of $v$ bits give a vector over $[p]$. Reading at any index gives a unique field element, zero at indices $j\ge c$. Given $j<c$ and a replacement below $p$, the proof builds a code below $U$ preserving all other blocks.

The construction uses [rectangular packing](../field_blocks/README.md). No field operation is needed for this step.

Run `bash cells/transfer/replay.sh field_vectors` for 162,949 inferences and 28 bounded inductions.
