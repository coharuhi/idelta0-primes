# Colouring the holes

[Statement](statement.goal) · [Generator](../hole_palette.py) · [Audit](../audit_hole_palette.py)

Read the bits of a hole as consecutive field coefficients. If the rectangle covers the word, division of an arbitrary bit position by the field width recovers its block and offset. Hence two distinct holes have different coefficient vectors. Their [difference polynomial](../root_cover/README.md) covers every point where their least evaluation values coincide. The proof also gives totality at every field point.

Run `bash cells/transfer/replay.sh hole_palette` for 240,921 inferences and 58 bounded inductions.
