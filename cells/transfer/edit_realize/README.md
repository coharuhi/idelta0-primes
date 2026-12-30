# Realizing the selected edit by a least positive code

[Statement](statement.goal) · [Proof](../edit_realize.py) · [Audit](../audit_edit_realize.py)

The [packing lemma](../edit_code/README.md) provides one positive code for any specified bits at the dyadic slots. Here the bit at the edited slot comes from the requested replacement word. At an earlier slot it comes from the old word if the guarded reader defines one. The uniqueness guard makes that bit unambiguous. Every other bit in these blocks can be zero.

The [selected triple is unique](../edit_unique/README.md), so this same code agrees with every triple passing the selection rule. Bounded minimization supplies the least such positive code. The short case stores all the bits of a word. The long case fixes a column and uses only its eight bits per slot. The proof uses the same output formulas as the [collision argument](../output_merge/README.md).

The premises are the binary place and room conditions, the long word width in the long case, and existence of a selected edit. The proof makes no assumption that a compatible code exists. Run `bash cells/transfer/replay.sh edit_realize` for 192,154 raw shared inferences and 36 bounded inductions.
