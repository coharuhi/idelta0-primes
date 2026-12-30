# Fresh labels for prediction agreements

[Statement](statement.goal) · [Generator](../score_labels.py) · [Audit](../audit_score_labels.py)

Each candidate predicts the low bit of a field product at each pair $(x,u)$. If two candidates both pass or both fail the same binary test, their predictions agree. Attach the point $x$ to the [multiplier label](../multiplier/README.md). Every first-copy agreement receives a label below $p^2$ unused at any earlier position. This also holds in the second copy wherever their evaluations differ. Both copies use the same label space.

Run `bash cells/transfer/replay.sh score_labels` for 350,822 inferences and 125 bounded inductions.
