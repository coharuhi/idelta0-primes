# Numbering the representatives in a merge

[Statement](statement.goal) · [Generator](../enumeration.py) · [Statement audit](../audit_enumeration.py)

Use the [occupied positions](../branches/README.md) in the rectangle of $q$ children with $K$ slots each. At index $Kc+i$ count the occupied positions strictly before that index. The resulting number $k$ is the entry assigned to the representative of $(c,i)$. The proof constructs this prefix count and bounds its final value $M$ by $H^{12}$.

Every $k<M$ is attained. Every occupied position is assigned some $k<M$ because the count after that position strictly exceeds the count before it. This strict inequality persists at every later prefix, so two positions assigned the same number coincide. Each entry determines one triple of child, position and hole. Equal holes force equal entries. These are bounded formulas even when no number encoding the whole list is available.

Run `bash cells/transfer/replay.sh enumeration` for the statement audit and the raw proof with 686,194 inferences and 117 bounded inductions.
