# A second theorem about short rows

This is a separate certificate. It tests a step in the mathematical draft. The main WPHP certificate does not invoke it.

For each dyadic B and L greater than 1 put b = floor(log₂ B) and assume b < L. Here dyadic means positive and having no odd divisor greater than 1. Treat R(kB + a,w), for a,w < B and dyadic k ≤ L, as a partial reading of row a at slot k. Assume each such reading has at most one value. Then some row a, slot k and word u < B have **no** replacement row p < B satisfying both conditions below.

* The reading of p at k equals u.
* At every earlier dyadic slot j < k, every value w < B read from a is also read from p.

There is no demand at later slots. There need not be a reading at every slot. The proof uses the bounded arithmetic graph for the logarithm defined in the project. Its definition and the necessary proofs about it are expanded in the stream. Its totality is not a trusted axiom. The high-level description of the graph is a mathematical interpretation of a concrete subformula. The object checked is precisely the closed formula in logrow.goal.

For b ≥ 1 and B = 2^b, take L to be the least power of two greater than b. There are exactly 1 + ceil(log₂(b+1)) slots. A total decoder admitting edits that preserve every other slot would satisfy the weaker prefix-edit assumption. Thus the obstruction applies to the edit required in the draft.

## How the proof works

Assume every prefix edit succeeds. Slots 1 and 2 can then hold any pair of states. Regard these as the left and right children of a node. Read a path to a leaf by keeping the successive states in a row with slots indexed by powers of two. The root is at the largest slot. An extension at the large end can preserve the whole earlier record. A leaf has a chosen value if some run reaches it and every run with the same root and address reaches that value.

For a proposed edit of a row of these chosen values, bounded induction constructs a tree satisfying all the requested values on its interval. Join two adjacent trees using the pair operation. Empty requests require no information. In this way an updatable row with slots through L gives an updatable partial row indexed by all addresses below L.

Map k to floor(log₂ k) on dyadic k ≤ B. These addresses are strictly increasing and all are below L. Apply the earlier diagonal argument on slots through B to the new decoder. This gives a missed prefix edit for a decoder that, by construction, admits every such edit.

## Recheck

From the top of the extracted archive run

```sh
bash replay.sh row
```

The expected result is 490,219 inferences, 44 bounded inductions and 111,236 declarations. This count includes the imported proofs after predicate substitution. It is not part of the inference count for WPHP.
