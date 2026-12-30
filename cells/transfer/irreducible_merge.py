"""Reduce the field hypotheses to existence of one irreducible polynomial."""
from short_assignment_merge import main,recorded,finish_history
import sys


def residues(base):
    from residue_rows import ResidueRows
    class WithResidues(ResidueRows,recorded(base)):pass
    return WithResidues


if __name__=='__main__':main(*sys.argv[1:],extend=residues,finalize=finish_history)
