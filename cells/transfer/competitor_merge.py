"""Use Horner evaluation and low-bit scores inside every candidate test."""
from palette_merge import main,painted,finish_palette
import sys


def competitors(base):
    from competitor_rows import CandidateRows
    class WithCandidates(CandidateRows,painted(base)):pass
    return WithCandidates


if __name__=='__main__':main(*sys.argv[1:],extend=competitors,finalize=finish_palette)
