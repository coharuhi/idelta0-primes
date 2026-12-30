"""The merge hypotheses describe representatives and membership only."""
from counted_merge import main,counted
import sys


def matched(base):
    from matched_rows import Matched
    class WithMatching(Matched,counted(base)):pass
    return WithMatching


if __name__=='__main__':main(*sys.argv[1:],extend=matched)
