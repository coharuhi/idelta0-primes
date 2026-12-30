"""Use the packed long reader to construct the long bit assignment."""
from query_merge import main,queried,finish_words
import sys


def assigned(base):
    from long_assignment import LongAssignment
    class WithAssignment(LongAssignment,queried(base)):pass
    return WithAssignment


if __name__=='__main__':main(*sys.argv[1:],extend=assigned,finalize=finish_words)
