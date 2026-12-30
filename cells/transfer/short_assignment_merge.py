"""The only remaining hypotheses are field arithmetic."""
from long_assignment_merge import assigned,main
from tuned_merge import tune
import sys


def recorded(base):
    from short_assignment import ShortAssignment
    class WithHistory(ShortAssignment,assigned(base)):pass
    return WithHistory


def finish_history(C,p):
    from history_size import HistoryTuning
    return tune(C,p,factory=HistoryTuning)


if __name__=='__main__':main(*sys.argv[1:],extend=recorded,finalize=finish_history)
