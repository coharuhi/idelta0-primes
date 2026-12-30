"""Derive the entire local merge from the parameters and field laws."""
from projected_merge import main,projected
import sys


def scheduled(base):
    from scheduled_rows import Scheduled
    class WithSchedule(Scheduled,projected(base)):pass
    return WithSchedule


if __name__=='__main__':main(*sys.argv[1:],extend=scheduled)
