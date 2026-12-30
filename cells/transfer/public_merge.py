"""Use the actual masked cell predicates in both samplers."""
from scheduled_merge import main,scheduled
from tuned_merge import tune
import sys


def public(base):
    from public_rows import Public
    class WithTests(Public,scheduled(base)):pass
    return WithTests


if __name__=='__main__':main(*sys.argv[1:],extend=public,finalize=tune)
