"""Use the numbered canonical representatives in every incidence test."""
from matched_merge import main,matched
import sys


def numbered(base):
    from numbered_rows import Numbered
    class WithEnumeration(Numbered,matched(base)):pass
    return WithEnumeration


if __name__=='__main__':main(*sys.argv[1:],extend=numbered)
