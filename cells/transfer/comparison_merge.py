"""Compute the sample rows and both comparison menus arithmetically."""
from sampled_merge import main,sampled,tune
import sys


def comparisons(base):
    from comparison_rows import Comparisons
    class WithComparisons(Comparisons,sampled(base)):pass
    return WithComparisons


if __name__=='__main__':
    main(*sys.argv[1:],extend=comparisons,finalize=lambda C,p:tune(C,p,True))
