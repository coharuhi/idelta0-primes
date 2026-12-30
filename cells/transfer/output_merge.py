"""Specialize the two readers to bit projections of the actual candidates."""
from comparison_merge import main,comparisons,tune
import sys


def outputs(base):
    from reader_output import Outputs
    class WithOutputs(Outputs,comparisons(base)):pass
    return WithOutputs


if __name__=='__main__':
    main(*sys.argv[1:],extend=outputs,finalize=lambda C,p:tune(C,p,zones=True,outputs=True))
