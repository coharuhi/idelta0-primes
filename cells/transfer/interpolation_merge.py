"""Discharge column interpolation inside the conditional collision proof."""
from algebra_merge import main,algebraic,tune
import sys


def interpolated(base):
    from interpolation_rows import Interpolation
    class WithInterpolation(Interpolation,algebraic(base)):pass
    return WithInterpolation


def finish_interpolation(C,p):
    from interpolation_rows import InterpolationTuning
    return tune(C,p,factory=InterpolationTuning)


if __name__=='__main__':main(*sys.argv[1:],extend=interpolated,finalize=finish_interpolation)
