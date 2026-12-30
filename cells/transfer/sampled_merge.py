"""Compute every sample row by decoding its slot and seed."""
from public_merge import main,public,tune
import sys


def sampled(base):
    from sampled_rows import Sampled
    class WithSamples(Sampled,public(base)):pass
    return WithSamples


if __name__=='__main__':main(*sys.argv[1:],extend=sampled,finalize=tune)
