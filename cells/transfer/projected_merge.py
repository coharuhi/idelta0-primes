"""Use the projected product reading for every numbered representative."""
from numbered_merge import main,numbered
import sys


def projected(base):
    from projected_rows import Projected
    class WithProducts(Projected,numbered(base)):pass
    return WithProducts


if __name__=='__main__':main(*sys.argv[1:],extend=projected)
