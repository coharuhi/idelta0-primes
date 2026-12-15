"""Variance bound with all summations constructed."""
from actual import *
import variance


if __name__ == '__main__':
    init(sys.argv[1])
    Actual(['failure'], {'entry': twice(V(503))})
    W.finish(variance.build())
