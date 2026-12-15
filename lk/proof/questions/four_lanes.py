"""Use just the four-lane case of the short-sum reindexing induction."""
import blocks_of_terms as lanes
from common import *
import emit_lk


if __name__ == '__main__':
    lanes.boot(sys.argv[1])
    hs, conclusion = lanes.proof(4)
    emit_lk.finish(sys.argv[1], gens(lanes.args, intros(hs, conclusion)))
