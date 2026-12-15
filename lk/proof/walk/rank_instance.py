"""Install the arithmetic probes, word program and bit action in the exact counting proof."""
from geometry import *
from pairednodes import locate
from observe import view
from machine import machine
from height import floor_size
from lift_budget import lift_size
from interval_bound import init_int
import inst as expand


def replace(x, v):
    tag, args = locate(x)
    if tag == 214 and len(args) == 6:
        q, Q, J, b, a, z = args
        return view(rep(q, 3), lift_size(Q, floor_size(q)), a, z, v)
    if tag == 216 and len(args) == 8:
        q, Q, J, b, P0, a, w, s = args
        return machine(q, b, P0, a, w, s, v)
    if tag == 217 and len(args) == 3:
        return action(*args, v)
    return R(x, v)


def prove():
    return expand.copy('walk_at_rank', replace)


if __name__ == '__main__':
    start(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
