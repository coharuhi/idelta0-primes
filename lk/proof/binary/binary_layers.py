"""Install the actual small-state observation in every occurrence within the two-pass premise."""
from observe import view
from precision import power
from height import floor_size
from lift_budget import lift_size
from pairednodes import locate
import inst as expand, write as W, emit_lk, sys
from interval_bound import init_int


def observation(x, v):
    tag, args = locate(x)
    if tag == 214 and len(args) == 6:
        q, Q, J, b, a, z = args
        return view(power(q, 8), lift_size(Q, floor_size(q)), a, z, v)
    return W.R(x, v)


def prove():
    return expand.copy('decoded_layers', observation)


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
