"""Common notation for finite arrays, their short sums and the interleaved cube."""
from geometry import *
from domains import rank as frame_rank
from block_index import nested, witness
from adaptive_layers import body, parts
from blocks_of_terms import choose_all
from word_average import total
from pairednodes import locate
from index_order import layout
from linearorder import pairlaw
from actual import prod_bound
from halves import change
import sums, prefix_table as PT, inst as expand


def frame():
    return vv(1200, 4)


def guards(n, c):
    h, B, U, m = frame()
    v = V(282)
    high = rep(h, 17)
    return [LT(h, m), EQ(B, suc(m)), dy(B), Bex(v, suc(U), frame_rank(B, m, h, v)), LT(W.O, B), LT(W.Z, h),
            LT(mul(high, c), B), LE(n, high)]


def setup_arrays():
    PT.h, PT.B, PT.U, PT.m = frame()
    sums.Z, PT.Z, sums.O, PT.O = W.Z, W.Z, W.O, W.O
    PT.j, PT.x, PT.v, PT.w, PT.i, PT.t = vv(3402, 6)
    W.subst_lemma = cache(W.subst_lemma)


def run(fn):
    start(sys.argv[1])
    setup_arrays()
    emit_lk.finish(sys.argv[1], fn())


def scan(q, c, f, t, v, idx=3406, frm=None):
    i, a = vv(idx, 2)
    raw = AND(IF(LT(i, q), AND(LT(a, suc(c)), f(i, a))), IF(LE(q, i), EQ(a, W.Z)))
    return W.syntax('S', *(frm or frame()), q, t, v, i, a, raw)


def array(q, c, f):
    j, x, v, w = vv(3402, 4)
    return [Ball(j, q, Bex(x, suc(c), f(j, x))),
            every([(j, q), (v, suc(c)), (w, suc(c))], [f(j, v), f(j, w)], EQ(v, w))]


def prefix(q, c, f, fr, available, single):
    PT.q, PT.c, PT.room = q, c, mul(q, c)
    return PT.prefix(f, fr, available, single)


def row(i):
    return twice(add(i, twice(W.O)))


def index(i, b):
    return add(row(i), W.O if b else W.Z)


def small_pos(x, j, lj, b):
    term = index(j, b)
    step = D.discard(j, x, lj)
    extra = [] if b else [pa(5, W.O)]
    bound = setup_normal()[2](suc(term), row(x), step, step, *extra)
    return lt_le(at(D.gt, term), bound)


def small_head(x, i):
    a = num(i)
    le = setup_normal()[2](suc(a), row(x), pa(5, twice(x)), pa(5, num(3 - i)))
    return lt_le(at(D.gt, a), le)


def short_rows(x):
    return setup_normal()[2](x, row(x), pa(5, x), pa(5, num(4)))


def column(f, b):
    return lambda i, v: f(index(i, b), v)


def ran(vs, bound):
    return [(v, bound) for v in vs]


def join_ex(idx, p, *bounds):
    return witness(nested(idx, p.f), *[t for (v, _), l in zip(idx, bounds) for t in (v, l)], p)


def tagged(tag, fields, v):
    return R(sums.address(tag, fields), v)


def cell(c):
    return twice(mul(c, c))


def square_terms(side, p, q):
    a, b = (q, p) if side else (p, q)
    return add(mul(p, a), mul(q, b))


def diagonal(f, c, side):
    p, q = vv(2302, 2)
    return lambda i, v: nested(ran([p, q], suc(c)), AND(f(i, p, q), EQ(v, square_terms(side, p, q))))


def pair_hs(n, c, f):
    j, p, q, r, s = vv(2304, 5)
    b = suc(c)
    return [Ball(j, n, nested(ran([p, q], b), f(j, p, q))),
            every([(j, n), *ran([p, q, r, s], b)], [f(j, p, q), f(j, r, s)], AND(EQ(p, r), EQ(q, s)))]
