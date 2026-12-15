"""Install the arithmetic estimates at an actual rank and also exhibit a common admissible scale."""
from center_site import *
from walk_charge import required, budget, power
from raised import grow_le


def prove():
    fields = vv(2217, 7)
    h, b, m, J, Q, Y, j = fields
    x, s, e, F, f, *extra = params = vv(2592, 15)
    q = radix(up(h))
    n = row(x)
    w = rep(q, 15)
    C = mul(w, s)
    hs = [*actual_hs(*fields), LT(n, rep(q, 3))]
    *base, length = map(hyp, hs)
    low = base[8]
    small = weak_lt(length)
    assert (low.f, small.f) == tuple(required(q, x, w, s, e, F, f, extra)[:2])
    inputs = [LE(s, rep(q, 12)), LE(F, rep(q, 16)), *required(q, x, w, s, e, F, f, extra)[2:]]
    ls, lf, *given = map(hyp, inputs)
    space = law(previous('grid_space'), *fields, x, s, F, *base, length, ls, lf)
    charge = law(previous('charge_bound'), q, x, w, s, e, F, f, *extra, low, small, *given)
    general = gens(params[1:], intros(inputs, pair(space, charge)))
    # These are admissible numerical choices. This step does not assert existence of trees.
    s0, F0 = rep(q, 6), rep(q, 7)
    c = mul(w, s0)
    err = mul(power(q, 24), mul(c, c))
    two = twice(W.O)
    pq = proj(base[9], 0)

    def up_to(i, j):
        return grow_le(lt_le(pq, grow_le(pq, i)), j - i)
    meet = setup_normal([q])[1](D.factor(lt_le(pq, grow_le(pq, 5)), power(q, 96)), power(q, 96), F0)
    bounds = [up_to(6, 12), up_to(7, 16), pa(15, s0), pa(15, two), meet, pa(15, two), *[pa(15, err)] * 10]
    fixed = law(general, s0, two, F0, two, *[err] * 10, *bounds)
    return gens([*fields, x], intros(hs, pair(general, fixed)))


if __name__ == '__main__':
    run(prove)
