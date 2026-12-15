"""Insert the proved second moment and list bounds into the shared-anchor proof."""
from anchor import *
import inst as expand


def unpack_pair(t):
    _, v, x = W.expr[t]
    _, a, b = W.expr[v]
    assert a == b and W.expr[a][:2] == ('+', x)
    return x, W.expr[a][2]


def parts(a):
    tag, x = unpack_pair(a)
    k = 0
    while tag != W.Z:
        assert W.expr[tag][0] == '+' and W.expr[tag][2] == W.O
        tag = W.expr[tag][1]
        k += 1
    args = []
    while x != W.Z:
        val, x = unpack_pair(x)
        args.append(val)
    return k, args


def supply(c0):
    y, c, z, r, Y, n, m, nn, mm, H0, D0, d, hh, ac, cb = [c0[k] for k in
        'y c z r Y n m nn mm H0 D0 d hh ac cb'.split()]
    g, scale, mean = vs(580, 3)

    def entries(x, b):
        try:
            tag, args = parts(x)
        except (ValueError, AssertionError):
            return R(x, b)
        if tag == 1:
            assert b == W.Z
            return bad(y, *args)
        assert tag == 0
        return R(address(20, [y, *args]), b)

    def words(x, b):
        try:
            tag, args = parts(x)
        except (ValueError, AssertionError):
            return R(x, b)
        assert b == W.Z
        if tag == 0:
            return rivals(y, r, *args)
        assert tag <= 3
        return tagged(20 + tag, y, r, *args)

    def slice_(name, atom0, inputs, axes, goal):
        home = S.actual
        src = at(expand.copy(name, atom0), home.real, home.big, home.H, home.B, home.U, home.m, *inputs)
        seq = 0
        while src.f > 0 and W.expr[src.f][0] == '|':
            a = -W.expr[src.f][1]
            vs0 = [x for x in axes if W.masks[x] & W.masks[abs(a)]]
            local = bounded_all(guards(vs0), a)
            if local in S.conditions:
                pr = hyp(local)
            elif local == EQ(inputs[1], inputs[1]):
                pr = refl(inputs[1])
            else:
                pr = assume(name + ' premise ' + str(seq), local)
            seq += 1
            for x in vs0:
                pr = inst(pr, x, hyp(LT(x, S.limits[x])))
            src = use(src, pr)
        stmt = Statement(guards(axes), goal)
        assert src.f == stmt.core, (name, show(src.f, 8), show(stmt.core, 8))
        return Rule(stmt, intro_all(guards(axes), src))
    failed = slice_('deviation', entries, [n, m, scale, mean, D0], [y], le(nn * cb(), twofold(twofold(d.sq() * mm))))
    rivals_ = slice_('competitors', words, [n, mul(g, n), g, H0, D0], [y, r], le(ac(), twofold(hh * d.sq())))
    return failed, rivals_


if __name__ == '__main__':
    init_anchor(sys.argv[1])
    W.finish(close([*vs(550, 5), *vs(580, 3)], theorem(supply)))
