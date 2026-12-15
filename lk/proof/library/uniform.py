"""One root family indexed by level, prefix, interval height and interval address."""
from interval_bound import *
import interval_bound as IB


def domain(ctx, j, m, n):
    return R(sums.address(175, [*ctx, j, m, n]), W.Z)


def scope(ctx, j, i, p):
    m, n = vv(982, 2)
    I, L = ctx[9:11]
    return Bex(m, suc(I), Bex(n, suc(L), conj(domain(ctx, j, m, n), LT(i, m), LT(p, n))))


def graph(ctx, j, p, k, i, v):
    return R(sums.address(176, [*ctx, j, p, k, i]), v)


def edit(t, v):
    tag, args = PN.locate(t)
    if tag not in (171, 172, 173, 174) or len(args) != (21 if tag == 174 else 20):
        return R(t, v)
    ctx = args[:17]
    q, r = ctx[6], ctx[16]
    if tag == 171:
        assert v == W.Z
        return scope(ctx, *args[17:])
    if tag == 172:
        j, i, p = args[17:]
        return graph(ctx, j, p, suc(j), i, v)
    if tag == 173:
        i, p, c = args[17:]
        return graph(ctx, W.Z, p, W.Z, add(mul(r, i), c), v)
    j, i, p, c = args[17:]
    return graph(ctx, suc(j), p, suc(j), add(mul(q, i), c), v)


def prove():
    return expand.copy('assembly', edit)


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
