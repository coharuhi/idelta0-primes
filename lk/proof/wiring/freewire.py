"""Put the short masks in the packed input order of the row theorem."""
from overrides import *
import overrides as O0
from family import pair_lt


def init4(path):
    O0.init3(path)
    global h, B, U, m, K, Z, O, M, N, J, Q, n, w, s, cur, params, limit, context, u, q, r
    h, B, U, m, K, Z, O = A.h, A.B, A.U, A.m, A.K, W.Z, W.O
    M, N, J, Q = C.params
    n, w, s, cur = C0.n, C0.w, C0.s, C0.cur
    params = C0.params
    limit = C0.limit
    context = B0.context
    u = B0.u
    q = V(3090)
    r = span.up(q, 5)


def prove():
    z, X, t, x, T0 = map(V, [2112, 2114, 2115, 2120, 2121])
    y, y0, y1 = vv(3071, 3)
    seed = V(2316)
    packed = mul(r, q)

    def adapt(f):
        return W.sub(f, M, packed)
    args = [v if v != M else packed for v in params] + [u, y, *context]
    original = at(reuse.copy('branches'), *args[:12], *vv(3031, 4), u, y, y0, y1, *context)
    hs, ready = open0(original, 21)
    guards = [*hs[:15], hs[18], *output_guards()]
    out = gens(vv(3031, 4), intros(hs[15:18], ready))
    dq = hyp(Y.dy(q))
    pq = proj(dq, 0)

    def mapper(a, b):
        if b == Z:
            return strip(z, a)
        return R(a, b)
    # The slot predicate uses a design frame. Rename all variables of the
    # local address lemma that would otherwise bind that frame.
    raw = expand.copy('flatbits', mapper, lambda j: j + 2200 if 1200 <= j <= 1203 else j)
    flat = at(gen(M, raw), packed, q, r, X, t, x, T0)
    lt0, lT, lx = [hyp(LT(f, h)) for f, h in [(t, q), (T0, q), (x, r)]]
    high = hyp(adapt(graph(r, lambda j: strip(z, mul(q, j)), X, x)))
    low = hyp(adapt(graph(q, lambda j: strip(z, j), t, T0)))
    first = PP.write_pair(q, t, X)
    second = PP.write_pair(q, T0, x)
    joint = apply(flat, dq, lt0, lT, high, low)
    j = V(2450)
    together = intro_all([(j, packed)], inst(joint, j, hyp(LT(j, packed))))
    pos = H(pa(12, q, r), pair_lt(pq, lT, lx))

    def take(l0, l1, record):
        at0 = apply(at(record, z, first, seed, second), pos)
        action = hyp(-W.expr[at0.f][1])
        result = apply(at0, action, together)
        claim = intro_all([(X, r), (t, q), (x, r), (T0, q)], intros([high.f, low.f], gen(seed, intro(action.f, result))))
        clause = gen(z, claim)
        return gens([y0, y1], intros(hs[19:21], clause))
    answer = take(None, None, out)
    return gens([*A.pars, q, *params[5:], u, y, *context], intros([*guards, dq.f], answer))


if __name__ == '__main__':
    init4(sys.argv[1])
    W.finish(prove())
