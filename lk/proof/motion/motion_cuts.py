"""One threshold question for a path and sign. Its only parameters are the base tree and layout."""
from test_height import *


def motion_cut(x, u, c, i, side, j, y, t, loc=mask_at, T=entry, frm=None):
    h = V(1420)
    values = vv(1421, 18)
    body = AND(snapshot(x, u, c, h, values, loc, T, frm), LT(t, amount(i, side, values)))
    return Bex(h, u, AND(path_vertex(x, u, i, j, y, h, loc), nested(snapshot_sizes(x, c, values), body)))


def prove():
    x, u, c = vs = vv(1440, 3)
    y, z, t, j = vv(1443, 4)
    h = V(1420)
    values = vv(1361, 18)
    other = vv(1421, 18)
    idx = snapshot_sizes(x, c, values)
    rest = snapshot_sizes(x, c, other)
    hs = [dy(u), *layout(u, row(x), mask_at), records(x, u, c)[1]]
    *given, one = map(hyp, hs)
    laws = split(law(previous('path_vertex'), x, u, *given), 9)
    ly, lz = hyp(LT(y, u)), hyp(LT(z, u))
    snap = hyp(snapshot(x, u, c, z, values))

    def item(i):
        base, unique = split(laws[i])
        move = hyp(path_vertex(x, u, i, j, y, z))

        def side0(side):
            query = motion_cut(x, u, c, i, side, j, y, t)
            truth = LT(t, amount(i, side, values))

            def take(lh, data):
                path, record = split(data)
                equality = law(unique, j, y, ly, h, lh, z, lz, path, move)

                def compare(*ar):
                    *limits, raw = ar
                    fact, fee = split(raw)
                    transferred = rw(equality, lambda v: snapshot(x, u, c, v, other), fact)
                    eqs = apply(many(one, (z, lz), *slots0(idx), *zip(other, limits)), snap, transferred)
                    eq0 = refl(amount(i, side, other))
                    for a, b, e in zip(values, other, split(eqs, 18)):
                        item = D.data(eq0)[1]
                        if W.masks[item] & W.masks[b]:
                            eq0 = trans(eq0, lift(flip(e), lambda v: W.sub(item, b, v)))
                    return H(eq0, fee)
                return wrap_ex(record, other, compare)
            forward = get(hyp(query), h, take)
            data = parts(W.sub(W.expr[query][2], h, z), 3)[2]
            back = give(query, z, lz, pair(move, intro_exists(data, slots0(idx), pair(snap, hyp(truth)))))
            return equiv(query, truth, forward, back)
        answer = gen(t, pair(side0(0), side0(1)))
        return pair(base, gen(j, intro_all([(y, u), (z, u), *idx], intros([move.f, snap.f], answer))))
    return gens([*frame(), *vs], intros(hs, pack(*map(item, range(9)))))


if __name__ == '__main__':
    run(prove)
