"""Supply the signed error estimates for every padded count, using only indicator trees."""
from word_data import *


def prove():
    x, u, w, s, e, r, y, b = vv(2424, 8)
    n = row(x)
    c = mul(w, s)
    cap = suc(c)
    hs = walk_hs(x, u, w, s, e)
    du, *rest = map(hyp, hs)
    places = rest[:3]
    fr = rest[3:11]
    unit, large, short, space, trees = rest[11:]
    host = law(previous('word_tree'), *frame(), n, u, w, s, e, *fr, unit, proj(du, 0), trees)
    roots, all0, one0, step, top, leaf = split(host, 6)
    T = aggregate(w, s)
    rr = hyp(root_of(x, w, s, r))
    lr = hyp(LT(r, cap))
    top0 = use(inst(top, r, lr), rr)
    # Bind the extra parameters outside the existing proof before specializing the sum frame.
    external = vv(2420, 4)

    def substitute(t, a):
        tag, args = locate(t)
        if tag == 23 and len(args) == 2:
            return aggregate(w, s, node, external)(*args, a)
        return R(t, a)
    source = gens(external, at(expand.copy('signed_rows', substitute), *external))
    pre = [du, *places, all0, one0, step, top0, *fr[:6], large, short, space]
    ready = law(source, *frame(), x, u, c, mul(w, e), r, *pre)
    have, same, odd, stable, points = split(ready, 5)
    ly = hyp(LT(y, u))
    readings0, unique, target = split(inst(points, y, ly), 3)
    counts, scaled = split(inst(leaf, y, ly))
    vs = vv(2320, 16)
    idx = sizes(x, c, vs)
    width = suc(mul(w, W.O))
    count0 = hyp(count(w, lambda j: hit(j, y), b))
    bottom = use(inst(scaled, b, hyp(LT(b, width))), count0)
    match = conj(*readings(x, c, components(u, y, mask_at, T), vs))
    close = apply(many(target, (mul(s, b), proj(bottom, 0)), *slots0(idx)), proj(bottom, 1), hyp(match))
    goals = residual(vs, mul(twice(s), b), twice(r), epsilon(x, w, e))

    def fit(proof, goal):
        right, left = D.data(hyp(goal))
        return P.adjust(proof, left, right)
    result = pair(*(fit(g, h) for g, h in zip(split(close), goals)))
    end = intro_all([(b, width), *idx], intros([count0.f, match], result))
    whole = intro_all([(y, u)], pack(counts, readings0, unique, end))
    val = pack(have, same, odd, stable, whole)
    r0 = V(2432)
    same0 = use(inst(top, r, lr), rr)
    eq0 = use(many(same0, (W.Z, proj(du, 0)), (r0, hyp(LT(r0, cap)))), hyp(root_of(x, w, s, r0)))
    fixed = intro_all([(r0, cap)], intro(root_of(x, w, s, r0), eq0))
    return gens([*frame(), x, u, w, s, e], intros(hs, pair(roots, intro_all([(r, cap)], intro(rr.f, pair(fixed, val))))))


if __name__ == '__main__':
    run(prove)
