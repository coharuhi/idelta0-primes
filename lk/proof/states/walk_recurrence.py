"""The universal graph satisfies the same one-letter recurrence needed by the exact short counts."""
from word_total import *


def walk_conditions(K, N, M, D0):
    p = V(2961)
    top = rep(D0, 2)
    return [*gate_laws(K, N, M, D0), separates(K, N)[1], LT(W.Z, M), LE(mul(square(top), M), N),
             every([(p, suc(top))], [LT(W.Z, p)], stage_unique(K, p))]


def prove():
    K, N, M, D0, d, w, l, u, y, v, r, t = vv(2962, 12)
    Z, O = W.Z, W.O
    B = num(16)
    top = rep(D0, 2)
    p = rep(d, 2)
    next0 = mul(B, p)
    hs = walk_conditions(K, N, M, D0)
    obs, avail, unit, letters, works, steps, separate, pm, room, det = data = list(map(hyp, hs))
    all0 = apply(at(reuse.copy('word_total'), K, N, M, D0), *data[:6])
    start, forward = split(at(reuse.copy('walk_link'), K, N, M))
    alone = at(reuse.copy('walk_function'), K, N, M)

    def single(a, pa0, lim):
        high = le_le(D.times_r(growth_le(lim, 1), pm), room)
        return apply(at(alone, a), pm, pa0, high, obs, separate, use(inst(det, a, D.bounded_succ(lim)), pa0))

    def empty():
        pos = hyp(LT(Z, top))
        only = single(O, pa(6), use(pa(7, top), pos))
        lu, ly = hyp(LT(u, M)), hyp(LT(y, M))
        value = outcome(K, N, M, O, Z, y, u)
        init = inst(apply(start, avail, unit), u, lu)
        match = apply(many(only, (Z, pa(6)), (u, lu), (y, ly), (u, lu)), hyp(value), init)
        reverse = rw(flip(hyp(EQ(y, u))), lambda v: outcome(K, N, M, O, Z, v, u), init)
        return intro(pos.f, intro_all([(u, M), (y, M)], pair(intro(value, match), intro(EQ(y, u), reverse))))
    ld = hyp(LT(d, suc(D0)))
    dy = hyp(smooth.dy(d))
    pd = proj(dy, 0)
    pp = lt_le(pd, grow_le(pd, 2))
    small = D.from_succ(d, D0, ld)
    lp = growth_le(small, 2)
    av = apply(inst(all0, d, ld), small, dy)
    func = single(p, pp, lp)
    fits = hyp(LE(next0, top))
    pb = at(D.zgt, num(15))
    pn = lt_le(pp, D.factor(pb, p))
    comp = single(next0, pn, fits)
    join = apply(inst(steps, p, D.bounded_succ(lp)), pp, fits)
    add0 = apply(at(forward, p), obs, join)
    idx = [(w, p), (l, B), (u, M), (y, M)]
    lw, ll, lu, ly = [f for _, f in slots0(idx)]
    word = ap(B, w, l)
    hit = outcome(K, N, M, next0, word, y, u)

    def old(v):
        return outcome(K, N, M, p, w, v, u)
    split0 = Bex(v, M, AND(old(v), letter0(M, l, y, v)))

    def advance(lv, prev, y, ly, letter):
        move = use(many(works, (l, ll), (v, lv), (y, ly)), letter)
        return apply(many(add0, (w, lw), (l, ll), (u, lu), (v, lv), (y, ly)), prev, move)
    backward = get(hyp(split0), v, lambda lv, body: advance(lv, proj(body, 0), y, ly, proj(body, 1)))

    def select(lv, prev):
        def choose_y(lr, letter):
            nxt = advance(lv, prev, r, lr, letter)
            high = lt_le(shift_bound(B, w, l, pb, ll)[1], P.scale(B, D.discard(w, p, lw)))
            eq = apply(many(comp, (word, high), (u, lu), (r, lr), (y, ly)), nxt, hyp(hit))
            aligned = rw(eq, lambda i: letter0(M, l, i, v), letter)
            return give(split0, v, lv, pair(prev, aligned))
        return get(many(letters, (l, ll), (v, lv)), r, choose_y)
    actual = get(many(av, (w, lw), (u, lu)), v, select)
    recurrence = intro(fits.f, intro_all(idx, pair(intro(hit, actual), intro(split0, backward))))
    all1 = intro_all([(d, suc(D0))], intro(dy.f, pack(av, func, recurrence)))
    return gens([K, N, M, D0], intros(hs, pair(empty(), all1)))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
