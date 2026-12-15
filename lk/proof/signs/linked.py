"""One sign prediction per test. Discharge the entire pair inequality."""
from selected import *
import offdiag as O, genuine as G, parity as Y, slots as A0, field as FF


def translate(a, b):
    if b != W.Z:
        return R(a, b)
    try:
        tag, xs = parts(a)
    except (ValueError, AssertionError, IndexError):
        return R(a, b)
    return O.bit(*xs) if tag == 32 else R(a, b)


def move(j, z, p, w, pref, lw, good):
    a, v = vs(4040, 2)
    q, n, d = G.q, G.n, G.d

    def got(la, lv, data):
        path, last, anchor = split(data, 3)
        head, edges = split(path)
        # Read any used coefficient in the other representative.
        def keep(i, x, lx, read):
            li = at(D.zgt, d) if i == W.Z else add_lt(hyp(LT(V(920), d)), W.O)
            ind = lt_le(li, D.add_r(D.from_succ(d, G.poly, G.lt_d), W.O))
            u, b = vs(4042, 2)

            def same(lu, lb, parts):
                a0, b0, eq0 = split(parts, 3)
                unique = apply(many(G.single, (w, lw), (i, ind), (x, lx), (b, lb)), read, b0)
                return rw(trans(eq0, flip(unique)), lambda z: bl.read(p, i, z), a0)
            return wrap_ex(inst(pref, i, li), [u, b], same)
        first = A0.relabel(head, (a, W.Z), (w, W.Z), {w: p}, keep)
        i = V(920)
        left = (a, suc(i))
        right = FF.plus((w, suc(i)), FF.times(suc(j), (a, i)))
        step = A0.relabel(inst(edges, i, hyp(LT(i, d))), left, right, {w: p}, keep)
        changed = pair(first, intro_all([(i, d)], step))
        return intro_exists(G.valid(z, j, p), [(a, la), (v, lv)], pack(changed, last, anchor))
    return wrap_ex(good, [a, v], got)


def distinct(first, second, negative):
    p, w, d = O.p, O.w, O.d
    k, z = V(508), V(3702)
    pref = A0.pre(suc(d), p, w)
    no, some = split(first)

    def given_j(_, data):
        _, rating, _, one = split(data, 4)

        def given_k(lz, other):
            incident0, _, good, _ = split(other, 4)
            match = move(k, V(4044), p, w, hyp(pref), O.lw, good)
            goal = -negative.f
            rhs = -W.expr[-goal][2]
            return pair(no, give(rhs, V(4044), lz, pack(incident0, rating, match, one)))
        return get(proj(second, 1), V(4044), given_k)
    return prove_by_contra(pref, get(some, z, given_j), negative)


def pair_cost(hypothesis):
    y, r, p, w, c = O.y, O.r, O.p, O.w, O.c
    j, k, x = map(V, [507, 508, 2600])
    axis = [(y, C.a.Y), (r, C.m), (j, G.n), (k, G.n), (p, G.bank), (w, G.bank)]
    xs = many(hyp(hypothesis), *((t, hyp(LT(t, b))) for t, b in axis))
    lx = hyp(LT(x, G.Pass.B))
    hs, _ = guards_of(inst(xs, x, lx))
    assert len(hs) == 4
    neq = distinct(*map(hyp, hs[1:]))
    raw = at(reuse.copy('offdiag'), *G.params, c, y, r, p, w)
    cert = apply(raw, *map(hyp, O.configs[:-1]), neq)
    claim = use(inst(cert, x, lx), hyp(hs[0]))
    formula = intro_all(axis, gen(x, intros([lx.f, *hs], claim)))
    assert formula.f == hypothesis

    def half(_, e):
        def zero(h0):
            eq = combine(flip(e), lift(flip(h0), twice), pa(1, W.Z))
            return absurd(H(eq, C.P0.pq), pa(15, W.Z), LT(c, G.q))

        def positive(pc):
            return H(e, add_pos_left(c, pc))
        return cut(e, cut(caseZero(c, zero, positive), formula))
    return get(smooth.is_even(hyp(G.conditions[2]), proj(C.P0.field0, 0)), c, half)


def build():
    O.symbols()
    rename = dict(zip([840, 465, 553], range(4050, 4053)))
    source = expand.copy('genuine', translate, lambda j: rename.get(j, j))
    hs, pr = guards_of(at(source, *G.params))
    assert len(hs) == 21
    pr = cut(pair_cost(hs[14]), pr)
    return gens(G.params, intros([*hs[:14], O.parity.f, *hs[15:]], cut(refl(G.q), pr)))


if __name__ == '__main__':
    C.init0(sys.argv[1], 5)
    W.finish(build())
