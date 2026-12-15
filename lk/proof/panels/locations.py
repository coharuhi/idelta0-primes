"""One packed slot per input and row, with the collision implication."""
from placement import *
import placement as L


def init2(path):
    global Z, O, h, B, U, m, K, n, Q, J, i, s, d, cap, total, pars, frame, layout
    L.init1(path)
    Z, O, K = W.Z, W.O, C.K
    h, B, U, m, n, Q, J, i, s, d = C.parameters
    cap, total = L.cap, L.total
    pars, frame, layout = L.pars, L.frame, L.layout


def code(k, y, z, c):
    return W.sub(W.sub(C.code(z, c), i, k), d, y)


def flag(k, t):
    return W.sub(S.flag(t), i, k)


def location(k, z, r):
    x, y, c = vv(2530, 3)
    return Bex(x, cap, Bex(y, cap, Bex(c, y, conj(entry(k, x, y), code(k, y, z, c), EQ(r, add(x, c))))))


def same_input(k, z, f):
    t = V(2497)
    return Ball(t, J, IF(flag(k, t), iff(inputbit(z, t), inputbit(f, t))))


def prove():
    j, k, z, f, r, x, y, c, u, v, e = vv(2540, 11)
    *first, limit, small, layout0 = map(hyp, frame)
    _, _, all_ = split(layout0, 3)
    jn, kn, h0, h1 = map(hyp, [LT(j, n), LT(k, n), location(j, z, r), location(k, f, r)])
    compressed = reuse.copy('compressed')

    def law(y, ly, p):
        return apply(at(compressed, h, B, U, m, n, Q, J, j, s, y), *first, lt_le(ly, limit), proj(proj(p, 1), 0))

    def take(lx, ly, record):
        _, _, room, _ = split(record, 4)
        src = at(proj(law(y, ly, record), 0), z)

        def got(lc, bits):
            name = add(x, c)
            lt = lt_le(D.add_l(x, lc), room)
            graph = intro_exists(location(j, z, name), [(x, lx), (y, ly), (c, lc)], pack(record, bits, refl(name)))
            return give(Bex(r, total, location(j, z, r)), name, lt, graph)
        return get(src, c, got)
    exists = intro_all([(j, n)], gen(z, wrap_ex(inst(all_, j, jn), [x, y], take)))
    disjoint = apply(at(reuse.copy('placement'), *pars), small, layout0)

    def take0(lx, ly, lc, p):
        row0, code0, eq0 = split(p, 3)

        def take1(lu, lv, le, q):
            row1, code1, eq1 = split(q, 3)
            eqj, eqx, eqy, eqc = split(apply(at(disjoint, j, x, y, k, u, v, c, e), jn, lx, ly, row0,
                               kn, lu, lv, row1, lc, le, trans(flip(eq0), eq1)), 4)
            right0 = rw(flip(eqj), lambda a: code(a, v, f, e), code1)
            right1 = rw(flip(eqy), lambda b: code(j, b, f, e), right0)
            right2 = rw(flip(eqc), lambda a: code(j, y, f, a), right1)
            agree = apply(at(proj(law(y, ly, row0), 1), z, f, c), code0, right2)
            assert agree.f == same_input(j, z, f)
            return pair(eqj, agree)
        return wrap_ex(h1, [u, v, e], take1)
    agree = wrap_ex(h0, [x, y, c], take0)
    force = intro_all([(j, n), (k, n)], gens([z, f, r], intros([h0.f, h1.f], agree)))
    return gens(pars, intros(frame, pair(exists, force)))


if __name__ == '__main__':
    init2(sys.argv[1])
    W.finish(prove())
