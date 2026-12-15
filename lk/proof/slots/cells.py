"""Restrict a fully masked seed to its selected coordinates and the remaining cells."""
from halves import *
import sums


def init(path):
    A.init0(path)
    declare()


def declare():
    global M, N, J, Q, Z, O, params
    M, N, J, Q = params = vv(3010, 4)
    Z, O = sums.Z, sums.O = W.Z, W.O


def atom(i, *xs):
    return R(sums.address(i, xs), W.Z)


def short(t, j):
    return atom(1, t, j)


def slot(t, a, i):
    return atom(2, t, a, i)


def chosen(t, a):
    return atom(3, t, a)


def inputbit(p, t):
    j = V(2662)
    return Bex(j, M, AND(short(t, j), bit(j, p)))


def cell(x, t, a):
    i = V(3020)
    return Bex(i, N, AND(slot(t, a, i), bit(i, x)))


def salt(z, j):
    t, a = vv(3021, 2)
    return Bex(t, J, Bex(a, Q, conj(short(t, j), chosen(t, a), cell(z, t, a))))


def inject(P, i):
    t, a = vv(3021, 2)
    return Bex(t, J, Bex(a, Q, conj(slot(t, a, i), chosen(t, a), inputbit(P, t))))


def selected(z, p, t, a):
    return AND(IF(chosen(t, a), inputbit(p, t)), IF(-chosen(t, a), cell(z, t, a)))


def contract0():
    t, a, j, i, t0, a0, j0, i0 = vv(3023, 8)

    def all_(qs, *fs):
        f = chain(*fs)
        for q, b in reversed(qs):
            f = Ball(q, b, f)
        return f
    one = [(t, J)]
    two = [*one, (a, Q)]
    return [all_(one, Bex(j, M, AND(Y.dy(j), short(t, j)))),
       all_([*one, (j, M), (j0, M)], short(t, j), short(t, j0), EQ(j, j0)),
       all_([*one, (t0, J), (j, M)], short(t, j), short(t0, j), EQ(t, t0)),
       all_(two, Bex(i, N, AND(Y.dy(i), slot(t, a, i)))),
       all_([*two, (i, N), (i0, N)], slot(t, a, i), slot(t, a, i0), EQ(i, i0)),
       all_([*two, (t0, J), (a0, Q), (i, N)], slot(t, a, i), slot(t0, a0, i), AND(EQ(t, t0), EQ(a, a0))),
       all_([*two, (a0, Q)], chosen(t, a), chosen(t, a0), EQ(a, a0))]


def prove():
    t, a, j, i, t0, a0, j0, i0 = vv(3023, 8)
    t0, a0, j0, i0 = vv(3040, 4)
    z, P0, x, p = vv(3031, 4)
    req = contract0()
    short0, short1, short2, slot0, slot1, slot2, row1 = map(hyp, req)
    action = hyp(graph(N, lambda i: inject(P0, i), z, x))
    target = hyp(graph(M, lambda j: salt(z, j), P0, p))
    lt, la = hyp(LT(t, J)), hyp(LT(a, Q))
    axis = [(t, lt), (a, la)]

    def short_at(j, lj, h, u):
        def found(l0, data):
            eq = apply(many(short1, (t, lt), (j0, l0), (j, lj)), proj(data, 0), h)
            return rw(eq, lambda k: bit(k, u), proj(data, 1))
        f = inputbit(u, t)
        return equiv(f, bit(j, u), get(hyp(f), j0, found), give(f, j, lj, pair(h, hyp(bit(j, u)))))

    def cell_at(i, li, h, u):
        def found(l0, data):
            eq = apply(many(slot1, *axis, (i0, l0), (i, li)), proj(data, 0), h)
            return rw(eq, lambda k: bit(k, u), proj(data, 1))
        f = cell(u, t, a)
        return equiv(f, bit(i, u), get(hyp(f), i0, found), give(f, i, li, pair(h, hyp(bit(i, u)))))

    def readkey(i, li, h):
        f = inject(P0, i)
        r = AND(chosen(t, a), inputbit(P0, t))

        def found(lu, lb, data):
            on, h0, b0 = split(data, 3)
            eqt, eqa = split(apply(many(slot2, (t0, lu), (a0, lb), *axis, (i, li)), on, h))
            h1 = rw(eqa, lambda u: chosen(t, u), rw(eqt, lambda v: chosen(v, a0), h0))
            return pair(h1, rw(eqt, lambda u: inputbit(P0, u), b0))
        got = wrap_ex(hyp(f), [t0, a0], found)
        return equiv(f, r, got, intro_exists(f, [(t, lt), (a, la)], pair(h, hyp(r))))

    def readold(j, lj, h, chosen0):
        f = salt(z, j)
        r = cell(z, t, a)

        def found(lu, lb, data):
            on, h0, b0 = split(data, 3)
            eqt = apply(many(short2, (t0, lu), (t, lt), (j, lj)), on, h)
            h1 = rw(eqt, lambda v: chosen(v, a0), h0)
            eqa = apply(many(row1, (t, lt), (a0, lb), (a, la)), h1, chosen0)
            return rw(eqa, lambda u: cell(z, t, u), rw(eqt, lambda v: cell(z, v, a0), b0))
        got = wrap_ex(hyp(f), [t0, a0], found)
        return equiv(f, r, got, intro_exists(f, [(t, lt), (a, la)], pack(h, chosen0, hyp(r))))

    def finish(li, pos):
        di, h = split(pos)
        mx = use(inst(action, i, li), di)
        key = readkey(i, li, h)

        def case1(hit):
            eq = equiv(inject(P0, i), inputbit(P0, t), proj(use(proj(key, 0), hyp(inject(P0, i))), 1),
                     use(proj(key, 1), pair(hit, hyp(inputbit(P0, t)))))

            def at_j(lj, loc):
                dj, read = split(loc)
                old = readold(j, lj, read, hit)
                orig = combine_iff(short_at(j, lj, read, p), use(inst(target, j, lj), dj))
                current = combine_iff(eq, short_at(j, lj, read, P0))
                saved = combine_iff(old, cell_at(i, li, h, z))
                # Both XOR expressions use the same two bits, with opposite order.
                eq0 = boole(iff(bit(i, x), xor(bit(j, P0), salt(z, j))),
                     [bit(i, x), bit(i, z), inject(P0, i), bit(j, P0), salt(z, j)], mx, current, saved)
                return combine_iff(eq0, reflect(orig))
            change = get(inst(short0, t, lt), j, at_j)
            goal = selected(z, p, t, a)
            yes = pair(intro(hit.f, hyp(inputbit(p, t))), intro(-hit.f, absurd(hit, hyp(-hit.f), cell(z, t, a))))
            a0 = equiv(inputbit(p, t), goal, yes, use(proj(hyp(goal), 0), hit))
            return combine_iff(combine_iff(cell_at(i, li, h, x), change), a0)

        def case0(no):
            off = prove_by_contra(inject(P0, i), proj(use(proj(key, 0), hyp(inject(P0, i))), 0), no)
            change = boole(iff(bit(i, x), bit(i, z)), [bit(i, x), bit(i, z), inject(P0, i)], mx, off)
            goal = selected(z, p, t, a)
            yes = pair(intro(-no.f, absurd(no, hyp(-no.f), inputbit(p, t))), intro(no.f, hyp(cell(z, t, a))))
            eq = equiv(cell(z, t, a), goal, yes, use(proj(hyp(goal), 1), no))
            return combine_iff(combine_iff(cell_at(i, li, h, x), change), combine_iff(reflect(cell_at(i, li, h, z)), eq))
        return by_cases(chosen(t, a), case1, case0)
    result = intro_all([(t, J), (a, Q)], get(many(slot0, *axis), i, finish))
    return gens([*params, z, P0, x, p], intros([*req, action.f, target.f], result))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())
