"""Actual row bits of a masked seed agree with the decoder answers."""
from coordinate import *
import coordinate as C0
from indexed import open0, end


def init1(path):
    init(path)
    C0.declare0()
    global h, B, U, m, K, Z, O, M, N, J, Q, n, w, s, cur, params, limit
    h, B, U, m, K, Z, O = A.h, A.B, A.U, A.m, A.K, W.Z, W.O
    M, N, J, Q = C.params
    n, w, s, cur = C0.n, C0.w, C0.s, C0.cur
    params = C0.params
    limit = C0.limit


def raw(p, t):
    j = V(2662)
    return Bex(j, M, AND(read(w, t, j), bit(j, p)))


def act(x, t, a):
    i = V(3020)
    return Bex(i, N, AND(position(t, a, i), bit(i, x)))


def strip(z, j):
    t, a = vv(3021, 2)
    return Bex(t, J, Bex(a, Q, conj(read(w, t, j), selected0(t, a), act(z, t, a))))


def scatter(p, i):
    t, a = vv(3021, 2)
    return Bex(t, J, Bex(a, Q, conj(position(t, a, i), selected0(t, a), raw(p, t))))


def hard(d):
    return atom(6, d)


def other(z, p, v, t, a):
    on = label(v, cur, a)
    return AND(IF(on, raw(p, t)), IF(-on, act(z, t, a)))


def reads0(b, d, fn):
    t, a, v = vv(2641, 3)
    return Ball(t, J, Ball(v, B, Ball(a, Q, chain(T.read(s, t, v), label(v, b, a),
                    iff(raw(d, t), fn(v, t, a))))))


def true0(x, b, d):
    return reads0(b, d, lambda v, t, a: act(x, t, a))


def masked0(z, p, b, d):
    return reads0(b, d, lambda v, t, a: other(z, p, v, t, a))


def actual(x, b):
    d = V(2645)
    return Bex(d, M, AND(true0(x, b, d), hard(d)))


def previous(i, z, p):
    b, d = vv(2644, 2)
    return Bex(b, n, Bex(d, M, conj(EQ(add(b, suc(i)), cur), masked0(z, p, b, d), hard(d))))


def earlier(x, i):
    b = V(2644)
    return Bex(b, n, AND(EQ(add(b, suc(i)), cur), actual(x, b)))


def solve():
    z, P0, x, p = vv(3031, 4)
    required, base = open0(at(reuse.copy('coordinate'), *params), 15)
    dy, short0, short1, short2, total, row0, labels, moves = split(base, 8)
    lz = hyp(LT(z, N))
    lx = hyp(LT(x, N))
    lp = hyp(LT(p, M))
    mask0 = hyp(graph(N, lambda i: scatter(P0, i), z, x))
    mask1 = hyp(graph(M, lambda j: strip(z, j), P0, p))
    link = apply(at(moves, z, P0, x, p), mask0, mask1)
    t, a, v = vv(2641, 3)
    b, d = vv(2644, 2)
    lt, la, lv = [hyp(LT(f, g)) for f, g in [(t, J), (a, Q), (v, B)]]
    tag = hyp(T.read(s, t, v))
    selected1 = use(many(row0, (t, lt), (v, lv), (a, la)), tag)

    def cell_iff():
        g = many(link, (t, lt), (a, la))
        choice = boole(iff(AND(IF(selected0(t, a), raw(p, t)), IF(-selected0(t, a), act(z, t, a))), other(z, p, v, t, a)),
                    [selected0(t, a), label(v, cur, a), raw(p, t), act(z, t, a)], selected1)
        return combine_iff(g, choice)
    cell0 = cell_iff()

    def translate(b, d, graph0, back):
        on = hyp(label(v, b, a))
        value = apply(many(graph0, (t, lt), (v, lv), (a, la)), tag, on)
        after = combine_iff(value, reflect(cell0) if back else cell0)
        return intro_all([(t, J), (v, B), (a, Q)], intros([tag.f, on.f], after))
    i = V(3062)

    def to(lb, value):
        def new(ld, more):
            fact = translate(b, d, proj(more, 0), False)
            return intro_exists(previous(i, z, p), [(b, lb), (d, ld)], pack(proj(value, 0), fact, proj(more, 1)))
        return get(proj(value, 1), d, new)

    def fro(lb, ld, more):
        e, graph0, value = split(more, 3)
        fact = translate(b, d, graph0, True)
        reading = give(actual(x, b), d, ld, pair(fact, value))
        return give(earlier(x, i), b, lb, pair(e, reading))
    past = gen(i, equiv(earlier(x, i), previous(i, z, p),
                 get(hyp(earlier(x, i)), b, to), wrap_ex(hyp(previous(i, z, p)), [b, d], fro)))
    chosen = hyp(label(v, cur, a))
    one = use(proj(selected1, 1), chosen)
    cell0a = many(link, (t, lt), (a, la))

    def take(h):
        enabled = use(proj(cell0a, 0), h)
        return use(proj(enabled, 0), one)

    def place(f):
        yes = pair(intro(one.f, f), intro(-one.f, absurd(one, hyp(-one.f), act(z, t, a))))
        return use(proj(cell0a, 1), yes)
    readback = equiv(raw(p, t), act(x, t, a), place(hyp(raw(p, t))), take(hyp(act(x, t, a))))
    evidence = intro_all([(t, J), (v, B), (a, Q)], intros([tag.f, chosen.f], readback))
    inc = give(actual(x, cur), p, lp, pair(evidence, hyp(hard(p))))
    ext = proj(use(at(reuse.copy('cube'), M), dy), 1)
    j = V(2450)
    lj, dj = hyp(LT(j, M)), hyp(Y.dy(j))

    def yes(ld, ok):
        g, hit = split(ok)

        def entry(lt0, where):
            def digit(u):
                f = raw(u, t)

                def got(lk, data):
                    k = V(3064)
                    eq = apply(many(short1, (t, lt), (k, lk), (j, lj)), proj(data, 0), where)
                    return rw(eq, lambda y: bit(y, u), proj(data, 1))
                return equiv(f, bit(j, u), get(hyp(f), V(3064), got), give(f, j, lj, pair(where, hyp(bit(j, u)))))

            def fixed(lv0, on):
                def chosen_column(la0, found):
                    before = apply(many(g, (t, lt), (v, lv), (a, la)), tag, chosen)
                    aligned = combine_iff(before, reflect(readback))
                    both = combine_iff(reflect(digit(d)), combine_iff(aligned, digit(p)))
                    return cut(la0, cut(found, both))
                return cut(lv0, cut(on, get(at(proj(at(labels, v), 0), cur), a, chosen_column)))
            return cut(lt0, get(inst(total, t, lt), v, fixed))
        onto = split(apply(at(reuse.copy('rankslots'), *A.pars, w, J, M), *map(hyp, required[:8])), 5)[2]
        same = intro_all([(j, M)], intro(dj.f, get(use(inst(onto, j, lj), dj), t, entry)))
        eq = use(many(ext, (d, ld), (p, lp)), same)
        return rw(eq, hard, hit)
    here = equiv(actual(x, cur), hard(p), get(hyp(actual(x, cur)), d, yes), inc)
    return gens([*params, z, P0, x, p], intros([*required, lp.f, mask0.f, mask1.f], pair(past, here)))


if __name__ == '__main__':
    init1(sys.argv[1])
    W.finish(solve())
