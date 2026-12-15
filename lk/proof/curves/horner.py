"""Total Horner evaluation and uniqueness of every digit of its trace."""
import slots as S
from slots import *


def init_horner(path):
    global h, q, K, Z, O, read, k, P0, t, A1, A2, i, j
    S.init_slots(path)
    h, q, K, Z, O, read = S.h, S.q, S.K, S.Z, S.O, S.read
    k, P0, t, A1, A2, i, j = vv(960, 7)


def empty(i, f):
    return intro_all([(i, Z)], absurd(hyp(LT(i, Z)), pa(5, i), f))


def existence():
    P = P0

    def target(k):
        return Bex(A1, K, trace(P, t, A1, k))

    def I(k):
        return IF(LT(k, suc(h)), target(k))
    p = Words([(Z, at(D.zgt, h))])
    first = p.digit((P, Z))

    def begin(la, d):
        ans = intro_exists(eq(Z, A1, P), [p.arg(first)] * 2, pack(d, p.digits[P, Z][1], refl(first)))
        e = empty(V(920), edge(V(920), P, A1, t))
        return give(target(Z), A1, la, pair(ans, e))
    base = intro(LT(Z, suc(h)), p.finish(get(inst(S.initial, *p.arg(first)), A1, begin)))
    li = hyp(LT(suc(i), suc(h)))
    step = use(at(D.pred, i, h), li)
    bound = lt_trans(step, at(D.gt, h))
    before = use(hyp(I(i)), bound)

    def advance(la, history):
        head, edges = split(history)
        p = Words([(i, bound), (suc(i), li)], [t])
        prev = p.digit((A1, i))
        coeff = p.digit((P, suc(i)))
        u = times(t, prev)
        final = plus(coeff, u)
        upd = many(S.update, (i, step), (A1, la), p.arg(final))

        def write(lb, info):
            top, keep = split(info)

            def transfer(k, x, l, d, b):
                return use(many(keep, (k, b), (x, l)), d)
            head2 = relabel(head, (A1, Z), (P, Z), {A1: A2}, lambda *args: transfer(*args, at(D.zgt, i)))
            j = V(920)
            lj = hyp(LT(j, suc(i)))
            past = hyp(LT(j, i))

            def move(k, x, l, d):
                b = add_lt(past, O) if k == suc(j) else lt_trans(past, at(D.gt, i))
                return transfer(k, x, l, d, b)
            row = relabel(inst(edges, j, past), (A1, suc(j)), plus((P, suc(j)), times(t, (A1, j))), {A1: A2}, move)
            last = transfer(i, *p.arg(prev), p.digits[A1, i][1], at(D.gt, i))
            end = intro_exists(edge(i, P, A2, t), p.args(final, coeff, prev, u, final),
                pack(top, p.digits[P, suc(i)][1], last, p.graph(u), p.graph(final), p.reflex(final)))
            tail = rw(flip(hyp(EQ(j, i))), lambda x: edge(x, P, A2, t), end)
            all_ = intro_all([(j, suc(i))], cases(use(at(D.last, j, i), lj), row, tail))
            return give(target(suc(i)), A2, lb, pair(head2, all_))
        return cut(la, p.finish(get(upd, A2, write)))
    nxt = intro(li.f, get(before, A1, advance))
    return close([(P, K), (t, q)], induction(i, I(i), base, nxt))


def uniqueness():
    P = P0
    hs = [trace(P, t, A1, k), trace(P, t, A2, k)]
    (a, c), (b, d) = map(lambda x: split(hyp(x)), hs)

    def I(i):
        return IF(LT(i, suc(k)), eq(i, A1, A2))
    p = Words([(Z, at(D.zgt, h))])
    value = trans(p.same(Z, A1, P, a), flip(p.same(Z, A2, P, b)))
    base = intro(LT(Z, suc(k)), p.finish(p.write_same(Z, A1, A2, value)))
    li = hyp(LT(suc(i), suc(k)))
    sk = use(at(D.pred, i, k), li)
    prev = use(hyp(I(i)), lt_trans(sk, at(D.gt, k)))
    ih = lt_le(sk, D.from_succ(k, h, hyp(LT(k, suc(h)))))
    p = Words([(i, lt_trans(ih, at(D.gt, h))), (suc(i), add_lt(ih, O))], [t])
    val = p.same(i, A1, A2, prev)
    ab = p.vary('+', p.vary('*', val, t, 1), p.digit((P, suc(i))), 1)
    eq_ = combine(p.step(i, P, A1, t, inst(c, i, sk)), ab, flip(p.step(i, P, A2, t, inst(d, i, sk))))
    step = intro(li.f, p.finish(p.write_same(suc(i), A1, A2, eq_)))
    return close([(P, K), (t, q), (k, suc(h)), (A1, K), (A2, K)], induction(i, I(i), base, step), hs)


def prove():
    return theorem(pack(S.frame, existence(), uniqueness()))


if __name__ == '__main__':
    init_horner(sys.argv[1])
    W.finish(prove())
