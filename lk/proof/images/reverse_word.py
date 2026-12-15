"""Invert an evaluated word by swapping inputs and outputs. No sequence of inverse states is coded."""
from unpack_label import *


def stage(w, t, z, u):
    return literal(209, [w, t, z], u)


def move(w, t, z, u):
    return literal(210, [w, t, z], u)


def inverse(f, M):
    u, y, z = vv(1790, 3)
    return AND(Ball(u, M, Bex(y, M, f(y, u))), every([(u, M), (y, M), (z, M)], [f(y, u), f(z, u)], EQ(y, z)))


def assumptions(W0, M, D0):
    w, t, y, u, v = vv(1793, 5)

    def iff(x, y):
        return AND(IF(x, y), IF(y, x))
    return [every([(w, W0), (y, M), (u, M)], [], iff(stage(w, W.Z, y, u), EQ(y, u))),
        every([(w, W0), (t, D0)], [], inverse(lambda y, u: move(w, t, y, u), M)),
        every([(w, W0), (t, D0), (y, M), (u, M)], [], iff(stage(w, suc(t), y, u), Bex(v, M, AND(stage(w, t, y, v), move(w, t, v, u)))))]


def prove():
    W0, M, D0, w, t, u, y, z, v, a, b = vv(1800, 11)
    Z = W.Z
    hs = assumptions(W0, M, D0)
    start, moves, step = map(hyp, hs)
    lw, lu, ly, lz = map(hyp, [LT(w, W0), LT(u, M), LT(y, M), LT(z, M)])

    def value(t):
        return lambda y, u: stage(w, t, y, u)

    def inv(t):
        return IF(LE(t, D0), inverse(value(t), M))

    def pair0(t, total, same):
        a0, y0, z0 = vv(1790, 3)
        av = gen(a0, at(gen(u, intro(lu.f, total)), a0))
        uniq = intro_all([(u, M), (y, M), (z, M)], intros([stage(w, t, y, u), stage(w, t, z, u)], same))

        def rename(pr):
            return intro_all([(a0, M), (y0, M), (z0, M)], many(pr, *[(x, hyp(LT(x, M))) for x in [a0, y0, z0]]))
        return intro(LE(t, D0), pair(av, rename(uniq)))

    def exists(t):
        return Bex(V(1791), M, stage(w, t, V(1791), u))

    def init(y, l):
        return many(start, (w, lw), (y, l), (u, lu))
    base = use(proj(init(u, lu), 1), refl(u))
    yes = give(exists(Z), u, lu, base)

    def same0(y, l):
        return use(proj(init(y, l), 0), hyp(stage(w, Z, y, u)))
    begin = pair0(Z, yes, trans(same0(y, ly), flip(same0(z, lz))))
    more = hyp(LE(suc(t), D0))
    lt = lt_le(at(D.gt, t), more)
    prior, prior1 = split(use(hyp(inv(t)), weak_lt(lt)))
    av, one = split(many(moves, (w, lw), (t, lt)))

    def rule(y, l):
        return many(step, (w, lw), (t, lt), (y, l), (u, lu))

    def advance(lv, hit, ly, old):
        after = proj(rule(y, ly), 1)
        goal = -W.expr[after.f][1]
        label = use(after, give(goal, v, lv, pair(old, hit)))
        return give(exists(suc(t)), y, ly, label)
    new = get(inst(av, u, lu), v, lambda lv, hv: get(inst(prior, v, lv), y, lambda *ys: advance(lv, hv, *ys)))

    def pull(y, l):
        return use(proj(rule(y, l), 0), hyp(stage(w, suc(t), y, u)))

    def exact(la, first, lb, last):
        i, j = split(first)
        k, l = split(last)
        e = apply(many(one, (u, lu), (a, la), (b, lb)), j, l)
        return apply(many(prior1, (a, la), (y, ly), (z, lz)), i, rw(flip(e), lambda r: stage(w, t, z, r), k))
    same = get(pull(y, ly), a, lambda *xs: get(pull(z, lz), b, lambda *ys: exact(*xs, *ys)))
    update = pair0(suc(t), new, same)
    past = induction(t, inv(t), begin, update)
    return gens([W0, M, D0], intros(hs, intro_all([(w, W0)], use(at(past, D0), pa(15, D0)))))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
