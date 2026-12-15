"""A partial deterministic choice rule suffices. No induction on a formula coding a list of states."""
from tape_length import *


def determinate(K, J, L, x, F=selected):
    j, h, l, w, z = vv(4065, 5)
    return every([(j, J), (h, L), (l, K), (w, K), (z, K)], [F(j, h, x, l, w), F(j, h, x, l, z)], EQ(w, z))


def possible(K, J, L, x, F=selected):
    j, h, l, w = vv(4065, 4)
    return every([(j, J), (h, L), (l, K)], [], Bex(w, K, F(j, h, x, l, w)))


def divide0(pk, n, ln, a, r, callback):
    K = D.data(pk)[1]

    def case(la, lr, e):
        lo = le_le(D.factor(pk, a), D.under(K, n, pk, a, r, lr, e)[0])
        return callback(le_lt(lo, ln), lr, e)
    return wrap_ex(at(use(at(D.div, K), pk), n), [a, r], case)


def prove():
    K, J, L, x, j, i, p, h, g, u, v, s, l, w, z = vv(4070, 15)
    hs = laws0(K, J, L)
    pk, pl, unit, zero, total, grow, prev = data = list(map(hyp, hs))
    ext = apply(at(reuse.copy('extend_tape'), K, J, L, x), *data)
    length = at(reuse.copy('tape_length'), K, J, L, x)

    def tape(j, p, h):
        return tape0(K, J, L, j, p, h, x)

    def single(j):
        return every([(p, L), (h, L), (g, L)], [tape(j, p, h), tape(j, p, g)], EQ(h, g))

    def avail(j):
        return Ball(p, L, Bex(h, L, tape(j, p, h)))

    def wrap(j, proof):
        return intro_all([(p, L), (h, L), (g, L)], intros([tape(j, p, h), tape(j, p, g)], proof))

    def at0(h):
        return use(at(empty, h), hyp(tape(J, p, h)))
    first, empty, _ = split(apply(at(length, p), *data), 3)
    start = wrap(J, trans(at0(h), flip(at0(g))))
    lj, lp, lh, lg = map(hyp, [LT(j, J), LT(p, L), LT(h, L), LT(g, L)])
    rule = hyp(determinate(K, J, L, x))
    prior = hyp(single(suc(j)))

    def compare(ls, ll, ep):
        def read(h, lh, u, w, cb):
            def got(lu, lw, eh):
                pr = rw(ep, lambda a: tape(j, a, h), hyp(tape(j, p, h)))
                tag = rw(eh, lambda a: tape(j, ap(K, s, l), a), pr)
                before = use(proj(many(ext, (j, lj), (s, ls), (u, lu), (l, ll), (w, lw)), 1), tag)
                return cb(lu, lw, eh, *split(before))
            return divide0(pk, h, lh, u, w, got)

        def pair0(lu, lw, eh, t1, b1, lv, lz, eg, t2, b2):
            reduced = apply(many(prior, (s, ls), (u, lu), (v, lv)), t1, t2)
            tag = rw(flip(reduced), lambda a: selected(j, a, x, l, z), b2)
            symbol = apply(many(rule, (j, lj), (u, lu), (l, ll), (w, lw), (z, lz)), b1, tag)
            return combine(eh, lift(reduced, lambda a: ap(K, a, w)), lift(symbol, lambda a: ap(K, v, a)), flip(eg))
        return read(h, lh, u, w, lambda *ar: read(g, lg, v, z, lambda *bs: pair0(*ar, *bs)))
    step = intro_all([(j, J)], intro(prior.f, wrap(j, divide0(pk, p, lp, s, l, compare))))
    unique = backwards(J, j, i, single, start, step)
    # Optional existence under totality of the rule.
    exists = hyp(possible(K, J, L, x))
    init = intro_all([(p, L)], give(Bex(h, L, tape(J, p, h)), W.Z, pl, first))
    old = hyp(avail(suc(j)))
    bound = split(apply(at(length, p), *data), 3)[2]

    def next0(ls, ll, ep):
        def prefix(lu, earlier):
            def append0(lw, hit):
                nxt = apply(proj(many(ext, (j, lj), (s, ls), (u, lu), (l, ll), (w, lw)), 0), earlier, hit)
                num = ap(K, u, w)
                valid = rw(flip(ep), lambda a: tape(j, a, num), nxt)
                ln = apply(at(bound, j, num), lt_trans(lj, at(D.gt, J)), valid)
                return give(Bex(h, L, tape(j, p, h)), num, ln, valid)
            return get(many(exists, (j, lj), (u, lu), (l, ll)), w, append0)
        return get(inst(old, s, ls), u, prefix)
    down = intro_all([(j, J)], intro(old.f, intro_all([(p, L)], divide0(pk, p, lp, s, l, next0))))
    complete = backwards(J, j, i, avail, init, down)
    output = pair(intro(rule.f, unique), intro(exists.f, complete))
    return gens([K, J, L, x], intros(hs, output))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    smooth.Z, smooth.O = W.Z, W.O
    emit_lk.finish(sys.argv[1], prove())
