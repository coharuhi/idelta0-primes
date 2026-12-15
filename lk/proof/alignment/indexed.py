"""Use the doubling list to index the seed tree by its levels."""
from aligned import *
import ranks


def open0(p, count):
    fs = []
    for _ in range(count):
        fs.append(-W.expr[p.f][1])
        p = use(p, hyp(fs[-1]))
    return fs, p


def cut_bex(f):
    return -W.expr[-W.expr[f][2]][2]


def tick(d, word, k):
    return read(word, k, d)


def prove():
    h, b, u, r, n, c = vv(2290, 6)
    word, L0 = vv(2296, 2)
    heights, k, x, y, d, a, s, v, t, f, g = vv(2360, 11)
    O, Z = W.O, W.Z
    base = [*T.frame, LE(L0, A.h), LT(word, A.K), LT(n, A.B), trace(word, L0, O, n)]
    jh, lw, ln, tape = map(hyp, base[4:])
    dn, lower, onto, apart, each = split(apply(at(reuse.copy('rankslots'), *A.pars, word, L0, n), *map(hyp, base)), 5)
    params = [h, b, u, r, n, c]
    under, full = open0(at(reuse.copy('aligned'), *params), 6)
    available, single, basecase, rootcase, step = split(use(full, dn), 5)
    start, ticks, final = split(tape, 3)
    small = hyp(LT(k, L0))
    lk = hyp(LE(k, L0))
    lx = hyp(LT(x, n))
    ly = hyp(LT(y, n))
    nk = lt_trans(lt_le(small, jh), at(D.gt, A.h))

    def graph0(d, x, v):
        raw = end(end(end(at(available, d, x).f)))
        return W.sub(cut_bex(raw), W.expr[raw][1], v)

    def tree(k, x, v):
        m = V(2358)
        return Bex(m, suc(n), AND(read(word, k, m), graph0(m, x, v)))

    def target(k, x):
        return Bex(v, suc(c), tree(k, x, v))

    def make(d, dd, ld, loc):
        def got(lv, p):
            return give(target(k, x), v, lv, give(tree(k, x, v), d, D.bounded_succ(ld), pair(loc, p)))
        return get(apply(at(available, d, x), dd, ld, lx), v, got)

    def first(lt):
        return get(inst(each, k, lt), d, lambda ld, p: make(d, proj(p, 0), weak_lt(ld), proj(p, 1)))

    def last0(e):
        return make(n, dn, pa(15, n), rw(flip(e), lambda i: read(word, i, n), final))
    total = gens([k, x], intros([lk.f, lx.f], with_le(lk, first, last0)))

    def tight(lt):
        return lt_le(lt, D.discard(n, A.B, ln))

    def resolve(k, lk, d, ld, g, x, v, source):
        def found(la, data):
            same = apply(many(T.single, (word, lw), (k, le_lt(le_le(lk, jh), at(D.gt, A.h))), (a, tight(la)), (d, ld)), proj(data, 0), g)
            return rw(same, lambda z: graph0(z, x, v), proj(data, 1))
        return get(source, a, found)

    def fixed(d, dd, ld, g):
        av = resolve(k, lk, d, ld, g, x, v, hyp(tree(k, x, v)))
        bv = resolve(k, lk, d, ld, g, x, t, hyp(tree(k, x, t)))
        return apply(at(single, d, x, v, t), proj(dd, 0), av, bv)

    def prior(lt):
        return get(inst(each, k, lt), d, lambda ld, p: fixed(d, proj(p, 0), lt_trans(ld, ln), proj(p, 1)))

    def end0(e):
        return fixed(n, dn, ln, rw(flip(e), lambda a: read(word, a, n), final))
    unique = gens([k, x, v, t], intros([lk.f, tree(k, x, v), tree(k, x, t)], with_le(lk, prior, end0)))
    bound = le_lt(use(pa(7, n), proj(dn, 0)), ln)
    base_value = resolve(Z, pa(5, L0), O, bound, start, x, v, hyp(tree(Z, x, v)))
    leaf = intro_all([(x, n)], gen(v, intro(tree(Z, x, v), use(at(inst(basecase, x, lx), v), base_value))))

    def root(lv, constant):
        at_top = resolve(L0, pa(15, L0), n, ln, final, x, t, hyp(tree(L0, x, t)))
        done = use(at(inst(constant, x, lx), t), at_top)
        all_ = intro_all([(x, n)], gen(t, intro(tree(L0, x, t), done)))
        return give(Bex(v, suc(c), all_.f), v, lv, all_)
    root0 = get(rootcase, v, root)
    ld = hyp(LT(d, n))
    rd = hyp(read(word, k, d))
    dd = proj(use(many(lower, (k, small), (d, lt_trans(ld, ln))), rd), 0)
    moved = hyp(change(n, d, x, y))

    def both(lf, lg, record):
        src, dest, e = split(record, 3)
        same = apply(many(T.single, (word, lw), (k, nk), (f, lf), (d, lt_trans(ld, ln))), src, rd)
        to = trans(e, lift(same, twice))
        next0 = rw(to, lambda v: read(word, suc(k), v), dest)
        next_step = resolve(suc(k), D.discard(k, L0, small), twice(d), L(to, lg), next0, x, s, hyp(tree(suc(k), x, s)))

        def this(x, v):
            return resolve(k, weak_lt(small), d, lt_trans(ld, ln), rd, x, v, hyp(tree(k, x, v)))
        return apply(at(step, d, x, y, v, t, s), dd, ld, lx, ly, moved, this(x, v), this(y, t), next_step)
    out = wrap_ex(inst(ticks, k, small), [f, g], both)
    sibling = gens([k, d, x, y, v, t, s], intros([small.f, ld.f, rd.f, lx.f, ly.f, moved.f, tree(k, x, v), tree(k, y, t), tree(suc(k), x, s)], out))
    return gens([*A.pars, *params, word, L0], intros([*base, *under], pack(dn, each, total, unique, leaf, root0, sibling)))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(prove())
