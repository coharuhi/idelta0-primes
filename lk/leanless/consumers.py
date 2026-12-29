"""Three downstream arguments, adapted from proof/alignment/{aligned,indexed}
and proof/passes/valued. Use the realized graph and its table address. The
word storing the powers of two is allowed an independent arithmetic tape.
"""
from common import *
import reuse, polynomial as P
from leanless.tiny import vs as vv, many


def dy(x):
    a,c,k=vv(240,3)
    even=Bex(k,suc(a),EQ(twice(k),a))
    return AND(LT(W.Z,x),Ball(a,suc(x),Ball(c,suc(x),
            chain(EQ(mul(a,c),x),LT(W.O,a),even))))


def zero_l(x):
    return trans(pa(3,W.Z,x),pa(1,x))


def change(n,d,x,y):
    j=V(2450)
    return Ball(j,n,IF(dy(j),iff(bit(j,y),-iff(bit(j,x),EQ(j,d)))))


def iff(a, b):
    return AND(IF(a, b), IF(b, a))


def interval(t, p, x):
    return AND(LE(mul(t, p), x), LT(x, mul(t, suc(p))))


def low(k, p, x):
    return LT(x, add(mul(twice(k), p), k))


def bit(k, x):
    p = V(3832)
    return Bex(p, suc(x), AND(interval(twice(k), p, x), -low(k, p, x)))


def item(n, d, x, l):
    v = V(2356)
    return Bex(v, suc(x), conj(EQ(l, mul(d, v)), LE(l, x), LT(x, add(l, d))))


def point(n, d, q, x, l, px, lo, hi, eq):
    low = le_le(D.factor(px, q), left(eq, lo))
    return give(item(n, d, x, l), q, D.bounded_succ(low), pack(eq, lo, hi))


def end(f):
    return W.expr[f][2]


def body(f):
    return -end(-end(f))


def prepare(source, n, c):
    total, uniq, leaves, join = split(source, 5)[:4]
    start, wide, m = vv(2390, 3)
    raw = end(end(at(total, start, wide).f))
    v0 = W.expr[raw][1]
    core = body(raw)

    def rate(l, d, v):
        return W.sub(W.sub(W.sub(core, start, l), wide, d), v0, v)

    def avg(d, x, v):
        h = V(2357)
        return Bex(h, n, AND(item(n, d, x, h), rate(h, d, v)))
    return (total, uniq, leaves, join), rate, avg


def aligned(source,n,c,query):
    d, x, y, v, w, s, l, k = vv(2380, 8)
    Z, O = W.Z, W.O
    (total, uniq, leaves, join), rate, avg = prepare(source, n, c)
    dn, dd = hyp(dy(n)), hyp(dy(d))
    pd = proj(dd, 0)
    lx, ly = hyp(LT(x, n)), hyp(LT(y, n))
    ld = hyp(LE(d, n))
    blocks, one, special = split(use(at(reuse.copy('alignment/blocks_at'), n), dn), 3)

    def provide(ll, loc):
        lim, cell = split(loc)

        def give0(lv, g):
            return give(Bex(v, suc(c), avg(d, x, v)), v, lv, give(avg(d, x, v), l, ll, pair(cell, g)))
        return get(apply(at(total, l, d), pd, lim), v, give0)
    available = gens([d, x], intros([dd.f, ld.f, lx.f], get(apply(at(blocks, d, x), dd, ld, lx), l, provide)))

    def show_rate(d, x, k, v, pd, found, g):
        def read(ll, data):
            loc, f = split(data)
            same = apply(at(one, d, x, l, k), pd, loc, found)
            return rw(same, lambda a: rate(a, d, v), f)
        return get(g, l, read)

    def unique(ll, data):
        loc, f = split(data)
        g = show_rate(d, x, k, w, hyp(pd.f), loc, hyp(avg(d, x, w)))
        return apply(at(uniq, k, d, v, w), hyp(pd.f), f, g)
    single = gens([d, x, v, w], intros([pd.f, avg(d, x, v), avg(d, x, w)], get(hyp(avg(d, x, v)), k, unique)))
    unit, large = split(inst(special, x, lx))
    leaf = inst(leaves, x, lx)
    g = show_rate(O, x, x, v, pa(6), unit, hyp(avg(O, x, v)))

    def evaluate(i, t):
        a, b = split(leaf)
        flag = query(x) if i else -query(x)
        truth = use(a if i else b, hyp(flag))
        return intro(flag, apply(at(uniq, x, O, v, t), pa(6), g, truth))
    basecase = intro_all([(x, n)], gen(v, intro(avg(O, x, v), pair(evaluate(True, c), evaluate(False, Z)))))
    pn = proj(dn, 0)
    g = show_rate(n, x, Z, v, pn, large, hyp(avg(n, x, v)))

    def root(lw, f):
        same = apply(at(uniq, Z, n, v, w), pn, g, f)
        clause = intro_all([(x, n)], gen(v, intro(avg(n, x, v), same)))
        target = Bex(w, suc(c), clause.f)
        return give(target, w, lw, clause)
    rootcase = get(apply(at(total, Z, n), pn, same_le(zero_l(n))), w, root)
    flipbit = hyp(change(n, d, x, y))
    small = hyp(LT(d, n))
    side = apply(at(reuse.copy('slots/halves'), n, d, x, y), dn, dd, small, lx, ly, flipbit)

    def adjacent(lk, data):
        upper, both = split(data)
        high = show_rate(twice(d), x, k, s, twice_pos(pd), proj(upper, 1), hyp(avg(twice(d), x, s)))

        def left_first(rev):
            a, b, t, u = (y, x, w, v) if rev else (x, y, v, w)
            loc = hyp(AND(item(n, d, a, k), item(n, d, b, add(k, d))))
            lo = show_rate(d, a, k, t, pd, proj(loc, 0), hyp(avg(d, a, t)))
            hi = show_rate(d, b, add(k, d), u, pd, proj(loc, 1), hyp(avg(d, b, u)))
            out = apply(at(join, k, d, t, u, s), pd, lo, hi, high)
            if not rev:
                return out
            l0, h0 = split(out)
            return pair(P.adjust(l0, twice(s), add(add(v, w), twice(O))), P.adjust(h0, add(v, w), add(twice(s), twice(O))))
        return cases(both, left_first(False), left_first(True))
    step = gens([d, x, y, v, w, s], intros([dd.f, small.f, lx.f, ly.f, flipbit.f, avg(d, x, v), avg(d, y, w), avg(twice(d), x, s)], get(side, k, adjacent)))
    return intro(dn.f, pack(available, single, basecase, rootcase, step))


def open0(p, count):
    fs = []
    for _ in range(count):
        fs.append(-W.expr[p.f][1])
        p = use(p, hyp(fs[-1]))
    return fs, p


def cut_bex(f):
    return -W.expr[-W.expr[f][2]][2]


def indexed(full,n,c,pars,read,uni):
    height, width, _, _=pars
    word, L0 = vv(2296, 2)
    heights, k, x, y, d, a, s, v, t, f, g = vv(2360, 11)
    O, Z = W.O, W.Z
    rank=at(reuse.copy('panels/rankslots'), *pars, word, L0, n)
    base, facts = open0(rank, 8)
    jh, lw, ln, tape = map(hyp, base[4:])
    dn, lower, onto, apart, each = split(facts, 5)
    available, single, basecase, rootcase, step = split(use(full, dn), 5)
    start, ticks, final = split(tape, 3)
    small = hyp(LT(k, L0))
    lk = hyp(LE(k, L0))
    lx = hyp(LT(x, n))
    ly = hyp(LT(y, n))
    nk = lt_trans(lt_le(small, jh), at(D.gt, height))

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
        return lt_le(lt, D.discard(n, width, ln))

    def resolve(k, lk, d, ld, g, x, v, source):
        def found(la, data):
            same = apply(many(uni, (word, lw), (k, le_lt(le_le(lk, jh), at(D.gt, height))), (a, tight(la)), (d, ld)), proj(data, 0), g)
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
        same = apply(many(uni, (word, lw), (k, nk), (f, lf), (d, lt_trans(ld, ln))), src, rd)
        to = trans(e, lift(same, twice))
        next0 = rw(to, lambda v: read(word, suc(k), v), dest)
        next_step = resolve(suc(k), D.discard(k, L0, small), twice(d), L(to, lg), next0, x, s, hyp(tree(suc(k), x, s)))

        def this(x, v):
            return resolve(k, weak_lt(small), d, lt_trans(ld, ln), rd, x, v, hyp(tree(k, x, v)))
        return apply(at(step, d, x, y, v, t, s), dd, ld, lx, ly, moved, this(x, v), this(y, t), next_step)
    out = wrap_ex(inst(ticks, k, small), [f, g], both)
    sibling = gens([k, d, x, y, v, t, s], intros([small.f, ld.f, rd.f, lx.f, ly.f, moved.f, tree(k, x, v), tree(k, y, t), tree(suc(k), x, s)], out))
    return gens([*pars, word, L0], intros(base, pack(dn, each, total, unique, leaf, root0, sibling)))


def valued(proof,n,c,pars,read):
    word, L0=vv(2296,2)
    x, t = V(2362), V(2368)
    p, v = vv(3160, 2)
    d, l = V(2358), V(2357)
    Z, O = W.Z, W.O
    pn = hyp(LT(Z, n))
    total, uniq, _, _, constants = split(proof, 5)

    def rate(l, d, v):
        raw = end(end(at(total, l, d).f))
        return W.sub(cut_bex(raw), W.expr[raw][1], v)
    observed = apply(at(total, Z, n), pn, same_le(zero_l(n)))

    def claim(x, t):
        aligned = Bex(l, n, AND(item(n, d, x, l), rate(l, d, t)))
        return Bex(d, suc(n), AND(read(word, L0, d), aligned))
    root = hyp(Ball(x, n, W.A(t, IF(claim(x, t), EQ(t, p)))))
    full = hyp(read(word, L0, n))

    def found(lv, data):
        location0 = point(n, n, Z, Z, Z, pn, pa(15, Z), H(flip(zero_l(n)), pn), flip(pa(9, n)))
        pair0 = Bex(l, n, AND(item(n, n, Z, l), rate(l, n, v)))
        block = give(pair0, Z, pn, pair(location0, data))
        evidence = give(claim(Z, v), n, at(D.gt, n), pair(full, block))
        e = use(at(inst(root, Z, pn), v), evidence)
        return rw(e, lambda a: rate(Z, n, a), data)
    price = gens([word, L0, p], intros([full.f, root.f], get(observed, v, found)))
    single = gens([p, v], intros([rate(Z, n, p), rate(Z, n, v)], apply(at(uniq, Z, n, p, v), pn, hyp(rate(Z, n, p)), hyp(rate(Z, n, v)))))
    return gens(pars,intro(pn.f,pack(observed,single,price,constants)))


def consumers(source,n,c,M,A):
    pars=vv(2480,4)
    _,tape=open0(at(reuse.copy('curves/tape'), *pars),4)
    _,_,uni,total=split(tape,4)
    core=total.f
    for _ in range(2):
        core=W.expr[-core][2]
        core=W.expr[-core][2]
    core=cut_bex(core)
    def read(w,i,v):
        return W.sub(W.sub(W.sub(core,V(8),w),V(9),i),V(5),v)
    def query(x):return R(x,suc(add(M,A)))
    block=aligned(source,n,c,query)
    print('aligned',W.total_lines,len(W.expr),flush=True)
    tape_tree=indexed(block,n,c,pars,read,uni)
    print('indexed',W.total_lines,len(W.expr),flush=True)
    price=valued(source,n,c,pars,read)
    print('valued',W.total_lines,len(W.expr),flush=True)
    return pack(source,block,tape_tree,price)
