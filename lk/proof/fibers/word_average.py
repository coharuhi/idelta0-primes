"""Count sixteen copies of a marked word set, then read the same positions by first symbol."""
from affine_counts import *
import affine_counts as AC
from blocks_of_terms import choose_all


def num(k):
    t = W.Z
    for _ in range(k):
        t = suc(t)
    return t


def total(items):
    items = list(items)
    if not items:
        return W.Z
    y = items[0]
    for x in items[1:]:
        y = add(y, x)
    return y


def marked(t):
    return R(sums.address(151, [t]), W.Z)


def column(i):
    return lambda x: R(sums.address(152 + i, [x]), W.Z)


def tiled(t):
    u = V(735)
    return Bex(u, AC.N, AND(AF.rem(t, u), marked(u)))


def bidir(f, g):
    return AND(IF(f, g), IF(g, f))


def prove():
    n, Z, O, k = AC.N, AC.Z, AC.O, num(16)
    M = mul(k, n)
    big, small = bound(M), bound(n)
    pos = hyp(LT(Z, n))
    eq, adjust, derive = setup_normal()

    def balance(x, y, *es):
        return D.anti(derive(x, y, *[same_le(e) for e in es]), derive(y, x, *[same_le(flip(e)) for e in es]))

    def base(b):
        return mul(n, b)

    def loc(b, j):
        return add(base(b), j)
    E, F = Count(M, tiled), Count(n, marked)
    b, j, x, y, r, u, p, h, t, oldx, oldy = vv(710, 11)
    lx, ly, lr = hyp(LT(x, big)), hyp(LT(y, small)), hyp(LT(r, small))

    def tile(lb, lj):
        a = loc(b, j)

        def direct(lu, data):
            def rem(lp, raw):
                lo, hi = D.under(n, a, pos, b, j, lj, refl(a))
                lo1, hi1 = D.under(n, a, pos, p, u, lu, raw)
                same = D.compare(pos, b, p, lo, hi, lo1, hi1)
                val = cancel_left(rw(flip(same), lambda q: EQ(a, loc(q, u)), raw), j, u)
                return rw(flip(val), marked, proj(data, 1))
            return get(proj(data, 0), p, rem)
        left = intro(tiled(a), get(hyp(tiled(a)), u, direct))
        lp = D.bounded_succ(le_le(D.factor(pos, b), D.in_sum(base(b), j)))
        witness = give(AF.rem(a, j), b, lp, refl(a))
        back = intro(marked(j), give(tiled(a), j, lj, pair(witness, hyp(marked(j)))))
        return pair(left, back)

    def copies():
        def outer(i):
            return IF(LE(i, k), every([(x, big)], [E.val(base(i), x)], EQ(x, mul(i, r))))
        z = hyp(E.val(base(Z), x))
        init = use(inst(E.zero, x, lx), rw(pa(9, n), lambda a: E.val(a, x), z))
        begin = intro(LE(Z, k), intro_all([(x, big)], intro(z.f, trans(init, eq(Z, mul(Z, r))))))
        step = hyp(LE(suc(b), k))
        lb = lt_le(at(D.gt, b), step)
        prev = use(hyp(outer(b)), weak_lt(lb))

        def rhs(y):
            return add(mul(b, r), y)

        def inner(i):
            return IF(LE(i, n), every([(x, big), (y, small)], [E.val(loc(b, i), x), F.val(i, y)], EQ(x, rhs(y))))
        z = hyp(E.val(loc(b, Z), x))
        st = use(inst(prev, x, lx), rw(pa(1, base(b)), lambda i: E.val(i, x), z))
        st = combine(st, flip(pa(1, mul(b, r))), lift(flip(F.initial(y)), rhs))
        start = intro(LE(Z, n), intro_all([(x, big), (y, small)], intros([z.f, F.val(Z, y)], st)))
        more = hyp(LE(suc(j), n))
        lj = lt_le(at(D.gt, j), more)
        low, high = D.under(n, loc(b, j), pos, b, j, lj, refl(loc(b, j)))
        li = lt_le(high, right(pa(12, n, k), D.times_l(pos, step)))
        rule = tile(lb, lj)
        old = use(hyp(inner(j)), weak_lt(lj))

        def advance(lu, hu, lv, hv):
            st = apply(many(old, (oldx, lu), (oldy, lv)), hu, hv)

            def choice(flag):
                one = flag.f == marked(j)
                hit = use(proj(rule, 1), flag) if one else prove_by_contra(tiled(loc(b, j)), use(proj(rule, 0), hyp(tiled(loc(b, j)))), flag)
                a = E.step(loc(b, j), li, x, oldx, lu, hit)
                a = cut(rw(flip(pa(2, base(b), j, O)), lambda t: E.val(t, x), hyp(E.val(loc(b, suc(j)), x))), a)
                e = F.step(j, lj, y, oldy, lv, flag)
                return combine(a, lift(st, lambda v: add(v, O if one else Z)), pa(2, mul(b, r), oldy, O if one else Z), lift(flip(e), rhs))
            return cut(hu, cut(hv, by_cases(marked(j), choice, choice)))
        pr = get(at(E.exists, loc(b, j)), oldx, lambda *ar: get(at(F.exists, j), oldy, lambda *bs: advance(*ar, *bs)))
        nxt = intro(more.f, intro_all([(x, big), (y, small)], intros([E.val(loc(b, suc(j)), x), F.val(suc(j), y)], pr)))
        end = use(at(induction(j, inner(j), start, nxt), n), pa(15, n))
        raw = rw(D.succmul(n, b), lambda a: E.val(a, x), hyp(E.val(base(suc(b)), x)))
        final = apply(many(end, (x, lx), (r, lr)), raw, hyp(F.val(n, r)))
        rise = intro(step.f, intro_all([(x, big)], intro(E.val(base(suc(b)), x), trans(final, eq(rhs(r), mul(suc(b), r))))))
        last = use(at(induction(b, outer(b), begin, rise), k), pa(15, k))
        le = use(inst(last, x, lx), rw(pa(12, k, n), lambda a: E.val(a, x), hyp(E.val(M, x))))
        return intro_all([(x, big), (r, small)], intros([E.val(M, x), F.val(n, r)], le))
    repeated = copies()
    print("tiles", W.proofs, flush=True)
    lanes = [Count(n, column(i)) for i in range(16)]
    syms = vv(760, 16)
    prev = vv(780, 16)
    cells = vv(800, 16)
    limits = [(x, big)] + [(s, small) for s in syms]
    above = list(map(lambda s: hyp(LT(s, small)), syms))

    def head(j):
        return mul(k, j)

    def slot(j, i):
        return add(head(j), num(i))
    links = [Ball(j, n, bidir(tiled(slot(j, i)), column(i)(j))) for i in range(16)]

    def data(j):
        return [E.val(head(j), x)] + [row.val(j, s) for s, row in zip(syms, lanes)]

    def invariant(j):
        return IF(LE(j, n), every(limits, data(j), EQ(x, total(syms))))
    first = rw(pa(9, k), lambda a: E.val(a, x), hyp(data(Z)[0]))
    zero = use(inst(E.zero, x, lx), first)
    zeros = [flip(row.initial(s)) for row, s in zip(lanes, syms)]
    init = balance(x, total(syms), zero, *zeros)
    begin = intro(LE(Z, n), intro_all(limits, intros(data(Z), init)))
    step = hyp(LE(suc(j), n))
    lj = lt_le(at(D.gt, j), step)
    old = use(hyp(invariant(j)), weak_lt(lj))
    prepared = [(s, at(row.exists, j)) for row, s in zip(lanes, prev)] + [(s, at(E.exists, slot(j, i))) for i, s in enumerate(cells)]

    def advance(bounds, values):
        back = rw(pa(1, head(j)), lambda a: E.val(a, cells[0]), values[16])
        prior = apply(many(old, (cells[0], bounds[16]), *zip(prev, bounds[:16])), back, *values[:16])
        steps = []
        for i in range(16):
            var = slot(j, i)
            bound0 = adjust(D.in_sum(suc(var), num(15 - i)), suc(var), head(suc(j)))
            li = lt_le(at(D.gt, var), le_le(bound0, P.scale(k, step)))
            rule = inst(hyp(links[i]), j, lj)
            nxt = cells[i + 1] if i < 15 else x
            ln = bounds[17 + i] if i < 15 else lx
            raw = values[17 + i] if i < 15 else hyp(E.val(head(suc(j)), x))
            start = slot(j, i + 1) if i < 15 else head(suc(j))
            entry = rw(eq(start, suc(var)), lambda a: E.val(a, nxt), raw)

            def choice(flag):
                one = flag.f == column(i)(j)
                hit = use(proj(rule, 1), flag) if one else prove_by_contra(tiled(var), use(proj(rule, 0), hyp(tiled(var))), flag)
                t = many(E.succ, (var, li), (nxt, ln), (cells[i], bounds[16 + i]), (O if one else Z, at(D.gt if one else D.zgt, O)))
                a = apply(t, entry, values[16 + i], make0(tiled, var, hit))
                row = lanes[i]
                e = row.step(j, lj, syms[i], prev[i], bounds[i], flag)
                return balance(add(nxt, prev[i]), add(cells[i], syms[i]), a, flip(e))
            steps.append(by_cases(column(i)(j), choice, choice))
        result = balance(x, total(syms), prior, *steps)
        for h in values:
            result = cut(h, result)
        return result
    update = choose_all(prepared, advance)
    print("lanes", W.proofs, flush=True)
    nxt = intro(step.f, intro_all(limits, intros(data(suc(j)), update)))
    last = use(at(induction(j, invariant(j), begin, nxt), n), pa(15, n))

    def end(lx, hx):
        value = apply(many(repeated, (x, lx), (r, lr)), hx, hyp(F.val(n, r)))
        cols = apply(many(last, (x, lx), *zip(syms, above)), hx, *map(hyp, data(n)[1:]))
        return trans(flip(value), cols)
    result = get(at(E.exists, M), x, end)
    ans = intro_all([(r, small), *limits[1:]], intros([F.val(n, r), *data(n)[1:]], result))
    outputs = [at(col.exists, n) for col in [F, *lanes]]
    return gens([*AC.frm, n], intros([*frame0([M, n]), pos.f, *links], pack(*outputs, ans)))


if __name__ == '__main__':
    setup_state(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
