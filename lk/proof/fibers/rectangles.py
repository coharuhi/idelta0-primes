"""Count a short square by rows. Inactive rows are empty. All active rows have the same size."""
from affine_counts import *
import affine_counts as AC


def grid(x):
    return R(sums.address(148, [x]), W.Z)


def active(b):
    return R(sums.address(149, [b]), W.Z)


def cell(b, a):
    return R(sums.address(150, [b, a]), W.Z)


def iff0(f, g):
    return AND(IF(f, g), IF(g, f))


def prove():
    n, sq, Z, O = AC.N, AC.P0, AC.Z, AC.O
    eq, _, derive = setup_normal()
    k, b, j, x, y, r, t, w, z, oldx, oldy = vv(620, 11)
    pos = hyp(LT(Z, n))
    X, Y, G = Count(sq, grid), Count(n, lambda a: cell(b, a)), Count(n, active)
    small = bound(n)
    big = bound(sq)
    base = lambda b: mul(n, b)
    addr = lambda b, j: add(base(b), j)
    shape = hyp(every([(b, n), (j, n)], [], iff0(grid(addr(b, j)), AND(active(b), cell(b, j)))))
    size = hyp(every([(b, n), (y, small)], [active(b), Y.val(n, y)], EQ(y, k)))

    def target(i):
        return every([(x, big), (r, small)], [X.val(base(i), x), G.val(i, r)], EQ(x, mul(k, r)))

    def inv(i):
        return IF(LE(i, n), target(i))
    lx, ly, lr = hyp(LT(x, big)), hyp(LT(y, small)), hyp(LT(r, small))
    hx = hyp(X.val(base(Z), x))
    zero = use(inst(X.zero, x, lx), rw(pa(9, n), lambda i: X.val(i, x), hx))
    init = combine(zero, flip(pa(9, k)), lift(flip(G.initial(r)), lambda t: mul(k, t)))
    start = intro(LE(Z, n), intro_all([(x, big), (r, small)], intros([hx.f, G.val(Z, r)], init)))
    next0 = hyp(LE(suc(b), n))
    lb = lt_le(at(D.gt, b), next0)
    outer = use(hyp(inv(b)), weak_lt(lb))

    def row(lt, prior):
        def branch(flag):
            bit = flag.f == active(b)

            def rhs(y):
                return add(mul(k, t), y) if bit else mul(k, t)

            def inner(i):
                return IF(LE(i, n), every([(x, big), (y, small)], [X.val(addr(b, i), x), Y.val(i, y)], EQ(x, rhs(y))))
            zero = hyp(X.val(addr(b, Z), x))
            st = apply(many(outer, (x, lx), (t, lt)), rw(pa(1, base(b)), lambda i: X.val(i, x), zero), prior)
            if bit:
                st = combine(st, flip(pa(1, mul(k, t))), lift(flip(Y.initial(y)), lambda v: add(mul(k, t), v)))
            init = intro(LE(Z, n), intro_all([(x, big), (y, small)], intros([zero.f, Y.val(Z, y)], st)))
            more = hyp(LE(suc(j), n))
            lj = lt_le(at(D.gt, j), more)
            iw = addr(b, j)
            law = many(shape, (b, lb), (j, lj))
            low, high = D.under(n, iw, pos, b, j, lj, refl(iw))
            li = lt_le(high, D.times_l(pos, next0))
            old = use(hyp(inner(j)), weak_lt(lj))

            def update(lu, hu, lv, hv):
                st = apply(many(old, (oldx, lu), (oldy, lv)), hu, hv)

                def choose(q):
                    yes = q.f == cell(b, j)
                    if bit and yes:
                        hit = use(proj(law, 1), pair(flag, q))
                    else:
                        inc = proj(use(proj(law, 0), hyp(grid(iw))), 1 if bit else 0)
                        hit = prove_by_contra(grid(iw), inc, q if bit else flag)
                    a = X.step(iw, li, x, oldx, lu, hit)
                    prefix = rw(flip(pa(2, base(b), j, O)), lambda p: X.val(p, x), hyp(X.val(addr(b, suc(j)), x)))
                    a = cut(prefix, a)
                    a = trans(a, lift(st, lambda v: add(v, O if bit and yes else Z)))
                    if bit:
                        e = Y.step(j, lj, y, oldy, lv, q)
                        a = combine(a, pa(2, mul(k, t), oldy, O if yes else Z), lift(flip(e), rhs))
                    else:
                        a = trans(a, pa(1, mul(k, t)))
                    return a
                return cut(hu, cut(hv, by_cases(cell(b, j), choose, choose)))
            pr = get(at(X.exists, iw), oldx, lambda *ar: get(at(Y.exists, j), oldy, lambda *bs: update(*ar, *bs)))
            step = intro(more.f, intro_all([(x, big), (y, small)], intros([X.val(addr(b, suc(j)), x), Y.val(suc(j), y)], pr)))
            end = use(at(induction(j, inner(j), init, step), n), pa(15, n))

            def finish(ly, hit):
                pack0 = rw(D.succmul(n, b), lambda g: X.val(g, x), hyp(X.val(base(suc(b)), x)))
                p = apply(many(end, (x, lx), (y, ly)), pack0, hit)
                if bit:
                    same = apply(many(size, (b, lb), (y, ly)), flag, hit)
                    p = combine(p, lift(same, rhs), flip(D.succmul(k, t)))
                else:
                    p = trans(p, lift(flip(pa(1, t)), lambda v: mul(k, v)))
                return trans(p, lift(flip(G.step(b, lb, r, t, lt, flag)), lambda v: mul(k, v)))
            return get(at(Y.exists, n), y, finish)
        return cut(prior, by_cases(active(b), branch, branch))
    proof = get(at(G.exists, b), t, row)
    step = intro(next0.f, intro_all([(x, big), (r, small)], intros([X.val(base(suc(b)), x), G.val(suc(b), r)], proof)))
    end = use(at(induction(b, inv(b), start, step), n), pa(15, n))
    outputs = pack(at(X.exists, sq), at(G.exists, n), end)
    return gens([*AC.frm, n, k], intros([*frame0([sq, n]), pos.f, shape.f, size.f], outputs))


if __name__ == '__main__':
    setup_state(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
