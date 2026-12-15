"""One arithmetic proof that interval prefix sums compose in blocks."""
from actual import *
import sums as S
from types import SimpleNamespace as Bag


def inrange(a, t, b):
    return both(le(a, t), lt(t, b))


def change(P, old, new, W0):
    return both(implies(P, eq(new, old + W0)), implies(not_(P), eq(new, old)))


def impossible(p, f):
    return intro(-p.f, absurd(p, hyp(-p.f), f))


def select(p, b):
    pos = proj(b, 0)
    return use(pos, p) if p.f == -W.expr[pos.f][1] else use(proj(b, 1), p)


def identity(s, t, z, wt):
    # The increment for [s,s+1) is the value at s when s<t.
    home = S.actual
    tab = register('singleton', 2)
    a, b = vs(1550, 2)
    v, w = vs(1570, 2)
    y = V(1560)

    def rel(args, v):
        x, u = args
        # The value is backed by an actual weight at x.
        return AND(IF(LT(x, u), wt.graph([x], v)), IF(LE(u, x), EQ(v, W.Z)))
    home.graphs[tab] = rel
    home.bounds[tab] = home.bounds[wt]
    test = LT(a, b)
    ex = at(home.totals[wt], a)
    target = Bex(y, home.B, rel([a, b], y))

    def yes(lv, rd):
        return give(target, v, lv, pair(intro(test, rd), otherwise(-test, EQ(v, W.Z))))
    no = give(target, W.Z, home.pos, pair(otherwise(test, wt.graph([a], W.Z)), intro(-test, refl(W.Z))))
    home.totals[tab] = gens([a, b], decide(test, get(ex, v, yes), no))

    def inputs(p):
        f = hyp(rel([a, b], p))
        return f, use(proj(f, 0), hyp(test)), use(proj(f, 1), hyp(-test))
    av, rv, zv = inputs(v)
    aw, rw0, zw = inputs(w)
    lv, lw = hyp(LT(v, home.B)), hyp(LT(w, home.B))
    hit = flip_table(wt, [a], v, w, (lv, rv), (lw, rw0))
    same = decide(test, hit, trans(zv, flip(zw)))
    home.unique[tab] = gens([a, b], intro_all([(v, home.B), (w, home.B)], intros([av.f, aw.f], same)))
    small = use(inst(at(home.limits[wt], a), v, lv), rv)
    bound = decide(test, small, left(flip(zv), pa(5, home.bounds[wt])))
    home.limits[tab] = gens([a, b], intro_all([(v, home.B)], intro(av.f, bound)))
    value = lambda a, b: tab(a, b)

    def start(e):
        return use(proj(e.proof(value(s, W.Z))[1], 1), pa(5, s))
    first = prove([s], eq(value(s, W.Z), W.Z), start)
    pred = inrange(s, t, add(s, W.O))
    prev, next_ = value(s, t), value(s, suc(t))

    def move(e):
        old, left_ = e.proof(prev)
        new, right_ = e.proof(next_)
        l, b = e.proof(wt(t))

        def equal(eq1):
            # s=t
            active = pair(same_le(eq1), L(eq1, at(D.gt, s)))
            low = use(proj(left_, 1), right(flip(eq1), pa(15, t)))
            got = use(proj(right_, 0), L(flip(eq1), at(D.gt, t)))
            proof = flip_table(wt, [t], e(next_), e(wt(t)), (new, rw(eq1, lambda z: wt.graph([z], e(next_)), got)), (l, b))
            eqn = combine(proof, flip(smooth.zero_l(e(wt(t)))),
                lift(flip(low), lambda z: add(z, e(wt(t)))))
            return answer(active, eqn)

        def answer(p, pr):
            cond = form(pred, e)
            if p.f == cond:
                return pair(intro(cond, pr), impossible(p, EQ(e(next_), e(prev))))
            assert p.f == -cond
            return pair(impossible(p, EQ(e(next_), add(e(prev), e(wt(t))))), intro(-cond, pr))

        def earlier(st):
            yes = use(proj(right_, 0), lt_trans(st, at(D.gt, t)))
            before = use(proj(left_, 0), st)
            comp = flip_table(wt, [s], e(next_), e(prev), (new, yes), (old, before))
            pred0 = hyp(form(pred, e))
            return answer(prove_by_contra(pred0.f, proj(pred0, 1), D.discard(s, t, st)), comp)

        def later(ts):
            after = use(proj(right_, 1), D.discard(t, s, ts))
            before = use(proj(left_, 1), weak_lt(ts))
            pred0 = hyp(form(pred, e))
            return answer(prove_by_contra(pred0.f, ts, proj(pred0, 0)), trans(after, flip(before)))
        return tri(s, t, earlier, equal, later)
    second = prove([s, t], change(pred, prev, next_, wt(t)), move)
    return Bag(read=value, width=W.O, zero=first, step=second)


def concatenate(s, t, i, wt, old, name):
    n = S.limits[i]
    z = W.Z
    L0 = old.width

    def end(k):
        return add(s, mul(k, L0))

    def pred(k):
        return inrange(s, t, end(k))
    A = Scan(name, i, [s, t], old.read(end(i), t))

    def part(k, v):
        return A(k, {t: v})

    def read(a, b):
        return A(n, {s: a, t: b})
    zero = prove([s, i], eq(old.read(end(i), z), z), lambda e: old.zero.use(e, {s: end(i)}))
    add_all = integrate(zero, i, [(A, {t: z})])
    initial = prove([s], eq(read(s, z), z), lambda e: as_eq(add_all.use(e), e(read(s, z)), z))

    def condition(k):
        return change(pred(k), part(k, t), part(k, suc(t)), wt(t))

    def assert_one(e, active, eqn, k):
        test = form(pred(k), e)
        v, w = e(part(k, t)), e(part(k, suc(t)))
        if active.f == test:
            return pair(intro(test, eqn), impossible(active, EQ(w, v)))
        assert active.f == -test
        return pair(impossible(active, EQ(w, add(v, e(wt(t))))), intro(-test, eqn))

    def start(e):
        l = A.zero.use(e, {t: suc(t)})
        r = A.zero.use(e)
        given0 = hyp(form(pred(z), e))
        end0 = combine(lift(combine(pa(12, z, L0), pa(9, L0)), lambda a: add(s, a)), pa(1, s))
        no = prove_by_contra(given0.f, H(end0, proj(given0, 1)), proj(given0, 0))
        return assert_one(e, no, trans(l, flip(r)), z)

    def step(e, oldlaw):
        c = end(i)
        new = suc(i)
        pred0 = form(pred(i), e)
        test = AND(LE(c, t), LT(t, add(c, L0)))
        val = old.step.use(e, {s: c})
        left0 = A.step.use(e, {t: suc(t)})
        right0 = A.step.use(e)
        link = combine(lift(distribute_right(i, W.O, L0), lambda v: add(s, v)),
                     lift(smooth.one_l(L0), lambda v: add(s, add(mul(i, L0), v))),
                     flip(pa(2, s, mul(i, L0), L0)))

        def finish(a, b, h):
            x = select(a, oldlaw)
            y = select(b, val)
            same = trans(left0, eqop(x, y, add))
            active = form(pred(new), e)
            goal = lift(right0, lambda z: add(z, e(wt(t)))) if h.f == active else right0
            eqn = trans(as_eq(same, e(part(new, suc(t))), D.data(goal)[1]), flip(goal))
            return assert_one(e, h, eqn, new)

        def before(lt):
            no = prove_by_contra(test, lt, proj(hyp(test), 0))

            def entering(le):
                win = pair(le, lt)
                hit = pair(le, H(flip(link), lt_le(lt, D.in_sum(c, L0))))
                return finish(win, no, hit)

            def absent(ts):
                first = prove_by_contra(pred0, ts, proj(hyp(pred0), 0))
                whole = form(pred(new), e)
                last = prove_by_contra(whole, ts, proj(hyp(whole), 0))
                return finish(first, no, last)
            return by_cases(LE(s, t), entering, absent)

        def after(le):
            no = prove_by_contra(pred0, proj(hyp(pred0), 1), le)

            def entering(less):
                hit = pair(le_le(D.in_sum(s, mul(i, L0)), le), H(flip(link), less))
                return finish(no, pair(le, less), hit)

            def absent(out):
                second = prove_by_contra(test, proj(hyp(test), 1), out)
                whole = form(pred(new), e)
                last = prove_by_contra(whole, H(link, proj(hyp(whole), 1)), out)
                return finish(no, second, last)
            return by_cases(LT(t, add(c, L0)), entering, absent)
        return by_cases(LT(t, c), before, after)
    rule = rolling([s, t], i, n, condition(i), start, step)
    return Bag(read=read, width=mul(n, L0), zero=initial, step=at_end(rule, i, n))


def build(depth):
    s, t, i, z = vs(530, 4)
    home = S.actual
    S.limits.update({s: None, t: None, i: home.H})
    wt = atom('bit', 1)
    old = identity(s, t, z, wt)
    for r in range(depth):
        old = concatenate(s, t, i, wt, old, 'length ' + str(r + 1))
    # Export an ordinary exact prefix recurrence at start zero.
    term = old.read(W.Z, t)
    upper = home.bounds[term.parts[0]]

    def step(e):
        lt = e.bound(t, old.width)
        hit = pair(pa(5, t), H(flip(smooth.zero_l(old.width)), lt))
        return use(proj(old.step.use(e, {s: W.Z}), 0), hit)
    total = home.totals[term.parts[0]]
    uniq = home.unique[term.parts[0]]
    cap = home.limits[term.parts[0]]

    def get_at(p):
        # Remove the final scan index. The singleton has just two arguments.
        return gens([s, t], at(p, *old.read(s, t).parts[1]))
    a = prove([], eq(old.read(W.Z, W.Z), W.Z), lambda e: old.zero.use(e, {s: W.Z}))
    S.limits[t] = old.width
    b = prove([t], eq(old.read(W.Z, suc(t)), term + wt(t)), step)
    out = pack(get_at(total), get_at(uniq), get_at(cap), old.zero.pr, old.step.pr, a.pr, b.pr)
    return close([], out)


if __name__ == '__main__':
    init(sys.argv[1])
    Actual(['bit'])
    W.finish(build(int(sys.argv[2])))
