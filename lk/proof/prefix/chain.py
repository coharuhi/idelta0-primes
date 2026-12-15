"""Produce the seed, growth and terminal cuts for an interval proof chain."""
from common_anchor import *
from iterate import rename_start


def init_chain(path):
    init(path)
    global H, B, U, m, K, L, A, N, params, s, t, v, w, oldparams
    H, B, U, m, K = params = [V(480), V(500), V(481), V(482), V(534)]
    L, A, N = vs(535, 3)
    s, t = vs(530, 2)
    v, w = vs(1570, 2)
    oldparams = []


def cell(xs, v):
    return R(address(1, xs), v)


def prev(s, t, v):
    return cell([*params, s, t], v)


def wt(t, v):
    return R(address(0, [t]), v)


def strip(src, n):
    ps = []
    for _ in range(n):
        h = -W.expr[src.f][1]
        ps.append(h)
        src = use(src, hyp(h))
    return ps, src


def clean(a, b):
    # Erase unused field predicates in the imported tape material. In the
    # resulting certificates EVERY R atom has one of two rigid forms.
    try:
        key, xs = parts(a)
    except (ValueError, AssertionError, IndexError):
        return EQ(a, b)
    if key == 0:
        assert len(xs) == 1
        return wt(*xs, b)
    assert key == 1 and len(xs) == 2
    return prev(*xs, b)


def seed():
    common0, pr = strip(at(expand.copy('base', clean), *params), 8)
    return gens(params, intros([*common0, LT(W.Z, H), LT(K, B)], pr))


def grow():
    common0, p = strip(at(expand.copy('step', clean), *params, L, A), 8)
    ps, p = strip(p, 5)
    rule = IF(LT(A, B), conj(*ps))
    pos = hyp(LT(W.Z, H))
    higher = hyp(LT(mul(H, A), B))
    smaller = le_lt(D.factor(pos, A), higher)
    lower = split(use(hyp(rule), smaller), 5)
    alias, inputs = rename_start(lower, prev, B, V(3800))

    def inject(x, r):
        atom = clean(x, r)
        if W.expr[atom][0] == '=':
            return atom
        key, xs = parts(x)
        if key == 0:
            return atom
        return alias(*xs, r)
    q = at(expand.copy('step', inject), *params, L, A)
    out = apply(q, *map(hyp, common0), *inputs, pa(15, H), higher)
    return gens([*params, L, A], intros([*common0, pos.f, rule, higher.f], out))


def end0():
    # The terminal translation will use the same common and interval clauses.
    common0, p = strip(at(expand.copy('step', clean), *params, L, A), 8)
    ps, p = strip(p, 5)
    info = IF(LT(A, B), conj(*ps))
    return common0, info


def bind_cutoff(pr):
    # Capture the cutoff with one bounded equality. All uses of the long
    # formula below it can share the same syntactic argument.
    z = W.Z
    e = V(3820)

    def f(x, y):
        return clamp(LT(x, suc(N)), y, prev(z, x, y))

    def g(x, y):
        return Bex(e, suc(x), AND(EQ(e, x), f(e, y)))

    def turn(x, y):
        return get(hyp(g(x, y)), V(3821), lambda l, r: rw(proj(r, 0), lambda j: f(j, y), proj(r, 1)))
    old, upper, single, initial, delta = split(pr, 5)
    u = V(1550)
    h0 = V(1560)

    def got(l, p):
        return give(Bex(h0, B, g(u, h0)), v, l, give(g(u, v), u, at(D.gt, u), pair(refl(u), p)))
    total = gen(u, get(at(old, u), v, got))

    def wrap(p, args):
        for x, y in args:
            value = hyp(wt(t, y)) if x is None else turn(x, y)
            p = use(inst(p, y, hyp(LT(y, B))), value)
        for x, y in reversed(args):
            formula = wt(t, y) if x is None else g(x, y)
            p = gen(y, intros([LT(y, B), formula], p))
        return p
    cap = gen(u, wrap(at(upper, u), [(u, v)]))
    raw = apply(many(at(single, u), (v, hyp(LT(v, B))), (w, hyp(LT(w, B)))), turn(u, v), turn(u, w))
    unique = gen(u, intro_all([(v, B), (w, B)], intros([g(u, v), g(u, w)], raw)))
    a, b, c = vs(2600, 3)
    zero = wrap(initial, [(z, a)])
    lt = hyp(LT(t, N))
    step = intro_all([(t, N)], wrap(inst(delta, t, lt), [(suc(t), a), (t, b), (None, c)]))
    return pack(total, cap, unique, zero, step)


def clip():
    common0, info = end0()
    ok = hyp(LT(A, B))
    fit = hyp(LE(N, L))
    tot, lim, uniq, initial, delta = split(use(hyp(info), ok), 5)
    z = W.Z
    a, b, c = vs(2600, 3)

    def base(u, r):
        return prev(z, u, r)

    def active(u):
        return LT(u, suc(N))

    def graph(u, r):
        return clamp(active(u), r, base(u, r))

    def from0(w, l, f):
        return use(inst(at(initial, z), w, l), f)

    def advance(lt0, x, y, g, lx, ly, lg, px, py, pg):
        q = at(delta, z, t)
        for o, lo, p in [(x, lx, px), (y, ly, py), (g, lg, pg)]:
            q = use(inst(q, o, lo), p)
        hit = pair(pa(5, t), D.H(flip(trans(pa(3, z, L), pa(1, L))), lt_le(lt0, fit)))
        return use(proj(q, 0), hit)

    def cond(u):
        return IF(active(u), Ball(v, B, IF(base(u, v), LE(v, mul(u, K)))))
    lv, lw = hyp(LT(v, B)), hyp(LT(w, B))
    start = from0(v, lv, hyp(base(z, v)))
    zero = intro(active(z), intro_all([(v, B)], intro(base(z, v), left(flip(start), pa(5, mul(z, K))))))
    inc = hyp(active(suc(t)))
    lt0 = use(at(D.pred, t, N), inc)
    old = use(hyp(cond(t)), lt_trans(lt0, at(D.gt, N)))
    next_ = hyp(base(suc(t), v))

    def add_step(lw, prev0):
        early = use(inst(old, w, lw), prev0)

        def got(lg, pg):
            g = V(1717)
            high = use(inst(at(hyp(common0[6]), t), g, lg), pg)
            same = advance(lt0, v, w, g, lv, lw, lg, next_, prev0, pg)
            total = plus_bounds(early, high)
            return left(flip(same), P.adjust(total, add(w, g), mul(suc(t), K)))
        return get(at(hyp(common0[5]), t), V(1717), got)
    value = get(at(tot, z, t), w, add_step)
    step = intro(inc.f, intro_all([(v, B)], intro(next_.f, value)))
    cap = induction(t, cond(t), zero, step)
    # Truncate beyond N, even if the actual block extends farther.
    u = V(1550)
    x = V(1560)
    goal = Bex(x, B, graph(u, x))
    guard = active(u)
    yes = get(at(tot, z, u), v, lambda l, p: give(goal, v, l, pair(intro(guard, p), otherwise(-guard, EQ(v, z)))))
    no = give(goal, z, proj(hyp(common0[2]), 0), pair(otherwise(guard, base(u, z)), intro(-guard, refl(z))))
    existence = gen(u, decide(guard, yes, no))
    p, r = hyp(graph(u, v)), hyp(graph(u, w))

    def kept(p):
        return use(proj(p, 0), hyp(guard))

    def gone(p):
        return use(proj(p, 1), hyp(-guard))
    one = apply(many(at(uniq, z, u), (v, lv), (w, lw)), kept(p), kept(r))
    unique = gen(u, intro_all([(v, B), (w, B)], intros([p.f, r.f], decide(guard, one, trans(gone(p), flip(gone(r)))))))
    low = use(inst(use(at(cap, u), hyp(guard)), v, lv), kept(p))
    hi = prod_bound(D.from_succ(u, N, hyp(guard)), pa(15, K))
    lim0 = decide(guard, le_le(low, hi), left(flip(gone(p)), pa(5, mul(N, K))))
    bound = gen(u, intro_all([(v, B)], intro(p.f, lim0)))
    first = from0(a, hyp(LT(a, B)), use(proj(hyp(graph(z, a)), 0), at(D.zgt, N)))
    initial0 = intro_all([(a, B)], intro(graph(z, a), first))
    lt = hyp(LT(t, N))
    pa0 = use(proj(hyp(graph(suc(t), a)), 0), add_lt(lt, W.O))
    pb0 = use(proj(hyp(graph(t, b)), 0), lt_trans(lt, at(D.gt, N)))
    final = advance(lt, a, b, c, hyp(LT(a, B)), hyp(LT(b, B)), hyp(LT(c, B)), pa0, pb0, hyp(wt(t, c)))
    for arg, g in [(c, wt(t, c)), (b, graph(t, b)), (a, graph(suc(t), a))]:
        final = gen(arg, intros([LT(arg, B), g], final))
    final = intro_all([(t, N)], final)
    return gens([*params, L, A, N], intros([*common0, LT(z, H), info, ok.f, fit.f],
                      bind_cutoff(pack(existence, bound, unique, initial0, final))))


if __name__ == '__main__':
    init_chain(sys.argv[1])
    W.finish({'seed': seed, 'grow': grow, 'clip': clip}[sys.argv[2]]())
