"""From a covering by short fibers to a product bound on the number of sources."""
from counts import *
import counts as C, inst as expand, pairednodes as PN
from shifted_sign import elims


def boot(path):
    init0(path)
    global Z, O, frm, high, guards, derive, n, m, B0, j, v, x, y, a, b, c, h, t, p, l, k
    Z, O, frm, high, guards, derive = C.Z, C.O, C.frm, C.high, C.guards, C.derive
    n, m, B0, j, v, x, y, a, b, c, h, t, p, l, k = vv(500, 15)


def count(n, f, v):
    return scan0(n, f, n, v)


def facts(n, f, g=None, h=None):
    def edit(t, v):
        tag, args = PN.locate(t)
        if tag in (140, 141, 142) and len(args) == 1 and v == Z:
            return ([f, g, h][tag - 140] or f)(args[0])
        return R(t, v)
    raw = at(expand.copy('counts', edit), *frm, n)
    return split(apply(raw, *map(hyp, [*guards, LE(n, high)])), 6)


def dom(n, f, g):
    return every([(V(471), n)], [f(V(471))], g(V(471)))


def event(x):
    return ps(3, x)


def target(i):
    return ps(4, i)


def member(i, x):
    return R(sums.address(145, [i, x]), Z)


def seen(h, x):
    return Bex(k, h, AND(target(k), member(k, x)))


def with0(h):
    return lambda z: seen(h, z)


def row(i):
    return lambda z: member(i, z)


def section(h, w):
    return count(n, with0(h), w)


def global0(p, w):
    return scan0(m, target, p, w)


def all0():
    return Ball(j, m, IF(target(j), every([(v, bound(n))], [count(n, row(j), v)], LE(v, B0))))


def cover():
    return Ball(x, n, IF(event(x), seen(m, x)))


def prove():
    assumptions = [*guards, LE(n, high), LE(m, high), all0(), cover()]
    small, covered = map(hyp, assumptions[-2:])
    hits = Count(m, target)
    ans = facts(n, event, with0(m))
    base0 = facts(n, with0(Z))
    left0 = facts(n, with0(j))
    right0 = facts(n, row(j))
    curr = facts(n, with0(suc(j)), with0(j), row(j))
    print('sets', W.proofs, flush=True)
    bs = [(a, bound(n)), (b, bound(m))]
    la, lb = hyp(LT(a, bound(n))), hyp(LT(b, bound(m)))

    def target0(t):
        return every(bs, [section(t, a), global0(t, b)], LE(a, mul(B0, b)))

    def inv(t):
        return IF(LE(t, m), target0(t))
    i = V(471)
    none = get(hyp(seen(Z, i)), k, lambda l, g: absurd(l, pa(5, k), -EQ(Z, Z)))
    no = prove_by_contra(seen(Z, i), refl(Z), none)
    zero0 = use(base0[2], intro_all([(i, n)], no))
    empty = use(inst(zero0, a, la), hyp(section(Z, a)))
    base = intro(LE(Z, m), intro_all(bs, intros([section(Z, a), global0(Z, b)], left(flip(empty), pa(5, mul(B0, b))))))
    more = hyp(LE(suc(j), m))
    lj = lt_le(at(D.gt, j), more)
    old = use(hyp(inv(j)), weak_lt(lj))

    def prior(lt, hit):
        def old0(lc, claim):
            step = apply(many(old, (c, lc), (t, lt)), claim, hit)

            def branch(flag):
                bit = flag.f == target(j)
                new = hits.step(j, lj, b, t, lt, flag)

                def point(lk, record):
                    def yes0():
                        early = give(seen(j, i), k, hyp(LT(k, j)), record)
                        return either(early, member(j, i), False) if bit else early
                    eq = hyp(EQ(k, j))
                    both0 = rw(eq, lambda s: AND(target(s), member(s, i)), record)
                    if bit:
                        last = either(proj(both0, 1), seen(j, i), True)
                    else:
                        last = absurd(proj(both0, 0), flag, seen(j, i))
                    return cases(use(at(D.last, k, j), lk), yes0(), last)
                claim0 = get(hyp(seen(suc(j), i)), k, point)
                bound0 = intro_all([(i, n)], intro(seen(suc(j), i), claim0))
                law = use(curr[4 + int(bit)], bound0)
                data = hyp(section(suc(j), a))
                if not bit:
                    le = apply(many(law, (a, la), (c, lc)), data, claim)
                    return derive(a, mul(B0, b), le, step, P.scale(B0, same_le(flip(new))))

                def plus(lv, g):
                    le = apply(many(law, (a, la), (c, lc), (v, lv)), data, claim, g)
                    allowance = use(inst(use(inst(small, j, lj), flag), v, lv), g)
                    return derive(a, mul(B0, b), le, step, allowance, P.scale(B0, same_le(flip(new))))
                return get(right0[0], v, plus)
            return by_cases(target(j), branch, branch)
        return cut(hit, get(left0[0], c, old0))
    advance = get(at(hits.exists, j), t, prior)
    step = intro(more.f, intro_all(bs, intros([section(suc(j), a), global0(suc(j), b)], advance)))
    union = use(at(induction(j, inv(j), base, step), m), pa(15, m))
    subset = use(ans[4], intro_all([(i, n)], inst(covered, i, hyp(LT(i, n)))))

    def final(lc, claim):
        pre = apply(many(subset, (a, la), (c, lc)), hyp(count(n, event, a)), claim)
        last = apply(many(union, (c, lc), (b, lb)), claim, hyp(global0(m, b)))
        return le_le(pre, last)
    result = get(facts(n, with0(m))[0], c, final)
    goal = intro_all(bs, intros([count(n, event, a), global0(m, b)], result))
    return gens([*frm, n, m, B0], intros(assumptions, pack(ans[0], at(hits.exists, m), goal)))


if __name__ == '__main__':
    boot(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
