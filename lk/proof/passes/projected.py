"""Reading any row commutes with making the entire seed word canonical."""
from freeplacements import *
from indexed import cut_bex, open0
import freeplacements as S2, branches as B2, wordform as WF
from common_anchor import parts
from coordinate import move


def setup(path):
    S2.start(path)
    global J, Q, n, q, r, u, cur, Z, O, extent, params
    J, Q, n, q, r, u, cur, Z, O = S2.J, S2.Q, S2.n, S2.q, S2.r, S2.u, S2.cur, W.Z, W.O
    extent = mul(Q, J)
    params = [*A.pars, q, *S2.params[6:], *BB.params[4:-1]]
    WF.Z, WF.O, WF.u, WF.N = Z, O, u, extent


def transform(f):
    @cache
    def visit(k):
        if k < 0:
            return -visit(-k)
        if not W.masks[k]:
            return k
        op, *xs = W.expr[k]
        if op == 'v':
            return k
        if op == 'R':
            try:
                num, x = parts(xs[0])
            except (ValueError, AssertionError, IndexError):
                return k
            if num in [4, 9] and len(x) == 1:
                return BB.place(x[0], xs[1])
            return k
        return W.syntax(op, *map(visit, xs))
    return position0(visit(f), [S2.M, S2.N, B2.u], [mul(r, q), u, u])


def U(j, y, a, b, x):
    return position0(transform(prefix_test(j, x, y)), B2.context, [a, b, Z, Z])


def tag(j, y, a, b, x):
    data = [j, y, a, b, x]
    keys = vv(1521, 5)
    body = U(*keys)
    for i, k in reversed(list(zip(data, keys))):
        body = Bex(k, suc(i), AND(EQ(k, i), body))
    return body


def canonical(x, c):
    i, t = V(2740), V(2450)
    return Ball(t, u, IF(Y.dy(t), iff(bit(t, c), Bex(i, extent, AND(BB.place(i, t), WF.reads(x, i))))))


def pinned(j, y, a, b, x):
    c = V(2801)
    return Bex(c, u, AND(canonical(x, c), tag(j, y, a, b, c)))


def untag(values):
    keys = vv(1521, 5)
    actual = U(*values)
    guarded = tag(*values)

    def forward(pr, vs, level):
        if not vs:
            return pr
        t = vs[0]

        def found(lt, info):
            eq, body = split(info)
            slot = values[level]
            return forward(move(eq, lambda v: W.sub(body.f, t, v), body), vs[1:], level + 1)
        return get(pr, t, found)

    def back(target, vs):
        if not vs:
            assert target == actual
            return hyp(actual)
        t = vs[0]
        body = W.sub(cut_bex(target), W.expr[target][1], t)
        return give(target, t, at(D.gt, t), pair(refl(t), back(-W.expr[-body][2], vs[1:])))
    return equiv(guarded, actual, forward(hyp(guarded), vv(1500, 5), 0), back(guarded, values))


def guards():
    return [*[W.sub(f, BB.total, extent) for f in BB.required], LT(Z, J)]


def prove():
    x, c, j, y, a0, b0 = vv(1480, 6)
    i, t, a, d, v = map(V, [2802, 2641, 2642, 2645, 2643])
    keys = [j, y, a0, b0]

    def field(x):
        return U(*keys, x)

    def supply(l, r):
        if r == Z:
            try:
                op, args = parts(l)
            except (ValueError, AssertionError, IndexError):
                return R(l, r)
            if op == 7:
                return WF.reads(x, args[0])
        return R(l, r)

    def rename(i):
        if 1200 <= i <= 1203:
            return i + 2200
        if 2600 <= i <= 2607:
            return i + 810
        return i
    base = [*BB.params[:-1], extent]
    *pre, pj = map(hyp, guards())
    create, _, recover = split(apply(at(expand.copy('wordform', supply, rename), *base), *pre), 3)
    total, one, _ = split(apply(at(proj(at(reuse.copy('slotlaws'), *A.pars), 1), *base[4:]), *pre), 3)
    valid = hyp(canonical(x, c))
    agreement = use(at(recover, c), valid)

    def same_act():
        k = C0.index(t, a)
        lt, la = hyp(LT(t, J)), hyp(LT(a, Q))
        top = H(flip(D.succmul(J, a)), D.add_l(mul(J, a), lt))
        lk = H(pa(12, J, Q), lt_le(top, D.times_l(pj, D.discard(a, Q, la))))
        l, jj = V(1488), V(1489)

        def compare(z):
            def raw(l):
                return AND(BB.place(k, l), bit(l, z))
            test = transform(act(z, t, a))

            def to(ll, data):
                def locate(lj, where):
                    eq = apply(many(one, (k, lk), (jj, lj), (l, ll)), proj(where, 1), proj(data, 0))
                    dy = move(eq, Y.dy, proj(where, 0))
                    return give(WF.reads(z, k), l, ll, pack(dy, proj(data, 0), proj(data, 1)))
                return get(inst(total, k, lk), jj, locate)

            def fr(ll, data):
                _, slot, on = split(data, 3)
                return give(test, l, ll, pair(slot, on))
            return equiv(test, WF.reads(z, k), get(hyp(test), l, to), get(hyp(WF.reads(z, k)), l, fr))
        return combine_iff(combine_iff(compare(c), inst(agreement, k, lk)), reflect(compare(x)))
    matched = same_act()

    def transfer(src, dst, direction):
        def read_row(ld, entry):
            loc, hard = split(entry)
            bounds = [(t, J), (v, A.B), (a, Q)]
            raw = many(loc, *[(i, hyp(LT(i, end))) for i, end in bounds])
            req, out = open0(raw, 2)
            result = intro_all(bounds, intros(req, combine_iff(out, reflect(matched) if direction else matched)))
            return give(transform(actual(dst, i)), d, ld, pair(result, hard))
        return get(hyp(transform(actual(src, i))), d, read_row)

    def predicate(x, i):
        return transform(out(i, j, x, y))

    def choose(src, dst, direction):
        early, late = split(hyp(predicate(src, i)))
        less = hyp(LT(i, j))
        found = cut(use(early, less), transfer(src, dst, direction))
        return pair(intro(less.f, found), late)
    agree = equiv(predicate(c, i), predicate(x, i), choose(c, x, 0), choose(x, c, 1))

    def same_word(src, dst, which):
        e, r, w = vv(1490, 3)

        def read0(le, rec):
            law, flag = split(rec)
            lr, dr = hyp(LT(r, u)), hyp(Y.dy(r))

            def code(z):
                l = V(2740)
                return Bex(l, n, AND(BB.place(l, r), predicate(z, l)))

            def to(z1, z2, m):
                def one(li, data):
                    return give(code(z2), i, li, pair(proj(data, 0), use(proj(agree, m), proj(data, 1))))
                return get(hyp(code(z1)), i, one)
            matched = equiv(code(src), code(dst), to(src, dst, which), to(dst, src, 1 - which))
            changed = combine_iff(use(inst(law, r, lr), dr), matched)
            all_ = intro_all([(r, u)], intro(dr.f, changed))
            r0 = V(2450)
            output = intro_all([(r0, u)], inst(all_, r0, hyp(LT(r0, u))))
            return give(field(dst), e, le, pair(output, flag))
        return get(hyp(field(src)), e, read0)
    link = equiv(field(c), field(x), same_word(c, x, 0), same_word(x, c, 1))
    full = combine_iff(untag([*keys, c]), link)
    goal = pinned(*keys, x)

    def yes(lc, data):
        return use(proj(cut(proj(data, 0), full), 0), proj(data, 1))

    def no(lc, proof):
        lookup = use(proj(cut(proof, full), 1), hyp(field(x)))
        return give(goal, c, lc, pair(proof, lookup))
    result = equiv(goal, field(x), get(hyp(goal), c, yes), get(create, c, no))
    return gens([*params, *keys, x], intros(guards(), result))


if __name__ == '__main__':
    setup(sys.argv[1])
    W.finish(prove())
