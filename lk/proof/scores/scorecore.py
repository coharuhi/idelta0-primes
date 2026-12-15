"""One row total is twice its number of successful tests, scaled by the point count."""
from batch import merge_blocks, point
from anchor import *


def build():
    n, q, rad, d, i, j, t, x, y, z = vs(1250, 10)
    m = mul(q, n)
    S.limits.update({i: m, j: n, t: q, x: rad})

    def test(i):
        return tagged(50, i)

    def single(x, t):
        return tagged(51, x, t)
    base = mul(rad, q)
    home = Actual({'good': test, 'miss': lambda i: -test(i), 'single': single}, {'entry': twice(base)})
    home.binder = lambda t: {'wins': 25, 'losses': 26, 'row': 2, 'weight': 41}.get(t.name, t.tag + 19)
    pq = assume('positive alphabet', LT(W.Z, q))
    pr = assume('positive point space', LT(W.Z, rad))
    yes = atom('good', 1)
    no = atom('miss', 1)
    a = atom('single', 2)
    cell = atom('entry', 1)
    wins = Scan('wins', i, [], yes(i))
    lost = Scan('losses', i, [], no(i))
    part = Scan('section', t, [j], yes(point(q, j, t)))
    sections = Scan('sections', j, [], part())
    weight = Scan('weight', t, [x], a(x, t) + a(x, t))
    row = Scan('row', j, [], cell(j))
    regrouped = merge_blocks(wins, part, sections, pq)

    def exactly_one(e):
        def case(bit):
            return as_eq(eqop(value(e, yes(i), bit), value(e, no(i), bit), add),
                                    e(yes(i) + no(i)), W.O)
        return by_cases(test(i), case, case)
    full = integrate(prove([i], eq(yes(i) + no(i), W.O), exactly_one), i, [wins, lost])

    def same(j, x, t):
        l, r = test(point(q, j, t)), single(x, t)
        return AND(IF(l, r), IF(r, l))

    def together(j, x):
        return Ball(t, q, same(j, x, t))

    def data(j, y):
        return Bex(x, rad, Bex(z, home.B, conj(weight.table.graph([x, q], z), EQ(y, mul(rad, z)), together(j, x))))
    aligns = assume('row agrees with point tests', Ball(j, n, Ball(y, home.B, IF(cell.graph([j], y), data(j, y)))))

    def step(e):
        a0 = part.weight
        local = inst(hyp(together(j, x)), t, e.bound(t, q))
        l, r = split(local)

        def one(hit):
            return trans(value(e, a(x, t), use(l, hit)), flip(value(e, a0, hit)))

        def zero(miss):
            no = prove_by_contra(single(x, t), use(r, hyp(single(x, t))), miss)
            return trans(value(e, a(x, t), no), flip(value(e, a0, miss)))
        unique = by_cases(test(point(q, j, t)), one, zero)
        return lift(unique, twice)
    eq0 = integrate(prove([t], eq(weight.weight, part.weight + part.weight), step), t, [weight, part])

    def scaled(e):
        lj = e.bound(j, n)
        ly, raw = e.proof(cell(j))
        event = use(many(aligns, (j, lj), (e(cell(j)), ly)), raw)
        # Compare the point sum to the flat row block in the same read context.
        def got(lx, lz, out):
            w, rule, correspond = split(out, 3)
            proof = eq0.pr
            for term in eq0.st.atoms:
                if term == weight():
                    v, lt, g = z, lz, w
                else:
                    assert term == part()
                    v = e(part())
                    lt, g = e.proof(part())
                proof = use(inst(proof, v, lt), g)
            fixed = cut(lx, cut(lj, cut(correspond, proof)))
            return trans(rule, lift(fixed, lambda v: mul(rad, v)))
        return wrap_ex(event, [x, z], got)
    row_eq = integrate(prove([j], eq(cell(j), num(rad) * (part() + part())), scaled), j, [row, sections])
    big = num(d)
    cut0 = le(num(mul(suc(d), mul(n, base))), big * row())

    def adequate(e):
        M = m
        a, b = e(wins()), e(lost())
        block = flip(regrouped.use(e))
        total = trans(row_eq.use(e), lift(block, lambda z: mul(rad, twice(z))))
        thresh = form(cut0, e)
        strong = right(lift(total, lambda v: mul(d, v)), hyp(thresh))
        left0 = mul(suc(d), M)
        right0 = mul(d, twice(a))
        scaled = P.adjust(strong, mul(rad, left0), mul(rad, right0))
        result = cancel_times(pr, scaled)
        together = as_eq(full.use(e), add(a, b), M)
        # Replace M once on the left side, then cancel D times the number of wins.
        val = combine(distribute_right(d, W.O, M),
                    eqop(lift(flip(together), lambda z: mul(d, z)), smooth.one_l(M), add))
        raw = left(val, result)
        return intro(thresh, P.cancel(raw, add(mul(d, b), M), mul(d, a), mul(d, a)))
    rating = prove([], implies(cut0, le(big * lost() + num(m), big * wins())), adequate)
    v, r = vs(1570, 2)
    bound = home.limits[weight.table]
    limit = use(inst(at(bound, x, q), v, hyp(LT(v, home.B))), hyp(weight.table.graph([x, q], v)))
    bound = gen(x, intro_all([(v, home.B)], intro(weight.table.graph([x, q], v), P.adjust(limit, v, twice(q)))))
    total = gen(x, at(home.totals[weight.table], x, q))
    unique = at(home.unique[weight.table], x, q)
    rv, rr = [hyp(weight.table.graph([x, q], v0)) for v0 in (v, r)]
    same0 = apply(many(unique, (v, hyp(LT(v, home.B))), (r, hyp(LT(r, home.B)))), rv, rr)
    uniq = gen(x, intro_all([(v, home.B), (r, home.B)], intros([rv.f, rr.f], same0)))
    # Weight computation has no dependence on the row assumptions.
    inputs = tuple(f for f in S.conditions if f in (total.ctx | bound.ctx | uniq.ctx))
    output = gens([*home_params(home), n, q, rad, d], intros(inputs, pack(total, bound, uniq)))
    return output, close([n, q, rad, d], rating.pr)


def home_params(home):
    return [home.real, home.big, home.H, home.B, home.U, home.m]


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(build()[1])
