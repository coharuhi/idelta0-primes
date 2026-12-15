"""Supply the two numerical clauses of the interval transfer, retaining the integer reserve."""
from all_forests import *
from install_projection import parent_width
from rounding_room import small_section


def as_parent(main, fields, ctx, j, p, i, Y, ready, base, advance):
    q, m0, C, s, f = coords(ctx)
    N = parent_width(ctx[0], Y)
    Q, J, r = ctx[2:5]
    lj, ly, ry = base
    small, rnext = split(law(advance, j, lj, Y, ly, ry))
    slots0 = [*fields, *ctx[4:], suc(j), p, i, mul(q, Y)]
    given = map(hyp, outer_hs(*fields))
    actual = proj(law(main, *slots0, *given, ready, add_lt(lj, W.O), under(small), rnext), 1)
    return law(actual, j, lt_trans(lj, at(D.gt, J)), Y, ly, ry)


def width_eq(C, q, Y):
    return combine(flip(pa(11, C, q, Y)), lift(pa(12, C, q), lambda a: mul(a, Y)), pa(11, q, C, Y))


def section_total(fields, ctx, j, p, i, Y, ry, tree):
    q, m0, C, s, f = coords(ctx)
    M = mul(C, Y)
    N = parent_width(ctx[0], Y)
    dq = hyp(outer_hs(*fields)[9])
    prod = Y0.products()
    dC = mult(prod, power_dy(dq, 2, prod), power_dy(dq, 12, prod))
    dm = mult(prod, dC, proj(ry, 0))
    eq0 = width_eq(C, q, Y)
    upper = right(flip(eq0), D.factor(proj(dq, 0), M))
    qN = right(combine(pa(12, M, q), flip(eq0)), D.factor(proj(dm, 0), q))

    def read(c, lc):
        limit = right(combine(pa(12, M, q), flip(eq0)), P.scale(M, D.discard(c, q, lc)))
        return law(proj(tree, 0), M, under(upper), c, lt_le(lc, qN), dm, limit)
    return read
import smooth as Y0


def sum_at(fields, ctx, j, p, i, Y, kind, c, l, value):
    q, _, C, s, f = coords(ctx)
    M = mul(C, Y)
    K = rep(q, 16)
    h, b, m = fields[:3]
    return scan(K, s, lambda a, v: col(ctx, j, p, i, Y, kind, c, l, a)(M, W.Z, v), K, value, frm=scale(h, b, m))


def prove(book, main, forests, projection):
    setup_arrays()
    fields, ctx, fs = base_keys()
    h, b, Q, J, r, aux = ctx
    q, m0, C, s, f = coords(ctx)
    K = rep(q, 16)
    j, p, i, Y = cols = forest_data()
    M = mul(C, Y)
    N = parent_width(h, Y)
    c, l, x, v, I = vv(1534, 5)
    T = V(939)
    g, u = vv(936, 2)
    d = power(q, 54)
    hs = outer_hs(*fields)
    given = list(map(hyp, hs))
    ready = hyp(ready_formula(ctx))
    extra = at_section(ctx, j, Y)
    lj, ly, ry = base = tuple(map(hyp, extra))
    advance = split(split(law(book, *fields, *given), 3)[1], 4)[-1]
    par = parent(ctx, suc(j), p, suc(j), i, N)
    tree = as_parent(main, fields, ctx, j, p, i, Y, ready, base, advance)
    image = lambda y: first_pred(ctx, suc(j), p, i, mul(r, Y), y)
    distinguish(tree.f, block_formula(par, N, s, f, image))
    cast = rw(width_eq(C, q, Y), lambda z: block_formula(par, z, s, f, image), tree)
    read = section_total(fields, ctx, j, p, i, Y, ry, tree)
    supply = law(forests, *fs, *cols, *given, ready, *base)
    prefix, affine, joint = split(supply, 3)
    section = hyp(statement('drift_closed'))
    projected = use(projection, section)

    def call(c0, c1):
        program = at(projected, *fields, Y, j, p, r, i, c0, c1, aux)
        upper = proj(law(advance, j, lj, Y, ly, ry), 0)
        return apply(program, *given, proj(ry, 0), upper, ry)
    lc, ll = hyp(LT(c, q)), hyp(LT(l, c))
    forest = law(affine, c, lc, W.Z, at(D.zgt, c))
    one = law(proj(call(c, c), 0), lc, cast)
    distinguish(-W.expr[one.f][1], forest.f)
    single = use(one, forest)
    hh = suc(mul(K, s))
    a0 = [(c, q), (x, suc(s)), (v, hh)]
    p0 = hyp(par(M, c, x))
    e0 = hyp(sum_at(fields, ctx, *cols, W.O, c, W.Z, v))
    step = law(single, x, hyp(LT(x, suc(s))), v, hyp(LT(v, hh)), p0, e0)
    drift = intro_all(a0, intros([p0.f, e0.f], proj(step, 1)))
    passed = every([(g, K), (u, suc(s))], [at_root(ctx, j, appended(ctx, p, g), suc(j), i, u)], LE(mul(C, u), T))
    small = hyp(every([(c, q), (x, suc(s))], [par(M, c, x)], small_section(q, x, T)))
    high = lt_trans(ll, lc)
    both0 = law(proj(call(l, c), 1), high, lc, cast)
    af = law(joint, c, lc, l, ll)
    distinguish(-W.expr[both0.f][1], af.f)
    both0 = use(both0, af)
    prod = hyp(sum_at(fields, ctx, *cols, twice(W.O), c, l, I))
    y, w = vv(3471, 2)

    def values(ly0, first, lw, second):
        z = law(both0, y, ly0, w, lw, I, hyp(LT(I, hh)), first, second, prod)
        bd = law(small, l, high, y, ly0, first)
        bd1 = law(small, c, lc, w, lw, second)
        return law(proj(z, 1), T, bd, bd1)
    joint0 = get(read(l, high), y, lambda *ar: get(read(c, lc), w, lambda *br: values(*ar, *br)))
    product = intro_all([(c, q), (l, c), (I, hh)], intro(prod.f, joint0))
    amount = suc(twice(mul(mul(q, q), s)))
    last = intro_all([(T, amount)], intros([passed, small.f], product))
    whole = pack(prefix, affine, joint, drift, last)
    out = gens([*fs, *cols], intros([*hs, ready.f, *extra], whole))
    return intro(section.f, out)


if __name__ == '__main__':
    certify(prove)
