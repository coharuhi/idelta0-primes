"""Drift over the complete fourth-power clock in thirteen compositions and one dyadic induction."""
from mean_premises import *
from raised import grow_dy, grow_product, growth_le
from clock_decay import unit_power


def read(d, x):
    return tagged(297, [d], x)


def near_points(c, d, t, fee, F=read):
    x, y = vv(1100, 2)
    return every(ran([x, y], suc(c)), [F(d, x), F(t, y)], near0(x, y, fee))


def start_points(c, F=read):
    x, y = vv(1100, 2)
    return every(ran([x, y], suc(c)), [F(W.O, x), F(W.O, y)], EQ(x, y))


def line_points(q, c, fee, F=read):
    d, r = vv(1102, 2)
    B = rep(q, 13)
    point = Bex(r, suc(c), F(d, r))
    return every([(d, suc(B))], [dy(d)], AND(point, IF(LE(twice(d), B), near_points(c, d, twice(d), fee, F))))


def drift_scale():
    amount = W.O
    for _ in range(13):
        amount = twice(amount)
    return amount


def full_price(q, fee):
    return mul(mul(drift_scale(), q), fee)


def compose_paths(c, d, m, t, exists, left0, right0, a, b, extra, total0):
    x, y = vv(1100, 2)
    r = V(1103)
    idx = ran([x, y], suc(c))
    lx, ly = [p for val, p in slots0(idx)]
    u, v = hyp(read(d, x)), hyp(read(t, y))

    def take(lr, record):
        forward, back = split(law(left0, x, lx, r, lr, u, record))
        more, less = split(law(right0, r, lr, y, ly, record, v))

        def join(p, q, node):
            last = mul(num(16), node)
            # last + b + a <= last + (a+b) <= last + total.
            h = setup_normal([a, b])[0](add(add(last, b), a), add(last, add(a, b)))
            return le_le(le_le(p, D.add_r(q, a)), left(flip(h), D.plus_l(last, extra)))
        first = join(forward, more, y)
        last = mul(num(16), x)
        second = le_le(le_le(less, D.add_r(back, b)), left(flip(pa(2, last, a, b)), D.plus_l(last, extra)))
        return pair(first, second)
    result = intro_all(idx, intros([u.f, v.f], get(exists, r, take)))
    distinguish(result.f, near_points(c, d, t, total0))
    return result


def prove():
    q, c, F = vs = vv(1104, 3)
    d, z = vv(1107, 2)
    B = rep(q, 13)
    hs = [dy(q), start_points(c), line_points(q, c, F)]
    dq, initial, stream = map(hyp, hs)
    dd = hyp(dy(d))
    prod = Y.products()
    factor = twice(W.O)
    df = dbl(W.O, Y.dy_one())
    bound = hyp(LE(mul(factor, d), B))
    short = left(Y.prod2(d), bound)
    step = law(stream, d, under(le_le(D.in_sum(d, d), short)), dd)
    first = use(proj(step, 1), short)
    direct = rw(flip(Y.prod2(d)), lambda t: near_points(c, d, t, F), first)
    current = gens([d], intros([dd.f, bound.f], direct))
    count = W.O
    for k in range(13):
        new = mul(factor, factor)
        high = hyp(LE(mul(new, d), B))
        top = left(pa(11, factor, factor, d), high)
        half = mul(factor, d)
        room = le_le(D.factor(proj(df, 0), half), top)
        dh = mult(prod, df, dd)
        middle = proj(law(stream, half, under(room), dh), 0)
        left0 = law(current, d, dd, room)
        right0 = law(current, half, dh, top)
        fee = mul(count, F) if k else F
        reduce = distribute_right(count, count, F)
        if not k:
            reduce = trans(reduce, lift(Y.one_l(F), twice))
        total0 = mul(twice(count), F)
        p = compose_paths(c, d, half, mul(factor, half), middle, left0, right0, fee, fee, same_le(flip(reduce)), total0)
        end = rw(flip(pa(11, factor, factor, d)), lambda t: near_points(c, d, t, total0), p)
        current = gens([d], intros([dd.f, high.f], end))
        df = mult(prod, df, df)
        factor, count = new, twice(count)

    def prop(z):
        return IF(LE(z, q), near_points(c, W.O, rep(z, 13), full_price(z, F)))
    x, y = vv(1100, 2)
    bounds = ran([x, y], suc(c))
    data = [read(W.O, x), read(W.O, y)]
    same = apply(many(initial, *slots0(bounds)), *map(hyp, data))
    base0 = D.in_sum(mul(num(16), y), full_price(W.O, F))
    both = pair(left(lift(flip(same), lambda u: mul(num(16), u)), base0),
              right(lift(flip(same), lambda u: add(mul(num(16), u), full_price(W.O, F))), base0))
    simple = intro_all(bounds, intros(data, both))
    start = intro(LE(W.O, q), rw(flip(unit_power(13)), lambda t: near_points(c, W.O, t, full_price(W.O, F)), simple))

    def advance(u, du, prior):
        upper = hyp(LE(twice(u), q))
        room = le_le(D.in_sum(u, u), upper)
        old = use(prior, room)
        mid = rep(u, 13)
        same = combine(lift(flip(Y.prod2(u)), lambda a: rep(a, 13)), grow_product(twice(W.O), u, 13, None))
        end = law(current, mid, grow_dy(prod, du, 13), left(same, growth_le(upper, 13)))
        middle = proj(law(stream, mid, under(growth_le(room, 13)), grow_dy(prod, du, 13)), 0)
        extra = setup_normal([count])[1](P.scale(mul(count, F), use(pa(7, u), proj(du, 0))), mul(count, F), full_price(u, F))
        total0 = right(flip(setup_normal([count])[0](full_price(twice(u), F), twice(full_price(u, F)))), D.plus_l(full_price(u, F), extra))
        amount = full_price(twice(u), F)
        pr = compose_paths(c, W.O, mid, mul(factor, mid), middle, old, end, full_price(u, F), mul(count, F), total0, amount)
        return intro(upper.f, rw(flip(same), lambda t: near_points(c, W.O, t, amount), pr))
    finish = law(dyadic(z, prop, start, advance), q, dq, pa(15, q))
    return gens(vs, intros(hs, finish))


if __name__ == '__main__':
    run(prove)
