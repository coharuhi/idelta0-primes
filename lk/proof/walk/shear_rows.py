"""The endpoint of each old prefix shear has exactly the new polynomial mask."""
from row_layout import *


def path0(k, x):
    return add(x, W.Z if k < 10 else W.O)


def offset(k):
    return suc(W.O if k < 10 else W.Z)


def wire(k, M, x, j, z, loc):
    i, d = V(3583), V(3603)
    source = Bex(d, M, AND(loc(address(i, not direction(k)), d), bit(d, z)))
    return Bex(i, path0(k, x), AND(loc(address(add(i, offset(k)), direction(k)), j), source))


def prove(layout0):
    N, A0, M, v, x, j, z, i, d, c = vv(2191, 10)
    Z, O = W.Z, W.O
    hs = row_hs(N, A0, M, v, x)
    h = rows(x)
    n = twice(h)
    _, _, same, _, each, all0, link = split(law(layout0, N, A0, M, v, x, *map(hyp, hs)), 7)
    root = hyp(hs[-1])
    square0 = hyp(hs[-2])
    dv = proj(root, 0)
    lj = hyp(LT(j, M))
    norm, adj, derive = setup_normal()

    def loc(i, d):
        return position(A0, i, d)

    def row(i, d, li, ld, p):
        return split(law(link, i, li, d, ld, p), 6)

    def point(info, odd):
        return info[2:4] if odd else info[:2]

    def identify(i, odd, li, a, b, la, lb, p, q):
        k = address(i, odd)
        upper = derive(suc(k), n, *[D.discard(i, h, li)] * 2, *([] if odd else [pa(5, O)]))
        return law(same, k, lt_le(at(D.gt, k), upper), a, la, b, lb, p, q)

    def proof(k):
        r = distance(k)
        odd = direction(k)
        length = path0(k, x)
        destrow = add(i, offset(k))
        source, target = src(k, d), dest(k, d)
        desired = mask(k, j, z)
        given = wire(k, M, x, j, z, loc)

        def forward(li, data):
            goal, control = split(data)
            le = D.discard(i, length, li)

            def above(a, pad):
                upper = derive(suc(a), h, le, pa(5, num(pad)))
                return lt_le(at(D.gt, a), upper)
            before = above(i, r)
            after = above(destrow, 0)

            def source_row(ld, p):
                current = row(i, d, before, ld, p)
                ls, ps = point(current, not odd)
                end = i
                weight = d

                def use_row(end, weight, current, less):
                    more = use(proj(current[5], 1), less)
                    return row(suc(end), twice(weight), less, more, current[4])
                if r == 2:
                    current = use_row(i, d, current, above(suc(i), 1))
                    end, weight = suc(i), twice(d)
                last = L(flip(norm(suc(end), destrow)), after)
                finish = use_row(end, weight, current, last)
                lt, pt = point(finish, odd)
                anchor = rw(norm(suc(end), destrow), lambda a: loc(address(a, odd), target), pt)
                identity = identify(destrow, odd, after, target, j, lt, lj, anchor, goal)

                def read(lc, both):
                    pc, bc = split(both)
                    e = identify(i, not odd, before, c, source, lc, ls, pc, ps)
                    return rw(e, lambda a: bit(a, z), bc)
                truth = get(control, c, read)
                pd = proj(p, 0)
                wd = d
                low = pa(15, d)
                for _ in range(r):
                    low = le_le(low, D.in_sum(wd, wd))
                    wd = twice(wd)
                below = right(identity, le_le(low, below_coord(wd, increase(d, pd, r), odd)))
                return give(desired, d, under(below), pack(pd, identity, truth))
            return get(inst(each, i, before), d, source_row)

        def reverse(_, data):
            dd, identity, truth = split(data, 3)
            t = moved(d, r)
            upper = le_lt(pa(15, mul(t, t)) if not odd else D.in_sum(mul(t, t), mul(t, t)), L(flip(identity), lj))
            high = hyp(LE(v, t))
            large = le_le(left(pa(12, v, v), right(pa(12, v, t), P.scale(v, high))), P.scale(t, high))
            lt = prove_by_contra(high.f, upper, left(square0, large))
            first = lt if r == 1 else le_lt(D.in_sum(twice(d), twice(d)), lt)
            ld = le_lt(D.in_sum(d, d), first)

            def read(li, p):
                here = row(i, d, li, ld, p)
                ls, ps = point(here, not odd)
                control = give(Bex(V(3603), M, AND(loc(address(i, not odd), V(3603)), bit(V(3603), z))), source, ls, pair(ps, truth))
                now = use(proj(here[5], 0), first)
                end = row(suc(i), twice(d), now, first, here[4])
                if r == 2:
                    now = use(proj(end[5], 0), lt)
                    end = row(suc(suc(i)), t, now, lt, end[4])
                short = lt_le(at(D.gt, i), derive(suc(i), length, D.discard(D.data(now)[0], h, now)))
                pt = point(end, odd)[1]
                target0 = rw(norm(D.data(now)[0], destrow), lambda a: loc(address(a, odd), target), pt)
                final = rw(identity, lambda t: loc(address(destrow, odd), t), target0)
                return give(given, i, short, pair(final, control))
            return get(law(all0, d, ld, dd), i, read)
        return equiv(given, desired, get(hyp(given), i, forward), get(hyp(desired), d, reverse))
    return gens([N, A0, M, v, x], intros(hs, gen(z, intro_all([(j, M)], pack(*(proof(k) for k in range(8, 12)))))))


if __name__ == '__main__':
    certify(prove)
