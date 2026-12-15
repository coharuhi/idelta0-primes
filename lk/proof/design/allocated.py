"""Successive intervals allocated by the real prefix sums, with no truncation."""
from multipliers import *
import exactweight, reuse


def setup_specs():
    global basic, n, B, cap, F, K, J, L, params, physical, frame
    basic = A.par
    n, B, L, J, cap = A.n, A.B, A.L, A.J, A.cap
    F, K = A.F, A.K
    params = list(map(V, [451, 452, 480, 481, 482, 2010]))
    physical = [*params[:3], cap, *params[3:5]]
    frame = [*basic, *params]


def where(z, i, v):
    return W.sub(W.sub(W.sub(Pref, V(1550), z), V(1552), i), V(1560), v)


def lemma():
    global Pref
    Z = W.Z

    def plug(a, b):
        tag, args = parts(a)
        assert tag == 0 and len(args) == 3
        return A.cost(*args, b)
    src = at(expand.copy('prefixes', plug), *physical, n, L)
    hg, pr = guards_of(src)
    tot, high, unique = laws()
    for idx, proof in enumerate([tot, high, unique]):
        assert proof.f == hg[idx + 5]
        pr = cut(proof, pr)
    guards = list(A.frame) + hg[:5] + hg[-2:]
    total, single, base, advance, bound = split(pr, 5)
    z, i, u, v, x, y = vv(2131, 6)
    pat = total.f
    for _ in range(3):
        pat = -W.expr[-pat][2]
    Pref = W.sub(-W.expr[-W.expr[pat][2]][2], V(1551), J)
    assert total.f == All(vv(1550, 3), Bex(V(1560), cap,
        W.sub(-W.expr[-W.expr[pat][2]][2], V(1551), V(1551))))
    lz = hyp(LT(z, K))
    lv = hyp(LT(v, cap))
    data = hyp(where(z, n, v))
    small = hyp(LT(v, L))
    exact = at(reuse.copy('exactweight'), *basic)
    for f in A.frame:
        exact = use(exact, hyp(f))

    def initial(lu, g):
        value = use(inst(at(base, z, J), u, lu), g)
        return rw(value, lambda a: where(z, Z, a), g)
    empty = get(at(total, z, J, Z), u, initial)
    li = hyp(LT(i, n))

    def slot(x, y):
        return conj(where(z, i, x), exactweight.exact(z, i, y), LE(add(x, y), v), where(z, suc(i), add(x, y)))
    body = Bex(x, cap, Bex(y, cap, slot(x, y)))

    def here(lx, rx):
        def weight(ly, ry):
            a = inst(at(bound, z, J), i, li)
            for t, lt, g in [(x, lx, rx), (y, ly, ry), (v, lv, data)]:
                a = use(inst(a, t, lt), g)
            ly0 = le_lt(le_le(right(pa(3, y, x), D.in_sum(y, x)), a), small)
            real = apply(at(exact, z, i, y), lz, ly0, ry)

            def next_(lu, g):
                out = inst(at(advance, z, J), i, li)
                for t, lt0, tag in [(u, lu, g), (x, lx, rx), (y, ly, ry)]:
                    out = use(inst(out, t, lt0), tag)
                return rw(out, lambda val: where(z, suc(i), val), g)
            next0 = get(at(total, z, J, suc(i)), u, next_)
            return intro_exists(body, [(x, lx), (y, ly)], pack(rx, real, a, next0))
        return get(at(tot, z, J, i), y, weight)
    intervals = intro_all([(i, n)], get(at(total, z, J, i), x, here))
    pos = at(single, z, J, i)
    return gens([*basic, *params[:-1]], intros(guards,
        intro_all([(z, K), (v, cap)], intros([data.f, small.f], pack(empty, gen(i, pos), intervals)))))


if __name__ == '__main__':
    A.setup0(sys.argv[1])
    setup_specs()
    W.finish(lemma())
