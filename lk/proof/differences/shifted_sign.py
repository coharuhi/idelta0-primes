"""Both odd bits of a shifted difference, and the two sufficient conditions for invariance."""
from shear_flip import *
import differences as DD, suffix_tree as NT, reset as RS


def boot0(path):
    begin0(path)
    global n, u, V0, B, e, k, l, d, y, z, a, b, c, r, p, t, i, j, Z, O, h, g, v, delta, f0, f1, N, high, X, Y0, idx, w, s, idx0, cap, fee, root, A0, A1
    n, u, V0, B, e, k, l, d, y, z, a, b, c, r, p, t, i, j = vv(3550, 18)
    Z, O = W.Z, W.O
    h, g, v = vv(3580, 3)
    delta, f0, f1 = vv(3600, 3)
    high = add(n, delta)
    N = twice(high)
    X, Y0, idx, w, s, idx0 = vv(3740, 6)
    cap, fee, root, A0, A1 = vv(3751, 5)
    NB.u = DD.u = NT.u = RS.u = u


def term(i, y, a, b):
    v = V(3750)
    return Bex(v, u, AND(word0(n, y, v), DD.components(into(i), v, a, b)))


def path(i, position, odd):
    return every([(y, u), (z, u), (a, cap), (b, cap)], [neighbor(position, y, z), term(i, y, a, b)],
                 term(i, z, b, a) if odd else term(i, z, a, b))


def signature(i):
    total = Ball(y, u, Bex(a, cap, Bex(b, cap, term(i, y, a, b))))
    unique = every([(y, u), (a, cap), (b, cap), (A0, cap), (A1, cap)], [term(i, y, a, b), term(i, y, A0, A1)],
                AND(EQ(a, A0), EQ(b, A1)))
    lower = Ball(idx, outof(i), path(i, idx, False))
    lane = Ball(idx, add(i, delta), path(i, addr(idx, f0), False))
    return [total, unique, path(i, into(i), True), path(i, outof(i), True), lower, lane]


def elims(src, k):
    guards = []
    for _ in range(k):
        f = -W.expr[src.f][1]
        guards.append(f)
        src = use(src, hyp(f))
    return guards, src


def prove():
    assumptions = [Y.dy(u), *inputs()]
    gates = [*map(hyp, assumptions)]
    facts = apply(at(expand.copy('shear_flip', R, lambda a: 3762 if a == 3566 else a), n, u, delta, f0, f1), *gates)
    motion = apply(at(reuse.copy('involution'), n, u, delta, f0, f1), *gates)
    total, unique, more = split(motion, 3)
    raw = apply(at(reuse.copy('differences'), N, u, cap, fee, root), gates[0], *gates[4:])
    hs, out = elims(raw, 4)
    _, available, single, odd, stable, _ = split(out, 6)
    li, ly, lz, la, lb, la0, la1 = map(hyp, [LT(i, n), LT(y, u), LT(z, u), LT(a, cap), LT(b, cap), LT(A0, cap), LT(A1, cap)])
    dest = into(i)
    ctrl = outof(i)
    positive = hyp(LT(Z, delta))
    size = H(pa(1, N), consecutive(add(i, delta), high, f0, Z, add_lt(li, delta), gates[1]))
    grow = add_pos_left(i, positive)
    early = consecutive(i, add(i, delta), f1, f0, grow, gates[2])

    def at0(y, z, lz, word, pr, a, b):
        return give(term(i, y, a, b), z, lz, pair(word, pr))

    def ready(lx, word):
        def choose0(la, lb, data):
            present = at0(y, X, lx, word, data, a, b)
            return intro_exists(Bex(a, cap, Bex(b, cap, term(i, y, a, b))), [(a, la), (b, lb)], present)
        return wrap_ex(many(available, (dest, size), (X, lx)), [a, b], choose0)
    exist = intro_all([(y, u)], get(inst(at(total, n), y, ly), X, ready))
    tr = hyp(term(i, y, a, b))
    other = hyp(term(i, y, A0, A1))

    def compare(lx, info):
        def next0(lv, data):
            s = apply(many(at(unique, n), (y, ly), (X, lx), (v, lv)), proj(info, 0), proj(data, 0))
            second = rw(flip(s), lambda t: DD.components(dest, t, A0, A1), proj(data, 1))
            proof = many(single, (dest, size), (X, lx), (a, la), (b, lb), (A0, la0), (A1, la1))
            return apply(proof, proj(info, 1), second)
        return get(other, v, next0)
    uniq = intro_all([(y, u), (a, cap), (b, cap), (A0, cap), (A1, cap)], intros([tr.f, other.f], get(tr, X, compare)))

    def transform(position, limit, mode):
        source = hyp(neighbor(position, y, z))

        def actual(lx, data):
            def evaluate(ly0, word):
                first, old = split(data)
                rules = apply(many(facts, (position, limit), (y, ly), (z, lz), (X, lx), (Y0, ly0)), source, first, word)
                commute, moved = split(rules)

                def switch(x, lx, pr, hit):
                    sample = many(odd, (dest, size), (x, lx), (a, la), (b, lb), (Y0, ly0))
                    return apply(sample, hit, pr)

                def fixed(x, lx, y, ly, rule, index, less, hit):
                    link = many(stable, (dest, size), (x, lx), (a, la), (b, lb), (index, lt_trans(less, size)), (y, ly))
                    return apply(link, less, hit, rule)

                def twice0(t0, lt, ident, earlier):
                    rhs = use(inst(moved, t0, lt), ident)

                    def inside(lw, steps):
                        change0, change1 = split(steps)
                        mid = fixed(X, lx, w, lw, old, position, earlier, change0)
                        if mode == 'control':
                            return switch(w, lw, mid, change1)
                        # If its source precedes ours then so does its destination.
                        def not_later(ge):
                            maybe = D.add_r(P.plus(ge, ge), f1)
                            step = right(ident, maybe)
                            return step
                        no = hyp(LE(i, t0))
                        small = prove_by_contra(no.f, hyp(LT(position, ctrl)), not_later(no))
                        earlier0 = add_lt(twice_lt(add_lt(small, delta)), f0)
                        return fixed(w, lw, Y0, ly0, mid, into(t0), earlier0, change1)
                    return get(rhs, w, inside)
                if mode == 'control':
                    return twice0(i, li, refl(ctrl), early)
                if mode == 'dest' or mode == 'lane':
                    j0 = V(3746)
                    pos = add(i, delta) if mode == 'dest' else idx
                    off = separate(j0, pos, f1, f0, gates[2], gates[1], neflip(gates[3]))
                    move = use(commute, intro_all([(j0, n)], off))
                    if mode == 'dest':
                        return switch(X, lx, old, move)
                    earlier = add_lt(twice_lt(hyp(LT(idx, add(i, delta)))), f0)
                    return fixed(X, lx, Y0, ly0, old, position, earlier, move)
                earlier = lt_trans(hyp(LT(position, ctrl)), early)

                def yes(test):
                    return fixed(X, lx, Y0, ly0, old, position, earlier, use(commute, test))

                def no(test):
                    # Failure of the universal negation supplies an affected source.
                    return get(test, t, lambda lt, ident: twice0(t, lt, ident, earlier))
                return by_cases(test_absent(position), yes, no)

            def got(ly0, word):
                vals = evaluate(ly0, word)
                args = (b, a) if mode in ('dest', 'control') else (a, b)
                return at0(z, Y0, ly0, word, vals, *args)
            return get(inst(at(total, n), z, lz), Y0, got)
        return intro_all([(y, u), (z, u), (a, cap), (b, cap)], intros([source.f, tr.f], get(tr, X, actual)))
    dest_odd = transform(dest, size, 'dest')
    ctrl_odd = transform(ctrl, lt_trans(early, size), 'control')
    low = hyp(LT(idx, ctrl))
    low0 = intro_all([(idx, ctrl)], transform(idx, lt_trans(low, lt_trans(early, size)), 'before'))
    lp = hyp(LT(idx, add(i, delta)))
    high0 = intro_all([(idx, add(i, delta))], transform(addr(idx, f0), lt_trans(add_lt(twice_lt(lp), f0), size), 'lane'))
    answers = [exist, uniq, dest_odd, ctrl_odd, low0, high0]
    assert [g.f for g in answers] == signature(i)
    return gens([n, u, delta, f0, f1, cap, fee, root], intros([*assumptions, positive.f, *hs],
                  intro_all([(i, n)], pack(*answers))))


if __name__ == '__main__':
    boot0(sys.argv[1])
    W.finish(prove())
