"""A flip at a source changes the corresponding destination too. Else the flip commutes."""
from involution import *
import neighbors as NB


def begin0(path):
    init0(path)
    global n, u, V0, B, e, k, l, d, y, z, a, b, c, r, p, t, i, j, Z, O, h, g, v, delta, f0, f1, N, high, X, Y0, idx, w, s, idx0
    n, u, V0, B, e, k, l, d, y, z, a, b, c, r, p, t, i, j = vv(3550, 18)
    Z, O = W.Z, W.O
    h, g, v = vv(3580, 3)
    delta, f0, f1 = vv(3600, 3)
    high = add(n, delta)
    N = twice(high)
    X, Y0, idx, w, s, idx0 = vv(3740, 6)
    NB.u = u


def test_absent(index):
    j = V(3746)
    return Ball(j, n, -EQ(outof(j), index))


def neighbor(k, y, z):
    return NB.neighbor(k, y, z)


def prove():
    dy0 = hyp(Y.dy(u))
    lhs, rhs, diff, each, one, distinct = map(hyp, inputs())
    ly, lz, ld, lx, ly0, lk, li = map(hyp, [LT(y, u), LT(z, u), LT(d, u), LT(X, u), LT(Y0, u), LT(idx, N), LT(i, n)])
    source = hyp(word0(n, y, X))
    other = hyp(word0(n, z, Y0))
    near = hyp(neighbor(idx, y, z))
    J = V(2450)
    lj, dj = hyp(LT(J, u)), hyp(Y.dy(J))

    def at0(f):
        return use(inst(f, J, lj), dj)
    front = at0(source)
    end = at0(other)

    def inside(ld, g):
        spot, move = split(g)
        sigma = at0(move)

        def control_change(t, lt):
            def hit(lh, entry):
                dy, position = split(entry)
                raw = use(inst(move, h, lh), dy)
                before = H(pa(1, N), consecutive(t, high, f1, Z, lt_le(lt, D.in_sum(n, delta)), rhs))

                def decode(y):
                    def known(lv, data):
                        tag, bit0 = split(data)
                        eq = apply(many(one, (outof(t), before), (h, lh), (v, lv)), position, tag)
                        return rw(flip(eq), lambda p: bit(p, y), bit0)
                    seen = get(hyp(control(t, y)), v, known)
                    old = give(control(t, y), h, lh, pair(position, hyp(bit(h, y))))
                    return equiv(control(t, y), bit(h, y), seen, old)
                eq = apply(many(distinct, (outof(t), before), (idx, lk), (d, ld)), rw(hyp(EQ(h, d)), lambda a: loc(outof(t), a), position), spot)
                same = rw(hyp(EQ(outof(t), idx)), lambda a: loc(a, h), position)
                equal = apply(many(one, (idx, lk), (h, lh), (d, ld)), same, spot)
                when = equiv(EQ(h, d), EQ(outof(t), idx), eq, equal)
                goal = iff(control(t, z), xor(control(t, y), EQ(outof(t), idx)))
                return boole(goal, [control(t, z), control(t, y), bit(h, y), bit(h, z), EQ(h, d), EQ(outof(t), idx)],
                             raw, when, decode(y), decode(z))
            low = H(pa(1, N), consecutive(t, high, f1, Z, lt_le(lt, D.in_sum(n, delta)), rhs))
            return get(inst(each, outof(t), low), h, hit)
        known = intro_all([(t, n)], control_change(t, hyp(LT(t, n))))

        def mask_same(avoid):
            def direction(reverse):
                x0, x1 = (z, y) if reverse else (y, z)

                def switch(lt, hit):
                    tag, flag = split(hit)
                    no = avoid(lt, tag)
                    same = boole(iff(control(t, z), control(t, y)), [control(t, z), control(t, y), EQ(outof(t), idx)], no, inst(known, t, lt))
                    then = use(proj(same, 0 if reverse else 1), flag)
                    return give(label(n, x1, J), t, lt, pair(tag, then))
                return get(hyp(label(n, x0, J)), t, switch)
            return equiv(label(n, y, J), label(n, z, J), direction(False), direction(True))

        def no_hit(lt, g):
            return inst(hyp(test_absent(idx)), t, lt)

        def propagate(equal):
            conclusion = iff(bit(J, Y0), xor(bit(J, X), EQ(J, d)))
            return boole(conclusion, [bit(J, X), bit(J, Y0), bit(J, y), bit(J, z), EQ(J, d), label(n, y, J), label(n, z, J)], front, end, sigma, equal)
        plain = intro_all([(J, u)], intro(dj.f, propagate(mask_same(no_hit))))
        commutes = intro(test_absent(idx), give(neighbor(idx, X, Y0), d, ld, pair(spot, plain)))
        index = hyp(EQ(outof(i), idx))
        ts = H(pa(1, N), consecutive(add(i, delta), high, f0, Z, add_lt(li, delta), lhs))

        def target(lr, gs):
            dd, tag = split(gs)

            def on(eq):
                def masks(y):
                    def earlier(lt, g):
                        a, b = split(g)
                        ident = rw(eq, lambda s: loc(into(t), s), a)
                        eq1 = apply(many(distinct, (into(t), H(pa(1, N), consecutive(add(t, delta), high, f0, Z, add_lt(lt, delta), lhs))), (into(i), ts), (r, lr)), ident, tag)

                        def no(less, rev):
                            low = add_lt(twice_lt(add_lt(less, delta)), f0)
                            return absurd(low, same_le(eq1 if rev else flip(eq1)), EQ(t, i))
                        tied = tri(t, i, lambda p: no(p, False), lambda eq: eq, lambda p: no(p, True))
                        return rw(tied, lambda j: control(j, y), b)
                    forward = get(hyp(label(n, y, J)), t, earlier)
                    back = give(label(n, y, J), i, li, pair(rw(flip(eq), lambda s: loc(into(i), s), tag), hyp(control(i, y))))
                    return equiv(label(n, y, J), control(i, y), forward, back)
                return boole(iff(label(n, z, J), -label(n, y, J)), [control(i, y), control(i, z), label(n, y, J), label(n, z, J), index.f],
                            index, inst(known, i, li), masks(y), masks(z))

            def off(ne):
                def avoid(lt, hit):
                    # An affected wire would have the same source index as i.
                    same = trans(hyp(EQ(outof(t), idx)), flip(index))

                    def unequal(less, rev):
                        lower = add_lt(twice_lt(less), f1)
                        return absurd(lower, same_le(same if rev else flip(same)), EQ(t, i))
                    eq1 = tri(t, i, lambda x: unequal(x, False), lambda eq: eq, lambda x: unequal(x, True))
                    at_i = rw(eq1, lambda j: loc(into(j), J), hit)
                    eq2 = apply(many(one, (into(i), ts), (J, lj), (r, lr)), at_i, tag)
                    return prove_by_contra(EQ(outof(t), idx), eq2, ne)
                return mask_same(avoid)

            def second(lw, sw):
                bit_x = at0(sw)
                out = iff(bit(J, Y0), xor(bit(J, w), EQ(J, r)))

                def proof(hit, eq):
                    src = xor(bit(J, X), EQ(J, d))
                    fr = boole(iff(bit(J, Y0), -src if hit else src),
                       [bit(J, X), bit(J, Y0), bit(J, y), bit(J, z), EQ(J, d), label(n, y, J), label(n, z, J)], front, end, sigma, eq)
                    return boole(out, [bit(J, X), bit(J, Y0), bit(J, w), EQ(J, d), EQ(J, r)], fr, bit_x, hyp(EQ(J, r) if hit else -EQ(J, r)))
                acts = by_cases(EQ(J, r), lambda eq: proof(True, on(eq)), lambda ne: proof(False, off(ne)))
                first0 = give(neighbor(idx, X, w), d, ld, pair(spot, sw))
                second0 = give(neighbor(into(i), w, Y0), r, lr, pair(tag, intro_all([(J, u)], intro(dj.f, acts))))
                return give(Bex(w, u, AND(neighbor(idx, X, w), neighbor(into(i), w, Y0))), w, lw, pair(first0, second0))
            perm = expand.copy('xormask', lambda a, b: EQ(a, d) if b == Z else R(a, b))
            exists = proj(proj(use(at(perm, u), dy0), 0), 0)
            return get(inst(exists, X, lx), w, second)
        moves = intro_all([(i, n)], intro(index.f, get(inst(each, into(i), ts), r, target)))
        return pair(commutes, moves)
    chosen = get(near, d, inside)
    rule = intro_all([(idx, N), (y, u), (z, u), (X, u), (Y0, u)], intros([near.f, source.f, other.f], chosen))
    return gens([n, u, delta, f0, f1], intros([dy0.f, *inputs()], rule))


if __name__ == '__main__':
    begin0(sys.argv[1])
    W.finish(prove())
