"""Dyadic words realize each bounded bit prescription exactly once."""
from bitappend import *


def prescribed(t, x):
    j = V(2450)
    return Ball(j, t, IF(Y.dy(j), iff(bit(j, x), R(j, W.Z))))


def prove():
    Z, O = A.Z, A.O
    j, r, x, y, i, k = vv(2450, 6)
    extend = reuse.copy('bitappend')

    def target(t):
        return Bex(x, t, prescribed(t, x))

    def inv(t):
        return Ball(r, t, IF(Y.dy(r), target(r)))

    def wrap(t, p):
        return intro_all([(r, t)], intro(Y.dy(r), p))
    base = wrap(Z, absurd(hyp(LT(r, Z)), pa(5, r), target(r)))
    prev = hyp(inv(i))
    dr = hyp(Y.dy(r))
    pr = proj(dr, 0)

    def atone(e):
        small = hyp(LT(j, r))
        dj = hyp(Y.dy(j))
        contra = le_lt(use(pa(7, j), proj(dj, 0)), H(flip(e), small))
        q = reject(contra, iff(bit(j, Z), R(j, Z)))
        law = intro_all([(j, r)], intro(dj.f, q))
        return give(target(r), Z, pr, law)

    def next_(e):
        def half(lk, eq):
            dk = use(at(row.half, k), rw(flip(eq), Y.dy, dr))
            a = H(eq, add_pos_left(k, proj(dk, 0)))
            earlier = use(inst(prev, k, H(e, a)), dk)

            def got(lx, bits):
                blank, full, range0, preserve = split(apply(at(extend, k, x), dk, lx), 4)

                def choose(high, p):
                    z = add(x, k) if high else x
                    lz = H(eq, range0) if high else lt_trans(lx, a)
                    dj = hyp(Y.dy(j))
                    lj = hyp(LT(j, r))
                    goal = iff(bit(j, z), R(j, Z))

                    def prior(lt):
                        old = use(inst(bits, j, lt), dj)
                        return combine_iff(reflect(use(inst(preserve, j, lt), dj)), old) if high else old

                    def same(e0):
                        out = both_true(full, p) if high else both_false(blank, p)
                        return rw(flip(e0), lambda f: iff(bit(f, z), R(f, Z)), out)

                    def after(lt):
                        low = apply(at(A.spacing, k, j), dk, dj, lt)
                        return absurd(left(eq, low), lj, goal)
                    out = tri(j, k, prior, same, after)
                    return give(target(r), z, lz, intro_all([(j, r)], intro(dj.f, out)))
                return by_cases(R(k, Z), lambda p: choose(True, p), lambda p: choose(False, p))
            return get(earlier, x, got)
        return with_le(use(pa(7, r), pr), lambda h: get(Y.is_even(dr, h), k, half), atone)
    case = cases(use(at(D.last, r, i), hyp(LT(r, suc(i)))),
               use(inst(prev, r, hyp(LT(r, i))), dr), next_(hyp(EQ(r, i))))
    total = induction(i, inv(i), base, wrap(suc(i), case))
    r = V(2456)
    dr = hyp(Y.dy(r))
    exists = inst(at(total, suc(r)), r, at(D.gt, r))
    # Equality of words follows from agreement at every smaller dyadic position.
    px = hyp(LT(x, r))
    py = hyp(LT(y, r))
    same = hyp(Ball(j, r, IF(Y.dy(j), iff(bit(j, x), bit(j, y)))))
    ne = hyp(-EQ(x, y))
    witness = use(many(use(at(Bi.prove(), r), dr), (x, px), (y, py)), ne)

    def got(lk, seen):
        dk, diff = split(seen)

        def last(e):
            f = both_false(proj(apply(at(extend, r, x), dr, px), 0), proj(apply(at(extend, r, y), dr, py), 0))
            return rw(flip(e), lambda z: iff(bit(z, x), bit(z, y)), f)
        agree = with_le(D.from_succ(k, r, lk), lambda l: use(inst(same, k, l), dk), last)
        return absurd(agree, diff, EQ(x, y))
    unique = intro_all([(x, r), (y, r)], intro(same.f, prove_by_contra(ne.f, get(witness, k, got), ne)))
    return gen(r, intro(dr.f, pair(use(exists, dr), unique)))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(prove())
