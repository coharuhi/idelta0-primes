"""Canonical encoding of an arbitrary bounded prescription on mixed-radix positions."""
from bitappend import *
import bitblocks as BB, inst as expand, sums


def init(path):
    global Z, O, u, N
    BB.init(path)
    Z, O, u, N = W.Z, W.O, BB.u, BB.total
    sums.Z, sums.O = Z, O


def wanted(j):
    return R(sums.address(7, [j]), W.Z)


def assign(t):
    j = V(2740)
    return Bex(j, N, AND(BB.place(j, t), wanted(j)))


def reads(c, j):
    t = V(2741)
    return Bex(t, u, conj(Y.dy(t), BB.place(j, t), bit(t, c)))


def encodes(c):
    t = V(2450)
    return Ball(t, u, IF(Y.dy(t), iff(bit(t, c), assign(t))))


def prove():
    c, e, t, r, j = vv(2742, 5)
    guards = list(map(hyp, BB.required))
    dy = guards[8]
    total, inject = split(apply(at(reuse.copy('bitblocks'), *BB.params), *guards))

    def atom(x, y):
        return assign(x) if y == Z else R(x, y)
    exists, unique = split(use(at(expand.copy('cube', atom), u), dy))
    hc, he = hyp(encodes(c)), hyp(encodes(e))

    def at0(f, t, lt, dt):
        return use(inst(f, t, lt), dt)
    dt = hyp(Y.dy(t))
    lt = hyp(LT(t, u))
    matched = combine_iff(at0(hc, t, lt, dt), reflect(at0(he, t, lt, dt)))
    same = intro_all([(t, u)], intro(dt.f, matched))
    lc, le = hyp(LT(c, u)), hyp(LT(e, u))
    # Match the binder of the extensionality clause.
    k = V(2450)
    same = intro_all([(k, u)], inst(same, k, hyp(LT(k, u))))
    eq = use(many(unique, (c, lc), (e, le)), same)
    uniqueness = intro_all([(c, u), (e, u)], intros([hc.f, he.f], eq))
    lj = hyp(LT(j, N))

    def read_bit(lt, info):
        dt, slot, on = split(info, 3)
        seen = use(proj(at0(hc, t, lt, dt), 0), on)

        def select(lr, facts):
            other, truth = split(facts)
            eq = apply(many(inject, (r, lr), (j, lj), (t, lt)), other, slot)
            return rw(eq, wanted, truth)
        return get(seen, r, select)
    forward = get(hyp(reads(c, j)), t, read_bit)

    def set_bit(lt, position):
        dt, slot = split(position)
        witness = give(assign(t), j, lj, pair(slot, hyp(wanted(j))))
        on = use(proj(at0(hc, t, lt, dt), 1), witness)
        return give(reads(c, j), t, lt, pack(dt, slot, on))
    backward = get(inst(total, j, lj), t, set_bit)
    law = equiv(reads(c, j), wanted(j), forward, backward)
    readback = gen(c, intro(hc.f, intro_all([(j, N)], law)))
    return gens(BB.params, intros(BB.required, pack(exists, uniqueness, readback)))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())
