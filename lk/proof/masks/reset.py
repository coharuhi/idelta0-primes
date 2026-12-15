"""At level k clear only the designated bits of index strictly below k."""
from halves import *
import sums
from linearorder import every


def setup(path):
    A.init0(path)
    global n, u, k, y, d, z, l, r, m, w, i, j, t, h, p, q, a, b, Z, O
    n, u, k, y, d, z, l, r, m, w, i, j, t, h, p, q, a, b = vv(3620, 18)
    Z, O = sums.Z, sums.O = W.Z, W.O


def loc(i, d):
    return R(sums.address(4, [i]), d)


def layout(n, u):
    k, l, i, j = vv(3055, 4)
    supplies = Ball(k, n, Bex(i, u, AND(Y.dy(i), loc(k, i))))
    same = every([(k, n), (i, u), (j, u)], [loc(k, i), loc(k, j)], EQ(i, j))
    diff = every([(k, n), (l, n), (i, u)], [loc(k, i), loc(l, i)], EQ(k, l))
    return [supplies, same, diff]


def clear(k, i):
    a = V(3640)
    return Bex(a, k, loc(a, i))


def keep(k, y, i):
    return AND(bit(i, y), -clear(k, i))


def clean(k, y, z):
    i = V(2450)
    return Ball(i, u, IF(Y.dy(i), iff(bit(i, z), keep(k, y, i))))


def prove():
    dy0 = hyp(Y.dy(u))
    each, one, different = map(hyp, layout(n, u))

    def substitute(a, b):
        return keep(k, y, a) if b == Z else R(a, b)
    total, equal = split(use(at(expand.copy('cube', substitute), u), dy0))

    def move0(lz, proof):
        return give(Bex(z, u, clean(k, y, z)), z, lz, proof)
    all_ = gens([k, y], get(total, z, move0))
    J = V(2450)
    lj, dj = hyp(LT(J, u)), hyp(Y.dy(J))
    ly, lz, ld, ll, lr, lw = [hyp(LT(x, u)) for x in (y, z, d, l, r, w)]
    lk = hyp(LT(k, n))

    def at0(f):
        return use(inst(f, J, lj), dj)

    def ext(s, ls, t, lt, same):
        bits = intro_all([(J, u)], intro(dj.f, same))
        return use(many(equal, (s, ls), (t, lt)), bits)
    p0, p1 = hyp(clean(k, y, z)), hyp(clean(k, y, l))
    equiv0 = combine_iff(at0(p0), reflect(at0(p1)))
    single = gens([k, y], intro_all([(z, u), (l, u)], intros([p0.f, p1.f], ext(z, lz, l, ll, equiv0))))
    empty = clear(Z, J)
    no = get(hyp(empty), i, lambda li, _: absurd(li, pa(5, i), -EQ(Z, Z)))
    no = prove_by_contra(empty, refl(Z), no)
    yes = boole(iff(bit(J, y), keep(Z, y, J)), [bit(J, y), empty], no)
    initial = gen(y, intro_all([(J, u)], intro(dj.f, yes)))
    slot = hyp(loc(k, d))
    flip0 = hyp(change(u, d, y, z))
    bit0 = at0(flip0)
    mark = EQ(J, d)
    eq = hyp(mark)
    new = clear(suc(k), J)
    before = clear(k, J)

    def found(li, g):
        same = hyp(EQ(i, k))
        old = apply(many(one, (k, lk), (d, ld), (J, lj)), slot, rw(same, lambda a: loc(a, J), g))
        x0 = prove_by_contra(-OR(before, mark), flip(old), proj(hyp(-OR(before, mark)), 1))
        x1 = either(give(before, i, hyp(LT(i, k)), g), mark, False)
        return cases(use(at(D.last, i, k), li), x1, x0)
    first = get(hyp(new), i, found)
    left0 = get(hyp(before), i, lambda li, f: give(new, i, lt_trans(li, at(D.gt, k)), f))
    right0 = give(new, k, at(D.gt, k), rw(flip(eq), lambda a: loc(k, a), slot))
    neweq = equiv(new, OR(before, mark), first, cases(hyp(OR(before, mark)), left0, right0))

    def outside(li, g):
        data = rw(eq, lambda t: loc(i, t), g)
        clash = apply(many(different, (i, lt_trans(li, lk)), (k, lk), (d, ld)), data, slot)
        return prove_by_contra(mark, clash, neq(li))
    gone = intro(before, get(hyp(before), i, outside))

    def children(chosen):
        main = hyp(clean(suc(k), y, w))
        old = hyp(clean(k, y, l))
        other = hyp(clean(k, z, r))
        bitflag = hyp(bit(d, y) if chosen else -bit(d, y))
        tie = intro(mark, rw(flip(eq), lambda h: bit(h, y) if chosen else -bit(h, y), bitflag))
        keep0 = at0(other if chosen else old)
        atoms = [bit(J, y), bit(J, z), bit(J, w), bit(J, r if chosen else l), before, new, mark]
        same = boole(iff(bit(J, w), bit(J, r if chosen else l)), atoms, at0(main), keep0, neweq, bit0, tie)
        return ext(w, lw, r if chosen else l, lr if chosen else ll, same)
    parent = hyp(clean(suc(k), y, w))
    left0 = hyp(clean(k, y, l))
    right0 = hyp(clean(k, z, r))
    pair0 = boole(iff(bit(J, r), xor(bit(J, l), mark)),
            [bit(J, l), bit(J, r), bit(J, y), bit(J, z), before, mark], at0(left0), at0(right0), bit0, gone)
    matched = intro_all([(J, u)], intro(dj.f, pair0))

    def right_or(g):
        return prove_by_contra(-OR(EQ(w, l), EQ(w, r)), children(True), proj(hyp(-OR(EQ(w, l), EQ(w, r))), 1))
    same = by_cases(bit(d, y), right_or, lambda _: either(children(False), EQ(w, r), False))
    branch = intro_all([(k, n), (d, u), (y, u), (z, u), (w, u), (l, u), (r, u)], intros(
                 [slot.f, flip0.f, parent.f, left0.f, right0.f], pair(same, matched)))
    li = hyp(LT(i, k))

    def marked(f):
        yes = rw(flip(eq), lambda q: loc(k, q), slot)
        return give(clear(i, J), k, f, yes)
    later = hyp(LT(k, i))
    overlap = intro(mark, marked(later))
    kept = hyp(clean(i, y, w))
    kept0 = hyp(clean(i, z, l))
    fixed = boole(iff(bit(J, w), bit(J, l)), [bit(J, w), bit(J, l), bit(J, y), bit(J, z), mark, clear(i, J)],
        at0(kept), at0(kept0), overlap, bit0)
    hidden = gen(i, intro_all([(k, n), (d, u), (y, u), (z, u), (w, u), (l, u)], intros(
        [later.f, slot.f, flip0.f, kept.f, kept0.f], ext(w, lw, l, ll, fixed))))
    return gens([n, u], intros([dy0.f, *layout(n, u)], pack(all_, single, initial, branch, hidden)))


if __name__ == '__main__':
    setup(sys.argv[1])
    W.finish(prove())
