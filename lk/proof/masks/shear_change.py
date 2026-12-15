"""Variable change under a triangular shear from a uniform pair estimate."""
from shear_prefix import *
from pairednodes import locate, changegraph


def start(path):
    begin(path)
    global n, u, V0, B, e, k, l, d, y, z, a, b, c, r, p, t, i, j, Z, O, h, g, v
    n, u, V0, B, e, k, l, d, y, z, a, b, c, r, p, t, i, j = vv(3550, 18)
    Z, O = W.Z, W.O
    h, g, v = vv(3580, 3)


def test(z, a):
    return R(sums.address(35, [z]), a)


def word(i, y, a):
    w = V(3585)
    return Bex(w, u, AND(shift(i, y, w), test(w, a)))


def replace(p, q):
    tag, xs = locate(p)
    if tag == 31 and len(xs) == 2:
        return word(*xs, q)
    return R(p, q)


def prove():
    dy0 = hyp(Y.dy(u))
    available, unique, law0 = split(apply(at(reuse.copy('shear_prefix'), n, u), dy0, *map(hyp, schedule())), 3)
    temp = vv(3590, 3)
    other = intro_all([(i, u) for i in temp], many(at(unique, k), *[(w, hyp(LT(w, u))) for w in temp]))
    unique = gen(k, other)
    known = hyp(every([(y, u), (a, V0), (b, V0)], [test(y, a), test(y, b)], EQ(a, b)))
    source = at(expand.copy('togglepath', replace), n, u, V0, B, e)

    def consume(src):
        f = -W.expr[src.f][1]
        return use(src, hyp(f)), f
    source, tot = consume(source)
    source, paired = consume(source)
    req = -W.expr[source.f][1]
    li, ly, lz, la, lb = hyp(LT(i, n)), hyp(LT(y, u)), hyp(LT(z, u)), hyp(LT(a, V0)), hyp(LT(b, V0))

    def take(ld, info):
        dy, chosen = split(info)
        swap = hyp(change(u, d, y, z))
        gate0, transition = split(apply(many(law0, (i, li), (d, ld), (y, ly), (z, lz)), chosen, swap))
        target = hyp(word(suc(i), y, b))

        def compare(on):
            pt, lp = (z, lz) if on else (y, ly)
            flag = hyp(gate(i, y) if on else -gate(i, y))
            orig = hyp(word(i, pt, a))

            def second(lh, source0, lv, dest):
                left0, t0 = split(source0)
                right0, t1 = split(dest)
                moved = use(proj(use(inst(transition, v, lv), right0), int(not on)), flag)
                eq = apply(many(at(unique, i), (pt, lp), (h, lh), (v, lv)), left0, moved)
                same = rw(eq, lambda q: test(q, a), t0)
                return flip(apply(many(known, (v, lv), (a, la), (b, lb)), same, t1))
            proof = get(orig, h, lambda lh, data: get(target, v, lambda lv, dest: second(lh, data, lv, dest)))
            return intros([flag.f, orig.f], proof)
        steps = intro_all([(a, V0), (b, V0)], intro(target.f, pair(compare(True), compare(False))))
        info0 = intro_all([(y, u), (z, u)], intro(swap.f, pair(gate0, steps)))
        result = Bex(d, u, AND(Y.dy(d), changegraph(law(i, d), replace)))
        return give(result, d, ld, pair(dy, info0))
    ready = intro_all([(i, n)], get(inst(hyp(schedule()[0]), i, li), d, take))
    assert ready.f == req
    source, first = consume(use(source, ready))
    # Every empty shift is the identity by uniqueness and the all-zero flip predicate.
    j0 = V(2450)
    lj, dj = hyp(LT(j0, u)), hyp(Y.dy(j0))
    empty = mask(Z, y, j0)
    no = get(hyp(empty), t, lambda lt, data: absurd(lt, pa(5, t), -EQ(Z, Z)))
    no = prove_by_contra(empty, refl(Z), no)
    identical = boole(iff(bit(j0, y), xor(bit(j0, y), empty)), [bit(j0, y), empty], no)
    same = intro_all([(j0, u)], intro(dj.f, identical))

    def at0(lv, data):
        old = apply(many(at(unique, Z), (y, ly), (v, lv), (y, ly)), proj(data, 0), same)
        return rw(old, lambda t: test(t, a), proj(data, 1))
    first0 = get(hyp(word(Z, y, a)), v, at0)
    back = give(word(Z, y, a), y, ly, pair(same, hyp(test(y, a))))
    starts = intro_all([(y, u), (a, V0)], equiv(word(Z, y, a), test(y, a), first0, back))
    allwords = pair(available, unique)
    return gens([n, u, V0, B, e], intros([dy0.f, *schedule(), known.f, tot, paired, first], pack(allwords, starts, source)))


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(prove())
