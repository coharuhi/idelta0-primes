"""The guarded second output test at the empty prefix ignores the input word."""
from projected import *
from readroot import first0, tail, allbody, rest0, arg
import projected as U2


def assign(g, t):
    i = V(2740)
    return Bex(i, U2.n, AND(BB.place(i, t), g(i)))


def word(g, c):
    t = V(2450)
    return Ball(t, U2.u, IF(Y.dy(t), iff(bit(t, c), assign(g, t))))


def evaluate(g):
    c = V(2801)
    return Bex(c, U2.u, AND(word(g, c), R(sums.address(11, [a, b, W.Z, W.Z, c]), W.Z)))


def prove():
    global a, b
    seed, y, a, b = vv(1480, 4)
    Z, O = W.Z, W.O
    k, j = V(2740), V(2802)
    v = V(2801)
    t = V(2450)
    n = U2.n
    u = U2.u
    true0 = U2.U(Z, y, a, b, seed)
    record = first0(cut_bex(true0))
    read = tail(allbody(record))
    claim = tail(first0(read))
    data = rest0(cut_bex(claim))

    def original(i):
        return W.sub(data, k, i)

    def after(i):
        return WF.reads(y, i)
    assert evaluate(original) == true0
    earlier, later = split(hyp(original(j)))
    flag = arg(earlier.f)
    base = intro(flag, absurd(hyp(flag), pa(5, j), tail(earlier.f)))
    done = pair(base, intro(pa(5, j).f, hyp(after(j))))
    agree = equiv(original(j), after(j), use(later, pa(5, j)), done)

    def here(g, h, way):
        def choose(lj, pr):
            fact = use(proj(agree, way), proj(pr, 1))
            return give(assign(h, t), j, lj, pair(proj(pr, 0), fact))
        return get(hyp(assign(g, t)), j, choose)
    bits = equiv(assign(original, t), assign(after, t), here(original, after, 0), here(after, original, 1))

    def transfer(g, h, rel):
        def swap(lv, record):
            lt, dt = hyp(LT(t, u)), hyp(Y.dy(t))
            hit = use(inst(proj(record, 0), t, lt), dt)
            new = intro_all([(t, u)], intro(dt.f, combine_iff(hit, rel)))
            return give(evaluate(h), v, lv, pair(new, proj(record, 1)))
        return get(hyp(evaluate(g)), v, swap)

    eq = equiv(true0, evaluate(after), transfer(original, after, bits), transfer(after, original, reflect(bits)))
    link = combine_iff(untag([Z, y, a, b, seed]), eq)
    return gens([*U2.params, y, a, b, seed], link)


if __name__ == '__main__':
    U2.setup(sys.argv[1])
    W.finish(prove())
