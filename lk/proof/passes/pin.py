"""The empty prefix is the output test on the canonical suffix, independently of the seed."""
from seedrate import *


def slot(i, r):
    return position0(BB.place(i, r), BB.params[:-1], [*F.physical, *F.coarse])


def suffix(y, i):
    v = V(2741)
    return Bex(v, F.coarse[2], conj(Y.dy(v), slot(i, v), bit(v, y)))


def assign(g, t):
    i = V(2740)
    return Bex(i, rows(F.J), AND(slot(i, t), g(i)))


def word(g, c):
    t = V(2450)
    return Ball(t, F.coarse[2], IF(Y.dy(t), iff(bit(t, c), assign(g, t))))


def evaluate(g):
    c = V(2801)
    return Bex(c, F.coarse[2], AND(word(g, c), R(sums.address(11, [*F.context, c]), W.Z)))


def pin(y):
    return evaluate(lambda i: suffix(y, i))


def prove():
    seed, body = bitdata()
    Z, O = W.Z, W.O
    k, j = V(2740), V(2802)
    y = F.y
    v = V(2801)
    t = V(2450)
    n = rows(F.J)
    u = F.coarse[2]
    true0 = W.sub(body, F.current, Z)
    record = first0(cut_bex(true0))
    read = tail(allbody(record))
    claim = tail(first0(read))
    data = rest0(cut_bex(claim))

    def original(i):
        return W.sub(data, k, i)

    def after(i):
        return suffix(y, i)
    if evaluate(original) != true0:
        difference(evaluate(original), true0)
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
    guard = pin(y)
    yes = transfer(after, original, reflect(bits))
    no = prove_by_contra(true0, transfer(original, after, bits), hyp(-guard))
    src = at(reuse.copy('seedrate'), *constants(), F.code, Z, y, *F.context)
    fs, res = open0(src, 7)
    values, unique, price, exact = split(res, 4)
    t0 = V(2262)

    def uniform(p):
        all_ = intro_all([(seed, F.N)], p)
        return intro_all([(t0, F.N)], inst(all_, t0, hyp(LT(t0, F.N))))
    rule = pair(intro(guard, use(proj(exact, 1), uniform(yes))), intro(-guard, use(proj(exact, 0), uniform(no))))
    return gens([*constants(), F.code, y, *F.context], intros(fs, rule))


if __name__ == '__main__':
    setup0(sys.argv[1])
    W.finish(prove())
