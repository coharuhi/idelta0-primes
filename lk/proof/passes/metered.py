"""One value graph for the actual two-pass prefixes, with exact empty-prefix evaluation."""
from doublepass import *
from seedcost import power6


def declare(path):
    prepare(path)
    global j, u, y, a, b, code, gs, extra0, N
    j = L.j
    u = B1.u
    y, a, b, code = B1.y, B1.ex, B1.ey, B1.code
    gs, _ = open0(at(load_goal('doublepass'), *B1.allargs), 51)
    extra0 = [*B1.allargs, code, j, y, a, b]
    N = power6(up(mul(S.r, S.q), 20))


def rateinfo(host):
    meter = host('seedrate', S.output(S.hard))
    args = [*B1.h0, code, S.width, W.Z, j, y, a, b]
    q = proj(hyp(gs[5]), 0)

    def prod(f, g):
        t = D.data(f)[1]
        return L0(pa(9, t), D.mul_l(f, g))
    L0 = D.L
    qr = q
    for _ in range(5):
        qr = span.pos2(qr)
    pos = prod(qr, q)
    for _ in range(21):
        pos = span.pos2(pos)
    total = prod(pos, prod(pos, pos))
    assert total.f == LT(W.Z, N)
    entry = apply(at(meter, *args), *map(hyp, [*gs[:5], gs[6]]), total)
    return split(entry, 4)


def prove():
    observed, unique, price, ends = rateinfo(expand.copy)
    seed, g = testbody(observed.f)
    test = W.sub(g, j, W.Z)
    raw = first0(cut_bex(test))
    data = rest0(cut_bex(tail(first0(tail(allbody(raw))))))

    def setbit(x, y):
        if y == W.Z:
            try:
                op, zs = parts(x)
            except (ValueError, AssertionError, IndexError):
                return R(x, y)
            if op == 7:
                return W.sub(data, V(2740), zs[0])
        return R(x, y)
    create = proj(apply(at(expand.copy('wordform', setbit, lambda i: 1527 if i == 2000 else i), *S.physical, *S.coarse, S.width), *map(hyp, guards0(gs))), 0)
    v = V(1487)
    link = at(expand.copy('endtag', insert_hard(S.hard)), *S.params, y, a, b, v)
    yes, no = split(link)
    goal = tail(yes.f)

    def positive(lv, record):
        return give(test, v, lv, pair(record, use(no, hyp(goal))))

    def negative(lv, record):
        return use(yes, proj(record, 1))
    true = get(create, v, positive)
    false = prove_by_contra(test, get(hyp(test), v, negative), hyp(-goal))
    t = V(2262)

    def across(proof):
        return intro_all([(t, N)], inst(intro_all([(seed, N)], proof), t, hyp(LT(t, N))))
    rules = at(gen(j, ends), W.Z)
    yes0 = use(proj(rules, 1), across(true))
    no0 = use(proj(rules, 0), across(false))
    exact = pair(intro(goal, yes0), intro(-goal, no0))
    result = pack(observed, unique, exact)
    return gens(extra0, intros(gs, result))


if __name__ == '__main__':
    declare(sys.argv[1])
    W.finish(prove())
