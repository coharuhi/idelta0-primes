"""Install eight copies of the unchanged input in the general sixteen-column proof."""
from word_average import *


def prove():
    n, Z, O, k = AC.N, AC.Z, AC.O, num(16)
    M = mul(k, n)

    def edit(t, v):
        tag, args = PN.locate(t)
        if v == Z and tag in range(153, 160) and len(args) == 1:
            return column(0)(args[0])
        return R(t, v)
    j = V(711)
    pred = lambda i: column(0 if i < 8 else i)
    links = [Ball(j, n, bidir(tiled(add(mul(k, j), num(i))), pred(i)(j))) for i in range(16)]
    hs = [*frame0([M, n]), LT(Z, n), *links]
    all0 = apply(at(expand.copy('word_average', edit), *AC.frm, n), *map(hyp, hs))
    *yes0, last = split(all0, 18)
    nxt, old, *moves = vv(870, 10)
    read = [nxt] + [old] * 8 + moves
    bounds = [(x, bound(n)) for x in read]
    fs = [marked] + [pred(i) for i in range(16)]
    data = [count(n, f, x) for x, f in zip(read, fs)]
    raw = apply(many(last, *[(x, hyp(LT(x, u))) for x, u in bounds]), *map(hyp, data))
    eq, _, _ = setup_normal()
    simple = trans(raw, eq(total(read[1:]), add(mul(num(8), old), total(moves))))
    final = intro_all([bounds[0], *bounds[8:]], intros([data[0], *data[8:]], simple))
    return gens([*AC.frm, n], intros(hs, pack(yes0[0], *yes0[8:], final)))


if __name__ == '__main__':
    setup_state(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
