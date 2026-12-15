"""Generate two ordinary LK implications used to compose interval proofs."""
from common_anchor import *
from supply import hold
import chain as Ch


def setup0(path):
    global body, p
    Ch.init_chain(path)
    p = V(538)
    f = hold('grow').f
    for _ in range(7):
        f = -W.expr[-f][2]
    for _ in range(9):
        f = W.expr[f][2]
    body = -W.expr[f][1]


def contract(label, length, cap):
    @cache
    def rename(f):
        if f < 0:
            return -rename(-f)
        if f == Ch.L:
            return length
        if f == Ch.A:
            return cap
        op, *fields = W.expr[f]
        if op == 'v':
            return f
        if op == 'R':
            tag, args = parts(fields[0])
            assert tag in (0, 1)
            if tag == 0:
                return f
            assert args[:5] == Ch.params
            return R(address(label, [*Ch.params, *args[5:]]), fields[1])
        return W.syntax(op, *(rename(a) for a in fields))
    return rename(body)


def compose():
    L, A = Ch.L, Ch.A
    first = contract(2, L, A)
    mid = contract(3, mul(p, L), mul(p, A))
    last = contract(4, mul(p, mul(p, L)), mul(p, mul(p, A)))
    f, g = IF(first, mid), IF(mid, last)
    out = use(hyp(g), use(hyp(f), hyp(first)))
    out = rw(flip(pa(11, p, p, L)), lambda t: contract(4, t, mul(p, mul(p, A))), out)
    out = rw(flip(pa(11, p, p, A)), lambda t: contract(4, mul(mul(p, p), L), t), out)
    return gens([*Ch.params, L, A, p], intros([f, g, first], out))


def seal():
    K = Ch.K
    first = contract(2, W.O, K)
    last = contract(4, mul(p, W.O), mul(p, K))
    step = IF(first, last)
    source = use(hyp(step), hyp(first))
    out = rw(pa(10, p), lambda t: contract(4, t, mul(p, K)), source)
    return gens([*Ch.params, p], intros([first, step], out))


if __name__ == '__main__':
    setup0(sys.argv[1])
    W.finish(compose())
