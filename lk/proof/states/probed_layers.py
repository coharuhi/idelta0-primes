"""Install the probe construction inside the adaptive tape and under every interval and sum binder."""
from adaptive_layers import *
from lifted_word import lifted, requirements
from functools import cache


def fresh(i):
    # The probe trace is nested under a choice trace. Give its six tape indices fresh names.
    return {4030: 2850, 4031: 2851, 4032: 2852, 4033: 2853, 4043: 2854, 4044: 2855}.get(i, i)


@cache
def alpha(k):
    if k < 0:
        return -alpha(-k)
    op, *args = W.expr[k]
    if op == 'v':
        return V(fresh(args[0]))
    return W.syntax(op, *map(alpha, args))


def install(params, args):
    q, m, Q, J, C, b = fields = vv(2860, 6)

    def see(a, z, u):
        return literal(214, [q, Q, J, b, a, z], u)

    def advance(a, l, t, v):
        return literal(215, [q, Q, J, b, a, l, t], v)
    _, act = prescribed(q, Q, J, b)

    def edit(t, v):
        tag, args = PN.locate(t)
        if tag == 214 and len(args) == 2:
            return see(*args, v)
        if tag == 215 and len(args) == 3:
            return advance(*args, v)
        if tag == 209 and len(args) == 5:
            return act(*args, v)
        return R(t, v)
    slots = vv(2870, 4)
    skeleton = alpha(lifted(q, m, Q, J, C, *slots, see, advance))

    def fill(t, v):
        tag, args = PN.locate(t)
        if tag != 213 or len(args) != 7:
            return R(t, v)
        result = skeleton
        for x, y in zip(slots, [*args[4:], v]):
            result = W.sub(result, x, y)
        return result

    def open0(name, mapper, values, rename=None):
        instance = expand.copy(name, mapper, rename)
        return at(gens(fields, at(instance, *values)), *args)
    smaller = open0('lifted_word', edit, args, fresh)
    print("numeric probe instance", W.proofs, flush=True)
    larger = open0('adaptive_layers', fill, params)
    print("nested probe traces", W.proofs, flush=True)
    return smaller, larger


def prove():
    b, q, Q, J = IB.b, IB.q, IB.Q, IB.J
    m, gamma = vv(1400, 2)
    d, aux = V(976), V(977)
    params = [b, *AC.frm, aux, q, Q, J, d, m, gamma]
    _, C, A, e = sizes(q, d)
    small, large = install(params, [q, m, Q, J, C, b])
    hs = conditions(large, 20)
    old = hs.pop()
    facts = conditions(small, 12)
    assert hs[12:17] == facts[:5]
    dy = hyp(hs[14])
    dQ = proj(hyp(hs[15]), 0)
    fee = apply(at(reuse.copy('fees'), b, q, J, Q, d, gamma), hyp(hs[8]), hyp(hs[9]), dy, dQ, hyp(hs[10]), hyp(hs[11]))
    dC, _, _, room, _, _, _ = split(fee, 7)
    before, trees = parts(old, 2)
    need = hyp(AND(conj(*facts[-5:]), trees))
    data = split(proj(need, 0), 5)
    proved = apply(small, *map(hyp, facts[:5]), proj(dC, 0), room, *data)
    assert proved.f == before
    out = apply(large, *map(hyp, hs), pair(proved, proj(need, 1)))
    return gens(params, intros([*hs, need.f], out))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
