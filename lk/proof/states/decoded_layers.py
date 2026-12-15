"""Use the universal walk directly inside every interval and independent-pair test."""
from adaptive_layers import *
from universal_walk import outcome, lift_size


def prove():
    b, q, Q, J = IB.b, IB.q, IB.Q, IB.J
    m, gamma = vv(1400, 2)
    d, aux = V(976), V(977)
    params = [b, *AC.frm, aux, q, Q, J, d, m, gamma]
    _, C, A, e = sizes(q, d)
    q0, Q0, J0, b0, C0 = fields = vv(2890, 5)
    K, B, N = rep(q0, 16), rep(q0, 15), lift_size(Q0, C0)

    def obs(a, z, s):
        return literal(214, [q0, Q0, J0, b0, a, z], s)

    def act(P, a, w, s, t):
        return literal(216, [q0, Q0, J0, b0, P, a, w, s], t)

    def edit(t, v):
        tag, args = PN.locate(t)
        if tag == 214 and len(args) == 2:
            return obs(*args, v)
        if tag == 216 and len(args) == 4:
            return act(*args, v)
        return R(t, v)

    def fill(t, v):
        tag, args = PN.locate(t)
        if tag == 209 and len(args) == 9:
            j, Y, w, P, y = args[4:]
            return outcome(K, N, mul(C0, Y), P, w, y, v, obs, act)
        if tag == 215 and len(args) == 7:
            return act(B, *args[4:], v)
        return R(t, v)

    def insert(name, mapper, values):
        pr = at(expand.copy(name, mapper), *values)
        return at(gens(fields, pr), q, Q, J, b, C)
    fit = insert('universal_walk', edit, [q, m, Q, J, C])
    large = insert('probed_layers', fill, params)
    hs = conditions(large, 20)
    old = hs.pop()
    given, trees = parts(old, 2)
    *first, claim = parts(given, 5)
    assert claim == fit.f
    need = hyp(AND(conj(*first), trees))
    result = apply(large, *map(hyp, hs), pair(pack(*split(proj(need, 0), 4), fit), proj(need, 1)))
    return gens(params, intros([*hs, need.f], result))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
