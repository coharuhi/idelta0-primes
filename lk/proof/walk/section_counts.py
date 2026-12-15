"""Start the lazy walk at a section of the actual adaptive image used in S383."""
from sized_gates import *
from adaptive import endpoint0
from images import image0
from lifted_word import lifted
from probed_layers import alpha
from rank_instance import expand, locate, view, machine


def section(h, b, m, J, Q, Y, j, p, r, i, c):
    q = radix(up(h))
    pred = suc(up(h))
    C = floor_size(q)
    M, N = mul(C, Y), lift_size(Q, C)

    def see(a, z, t):
        return view(rep(q, 3), N, a, z, t)

    def step(a, l, s, t):
        return machine(q, b, rep(q, 15), a, l, s, t)
    # Freshen just the inner probe tape before inserting the outer tape indices.
    slots = vv(2870, 4)
    program = alpha(lifted(q, pred, Q, J, C, *slots, see, step))

    def fixed(*args):
        f = program
        for key, x in zip(slots, args):
            f = W.sub(f, key, x)
        return f

    def source(x, v):
        return endpoint0(q, pred, Q, J, C, suc(j), p, x, v, fixed)
    return lambda u: image0(source, b, mul(r, Y), i, add(mul(M, c), u))


def prove():
    W.subst_lemma = cache(W.subst_lemma)
    params = vv(2060, 11)
    mark = section(*params)

    @cache
    def edit(x, v):
        k, values = locate(x)
        if k == 220:
            assert len(values) == 1 and v == W.Z
            return mark(*values)
        return R(x, v)
    # S383 uses variable 1844 for the final hit witness.
    instanced = expand.copy('counts_shared', edit, lambda x: 1844 if x == 2990 else x)
    return gens(params, at(instanced, *params[:6]))


if __name__ == '__main__':
    main(prove)
