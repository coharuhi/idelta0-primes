"""One orthogonality certificate using a signed pair graph and two indicator families."""
from pair_columns import *
import pair_columns as PC


def prove():
    host = at(reuse.copy('pair_columns'), PC.q, PC.u, PC.comp)
    hs, host = elims(host, 3)
    eq, *singles, law = split(host, 6)

    def edit(t, v):
        tag, fields = locate(t)
        if tag in (48, 49) and len(fields) == 2:
            return projection(tag - 48, *fields, v)
        return R(t, v)
    trial = at(expand.copy('product_grid', edit, lambda t: 912 if t == 850 else t), *PC.args, PC.n, PC.u, PC.comp, PC.unit, PC.e)
    pre, trial = elims(trial, 15)
    tests, trial = elims(apply(trial, *singles), 2)
    result = use(trial, law)
    return gens([*PC.args, PC.n, PC.u, PC.comp, PC.unit, PC.e], intros([*pre, *hs, *tests], pair(eq, result)))


if __name__ == '__main__':
    init_cols(sys.argv[1])
    W.finish(prove())
