"""Supply a product permutation by two independent Boolean masks."""
from designed import *
import xormask as XM


def run():
    layout, p = get_layout()
    params = list(vs(172, 9)) + [p, V(181)]
    head = parameters()[0]
    row = layout[18]
    n, e, limit, c, *roots = times = [V(2102), *vs(2105, 6)]
    z = V(2112)
    s = V(185)

    def substitute(a, b):
        if b == W.Z:
            try:
                op, args = parts(a)
            except (ValueError, AssertionError, IndexError):
                return R(a, b)
            if op in (63, 64) and len(args) == 3:
                label, x, y = args
                size = span.up(suc(s), 5) if op == 63 else suc(s)
                return XM.graph(size, lambda j: tagged(op, label, j), x, y)
        return R(a, b)
    # First instantiate the fresh symbol of the mask size with a separate
    # free parameter. It is identified with the field predecessor only after
    # the original field quantifier has been removed.
    left = expand.copy('masked_link', substitute)
    right0 = expand.copy('revised', substitute)
    base = at(use(at(left, head[0]), right0), *head[1:], *params, row)
    guards, core = guards_of(at(gen(s, base), p))
    assert len(guards) == 27
    hs, out = guards_of(at(core, *times))
    dy = split(hyp(guards[0]), 22)[17]
    q = suc(p)
    assert dy.f == smooth.dy(q)
    smooth.two = twice(W.O)
    prod = smooth.products()
    r = q
    dy0 = dy
    for _ in range(5):
        dy0 = use(at(use(at(prod, r), dy0), r), dy0)
        r = mul(r, r)

    def provided(size, proof, op):
        cap = V(186)

        def mapper(a, b):
            return tagged(op, cap, a) if b == W.Z else R(a, b)
        return use(at(gen(cap, expand.copy('xormask', mapper)), z, size), proof)
    first_perm = provided(r, dy0, 63)
    second_perm = provided(q, dy, 64)
    old = hs[11]
    needed = Ball(z, limit, rest(rest(body(old))))
    legal = hyp(LT(z, limit))
    new = intro_all([(z, limit)], pack(first_perm, second_perm, inst(hyp(needed), z, legal)))
    assert new.f == old
    summary = gens(times, intros([*hs[:11], needed, *hs[12:]], cut(new, out)))
    return gens([*head, *params, row], intros(guards, summary))


if __name__ == '__main__':
    M.init(sys.argv[1])
    W.finish(run())
