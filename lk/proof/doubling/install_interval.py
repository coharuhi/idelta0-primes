"""Install a single family of aligned trees in all three remaining interval slots."""
from top_decode import *
from sized_gates import scale
from domains import rank, valid0
from height import floor_size
from precision import power
from book_site import raw_image, endpoint0, lifted, alpha, view, machine, outcome, image0
from forest_leaves import hit_affine, hit_joint


def choice(g, a, b):
    return AND(IF(g, a), IF(-g, b))


def main_key(j, p, i, level):
    return [num(3), j, p, i, level, W.Z, W.Z, W.Z]


def alternate(t, j, p, i, Y, c, l, a):
    return [t, j, p, i, Y, c, l, a]


def tree_slot(ctx, key):
    return lambda t, k, v: tagged(336, [*ctx, *key, t, k], v)


def section_width(h):
    return floor_size(radix(up(h)))


def at_main(ctx, j, p, level, i):
    return tree_slot(ctx, main_key(j, p, i, level))


def at_root(ctx, j, p, level, i, v):
    h, b, Q, J, r, aux = ctx
    X = V(3895)
    q = radix(up(h))
    root = at_main(ctx, j, p, level, i)(mul(floor_size(q), X), W.Z, v)
    return Bex(X, suc(Q), AND(rank(q, suc(up(h)), j, X), root))


def parent(ctx, j, p, level, i, N):
    node = at_main(ctx, j, p, level, i)
    return lambda t, k, v: choice(EQ(t, N), at_root(ctx, j, p, level, i, v), node(t, k, v))


def appended(ctx, p, a):
    return add(mul(rep(radix(up(ctx[0])), 16), p), a)


def other_tree(ctx, j, p, i, Y, kind, c, l, a, t, k, v):
    q = radix(up(ctx[0]))
    main = at_main(ctx, j, appended(ctx, p, a), suc(j), i)(t, k, v)
    aux = tree_slot(ctx, alternate(kind, j, p, i, Y, c, l, a))(t, k, v)
    return choice(AND(EQ(kind, W.Z), EQ(c, q)), main, aux)


def col(ctx, j, p, i, Y, kind, c, l, a):
    q = radix(up(ctx[0]))
    M = mul(floor_size(q), Y)

    def node(t, k, v):
        gate = conj(EQ(kind, W.Z), EQ(c, q), EQ(t, M))
        main = at_root(ctx, j, appended(ctx, p, a), suc(j), i, v)
        aux = other_tree(ctx, j, p, i, Y, kind, c, l, a, t, k, v)
        return choice(gate, main, aux)
    return node


@cache
def install_atom(x, v):
    tag, args = locate(x)
    if tag in (176, 185, 204) and len(args) == {176: 21, 185: 23, 204: 27}[tag]:
        ctx = [args[i] for i in [0, 4, 7, 8, 16, 5]]
        tail = args[17:]
        if tag == 176:
            return at_root(ctx, *tail, v)
        if tag == 185:
            return at_main(ctx, *tail[:4])(*tail[4:], v)
        return other_tree(ctx, *tail, v)
    return R(x, v)


def prove():
    final = expand.copy('final', install_atom)
    assert W.expr[final.f][2] == statement('doubling')
    return final


if __name__ == '__main__':
    run(prove)
