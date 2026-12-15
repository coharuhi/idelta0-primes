"""The existential choice of the common integer is arithmetic and precedes all leaf tests."""
from top_decode import *


def exists_all(xs, f):
    for x in reversed(xs):
        f = E(x, f)
    return f


def descend(p, xs, fn):
    if not xs:
        return fn(p)
    return unpack(p, xs[0], lambda q: descend(q, xs[1:], fn))


def introduce_all(p, xs):
    for x in reversed(xs):
        p = choose(E(x, p.f), x, p)
    return p


def supply(f, xs, p):
    if not xs:
        distinguish(f, p.f)
        return p
    x, *rest = xs
    _, a, g = W.expr[f]
    return choose(f, x, supply(W.sub(g, a, x), rest, p))


def design(code):
    xs = opening_names()
    return exists_all(xs, AND(-W.expr[selected(xs).f][1], EQ(encode_tuple(xs), code)))


def prove(source):
    setup_arrays()
    fields, idx = data_fields()
    hs = outer_hs(*fields)
    full = law(source, *fields, *map(hyp, hs))
    code = V(977)
    xs = design_names()

    def close(p):
        pack0 = encode_tuple(xs)
        offered = supply(design(pack0), xs, pair(p, refl(pack0)))
        return choose(E(code, design(code)), pack0, offered)
    return gens(fields, intros(hs, descend(full, xs, close)))


if __name__ == '__main__':
    certify(prove)
