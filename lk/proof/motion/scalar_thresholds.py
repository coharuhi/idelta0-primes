"""Small indicator trees give the walk laws, a constant root, and the exact product on every cutoff."""
from motion_cuts import *
from locations import branch


def test_atom(t, y):
    return tagged(240, [t, y], W.Z)


def test_node(k, y, t, v):
    return tagged(241, [k, y, t], v)


def test_row(n, u, Q, D0, f, loc=mask_at, H=test_atom, T=test_node):
    t = V(3402)
    return Ball(t, Q, smalltree(n, u, D0, f, loc, lambda k, y, v: T(k, y, t, v), lambda y: H(t, y)))


def cutoff(Q, H, y, s):
    t = V(1460)
    return Ball(t, Q, iff(H(t, y), LT(t, s)))


def evaluate(Q, D0, T, k, y, v, frm=None):
    return scan(Q, D0, lambda t, r: T(k, y, t, r), Q, v, idx=3870, frm=frm)


def prove():
    n, u, Q, D0, f = vs = vv(1450, 5)
    y, w, a, b = V(3303), V(1705), V(3306), V(3307)
    hs = [*guards(Q, D0), LT(W.Z, u), test_row(*vs)]
    *fr, pos, rows = map(hyp, hs)
    cap = suc(mul(Q, D0))

    def match(y, ly, s, j):
        form = cutoff(Q, test_atom, y, s)
        return form, inst(hyp(form), j, hyp(LT(j, Q)))
    converted = array_to_grid(*vs, rows, test_node, mask_at, match)

    def edit(t, v):
        tag, args = locate(t)
        if tag == 22 and len(args) == 4:
            return branch(W.Z, V(3301), mask_at, *args)
        if tag == 25 and len(args) == 3:
            return test_node(*args, v)
        if tag == 27 and len(args) == 1:
            return cutoff(Q, test_atom, args[0], v)
        return R(t, v)
    src = expand.copy('thresholds', edit, lambda x: x - 3406 + 3870 if x in (3406, 3407) else x)
    proof = at(src, *frame(), Q, D0, n, u, f)
    for t in [*fr, pos, *split(converted, 5)]:
        distinguish(-W.expr[proof.f][1], t.f)
        proof = use(proof, t)
    full, step, same, top, leaf = split(proof, 5)
    renamed = [(y, u), (a, cap), (V(1462), cap)]
    top = intro_all(renamed, many(top, *slots0(renamed)))

    def node(z, v):
        return evaluate(Q, D0, test_node, n, z, v)
    idx = [(y, u), (w, u), (a, cap), (b, cap)]
    vals = [node(y, a), node(w, b)]
    v = V(1461)

    def take(lv, root):
        def read(i):
            z, lz = slots0(idx)[i]
            ref = slots0(idx)[i + 2]
            return apply(many(top, (z, lz), ref, (v, lv)), hyp(vals[i]), root)
        return trans(read(0), flip(read(1)))
    roots = get(law(full, n, at(D.gt, n), W.Z, pos), v, take)
    constant = intro_all(idx, intros(vals, roots))
    return gens([*frame(), *vs], intros(hs, pack(full, step, constant, same, leaf)))


if __name__ == '__main__':
    run(prove)
