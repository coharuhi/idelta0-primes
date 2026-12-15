"""Install the actual interval formulas in the singleton, initial and union estimates."""
from forest_union import *
from images import endpoint, image0, top_tests, singleton, respects
import forest_union as FU, tree_blocks as B, forest as F


def warm(path):
    prepare0(path)
    for name in 'Z O q m J Q N A g t k v w x y u r l a h b z T c G eq adj derive rad dmax top first slots n amount limit guard frm cap'.split():
        globals()[name] = getattr(FU, name)
    global b, i, s
    b, i, s = vv(1390, 3)


def event(s, i):
    return lambda z: image0(endpoint, b, s, i, z)


def rowmark(s, i, n, a):
    return event(s, add(mul(n, i), a))


def change(f, tg=179):
    def edit(t, v):
        tag, args = PN.locate(t)
        if v == Z and tag == tg and len(args) == 1:
            return f(args[0])
        return R(t, v)
    return edit


def prove():
    point, cov, _, initial = split(at(reuse.copy('images'), b, N), 4)

    def single():
        pred = event(O, i)
        run = at(expand.copy('segment', change(pred)), *rad)
        cond = [*first, laws(root, pred)]
        av, one, unit, _ = split(apply(run, *map(hyp, cond)), 4)
        eq = apply(at(point, i), hyp(respects(endpoint, b, N)), hyp(singleton(b, i)))
        bound = use(unit, eq)
        return gen(i, intros([*cond, respects(endpoint, b, N)], pack(av, one, intro(singleton(b, i), bound))))

    def top0():
        pred = event(s, Z)
        run = at(expand.copy('segment', change(pred)), *rad)
        cond = [*first, laws(root, pred)]
        av, one, _, low = split(apply(run, *map(hyp, cond)), 4)
        id0, all0 = map(hyp, top_tests(endpoint, b, s))
        cmp = apply(at(low, twice(b)), hyp(LE(twice(b), N)), apply(at(initial, s), id0, all0))
        return gen(s, intros([*cond, LE(twice(b), N), id0.f], pack(av, one, intro(all0.f, cmp))))

    def full0():
        def edit(t, v):
            tag, args = PN.locate(t)
            if tag == 183 and len(args) == 2 and v == Z:
                return rowmark(s, i, n, args[0])(args[1])
            return change(event(mul(n, s), i))(t, v)
        run = at(expand.copy('forest_union', edit), *frm, *rad, n)
        child = Ball(a, n, laws(column(a), rowmark(s, i, n, a)))
        hs = [*guard, *first, laws(root, event(mul(n, s), i)), child, LT(Z, s)]
        claim = use(at(cov, i, n, s), hyp(hs[-1]))
        ans = apply(run, *map(hyp, hs[:-1]), claim)
        return gens([*frm, s, i, n], intros(hs, ans))
    top1 = single()
    print("singleton", W.proofs, flush=True)
    top2 = top0()
    print("initial", W.proofs, flush=True)
    top3 = full0()
    return gens([*rad, b], pack(top1, top2, top3))


if __name__ == '__main__':
    warm(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
