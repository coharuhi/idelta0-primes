"""Use the interval graph itself at the full width of every tree, including inside short sums."""
from image_laws import *
import image_laws as IL


def prepare(path):
    warm(path)
    for name in 'Z O q m J Q N A g t k v w x y u r l a h b z T c G eq adj derive rad dmax top first slots n amount limit guard frm cap i s'.split():
        globals()[name] = getattr(IL, name)


def crown(v):
    return literal(189, [], v)


def twig(a, v):
    return literal(190, [a], v)


def grafted(N, t, f, g):
    return AND(IF(EQ(t, N), f), IF(-EQ(t, N), g))


def take(N, p):
    return use(proj(p, 0), refl(N))


def plant(N, p, g):
    f = EQ(N, N)
    return pair(intro(f, p), intro(-f, absurd(refl(N), hyp(-f), g)))


def tree0(t, k, v):
    return grafted(N, t, crown(v), root(t, k, v))


def leaf0(a, t, k, v):
    return grafted(N, t, twig(a, v), cell(a, t, k, v))


def prove():
    M = V(1407)

    def edit(t, v):
        tag, args = PN.locate(t)
        if tag == 180 and len(args) == 2:
            return grafted(M, args[0], crown(v), R(t, v))
        if tag == 182 and len(args) == 3:
            return grafted(M, args[1], twig(args[0], v), R(t, v))
        return R(t, v)
    run = at(gen(M, at(expand.copy('image_laws', edit), *rad, b)), N)
    one, initial, union = split(run, 3)
    print("image", W.proofs, flush=True)
    lv = hyp(LT(v, cap))
    gv = hyp(crown(v))
    raw = plant(N, gv, root(N, Z, v))

    def singles():
        hs = [*first, laws(tree0, event(O, i)), respects(endpoint, b, N)]
        av, solo, cmp = split(apply(at(one, i), *map(hyp, hs)), 3)
        ok = hyp(singleton(b, i))
        small = use(inst(use(cmp, ok), v, lv), raw)
        return gen(i, intros(hs, intro(ok.f, intro_all([(v, cap)], intro(gv.f, small)))))

    def upper():
        hs = [*first, laws(tree0, event(s, Z)), LE(twice(b), N), top_tests(endpoint, b, s)[0]]
        av, solo, cmp = split(apply(at(initial, s), *map(hyp, hs)), 3)
        ok = hyp(top_tests(endpoint, b, s)[1])
        small = use(inst(use(cmp, ok), v, lv), raw)
        have = get(av, v, lambda l, p: give(Bex(v, cap, crown(v)), v, l, take(N, p)))
        return gen(s, intros(hs, pair(have, intro(ok.f, intro_all([(v, cap)], intro(gv.f, small))))))

    def forest0():
        children = Ball(a, n, laws(lambda t, k, v: leaf0(a, t, k, v), rowmark(s, i, n, a)))
        hs = [*guard, *first, laws(tree0, event(mul(n, s), i)), children, LT(Z, s)]
        reg, _, cmp = split(apply(at(union, *frm, s, i, n), *map(hyp, hs)), 3)

        def f(a, v):
            return leaf0(a, N, Z, v)

        def adapt(t, v):
            tag, args = PN.locate(t)
            if tag == 187 and len(args) == 1:
                return grafted(M, M, twig(*args, v), cell(*args, M, Z, v))
            if tag == 188 and len(args) == 1:
                return twig(*args, v)
            return R(t, v)
        eqv = at(gen(M, expand.copy('transport', adapt)), N, *frm, n, A)
        j0, x0, v0 = vv(3402, 3)
        test = f(j0, x0)
        flag = twig(j0, x0)
        equiv = intro_all([(j0, n), (x0, cap)], pair(intro(test, take(N, hyp(test))), intro(flag, plant(N, hyp(flag), cell(j0, N, Z, x0)))))
        ok, back = split(apply(eqv, *map(hyp, guard), reg, equiv))
        lw = hyp(LT(w, limit))
        weight = hyp(weights(n, A, twig, w))
        old = use(inst(back, w, lw), weight)
        value = apply(many(cmp, (v, lv), (w, lw)), raw, old)
        return gens([*frm, s, i, n], intros(hs, pair(ok, intro_all([(v, cap), (w, limit)], intros([gv.f, weight.f], value)))))
    return gens([*rad, b], pack(singles(), upper(), forest0()))


if __name__ == '__main__':
    prepare(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
