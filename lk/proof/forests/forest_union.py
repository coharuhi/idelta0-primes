"""Charge a short union comparison through all levels of the aligned dyadic tree."""
from forest import *
import forest as F


def prepare0(path):
    setup_forest(path)
    for name in 'Z O q m J Q N A g t k v w x y u r l a h b z T c G eq adj derive rad dmax top first slots n amount limit guard frm cap'.split():
        globals()[name] = getattr(F, name)


def cover():
    return Ball(k, N, IF(mark(k), Bex(a, n, hit(a, k))))


def prove():
    h0, h1 = hyp(laws(root, mark)), hyp(all_laws())
    main = apply(at(reuse.copy('forest'), *frm, n, N, A, g), *map(hyp, guard), h1)
    small, have, _, step, entry = split(main, 5)
    rule0 = at_node(small, N, at(D.gt, N), Z, proj(slots, 0), slots, fits_zero())
    avail, _, s0, leaf = split(h0, 4)
    lk, lv, lw = map(hyp, [LT(k, N), LT(v, cap), LT(w, limit)])
    pred = hyp(cover())
    leaf0 = use(many(leaf, (k, lk), (v, lv)), hyp(root(O, k, v)))

    def yes0(flag):
        def found(la, test):
            ch = inst(h1, a, la)
            av, _, _, bottom = split(ch, 4)
            dt = smooth.dy_one()
            fits = left(flip(smooth.one_l(suc(k))), D.discard(k, N, lk))
            lt0 = D.bounded_succ(use(pa(7, N), proj(slots, 0)))
            cell0 = at_node(av, O, lt0, k, lk, dt, fits)

            def value(lx, item):
                two = use(many(bottom, (k, lk), (x, lx)), item)
                eq = trans(use(proj(leaf0, 0), flag), flip(use(proj(two, 0), test)))
                bound = at_node(entry, O, lt0, k, lk, dt, fits)
                term = use(many(bound, (a, la), (x, lx)), item)
                le = use(inst(term, w, lw), hyp(total0(O, k, w)))
                return left(flip(eq), le)
            return get(cell0, x, value)
        return get(use(inst(pred, k, lk), flag), a, found)

    def no0(flag):
        return left(flip(use(proj(leaf0, 1), flag)), pa(5, w))
    pr = by_cases(mark(k), yes0, no0)
    point = intro_all([(k, N), (v, cap), (w, limit)], intros([root(O, k, v), total0(O, k, w)], pr))

    def edit(t, v):
        tag, args = PN.locate(t)
        if tag == 181 and len(args) == 2:
            return total0(*args, v)
        return R(t, v)
    compare = at(expand.copy('tree_blocks', edit), *rad, amount, mul(n, g))
    answer = apply(compare, *map(hyp, first), avail, s0, have, step, point)
    return gens([*frm, *rad, n], intros([*guard, *first, h0.f, h1.f, pred.f], pack(rule0, at_top(have), answer)))


if __name__ == '__main__':
    prepare0(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
