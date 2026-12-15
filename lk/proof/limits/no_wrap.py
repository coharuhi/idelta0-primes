"""The missing rank excludes a complete residue cycle. Ranks below b then determine powers uniquely."""
from parameters import *
import descend as Desc


def prove():
    b, h, j, x, y, l, k, g, t, v, x0, y0 = vv(1120, 12)
    N = up(h)
    m = suc(N)
    q = radix(N)
    Z, O = W.Z, W.O
    dy, last = hyp(smooth.dy(q)), hyp(stop(b, h))
    _, _, derive = setup_normal()

    def f(j, x):
        return rank(q, m, j, x)
    raw = hyp(f(Z, x))
    lx = hyp(LT(x, suc(b)))
    decomp = Desc.descend(Desc.divide(smooth.dy_half()), Desc.divisor(), True)
    bigger = lt_le(at(D.gt, O), derive(twice(O), q, pa(5, N)))
    dx, witness = split(raw)

    def big(gt):
        def read(ll, data):
            tag, res0 = split(data)
            prior = apply(at(decomp, q, x, l), bigger, dy, dx, gt, tag)

            def divide(lg, body):
                exact, dg, info = split(body, 3)

                def extract(lk, res, lt, info0):
                    code, eq = split(info0)
                    small = hyp(LE(k, t))
                    conflict = derive(suc(t), Z, same_le(flip(code)), same_le(eq), same_le(res), P.scale(m, small))
                    pos = prove_by_contra(small.f, at(D.zgt, t), conflict)

                    def difference(v, e):
                        mark = balance(t, add(mul(m, v), N), flip(code), eq, res, flip(lift(e, lambda i: mul(m, i))))
                        low = right(flip(mark), le_le(D.factor(at(D.zgt, N), v), D.in_sum(mul(m, v), N)))
                        cert = Bex(V(281), suc(g), EQ(t, add(mul(m, V(281)), N)))
                        residue = give(cert, v, le_lt(low, lt), mark)
                        short = -W.expr[-f(N, g)][2]
                        counter = pair(dg, give(short, t, lt, pair(code, residue)))
                        return absurd(counter, inst(last, g, lt_trans(lg, lx)), EQ(x, O))
                    return smooth.gap_le(suc(t), k, v, D.discard(t, k, pos), difference)
                return get(res0, k, lambda *ar: get(info, t, lambda *bs: extract(*ar, *bs)))
            return get(prior, g, divide)
        return get(witness, l, read)
    base = with_le(use(pa(7, x), proj(dx, 0)), big, flip)
    first = intro_all([(x, suc(b))], intro(raw.f, base))

    def inv(j):
        return IF(LE(j, N), every([(x, suc(b)), (y, suc(b))], [f(j, x), f(j, y)], EQ(x, y)))

    def wrap(j, proof):
        return intro(LE(j, N), intro_all([(x, suc(b)), (y, suc(b))], intros([f(j, x), f(j, y)], proof)))
    ly = hyp(LT(y, suc(b)))
    same = trans(base, flip(use(inst(first, y, ly), hyp(f(Z, y)))))
    init = wrap(Z, same)
    le = hyp(LE(suc(j), N))
    old = use(hyp(inv(j)), weak_lt(lt_le(at(D.gt, j), le)))
    prev = apply(at(reuse.copy('rank_step'), N, q, m), at(D.gt, N), refl(q), dy)

    def descend0(x):
        return apply(at(prev, j, x), D.bounded_succ(le), hyp(f(suc(j), x)))

    def use0(lu, hu, lv, hv):
        eqx, src = split(hu)
        eqy, dst = split(hv)
        pr = apply(many(old, (x0, lt_trans(lu, lx)), (y0, lt_trans(lv, ly))), src, dst)
        return combine(flip(eqx), lift(pr, lambda u: mul(q, u)), eqy)
    step = get(descend0(x), x0, lambda *ar: get(descend0(y), y0, lambda *bs: use0(*ar, *bs)))
    final = induction(j, inv(j), init, wrap(suc(j), step))
    return gens([b, h], intros([dy.f, last.f], pair(first, final)))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
