"""The empty tape is unique. All accepted tapes at legitimate levels are below L."""
from extend_tape import *


def prove():
    K, J, L, j, x, p, h, r, u = vv(4056, 9)
    a, d = vv(4043, 2)
    Z, O = W.Z, W.O
    hs = laws0(K, J, L)
    pk, pl, unit, zero, total, grow, prev = map(hyp, hs)

    def tape(j, h):
        return tape0(K, J, L, j, p, h, x)

    def extract(pr, j, a, la, d, ld, gd, eq):
        return use(proj(use(many(pr, (a, la), (d, ld)), gd), 0), eq)
    top = hyp(tape(J, h))
    lt = extract(top, J, Z, at(D.zgt, J), O, D.bounded_succ(use(pa(7, L), pl)), unit, pa(1, J))
    one = D.anti(D.from_succ(h, Z, H(flip(trans(pa(3, Z, O), pa(1, O))), lt)), pa(5, h))
    ge = D.in_sum(J, a)
    eq = hyp(EQ(add(J, a), J))
    az = cancel_left(trans(eq, flip(pa(1, J))), a, Z)
    ld = hyp(LT(d, suc(L)))
    d0 = rw(az, lambda k: place(k, d), hyp(place(a, d)))
    small = H(flip(use(inst(zero, d, ld), d0)), pa(6))
    bad = hyp(LT(add(J, a), J))
    init = intro_all([(a, suc(J)), (d, suc(L))], intro(place(a, d), pair(intro(eq.f, small),
          intro(bad.f, absurd(bad, ge, review(K, L, add(J, a), d, p, Z, x))))))
    src = hyp(tape(j, h))
    lj = hyp(LT(j, suc(J)))

    def diff(t, e):
        size = right(e, subleft(j, t))

        def witness(lu, raw):
            ht = extract(src, j, t, D.bounded_succ(size), u, lu, raw, e)
            return lt_le(ht, D.from_succ(u, L, lu))
        return get(inst(total, t, D.bounded_succ(size)), u, witness)
    bound = smooth.gap_le(j, J, r, D.from_succ(j, J, lj), diff)
    return gens([K, J, L, x, p], intros(hs, pack(init, gen(h, intro(top.f, one)),
                       gen(j, gen(h, intros([lj.f, src.f], bound))))))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    smooth.Z, smooth.O = W.Z, W.O
    emit_lk.finish(sys.argv[1], prove())
