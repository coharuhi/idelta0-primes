"""One thirty-second of an arithmetic frame has a thirty-second power below the budget."""
from rankfactor import *
from actual import prod_bound
from price import rep, up
import reuse


def build32():
    h, b, U, m = Rk.h, Rk.B, Rk.U, Rk.m
    w, x, y, z, t = vv(2680, 5)
    frame = Rk.conditions()
    jump = hyp(EQ(rep(w, 5), h))
    wl = pa(15, w)
    for k in range(5):
        wl = le_le(wl, D.in_sum(rep(w, k), rep(w, k)))
    wh = right(jump, wl)
    frm = apply(at(reuse.copy('ranks'), h, b, U, m), *map(hyp, frame))
    choice = inst(proj(proj(frm, 1), 0), w, D.bounded_succ(wh))
    lower = apply(at(reuse.copy('rankfactor'), h, b, U, m), *map(hyp, frame[:3]))

    def select(lt, addr):
        def statement(k, p):
            return intro_all([(x, suc(U))], intro(Rk.rank(rep(w, k), x), p))
        rx = hyp(Rk.rank(w, x))
        small = prove_by_contra(LT(x, t), rx, inst(proj(addr, 1), x, hyp(LT(x, t))))
        proof = statement(0, small)
        high = left(flip(jump), pa(15, h))
        caps = [high]
        for k in reversed(range(5)):
            caps.insert(0, le_le(D.in_sum(rep(w, k), rep(w, k)), caps[0]))
        lx = hyp(LT(x, suc(U)))
        for k in range(5):
            i = rep(w, k)
            top = le_lt(caps[k + 1], hyp(frame[0]))
            sub = use(inst(use(at(lower, i, i), top), x, lx), hyp(Rk.rank(twice(i), x)))

            def give_pair(ly, lz, both):
                a, b, eq = split(both, 3)

                def use_at(z, lz, p):
                    return use(inst(proof, z, lt_le(lz, D.add_r(D.from_succ(x, U, lx), W.O))), p)
                return right(eq, prod_bound(use_at(y, ly, a), use_at(z, lz, b)))
            proof = statement(k + 1, wrap_ex(sub, [y, z], give_pair))

        def at_end(lx, rx):
            end = rw(flip(jump), lambda a: Rk.rank(a, x), rx)
            return le_le(use(inst(proof, x, lx), end), D.from_succ(x, U, lx))
        amount = get(hyp(frame[3]), x, at_end)
        rank = proj(addr, 0)
        seen = give(Rk.present(w, t), t, at(D.gt, t), rank)
        data = pack(le_lt(wh, hyp(frame[0])), proj(rank, 0), seen, addr, amount)
        return give(Bex(t, suc(U), data.f), t, lt, data)
    result = get(choice, t, select)
    return gens([h, b, U, m, w], intros([*frame, jump.f], result))


if __name__ == '__main__':
    init_rank(sys.argv[1])
    W.finish(build32())
