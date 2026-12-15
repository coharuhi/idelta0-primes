"""Supply all the sizes and field laws for an arbitrary indexed family."""
from common import *
import heightcost as H0, coordinates as C, polynomial as PN, layout as G, stride as T, room as F
import reuse, smooth as S, sys
from field import vv
sys.setrecursionlimit(100000)


def hold(name):
    # The closed formula becomes a premise of this intermediate proof.
    ids = [0]

    def remap(x):
        return ids[x] if x > 0 else -ids[-x]
    for line in open('certs/' + name + '.goal'):
        op, *fields = line.split()
        args = list(map(int, fields))
        if op == 'goal':
            return hyp(remap(args[0]))
        ids.append(W.syntax(op, *(args if op == 'v' else map(remap, args))))
    raise ValueError(name)


def power(x, j):
    return H0.power(x, j)


def apply_list(pr, ps):
    for j, p in enumerate(ps):
        f = -W.expr[pr.f][1]
        if f != p.f:
            raise ValueError((j, show(f, 8), show(p.f, 8)))
        pr = use(pr, p)
    return pr


def solve():
    h = F.h
    x = twice(h)
    A = V(3891)
    D0 = V(3942)
    u = H0.request(A)
    P0 = add(F.four, u)
    Q = T.capacity(h)
    zero, one = W.Z, W.O
    M, L0 = V(3852), V(401)
    ht, base, U, m, C0 = F.variables
    r, p = V(1760), V(1762)
    q = suc(p)
    side = suc(x)
    degree = G.degree(x)
    target = power(x, 10)
    bottom = power(x, 8)
    host = hold('arithmetic_family')
    hard = at(host, *F.variables, x, Q, L0, M, L0, ht, base, U, m, p, x, D0, degree, U, A)
    layout = at(reuse.copy('layout'), u)
    margin = reuse.copy('margin')
    field = at(reuse.copy('pure'), *F.variables)
    select = at(reuse.copy('selectfield'), *F.variables)
    transfer = at(reuse.copy('transfer'), ht, base, U, m)
    cost = at(reuse.copy('heightcost'), x, Q, L0, M, p, A)

    def width(lh, summary):
        fit, top, storage = split(summary, 3)
        ph = proj(proj(fit, 0), 0)
        px = twice_pos(ph)

        def consume(params):
            room, interval = split(params)
            *frame, credit, limit = split(room, 9)
            cap = pa(15, C0)
            pC = lt_trans(twice_pos(pa(6)), frame[4])
            for i in range(4):
                cap = le_le(cap, D.factor(pC, D.data(cap)[0]))
            cb = le_le(cap, frame[5])
            x_le = pa(15, x)
            for i in range(12):
                x_le = le_le(x_le, D.factor(at(D.zgt, W.expr[F.nine][1]), D.data(x_le)[0]))
            xH = le_le(x_le, credit)
            algebra = apply_list(field, frame)

            def placed(lm, ll, budget):
                small, eq, dq, addr, more, span, deg, strict, order, smallQ, square = split(budget, 11)
                qfit, margin1 = split(apply(at(margin, h), ph, strict))
                f = at(apply_list(select, frame), x, target)
                have = apply_list(f, [px, le_le(order, qfit), limit, pa(15, target), credit])
                high = lt_trans(H(pa(3, u, F.four), add_pos_left(u, twice_pos(twice_pos(pa(6))))), more)
                bigL = lt_trans(lt_le(add_pos_left(one, pa(6)), D.in_sum(F.two, F.two)), le_lt(D.in_sum(F.four, u), more))
                v = V(1831)
                law = at(gen(v, PN.identity_eq(C.volume(v), power(v, 5))), side)
                fitgrid = right(law, span)

                def choose_field(lr, info):
                    big0, _, _, _ = split(info, 4)
                    test = IF(LT(one, r), Bex(p, suc(r), EQ(add(one, p), r)))

                    def successor(_, pr):
                        eq0 = trans(flip(pr), pa(3, one, p))
                        smallq = L(eq0, lr)
                        transported = rw(eq0, lambda t: W.sub(info.f, r, t), info)
                        big, lo, hi, mark = split(transported, 4)
                        pn = use(at(D.pred, zero, p), L(flip(S.zero_l(one)), big))
                        pp = lt_le(at(D.gt, p), weak_lt(smallq))
                        under = le_le(weak_lt(smallq), cb)
                        lower = le_le(qfit, lo)
                        short = use(at(D.pred, degree, p), lt_le(strict, lower))
                        dx = lt_le(lt_trans(small, H(flip(eq), at(D.gt, M))), lower)
                        seed, move = split(at(apply_list(transfer, frame[:4]), q, p))
                        basic = apply_list(at(algebra, zero, q, one, p), [mark, pn, refl(q), seed])
                        dy, law0, parity, curve, character, _ = split(basic, 6)
                        endpoint = inst(apply_list(move, [refl(q), big, under, dy]), degree, D.bounded_succ(deg))
                        roomhard = apply_list(cost, [small, eq, dq, proj(addr, 0), px, big, hi, high])
                        hv = le_le(hi, H0.lift_power(xH, 11))
                        positive, manageable = map(hyp, [LT(zero, D0), LE(D0, bottom)])
                        wide = apply_list(at(margin1, q, p, D0), [lo, refl(q), positive, manageable])
                        cost0 = add(F.four, twice(degree))
                        cf = D.add_r(D.in_sum(F.four, F.four), twice(degree))
                        new = PN.scale(power(side, 5), right(pa(12, mul(D0, D0), add(twice(F.four), twice(degree))),
                            left(pa(12, mul(D0, D0), cost0), PN.scale(mul(D0, D0), cf))))
                        old = lift(law, lambda z: mul(z, mul(add(twice(F.four), twice(degree)), mul(D0, D0))))
                        comparison = le_lt(new, L(old, wide))
                        facts = [small, eq, dq, addr, bigL, pa(15, L0), fitgrid, law0, dx, *frame[:4], frame[6],
                               hv, comparison, short, dy, endpoint, at(D.gt, degree), parity, roomhard]
                        local = apply_list(hard, facts)
                        entire = gen(D0, intros([positive.f, manageable.f], local))
                        result = pack(smallq, lo, hi, short, dy, law0, parity, roomhard, entire)
                        return give(Bex(p, C0, result.f), p, pp, result)
                    return get(use(fact(test, line('pa', 4, one, r, p)), big0), p, successor)
                supply = get(have, r, choose_field)
                settings = pack(small, eq, dq, addr, more, supply)
                final = give(Bex(L0, suc(U), settings.f), L0, ll, settings)
                return give(Bex(M, Q, final.f), M, lm, final)
            return pair(room, wrap_ex(interval, [M, L0], placed))

        def expand(params, vs):
            if not vs:
                return consume(params)

            def got_one(p):
                result = expand(p, vs[1:])
                return choose(E(vs[0], result.f), vs[0], result)
            return unpack(params, vs[0], got_one)
        facts = pack(fit, top, expand(storage, F.variables))
        return give(Bex(h, suc(P0), facts.f), h, lh, facts)
    return gen(A, intro(host.f, get(layout, h, width)))


if __name__ == '__main__':
    F.init(sys.argv[1])
    W.finish(solve())
