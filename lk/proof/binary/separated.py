"""Remove the observation assumptions from the conditional doubling theorem."""
from parameters import *
from assembly import premises
from layers import conditions, price
from adaptive_layers import parts


def prove():
    h, m, J, Q = vv(1100, 4)
    d, aux = V(976), V(977)
    b, x, y = IB.b, IB.x0, IB.y0
    Z, O = W.Z, W.O
    B, U = rep(radix(h), 20), rep(limit(b), 20)
    q = radix(up(h))
    high = rep(h, 17)
    large = LT(O, b)
    positive = hyp(LT(Z, b))
    total = hyp(IB.totality)
    p = use(at(reuse.copy('indexed'), b), positive)
    small = use(at(reuse.copy('short_double'), b, h, B, U, m), positive)
    main = at(p, h, B, U, m, aux, q, Q, J, rep(Q, 16), rep(q, 16), d)
    goal = IF(IB.totality, IB.collision)
    short = premises(small, goal)
    long = premises(main, goal)
    assert len(short) == 8 and len(long) == 16
    gamma = V(1401)
    pred = suc(up(h))
    law = at(reuse.copy('binary_layers'), b, h, B, U, m, aux, q, Q, J, d, pred, gamma)
    hs = conditions(law, 20)
    observations = at(reuse.copy('probes'), h, B, U, m, q, pred, J, Q)
    local, remaining = parts(hs[-1], 2)
    single, deterministic, supply, separate = parts(local, 4)
    missing = Bex(gamma, suc(d), AND(LE(price(q, gamma), d), AND(deterministic, remaining)))
    large_data = W.E(aux, Bex(d, suc(rep(q, 18)), AND(LT(Z, d), missing)))
    induction = at(reuse.copy('no_wrap'), b, h)
    slots = [(h, suc(limit(b))), (m, B), (J, q), (Q, suc(b))]
    chosen = [oldradix(b, h), stop(b, h), *family(b, h, m), LE(twice(Q), b), LT(b, mul(Q, twice(q))),
            endrank(q, J, Q), endrank(rep(q, 16), J, rep(Q, 16))]
    either0 = OR(LE(twice(b), high), large_data)
    need = hyp(W.A(b, chain(large, IB.totality, every(slots, chosen, either0))))
    print('premise', W.proofs, flush=True)
    params = at(reuse.copy('parameters'), b)

    def good0(big):
        values = apply(at(need, b), big, total)

        def supplied(lh, lm, data):
            *earlier, levels = split(data, 15)
            fields = earlier[2:]
            u = V(282)
            rank0 = get(fields[3], u, lambda lu, rt: give(short[3], u, lu, rt))
            guards = [*fields[:3], rank0, *fields[4:6]]

            def level(lj, lq, ok):
                info = split(ok, 4)
                choice = apply(many(values, (h, lh), (m, lm), (J, lj), (Q, lq)), *earlier, *info)
                capacity = inst(fields[11], O, D.bounded_succ(le_le(use(pa(7, q), proj(fields[7], 0)), grow_le(proj(fields[7], 0), 18))))
                eq0 = pa(10, power(q, 10))
                pq = proj(fields[7], 0)
                step = pa(15, q)
                _, adjust, _ = setup_normal([q])
                for k in range(1, 10):
                    step = le_le(step, adjust(D.factor(pq, power(q, k)), power(q, k), power(q, k + 1)))
                lo = le_le(use(pa(7, q), pq), right(flip(eq0), step))
                frame1 = le_lt(P.scale(high, lo), capacity)
                short0 = apply(small, *guards, frame1, hyp(short[-1]), total)
                zero = proj(apply(induction, fields[7], earlier[1]), 0)
                V0 = V(1145)
                zeroQ = intro_all([(V0, suc(Q))], inst(zero, V0, lt_le(hyp(LT(V0, suc(Q))), D.add_r(D.from_succ(Q, b, lq), O))))

                def identify(lt, body):
                    lt0, exact, dy, tag = split(body, 4)
                    x0 = V(1490)
                    match = cancel_left(combine(pa(3, O, x0), flip(exact), pa(3, pred, O)), x0, pred)
                    return pair(H(match, lt0), rw(match, lambda i: rank(q, i, J, Q), tag))
                smallJ, mainrank = split(get(info[2], V(1490), identify))
                # The small-state counter uses m0=q^8. Its room follows from
                # the family capacity at q^10 and the same frame as the walk.
                m0 = power(q, 8)
                growth = pa(15, m0)
                for k in (8, 9):
                    growth = le_le(growth, adjust(D.factor(pq, power(q, k)), power(q, k), power(q, k + 1)))
                fit = D.left(flip(pa(10, m0)), right(flip(eq0), growth))
                room = le_lt(P.scale(high, fit), capacity)
                _, _, derive = setup_normal()
                q16 = derive(num(16), q, P.scale(num(4), proj(earlier[0], 0)), pa(5, num(48)))
                checked = apply(observations, *guards, frame1, fields[10], room,
                              smallJ, refl(q), fields[7], mainrank, zeroQ, q16)
                obs1, obs2, obs3 = split(checked, 3)
                assert [obs1.f, obs2.f, obs3.f] == [single, supply, separate]

                def receive(ld, sequence):
                    positive, found = split(sequence)
                    cap = inst(fields[11], d, ld)

                    def use0(lg, bundle):
                        cost, det, claims = split(bundle, 3)
                        trees = pair(pack(obs1, det, obs2, obs3), claims)
                        thin = D.discard(J, q, lj)
                        ready = apply(law, *guards, cap, fields[9], fields[6], thin, info[1], cost,
                                    smallJ, refl(q), fields[7], mainrank, zeroQ, positive, fields[10], trees)
                        assert ready.f == long[-1], (ready.f, long[-1])
                        return apply(main, *guards, cap, fields[9], fields[6], positive, thin, *info, ready, total)
                    return get(found, gamma, use0)

                def with_aux(body):
                    return get(body, d, receive)
                long0 = unpack(hyp(large_data), aux, with_aux)
                return cases(choice, short0, long0)
            return wrap_ex(levels, [J, Q], level)
        return wrap_ex(use(params, big), [h, m], supplied)

    def one0(bound):
        def read(x, lx):
            def identify(ly, data):
                small = H(flip(pa(1, O)), lt_le(ly, bound))
                zero = H(pa(3, O, Z), small)
                raw = D.from_succ(y, Z, zero)
                return rw(D.anti(raw, pa(5, y)), lambda t: R(x, t), data)
            return get(inst(total, x, lx), y, identify)
        lb = L(pa(1, b), D.add_l(b, positive))
        diff = prove_by_contra(EQ(Z, b), L(hyp(EQ(Z, b)), positive), pa(15, b))
        return intro_exists(IB.collision, [(Z, lt_trans(positive, lb)), (b, lb), (Z, positive)], pack(read(Z, lt_trans(positive, lb)), read(b, lb), diff))
    result = by_cases(large, good0, one0)
    conclusion = gen(b, intros([positive.f, total.f], result))
    with open(sys.argv[1].removesuffix('separated.lk') + 'separated_needed.goal', 'w') as stream:
        seen = {}

        def emit(i):
            if i < 0:
                return -emit(-i)
            if i not in seen:
                k, *args = W.expr[i]
                ids = args if k == 'v' else list(map(emit, args))
                seen[i] = len(seen) + 1
                print(k, *ids, file=stream)
            return seen[i]
        print('goal', emit(need.f), file=stream)
    return intro(need.f, conclusion)


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
