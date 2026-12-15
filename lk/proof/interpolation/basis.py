"""Interpolation kernel. Move the endpoint into the slot skipped at j."""
from calibrate import *
from row import by_cases


def load_basis(path, source='calibrate'):
    global h, q, K, Z, O, cap
    load_cal(path, source)
    h, q, K, Z, O, cap = AP.h, AP.q, AP.K, W.Z, W.O, AP.cap


def last_case(lt, less, same):
    t, k1 = D.data(lt)
    _, k, b = W.expr[k1]
    require(b == W.O and k1 == suc(k), 'expected successor')
    return cases(use(at(D.last, t, k), lt), less(hyp(LT(t, k))), same(hyp(EQ(t, k))))


def apart(lt):
    x, y = D.data(lt)
    return prove_by_contra(EQ(x, y), L(hyp(EQ(x, y)), lt), pa(15, y))


def basis():
    d, j, R, t, i, P, X = vv(1950, 7)
    dc = carg(d)[1]
    dq = qarg(d)[1]
    jd = through(j, d)
    jq = restrict(j, d, jd, dq)
    hit = lambda X, i: eqn(ev(X, i, j), O)
    zero = lambda X, i, t: eqn(ev(X, i, t), Z)
    others = lambda X, i, n: Ball(t, n, IF(-EQ(t, j), zero(X, i, t)))

    def claim(i):
        return Bex(R, K, conj(hit(R, i), others(R, i, i), IF(LT(j, i), zero(R, i, d))))

    def base(_):
        def got(lp, one):
            keep = inst(one, j, jq)
            vac = S.close([(t, Z)], absurd(hyp(LT(t, Z)), pa(5, t), zero(P, Z, t)), [-EQ(t, j)])
            end = intro(LT(j, Z), absurd(hyp(LT(j, Z)), pa(5, j), zero(P, Z, d)))
            return give(claim(Z), P, lp, pack(keep, vac, end))
        return get(inst(AP.head, O, S.axioms['size']), P, got)

    def step(lt, cond, prev):
        ih = lt_le(lt, D.from_succ(d, h, dc))
        iq = lt_trans(lt, dq)

        def got(lp, old):
            one, prior, end = split(old, 3)

            def add_root(z, lz, ne, skip):
                cal = many(E0.pieces['calibrate'], (i, ih), (P, lp), (j, jq), (z, lz))

                def got_new(lx, body):
                    keep, kill, carry = split(body, 3)
                    neq = hyp(-EQ(t, j))

                    def earlier(ti):
                        return use(inst(carry, t, lt_trans(ti, iq)), use(inst(prior, t, ti), neq))

                    def at_i(e):
                        if skip:
                            return absurd(trans(e, flip(skip)), neq, zero(X, suc(i), t))
                        return rw(flip(e), lambda y: zero(X, suc(i), y), kill)
                    other = last_case(through(t, i), earlier, at_i)
                    others_ = S.close([(t, suc(i))], other, [neq.f])

                    def at_j(e):
                        if skip:
                            return kill
                        return absurd(e, ne, zero(X, suc(i), d))
                    endpoint = last_case(through(j, i),
                        lambda ji: use(inst(carry, d, dq), use(end, ji)), at_j)
                    return give(claim(suc(i)), X, lx, pack(keep, others_, intro(LT(j, suc(i)), endpoint)))
                return get(apply(cal, ne, one), X, got_new)
            return by_cases(EQ(j, i), lambda e: add_root(d, dq, apart(L(flip(e), lt)), e),
                                    lambda ne: add_root(i, iq, ne, None))
        return get(prev, P, got)
    full = inst(prefix_induction(i, d, claim, base, step), d, at(D.gt, d))
    goal = Bex(R, K, AND(hit(R, d), others(R, d, suc(d))))

    def got(lp, data):
        keep, prior, end = split(data, 3)
        neq = hyp(-EQ(t, j))

        def endpoint(e):
            return last_case(jd, lambda lt: rw(flip(e), lambda y: zero(P, d, y), use(end, lt)),
                              lambda je: absurd(trans(e, flip(je)), neq, zero(P, d, t)))
        zeros = last_case(through(t, d), lambda l: use(inst(prior, t, l), neq), endpoint)
        return give(goal, P, lp, pair(keep, S.close([(t, suc(d))], zeros, [neq.f])))
    return S.close([(d, cap)], intro(dq.f, S.close([(j, suc(d))], get(full, P, got))))


if __name__ == '__main__':
    import sys
    load_basis(sys.argv[1])
    W.finish(S.theorem(pair(E0.prev, basis())))
