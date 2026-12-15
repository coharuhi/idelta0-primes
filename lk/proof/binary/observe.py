"""Both lanes of the actual lifted integer. One small state contains their two remainders."""
from residue_separation import *
from interleave import lane
from fingerprints import separates
from state_digit import laws1


def band(m, a):
    return AND(LE(m, a), LT(a, twice(m)))


def choose_mod(m, a, f):
    return AND(IF(band(m, a), EQ(f, a)), IF(-band(m, a), EQ(f, m)))


def view(m, N, a, z, u):
    f, x, y, r, s = vv(3160, 5)
    body = conj(lane(N, z, x, False), lane(N, z, y, True), rem(f, x, r), rem(f, y, s), EQ(u, slot(m, r, s)))
    return Bex(f, twice(m), AND(choose_mod(m, a, f), Bex(x, N, Bex(y, N, Bex(r, m, Bex(s, m, body))))))


def probe_goals(K, N, m):
    see = lambda a, z, u: view(m, N, a, z, u)
    return [laws1(K, N, see)[0], *separates(K, N, see)]


def prove():
    mod = SeparationDomain()
    sep = mod.prior('residue_separation')
    q, s, J, Q, K = vv(3170, 5)
    m = power(q, 8)
    N = lift_size(Q, floor_size(q))
    base = rank_frame(q, s, J, Q)
    hs = [*base, LE(twice(m), K), LE(mul(m, m), K)]
    dm = hyp(dy(m))
    pm = proj(dm, 0)
    dn, pick = split(law(sep, *CT.frm, q, s, J, Q, *map(hyp, base)))
    first, second, back = split(law(previous('interleave'), N, dn), 3)
    supply0, unique0 = split(first)
    supply1, unique1 = split(second)
    f, x, y, r, t, d, h, k, w, p = vv(3175, 10)

    def in_band(a, f, bound, g):
        def yes(b):
            return right(flip(use(proj(g, 0), b)), proj(b, 0))

        def no(b):
            return same_le(flip(use(proj(g, 1), b)))
        return pack(dm, by_cases(band(m, a), yes, no), bound)

    def read(z, a, u, fn):
        def take(lf, g):
            tag, info = split(g)
            return wrap_ex(info, [x, y, r, t], lambda *args: fn(lf, tag, *args))
        return get(hyp(view(m, N, a, z, u)), f, take)

    def exists():
        a, z, _, u = vv(2799, 4)
        goal = Bex(u, K, view(m, N, a, z, u))

        def fill(f, lf, tag):
            full = proj(law(mod.residues, f, m, in_band(a, f, lf, tag)), 0)

            def take(lx, hx, ly, hy):
                def store(lr, rx, lt, ry):
                    value = slot(m, r, t)
                    limit = lt_le(D.add_l(mul(m, r), lt), D.left(D.succmul(m, r), D.times_l(pm, D.discard(r, m, lr))))
                    ready = lt_le(limit, hyp(hs[-1]))
                    target = view(m, N, a, z, value)
                    _, bound, raw = W.expr[target]
                    data = -W.expr[-W.sub(raw, bound, f)][2]
                    body = -W.expr[-data][2]
                    witness = intro_exists(body, [(x, lx), (y, ly), (r, lr), (t, lt)], pack(hx, hy, rx, ry, refl(value)))
                    return give(goal, value, ready, give(target, f, lf, pair(tag, witness)))
                return get(at(full, x), r, lambda *ar: get(at(full, y), t, lambda *bs: store(*ar, *bs)))
            return get(at(supply0, z), x, lambda *ar: get(at(supply1, z), y, lambda *bs: take(*ar, *bs)))

        def yes(b):
            tag = pair(intro(b.f, refl(a)), intro(-b.f, absurd(b, hyp(-b.f), EQ(a, m))))
            return fill(a, proj(b, 1), tag)

        def no(b):
            tag = pair(intro(-b.f, absurd(b, hyp(-b.f), EQ(m, a))), intro(b.f, refl(m)))
            return fill(m, add_pos_left(m, pm), tag)
        return intro_all([(a, K), (z, N)], by_cases(band(m, a), yes, no))

    def unique():
        a, z, u, v = vv(2762, 4)

        def one(lf, tag, lx, ly, lr, lt, g):
            unique = split(law(mod.residues, f, m, in_band(a, f, lf, tag)), 5)[1]
            tx, ty, rx, rt, code = split(g, 5)

            def another(ld, info):
                tag2, seen = split(info)

                def fix(b):
                    i = int(b.f != band(m, a))
                    return trans(use(proj(tag2, i), b), flip(use(proj(tag, i), b)))
                ef = by_cases(band(m, a), fix, fix)

                def take(lh, lk, lw, lp, g2):
                    th, tk, rw0, rp, last = split(g2, 5)

                    def same0(prev, lc, c, prior, lq, j, x0, y0, right0):
                        ec = law(prev, z, c, lc, j, lq, prior, y0)
                        changed = rw(ef, lambda d: rem(d, j, x0), right0)
                        changed = rw(flip(ec), lambda i: rem(f, i, x0), changed)
                        return changed
                    good0 = same0(unique0, lx, x, tx, lh, h, w, th, rw0)
                    good1 = same0(unique1, ly, y, ty, lk, k, p, tk, rp)
                    er = law(unique, x, r, w, lr, lw, rx, good0)
                    et = law(unique, y, t, p, lt, lp, rt, good1)
                    return combine(code, P.both(lift(er, lambda i: mul(m, i)), et, add), flip(last))
                return wrap_ex(seen, [h, k, w, p], take)
            return get(hyp(view(m, N, a, z, v)), d, another)
        proof = read(z, a, u, one)
        return intro_all([(a, K), (z, N), (u, K), (v, K)], intros([view(m, N, a, z, u), view(m, N, a, z, v)], proof))

    def separate():
        z, v = vv(2800, 2)
        a, u = vv(2796, 2)
        from fingerprints import agrees
        agree0 = agrees(K, z, v, lambda a, x, s: view(m, N, a, x, s))
        lz, lv = hyp(LT(z, N)), hyp(LT(v, N))
        x0, y0, x1, y1 = vv(3185, 4)

        def lanes(ls, ps):
            def isolate(odd):
                old, new = (y0, y1) if odd else (x0, x1)
                lt0, lt1 = ls[odd], ls[2 + odd]
                q0, q1 = ps[odd], ps[2 + odd]
                unique = unique1 if odd else unique0
                A, R0 = vv(3137, 2)
                band0 = pair(hyp(LE(m, A)), hyp(LT(A, twice(m))))
                offered = inst(hyp(agree0), A, lt_le(proj(band0, 1), hyp(hs[-2])))

                def common(_, views):
                    def unpack1(xz, X0, L0, H0, tag, u0, u1, s0, s1):
                        fix = use(proj(tag, 0), band0)

                        def seen(l0, l1, lr, ls, g):
                            facts = split(g, 5)
                            code = facts[-1]
                            lane_eq = law(unique, xz, X0, L0, u1 if odd else u0, l1 if odd else l0, H0, facts[odd])
                            result = s1 if odd else s0
                            changed = rw(fix, lambda d: rem(d, u1 if odd else u0, result), facts[2 + odd])
                            changed = rw(flip(lane_eq), lambda y: rem(A, y, result), changed)
                            return pack(changed, code, lr, ls)
                        return seen

                    def left(_, data):
                        tag, leftbody = split(data)
                        first0 = unpack1(z, old, lt0, q0, tag, x, y, r, t)

                        def firstw(*ar):
                            ar0, code, lr, lt = split(first0(*ar), 4)

                            def right(_, data):
                                tag, rightbody = split(data)
                                second0 = unpack1(v, new, lt1, q1, tag, h, k, w, p)

                                def secondw(*bs):
                                    ar1, code2, lw, lp = split(second0(*bs), 4)
                                    er, et = same_slot(m, pm, u, r, t, lt, code, w, p, lp, code2)
                                    fixed = rw(flip(et if odd else er), lambda a: rem(A, new, a), ar1)
                                    return give(Bex(R0, m, AND(rem(A, old, R0), rem(A, new, R0))), t if odd else r, lt if odd else lr, pair(ar0, fixed))
                                return wrap_ex(rightbody, [h, k, w, p], secondw)
                            return get(proj(views, 1), d, right)
                        return wrap_ex(leftbody, [x, y, r, t], firstw)
                    return get(proj(views, 0), f, left)
                proof = get(offered, u, common)
                data = intro_all([(A, twice(m))], intro(LE(m, A), proof))
                return law(pick, old, lt0, new, lt1, data)
            left, right = isolate(False), isolate(True)
            t0 = rw(flip(left), lambda a: lane(N, v, a, False), ps[2])
            t1 = rw(flip(right), lambda b: lane(N, v, b, True), ps[3])
            return law(back, z, lz, v, lv, x0, ls[0], y0, ls[1], ps[0], ps[1], t0, t1)
        data = [(x0, at(supply0, z)), (y0, at(supply1, z)), (x1, at(supply0, v)), (y1, at(supply1, v))]
        return intro_all([(z, N), (v, N)], intro(agree0, choose_all(data, lanes)))
    answers = pack(unique(), exists(), separate())
    assert answers.f == conj(*probe_goals(K, N, m))
    return mod.finish(gens([*CT.frm, q, s, J, Q, K], intros(hs, answers)))


if __name__ == '__main__':
    run(prove)
