"""The fixed endpoint is the low part of one reconstructed large integer."""
from lift_budget import *
from adaptive import fixed_laws


def lifted(q, m, Q, J, C, j, h, x, v, see=probe, advance=transition):
    Y, z = vv(2827, 2)
    K, L = rep(q, 16), rep(Q, 16)
    N = lift_size(Q, C)
    M = mul(C, Y)
    G = lambda a, d: actual_place(q, m, Q, a, d)
    return Bex(Y, suc(Q), Bex(z, N, conj(rank(q, m, j, Y), budget(N, Y, z), LT(v, M), residue(M, z, v),
                        reconstruct(K, J, L, j, h, x, z, G, see, advance))))


def compatible(q, m, Q, J, C, see=probe, advance=transition, E=walk):
    j, Y, z, w, u, y, t = vv(2829, 7)
    K, B = rep(q, 16), rep(q, 15)
    N = lift_size(Q, C)
    M = mul(C, Y)
    return every([(j, J), (Y, suc(Q)), (z, N), (w, B), (u, M), (y, M)],
            [rank(q, m, j, Y), LE(mul(q, Y), Q), budget(N, mul(q, Y), z), residue(M, z, u), E(j, Y, w, B, y, u)],
            Bex(t, mul(K, suc(z)), AND(residue(M, t, y), tracks(K, z, w, t, see, advance))))


def requirements(q, m, Q, J, C, see=probe, advance=transition, E=walk):
    K, N = rep(q, 16), lift_size(Q, C)
    return [*laws1(K, N, see, advance), *separates(K, N, see), compatible(q, m, Q, J, C, see, advance, E)]


def prove():
    q, m, Q, J, C, b, z, t, T, R0, H0 = vv(2836, 11)
    Z, O = W.Z, W.O
    N = lift_size(Q, C)
    B, K, L = rep(q, 15), rep(q, 16), rep(Q, 16)
    base = base_laws(q, m, J, Q)
    need = requirements(q, m, Q, J, C)
    hs = [*base, LT(Z, C), LE(twice(b), mul(C, Q)), *need]
    grounds = list(map(hyp, base))
    pc, enough = map(hyp, hs[5:7])
    pq, pQ = proj(grounds[2], 0), proj(proj(grounds[3], 0), 0)
    init, advance, drop = split(apply(at(reuse.copy('lift_budget'), q, Q, C), pq, pQ, pc), 3)
    places0 = split(apply(at(reuse.copy('places'), q, m, J, Q), *grounds), 7)

    def edit(t, v):
        tag, args = PN.locate(t)
        if tag == 211 and len(args) == 1:
            return actual_place(q, m, Q, args[0], v)
        return R(t, v)
    checks = apply(at(expand.copy('fingerprints', edit), K, J, L, N), *places0, *map(hyp, need[:4]))
    _, _, single, next_rank = split(apply(at(reuse.copy('rank_table'), q, m, J, Q), *grounds), 4)

    def prepare(x, lx):
        at0 = lt_le(lx, enough)
        small, room = split(inst(init, x, at0))
        return at0, small, room, *split(inst(checks, x, small), 3)

    def F(j, h, x, v):
        return lifted(q, m, Q, J, C, j, h, x, v)

    def start():
        x = V(2732)
        lx = hyp(LT(x, twice(b)))
        at0, small, room, begin, _, _ = prepare(x, lx)
        M = mul(C, Q)
        e = flip(combine(lift(pa(9, M), lambda r: add(r, x)), pa(3, Z, x), pa(1, x)))
        value = give(residue(M, x, x), Z, at(D.zgt, x), e)
        witness = intro_exists(F(J, Z, x, x), [(Q, at(D.gt, Q)), (x, small)], pack(grounds[3], room, at0, value, begin))
        return intro_all([(x, twice(b))], witness)

    def unique():
        j, h, x, v, u = vv(4089, 5)
        Y = V(2847)
        M = mul(C, Y)
        idx = [(j, suc(J)), (h, L), (x, twice(b)), (v, mul(C, Q)), (u, mul(C, Q))]
        lj, lh, lx, lv, lu = [p for _, p in slots0(idx)]
        one = prepare(x, lx)[4]
        first, second = hyp(F(j, h, x, v)), hyp(F(j, h, x, u))

        def compare(ly, lz, src, lt, lr, dst):
            ry, _, av, rv, seen = split(src, 5)
            rt, _, au, ru, also = split(dst, 5)
            ey = apply(many(single, (j, lj), (Y, ly), (T, lt)), ry, rt)
            ez = apply(many(one, (j, lj), (h, lh), (z, lz), (R0, lr)), seen, also)
            rp = rw(flip(ey), lambda y: residue(mul(C, y), R0, u), ru)
            aligned = rw(flip(ez), lambda i: residue(M, i, u), rp)
            pu = H(lift(flip(ey), lambda a: mul(C, a)), au)
            pm = D.L(pa(9, C), D.mul_l(pc, proj(proj(ry, 0), 0)))
            return same_remainder(M, pm, z, v, u, av, pu, rv, aligned)
        ans = wrap_ex(first, [Y, z], lambda *ar: wrap_ex(second, [T, R0], lambda *bs: compare(*ar, *bs)))
        return intro_all(idx, intros([first.f, second.f], ans))

    def step():
        j, Y, h, x, c, u, w, y = vv(2729, 8)
        M = mul(C, Y)
        idx = [(j, J), (Y, suc(Q)), (h, L), (x, twice(b)), (c, q), (u, M), (w, B), (y, M)]
        lj, ly, lh, lx, lc, lu, lw, ly0 = [p for _, p in slots0(idx)]
        ry, fit, old, walk0 = map(hyp, [rank(q, m, j, Y), LE(mul(q, Y), Q), F(suc(j), h, x, ap(M, c, u)), walk(j, Y, w, B, y, u)])
        py = proj(proj(ry, 0), 0)
        after_rank = proj(use(many(next_rank, (j, lj), (Y, ly)), ry), 1)
        pb = lt_le(pq, grow_le(pq, 15))
        lw0 = lt_le(lw, D.factor(pb, B))
        advance_view = prepare(x, lx)[5]

        def before(lt, lz, first):
            rt, space, _, read, seen = split(first, 5)
            level = apply(many(single, (suc(j), add_lt(lj, O)), (T, lt), (mul(q, Y), D.bounded_succ(fit))), rt, after_rank)
            room = rw(level, lambda a: budget(N, a, z), space)
            low = rw(level, lambda a: residue(mul(C, a), z, ap(M, c, u)), read)
            prior = apply(at(drop, Y, z, c, u), py, low)
            typed = many(hyp(need[-1]), (j, lj), (Y, ly), (z, lz), (w, lw), (u, lu), (y, ly0))
            changed = apply(typed, ry, fit, room, prior, walk0)

            def updated(ls, body):
                current, track = split(body)
                small, remaining = split(apply(at(advance, Y, z, t), py, room, ls))
                result = apply(many(advance_view, (j, lj), (h, lh), (z, lz), (w, lw0), (t, small)), seen, track)
                return intro_exists(F(j, ap(K, h, w), x, y), [(Y, ly), (t, small)], pack(ry, remaining, ly0, current, result))
            return get(changed, t, updated)
        return intro_all(idx, intros([ry.f, fit.f, old.f, walk0.f], wrap_ex(old, [T, z], before)))
    out = pack(unique(), start(), step())
    assert out.f == conj(*fixed_laws(q, m, Q, J, C, b, F))
    return gens([q, m, Q, J, C, b], intros(hs, out))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
