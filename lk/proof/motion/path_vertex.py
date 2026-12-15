"""The image of a partial shear or a one-bit path is unique. Prefix zero fixes the input."""
from matrix_values import *
from advance import or1, or2
from bitappend import combine_iff, reflect
from halves import boole
from xormask import xor


def path_length(x, i):
    return add(x, b01(i // 2)) if i < 4 else W.O if i < 8 else W.Z


def path_vertex(x, u, i, j, y, z, loc=mask_at):
    if i < 4:
        return motion_map(u, x, i, y, z, loc, j)
    if i < 8:
        return OR(AND(EQ(j, W.Z), EQ(y, z)), AND(EQ(j, W.O), lower_flip(u, i - 4, y, z, loc)))
    return EQ(y, z)


def prove():
    x, u = vs = vv(1350, 2)
    j, y, z, v, d, t = vv(1352, 6)
    k = V(2450)
    hs = [dy(u), *layout(u, row(x), mask_at)]
    dy0, each, only, same = map(hyp, hs)
    ext = proj(law(previous('cube'), u, dy0), 1)
    ly, lz, lv, lk = map(lambda a: hyp(LT(a, u)), (y, z, v, k))
    dk = hyp(dy(k))

    def unique(left, right):
        f = law(left, k, lk, dk)
        g = law(right, k, lk, dk)
        match = intro_all([(k, u)], intro(dk.f, combine_iff(f, reflect(g))))
        return law(ext, z, lz, v, lv, match)

    def single(i):
        def hit(j, z):
            return path_vertex(x, u, i, j, y, z)
        A, B = hyp(hit(j, z)), hyp(hit(j, v))
        if i < 4:
            eq0 = unique(A, B)
            target = hit(W.Z, y)
            k0 = V(2450)
            # Read the body under k < u and dy(k).
            _, aim = body(target, [(k0, u)], 1)
            aim = W.sub(aim, k0, k)
            xnor = -W.expr[parts(aim, 2)[0]][2]
            forbidden = W.expr[parts(xnor, 2)[0]][2]
            assert W.expr[forbidden][:2] == ('E', V(3583))
            # The existential witness itself cannot occur outside its scope.
            no = prove_by_contra(forbidden, refl(W.Z), get(hyp(forbidden), t, lambda lt, pr: absurd(lt, pa(5, t), -EQ(W.Z, W.Z))))
            zero = boole(aim, [bit(k, y), forbidden], no)
            identity = intro_all([(k, u)], intro(dk.f, zero))
        elif i < 8:
            start, end = W.expr[A.f][1:]
            start0, end0 = W.expr[B.f][1:]

            def side(a, b):
                e, p = split(hyp([start, end][a]))
                f, r = split(hyp([start0, end0][b]))
                if a != b:
                    gate = trans(flip(e), f)
                    if a:
                        gate = flip(gate)
                    return absurd(L(gate, pa(6)), pa(15, W.O), EQ(z, v))
                if not a:
                    return trans(flip(p), r)
                ix = num(i - 4)

                def left(ld, P):
                    def right(lt, Q):
                        same = law(only, ix, small_head(x, i - 4), d, ld, t, lt, proj(P, 0), proj(Q, 0))
                        first = rw(same, lambda h: change(u, h, y, z), proj(P, 1))
                        return unique(first, proj(Q, 1))
                    return get(r, t, right)
                return get(p, d, left)
            eq0 = cases(A, cases(B, side(0, 0), side(0, 1)), cases(B, side(1, 0), side(1, 1)))
            identity = or1(pair(refl(W.Z), refl(y)), W.expr[hit(W.Z, y)][2])
        else:
            eq0 = trans(flip(A), B)
            identity = refl(y)
        distinguish(identity.f, hit(W.Z, y))
        law0 = gen(j, intro_all([(y, u), (z, u), (v, u)], intros([A.f, B.f], eq0)))
        return pair(gen(y, identity), law0)
    return gens(vs, intros(hs, pack(*map(single, range(9)))))


if __name__ == '__main__':
    run(prove)
