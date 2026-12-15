"""Install a predicate on the source cube by reading back only the designated bits."""
from locations import *


def interpretation(n, m, u, A, B, H, tr, cover):
    y, z, v = vv(788, 3)
    ly, lz, enc = map(hyp, [LT(y, m), LT(z, u), encode(n, m, u, A, B, y, z)])
    back = law(tr[5], cover, y, ly, z, lz, enc)
    test = decoded(n, m, u, A, B, H, z)
    direct = give(test, y, ly, pair(back, hyp(H(y))))

    def read(lv, data):
        r = law(tr[7], z, v, lv, y, ly, proj(data, 0), back)
        return rw(r, H, proj(data, 1))
    proof = equiv(H(y), test, direct, get(hyp(test), v, read))
    return intro_all([(y, m), (z, u)], intro(enc.f, proof))


def prove():
    n, m, u = vv(800, 3)
    hs = transport_hs(n, m, u)
    tr = split(law(previous('relocate'), n, m, u, *map(hyp, hs)), 8)
    cover = hyp(covers(n, m, mask_at))
    ok = interpretation(n, m, u, mask_at, other, tagbit, tr, cover)
    assert ok.f == compatible(n, m, u, mask_at, other, tagbit, lambda z: decoded(n, m, u, mask_at, other, tagbit, z))
    return gens([n, m, u], intros([*hs, cover.f], ok))


if __name__ == '__main__':
    run(prove)
