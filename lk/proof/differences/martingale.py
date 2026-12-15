"""Install the prefix-sum telescope at every vertex of a normalized tree."""
from differences import *
from pairednodes import locate
import differences as DD, suffix_tree as NT


def boot(path):
    start(path)
    global n, u, k, y, d, z, l, r, m, w, i, j, t, h, p, q, a, b, Z, O, cap, fee, root, s, v, node, ceiling
    n, u, k, y, d, z, l, r, m, w, i, j, t, h, p, q, a, b = vv(3620, 18)
    cap, fee, root, s, v, node = vv(3641, 6)
    Z, O = W.Z, W.O
    ceiling = V(3680)
    cap = NT.cap = DD.cap = suc(ceiling)


def minus(k, y, a):
    return -W.expr[-components(k, y, a, a)][2]


def parts(h, n):
    givens = []
    for _ in range(n):
        g = hyp(-W.expr[h.f][1])
        givens.append(g.f)
        h = use(h, g)
    return givens, h


def prove():
    assumptions = [Y.dy(u), *layout(n, u), *rules(entry)]
    src = apply(at(reuse.copy('differences'), n, u, cap, fee, root), *map(hyp, assumptions))
    prior, exists, single, odd, stable, local = split(src, 6)
    all_, unique = split(prior, 6)[:2]

    def pick(t, b):
        tag, fields = locate(t)
        if tag in (40, 41) and len(fields) == 1:
            return (normalized if tag == 40 else minus)(fields[0], y, b)
        return R(t, b)
    frame = A.pars
    template = at(expand.copy('telescope', pick), *frame, n, ceiling, fee)
    fr, record = parts(template, 8)
    ly = hyp(LT(y, u))
    j0, x0, v0, w0 = vv(3402, 4)
    lj = hyp(LT(j0, suc(n)))
    lb = hyp(LT(j0, n))

    def total(lx, raw):
        return give(Bex(x0, cap, normalized(j0, y, x0)), x0, lx, raw)
    first = intro_all([(j0, suc(n))], get(many(all_, (j0, lj), (y, ly)), x0, total))
    same = intro_all([(j0, suc(n))], intro_all([(v0, cap), (w0, cap)], many(unique,
          (j0, lj), (y, ly), (v0, hyp(LT(v0, cap))), (w0, hyp(LT(w0, cap))))))

    def right0(lp, lx, data):
        return give(Bex(x0, cap, minus(j0, y, x0)), x0, lx, proj(data, 1))
    other = intro_all([(j0, n)], wrap_ex(many(exists, (j0, lb), (y, ly)), [p, x0], right0))
    tests = [minus(j0, y, f) for f in (v0, w0)]
    lv, lw = hyp(LT(v0, cap)), hyp(LT(w0, cap))

    def agree(lp, raw):
        before = many(single, (j0, lb), (y, ly), (p, lp), (v0, lv), (p, lp), (w0, lw))
        return proj(apply(before, *[pair(raw, hyp(f)) for f in tests]), 1)
    one = get(many(all_, (j0, lt_trans(lb, at(D.gt, n))), (y, ly)), p, agree)
    same0 = intro_all([(j0, n), (v0, cap), (w0, cap)], intros(tests, one))
    i0, t0, _, _, p0, q0 = vv(3661, 6)
    rule0 = many(local, (i0, hyp(LT(i0, n))), (y, ly), (p0, hyp(LT(p0, cap))), (q0, hyp(LT(q0, cap))))
    cond = [normalized(suc(i0), y, t0), normalized(i0, y, p0), minus(i0, y, q0)]
    price = apply(inst(rule0, t0, hyp(LT(t0, cap))), pair(hyp(cond[1]), hyp(cond[2])), hyp(cond[0]))
    branch = intro_all([(i0, n), (t0, cap), (p0, cap), (q0, cap)], intros(cond, price))
    sumrule = apply(record, first, same, other, same0, branch)
    result = pair(src, intro_all([(y, u)], sumrule))
    return gens([*frame, n, u, ceiling, fee, root], intros([*assumptions, *fr], result))


if __name__ == '__main__':
    boot(sys.argv[1])
    W.finish(prove())
