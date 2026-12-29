"""Three tests, one common sibling and three unmasked root values.
Adapted from proof/alignment/{twisted,trio}. A single derivation with
an open arithmetic parameter is universally closed and instantiated.
"""
from leanless.consumers import *
from leanless.tiny import decide as by_cases
from leanless import consumers as C
import inst as expand
import sys


def tag():return V(2490)


def tagged(x,y):
    return R(index(x),y)


def index(x):return add(twice(twice(x)),tag())


def graph(n,f,x,y):
    j=V(2450)
    return Ball(j,n,IF(dy(j),iff(bit(j,y),-iff(bit(j,x),f(j)))))


def salt(i, X, T):
    def join(a, b):
        return add(mul(add(a, b), add(a, b)), a)
    return R(add(twice(twice(join(i, join(X, T)))),suc(twice(W.O))), W.Z)


def masked(n, z, X, T, x):
    return graph(n, lambda k: salt(k, X, T), z, x)


def for_mask(name):
    x, t = vv(2395, 2)

    def replace(a, b):
        return salt(a, x, t) if b == W.Z else R(a, b)
    return gens([x, t], expand.copy(name, replace))


def twisted(full,n,c):
    word,L0=vv(2296,2)
    B=V(2491)
    pars=vv(2480,4)
    params=[*pars,word,L0]
    required,theorem=open0(at(full,*params),8)
    Z, O = W.Z, W.O
    k, z, X, t = vv(1550, 4)
    v = V(1560)
    a, s = vv(1570, 2)
    d, y, x, j, g, w, p = vv(2370, 7)
    dn, each, total, unique, leaf, root0, sibling = split(theorem, 7)
    bound = hyp(LT(c, B))

    def pre(k, z):
        return AND(LE(k, L0), LT(z, n))

    def valid(k, x, v):
        raw = end(end(at(total, k, x).f))
        return W.sub(cut_bex(raw), W.expr[raw][1], v)

    def seen(k, z, X, t, v):
        e = V(2359)
        return Bex(e, n, AND(masked(n, z, X, t, e), valid(k, e, v)))

    def get0(k, z, X, t, v):
        ok = pre(k, z)
        return conj(LE(v, c), IF(ok, seen(k, z, X, t, v)), IF(-ok, EQ(v, Z)))
    move = for_mask('alignment/commute')
    take, one = split(proj(use(at(for_mask('masks/xormask'), X, t, n), dn), 0))

    def choose0(k, z, X, t, v, data, ok):
        return use(proj(proj(data, 1), 0), ok)
    guard = pre(k, z)

    def fill(ok):
        lk, lz = split(ok)

        def new(lx, masked0):
            def got(lv, graph0):
                data = give(seen(k, z, X, t, v), x, lx, pair(masked0, graph0))
                true = pack(D.from_succ(v, c, lv), intro(ok.f, data), intro(-ok.f, absurd(ok, hyp(-ok.f), EQ(v, Z))))
                return give(Bex(v, B, get0(k, z, X, t, v)), v, le_lt(D.from_succ(v, c, lv), bound), true)
            return get(apply(at(total, k, x), lk, lx), v, got)
        return get(inst(take, z, lz), x, new)

    def empty(no):
        true = pack(pa(5, c), intro(guard, absurd(no, hyp(guard), seen(k, z, X, t, Z))), intro(-guard, refl(Z)))
        return give(Bex(v, B, get0(k, z, X, t, v)), Z, le_lt(pa(5, c), bound), true)
    all_ = gens([k, z, X, t], by_cases(guard, fill, empty))

    def val(v):
        return hyp(get0(k, z, X, t, v))
    upper = gens([k, z, X, t], intro_all([(a, B)], intro(val(a).f, proj(val(a), 0))))

    def checked(ok):
        lk, lz = split(ok)

        def common(lx, g1, lj, g2):
            eq = apply(many(one, (z, lz), (x, lx), (j, lj)), proj(g1, 0), proj(g2, 0))
            b = rw(flip(eq), lambda p: valid(k, p, s), proj(g2, 1))
            return apply(at(unique, k, x, a, s), lk, proj(g1, 1), b)
        q = [choose0(k, z, X, t, v, val(v), ok) for v in (a, s)]
        return get(q[0], x, lambda l, f: get(q[1], j, lambda ll, ff: common(l, f, ll, ff)))

    def default(no):
        u, v = [use(split(val(r), 3)[2], no) for r in (a, s)]
        return trans(u, flip(v))
    single = gens([k, z, X, t], intro_all([(a, B), (s, B)], intros([val(a).f, val(s).f], by_cases(guard, checked, default))))
    lz, lx, ly = [hyp(LT(q, n)) for q in (z, x, y)]
    m = hyp(masked(n, z, X, t, x))

    def pick(k, z, lk, lz, x, lx, v, raw, hit):
        def read0(lj, data):
            eq = apply(many(one, (z, lz), (j, lj), (x, lx)), proj(data, 0), hit)
            return rw(eq, lambda u: valid(k, u, v), proj(data, 1))
        return get(choose0(k, z, X, t, v, raw, pair(lk, lz)), j, read0)
    leafval = hyp(get0(Z, z, X, t, v))
    first = pick(Z, z, pa(5, L0), lz, x, lx, v, leafval, m)
    leaves = gens([z, X, t, x, v], intros([lz.f, lx.f, m.f, leafval.f], use(at(inst(leaf, x, lx), v), first)))

    def constant(lp, q):
        graph0 = hyp(get0(L0, z, X, t, v))
        raw = choose0(L0, z, X, t, v, graph0, pair(pa(15, L0), lz))

        def evaluate(lx, data):
            return use(at(inst(q, x, lx), v), proj(data, 1))
        result = gens([z, X, t, v], intros([lz.f, graph0.f], get(raw, x, evaluate)))
        # Retain the unmasked characterization of the root.
        both = pair(q, result)
        return give(Bex(p, suc(c), both.f), p, lp, both)
    root = get(root0, p, constant)
    lk, ld = hyp(LT(k, L0)), hyp(LT(d, n))
    raw=at(sibling,k,d,z,y,v,a,s).f
    place=hyp(-W.expr[end(end(raw))][1])
    flip0 = hyp(change(n, d, z, y))
    val0 = hyp(get0(k, z, X, t, v))
    val1 = hyp(get0(k, y, X, t, a))
    val2 = hyp(get0(suc(k), z, X, t, s))

    def pair0(lx, g1, lw, g2):
        hit, old = split(g1)
        other, new = split(g2)
        together = apply(at(move, X, t, n, d, z, y, x, w), flip0, hit, other)
        parent = pick(suc(k), z, D.discard(k, L0, lk), lz, x, lx, s, val2, hit)
        return apply(at(sibling, k, d, x, w, v, a, s), lk, ld, place, lx, lw, together, old, new, parent)
    raw0 = choose0(k, z, X, t, v, val0, pair(weak_lt(lk), lz))
    raw1 = choose0(k, y, X, t, a, val1, pair(weak_lt(lk), ly))
    local = get(raw0, x, lambda l, f: get(raw1, w, lambda ll, ff: pair0(l, f, ll, ff)))
    law = gens([k, d, z, y, X, t, v, a, s], intros([lk.f, ld.f, place.f, lz.f, ly.f, flip0.f, val0.f, val1.f, val2.f], local))
    return gens([*params, B], intros([*required, bound.f], pack(dn, each, all_, upper, single, leaves, root, law)))


def num(k):
    if k == 0:
        return W.Z
    if k == 1:
        return W.O
    return suc(num(k - 1))


def apply0(proofs):
    if not proofs:
        return None
    acc = proofs[-1]
    for v in reversed(proofs[:-1]):
        acc = pair(v, acc)
    return acc


def bind(assumptions, pr):
    for bound, test in reversed(assumptions):
        pr = intro_all([bound], intro(test.f, pr))
    return pr


def trio(source,n,c):
    word,L0=vv(2296,2)
    B,Q,rho=vv(2491,3)
    pars=vv(2480,4)
    params=[*pars,word,L0,B]
    Z,O=W.Z,W.O
    parts0=[]
    tests=[]
    prices=[]
    for i in range(3):
        fs,result=open0(at(source,num(i)),4)
        tests.extend(fs)
        calls,view=split(result)
        prices.append(split(calls,4)[-1])
        frame,part=open0(at(view,*params),9)
        if i:assert frame==required
        required=frame
        parts0.append(split(part,8))
    dn, each = parts0[0][:2]
    base = [pr for group in parts0 for pr in group[2:5]]

    def val(i, k, z, X, t, v):
        f = at(parts0[i][2], k, z, X, t).f
        return W.sub(cut_bex(f), W.expr[f][1], v)
    k, z, y, X, t = vv(2111, 5)
    x, d = vv(2316, 2)
    lk, lz, lx, ly = [hyp(LT(a, b)) for a, b in [(k, L0), (z, n), (x, n), (y, n)]]
    point = hyp(masked(n, z, X, t, x))

    def leaf(i):
        v = V(2600 + 2 * i)
        hit = hyp(val(i, Z, z, X, t, v))
        raw = apply(at(parts0[i][5], z, X, t, x, v), lz, lx, point, hit)
        return intro_all([(v, B)], intro(hit.f, raw))
    leaves = gens([z, X, t, x], intros([lz.f, lx.f, point.f], apply0([leaf(i) for i in range(3)])))

    def flipmask(a, b):
        return EQ(a, d) if b == W.Z else R(a, b)
    perm = proj(proj(use(at(expand.copy('masks/xormask', flipmask), n), dn), 0), 0)

    def step(ld, slot):
        def flip0(ly, changed):
            assumptions = []
            done = []
            for i in range(3):
                w, v, a = vv(2600 + 3 * i, 3)
                current = []
                for l, f, g in [(w, suc(k), z), (v, k, z), (a, k, y)]:
                    pr = hyp(val(i, f, g, X, t, l))
                    assumptions.append(((l, B), pr))
                    current.append(pr)
                local = at(parts0[i][7], k, d, z, y, X, t, v, a, w)
                done.append(apply(local, lk, ld, proj(slot, 1), lz, ly, changed, current[1], current[2], current[0]))
            common = intro_all([(X, rho), (t, Q)], bind(assumptions, apply0(done)))
            return give(Bex(y, n, common.f), y, ly, common)
        return get(inst(perm, z, lz), y, flip0)
    sibling = intro_all([(k, L0), (z, n)], get(inst(each, k, lk), d, step))

    def root(index, pr):
        if index < 3:
            label = V(2108 + index)

            def got(lp, data):
                conclusion = root(index + 1, [*pr, (label, data)])
                return give(Bex(label, suc(c), conclusion.f), label, lp, conclusion)
            return get(parts0[index][6], label, got)
        assumptions = []
        values = []
        characterize = []
        observed=[]
        full=split(hyp(required[7]),3)[-1]
        for i, (p, data) in enumerate(pr):
            v = V(2600 + i)
            flag = hyp(val(i, L0, Z, X, t, v))
            assumptions.append(((v, B), flag))
            values.append(apply(at(proj(data, 1), Z, X, t, v), proj(dn, 0), flag))
            characterize.append(proj(data, 0))
            priced=split(use(at(prices[i],*pars),proj(dn,0)),4)[2]
            observed.append(apply(at(priced,word,L0,p),full,proj(data,0)))
        constant = intro_all([(X, rho), (t, Q)], bind(assumptions, apply0(values)))
        return pack(*characterize, *observed, constant)
    result = pack(*base, proj(dn, 0), leaves, sibling, root(0, []))
    return gens([*params, Q, rho], intros([*tests,*required], result))


def integrate(values,actual,n,c,M,A):
    calls=C.consumers(use(actual,hyp(values[5])),n,c,M,A)
    tape=split(calls,4)[2]
    masked=twisted(tape,n,c)
    print('twist',W.total_lines,len(W.expr),flush=True)
    uniform=gen(tag(),intros([*values[:3],values[5]],pair(calls,masked)))
    joint=trio(uniform,n,c)
    print('trio',W.total_lines,len(W.expr),flush=True)
    return pair(uniform,joint)


def main():
    from leanless import localtree,interval,sampler,anchor_tree
    for module in (sampler,localtree,C):module.R=tagged
    localtree.main(13,True,lambda t,l,g:anchor_tree.finish(t,l,g,integrate),'anchor_trio',index)


if __name__=='__main__':
    sys.setrecursionlimit(600000)
    main()
