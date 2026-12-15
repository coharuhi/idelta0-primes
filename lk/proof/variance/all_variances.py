"""Both variance trees exist and have exact quadratic leaves at every period, including W."""
from step_payment import *


def variance(site, bank, p, s, k, y, v):
    return path_node(site.q, site.c, site.D, 8, s, W.Z, k, y, v, path_at_period(bank, p), site.frame)


def variance_limit(site):
    return suc(mul(site.L, site.D))


def prove(means, trees, spaces):
    setup_arrays()
    fs = family_vars()
    site = Site(fs)
    table = read_all(site)
    bank = site.bank(table)
    p = V(3204)
    point = (p, hyp(LT(p, suc(site.w))))

    def edit(x, v):
        tag, args = locate(x)
        if tag == 23 and len(args) == 2:
            return site.tree(p)(*args, v)
        if tag == 4 and len(args) == 1:
            return site.loc(*args, v)
        if tag is not None and 242 <= tag < 260 and len(args) == 4:
            i, s = divmod(tag - 242, 2)
            return path_at_period(bank, p)(i, s, *args, v)
        return R(x, v)
    values = expand.copy('path_roles', edit)
    facts, averages = space_for_trees(site, means, spaces)
    coded = law(trees, *fs, *bank_vars(), *arithmetic_facts(site), table)
    facts.extend(split(inst(coded, *point), 17)[8:])
    r = V(2485)
    root = (r, suc(site.c))
    a = hyp(site.tree(p)(site.n, W.Z, r))
    lr = hyp(LT(*root))
    facts.extend([lr, *rules_for(site, averages, point, r, lr, a)])
    raw = at(values, *site.frame, site.q, site.x, site.u, site.c, site.e, r, site.D, site.f)
    needed, _ = premise_list(raw)
    mapping = {pr.f: pr for pr in facts}
    _, _, laws, square, _ = split(apply(raw, *(mapping[f] for f in needed)), 5)
    exists = proj(inst(averages, *point), 0)
    full = get(exists, r, lambda b, z: cut(b, cut(z, laws)))
    pos = proj(stage_data(site)[1][0], 0)
    roots = [law(f, site.n, at(D.gt, site.n), W.Z, pos) for f in split(full, 4)[::2]]
    result = pack(*roots, full, intro_all([root], intro(a.f, square)))
    data = intro_all([(p, suc(site.w))], result)
    return gens([*fs, *bank_vars()], intros([*site.site_hs(), site.selected.f, site.info[6].f, table.f], data))


if __name__ == '__main__':
    certify(prove)
