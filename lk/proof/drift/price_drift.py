"""Both directions of the mean bound for all roots at successive periods."""
from drift_instance import *
from step_payment import stage_data, arithmetic_facts, rules_for, stage_hs, stage_periods


def drift_guards(site):
    return [*stage_hs(site), site.info[6].f]


def prove(instance, means, records, rows):
    setup_arrays()
    fs = family_vars()
    site = PathSite(fs)
    table = read_rows(site)
    hs = [*drift_guards(site), table.f]
    d = time_var()
    time, flags, seq = stage_periods(site, d)
    step = [d, hyp(LT(*time)), *map(hyp, flags)]
    fr, averages = split(law(means, *fs, *map(hyp, site.site_hs()), site.words))
    frame0 = split(fr, 12)
    high, pos, fee, coded = split(law(rows, *fs, *bank_vars(), *arithmetic_facts(site), table), 4)
    prices = hyp(site.info[6].f)
    frames = split(proj(proj(proj(prices, 1), 0), 1), 4)
    room = split(frames[0], 13)[11]
    _, layout, depth = stage_data(site)
    facts = [*layout, *frame0[:6], room, high, fee, pos, *split(inst(coded, *seq[0]), 8)]
    r, t = vv(2485, 2)
    roots = ran([r, t], suc(site.c))
    nodes = []
    for p, (z, l) in zip(seq, slots0(roots)):
        node = hyp(site.tree(p[0])(site.n, W.Z, z))
        nodes.append(node)
        facts.extend([l, node, *rules_for(site, averages, p, z, l, node)])
    point = law(records, *fs, *map(hyp, stage_hs(site)), *step)
    facts.append(apply(many(point, *slots0(roots)), *nodes))
    concrete = at(instance, *fs, *bank_vars(), d, *site.frame, site.x, site.u, site.c, site.e, r, t, site.D, site.f, site.eps)
    needed, _ = premise_list(concrete)
    data = {p.f: p for p in facts}
    for i, f in enumerate(needed):
        if f not in data:
            print('absent', i, show(f, 5), flush=True)
    near = apply(concrete, *(data[f] for f in needed))
    readings = intro_all(roots, intros([a.f for a in nodes], near))
    return gens([*fs, *bank_vars()], intros(hs, intro_all([time], intros(flags, readings))))


if __name__ == '__main__':
    certify(prove)
