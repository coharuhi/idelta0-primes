"""Pay the full 27-test bill on every admissible step of an actual section."""
from local_records import *
from walk_charge import budget, charge_terms


def energy_hs(site):
    return [*stage_hs(site), site.info[6].f, read_all(site).f]


def charge_args(site):
    fee = mul(site.L, site.f)
    return [site.q, site.x, site.w, site.s, site.f, site.D, site.f, [fee] * 10]


def cost(site):
    return budget(*charge_args(site))


def bill(site):
    return LE(mul(power(site.q, 48), cost(site)), mul(site.D, mul(site.c, site.c)))


def get_estimate(site, proof, price):
    given, layout, depth = stage_data(site)
    pq = proj(given[9], 0)

    def up_to(i, j):
        return grow_le(lt_le(pq, grow_le(pq, i)), j - i)
    q = site.q
    meet = setup_normal([q])[1](D.factor(lt_le(pq, grow_le(pq, 5)), power(q, 96)), power(q, 96), site.D)
    bounds = [up_to(6, 12), up_to(7, 16), pa(15, site.s), pa(15, site.f), meet, pa(15, site.f), *[price] * 10]
    fixed = law(proof, site.s, site.f, site.D, site.f, *[mul(site.L, site.f)] * 10, *bounds)
    paid = proj(proj(fixed, 1), 1)
    distinguish(paid.f, bill(site))
    return paid


def arithmetic_facts(site):
    given, layout, depth = stage_data(site)
    low = proj(given[0], 0)
    small = given[8]
    distinguish(low.f, arithmetic(site)[0])
    return low, small, depth


def space_for_trees(site, means, spaces):
    hs = arithmetic_facts(site)
    fr, averages = split(law(means, *site.fs, *map(hyp, site.site_hs()), site.words))
    frame0 = split(fr, 12)
    high = proj(law(spaces, site.h, site.x, *hs), 0)
    fees, fixed = split(hyp(site.info[6].f))
    frames = split(proj(proj(fixed, 0), 1), 4)
    room = split(frames[0], 13)[11]
    low, small, depth = hs
    given, layout, depth = stage_data(site)
    pq = proj(given[9], 0)
    pos = lt_le(pq, grow_le(pq, 7))
    below = le_le(short_rows(site.x), weak_lt(depth))
    facts = [small, below, pos, *layout, *frame0, *frames, room, high]
    return facts, averages


def rules_for(site, averages, period, root, lr, term):
    entire = split(inst(averages, *period), 6)
    return [*entire[1:4], law(entire[4], root, lr, term)]


def prove(instance, means, records, trees, spaces):
    setup_arrays()
    fs = family_vars()
    site = Site(fs)
    table = read_all(site)
    bank = site.bank(table)
    hs = energy_hs(site)
    d = time_var()
    time, flags, seq = stage_periods(site, d)
    step = [d, hyp(LT(*time)), *map(hyp, flags)]
    facts, averages = space_for_trees(site, means, spaces)
    coded = law(trees, *fs, *bank_vars(), *arithmetic_facts(site), table)
    matrices, paths = [split(inst(coded, *p), 17) for p in seq]
    facts.extend([*matrices, *paths[8:]])
    r, t = vv(2485, 2)
    roots = ran([r, t], suc(site.c))
    nodes = []
    for p, (z, l) in zip(seq, slots0(roots)):
        node = hyp(site.tree(p[0])(site.n, W.Z, z))
        nodes.append(node)
        facts.extend([l, node, *rules_for(site, averages, p, z, l, node)])
    point = law(records, *fs, *map(hyp, stage_hs(site)), *step)
    facts.append(apply(many(point, *slots0(roots)), *nodes))
    concrete = at(instance, *fs, *bank_vars(), d, *instance_parameters(site, r, t))
    needed, _ = premise_list(concrete)
    data = {p.f: p for p in facts}
    for i, f in enumerate(needed):
        if f not in data:
            print('absent', i, show(f, 5), flush=True)
    price, step0 = split(apply(concrete, *(data[f] for f in needed)))
    initial = law(site.moments, *step)

    def forget(p):
        return get(proj(initial, 0), r, lambda lr, ar: get(proj(proj(initial, 1), 0), t, lambda lt, bt:
            cut(lr, cut(ar, cut(lt, cut(bt, p))))))
    paid = get_estimate(site, proj(hyp(site.info[6].f), 0), forget(price))
    result = pair(paid, forget(step0))
    return gens([*fs, *bank_vars()], intros(hs, intro_all([time], intros(flags, result))))


if __name__ == '__main__':
    certify(prove)
