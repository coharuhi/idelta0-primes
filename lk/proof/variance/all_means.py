"""All summed trees and their exact leaves, with the same code at every period."""
from section_instance import *


def stage_data(site):
    *given, end, each, same, diff, full = map(hyp, site.site_hs())
    depth = proj(proj(end, 1), 0)
    return given, [proj(end, 0), each, same, diff], depth


def frame_facts(site):
    given, layout, depth = stage_data(site)
    pq = proj(given[9], 0)
    fit = grow_le(lt_le(pq, grow_le(pq, 6)), 10)
    call = law(previous('site_frame'), *site.fields, site.x, site.s, *given, depth, fit)
    return split(call, 12)


def prove():
    fs = family_vars()
    site = Site(fs)
    p = V(3204)

    def replace(x, v):
        tag, args = locate(x)
        if tag == 4 and len(args) == 1:
            return site.loc(*args, v)
        if tag == 230 and len(args) == 2:
            return site.hit(args[0], p, args[1])
        if tag == 231 and len(args) == 3:
            return site.T(p, *args, v)
        return R(x, v)
    given, layout, depth = stage_data(site)
    facts = frame_facts(site)
    point = (p, suc(site.w))
    family = inst(hyp(site.words.f), p, hyp(LT(*point)))
    raw = expand.copy('word_tree', replace)
    proof = at(raw, *site.frame, site.n, site.u, site.w, site.s, site.f)
    for data in [*facts[:9], proj(layout[0], 0), family]:
        distinguish(-W.expr[proof.f][1], data.f)
        proof = use(proof, data)
    result = pair(pack(*facts), intro_all([point], proof))
    return gens(fs, intros([*site.site_hs(), site.words.f], result))


if __name__ == '__main__':
    run(prove)
