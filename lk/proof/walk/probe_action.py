"""One exact integer move induces the right transformation at every modulus."""
from geometry import *
from observe import view, choose_mod
from residue_letter import active
from blocks import be_inside
from blocks_of_terms import choose_all
from fingerprints import tracks


def follows(K, N, m, l, z, t):
    def see(a, i, s):
        return view(m, N, a, i, s)

    def change(a, l, s, u):
        return symbol(m, a, l, s, u)
    return tracks(K, z, l, t, see, change)


def prove(reads, motion, updates, interleave, residues):
    K, N, m, l, z, t, x, y, u, v, r, s, p, q = vv(2011, 14)
    a = V(2796)
    mm = mul(m, m)
    hs = [dy(N), dy(m), LE(mm, K), LT(z, N), LT(t, N), exact_letter(l, z, t)]
    dn, dm, cap, lz, lt, full = map(hyp, hs)
    pm = proj(dm, 0)
    lane0, lane1, _ = split(law(interleave, N, dn), 3)
    columns = [x, y, u, v]
    outputs = [r, s, p, q]
    values = [z, z, t, t]
    bounds = [lz, lz, lt, lt]

    def supply(i):
        return at(proj([lane0, lane1][i % 2], 0), values[i])

    def given(ls, cells):
        words = [law(side(at(proj(reads, 0), N, values[i], columns[i]), i % 2), ls[i], bounds[i], cells[i]) for i in range(4)]
        low = hyp(band(m, a))

        def eval_at(f, lf, tag, hf, present):
            supply0 = proj(law(residues, f, m, hf), 0)

            def reduced(bs, mods):
                def state(i):
                    val = slot(m, outputs[i], outputs[i + 1])
                    limit = lt_le(D.add_l(mul(m, outputs[i]), bs[i + 1]), D.left(D.succmul(m, outputs[i]), D.times_l(pm, D.discard(outputs[i], m, bs[i]))))
                    target = view(m, N, a, values[i], val)
                    rest = -W.expr[-be_inside(target, f)][2]
                    body = pack(cells[i], cells[i + 1], mods[i], mods[i + 1], refl(val))
                    seq = [(columns[j], ls[j]) for j in [i, i + 1]] + [(outputs[j], bs[j]) for j in [i, i + 1]]
                    proof = give(target, f, lf, pair(tag, intro_exists(rest, seq, body)))
                    return val, limit, proof
                start, small, before = state(0)
                end, smaller, after = state(2)

                def coord_update(i):
                    h = 1 - i
                    args = [columns[i], columns[h], columns[2 + i]]
                    shift = at(motion, z, t, *args)
                    update = law(updates, f, m, l, *args, outputs[i], outputs[h], outputs[2 + i], hf,
                        bs[i], bs[h], bs[2 + i], mods[i], mods[h], mods[2 + i])

                    def pick(k, known):
                        true = use(by_move(full, k), known)
                        step = apply(side(by_move(shift, k), i), true, words[i], words[h], words[2 + i])
                        return apply(side(by_move(update, k), i), known, step)
                    return classify(l, pick)
                cell = pack(refl(start), coord_update(0), coord_update(1), refl(end))
                hit = intro_exists(active(f, m, l, start, end), list(zip(outputs, bs)), cell)
                other = active(m if present else a, m, l, start, end)
                select = impose(present, low if present else hyp(-low.f), hit, other)
                transition = impose(True, small, select, EQ(end, start))
                target = W.expr[-W.expr[-follows(K, N, m, l, z, t)][2]][2]
                seq = [(start, lt_le(small, cap)), (end, lt_le(smaller, cap))]
                return intro_exists(target, seq, pack(before, transition, after))
            return choose_all([(w, at(supply0, c)) for w, c in zip(outputs, columns)], reduced)

        def yes(b):
            tag = impose(True, b, refl(a), EQ(a, m))
            return eval_at(a, proj(b, 1), tag, pack(dm, *split(b)), True)

        def no(b):
            tag = impose(False, b, refl(m), EQ(m, a))
            high = add_pos_left(m, pm)
            return eval_at(m, high, tag, pack(dm, pa(15, m), high), False)
        return intro_all([(a, K)], by_cases(low.f, yes, no))
    result = choose_all([(c, supply(i)) for i, c in enumerate(columns)], given)
    return gens([K, N, m, l, z, t], intros(hs, result))


if __name__ == '__main__':
    certify(prove)
