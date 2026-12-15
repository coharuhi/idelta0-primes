"""Install the concrete word evaluator throughout the remaining counting and tree statements."""
from machine import *
from adaptive_layers import parts, body
from interval_bound import init_int
from sized import oldradix, stop, family
from domains import endrank
import interval_bound as IB


def substitute(x, y):
    i, args = locate(x)
    if i == 216 and len(args) == 8:
        q, Q, J, b, P0, a, w, s = args
        return machine(q, b, P0, a, w, s, y)
    return R(x, y)


def narrow(f):
    # The long alternative is an auxiliary value, a scale, and a precision.
    # Inside, keep the price constraint and the aligned trees.
    _, aux, g = W.expr[f]
    _, d, h = W.expr[g]
    ld, h = parts(h, 2)
    pd, h = parts(h, 2)
    _, gamma, k = W.expr[h]
    lg, k = parts(k, 2)
    cost, det, claims = parts(k, 3)
    result = W.E(aux, W.E(d, conj(ld, pd, W.E(gamma, conj(lg, cost, claims)))))
    return result, det


def prove():
    h, m, J, Q = vv(1100, 4)
    d, aux, gamma = V(976), V(977), V(1401)
    b = IB.b
    q = radix(up(h))
    K, words = rep(q, 16), rep(q, 15)
    B, U = rep(radix(h), 20), rep(limit(b), 20)
    big = LT(W.O, b)
    slots = [(h, suc(limit(b))), (m, B), (J, q), (Q, suc(b))]
    chosen = [oldradix(b, h), stop(b, h), *family(b, h, m), LE(twice(Q), b), LT(b, mul(Q, twice(q))),
            endrank(q, J, Q), endrank(K, J, rep(Q, 16))]
    theorem = expand.copy('compact', substitute)
    print('installed', W.total_lines, flush=True)
    prev = -W.expr[theorem.f][1]
    core = apply(at(hyp(prev), b), hyp(big), hyp(IB.totality))
    tests, choice = body(core.f, slots, len(chosen))
    assert tests == chosen
    _, short, large = W.expr[choice]
    thin, target = narrow(large)
    need = W.A(b, chain(big, IB.totality, every(slots, chosen, OR(short, thin))))
    info = apply(many(apply(at(hyp(need), b), hyp(big), hyp(IB.totality)), *slots0(slots)), *map(hyp, chosen))
    low, dr, _, _ = split(hyp(chosen[0]), 4)
    v = V(3638)
    top = get(hyp(chosen[5]), v, lambda lv, r: give(frame_inputs(h, b, m)[-1], v, lv, r))
    actual = law(reuse.copy('machine'), h, b, m, low, dr, *map(hyp, chosen[2:5]), top)
    a, _, u, v, t, w = vv(2762, 6)
    single = split(at(actual, a), 5)[3]
    idx = [(a, K), (w, K), (t, K), (u, K), (v, K)]
    det = intro_all(idx, law(single, words, w, t, u, v, *[p for _, p in slots0(idx)[2:]]))
    assert det.f == target

    def insert(found):
        def receive(ld, sequence):
            pos, entries = split(sequence)

            def process(lg, data):
                cost, claims = split(data)
                outside = W.expr[large][2]
                _, data = parts(W.expr[outside][2], 2)
                _, precision = parts(data, 2)
                update = give(precision, gamma, lg, pack(cost, det, claims))
                return choose(large, aux, give(outside, d, ld, pair(pos, update)))
            return get(entries, gamma, process)
        return get(found, d, receive)
    large0 = unpack(hyp(thin), aux, insert)
    second = prove_by_contra(-choice, large0, proj(hyp(-choice), 1))
    first = prove_by_contra(-choice, hyp(short), proj(hyp(-choice), 0))
    done = intro_all(slots, intros(chosen, cases(info, first, second)))
    proof = gen(b, intros([big, IB.totality], done))
    assert proof.f == prev
    with open(sys.argv[1].removesuffix('iterated.lk') + 'iterated_needed.goal', 'w') as stream:
        seen = {}

        def emit(i):
            if i < 0:
                return -emit(-i)
            if i not in seen:
                k, *args = W.expr[i]
                ids = args if k == 'v' else list(map(emit, args))
                seen[i] = len(seen) + 1
                print(k, *ids, file=stream)
            return seen[i]
        print('goal', emit(need), file=stream)
    return intro(need, use(theorem, proof))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
