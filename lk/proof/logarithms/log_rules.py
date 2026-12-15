"""Log(1)=0. Both 2X and 2X+1 increase the logarithm by exactly one."""
from length_capacity import *


def chart_for(available, M, positive, C, callback):
    j, u = vv(1460, 2)

    def take(_, entry):
        def inside(_, facts):
            def read(*args):
                value = callback(proj(args[-1], 0))
                for bound in args[:-1]:
                    value = cut(bound, value)
                return value
            return wrap_ex(split(facts, 3)[2], C.vars, read)
        return get(proj(entry, 0), u, inside)
    return get(law(available, M, positive), j, take)


def write_log(X, C, k, d, sm, dd, high, good, lk, hit):
    F = Chart(X, 1261)
    args = []
    for a, b in C.bounds:
        args.extend([a, hyp(LT(a, b))])
    data = witness(F.says(k, d), *args, pack(good, lk, hit))
    return give(log_graph(X, k), d, under(sm), pack(dd, high, data))


def prove(available):
    X, k, M, d, j = vv(1440, 5)
    O, Z = W.O, W.Z
    C0 = Chart(O, 1450)

    def zero(ok):
        pa0, zero0, *_ = split(ok, 5)
        return write_log(O, C0, Z, O, pa(15, O), Y.dy_one(), at(D.gt, O), ok, pa0, zero0)
    first = chart_for(available, O, pa(6), C0, zero)
    A, C = Chart(X, 1470), Chart(M, 1474)
    cross = common_index(A, C)
    logged = hyp(log_graph(X, k))
    low = hyp(LE(twice(X), M))
    high = hyp(LE(M, suc(twice(X))))

    def step(ld, dd, tall, ga, lk, hit):
        bound = last_le(ld)
        small = le_le(plus_bounds(bound, bound), low)
        inside = lt_le(add_pos_left(d, proj(dd, 0)), small)
        pM = lt_trans(proj(dd, 0), inside)
        enough = D.discard(X, twice(d), tall)
        norm, adj, derive = setup_normal()
        last = adj(plus_bounds(enough, enough), suc(suc(twice(X))), twice(twice(d)))
        lt = le_lt(high, lt_le(at(D.gt, suc(twice(X))), last))

        def put(gc):
            _, _, all0, _, next0 = split(gc, 5)

            def read(lj, entry):
                match = law(cross, d, k, j, bound, weak_lt(inside), dd, lk, lj, hit, entry)
                next_index, value = split(law(next0, d, inside, j, lj, dd, entry))
                answer = write_log(M, C, suc(j), twice(d), small, dbl(d, dd), lt, gc, next_index, value)
                return rw(flip(match), lambda u: log_graph(M, suc(u)), answer)
            return cut(ga, cut(gc, get(law(all0, d, under(weak_lt(inside)), dd), j, read)))
        return chart_for(available, M, pM, C, put)
    proof = read_log(X, k, logged, A, d, step)
    law0 = gen(M, intros([low.f, high.f], proof))
    left0 = law(law0, twice(X), pa(15, twice(X)), weak_lt(at(D.gt, twice(X))))
    right0 = law(law0, suc(twice(X)), weak_lt(at(D.gt, twice(X))), pa(15, suc(twice(X))))
    return pair(first, gens([X, k], intro(logged.f, pair(left0, right0))))


if __name__ == '__main__':
    certify(prove)
