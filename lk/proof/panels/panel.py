"""One word represents all earlier answers for all inputs."""
from locations import *
import locations as E


def init3(path):
    global Z, O, h, B, U, m, K, n, Q, J, i, s, d, cap, total, pars, frame, layout, M, Y0
    E.init2(path)
    Z, O, K = W.Z, W.O, C.K
    h, B, U, m, n, Q, J, i, s, d = C.parameters
    cap, total = L.cap, L.total
    M, Y0 = vv(2555, 2)
    pars, layout = [*L.pars, M, Y0], L.layout
    frame = L.frame + [Y.dy(Y0), *addresses(), depends()]


def place(r, t):
    return R(sums.address(4, [r]), t)


def answer(j, z):
    return R(sums.address(3, [j, z]), W.Z)


def addresses():
    r, t, u = vv(2557, 3)
    return [Ball(r, total, Bex(t, Y0, AND(Y.dy(t), place(r, t)))),
        Ball(r, total, Ball(u, total, Ball(t, Y0, chain(place(r, t), place(u, t), EQ(r, u)))))]


def depends():
    j, z, f = vv(2560, 3)
    return Ball(j, n, Ball(z, M, Ball(f, M, IF(same_input(j, z, f), iff(answer(j, z), answer(j, f))))))


def requested(t):
    j, z, r = vv(2563, 3)
    return Bex(j, n, Bex(z, M, Bex(r, total, conj(place(r, t), location(j, z, r), answer(j, z)))))


def decode(a, j, z):
    r, t = vv(2566, 2)
    return Bex(r, total, Bex(t, Y0, conj(location(j, z, r), Y.dy(t), place(r, t), bit(t, a))))


def prove():
    j, z, r, t, k, f, u, a = vv(2570, 8)
    *first, dy, slots, single, respect = map(hyp, frame)
    exists, force = split(apply(at(reuse.copy('locations'), *L.pars), *first))

    def put(l, v):
        return requested(l) if v == Z else R(l, v)
    term = proj(use(at(expand.copy('cube', put), Y0), dy), 0)
    lj, lz = hyp(LT(j, n)), hyp(LT(z, M))

    def take(la, bits):
        def read_back(lr, lt, info):
            pending, dt, slot, given = split(info, 4)
            find = use(proj(use(inst(bits, t, lt), dt), 0), given)

            def witness(lk, lf, lu, data):
                addr, other, on = split(data, 3)
                eq = apply(many(single, (r, lr), (u, lu), (t, lt)), slot, addr)
                here = rw(flip(eq), lambda p: location(k, f, p), other)
                same, agree = split(apply(at(many(force, (j, lj), (k, lk)), z, f, r), pending, here))
                good = rw(flip(same), lambda b: answer(b, f), on)
                return use(proj(use(many(respect, (j, lj), (z, lz), (f, lf)), agree), 1), good)
            return wrap_ex(find, [k, f, u], witness)
        value = wrap_ex(hyp(decode(a, j, z)), [r, t], read_back)

        def select(lr, position):
            def got(lt, data):
                dt, slot = split(data)
                set0 = intro_exists(requested(t), [(j, lj), (z, lz), (r, lr)], pack(slot, position, hyp(answer(j, z))))
                selected = use(proj(use(inst(bits, t, lt), dt), 1), set0)
                return intro_exists(decode(a, j, z), [(r, lr), (t, lt)], pack(position, dt, slot, selected))
            return get(inst(slots, r, lr), t, got)
        good = get(at(inst(exists, j, lj), z), r, select)
        correct = equiv(decode(a, j, z), answer(j, z), value, good)
        ok = intro_all([(j, n), (z, M)], correct)
        return give(Bex(a, Y0, ok.f), a, la, ok)
    return gens(pars, intros(frame, get(term, a, take)))


if __name__ == '__main__':
    init3(sys.argv[1])
    W.finish(prove())
