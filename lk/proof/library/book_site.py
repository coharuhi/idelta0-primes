"""The S554 section, with the original image predicate and separate codes for a second section."""
import sys
sys.setrecursionlimit(50000)
from rounding_room import *
from actual_drift import actual_price
from all_variances import Site, stage_data, variance, bank_vars, family_vars, code_body
from site175 import view, machine, outcome, dimensions, actual_hs
from actual_indices import indexing
from section_counts import image0, alpha, lifted, endpoint0
from realize_data import premise_list
from functools import cached_property


def partner_variables():
    return vv(3751, 43)


def twin_args():
    left = family_vars()
    c, *codes = partner_variables()
    return [(left, bank_vars()), ([*left[:14], c, *codes[:21]], codes[21:])]


def all_arguments():
    (fs, bank), _ = twin_args()
    return [*fs, *bank, *partner_variables()]


def raw_image(site):
    h, b, m, J, Q, Y, j = site.fields
    p, r, i, c = site.params
    q = site.q
    mod = suc(up(h))
    C = floor_size(q)

    def step(a, l, s, t):
        return machine(q, b, site.w, a, l, s, t)
    slots = vv(2870, 4)
    program = alpha(lifted(q, mod, Q, J, C, *slots, site.probe, step))

    def fixed(*args):
        f = program
        for key, x in zip(slots, args):
            f = W.sub(f, key, x)
        return f

    def source(x, v):
        return endpoint0(q, mod, Q, J, C, suc(j), p, x, v, fixed)
    return lambda v: image0(source, b, mul(r, Y), i, v)
from actual_indices import up


class Reading(Site):
    def __init__(self, fs, bank_names):
        super().__init__(fs)
        self.bank_names = bank_names
        self.section = self.params[-1]
        h, b, m, J, Q, Y, j = self.fields
        n0, m0, H, x = self.idx
        q, K, D0, A, N, T = dimensions(h, b, Q)
        self.index = indexing(K, n0, D0, m0, T, H)
        self.A, self.N = A, N
        self.size = mul(self.L, self.D)
        self.probe = lambda a, z, t: view(A, N, a, z, t)
        self.letter = lambda P, a, l, s, t: machine(q, b, P, a, l, s, t)
        self.parent_image = raw_image(self)

    @cached_property
    def ledger(self):
        chosen = law(hyp(statement('all_questions')), *self.fs, *map(hyp, self.site_hs()))
        return self.bank(code_body(chosen, self.bank_names))

    def variances(self, side, k, y, v):
        return variance(self, self.ledger, self.w, side, k, y, v)

    @cache
    def final_word(self, c, i, y):
        u = V(1844)
        section0 = self.parent_image(add(mul(self.u, c), u))
        walk = outcome(self.K, self.N, self.u, self.w, i, y, u, self.probe, self.letter)
        return Bex(u, self.u, AND(section0, walk))

    def mean(self, k, y, v):
        return self.tree(self.w)(k, y, v)

    def first(self, k, y, v):
        return self.tree(W.O)(k, y, v)

    def terminal(self, i, y):
        return self.final_word(self.section, i, y)


def make_sites():
    return [Reading(*args) for args in twin_args()]


def placed(proof_name, first=False, both=False):
    a, b = make_sites()
    P = W.O if first else a.w

    @cache
    def edit(t, v):
        tag, args = locate(t)
        if tag == 299 and len(args) == 1:
            return a.index(args[0], v)
        if tag == 23 and len(args) == 2:
            return a.tree(P)(*args, v)
        if tag == 315 and len(args) == 2:
            return b.mean(*args, v)
        if tag == 318 and len(args) == 1:
            return a.parent_image(*args)
        if tag in (310, 320) and len(args) == 2:
            return (a if tag == 310 else b).hit(args[0], P, args[1])
        if tag in (311, 313) and len(args) == 2:
            return (a if tag == 311 else b).terminal(*args)
        if tag == 314 and len(args) == 3:
            c, l, y = args
            return hit_affine(a.w, c, l, y, lambda i, y: a.final_word(c, i, y))
        if tag in (321, 322, 323, 324) and len(args) == 2:
            i, j = divmod(tag - 321, 2)
            return [a, b][i].variances(j, *args, v)
        return R(t, v)
    return gens(all_arguments() if both else a.fs, expand.copy(proof_name, edit))
