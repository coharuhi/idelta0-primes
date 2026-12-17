"""Generate primitive LK fragments with formal input and output registers."""
import sys
import write as W
import flat
from functools import cache
from itertools import count


def letter(j):
    def apply(s, t, v):
        return W.R(W.add(W.V(4050 + j), W.add(s, t)), v)

    return apply


def graph(f):
    op, *args = W.expr[abs(f)]
    if op != 'R':
        return None
    x, v = args
    op, *args = W.expr[x]
    if op != '+':
        return None
    j, st = args
    code = W.expr[j]
    if code[0] != 'v' or code[1] <= 4050:
        return None
    _, s, t = W.expr[st]
    return code[1] - 4050, (s, t, v)


base = W.line


def record(op, *args):
    instructions.append((op, *args))
    return base(op, *args)


def section(key, extras=()):
    global instructions
    instructions = [None]
    W.proofs = 0
    W.identities.clear()
    W.subst_lemma.cache_clear()
    # Syntax identifiers above the formal parameters are local to a block.
    W.sub.cache_clear()
    h, B, U, b, K = params = list(map(W.V, (480, 500, 481, 482, 534)))
    N, L, A, factor = map(W.V, (537, 4000, 4001, 4002))

    def call(name, indices, *terms, rename=None):
        ps = {i: letter(j) for i, j in indices.items()}
        return W.at(flat.template(name, weight, params, ps, rename, directory=directory), *params, *terms)

    def inputs(p):
        for j in (1, 2):
            a = -W.expr[p.f][1]
            p = W.use(p, W.Fact(a, frozenset(gamma), W.line('input', j)))
        return p

    global gamma
    if key == 'seed':
        gamma, step = flat.premises(call('seed', {}))
        out = flat.relation(step.f, W.V)
    elif key in ('even', 'odd'):
        start = 3100 + 6 * (key == 'odd')
        names = dict(zip([2998, 2999, 3000, 3001, 3003, 3800], range(start, start + 6)))
        hs, step = flat.premises(call('grow', {1: 1}, L, A, rename=lambda x: names.get(x, x)))
        if hs != gamma:
            raise ValueError('premises differ from the seed')
        out = flat.relation(W.expr[step.f][2], W.V)
    elif key == 'pair':
        step = inputs(call('compose', {1: 1, 2: 1, 3: 2, 4: 3}, L, A, factor))
    elif key == 'end':
        done = inputs(call('seal', {1: 1, 2: 1, 4: 2}, factor))
        hs, cut = flat.premises(call('clip', {1: 2}, factor, W.mul(factor, K), N))
        if hs != gamma:
            raise ValueError('premises differ from the seed')
        result = W.gens([N, K], W.intros(gamma, W.use(cut, done)))
        if specialize:
            result = W.at(result, *specialize)
        step = W.gens([*outer, h, B, U, b], result)
    else: raise ValueError(key)
    outputs = {}
    for mode in sorted(extras):
        op, *fields, sign, s, t, v = mode
        f = sign * out(s, t, v)
        if op == 'id':
            n = W.identity(f)
        elif op == 'eq':
            x, l, r = fields
            p = W.subst_lemma(x, f, l, r)
            old, eq = W.sub(f, x, l), W.EQ(l, r)
            n = W.weak(p, {eq, old}).n
            if old == eq:
                n = W.line('w', n, -eq)
        elif op == 'syntax':
            n = f
        else: raise ValueError(op)
        outputs[mode] = n
    return step, outputs

NREF = {'id': 0, 'eq': 0, 'pa': 0, 'ind': 0, 'refl': 0, 'ex': 1, 'all': 1, 'and': 2, 'or': 1, 'cut': 2, 'c': 1, 'w': 1}


class Plan:
    def __init__(self, key, needs):
        top, exports = section(key, needs)
        self.top = top
        self.reqs = set()
        self.stmts = []
        self.table = {}
        self.program = instructions
        self.proof = cache(self.proof)
        self.form = cache(self.form)
        self.result = self.proof(top.n)
        self.result_form = self.form(top.f)
        self.outputs = {}
        for m, num in sorted(exports.items()):
            self.outputs[m] = self.form(num) if m[0] == 'syntax' else self.proof(num)

    def generic(self, op, args):
        row = op, *args
        if row not in self.table:
            self.stmts.append(row)
            self.table[row] = len(self.stmts)
        return self.table[row]

    def request(self, k, mode):
        self.reqs.add((k, mode))
        return self.generic('take', (k, mode))

    def form(self, n):
        if n < 0:
            return -self.form(-n)
        op, *args = W.expr[n]
        if graph(n):
            k, ts = graph(n)
            return self.request(k, ('syntax', 1, *ts))
        return self.generic(op, args if op == 'v' else map(self.form, args))

    def proof(self, n):
        op, *args = self.program[n]
        if op == 'input':
            return self.generic(op, args)
        if op in ('eq', 'id') and graph(args[-1]):
            k, ts = graph(args[-1])
            return self.request(k, (op, *args[:-1], 1 if args[-1] > 0 else -1, *ts))
        p = NREF[op]
        head = list(map(self.proof, args[:p]))
        rest = args[p:]
        if op == 'pa':
            head.append(rest.pop(0))
        return self.generic(op, head + list(map(self.form, rest)))


def instance(source, dest, mode, index):
    """Use one real arithmetic input, standardizing its four parameters."""
    from expand import index_source, slice_dag
    from emit_lk import write_goal
    offsets, uses, _ = index_source(source, ('sum', index))
    if not uses or uses[-1][:2] != ('sum', index):
        raise ValueError('missing summation')
    _, _, _, args = uses[-1]
    rows, _ = slice_dag(source, offsets, args)
    nodes = {}

    def ref(x):
        return nodes[abs(x)] * (1 if x > 0 else -1)

    binder = {}
    for j in sorted(rows):
        op, xs = rows[j]
        if op in ('S', 'G', 'R'):
            raise ValueError('this standalone example requires a non-nested arithmetic input')
        if op == 'v':
            number = binder.setdefault(xs[0], len(binder) + 3500)
            if number >= 3750:
                raise ValueError('too many weight variables')
            nodes[j] = W.V(number)
        else:
            nodes[j] = W.syntax(op, *map(ref, xs))
    h, B, U, b, N, K, i, r, g = map(ref, args)
    mask = W.masks[abs(g)] & ~(W.masks[i] | W.masks[r])
    terms = []
    if mode == 'instance':
        params = {h, B, U, b}
        if len(params) != 4 or any(W.expr[t][0] != 'v' for t in params):
            raise ValueError('expected four distinct variables')
        terms = [N, K]
        mask |= W.masks[N] | W.masks[K]
        if any(mask & W.masks[t] for t in params):
            raise ValueError('this instance also uses the four parameters in the weight or limits')
    outer = [W.V(j) for j in sorted(binder.values()) if mask >> j & 1]

    def weight(s, t):
        return W.sub(W.sub(g, i, s), r, t)

    path = dest/'weight.goal'
    # Store both limits in the same syntax table, without adding symbols.
    write_goal(path, W.AND(g, W.EQ(N, K)) if terms else g)
    with path.open('a') as f:
        print('instance' if terms else 'parameters', W.expr[i][1], W.expr[r][1],
              *(W.expr[k][1] for k in outer), file=f)
    print(len(outer), 'weight parameters,', len(terms), 'fixed numerical arguments')
    return weight, outer, terms


def build(templates, dest, source=None, mode='weight', index=1):
    sys.setrecursionlimit(50000)
    W.run('/dev/null')
    global weight, outer, directory, specialize
    directory = templates
    weight, outer, specialize = W.R, [], []
    if source is not None:
        weight, outer, specialize = instance(source, dest, mode, index)
    W.line = record
    old_lemma = W.subst_lemma
    W.subst_lemma = cache(W.subst_lemma)
    fragments = {}
    need = [set(), set()]
    mask = sum(1 << j for j in range(4000, 4003))
    for k in count():
        old = list(map(len, need))
        for name in ('seed', 'even', 'odd', 'pair', 'end'):
            output = need[1] if name == 'even' else need[0] if name in ('seed', 'odd') else ()
            z = fragments[name] = Plan(name, output)
            for x, m in z.reqs:
                if any(W.masks[abs(j)] & mask for j in (*m[1:-4], *m[-3:])):
                    raise ValueError(('depends on term', m, [W.show(j) for j in m[-3:]]))
                if name != 'odd':
                    need[0].add(m)
                if name != 'even':
                    need[1].add(m)
            print(k, name, len(z.stmts), len(z.reqs), list(map(len, need)), flush=True)
        if list(map(len, need)) == old:
            break
    W.out.close()
    W.line, W.subst_lemma = base, old_lemma
    return fragments, need
