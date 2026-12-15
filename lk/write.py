"""Untrusted writer of plain text proof lines. The checker imports none of this."""
import sys
from typing import NamedTuple
from functools import cache

out = None
expr = [None]
names = {}
masks = [0]
proofs = 0
total_lines = 0
identities = {}


def syntax(op, *arg):
    """Intern a term or formula and emit a declaration on first use."""
    key = (op, *arg)
    if key not in names:
        n = len(expr)
        names[key] = n
        expr.append(key)
        bits = 0
        if op == 'v':
            bits = 1 << arg[0]
        elif op in ('S', 'G'):
            *terms, i, r, f = arg
            bits = masks[abs(f)] & ~(masks[i] | masks[r])
            for t in terms:
                bits |= masks[t]
        elif arg:
            a, b = arg
            bits = masks[abs(b)]
            if op == 'E':
                bits &= ~masks[a]
            else:
                bits |= masks[abs(a)]
        masks.append(bits)
        print(*key, file=out)
    return names[key]


def run(path, offset=0):
    """Start a new proof. A nonzero offset continues an existing syntax table."""
    sub.cache_clear()
    global out, proofs, total_lines, expr, names, masks, Z, O, identities
    out = open(path, 'w', encoding='ascii')
    proofs = total_lines = 0
    expr = [None] * (offset + 1)
    names = {}
    masks = [0] * (offset + 1)
    identities = {}
    Z = syntax('0')
    O = syntax('1')


def V(n):
    return syntax('v', n)


def add(a, b):
    return syntax('+', a, b)


def mul(a, b):
    return syntax('*', a, b)


def LT(a, b):
    return syntax('<', a, b)


def EQ(a, b):
    return syntax('=', a, b)


def R(a, b):
    return syntax('R', a, b)


def suc(a):
    return add(a, O)


def OR(a, b):
    return syntax('|', a, b)


def AND(a, b):
    return -OR(-a, -b)


def IF(a, b):
    return OR(-a, b)


def E(x, a):
    return syntax('E', x, a)


def A(x, a):
    return -E(x, -a)


def Bex(x, b, g):
    return E(x, AND(LT(x, b), g))


def Ball(x, b, g):
    return A(x, IF(LT(x, b), g))


def All(xs, g):
    for x in reversed(xs):
        g = A(x, g)
    return g


def conj(*ps):
    g = ps[-1]
    for p in reversed(ps[:-1]):
        g = AND(p, g)
    return g


def chain(*ps):
    g = ps[-1]
    for p in reversed(ps[:-1]):
        g = IF(p, g)
    return g


def memo_sub(fn):
    # A Python memo table avoids the recursion cap of the C-level cache wrapper
    # when specializing the two independent code tuples beneath nested sums.
    table = {}

    def lookup(f, x, t):
        key = (f, x, t)
        if key not in table:
            table[key] = fn(f, x, t)
        return table[key]
    lookup.cache_clear = table.clear
    return lookup


@memo_sub
def sub(f, x, t):
    if not (masks[abs(f)] & masks[x]) or x == t:
        return f
    if f < 0:
        return -sub(-f, x, t)
    if f == x:
        return t
    if expr[f][0] in ('S', 'G'):
        _, *terms, i, r, g = expr[f]
        if x not in (i, r) and masks[x] & masks[abs(g)]:
            if masks[t] & (masks[i] | masks[r]):
                raise ValueError('capture in weight')
            g = sub(g, x, t)
        return syntax(expr[f][0], *(sub(a, x, t) for a in terms), i, r, g)
    op, u, v = expr[f]
    if op == 'E':
        if masks[t] & masks[u]:
            raise ValueError(('capture', expr[u], expr[t]))
        return E(u, sub(v, x, t))
    return syntax(op, sub(u, x, t), sub(v, x, t))


def show(f, n=5):
    if n == 0:
        return '#' + str(f)
    if f < 0:
        return '!' + show(-f, n)
    op, *args = expr[f]
    if op == 'v':
        return 'v' + str(args[0])
    if not args:
        return op
    return '(' + op + ' ' + ' '.join(show(i, n - 1) for i in args) + ')'


def line(*args):
    """Emit one primitive or derived inference and return its current reference."""
    global proofs, total_lines
    proofs += 1
    total_lines += 1
    print(*args, file=out)
    return proofs


def checkpoint(facts, save):
    # Keep only live proof lines. Syntax and the mathematical object stay unchanged.
    global proofs, identities
    keys = list(dict.fromkeys(abs(i) for i in save))
    print('keep', *[p.n for p in facts], *[identity(k) for k in keys], file=out)
    proofs = len(facts) + len(keys)
    identities = {k: len(facts) + j + 1 for j, k in enumerate(keys)}
    return [Fact(p.f, p.ctx, j + 1) for j, p in enumerate(facts)]


def finish(p):
    """Close the sequent and export its formula for later tactic calls."""
    from emit_lk import write_goal
    if p.ctx:
        raise ValueError([show(f, 7) for f in p.ctx])
    print('end', p.n, file=out)
    out.close()
    write_goal(out.name, p.f)


def identity(f):
    g = abs(f)
    if g in identities:
        return identities[g]
    op, x, y, *_ = expr[g]
    if op == '|':
        l = line('w', identity(x), y)
        r = line('w', identity(y), x)
        k = line('and', l, r, -x, -y)
        n = line('or', k, x, y)
    elif op == 'E':
        k = line('ex', identity(y), x, y, x)
        n = line('all', k, x, -y, x)
    else:
        n = line('id', g)
    identities[g] = n
    return n


class Fact(NamedTuple):
    """A derivation of ctx ⊢ f, with n pointing to the actual LK inference.

    The one-sided sequent contains f and the negation of each assumption.
    Tactics insert weakening and contraction to manage multiplicity.
    """
    f: int
    ctx: frozenset[int]
    n: int


def fact(f, n):
    return Fact(f, frozenset(), n)


def hyp(f):
    """Use the identity sequent to assume f."""
    return Fact(f, frozenset([f]), identity(f))


def weak(p, ctx):
    n = p.n
    for f in sorted(ctx - p.ctx):
        n = line('w', n, -f)
    return Fact(p.f, p.ctx | ctx, n)


def contract(n, ctx):
    for f in sorted(ctx):
        n = line('c', n, -f)
    return n


def cut(p, q):
    # p proves a hypothesis used by q.
    if p.f not in q.ctx:
        return q
    other = q.ctx - {p.f}
    n = contract(line('cut', p.n, q.n, p.f), p.ctx & other)
    return Fact(q.f, p.ctx | other, n)


def intro(f, p):
    """Discharge f from the assumptions of p to prove an implication."""
    q = weak(p, {f})
    return Fact(IF(f, p.f), q.ctx - {f}, line('or', q.n, -f, p.f))


def intros(xs, p):
    for x in reversed(xs):
        p = intro(x, p)
    return p


def pair(p, q):
    l, r = weak(p, q.ctx), weak(q, p.ctx)
    return Fact(AND(p.f, q.f), l.ctx, line('and', l.n, r.n, p.f, q.f))


def pack(*ps):
    p = ps[-1]
    for q in reversed(ps[:-1]):
        p = pair(q, p)
    return p


def use(p, q):
    # Modus ponens.
    op, x, y = expr[p.f]
    if not (p.f > 0 and op == '|' and x == -q.f):
        raise ValueError(('bad application', show(p.f, 8), show(q.f, 8)))
    a = line('w', q.n, y)
    b = weak(hyp(y), q.ctx).n if y not in q.ctx else line('w', weak(hyp(y), q.ctx).n, -y)
    neg = line('and', a, b, q.f, -y)
    return Fact(y, p.ctx | q.ctx, contract(line('cut', p.n, neg, p.f), p.ctx & q.ctx))


def apply(p, *qs):
    """Apply an implication to its premises in order, inserting explicit cuts."""
    for q in qs:
        p = use(p, q)
    return p


def proj(p, i):
    op, x, y = expr[-p.f]
    assert p.f < 0 and op == '|'
    a, b = (-x, -y) if not i else (-y, -x)
    n = line('or', line('w', identity(a), -b), x, y)
    return Fact(a, p.ctx, line('cut', p.n, n, p.f))


def split(p, k=2):
    xs = []
    for i in range(k - 1):
        xs.append(proj(p, 0))
        p = proj(p, 1)
    return (*xs, p)


def cases(p, l, r):
    """Eliminate a disjunction using two proofs of the same conclusion."""
    op, x, y = expr[p.f]
    assert op == '|' and p.f > 0 and l.f == r.f
    extra = (l.ctx - {x}) | (r.ctx - {y})
    l, r = weak(l, extra | {x}), weak(r, extra | {y})
    a = line('w', l.n, -x) if x in extra else l.n
    b = line('w', r.n, -y) if y in extra else r.n
    n = line('and', a, b, -x, -y)
    return Fact(l.f, p.ctx | extra, contract(line('cut', p.n, n, p.f), p.ctx & extra))


def absurd(p, q, f):
    assert p.f == -q.f
    n = contract(line('cut', p.n, q.n, p.f), p.ctx & q.ctx)
    return Fact(f, p.ctx | q.ctx, line('w', n, f))


def contrapose(p, a):
    # p : ctx, a |- f. Re-designate -a as principal.
    q = weak(p, {a})
    ctx = q.ctx - {a}
    return Fact(-a, ctx | {-p.f}, contract(q.n, ctx & {-p.f}))


def gen(x, p):
    """Introduce a universal quantifier after checking the eigenvariable condition."""
    assert all(not (masks[abs(f)] & masks[x]) for f in p.ctx), ('free', show(x), [show(f) for f in p.ctx])
    return Fact(A(x, p.f), p.ctx, line('all', p.n, x, p.f, x))


def gens(xs, p):
    for x in reversed(xs):
        p = gen(x, p)
    return p


def at(p, *ts):
    """Specialize successive universal quantifiers to the given terms."""
    for t in ts:
        op, x, z = expr[-p.f]
        assert p.f < 0 and op == 'E'
        g = sub(-z, x, t)
        n = line('ex', identity(g), x, z, t)
        p = Fact(g, p.ctx, line('cut', p.n, n, p.f))
    return p


def choose(target, t, p):
    op, x, g = expr[target]
    assert target > 0 and op == 'E'
    a = sub(g, x, t)
    if a != p.f:
        raise ValueError(('witness', show(a, 8), show(p.f, 8)))
    return Fact(target, p.ctx, line('ex', p.n, x, g, t))


def unpack(p, t, fn):
    op, x, g = expr[p.f]
    assert p.f > 0 and op == 'E'
    a = sub(g, x, t)
    ans = weak(fn(hyp(a)), {a})
    rest = ans.ctx - {a}
    assert all(not (masks[abs(f)] & masks[t]) for f in rest | {ans.f, p.f}), ('eigen', show(t))
    n = line('all', ans.n, x, -g, t)
    return Fact(ans.f, p.ctx | rest, contract(line('cut', p.n, n, p.f), p.ctx & rest))


def get(p, t, fn):
    return unpack(p, t, lambda w: fn(*split(w)))


def inst(p, t, lt):
    return use(at(p, t), lt)


def give(f, t, lt, p):
    """Prove a bounded existential using a witness, its bound and the body."""
    return choose(f, t, pair(lt, p))


def induction(i, I, p, q):
    """Prove ∀i I(i) from a base case p and a step q under hypothesis I(i)."""
    assert p.f == sub(I, i, Z)
    step = gen(i, intro(I, q))
    assert step.f == A(i, IF(I, sub(I, i, suc(i))))
    ax = fact(chain(p.f, step.f, A(i, I)), line('ind', i, I))
    return apply(ax, p, step)


def refl(t):
    return fact(EQ(t, t), line('refl', t))


def subst_lemma(x, f, s, t):
    # Prove s=t, f(s) |- f(t) by logical rules down to atomic equality.
    u, v = sub(f, x, s), sub(f, x, t)
    if u == v:
        return hyp(u)
    tag = EQ(s, t)
    op, a, b, *_ = expr[abs(f)]
    if op in ('<', '=', 'R', 'S', 'G'):
        return Fact(v, frozenset({tag, u}), contract(line('eq', x, s, t, f), {u} & {tag}))
    if op == '|':
        sign = 1 if f > 0 else -1
        l, r = subst_lemma(x, a * sign, s, t), subst_lemma(x, b * sign, s, t)
        if f < 0:
            return pair(cut(proj(hyp(u), 0), l), cut(proj(hyp(u), 1), r))
        va, vb = sub(a, x, t), sub(b, x, t)
        ll = Fact(v, l.ctx, line('or', line('w', l.n, vb), va, vb))
        rr = Fact(v, r.ctx, line('or', line('w', r.n, va), va, vb))
        return cases(hyp(u), ll, rr)
    assert op == 'E' and not (masks[a] & (masks[s] | masks[t]))
    if f < 0:
        pr = subst_lemma(x, -b, s, t)
        return gen(a, cut(at(hyp(u), a), pr))
    return unpack(hyp(u), a, lambda w: choose(v, a, cut(w, subst_lemma(x, b, s, t))))


def rw(e, body, p):
    """Transport p along equality e in the formula supplied by body."""
    _, s, t = expr[e.f]
    var = V(2000)
    f = body(var)
    assert p.f == sub(f, var, s), (show(p.f), show(sub(f, var, s)))
    return cut(e, cut(p, subst_lemma(var, f, s, t)))


def flip(e):
    """Prove symmetry by rewriting a reflexive equality."""
    _, s, t = expr[e.f]
    return rw(e, lambda v: EQ(v, s), refl(s))


def trans(e, f):
    _, s, t = expr[e.f]
    return rw(f, lambda v: EQ(s, v), e)
