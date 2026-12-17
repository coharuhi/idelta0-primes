"""Access any primitive instruction within a particular summation call."""
from bisect import bisect_left
from dataclasses import dataclass
from functools import cache
import write as W
from proof.library.wide_schema import rule
from .match import Match
from .measure import application

REFS = dict.fromkeys(('or', 'c', 'w', 'ex', 'all'), 1) | {'and': 2, 'cut': 2}


@dataclass(frozen=True)
class Template:
    number: int


class Application:
    def __init__(self, layout, tag, args):
        self.layout = layout
        self.count = count = layout.count
        self.tag = tag
        self.args = args
        self.program = count.program[tag]
        self.depth = count.depths[tag]
        self.names = layout.names
        i, r, f = args[-3:]
        self.rename = self.names.binders(1 + layout.level(f))
        self.aux = self.names.aux
        self.price = layout.size(f)
        self.head = count.specialize(tag, self.price)
        self.total = count.call(tag, self.price)
        self.ends = [j + (k + 1) * (self.price - 1) for k, j in enumerate(count.leaves)]
        self.shared = False
        self.cached = (None, None)

    def matched(self, k):
        op, *args = self.program.line(1, self.count.leaves[k])
        f = self.resolve(args[-1])
        if op == 'id':
            return Match((f, f), self.aux, open_node=self.layout.open)
        x, s, t = map(self.resolve, args[:-1])
        return Match((W.sub(f, x, s), W.sub(f, x, t), f), self.aux, (x, s, t), self.layout.open)

    def share(self, book=None, offset=0):
        from .share import Book, Shared
        self.book = book if book is not None else Book()
        self.origin = offset
        self.ends = []
        self.shared = True
        shift = 0
        for k, j in enumerate(self.count.leaves):
            start = self.origin + j - 1 + shift
            shift += Shared(self.layout, self.matched(k), self.book, start).top - 1
            self.ends.append(j + shift)
        self.head = self.program.total[1] + shift
        self.total = self.head + self.plan(-1).top + 7

    def plan(self, k):
        # One live plan suffices. Retaining all 45 at once can use several
        # GiB on weights with many shared subformulas.
        from .share import Shared
        if k != self.cached[0]:
            proof = self.ending()[2] if k == -1 else self.matched(k)
            before = self.head if k == -1 else self.count.leaves[k] - 1 + self.shift(k)
            self.cached = (k, Shared(self.layout, proof, self.book, self.origin + before))
        return self.cached[1]

    def shift(self, k):
        return self.ends[k - 1] - self.count.leaves[k - 1] if k else 0

    @staticmethod
    def relocated(plan, i, start):
        op, *args = plan.line(i - start)
        k = REFS.get(op, 0)
        return op, *(j + start for j in args[:k]), *args[k:]

    def offset(self, i):
        # Original references point to a complete derivation, i.e. its last line.
        return i + self.shift(bisect_left(self.count.leaves, i + 1))

    @cache
    def resolve(self, j):
        if j < 0:
            return -self.resolve(-j)
        op, *args = self.program.line(0, j)
        if op == 'v':
            return W.V(self.rename(args[0]))
        if op == 'R':
            x, y = map(self.resolve, args)
            i, r, f = self.args[-3:]
            return W.sub(W.sub(f, i, x), r, y)
        if op not in ('0', '1', '+', '*'):
            raise ValueError('only terms and predicate calls may be materialized')
        return W.syntax(op, *map(self.resolve, args))

    def constructor(self, ref):
        """One layer of ordinary syntax. Each child is another reference."""
        if isinstance(ref, Template):
            i = ref.number
            op, *args = self.program.line(0, abs(i))
            if op in ('R', 'v'):
                return self.constructor(self.resolve(i))
            return i < 0, op, *(Template(x) for x in args)
        return ref < 0, *self.layout.open(abs(ref))

    @cache
    def ending(self):
        # Reconstruct the general formula using the binder names of the
        # checked end block. The published target uses a single time name
        # in both the three properties and the recurrence.
        def make(op, *xs):
            return W.syntax(self.tag if op == 'G' else op, *xs)

        expected = rule(make, W.sub, *self.args, self.depth)
        names = {3906: 1550, 3907: 1560, 3908: 1570, 3909: 1571, 3910: 2600, 3911: 2601, 3912: 2602}

        def var(i):
            return W.V(self.rename(i))

        def local(op, *xs):
            if op == 'v':
                return var(names.get(xs[0], xs[0]))
            return make(op, *xs)

        params = list(map(var, (480, 500, 481, 482, 537, 534)))
        raw = rule(local, W.sub, *params, *self.args[-3:], self.depth)
        # Descend the eleven hypotheses and four conjunctions. The last
        # conjunct quantifies the time of the recurrence using 531.
        def clock(f, n):
            op, a, b = W.expr[abs(f)]
            if n == 0:
                if op != 'E' or a != var(1550) or f >= 0:
                    raise ValueError('recurrence missing')
                return -W.E(var(531), W.sub(b, a, var(531)))
            if op != '|':
                raise ValueError('wrong outer formula')
            # AND(u,v) is encoded by a negative OR with negated children.
            return W.OR(a, clock(b, n - 1)) if f > 0 else -W.OR(a, -clock(-b, n - 1))

        general = W.All(params, clock(raw, 15))
        raw = general
        binders = []
        for term in self.args[:6]:
            op, x, g = W.expr[-raw]
            binders.append((x, g, term))
            raw = W.sub(-g, x, term)
        if self.layout.size(raw) != application(self.price, self.count.extra[self.tag]):
            raise ValueError('size mismatch')
        proof = Match((raw, expected), self.aux, open_node=self.layout.open)
        return general, list(reversed(binders)), proof

    def line(self, i):
        if not 1 <= i <= self.total:
            raise IndexError('address outside the instance')
        if i > self.head:
            goal, binders, proof = self.ending()
            if i == self.total:
                return 'cut', self.offset(self.program.root), i - 1, goal
            if i > self.total - 7:
                return 'ex', i - 1, *binders[i - self.total + 6]
            if self.shared:
                return self.relocated(self.plan(-1), i, self.head)
            return proof.seek(i, self.total - 7, self.layout.size, self.layout.descend)
        k = bisect_left(self.ends, i)
        if k < len(self.ends):
            start = self.count.leaves[k] + self.shift(k) - 1
            if i > start:
                if self.shared:
                    return self.relocated(self.plan(k), i, start)
                return self.matched(k).seek(i, self.ends[k], self.layout.size, self.layout.descend)
        j = i - self.shift(k)
        op, *args = self.program.line(1, j)
        n = REFS.get(op, 0)
        out = list(map(self.offset, args[:n]))
        if op == 'pa':
            out.append(args[0])
            n += 1
        return op, *out, *map(Template, args[n:])
