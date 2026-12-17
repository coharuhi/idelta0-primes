"""A shorter version of matched proofs using ordinary backward references.

Within a matched proof we store a derivation for each distinct pair only
once. A whole graph with many layers wraps just one occurrence of its
weight. Move the proof for that occurrence before the wrapper and reference
it by number. This works even if several wrappers use the same proof.
"""
from bisect import bisect_left
import write as W
from .match import Match
from .measure import DEPTH


class Book:
    """Earlier absolute proof addresses, identified by exact syntax.

    The per-call syntax table may be cleared. Intern the relevant parts
    of each core in a permanent table so its keys survive those resets.
    """
    def __init__(self):
        self.syntax = {}
        self.proofs = {}

    def number(self, i, memo):
        if i < 0:
            return -self.number(-i, memo)
        if i not in memo:
            tag, *args = W.expr[i]
            row = (tag, *args) if tag == 'v' else (tag, *(self.number(a, memo) for a in args))
            memo[i] = self.syntax.setdefault(row, len(self.syntax) + 1)
        return memo[i]


class Shared:
    def __init__(self, layout, proof, book=None, offset=0):
        self.book = book if book is not None else Book()
        self.offset = offset
        self.memo = {}
        self.layout = layout
        self.steps = []
        self.ends = []
        self.top = 0
        self.done = {}
        if self.build(proof, proof.formulas) != self.top:
            raise ValueError('wrong matched proof root')
        del self.done, self.memo

    def append(self, count, record):
        self.top += count
        self.steps.append(record)
        self.ends.append(self.top)
        return self.top

    def weight(self, i):
        tag, h, B, U, b, N, t, v, x, r, f = W.expr[abs(i)]
        start, value = self.layout.names.banks(self.layout.level(i))[0][-2:]
        inner = W.sub(W.sub(f, x, start), r, value)
        # Each layer uses the inner formula negatively. One growth at
        # depth zero, and an even number at all positive depths.
        return -inner if (i < 0) != (self.layout.count.depths[tag] == 0) else inner

    def build(self, proof, forms):
        key = proof.eq, forms
        if key not in self.done:
            self.done[key] = self.new(proof, forms)
        return self.done[key]

    def core(self, proof, forms, n):
        """Reference a proof for all but the outermost growth layer.

        After descending once, the old start and value are fixed bank
        variables. The cutoff is the fixed clipping variable. Hence N, t
        and v no longer occur in the request. The outer proof will still
        account for every occurrence of all three.
        """
        tag = W.expr[abs(forms[0])][0]
        levels = self.layout.level

        def number(i):
            return self.book.number(i, self.memo)

        def signature(i):
            op, h, B, U, b, _, _, _, x, r, f = W.expr[abs(i)]
            return op, levels(i), *(number(v) for v in (h, B, U, b, x, r, f))

        if proof.eq:
            x, s, t = proof.eq
            _, h, B, U, b, _, _, _, i, r, f = W.expr[abs(forms[2])]
            mask = W.masks[abs(f)] & ~(W.masks[i] | W.masks[r])
            for j in (h, B, U, b):
                mask |= W.masks[j]
            if not mask & W.masks[x]:
                clean = Match(forms[:2], proof.aux, open_node=self.layout.open)
                ref = self.core(clean, forms[:2], n)
                return self.append(1, ((('w', -1, -W.EQ(s, t)),), (ref,)))
            key = n, tuple(map(number, proof.eq)), tuple((j < 0, signature(j)) for j in forms)
        else:
            # Interchanging the signs gives the same identity multiset.
            a, b = map(signature, forms)
            if a != b:
                raise ValueError('different cores at an identity')
            key = n, (), a

        earlier = self.book.proofs.get(key)
        if earlier is not None and earlier <= self.offset + self.top:
            return earlier - self.offset

        inner = tuple(map(self.weight, forms))
        child = self.build(proof, inner)
        # In the growth formula the child occurrence is negative.
        parts = tuple((-1 if i > 0 else 1) * self.layout.stage(tag, n, abs(i)) for i in forms)
        prefix = self.layout.seed_prefix + self.layout.prefix * n
        size = self.layout.digits.size(n)
        length = self.layout.size(inner[0])
        end = self.append(size, (proof, parts, child, prefix, length, n))
        if self.book.proofs.setdefault(key, self.offset + end) != self.offset + end:
            raise ValueError('different addresses when rebuilding a shared proof')
        return end

    def new(self, proof, forms):
        if proof.eq:
            x, s, t = proof.eq
            if not W.masks[x] & W.masks[abs(forms[2])]:
                # The equation is irrelevant to this subformula. Weakening
                # the identity avoids renaming its bound variables.
                clean = Match(forms[:2], proof.aux, open_node=self.layout.open)
                ref = self.build(clean, clean.formulas)
                return self.append(1, ((('w', -1, -W.EQ(s, t)),), (ref,)))
        tag = W.expr[abs(forms[0])][0]
        if tag in DEPTH:
            d = self.layout.count.depths[tag]
            if d:
                n = (1 << d) - 1
                ref = self.core(proof, forms, n)
                prefix = self.layout.clip_prefix + self.layout.prefix
                size = self.layout.count.base - self.layout.initial + self.layout.count.layer
                length = self.layout.size(forms[0]) - size
                return self.append(size, (proof, forms, ref, prefix, length))
            inner = tuple(map(self.weight, forms))
            ref = self.build(proof, inner)
            count = self.layout.count
            prefix = self.layout.before + (self.layout.prefix << count.depths[tag])
            length = self.layout.size(inner[0])
            return self.append(count.extra[tag], (proof, forms, ref, prefix, length))
        parts, steps = proof.decompose(forms)
        refs = tuple(self.build(proof, p) for p in parts)
        return self.append(len(steps), (steps, refs))

    def line(self, index):
        if not 1 <= index <= self.top:
            raise IndexError('matched proof address')
        j = bisect_left(self.ends, index)
        start = self.ends[j - 1] if j else 0
        record = self.steps[j]
        if len(record) == 2:
            steps, refs = record
            return Match.instruction(steps[index - start - 1], start, refs)
        # Reconstruct the wrapper instruction as if the weight proof
        # had been inlined, then redirect the reference across the hole.
        proof, forms, ref, pre, length, *core = record
        block = Match(forms, proof.aux, proof.eq, self.layout.open)
        original = index - start
        width = self.ends[j] - start
        if core:
            n, = core
            original = self.layout.digits.original(n, original)
            width = self.layout.initial + n * self.layout.count.layer
        old = original if original <= pre else original + length
        op, *args = block.seek(old, width + length, self.layout.size, self.layout.descend)
        for k in range(2 if op == 'and' else 0 if op in ('id', 'eq') else 1):
            p = args[k]
            if p == pre + length:
                args[k] = ref
                continue
            if p > pre + length:
                p -= length
            elif p > pre:
                raise ValueError('reference into an auxiliary proof')
            args[k] = start + (self.layout.digits.address(n, p) if core else p)
            if not start < args[k] < index:
                raise ValueError('non-backward reference in paired proof')
        return op, *args
