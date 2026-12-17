"""Use earlier digit-test sequents in a paired proof of an interval.

The child of a layer occurs once. Its proof splits the parent into a
prefix and a suffix. The prefixes are visited outside in, the suffixes
inside out. Within either sequence every second layer uses the same
variable names and polarity. The code, position and digit of each read
agree, independently of the interval length. The last (outer) layer,
which may have a different digit, is handled separately in share.py.
"""
import write as W


class Strip:
    def __init__(self, width, omitted):
        self.width = width
        self.kept = [j for j in range(width) if j not in omitted]
        self.position = {j: k for k, j in enumerate(self.kept)}
        if not self.kept or not omitted:
            raise ValueError('wrong locations of the digit tests')

    def size(self, n):
        return min(n, 2) * self.width + max(n - 2, 0) * len(self.kept)

    def original(self, j):
        # Zero based on this side of the seed. Keep the first two full.
        if j < 2 * self.width:
            return j
        layer, k = divmod(j - 2 * self.width, len(self.kept))
        return (layer + 2) * self.width + self.kept[k]

    def address(self, j):
        if j < 2 * self.width:
            return j
        layer, k = divmod(j, self.width)
        if k not in self.position:
            # Point to the corresponding line of the first layer with
            # this parity. No additional inference is needed.
            return (layer % 2) * self.width + k
        return 2 * self.width + (layer - 2) * len(self.kept) + self.position[k]


class Digits:
    def __init__(self, layout, root, reads):
        self.seed = layout.initial
        self.width = layout.count.layer
        skip = set()

        def visit(i, j):
            if abs(i) in reads:
                skip.update(range(j, j + layout.size(i)))
                return
            op, *args = W.expr[abs(i)]
            if op == 'E':
                visit(args[1], j)
            if op == '|':
                visit(args[0], j)
                visit(args[1], j + layout.size(args[0]))

        visit(root, 0)
        p = layout.prefix
        # The placeholder for the recursive proof has cost one here.
        self.left = Strip(p, {j for j in skip if j < p})
        self.right = Strip(self.width - p, {j - p - 1 for j in skip if j > p})
        self.saving = len(skip)
        if p in skip or self.saving != 4 * layout.size(next(iter(reads))):
            raise ValueError('expected four digit tests apart from the child')

    def size(self, n):
        return self.seed + self.left.size(n) + self.right.size(n)

    def original(self, n, address):
        j = address - 1
        boundary = self.left.size(n)
        if j < boundary:
            return self.left.original(j) + 1
        k = j - boundary
        offset = k if k < self.seed else self.seed + self.right.original(k - self.seed)
        return n * self.left.width + offset + 1

    def address(self, n, original):
        j = original - 1
        boundary = n * self.left.width
        if j < boundary:
            return self.left.address(j) + 1
        k = j - boundary
        offset = k if k < self.seed else self.seed + self.right.address(k - self.seed)
        return self.left.size(n) + offset + 1
