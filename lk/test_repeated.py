"""Small independent replays and negative tests of repeated primitive LK.

Run after prove.py rules --emit. Tests never change or reuse a proof file.
"""
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
import expand
import literal
import write as W
from repeated.access import Application, REFS
from repeated.layout import Layout
from repeated.measure import Count, DEPTH
from repeated.match import Match, transfer


def run(cmd, *, reject=False, **kwargs):
    p = subprocess.run(cmd, **kwargs, stderr=subprocess.PIPE)
    if reject:
        if p.returncode == 0:
            raise ValueError(f'accepted corrupted input in {cmd[0]}')
        print('Rejected corrupted input with', cmd[0])
    elif p.returncode:
        raise RuntimeError(f'{cmd} failed: {p.stderr[-1000:]}')


def python(*args, **kwargs):
    run([sys.executable, '-B', *args], **kwargs)


def compare(program, depth, nested):
    """Match the indexed program to the independent sequential interpreter."""
    W.run('/dev/null')
    literal.install()
    depths = dict.fromkeys(DEPTH, depth)
    cost = Count(program, depths)
    writer = expand.Extractor(set(range(3650)), depths, program, True)
    layout = Layout(writer, cost)
    for d in (2, 3, 17, 39, 42):
        n = (1 << d) - 1
        digits = layout.digits
        m = digits.size(n)
        if m != 18 + 2 * 830 + 98 * (n - 2):
            raise ValueError('digit-test charges disagree with upper.cpp')
        a = digits.left.size(n)
        for j in (1, a, a + 1, a + digits.seed, a + digits.seed + 1, m):
            if digits.address(n, digits.original(n, j)) != j:
                raise ValueError('mismatched digit-test address')
    h, B, U, b, N, K, i, r = map(W.V, range(1, 9))
    if nested:
        x, y = map(W.V, (15, 16))
        f = W.syntax('S', h, B, U, b, N, i, r, x, y, W.EQ(x, y))
    else:
        f = W.AND(W.IF(W.EQ(i, W.Z), W.EQ(r, W.O)), W.IF(-W.EQ(i, W.Z), W.EQ(r, W.Z)))
    app = Application(layout, 'S', [h, B, U, b, N, K, i, r, f])

    @cache
    def ground(ref):
        neg, op, *xs = app.constructor(ref)
        z = W.syntax(op, *xs) if op == 'v' else W.syntax(op, *map(ground, xs))
        return -z if neg else z

    base = W.line

    def check(op, *args):
        j = W.proofs + 1
        tag, *refs = app.line(j)
        n = REFS.get(tag, 0) + int(tag == 'pa')
        expect = (*refs[:n], *map(ground, refs[n:]))
        if op != tag or args != expect:
            raise ValueError((j, op, args, tag, expect))
        return base(op, *args)

    W.line = check
    p = writer.theorem('S', 1 + layout.level(f), [h, B, U, b, N, K, i, r, ground(f)])
    if p.n != app.total or W.total_lines != app.total:
        raise ValueError('wrong number of inferences')
    print('Matched every instruction and formula operand in', W.total_lines, 'steps')
    W.out.close()


def example(program, path):
    """Produce an arithmetic example with both levels of abbreviation."""
    W.run(path)
    literal.install()
    depths = dict.fromkeys(DEPTH, 1)
    count = Count(program, depths)
    e = expand.Extractor(set(range(1, 11)), depths, program, True)
    h, B, U, b, N, K, i, r, x, y = map(W.V, range(1, 11))
    inner = e.graph('S', 1, h, B, U, b, N, i, r, x, y, W.EQ(x, y))
    # Exercise transport when a substituted variable is also rebound.
    for sign in (1, -1):
        transfer(e.aux, i, W.Z, W.O, sign * inner).emit()
        g = W.E(i, W.OR(inner, W.EQ(i, r)))
        transfer(e.aux, i, i, W.O, sign * g).emit()
        Match((sign * g, sign * g), e.aux).emit()
    start = W.proofs
    result = e.theorem('G', 2, [h, B, U, b, N, K, i, r, inner])
    if W.proofs - start != count.call('G', count.extra['S'] + 1):
        raise ValueError('wrong inference count')
    W.finish(W.gens([h, B, U, b, N, K], result))


def stream_test(program, work):
    """Nested arithmetic, with explicit graph id/eq and scope changes."""
    from proof.library.wide_schema import rule
    from repeated.stream import stream
    source = work/'source.lk'
    W.run(source)
    h, B, U, b, N, K, i, r, x, y = map(W.V, range(1, 11))
    inner = W.syntax('S', h, B, U, b, N, i, r, x, y, W.EQ(x, y))
    args = [h, B, U, b, N, K, i, r, inner]
    W.line('eq', i, W.Z, W.O, inner)
    W.line('id', -inner)
    # Change the cap across a keep. The second call can reuse the first
    # general proof but must instantiate it and cut with the new premise.
    W.line('wide', *args[:5], W.O, *args[6:])
    print('keep', file=W.out)
    W.proofs = 0
    result = W.fact(rule(W.syntax, W.sub, *args, 1), W.line('wide', *args))
    W.finish(W.gens(args[:6], result))
    depths = dict.fromkeys(DEPTH, 1)
    W.run('/dev/null')
    expected, _ = Count(program, depths).scan(source)
    W.out.close()
    with (work/'stream.lk').open('w') as dest:
        if stream(program, source, dest, depths) != expected:
            raise ValueError('wrong streaming count')
    with (work/'shared.lk').open('w') as dest:
        if stream(program, source, dest, depths, share=True) >= expected // 2:
            raise ValueError('missing reuse of the general summation proof')


def shared_references(program, work):
    """Repeated inner sequents across different graph arguments and signs."""
    from repeated.stream import stream
    source = work/'graphs.lk'
    W.run(source)
    h, B, U, b, N, i, r, x, y, z = map(W.V, range(1, 11))

    def proofs(g):
        for f in (g, -g):
            W.line('id', f)
            for name in (i, h):
                W.line('eq', name, W.Z, W.O, f)
        # A later reference must address the expanded proof rather than
        # treating a local keep index as its absolute instruction number.
        print('keep', file=W.out)
        W.proofs = 0

    weight = W.Bex(z, W.suc(x), W.EQ(W.add(z, h), y))
    for t, v in [(i, r), (W.suc(i), W.Z)]:
        inner = W.syntax('S', h, B, U, b, N, t, v, x, y, weight)
        proofs(inner)
        for length in (N, W.suc(N)):
            proofs(W.syntax('G', h, B, U, b, length, W.Z, W.O, x, y, inner))
    W.finish(W.fact(W.EQ(W.Z, W.Z), W.line('refl', W.Z)))
    depths = {'S': 2, 'G': 3}
    W.run('/dev/null')
    expected, _ = Count(program, depths).scan(source)
    W.out.close()
    with (work/'cores.lk').open('w') as out:
        steps = stream(program, source, out, depths, share=True)
    if steps >= expected:
        raise ValueError('missing reuse across graph identities')


def seedtree(program, work):
    """Check a complete module with both caps and sixteen tape layers."""
    from emit_lk import write_goal
    from repeated.stream import stream
    tree = work/'scaled'
    python('-m', 'repeated.shorter', tree)
    (tree/'wide_depth.py').write_text('WIDE_DEPTH = 4\n')
    python('prove.py', '--lemma', 'summation/seedtree', cwd=tree)
    source = tree/'certs/summation/seedtree.lk'
    target = work/'seedtree.lk'
    depths = dict.fromkeys(DEPTH, 4)
    with target.open('w') as dest:
        stream(program, source, dest, depths, share=True)

    # Calculate the goal separately, by direct iteration of the graph
    # constructors instead of using the indexed syntax printer.
    W.run('/dev/null')
    with source.open() as src:
        used = {int(row[2:]) for row in src if row.startswith('v ')}
    names = expand.Extractor(used, depths, program)
    nodes, heights = [0], [0]

    def lookup(j):
        return nodes[j] if j > 0 else -nodes[-j]

    with source.with_suffix('.goal').open() as goal:
        for row in goal:
            op, *fields = row.split()
            xs = list(map(int, fields))
            if op == 'goal':
                write_goal(target, lookup(xs[0]))
                break
            args = xs if op == 'v' else list(map(lookup, xs))
            h = 0 if op == 'v' else max((heights[abs(j)] for j in xs), default=0)
            heights.append(h + int(op in DEPTH))
            nodes.append(names.declaration(op, args, heights[-1]))
    W.out.close()
    python('check.py', target.with_suffix('.goal'), target)


def test_link(library, work):
    # This partial body deliberately stops at an unrelated goal. The good
    # case must get through both applications to that final comparison.
    tool = work/'link'
    run(['c++', '-std=c++17', '-O2', 'repeated/link.cpp', '-o', tool])
    python('-m', 'repeated.publish', library/'steps.txt', library/'ports.json', work)
    path = work/'partial.lk'
    path.write_text('0\n1\nv 10\nv 11\n= 3 4\nsum 1 2 2 2 2 2 3 4 5\n'
                    'wide 1 2 2 2 2 2 3 4 5\nend 1\n')

    def expect(reason):
        p = subprocess.run([tool, work, 'certs/unbounded.goal', path], capture_output=True)
        if p.returncode != 1 or not p.stderr.decode().rstrip().endswith(reason):
            raise ValueError(('wrong result in specialization test', p.stderr))

    expect(':8 wrong conclusion')
    for tag, number in [('S', 6), ('G', 7)]:
        proposal = work/(tag + '.open')
        original = proposal.read_text()
        proposal.write_text(original.replace('a 0\n', 'a 1\n', 1))
        expect(f':{number} unmatched literal or graph')
        proposal.write_text(original)
        proved = work/(tag + '.closed')
        original = proved.read_text()
        lines = original.splitlines()
        lines[-1] = 'result 7'
        proved.write_text('\n'.join(lines) + '\n')
        expect(f':{number} missing universal quantifier')
        proved.write_text(original)
    print('Rejected wrong arguments and missing quantifiers at both depths')


def suite(work):
    from repeated.stream import products_before
    count = 0
    for j in range(4097):
        if products_before(j) != count:
            raise ValueError('wrong product count in an interval prefix')
        count += j.bit_count()
    for d in (17, 39, 42):
        n = 1 << d
        expected = d * (n // 2)
        if products_before(n) != expected or products_before(n - 1) + d != expected:
            raise ValueError('wrong address of a final layer')
    shorter = work/'shorter'
    python('-m', 'repeated.shorter', shorter)
    python('prove.py', '--lemma', 'summation/seedcost', cwd=shorter)
    python('check.py', 'certs/summation/seedcost.goal', 'certs/summation/seedcost.lk', cwd=shorter)
    library = work/'library'
    python('-m', 'repeated.compile_sections', library, stdout=subprocess.DEVNULL)
    program = library/'steps.txt'
    verify = ('-m', 'repeated.verify', library, '--only', 'library')
    python(*verify)
    python(*verify, cwd=shorter)
    original = program.read_text()
    for before, after in [('take ', 'input '), ('ind ', 'sum '), ('arg 2\n', 'arg 1\n')]:
        changed = original.replace(before, after, 1)
        if changed == original:
            raise ValueError('negative test could not find the instruction')
        program.write_text(changed)
        python(*verify, reject=True, stdout=subprocess.DEVNULL)
    program.write_text(original)
    test_link(library, work)
    for name in ('mk', 'kernel'):
        run(['c++', '-std=c++17', '-O2', 'repeated/'+name + '.cpp', '-o', work/name])
    binary = work/'binary'
    with binary.open('wb') as out:
        run([work/'mk', program, '2'], stdout=out)
    with binary.open('rb') as src:
        run([work/'kernel', '2'], stdin=src)
    run([work/'kernel', '2'], input=binary.read_bytes()[:-4], reject=True)
    run([work/'kernel', '1'], input=binary.read_bytes(), reject=True)
    with binary.open('rb') as src:
        python('-m', 'repeated.compare', program, '2', stdin=src)
    with binary.open('rb') as src, (work/'plain.lk').open('wb') as dest:
        python('-m', 'repeated.plain', stdin=src, stdout=dest)
    python('flat.py', work/'flat.lk', '--depth', '2')
    python('flat_target.py', work/'flat.goal', '--depth', '2')
    python('check.py', work/'flat.goal', work/'plain.lk')
    python('-m', 'repeated.seek', program, '2', '--write', work/'all.lk')
    python('check.py', work/'flat.goal', work/'all.lk')
    python(__file__, 'compare', program, '2', 'single')
    python(__file__, 'compare', program, '1', 'nested')
    example(program, work/'nested.lk')
    python('check.py', work/'nested.goal', work/'nested.lk')
    python(__file__, 'stream', program, work)
    python('check.py', work/'nested.goal', work/'stream.lk')
    python('check.py', work/'nested.goal', work/'shared.lk')
    python(__file__, 'cores', program, work)
    python('check.py', work/'graphs.goal', work/'cores.lk')
    python(__file__, 'seedtree', program, work)


if __name__ == '__main__':
    if sys.argv[1:2] == ['stream']:
        stream_test(Path(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1:2] == ['cores']:
        shared_references(Path(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1:2] == ['seedtree']:
        seedtree(Path(sys.argv[2]), Path(sys.argv[3]))
    elif len(sys.argv) > 1:
        compare(Path(sys.argv[2]), int(sys.argv[3]), sys.argv[4] == 'nested')
    else:
        with TemporaryDirectory() as work:
            suite(Path(work))
