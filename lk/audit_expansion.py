"""Replay scaled applications or sample actual-depth proof addresses."""
import argparse
from multiprocessing import get_context
from multiprocessing.connection import wait
from pathlib import Path
from functools import lru_cache
from tempfile import TemporaryDirectory
import contextlib
import io
import random
import sys
import time
import traceback
import check
import expand
import literal
import write as W


def addresses(use):
    from repeated.inspect_lk import Application, arguments, REFS
    op, _, offset, args = use
    xs = arguments(source, offsets, args)
    app = Application(layout, expand.SIZES[op], xs)
    if shared:
        app.share()
    rng = random.Random(offset)
    tests = [1, app.total - 1, app.total, app.total - 7, app.head, app.head + 1]
    for k, j in enumerate(app.ends):
        first = app.count.leaves[k] + app.shift(k)
        tests.extend([first, j, rng.randrange(first, j + 1)])
    for _ in range(25):
        tests.append(rng.randrange(app.ends[-1] + 1, app.head + 1))
        tests.append(rng.randrange(app.head + 1, app.total - 6))
    for i in tests:
        tag, *refs = app.line(i)
        n = REFS.get(tag, 0)
        if not all(0 < j < i for j in refs[:n]):
            raise ValueError(('premise', i, tag))
        for z in refs[n + int(tag == 'pa'):]:
            neg, t, *fields = app.constructor(z)
            if t not in ('0', '1', 'v', '+', '*', '=', '<', 'R', '|', 'E'):
                raise ValueError(t)
    return len(tests), app.total


def run(use):
    op, number, _, _ = use
    start = time.monotonic()
    try:
        if depth is None:
            counts = addresses(use)
            return op, number, counts, time.monotonic() - start, None
        with TemporaryDirectory() as work:
            output = Path(work)/'sample.lk'
            W.run(output)
            literal.install()
            with contextlib.redirect_stdout(io.StringIO()):
                expand.instance(source, offsets, use, depth, used, program)
            goal = check.read(output.with_suffix('.goal'))[0]
            counts = check.read(output, goal)[1:]
            return op, number, counts, time.monotonic() - start, None
    except Exception:
        return op, number, None, time.monotonic() - start, traceback.format_exc()


def send_result(pipe, use):
    with pipe:
        pipe.send(run(use))


def results(uses, jobs):
    """One fresh interpreter state per proof, inheriting the read-only index.

    Start all workers in the main thread. Recycling a process pool from its
    management thread can inherit a held lock and leave a worker stuck.
    """
    ctx = get_context('fork')
    pending = {}
    todo = iter(uses)
    try:
        while True:
            while len(pending) < jobs:
                use = next(todo, None)
                if use is None:
                    break
                recv, send = ctx.Pipe(duplex=False)
                worker = ctx.Process(target=send_result, args=(send, use))
                worker.start()
                send.close()
                pending[recv] = worker
            if not pending:
                break
            for pipe in wait(pending):
                result = pipe.recv()
                worker = pending.pop(pipe)
                pipe.close()
                worker.join()
                if worker.exitcode:
                    raise RuntimeError(f'worker exit {worker.exitcode}')
                worker.close()
                yield result
    finally:
        for pipe, worker in pending.items():
            pipe.close()
            worker.terminate()
            worker.join()
            worker.close()


def main():
    global source, offsets, used, depth, program, layout, shared
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('program', type=Path)
    parser.add_argument('source', type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--test-depth', type=int)
    mode.add_argument('--addresses', action='store_true')
    parser.add_argument('--share', action='store_true', help='use a fresh sharing table for each address test')
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--first', type=int, default=1)
    parser.add_argument('--last', type=int)
    args = parser.parse_args()
    program = args.program
    shared = args.share
    if shared and not args.addresses:
        parser.error('--share is available with --addresses')
    if (not args.addresses and args.test_depth not in range(43)) or args.first < 1 or args.jobs < 1:
        parser.error('depth must be between 0 and 42 and first and jobs must be positive')
    expand.instantiate.read(program)
    source, depth = args.source, args.test_depth
    sys.setrecursionlimit(100000)
    check.subst = lru_cache(maxsize=131072)(check.subst)
    start = time.monotonic()
    offsets, uses, used = expand.index_source(source)
    uses = uses[args.first - 1:args.last]
    if not uses:
        parser.error('no applications selected')
    if args.addresses:
        from repeated.measure import Count
        from repeated.layout import Layout
        W.run('/dev/null')
        literal.install()
        count = Count(program, expand.DEPTH)
        layout = Layout(expand.Extractor(used, expand.DEPTH, program), count)
        print(len(uses), 'calls at original depths. Reporting sampled addresses and full call sizes.')
        totals = [0, 0]
    else:
        print(f'{source} has {len(uses)} scaled tests at depth {depth}', flush=True)
        totals = [0] * 3
    errors = 0
    for j, (op, k, counts, dt, error) in enumerate(results(uses, args.jobs), 1):
        if error:
            print(error, flush=True)
            errors += 1
        else:
            totals = [a + b for a, b in zip(totals, counts)]
        print(j, op, k, counts, round(dt, 2), round(time.monotonic() - start, 1), errors, flush=True)
    print('Totals', totals, 'errors', errors, flush=True)
    if errors:
        sys.exit(1)


if __name__ == '__main__':
    main()
