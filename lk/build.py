"""Compile the proof library in dependency order. This module has no checking authority."""
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from dataclasses import dataclass
from graphlib import TopologicalSorter
from pathlib import Path
import os
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PROOF = ROOT / 'proof'
LIBRARY = 'wide_depth write emit_lk inst reuse arithmetic common polynomial digits blocks amplify'.split()


@dataclass
class Lemma:
    name: str
    inputs: dict[str, bool]  # module -> whether the proof itself is needed
    command: list[str]
    compact: str


def read_theories():
    """Each declaration names a Python writer and imports proofs or just formulas."""
    lemmas = {}
    choices = defaultdict(dict)
    for path in sorted(PROOF.glob('*/theory')):
        chapter = path.parent.name
        for line in path.read_text().splitlines():
            line = line.partition('#')[0].strip()
            if not line:
                continue
            if line.startswith('use '):
                for ref in line.split()[1:]:
                    source = PROOF / (ref + '.py')
                    if not source.is_file():
                        raise ValueError(f'Missing source {ref}')
                    choices[chapter][source.name] = source
                continue
            lhs, _, rhs = line.partition('=')
            label, *refs = lhs.split()
            stem = label.lstrip('+~')
            name = chapter + '/' + stem
            if name in lemmas:
                raise ValueError(f'Duplicate lemma {name}')
            inputs = {}
            for ref in refs:
                target = ref.removeprefix('?')
                key = target if '/' in target else chapter + '/' + target
                inputs[key] = not ref.startswith('?')
            cmd = rhs.split() or [stem, 'out']
            lemmas[name] = Lemma(name, inputs, cmd, label[:-len(stem)])
    return lemmas, choices


def sources():
    """Share unambiguous Python module names across chapters."""
    files = {f + '.py': ROOT / (f + '.py') for f in LIBRARY}
    paths = defaultdict(list)
    for path in PROOF.glob('*/*.py'):
        paths[path.name].append(path)
    for key, matches in paths.items():
        if len(matches) == 1:
            files[key] = matches[0]
    return files


def dependencies(lemmas, roots):
    graph = {}

    def add(name):
        if name in graph:
            return
        if name not in lemmas:
            raise ValueError(f'Unknown lemma {name}')
        graph[name] = lemmas[name].inputs
        for dep in graph[name]:
            add(dep)

    for name in roots:
        add(name)
    return graph


def execute(command, cwd):
    proc = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True)
    if proc.returncode:
        raise RuntimeError(f'Writer {command} failed\n{proc.stdout[-4000:]}')


def compile_lemma(lemma, work, files, choices):
    """Run each writer with fresh variables and only its declared proof inputs."""
    chapter, stem = lemma.name.split('/')
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        here = Path(tmp)
        certs = here / 'certs'
        certs.mkdir()
        for filename, src in (files | choices[chapter]).items():
            (here / filename).symlink_to(src)
        (here / 'compact_large').symlink_to(work / 'compact_large')
        if chapter == 'doubling':
            (certs / 'doubling.goal').symlink_to(ROOT / 'certs/wphp.goal')
        for dep, proof in lemma.inputs.items():
            for ext in ('.goal', '.lk') if proof else ('.goal',):
                source = work / (dep + ext)
                (certs / source.name).symlink_to(source)
        target = 'certs/' + stem + '.lk'
        raw = stem + '.lk' if lemma.compact else target
        script, *args = lemma.command
        args = [raw if arg == 'out' else arg for arg in args]
        python = [sys.executable, '-E', '-B']
        execute([*python, '-m', script, *args], here)
        goal = (here / raw).with_suffix('.goal')
        if script == 'compact':
            # Pruning a derivation leaves its conclusion unchanged.
            goal = (here / args[0]).with_suffix('.goal').resolve()
        if lemma.compact:
            tool = [*python, '-m', 'compact'] if lemma.compact == '~' else ['./compact_large']
            execute([*tool, raw, target], here)
        dest = work / lemma.name
        dest.parent.mkdir(exist_ok=True)
        os.link(goal, dest.with_suffix('.goal'))
        (here / target).replace(dest.with_suffix('.lk'))


def build(roots, work, jobs=3):
    """Retain the requested roots and discard intermediates after their last use."""
    lemmas, choices = read_theories()
    files = sources()
    graph = dependencies(lemmas, roots)
    order = TopologicalSorter(graph)
    order.prepare()
    execute(['g++', '-std=c++17', '-O3', PROOF / 'compact_large.cpp', '-o',
             work / 'compact_large'], work)
    readers = Counter(dep for deps in graph.values() for dep, proof in deps.items() if proof)
    running = {}
    ready = []
    completed = 0
    with ThreadPoolExecutor(jobs) as pool:
        while order.is_active():
            ready.extend(order.get_ready())
            while ready and len(running) < jobs:
                # The last substitutions can each expand hundreds of megabytes.
                # Run at most one such transformation at a time.
                def large(k):
                    return any(proof and (work / (dep + '.lk')).stat().st_size > 96 << 20
                               for dep, proof in graph[k].items())
                if any(large(k) for k in running.values()):
                    break
                name = ready.pop()
                if running and large(name):
                    ready.append(name)
                    break
                task = pool.submit(compile_lemma, lemmas[name], work, files, choices)
                running[task] = name
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                name = running.pop(task)
                try:
                    task.result()
                except Exception as exc:
                    raise RuntimeError(f'While building {name}') from exc
                order.done(name)
                completed += 1
                print(f'[{completed}/{len(graph)}] {name}', flush=True)
                for dep, proof in graph[name].items():
                    if proof:
                        readers[dep] -= 1
                for dep in [name, *graph[name]]:
                    if readers[dep] == 0 and dep not in roots:
                        (work / (dep + '.lk')).unlink(missing_ok=True)
