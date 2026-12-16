"""Small end-to-end proofs and deliberate corruptions. Run after prove.py rules --emit."""
from pathlib import Path
import subprocess
import sys
import tempfile


def run(*args, reject=None):
    cmd = [sys.executable, '-B', *args]
    p = subprocess.run(cmd, text=True, capture_output=True, cwd=Path(__file__).parent)
    if reject is not None:
        if p.returncode != 1 or 'REJECT ' not in p.stderr or reject not in p.stderr:
            raise RuntimeError(f'expected rejection {reject!r}, got {p.returncode} {p.stderr}')
        print('Rejected:', reject, flush=True)
    elif p.returncode:
        raise RuntimeError(f'{cmd} failed: {p.stderr}')
    else:
        print(p.stdout, end='', flush=True)
    return p.stdout


def test(tmp):
    flat = tmp / 'one.lk'
    goal = flat.with_suffix('.goal')
    flags = ['--depth','1','--arithmetic']
    run('flat.py',flat,*flags)
    run('flat_target.py',goal,*flags)
    output = run('check.py',goal,flat)
    if '63 bounded inductions' not in output:
        raise ValueError('unexpected number of inductions')
    run('flat.py',tmp/'oracle.lk','--depth','0')
    run('flat_target.py',tmp/'oracle.goal','--depth','0')
    run('check.py',tmp/'oracle.goal',tmp/'oracle.lk')

    goal = tmp/'test.goal'
    proof = tmp/'test.flk'
    def check(data, reject=None):
        proof.write_text(data,encoding='ascii')
        return run('factored_check.py','--arithmetic',goal,proof,reject=reject)

    # Prove (0=0 -> 0=0) using an arbitrary binary letter, then instantiate it.
    goal.write_text('0\n= 1 1\n| -2 2\ngoal 3\n')
    tautology = 'v 1\nv 2\nR 1 2\nid 3\nor 1 -3 3\nlemma 2 2 1 2\nbody\n'
    values = '0\nv 4\nv 5\n= 2 3\n'
    reuse = 'copy 1 1 1 2 3 4\nend 1\n'
    check(tautology+values+reuse)
    check(tautology+values+reuse.replace('copy 1','copy 2'),'unknown lemma')
    check(tautology+values+'E 3 4\ncopy 1 1 1 2 3 5\nend 1\n','unbounded substitution')
    check(tautology+values+'E 3 4\nind 2 5\nend 1\n','unbounded induction')
    check(tautology+values+'R 2 3\n'+reuse,'oracle in arithmetic')
    check(tautology+values+'refl 1\nend 1\n','wrong final sequent')
    check(tautology+values+'sum 1\nend 1\n','unknown instruction')
    check('v 1\nv 2\n= 1 2\nE 1 3\ndef 0 0 2 1 2 4\n','unbounded definition')
    check('v 1\nv 2\n= 1 2\nE 1 3\nid 3\nor 1 -3 3\n| -3 3\n'
          'all 2 1 5 1\nsubst 3 1 2 1\n','variable capture')
    check('v 1\nv 2\nR 1 2\nid 3\nor 1 -3 3\n| -3 3\nall 2 1 4 1\n'
          'lemma 3 1 2\nbody\n'+values+'v 1\ncopy 1 5 2 3 4\n','capture by lemma binder')
    check('v 1\nv 2\n= 1 2\ndef 0 0 2 1 2 3\nfn 1\ncall 4 1 2\n'
          'subst 1 0 1 4\n','proof reference')
    check('v 1\nv 2\n= 1 2\ndef 0 0 2 1 2 3\nfn 1\ncall 4 1 2\n'
          'refl 1\nsubst 1 0 1 4\n','arity of image')
    check('v 1\nv 2\nv 3\nv 4\nparam 1\ncall 5 1 2 3\n| -6 6\nid 6\nor 1 -6 6\n'
          'all 2 1 7 1\n= 1 2\ndef 1 0 3 1 2 3 4 8\nfn 1 1\nsubst 3 0 1 9\n','predicate capture')
    check('v 1\nv 2\n= 1 2\ndef 0 0 2 1 1 3\n','formal parameters')

    # Replay the real header, with both exports used and a trivial last sequent.
    src, header = tmp/'empty',tmp/'library.flk'
    src.touch()
    run('factor.py',src,header)
    prelude = header.read_text()
    goal.write_text('0\n= 1 1\ngoal 2\n')
    body = values+'copy 1 1 1 1 1 1 1 2 3 4\ncopy 2 1 1 1 1 1 1 2 3 4\nrefl 1\nend 3\n'
    check(prelude+body)
    line = next(line for line in prelude.splitlines() if line.startswith('fold '))
    start, ref = line.rsplit(' ',1)
    check(prelude.replace(line,start+' '+str(-int(ref)),1)+body,'definition mismatch')
    check(prelude.replace('id ', 'wide ', 1)+body,'unknown instruction')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        test(Path(work))
