"""Recheck both arithmetic statements from scratch, without importing proof writers."""
import argparse,sys,subprocess,tempfile
from pathlib import Path
import targets
from targets import root,certs

def compile_and_replay(proof):
    with tempfile.TemporaryDirectory() as work:
        d=Path(work)
        def run(*args):subprocess.run(args,check=True)
        run(sys.executable,root/'trace_check.py',root/'rules.dag',d)
        verifier=d/'verify'
        run('g++','-std=c++17','-Wall','-Wextra','-Wpedantic','-O3',root/'prime_verify.cpp','-o',verifier)
        run(verifier,d/'S.rule',d/'G.rule',certs/'unbounded.goal',proof)

def negative():
    # Keep the proof intact and change only the requested conclusion. Each
    # run must reach the end instruction and fail there, not crash en route.
    import check as c
    route,goals=targets.primitive()
    path=certs/'implication.lk'
    with path.open('rb') as f:lines=sum(1 for _ in f)
    def reject(name,goal):
        try:c.read(path,goal)
        except ValueError as ex:
            if str(path)+':'+str(lines)+':' not in str(ex):raise
            print('rejected at final inference:',name,flush=True)
            return
        raise RuntimeError('accepted '+name)
    for name,args in [
        ('exponent ten',dict(degree=10)),('cutoff five',dict(cutoff=5)),
        ('nonstrict lower bound',dict(strict=False)),('omitted p>1',dict(require_large=False))]:
        reject(name,c.IF(route,targets.goals(**args)['joint']))
    reject('omitted WPHP premise in the reduction',goals['joint'])
    reject('negated WPHP premise',c.IF(-route,goals['joint']))
    with tempfile.TemporaryDirectory() as work:
        f=Path(work)/'bad.lk'
        f.write_text('v 91\n0\n< 1 2\nE 1 3\nind 1 4\nend 1\n')
        try:c.read(f,goals['unbounded'])
        except ValueError as ex:
            if ':5:' not in str(ex):raise
            print('rejected unbounded induction matrix',flush=True)
        else:raise RuntimeError('accepted bad induction')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage',nargs='?',default='full',choices=['full','python','primitive','negative','definitions','targets'])
    parser.add_argument('--proof',type=Path,default=certs/'unbounded.lk')
    args=parser.parse_args()
    if args.stage=='primitive':return targets.primitive()
    if args.stage=='negative':return negative()
    targets.match()
    if args.stage=='targets':return
    if args.stage=='definitions':
        with tempfile.TemporaryDirectory() as d:
            return subprocess.run([sys.executable,root/'trace_check.py',root/'rules.dag',d],check=True)
    if args.stage=='python':
        return subprocess.run([sys.executable,root/'replay_shared.py',certs/'unbounded.goal',args.proof],check=True)
    compile_and_replay(args.proof)
if __name__=='__main__':main()

