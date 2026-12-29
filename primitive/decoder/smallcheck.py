"""Run in the separate directory of small certificates. Python 3 only.
Each proof is read by check.py in its own Python interpreter.
"""
from pathlib import Path
import lzma,subprocess,sys


def run(cmd,root):
    subprocess.run([sys.executable,'-B',*cmd],cwd=root,check=True)


def verify(name,root):
    stem=root/('estimates' if name in ('cs','gram','bessel','pivot') else 'row')/name
    print('Checking',name,flush=True)
    with subprocess.Popen([sys.executable,'-B','check.py',str(stem)+'.goal','-'],
                          cwd=root,stdin=subprocess.PIPE) as checker:
        with checker.stdin,lzma.open(str(stem)+'.lk.xz') as proof:
            while True:
                chunk=proof.read(65536)
                if not chunk:break
                checker.stdin.write(chunk)
        if checker.wait()!=0:raise SystemExit('rejected '+name)


if __name__=='__main__':
    root=Path(__file__).resolve().parent
    jobs=['orderedrow','cs','gram','bessel','pivot','editing','reading','logrow']
    if len(sys.argv)>1:
        if not set(sys.argv[1:])<=set(jobs):sys.exit('choose from '+' '.join(jobs))
        jobs=sys.argv[1:]
    run(['claimcs.py','estimates/cs.goal'],root)
    run(['claimgram.py','estimates/gram.goal'],root)
    run(['claimgram.py','estimates/bessel.goal','combine'],root)
    run(['claimpivot.py','estimates/pivot.goal'],root)
    run(['claimedit.py','row/orderedrow.goal','row/editing.goal'],root)
    run(['claimreading.py','row/reading.goal'],root)
    for name in jobs:verify(name,root)
    print('All requested proofs passed.',flush=True)
