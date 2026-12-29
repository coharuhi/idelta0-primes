"""Small positive and negative controls for both primitive replay programs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys


def main():
    root=Path(__file__).resolve().parents[1]
    with TemporaryDirectory() as work:
        work=Path(work)
        exe=work/'strict'
        subprocess.run(['g++','-std=c++17','-O2',root/'leanless/strict.cpp','-o',exe],check=True)
        checks=[[sys.executable,root/'check.py'],[exe]]+[[Path(x).absolute()] for x in sys.argv[1:]]
        goal=work/'one.goal'
        proof=work/'one.lk'
        # Every invalid insertion has the same *valid* final sequent. The
        # checker must reject a bad rule even when its output is discarded.
        pre='0\n1\nv 2\nv 3\n= 1 1\n= 3 3\n= 4 4\n| 5 5\nE 4 6\n< 3 3\n| -10 -6\nE 3 -11\n'
        goal.write_text('0\n= 1 1\ngoal 2\n')
        examples=[
            ('reflexivity',True,''),
            ('contraction',True,'w 1 5\nc 2 5\n'),
            ('bounded induction on atomic formula',True,'ind 3 6\n'),
            ('eigenvariable fresh',True,'refl 4\nall 2 3 6 4\n'),
            ('unbounded induction',False,'ind 3 9\n'),
            ('self-dependent bound',False,'ind 4 12\n'),
            ('eigenvariable occurs in context',False,'id 7\nall 2 3 6 4\n'),
            ('variable capture',False,'E 4 7\nrefl 4\nex 2 4 7 4\nex 3 3 9 4\n'),
            ('compound identity',False,'id 8\n'),
            ('contraction of singleton',False,'c 1 5\n'),
            ('wrong conjunction context',False,'w 1 6\nand 1 2 5 5\n'),
            ('missing cut complement',False,'cut 1 1 5\n'),
            ('discarded reference',False,'refl 1\nkeep 1\nw 2 5\n'),
            ('illegal sum',False,'sum 1 2 3 4 1 2 3 4 5\n'),
            ('illegal wide',False,'wide 1 2 3 4 1 2 3 4 5\n'),
        ]
        for label,valid,extra in examples:
            proof.write_text(pre+'refl 1\n'+extra+'end 1\n')
            for checker in checks:
                result=subprocess.run([*checker,goal,proof],capture_output=True,text=True)
                if result.returncode!=(0 if valid else 1):
                    raise AssertionError((label,checker,result))
            print('accept' if valid else 'reject',label,flush=True)
        # Enable exact memoization when substituting into the large shared term.
        for checker in [[sys.executable,'-m','leanless.shared'],*checks[1:]]:
            result=subprocess.run([*checker,root/'certs/wphp.goal',root/'certs/narrow/wphp_range.lk'],
                                  cwd=root,capture_output=True,text=True)
            if result.returncode!=1 or 'wphp_range.lk:' not in result.stderr:raise AssertionError(result)
        print('reject range proof against unrestricted WPHP',flush=True)


if __name__=='__main__':main()
