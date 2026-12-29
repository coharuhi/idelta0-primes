"""Small test cases for the set-sequent LK checker, including collections."""
import subprocess,sys,tempfile
from pathlib import Path


def main(checker,plain=False):
    base='1\n= 1 1\n'
    goal=base+'goal 2\n'
    with tempfile.TemporaryDirectory() as d:
        folder=Path(d)
        g,p,h=(folder/k for k in ('goal','proof','hints'))
        cases=[]
        def case(name,reason,proof,plan='',conclusion=goal):
            g.write_text(conclusion);p.write_text(proof);h.write_text(plan)
            if plain and name in ('bad-hint','omitted-declaration'):return
            args=[checker,g,p] if plain else [checker,g,p,h]
            result=subprocess.run(args,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            if reason:
                if result.returncode!=1 or 'REJECT' not in result.stderr or reason not in result.stderr:
                    raise RuntimeError((name,result.returncode,result.stdout,result.stderr))
            elif result.returncode or 'OK SET ' not in result.stdout:raise RuntimeError((name,result.stderr))
            print(name,reason or 'accepted')
            cases.append(bool(reason))
        def good(name,body,plan=''):case(name,None,body,plan)
        good('reflexivity',base+'refl 1\nend 1\n')
        body=base+'refl 1\nkeep 1\nid 2\ncut 1 2 2\nend 3\n'
        good('collect',body,'2 1 2\n')
        case('omitted-declaration','REJECT',body,'2 0\n')
        case('bad-hint','syntax reference',body,'2 1 3\n')
        case('wrong-target','wrong conclusion',body,conclusion=goal.replace('goal 2','goal -2'))
        case('no-end','incomplete file',body[:-6])
        case('after-end','trailing line',body+'end 1\n')
        case('open-goal','open goal',body,conclusion='v 8191\n= 1 1\ngoal 2\n')
        case('bad-tag','unknown inference',base+'sum 1 1\nend 1\n')
        case('bad-syntax','unknown inference',base+'G 1 1\nend 1\n')
        case('unproved','proof reference',base+'end 1\n')
        case('same-polarity','missing principal formula',base+'refl 1\ncut 1 1 2\nend 1\n')
        case('multiplicity','unknown inference',base+'refl 1\nc 1 2\nend 2\n')
        good('composite',base+'| 2 2\nid 3\nrefl 1\nend 2\n')
        case('identity-both-sides','wrong conclusion',base+'id 2\nend 1\n')
        case('missing-or','missing disjunct',base+'refl 1\nor 1 -2 -2\nend 1\n')
        case('wrong-or','wrong conclusion',base+'refl 1\nor 1 2 -2\nend 2\n')
        case('one-or',None,base+'refl 1\nor 1 2 -2\nend 2\n',conclusion=base+'| 2 -2\ngoal 3\n')
        case('two-or',None,base+'id 2\nor 1 2 -2\nend 2\n',conclusion=base+'| 2 -2\ngoal 3\n')
        case('equal-or',None,base+'refl 1\nor 1 2 2\nend 2\n',conclusion=base+'| 2 2\ngoal 3\n')
        case('composite-equality','equality substitution',base+'| 2 2\nv 1\neq 4 1 1 3\nrefl 1\nend 2\n')
        case('extra-axiom','axiom number',base+'pa 18 1 1 1\nrefl 1\nend 2\n')
        case('free-eigenvariable','free eigenvariable',base+'v 8191\n= 3 3\nid 4\nall 1 3 4 3\nrefl 1\nend 3\n')
        case('capture','capture at quantifier',base+'v 820\nv 8191\n= 3 4\nE 4 5\nrefl 1\nex 1 3 6 4\nend 1\n')
        cap=base+'v 8191\nv 6400\nR 3 4\n< 4 3\n| -6 -5\nE 4 -7\n'
        good('bounded-R',cap+'refl 1\nkeep 1\nind 3 8\nend 1\n','8 2 8 3\n')
        case('self-bound','induction must be bounded',cap.replace('< 4 3','< 4 4')+'ind 3 8\nrefl 1\nend 2\n')
        case('unbounded','induction must be bounded',cap+'E 4 5\nind 3 9\nrefl 1\nend 2\n')
        both=base+'| -2 -2\n'
        conj=both+'goal -3\n'
        case('conjunction',None,both+'refl 1\nand 1 1 2 2\nend 2\n',conclusion=conj)
        mixed=both+'refl 1\nid 2\nand 1 2 2 2\n'
        case('keep-context','wrong conclusion',mixed+'end 3\n',conclusion=conj)
        case('two-contexts',None,mixed+'cut 1 3 2\nend 4\n',conclusion=conj)
        case('no-first','missing principal formula',base+'refl 1\nand 1 1 -2 2\nend 1\n')
        case('no-second','missing principal formula',base+'refl 1\nand 1 1 2 -2\nend 1\n')
        case('no-weakening','unknown inference',base+'refl 1\nw 1 2\nend 1\n')
        case('negative-term','negative term reference',base+'refl -1\nend 1\n')
        case('stale-sequent','proof reference',base+'refl 1\nkeep\nend 1\n')
        case('out-of-range','name',base+'v 8192\nrefl 1\nend 1\n')
        print('controls',len(cases)-sum(cases),'rejected',sum(cases))

if __name__=='__main__':main(sys.argv[1],'plain' in sys.argv)
