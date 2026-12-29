#!/usr/bin/env python3
"""Small, manually encoded regressions for the literal checker, including
cases that exercise induction, free names, substitution and damaged records.
No generator or DAG reader imported.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import struct
import subprocess
import sys


def tok(x):
    return struct.pack('<H',ord(x) if type(x)==str else x)


def word(s):
    data=b''.join(tok({'x':256,'y':257,'z':258}.get(c,c)) for c in s)
    return struct.pack('<I',len(s))+data


def step(op,args,printed):
    return tok(op)+b''.join(tok(a) if type(a)==int else word(a) for a in args)+tok(len(printed))+b''.join(map(word,printed))


def check(app,goalfile):
    x='=xx'
    n='!'+x
    target='!Ex!=xx'
    a=step('r',['x'],[x])
    b=step('u',['x',x,'x'],[target])
    leaf=step('i',[x],[x,n])
    stop=tok(0)
    valid=a+b+stop
    cases=[]
    def test(name,data,err='',goal=target):
        cases.append((name,data,err,goal))
    test('closed reflexivity',valid)
    test('closed axiom',step('p',[6,'0','1','0'],['<01'])+stop,'','<01')
    # The matrix (x=0), with signed references written out.
    ind='|!=00|Ex!|!=x0=+x10!Ex!=x0'
    test('induction',step('d',['x','=x0'],[ind])+stop,'',ind)
    test('identity and disjunction',step('i',['=01'],['=01','!=01'])+
         step('o',['=01','!=01'],['|=01!=01'])+stop,'','|=01!=01')
    test('wrong end',valid,'final sequent','=01')
    test('open goal',valid,'open goal',x)
    test('extra proof',a+valid,'final sequent')
    test('trailing bytes',valid+b'!','extra bytes')
    test('truncated',valid[:-1],'truncated')
    test('bad conclusion',a+step('u',['x',x,'x'],['!Ex!=x0'])+stop,'wrong printed')
    test('duplicate',step('i',[x],[x,x])+stop,'wrong printed')
    test('empty stack',b+stop,'missing premise')
    test('atomic context',step('q',['x','0','1','|=xx=01'],[])+stop,'non-atomic')
    test('gap freshness',step('p',[4,'x','1','x'],[])+stop,'gap variable')
    test('unbounded',step('d',['x','Ey=yx'],[])+stop,'unbounded')
    test('not strictly guarded',step('d',['x','Ey!|!=yx!=yx'],[])+stop,'unbounded')
    test('bound mentions binder',step('d',['x','Ey!|!<y+xy!=yx'],[])+stop,'own bound')
    test('term at proposition',step('i',['+x1'],[])+stop,'formula syntax')
    test('free variable in remainder',leaf+step('u',['y','=yy','x'],[])+stop,'eigenvariable')
    test('capture',leaf+step('e',['x','Ey=yx','y'],[])+stop,'capture')
    test('double negation',step('i',['!!=00'],[])+stop,'double negation')
    test('bad type of binder',step('i',['E1=11'],[])+stop,'bad binder')
    test('bad calculus number',step('p',[18,'1','1','1'],[])+stop,'unknown axiom')
    test('missing right principal',a+a+step('c',[x],[])+stop,'binary principal')
    test('trailing syntax in term',step('r',['01'],[])+stop,'extra syntax')
    test('disjuncts both absent',a+step('o',['=00','=11'],[])+stop,'disjunction principal')
    test('bad existential',a+step('e',['y','=yy','0'],[])+stop,'quantifier principal')
    if '--strict' in sys.argv:
        t='=00'
        u='=11'
        d='|=00=11'
        dup=step('r',['0'],[t])+step('w',[t],[t,t])
        test('explicit duplicate contraction',dup+step('k',[t],[t])+stop,'',t)
        test('implicit missing contraction',dup+stop,'final sequent',t)
        test('compound identity',step('i',[d],[d,'!'+d])+stop,'non-atomic')
        test('missing contraction source',step('r',['0'],[t])+step('k',[t],[t])+stop,'contraction requires')
        test('missing right disjunct',step('r',['0'],[t])+step('o',[t,u],[d])+stop,'disjunction principal')
        test('unequal contexts',dup+step('r',['1'],[u])+step('a',[t,u],[])+stop,'unequal contexts')
    for name,data,err,goal in cases:
        goalfile.write_bytes(word(goal))
        result=subprocess.run([app,goalfile],input=data,capture_output=True)
        if err:
            assert result.returncode==1 and err in result.stderr.decode(),(name,result)
        else:
            assert result.returncode==0,(name,result)
    print(sum(not err for _,_,err,_ in cases),'valid streams accepted and',
          sum(bool(err) for _,_,err,_ in cases),'invalid streams rejected for the expected reasons.')


if __name__=='__main__':
    with TemporaryDirectory() as work:check(sys.argv[1],Path(work)/'goal')
