"""Independently construct WPHP(R) and compare the external statement.
No proof generation or checking library is imported.
"""
from pathlib import Path
import sys


def neg(f):return f[1] if f[0]=='not' else ('not',f)
def implies(f,g):return ('|',neg(f),g)
def both(f,g):return neg(('|',neg(f),neg(g)))
def less(x,y):return ('<',x,y)
def rel(x,y):return ('R',x,y)
def all_of(x,f):return neg(('E',x,neg(f)))
def some(x,b,f):return ('E',x,both(less(x,b),f))


def expected():
    n,x,z,y=(('v',k) for k in (141,142,143,144))
    two_n=('+',n,n)
    total=all_of(x,implies(less(x,two_n),some(y,n,rel(x,y))))
    hit=both(rel(x,y),both(rel(z,y),neg(('=',x,z))))
    collision=some(x,two_n,some(z,two_n,some(y,n,hit)))
    return all_of(n,implies(less(('0',),n),implies(total,collision)))


def read(path):
    terms=[None]
    def get(s):
        i=int(s)
        if i==0:raise ValueError('zero reference')
        f=terms[abs(i)]
        return neg(f) if i<0 else f
    rows=Path(path).read_text('ascii').splitlines()
    for line in rows[:-1]:
        op,*fields=line.split()
        if op=='v' and len(fields)==1:f=(op,int(fields[0]))
        elif op=='0' and not fields:f=(op,)
        elif op in ('+','<','R','=','|','E') and len(fields)==2:
            f=(op,get(fields[0]),get(fields[1]))
        else:raise ValueError(line)
        terms.append(f)
    tag,index=rows[-1].split()
    if tag!='goal':raise ValueError('missing goal')
    return get(index)


if __name__=='__main__':
    if read(sys.argv[1])!=expected():sys.exit('wrong statement')
    print('WPHP(R)   forall n>0, (forall x<n+n, exists y<n, R(x,y)) implies')
    print('          exists x,z<n+n, exists y<n, R(x,y) and R(z,y) and x!=z')
