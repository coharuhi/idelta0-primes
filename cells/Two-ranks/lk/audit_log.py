"""Check the two end formulas and the bounded nature of their common graph.
No proof-generator imports. Run with a directory containing the two .goal files.
"""
from pathlib import Path
import sys

def read(path):
    nodes=[None]
    def refer(j):
        assert 0<abs(j)<len(nodes)
        return nodes[j] if j>0 else ('-',nodes[-j])
    for line in Path(path).read_text('ascii').splitlines():
        op,*fields=line.split()
        args=list(map(int,fields))
        if op=='goal':
            result=refer(args[0])
            assert len(args)==1
            continue
        assert op in ['0','1','v','+','*','=','<','|','E']
        if op=='v':
            assert len(args)==1
            nodes.append((op,args[0]))
        else:
            assert len(args)==(0 if op in ['0','1'] else 2)
            nodes.append((op,*map(refer,args)))
    return result

def vars_of(t):
    if t[0]=='v':return {t}
    return set().union(*(vars_of(u) for u in t[1:]))

def minus(x):return x[1] if x[0]=='-' else ('-',x)
def sub(f,env):
    if f[0]=='v':return env.get(f,f)
    if f[0]=='E':
        assert f[1] not in env
        assert not any(f[1] in vars_of(t) for t in env.values())
    return (f[0],*(sub(g,env) for g in f[1:]))
def bounded(f):
    if f[0]=='v':return {f}
    if f[0]=='E':
        _,v,h=f
        assert v[0]=='v' and h[0]=='-' and h[1][0]=='|'
        g=minus(h[1][1])
        assert g[:2]==('<',v) and v not in vars_of(g[2])
        return bounded(h)-{v}
    return set().union(*(bounded(x) for x in f[1:]))

def size(f):return 1 if f[0]=='v' else 1+sum(size(t) for t in f[1:])
def rank(f):
    if f[0]=='v':return 0
    return int(f[0]=='E')+max([0]+[rank(t) for t in f[1:]])
def universal(x,p):return minus(('E',x,minus(p)))
def both(x,y):return minus(('|',minus(x),minus(y)))
def arrow(x,y):return ('|',minus(x),y)
def var(n):return ('v',n)
def audit(path):
    root=Path(path)
    total=read(root/'log_total_full.goal')
    rules=read(root/'log_rules_full.goal')
    x,k,j=map(var,[1310,1311,1312])
    z,o=('0',),('1',)
    # Locate the graph in forall x>0 exists k<x [G(x,k) and uniqueness].
    exists=minus(total[1][2])[2]
    conjuncts=minus(minus(exists[2])[2])
    template=minus(minus(conjuncts)[1])
    assert bounded(template)=={x,k}
    G=lambda a,b:sub(template,{x:a,k:b})
    unique=universal(j,arrow(G(x,j),('=',j,k)))
    witness=('E',k,both(('<',k,x),both(template,unique)))
    assert universal(x,arrow(('<',z,x),witness))==total
    a,b=map(var,[1440,1441])
    d=('+',a,a)
    s=('+',b,o)
    steps=both(G(d,s),G(('+',d,o),s))
    assert both(G(o,z),universal(a,universal(b,arrow(G(a,b),steps))))==rules
    print('Shared bounded graph with doubling, odd successor, base 1, totality and uniqueness')
    print('Graph symbols',size(template),'rank',rank(template))
    print('Totality symbols',size(total),'recurrence symbols',size(rules))
if __name__=='__main__':audit(sys.argv[1])
