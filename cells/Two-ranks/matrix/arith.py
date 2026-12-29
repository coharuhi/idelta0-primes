"""Literal first-order formulas. A negative reference represents negation."""
from collections import Counter
from contextlib import contextmanager
from functools import cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tools'))
from graph import graph as read_counter

nodes=[None]
keys={}
free=[0]
terms=[False]
bounded=[False]
length=[0]
rank=[0]
uses=[0]
calls=Counter()
stages={}
pointers={}
level=256


def mk(op,*xs):
    key=(op,*xs)
    if key in keys:return keys[key]
    k=len(nodes)
    nodes.append(key)
    keys[key]=k
    if op=='v':
        assert 0<=xs[0]<8192
        fv=1<<xs[0]
        children=()
        ok=True
    elif op in ('0','1'):
        children=()
        fv=0
        ok=True
    elif op=='E':
        x,y=xs
        children=xs
        assert nodes[x][0]=='v' and not terms[abs(y)]
        fv=free[abs(y)]&~free[x]
        guarded=nodes[abs(y)]
        ok=y<0 and guarded[0]=='|' and guarded[1]<0
        if ok:
            b=nodes[-guarded[1]]
            ok=b[:2]==('<',x) and not (free[x]&free[b[2]]) and bounded[abs(guarded[2])]
    else:
        x,y=xs
        children=xs
        fv=free[abs(x)]|free[abs(y)]
        if op=='|':
            assert not terms[abs(x)] and not terms[abs(y)]
        else:
            assert op in ['+','*','=','<','R'] and x>0 and y>0 and terms[x] and terms[y],(op,x,y)
        ok=bounded[abs(x)] and bounded[abs(y)]
    free.append(fv)
    terms.append(op in ['v','0','1','+','*'])
    bounded.append(ok)
    length.append(1+sum(length[abs(t)]+int(t<0) for t in children))
    rank.append(int(op=='E')+max([0]+[rank[abs(t)] for t in children]))
    uses.append(int(op=='R')+sum(uses[abs(t)] for t in children))
    return k


Z=mk('0')
O=mk('1')
def V(k):return mk('v',k)
def add(x,y):return mk('+',x,y)
def mul(x,y):return mk('*',x,y)
def lt(x,y):return mk('<',x,y)
def eq(x,y):return mk('=',x,y)
def R(x,y):return mk('R',x,y)
def either(x,y):return mk('|',x,y)
def both(x,y):return -either(-x,-y)
def imp(x,y):return either(-x,y)
def iff(x,y):return both(imp(x,y),imp(y,x))
def le(x,y):return -lt(y,x)
def plus(x):return add(x,O)
def tw(x):return add(x,x)
def sq(x):return mul(x,x)
def cube(x):return mul(sq(x),x)
def sm(*xs):
    x=xs[-1]
    for y in reversed(xs[:-1]):x=add(y,x)
    return x
def prod(*xs):
    x=xs[-1]
    for y in reversed(xs[:-1]):x=mul(y,x)
    return x
def And(*xs):
    x=xs[-1]
    for y in reversed(xs[:-1]):x=both(y,x)
    return x
def Or(*xs):
    x=xs[-1]
    for y in reversed(xs[:-1]):x=either(y,x)
    return x
def Exists(x,f):return mk('E',x,f)
def Forall(x,f):return -Exists(x,-f)
def some(x,k,f):
    assert not free[x]&free[k]
    return Exists(x,both(lt(x,k),f))
def every(x,k,f):
    assert not free[x]&free[k]
    return Forall(x,imp(lt(x,k),f))
def num(k):
    if k==0:return Z
    if k==1:return O
    t=tw(num(k//2))
    return plus(t) if k%2 else t


two=tw(O)
three=plus(two)
four=tw(two)


@contextmanager
def fresh(n):
    global level
    start=level
    level+=n
    try:yield tuple(V(i) for i in range(start,level))
    finally:level=start


def bind(bounds,fn,op):
    if type(bounds) is int:bounds=[bounds]
    with fresh(len(bounds)) as vs:
        result=fn(*vs)
        for x,t in reversed(list(zip(vs,bounds))):
            result=op(x,t,result)
        return result


def ex(bounds,fn):return bind(bounds,fn,some)
def all0(bounds,fn):return bind(bounds,fn,every)


def mark(name,f):
    calls[name]+=1
    k=abs(f)
    data=(length[k]+int(f<0),rank[k],uses[k])
    if name not in stages or data>stages[name]:
        stages[name]=data
        pointers[name]=f
    return f


def vars_of(f):
    m=free[abs(f)]
    return [i for i in range(m.bit_length()) if m>>i&1]


def reachable(base):
    todo={abs(f) for f in base}
    for i in range(max(todo),0,-1):
        if i not in todo:continue
        row=nodes[i]
        if row[0]!='v':todo.update(abs(a) for a in row[1:])
    return sorted(todo)


def write_declarations(roots,dest):
    remap={}
    for i in reachable(roots):
        op,*xs=nodes[i]
        v=len(remap)//2+1
        remap[i],remap[-i]=v,-v
        print(op,*(xs if op=='v' else [remap[j] for j in xs]),file=dest)
    return remap


def write_goal(f,path):
    with open(path,'w') as dest:
        remap=write_declarations([f],dest)
        print('goal',remap[f],file=dest)


def change(f,x,t):
    if not free[abs(f)]&free[x] or x==t:return f
    table={}
    for k in reachable([f]):
        op,*args=nodes[k]
        if not free[k]&free[x]:y=k
        elif k==x:y=t
        elif op=='E':
            assert not free[args[0]]&free[t]
            y=Exists(args[0],table[args[1]])
        else:y=mk(op,*(table[i] for i in args))
        table[k],table[-k]=y,-y
    return table[f]


class CounterTemplate:
    """Import the replayed weighted prefix graph, open at the weight atom."""
    def __init__(self,path):
        src,calls0,f=read_counter(path)
        assert calls0[abs(f)]==1
        self.f=f
        todo={abs(f)}
        names=set()
        for i in range(abs(f),0,-1):
            if i not in todo:continue
            row=src[i]
            if row[0]=='v':names.add(row[1])
            else:todo.update(abs(a) for a in row[1:])
        external={1900,1902,1903,1904,1905,1550,1560}
        self.bound=sorted(names-external)
        self.source=[(i,src[i]) for i in sorted(todo)]
        for i,row in self.source:
            if row[0]=='E':assert src[row[1]][1] in self.bound
        assert {k for k in names if k in external}==external

    def apply(self,X,h,B,m,N,ans,weight):
        with fresh(len(self.bound)) as names:
            ren=dict(zip(self.bound,names))
            ren.update({1900:X,1902:h,1903:B,1904:m,1905:N,1550:N,1560:ans})
            mapped={}
            where=0
            for i,(op,*args) in self.source:
                if op=='v':v=ren[args[0]]
                elif op=='R':
                    where+=1
                    v=weight(*[mapped[x] for x in args])
                else:v=mk(op,*(mapped[x] for x in args))
                mapped[i]=v
                mapped[-i]=-v
            assert where==1 and bounded[abs(mapped[self.f])]
            return mapped[self.f]
