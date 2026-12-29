"""Reconstruct the exact universally closed theorem around the extracted graph.
The graph is opaque apart from its free variables. Its meaning is certified
by the six claims. No numerical evaluation of a sampled point is needed.
"""
import sys
from functools import cache

objects=[None]
names={}
support=[0]
def mk(tag,*args):
    k=(tag,*args)
    if k not in names:
        if tag=='v':bits=1<<args[0]
        elif args:
            i,j=args
            bits=support[abs(j)]
            bits=bits&~support[i] if tag=='E' else bits|support[abs(i)]
        else:bits=0
        names[k]=len(objects)
        support.append(bits)
        objects.append(k)
    return names[k]

ids=[0]
def lift(i):return ids[i] if i>0 else -ids[-i]
with open(sys.argv[1]) as f:
    for line in f:
        op,*fields=line.split()
        args=list(map(int,fields))
        if op=='goal':
            theorem=lift(args[0])
            break
        assert op in ('0','1','v','+','*','=','<','R','|','E')
        ids.append(mk(op,*(args if op=='v' else map(lift,args))))
    assert not f.read().strip()
assert not support[abs(theorem)]
Z,O=mk('0'),mk('1')
def V(k):return mk('v',k)
def add(a,b):return mk('+',a,b)
def mul(a,b):return mk('*',a,b)
def lt(a,b):return mk('<',a,b)
def le(a,b):return -lt(b,a)
def eq(a,b):return mk('=',a,b)
def test(x):return mk('R',x,Z)
def inc(x):return add(x,O)
def twice(x):return add(x,x)
def sq(x,k):
    for _ in range(k):x=mul(x,x)
    return x
def conj(a,*xs):
    return -mk('|',-a,-conj(*xs)) if xs else a
def then(a,*xs):
    return mk('|',-a,then(*xs)) if xs else a
def ex(x,b,f):return mk('E',x,conj(lt(x,b),f))
def all0(xs,f):
    for x in reversed(xs):f=-mk('E',x,-f)
    return f
def ball(x,b,f):return all0([x],then(lt(x,b),f))
def dy(x):
    i,j,k=map(V,[240,241,242])
    return conj(lt(Z,x),ball(i,inc(x),ball(j,inc(x),then(eq(mul(i,j),x),lt(O,i),
                                  ex(k,inc(i),eq(twice(k),i))))))
h,B,U,b,n,C=xs=list(map(V,range(940,946)))
t,r,z=map(V,[280,281,282])
rank=conj(dy(z),ex(t,inc(z),conj(eq(add(z,t),add(O,mul(B,t))),ex(r,inc(z),eq(t,add(mul(b,r),h))))))
pad=O
for _ in range(512):pad=twice(pad)
H=add(h,pad)
guards=[lt(h,b),eq(B,inc(b)),dy(B),ex(z,inc(U),rank),dy(n),le(n,sq(H,42)),le(C,sq(H,9))]
l,a,u,v,w=map(V,range(1930,1935))
k=V(1945)
def rhs(f):return objects[abs(f)][2]*(1 if f>0 else -1)
def lhs(f):return objects[abs(f)][1]*(1 if f>0 else -1)
f=theorem
for _ in xs+guards:f=rhs(f)
f=lhs(f)
for _ in range(6):f=rhs(f)
graph=f
assert support[abs(graph)]==sum(support[x] for x in [*xs,l,a,u])
@cache
def replace(f,terms):
    if not (support[abs(f)] & (support[l]|support[a]|support[u])):return f
    if f<0:return -replace(-f,terms)
    if f in (l,a,u):return terms[(l,a,u).index(f)]
    op,i,j=objects[f]
    assert op!='E' or (i not in (l,a,u) and not any(support[x]&support[i] for x in terms))
    return mk(op,replace(i,terms),replace(j,terms))
def P(x,d,y):return replace(graph,(x,d,y))
total=all0([l,a],then(lt(Z,a),le(add(l,a),n),ex(u,inc(C),P(l,a,u))))
unique=all0([l,a,u,v],then(lt(Z,a),P(l,a,u),P(l,a,v),eq(u,v)))
unit=ball(l,n,conj(then(test(l),P(l,O,C)),then(-test(l),P(l,O,Z))))
join=all0([l,a,u,v,w],then(lt(Z,a),P(l,a,u),P(add(l,a),a,v),P(l,twice(a),w),
        conj(le(twice(w),add(add(u,v),twice(O))),le(add(u,v),add(twice(w),twice(O))))))
def constant(yes):
    flag=test(k) if yes else -test(k)
    return then(ball(k,n,flag),all0([v],then(P(Z,n,v),eq(v,C if yes else Z))))
target=all0(xs,then(*guards,conj(total,unique,unit,join,constant(False),constant(True))))
if target!=theorem:raise ValueError('the theorem is different')
print('OK   Exact frame, budgets, free variables, one graph and all six laws')
