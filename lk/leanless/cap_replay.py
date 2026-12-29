"""Rebuild the claimed conclusion from the 42-square rule in the base project."""
from check import make,eq,lt,plus,one,zero,ALL,IF,AND,need,subst,read
from proof.library.wide_schema import rule


def var(i):return make('v',i)
def row(t,r):return make('R',plus(t,t),r)
def candidate(t,r):return make('R',plus(plus(t,t),one),r)
def every(x,u,f):return ALL(x,IF(lt(x,u),f))


h,B,U,b,N=parameters=list(map(var,range(1800,1805)))
i,j=var(1810),var(1811)
empty=every(i,N,every(j,B,IF(row(i,j),eq(j,zero))))


def patched(t,r):
    return AND(IF(empty,eq(r,zero)),IF(-empty,candidate(t,r)))


def target(g,k):
    def mk(op,*a):
        if op=='G':
            need(a[:5]==tuple(parameters) and a[7:]==(i,j,row(i,j)))
            return g(a[5],a[6])
        return make(op,*a)
    return rule(mk,subst,*parameters,k,i,j,row(i,j),42)


result=IF(target(candidate,one),AND(target(patched,one),target(patched,zero)))
for x in reversed(parameters):result=ALL(x,result)
need(read('certs/narrow/zero_cap.goal')[0]==result)
_,n,k,m=read('certs/narrow/zero_cap.lk',result)
print('Verified both caps from cap one.',n,'inferences,',k,'bounded induction,',m,'declarations.')
