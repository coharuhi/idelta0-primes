"""Check the statement of a small primitive expansion, independently of flat.py."""
from functools import cache
import argparse
import sys
import check as C
from check import zero, one, lt, eq, plus, mul, AND, OR, ALL, IF
from proof.library.wide_schema import rule


def V(i):
    return C.make('v', i)


def suc(x):
    return plus(x, one)


def some(x, bound, f):
    return C.make('E', x, AND(lt(x, bound), f))


def every(x, bound, f):
    return ALL(x, IF(lt(x, bound), f))


def target(depth, arithmetic):
    h, B, U, b, N, K, i, r = map(V, range(8))
    weight = AND(IF(eq(i,zero),eq(r,one)),IF(-eq(i,zero),eq(r,zero))) if arithmetic else C.make('R',i,r)

    def rank(j, z):
        x, y, k, w, l = map(V, range(8,13))
        even = some(k, suc(x), eq(plus(k,k),x))
        dy = AND(lt(zero,z), every(x, suc(z), every(y, suc(z),
                 IF(eq(mul(x,y),z), IF(lt(one,x), even)))))
        return AND(dy, some(w, suc(z), AND(eq(plus(z,w),plus(one,mul(B,w))),
                        some(l, suc(z), eq(w,plus(mul(b,l),j))))))

    def read(c, j, v):
        z, a, q = map(V, range(13,16))
        digit = plus(mul(B,q),v)
        place = AND(rank(j,z), every(a,z,-rank(j,a)))
        interval = AND(-lt(c,mul(z,digit)),lt(c,mul(z,suc(digit))))
        return some(z,suc(U),AND(place,some(q,suc(c),interval)))

    # List the child lengths from the bottom up, preserving the bracketing
    # of multiplication in the repeated-squaring construction.
    lengths = [one]
    scale = h
    for _ in range(depth):
        top = mul(scale, lengths[0])
        def shift(t):
            if t == one:
                return top
            _, x, y = C.nodes[t]
            return mul(x,shift(y))
        lengths += [shift(t) for t in lengths]
        scale = mul(scale,scale)

    @cache
    def interval(n, s, t, v):
        if not n:
            value = C.subst(C.subst(weight,i,s),r,v)
            return AND(IF(lt(s,t),value), OR(lt(s,t),eq(v,zero)))
        c,j,x,y,u,a = map(V,range(20+6*n,26+6*n))
        offset = plus(s,mul(j,lengths[n-1]))
        child = some(a,suc(offset),AND(eq(a,offset),interval(n-1,a,t,u)))
        add = every(u,B,IF(child,eq(y,plus(x,u))))
        row = AND(read(c,j,x),AND(read(c,suc(j),y),add))
        rows = every(j,h,some(x,B,some(y,B,row)))
        tape = some(c,mul(B,U),AND(read(c,zero,zero),AND(rows,read(c,h,v))))
        ok = lt(h,suc(h))
        return AND(IF(ok,tape),OR(ok,eq(v,zero)))

    def make(op,*args):
        if op != 'G':
            return C.make(op,*args)
        _,_,_,_,_,t,v,_,_,_ = args
        a = V(16)
        ok = lt(a,suc(N))
        value = interval(len(lengths),zero,a,v)
        return some(a,suc(t),AND(eq(a,t),AND(IF(ok,value),OR(ok,eq(v,zero)))))

    result = rule(make, C.subst, h,B,U,b,N,K,i,r,weight,depth)
    for x in (K,N,b,U,B,h):
        result = ALL(x,result)
    return result


def compare(left, right):
    """Compare closed formulas up to renaming, with signs kept on references."""
    def visit(a,b,n,env1,env2):
        C.need((a<0)==(b<0))
        op,*xs = C.nodes[abs(a)]
        other,*ys = C.nodes[abs(b)]
        C.need(op==other)
        if op=='v':
            C.need(env1[a]==env2[b])
        elif op=='E':
            visit(xs[1],ys[1],n+1,{**env1,xs[0]:n},{**env2,ys[0]:n})
        else:
            for x,y in zip(xs,ys,strict=True):
                visit(x,y,n,env1,env2)
    visit(left,right,0,{},{})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('goal')
    parser.add_argument('--depth',type=int,choices=range(7),default=0)
    parser.add_argument('--arithmetic',action='store_true')
    args = parser.parse_args()
    sys.setrecursionlimit(10000)
    compare(C.read(args.goal)[0],target(args.depth,args.arithmetic))
    print('OK  expanded statement at depth', args.depth)
