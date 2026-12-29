"""Pack consecutive quantifiers along a deep branch. Each group uses one
variable. Unpack a digit only in branches that actually need that variable.
The required domain bound is verified on the intended parameter settings.
"""
from spread import *
import spread
from arith import rank
from functools import lru_cache

domain=sq(Big)
@lru_cache(None)
def power(k):
    if k==0:return O
    if k==1:return domain
    return mul(domain,power(k-1))


def polarity_body(f):
    a=1 if f>0 else -1
    op,x,y=nodes[abs(f)]
    if op=='E':return x,a*y
    if op=='|':return a*x,a*y
    raise AssertionError


def compress(root,level=22,cap=10):
    def size0(f):return rank[abs(f)]
    def live(f,bindings):
        return {x:v0 for x,v0 in bindings.items() if free[x]&free[abs(f)]}
    def unpack(f,env):
        for x,(code,k) in reversed(tuple(env.items())):
            f=some(x,domain,both(digit(code,power(k),domain,x),f))
        return f
    def branch(f):
        l,r=polarity_body(f)
        return l if size0(l)>size0(r) else r
    def group(f):
        side=f>0
        n=0
        while size0(f)>level and n<cap:
            if nodes[abs(f)][0]=='E':
                if (f>0)!=side:break
                n+=1
                _,f=polarity_body(f)
            else:f=branch(f)
        return n
    def go(f,bindings,active=None):
        env=live(f,bindings)
        if size0(f)<=level:
            if len(env)<=3 or size0(f)==0:return unpack(f,env)
        op,x,y=nodes[abs(f)]
        if op=='|':
            l,r=polarity_body(f)
            useleft=size0(l)>size0(r)
            l1=go(l,env,active if useleft else None)
            r1=go(r,env,None if useleft else active)
            return (either if f>0 else both)(l1,r1)
        if op!='E':return unpack(f,env)
        x,body=polarity_body(f)
        if active:
            c,k,n,side=active
            assert (f>0)==side
            nxt=(c,k+1,n,side) if k+1<n else None
            return go(body,{**env,x:(c,k)},nxt)
        n=group(f)
        if n>1:
            with fresh(1) as (c,):
                q0=go(f,env,(c,0,n,f>0))
                return (some if f>0 else every)(c,power(n),q0)
        # Keep the original bound if it still uses no packed variables.
        _,guard,u=nodes[-y]
        assert guard<0 and nodes[-guard][:2]==('<',x)
        lim=nodes[-guard][2]
        if not live(lim,env):
            body0=-u if f>0 else u
            return (some if f>0 else every)(x,lim,go(body0,env))
        return (some if f>0 else every)(x,domain,go(body,env))
    before=root
    # Allocate new variables outside the range occupied by any input variable.
    orig=[nodes[i][1] for i in reachable([root]) if nodes[i][0]=='v']
    with fresh(max(orig)+1):
        after=go(root,{})
    assert free[abs(after)]==free[abs(before)] and bounded[abs(after)]
    assert uses[abs(after)]==uses[abs(before)]
    return after


def compact(f):return mark('compressed threshold',compress(f))


def install_bundle():
    spread.install_spread()
    sweep.table=lambda j,t,m:compact(game.flat_table(j,t,m))
    maincell.count=lambda j,m:compact(positive.direct(j,m))


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('weights',type=Path,help='unused, for consistency with positive.py')
    a.add_argument('output',type=Path)
    a.add_argument('--outer',action='store_true')
    a.add_argument('--search',action='store_true')
    args=a.parse_args()
    install_bundle()
    if args.search:
        init(None)
        graph0=game.flat_table(V(100),V(101),V(105))
        for lv in (2,4,6,8,10,12,16,20,22,25,30,35,40,50,60,70):
            f=compress(graph0,lv,10)
            print(lv,length[abs(f)],rank[abs(f)],len(reachable([f])))
    elif args.outer:
        import deduce
        args.out=args.output
        deduce.main(args)
    else:
        maincell.make_instance(args.weights,args.output)
    j,t=V(100),V(101)
    assert polarity(maincell.level_ok(j)) and polarity(sweep.value(j,t))
    print("Both matrices have a single positive occurrence of R.")
