"""The chosen-mask route with branching factor K and odd tape counts.
Use 13 tapes for p^3 trials and 9 for p^2. The last tape is an offer,
so every child has to meet its lower bound. One integer encodes a move.
The calculus and the checker have no game rule.
"""
import route
from route import *
import bundle


def leaf(c,N,weight):
    L=len(c)
    assert L%2==1
    b=K
    length=O
    for _ in range(L):length=mul(length,b)
    def respond(j):
        def answer(s,x,y,w0):
            def match(i,t,scale):
                pairs=[]
                z=O
                for k in range(L-1,0,-1):
                    pairs.append(And(eq(i,num(k)),eq(t,c[k]),eq(scale,mul(b,z))))
                    z=mul(b,z)
                return imp(Or(*pairs),ex(b,lambda d:both(digit(t,O,b,d),digit(s,scale,b,d))))
            return And(all0([num(L),Big,length],match),digit(s,O,b,j),
                       game.many_tape_digits([(c[-1],j,x),(c[-1],plus(j),y)]),
                       le(y,add(x,w0)),
                       imp(lt(s,N),weight(s,w0)),
                       imp(le(N,s),eq(w0,Z)))
        return ex([length,radix,radix,radix],answer)
    return all0(b,respond)


def lower_game(L,N,m,weight):
    with fresh(L) as c:
        root=ex(radix,lambda z:both(le(m,z),game.tape_digit(c[0],K,z)))
        def body(h0):
            return And(parity(h0,O),game.stable(c,h0),imp(eq(h0,num(L)),leaf(c,N,weight)))
        f=both(root,ex(plus(num(L)),body))
        for k in range(L-1,-1,-1):f=(every if k%2 else some)(c[k],Big,f)
        return mark('odd game length '+str(L),f)


class Threshold:
    def __init__(self,path):pass
    def apply(self,X,h,B,m,N,ans,weight):
        depth={cube(p):13,sq(p):9}[N]
        return lower_game(depth,N,ans,weight)


def request(j,i,x,z,w0):
    # The H output-bit questions have one extra question, for the cell
    # itself. It is active only if this entry claims a positive weight.
    def generate(a,b,c,seedarg):
        def place(i0):
            return ex(two,lambda bit0:both(short_bit(S,i0,a,b,c,bit0),bit(seedarg,i0,bit0)))
        v0=positive.selector
        tested=ex([p,p,p,two],lambda q0,y,u,d:And(
                omega(v0,seedarg,q0,y,u),long_bit(q0,y,u,d),bit(x,v0,d)))
        use=either(positive.live,eq(w0,O))
        return And(eq(i,add(a,mul(p,add(b,mul(p,c))))),
                   all0(seedbits,place),
                   every(v0,plus(H),imp(use,positive.gate(tested,j,z))))
    return both(lt(w0,two),ex([p,p,p,seeds],generate))



def shallow(root,limit,cap=18,named=False):
    """Stop grouping as soon as the remaining subformula fits."""
    domain=sq(Big)
    polarity_body=bundle.polarity_body
    rank=words.rank
    def power(k):
        return V(34+k) if named and k else bundle.power(k)
    def extract(c,d,x):
        def read(q):
            a=mul(d,add(mul(domain,q),x))
            return both(le(a,c),lt(c,add(a,d)))
        return ex(plus(c),read)
    def size0(f):return rank[abs(f)]
    def live(f,bindings):
        return {x:v0 for x,v0 in bindings.items() if free[x]&free[abs(f)]}
    def unpack(f,env):
        for x,(code,k) in reversed(tuple(env.items())):
            f=some(x,domain,both(extract(code,power(k),x),f))
        return f
    def branch(f):
        l,r=polarity_body(f)
        return l if size0(l)>size0(r) else r
    def group(f):
        side=f>0
        n=0
        while size0(f)>0 and n<cap:
            if nodes[abs(f)][0]=='E':
                if (f>0)!=side:break
                n+=1
                _,f=polarity_body(f)
            else:f=branch(f)
        return n
    def go(f,bindings,room,active=None):
        env=live(f,bindings)
        if not active and len(env)+max(1,size0(f))<=room:return unpack(f,env)
        op,x,y=nodes[abs(f)]
        if op=='|':
            l,r=polarity_body(f)
            useleft=size0(l)>size0(r)
            l1=go(l,env,room,active if useleft else None)
            r1=go(r,env,room,None if useleft else active)
            return (either if f>0 else both)(l1,r1)
        if op!='E':return unpack(f,env)
        x,body=polarity_body(f)
        if active:
            c,k,n,side=active
            assert (f>0)==side
            nxt=(c,k+1,n,side) if k+1<n else None
            return go(body,{**env,x:(c,k)},room,nxt)
        n=group(f)
        if n>1:
            with fresh(1) as (c,):
                q0=go(f,env,room-1,(c,0,n,f>0))
                return (some if f>0 else every)(c,power(n),q0)
        # Keep the original bound if it still uses no packed variables.
        _,guard,u=nodes[-y]
        assert guard<0 and nodes[-guard][:2]==('<',x)
        lim=nodes[-guard][2]
        if not live(lim,env):
            body0=-u if f>0 else u
            return (some if f>0 else every)(x,lim,go(body0,env,room-1))
        return (some if f>0 else every)(x,domain,go(body,env,room-1))
    before=root
    # Allocate new variables outside the range occupied by any input variable.
    orig=[nodes[i][1] for i in reachable([root]) if nodes[i][0]=='v']
    with fresh(max(orig)+1):
        after=go(root,{},limit)
    assert bounded[abs(after)]
    if not named:assert free[abs(after)]==free[abs(before)]
    assert uses[abs(after)]==uses[abs(before)]
    return after



def install_low(level=0,cap=16):
    route.install_route(False)
    positive.live=lt(positive.selector,H)
    positive.request=request
    game.tapeheight=K
    # In game.py X is the bound for tape moves and digit positions only
    # in the three routines used here. Other modules retain X=2^H.
    game.X=Big
    words.CounterTemplate=Threshold
    if level:
        sweep.last_parameter=34+cap
        sweep.table=lambda j,t,m:shallow(route.mask_table(j,t,m),level,cap,True)


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('weights',type=Path)
    a.add_argument('out',type=Path)
    a.add_argument('--level',type=int,default=0)
    args=a.parse_args()
    install_low(args.level)
    import deduce
    deduce.main(args)
    j,t=V(100),V(101)
    assert polarity(sweep.value(j,t))
    print("Selected shifts, odd game, one positive R in the induction matrix.")
