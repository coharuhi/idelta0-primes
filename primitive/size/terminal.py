"""Formula-size experiment only. No proof lines and no acceptance decision.

Run from lk/ with python3 -B ../primitive/size/terminal.py.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'lk'))
from leanless.orbit import reply as rw, tape as tape, tuplecode
from leanless.orbit.claimcount import Audit
import write as W
from write import V, suc, add, EQ, LT, IF, AND, OR, Bex, Ball, R, conj
from leanless.tiny import some

t=rw.t


def triple(x):
    return add(x,add(x,x))


def tag():
    return suc(triple(tuplecode.encode([t.S,t.T,t.V0])))


def initial(w):
    z=V(7610)
    ordinary=Bex(z,suc(w),AND(EQ(w,triple(z)),tape.body(z,t.small)))
    axes=[(a,suc(w)) for a in (t.S,t.T,t.V0)]
    terminal=some(axes,OR(AND(EQ(w,tag()),t.small),
                          AND(EQ(w,suc(tag())),-t.small)))
    return OR(ordinary,terminal)


def transition(w,v):
    z,x,c=map(V,[7610,7611,7612])
    # In the nonsmall case the first conjunct of valid(x) is vacuous.
    op,first,tail=W.expr[-tape.valid(x)]
    assert op=='|' and first==-t.pre
    real=Bex(x,rw.limit(z),conj(EQ(v,triple(x)),LT(x,tape.cap()),-tail))
    child=OR(AND(t.gate,real),AND(-t.gate,EQ(v,tag())))
    attack=some(rw.inbound(z),AND(tape.bad(z),child))
    ordinary=Bex(z,suc(w),AND(EQ(w,triple(z)),attack))
    a=suc(triple(c))
    flip=Bex(c,suc(w),OR(AND(EQ(w,a),EQ(v,suc(a))),
                         AND(EQ(w,suc(a)),EQ(v,a))))
    ceiling=tuplecode.encode([w,w,t.B])
    limit=suc(suc(add(w,triple(add(rw.limit(w),ceiling)))))
    return limit,OR(ordinary,flip)


def sizes(roots):
    # Rebuild the reachable syntax with the statement auditor to check bounds.
    audit=Audit()
    ids={0:0}
    live=set(map(abs,roots))
    for j in range(max(live),0,-1):
        if j in live and W.expr[j][0]!='v':
            live.update(map(abs,W.expr[j][1:]))
    cost={}
    for i in sorted(live):
        op,*fields=W.expr[i]
        args=fields if op=='v' else [ids[x] for x in fields]
        ids[i]=audit.mk(op,*args)
        ids[-i]=-ids[i]
        if len(fields)<2:
            cost[i]=(1,0,0)
        else:
            x,y=fields
            l,r=cost[abs(x)],cost[abs(y)]
            cost[i]=(1+l[0]+r[0]+(x<0)+(y<0),l[1]+r[1]+(op=='R'),
                     max(l[2],r[2])+(op=='E'))
    for i in roots:
        assert audit.bounded[abs(ids[i])]
        n,r,q=cost[abs(i)]
        yield n+(i<0),r,q


def main():
    if not __debug__:sys.exit('run with assertions enabled')
    t.init('/dev/null',R)
    w,v=V(7600),V(7601)
    old=tape.body(w,t.small)
    new=initial(w)
    rows=[]
    for depth in range(2049):
        if depth in (0,1,2,512,2048):
            assert W.masks[abs(old)]==W.masks[abs(new)]
            rows.append((depth,old,new))
        if depth==2048:break
        cap,edge=transition(v,w)
        old=rw.play(v,w,old)
        new=Ball(w,cap,IF(edge,-new))
        w,v=v,w
    results=iter(sizes([f for _,a,b in rows for f in (a,b)]))
    print("rounds variant symbols R rank")
    for d,_,_ in rows:
        a,b=next(results),next(results)
        assert a[1]==d+1 and b[1]==3
        print(d,"original",*a)
        print(d,"terminal",*b)


if __name__=="__main__":
    main()
