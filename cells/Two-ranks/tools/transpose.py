"""Double counting. Fully instantiate two rectangle theorems with
the same binary relation, once with exchanging the two inputs. The
output asserts the prefix laws for both and equality of their totals.
"""
from leanless.smooth.tools import *
from leanless.orbit import packed
from arithmetic import next_gt
import rectangle


def claim(vals,p):
    for (z,l,h) in reversed(vals):
        p=gen(z,intros([l.f,h.f],p))
    return p


def schema(vals,q):
    for (z,l,h) in reversed(vals):
        q=A(z,chain(l.f,h.f,q))
    return q


def take(p,*vals):
    for z,l,h in vals:p=apply(at(p,z),l,h)
    return p


def args(t,vs0,tables):
    return [tab.given(t,v) for v,tab in zip(vs0,tables)]


def read(calls,fn,values=()):
    if not calls:return fn(*values)
    (col,t,v),*rest=calls
    return get(at(col.total,t),v,lambda le0,graph:
               read(rest,fn,values+((v,le0,graph),)))


class Prefix:
    def __init__(self,laws,limit):
        self.total,self.bound,_,self.base,self.move=split(laws,5)
        self.limit=limit
    def given(self,t,v):
        ex=at(self.total,t)
        _,k,g=W.expr[ex.f]
        return v,hyp(LT(v,self.limit)),hyp(W.sub(-W.expr[-g][2],k,v))
    def zero(self,a):
        return take(self.base,a)
    def step(self,t,cond,now,before,inc):
        return take(inst(self.move,t,cond),now,before,inc)


class Frame:
    def __init__(self,data,B):
        self.one,self.theorem=split(data)
        self.B=B
    def laws(self,w,lw):return split(use(at(self.theorem,w),lw))
    def col(self,w,lw,k):
        return Prefix(at(self.laws(w,lw)[0],k),self.B)
    def rect(self,w,lw,h,lh):
        return Prefix(use(at(self.laws(w,lw)[1],h),lh),self.B)


def pulse(i,j,one,fn):
    r=R(i,j)
    def branch(a,pr):
        def show(b,t):return intro(b,refl(t) if a==t else absurd(pr,hyp(b),EQ(a,t)))
        return fn((a,one if a==O else lt_trans(pa(6),one),pair(show(r,O),show(-r,Z))))
    return decide(r,lambda p:branch(O,p),lambda p:branch(Z,p))


def prove(left0,right0):
    # The first order adds columns. Its rectangle width varies. The other
    # order adds rows and its width is the fixed height of this rectangle.
    M,N,x,y,i,a,b,c,d,e,f,u,v,z=vs(7080,14)
    limit=V(1901)
    for _ in range(2):limit=mul(limit,limit)
    limit=mul(limit,mul(limit,limit))
    lm,ln=hyp(LE(M,limit)),hyp(LE(N,limit))
    tick=hyp(LE(suc(x),M))
    prev=lt_le(next_gt(x),tick)
    lx=le_le(weak_lt(prev),lm)
    more=le_le(tick,lm)
    col0=left0.col(x,lx,y)
    col1=left0.col(suc(x),more,y)
    row=right0.col(N,ln,x)
    T0=left0.rect(x,lx,N,ln)
    T1=left0.rect(suc(x),more,N,ln)
    flipped=right0.rect(N,ln,M,lm)

    # First compare two column counters with adjacent cutoffs on their
    # common prefix. This avoids any assumption about the coding of zeros.
    cols=[col1,col0]
    def agree(t,make):
        vals=args(t,[a,b],cols)
        return intro(LE(t,x),claim(vals,make(*vals)))
    first=agree(Z,lambda A,B:trans(col1.zero(A),flip(col0.zero(B))))
    def ih(f,k,t,*vals):return take(use(at(f,k),t),*vals)
    F=IF(LE(i,x),schema(args(i,[a,b],cols),EQ(a,b)))
    gate=hyp(LE(suc(i),x))
    earlier=lt_le(next_gt(i),gate)
    def advance(A,B):
        def step(C,D):
            same=take(use(hyp(F),weak_lt(earlier)),C,D)
            def plus(inc):
                p=col1.step(i,lt_trans(earlier,next_gt(x)),A,C,inc)
                q=col0.step(i,earlier,B,D,inc)
                return combine(p,lift(same,lambda t:add(t,inc[0])),flip(q))
            return pulse(i,y,left0.one,plus)
        return read([(col1,i,c),(col0,i,d)],step)
    law=induction(i,F,first,agree(suc(i),advance))
    stats('equal column prefixes')

    # Add the very last entry of the column, and the same entry in its row.
    def diff(t,make):
        vals=args(t,[a,b,c],[T1,T0,row])
        return intro(LE(t,N),claim(vals,make(*vals)))
    def diffbase(A,B,C):
        return combine(T1.zero(A),flip(pa(1,Z)),lift(flip(T0.zero(B)),lambda t:add(t,Z)),
                       lift(flip(row.zero(C)),lambda t:add(b,t)))
    G=IF(LE(y,N),schema(args(y,[a,b,c],[T1,T0,row]),EQ(a,add(b,c))))
    test=hyp(LE(suc(y),N))
    low=lt_le(next_gt(y),test)
    def diffstep(A,B,C):
        def step(D,E,F0,U,V,H):
            value=take(use(hyp(G),weak_lt(low)),D,E,F0)
            same=ih(law,x,pa(15,x),H,V)
            tall=T1.step(y,low,A,D,U)
            short=T0.step(y,low,B,E,V)
            def plus(inc):
                last=col1.step(x,next_gt(x),U,H,inc)
                side=row.step(y,low,C,F0,(inc[0],right0.one if inc[0]==O else
                    lt_trans(pa(6),right0.one),inc[2]))
                vertical=trans(last,lift(same,lambda t:add(t,inc[0])))
                return combine(tall,lift(value,lambda t:add(t,u)),lift(vertical,lambda t:add(add(e,f),t)),
                        four(e,f,v,inc[0]),lift(flip(short),lambda t:add(t,add(f,inc[0]))),
                        lift(flip(side),lambda t:add(b,t)))
            return pulse(x,y,left0.one,plus)
        return read([(T1,y,d),(T0,y,e),(row,y,f),(col1,suc(x),u),(col0,x,v),(col1,x,z)],step)
    difference=induction(y,G,diff(Z,diffbase),diff(suc(y),diffstep))
    stats('extra row by adding columns')
    # Finally the row order has the identical increment.
    def final(t,make):
        q=hyp(LE(t,M))
        main=left0.rect(t,le_le(q,lm),N,ln)
        vals=[main.given(N,a),flipped.given(t,b)]
        return intro(q.f,claim(vals,make(main,*vals)))
    def finalbase(main,A,B):
        hi=take(at(main.bound,N),A)
        small=right(pa(9,N),hi)
        return trans(D.anti(small,pa(5,a)),flip(flipped.zero(B)))
    H=IF(LE(x,M),schema([T0.given(N,a),flipped.given(x,b)],EQ(a,b)))
    def finalstep(main,A,B):
        def step(C,D,E):
            same=take(use(hyp(H),weak_lt(prev)),C,D)
            p=ih(difference,N,pa(15,N),A,C,E)
            q=flipped.step(x,prev,B,D,E)
            return combine(p,lift(same,lambda t:add(t,e)),flip(q))
        return read([(T0,N,v),(flipped,x,d),(row,N,e)],step)
    full=induction(x,H,final(Z,finalbase),final(suc(x),finalstep))
    stats('two terminal totals coincide')
    return gen(M,intro(lm.f,gen(N,intro(ln.f,use(at(full,M),pa(15,M))))))


def main(kit,path,quick=False):
    global Z,O
    setup(str(path))
    W.out.name=str(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    Z,O=W.Z,W.O
    X,k=vs(1900,2)
    h,B,m,h1,B1,m1=vs(7050,6)
    def raw(atom):
        if not quick:return specialize.copy('padded',atom,directory=kit)
        ids=[0]
        def look(z):return ids[z] if z>0 else -ids[-z]
        for line in (kit/'padded.goal').read_text().splitlines():
            op,*args=line.split()
            a=list(map(int,args))
            if op=='goal':return hyp(look(a[0]))
            f=a if op=='v' else list(map(look,a))
            ids.append(atom(*f) if op=='R' else W.syntax(op,*f))
    cond,s=open_n(at(raw(R),X,k),3)
    t=apply(at(raw(lambda x,y:R(y,x)),X,k),*cond)
    stats('two orientations')
    def start(lh,lb,lm,data):
        def both0(lh1,lb1,lm1,data1):
            main=prove(Frame(data,B),Frame(data1,B1))
            proof=pack(data,data1,main)
            lim=[(h,k),(B,X),(m,suc(B)),(h1,k),(B1,X),(m1,suc(B1))]
            return put(some(lim,proof.f),list(zip([i for i,j in lim],[lh,lb,lm,lh1,lb1,lm1])),proof)
        return wrap_ex(t,[h1,B1,m1],both0)
    out=close([X,k],cond,wrap_ex(s,[h,B,m],start))
    if quick:print('proof skeleton complete',len(out.ctx))
    else:W.finish(out)


if __name__=='__main__':
    packed.install()
    main(Path(sys.argv[1]),sys.argv[2],len(sys.argv)>3)
