"""The quadratic seed design of Section 4 in primitive arithmetic.
Extract its three digits, check the width and locate two slots covering
all contacts of distinct rows. No hypothesis on polynomial roots is used.
"""
from short import *


def gaps(norm):
    x,y,a,u=vs(121,4)
    def value(t):return Bex(a,t,EQ(t,add(x,suc(a))))
    def inv(t):return IF(LT(x,t),value(t))
    base=intro(LT(x,W.Z),absurd(hyp(LT(x,W.Z)),pa(5,x),value(W.Z)))
    cond=hyp(LT(x,suc(y)))
    def have(lu,e):
        eq=trans(lift(e,suc),norm(suc(add(x,suc(u))),add(x,suc(suc(u)))))
        return give(value(suc(y)),suc(u),add_lt(lu,W.O),eq)
    past=get(use(hyp(inv(y)),hyp(LT(x,y))),u,have)
    eq=trans(lift(flip(hyp(EQ(x,y))),suc),norm(suc(x),add(x,suc(W.Z))))
    end=give(value(suc(y)),W.Z,at(D.zgt,y),eq)
    return gen(x,induction(y,inv(y),base,intro(cond.f,cases(use(at(D.last,x,y),cond),past,end))))


def difference(norm,derive):
    x,y,a,b,u=vs(125,5)
    rule=gaps(norm)
    def line(x,y):return add(mul(x,a),mul(y,b))
    eq=hyp(EQ(line(x,y),line(y,x)))
    ne=hyp(-EQ(x,y))
    def solve(x,y,lt,e):
        def step(lu,delta):
            f=lift(delta,lambda t:line(x,t))
            h=combine(flip(f),e,lift(delta,lambda t:line(t,x)))
            pos=at(D.zgt,u)
            def le(a,b,p):
                cmp=derive(mul(suc(u),a),mul(suc(u),b),same_le(p))
                return cancel_times(pos,cmp)
            return D.anti(le(a,b,flip(h)),le(b,a,h))
        return get(use(at(rule,x,y),lt),u,step)
    result=tri(x,y,lambda lt:solve(x,y,lt,eq),lambda e:absurd(e,ne,EQ(a,b)),lambda lt:solve(y,x,lt,flip(eq)))
    return close([x,y,a,b],[ne,eq],result)


def evaluate(A,x):
    a,b,c=A
    return add(a,mul(x,add(b,mul(x,c))))


def index(A,d):return evaluate(A,d)


def three_points(norm,derive):
    A=vs(130,3)
    B=vs(133,3)
    x,y,z,d=vs(136,4)
    ax,bx,cx=A
    ay,by,cy=B
    def equal(t):return EQ(evaluate(A,t),evaluate(B,t))
    at_x,at_y,at_z=given([equal(x),equal(y),equal(z)])
    xy,xz,yz=given([-EQ(x,y),-EQ(x,z),-EQ(y,z)])
    rule=difference(norm,derive)
    def compare(x,y,a,b,ne,p,q):
        one=add(mul(x,a),mul(y,b))
        two=add(mul(y,a),mul(x,b))
        le=derive(one,two,same_le(p),same_le(flip(q)))
        ge=derive(two,one,same_le(q),same_le(flip(p)))
        return apply(at(rule,x,y,a,b),ne,D.anti(le,ge))
    def slope(a,b):return add(a,mul(b,cx))
    def secant(t,ne,e):
        v=add(x,t)
        return compare(x,t,slope(bx,v),add(by,mul(v,cy)),ne,at_x,e)
    m,n=secant(y,xy,at_y),secant(z,xz,at_z)
    i,j=add(x,y),add(x,z)
    same=hyp(EQ(i,j))
    diff=prove_by_contra(same.f,cancel_left(same,y,z),yz)
    c=compare(i,j,cx,cy,diff,m,n)
    def cancel(u,v,p,e,t):
        same=trans(p,lift(flip(e),lambda w:add(v,mul(t,w))))
        r=W.expr[D.data(same)[0]][2]
        return cancel_left(combine(pa(3,r,u),same,pa(3,v,r)),u,v)
    b=cancel(bx,by,m,c,i)
    slope0=combine(lift(c,lambda w:add(bx,mul(x,w))),lift(b,lambda w:add(w,mul(x,cy))))
    a=cancel(ax,ay,at_x,slope0,x)
    result=combine(lift(a,lambda w:evaluate([w,bx,cx],d)),
                   lift(b,lambda w:evaluate([ay,w,cx],d)),
                   lift(c,lambda w:evaluate([ay,by,w],d)))
    return close([*A,*B,d,x,y,z],[at_x,at_y,at_z,xy,xz,yz],result)


def cover(A,B,d,w,pw,distinct,three):
    a,b,u,v,t=vs(140,5)
    def hit(x):return EQ(evaluate(A,x),evaluate(B,x))
    def all0(r,s):return Ball(t,w,IF(hit(t),OR(EQ(t,r),EQ(t,s))))
    goal=some([(a,w),(b,w)],all0(a,b))
    found=Bex(a,w,hit(a))
    ht=hyp(hit(t))
    def done(r,s,lr,ls,body):
        return put(goal,[(r,lr),(s,ls)],intro_all([(t,w)],intro(ht.f,body)))
    lt=hyp(LT(t,w))
    def none(no):
        clash=give(found,t,lt,ht)
        body=absurd(clash,no,OR(EQ(t,W.Z),EQ(t,W.Z)))
        return done(W.Z,W.Z,pw,pw,body)
    def first(lu,p):
        another=Bex(b,w,AND(hit(b),-EQ(u,b)))
        def only(no):
            same=hyp(-EQ(u,t))
            clash=give(another,t,lt,pair(ht,same))
            eq=flip(prove_by_contra(same.f,clash,no))
            return done(u,u,lu,lu,ors(eq,eq.f))
        def second(lv,more):
            q,ne=split(more)
            def side(x):
                return prove_by_contra(EQ(x,t),flip(hyp(EQ(x,t))),hyp(-EQ(t,x)))
            same=apply(at(three,*A,*B,d,u,v,t),p,q,ht,ne,side(u),side(v))
            alt=prove_by_contra(-EQ(t,v),same,distinct)
            either=decide(EQ(t,u),lambda e:ors(e,EQ(t,v)),lambda _:ors(alt,EQ(t,u),False))
            return done(u,v,lu,lv,either)
        return decide(another,lambda yes:get(yes,v,second),only)
    return decide(found,lambda yes:get(yes,u,first),none)


def prove(path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    norm,adj,derive=setup_normal()
    d,w=vs(145,2)
    A,B=vs(147,3),vs(150,3)
    u=V(153)
    pd,pw=given([LT(W.Z,d),LT(W.Z,w)])
    def inputs(T):return given([LT(t,d) for t in T])
    la,lb,lc=inputs(A)
    lu=hyp(LT(u,w))
    a,b,c=A
    top=D.discard(u,w,lu)
    # a+u(b+uc) < d(1+u+u^2) <= d(1+u)^2 <= dw^2.
    margin=mul(d,sq(w))
    e=evaluate(A,u)
    cap=derive(suc(e),margin,D.discard(a,d,la),P.scale(u,weak_lt(lb)),
               P.scale(sq(u),weak_lt(lc)),P.scale(d,mul_le(top,top)),pa(5,mul(d,u)))
    width=close([*A,u],[la,lb,lc,lu],lt_le(next_gt(e),cap))
    three=three_points(norm,derive)
    ne=hyp(-EQ(index(A,d),index(B,d)))
    touch=close([*A,*B],[ne],cover(A,B,d,w,pw,ne,three))
    i,j=vs(154,2)
    small=hyp(LT(i,mul(d,sq(d))))
    goal=some([(a,d),(b,d),(c,d)],EQ(i,index(A,d)))
    def digits(lj,la,eq):
        def rest(lc,lb,other):
            answer=combine(eq,pa(3,mul(d,j),a),lift(trans(other,pa(3,mul(d,c),b)),lambda v:add(a,mul(d,v))))
            h=le_lt(right(flip(eq),D.in_sum(mul(d,j),a)),small)
            lower=right(flip(other),D.in_sum(mul(d,c),b))
            bad=hyp(LE(d,c))
            ge=le_le(P.scale(d,bad),lower)
            impossible=le_lt(P.scale(d,ge),h)
            good=prove_by_contra(bad.f,impossible,pa(15,mul(d,sq(d))))
            return put(goal,[(a,la),(b,lb),(c,good)],answer)
        return wrap_ex(at(use(at(D.div,d),pd),j),[c,b],rest)
    split0=wrap_ex(at(use(at(D.div,d),pd),i),[j,a],digits)
    ready=close([i],[small],split0)
    finish(close([d,w],[pd,pw],pack(ready,width,touch)))


if __name__=='__main__':prove(sys.argv[1])
