"""Relations between the old and new survivors in an ordered window."""
from schedule import *


class Changes:
    def __init__(self,a,bits,w,v,headroom):
        self.a,self.bits,self.w,self.v,self.room=a,bits,w,v,headroom
        self.C,self.s=a.s.b,a.s
        self.D,self.r,self.S,self.q=a.pitch,a.r,a.S,a.q
        assert w.pitch==a.pitch and v.n==mul(a.S,a.q)
        assert v.layout.r==a.r
        bits.use_binary()

    def pitch(self):
        a,w,r=self.a,self.w,self.r
        # The window has size S*q and its width is D+r.
        q,S=self.q,self.S
        p=V(2758)
        less=right(w.layout.shape,D.in_sum(self.D,r))
        located=a.powers.locate(w.w,w.n,w.top)
        high=rw(flip(w.layout.shape),lambda n:self.C.place(n,w.n),w.top)
        def found(_,place):
            eq=a.powers.times(self.D,p,r,q,w.n,place,a.f.top_q,high)
            same=combine(pa(12,q,S),eq,pa(12,p,q))
            pos=parts(a.f.top_q,[0,0])
            match=D.anti(cancel_times(pos,same_le(same)),cancel_times(pos,same_le(flip(same))))
            return rw(flip(match),lambda z:self.C.place(self.D,z),place)
        return check(a.top.f,get(law(located,self.D,less),p,found))

    def earlier_word(self,w,j,lj,x,y,order,i,small,s,word,back):
        # The i-th prescribed reading occupies [i*D,(i+1)*D).
        v=V(2709)
        lv=hyp(LT(v,self.D))
        pos=w.at(i,v)
        bound=self.C.adj(P.scale(self.D,D.discard(i,j,small)),w.at(i,self.D),mul(j,self.D))
        below=lt_le(D.add_l(mul(i,self.D),lv),bound)
        limit=self.C.adj(P.scale(self.D,weak_lt(lj)),mul(j,self.D),mul(self.a.J,self.D))
        fit=le_le(limit,le_le(D.in_sum(mul(self.a.J,self.D),w.w),self.room))
        inside=w.contains(j,pos)
        c=V(2759)
        def here(_,eq):return right(eq,D.in_sum(mul(j,self.D),c))
        away=prove_by_contra(inside,below,get(hyp(inside),c,here))
        same=use(inst(proj(order,1),pos,lt_le(below,fit)),away)
        hit=together(inst(word,v,lv),same if back else reverse(same))
        return intro_all([(v,self.D)],hit)

    def transfer(self,w,j,lj,x,y,order,i,small,t,h,before,back=False):
        a=self.a
        s=V(2760)
        target=a.prescribed(i,t,x if back else y,h)
        def move(ls,data):
            word,hit=split(data)
            copy0=self.earlier_word(w,j,lj,x,y,order,i,small,s,word,back)
            return give(target,s,ls,pair(copy0,hit))
        return get(before,s,move)

    def before(self):
        w,a=self.w,self.a
        j,t,x,y,z,h=vs(2761,6)
        lj,power,order=given([LT(j,a.J),a.scale(j,t),w.ordered(j,z,x,y)])
        i,p=vs(2711,2)
        li,lp,scale=given([LT(i,a.J),LT(p,t),a.scale(i,p)])
        earlier=a.earlier(i,j,p,t,scale,power,lp)
        def direction(b,back):
            old=hyp(a.kept(b,h,t))
            read0=use(many(old,(i,li),(p,lp)),scale)
            read1=self.transfer(w,j,lj,x,y,order,i,earlier,p,h,read0,back)
            result=intro_all([(i,a.J),(p,t)],intro(scale.f,read1))
            return intro(old.f,result)
        agree=pair(direction(x,False),direction(y,True))
        return close([j,t,x,y,z,h],[lj,power,order],agree)

    def placed(self):
        # In the second order both of the first two physical bands
        # are shifted by r when read as an integer.
        w,a,C=self.v,self.a,self.C
        j,x,y,s,d=vs(2767,5)
        v=V(2709)
        r,n=self.r,add(self.r,v)
        z=add(mul(s,self.q),d)
        ld,order,lv=given([LT(d,self.q),w.ordered(j,z,x,y),LT(v,self.D)])
        lt=lt_le(lv,right(w.layout.shape,D.in_sum(self.D,r)))
        ln=H(trans(pa(3,r,self.D),w.layout.shape),D.add_l(r,lv))
        first,middle,last=w.layout.pieces(v,n)
        def low(l):
            ok=pack(pa(5,v),l,D.in_sum(r,v),D.add_l(r,l),C.norm(add(v,r),add(n,W.Z)))
            return ors(ok,OR(middle,last))
        def high(le):
            ok=pack(le,lv,D.plus_l(r,le),ln,C.norm(add(v,twice(r)),add(n,r)))
            return ors(ors(ok,last),first,False)
        pos=decide(LT(v,r),low,high)
        index=w.index(z,v,n,ln,pos)
        placed=inst(proj(order,0),v,lt)
        self.bits.use_binary()
        shift=Append(C,self.q,r,a.f.top_q,self.bits,a.powers)
        seen=law(shift.lemma(w.n,w.w,w.top,self.s.bits),s,d,v,ld,ln)
        full=Places(C,w.n,w.w,w.top)
        short=Places(C,self.S,self.D,a.top)
        p=V(2772)
        fit=right(pa(12,self.q,self.S),D.factor(parts(a.f.top_q,[0,0]),self.S))
        def relabel(lp,body):
            pl=proj(body,0)
            wide=full.digits(self.s.bits,self.bits,s,p,v,lt_le(lp,fit),pl)
            narrow=short.digits(self.s.bits,self.bits,s,p,v,lp,pl)
            return together(wide,reverse(narrow))
        label=get(inst(short.factors(),v,lv),p,relabel)
        result=reverse(together(placed,together(index,together(seen,label))))
        entry=check(a.word(j,y,s),intro_all([(v,self.D)],result))
        return close([j,x,y,s,d],[ld,order],entry)

    def after(self):
        w,a=self.v,self.a
        j,t,x,y,s,d,h=vs(2773,7)
        T=mul(self.q,t)
        z=add(mul(s,self.q),d)
        lj,power,ls,ld=given([LT(j,a.J),a.scale(j,t),LT(s,self.S),LT(d,self.q)])
        order,old,hit=given([w.ordered(j,z,x,y),a.kept(x,h,t),a.section(t).reading(h,s)])
        here=law(self.placed(),j,x,y,s,d,ld,order)
        m,u,v,c=vs(2780,4)
        def next_place(_m,_u,_v,_c,data):
            _,first,last,_,grow,_=split(data,6)
            eq=trans(grow,lift(first_unique(u,t,first,power),lambda n:mul(self.q,n)))
            return rw(eq,lambda n:a.scale(suc(j),n),last)
        next0=wrap_ex(inst(a.levels,j,lj),[m,u,v,c],next_place)
        i,p=vs(2711,2)
        li,lp,scale=given([LT(i,a.J),LT(p,T),a.scale(i,p)])
        below=a.earlier(i,suc(j),p,T,scale,next0,lp)
        def previous(small):
            less=law(a.grows,i,j,p,t,small,scale,power)
            read0=use(many(old,(i,li),(p,less)),scale)
            return self.transfer(w,j,lj,x,y,order,i,small,p,h,read0)
        def current(equal):
            fixed=rw(equal,lambda n:a.scale(n,p),scale)
            same=first_unique(p,t,fixed,power)
            yes=give(a.prescribed(j,t,y,h),s,ls,pair(here,hit))
            other=rw(flip(same),lambda n:a.prescribed(j,n,y,h),yes)
            return rw(flip(equal),lambda n:a.prescribed(n,p,y,h),other)
        new=with_le(D.from_succ(i,j,below),previous,current)
        result=intro_all([(i,a.J),(p,T)],intro(scale.f,new))
        return close([j,t,x,y,s,d,h],[lj,power,ls,ld,order,old,hit],result)


def prove(C):
    a,args,gs=example(C,True)
    w,v=[Ordered(a.s,mul(a.S,a.q),post) for post in (False,True)]
    v.unique=v.layout.unique(False)
    room=hyp(LE(w.at(a.J,w.w),a.s.h))
    change=Changes(a,Bits(C),w,v,room)
    guards=[gs[0],*gs[2:],w.top,w.layout.shape,w.layout.small,room]
    proof=pair(change.before(),change.after())
    return close([*args,w.w],guards,cut(change.pitch(),proof))


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)
