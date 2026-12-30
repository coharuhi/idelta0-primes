"""Changing a word without changing the earlier survivors preserves a test."""
from occupied_cells import *
from row_pair import iff,reverse


class Stable:
    def __init__(self,f,x,y,b,t):
        self.f,self.x,self.y,self.b,self.t=f,x,y,b,t
        self.C,self.N,self.p=f.C,f.N,f.palette.p
        self.first,self.second=[f.ranks(w,b,t) for w in (x,y)]

    def agrees(self):
        h=V(8095)
        sel=self.f.select
        return Ball(h,self.N,iff(sel.kept(self.x,h,self.t),sel.kept(self.y,h,self.t)))

    def colors(self,agree,s,z):
        h=V(8096)
        def move(a,b,k):
            old=a.occupied(s,z)
            def witness(lh,data):
                member,paint=split(data)
                alive,here=split(member)
                kept=use(proj(inst(agree,h,lh),k),alive)
                return give(b.occupied(s,z),h,lh,pair(pair(kept,here),paint))
            return intro(old,get(hyp(old),h,witness))
        return pair(move(self.first,self.second,0),move(self.second,self.first,1))

    def counts(self,agree):
        s,z,t,u,v=vs(8097,5)
        A,B=self.first.col(s),self.second.col(s)
        a,b=self.first.bit(s),self.second.bit(s)
        lz=hyp(LT(z,self.p))
        def start(xs):return trans(A.zero(xs[0]),flip(B.zero(xs[1])))
        def move(lt,prev,old,now):
            yes,no=split(self.colors(agree,s,t))
            def step(pr):
                if pr.f==a.pred(t):other=use(yes,pr)
                else:other=prove_by_contra(b.pred(t),use(no,hyp(b.pred(t))),pr)
                left0=A.step(t,lt_trans(lt,lz),now[0],old[0],a.value(t,pr))
                right0=B.step(t,lt_trans(lt,lz),now[1],old[1],b.value(t,other))
                val=W.O if pr.f==a.pred(t) else W.Z
                return combine(left0,lift(prev,lambda x:add(x,val)),flip(right0))
            return decide(a.pred(t),step,step)
        rows=lambda i:[(A,i),(B,i)]
        result=induct(z,t,8102,rows,lambda i,x,y:EQ(x,y),start,move)
        return gen(s,intro_all([(z,self.p)],result))

    def tag(self,counts,s,i,h):
        z,v=vs(8106,2)
        def move(a,b,swap):
            old=a.tag(s,i,h)
            small,point=split(hyp(old))
            target=b.tag(s,i,h)
            def at_color(lz,data):
                paint,rank=split(data)
                def got(U):
                    V0=(i,small,rank)
                    rule=inst(at(counts,s),z,lz)
                    eq=take(rule,U,V0) if swap else flip(take(rule,V0,U))
                    graph=rw(eq,lambda x:b.col(s).graph(z,x),U[2])
                    return pair(small,give(-W.expr[-target][2],z,lz,pair(paint,graph)))
                return read([(b.col(s),z,v)],got)
            return intro(old,get(point,z,at_color))
        return pair(move(self.first,self.second,False),move(self.second,self.first,True))

    def transfer(self):
        r,l,s=vs(8108,3)
        i,h,j=vs(7686,2)+[V(7682)]
        d=V(8111)
        f,x,y,b,t=self.f,self.x,self.y,self.b,self.t
        agree=hyp(self.agrees())
        counts=self.counts(agree)
        old=f.passes(y,b,t,d)
        target=f.passes(x,b,t,d)
        def earned(lr,ll,ls,data):
            low,size,full=split(data,3)
            li=hyp(LT(i,l))
            def filled(lh,point):
                alive,here,unit,later=split(point,4)
                same=use(proj(inst(agree,h,lh),1),alive)
                large=hyp(LT(W.O,t))
                tag,unused=split(use(later,large))
                marked=use(proj(self.tag(counts,s,i,h),1),tag)
                before=Bex(j,i,self.first.tag(s,j,h))
                def earlier(lj,hit):
                    other=use(proj(self.tag(counts,s,j,h),0),hit)
                    return give(-unused.f,j,lj,other)
                free=prove_by_contra(before,get(hyp(before),j,earlier),unused)
                advanced=intro(large.f,pair(marked,free))
                slot=pack(same,here,unit,advanced)
                return give(Bex(h,self.N,f.slot(x,b,t,s,i,h)),h,lh,slot)
            filled0=intro_all([(i,l)],get(inst(full,i,li),h,filled))
            return put(target,[(r,lr),(l,ll),(s,ls)],pack(low,size,filled0))
        result=wrap_ex(hyp(old),[r,l,s],earned)
        return close([x,y,b,t,d],[agree,old],result)


def prove(C):
    K,A,base=vs(7698,3)
    f=OccupiedCells(C,K,A,base)
    f.prepare()
    result=Stable(f,*vs(8112,4)).transfer()
    return gens([K,A,base,*f.args()],pair(f.laws,result))


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)
