"""Turn hits in a row of the incidence table into a passing parent cell."""
from occupied_cells import OccupiedCells,OccupiedSlots,Selected,Family,Roots,Applied
from colour_count import rank_hit
from threshold import test
from short import *


class Hits(Family):
    """Use the first l hits in one row. Slot i takes a hole at a hit with
    exactly i predecessors. The graph of this rank is a short prefix sum.
    """
    def __init__(self,view,l):
        self.view=view
        super().__init__(view.cell,l,None)

    def mark(self,i,h):
        r=self.view
        k=V(7850)
        data=conj(LT(i,r.C.B),r.col.graph(k,i),r.hit.pred(k),r.image(k,h))
        return AND(self.cell.member(h),Bex(k,r.M,data))

    def supply(self,final,limit,here):
        r=self.view
        i,h,k=V(7781),V(7852),V(7853)
        li=hyp(LT(i,self.l))
        e=rank_hit(r.C,r.col,r.hit,r.M,i,final,lt_le(li,limit))
        def point(lk,data):
            small,prefix,hit=split(data,3)
            def witness(lh,both):
                image,inside=split(both)
                target=self.mark(i,h)
                record=give(-W.expr[-target][2],k,lk,pack(small,prefix,hit,image))
                body=pair(inside,record)
                x=V(7780)
                return give(Bex(x,r.cell.N,self.mark(i,x)),h,lh,body)
            return get(use(inst(here,k,lk),hit),h,witness)
        value=get(e,k,point)
        return check(self.total.f,intro_all([(i,self.l)],value))

    def distinct(self,injective):
        r=self.view
        i,j,h=vs(7781,3)
        k,v=vs(7854,2)
        lh=hyp(LT(h,r.cell.N))
        one,two=given([self.chosen(i,h),self.chosen(j,h)])
        def first(lk,p):
            li,x,_,image=split(p,4)
            def second(lv,q):
                lj,y,_,other=split(q,4)
                same=apply(many(injective,(k,lk),(v,lv),(h,lh)),image,other)
                moved=rw(same,lambda z:r.col.graph(z,i),x)
                return r.col.same(v,(i,li,moved),(j,lj,y))
            return get(proj(proj(two,0),1),v,second)
        result=get(proj(proj(one,0),1),k,first)
        law0=intro_all([(i,self.l),(j,self.l),(h,r.cell.N)],intros([one.f,two.f],result))
        return check(self.disjoint.f,law0)


class Parent:
    def __init__(self,f,y,b,t,M,s,col,base):
        self.C,self.M,self.col,self.base=f.C,M,col,base
        self.above=hyp(LT(W.O,t))
        self.cell=OccupiedSlots(f,y,b,t,lt_trans(pa(6),self.above))
        self.hit=Indicator(f.C,lambda k:f.C.edge(s,k))

    def image(self,k,h):return R(add(self.base,k),h)

    def cover(self):
        k,h=vs(7856,2)
        there=AND(self.image(k,h),self.cell.member(h))
        return Ball(k,self.M,IF(self.hit.pred(k),Bex(h,self.cell.N,there)))

    def injective(self):
        k,v,h=vs(7858,3)
        unique=chain(self.image(k,h),self.image(v,h),EQ(k,v))
        return every([(k,self.M),(v,self.M),(h,self.cell.N)],unique)

    def fill(self,F,kh,degree,defined,separate,final,here,injective):
        a=final[0]
        l=V(7861)
        lk,limit=given([LE(l,self.cell.K),LE(l,a)])
        f=self.cell.cell
        y,b,t=self.cell.y,self.cell.b,self.cell.t
        family=Hits(self,l)
        sel=Selected(self.C,F,f.palette,family,f.ranks(y,b,t),level=1)
        proof=self.cell.fill(sel,le_le(lk,kh),degree,separate,defined,self.above)
        ready=family.supply(final,limit,here)
        different=family.distinct(injective)
        return close([l],[lk,limit],cut(ready,cut(different,proof)))

    def transfer(self,F,kh,degree,defined,separate):
        d,a,r,s=vs(7862,4)
        local=self.cell
        K=local.K
        final=self.col.given(self.M,a)
        here,injective=given([self.cover(),self.injective()])
        lengths=self.fill(F,kh,degree,defined,separate,final,here,injective)
        accepts=test(K,a,d)
        def witness(lr,p):
            low,size=split(p)
            def use_length(l,lk,la,enough):
                def chosen(ls,full):
                    return put(local.passes(d),[(r,lr),(l,under(lk)),(s,ls)],pack(low,enough,full))
                return get(law(lengths,l,lk,la),s,chosen)
            def small(le):return use_length(a,le,pa(15,a),size)
            def large(gt):return use_length(K,pa(15,K),weak_lt(gt),D.in_sum(K,r))
            return decide(LE(a,K),small,large)
        done=get(hyp(accepts),r,witness)
        return close([],[self.above,here,injective],claim([final],gen(d,intro(accepts,done))))


def prove(C):
    K,A,base=vs(7698,3)
    y,b,t=vs(7835,3)
    C.codes,d,r,M,address=vs(7766,5)
    F=Roots(C,d,r)
    f=OccupiedCells(C,K,A,base)
    f.prepare()
    s=V(7866)
    lm,kh,degree=given([LE(M,C.below()),LE(K,C.H),LE(d,C.H)])
    rows=C.sum('parent incidence row',[s],lm,Indicator(C,lambda k:C.edge(s,k)))
    view=Parent(f,y,b,t,M,s,C.family(rows)(s),address)
    defined,separate=given([f.palette.defined(),f.palette.separation(F)])
    passes=view.transfer(F,kh,degree,defined,separate)
    assumptions=[kh,degree,F.empty,F.factor,defined,separate]
    args=[K,A,base,*f.args(),y,b,t,C.codes,d,r,M,address,F.degree,F.zeros]
    return close(args,[lm],pack(f.laws,rows,close([s],assumptions,passes)))


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)
