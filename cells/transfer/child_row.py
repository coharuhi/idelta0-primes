"""Identify the size of a child row with the maximum attainable length."""
from occupied_cells import OccupiedCells,OccupiedSlots,Applied
from mask import Initial
from parent_row import Parent
from slots import only_first
from labels import Labels
from threshold import test
from short import *


class Footprint(Labels):
    """Count the image of an initial segment, in either direction."""
    def __init__(self,view,a,reverse):
        self.C,self.view,self.a,self.reverse=view.C,view,a,reverse
        u=V(7867)
        laws=self.C.sum('image of a matching prefix',[u],pa(15,self.C.below()),
                        self.indicator(W.Z,u),1)
        cols=self.C.family(laws)
        self.occ=lambda off,i:cols(i)

    def used(self,off,n,v):
        i=V(7868)
        pair0=self.view.match(self.a,v,i) if self.reverse else self.view.match(self.a,i,v)
        return Bex(i,n,pair0)


class Child(Parent):
    def __init__(self,f,y,b,t,M,s,col,base):
        super().__init__(f,y,b,t,M,s,col,base)
        self.pos=hyp(LT(W.Z,t))
        self.cell=OccupiedSlots(f,y,b,t,self.pos)

    def functional(self):
        k,h,v=vs(7869,3)
        same=chain(self.image(k,h),self.image(k,v),EQ(h,v))
        return every([(k,self.M),(h,self.cell.N),(v,self.cell.N)],same)

    def match(self,a,i,k):
        h=V(7872)
        tied=AND(self.cell.representative(a,i,h),self.image(k,h))
        return AND(self.hit.pred(k),Bex(h,self.cell.N,tied))

    def correspondence(self):
        a,i,k=vs(7873,3)
        edge=self.match(a,i,k)
        forward=Ball(i,a,Bex(k,self.M,edge))
        backward=Ball(k,self.M,IF(self.hit.pred(k),Bex(i,a,edge)))
        return Ball(a,self.cell.limit,IF(self.cell.best(a),AND(forward,backward)))

    def separate(self,a,fn,i,j,k,li,lj,lk,one,two):
        h,v=vs(7876,2)
        def first(lh,p):
            choice,marked=split(p)
            def second(lv,q):
                other,also=split(q)
                e=apply(many(fn,(k,lk),(h,lh),(v,lv)),marked,also)
                y=rw(e,lambda u:self.cell.representative(a,i,u),choice)
                return self.cell.disjoint(a,i,j,v,li,lj,y,other)
            return get(proj(two,1),v,second)
        return get(proj(one,1),h,first)

    def unique(self,a,inj,i,k,v,lk,lv,one,two):
        h,g=vs(7876,2)
        def first(lh,p):
            choice,marked=split(p)
            def second(lg,q):
                other,also=split(q)
                eq=only_first(h,g,choice,other)
                moved=rw(eq,lambda z:self.image(k,z),marked)
                return apply(many(inj,(k,lk),(v,lv),(g,lg)),moved,also)
            return get(proj(two,1),g,second)
        return get(proj(one,1),h,first)

    def lower(self,a,final,lm,forward,fn):
        i,k,j=vs(7878,3)
        marks=Footprint(self,a,False)
        li=hyp(LT(i,a))
        slot=Bex(k,self.M,AND(self.match(a,i,k),-marks.used(W.Z,i,k)))
        def witness(lk,one):
            old=hyp(marks.used(W.Z,i,k))
            def before(lj,two):
                eq=self.separate(a,fn,i,j,k,li,lt_trans(lj,li),lk,one,two)
                return L(flip(eq),lj)
            impossible=get(old,j,before)
            fresh=prove_by_contra(old.f,impossible,pa(15,i))
            return give(slot,k,lk,pair(one,fresh))
        supply=intro_all([(i,a)],get(inst(forward,i,li),k,witness))
        start=marks.lower(W.Z,self.M,lm,a,supply)
        used=marks.indicator(W.Z,a)
        def local(t,lt,done):
            def yes(p):
                assigned=get(p,i,lambda _,edge:proj(edge,0))
                return done([used.value(t,p),self.hit.value(t,assigned)],pa(15,W.O))
            def no(p):
                return self.hit.pick(t,lambda u:done([used.value(t,p),u],pa(5,u[0])))
            return decide(used.pred(t),yes,no)
        col=marks.occ(W.Z,a)
        le=linear(self.C,self.M,[Initial(col,lm),self.col],lambda x,y:(x,y),local)
        return read([(col,self.M,V(7881))],lambda u:le_le(take(start,u),take(le,u,final)))

    def upper(self,a,la,final,backward,inj):
        k,i,v=vs(7882,3)
        marks=Footprint(self,a,True)
        lk,hit=given([LT(k,self.M),self.hit.pred(k)])
        slot=Bex(i,a,AND(self.match(a,i,k),-marks.used(W.Z,k,i)))
        def witness(li,one):
            old=hyp(marks.used(W.Z,k,i))
            def before(lv,two):
                same=self.unique(a,inj,i,k,v,lk,lt_trans(lv,lk),one,two)
                return L(flip(same),lv)
            impossible=get(old,v,before)
            fresh=prove_by_contra(old.f,impossible,pa(15,k))
            return give(slot,i,li,pair(one,fresh))
        supply=get(use(inst(backward,k,lk),hit),i,witness)
        labels=intro_all([(k,self.M)],intro(hit.f,supply))
        return take(marks.bound(W.Z,a,la,self.M,self.col,self.hit,labels),final)

    def transfer_child(self,lm,lk):
        a,d,v=vs(7885,3)
        local=self.cell
        final=self.col.given(self.M,v)
        fn,inj,both=given([self.functional(),self.injective(),self.correspondence()])
        digits=local.digits()
        def maximum(la,best):
            size=D.from_succ(a,local.K,la)
            forward,back=split(use(inst(both,a,la),best))
            low=self.lower(a,final,lm,forward,fn)
            high=self.upper(a,le_le(size,lk),final,back,inj)
            eq=D.anti(low,high)
            test0=proj(at(use(inst(digits,a,la),best),d),0)
            accepts=use(test0,hyp(local.passes(d)))
            moved=rw(eq,lambda u:test(local.K,u,d),accepts)
            rule=gen(d,intro(local.passes(d),moved))
            return pack(le_le(high,size),rule)
        result=get(local.maximum(),a,maximum)
        return close([],[self.pos,fn,inj,both],claim([final],result))


def prove(C):
    K,A,base=vs(7698,3)
    y,b,t=vs(7835,3)
    M,address=vs(7769,2)
    f=OccupiedCells(C,K,A,base)
    f.prepare()
    s=V(7866)
    lm,lk=given([LE(M,C.below()),LE(K,C.below())])
    rows=C.sum('child incidence row',[s],lm,Indicator(C,lambda k:C.edge(s,k)))
    view=Child(f,y,b,t,M,s,C.family(rows)(s),address)
    result=view.transfer_child(lm,lk)
    return close([K,A,base,*f.args(),y,b,t,M,address],[lm,lk],pack(f.laws,rows,gen(s,result)))


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)
