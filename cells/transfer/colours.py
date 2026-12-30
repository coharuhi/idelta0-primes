"""One evaluation point distinguishes a bounded family of members.
A colour and the member in each input row are made unique by minima.
"""
from avoid import Avoid
from slots import only_first
from minimum import least
from short import *


class Palette:
    def __init__(self,C,N,base):
        self.C,self.N,self.base=C,N,base
        self.p=sq(sq(C.H))

    def raw(self,s,h,z):return R(add(self.base,add(mul(h,self.p),s)),z)

    def paint(self,s,h,z):
        v=V(7772)
        return AND(self.raw(s,h,z),-Bex(v,z,self.raw(s,h,v)))

    def defined(self):
        s,h,v=vs(7773,2)+[V(7772)]
        return every([(h,self.N),(s,self.p)],Bex(v,self.p,self.raw(s,h,v)))

    def collision(self,s,h,k,z):return AND(self.paint(s,h,z),self.paint(s,k,z))

    def exception(self,F,h,k):
        f,s,z=vs(7775,3)
        at_point=every([(s,self.p),(z,self.p)],IF(self.collision(s,h,k,z),F.zero(f,s)))
        return Bex(f,F.U,AND(F.at_degree(f,F.d),at_point))

    def separation(self,F):
        h,k=vs(7778,2)
        return every([(h,self.N),(k,self.N)],IF(-EQ(h,k),self.exception(F,h,k)))

    def witness(self,total,s,ls,h,lh,z,fn):
        raw=many(total,(h,lh),(s,ls))
        return least(raw,z,lambda lz,p,no:fn(lz,pair(p,no)))


class Family:
    """Arbitrary rows. Only selected holes must belong to the cell."""
    def __init__(self,cell,l,base):
        self.cell,self.l,self.base=cell,l,base
        self.N=cell.N
        self.total,self.disjoint=self.conditions()

    def mark(self,i,h):return AND(self.cell.member(h),R(add(self.base,i),h))

    def chosen(self,i,h):
        v=V(7780)
        return AND(self.mark(i,h),-Bex(v,h,self.mark(i,v)))

    def conditions(self):
        i,j,h=vs(7781,3)
        v=V(7780)
        total=Ball(i,self.l,Bex(v,self.N,self.mark(i,v)))
        same=chain(self.chosen(i,h),self.chosen(j,h),EQ(i,j))
        return given([total,every([(i,self.l),(j,self.l),(h,self.N)],same)])

    def choose(self,i,li,h,fn):
        return least(inst(self.total,i,li),h,lambda lh,p,q:fn(lh,pair(p,q)))

    def inside(self,i,h,li,lh,input0):return proj(proj(input0,0),0)

    def unique(self,i,h,k,li,lh,lk,one,two):return only_first(h,k,one,two)

    def different(self,i,j,h,k,li,lj,lh,lk,one,two):
        # li is i<j. This operation is needed only for a pair in that order.
        e=hyp(EQ(h,k))
        also=rw(e,lambda v:self.chosen(i,v),one)
        same=many(self.disjoint,(i,lt_trans(li,lj)),(j,lj),(k,lk))
        eq=apply(same,also,two)
        return prove_by_contra(e.f,H(flip(eq),li),pa(15,i))


class Distinguish(Avoid):
    def __init__(self,C,F,palette,family,level=0):
        super().__init__(C,F,family.l,None,level)
        self.palette,self.family=palette,family

    def bad(self,i,j,s):
        h,k,z=vs(7784,3)
        fam=self.family
        data=conj(fam.chosen(i,h),fam.chosen(j,k),self.palette.collision(s,h,k,z))
        return some([(h,fam.N),(k,fam.N),(z,self.p)],data)

    def pair_cover(self,separate):
        i,j=vs(7760,2)
        h,k,x,y,z,f=vs(7789,6)
        s=V(7759)
        fam=self.family
        F=self.F
        palette=self.palette
        lj,li=given([LT(j,self.l),LT(i,j)])
        first=lt_trans(li,lj)
        def pair_of_holes(lh,one,lk,two):
            ne=fam.different(i,j,h,k,li,lj,lh,lk,one,two)
            ex=use(many(separate,(h,lh),(k,lk)),ne)
            def polynomial(lf,data):
                degree,agreement=split(data)
                ls=hyp(LT(s,self.p))
                bad=hyp(self.bad(i,j,s))
                def common(lx,ly,lz,info):
                    a,b,overlap=split(info,3)
                    left0=fam.unique(i,x,h,first,lx,lh,a,one)
                    right0=fam.unique(j,y,k,lj,ly,lk,b,two)
                    move=rw(left0,lambda v:palette.collision(s,v,y,z),overlap)
                    clash=rw(right0,lambda v:palette.collision(s,h,v,z),move)
                    return use(many(agreement,(s,ls),(z,lz)),clash)
                root=wrap_ex(bad,[x,y,z],common)
                law0=intro_all([(s,self.p)],intro(bad.f,root))
                return give(self.root_cover(i,j),f,lf,pair(degree,law0))
            return get(ex,f,polynomial)
        result=fam.choose(i,first,h,lambda lh,one:fam.choose(j,lj,k,
                           lambda lk,two:pair_of_holes(lh,one,lk,two)))
        return check(self.condition(),intro_all([(j,self.l),(i,j)],result))

    def point(self,short,degree,separate):
        return self.choose(short,degree,self.pair_cover(separate))
