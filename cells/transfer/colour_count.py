"""Occupancy ranks and bounded choices in one cell. The length of a count
is the number of colours, independently of the size of the hole interval.
"""
from colours import Distinguish
from slots import only_first
from labels import Labels
from short import *


def rank_hit(C,col,indicator,n,i,final,below):
    """If the final reading exceeds i, a hit starts at prefix value i."""
    u,z=vs(7803,2)
    target=Bex(z,n,conj(LT(i,C.B),col.graph(z,i),indicator.pred(z)))
    missing=hyp(-target)
    def start(xs):
        return left(flip(col.zero(xs[0])),pa(5,i))
    def advance(lu,prev,old,now):
        X,Y=old[0],now[0]
        a,la,g=X
        def yes(p):
            eq=col.step(u,lu,Y,X,indicator.value(u,p))
            def equal(e):
                small=rw(e,lambda v:LT(v,C.B),la)
                rank=rw(e,lambda v:col.graph(u,v),g)
                found=give(target,u,lu,pack(small,rank,p))
                return absurd(found,missing,LE(suc(a),i))
            result=with_le(prev,lambda less:D.discard(a,i,less),equal)
            return left(flip(eq),result)
        def no(p):
            eq=col.step(u,lu,Y,X,indicator.value(u,p))
            return left(flip(trans(eq,pa(1,a))),prev)
        return decide(indicator.pred(u),yes,no)
    bound=fold(n,u,7805,lambda t:[(col,t)],lambda t,x:(x,i),start,advance)
    return prove_by_contra(missing.f,below,take(bound,final))


class Ranked:
    """The count column may be supplied by a family parameterized by
    word, block and scale. The displayed cell is fixed while it is used.
    """
    def __init__(self,C,palette,cell,col=None,level=0):
        self.C,self.palette,self.cell=C,palette,cell
        self.p,self.N=palette.p,palette.N
        if col is None:
            s=V(7807)
            lp=le_le(D.factor(C.high[2],self.p),D.factor(C.high[2],sq(self.p)))
            self.laws=C.sum('occupied colours of the whole cell',[s],lp,self.bit(s),level)
            col=C.family(self.laws)
        self.col=col

    def occupied(self,s,z):
        h=V(7808)
        return Bex(h,self.N,AND(self.cell.member(h),self.palette.paint(s,h,z)))

    def bit(self,s):return Indicator(self.C,lambda z:self.occupied(s,z))

    def tag(self,s,i,h):
        z=V(7809)
        data=AND(self.palette.paint(s,h,z),self.col(s).graph(z,i))
        return AND(LT(i,self.C.B),Bex(z,self.p,data))

    def unique(self,s,i,j,h,first,second):
        z,v=vs(7810,2)
        li,x=split(first)
        lj,y=split(second)
        def compare(lz,data,lv,other):
            a,r=split(data)
            b,t=split(other)
            eq=only_first(z,v,a,b)
            rank=rw(eq,lambda u:self.col(s).graph(u,i),r)
            return self.col(s).same(v,(i,li,rank),(j,lj,t))
        return get(x,z,lambda lz,p:get(y,v,lambda lv,q:compare(lz,p,lv,q)))

    def find(self,s,i,final,below,fn):
        """Pass the selected member, mark, and absence of an earlier mark."""
        z,h,j=vs(7812,3)
        hit=rank_hit(self.C,self.col(s),self.bit(s),self.p,i,final,below)
        def occupied(lz,data):
            small,rank,found=split(data,3)
            def got(lh,member):
                inside,colour=split(member)
                goal=self.tag(s,i,h)
                witness=give(-W.expr[-goal][2],z,lz,pair(colour,rank))
                marked=check(goal,pair(small,witness))
                def fresh(k):
                    old=Bex(k,i,self.tag(s,k,h))
                    def previous(lj,also):
                        eq=self.unique(s,j,i,h,also,marked)
                        return L(eq,lj)
                    bad=get(hyp(old),j,previous)
                    return prove_by_contra(old,bad,pa(15,i))
                return fn(h,lh,inside,marked,fresh)
            return get(found,h,got)
        return get(hit,z,occupied)


class Selected(Labels):
    """Count the colours from a proposed family separately from the cell."""
    def __init__(self,C,F,palette,family,ranked,level=0):
        self.C,self.F,self.palette,self.family=C,F,palette,family
        self.p,self.N,self.ranked=palette.p,palette.N,ranked
        self.events=Distinguish(C,F,palette,family,level)
        s,a=vs(7815,2)
        self.occ=C.family(C.sum('occupied colours in a proposed selection',
                               [s,a],F.lp,self.indicator(s,a),level))

    def source(self,s,i,z):
        h=V(7817)
        return Bex(h,self.N,AND(self.family.chosen(i,h),self.palette.paint(s,h,z)))

    def used(self,s,a,z):
        i=V(7818)
        return Bex(i,a,self.source(s,i,z))

    def dominates(self,s):
        family=self.family
        l=family.l
        picked,all0=self.indicator(s,l),self.ranked.bit(s)
        a,b=self.occ(s,l),self.ranked.col(s)
        def local(z,lz,done):
            def compare(X,Y):
                def positive(pr):
                    i,h=vs(7819,2)
                    def member(li,record):
                        def in_cell(lh,data):
                            input0,colour=split(data)
                            ok=family.inside(i,h,li,lh,input0)
                            return give(all0.pred(z),h,lh,pair(ok,colour))
                        return get(record,h,in_cell)
                    yes=get(pr,i,member)
                    return same_le(trans(use(proj(X[2],0),pr),flip(use(proj(Y[2],0),yes))))
                def negative(no):
                    return left(flip(use(proj(X[2],1),no)),pa(5,Y[0]))
                return done([X,Y],decide(picked.pred(z),positive,negative))
            return picked.pick(z,lambda X:all0.pick(z,lambda Y:compare(X,Y)))
        return linear(self.C,self.p,[a,b],lambda x,y:(x,y),local)

    def fresh(self,s,ls,clear,defined):
        fam=self.family
        i,j,h,k,z=vs(7821,5)
        li=hyp(LT(i,fam.l))
        target=Bex(z,self.p,AND(self.source(s,i,z),-self.used(s,i,z)))
        def member(lh,hit):
            def painted(lz,colour):
                own=give(self.source(s,i,z),h,lh,pair(hit,colour))
                earlier=self.used(s,i,z)
                def same(lj,record):
                    def other(lk,body):
                        was,shade=split(body)
                        clash=pack(was,hit,pair(shade,colour))
                        event=self.events.bad(j,i,s)
                        pair0=put(event,[(k,lk),(h,lh),(z,lz)],clash)
                        some_i=-W.expr[-W.expr[-clear.f][2]][2]
                        part=W.sub(some_i,V(7771),i)
                        return give(-clear.f,i,li,give(part,j,lj,pair0))
                    return get(record,k,other)
                bad=get(hyp(earlier),j,same)
                absent=prove_by_contra(earlier,bad,clear)
                return give(target,z,lz,pair(own,absent))
            return self.palette.witness(defined,s,ls,h,lh,z,painted)
        return intro_all([(i,fam.l)],fam.choose(i,li,h,member))

    def enough(self,s,ls,clear,defined):
        l=self.family.l
        slots=self.fresh(s,ls,clear,defined)
        least_count=self.lower(s,self.p,pa(15,self.p),l,slots)
        compare=self.dominates(s)
        x,y=vs(7826,2)
        whole=self.ranked.col(s).given(self.p,y)
        def finish0(X):
            return le_le(take(least_count,X),take(compare,X,whole))
        return claim([whole],read([(self.occ(s,l),self.p,x)],finish0))

    def witness(self,short,degree,separate,defined,fn):
        point=self.events.point(short,degree,separate)
        s,v=vs(7828,2)
        def safe(ls,clear):
            many0=self.enough(s,ls,clear,defined)
            def amount(final):return fn(s,ls,final,take(many0,final))
            return read([(self.ranked.col(s),self.p,v)],amount)
        return get(point,s,safe)
