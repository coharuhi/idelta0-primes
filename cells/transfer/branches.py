"""Canonical child representatives as a partial matching of pairs to holes."""
from occupied_cells import OccupiedCells,OccupiedSlots,Applied
from slots import only_first
from triple import split_digit
from short import *


class Branches:
    def __init__(self,f,x,b,t):
        self.f,self.x,self.b,self.t=f,x,b,t
        self.C,self.K,self.N=f.C,f.K,f.N
        self.q=sq(f.K)
        self.T=mul(self.q,t)
        self.pos=hyp(LT(W.Z,t))

    def child(self,c):
        return OccupiedSlots(self.f,self.x,add(mul(self.b,self.q),c),self.t,self.pos)

    def active(self,c,i):
        cell=self.child(c)
        a=V(8022)
        return Bex(a,cell.limit,AND(cell.best(a),LT(i,a)))

    def picked(self,c,i,h):
        cell=self.child(c)
        a=V(8022)
        return Bex(a,cell.limit,conj(cell.best(a),LT(i,a),cell.representative(a,i,h)))

    def in_parent(self,c,lc,h,member):
        f,t,q,b=self.f,self.t,self.q,self.b
        C,size=self.C,mul(self.K,t)
        start=mul(size,add(mul(b,q),c))
        end=mul(self.K,self.T)
        v=V(8023)
        def inside(lv,row):
            u=add(mul(size,c),v)
            old=add(start,v)
            new=add(mul(end,b),u)
            moved=rw(C.norm(old,new),lambda z:f.pad.reaches(z,h),row)
            room=D.add_l(mul(size,c),lv)
            high=D.times_l(product(f.positive,self.pos),D.discard(c,q,lc))
            limit=lt_le(room,C.adj(high,add(mul(size,c),size),end))
            return give(f.member(b,self.T,h),u,limit,moved)
        return get(member,v,inside)

    def same_child(self,c,d,h,member,other,separate):
        b,t,q=self.b,self.t,self.q
        size=mul(self.K,t)
        pos=product(self.f.positive,self.pos)
        left0,right0=add(mul(b,q),c),add(mul(b,q),d)
        u,v=vs(8024,2)
        x,z=add(mul(size,left0),u),add(mul(size,right0),v)
        def rows(lu,r1):
            def pair0(lv,r2):
                eq=law(separate,x,z,h,r1,r2)
                block,_=split_digit(pos,left0,right0,u,v,lu,lv,eq)
                return cancel_left(block,c,d)
            return get(other,v,pair0)
        return get(member,u,rows)

    def laws(self):
        c,d,i,j,h,k,a,z=vs(8026,8)
        f=self.f
        q,K,N=self.q,self.K,self.N
        lc,ld,li,lj,lh,lk=given([LT(c,q),LT(d,q),LT(i,K),LT(j,K),LT(h,N),LT(k,N)])
        cell=self.child(c)
        active=hyp(self.active(c,i))
        goal=Bex(h,N,self.picked(c,i,h))
        def ready(la,data):
            best,inside=split(data)
            def witness(lh,p):
                chosen=give(self.picked(c,i,h),a,la,pack(best,inside,p))
                return give(goal,h,lh,chosen)
            return get(cell.exists(a,i,inside,proj(best,0)),h,witness)
        total=intro(active.f,get(active,a,ready))
        chosen=hyp(self.picked(c,i,h))
        other=hyp(self.picked(c,i,k))
        also=hyp(self.picked(d,j,h))
        separate=f.pad.separate()
        def consequences(la,record):
            best,inside,pick=split(record,3)
            hit=give(self.active(c,i),a,la,pair(best,inside))
            kept,member=split(cell.subset(a,i,h,pick))
            parent=self.in_parent(c,lc,h,member)
            def same(lz,next_best):
                s=use(inst(proj(best,1),D.data(lz)[0],lz),proj(next_best,0))
                r=use(inst(proj(next_best,1),a,la),proj(best,0))
                return D.anti(s,r)
            def functional(lz,next0):
                found,_,value=split(next0,3)
                aligned=rw(same(lz,found),lambda v:cell.representative(v,i,k),value)
                return only_first(h,k,pick,aligned)
            unique=intro_all([(k,N)],intro(other.f,get(other,z,functional)))
            def injective(lz,next0):
                _,_,value=split(next0,3)
                there=proj(self.child(d).subset(z,j,h,value),1)
                eq=self.same_child(c,d,h,member,there,separate)
                aligned=rw(flip(eq),lambda u:self.picked(u,j,h),also)
                r=V(8034)
                def within(lr,item):
                    found,at0,rep=split(item,3)
                    e=same(lr,found)
                    last=H(e,at0)
                    moved=rw(e,lambda v:cell.representative(v,j,h),rep)
                    return cell.disjoint(a,i,j,h,inside,last,pick,moved)
                return pair(eq,get(aligned,r,within))
            distinct=intro_all([(d,q),(j,K)],intro(also.f,get(also,z,injective)))
            return pack(hit,kept,member,parent,unique,distinct)
        rules=intro_all([(h,N)],intro(chosen.f,get(chosen,a,consequences)))
        return intro_all([(c,q),(i,K)],pair(total,rules))


def prove(C):
    K,A,base=vs(7698,3)
    x,b,t=vs(7835,3)
    f=OccupiedCells(C,K,A,base)
    f.prepare()
    rows=Branches(f,x,b,t)
    body=close([x,b,t],[f.positive,f.pad.pos,f.pad.disjoint,rows.pos],rows.laws())
    return gens([K,A,base,*f.args()],pair(f.laws,body))


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)
