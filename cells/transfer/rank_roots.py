"""Remove the labels for column interpolation. Each distinct rank
requires a different root. Divide these out in slot order.
"""
from factor_isolation import Geometric,Roots
from recover import *


class RankRoots:
    isolation_class=Geometric

    def init_digits(self):
        self.posp=self.C.high[2]
        self.tape_var=V(6462)

    def geometry(self):return [self.cols,self.intended,self.fit_base]

    def constraints(self):
        col,truth,_=super().constraints()
        k,j,a,y,u,w=vs(6484,6)
        U=self.C.codes
        f=V(6760)
        F=self.C.factors
        covered=every([(y,self.p),(u,U)],chain(self.fit(j,a,y,u),self.fit(j,w,y,u),F.zero(f,y)))
        exists=Bex(f,U,AND(F.at_degree(f,self.r),covered))
        bound=every([(j,self.cols),(a,U),(w,U)],IF(-EQ(a,w),exists))
        return col,truth,hyp(bound)

    def at_rank(self,k,f,i):
        y=V(6761)
        return Bex(y,self.p,conj(LT(i,self.C.B),self.howmany(k).graph(y,i),self.C.factors.zero(f,y)))

    def tail(self,k,f,a):
        j=V(6762)
        return Ball(j,self.length,IF(LE(a,j),self.at_rank(k,f,j)))

    def exhausted(self,k):
        """A degree d nonzero polynomial cannot have a root at each rank
        from a through r inclusive when a+d=r.
        """
        C,F=self.C,self.C.factors
        U=self.C.codes
        j=V(6762)
        d,a,f,y,g,z=vs(6763,6)
        count=self.howmany(k)
        la,lf=given([LT(a,self.length),LT(f,U)])
        seen=hyp(self.tail(k,f,a))
        first=use(inst(seen,a,la),pa(15,a))
        def inv(b):
            return every([(a,self.length),(f,U)],
                         chain(EQ(add(a,b),self.r),F.at_degree(f,b),-seen.f))
        def end(b,contra):
            body=prove_by_contra(seen.f,contra,pa(15,W.Z))
            return intro_all([(a,self.length),(f,U)],
                             intros([EQ(add(a,b),self.r),F.at_degree(f,b)],body))
        none=use(inst(F.empty,f,lf),hyp(F.at_degree(f,W.Z)))
        def fail(ly,data):
            root=split(data,3)[2]
            return absurd(root,inst(none,y,ly),LT(W.Z,W.Z))
        base=end(W.Z,get(first,y,fail))
        eq=hyp(EQ(add(a,suc(d)),self.r))
        def root_here(ly,data):
            ba,rank,found=split(data,3)
            deg=hyp(F.at_degree(f,suc(d)))
            room=right(eq,right(pa(3,suc(d),a),D.in_sum(suc(d),a)))
            ld=lt_le(lt_le(next_gt(d),room),right(pa(3,self.r,F.d),D.in_sum(self.r,F.d)))
            peel=apply(many(F.factor,(d,ld),(f,lf),(y,ly)),deg,found)
            def quotient(lg,info):
                smaller,kept=split(info)
                lj=hyp(LT(j,self.length))
                later=hyp(LE(suc(a),j))
                aj=lt_le(next_gt(a),later)
                slot=use(inst(seen,j,lj),weak_lt(aj))
                def another(lz,entry):
                    bj,other,root=split(entry,3)
                    e=hyp(EQ(z,y))
                    same0=rw(e,lambda v:count.graph(v,j),other)
                    same=count.same(y,(a,ba,rank),(j,bj,same0))
                    clash=H(flip(same),aj)
                    diff=prove_by_contra(e.f,clash,pa(15,a))
                    again=apply(inst(kept,z,lz),root,diff)
                    return give(self.at_rank(k,g,j),z,lz,pack(bj,other,again))
                tail=intro_all([(j,self.length)],intro(later.f,get(slot,z,another)))
                next_eq=trans(C.norm(add(suc(a),d),add(a,suc(d))),eq)
                below=right(next_eq,D.in_sum(suc(a),d))
                ih=many(hyp(inv(d)),(suc(a),under(below)),(g,lg))
                impossible=apply(ih,next_eq,smaller)
                return absurd(tail,impossible,LT(W.Z,W.Z))
            return get(peel,g,quotient)
        advance=end(suc(d),get(first,y,root_here))
        rule=at(induction(d,inv(d),base,advance),self.r)
        start=inst(rule,W.Z,at(D.zgt,self.r))
        stats('divide out roots at distinct ranks')
        return start

    def sole(self,k,lc,entries,j,lj,a,la,correct,cap):
        c=self.tape_var
        F=self.C.factors
        w=V(6503)
        lw=hyp(LT(w,self.C.codes))
        other=hyp(self.answer(k,c,j,w))
        distinct=hyp(-EQ(w,a))
        diff=prove_by_contra(EQ(a,w),flip(hyp(EQ(a,w))),distinct)
        have=use(many(cap,(j,lj),(a,la),(w,lw)),diff)
        impossible=self.exhausted(k)
        f,u=vs(6769,2)
        i=V(6762)
        li=hyp(LT(i,self.length))
        def choose(lf,data):
            degree,zeroes=split(data)
            def unpacked(values,bounds,digit,rank,found):
                y,s,z=values
                point=values,bounds,digit
                ly=bounds[0]
                def appeared(lu,data):
                    marked,trial,only=split(data,3)
                    first=correct(y,ly,u,lu,marked)
                    second=self.contender(k,c,lc,i,li,point,only,j,w,other)
                    root=apply(many(zeroes,(y,ly),(u,lu)),first,second)
                    return give(self.at_rank(k,f,i),y,ly,pack(rank[1],rank[2],root))
                return get(found,u,appeared)
            row=self.unpack_record(k,c,i,inst(entries,i,li),6771,unpacked)
            tail=intro_all([(i,self.length)],intro(LE(W.Z,i),row))
            clash=apply(inst(impossible,f,lf),eq0(self.r),degree)
            return absurd(tail,clash,LT(W.Z,W.Z))
        bad=get(have,f,choose)
        same=prove_by_contra(distinct.f,bad,pa(15,W.Z))
        return intro_all([(w,self.C.codes)],intro(other.f,same))


class RankColumns(RankRoots,Columns):
    def __init__(self,C):
        C.codes=V(6409)
        C.factors=Roots(C,V(6101),V(6302))
        Columns.__init__(self,C)


def prove(C):
    t=RankColumns(C)
    F=C.factors
    packed=hyp(OR(*t.collected()))
    needs=t.constraints()
    proof=t.recover(packed,*needs)
    out=pack(t.raw_family,t.certified_laws,close([],[F.empty,F.factor,*needs,packed],proof))
    return close([*t.parameters(),*t.geometry(),F.d,F.degree,F.zeros],[t.two,t.space],out)


if __name__=='__main__':export(prove,*sys.argv[1:])
