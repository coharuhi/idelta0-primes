"""Separate two distinct vectors of coefficient bits by a single polynomial."""
from horner_difference import *


class Covers(Differences):
    def equal_bits(self,src,dst,j):
        i=V(3119)
        return Ball(i,self.v,iff(src(j,i),dst(j,i)))

    def equivalent(self,src,dst):
        j=V(3118)
        return Ball(j,self.c,self.equal_bits(src,dst,j))

    def tail(self,src,dst,d):
        j=V(3118)
        return Ball(j,self.c,IF(LT(d,j),self.equal_bits(src,dst,j)))

    def distinct(self,src,dst,f,table,apart):
        t,i=vs(3118,2)
        lt,li,zero=given([LT(t,self.c),LT(i,self.v),self.all_zero(f)])
        bit=self.zero_agrees(src,dst,f,table,zero,t,lt,i,li)
        agreed=intro_all([(t,self.c),(i,self.v)],bit)
        return prove_by_contra(zero.f,agreed,apart)

    def limit(self,src,dst,f,table,d,tail):
        t=V(3080)
        lt,gt=given([LT(t,self.c),LT(d,t)])
        same=use(inst(tail,t,lt),gt)
        diff=self.difference(src,dst)
        def absent(i,li):
            stored=self.stored(f,diff,table,t,lt,i,li)
            cell=self.entry(f)(t,i)
            bad=use(proj(stored,0),hyp(cell))
            return prove_by_contra(cell,bad,inst(same,i,li))
        zero=self.zero(self.entry(f),t,absent)
        return intro_all([(t,self.c)],intro(gt.f,zero))

    def cover(self,src,dst,d):
        x,y,f=vs(3120,3)
        lx,ly,A,B=given([LT(x,self.p),LT(y,self.p),self.evaluate(src,x,y),self.evaluate(dst,x,y)])
        diff=self.difference(src,dst)
        apart,tail=given([-self.equivalent(src,dst),self.tail(src,dst,d)])
        at_point=every([(x,self.p),(y,self.p)],chain(A.f,B.f,self.vanishes(f,x)))
        goal=Bex(f,self.U,AND(self.degree(f,d),at_point))
        def built(lf,row):
            table=proj(row,1)
            nz=self.distinct(src,dst,f,table,apart)
            limit=self.limit(src,dst,f,table,d,tail)
            root=self.agreement_zero(src,dst,f,table,x,lx,y,ly,A,B)
            common=intro_all([(x,self.p),(y,self.p)],intros([A.f,B.f],root))
            return give(goal,f,lf,pair(pair(nz,limit),common))
        result=get(self.encode(diff),f,built)
        return intros([apart.f,tail.f],result)

    def under(self,src,dst,d,bound):
        j=V(3118)
        small,gt=given([LT(j,self.c),LT(d,j)])
        clash=absurd(lt_le(small,bound),weak_lt(gt),self.equal_bits(src,dst,j))
        return intro_all([(j,self.c)],intro(gt.f,clash))

    def constant_one(self,d,pc):
        # A harmless witness for vacuous exceptional-set requirements.
        j=V(3080)
        f=V(3123)
        src=lambda t,i:AND(EQ(t,W.Z),self.field(W.O,i))
        goal=Bex(f,self.U,self.degree(f,d))
        def made(lf,row):
            table=proj(row,1)
            i=V(1915)
            bit=self.field(W.O,i)
            yes=pair(refl(W.Z),hyp(bit))
            rule=pair(intro(bit,yes),intro(src(W.Z,i),proj(hyp(src(W.Z,i)),1)))
            unit=intro_all([(i,self.v)],rule)
            first=self.read_back(f,src,table,W.Z,pc,unit)
            zero=hyp(self.all_zero(f))
            same=self.same(W.O,self.ops.axioms['size'],W.Z,self.pp,first,inst(zero,W.Z,pc))
            nz=prove_by_contra(zero.f,H(same,pa(6)),pa(15,W.Z))
            lj,gt=given([LT(j,self.c),LT(d,j)])
            def never(i,li):
                cell=src(j,i)
                bad=H(proj(hyp(cell),0),gt)
                return prove_by_contra(cell,bad,pa(5,d))
            nothing=self.zero(src,j,never)
            high=self.read_back(f,src,table,j,lj,nothing)
            bounded=intro_all([(j,self.c)],intro(gt.f,high))
            return give(goal,f,lf,pair(nz,bounded))
        return get(self.encode(src),f,made)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    args=vs(3053,5)
    vec=Covers(b,Radix(b,0),*args)
    a,z,d=vs(3124,3)
    result=vec.cover(vec.entry(a),vec.entry(z),d)
    trivial=intro(LT(W.Z,vec.c),vec.constant_one(d,hyp(LT(W.Z,vec.c))))
    finish(close([*args,d],[*vec.inputs(),vec.ops.field,vec.ops.xor],pair(trivial,gens([a,z],result))))


if __name__=='__main__':prove(*sys.argv[1:])
