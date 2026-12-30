"""Inject low-bit agreements in two copies of a multiplier row into the field."""
from column_polynomial import *
from seed_action import reflect


class Multiplier(Columns):
    def signal(self,a,u,i):
        t=V(3140)
        return Bex(t,self.p,AND(F.graph(self.p,'*',a,u,t),self.field(t,i)))

    def scalar(self,a,u):return self.signal(a,u,W.Z)

    def test(self,a,b,u,i):return iff(self.signal(a,u,i),self.signal(b,u,i))

    def signal_read(self,pool,a,u,i):
        term=timesF(a,u)
        z,lz=pool.arg(term)
        t=V(3141)
        f=self.signal(a,u,i)
        bit=self.field(z,i)
        def chosen(lt,data):
            graph,digit=split(data)
            eq=apply(many(pool.h['*u'],*pool.args(a,u,term),(t,lt)),pool.graph(term),graph)
            return rw(flip(eq),lambda x:self.field(x,i),digit)
        out=get(hyp(f),t,chosen)
        back=give(f,z,lz,pair(pool.graph(term),hyp(bit)))
        return pair(intro(f,out),intro(bit,back))

    def inject(self,a,la,b,lb,u,lu,w,lw,diff,same):
        pool=self.ops.pool([(a,la),(b,lb),(u,lu),(w,lw)])
        i=V(7088)
        li=hyp(LT(i,self.v))
        def pair_at(x):
            return rearrange(self.signal_read(pool,a,x,i),self.signal_read(pool,b,x,i))
        equal=together(together(reverse(pair_at(u)),inst(same,i,li)),pair_at(w))
        values=[timesF(x,y) for y in (u,w) for x in (a,b)]
        eq=self.ops.added(pool,*values,intro_all([(i,self.v)],equal))
        total=plusF(a,b)
        nz=self.ops.nonzero(pool,a,b,diff)
        product=pool.via(timesF(total,u),eq,timesF(total,w))
        return pool.finish(pool.cancel(total,u,w,nz,product))

    def coded(self,a,b,u,r,post):
        i=V(3142)
        source=self.test(a,b,u,i)
        eq=iff(self.field(r,i),-source if post else source)
        return Ball(i,self.v,eq)

    def token(self,a,b,u,r,post):
        low=self.field(r,W.Z)
        data=AND(self.coded(a,b,u,r,post),-low if post else low)
        if post:return AND(-EQ(a,b),data)
        return AND(IF(EQ(a,b),EQ(r,u)),IF(-EQ(a,b),data))

    def choose_token(self,a,b,u,lu,post,match,diff=None):
        r=V(3143)
        goal=Bex(r,self.p,self.token(a,b,u,r,post))
        def distinct(ne):
            def src(_,i):
                test=self.test(a,b,u,i)
                return -test if post else test
            def got(lr,table):
                i=V(3142)
                li=hyp(LT(i,self.v))
                bits=intro_all([(i,self.v)],inst(table,i,li))
                lo=inst(table,W.Z,self.pv)
                if post:
                    low=self.field(r,W.Z)
                    bit=prove_by_contra(low,match,use(proj(lo,0),hyp(low)))
                else:bit=use(proj(lo,1),match)
                data=pair(bits,bit)
                if post:tag=pair(ne,data)
                else:
                    impossible=absurd(hyp(EQ(a,b)),ne,EQ(r,u))
                    tag=pair(intro(EQ(a,b),impossible),intro(ne.f,data))
                return give(goal,r,lr,tag)
            return self.obtain(src,W.Z,r,got)
        if post:return distinct(diff)
        def equal(eq):
            bad=absurd(eq,hyp(-eq.f),AND(self.coded(a,b,u,u,False),self.field(u,W.Z)))
            tag=pair(intro(eq.f,refl(u)),intro(-eq.f,bad))
            return give(goal,u,lu,tag)
        return decide(EQ(a,b),equal,distinct)

    def untag(self,a,la,b,lb,r,u,lu,w,lw,post,first,last):
        def distinct(diff):
            def code(p):return proj(proj(p,1) if post else use(proj(p,1),diff),0)
            i=V(7088)
            li=hyp(LT(i,self.v))
            both=together(reverse(inst(code(first),i,li)),inst(code(last),i,li))
            if post:both=negated(both)
            return self.inject(a,la,b,lb,u,lu,w,lw,diff,intro_all([(i,self.v)],both))
        if post:return distinct(proj(first,0))
        def equal(eq):return trans(flip(use(proj(first,0),eq)),use(proj(last,0),eq))
        return decide(EQ(a,b),equal,distinct)

    def incompatible(self,a,b,u,w,r,first,last):
        low=proj(use(proj(first,1),proj(last,0)),1)
        return absurd(low,parts(last,[1,1]),LT(W.Z,W.Z))

    def tokens(self):
        a,b,u,w,r=vs(3144,5)
        la,lb,lu,lw=given([LT(t,self.p) for t in (a,b,u,w)])
        match,diff=given([self.test(a,b,u,W.Z),-EQ(a,b)])
        one=self.choose_token(a,b,u,lu,False,match)
        two=self.choose_token(a,b,u,lu,True,match,diff)
        availability=intro(match.f,pair(one,intro(diff.f,two)))
        def unique(post):
            A,B=given([self.token(a,b,x,r,post) for x in (u,w)])
            eq=self.untag(a,la,b,lb,r,u,lu,w,lw,post,A,B)
            return intros([A.f,B.f],eq)
        first,last=given([self.token(a,b,u,r,False),self.token(a,b,w,r,True)])
        bad=self.incompatible(a,b,u,w,r,first,last)
        disjoint=intro(first.f,prove_by_contra(last.f,bad,pa(15,W.Z)))
        rules=intro_all([(w,self.p),(r,self.p)],pack(unique(False),unique(True),disjoint))
        return intro_all([(x,self.p) for x in (a,b,u)],pair(availability,rules))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    args=vs(3053,5)
    v=Multiplier(b,Radix(b,0),*args)
    hs=[v.pv,v.field_place,v.ops.field,v.ops.xor]
    finish(close([v.v,v.p],hs,v.tokens()))


if __name__=='__main__':prove(*sys.argv[1:])
