"""Synthetic division over a relational field of characteristic two.
Compare the scans at x and y to the scan of the shifted x-trace at y."""
from degree_scan import *


class Division(Degrees):
    def identity(self,x,y,u,r,v):
        s=V(3087)
        return Bex(s,self.p,AND(F.graph(self.p,'+',x,y,s),self.fuse(s,u,r,v)))

    def make_identity(self,pool,x,y,u,r,v,eq):
        total=plusF(x,y)
        d=timesF(total,r)
        lhs=plusF(u,d)
        s=pool.val(total)
        added=rw(eq,lambda z:F.graph(self.p,'+',u,pool.val(d),z),pool.graph(lhs))
        value=give(self.fuse(s,u,r,v),*pool.arg(d),pair(pool.graph(d),added))
        return give(self.identity(x,y,u,r,v),*pool.arg(total),pair(pool.graph(total),value))

    def use_identity(self,pool,x,y,u,r,v,ident):
        total=plusF(x,y)
        d=timesF(total,r)
        lhs=plusF(u,d)
        pool.val(lhs)
        s,q=vs(3088,2)
        def got(ls,proof):
            add0,step=split(proof)
            e=apply(many(pool.h['+u'],*pool.args(x,y,total),(s,ls)),pool.graph(total),add0)
            changed=rw(flip(e),lambda z:self.fuse(z,u,r,v),step)
            def inside(lq,row):
                prod,plus=split(row)
                eq=apply(many(pool.h['*u'],*pool.args(total,r,d),(q,lq)),pool.graph(d),prod)
                fixed=rw(flip(eq),lambda z:F.graph(self.p,'+',u,z,v),plus)
                return pool.match(lhs,v,fixed)
            return get(changed,q,inside)
        return get(ident,s,got)

    def transfer(self,f,x,lx,w,first,g,table,y,ly,z,second,h,last):
        u,r,v=vs(3090,3)
        p,c=self.p,self.c
        lu,lr,lv=given([LT(t,p) for t in (u,r,v)])
        def facts(t):return [self.row(w,t,u),self.row(h,t,r),self.row(z,t,v)]
        def goal(t):
            rule=chain(*facts(t),self.identity(x,y,u,r,v))
            return every([(s,p) for s in (u,r,v)],rule)
        def conclude(t,result):
            return intro_all([(s,p) for s in (u,r,v)],intros(facts(t),result))
        point=[(x,lx),(y,ly),(u,lu),(r,lr),(v,lv)]
        total=plusF(x,y)
        def terminal():
            def zero(code,val,lt):
                return self.same(val,lt,W.Z,self.pp,hyp(self.row(code,c,val)),self.outside(code,c,pa(15,c)))
            pool=self.ops.pool(point)
            product=pool.vary('*',zero(h,r,lr),total,1)
            changed=pool.add(zero(w,u,lu),product)
            eq=combine(changed,pool.eq(plusF(W.Z,timesF(total,W.Z)),W.Z),flip(zero(z,v,lv)))
            return conclude(c,pool.finish(self.make_identity(pool,x,y,u,r,v,eq)))
        a,b,d,e=vs(3093,4)
        def step(t,lt,ih):
            left_state,quot_state,right_state=given(facts(t))
            def got(A,B,D0,E0):
                lb,ld,le=B[1],D0[1],E0[1]
                prior=apply(many(ih,(b,lb),(d,ld),(e,le)),B[2],D0[2],E0[2])
                one=self.at_step(first,t,lt,A,B,(u,lu,left_state))
                two=self.at_step(second,t,lt,A,E0,(v,lv,right_state))
                shifted=self.read_back(g,self.shifted(w),table,t,lt,B[2])
                three=self.at_step(last,t,lt,(b,lb,shifted),D0,(r,lr,quot_state))
                pool=self.ops.pool([*point,(a,A[1]),(b,lb),(d,ld),(e,le)])
                s1=self.next_state(pool,x,a,b,u,one)
                s2=self.next_state(pool,y,a,e,v,two)
                s3=self.next_state(pool,y,b,d,r,three)
                prev=self.use_identity(pool,x,y,b,d,e,prior)
                l=pool.add(flip(s1),pool.vary('*',flip(s3),total,1))
                right=pool.vary('+',pool.vary('*',prev,y,1),a,1)
                # (a+xb)+(x+y)(b+yd) = a+y(b+(x+y)d).
                bridge=pool.eq(pool.term(F.last(l)),pool.term(F.first(right)))
                eq=combine(l,bridge,right,s2)
                return pool.finish(self.make_identity(pool,x,y,u,r,v,eq))
            reads=[(self.entry(f),t,a),(self.entry(w),suc(t),b),
                   (self.entry(h),suc(t),d),(self.entry(z),suc(t),e)]
            return conclude(t,self.reads(reads,got))
        return inst(self.down(goal,terminal(),step),W.Z,at(D.zgt,c))

    def preserve(self,f,x,lx,w,first,top,g,table):
        y,z,h,r=V(6704),*vs(3097,3)
        ly,other,diff=given([LT(y,self.p),self.vanishes(f,y),-EQ(y,x)])
        def root(_,data):
            second,low=split(data)
            def made(lh,scan):
                claim=self.transfer(f,x,lx,w,first,g,table,y,ly,z,second,h,scan)
                def end(lr,hit):
                    ident=apply(many(claim,(W.Z,self.pp),(r,lr),(W.Z,self.pp)),top,hit,low)
                    pool=self.ops.pool([(x,lx),(y,ly),(r,lr)])
                    e=self.use_identity(pool,x,y,W.Z,r,W.Z,ident)
                    away=prove_by_contra(EQ(x,y),flip(hyp(EQ(x,y))),diff)
                    nz=self.ops.nonzero(pool,x,y,away)
                    total=plusF(x,y)
                    same=pool.via(timesF(total,r),e,timesF(total,W.Z))
                    zero=pool.cancel(total,r,W.Z,nz,same)
                    return pool.finish(rw(zero,lambda s:self.row(h,W.Z,s),hit))
                at_zero=self.obtain(self.entry(h),W.Z,r,end)
                return give(self.vanishes(g,y),h,lh,pair(scan,at_zero))
            return get(self.trace(self.entry(g),y,ly),h,made)
        kept=get(other,z,root)
        return intro_all([(y,self.p)],intros([other.f,diff.f],kept))

    def division(self,limit):
        f,y,d,g,x=vs(6703,5)
        w=V(3086)
        lx,deg,vanish=given([LT(x,self.p),self.degree(f,suc(d)),self.vanishes(f,x)])
        inherit=Ball(y,self.p,chain(self.vanishes(f,y),-EQ(y,x),self.vanishes(g,y)))
        goal=Bex(g,self.U,AND(self.degree(g,d),inherit))
        def root(_,record):
            scan,top=split(record)
            def made(lg,data):
                table=proj(data,1)
                bound=self.drop(f,x,lx,d,deg,w,scan,top,g,table)
                kept=self.preserve(f,x,lx,w,scan,top,g,table)
                return give(goal,g,lg,pair(bound,kept))
            return get(self.encode(self.shifted(w)),g,made)
        row=intros([deg.f,vanish.f],get(vanish,w,root))
        return intro_all([(d,limit),(f,self.U),(x,self.p)],row)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    args=vs(3053,5)
    vec=Division(b,Radix(b,0),*args)
    limit=V(3100)
    result=pair(vec.constant(),vec.division(limit))
    finish(close([*args,limit],[*vec.inputs(),vec.ops.field],result))


if __name__=='__main__':prove(*sys.argv[1:])
