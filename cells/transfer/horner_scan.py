"""Evaluate a bit-defined coefficient vector by a backwards Horner scan.
A trace stores the state at j in block j, with the terminal state implicit."""
from field_vectors import *


class Horner(Vectors):
    def __init__(self,*args):
        super().__init__(*args)
        self.ops=Field(self.bits,self.p,self.v)

    def fuse(self,x,a,b,r):
        q=V(3058)
        return Bex(q,self.p,AND(F.graph(self.p,'*',x,b,q),F.graph(self.p,'+',a,q,r)))

    def step_at(self,src,x,w,j):
        a,b,r=vs(3059,3)
        hs=[self.read(src,j,a),self.row(w,suc(j),b),self.row(w,j,r)]
        return every([(v,self.p) for v in (a,b,r)],chain(*hs,self.fuse(x,a,b,r)))

    def scan(self,src,x,w,k):
        j=V(3062)
        return Ball(j,self.c,IF(LE(k,j),self.step_at(src,x,w,j)))

    def evaluate(self,src,x,r):
        w=V(3063)
        return Bex(w,self.U,AND(self.scan(src,x,w,W.Z),self.row(w,W.Z,r)))

    def next_state(self,pool,x,a,b,r,step):
        q=V(3064)
        def got(lq,data):
            times,plus=split(data)
            use0=timesF(x,b)
            eq=apply(many(pool.h['*u'],*pool.args(x,b,use0),(q,lq)),pool.graph(use0),times)
            fixed=rw(flip(eq),lambda u:F.graph(self.p,'+',pool.val(a),u,r),plus)
            return pool.match(plusF(a,use0),r,fixed)
        # Bind the terms before unpacking the local multiplication witness.
        pool.val(plusF(a,timesF(x,b)))
        return get(step,q,got)

    def at_step(self,scan,j,lj,a,b,r):
        step=use(inst(scan,j,lj),pa(5,j))
        return apply(many(step,*[(x,l) for x,l,_ in (a,b,r)]),a[2],b[2],r[2])

    def reads(self,items,fn,seen=()):
        if not items:return fn(*seen)
        (src,j,x),*tail=items
        def more(lx,r):return self.reads(tail,fn,seen+((x,lx,r),))
        return self.obtain(src,j,x,more)

    def agree_after(self,w,z,t,rest,j,lt):
        # The updated code z agrees with w to the right of t.
        i=V(1915)
        li=hyp(LT(i,self.v))
        def inside(lj):
            same=hyp(EQ(j,t))
            diff=prove_by_contra(same.f,H(same,lt),pa(15,t))
            return inst(use(inst(rest,j,lj),diff),i,li)
        def outside(high):
            a,b=self.entry(z)(j,i),self.entry(w)(j,i)
            def no(p,q):return intro(p,absurd(proj(hyp(p),0),high,q))
            return pair(no(a,b),no(b,a))
        both=decide(LT(j,self.c),inside,outside)
        return intro_all([(i,self.v)],both)

    def move(self,eq,read):
        i=V(1915)
        li=hyp(LT(i,self.v))
        return intro_all([(i,self.v)],together(inst(read,i,li),inst(eq,i,li)))

    def extend(self,src,x,lx,t,lt,w,old,goal):
        A,B,z=vs(3065,3)
        a,b,r=vs(3059,3)
        la,lb,lr=bounds=given([LT(s,self.p) for s in (a,b,r)])
        def claim_at(j,proof):
            fs=[self.read(src,j,a),self.row(z,suc(j),b),self.row(z,j,r)]
            return intro_all([(s,self.p) for s in (a,b,r)],intros(fs,proof))
        def read_inputs(coef,previous):
            _,lA,R=coef
            _,lB,S=previous
            pool=self.ops.pool([(x,lx),(A,lA),(B,lB)])
            product=timesF(x,B)
            term=plusF(A,product)
            value=pool.val(term)
            def update(lz,record):
                current,rest=split(record)
                def lift(j,below,read):
                    return self.move(self.agree_after(w,z,t,rest,j,below),read)
                def now():
                    h,s,u=given([self.read(src,t,a),self.row(z,suc(t),b),self.row(z,t,r)])
                    e1=self.same(A,lA,a,la,R,h)
                    e2=self.same(B,lB,b,lb,S,lift(suc(t),next_gt(t),s))
                    e3=self.same(value,pool.bounds[value],r,lr,current,u)
                    fused=give(self.fuse(x,A,B,value),*pool.arg(product),pair(pool.graph(product),pool.graph(term)))
                    one=rw(e1,lambda d:self.fuse(x,d,B,value),fused)
                    two=rw(e2,lambda d:self.fuse(x,a,d,value),one)
                    return claim_at(t,rw(e3,lambda d:self.fuse(x,a,b,d),two))
                j=V(3062)
                lj,above=given([LT(j,self.c),LE(t,j)])
                def later(less):
                    h,s,u=given([self.read(src,j,a),self.row(z,suc(j),b),self.row(z,j,r)])
                    part=use(inst(old,j,lj),D.discard(t,j,less))
                    proof=apply(many(part,(a,la),(b,lb),(r,lr)),h,
                                lift(suc(j),lt_trans(less,next_gt(j)),s),lift(j,less,u))
                    return claim_at(j,proof)
                def here(e):return rw(e,lambda k:self.step_at(src,x,z,k),now())
                all0=intro_all([(j,self.c)],intro(above.f,with_le(above,later,here)))
                return give(goal,z,lz,all0)
            return pool.finish(get(self.replace(w,t,value,lt),z,update))
        return self.reads([(src,t,A),(self.entry(w),suc(t),B)],read_inputs)

    def trace(self,src,x,lx):
        w=V(3063)
        j=V(3062)
        def goal(t):return Bex(w,self.U,self.scan(src,x,w,t))
        clash=absurd(hyp(LT(j,self.c)),hyp(LE(self.c,j)),self.step_at(src,x,W.Z,j))
        empty=intro_all([(j,self.c)],intro(LE(self.c,j),clash))
        base=give(goal(self.c),W.Z,self.pu,empty)
        def step(t,lt,before):
            return get(before,w,lambda _,old:self.extend(src,x,lx,t,lt,w,old,goal(t)))
        return inst(self.down(goal,base,step),W.Z,at(D.zgt,self.c))

    def total(self,src,x,lx):
        w,r=V(3063),V(3068)
        goal=Bex(r,self.p,self.evaluate(src,x,r))
        def got(lw,scan):
            def read(lr,state):
                val=give(self.evaluate(src,x,r),w,lw,pair(scan,state))
                return give(goal,r,lr,val)
            return self.obtain(self.entry(w),W.Z,r,read)
        return get(self.trace(src,x,lx),w,got)

    def agreement(self,src,x,lx,w,z,left0,right0):
        u,v=vs(3069,2)
        lu,lv=given([LT(u,self.p),LT(v,self.p)])
        p=self.p
        def facts(t):return [self.row(w,t,u),self.row(z,t,v)]
        def goal(t):return every([(u,p),(v,p)],chain(*facts(t),EQ(u,v)))
        def claim_at(t,result):return intro_all([(u,p),(v,p)],intros(facts(t),result))
        def terminal(a,b):
            return self.same(b,hyp(LT(b,p)),W.Z,self.pp,hyp(self.row(a,self.c,b)),
                             self.outside(a,self.c,pa(15,self.c)))
        base=claim_at(self.c,trans(terminal(w,u),flip(terminal(z,v))))
        a,b,d=vs(3071,3)
        def step(t,lt,ih):
            l,r=given(facts(t))
            def value(A,B,D0):
                eq=apply(many(ih,(b,B[1]),(d,D0[1])),B[2],D0[2])
                f=self.at_step(left0,t,lt,A,B,(u,lu,l))
                g=self.at_step(right0,t,lt,A,D0,(v,lv,r))
                h=rw(flip(eq),lambda s:self.fuse(x,a,s,v),g)
                pool=self.ops.pool([(x,lx),(a,A[1]),(b,B[1]),(u,lu),(v,lv)])
                one=self.next_state(pool,x,a,b,u,f)
                two=self.next_state(pool,x,a,b,v,h)
                return pool.finish(trans(flip(one),two))
            reads=[(src,t,a),(self.entry(w),suc(t),b),(self.entry(z),suc(t),d)]
            return claim_at(t,self.reads(reads,value))
        return inst(self.down(goal,base,step),W.Z,at(D.zgt,self.c))

    def unique(self,src,x,lx,r,lr,s,ls,first,last):
        w,z=vs(3074,2)
        def got(_,a):
            def more(_,b):
                f,u=split(a)
                g,v=split(b)
                proof=self.agreement(src,x,lx,w,z,f,g)
                return apply(many(proof,(r,lr),(s,ls)),u,v)
            return get(last,z,more)
        return get(first,w,got)

    def theorem(self,src):
        x,r,s=vs(3076,3)
        lx,lr,ls=given([LT(t,self.p) for t in (x,r,s)])
        first,last=given([self.evaluate(src,x,t) for t in (r,s)])
        result=self.unique(src,x,lx,r,lr,s,ls,first,last)
        unique=intro_all([(r,self.p),(s,self.p)],intros([first.f,last.f],result))
        return intro_all([(x,self.p)],pair(self.total(src,x,lx),unique))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    args=vs(3053,5)
    vec=Horner(b,Radix(b,0),*args)
    finish(close(args,[*vec.inputs(),vec.ops.field],vec.theorem(R)))


if __name__=='__main__':prove(*sys.argv[1:])
