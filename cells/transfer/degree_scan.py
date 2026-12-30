"""The shift of a Horner trace drops the degree and stays nonzero at a root."""
from horner_scan import *


class Degrees(Horner):
    def all_zero(self,w):
        j=V(3079)
        return Ball(j,self.c,self.row(w,j,W.Z))

    def bounded(self,f,d):
        j=V(3080)
        return Ball(j,self.c,IF(LT(d,j),self.row(f,j,W.Z)))

    def degree(self,f,d):return AND(-self.all_zero(f),self.bounded(f,d))

    def vanishes(self,f,x):return self.evaluate(self.entry(f),x,W.Z)

    def above(self,f,d,high,x,lx,w,scan):
        def goal(t):return IF(LT(d,t),self.row(w,t,W.Z))
        base=intro(LT(d,self.c),self.outside(w,self.c,pa(15,self.c)))
        r=V(3081)
        def step(t,lt,ih):
            gt=hyp(LT(d,t))
            a=use(inst(high,t,lt),gt)
            b=use(ih,lt_trans(gt,next_gt(t)))
            def got(lr,row):
                law=self.at_step(scan,t,lt,(W.Z,self.pp,a),(W.Z,self.pp,b),(r,lr,row))
                pool=self.ops.pool([(x,lx),(r,lr)])
                e=self.next_state(pool,x,W.Z,W.Z,r,law)
                zero=pool.via(W.Z,e,r)
                return pool.finish(rw(flip(zero),lambda s:self.row(w,t,s),row))
            return intro(gt.f,self.obtain(self.entry(w),t,r,got))
        return self.down(goal,base,step)

    def no_tail(self,f,x,lx,w,scan,top,next_zero):
        # If every successor state is zero and the evaluation is zero,
        # every coefficient is zero too.
        j,a=vs(3082,2)
        def claim(t):return IF(LT(t,self.c),self.row(w,t,W.Z))
        lj=hyp(LT(j,self.c))
        later=hyp(LT(suc(j),self.c))
        before=lt_trans(next_gt(j),later)
        step=intro(later.f,inst(next_zero,j,before))
        all0=induction(j,claim(j),intro(LT(W.Z,self.c),top),step)
        state=use(at(all0,j),lj)
        def got(la,read):
            current=(W.Z,self.pp,state)
            future=(W.Z,self.pp,inst(next_zero,j,lj))
            law=self.at_step(scan,j,lj,(a,la,read),future,current)
            pool=self.ops.pool([(x,lx),(a,la)])
            e=self.next_state(pool,x,a,W.Z,W.Z,law)
            return pool.finish(rw(pool.via(a,e,W.Z),lambda v:self.row(f,j,v),read))
        zeros=self.obtain(self.entry(f),j,a,got)
        # Rebind the coefficient index used in all_zero.
        z=V(3079)
        table=intro_all([(j,self.c)],zeros)
        return intro_all([(z,self.c)],inst(table,z,hyp(LT(z,self.c))))

    def constant(self):
        f,x=vs(6703,2)
        w,j=vs(3084,2)
        lx,deg,vanish=given([LT(x,self.p),self.degree(f,W.Z),self.vanishes(f,x)])
        nz,high=split(deg)
        def got(_,record):
            scan,top=split(record)
            zeros=self.above(f,W.Z,high,x,lx,w,scan)
            lj=hyp(LT(j,self.c))
            pos=at(D.zgt,j)
            small=under(D.discard(j,self.c,lj))
            next_zero=intro_all([(j,self.c)],use(inst(zeros,suc(j),small),pos))
            return self.no_tail(f,x,lx,w,scan,top,next_zero)
        cannot=prove_by_contra(vanish.f,get(vanish,w,got),nz)
        return intro_all([(f,self.U)],intro(deg.f,intro_all([(x,self.p)],cannot)))

    def shifted(self,w):return lambda j,i:self.entry(w)(suc(j),i)

    def quotient_relation(self,w,g):
        j,i=vs(3002,2)
        same=iff(self.digit(g,j,i),self.entry(w)(suc(j),i))
        return every([(j,self.c),(i,self.v)],same)

    def unshift(self,w,g,table,j,lj,read):
        i=V(1915)
        li=hyp(LT(i,self.v))
        both=self.stored(g,self.shifted(w),table,j,lj,i,li)
        return intro_all([(i,self.v)],together(inst(read,i,li),both))

    def drop(self,f,x,lx,d,deg,w,scan,top,g,table):
        nz,high=split(deg)
        zeros=self.above(f,suc(d),high,x,lx,w,scan)
        j=V(3080)
        lj,large=given([LT(j,self.c),LT(d,j)])
        enough=under(D.discard(j,self.c,lj))
        later=use(inst(zeros,suc(j),enough),add_lt(large,W.O))
        low=self.read_back(g,self.shifted(w),table,j,lj,later)
        bounded=intro_all([(j,self.c)],intro(large.f,low))
        none=hyp(self.all_zero(g))
        also=self.unshift(w,g,table,j,lj,inst(none,j,lj))
        tail=intro_all([(j,self.c)],also)
        zero=self.no_tail(f,x,lx,w,scan,top,tail)
        return check(self.degree(g,d),pair(prove_by_contra(none.f,zero,nz),bounded))

    def quotient(self):
        f,x,d,g=vs(6703,4)
        w=V(3086)
        lx,deg,vanish=given([LT(x,self.p),self.degree(f,suc(d)),self.vanishes(f,x)])
        def got(lw,record):
            scan,top=split(record)
            result=AND(self.degree(g,d),self.quotient_relation(w,g))
            goal=Bex(g,self.U,result)
            def made(lg,data):
                table=proj(data,1)
                bound=self.drop(f,x,lx,d,deg,w,scan,top,g,table)
                return give(goal,g,lg,pair(bound,table))
            some0=get(self.encode(self.shifted(w)),g,made)
            body=AND(record.f,goal)
            return give(Bex(w,self.U,body),w,lw,pair(record,some0))
        one=get(vanish,w,got)
        full=intro_all([(f,self.U),(x,self.p)],intros([deg.f,vanish.f],one))
        return gen(d,full)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    args=vs(3053,5)
    vec=Degrees(b,Radix(b,0),*args)
    result=pair(vec.constant(),vec.quotient())
    finish(close(args,[*vec.inputs(),vec.ops.field],result))


if __name__=='__main__':prove(*sys.argv[1:])
