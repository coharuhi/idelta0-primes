"""An agreement of two evaluations is a root of their coefficient XOR."""
from horner_division import *
from seed_action import rearrange


class Differences(Division):
    def difference(self,left0,right0):
        return lambda j,i:-iff(left0(j,i),right0(j,i))

    def packed(self,src,f):
        j,i=vs(3002,2)
        return every([(j,self.c),(i,self.v)],iff(self.digit(f,j,i),src(j,i)))

    def coefficient(self,pool,f,src,table,j,lj,A,B):
        a,b=A[0],B[0]
        i=V(1915)
        li=hyp(LT(i,self.v))
        both=rearrange(inst(A[2],i,li),inst(B[2],i,li))
        bit=together(self.ops.xor_at(pool,a,b,i,li),negated(both))
        read=intro_all([(i,self.v)],bit)
        return self.read_back(f,src,table,j,lj,read)

    def transfer_sum(self,left0,right0,f,table,x,lx,w,first,z,second,h,last):
        u,r,v=vs(3101,3)
        p,c=self.p,self.c
        lu,lr,lv=given([LT(t,p) for t in (u,r,v)])
        def facts(t):return [self.row(w,t,u),self.row(z,t,r),self.row(h,t,v)]
        def goal(t):
            rule=chain(*facts(t),F.graph(p,'+',u,r,v))
            return every([(s,p) for s in (u,r,v)],rule)
        def conclude(t,result):
            return intro_all([(s,p) for s in (u,r,v)],intros(facts(t),result))
        point=[(x,lx),(u,lu),(r,lr),(v,lv)]
        total=plusF(u,r)
        def done(t,pool,eq):
            res=rw(eq,lambda s:F.graph(p,'+',u,r,s),pool.graph(total))
            return pool.finish(res)
        def terminal():
            def zero(code,val,lt):
                return self.same(val,lt,W.Z,self.pp,hyp(self.row(code,c,val)),self.outside(code,c,pa(15,c)))
            pool=self.ops.pool(point)
            eq=combine(pool.add(zero(w,u,lu),zero(z,r,lr)),pool.eq(plusF(W.Z,W.Z),W.Z),flip(zero(h,v,lv)))
            return conclude(c,done(c,pool,eq))
        a,b,d,e,m=vs(3104,5)
        src=self.difference(left0,right0)
        def step(t,lt,ih):
            lstate,rstate,both=given(facts(t))
            def got(A,B,D0,E0,M):
                lb,le,lm=B[1],E0[1],M[1]
                prior=apply(many(ih,(b,lb),(e,le),(m,lm)),B[2],E0[2],M[2])
                one=self.at_step(first,t,lt,A,B,(u,lu,lstate))
                two=self.at_step(second,t,lt,D0,E0,(r,lr,rstate))
                pool=self.ops.pool([*point,(a,A[1]),(b,lb),(d,D0[1]),(e,le),(m,lm)])
                stored=self.coefficient(pool,f,src,table,t,lt,A,D0)
                summed=plusF(a,d)
                third=self.at_step(last,t,lt,(*pool.arg(summed),stored),M,(v,lv,both))
                s1=self.next_state(pool,x,a,b,u,one)
                s2=self.next_state(pool,x,d,e,r,two)
                s3=self.next_state(pool,x,summed,m,v,third)
                prev=pool.match(plusF(b,e),m,prior)
                begin=pool.add(flip(s1),flip(s2))
                mid=pool.vary('+',pool.vary('*',prev,x,1),summed,1)
                bridge=pool.eq(pool.term(F.last(begin)),pool.term(F.first(mid)))
                return done(t,pool,combine(begin,bridge,mid,s3))
            reads=[(left0,t,a),(self.entry(w),suc(t),b),
                   (right0,t,d),(self.entry(z),suc(t),e),(self.entry(h),suc(t),m)]
            return conclude(t,self.reads(reads,got))
        return inst(self.down(goal,terminal(),step),W.Z,at(D.zgt,c))

    def agreement_zero(self,left0,right0,f,table,x,lx,y,ly,left_value,right_value):
        w,z,h,r=vs(3109,4)
        def first_scan(_,one):
            def second_scan(_,two):
                lscan,u=split(one)
                rscan,v=split(two)
                def third_scan(lh,scan):
                    claim=self.transfer_sum(left0,right0,f,table,x,lx,w,lscan,z,rscan,h,scan)
                    def end(lr,hit):
                        sum0=apply(many(claim,(y,ly),(y,ly),(r,lr)),u,v,hit)
                        pool=self.ops.pool([(y,ly),(r,lr)])
                        same=pool.match(plusF(y,y),r,sum0)
                        zero=trans(flip(same),pool.law('++',y))
                        return pool.finish(rw(zero,lambda s:self.row(h,W.Z,s),hit))
                    at_zero=self.obtain(self.entry(h),W.Z,r,end)
                    return give(self.vanishes(f,x),h,lh,pair(scan,at_zero))
                return get(self.trace(self.entry(f),x,lx),h,third_scan)
            return get(right_value,z,second_scan)
        return get(left_value,w,first_scan)

    def zero_agrees(self,left0,right0,f,table,zero,j,lj,i,li):
        src=self.difference(left0,right0)
        stored=self.stored(f,src,table,j,lj,i,li)
        entry=inst(inst(zero,j,lj),i,li)
        eq=together(entry,stored)
        return prove_by_contra(src(j,i),use(proj(eq,1),hyp(src(j,i))),self.zero_bit(i))

    def agreement_lemma(self):
        a,b,x,y,f=vs(3113,5)
        left0,right0=self.entry(a),self.entry(b)
        src=self.difference(left0,right0)
        lx,ly,A,B=given([LT(x,self.p),LT(y,self.p),self.evaluate(left0,x,y),self.evaluate(right0,x,y)])
        def body(f):
            overlap=chain(A.f,B.f,self.vanishes(f,x))
            return AND(self.packed(src,f),every([(x,self.p),(y,self.p)],overlap))
        goal=Bex(f,self.U,body(f))
        def built(lf,row):
            table=proj(row,1)
            root=self.agreement_zero(left0,right0,f,table,x,lx,y,ly,A,B)
            common=intro_all([(x,self.p),(y,self.p)],intros([A.f,B.f],root))
            return give(goal,f,lf,pair(table,common))
        return gens([a,b],get(self.encode(src),f,built))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    args=vs(3053,5)
    vec=Differences(b,Radix(b,0),*args)
    result=vec.agreement_lemma()
    finish(close(args,[*vec.inputs(),vec.ops.field,vec.ops.xor],result))


if __name__=='__main__':prove(*sys.argv[1:])
