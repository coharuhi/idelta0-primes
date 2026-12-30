"""One unconditional existence theorem for all the numerical hypotheses
of the scheduled merge, in exactly their order of use.
"""
from reader_sizes import *


def existential(args,proof):
    for x in reversed(args):proof=W.choose(W.E(x,proof.f),x,proof)
    return proof


def consume(proof,args,fn):
    if not args:return fn(proof)
    return W.unpack(proof,args[0],lambda p:consume(p,args[1:],fn))


class Parameters:
    def __init__(self):
        self.n,self.X,self.H0,self.B=V(7663),V(1900),V(1901),V(1903)
        self.e,self.U,self.Y=vs(2861,3)
        self.A,self.J,self.Q=V(4860),V(4902),V(7664)
        self.witnesses=[self.X,self.H0,self.e,self.U,self.A,self.J,self.Q,self.Y]
        self.h=mul(num(6),self.e)
        self.r=twice(self.h)
        self.pitch=mul(num(5),self.r)
        self.w=mul(num(12),self.h)
        H0,U,w,X,Y=self.H0,self.U,self.w,self.X,self.Y
        self.p,self.N,self.T,self.err,self.E0=sizes(H0,U,w)
        self.q,self.P=sq(H0),sq(self.p)
        self.L=prod(self.P,self.q,self.q)
        self.readers=reader_terms(H0,X,w,self.T,Y)
        base,grid,codes=origins(X)
        self.mapping={
            4000:H0,4006:self.N,4860:self.A,4902:self.J,4903:w,4904:self.E0,
            6000:self.T,6001:self.err,6101:H0,6302:sq(U),6409:codes,
            6550:self.readers[0],6551:self.readers[1],6552:self.readers[2],
            6554:self.readers[3],6555:self.readers[4],6556:self.readers[5],
            7120:w,7121:sq(U),7350:Y,7380:base,7420:grid,7430:self.pitch,
            7470:self.r,7664:self.Q,8120:self.r,8121:self.q}


class Tuning(Parameters):
    def __init__(self,b,zones=False,outputs=False):
        super().__init__()
        self.zones=zones
        if outputs:self.mapping[6480]=self.H0
        self.count=(53 if zones else 51)+(3 if outputs else 0)
        self.reader_count=self.count-32
        self.b=b
        self.g=Growth(b)
        self.heights=Heights(self.g)
        self.sixth=Sixth(self.g)
        self.stages=Stages(self.g).lemma()
        self.costs=Budget(b).prove()
        self.read=ReaderSizes(self.g).lemma(zones,outputs)

    def ratio(self):
        b=self.b
        h,H0=self.h,self.H0
        A=self.A
        i,u,v=vs(2887,3)
        goal=Bex(A,suc(H0),EQ(four0(A),three(H0)))
        power,two=given([b.place(h,H0),LE(num(2),h)])
        def length(i,eq):
            index=trans(b.norm(suc(suc(i)),add(num(2),i)),eq)
            high=rw(flip(index),lambda n:b.place(n,H0),power)
            def down(_,data):
                middle,first=split(data)
                def end(_,record):
                    _,second=split(record)
                    both=trans(first,lift(second,twice))
                    below=b.derive(three(v),four0(v),pa(5,v))
                    exact=trans(b.norm(four0(three(v)),three(four0(v))),lift(flip(both),three))
                    return give(goal,three(v),under(right(flip(both),below)),exact)
                return get(law(b.prev,i,u,middle),v,end)
            return get(law(b.prev,suc(i),H0,high),u,down)
        return intros([power.f,two.f],gap_above(two,i,length))

    def window(self):
        b=self.b
        m,t=vs(2890,2)
        n,H0,X,U=self.n,self.H0,self.X,self.U
        A,Q,J,Y=self.A,self.Q,self.J,self.Y
        e,h,r,w,pitch=self.e,self.h,self.r,self.w,self.pitch
        facts=[b.place(m,t),LT(suc(n),twice(t)),self.heights.conditions(m,e,H0,X)]
        low,above,details=given(facts)
        large,pl,top,threshold,budget=split(details,5)
        pe=lt_le(positive_num(64),large)
        ph=product(positive_num(6),pe)
        pw=product(positive_num(12),ph)
        two=b.derive(num(2),h,P.scale(num(6),one_le(pe)),pa(5,num(4)))
        limit=le_le(large,b.derive(e,r,P.scale(num(11),pa(5,e))))
        width=b.norm(w,mul(num(6),r))
        plU=law(self.sixth.statement(*vs(2843,2)),e,H0,large,pl)
        def root(lu,result):
            at_u,match,paid,wide=split(result,4)
            self.wide=wide
            self.footprint=[large,pl,at_u,match,paid,threshold,top]
            costs=law(self.costs,H0,U,w,pw,match,paid,wide)
            self.values=split(costs,12)
            short=self.values[4]
            T=self.T
            under0=le_le(D.in_sum(T,T),short)
            seeds=law(self.g.products.locate(H0,X,top),T,under0)
            stages=law(self.stages,n,m,t,H0,X,r,w,pitch,low,above,top,budget,limit,width,refl(pitch),wide)
            def padded(_,ratio):
                def chosen(lj,lq,record):
                    stage=split(record,6)
                    def seed(ly,small):
                        return self.choose_more(lambda:finish(small))
                    def finish(small):
                        rows=self.assemble(*self.values,ratio,stage,small,pw)
                        assert len(rows)==self.count
                        numeric=intro_all([(self.B,X)],pack(*rows))
                        proof=pack(*self.footprint,ratio,numeric)
                        return existential(self.witnesses,proof)
                    return get(seeds,Y,seed)
                return wrap_ex(stages,[J,Q],chosen)
            return get(apply(self.ratio(),pl,two),A,padded)
        return close([m,t,e,H0,X],facts,get(plU,U,root))

    def choose_more(self,fn):return fn()

    def assemble(self,drift,isolate,allowance,square,short,two_p,Hp,ph,pu,pt,fit,two,ratio,stage,seed,pw):
        b=self.b
        n,H0,X,U=self.n,self.H0,self.X,self.U
        A,Q,J,Y=self.A,self.Q,self.J,self.Y
        e,h,r,w,pitch=self.e,self.h,self.r,self.w,self.pitch
        p,N,T,P0,q=self.p,self.N,self.T,self.P,self.q
        large,pl,at_u,match,paid,threshold,top=self.footprint
        scale,above,cover,stages,window,count=stage
        lb=hyp(LT(self.B,X))
        reader=law(self.read,h,H0,X,w,T,Y,self.B,pl,top,refl(w),seed,lb,two,fit,pt,pw)
        readings=split(reader,self.reader_count)
        *numeric,domain,space,bank,tables,tests,brief,grid=readings[:19]
        assert len(numeric)==12
        digit=law(self.g.product,h,H0,pl,h,H0,pl)
        limit=mul(p,mul(p,p))
        bound=b.adj(P.scale(p,le_le(D.factor(product(ph,ph),sq(H0)),
                              D.factor(product(product(ph,ph),product(ph,ph)),p))),N,limit)
        cost=same_le(b.norm(mul(q,N),P0))
        pq=b.norm(mul(q,q),p)
        trial=rw(b.norm(mul(p,P0),self.L),lambda z:b.place(w,z),domain)
        # 2 H Q + 4n <= 3 H Q = 4 A Q.
        source=add(mul(H0,Q),twice(n))
        dest=twice(mul(A,Q))
        cap=b.derive(mul(num(2),source),mul(num(2),dest),cover,D.factor(ph,Q),
                     P.scale(Q,same_le(flip(ratio))))
        room=cancel_times(positive_num(2),cap)
        design=right(b.norm(sq(cube(U)),mul(sq(U),sq(sq(U)))),same_le(flip(match)))
        lower=D.factor(positive_num(5),r)
        return [ph,pa(15,H0),bound,cost,pa(15,H0),same_le(ratio),drift,stages,pa(15,self.E0),
                two_p,Hp,isolate,allowance,square,*numeric,top,domain,pw,product(pu,pu),design,
                space,bank,seed,refl(T),tables,tests,brief,grid,window,count,trial,
                b.norm(add(pitch,r),w),lower,digit,scale,above,room,digit,pq,refl(N),*readings[19:]]

    def lemma(self):
        outer=self.heights.cover(self.n)
        rule=self.window()
        m,t,e,H0,X=vs(2892,5)
        def size(lm,lt,data):
            known,exist=split(data)
            return consume(exist,[e,H0,X],lambda body:law(rule,m,t,e,H0,X,*split(known),body))
        return gen(self.n,wrap_ex(outer,[m,t],size))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    finish(Tuning(b).lemma())


if __name__=='__main__':prove(*sys.argv[1:])
