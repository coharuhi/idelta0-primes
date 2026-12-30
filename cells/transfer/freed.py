"""Use a single large tick to extract an unbalanced choice test.
The proof counts over P seeds and p^3 readings in two separate sums.
"""
from bias import *


class Freed(Paired,Drift):
    def __init__(self,C):
        Drift.__init__(self,C)
        self.column_laws=self.laws[-2]
        self.init_pairs()
        k,u=vs(6050,2)
        self.axis=self.build('free row sums',[k,u],pa(15,self.D),self.contents(k,u),1)
        self.margin=twice(mul(self.T0,self.err))

    def links_to_pair(self,one,two,omega):
        # Entries of a connection are two count columns on the sample.
        # Move the first into the left member and the right into the second.
        u,g=vs(6052,2)
        f=probe(self.C,self.address(one[0],u),one[1])
        h=probe(self.C,self.address(two[0],u),two[1])
        left=Ball(u,self.P,IF(f,probe(self.C,g,u)))
        right=Ball(u,self.P,IF(probe(self.C,suc(g),u),h))
        return Ball(omega,self.D,Bex(g,self.C.codes,conj(self.seen(self.T0,g),left,right)))

    def data(self,l,r,a):
        c,u,omega=vs(6054,3)
        k=self.address(c,u)
        long=Ball(u,self.P,AND(LT(k,self.C.codes),self.long(k)))
        pre=self.links_to_pair((l,a),(c,omega),omega)
        post=self.links_to_pair((suc(c),omega),(r,a),omega)
        return Bex(c,self.C.codes,conj(long,pre,post))

    def bridges(self):
        j,t,a=vs(6057,3)
        def side(post):
            s,r=self.slot(j,t,post),self.slot(j,suc(t),post)
            if post:s,r=r,s
            return every([(j,self.J if post else suc(self.J)),(t,self.w),(a,self.L)],self.data(s,r,a))
        return given([side(False),side(True)])

    def row_increment(self,k,u,lu,first):
        def terms(x,y,d):return (y,add(x,d)) if first else (add(x,d),y)
        def local(a,la,done):
            col=self.col(k,a)
            def vals(A,B):
                def act(p):
                    inc=self.at_mask(k,a).value(u,p)
                    d=self.observed(self.address(k,u)).value(a,p)
                    e=col.step(u,lu,B,A,inc)
                    return done([A,B,d],same_le(e if first else flip(e)))
                return decide(probe(self.C,self.address(k,u),a),act,act)
            return read([(col,u,V(6060)),(col,suc(u),V(6061))],vals)
        cols=[self.axis(k,u),self.axis(k,suc(u)),self.plain(self.address(k,u))]
        return linear(self.C,self.D,cols,terms,local)

    def long_bound(self,c,marked,no):
        C,D,n=self.C,self.D,self.P
        u=V(6062)
        bias=twice(mul(self.p,self.err))
        def terms(t,x,y):return x,add(y,mul(t,bias))
        def first(xs):
            def local(a,la,done):
                col=self.col(c,a)
                return read([(col,W.Z,V(6067))],lambda A:done([A],same_le(col.zero(A))))
            base=linear(C,D,[self.axis(c,W.Z)],lambda x:(x,W.Z),local)
            x,y=xs
            return C.derive(*terms(W.Z,x[0],y[0]),take(base,x),pa(5,y[0]))
        def advance(lu,prev,old,now):
            k1,k2=self.address(c,u),self.address(suc(c),u)
            lk,tag=split(inst(marked,u,lu))
            def ready(X,Y):
                low=take(self.row_increment(c,u,lu,True),old[0],now[0],X)
                high=take(self.row_increment(suc(c),u,lu,False),old[1],now[1],Y)
                x,y=X[0],Y[0]
                f=rw(C.norm(k2,add(k1,n)),lambda key:self.plain(key).graph(D,y),Y[2])
                bad=hyp(LT(add(y,bias),x))
                exhibit=self.exhibit(k1,add(k1,n),D,bias,X,(y,Y[1],f),bad)
                fail=give(-no.f,k1,lk,pair(tag,exhibit))
                inc=prove_by_contra(bad.f,fail,no)
                return C.derive(*terms(suc(u),now[0][0],now[1][0]),prev,inc,low,high)
            return read([(self.plain(k1),D,V(6068)),(self.plain(k2),D,V(6069))],ready)
        columns=lambda t:[(self.axis(k,t),D) for k in (c,suc(c))]
        return fold(n,u,6063,columns,terms,first,advance)

    def bit_column(self,k,a):return self.col(k,a),self.at_mask(k,a)

    def side(self,k,a,A,c,bridge,paired,post):
        """For each free row value, use the same short-list estimate."""
        domain,n,C=self.D,self.P,self.C
        def terms(t,y):
            val=mul(t,A[0])
            x,y=(y,val) if post else (val,y)
            return x,add(y,mul(t,self.margin))
        def local(omega,lo,done):
            g=V(6070)
            shifted=self.bit_column(c,omega)
            source=self.bit_column(k,a)
            left0,right0=(shifted,source) if post else (source,shifted)
            def member(lg,data):
                seen,before,after=split(data,3)
                fwd=compare_rows(C,n,left0,self.brief(g),before)
                rev=compare_rows(C,n,self.brief(suc(g)),right0,after)
                spread=use(inst(paired,g,lg),seen)
                def ready(Y,U,V0):
                    start,end=(Y,A) if post else (A,Y)
                    inc=le_le(take(fwd,start,U),le_le(take(spread,U,V0),
                                                     D.add_r(take(rev,V0,end),self.margin)))
                    return done([Y],C.adj(inc,*terms(W.O,Y[0])))
                return read([(shifted[0],n,V(6071)),(self.plain(g),n,V(6072)),
                             (self.plain(suc(g)),n,V(6073))],ready)
            return get(inst(bridge,omega,lo),g,member)
        return affine(C,domain,[self.axis(c,n)],terms,local,6090)

    def tick(self,paired,no):
        l,r,a,x,y,c=vs(6074,6)
        C,n,D=self.C,self.P,self.D
        src=self.col(l,a).given(n,x)
        dst=self.col(r,a).given(n,y)
        data=hyp(Freed.data(self,l,r,a))
        def opening(_,record):
            marked,pre,post=split(record,3)
            whole=self.long_bound(c,marked,no)
            left0=self.side(l,a,src,c,pre,paired,False)
            right0=self.side(r,a,dst,suc(c),post,paired,True)
            def ready(A,B):
                le=C.derive(mul(D,x),mul(D,add(y,self.E)),take(whole,A,B),take(left0,A),
                            take(right0,B),P.scale(D,self.price0))
                return cancel_times(product(C.high[2],C.high[3]),le)
            return read([(self.axis(c,n),D,V(6080)),(self.axis(suc(c),n),D,V(6081))],ready)
        result=get(data,c,opening)
        stats('free a row')
        return close([l,r,a],[data],claim([src,dst],result))

    def consequence(self):
        assumptions=self.assumptions()
        large=apply(self.force(),*assumptions)
        low,more=self.structure()
        bridges=self.bridges()
        short,long=self.short_failure(),self.long_failure()
        ns,nl=hyp(-short),hyp(-long)
        paired=self.compare_pairs(low,more,ns)
        stable=self.tick(paired,nl)
        j,t,a,x,y=vs(6082,5)
        def branch0(post,side):
            def ready(lj,lt,la,bx,by,data):
                X,Y,bad=split(data,3)
                k,l=self.slot(j,t,post),self.slot(j,suc(t),post)
                if post:k,l=l,k
                local=many(bridges[int(post)],(j,lj),(t,lt),(a,la))
                le=take(use(at(stable,k,l,a),local),(x,bx,X),(y,by,Y))
                return prove_by_contra(nl.f,bad,le)
            return wrap_ex(hyp(side),[j,t,a,x,y],ready)
        choice=cases(large,branch0(False,W.expr[large.f][1]),branch0(True,W.expr[large.f][2]))
        result=decide(short,lambda p:ors(p,long),lambda _:ors(choice,short,False))
        return close([],[*assumptions,low,more,*bridges],result)

    def all_inputs(self):return [*self.numerical(),self.price0]
    def all_parameters(self):return [*self.parameters(),self.T0,self.err,self.mark,self.long_mark]


def prove(C):
    t=Freed(C)
    rows=close([C.offset,t.M],[t.lm],t.laws[0])
    out=pack(rows,t.column_laws,t.raw_laws,t.consequence())
    return close(t.all_parameters(),t.all_inputs(),out)


if __name__=='__main__':export(prove,*sys.argv[1:])
