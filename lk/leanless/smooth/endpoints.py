"""Join four rows at each sample index. The second parent translate
interchanges the two lifts of a residue. All four rows use one index.
"""
from leanless.smooth.iterate import *
from leanless import interval as I


def holding(bit,v,truth,yes):
    a=truth if yes else hyp(bit)
    b=hyp(-bit) if yes else truth
    return pair(intro(bit,refl(v) if yes else absurd(a,b,EQ(v,W.O))),
                intro(-bit,absurd(a,b,EQ(v,W.Z)) if yes else refl(v)))


class Endpoints(Iterate):
    def begin_tree(self,c,w,C):
        self.C,self.w,self.code=C,w,c
        Z,O=W.Z,W.O
        M,n=self.M,self.n
        self.K=doublings(O,16)
        self.valid0=hyp(self.valid(c,self.K,M))
        self.flat0=hyp(self.span(c,self.K,M,w))
        self.precise=hyp(LT(mul(C,w),M))
        self.pm0=le_lt(pa(5,mul(C,w)),self.precise)
        I.O,I.Z,I.n,I.c,I.M,I.B,I.pm=O,Z,n,C,M,self.B,self.pm0
        I.norm,I.adj,I.derive=setup_normal([C,M])
        self.floor0,self.floor1=I.rounds()
        self.rounded=I.rounded_join()
        self.main=[self.valid0,self.flat0,self.precise]
        return self

    def row(self,l,a,x=None):
        return [self.code,self.K,self.M,label(self.n,l,a),W.Z if x is None else x]

    def product_point(self,l,a,x,z,t,ll,la,pa0,lt,lz,hit):
        row=self.row(l,a,x)
        first=law(self.point,*row,t,z,self.valid0,lt,lz,hit)
        desc=law(self.at_label,l,a,add(x,z),ll,la,pa0)
        return compose(first,desc)

    def fixed_row(self,yes):
        M,n,B=self.M,self.n,self.B
        Z,O=W.Z,W.O
        t,v,y,l,a=vs(900,5)
        row=self.row(l,a)
        z=O if yes else Z
        def bit(t):return self.bit(*row,t)
        bits=hyp(Ball(t,M,bit(t) if yes else -bit(t)))
        lv=hyp(LT(v,B))
        def inv(t):return IF(LE(t,M),Ball(v,B,IF(self.graph(row,t,v),EQ(v,t if yes else Z))))
        def make(t,p):return intro(LE(t,M),intro_all([(v,B)],intro(self.graph(row,t,v),p)))
        initial=make(Z,self.init0(row,lv,hyp(self.graph(row,Z,v))))
        small=lt_le(at(D.gt,t),hyp(LE(suc(t),M)))
        def advance(ly,g):
            eq=law(hyp(inv(t)),weak_lt(small),y,ly,g)
            delta=holding(bit(t),z,inst(bits,t,small),yes)
            change=self.tick(row,small,lv,hyp(self.graph(row,suc(t),v)),ly,g,self.T.one if yes else self.T.width,delta)
            after=trans(change,lift(eq,lambda a:add(a,z)))
            return after if yes else trans(after,pa(1,Z))
        next0=make(suc(t),get(self.exists(row,t),y,advance))
        final=law(induction(t,inv(t),initial,next0),M,pa(15,M))
        return close([l,a],[bits],final)

    def endpoints(self):
        n,B,M,C=self.n,self.B,self.M,self.C
        Z,O=W.Z,W.O
        t,z,l,p=vs(900,4)
        ll,lt,lp=given([LT(l,n),LT(t,M),LT(p,B)])
        k=V(1945)
        def create(root,yes):
            L0,a=(Z,n) if root else (l,O)
            row=self.row(L0,a)
            bit=self.bit(*row,t)
            cond=hyp(Ball(k,n,R(k,column()) if yes else -R(k,column())) if root else (R(l,column()) if yes else -R(l,column())))
            def position(lz,g):
                hit=proj(g,0)
                lo=self.pn if root else ll
                up=at(D.gt,n) if root else under(one_le(self.pn))
                positive=self.pn if root else pa(6)
                eq=self.product_point(L0,a,Z,z,t,lo,up,positive,lt,lz,hit)
                if root:
                    const=proj(law(self.constant,n,add(Z,z),column(),self.dy),int(yes))
                    target=-D.data(const)[0]
                    _,y,_=W.expr[-target]
                    full=use(const,intro_all([(y,n)],inst(cond,y,hyp(LT(y,n)))))
                    if yes:return use(proj(eq,1),full)
                    return prove_by_contra(bit,use(proj(eq,0),hyp(bit)),full)
                base=compose(eq,law(self.unit,n,l,add(Z,z),column(),self.dy))
                if yes:return use(proj(base,1),cond)
                return prove_by_contra(bit,use(proj(base,0),hyp(bit)),cond)
            bits=intro_all([(t,M)],get(inst(self.valid0,t,lt),z,position))
            f=hyp(self.done(*row,p))
            eq=law(self.constants[yes],L0,a,bits,p,lp,f)
            price=C if yes else Z
            times=I.norm(mul(C,M if yes else Z),mul(M,price))
            low=trans(lift(eq,lambda j:mul(C,j)),times)
            high=H(flip(D.succmul(M,price)),L(pa(1,mul(M,price)),D.add_l(mul(M,price),self.pm0)))
            value=pair(same_le(flip(low)),L(flip(low),high))
            return close([p] if root else [l,p],[cond,lp,f] if root else [ll,cond,lp,f],value)
        self.constants={yes:self.fixed_row(yes) for yes in (True,False)}
        self.extreme={(root,yes):create(root,yes) for root in (False,True) for yes in (True,False)}
        return self

    def join(self):
        n,B,M=self.n,self.B,self.M
        Z,O=W.Z,W.O
        l,a,h,d,t,z=vs(910,6)
        ys=vs(916,4)
        ps=vs(920,4)
        ds=vs(924,4)
        j=V(2280)
        from divisors import dvd
        shape=conj(LT(Z,h),dvd(h,n),EQ(a,mul(h,d)),
                   Ball(j,suc(n),IF(AND(dvd(j,n),dvd(j,a)),LE(j,h))))
        pa0,legal,param=given([LT(Z,a),LE(add(l,twice(a)),n),shape])
        fit=le_le(right(pa(3,twice(a),l),D.in_sum(twice(a),l)),legal)
        little=le_le(D.in_sum(a,a),fit)
        ll=lt_le(add_pos_left(l,twice_pos(pa0)),legal)
        ln=lt_le(add_pos_left(add(l,a),pa0),left(flip(pa(2,l,a,a)),legal))
        rows=[self.row(l,twice(a)),self.row(l,twice(a),h),self.row(l,a),self.row(add(l,a),a)]
        current=given([LT(y,B) for y in ys])
        def tags(t):return [self.graph(r,t,y) for r,y in zip(rows,ys)]
        align=EQ(add(*ys[:2]),add(*ys[2:]))
        bounds=[(y,B) for y in ys]
        def inv(t):return IF(LE(t,M),every(bounds,chain(*tags(t),align)))
        def make(t,p):return intro(LE(t,M),intro_all(bounds,intros(tags(t),p)))
        zeros=[self.init0(r,ly,hyp(g)) for r,ly,g in zip(rows,current,tags(Z))]
        at0=trans(P.both(*zeros[:2],add),flip(P.both(*zeros[2:],add)))
        first=make(Z,at0)
        lt=lt_le(at(D.gt,t),hyp(LE(suc(t),M)))
        prev=use(hyp(inv(t)),weak_lt(lt))
        def position(lz,g):
            hit=proj(g,0)
            def same(l0,a0,x,ll,la,pos):
                f=self.product_point(l0,a0,x,z,t,ll,la,pos,lt,lz,hit)
                target=z if x==Z else add(z,x)
                return rw(self.norm(add(x,z),target),lambda j:iff(self.bit(*self.row(l0,a0,x),t),source(n,l0,a0,j)),f)
            EQs=[same(l,twice(a),x,ll,under(fit),twice_pos(pa0)) for x in (Z,h)]
            EQs.extend([same(l,a,Z,ll,under(little),pa0),same(add(l,a),a,Z,ln,under(little),pa0)])
            def loop(k,limits,data):
                if k<4:
                    return get(self.exists(rows[k],t),ps[k],lambda l,g:loop(k+1,limits+[l],data+[g]))
                if k<8:return self.digit(rows[k-4],t,ds[k-4],lambda l,g:loop(k+1,limits+[l],data+[g]))
                lp,ld=limits[:4],limits[4:]
                gs,gd=data[:4],data[4:]
                before=apply(many(prev,*zip(ps,lp)),*gs)
                actual=[transfer_bit(p,g) for p,g in zip(EQs,gd)]
                delta=law(self.digits,n,a,h,d,l,z,column(),*ds,self.dy,pa0,param,fit,*actual)
                cs=[self.tick(r,lt,current[i],hyp(tags(suc(t))[i]),lp[i],gs[i],ld[i],gd[i]) for i,r in enumerate(rows)]
                et=P.both(before,delta,add)
                return combine(P.both(*cs[:2],add),four(ps[0],ds[0],ps[1],ds[1]),
                         et,four(ps[2],ps[3],ds[2],ds[3]),flip(P.both(*cs[2:],add)))
            return loop(0,[],[])
        next0=make(suc(t),get(inst(self.valid0,t,lt),z,position))
        result=law(induction(t,inv(t),first,next0),M,pa(15,M))
        self.equal=close([l,a,h,d],[pa0,legal,param],result)
        return self


def test(depth):
    raw=build_count('endpoints',depth)
    T=Tape(vs(650,4))
    n,u,M,c,w,C=vs(654,6)
    S=Endpoints(T,n,sample_size(u)).widths().from_point().begin(raw,M,depth).tight()
    S.begin_tree(c,w,C).endpoints().join()
    finish(close([*T.pars,n,u,M,c,w,C],[*T.assumptions,*S.conditions,S.dy,*S.main],pack(*S.extreme.values(),S.equal)))


if __name__=='__main__':test(int(sys.argv[1]))
