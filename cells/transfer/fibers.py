"""Separate pairs of surviving holes into regular and exceptional points."""
from shear import *
from xor_shift import dy


class Fibers(Shear):
    def ordinary(self,h,k,x):
        u,d,a,b,e,f=vs(2611,6)
        args=[(u,self.p),(d,self.q),(a,self.p),(b,self.p),(e,self.q),(f,self.q)]
        rule=chain(self.evaluated(h,x,a,e),self.evaluated(k,x,b,f),
                   self.f.read(a,e,u,d),self.f.read(b,f,u,d),-EQ(a,b))
        return every(args,rule)

    def evaluated_at(self,h,x,a,e,le,data,z,g,r,lg,lr,eq):
        Z,v=vs(2617,2)
        def witness(_,lv,both):
            other,paint=split(both)
            high,digit=self.parts_equal(h,Z,e,v,le,lv,other,z,g,r,lg,lr,eq)
            color=rw(high,lambda k:self.palette.paint(x,k,a),paint)
            return color,digit
        def found(lz,lv,p):return pair(*witness(lz,lv,p))
        return split(wrap_ex(data,[Z,v],found))

    def exceptions(self,F,select,apart,word,h,k,lh,lk,one,two,distinct,power,separate):
        # If both high quotients coincide, agreement would force equal digits
        # and hence equal earlier quotients. In this case any code suffices.
        poly,x=vs(2619,2)
        u,d,a,b,e,f=vs(2611,6)
        args=[(u,self.p),(d,self.q),(a,self.p),(b,self.p),(e,self.q),(f,self.q)]
        lu,ld,la,lb,le,lf=given([LT(y,n) for y,n in args])
        first,second,read0,read1=given([self.evaluated(h,x,a,e),self.evaluated(k,x,b,f),
                                        self.f.read(a,e,u,d),self.f.read(b,f,u,d)])
        lx,away,equal=given([LT(x,self.p),-F.zero(poly,x),EQ(a,b)])
        goal=Bex(poly,F.U,AND(F.at_degree(poly,F.d),
                    Ball(x,self.p,IF(away.f,self.ordinary(h,k,x)))))
        def left0(z,lz,g,lg,r,lr,eq):
            def right0(w,lw,j,lj,v,lv,other):
                yellow,eg=self.evaluated_at(h,x,a,e,le,first,z,g,r,lg,lr,eq)
                red,fj=self.evaluated_at(k,x,b,f,lf,second,w,j,v,lj,lv,other)
                def choose(rule,fn):
                    def polynomial(lp,data):
                        degree,zeroes=split(data)
                        diff=fn(zeroes)
                        value=intros([first.f,second.f,read0.f,read1.f],diff)
                        ok=intro_all(args,value)
                        holds=intro_all([(x,self.p)],intro(away.f,ok))
                        return give(goal,poly,lp,pair(degree,holds))
                    return get(rule,poly,polynomial)
                def same(same0):
                    moved=rw(flip(equal),lambda c:self.f.read(c,f,u,d),read1)
                    perm=law(self.perm,a,u,e,le,f,lf,d,ld,d,ld,read0,moved)
                    match=use(proj(perm,1),refl(d))
                    digit=combine(flip(eg),match,fj)
                    index=add(mul(self.q,z),g)
                    index2=add(mul(self.q,w),j)
                    aligned=trans(lift(same0,lambda c:add(mul(self.q,c),g)),
                                  lift(digit,lambda r:add(mul(self.q,w),r)))
                    I=pair(*D.under(self.t,h,self.pt,index,r,lr,eq))
                    J=pair(*D.under(self.t,k,self.pt,index2,v,lv,other))
                    both=rw(flip(aligned),lambda c:interval(k,self.t,c),J)
                    clash=law(apart,word,h,k,index,power,one,two,I,both)
                    impossible=prove_by_contra(equal.f,clash,distinct)
                    any0=use(many(separate,(h,lh),(k,lk)),distinct)
                    return choose(any0,lambda _:impossible)
                def different(neq):
                    spec=use(many(separate,(z,lz),(w,lw)),neq)
                    def check_point(zeros):
                        moved=rw(flip(equal),lambda c:self.palette.paint(x,w,c),red)
                        bad=use(many(zeros,(x,lx),(a,la)),pair(yellow,moved))
                        return prove_by_contra(equal.f,bad,away)
                    return choose(spec,check_point)
                return decide(EQ(z,w),same,different)
            return self.split(k,lk,vs(2625,4),right0)
        return self.split(h,lh,vs(2621,4),left0)

    def label(self,h,k,x,u,v):
        a,b,e,f=vs(2629,4)
        args=[(a,self.p),(b,self.p),(e,self.q),(f,self.q)]
        body=conj(self.evaluated(h,x,a,e),self.evaluated(k,x,b,f),self.f.label(a,b,u,v))
        return some(args,body)

    def collision(self,h,k,x,u,d):
        s=self.index(x,u,d)
        return AND(self.reading(h,s),self.reading(k,s))

    def unique(self,h,k,x,u,v):
        w,g=vs(2633,2)
        test=chain(self.collision(h,k,x,w,g),self.label(h,k,x,w,v),EQ(u,w))
        return every([(w,self.p),(g,self.q)],test)

    def result(self,h,k,x,u):
        v=V(2635)
        return Bex(v,self.B,AND(self.label(h,k,x,u,v),self.unique(h,k,x,u,v)))

    def safe_label(self):
        h,k,x,u,d=vs(2636,5)
        lu,ld,safe,hit=given([LT(u,self.p),LT(d,self.q),self.ordinary(h,k,x),
                              self.collision(h,k,x,u,d)])
        target=self.result(h,k,x,u)
        w,g,v=vs(2633,3)
        lw,lg,also,tag=given([LT(w,self.p),LT(g,self.q),self.collision(h,k,x,w,g),
                               self.label(h,k,x,w,v)])
        def left0(a,la,e,le,one,r):
            def right0(b,lb,f,lf,two,s):
                data=many(safe,(u,lu),(d,ld),(a,la),(b,lb),(e,le),(f,lf))
                ne=apply(data,one,two,r,s)
                def marked(lv,label):
                    proof=put(self.label(h,k,x,u,v),[(a,la),(b,lb),(e,le),(f,lf)],pack(one,two,label))
                    def at_left(c,lc,j,lj,ev,t):
                        eq,digit=split(law(self.resolved,h,x,c,j,a,e,lj,le,ev,one))
                        raw=rw(eq,lambda z:self.f.read(z,j,w,g),t)
                        moved=rw(digit,lambda z:self.f.read(a,z,w,g),raw)
                        def at_right(c1,lc1,j1,lj1,ev1,t1):
                            eq1,dig1=split(law(self.resolved,k,x,c1,j1,b,f,lj1,lf,ev1,two))
                            val=rw(eq1,lambda z:self.f.read(z,j1,w,g),t1)
                            other=rw(dig1,lambda z:self.f.read(b,z,w,g),val)
                            A,B,E,G=vs(2661,4)
                            def unpack(_,__,lE,lG,row):
                                m,n,lab=split(row,3)
                                first=proj(law(self.resolved,h,x,A,E,a,e,lE,le,m,one),0)
                                last=proj(law(self.resolved,k,x,B,G,b,f,lG,lf,n,two),0)
                                raised=rw(first,lambda z:self.f.label(z,B,w,v),lab)
                                actual=rw(last,lambda z:self.f.label(a,z,w,v),raised)
                                return law(self.charge,a,la,b,lb,u,lu,w,lw,e,f,d,g,v,
                                           ne,r,s,moved,other,label,actual)
                            return wrap_ex(tag,[A,B,E,G],unpack)
                        return self.recover(k,x,w,g,lw,lg,proj(also,1),vs(2656,5),at_right)
                    eq=self.recover(h,x,w,g,lw,lg,proj(also,0),vs(2651,5),at_left)
                    unique=intro_all([(w,self.p),(g,self.q)],intros([also.f,tag.f],eq))
                    return give(target,v,lv,pair(proof,unique))
                return get(law(self.available,a,la,b,lb,u,lu),v,marked)
            return self.recover(k,x,u,d,lu,ld,proj(hit,1),vs(2646,5),right0)
        result=self.recover(h,x,u,d,lu,ld,proj(hit,0),vs(2641,5),left0)
        return close([h,k,x,u,d],[lu,ld,safe,hit],result)

    def theorem(self,F,select,bits):
        word,h,k=vs(2665,3)
        lh,lk=given([LT(h,self.N),LT(k,self.N)])
        one,two,distinct=given([select.kept(word,h,self.t),select.kept(word,k,self.t),-EQ(h,k)])
        power,separate=given([dy(self.t),self.palette.separation(F)])
        bits.use_binary()
        apart=select.separate(bits,self.t)
        poly=self.exceptions(F,select,apart,word,h,k,lh,lk,one,two,distinct,power,separate)
        x,u,d=vs(2668,3)
        f=V(2671)
        lx,lu,ld,away,hit=given([LT(x,self.p),LT(u,self.p),LT(d,self.q),-F.zero(f,x),
                                 self.collision(h,k,x,u,d)])
        labels=self.safe_label()
        def certified(lf,data):
            deg,clear=split(data)
            safe=use(inst(clear,x,lx),away)
            tag=law(labels,h,k,x,u,d,lu,ld,safe,hit)
            valid=intro_all([(u,self.p),(d,self.q)],intro(hit.f,tag))
            proof=intro_all([(x,self.p)],intro(away.f,valid))
            entries=every([(u,self.p),(d,self.q)],IF(hit.f,self.result(h,k,x,u)))
            condition=Ball(x,self.p,IF(away.f,entries))
            target=Bex(f,F.U,AND(F.at_degree(f,F.d),condition))
            return give(target,f,lf,pair(deg,proof))
        charge=get(poly,f,certified)
        point=intros([one.f,two.f,distinct.f],charge)
        return gen(word,intro_all([(h,self.N),(k,self.N)],point))


def prove(C):
    s=Stored(C.kit)
    N,t,r,q,k,B,base,addr,Q,sections,C.codes,d,r0=vs(2603,8)+vs(2672,5)
    fq,fb=given([s.b.place(r,q),s.b.place(k,B)])
    f=Products(s,sq(sq(C.H)),q,r,B,k,base,fq,fb)
    palette=Palette(C,N,addr)
    view=Fibers(C,N,t,palette,f)
    view.prepare()
    F=Roots(C,d,r0)
    select=Survivors(C,Q,sections)
    freq=view.frequency(hyp(palette.defined()))
    proof=view.theorem(F,select,Bits(C))
    guards=[fq,fb,view.pt,dy(t),palette.defined(),palette.separation(F),f.defined(),f.cancel()]
    args=[N,t,r,q,k,B,base,addr,Q,sections,C.codes,d,r0,F.degree,F.zeros]
    return close(args,guards,pair(freq,proof))


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)
