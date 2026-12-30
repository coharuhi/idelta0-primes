"""Uniform covers for the reference and for pairs of prediction columns."""
from score_labels import *
from book import first_unique


class Competitors(ScoreLabels):
    def canonical(self,v):
        z=V(3180)
        agree=self.equivalent(self.entry(v),self.entry(z))
        return AND(LT(W.Z,v),-Bex(z,v,AND(LT(W.Z,z),agree)))

    def reference(self,request,u):
        z=V(3181)
        return AND(request(u),-Bex(z,u,request(z)))

    def value(self,v,x,z):return AND(self.canonical(v),self.at_value(v,x,z))

    def root(self,request,v,x):
        u,z=vs(3182,2)
        hit=conj(self.reference(request,u),self.canonical(u),-EQ(v,u),
                 self.at_value(v,x,z),self.at_value(u,x,z))
        return AND(self.canonical(v),some([(u,self.U),(z,self.p)],hit))

    def reverse_eq(self,v,w,same):
        j,i=vs(3118,2)
        lj,li=given([LT(j,self.c),LT(i,self.v)])
        return intro_all([(j,self.c),(i,self.v)],reverse(many(same,(j,lj),(i,li))))

    def unequal(self,v,w,cv,cw,diff):
        same=hyp(self.equivalent(self.entry(v),self.entry(w)))
        def fail(x,y,cx,cy,eq,ly):
            best=proj(cx,1)
            bad=give(-best.f,y,ly,pair(proj(cy,0),eq))
            return absurd(bad,best,EQ(v,w))
        eq=tri(v,w,lambda l:fail(w,v,cw,cv,self.reverse_eq(v,w,same),l),lambda e:e,
               lambda l:fail(v,w,cv,cw,same,l))
        return prove_by_contra(same.f,eq,diff)

    def collision_cover(self,v,w,cv,cw,diff,d,bound):
        src,dst=self.entry(v),self.entry(w)
        ne=self.unequal(v,w,cv,cw,diff)
        return apply(self.cover(src,dst,d),ne,self.under(src,dst,d,bound))

    def repetitions(self,request,d,pc,bound):
        v,_,f,x=vs(6726,4)
        s,u,z,h,k=vs(3184,5)
        active=Bex(s,self.p,self.root(request,v,s))
        lx,hit=given([LT(x,self.p),self.root(request,v,x)])
        def result(lf,deg,root):
            covers=intro_all([(x,self.p)],intro(hit.f,root))
            return give(Bex(f,self.U,AND(deg.f,covers.f)),f,lf,pair(deg,covers))
        def present(found):
            def at_s(_,data):
                cv,row=split(data)
                def choose(lu,lz,item):
                    ref,cu,apart,_,_=split(item,5)
                    cover=self.collision_cover(v,u,cv,cu,apart,d,bound)
                    def polynomial(lf,record):
                        deg,zeros=split(record)
                        def at_x(lh,lk,info):
                            actual,_,_,one,two=split(info,5)
                            eq=first_unique(h,u,actual,ref)
                            val=rw(eq,lambda a:self.at_value(a,x,k),two)
                            return apply(many(zeros,(x,lx),(k,lk)),one,val)
                        root=wrap_ex(proj(hit,1),[h,k],at_x)
                        return result(lf,deg,root)
                    return get(cover,f,polynomial)
                return wrap_ex(row,[u,z],choose)
            return get(found,s,at_s)
        def absent(no):
            bad=give(active,x,lx,hit)
            root=absurd(bad,no,self.vanishes(f,x))
            return get(self.constant_one(d,pc),f,lambda lf,deg:result(lf,deg,root))
        return intro_all([(v,self.U)],decide(active,present,absent))

    def pairs(self,request,ask,d,bound):
        v,w,f,x,t,u=vs(6726,6)
        s=V(6225)
        def active(v):return Bex(s,self.p,self.root(request,v,s))
        av,aw,diff=given([active(v),active(w),-EQ(v,w)])
        def known(row):return get(row,s,lambda _,data:proj(data,0))
        cover=self.collision_cover(v,w,known(av),known(aw),diff,d,bound)
        one,two=split(self.charges(ask,v,w))
        a=V(3175)
        def polynomial(lf,data):
            deg,zeros=split(data)
            lx,clear,la=given([LT(x,self.p),-self.vanishes(f,x),LT(a,self.p)])
            eq=hyp(AND(self.at_value(v,x,a),self.at_value(w,x,a)))
            zero=apply(many(zeros,(x,lx),(a,la)),*split(eq))
            distinct=intro_all([(a,self.p)],prove_by_contra(eq.f,zero,clear))
            rule=use(inst(two,x,lx),distinct)
            lu=hyp(LT(u,self.p))
            second=intro_all([(x,self.p)],intro(clear.f,intro_all([(u,self.p)],inst(rule,u,lu))))
            lt=hyp(LT(t,self.P))
            first=intro_all([(t,self.P)],inst(one,t,lt))
            out=pack(deg,first,second)
            return give(Bex(f,self.U,out.f),f,lf,out)
        proof=intros([av.f,aw.f,diff.f],get(cover,f,polynomial))
        return intro_all([(v,self.U),(w,self.U)],proof)

    def reference_link(self,request,u,lu,choice,canonical):
        s,z,v=vs(6415,3)
        ls,lv=given([LT(s,self.p),LT(v,self.U)])
        def value(lz,at_z):
            other,diff=given([self.value(v,s,z),-EQ(v,u)])
            data=pack(choice,canonical,diff,proj(other,1),at_z)
            goal=self.root(request,v,s)
            row=put(-W.expr[-goal][2],[(u,lu),(z,lz)],data)
            root=pair(proj(other,0),row)
            rule=intros([LT(W.Z,v),other.f,diff.f],root)
            body=pair(pair(canonical,at_z),intro_all([(v,self.U)],rule))
            return give(Bex(z,self.p,body.f),z,lz,body)
        return intro_all([(s,self.p)],get(self.total(self.entry(u),s,ls),z,value))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    args=vs(3053,5)
    vec=Competitors(b,Radix(b,0),*args)
    d,u=vs(3189,2)
    pc,limit=given([LT(W.Z,vec.c),LE(vec.c,d)])
    req=lambda v:R(W.Z,v)
    ask=lambda t:R(W.O,t)
    chosen,valid=given([vec.reference(req,u),vec.canonical(u)])
    reps=vec.repetitions(req,d,pc,limit)
    pairs0=vec.pairs(req,ask,d,limit)
    link=vec.reference_link(req,u,hyp(LT(u,vec.U)),chosen,valid)
    values=intro_all([(u,vec.U)],intros([chosen.f,valid.f],link))
    finish(close([*args,d],[*vec.inputs(),vec.ops.field,vec.ops.xor,pc,limit],pack(reps,pairs0,values)))


if __name__=='__main__':prove(*sys.argv[1:])
