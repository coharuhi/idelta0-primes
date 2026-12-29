"""An index in the product sample is decoded by three short simultaneous
histories. At time i they contain the current size d, local index and
translation. No power function or sequence of all the sampled points.
"""
from leanless.smooth.lists import *


class Trace(Lists):
    def __init__(self,T,n,m):
        super().__init__(T,n,m)
        self.rm,self.rm1,self.pr,self.lifts,self.link,*_=split(reuse.copy('narrow/cyclic'),8)

    def coordinates(self):
        a,b,x,d,e,z,u,y=vs(720,8)
        return [(a,self.B),(b,a),(x,self.n),(d,self.B),(e,d),(z,self.n),(u,self.m),(y,self.B)]

    def at(self,tapes,i,values):
        return [self.T.read(p,i,v) for p,v in zip(tapes,values)]

    def step(self,c,tapes,j):
        args=self.coordinates()
        a,b,x,d,e,z,u,y=[v for v,_ in args]
        return some(args,conj(*self.at(tapes,j,[a,b,x]),*self.at(tapes,suc(j),[d,e,z]),
                    self.array(c,j,u,y),EQ(d,mul(self.m,a)),EQ(e,code(a,u,b)),red(self.n,add(x,y),z)))

    def path(self,c,i,d,e,z):
        tapes=vs(728,3)
        j=V(731)
        return some([(q,self.size) for q in tapes],conj(
             *self.at(tapes,W.Z,[W.O,W.Z,W.Z]),Ball(j,i,self.step(c,tapes,j)),*self.at(tapes,i,[d,e,z])))

    def valid(self,c,i,d):
        x,z,w=vs(732,3)
        return Ball(x,d,Bex(z,self.n,AND(self.path(c,i,d,x,z),
                       Ball(w,self.n,IF(self.path(c,i,d,x,w),EQ(w,z))))))

    def initial(self):
        O,Z=W.O,W.Z
        T=self.T
        c=V(735)
        x,z,w=vs(732,3)
        tapes=vs(736,3)
        one=T.one
        low=at(D.zgt,T.h)
        lx=hyp(LT(x,O))
        x0=D.anti(D.from_succ(x,Z,H(flip(eq0(O)),lx)),pa(5,x))
        lw=hyp(LT(w,self.n))
        other=hyp(self.path(c,Z,O,x,w))
        def unique(la,lb,le,fa,fb,fe,_,ga,gb,ge):
            return T.same(le,low,lt_le(lw,self.nb),T.width,ge,fe)
        only=intro_all([(w,self.n)],intro(other.f,peel(other,tapes,7,unique)))
        def got(la,fa,lb,fb,le,fe):
            j=V(731)
            all0=intro_all([(j,Z)],absurd(hyp(LT(j,Z)),pa(5,j),self.step(c,tapes,j)))
            end=rw(flip(x0),lambda v:T.read(tapes[1],Z,v),fb)
            return put(self.path(c,Z,O,x,Z),list(zip(tapes,[la,lb,le])),pack(fa,fb,fe,all0,fa,end,fe))
        dt,et,zt=tapes
        hit=get(T.first(one),dt,lambda la,fa:get(T.first(T.width),et,lambda lb,fb:
                                      get(T.first(T.width),zt,lambda le,fe:got(la,fa,lb,fb,le,fe))))
        goal=Bex(z,self.n,AND(self.path(c,Z,O,x,z),Ball(w,self.n,IF(self.path(c,Z,O,x,w),EQ(w,z)))))
        self.init=gen(c,check(self.valid(c,Z,O),intro_all([(x,O)],give(goal,Z,self.pn,pair(hit,only)))))
        return self

    def append(self):
        T,m,n=self.T,self.m,self.n
        c,i,d,b,x,s,u,y,t,z=vs(740,10)
        Dp,Ep,Zp=old=vs(750,3)
        new=vs(753,3)
        j=V(731)
        N=mul(m,d)
        k=code(d,u,b)
        ls,lt,li,ld,lb,lx,lu,ly,lz,ln,lk=given([LT(s,self.size),LT(t,self.size),LT(i,T.h),
            LT(d,T.b),LT(b,d),LT(x,n),LT(u,m),LT(y,T.b),LT(z,n),LT(N,T.b),LT(k,N)])
        ext,read,rot,hit=given([self.ext(c,s,i,t),self.data(s,u,y),red(n,add(x,y),z),self.path(c,i,d,b,x)])
        goal=self.path(t,suc(i),N,k,z)
        def previous(*args):
            limits=args[:3]
            base=args[3:6]
            rows=args[6]
            end=args[7:]
            sizes=[ln,lt_trans(lk,ln),lt_le(lz,self.nb)]
            requests=[T.store(bound,li,l) for bound,l in zip(limits,sizes)]
            def stored(*replies):
                next_limits=replies[::2]
                updates=list(map(split,replies[1::2]))
                final=[p[0] for p in updates]
                def carry(lt0,values,seen):
                    return [T.carry(r,lt0,lv,p) for (_,r),lv,p in zip(updates,values,seen)]
                start=carry(at(D.zgt,i),[T.one,T.width,T.width],base)
                at_i=carry(at(D.gt,i),[ld,lt_trans(lb,ld),lt_le(lx,self.nb)],end)
                last=law(proj(ext,1),u,lu,y,ly,read)
                trace=pack(*at_i,*final,last,refl(N),refl(k),rot)
                step=put(self.step(t,new,i),[(d,ld),(b,lb),(x,lx),(N,ln),(k,lk),(z,lz),(u,lu),(y,ly)],trace)
                lj=hyp(LT(j,i))
                dest=self.step(t,new,j)
                def migrate(*gs):
                    a,f,g,p,q,r,U,Y=[v for v,_ in self.coordinates()]
                    la,lf,lg,lp,lq,lr,lU,lY=gs[:8]
                    before=carry(lt_trans(lj,at(D.gt,i)),[la,lt_trans(lf,la),lt_le(lg,self.nb)],gs[8:11])
                    after=carry(add_lt(lj,W.O),[lp,lt_trans(lq,lp),lt_le(lr,self.nb)],gs[11:14])
                    shift=law(proj(ext,0),j,lj,U,lU,Y,lY,gs[14])
                    return put(dest,list(zip([a,f,g,p,q,r,U,Y],gs[:8])),pack(*before,*after,shift,*gs[15:]))
                past=peel(inst(rows,j,lj),[v for v,_ in self.coordinates()],10,migrate)
                tail=rw(flip(hyp(EQ(j,i))),lambda v:self.step(t,new,v),step)
                vals=intro_all([(j,suc(i))],cases(law(D.last,j,i,hyp(LT(j,suc(i)))),past,tail))
                return put(goal,list(zip(new,next_limits)),pack(*start,vals,*final))
            def save(k,acc):
                if k==3:return stored(*acc)
                return get(requests[k],new[k],lambda l,p:save(k+1,acc+[l,p]))
            return save(0,[])
        result=peel(hit,old,7,previous)
        self.appended=close([c,i,d,b,x,s,u,y,t,z],[ls,lt,li,ld,lb,lx,lu,ly,lz,ln,lk,ext,read,rot,hit],result)
        return self


    def restrict(self):
        T,m,n=self.T,self.m,self.n
        c,i,d,b,x,s,u,y,t,z=vs(740,10)
        Dp,Ep,Zp=tapes=vs(750,3)
        j=V(731)
        N=mul(m,d)
        k=code(d,u,b)
        lc,ls,lt,fit,pd,lb,lx,lu,ly,lz,ln,lk=given([LT(c,self.size),LT(s,self.size),LT(t,self.size),
            self.fits(i),LT(W.Z,d),LT(b,d),LT(x,n),LT(u,m),LT(y,T.b),LT(z,n),LT(N,T.b),LT(k,N)])
        w=V(734)
        prior=Ball(w,n,IF(self.path(c,i,d,b,w),EQ(w,x)))
        ext,read,uni,hit=given([self.ext(c,s,i,t),self.data(s,u,y),prior,self.path(t,suc(i),N,k,z)])
        height=le_le(D.factor(self.pm,suc(i)),fit)
        high=under(height)
        def previous(*args):
            limits=args[:3]
            base=args[3:6]
            rows=args[6]
            end=args[7:]
            first,last=split(ext)
            def recover(j,lj,a,la,v,lv,f):
                lim=self.bounds(lt_trans(lj,at(D.gt,i)),la,fit)[1]
                other=V(759)
                def seen(lo,g):
                    eq=T.same(lt,lim,lo,lv,law(first,j,lj,a,la,other,lo,g),f)
                    return rw(eq,lambda q:self.array(c,j,a,q),g)
                return get(T.at(lc,lim),other,seen)
            lj=hyp(LT(j,i))
            def move(*gs):
                coords=[v for v,_ in self.coordinates()]
                shift=recover(j,lj,coords[6],gs[6],coords[7],gs[7],gs[14])
                return put(self.step(c,tapes,j),list(zip(coords,gs[:8])),pack(*gs[8:14],shift,*gs[15:]))
            back=intro_all([(j,i)],peel(inst(rows,j,lt_trans(lj,at(D.gt,i))),[v for v,_ in self.coordinates()],10,move))
            def peel_step(*gs):
                a,f,g,p,q,r,U,Y=[v for v,_ in self.coordinates()]
                la,lf,lg,lp,lq,lr,lU,lY=gs[:8]
                ra,rf,rg,rp,rq,rr,shift,mult,digit,rot=gs[8:]
                ne=T.same(limits[0],high,ln,lp,end[0],rp)
                ke=T.same(limits[1],high,lt_trans(lk,ln),lt_trans(lq,lp),end[1],rq)
                ze=T.same(limits[2],high,lt_le(lz,self.nb),lt_le(lr,self.nb),end[2],rr)
                eq=trans(ne,mult)
                da=D.anti(cancel_times(self.pm,same_le(eq)),cancel_times(self.pm,same_le(flip(eq))))
                pair0=trans(trans(ke,digit),lift(flip(da),lambda j:code(j,U,f)))
                shift_eq,index_eq=parts_equal(d,pd,u,b,U,f,lb,H(flip(da),lf),pair0)
                data0=rw(flip(da),lambda j:T.read(Dp,i,j),ra)
                data1=rw(flip(index_eq),lambda j:T.read(Ep,i,j),rf)
                path=put(self.path(c,i,d,b,g),list(zip(tapes,limits)),pack(*base,back,data0,data1,rg))
                eqx=law(uni,g,lg,path)
                chosen=law(last,u,lu,y,ly,read)
                shifted=rw(flip(shift_eq),lambda j:self.array(t,i,j,Y),shift)
                eqy=T.same(lt,self.bounds(at(D.gt,i),lu,fit)[1],lY,ly,shifted,chosen)
                transformed=rw(P.both(eqx,eqy,add),lambda j:red(n,j,r),rot)
                return rw(flip(ze),lambda j:red(n,add(x,y),j),transformed)
            return peel(inst(rows,i,at(D.gt,i)),[v for v,_ in self.coordinates()],10,peel_step)
        result=peel(hit,tapes,7,previous)
        self.restricted=close([c,i,d,b,x,s,u,y,t,z],[lc,ls,lt,fit,pd,lb,lx,lu,ly,lz,ln,lk,ext,read,uni,hit],result)
        return self

    def next(self):
        T,n,m=self.T,self.n,self.m
        c,i,d,b,x,s,u,y,t,z=vs(740,10)
        e,w,j=vs(732,3)
        N=mul(m,d)
        lc,ls,lt,fit,pd,ld,ln,ext,prior=hs=given([LT(c,self.size),LT(s,self.size),LT(t,self.size),
            self.fits(i),LT(W.Z,d),LT(d,T.b),LT(N,T.b),self.ext(c,s,i,t),self.valid(c,i,d)])
        hi=lt_le(at(D.gt,i),le_le(D.factor(self.pm,suc(i)),fit))
        lu,lb,ly,read=cell=given([LT(u,m),LT(b,d),LT(y,T.b),self.data(s,u,y)])
        k=code(d,u,b)
        lk=H(pa(12,d,m),pair_bound(d,u,b,m,pd,lu,lb))
        lx,lz,hit,rot=body=given([LT(x,n),LT(z,n),self.path(c,i,d,b,x),red(n,add(x,y),z)])
        new=law(self.appended,c,i,d,b,x,s,u,y,t,z,ls,lt,hi,ld,lb,lx,lu,ly,lz,ln,lk,ext,read,rot,hit)
        self.translate=close([c,i,d,s,t,u,b,y,x,z],[*hs,*cell,*body],new)
        def correct(e):
            return Bex(w,n,AND(self.path(t,suc(i),N,e,w),Ball(j,n,IF(self.path(t,suc(i),N,e,j),EQ(j,w)))))
        def old(lx,g):
            hit,only=split(g)
            def got(ly,read):
                def chosen(lz,rot):
                    lng=hyp(LT(j,n))
                    other=hyp(self.path(t,suc(i),N,k,j))
                    same0=law(self.restricted,c,i,d,b,x,s,u,y,t,j,lc,ls,lt,fit,pd,lb,lx,lu,ly,lng,ln,lk,ext,read,only,other)
                    same=law(self.rm1,n,add(x,y),j,z,self.pn,same0,rot)
                    only0=intro_all([(j,n)],intro(other.f,same))
                    valid=law(self.translate,c,i,d,s,t,u,b,y,x,z,*hs,lu,lb,ly,read,lx,lz,hit,rot)
                    return give(correct(k),z,lz,pair(valid,only0))
                return get(law(self.rm,n,add(x,y),self.pn),z,chosen)
            return get(T.at(ls,add_lt(lt_le(lu,self.mh),W.O)),y,got)
        decoded=get(inst(prior,b,lb),x,old)
        le=hyp(LT(e,N))
        def digit(_,lb,eq):
            low=D.under(d,e,pd,u,b,lb,eq)[0]
            little=prove_by_contra(LE(m,u),le,le_le(left(pa(12,d,m),D.times_l(pd,hyp(LE(m,u)))),low))
            return rw(flip(eq),correct,cut(lb,cut(little,decoded)))
        result=intro_all([(e,N)],wrap_ex(law(D.div,d,pd,e),[u,b],digit))
        self.future=close([c,i,d,s,t],hs,check(self.valid(t,suc(i),N),result))
        return self


def test():
    start('trace')
    T=Tape(vs(650,4))
    n,m=vs(654,2)
    S=Trace(T,n,m).proof().initial().append().restrict().next()
    finish(close([*T.pars,n,m],[*T.assumptions,*S.conditions],pack(S.available,S.init,S.translate,S.future)))


if __name__=='__main__':test()
