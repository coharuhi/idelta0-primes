"""Simultaneous threshold sampling by addition of bounded histories."""
from common import *
from leanless.tiny import vs, some, every, many, ors, decide
from leanless.predict import predict
from leanless.clock import law
from proof.library.large_normal import setup_normal
import leanless.tiny as Y
import polynomial as P
import reuse


def threshold(t,i,j,r):
    u=V(1150)
    return Ball(u,j,Y.iff(LT(u,r),R(add(t,u),i)))


def row(t,j,i,x,a,y,z):
    r=V(1151)
    even,odd=EQ(y,twice(x)),EQ(y,suc(twice(x)))
    pay=AND(IF(odd,EQ(z,add(a,r))),IF(even,EQ(add(z,r),add(a,j))))
    return conj(OR(even,odd),LE(a,z),Ball(r,suc(j),IF(threshold(t,i,j,r),pay)))


def init(path):
    global Z,O,h,A,U,m,Q,L,T,t,j,i,x,y,a,b,c,d,pred,agg,ltQ,derive,norm,adj
    Y.setup_tiny(path)
    Z,O=W.Z,W.O
    h,A,U,m,Q,L,T=Y.params()
    Y.B=Q
    Y.broom=Y.qroom
    ltQ=Y.bpos=lt_trans(pa(6),hyp(LT(O,Q)))
    t,j,i,x,y,a,b,c,d=vs(1160,9)
    norm,adj,derive=setup_normal()
    pred=Y.History(lambda *args:predict(t,*args),970,True)
    agg=Y.History(lambda *args:row(t,j,*args),1170,True)


def prefix(v,i,y,b):
    return sub(pred.run(Z,i,y,b),t,v)


def path(k,i,y,b):
    return sub(agg.run(Z,i,y,b),j,k)


def isdigit(y,x,bit):
    return EQ(y,suc(twice(x)) if bit else twice(x))


def row_step():
    f=hyp(row(t,j,i,x,a,y,c))
    g=hyp(predict(add(t,j),i,x,b,y,d))
    shape,bigger,price=split(f,3)
    r=V(1151)
    pay_target=row(t,suc(j),i,x,add(a,b),y,add(c,d))
    old=hyp(threshold(t,i,suc(j),r))
    def score(bit,pos,pr,fn):
        opt=use(proj(g,0 if pos else 1),pr)
        agree=bit==pos
        A0=hyp(W.expr[opt.f][1])
        A1=hyp(W.expr[opt.f][2])
        bad,ok=(A1,A0) if agree else (A0,A1)
        yes=fn(proj(ok,1),agree)
        evt=hyp(isdigit(y,x,bit))
        other=proj(bad,0)
        e=combine(flip(evt),other) if not bit else combine(flip(other),evt)
        no=absurd(D.L(e,at(D.gt,twice(x))),pa(15,suc(twice(x))),yes.f)
        return cases(opt,yes,no) if agree else cases(opt,no,yes)
    def increasing(pr,pos):
        opt=use(proj(g,0 if pos else 1),pr)
        inc,stay=hyp(W.expr[opt.f][1]),hyp(W.expr[opt.f][2])
        return cases(opt,right(flip(proj(inc,1)),weak_lt(at(D.gt,b))),same_le(flip(proj(stay,1))))
    inc=decide(R(add(t,j),i),lambda q:increasing(q,True),lambda q:increasing(q,False))
    def bounds(lr):
        le=D.from_succ(r,suc(j),lr)
        last=inst(old,j,at(D.gt,j))
        u=V(1150)
        lu=hyp(LT(u,j))
        small=inst(old,u,lt_trans(lu,at(D.gt,j)))
        def value(k,lk,prior,pr,pos,rel):
            asgn=use(inst(price,k,lk),prior)
            def branch(bit):
                evt=hyp(isdigit(y,x,bit))
                got=use(proj(asgn,0 if bit else 1),evt)
                def derive_eq(e,match):
                    right0=suc(b) if match else b
                    if bit:
                        return combine(lift(e,lambda v:add(c,v)),lift(got,lambda v:add(v,right0)),
                               norm(add(add(a,k),right0),add(add(a,b),rel)),
                               lift(flip(hyp(EQ(r,rel))) if rel!=r else refl(r),lambda v:add(add(a,b),v)))
                    lhs=add(add(c,d),r)
                    eqr=hyp(EQ(r,rel)) if rel!=r else refl(r)
                    rest=suc(right0) if pos else right0
                    return combine(lift(eqr,lambda v:add(add(c,d),v)),lift(e,lambda v:add(add(c,v),rel)),
                             norm(add(add(c,right0),rel),add(add(c,k),rest)),
                             lift(got,lambda v:add(v,rest)),norm(add(add(a,j),rest),add(add(a,b),suc(j))))
                return intro(evt.f,score(bit,pos,pr,derive_eq))
            return pair(branch(True),branch(False))
        def less(lo):
            prior=intro_all([(u,j)],small)
            bad=prove_by_contra(R(add(t,j),i),use(proj(last,1),hyp(R(add(t,j),i))),D.from_succ(r,j,lo))
            return value(r,lo,prior,bad,False,r)
        def equal(hi):
            test=H(flip(hi),at(D.gt,j))
            ok=use(proj(last,0),test)
            small_ok=use(proj(small,0),lt_trans(lu,test))
            prior=intro_all([(u,j)],pair(intro(lu.f,small_ok),intro(small_ok.f,lu)))
            return value(j,at(D.gt,j),prior,ok,True,suc(j))
        return with_le(le,less,equal)
    ls=hyp(LT(r,suc(suc(j))))
    end=intro_all([(r,suc(suc(j)))],intro(old.f,bounds(ls)))
    result=pack(shape,plus_bounds(bigger,inc),end)
    assert result.f==pay_target
    return gens([t,j,i,x,a,b,y,c,d],intros([f.f,g.f],result))


def zerorow():
    r=V(1151)
    q=hyp(OR(isdigit(y,x,False),isdigit(y,x,True)))
    f=hyp(threshold(t,i,Z,r))
    lr=hyp(LT(r,suc(Z)))
    rz=D.anti(D.from_succ(r,Z,lr),pa(5,r))
    e=trans(lift(rz,lambda k:add(Z,k)),pa(1,Z))
    p=pair(intro(isdigit(y,x,True),flip(e)),intro(isdigit(y,x,False),trans(e,flip(pa(1,Z)))))
    result=pack(q,pa(15,Z),intro_all([(r,suc(Z))],intro(f.f,p)))
    assert result.f==row(t,Z,i,x,Z,y,Z)
    return gens([t,i,x,y],intro(q.f,result))


def test():
    init('certs/narrow/charge.lk')
    out=pair(zerorow(),row_step())
    W.finish(out)



def bits():
    data=hyp(predict(t,i,x,b,y,d))
    def select(pos,pr):
        z=use(proj(data,0 if pos else 1),pr)
        def branch(g,hit):
            e,eq=split(g)
            first=hit!=pos
            sign=ors(e,isdigit(y,x,first),first)
            price=weak_lt(at(D.gt,b)) if hit else pa(15,b)
            return pair(sign,right(flip(eq),price))
        return cases(z,branch(hyp(W.expr[z.f][1]),True),branch(hyp(W.expr[z.f][2]),False))
    return gens([t,i,x,b,y,d],intro(data.f,decide(R(t,i),lambda p:select(True,p),lambda p:select(False,p))))


def align():
    z=V(1180)
    def shape(w):return OR(isdigit(y,w,False),isdigit(y,w,True))
    one,two=hyp(shape(x)),hyp(shape(z))
    def bitval(t,e):
        return e if t==O else trans(e,flip(pa(1,twice(W.expr[D.data(e)[1]][1]))))
    def branch(i1,i2):
        u,v=(O if k else Z for k in (i1,i2))
        e=hyp(isdigit(y,x,i1))
        f=hyp(isdigit(y,z,i2))
        return Y.unique_digit(y,x,u,z,v,Y.ibit(u),Y.ibit(v),bitval(u,e),bitval(v,f))[0]
    def side(k):return cases(two,branch(k,False),branch(k,True))
    return gens([x,z,y],intros([one.f,two.f],cases(one,side(False),side(True))))


def restrict(lim):
    return use(at(D.pred,i,h),lim)


def backward(run,v,k,x,z,li,lx,lz,p):
    return law(at(gen(v,run.less),k),i,li,Z,ltQ,x,lx,z,lz,p)


def forward(k,x,z,y,w,li,lx,lz,ly,lw,p,q):
    return law(at(gen(j,agg.more),k),i,li,Z,ltQ,x,lx,z,lz,y,ly,w,lw,p,q)


def val_zero(run,v,k,x,z,lx,lz,p):
    rule=proj(inst(at(gen(v,run.zero),k),Z,ltQ),1)
    return split(law(rule,x,lx,z,lz,p))


def nil(k):
    return proj(inst(at(gen(j,agg.zero),k),Z,ltQ),0)


def make_empty(shapes):
    r0=zerorow()
    ly,ld=[hyp(LT(q,Q)) for q in (y,d)]
    def I(k):
        return IF(LT(k,suc(h)),every([(y,Q),(d,Q)],IF(prefix(t,k,y,d),path(Z,k,y,Z))))
    def close(k,p):
        return intro(LT(k,suc(h)),intro_all([(y,Q),(d,Q)],intro(prefix(t,k,y,d),p)))
    yz,_=val_zero(pred,t,t,y,d,ly,ld,hyp(prefix(t,Z,y,d)))
    base=close(Z,rw(flip(yz),lambda v:path(Z,Z,v,Z),nil(Z)))
    lt=restrict(hyp(LT(suc(i),suc(h))))
    pr=hyp(prefix(t,suc(i),y,d))
    def advance(lx,lb,g):
        old,step=split(g)
        sign=proj(law(shapes,t,i,x,b,y,d,step),0)
        before=law(use(hyp(I(i)),lt_trans(lt,at(D.gt,h))),x,lx,b,lb,old)
        return forward(Z,x,Z,y,Z,lt,lx,ltQ,ly,ltQ,before,law(r0,t,i,x,y,sign))
    changed=wrap_ex(backward(pred,t,t,y,d,lt,ly,ld,pr),[x,b],advance)
    return gen(t,induction(i,I(i),base,close(suc(i),changed)))


def combine_paths(shapes):
    add_row,same_x=row_step(),align()
    z=V(1180)
    ly,lc,ld=[hyp(LT(q,Q)) for q in (y,c,d)]
    params=[(y,Q),(c,Q),(d,Q)]
    u=add(t,j)
    def conditions(k):
        return (path(j,k,y,c),prefix(u,k,y,d),LT(add(c,d),Q))
    def I(k):
        return IF(LT(k,suc(h)),every(params,chain(*conditions(k),path(suc(j),k,y,add(c,d)))))
    def close(k,p):
        return intro(LT(k,suc(h)),intro_all(params,intros(conditions(k),p)))
    p0,q0,_=map(hyp,conditions(Z))
    yz,cz=val_zero(agg,j,j,y,c,ly,lc,p0)
    _,dz=val_zero(pred,t,u,y,d,ly,ld,q0)
    sum0=combine(lift(dz,lambda s:add(c,s)),pa(1,c),cz)
    base=close(Z,rw(flip(sum0),lambda v:path(suc(j),Z,y,v),
                    rw(flip(yz),lambda v:path(suc(j),Z,v,Z),nil(suc(j)))))
    p1,q1,room=map(hyp,conditions(suc(i)))
    lt=restrict(hyp(LT(suc(i),suc(h))))
    def old_x(lx,la,g):
        left0,f=split(g)
        xbit,ac,_=split(f,3)
        def old_z(lz,lb,r):
            right0,g0=split(r)
            zbit,bd=split(law(shapes,u,i,z,b,y,d,g0))
            e=law(same_x,x,z,y,xbit,zbit)
            path0=rw(flip(e),lambda y0:prefix(u,i,y0,b),right0)
            step0=rw(flip(e),lambda x0:predict(u,i,x0,b,y,d),g0)
            bound=le_lt(plus_bounds(ac,bd),room)
            join=law(use(hyp(I(i)),lt_trans(lt,at(D.gt,h))),x,lx,a,la,b,lb,left0,path0,bound)
            row0=law(add_row,t,j,i,x,a,b,y,c,d,f,step0)
            return forward(suc(j),x,add(a,b),y,add(c,d),lt,lx,bound,ly,room,join,row0)
        return wrap_ex(backward(pred,t,u,y,d,lt,ly,ld,q1),[z,b],old_z)
    out=wrap_ex(backward(agg,j,j,y,c,lt,ly,lc,p1),[x,a],old_x)
    return gens([t,j],induction(i,I(i),base,close(suc(i),out)))


def main():
    init('certs/narrow/linear.lk')
    sh=bits()
    empty=make_empty(sh)
    join=combine_paths(sh)
    W.finish(gens([*Y.params()],intros([*Y.frame,Y.qroom.f,LT(O,Q)],pair(empty,join))))



def weighted():
    init('certs/narrow/weighted.lk')
    first=apply(at(reuse.copy('narrow/linear'),*Y.params()),*map(hyp,Y.frame),Y.qroom,hyp(LT(O,Q)))
    empty,join=split(first)
    b0,u,K,N=vs(1100,4)
    s=suc(b0)
    d0=suc(u)
    M=mul(d0,twice(mul(s,s)))
    J=add(M,mul(d0,suc(s)))
    cap=add(J,suc(suc(twice(M))))
    C=mul(M,suc(suc(s)))
    S=twice(s)
    nQ=hyp(LT(N,Q))
    guards=[*Y.assumptions(),LT(O,Q),LE(cap,L),LT(K,suc(Q)),Y.read(T,u,K),
               LT(N,suc(Q)),Y.read(T,M,N)]
    available=apply(at(reuse.copy('narrow/avoid'),*Y.params(),b0,u,K,N),*map(hyp,guards))
    mh=le_le(le_le(D.in_sum(M,mul(d0,suc(s))),D.in_sum(J,suc(suc(twice(M))))),
             le_le(hyp(LE(cap,L)),Y.ht))
    ltM=D.bounded_succ(mh)
    width=V(1190)
    word=V(1000)
    result=V(1191)
    def score(j0,x0):
        return LE(mul(S,x0),mul(C,j0))
    def goal(j0):
        return Bex(result,Q,AND(path(j0,M,word,result),score(j0,result)))
    def I(j0):
        return IF(LE(j0,width),goal(j0))
    pos=hyp(LT(Z,width))
    length=hyp(LE(add(t,width),K))
    room=hyp(LT(mul(C,width),Q))
    def choose_word(lw,all0):
        bound=lt_trans(lw,nQ)
        small=lt_le(add_pos_left(t,pos),length)
        def aux(lv,f):
            path0=law(empty,t,M,ltM,word,bound,c,lv,proj(f,0))
            zero=same_le(trans(pa(9,S),flip(pa(9,C))))
            return give(goal(Z),Z,ltQ,pair(path0,zero))
        base=intro(LE(Z,width),get(inst(all0,t,small),c,aux))
        up=hyp(LE(suc(j),width))
        jw=lt_le(at(D.gt,j),up)
        allow=lt_le(D.add_l(t,jw),length)
        old=use(hyp(I(j)),weak_lt(jw))
        def add_row(lc,p):
            r1,b1=split(p)
            def got(ld,z):
                r2,b2=split(z)
                price=left(flip(pa(14,S,c,d)),right(flip(D.succmul(C,j)),plus_bounds(b1,weak_lt(b2))))
                paid=le_lt(le_le(price,P.scale(C,up)),room)
                low=le_lt(D.factor(twice_pos(at(D.zgt,b0)),add(c,d)),paid)
                new=law(join,t,j,M,ltM,word,bound,c,lc,d,ld,r1,r2,low)
                return give(goal(suc(j)),add(c,d),low,pair(new,price))
            return get(inst(all0,add(t,j),allow),d,got)
        step=intro(up.f,get(old,c,add_row))
        done=use(at(induction(j,I(j),base,step),width),pa(15,width))
        out=gens([t,width],intros([pos.f,length.f,room.f],done))
        return give(Bex(word,N,out.f),word,lw,out)
    final=get(available,word,choose_word)
    W.finish(gens([*Y.params(),b0,u,K,N],intros([*guards,nQ.f],final)))


if __name__=='__main__':
    import sys
    if len(sys.argv)>1:weighted()
    else:main()
