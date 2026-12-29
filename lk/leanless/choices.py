"""One common choice word for an arbitrary bounded matrix of pairs of integers."""
from common import *
from leanless import tiny as Y, linear as A
from leanless.tiny import some,every,vs,ors
from leanless.clock import law
from proof.library.large_normal import setup_normal
import polynomial as P
import inst as specialize


def begin(path):
    global Z,O,h,rad,U,m,Q,clocklen,T,rows,width,Vmax,k,pos,norm,adj,derive
    Y.setup_tiny(path)
    Z,O=W.Z,W.O
    h,rad,U,m,Q,clocklen,T=Y.params()
    Y.B=Q
    rows,width,Vmax=vs(1300,3)
    k=twice(width)
    pos=twice_pos(hyp(LT(Z,width)))
    norm,adj,derive=setup_normal()


def balance(x,y,*es):
    return D.anti(derive(x,y,*map(same_le,es)),derive(y,x,*(same_le(flip(e)) for e in es)))


def gap(le,d,fn):
    y,x=D.data(le)
    target=Bex(d,suc(y),EQ(y,add(x,d)))
    raw=IF(LT(x,y),Bex(d,suc(y),EQ(add(x,d),y)))
    def diff(h):return get(use(fact(raw,line('pa',4,x,y,d)),h),d,lambda ld,e:give(target,d,ld,flip(e)))
    def same0(e):return give(target,Z,at(D.zgt,y),combine(flip(e),flip(pa(1,x))))
    return get(with_le(le,diff,same0),d,lambda ld,e:fn(ld,e))


def value(r,i,a,b):
    return R(r,add(mul(add(mul(i,Vmax),a),Vmax),b))


def uniqueness(r,i,a,b):
    c,d=vs(1305,2)
    return every([(c,Vmax),(d,Vmax)],IF(value(r,i,c,d),AND(EQ(c,a),EQ(d,b))))


def valid(r,i):
    a,b=vs(1303,2)
    return some([(a,Vmax),(b,Vmax)],conj(value(r,i,a,b),LE(b,add(width,a)),
                 LE(a,add(width,b)),uniqueness(r,i,a,b)))


def block(r,bit):
    return suc(twice(r)) if bit else twice(r)


def origin(r,bit):
    return mul(k,block(r,bit))


def component(z,r,w,a,b,bit):
    x,y=(b,a) if bit else (a,b)
    return AND(EQ(z,add(origin(r,bit),w)),LT(add(y,w),add(width,x)))


def probe(z,i):
    r,w,a,b=vs(1310,4)
    return some([(r,rows),(w,k),(a,Vmax),(b,Vmax)],AND(value(r,i,a,b),
                 OR(component(z,r,w,a,b,False),component(z,r,w,a,b,True))))


def decode(r,w,t,u,bit,other,lw,lu,eq):
    z=add(origin(r,bit),w)
    a,b=block(r,bit),block(t,other)
    ab=D.compare(pos,a,b,*D.under(k,z,pos,a,w,lw,refl(z)),*D.under(k,z,pos,b,u,lu,eq))
    rem=cancel_left(combine(eq,lift(flip(ab),lambda v:add(mul(k,v),u))),w,u)
    def digit(j,e):
        return refl(block(j,e)) if e else flip(pa(1,twice(j)))
    g,m0=Y.unique_digit(a,r,O if bit else Z,t,O if other else Z,Y.ibit(O if bit else Z),
                        Y.ibit(O if other else Z),digit(r,bit),trans(ab,digit(t,other)))
    return g,m0,rem


def threshold(r,i,a,b,lr,la,lb,val,only,bit,p,e):
    x,y=(b,a) if bit else (a,b)
    w=V(1150)
    lw=hyp(LT(w,k))
    z=add(origin(r,bit),w)
    test=probe(z,i)
    less=hyp(LT(w,p))
    price=H(flip(e),D.add_l(y,less))
    chose=ors(pair(refl(z),price),component(z,r,w,a,b,not bit),not bit)
    forward=intro(less.f,intro_exists(test,[(r,lr),(w,lw),(a,la),(b,lb)],pair(val,chose)))
    t,u,c,d=vs(1320,4)
    def verify(lt,lu,lc,ld,f):
        at0,options=split(f)
        def examine(other):
            eq,small=split(hyp(component(z,t,u,c,d,other)))
            same,digit,rem=decode(r,w,t,u,bit,other,lw,lu,eq)
            if bit!=other:
                contradiction=H(digit,pa(6)) if bit else L(digit,pa(6))
                return absurd(contradiction,pa(15,Z if bit else O),less.f)
            here=rw(flip(same),lambda row:value(row,i,c,d),at0)
            ac,bd=split(law(only,c,lc,d,ld,here))
            q,r0=(bd,ac) if bit else (ac,bd)
            w0=L(lift(r0,lambda b:add(b,u)),small)
            w1=L(lift(flip(rem),lambda v:add(y,v)),w0)
            end=H(e,H(lift(q,lambda a:add(width,a)),w1))
            return prove_by_contra(-less.f,end,D.plus_l(y,hyp(-less.f)))
        return cases(options,examine(False),examine(True))
    back=intro(test,wrap_ex(hyp(test),[t,u,c,d],verify))
    return intro_all([(w,k)],pair(forward,back))


def entries(r,i):
    a,b,p,q=vs(1325,4)
    def details(aa,bb,pp,qq):
        return conj(value(r,i,aa,bb),EQ(add(width,aa),add(bb,pp)),EQ(add(width,bb),add(aa,qq)),
               A.threshold(origin(r,False),i,k,pp),A.threshold(origin(r,True),i,k,qq),EQ(add(pp,qq),k))
    return some([(a,Vmax),(b,Vmax),(p,suc(k)),(q,suc(k))],details(a,b,p,q))


def columns():
    r,i,a,b,p,q=vs(1330,6)
    lr=hyp(LT(r,rows))
    data=hyp(valid(r,i))
    def pair0(la,lb,f):
        val,lo,hi,only=split(f,4)
        def got_p(_,e):
            def got_q(_,g):
                same=balance(k,add(p,q),e,g)
                lp=D.bounded_succ(right(flip(same),D.in_sum(p,q)))
                lq=D.bounded_succ(right(flip(same),right(pa(3,q,p),D.in_sum(q,p))))
                x=threshold(r,i,a,b,lr,la,lb,val,only,False,p,e)
                y=threshold(r,i,a,b,lr,la,lb,val,only,True,q,g)
                return intro_exists(entries(r,i),[(a,la),(b,lb),(p,lp),(q,lq)],
                                      pack(val,e,g,x,y,flip(same)))
            return gap(hi,q,got_q)
        return gap(lo,p,got_p)
    result=wrap_ex(data,[a,b],pair0)
    return gens([r,i],intros([lr.f,data.f],result))


def test():
    begin('certs/narrow/columns.lk')
    A.R=probe
    W.finish(gens([rows,width,Vmax],intro(LT(Z,width),columns())))


class Trace(Y.History):
    """Use just the bounded formulas for a two-tape history."""
    def __init__(self,step):
        self.names=vs(1170,7)
        self.step=step


def step(r,i,x,c,y,d):
    a,b=vs(1303,2)
    one,zero=A.isdigit(y,x,True),A.isdigit(y,x,False)
    right0=add(c,width)
    data=conj(value(r,i,a,b),IF(one,EQ(add(d,b),add(right0,a))),
                        IF(zero,EQ(add(d,a),add(right0,b))))
    return AND(OR(zero,one),some([(a,Vmax),(b,Vmax)],data))


def convert(r,i,x,c,y,d,entry,old):
    bits,_,pay=split(old,3)
    a,b,p,q=vs(1340,4)
    def got(la,lb,lp,lq,f):
        val,e,g,price,_,eq=split(f,6)
        odd,even=split(use(inst(pay,p,lp),price))
        one,zero=A.isdigit(y,x,True),A.isdigit(y,x,False)
        z=add(c,width)
        yes=balance(add(d,b),add(z,a),use(odd,hyp(one)),flip(e))
        no=balance(add(d,a),add(z,b),use(even,hyp(zero)),e)
        goal=-W.expr[-step(r,i,x,c,y,d)][2]
        return intro_exists(goal,[(a,la),(b,lb)],pack(val,intro(one,yes),intro(zero,no)))
    return pair(bits,wrap_ex(entry,[a,b,p,q],got))


def change_history(r,M,word,c,valid_columns,old):
    trace=Trace(lambda *args:step(r,*args))
    s,t,i,x,a,y,d=trace.names
    goal=trace.run(Z,M,word,c)
    def records(ls,lt,data):
        r0,s0,path,q1,q2=split(data,5)
        li=hyp(LT(i,M))
        entry=inst(valid_columns,i,li)
        def row(lx,la,ly,ld,f):
            z1,z2,z3,z4,old0=split(f,5)
            new=convert(r,i,x,a,y,d,entry,old0)
            return intro_exists(trace.edge(s,t,i),[(x,lx),(a,la),(y,ly),(d,ld)],pack(z1,z2,z3,z4,new))
        updated=intro_all([(i,M)],wrap_ex(inst(path,i,li),[x,a,y,d],row))
        return intro_exists(goal,[(s,ls),(t,lt)],pack(r0,s0,updated,q1,q2))
    return wrap_ex(old,[s,t],records)


def main():
    begin('certs/narrow/choices.lk')
    A.R=probe
    coll=columns()
    b0,u,K,N=vs(1100,4)
    s=suc(b0)
    d0=suc(u)
    M=mul(d0,twice(mul(s,s)))
    J=add(M,mul(d0,suc(s)))
    cap=add(J,suc(suc(twice(M))))
    C=mul(M,suc(suc(s)))
    guards=[*Y.assumptions(),LT(O,Q),LE(cap,clocklen),LT(K,suc(Q)),Y.read(T,u,K),
               LT(N,suc(Q)),Y.read(T,M,N),LT(N,Q)]
    extra=[LT(Z,width),LE(mul(k,twice(rows)),K),LT(mul(C,k),Q)]
    print('columns',W.total_lines,flush=True)
    lemma=specialize.copy('narrow/paired',probe)
    print('specialized',W.total_lines,flush=True)
    all0=apply(at(lemma,*Y.params(),b0,u,K,N),*map(hyp,guards))
    word=V(1000)
    r=V(1350)
    lr=hyp(LT(r,rows))
    i=V(1202)
    ready=hyp(Ball(i,M,valid(r,i)))
    li=hyp(LT(i,M))
    current=law(coll,r,i,lr,inst(ready,i,li))
    built=intro_all([(i,M)],current)
    a,b,p,q=vs(1351,4)
    def getmatch(la,lb,lp,lq,g):
        _,_,_,x,y,e=split(g,6)
        z,w=vs(1200,2)
        goal=some([(z,suc(k)),(w,suc(k))],conj(A.threshold(origin(r,False),i,k,z),
            A.threshold(origin(r,True),i,k,w),EQ(add(z,w),k)))
        return intro_exists(goal,[(p,lp),(q,lq)],pack(x,y,e))
    rowsOK=intro_all([(i,M)],wrap_ex(current,[a,b,p,q],getmatch))
    def inside(bit):
        j=block(r,bit)
        one=D.discard(r,rows,lr)
        h=plus_bounds(one,one)
        t=left(norm(twice(suc(r)),suc(block(r,True))),h)
        if not bit:t=le_le(weak_lt(at(D.gt,suc(j))),t)
        return le_le(left(D.succmul(k,j),D.times_l(pos,t)),hyp(extra[1]))
    yes,no=inside(False),inside(True)
    c=V(1355)
    def got_word(lw,f):
        v=law(f,origin(r,False),origin(r,True),k,pos,yes,no,hyp(extra[2]),rowsOK)
        def got_value(lc,data):
            old,upper,lower=split(data,3)
            new=change_history(r,M,word,c,built,old)
            high=mul(s,c)
            m0=mul(M,width)
            center=mul(s,m0)
            error=twice(m0)
            two=twice(O)
            def divide(x,y,p):
                return cancel_times(at(D.zgt,O),derive(mul(two,x),mul(two,y),p))
            a0=divide(high,add(center,error),upper)
            b1=divide(center,add(high,error),lower)
            out=pack(new,a0,b1)
            return give(Bex(c,Q,out.f),c,lc,out)
        w=intro_all([(r,rows)],intro(ready.f,get(v,c,got_value)))
        return give(Bex(word,N,w.f),word,lw,w)
    result=get(all0,word,got_word)
    print('end',W.total_lines,flush=True)
    W.finish(gens([*Y.params(),b0,u,K,N,rows,width,Vmax],intros(guards+extra,result)))


if __name__=='__main__':
    import sys
    if len(sys.argv)>1:test()
    else:main()
