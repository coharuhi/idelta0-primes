"""Close the 9-to-8 contradiction, then remove the lower cutoff of six."""
from routing import *

def target(a,p):return AND(LT(a,p),prime(p))
def bounded(a):
    p=V(3016)
    return Bex(p,suc(power(a,11)),target(a,p))
def unbounded(n):
    p=V(3016)
    return E(p,target(n,p))
def positive_num(n):
    return pa(6) if n==1 else at(D.zgt,num(n-1))
def frames(a,e,b,ha,low):
    # 2b <= a, a >= 6. 2(9(b+1)+2a) <= 16a.
    B=mul(num(8),mul(a,e))
    return cancel_times(twice_pos(pa(6)),derive(mul(two,capacity(a,e,b)),mul(two,B),
           P.scale(mul(num(9),e),low),P.scale(mul(num(3),e),ha)))
def power_facts(a,pa0,ea):
    """For k=1..10 build a<=a^k and log(a^k)>=k log(a), via fixed products."""
    e=D.data(ea)[1]
    def iterate(n,p,la,l,lower):
        t=power(a,n)
        if n==10:
            goal=over(t,suc_index)
            high=lt_le(hyp(LT(suc_index,width(e))),le_le(adjust(D.in_sum(width(e),e),width(e),mul(num(10),e)),lower))
            room=gen(suc_index,intro(LT(suc_index,width(e)),over_put(t,p,l,high)))
            return pack(p,la,room)
        py=prod(p,pa0)
        def step(k,lk,ly):
            up=product_bounds(p,pa0,l,ea,ly)[0]
            larger=le_le(adjust(D.add_r(lower,e),mul(num(n+1),e),D.data(up)[1]),up)
            return iterate(n+1,py,D.factor(p,a),ly,larger)
        return log_of(mul(t,a),py,step)
    suc_index=fresh()
    return split(iterate(1,pa0,same(a),ea,same_le(one_l(e))),3)
def room_lemma():
    a,x,e,b=variables(4)
    hs=list(map(hyp,[positive(a),positive(e),R(a,e),LT(a,twice(suc(b))),positive(x),
        no_large(a,mul(x,a)),LE(add(x,a),mul(x,a)),Ball(V(2050),width(e),over(x,V(2050)))]))
    pa0,pe,ea,hb,px,small,high,room=hs
    m=mul(width(e),a)
    w=width(e)
    pw=prod(positive_num(9),pe)
    z,y=V(142),V(144)
    lz=hyp(LT(z,m))
    def cover(B,bound):
        goal=Bex(y,B,graph(a,x,e,b,z,y))
        def unpack_row(i,j,_,lj,rep):
            lo,_=D.under(w,z,pw,i,j,lj,rep)
            li=prove_by_contra(LE(a,i),lz,le_le(D.times_l(pw,hyp(LE(a,i))),lo))
            row=add(x,i)
            pn=lt_le(px,D.in_sum(x,i))
            tall=over_mono(x,row,j,px,pn,D.in_sum(x,i),inst(room,j,lj))
            fit=le_le(D.plus_l(x,weak_lt(li)),high)
            p=V(2040)
            lp,hp=hyp(LT(p,suc(row))),hyp(prime(p))
            in_row=intro_all([(p,suc(row))],intro(hp.f,law(small,p,lt_le(lp,inc(fit)),hp)))
            found=law(exists_route,a,x,e,b,i,j,pa0,pe,ea,hb,li,lj,pn,tall,in_row)
            def put(y0,ly,data):
                graph0=emit_witness(graph(a,x,e,b,z,y0),i,li,j,lj,pair(rep,data))
                return give(goal,y0,lt_le(ly,bound),graph0)
            return many_get(found,1,put)
        return intro_all([(z,m)],divide(z,w,pw,unpack_row))
    B=fresh()
    size=hyp(LE(capacity(a,e,b),B))
    result=cover(B,size)
    assert result.f==amp.total(m,B,lambda z,y:graph(a,x,e,b,z,y))
    return close([a,x,e,b,B],[*hs,size],result)
def collision_free():
    a,x,e,b,B=variables(5)
    m=mul(width(e),a)
    formula=amp.collision(m,B,lambda z,y:graph(a,x,e,b,z,y))
    px,pe=yes(x),yes(e)
    def hit(z,w,y,lz,lw,ly,body):
        left0,right0,ne=split(body,3)
        def recover(i,j,li,lj,old,I,J,lI,lJ,new):
            rep,r=split(old)
            rep2,r2=split(new)
            ei,ej=split(law(unique_route,a,x,e,b,i,j,I,J,y,px,pe,li,lI,lj,lJ,r,r2))
            same0=combine(rep,lift(ei,lambda v:code(width(e),v,j)),lift(ej,lambda v:code(width(e),I,v)),flip(rep2))
            return absurd(same0,ne,-formula)
        return many_get(left0,2,lambda *u:many_get(right0,2,lambda *v:recover(*u,*v)))
    # Elimination of the collision witnesses must precede discharge.
    q=many_get(hyp(formula),3,hit)
    return close([a,x,e,b,B],[px,pe],prove_by_contra(formula,hyp(formula),q))

def close_gap(local=None):
    totality=room_lemma()
    disjoint=collision_free()
    a=V(3015)
    ha=hyp(LE(num(6),a))
    bad=hyp(-bounded(a))
    pa0=lt_le(positive_num(6),ha)
    two_le=le_le(adjust(D.in_sum(two,num(4)),two,num(6)),ha)
    x=power(a,10)
    p=V(2040)
    hp=hyp(prime(p))
    lp=hyp(LT(p,suc(mul(x,a))))
    ne=LT(a,p)
    over_a=give(bounded(a),p,lp,pair(hyp(ne),hp))
    no_prime=intro_all([(p,suc(mul(x,a)))],intro(hp.f,prove_by_contra(ne,over_a,bad)))
    def given(e,le,ea):
        pe=log_pos(last_strict(two_le),ea)
        px,large,positions=power_facts(a,pa0,ea)
        j=V(2050)
        room=intro_all([(j,width(e))],inst(positions,j,hyp(LT(j,width(e)))))
        top=le_le(D.plus_l(x,large),adjust(D.times_r(two_le,px),twice(x),mul(x,a)))
        def half(b,r,lb,lr,eq):
            low,high=D.under(two,a,twice_pos(pa(6)),b,r,lr,eq)
            high=H(norm(mul(two,suc(b)),twice(suc(b))),high)
            B=mul(num(8),mul(a,e))
            m=mul(width(e),a)
            cap=frames(a,e,b,ha,left(norm(mul(two,b),twice(b)),low))
            full=law(totality,a,x,e,b,B,pa0,pe,ea,high,px,no_prime,top,room,cap)
            none=law(disjoint,a,x,e,b,B,px,pe)
            pos=prod(positive_num(8),prod(pa0,pe))
            d=twice(twice(two))
            enough=same_le(norm(mul(suc(d),B),mul(d,m)))
            if local is None:
                exists=law(hyp(instance()),a,x,e,b,m,B,pos,enough,full)
            else:
                exists=local.collision(a,x,e,b,m,B,pa0,pe,le,pos,enough,full)
            return absurd(exists,none,bounded(a))
        return divide(a,two,twice_pos(pa(6)),half)
    proved=log_of(a,pa0,given)
    result=prove_by_contra(bad.f,proved,bad)
    if local is None:
        return close([a],[ha],result)
    return local.close(a,ha,result)
def final():
    bound=close_gap()
    checkpoint('bounded prime implication',intros([*log_axioms(),instance()],bound))
    n=V(3017)
    a=add(n,num(6))
    high=right(pa(3,num(6),n),D.in_sum(num(6),n))
    def enlarge(p,lp,body):
        gt,hp=split(body)
        return choose(unbounded(n),p,pair(le_lt(D.in_sum(n,num(6)),gt),hp))
    general=gen(n,many_get(law(bound,a,high),1,enlarge))
    return checkpoint('both arithmetic goals',intros([*log_axioms(),instance()],pair(bound,general)))

