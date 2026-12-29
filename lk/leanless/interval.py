"""Interval tree from a shared flat multiplicity sample. Single explicit short counter."""
from common import *
from leanless import fastsum as fs, tower as tw, enclose as enc
from leanless.tiny import vs,decide,some,every,many,ors
from leanless.scale import squares
from leanless.clock import law
from proof.library.large_normal import setup_normal
import polynomial as P
import flat
import sys
import resource


def untagged(x):return x
row_code=untagged

def bit(x,t):return R(row_code(x),suc(t))


def digit(x,t,v):
    flag=bit(x,t)
    return AND(IF(flag,EQ(v,W.O)),IF(-flag,EQ(v,W.Z)))


def weight(t,v):return digit(V(1850),t,v)


def special(x,t,f,yes):
    flag=bit(x,t)
    same=refl(O if yes else Z)
    if yes:return pair(intro(flag,same),intro(-flag,absurd(f,hyp(-flag),EQ(O,Z))))
    return pair(intro(flag,absurd(f,hyp(flag),EQ(Z,O))),intro(-flag,same))


def bit_facts(x,one):
    t,v,y,z=vs(3906,4)
    zero=lt_trans(pa(6),one)
    flag=bit(x,t)
    def full(f,yes):
        return give(Bex(v,B,digit(x,t,v)),O if yes else Z,one if yes else zero,special(x,t,f,yes))
    total=gen(t,decide(flag,lambda f:full(f,True),lambda f:full(f,False)))
    yy,zz=hyp(digit(x,t,y)),hyp(digit(x,t,z))
    def lim(f,ix):
        eq=use(proj(yy,ix),f)
        return left(flip(eq),pa(5,O) if ix else pa(15,O))
    bound=gen(t,intro_all([(y,B)],intro(yy.f,decide(flag,lambda f:lim(f,0),lambda f:lim(f,1)))))
    def same(f,ix):return trans(use(proj(yy,ix),f),flip(use(proj(zz,ix),f)))
    single=gen(t,intro_all([(y,B),(z,B)],intros([yy.f,zz.f],decide(flag,lambda f:same(f,0),lambda f:same(f,1)))))
    return total,bound,single


def start(depth,path,index=untagged):
    global row_code
    row_code=untagged
    global Z,O,h,B,U,b,M,x,base,counts,graph,one,zero,P0
    fs.weight=weight
    tw.init(path,weight)
    for name in ['h','B','U','b','K','N','params','Q','S','T','V0','q','a','w','aliases','Z','O']:
        setattr(fs,name,getattr(tw,name))
    raw=fs.close(*fs.sum_proof(depth),depth)
    print('raw',W.total_lines,flush=True)
    h,B,U,b,x=outer=vs(1851,5)
    M=V(1856)
    Z,O=W.Z,W.O
    sealed,root=enc.closure(raw,weight,[V(1850)],outer,depth)
    P.init()
    row_code=index
    p=at(sealed,h,B,U,b,M,O,row_code(x))
    hs,ready=flat.premises(p,11)
    one=hyp(hs[4])
    zero=lt_trans(pa(6),one)
    body=apply(p,*map(hyp,hs[:5]),*bit_facts(x,one),*map(hyp,hs[8:]))
    base=hs[:5]+hs[8:]
    counts=gen(x,body)
    def at_graph(y,t,v):
        return sub(sub(root(t,v),tw.N,M),x,row_code(y))
    graph=at_graph
    print('counts',W.total_lines,len(W.expr),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,flush=True)
    y,t,v=vs(1857,3)
    assert proj(at(counts,y),0).f==A(V(3906),Bex(V(3907),B,graph(y,V(3906),V(3907))))


def read(y,v):
    return graph(y,M,v)


def bind_inputs(qs,flag):
    return every([(v,B) for v in qs],flag)


def aligned(xs):
    t=V(1871)
    ds=vs(1880,4)
    flag=chain(*(digit(x,t,d) for x,d in zip(xs,ds)),EQ(add(*ds[:2]),add(*ds[2:])))
    return Ball(t,M,bind_inputs(ds,flag))


def select_from_rows(th,variables,goal):
    return many(th,*[(v,lt) for v,lt in zip(variables,goal)])


def sums_equal():
    xs=vs(1860,4)
    ys=vs(1864,4)
    ps=vs(1872,4)
    ds=vs(1880,4)
    t=V(1871)
    ready=hyp(aligned(xs))
    parts=[split(at(counts,x),5) for x in xs]
    current=[hyp(LT(y,B)) for y in ys]
    def tags(t):return [graph(x,t,y) for x,y in zip(xs,ys)]
    def claim(t):
        return IF(LE(t,M),bind_inputs(ys,chain(*tags(t),EQ(add(*ys[:2]),add(*ys[2:])))))
    def close(t,th):
        return intro(LE(t,M),intro_all([(y,B) for y in ys],intros(tags(t),th)))
    base0=[law(r[3],y,l,hyp(g)) for r,y,l,g in zip(parts,ys,current,tags(Z))]
    at0=trans(P.both(*base0[:2],add),flip(P.both(*base0[2:],add)))
    initial=close(Z,at0)
    high=hyp(LE(suc(t),M))
    small=lt_le(at(D.gt,t),high)
    old=use(hyp(claim(t)),weak_lt(small))
    previous=[at(r[0],t) for r in parts]
    digits=[at(bit_facts(x,one)[0],t) for x in xs]
    def loop(j,lt,info):
        if j<8:
            pr=(previous+digits)[j]
            return get(pr,(ps+ds)[j],lambda l,g:loop(j+1,lt+[l],info+[g]))
        ls,ld=lt[:4],lt[4:]
        gs,gd=info[:4],info[4:]
        before=apply(select_from_rows(old,ps,ls),*gs)
        delta=apply(select_from_rows(inst(ready,t,small),ds,ld),*gd)
        cs=[]
        for i,r in enumerate(parts):
            cs.append(law(r[-1],t,small,ys[i],current[i],hyp(tags(suc(t))[i]),ps[i],ls[i],gs[i],ds[i],ld[i],gd[i]))
        et=P.both(before,delta,add)
        return combine(P.both(*cs[:2],add),norm(add(add(ps[0],ds[0]),add(ps[1],ds[1])),D.data(et)[0]),
                 et,norm(D.data(et)[1],add(add(ps[2],ds[2]),add(ps[3],ds[3]))),flip(P.both(*cs[2:],add)))
    step=close(suc(t),loop(0,[],[]))
    result=use(at(induction(t,claim(t),initial,step),M),pa(15,M))
    return gens(xs,intro(ready.f,result))


def fixed(flag):
    t,v,y=vs(1890,3)
    r=split(at(counts,x),5)
    z=O if flag else Z
    bits=hyp(Ball(t,M,bit(x,t) if flag else -bit(x,t)))
    lv=hyp(LT(v,B))
    def I(t):
        return IF(LE(t,M),Ball(v,B,IF(graph(x,t,v),EQ(v,t if flag else Z))))
    def close(t,th):
        return intro(LE(t,M),intro_all([(v,B)],intro(graph(x,t,v),th)))
    initial=close(Z,law(r[3],v,lv,hyp(graph(x,Z,v))))
    hi=hyp(LE(suc(t),M))
    small=lt_le(at(D.gt,t),hi)
    def advance(ly,g):
        eq=law(hyp(I(t)),weak_lt(small),y,ly,g)
        change=law(r[-1],t,small,v,lv,hyp(graph(x,suc(t),v)),y,ly,g,z,one if flag else zero,
                   special(x,t,inst(bits,t,small),flag))
        after=trans(change,lift(eq,lambda a:add(a,z)))
        return after if flag else trans(after,pa(1,Z))
    more=close(suc(t),get(at(r[0],t),y,advance))
    answer=use(at(induction(t,I(t),initial,more),M),pa(15,M))
    return gen(x,intro(bits.f,answer))


def floor(p,v):
    return AND(LE(mul(M,v),mul(c,p)),LT(mul(c,p),mul(M,suc(v))))


def rounds():
    p,v,u,y=vs(1900,4)
    low=hyp(LE(p,M))
    def division(_,ly,eq):
        small,high=D.under(M,mul(c,p),pm,v,y,ly,eq)
        upper=right(pa(12,c,M),le_le(small,P.scale(c,low)))
        limit=cancel_times(pm,upper)
        return give(Bex(v,suc(c),floor(p,v)),v,D.bounded_succ(limit),pair(small,high))
    available=gen(p,intro(low.f,wrap_ex(at(use(at(D.div,M),pm),mul(c,p)),[v,y],division)))
    def side(x,y):
        bad=hyp(LT(x,y))
        ob=le_lt(proj(hyp(floor(p,y)),0),proj(hyp(floor(p,x)),1))
        return prove_by_contra(bad.f,ob,D.times_l(pm,D.discard(x,y,bad)))
    single=gens([p,v,u],intros([floor(p,v),floor(p,u)],D.anti(side(u,v),side(v,u))))
    return available,single


def prepare():
    global norm,adj,derive,pm,n,c
    norm,adj,derive=setup_normal()
    n,c=vs(1910,2)
    pm=hyp(LT(Z,M))
    a=sums_equal()
    b0,b1=fixed(False),fixed(True)
    av,unique=rounds()
    return pack(a,b0,b1,av,unique)


def address(l,a,pair=False):
    key=twice(add(mul(l,suc(n)),a))
    return suc(key) if pair else key


def position(l,a,v):
    p=V(1919)
    return AND(LE(add(l,a),n),Bex(p,B,AND(read(address(l,a),p),floor(p,v))))


def flat_margin(p,y):
    return AND(LT(mul(c,p),add(mul(c,y),M)),LT(mul(c,y),add(mul(c,p),M)))


def rounded_join():
    p,y,d,e,u,v,w=vs(1920,7)
    premise=EQ(add(p,y),add(d,e))
    align=hyp(premise)
    thin=hyp(flat_margin(p,y))
    left0,right0,parent=map(hyp,[floor(d,u),floor(e,v),floor(p,w)])
    def side(j):
        if j==0:
            a,b=twice(w),add(u,v)
            conditions=[proj(parent,0),proj(parent,0),weak_lt(proj(left0,1)),weak_lt(proj(right0,1))]
            swap=align
        else:
            a,b=add(u,v),twice(w)
            conditions=[proj(left0,0),proj(right0,0),weak_lt(proj(parent,1)),weak_lt(proj(parent,1))]
            swap=flip(align)
        big=hyp(LT(add(b,twice(O)),a))
        gap=P.scale(M,D.discard(*D.data(big),big))
        close=proj(thin,j)
        credit=D.discard(*D.data(close),close)
        bad=derive(O,Z,gap,credit,P.scale(c,same_le(swap)),*conditions)
        return prove_by_contra(big.f,pa(6),bad)
    return gens([p,y,d,e,u,v,w],intros([premise,thin.f,left0.f,right0.f,parent.f],pair(side(0),side(1))))


def interval_tree(query=None):
    if query is None:query=lambda x:R(x,Z)
    same_count,all0,all1,available,single=split(prepare(),5)
    join=rounded_join()
    l,a,u,v,w,p,q,y=vs(1930,8)
    d,e=vs(1940,2)
    legal=hyp(LE(add(l,a),n))
    pos=hyp(LT(Z,a))
    def evalrow(x):return split(at(counts,x),5)
    def lookup(x,fn):return get(at(evalrow(x)[0],M),p,fn)
    def ready(lp,g):
        value=law(evalrow(address(l,a))[1],M,p,lp,g)
        found=law(available,p,right(pa(10,M),value))
        goal=Bex(u,suc(c),position(l,a,u))
        def receive(lu,f):
            out=give(-W.expr[-position(l,a,u)][2],p,lp,pair(g,f))
            return give(goal,u,lu,pair(legal,out))
        return get(found,u,receive)
    total=gens([l,a],intros([pos.f,legal.f],lookup(address(l,a),ready)))
    def compare(lp,f):
        g,r=split(f)
        def right0(lq,data):
            g0,r0=split(data)
            eq=law(evalrow(address(l,a))[2],M,p,lp,q,lq,g,g0)
            return law(single,p,u,v,r,rw(flip(eq),lambda z:floor(z,v),r0))
        return get(proj(hyp(position(l,a,v)),1),q,right0)
    out=get(proj(hyp(position(l,a,u)),1),p,compare)
    uniq=gens([l,a,u,v],intros([pos.f,position(l,a,u),position(l,a,v)],out))
    def fixed_bits(x,yes):
        t=V(1890)
        return Ball(t,M,bit(x,t) if yes else -bit(x,t))
    def value(x,yes,lp,g,constant):
        eq=law(all1 if yes else all0,x,constant,p,lp,g)
        price=c if yes else Z
        times=norm(mul(c,M if yes else Z),mul(M,price))
        low=trans(lift(eq,lambda z:mul(c,z)),times)
        high=D.H(flip(D.succmul(M,price)),D.L(pa(1,mul(M,price)),D.add_l(mul(M,price),pm)))
        return pair(same_le(flip(low)),D.L(flip(low),high))
    leaf=query(l)
    short=address(l,O)
    units=hyp(Ball(l,n,AND(IF(leaf,fixed_bits(short,True)),IF(-leaf,fixed_bits(short,False)))))
    ll=hyp(LT(l,n))
    def endpoint(lp,g):
        def set_value(yes):
            flag=leaf if yes else -leaf
            data=use(proj(inst(units,l,ll),0 if yes else 1),hyp(flag))
            exact=value(short,yes,lp,g,data)
            target=position(l,O,c if yes else Z)
            bound=D.discard(l,n,ll)
            res=give(-W.expr[-target][2],p,lp,pair(g,exact))
            return intro(flag,pair(bound,res))
        return pair(set_value(True),set_value(False))
    unit=intro_all([(l,n)],lookup(short,endpoint))
    print('unit',W.total_lines,flush=True)
    # Agreement of the two parent translates with the two child reads.
    big=address(l,twice(a))
    alt=address(l,twice(a),True)
    children=[address(l,a),address(add(l,a),a)]
    group=[big,alt,*children]
    align=aligned(group)
    flat0=every([(p,B),(y,B)],chain(read(big,p),read(alt,y),flat_margin(p,y)))
    enough=LE(add(l,twice(a)),n)
    joint=hyp(All([l,a],chain(pos.f,enough,AND(align,flat0))))
    ll0,rr0,tt0=map(hyp,[position(l,a,u),position(add(l,a),a,v),position(l,twice(a),w)])
    bits,margin=split(law(joint,l,a,pos,proj(tt0,0)))
    ident=use(at(same_count,*group),bits)
    def first(ld,g0):
        gd,fd=split(g0)
        def other(le,g1):
            ge,fe=split(g1)
            def parent(lp,g2):
                gp,fp=split(g2)
                def mate(ly,gy):
                    match=law(ident,p,lp,y,ly,d,ld,e,le,gp,gy,gd,ge)
                    close=law(margin,p,lp,y,ly,gp,gy)
                    return law(join,p,y,d,e,u,v,w,match,close,fd,fe,fp)
                return get(at(evalrow(alt)[0],M),y,mate)
            return get(proj(tt0,1),p,parent)
        return get(proj(rr0,1),e,other)
    step=gens([l,a,u,v,w],intros([pos.f,ll0.f,rr0.f,tt0.f],get(proj(ll0,1),d,first)))
    print('join',W.total_lines,flush=True)
    # The same graph supplies exact endpoint values for a constant full test.
    k=V(1945)
    big=address(Z,n)
    def constant(yes):
        test=Ball(k,n,query(k) if yes else -query(k))
        allbits=hyp(IF(test,fixed_bits(big,yes)))
        def got(lp,data):
            g,f=split(data)
            target=value(big,yes,lp,g,use(allbits,hyp(test)))
            return law(single,p,v,c if yes else Z,f,target)
        out=get(proj(hyp(position(Z,n,v)),1),p,got)
        return allbits.f,intro(test,gen(v,intro(position(Z,n,v),out)))
    er0,u0=constant(False)
    er1,u1=constant(True)
    complete=pack(total,uniq,unit,step,pair(u0,u1))
    return gens([n,c],intros([units.f,joint.f,er0,er1],complete))


def main(depth):
    start(depth,'certs/narrow/interval.lk')
    from leanless.padded import enlarge
    from leanless.scale import doublings
    tree=intro(LT(Z,M),interval_tree())
    thm=gens([h,B,U,b,M],intros(base,pair(counts,tree)))
    xs=vs(1970,4)
    conditions,frame,inputs=enlarge(*xs,depth)
    size=LE(M,squares(frame[0],depth))
    proof=law(thm,*frame,M,*inputs,hyp(size))
    W.finish(gens([*xs,M],intros([*conditions,size],proof)))
    print('end',W.total_lines,len(W.expr),flush=True)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
