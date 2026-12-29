"""Reconstruct the sentences independently. Only imports the unmodified primitive checker."""
from functools import lru_cache
from pathlib import Path
import sys
import check as C
from check import make, OR, AND, IF, ALL, plus as add, mul, eq, lt, zero as Z, one as O, need


def V(i):return make('v',i)
def vs(i,n):return list(map(V,range(i,i+n)))
def s(t):return add(t,O)
def double(t):return add(t,t)
def four(t):return double(double(t))
def le(x,y):return -lt(y,x)
def be(x,b,f):return make('E',x,AND(lt(x,b),f))
def ba(x,b,f):return ALL(x,IF(lt(x,b),f))
def R(x,y):return make('R',x,y)


def natural(n):
    x=O
    for _ in range(n-1):x=s(x)
    return x


def repeated(y,d):
    for _ in range(d):y=mul(y,y)
    return y


def formula(xs,hs,f):
    for p in reversed(hs):f=IF(p,f)
    for x in reversed(xs):f=ALL(x,f)
    return f


def conj(*ps):
    f=ps[-1]
    for p in ps[-2::-1]:f=AND(p,f)
    return f


def conclusion(a):
    p,d,t=map(V,[3016,3320,3319])
    divisor=be(t,s(p),eq(p,mul(d,t)))
    prime=AND(lt(O,p),ba(d,s(p),IF(divisor,OR(eq(d,O),eq(d,p)))))
    u=a
    for _ in range(10):u=mul(u,a)
    return be(p,s(u),AND(lt(a,p),prime))


def size(a):return repeated(mul(natural(8),mul(a,a)),3)


def log_properties(log):
    u,i,j=vs(1310,3)
    total=ALL(u,IF(lt(Z,u),be(i,u,AND(log(u,i),ALL(j,IF(log(u,j),eq(j,i)))))))
    x,y=vs(1440,2)
    laws=AND(log(O,Z),formula([x,y],[log(x,y)],AND(log(double(x),s(y)),log(s(double(x)),s(y)))))
    return total,laws


def square(log):
    a,X,e,k=xs=vs(3800,4)
    room=le(repeated(s(s(s(e))),1),k)
    return formula(xs,[le(natural(6),a),lt(Z,X),log(size(a),e),log(X,k),room],conclusion(a))


def wphp(bound=None):
    n,x,z,y=vs(141,4)
    m=double(n)
    total=ba(x,m,be(y,n,R(x,y)))
    hit=be(x,m,be(z,m,be(y,n,conj(R(x,y),R(z,y),-eq(x,z)))))
    hs=[lt(Z,n)]
    if bound is not None:hs.append(le(n,bound))
    return formula([n],[*hs,total],hit)


def guarded(log):
    y,X,e,k=xs=vs(3800,4)
    room=le(repeated(s(s(s(e))),1),k)
    return formula(xs,[lt(Z,y),lt(Z,X),log(y,e),log(X,k),room],wphp(y))


def arithmetic_log(goal,statement=square):
    # Extract the definition only. Rebuild and check its totality, uniqueness
    # and binary recursion laws as conjuncts in the very same singleton.
    x,i=vs(1310,2)
    a=-C.nodes[-goal][1]
    b=C.nodes[-C.nodes[-a][2]][2]
    c=-C.nodes[-C.nodes[b][2]][2]
    body=-C.nodes[-c][1]
    need(C.free[abs(body)]==C.free[x]|C.free[i] and C.bounded[abs(body)])
    def log(t,v):
        return C.subst(C.subst(body,x,t),i,v)
    # The number-log definition must be independent of the oracle.
    todo=[abs(body)]
    seen=set()
    while todo:
        head=todo.pop()
        if head in seen:continue
        seen.add(head)
        op,*fields=C.nodes[head]
        need(op!='R')
        if op!='v':todo.extend(map(abs,fields))
    return conj(*log_properties(log),statement(log))


def dy(n):
    a,b,k=vs(240,3)
    even=be(k,s(a),eq(double(k),a))
    return AND(lt(Z,n),ba(a,s(n),ba(b,s(n),IF(eq(mul(a,b),n),IF(lt(O,a),even)))))


def space():
    h,A,U,m,Q,l,t=xs=[*vs(80,4),V(97),V(85),V(86)]
    def rank(i,z):
        w,q=vs(280,2)
        return AND(dy(z),be(w,s(z),AND(eq(add(z,w),add(O,mul(A,w))),be(q,s(z),eq(w,add(mul(m,q),i))))))
    def read(i,v,word=t):
        w,r,j=map(V,[45,44,283])
        addr=AND(rank(i,w),ba(j,w,-rank(i,j)))
        digit=add(mul(A,r),v)
        slot=be(r,s(word),AND(le(mul(w,digit),word),lt(word,mul(w,s(digit)))))
        return be(w,s(U),AND(addr,slot))
    i,x,y=vs(87,3)
    tick=ba(i,l,be(x,s(Q),be(y,s(Q),conj(read(i,x),read(s(i),y),eq(y,double(x))))))
    pre=[lt(h,m),eq(A,s(m)),dy(A),be(V(282),s(U),rank(h,V(282))),
         lt(Q,A),le(l,h),lt(t,mul(A,U)),read(Z,O),read(l,Q),tick]
    return xs,pre,Q,read


def local(name):
    xs,hs,Q,_=space()
    if name=='gap':
        a=V(3015)
        return formula([a,*xs],[le(natural(6),a),*hs,le(size(a),Q)],conclusion(a))
    if name=='tiny':
        n=V(84)
        m,b=double(n),n
        guards=[lt(O,n),le(n,Q)]
        xs.append(n)
    else:
        m,b=vs(3700,2)
        n=repeated(b,3)
        guards=[lt(O,n),le(n,Q),lt(Z,b),le(mul(s(natural8()),b),mul(natural8(),m))]
        xs.extend([m,b])
    x,z,y=vs(142,3)
    total=ba(x,m,be(y,b,R(x,y)))
    hit=be(x,m,be(z,m,be(y,b,conj(R(x,y),R(z,y),-eq(x,z)))))
    return formula(xs,[*hs,*guards,total],hit)


def natural8():return double(four(O))


def band(x,y,e):
    return [le(x,add(y,e)),le(y,add(x,e))]


def selection():
    xs,hs,Q,read=space()
    h,A,U,m,_,L,T=xs
    b,u,K,N=vs(1100,4)
    div=s(b)
    length=mul(s(u),double(mul(div,div)))
    J=add(length,mul(s(u),s(div)))
    needroom=add(J,s(s(double(length))))
    hs.extend([lt(O,Q),le(needroom,L),lt(K,s(Q)),read(u,K),lt(N,s(Q)),read(length,N)])
    word,t,k=V(1000),V(1001),V(1003)
    a,c,i,x,j,y,z=vs(970,7)
    def path():
        even,odd=eq(y,double(x)),eq(y,s(double(x)))
        up,same=eq(z,s(j)),eq(z,j)
        one=IF(R(t,i),OR(AND(odd,up),AND(even,same)))
        zero=IF(-R(t,i),OR(AND(even,up),AND(odd,same)))
        row=conj(read(i,x,a),read(i,j,c),read(s(i),y,a),read(s(i),z,c),AND(one,zero))
        for r in [z,y,j,x]:row=be(r,Q,row)
        tape=conj(read(Z,Z,a),read(Z,Z,c),ba(i,length,row),read(length,word,a),read(length,k,c))
        return be(a,mul(A,U),be(c,mul(A,U),tape))
    out=be(word,N,ba(t,K,be(k,Q,AND(path(),lt(mul(double(div),k),mul(length,s(s(div))))))))
    return formula([*xs,b,u,K,N],hs,out)


def weighted(paired=False):
    xs,hs,Q,read=space()
    h,A,U,m,_,L,T=xs
    b,u,K,N=vs(1100,4)
    div=s(b)
    length=mul(s(u),double(mul(div,div)))
    J=add(length,mul(s(u),s(div)))
    needroom=add(J,s(s(double(length))))
    hs.extend([lt(O,Q),le(needroom,L),lt(K,s(Q)),read(u,K),lt(N,s(Q)),read(length,N),lt(N,Q)])
    word,t,k,p=map(V,[1000,1160,1190,1191])
    c,d,i,x,a,y,z=vs(1170,7)
    w,r=vs(1150,2)
    def threshold(t,i,r):
        before,present=lt(w,r),R(add(t,w),i)
        return ba(w,k,AND(IF(before,present),IF(present,before)))
    def path():
        even,odd=eq(y,double(x)),eq(y,s(double(x)))
        level=threshold(t,i,r)
        pay=AND(IF(odd,eq(z,add(a,r))),IF(even,eq(add(z,r),add(a,k))))
        charge=conj(OR(even,odd),le(a,z),ba(r,s(k),IF(level,pay)))
        row=conj(read(i,x,c),read(i,a,d),read(s(i),y,c),read(s(i),z,d),charge)
        for v in [z,y,a,x]:row=be(v,Q,row)
        tape=conj(read(Z,Z,c),read(Z,Z,d),ba(i,length,row),read(length,word,c),read(length,p,d))
        return be(c,mul(A,U),be(d,mul(A,U),tape))
    lim=mul(mul(length,s(s(div))),k)
    if paired:
        v=V(1195)
        k=V(1161)
        alpha,beta,idx=vs(1200,3)
        lim=mul(mul(length,s(s(div))),k)
        both=conj(threshold(t,idx,alpha),threshold(v,idx,beta),eq(add(alpha,beta),k))
        match=ba(idx,length,be(alpha,s(k),be(beta,s(k),both)))
        val=mul(double(div),p)
        score=conj(path(),le(val,lim),le(mul(double(div),mul(k,length)),add(val,lim)))
        cond=[lt(Z,k),le(add(t,k),K),le(add(v,k),K),lt(lim,Q),match]
        result=be(word,N,formula([t,v,k],cond,be(p,Q,score)))
    else:
        out=be(p,Q,AND(path(),le(mul(double(div),p),lim)))
        result=be(word,N,formula([t,k],[lt(Z,k),le(add(t,k),K),lt(lim,Q)],out))
    return formula([*xs,b,u,K,N],hs,result)


def walk_statement(div,length,width,T,Q,N,ready,paths,word,r,total,pick):
    J,B,D,i,p,q,w,t,z,a,b,c,d,e,f,X,Y,U,Z2=vs(1612,19)
    def key(i,p):return add(mul(i,B),p)
    def ok(i,p):return R(key(i,p),Z)
    def diff(i,p,a,b):return R(key(i,p),s(double(add(mul(a,D),b))))
    @lru_cache(None)
    def matrix(x):
        if x<0:return -matrix(-x)
        tag,*terms=C.nodes[x]
        if tag=='R':
            u,v=terms
            return R(add(mul(key(i,p),T),u),double(s(v)))
        if tag in ('E','|'):return make(tag,*map(matrix,terms))
        return x
    def path(t,x,y):
        out=matrix(paths)
        for arg,value in [(word,w),(r,t),(total,x),(pick,y)]:out=C.subst(out,arg,value)
        return out
    def allpairs(i,p,body):
        return ba(a,D,ba(b,D,IF(diff(i,p,a,b),body)))
    def bound(i):
        return le(mul(div,a),add(mul(div,b),mul(i,double(mul(length,width)))))
    initial=be(p,B,AND(ok(Z,p),allpairs(Z,p,le(a,b))))
    old=conj(diff(i,p,c,d),diff(i,p,e,f),eq(X,add(c,e)),eq(U,add(d,f)))
    for v in [f,e,d,c]:old=be(v,D,old)
    agree=IF(path(t,X,Y),IF(path(z,U,Z2),conj(eq(a,Y),eq(b,Z2),old)))
    for v in [Z2,U,Y,X]:agree=ba(v,Q,agree)
    match=be(t,T,be(z,T,agree))
    update=ba(w,N,be(q,B,AND(ok(s(i),q),allpairs(s(i),q,match))))
    allrows=ba(t,T,C.subst(matrix(ready),r,t))
    local=ba(i,J,ba(p,B,IF(ok(i,p),AND(allrows,update))))
    final=be(p,B,AND(ok(J,p),allpairs(J,p,bound(J))))
    return formula([J,B,D],[initial,local],final)


def choices(means=False,walk=False):
    xs,hs,Q,read=space()
    h,A,U,m,_,L,T=xs
    b,u,K,N=vs(1100,4)
    div=s(b)
    length=mul(s(u),double(mul(div,div)))
    J=add(length,mul(s(u),s(div)))
    room=add(J,s(s(double(length))))
    hs.extend([lt(O,Q),le(room,L),lt(K,s(Q)),read(u,K),lt(N,s(Q)),read(length,N),lt(N,Q)])
    rows,width,Vmax=vs(1300,3)
    k=double(width)
    hs.extend([lt(Z,width),le(mul(k,double(rows)),K),lt(mul(mul(length,s(s(div))),k),Q)])
    word,r,out=map(V,[1000,1350,1355])
    if means:r=V(1400)
    j=V(1202)
    a,d,f,g=vs(1303,4)
    def option(i,x,y):return R(r,add(mul(add(mul(i,Vmax),x),Vmax),y))
    unique=ba(f,Vmax,ba(g,Vmax,IF(option(j,f,g),AND(eq(f,a),eq(g,d)))))
    data=conj(option(j,a,d),le(d,add(width,a)),le(a,add(width,d)),unique)
    ready=ba(j,length,be(a,Vmax,be(d,Vmax,data)))
    if means:
        def path(other,end):
            p,q,i,x,y,v,z=vs(1420 if other else 1410,7)
            odd,even=eq(v,s(double(x))),eq(v,double(x))
            if other:pay=OR(AND(even,eq(z,add(y,d))),AND(odd,eq(z,add(y,a))))
            else:pay=AND(OR(even,odd),eq(z,add(y,add(a,d))))
            inc=be(a,Vmax,be(d,Vmax,AND(option(i,a,d),pay)))
            row=conj(read(i,x,p),read(i,y,q),read(s(i),v,p),read(s(i),z,q),inc)
            for var in [z,v,y,x]:row=be(var,Q,row)
            trace=conj(read(Z,Z,p),read(Z,Z,q),ba(i,length,row),read(length,word,p),read(length,end,q))
            return be(p,mul(A,U),be(q,mul(A,U),trace))
        hs.append(lt(double(mul(Vmax,length)),Q))
        total,pick=vs(1406,2)
        error=double(mul(length,width))
        if walk:
            paths=AND(path(False,total),path(True,pick))
            claim=walk_statement(div,length,width,rows,Q,N,ready,paths,word,r,total,pick)
            return formula([*xs,b,u,K,N,rows,width,Vmax],hs,claim)
        body=conj(path(False,total),path(True,pick),*band(mul(div,double(pick)),mul(div,total),error))
        claim=be(word,N,ba(r,rows,IF(ready,be(total,Q,be(pick,Q,body)))))
        return formula([*xs,b,u,K,N,rows,width,Vmax],hs,claim)
    p,q,i,x,y,v,z=vs(1170,7)
    odd,even=eq(v,s(double(x))),eq(v,double(x))
    pay=conj(option(i,a,d),IF(odd,eq(add(z,d),add(add(y,width),a))),
        IF(even,eq(add(z,a),add(add(y,width),d))))
    inc=AND(OR(even,odd),be(a,Vmax,be(d,Vmax,pay)))
    row=conj(read(i,x,p),read(i,y,q),read(s(i),v,p),read(s(i),z,q),inc)
    for var in [z,v,y,x]:row=be(var,Q,row)
    trace=conj(read(Z,Z,p),read(Z,Z,q),ba(i,length,row),read(length,word,p),read(length,out,q))
    history=be(p,mul(A,U),be(q,mul(A,U),trace))
    center=mul(length,width)
    score=conj(history,*band(mul(div,out),mul(div,center),double(center)))
    claim=be(word,N,ba(r,rows,IF(ready,be(out,Q,score))))
    return formula([*xs,b,u,K,N,rows,width,Vmax],hs,claim)


def sampling(log,walk=False):
    X,b,u,D,w,Vmax,l,alpha,beta,gamma=xs=vs(1450,10)
    A,m,q,t,K,N=vs(1460,6)
    d=s(b)
    length=mul(s(u),double(mul(d,d)))
    h=add(add(length,mul(s(u),s(d))),s(s(double(length))))
    n=mul(double(w),double(D))
    price=mul(mul(length,s(s(d))),double(w))
    values=double(mul(Vmax,length))
    hs=[lt(Z,X),lt(Z,D),lt(Z,w),lt(Z,Vmax),log(X,l),log(n,alpha),log(price,beta),log(values,gamma),
          le(mul(s(s(h)),s(s(h))),l),lt(alpha,u),lt(beta,h),lt(gamma,h)]
    # Substitute here in the independently reconstructed theorem on pairs.
    th=choices(True,walk)
    for term in (h,A,X,m,q,h,t,b,u,K,N,D,w,Vmax):
        op,var,neg=C.nodes[-th]
        need(op=='E')
        th=-C.subst(neg,var,term)
    args=[]
    for _ in range(21):
        op,negative,th=C.nodes[th]
        need(op=='|')
        args.append(-negative)
    if walk:
        tag=V(1710)
        @lru_cache(None)
        def family(t):
            if t<0:return -family(-t)
            op,*vals=C.nodes[t]
            if op=='R':
                x,y=vals
                k=add(tag,x)
                return R(s(add(mul(k,k),x)),y)
            if op in ('E','|'):return make(op,*map(family,vals))
            return t
        th=ALL(tag,family(th))
    obj=conj(*(args[j] for j in [0,1,2,3,7,8,9,13,15]),th)
    for i,bd in [(N,s(q)),(K,s(q)),(t,mul(A,X)),(q,A),(m,s(A)),(A,X)]:obj=be(i,bd,obj)
    return formula(xs,hs,obj)


def factor(log,walk=False):
    X,H,u,T,w,Vmax=vs(1530,6)
    r=s(u)
    low=O
    for _ in range(64):low=double(low)
    bounds=conj(le(low,r),le(repeated(r,3),H),le(H,repeated(r,4)))
    th=sampling(log,walk)
    for term in (X,u,u,T,w,Vmax,H,Z,Z,Z):
        op,var,neg=C.nodes[-th]
        need(op=='E')
        th=-C.subst(neg,var,term)
    for _ in range(12):
        op,negative,th=C.nodes[th]
        need(op=='|')
    limit=repeated(H,46)
    args=[T,w,Vmax]
    rows=formula(args,[*[lt(Z,v) for v in args],*[le(v,limit) for v in args]],th)
    return formula([X,H],[lt(Z,X),log(X,H),le(repeated(low,3),H)],be(u,H,AND(bounds,rows)))


def frame_sample(walk=False):
    h,B,U,m,X=vs(1580,5)
    padded=O
    for _ in range(512):padded=double(padded)
    height=add(h,padded)
    bound=double(mul(U,repeated(double(O),512)))
    terms,hs,_,_=space()
    cond=hs[:4]
    for v,t in zip(terms,[h,B,U,m]):cond=[C.subst(p,v,t) for p in cond]
    # The conclusion beneath the numerical hypotheses contains no logarithm.
    th=factor(eq,walk)
    for t in (X,height):
        tag,i,g=C.nodes[-th]
        need(tag=='E')
        th=-C.subst(g,i,t)
    for _ in range(3):
        tag,_,th=C.nodes[th]
        need(tag=='|')
    return formula([h,B,U,m],cond,be(X,bound,th))


def doubled(t,n):
    for _ in range(n):t=double(t)
    return t


def jump():
    r,m,j,c,L,i,w,v=vs(1700,8)
    K=doubled(O,16)
    profit=lt(mul(c,repeated(double(j),16)),repeated(r,16))
    step=be(v,L,AND(R(s(i),v),le(mul(r,v),mul(mul(double(j),m),w))))
    cond=formula([i,w],[le(s(i),K),lt(w,L),R(i,w)],step)
    t=V(1722)
    result=be(t,L,AND(R(K,t),lt(mul(c,t),repeated(m,16))))
    return formula([r,m,j,c,L],[lt(Z,m),profit,AND(lt(O,L),R(Z,O)),cond],result)


def product(log):
    h,A,U,b,X=vs(1580,5)
    u=V(1532)
    n,j,c,B,D=vs(1740,5)
    H=add(h,doubled(O,512))
    L=repeated(H,46)
    r=s(u)
    m=mul(r,double(mul(r,r)))
    i,w,v,p,a,y=vs(1730,6)
    K=doubled(O,16)
    def tag(i,w):return add(mul(i,L),w)
    def good(i,w):return R(Z,tag(i,w))
    def local(x,z):
        k=add(tag(i,w),x)
        return R(s(add(mul(k,k),x)),z)
    cell=add(mul(j,B),p)
    ok=local(cell,Z)
    edge=local(cell,s(double(add(mul(a,D),y))))
    attained=be(a,D,be(y,D,AND(edge,eq(a,add(y,v)))))
    readout=ba(p,B,IF(ok,be(v,L,AND(good(s(i),v),OR(eq(v,Z),attained)))))
    th=sampling(log,True)
    def specialize(f,vals):
        for val in vals:
            op,z,body=C.nodes[-f]
            need(op=='E')
            f=-C.subst(body,z,val)
        return f
    th=specialize(th,[X,u,u,L,w,L,H,Z,Z,Z])
    for _ in range(12):th=C.nodes[th][2]
    box=[]
    for _ in range(6):
        _,z,body=C.nodes[th]
        _,ne,nt=C.nodes[-body]
        box.append((z,C.nodes[-ne][2]))
        th=-nt
    guards=[]
    for _ in range(9):
        _,nf,nt=C.nodes[-th]
        guards.append(-nf)
        th=-nt
    walk=specialize(th,[tag(i,w),j,B,D])
    _,init,next0=C.nodes[walk]
    _,moves,_=C.nodes[next0]
    mechanics=formula([],guards,conj(-init,-moves,readout))
    for z,bound in reversed(box):mechanics=ba(z,bound,mechanics)
    step=AND(IF(eq(Z,w),good(s(i),Z)),IF(lt(Z,w),mechanics))
    protocol=formula([i,w],[le(s(i),K),lt(w,L),good(i,w)],step)
    t=V(1722)
    M=repeated(m,16)
    outcome=be(t,L,AND(good(K,t),lt(mul(c,t),M)))
    result=AND(le(M,repeated(H,15)),IF(good(Z,O),IF(protocol,outcome)))
    th=formula([n,j,c,B,D],[lt(Z,n),log(n,j),le(n,repeated(H,42)),le(c,repeated(H,9))],result)
    bounds=conj(le(doubled(O,64),r),le(repeated(r,3),H),le(H,repeated(r,4)))
    terms,hs,_,_=space()
    cond=hs[:4]
    for v,t in zip(terms,[h,A,U,b]):cond=[C.subst(x,v,t) for x in cond]
    cap=double(mul(U,repeated(double(O),512)))
    return formula([h,A,U,b],cond,be(X,cap,be(u,H,AND(bounds,th))))


def quadratics():
    B,w,x,y,z,X,Y,F,a,b,c,d,e,g=vs(2370,14)
    u,v=[a,b,c],[d,e,g]
    sz=mul(B,mul(w,w))
    def val(t,q):return add(q[0],mul(t,add(q[1],mul(t,q[2]))))
    def ix(t,q):return add(mul(sz,t),val(t,q))
    same=conj(*[eq(i,j) for i,j in zip(u,v)])
    small=[lt(i,B) for i in u+v]
    ordered=[lt(x,y),lt(y,z)]
    L,Q=[x,y,z],[X,Y,F]
    first=formula([*L,*u,*v],[*ordered,*[eq(val(i,u),val(i,v)) for i in L]],same)
    bound=formula([B,w,x,*u],[lt(x,w),*small[:3]],AND(lt(val(x,u),sz),lt(ix(x,u),mul(sz,w))))
    pair=formula([B,x,y,a,b],[lt(a,B),lt(b,B),eq(add(mul(B,x),a),add(mul(B,y),b))],AND(eq(x,y),eq(a,b)))
    match=[eq(ix(i,u),ix(j,v)) for i,j in zip(L,Q)]
    last=formula([B,w,*L,*Q,*u,*v],[*small,*[lt(i,w) for i in L+Q],*ordered,*match],same)
    return conj(first,bound,pair,last)


def anchor_parameters(log,extend=None):
    h,B,U,m,n,c=xs=vs(2440,6)
    X,L,j,v,P,p,W,A,E=variables=vs(2446,9)
    H=add(h,doubled(O,512))
    Y=repeated(X,12)
    u=doubled(s(L),7)
    w=add(u,doubled(u,3))
    b=add(add(double(s(j)),s(j)),s(double(v)))
    rate=mul(repeated(H,9),mul(H,H))
    M=mul(mul(P,P),double(mul(p,p)))
    prior,orig,_,_=space()
    hs=orig[:4]
    for x,t in zip(prior[:4],xs[:4]):hs=[C.subst(g,x,t) for g in hs]
    hs.extend([lt(Z,n),le(n,repeated(H,42)),le(c,repeated(H,9))])
    flags=[lt(Z,X),log(X,H),log(H,L),log(n,j),dy(v),le(w,v),le(v,double(w)),dy(P),log(P,w),
           dy(p),log(p,v),lt(Z,W),eq(mul(P,W),double(mul(p,p))),dy(A),log(A,b),
           le(mul(rate,E),M),lt(M,mul(rate,s(E))),lt(repeated(s(s(s(b))),1),H),lt(mul(j,s(b)),H),
           lt(double(mul(b,mul(rate,rate))),P),lt(mul(c,mul(j,E)),M),lt(Z,M),lt(M,repeated(H,13))]
    bounds=[double(mul(U,repeated(double(O),512))),H,n,s(double(w)),Y,Y,s(double(mul(Y,Y))),X,s(M)]
    body=conj(*flags)
    if extend:body=AND(body,extend(xs,variables,H,b,rate,M))
    for a,d in reversed(list(zip(variables,bounds))):body=be(a,d,body)
    return formula(xs,hs,body)


def consumers(source,n,c,M,A,detail=False):
    # Derive the graph used on each occurrence from the independently
    # reconstructed interval formula. No symbols or targets from the writer.
    total=-C.nodes[-source][1]
    rest=source
    for _ in range(4):rest=-C.nodes[-rest][2]
    base=total
    for _ in range(2):base=-C.nodes[-base][2]
    for _ in range(2):base=C.nodes[base][2]
    base=-C.nodes[-C.nodes[base][2]][2]
    def pos(l,d,v):
        return C.subst(C.subst(C.subst(base,V(1930),l),V(1931),d),V(1932),v)
    def avg(d,x,v):
        l,r=vs(2356,2)
        item=be(l,s(x),conj(eq(r,mul(d,l)),le(r,x),lt(x,add(r,d))))
        return be(r,n,AND(item,pos(r,d,v)))
    def bit(j,x):
        p=V(3832)
        y=mul(double(j),p)
        cell=AND(le(y,x),lt(x,mul(double(j),s(p))))
        return be(p,s(x),AND(cell,le(add(y,j),x)))
    def flip(d,x,y):
        j=V(2450)
        def iff(a,b):return AND(IF(a,b),IF(b,a))
        return ba(j,n,IF(dy(j),iff(bit(j,y),-iff(bit(j,x),eq(j,d)))))
    def value(x,v):
        a=R(x,s(add(M,A)))
        return AND(IF(a,eq(v,c)),IF(-a,eq(v,Z)))
    def error(v,w,z):return conj(*band(double(z),add(v,w),double(O)))
    d,x,y,v,w,z=vs(2380,6)
    first=formula([d,x],[dy(d),le(d,n),lt(x,n)],be(v,s(c),avg(d,x,v)))
    each=formula([d,x,v,w],[lt(Z,d),avg(d,x,v),avg(d,x,w)],eq(v,w))
    bottom=ba(x,n,ALL(v,IF(avg(O,x,v),value(x,v))))
    top=be(w,s(c),ba(x,n,ALL(v,IF(avg(n,x,v),eq(v,w)))))
    step=formula([d,x,y,v,w,z],[dy(d),lt(d,n),lt(x,n),lt(y,n),flip(d,x,y),avg(d,x,v),avg(d,y,w),avg(double(d),x,z)],error(v,w,z))
    aligned=IF(dy(n),conj(first,each,bottom,top,step))
    h,B,U,m=pars=vs(2480,4)
    word,L=vs(2296,2)
    def rank(i,z):
        a,b=vs(280,2)
        return AND(dy(z),be(a,s(z),AND(eq(add(z,a),add(O,mul(B,a))),be(b,s(z),eq(a,add(mul(m,b),i))))))
    def read(i,v):
        w,r,j=map(V,[45,44,283])
        addr=AND(rank(i,w),ba(j,w,-rank(i,j)))
        digit=add(mul(B,r),v)
        slot=be(r,s(word),AND(le(mul(w,digit),word),lt(word,mul(w,s(digit)))))
        return be(w,s(U),AND(addr,slot))
    a,b,k=vs(2155,3)
    steps=ba(k,L,be(a,B,be(b,B,conj(read(k,a),read(s(k),b),eq(b,double(a))))))
    pre=[lt(h,m),eq(B,s(m)),dy(B),be(V(282),s(U),rank(h,V(282))),
         le(L,h),lt(word,mul(B,U)),lt(n,B),conj(read(Z,O),steps,read(L,n))]
    def tree(k,x,v):
        a=V(2358)
        return be(a,s(n),AND(read(k,a),avg(a,x,v)))
    k,x,y,d,a,z,v,w=vs(2361,8)
    i,b=V(2590),V(2592)
    width=ba(i,L,be(b,n,AND(dy(b),read(i,b))))
    full=formula([k,x],[le(k,L),lt(x,n)],be(v,s(c),tree(k,x,v)))
    uniq=formula([k,x,v,w],[le(k,L),tree(k,x,v),tree(k,x,w)],eq(v,w))
    seed=ba(x,n,ALL(v,IF(tree(Z,x,v),value(x,v))))
    root=be(v,s(c),ba(x,n,ALL(w,IF(tree(L,x,w),eq(w,v)))))
    step=formula([k,d,x,y,v,w,z],[lt(k,L),lt(d,n),read(k,d),lt(x,n),lt(y,n),flip(d,x,y),tree(k,x,v),tree(k,y,w),tree(s(k),x,z)],error(v,w,z))
    indexed=formula([*pars,word,L],pre,conj(dy(n),width,full,uniq,seed,root,step))
    p,v=vs(3160,2)
    full=be(V(1932),s(c),pos(Z,n,V(1932)))
    unique=formula([p,v],[pos(Z,n,p),pos(Z,n,v)],eq(p,v))
    price=formula([word,L,p],[read(L,n),ba(x,n,ALL(w,IF(tree(L,x,w),eq(w,p))))],pos(Z,n,p))
    valued=formula(pars,[lt(Z,n)],conj(full,unique,price,rest))
    result=conj(source,aligned,indexed,valued)
    if detail:return result,pos,pre,tree,value,flip,bit,width,read
    return result


def three_trees(f,n,c,M,A):
    # The entire untagged interval component is computed by the same
    # mathematical reconstruction as before. Insert a free row index at
    # every access to the oracle. A bound row (Y) is passed as an argument
    # to the inner counter, so its body does not change.
    tag,Y=V(2490),V(1850)
    def row(x):return add(four(x),tag)
    @lru_cache(None)
    def mark(f):
        if f<0:return -mark(-f)
        op,*fields=C.nodes[f]
        if op=='R':return R(row(fields[0]),fields[1])
        if op=='E' and fields[0]==Y:
            both=-C.nodes[-fields[1]][2]
            lhs=-C.nodes[-both][1]
            z=C.nodes[lhs][2]
            inner=-C.nodes[-both][2]
            need(f==be(Y,s(z),AND(eq(Y,z),inner)))
            return be(Y,s(row(z)),AND(eq(Y,row(z)),inner))
        if op in ('E','|'):return make(op,*map(mark,fields))
        return f
    tests=[]
    for i in range(6):
        _,a,f=C.nodes[f]
        if i in (0,1,2,5):tests.append(mark(-a))
    calls,pos,pre,tree,value,flip,bit,width,read=consumers(f,n,c,M,A,True)
    h,B,U,m=pars=vs(2480,4)
    word,L=vs(2296,2)
    D,Q,rho=vs(2491,3)
    bounds=[*pre,lt(c,D)]
    args=[*pars,word,L,D]
    def mask(z,X,t,x):
        j=V(2450)
        def pair(x,y):return add(mul(add(x,y),add(x,y)),x)
        def iff(a,b):return AND(IF(a,b),IF(b,a))
        salt=R(add(four(pair(j,pair(X,t))),s(double(O))),Z)
        return ba(j,n,IF(dy(j),iff(bit(j,x),-iff(bit(j,z),salt))))
    def graph(k,z,X,t,v):
        q=V(2359)
        ok=AND(le(k,L),lt(z,n))
        seen=be(q,n,AND(mask(z,X,t,q),mark(tree(k,q,v))))
        return conj(le(v,c),IF(ok,seen),IF(-ok,eq(v,Z)))
    def err(v,a,w):return conj(*band(double(w),add(v,a),double(O)))
    k,z,X,t=vs(1550,4)
    v=V(1560)
    a,w=vs(1570,2)
    d,y,x=vs(2370,3)
    p=V(2376)
    g=graph(k,z,X,t,v)
    total=formula([k,z,X,t],[],be(v,D,g))
    upper=formula([k,z,X,t],[],ba(a,D,IF(graph(k,z,X,t,a),le(a,c))))
    unique=formula([k,z,X,t],[],ba(a,D,ba(w,D,formula([],[graph(k,z,X,t,a),graph(k,z,X,t,w)],eq(a,w)))))
    leaves=formula([z,X,t,x,v],[lt(z,n),lt(x,n),mask(z,X,t,x),graph(Z,z,X,t,v)],mark(value(x,v)))
    def top(p):
        x,v=V(2362),V(2368)
        return ba(x,n,ALL(v,IF(mark(tree(L,x,v)),eq(v,p))))
    root=be(p,s(c),AND(top(p),formula([z,X,t,v],[lt(z,n),graph(L,z,X,t,v)],eq(v,p))))
    step=formula([k,d,z,y,X,t,v,a,w],[lt(k,L),lt(d,n),read(k,d),lt(z,n),lt(y,n),flip(d,z,y),g,graph(k,y,X,t,a),graph(s(k),z,X,t,w)],err(v,a,w))
    view=formula(args,bounds,conj(dy(n),width,total,upper,unique,leaves,root,step))
    uniform=formula([tag],tests,AND(mark(calls),view))
    indices=[Z,O,double(O)]
    def at(i,f):return C.subst(f,tag,indices[i])
    def all3(*hs):return [at(i,f) for i in range(3) for f in hs]
    k,z,y,X,t=vs(2111,5)
    x=V(2316)
    def leaf(i):
        v=V(2600+2*i)
        return at(i,ba(v,D,IF(graph(Z,z,X,t,v),mark(value(x,v)))))
    leaves=formula([z,X,t,x],[lt(z,n),lt(x,n),mask(z,X,t,x)],conj(*(leaf(i) for i in range(3))))
    def allm(body):return ba(X,rho,ba(t,Q,body))
    def bind(rows,conclusions):
        f=conj(*conclusions)
        for i,k,z,v in reversed(rows):
            f=ba(v,D,IF(at(i,graph(k,z,X,t,v)),f))
        return allm(f)
    rows=[]
    goals=[]
    for i in range(3):
        w,v,a=vs(2600+3*i,3)
        rows.extend([(i,s(k),z,w),(i,k,z,v),(i,k,y,a)])
        goals.append(err(v,a,w))
    sibling=ba(k,L,ba(z,n,be(y,n,bind(rows,goals))))
    roots=vs(2108,3)
    values=vs(2600,3)
    allsame=bind([(i,L,Z,v) for i,v in enumerate(values)],[eq(v,p) for v,p in zip(values,roots)])
    ends=conj(*[at(i,top(p)) for i,p in enumerate(roots)],*[at(i,mark(pos(Z,n,p))) for i,p in enumerate(roots)],allsame)
    for p in reversed(roots):ends=be(p,s(c),ends)
    joined=conj(*all3(total,upper,unique),lt(Z,n),leaves,sibling,ends)
    return AND(uniform,formula([*args,Q,rho],[*all3(*tests),*bounds],joined))


def anchor_tree(log,caller=False):
    def specialize(f,terms):
        for t in terms:
            op,x,g=C.nodes[-f]
            need(op=='E')
            f=C.subst(-g,x,t)
        return f
    def drop(f,k):
        for _ in range(k):
            op,_,f=C.nodes[f]
            need(op=='|')
        return f
    def extend(xs,variables,H,b,rate,M):
        h,B,U,m,n,c=xs
        X,L,j,v,P,p,W,A,E=variables
        N,S,cap=vs(2470,3)
        f=drop(specialize(interval(13,True,log,3),[h,B,U,m,M]),5)
        for _ in range(6):f=-C.nodes[-f][2]
        f=drop(specialize(f,[j,N,S,E,A,X,b,H,P,W,b,rate,cap,n,c]),8)
        if caller==3:return formula([N,S,cap],[],three_trees(f,n,c,M,A))
        answer=drop(f,5)
        if caller:
            answer=IF(-C.nodes[answer][1],consumers(drop(answer,1),n,c,M,A))
        return formula([N,S,cap],[-C.nodes[drop(f,i)][1] for i in [0,1,2]],answer)
    return anchor_parameters(log,extend)


def anchor_paid(log,independent=False):
    def specialize(f,terms):
        for t in terms:
            op,x,g=C.nodes[-f]
            need(op=='E')
            f=C.subst(-g,x,t)
        return f
    def open0(f,k):
        hs=[]
        for _ in range(k):
            op,a,f=C.nodes[f]
            need(op=='|')
            hs.append(-a)
        return hs,f
    def trace(word,L,N,B,U,m):
        def rank(i,z):
            a,b=vs(280,2)
            return AND(dy(z),be(a,s(z),AND(eq(add(z,a),add(O,mul(B,a))),be(b,s(z),eq(a,add(mul(m,b),i))))))
        def read(i,v):
            w,r,j=map(V,[45,44,283])
            addr=AND(rank(i,w),ba(j,w,-rank(i,j)))
            digit=add(mul(B,r),v)
            slot=be(r,s(word),AND(le(mul(w,digit),word),lt(word,mul(w,s(digit)))))
            return be(w,s(U),AND(addr,slot))
        a,b,k=vs(2155,3)
        steps=ba(k,L,be(a,B,be(b,B,conj(read(k,a),read(s(k),b),eq(b,double(a))))))
        return conj(read(Z,O),steps,read(L,N))
    h,B,U,m,t,q,J=inputs=vs(2940,7)
    R0=repeated(q,5)
    M=mul(R0,q)
    n=mul(repeated(M,21),repeated(M,22))
    c=repeated(double(t),9)
    L=mul(add(doubled(O,21),doubled(O,22)),J)
    word,first=V(2950),V(2310)
    frame,statement=open0(specialize(anchor_tree(log,3),[h,B,U,m,n,c]),7)
    conditions=[*frame[:4],lt(Z,h),le(double(t),h),dy(q),le(q,repeated(h,11)),le(J,h),le(c,q)]
    for _ in range(20):B,U,m=mul(B,B),mul(U,U),add(mul(B,m),m)
    conditions.append(be(first,mul(B,U),trace(first,J,M,B,U,m)))
    for _ in range(23):h,B,U,m=double(h),mul(B,B),repeated(U,2),add(mul(B,m),m)

    bounds=[]
    for _ in range(9):
        op,x,g=C.nodes[statement]
        need(op=='E')
        _,test,rest=C.nodes[-g]
        bounds.append((x,C.nodes[-test][2]))
        statement=-rest
    flags,family=[-x for x in C.nodes[-statement][1:]]
    sizes=vs(2470,3)
    uniform,trio=[-x for x in C.nodes[-specialize(family,sizes)][1:]]
    args=[h,B,U,m,word,L,s(repeated(q,8)),q,R0]
    hs,result=open0(specialize(trio,args),21)
    out=AND(flags,formula(sizes,[],AND(uniform,formula([],hs[:12],result))))
    if independent:
        def clock(w):return trace(w,L,n,B,U,m)
        original=flags
        for x,cap in reversed(bounds):original=be(x,cap,original)
        have=be(first,mul(B,U),clock(first))
        rule=formula([word,*vs(2446,9)],[lt(word,mul(B,U)),clock(word),flags],-C.nodes[-out][2])
        return formula(inputs,conditions,conj(have,original,rule))
    for x,cap in reversed(bounds):out=be(x,cap,out)
    closed=be(word,mul(B,U),AND(trace(word,L,n,B,U,m),out))
    return formula(inputs,conditions,closed)


def missed_word(canonical):
    B,L,c,i,u,v,p,j,w=vs(400,9)
    guards=[lt(O,B),le(B,L),dy(L)]
    def raw(c,i,s):return R(add(mul(i,B),c),s)
    def first(test,w,z):return AND(test(w),ba(z,w,-test(z)))
    def graph(c,i,w):
        if not canonical:return raw(c,i,w)
        n=V(510)
        least=first(lambda f:raw(c,i,f),w,n)
        default=AND(eq(w,Z),ba(n,B,-raw(c,i,n)))
        return OR(least,default)
    def rows(f):return ba(c,B,ba(i,s(L),IF(dy(i),f)))
    single=rows(ba(u,B,ba(v,B,formula([],[graph(c,i,u),graph(c,i,v)],eq(u,v)))))
    def impossible(c,i,u):
        saved=ba(j,i,IF(dy(j),ba(w,B,IF(graph(c,j,w),graph(p,j,w)))))
        return -be(p,B,AND(graph(p,i,u),saved))
    def bad(c,i):return AND(dy(i),be(u,B,impossible(c,i,u)))
    if not canonical:
        return formula([B,L],[*guards,single],be(c,B,be(i,s(L),bad(c,i))))
    total=rows(be(u,B,graph(c,i,u)))
    k,r,w0=V(490),V(493),V(494)
    d,e,f=vs(503,3)
    chosen=conj(ba(d,c,-be(i,s(L),bad(d,i))),dy(i),ba(e,i,-bad(c,e)),first(lambda x:impossible(c,i,x),u,f))
    def msg(k,z):
        val=AND(IF(eq(k,i),eq(z,u)),IF(-eq(k,i),graph(c,k,z)))
        return be(c,B,be(i,s(L),be(u,B,AND(chosen,val))))
    def slot(f):return formula([k],[lt(k,s(L)),dy(k)],f)
    output=slot(be(w0,B,msg(k,w0)))
    unique=slot(ba(w0,B,ba(r,B,formula([],[msg(k,w0),msg(k,r)],eq(w0,r)))))
    different=be(k,s(L),AND(dy(k),be(w0,B,AND(msg(k,w0),-graph(p,k,w0)))))
    return formula([B,L],guards,conj(total,single,output,unique,ba(p,B,different)))


def anchor_room(log):
    H,L,n,j,c,A,p,v,E=xs=vs(2320,9)
    u=doubled(s(L),7)
    w=add(u,doubled(u,3))
    b=add(add(double(s(j)),s(j)),s(double(v)))
    rate=mul(repeated(H,9),mul(H,H))
    m=mul(mul(A,A),double(mul(p,p)))
    guards=[lt(Z,H),log(H,L),le(doubled(O,256),H),lt(Z,n),log(n,j),le(n,repeated(H,42)),
            le(c,repeated(H,9)),lt(Z,A),log(A,w),lt(Z,p),log(p,v),le(v,double(w)),le(mul(rate,E),m)]
    fits=lt(repeated(s(s(s(b))),1),H)
    record=lt(mul(j,s(b)),H)
    disc=lt(mul(double(b),mul(rate,rate)),A)
    cost=lt(mul(c,mul(j,E)),m)
    return formula(xs,guards,conj(fits,record,disc,cost,lt(Z,m),lt(m,repeated(H,13))))


def decay(log):
    r,h,n,j,c=xs=vs(1600,5)
    big=O
    for _ in range(64):big=double(big)
    conditions=[le(big,r),le(repeated(r,3),h),le(h,repeated(r,4)),lt(Z,n),
                log(n,j),le(n,repeated(h,42)),le(c,repeated(h,9))]
    m=mul(r,double(mul(r,r)))
    profit=lt(mul(c,repeated(double(j),16)),repeated(r,16))
    enough=le(repeated(m,16),repeated(h,15))
    return formula(xs,conditions,AND(profit,enough))


def localtree(B,M,count,align,params,given,terminal=None):
    J,N,S,err,A=params[:5]
    q=V(2299)
    n,c=vs(1910,2)
    l,a,u,v,w,p,q0,y=vs(1930,8)
    def label(l,a):return double(add(mul(l,s(n)),a))
    def row(x):return s(four(add(mul(add(mul(J,S),q),N),x)))
    def address(l,a):return row(label(l,a))
    def near(x,y):return R(double(add(mul(add(mul(J,N),x),N),y)),Z)
    def query(x):return R(x,s(add(M,A)))
    def posn(l,a,v):
        t=V(1919)
        floor=AND(le(mul(M,v),mul(c,t)),lt(mul(c,t),mul(M,s(v))))
        graph=AND(le(add(l,a),n),be(t,B,AND(count(address(l,a),t),floor)))
        if terminal is None:return graph
        r=V(2298)
        smallest=ba(r,S,IF(terminal(r),le(q,r)))
        return be(q,S,AND(AND(terminal(q),smallest),graph))
    def bits(key,yes):
        t=V(1890)
        return ba(t,M,R(key,s(t)) if yes else -R(key,s(t)))
    leaf=query(l)
    units=ba(l,n,AND(IF(leaf,bits(address(l,O),True)),IF(-leaf,bits(address(l,O),False))))
    x=label(l,double(a))
    y=s(x)
    group=[row(x),row(y),address(l,a),address(add(l,a),a)]
    links=conj(lt(x,N),lt(y,N),near(x,y),near(y,x))
    joint=formula([l,a],[lt(Z,a),le(add(l,double(a)),n)],AND(align(group),links))
    k=V(1945)
    tests=[ba(k,n,f) for f in [-query(k),query(k)]]
    constants=[IF(test,bits(address(Z,n),i)) for i,test in enumerate(tests)]
    total=formula([l,a],[lt(Z,a),le(add(l,a),n)],be(u,s(c),posn(l,a,u)))
    uniq=formula([l,a,u,v],[lt(Z,a),posn(l,a,u),posn(l,a,v)],eq(u,v))
    unit=ba(l,n,AND(IF(leaf,posn(l,O,c)),IF(-leaf,posn(l,O,Z))))
    join=formula([l,a,u,v,w],[lt(Z,a),posn(l,a,u),posn(add(l,a),a,v),posn(l,double(a),w)],
                 conj(*band(double(w),add(u,v),double(O))))
    exact=AND(*(IF(t,ALL(v,IF(posn(Z,n,v),eq(v,val)))) for t,val in zip(tests,[Z,c])))
    valid=R(s(double(add(mul(J,S),q))),Z)
    ready=ba(q,S,IF(valid,conj(units,joint,*constants)))
    answer=conj(total,uniq,unit,join,exact)
    if terminal is None:answer=be(q,S,AND(valid,answer))
    return formula([*params,n,c],[*given,lt(Z,M),lt(mul(c,mul(J,err)),M),ready],answer)


def sampler(B,count,align,log,table=None,extra=None,canonical=False):
    J,N,S,A,E,i,p,c,q,x,y,u,v,r,t,x0,x1,y0,y1,_=vs(2200,20)
    X,k,b=vs(2220,3)
    def cell(j,h):return add(mul(j,S),h)
    def valid(j,h):return R(s(double(cell(j,h))),Z)
    def near(j,x,y):return R(double(add(mul(add(mul(j,N),x),N),y)),Z)
    def row(j,h,x):return s(four(add(mul(cell(j,h),N),x)))
    def side(x):return add(row(s(i),q,x),double(O))
    def code(c,z):return R(double(add(mul(cell(i,p),double(A)),c)),s(z))
    v0,v1,z=vs(142,3)
    col=be(v0,double(A),be(v1,double(A),be(z,A,conj(code(v0,z),code(v1,z),-eq(v0,v1)))))
    absent=-be(z,A,code(c,z))
    def pair(j,g):return ba(x,N,ba(y,N,IF(near(j,x,y),g)))
    def output(j):
        price=le(u,add(v,mul(j,E)))
        rows=ba(u,B,ba(v,B,formula([],[count(row(j,p,x),u),count(row(j,p,y),v)],price)))
        return be(p,S,AND(valid(j,p),pair(j,rows)))
    def compat(x,a,b):
        return align([row(s(i),q,x),side(x),row(i,p,a),row(i,p,b)])
    choices=conj(near(i,x0,y0),near(i,x1,y1),compat(x,x0,x1),compat(y,y0,y1))
    for k0 in [y1,y0,x1,x0]:choices=be(k0,N,choices)
    close=AND(le(r,add(t,E)),le(t,add(r,E)))
    condition=IF(absent,close)
    more=[]
    hs0=[]
    if table is not None:
        P,W,d,e,*names=vs(2240,17)
        upper,tag,word=vs(2284,3)
        more=[P,W,d,e,upper]
        hs0=[lt(Z,P),lt(Z,W),lt(double(mul(d,mul(e,e))),P)]
        j=V(2270)
        base=table[-2]
        basic=C.nodes[-C.nodes[-base][2]][2]
        ambiguous=-ba(word,double(A),IF(code(word,tag),eq(word,c)))
        hit=ba(j,P,be(tag,A,AND(code(c,tag),IF(ambiguous,basic))))
        event=conj(*table[2:6],table[-1],hit)
        for u0 in reversed(names):event=be(u0,upper,event)
        condition=IF(-close,event)
    exact=ba(x,N,ba(r,B,ba(t,B,formula([],[count(row(s(i),q,x),r),count(side(x),t)],condition))))
    move=be(q,S,conj(valid(s(i),q),exact,pair(s(i),choices)))
    all0=ba(c,double(A),move)
    each=ba(i,J,ba(p,S,IF(valid(i,p),AND(-col,all0) if table is None else all0)))
    hs=[lt(Z,A),lt(Z,X),log(A,b),log(X,k),le(repeated(s(s(s(b))),1),k),
        *hs0,be(p,S,valid(Z,p)),pair(Z,eq(x,y)),each]
    args=[J,N,S,E,A,X,b,k,*more]
    def terminal(t):
        price=le(u,add(v,mul(J,E)))
        rows=ba(u,B,ba(v,B,formula([],[count(row(J,t,x),u),count(row(J,t,y),v)],price)))
        return AND(valid(J,t),pair(J,rows))
    if extra is not None:return localtree(B,extra,count,align,args,hs,terminal if canonical else None)
    return formula(args,hs,output(J))


def matrix(B,count,div,cut):
    p,w,d,r,G,C,H,A,gr,cr,gc,cc,c0,h0,g1,c1,a1=args=vs(2240,17)
    n=mul(p,w)
    def sq(x):return mul(x,x)
    def part(x,j):return s(cut(x,j))
    def family(x,j):return add(x,mul(j,s(double(p))))
    def read(x,u,cond):return ba(u,B,IF(count(x,u),cond))
    j,k,u,v=vs(2270,4)
    cv,hv=family(c0,j),family(h0,j)
    price=le(double(u),add(n,add(mul(d,w),mul(n,v))))
    pair=ba(k,p,ba(u,B,ba(v,B,formula([],[count(part(cv,k),u),count(part(hv,k),v)],price))))
    high=le(mul(s(r),mul(p,n)),mul(double(r),u))
    rows=ba(j,p,conj(read(part(gr,j),u,high),read(add(H,j),v,le(v,d)),
                     div(cv,part(cr,j),p),div(hv,add(H,j),p),pair))
    t,j,u,v,z,l,m=vs(2274,7)
    a=add(A,t)
    g,c,e=[family(x,t) for x in [g1,c1,a1]]
    cost=AND(le(u,mul(p,z)),le(add(m,mul(l,z)),add(v,mul(m,z))))
    bill=formula([],[count(part(g,j),u),count(part(c,j),v),count(part(e,j),z)],cost)
    form=ba(j,p,ba(u,B,ba(v,B,ba(z,B,bill))))
    laws=read(a,l,be(m,s(p),AND(eq(add(l,m),p),form)))
    columns=ba(t,n,conj(div(g,part(gc,t),p),div(c,part(cc,t),p),div(e,a,p),laws))
    hs=[lt(Z,p),lt(Z,w),div(gr,G,p),div(cr,C,p),div(gc,G,n),div(cc,C,n),rows,columns]
    return formula(args,hs,le(p,double(mul(d,sq(r))))),hs


def stripes(B,N,W,counter,digit,count,log=None,weighted=False):
    # Rebuild all hypotheses, including pointwise partitions and the orientation
    # of each of the four rows in the signed comparison.
    def all4(v,t):
        for x in reversed(v):t=ba(x,B,t)
        return t
    def facts(x,v):return [count(u,w) for u,w in zip(x,v)]
    def dot(v):return eq(add(*v[:2]),add(*v[2:]))
    def align(x):
        t=V(1871)
        v=vs(1880,4)
        g=formula([],[digit(u,t,w) for u,w in zip(x,v)],dot(v))
        return ba(t,N,all4(v,g))
    x,v=vs(1860,4),vs(1864,4)
    identity=formula(x,[align(x)],all4(v,formula([],facts(x,v),dot(v))))
    if log is not None and not weighted:return conj(counter,identity,sampler(B,count,align,log))
    t,r=V(1890),V(1891)
    def nil(x):return ba(t,N,-R(x,s(t)))
    empty=formula([W],[nil(W)],ba(r,B,IF(count(W,r),eq(r,Z))))
    i=V(2010)
    def cut(x,j):return add(x,double(j))
    def band(x):return s(cut(x,i))
    def div(x,y,d):
        a=cut(x,Z)
        return conj(nil(a),ba(i,d,align([cut(x,i),band(x),cut(x,s(i)),a])),align([cut(x,d),a,y,a]))
    weights=vs(2130,4) if weighted else []
    def cond(rows,a,c):
        v=vs(2011,4)
        w=[mul(z,t) for z,t in zip(weights,v)] if weights else v
        return all4(v,formula([],facts(rows,v),le(add(a,add(*w[:2])),add(c,add(*w[2:])))))
    def each(rows,d,a,c):return ba(i,d,cond([band(y) for y in rows],a,c))
    x,y=vs(2020,4),vs(2024,4)
    d,a,c=vs(2028,3)
    given=[div(u,w,d) for u,w in zip(x,y)]+[each(x,d,a,c)]
    transfer=formula([*x,*y,d,a,c,*weights],given,cond(y,mul(d,a),mul(d,c)))
    if weighted:
        cap,hypotheses=matrix(B,count,div,cut)
        tail=[sampler(B,count,align,log,hypotheses)] if log is not None else []
        if weighted in (2,3):tail.append(sampler(B,count,align,log,hypotheses,N,weighted==3))
        return conj(counter,identity,empty,transfer,cap,*tail)
    x,y,r=vs(2045,4),vs(2049,4),vs(2053,4)
    m,n,a,b,d=vs(2057,5)
    frame=[div(u,w,m) for u,w in zip(x,r)]+[div(u,w,n) for u,w in zip(y,r)]
    cross=formula([*x,*y,*r,m,n,a,b,d],[*frame,each(x[2:]+x[:2],m,a,b),each(y,n,Z,d)],
                   le(mul(m,a),add(mul(m,b),mul(n,d))))
    v=vs(2070,4)
    e,d,z=vs(2074,3)
    margins=[le(v[0],add(z,e)),le(v[1],add(z,e)),le(z,add(v[2],e)),le(z,add(v[3],e))]
    sizes=ba(i,m,conj(*(ba(z,B,IF(count(band(u),z),h)) for u,h in zip(x,margins))))
    gap=lt(add(mul(m,add(add(*v[2:]),four(e))),mul(n,d)),mul(m,add(*v[:2])))
    bad=formula([*x,*y,*r,m,n,*v,e,d],[*frame,sizes,gap],-each(y,n,Z,d))
    return conj(counter,identity,empty,transfer,cross,bad)


def interval(depth,for_stripes=False,log=None,weighted=False):
    # Rebuild the entire counter. No graph fragment comes from the goal file.
    h0,B0,U0,m0=vs(1970,4)
    F=add(h0,doubled(O,512))
    G,X,m=B0,U0,m0
    for _ in range(depth+10):
        G,X,m=mul(G,G),mul(X,X),add(mul(G,m),m)
    X=mul(X,repeated(G,512))
    M=V(1856)
    H=V(480)
    A,U,b=map(V,[500,481,482])
    L,S,T,V0,q,a0,w=vs(20,7)
    Y=V(1850)
    i0=V(3820)
    def let(x,t,f):return be(x,s(t),AND(eq(x,t),f))
    def digit(idx,t,v):
        x=R(idx,s(t))
        return AND(IF(x,eq(v,O)),IF(-x,eq(v,Z)))
    seed=AND(IF(lt(S,T),digit(Y,S,V0)),OR(lt(S,T),eq(V0,Z)))
    variables,conditions,_,rd=space()
    def read(c,j,x):
        f=rd(j,x,c)
        for t,new in zip(variables[:4],[H,A,U,b]):f=C.subst(f,t,new)
        return f
    c,k,x,y=vs(30,4)
    pos=add(S,mul(k,q))
    repeat=lt(H,s(H))
    upper=lt(O,L)
    require=IF(-upper,seed)
    guard=AND(lt(Z,H),eq(L,mul(H,q)))
    reads=[read(c,Z,Z),read(c,k,x),read(c,s(k),y),read(c,H,V0)]
    graph=seed
    for _ in range(1<<depth):
        child=let(a0,pos,let(L,q,let(S,a0,let(w,T,let(T,w,graph)))))
        step=ba(V0,A,IF(child,eq(y,add(x,V0))))
        rows=ba(k,H,be(x,A,be(y,A,conj(reads[1],reads[2],step))))
        tape=be(c,mul(A,U),conj(reads[0],rows,reads[3]))
        layer=AND(IF(repeat,tape),OR(repeat,eq(V0,Z)))
        graph=AND(require,IF(upper,be(q,s(L),AND(guard,layer))))
    live=lt(i0,s(M))
    cap=repeated(H,depth)
    for var,term in [(L,cap),(S,Z),(T,i0)]:graph=C.subst(graph,var,term)
    def count(idx,v,time=M):
        body=C.subst(graph,V0,v)
        top=let(i0,time,AND(IF(live,body),OR(live,eq(v,Z))))
        for z,t in [(Y,idx),(b,m),(U,X),(A,G),(H,F)]:top=let(z,t,top)
        return top
    cond=conditions[:4]
    for z,t in zip(variables,[h0,B0,U0,m0]):cond=[C.subst(p,z,t) for p in cond]
    cap=repeated(F,depth)
    cond.append(le(M,cap))
    t,v,x,y,p,q,l=vs(3906,7)
    key=V(1855)
    def g(t,v):return count(key,v,t)
    available=ALL(t,be(v,G,g(t,v)))
    bounded=ALL(t,ba(x,G,IF(g(t,x),le(x,mul(M,O)))))
    unique=ALL(t,ba(x,G,ba(y,G,IF(g(t,x),IF(g(t,y),eq(x,y))))))
    start=ba(p,G,IF(g(Z,p),eq(p,Z)))
    change=ba(l,G,IF(digit(key,t,l),eq(p,add(q,l))))
    step=ba(t,M,ba(p,G,IF(g(s(t),p),ba(q,G,IF(g(t,q),change)))))
    counter=ALL(key,conj(available,bounded,unique,start,step))
    if for_stripes:
        return formula([h0,B0,U0,m0,M],cond,stripes(G,M,key,counter,digit,count,log,weighted))
    n,c=vs(1910,2)
    l,a,u,v,w,p,q,y=vs(1930,8)
    def address(l,a):return double(add(mul(l,s(n)),a))
    def posn(l,a,v):
        t=V(1919)
        floor=AND(le(mul(M,v),mul(c,t)),lt(mul(c,t),mul(M,s(v))))
        return AND(le(add(l,a),n),be(t,G,AND(count(address(l,a),t),floor)))
    def bits(key,yes):
        t=V(1890)
        return ba(t,M,R(key,s(t)) if yes else -R(key,s(t)))
    leaf=R(l,Z)
    units=ba(l,n,AND(IF(leaf,bits(address(l,O),True)),IF(-leaf,bits(address(l,O),False))))
    group=[address(l,double(a)),s(address(l,double(a))),address(l,a),address(add(l,a),a)]
    j=V(1871)
    ds=vs(1880,4)
    align=formula([],[digit(key,j,d) for key,d in zip(group,ds)],eq(add(*ds[:2]),add(*ds[2:])))
    for d in reversed(ds):align=ba(d,G,align)
    align=ba(j,M,align)
    margin=AND(lt(mul(c,p),add(mul(c,y),M)),lt(mul(c,y),add(mul(c,p),M)))
    flat=ba(p,G,ba(y,G,IF(count(group[0],p),IF(count(group[1],y),margin))))
    joint=formula([l,a],[lt(Z,a),le(add(l,double(a)),n)],AND(align,flat))
    k=V(1945)
    tests=[ba(k,n,f) for f in [-R(k,Z),R(k,Z)]]
    constants=[IF(test,bits(address(Z,n),i)) for i,test in enumerate(tests)]
    total=formula([l,a],[lt(Z,a),le(add(l,a),n)],be(u,s(c),posn(l,a,u)))
    uniq=formula([l,a,u,v],[lt(Z,a),posn(l,a,u),posn(l,a,v)],eq(u,v))
    unit=ba(l,n,AND(IF(leaf,posn(l,O,c)),IF(-leaf,posn(l,O,Z))))
    join=formula([l,a,u,v,w],[lt(Z,a),posn(l,a,u),posn(add(l,a),a,v),posn(l,double(a),w)],
                 conj(*band(double(w),add(u,v),double(O))))
    exact=AND(*(IF(t,ALL(v,IF(posn(Z,n,v),eq(v,val)))) for t,val in zip(tests,[Z,c])))
    tree=formula([n,c],[units,joint,*constants],conj(total,uniq,unit,join,exact))
    return formula([h0,B0,U0,m0,M],cond,AND(counter,IF(lt(Z,M),tree)))


def lifts():
    l,d,D,x,q,r,k,u,t,v,p1,p2,b1,b2=xs=vs(2040,14)
    M=double(D)
    a=add(l,mul(d,u))
    b=add(l,mul(d,v))
    lo=add(l,mul(d,r))
    hi=add(add(l,mul(d,D)),mul(d,r))
    def bit(i,p):return AND(IF(R(i,Z),eq(p,O)),IF(-R(i,Z),eq(p,Z)))
    gs=[lt(Z,D),lt(r,D),eq(x,add(mul(D,q),r)),lt(u,M),eq(x,add(mul(M,k),u)),
        lt(v,M),eq(add(x,D),add(mul(M,t),v)),bit(a,p1),bit(b,p2),bit(lo,b1),bit(hi,b2)]
    up=add(r,D)
    forward=conj(eq(u,r),eq(v,up),eq(a,lo),eq(b,hi))
    reverse=conj(eq(u,up),eq(v,r),eq(a,hi),eq(b,lo))
    return formula(xs,gs,AND(OR(forward,reverse),eq(add(p1,p2),add(b1,b2))))


def conditioning():
    N,K,B,D,e0,e1,e2,e3,F=xs=vs(2320,9)
    h,x=vs(2330,2)
    root,left,right=vs(2340,7),vs(2350,7),vs(2360,7)
    a,b,c,d,r,u,v=root
    r0,u0,v0=left[4:]
    r1,u1,v1=right[4:]
    size=[s(mul(B,B))]*4+[s(B)]*3
    def mark(i,j,vs):
        y=Z
        for b,t in zip(size,vs):y=add(mul(b,y),t)
        return R(add(mul(K,i),j),y)
    def both(x,y,e):return AND(le(x,add(y,e)),le(y,add(x,e)))
    def quant(bounds,p,op=ba):
        for x,w in bounds[::-1]:p=op(x,w,p)
        return p
    weights=[e0,e1,e2,e3]
    radius=add(double(D),mul(N,add(e0,add(e1,add(e2,add(e3,mul(B,F)))))))
    valid=[(x,K),*zip(root,size)]
    leaf=both(add(a,add(b,mul(u,v))),add(c,add(d,mul(r,v))),D)
    base=quant(valid,IF(mark(Z,x,root),leaf))
    edge=[both(double(x),add(y,z),e) for x,y,z,e in zip(root,left,right,weights)]
    trivial=conj(eq(r,u),eq(r0,u0),eq(r1,u1))
    fixed=conj(eq(u0,u),eq(v0,v),eq(u1,u),eq(v1,v),both(double(r),add(r0,r1),F))
    local=conj(lt(double(x),K),lt(s(double(x)),K),
                   mark(h,double(x),left),mark(h,s(double(x)),right),*edge,OR(trivial,fixed))
    children=quant([*zip(left,size),*zip(right,size)],local,be)
    step=ba(h,N,quant(valid,IF(mark(s(h),x,root),children)))
    rootbound=both(double(add(a,b)),double(add(c,d)),radius)
    end=quant(valid,IF(mark(N,x,root),IF(eq(r,u),rootbound)))
    return formula(xs,[base,step],end)


def widths(extended=False):
    n,a,h,d,t,l,col=vs(2240,7)
    i,j,b,c,m,x,w,y,z,q,k=vs(2250,11)
    def rem(u,t,r):
        b=V(2200)
        return AND(lt(r,u),be(b,s(t),eq(t,add(mul(u,b),r))))
    def row(l,d,u,t):
        r=V(2201)
        return be(r,u,AND(rem(u,t,r),R(add(l,mul(d,r)),col)))
    def divides(k,u):
        b=V(3319)
        return be(b,s(u),eq(u,mul(k,b)))
    def shape(a,h,d):
        v=V(2280)
        test=AND(divides(v,n),divides(v,a))
        return conj(lt(Z,h),divides(h,n),eq(a,mul(h,d)),ba(v,s(n),IF(test,le(v,h))))
    def read(a,l,t):
        u,v=vs(2281,2)
        return be(u,s(a),be(v,s(a),AND(shape(a,u,v),row(l,v,u,t))))
    def same(p,q):return AND(IF(p,q),IF(q,p))
    def bit(p,b):return AND(IF(p,eq(b,O)),IF(-p,eq(b,Z)))
    I,J,K=vs(240,3)
    even=be(K,s(I),eq(double(K),I))
    dy=AND(lt(Z,n),ba(I,s(n),ba(J,s(n),IF(eq(mul(I,J),n),IF(lt(O,I),even)))))
    A=read(double(a),l,t)
    B=read(double(a),l,add(t,h))
    C=read(a,l,t)
    D=read(a,add(l,a),t)
    fixed=shape(a,h,d)
    dom=[dy,lt(Z,a)]
    hs=[*dom,fixed,le(double(a),n)]
    tests=[bit(p,b) for p,b in zip([A,B,C,D],[i,j,x,y])]
    both=AND(IF(ba(z,n,-R(z,col)),-read(n,Z,t)),IF(ba(z,n,R(z,col)),read(n,Z,t)))
    core=conj(
        formula([n,a],dom,be(h,s(a),be(d,s(a),fixed))),
        formula([n,a,h,d,i,j],[dy,fixed,shape(a,i,j)],AND(eq(h,i),eq(d,j))),
        formula([n,a,h,d],hs,shape(double(a),double(h),d)),
        formula([n,a,h,d,l,t,col],[*dom,fixed],same(C,row(l,d,h,t))),
        formula([n,a,h,d,l,t,col],hs,OR(AND(same(A,C),same(B,D)),AND(same(A,D),same(B,C)))),
        formula([n,a,l,t,col],dom,be(x,a,same(C,R(add(l,x),col)))),
        formula([n,l,t,col],[dy],same(read(O,l,t),R(l,col))),
        formula([n,t,col],[dy],both),
        formula([n,a,l,z,t,y,col],[*dom,rem(n,t,y)],same(read(a,l,add(z,t)),read(a,l,add(z,y)))),
        formula([n,a,h,d,l,t,col,i,j,x,y],[*hs,*tests],eq(add(i,j),add(x,y))))
    if not extended:return core
    v,r0,u0,u1,s0,s1,l1,a1,e0,e1=vs(2290,10)
    left,right=read(a,l,add(z,s0)),read(a,l,add(add(z,v),s0))
    p,q=read(a,l,add(z,u0)),read(a,l,add(z,u1))
    align=OR(AND(same(left,p),same(right,q)),AND(same(left,q),same(right,p)))
    match=be(u0,n,be(u1,n,conj(rem(double(v),u0,r0),rem(double(v),u1,add(v,r0)),
                             ALL(z,ALL(col,align)))))
    def addr(l,a,y,e):return add(mul(double(O),add(mul(s(n),add(mul(n,y),l)),a)),e)
    base=double(add(mul(l,s(n)),a))
    cut=[dy,lt(l,n),lt(a,s(n)),lt(e0,double(O))]
    full=[*cut,lt(l1,n),lt(a1,s(n)),lt(e1,double(O)),eq(addr(l,a,s0,e0),addr(l1,a1,s1,e1))]
    return conj(core,formula([n,a,l,v,m,s0,r0],[*dom,lt(Z,v),eq(n,mul(double(v),m)),
                          lt(s0,n),rem(v,s0,r0)],match),
                    formula([n,s0,r0],[dy,lt(s0,n),rem(n,s0,r0)],eq(s0,r0)),
                    ALL(s0,rem(O,s0,Z)),
                    formula([n,l,a,s0,e0],[*cut[:3],lt(s0,n),cut[3]],
                        conj(lt(addr(l,a,s0,e0),four(mul(n,mul(n,n)))),eq(addr(l,a,Z,Z),base),
                             eq(addr(l,a,Z,O),s(base)))),
                    formula([n,l,a,s0,e0,l1,a1,s1,e1],full,conj(eq(l,l1),eq(a,a1),eq(s0,s1),eq(e0,e1))))


def cyclic():
    n,m,d,h,t,r,s0,y,u,z,l,col=vs(2205,12)
    H=double(h)
    def rem(b,t,r):
        q=V(2200)
        return AND(lt(r,b),be(q,s(t),eq(t,add(mul(b,q),r))))
    def read(l,D,x):
        j=V(2201)
        return be(j,D,AND(rem(D,x,j),R(add(l,mul(d,j)),col)))
    def same(a,b):return AND(IF(a,b),IF(b,a))
    def pair(y):
        return OR(AND(rem(H,t,r),rem(H,y,add(h,r))),
                  AND(rem(H,t,add(h,r)),rem(H,y,r)))
    def theorem(args,conclusion,*f):
        return formula(args,[lt(Z,h),*f],conclusion)
    g=rem(h,t,r)
    A,B=read(l,H,t),read(l,H,add(t,h))
    C,D=read(l,h,t),read(add(l,mul(d,h)),h,t)
    return conj(
        theorem([h,t],be(r,h,g)),
        theorem([h,t,r,s0],eq(r,s0),g,rem(h,t,s0)),
        theorem([h,t,m,r],same(g,rem(h,add(t,mul(h,m)),r))),
        theorem([h,t,r],pair(add(t,h)),g),
        theorem([n,m,h,t,r,y],pair(y),eq(n,mul(H,m)),g,rem(n,add(t,h),y)),
        theorem([d,h,l,t,col,r],same(C,R(add(l,mul(d,r)),col)),g),
        theorem([l,d,h,t,col],OR(AND(same(A,C),same(B,D)),AND(same(A,D),same(B,C)))),
        theorem([n,m,l,d,h,z,t,y,col],same(read(l,h,add(z,t)),read(l,h,add(z,y))),
                eq(n,mul(h,m)),rem(n,t,y)))


def folds(reveal=False):
    n,h,q,J,K,E=xs=vs(1950,6)
    i,c,t=vs(1960,3)
    r0,z0,v0=vs(142,3)
    m,u,dest=double(n),four(h),add(double(h),h)
    def g(a,b):
        rel=conj(eq(a,add(mul(m,i),c)),eq(b,add(mul(n,i),t)),R(c,t))
        return be(i,u,be(c,m,be(t,n,rel)))
    def statements(A,B,f):
        total=ba(r0,A,be(v0,B,f(r0,v0)))
        coll=be(r0,A,be(z0,A,be(v0,B,conj(f(r0,v0),f(z0,v0),-eq(r0,z0)))))
        return total,coll
    src,hit=statements(m,n,R)
    tgt,col=statements(u,dest,g)
    j,x,w,y,a,p=vs(1980,6)
    k,r,b,old,l,X,Y,P,Q,D,t,z,z1,f,g1,H=vs(2040,16)
    q3=mul(q,mul(q,q))
    q6=mul(q3,q3)
    L=mul(q3,E)
    B=mul(q6,L)
    T=double(B)
    C=s(mul(q,mul(T,B)))
    err=mul(q6,mul(E,E))
    def code(b,u,v):return add(mul(b,u),v)
    def score(i,x,t):return R(four(x),add(n,add(mul(i,s(B)),t)))
    def digit(u,k):return code(s(q),u,k)
    def calculations(addr,old,raw1,raw2):
        i,k,w,v,x,y,a,b,c,d,p,z,end,X,Y=vs(2070,15)
        Q,M,err0=mul(q,q),s(mul(mul(B,B),mul(B,B))),mul(E,E)
        delta=mul(Q,err0)
        slack=mul(add(O,double(O)),delta)
        def value(i,w):return R(addr,add(add(n,C),code(M,i,w)))
        def node(k,u,v):
            first=add(add(n,C),mul(s(Q),M))
            return R(addr,add(first,code(M,code(M,code(s(Q),i,k),u),v)))
        def quantify(xs,goal,op):
            for x in reversed(xs):goal=op(x,M,goal)
            return goal
        both=quantify([a,b,c,d],conj(node(k,a,b),node(k,c,d),
             le(double(x),add(add(a,c),err0)),le(add(b,d),add(double(y),err0))),be)
        tree=conj(node(Q,X,Y),quantify([x,y],IF(node(Z,x,y),le(x,y)),ba),
             ba(k,Q,quantify([x,y],IF(node(s(k),x,y),both),ba)))
        paid=quantify([v,p,z,X,Y],conj(value(i,v),le(w,add(v,add(p,delta))),
             le(double(p),add(slack,z)),le(add(mul(four(O),z),Y),add(slack,X)),tree),be)
        return conj(ba(w,M,IF(value(Z,w),le(w,add(double(mul(raw1,raw2)),delta)))),
                    ba(i,Q,ba(w,M,IF(value(s(i),w),paid))),
                    be(end,M,AND(value(Q,end),le(t,add(old,add(end,delta))))))
    def covers(x0,r0,w0):
        ix=code(s(K),j if x0==x else J,x0)
        def size(h,v):return R(s(four(digit(ix,h))),add(n,v))
        def pair(c,d,v):return R(add(four(digit(digit(digit(ix,k),c),d)),add(O,double(O))),add(n,v))
        def cum(c,u,v):return R(add(four(digit(digit(ix,k),c)),double(O)),add(n,code(C,u,v)))
        address=add(four(digit(digit(digit(ix,k),l),D)),add(O,double(O)))
        rule=calculations(address,z1,f,g1) if reveal else le(t,add(z1,add(double(mul(f,g1)),err)))
        inc=be(z1,C,be(f,s(B),be(g1,s(B),conj(pair(l,D,z1),le(f,add(a,E)),le(g1,add(a,E)),rule))))
        chain=conj(pair(l,l,z),ba(t,C,IF(pair(l,Z,t),le(t,Z))),
                  ba(D,l,ba(t,C,IF(pair(l,s(D),t),inc))))
        row=be(P,C,be(Q,C,be(H,s(B),be(z,C,conj(cum(l,P,Q),
               le(X,add(P,add(mul(T,H),err))),le(add(Q,mul(T,H)),add(Y,add(z,err))),chain)))))
        lift=conj(ba(X,C,ba(Y,C,IF(cum(Z,X,Y),le(X,Y)))),
                  ba(l,q,ba(X,C,ba(Y,C,IF(cum(s(l),X,Y),row)))),
                  be(X,C,be(Y,C,AND(cum(q,X,Y),le(add(mul(T,p),Y),add(X,mul(T,a)))))))
        single=be(old,s(B),be(y,K,be(a,s(B),be(p,s(mul(q,B)),conj(
             size(k,old),score(j if x0==x else J,y,a),
             le(mul(q,b),add(mul(q,old),add(p,E))),lift)))))
        return conj(size(r0,w0),ba(b,s(B),IF(size(Z,b),le(b,Z))),
                ba(k,r0,ba(b,s(B),IF(size(s(k),b),single))))
    hs=[lt(Z,n),le(n,h),le(double(four(O)),q),le(J,q),lt(Z,E)]
    hs.append(ba(x,K,ba(w,s(B),IF(score(Z,x,w),OR(le(w,add(L,E)),col)))))
    hs.append(ba(j,J,ba(x,K,ba(w,s(B),IF(score(s(j),x,w),covers(x,q,w))))))
    root=be(r,s(q),be(w,s(B),conj(eq(four(r),add(q,double(q))),le(L,add(w,E)),covers(K,r,w))))
    return formula(xs,[*hs,IF(tgt,root),src],hit)


def quarters(pad=False):
    n,h,q,J,K,E=xs=vs(1950,6)
    i,c,t=vs(1960,3)
    r,z,v=vs(142,3)
    m,u,d=double(n),four(h),add(double(h),h)
    def g(a,b):
        rel=conj(eq(a,add(mul(m,i),c)),eq(b,add(mul(n,i),t)),R(c,t))
        return be(i,u,be(c,m,be(t,n,rel)))
    def statements(A,B,f):
        total=ba(r,A,be(v,B,f(r,v)))
        coll=be(r,A,be(z,A,be(v,B,conj(f(r,v),f(z,v),-eq(r,z)))))
        return total,coll
    src,hit=statements(m,n,R)
    tgt,col=statements(u,d,g)
    hs=[lt(Z,n),le(n,h)]
    if pad:
        return formula([n,h],hs,conj(IF(src,tgt),IF(tgt,src),IF(hit,col),IF(col,hit)))
    def eight(x):return double(four(x))
    hs.extend([le(eight(O),q),le(J,q),lt(Z,E)])
    j,x,w,y,a,p=vs(1980,6)
    q3=mul(q,mul(q,q))
    L=mul(q3,E)
    B=mul(mul(q3,q3),L)
    def mark(i,x,w):return R(x,add(n,add(mul(i,s(B)),w)))
    def charge(i,cap):
        r=add(a,E)
        risk=double(mul(mul(q,q),mul(r,r)))
        price=le(double(mul(B,p)),add(double(mul(B,a)),add(risk,mul(B,E))))
        claim=conj(mark(i,y,a),price,cap)
        return be(y,K,be(a,s(B),be(p,s(mul(q,B)),claim)))
    def allmarks(i,result):return ba(x,K,ba(w,s(B),IF(mark(i,x,w),result)))
    hs.append(allmarks(Z,OR(le(w,add(L,E)),col)))
    hs.append(ba(j,J,allmarks(s(j),charge(j,le(w,add(p,E))))))
    hs.append(IF(tgt,charge(J,le(four(L),add(add(p,double(p)),eight(E))))))
    return formula(xs,[*hs,src],hit)


def expected(name,goal,depth=128):
    if name in ('widths','positions'):return widths(name=='positions')
    if name=='conditioning':return conditioning()
    if name=='cyclic':return cyclic()
    if name in ('folds','reveals'):return folds(name=='reveals')
    if name in ('padding','quarters'):return quarters(name=='padding')
    if name=='lifts':return lifts()
    if name=='interval':return interval(15)
    if name=='matrix':return interval(13,True,weighted=True)
    if name=='detect':return arithmetic_log(goal,lambda f:interval(13,True,f,True))
    if name=='canonical':return arithmetic_log(goal,lambda f:interval(13,True,f,3))
    if name=='localtree':return arithmetic_log(goal,lambda f:interval(13,True,f,2))
    if name=='stripes':return interval(13,True)
    if name=='sampler':return arithmetic_log(goal,lambda f:interval(13,True,f))
    if name=='jump':return jump()
    if name=='product':return arithmetic_log(goal,product)
    if name=='quadratics':return quadratics()
    if name=='anchor_separate':return arithmetic_log(goal,lambda f:anchor_paid(f,True))
    if name=='dyadic_update':return missed_word(False)
    if name=='missed_word':return missed_word(True)
    if name=='anchor_paid':return arithmetic_log(goal,anchor_paid)
    if name=='anchor_trio':return arithmetic_log(goal,lambda f:anchor_tree(f,3))
    if name=='anchor_caller':return arithmetic_log(goal,lambda f:anchor_tree(f,True))
    if name=='anchor_tree':return arithmetic_log(goal,anchor_tree)
    if name=='anchor_parameters':return arithmetic_log(goal,anchor_parameters)
    if name=='anchor_room':return arithmetic_log(goal,anchor_room)
    if name=='decay':return arithmetic_log(goal,decay)
    if name=='frame_sample':return frame_sample()
    if name=='walk':return choices(True,True)
    if name=='frame_walk':return frame_sample(True)
    if name=='factor':return arithmetic_log(goal,factor)
    if name=='sampling':return arithmetic_log(goal,sampling)
    if name=='choices':return choices()
    if name=='means':return choices(True)
    if name=='weighted':return weighted()
    if name=='paired':return weighted(True)
    if name=='wphp_range':return wphp(repeated(double(O),depth))
    if name=='wphp_size':return arithmetic_log(goal,guarded)
    if name=='avoid':
        return selection()
    if name=='finite':
        a=V(3015)
        return formula([a],[le(natural(6),a),le(a,repeated(double(O),depth))],conclusion(a))
    if name=='logs':
        return formula([],log_properties(R),square(R))
    if name=='square':
        return arithmetic_log(goal)
    if name in ('tiny','gap','lift'):
        return local(name)
    if name=='pascal':
        r,m,j,w,a,b=xs=vs(80,6)
        rr=mul(r,r)
        return formula(xs,[lt(Z,w),le(w,m),le(m,mul(r,rr)),le(add(four(w),rr),four(j)),
                     eq(mul(w,a),mul(j,b))],le(mul(s(four(r)),b),mul(four(r),a)))
    if name=='shared_join':
        q,d,x,x1,y,z,p,u,v=xs=vs(80,9)
        hs=[lt(d,q),eq(add(x,x1),add(y,z)),*band(x,x1,d)]
        for a,b in [(p,x),(u,y),(v,z)]:
            hs+=band(double(mul(q,a)),double(b),q)
        return formula(xs,hs,conj(*band(double(p),add(u,v),double(O))))
    if name=='rounding':
        q,d,t,x,y,z,p,u,v=xs=vs(80,9)
        hs=[lt(double(four(d)),q),*band(x,t,d),*band(double(t),add(y,z),double(d))]
        for a,b in [(p,x),(u,y),(v,z)]:
            hs+=band(double(mul(q,a)),double(b),q)
        return formula(xs,hs,conj(*band(double(p),add(u,v),double(O))))
    if name=='oscillation':
        a,b,c,d,p,q,r,e=xs=vs(80,8)
        hs=band(double(p),add(a,b),e)+band(double(q),add(c,d),e)
        def aligned(x,y):return conj(*band(a,x,r),*band(b,y,r))
        return formula(xs,[*hs,OR(aligned(c,d),aligned(d,c))],conj(*band(p,q,add(r,e))))
    raise ValueError(name)


def read_goal(root,name,depth=128):
    f,*_=C.read(root/(name+'.goal'))
    need(f==expected(name,f,depth))
    return f


def audit(root,name,depth=128):
    f=read_goal(root,name,depth)
    path=root/(name+'.lk')
    if name in ('square','gap','finite'):
        with path.open('rb') as src:need(all(not row.startswith(b'R ') for row in src))
    _,n,k,decl=C.read(path,f)
    print(f'{name}   {n:,} inferences   {k} bounded inductions   {decl:,} syntax nodes',flush=True)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    C.subst=lru_cache(262144)(C.subst)
    need(C.read(Path('certs/wphp.goal'))[0]==wphp())
    for name in sys.argv[1:] or ['wphp_range','wphp_size','rounding','pascal','oscillation','shared_join','tiny','lift','gap','logs','square','finite','avoid','weighted','paired','choices','means','sampling','factor','frame_sample','decay','walk','frame_walk','jump','product','lifts','padding','quarters']:
        audit(Path('certs/narrow'),name)
