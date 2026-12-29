"""A primitive arithmetic certificate for the one-point identification lemma.
Use match counts against a pair of fixed bit predictions. Four elementary prefix
laws suffice for the contradiction. All weights are natural numbers.
"""
from local import *
import local as L


def record(i,kind,xs):
    key=twice(twice(i))
    for _ in range(kind):key=suc(key)
    y=xs[0]
    for x in xs[1:]:y=add(mul(y,B),x)
    return R(key,y)


def lower():
    # For each of p polynomials, number of matches with the predictor.
    def law(now,old,bump):
        x=bump[0]
        return [LE(mul(suc(e),twice(sq(p))),twice(mul(e,x))),EQ(add(old[0],x),now[0])]
    def test(i,a):return LE(prod(i,suc(e),twice(sq(p))),twice(mul(e,a)))
    def start():return L.ident_le(prod(Z,suc(e),twice(sq(p))),twice(mul(e,Z)))
    def step(prev,old,bump,now,facts):
        lx,ex0=facts
        return L.derive(prod(suc(j),suc(e),twice(sq(p))),twice(mul(e,now[0])),
                        prev,lx,P.scale(twice(e),same_le(ex0)))
    return fold(0,1,1,law,test,start,step)


def squares():
    # For each coordinate, b matches, p-b mismatches. Accumulate all
    # matches and the sum of b^2 + (p-b)^2.
    def law(now,old,bump):
        a,b=bump
        return [EQ(add(a,b),p),EQ(add(old[0],a),now[0]),
                EQ(sum0(old[1],sq(a),sq(b)),now[1])]
    def sides(i,m,s):
        return (add(twice(twice(prod(e,p,m))),prod(sq(e),sq(p),i)),
                add(twice(prod(sq(e),s)),prod(suc(twice(e)),sq(p),i)))
    def test(i,m,s):return LE(*sides(i,m,s))
    def start():return L.ident_le(*sides(Z,Z,Z))
    def step(prev,old,bump,now,facts):
        a,b=bump
        ep,ea,es=facts
        def term(x,y):
            pp=add(x,y)
            return (add(twice(twice(prod(e,pp,x))),prod(sq(e),sq(pp))),
                    add(twice(prod(sq(e),add(sq(x),sq(y)))),prod(suc(twice(e)),sq(pp))))
        check=L.derive(*term(a,b),P.nonnegative(twice(mul(e,a)),mul(suc(e),add(a,b))))
        here=rw(ep,lambda s:LE(add(twice(twice(prod(e,s,a))),prod(sq(e),sq(s))),
                  add(twice(prod(sq(e),add(sq(a),sq(b)))),prod(suc(twice(e)),sq(s)))),check)
        return L.derive(*sides(suc(j),*now),prev,here,
                    P.scale(twice(twice(mul(e,p))),same_le(flip(ea))),
                    P.scale(twice(sq(e)),same_le(es)))
    return fold(1,2,2,law,test,start,step)


def pairs():
    # Ordered pairs of polynomials. c marks equal pairs, x counts agreements.
    ordinary=twice(mul(p,add(p,d)))
    def law(now,old,bump):
        x,c=bump
        return [LE(twice(x),add(ordinary,mul(c,twice(sq(p))))),EQ(add(old[0],x),now[0]),
                EQ(add(old[1],c),now[1])]
    def test(i,s,z):return LE(twice(s),add(mul(i,ordinary),mul(z,twice(sq(p)))))
    def start():return L.ident_le(twice(Z),add(mul(Z,ordinary),mul(Z,twice(sq(p)))))
    def step(prev,old,bump,now,facts):
        lx,ex0,ec=facts
        return L.derive(twice(now[0]),add(mul(suc(j),ordinary),mul(now[1],twice(sq(p)))),
                      prev,lx,P.scale(twice(O),same_le(flip(ex0))),P.scale(twice(sq(p)),same_le(ec)))
    return fold(2,2,2,law,test,start,step)


def repeats():
    # For one polynomial there are at most d equal candidates in the list.
    def law(now,old,bump):
        return [LE(bump[0],d),EQ(add(old[0],bump[0]),now[0])]
    def test(i,z):return LE(z,mul(i,d))
    def start():return L.ident_le(Z,mul(Z,d))
    def step(prev,old,bump,now,facts):
        return L.derive(now[0],mul(suc(j),d),prev,facts[0],same_le(flip(facts[1])))
    return fold(3,1,1,law,test,start,step)


def final_pin(path):
    global Z,O,p,d,e,B,m,s,z,j
    setup_local(path)
    Z,O,j=W.Z,W.O,L.j
    p,d,e,B,m,s,z=V(310),V(311),V(312),L.B,V(316),V(317),V(318)
    L.record=record
    pos=LT(Z,p)
    hypotheses=[pos]
    def terminal(kind,builder,idx,xs):
        clauses,body=builder()
        mark0=record(idx,kind,xs)
        bounds=[LT(x,B) for x in xs]
        hypotheses.extend([*clauses,*bounds,mark0])
        return use(many(at(body,idx),*[(x,hyp(b)) for x,b in zip(xs,bounds)]),hyp(mark0))
    h0=terminal(0,lower,p,[m])
    h1=terminal(1,squares,twice(sq(p)),[m,s])
    h2=terminal(2,pairs,sq(p),[s,z])
    h3=terminal(3,repeats,p,[z])
    # Combine the tangent inequality with the lower and upper estimates.
    k=twice(prod(d,e,e))
    def cube0(t):return mul(p,mul(p,mul(p,t)))
    result=L.derive(mul(twice(O),cube0(p)),mul(twice(O),cube0(k)),P.scale(twice(p),h0),h1,
                    P.scale(sq(e),h2),P.scale(twice(prod(sq(e),sq(p))),h3))
    result=cancel_times(twice_pos(pa(6)),result)
    for _ in range(3):result=cancel_times(hyp(pos),result)
    assert result.f==LE(p,k)
    goal=gens([p,d,e,B,m,s,z],intros(list(dict.fromkeys(hypotheses)),result))
    finish(goal)
    print("raw pin derivation",W.proofs)


if __name__=='__main__':final_pin(sys.argv[1])
