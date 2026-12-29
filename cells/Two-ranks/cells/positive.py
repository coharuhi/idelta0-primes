"""A variant with one positive occurrence of the original relation.
Use positive lower counts, a threshold in the decoding advice, a regular
old description, and a selector for the two calls of the cell test."""
from sweep import *
import sweep
import maincell
import signs

selector,argument,query=V(118),V(119),V(120)
live=eq(selector,Z)


def certification(code,y,Q,index,w):
    # The slice threshold includes the sum of both forced readings.
    # Count selected positive readings only. A permitted underestimate
    # never exceeds the true count, and the true count is attainable.
    def data(x,u,z,g,sign,positive):
        omega0=add(x,mul(p,add(y,mul(p,u))))
        return And(eq(index,add(x,mul(p,u))),evaluate(Q,coeffs,x,z),fm(z,u,g),
             bit(g,Z,sign),ex(two,lambda s:both(bit(code,mul(three,v),s),
                                                parity(add(sign,s),positive))),
             lt(w,two),imp(eq(w,O),prediction(code,omega0,positive)))
    return mark('one-sided weight',ex([p,p,p,p,two,two],data))


def certifies(code,y,Q,k):
    return mark('one-sided slice',ex(radix,lambda m:
                  both(le(k,m),cnt(sq(p),m,lambda i,w:certification(code,y,Q,i,w)))))


def decoded(code,i,j,value):
    def column(words):
        def request(l):
            first=mul(num(6),l)
            def witness(advice,y,s,a,k,Q,z):
                return And(hchunk(code,num(15),advice),
                           controls(advice,first,[y,s,a]),
                           cut(advice,mul(add(first,three),v),cube(p),k),
                           evaluate(Q,coeffs,s,a),certifies(code,y,Q,k),
                           evaluate(words,plus(r),y,z),packed(Q,j,z))
            return ex([X,p,p,p,cube(p),Big,p],witness)
        return both(packed(words,i,value),all0(plus(r),request))
    # A reserved description of the zero row takes care of malformed descriptions.
    zero_mode=bit(code,mul(four,v),O)
    return mark('column of regular code',both(imp(zero_mode,eq(value,Z)),
                                             imp(-zero_mode,ex(Big,column))))


def edited_positive(i,j,value):
    test=eq(i,edited_slot)
    return mark('edited coefficient',both(imp(test,packed(replacement,j,value)),
                                          imp(-test,decoded(oldcode,i,j,value))))


def gate(f,j,word):
    # In the generator, R stands temporarily for the cell test. Restore it
    # once at the end of the unique positive path. Other branches are
    # neutralized for selector=1 and every traversed domain made nonempty.
    assert uses[abs(f)]==1
    op,x,y=nodes[abs(f)]
    if op=='R':
        assert f>0
        query0=both(eq(argument,x),eq(query,y))
        query1=both(eq(argument,j),eq(query,word))
        body=And(imp(live,query0),imp(-live,query1),cell(argument,query))
        return some(argument,plus(J),some(query,X,body))
    if op=='E':
        assert not (free[x]&(free[selector]|free[j]|free[word]))
        assert y<0
        _,g,u=nodes[-y]
        rel,s,bound=nodes[-g]
        assert g<0 and rel=='<' and x==s
        if f>0:
            return some(x,plus(bound),both(imp(live,-g),gate(-u,j,word)))
        return every(x,plus(bound),imp(imp(live,-g),gate(u,j,word)))
    assert op=='|'
    if uses[abs(x)]==0:x,y=y,x
    if f>0:return either(gate(x,j,word),both(live,y))
    return both(gate(-x,j,word),imp(live,-y))


def request(j,i,x,word,w):
    actual=generated(i,x)
    assert uses[abs(actual)]==1
    activated=either(live,eq(w,O))
    return both(lt(w,two),every(selector,two,imp(activated,gate(actual,j,word))))


def direct(j,m):
    def weight(i,w):return ex(X,lambda x:request(j,i,x,x,w))
    return mark('one-test sample',cnt(cube(p),m,weight))


def lower_table(j,t,m):
    def rowcount(a,u):
        def weight(i,w):
            return ex([X,X],lambda x,z:both(masked(j,t,x,a,z),request(j,i,x,z,w)))
        return cnt(cube(p),u,weight)
    return mark('one-test masked sample',cnt(cube(p),m,rowcount))


def polarity(f):
    assert uses[abs(f)]==1
    while nodes[abs(f)][0]!='R':
        op,x,y=nodes[abs(f)]
        a=x if uses[abs(x)] else y
        f=a if f>0 else -a
    return f>0


def install():
    signs.cell=R
    signs.edited=edited_positive
    maincell.count=direct
    sweep.table=lower_table


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('weights',type=Path)
    a.add_argument('output',type=Path)
    a.add_argument('--outer',action='store_true')
    args=a.parse_args()
    install()
    if args.outer:
        import deduce
        args.out=args.output
        deduce.main(args)
    else:
        maincell.make_instance(args.weights,args.output)
    j,t=V(100),V(101)
    assert polarity(maincell.level_ok(j)) and polarity(sweep.value(j,t))
    print("Both matrices have a single positive occurrence of R.")
