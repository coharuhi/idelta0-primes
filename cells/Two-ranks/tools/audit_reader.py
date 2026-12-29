"""Verify the missed-prefix statements from their literal goals.
Recover two bounded predicates from the specialized statement. Check
the guards, their reuse at each occurrence and the full conclusion.
This does not prove that the two predicates implement a field decoder.
"""
import sys
from audit_prefix import Audit


def audit(logfile,source,special,variant='original'):
    assert __debug__
    assert variant in ('original','moving')
    reader=Audit()
    n=reader.nodes
    mk=reader.mk
    V=lambda i:mk('v',i)
    Z,O=mk('0'),mk('1')
    small=lambda x,y:mk('<',x,y)
    eq=lambda x,y:mk('=',x,y)
    mul=lambda x,y:mk('*',x,y)
    add=lambda x,y:mk('+',x,y)
    suc=lambda x:add(x,O)
    forall=lambda x,f:-mk('E',x,-f)
    imp=lambda a,b:mk('|',-a,b)
    both=lambda a,b:-mk('|',-a,-b)
    some=lambda x,t,f:mk('E',x,both(small(x,t),f))
    all0=lambda x,t,f:forall(x,imp(small(x,t),f))
    graph=lambda a,b:mk('R',a,b)
    then=lambda a:n[a][2]
    first=lambda a:-n[-a][1]
    last=lambda a:-n[-a][2]
    def dy(t):
        a,b,u=map(V,[240,241,242])
        even=some(u,suc(a),eq(add(u,u),a))
        return both(small(Z,t),all0(a,suc(t),all0(b,suc(t),imp(eq(mul(a,b),t),imp(small(O,a),even)))))
    c,k,u,v,z,j,w=map(V,range(402,409))
    L,b=V(401),V(508)
    ref=reader.read(logfile)
    for path in [source,special]:
        raw=reader.read(path)
        root=raw
        B=V(400 if path==source else 5035)
        # Moving-digit uses a K-ary threshold game, eliminating the old
        # parameter 25 for the tape height.
        params=[1,2,3,4,5,6,8,9,11,12,15,16,19,21,24,25,26,27]
        if variant=='moving':params.remove(25)
        extras=[] if path==source else [V(5000+i) for i in params]
        for x in extras+[B,L,b]:
            assert n[-root][0:2]==('E',x)
            root=-n[-root][2]
        facts=[]
        for _ in range(7 if path==source else 6):
            facts.append(-n[root][1])
            root=then(root)
        assert facts[:4]==[small(O,B),small(O,L),dy(L),dy(B)]
        assert facts[5]==small(b,L)
        rd=reader.change(facts[4],{B:V(1900),b:V(1901)})
        reader.log(ref,rd)
        if path==special:
            # Descend through the three bounded existentials, the
            # dyadicity condition and the negative replacement statement.
            miss=last(then(root))
            step=last(last(then(miss)))
            forbidden=last(then(step))
            unique=first(last(then(-forbidden)))
            ax,ay=V(5037),V(5038)
            tag=V(4800)
            one=last(last(then(first(unique))))
            test=first(last(unique))
            two=last(last(last(then(last(then(test))))))
            assert reader.bounded[abs(one)] and reader.bounded[abs(two)]
            allowed={n[v][1] for v in extras+[ax,B]}
            assert reader.free[abs(one)]<=allowed and reader.free[abs(two)]<=allowed|{5038}
            assert 5037 in reader.free[abs(one)] and {5037,5038}<=reader.free[abs(two)]
            def graph(a,t):
                good=some(ax,suc(a),both(eq(ax,a),one))
                def answer(r):
                    return some(ax,suc(a),some(ay,suc(r),both(eq(ax,a),both(eq(ay,r),two))))
                return both(good,both(answer(t),all0(tag,B,imp(answer(tag),eq(t,tag)))))
        def slot(h,i,r):return graph(add(mul(i,B),h),r)
        if path==source:
            single=all0(u,B,all0(v,B,imp(slot(c,k,u),imp(slot(c,k,v),eq(u,v)))))
            assert facts[6]==all0(c,B,all0(k,suc(L),imp(dy(k),single)))
        keep=all0(j,k,imp(dy(j),all0(w,B,imp(slot(c,j,w),slot(z,j,w)))))
        impossible=-some(z,B,both(slot(z,k,u),keep))
        result=some(c,B,some(k,suc(L),both(dy(k),some(u,B,impossible))))
        assert result==root
        print('Exact missed-prefix conclusion confirmed for',path,'with',len(facts),'hypotheses and',len(extras),'extra parameters.')


if __name__=='__main__':audit(*sys.argv[1:])
