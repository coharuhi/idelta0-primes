"""Independent syntax construction for the signed Cauchy theorem."""
import sys
from pathlib import Path
if __package__:
    from .claim import all_of,some,both,neg,less,implies,rel
else:
    from claim import all_of,some,both,neg,less,implies,rel

def expected(limit=None):
    add=lambda a,b:('+',a,b)
    mul=lambda a,b:('*',a,b)
    eq=lambda a,b:('=',a,b)
    sq=lambda a:mul(a,a)
    B,i,x,y=[('v',k) for k in range(1210,1214)]
    if limit is not None:B=limit
    a,b,c,d=vs=[('v',k) for k in range(1220,1224)]
    A,M,C,D=old=[('v',k) for k in range(1230,1234)]
    join=lambda x,y:add(mul(x,B),y)
    def row(j,a,b,c,d):
        w=join(join(j,a),b)
        return rel(w if limit is None else add(w,w),join(c,d))
    def rule(j,end):
        f=implies(row(j,*vs),end)
        for t in reversed(vs):f=all_of(t,implies(less(t,B),f))
        return f
    start=rule(('0',),eq(c,d))
    positive=both(eq(add(C,mul(x,y)),c),eq(D,d))
    negative=both(eq(C,c),eq(add(D,mul(x,y)),d))
    f=('|',positive,negative)
    for h in (eq(add(M,sq(y)),b),eq(add(A,sq(x)),a),row(i,*old)):f=both(h,f)
    for v in reversed([*old,x,y]):f=some(v,B,f)
    step=all_of(i,rule(add(i,('1',)),f))
    le=neg(less(add(mul(a,b),add(mul(c,d),mul(c,d))),add(sq(c),sq(d))))
    if limit is not None:return [start,step]
    return all_of(B,implies(start,implies(step,all_of(i,rule(i,le)))))

def read(path):
    terms=[None]
    def get(x):
        k=int(x)
        if k==0 or abs(k)>=len(terms):raise ValueError(x)
        return terms[k] if k>0 else neg(terms[-k])
    rows=Path(path).read_text('ascii').splitlines()
    for line in rows[:-1]:
        op,*fields=line.split()
        if op=='v' and len(fields)==1:f=(op,int(fields[0]))
        elif op in ('0','1') and not fields:f=(op,)
        elif op in ('+','*','<','R','=','|','E') and len(fields)==2:
            f=(op,get(fields[0]),get(fields[1]))
        else:raise ValueError(line)
        terms.append(f)
    tag,index=rows[-1].split()
    if tag!='goal':raise ValueError('missing goal')
    return get(index)


if __name__=='__main__':
    if read(sys.argv[1])!=expected():sys.exit('wrong Cauchy statement')
    print('Signed Cauchy inequality on every admitted prefix, c^2 + d^2 <= ab + 2cd')
