"""The fixed predictor and the missed row. No evaluation of the sign being
predicted occurs in the predictor. Only two forced readings and tables."""
from testcell import *


def row(i,a,b,c):
    return eq(i,add(a,mul(design,add(b,mul(design,c)))))


def line(a,b,c,k):
    return sm(a,mul(b,k),mul(c,sq(k)))


def other_row(code,omega,live,j,out):
    """Output of another row on the live coordinates of live.
    The two table arguments are the bits at the first and last common
    positions. Both are zero for no match, equal for an isolated match.
    """
    def coords(a,b,c,d,e,f,x,y):
        def meet(k):return eq(line(a,b,c,k),line(d,e,f,k))
        empty=And(eq(x,Z),eq(y,Z),all0(width,lambda k:-meet(k)))
        full=ex([width,width],lambda u,w:And(
            meet(u),meet(w),bit(omega,u,x),bit(omega,w,y),
            all0(width,lambda k:imp(meet(k),both(le(u,k),le(k,w))))))
        chunk=add(two,add(x,tw(y)))
        return And(row(live,a,b,c),row(j,d,e,f),either(empty,full),
                   bit(code,add(mul(H,chunk),j),out))
    return ex([design]*6+[two,two],coords)


def prediction(code,omega,d):
    # The first chunk holds the stage, live coordinate and orientation.
    # Chunk 1 is an arbitrary XOR mask, chunks 2--5 hold the truth tables.
    # The last chunk is reserved for slice recovery.
    def test(j,live,word):
        def fill(i):
            return ex([two]*3,lambda b,t,u:And(
                bit(word,i,u),bit(code,add(H,i),t),parity(add(t,b),u),
                imp(eq(i,live),eq(b,d)),
                imp(-eq(i,live),other_row(code,omega,live,i,b))))
        return And(controls(code,Z,[j,live]),le(j,J),lt(live,H),all0(H,fill),cell(j,word))
    return mark('forced masked test',ex([p,p,X],test))


def payoff(code,y,Q,index,w):
    # w=1+F_e-F_(1-e) where e is the candidate sign bit XOR orientation.
    # This totalizes every predictor, using a single forced reading under d.
    def data(x,u,z,g,sign,positive,posval,negval):
        omega=add(x,mul(p,add(y,mul(p,u))))
        def check(d):
            target=either(both(eq(d,positive),eq(posval,O)),
                          both(-eq(d,positive),eq(negval,O)))
            return iff(target,prediction(code,omega,d))
        return And(eq(index,add(x,mul(p,u))),evaluate(Q,coeffs,x,z),fm(z,u,g),
                   bit(g,Z,sign),ex(two,lambda s:both(bit(code,mul(three,v),s),
                                                        parity(add(sign,s),positive))),
                   all0(two,check),eq(add(w,negval),plus(posval)))
    return mark('slice weight',ex([p,p,p,p,two,two,two,two],data))


def good(code,y,Q):
    def passes(m):
        return both(le(mul(sq(p),plus(eta_inv)),mul(eta_inv,m)),
                    cnt(sq(p),m,lambda i,w:payoff(code,y,Q,i,w)))
    return mark('good slice',ex(radix,passes))


def requested_bit(code,i,j,k):
    # jth field coefficient of word i, bit k. The r+1 evaluation
    # triples need not give a consistent answer for malformed codes.
    def vector(words):
        def triple(l):
            first=mul(three,l)
            def witness(advice,y,s,a,Q,z):
                return And(hchunk(code,num(15),advice),
                           controls(advice,first,[y,s,a]),
                           evaluate(Q,coeffs,s,a),good(code,y,Q),
                           evaluate(words,plus(r),y,z),packed(Q,j,z))
            return ex([X,p,p,p,Big,p],witness)
        return both(bit(words,add(mul(v,i),k),O),all0(plus(r),triple))
    return mark('word decoder bit',ex(Big,vector))


def edited(i,j,value):
    test=eq(i,edited_slot)
    def answer(k):
        return iff(bit(value,k,O),requested_bit(oldcode,i,j,k))
    return mark('edited coefficient',both(imp(test,packed(replacement,j,value)),
                                            imp(-test,all0(v,answer))))


def sign(x,y,u,r0_,columns,coefficient,out):
    """lambda is the low bit. Evaluate the columns in y, then in x."""
    def qword(j,z):
        return horner(plus(r0_),y,z,lambda i,a:coefficient(i,j,a))
    def eval0(z,g):
        return And(horner(columns,x,z,qword),fm(z,u,g),bit(g,Z,out))
    return ex([p,p],eval0)


def long_bit(x,y,u,out):
    return mark('long sign',sign(x,y,u,r,coeffs,edited,out))


def short_bit(S,i,x,y,u,out):
    def read(a,j,b):
        slot=add(mul(i,plus(r0)),a)
        return packed(S,add(mul(slot,sourcecols),j),b)
    return mark('list bit',sign(x,y,u,r0,sourcecols,read,out))
