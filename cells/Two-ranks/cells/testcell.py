"""Literal cell membership at one stage. A single positive R occurs."""
from words import *


def hchunk(code,i,piece):
    return cut(code,mul(H,i),X,piece)


def controls(code,base,values):
    return And(*(packed(code,add(base,num(i)),x) for i,x in enumerate(values)))


def passes(y,word,j):
    def agree(i):
        base=sm(tw(kbits),Jbits,mul(i,tagbits))
        def decode(z,a,b,c,d,r,u):
            return And(cut(y,mul(i,ell),q,a),
                       cut(y,mul(plus(i),ell),X,z),
                       cut(word,base,p,b),cut(word,add(base,v),p,c),
                       cut(word,add(base,tw(v)),q,d),evaluate(z,K,b,r),
                       fm(c,r,u),xor(a,u,d,ell))
        return ex([X,q,p,p,q,p,p],decode)
    return mark('scrambled digits',all0(j,agree))


def occupied(j,word,t,value):
    def source(x,y,a,b,copy,length,block):
        # x and source digit word (in units of K) are in the same q^j-block
        off=tw(kbits)
        return And(eq(x,add(mul(tw(n),copy),a)),eq(y,add(mul(n,copy),b)),R(a,b),
                   binpower(add(kbits,mul(ell,j)),length),eq(mul(length,block),A),
                   ex(block,lambda u:And(
                       cut(word,add(off,mul(ell,j)),block,u),
                       le(mul(u,length),x),lt(x,mul(plus(u),length)))),
                   passes(y,word,j),evaluate(y,K,t,value))
    return mark('realized color',ex([A,A,tw(n),n,A,X,X],source))


def cell(j,word):
    # These first two digits are the two ranks. The next J are the source
    # number from LOW to high, so each move retires the lowest remaining digit.
    def threshold(r,s,k,t,lst):
        def witness(i):
            return ex(p,lambda a:And(packed(lst,i,a),
                     imp(lt(plus(i),k),ex(p,lambda b:both(packed(lst,plus(i),b),lt(a,b)))),
                     occupied(j,word,t,a)))
        return And(cut(word,Z,K,r),cut(word,kbits,K,s),
                   either(both(le(r,s),eq(k,plus(r))),both(le(s,r),eq(k,plus(s)))),
                   all0(k,witness))
    return mark('cell test',ex([K,K,plus(K),p,X],threshold))
