"""Use the upstream primitive checker with memoized substitution and free variable sets.

The intern table shares equal integer masks. It does not merge symbols by a hash.
Use python3 check.py directly if the extra time and RAM are available.
"""
import check as C
from functools import lru_cache
import sys
import resource
import time


def main():
    sys.setrecursionlimit(600000)
    masks={}
    make=C.make
    def compact(*a):
        n=make(*a)
        if n==len(C.free)-1:
            m=C.free[n]
            C.free[n]=masks.setdefault(m,m)
            if n%1000000==0:
                print(n,'nodes',len(masks),'masks',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,
                      'MiB',round(time.monotonic()-start),'s',flush=True)
        return n
    C.make=compact
    C.subst=lru_cache(131072)(C.subst)
    start=time.monotonic()
    target,_,_,_=C.read(sys.argv[1])
    print('read closed goal',target,flush=True)
    _,n,k,m=C.read(sys.argv[2],target)
    print(f'OK  {n} inferences, {k} bounded inductions, {m} syntax declarations',flush=True)


if __name__=='__main__':main()
