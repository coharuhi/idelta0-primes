"""Optional compact data structures for emitting primitive text, not for checking it."""
import sys
import write as W
from pathlib import Path
sys.path.insert(0,str(Path('certs/third').resolve()))
import _writer as impl


class Expr:
    __len__=staticmethod(impl.count)
    __getitem__=staticmethod(impl.entry)
    def retain(self,n,mask):
        impl.retain(n,mask.to_bytes(512,sys.byteorder))


class Masks:
    def __getitem__(self,n):
        return int.from_bytes(impl.support(n),sys.byteorder)


class Output:
    write=staticmethod(impl.raw)
    close=staticmethod(impl.shut)


def start(path,offset=0):
    impl.start(str(path),offset)
    W.out=Output()
    W.proofs=W.total_lines=0
    W.expr=Expr()
    W.masks=Masks()
    W.identities={}
    W.Z=W.syntax('0')
    W.O=W.syntax('1')


def emit(*args):
    W.proofs+=1
    W.total_lines+=1
    impl.emit(*args)
    return W.proofs


def sub(f,x,t):return impl.sub(f,x,t)
sub.cache_clear=lambda:None


def install():
    before=(W.sub,W.line,W.run,W.syntax)
    after=(sub,emit,start,impl.put)
    for name in ['write','common','digits','arithmetic','leanless.leaf','leanless.tower',
                 'leanless.fastsum','leanless.enclose','leanless.nested','leanless.third','__main__']:
        module=sys.modules.get(name)
        if not module:continue
        for key,a,b in zip(['sub','line','run','syntax'],before,after):
            if getattr(module,key,None) is a:setattr(module,key,b)
