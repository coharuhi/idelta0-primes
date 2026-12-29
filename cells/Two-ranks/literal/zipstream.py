"""Optional transport. Same uncompressed stream as emit.py --strict --trim.
Needs Python zstandard. There are no changes to proof syntax or rules."""
from emit import emit, external, Proof
import trim
import sys
import zstandard as zstd
from pathlib import Path
import time
import io


class Monitor:
    def __init__(self,out):
        self.out=out
        self.n=0
        self.nxt=10**10
        self.start=time.time()
    def write(self,data):
        self.n+=len(data)
        if self.n>=self.nxt:
            print(self.n,'bytes after %.1f seconds'%(time.time()-self.start),flush=True)
            self.nxt+=10**10
        return self.out.write(data)


def export(trace,lk,statement,binary,out):
    p=Proof(trace,lk)
    trim.run(p)
    target=external(p,statement)
    params=zstd.ZstdCompressionParameters.from_level(2,window_log=24,threads=2,write_checksum=1)
    compressor=zstd.ZstdCompressor(compression_params=params)
    with open(out,'wb') as file:
        with compressor.stream_writer(file,closefd=False) as compressed:
            m=Monitor(compressed)
            emit(p,target,binary,m,True)
            print(m.n,'literal bytes',flush=True)


if __name__=='__main__':export(*sys.argv[1:])
