"""Indexed interval proof with the record construction for the internal sum.
The identity reference is for the untrusted line translator only.
"""
from leanless.smooth.channels import *
import os
if os.getenv('ORBIT_CONTEXT')=='1':
    from leanless.orbit import context as tape
elif os.getenv('ORBIT_SPINE')=='1':
    from leanless.orbit import spine as tape
elif os.getenv('ORBIT_REPLY')=='1':
    from leanless.orbit import reply as tape
else:
    from leanless.orbit import tape


def generate(depth):
    tape.fs.build=tape.build
    finish(indexed(depth))
    with (ROOT/('index'+str(depth)+'.identity')).open('w') as f:
        print(*tape.last_identity,file=f)


if __name__=='__main__':generate(int(sys.argv[1]))
