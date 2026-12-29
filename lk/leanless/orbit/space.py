"""Compress this run's intermediate artifacts once their last reader finishes."""
from leanless.orbit.impact import *
import subprocess,shutil,time
folder=Path(os.environ.get('ORBIT_CACHE','../../build6/cache')).resolve()
plan=[x for x in sequence if x in changed]
def tick():
    todo=[x for x in plan if not (work/(x+'.goal')).exists()]
    need=set(k for x in todo for k,p in deps[x].items() if p)
    for k in sorted((changed|outer)-need-{ROOT}):
        f=work/(k+'.lk')
        if not f.exists() or f.stat().st_size<5<<20:continue
        dst=folder/(k+'.lk.gz')
        if dst.exists():continue
        dst.parent.mkdir(exist_ok=True,parents=True)
        tmp=dst.with_suffix('.partial')
        with tmp.open('wb') as out:subprocess.run(['gzip','-1c',str(f)],check=True,stdout=out)
        tmp.replace(dst)
        if f.is_symlink():
            assert f.resolve()==folder/(k+'.lk')
            f.resolve().unlink()
        f.unlink()
        print('archived',k,dst.stat().st_size,flush=True)
    return bool(todo)

if __name__=='__main__':
    while tick() and 'once' not in sys.argv:time.sleep(20)
