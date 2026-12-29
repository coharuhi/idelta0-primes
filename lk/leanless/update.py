"""Generate two original primitive update lemmas separately for inspection."""
from pathlib import Path
import os,subprocess,sys


def run():
    env=dict(os.environ,PYTHONPATH=os.pathsep.join(['proof/prediction','proof/library','proof/capacity','.']))
    Path('certs/narrow').mkdir(exist_ok=True,parents=True)
    for file,args,proof in [('diagonal',[],'dyadic_update'),('message',['canonical'],'missed_word')]:
        subprocess.run([sys.executable,'proof/prediction/'+file+'.py',*args,'certs/narrow/'+proof+'.lk'],env=env,check=True)
    subprocess.run([sys.executable,'-m','leanless.audit','dyadic_update','missed_word'],check=True)

if __name__=='__main__':run()
