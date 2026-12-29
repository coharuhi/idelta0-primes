"""Check the numbers advertised in counts.tsv against one fresh replay."""
import csv
import re
import sys
from pathlib import Path

path,name,mode,result=sys.argv[1:]
records=[r for r in csv.DictReader(open(path),delimiter='\t') if r['theorem']==name and r['format']==mode]
row,=records
prefix='OK STRICT LITERAL' if mode=='strict' else 'OK LITERAL'
s=Path(result).read_text().strip()
fields=['steps','inductions','sequents','arguments']
if not s.startswith(prefix) or re.findall('[0-9]+',s)!=[row[f] for f in fields]:
    sys.exit('Replay counts differ from the distributed table')
