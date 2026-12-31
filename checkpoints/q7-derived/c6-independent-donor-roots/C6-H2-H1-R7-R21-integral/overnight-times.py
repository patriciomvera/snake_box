import base64,gzip,json,re
from pathlib import Path
D=Path(__file__).resolve().parent
for group in ["R7p104","R7p136","R7p144","R7p164","R21p96","R21p136","R21p140","R21p144"]:
    stats=[]
    for folder in ['sets','nested']:
        p=D/folder/(group+'-receipts.json')
        if not p.exists():continue
        for key,_,b in json.loads(p.read_bytes())['raw']:
            m=json.loads(gzip.decompress(base64.b64decode(b)))['metrics.txt']
            peak=int(re.search(r'Maximum resident set size .*?: (\d+)',m)[1])
            seconds=0
            for field in re.search(r'Elapsed .*?\): (\S+)',m)[1].split(':'):seconds=seconds*60+float(field)
            stats.append(dict(key=key,wall=seconds,RSS_KiB=peak))
    print('TIMES',group,json.dumps(stats,separators=(',',':')))
