from pathlib import Path
import runpy,contextlib,json,io
D=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
    a=runpy.run_path(str(D/'verify-recovery.py'))
    b=runpy.run_path(str(D/'verify-nested.py'))
rows=a['prior']
known=a['known']
for t,r in b['prior'].items():
    if t in rows:assert rows[t]==r
    rows[t]=r
    known[t]=r[1]
for d,x in a['J']('EXACT-REMAINING.json')['donors'].items():
    root=x['root']
    sub={c['root'] for c in x['cohorts']}
    def tree(t):
        if t in sub:return
        k=t if t in rows else t+'.R1'
        if k not in rows:
            print('BOUNDARY',d,t[len(root):],known.get(k),known.get(t));return
        print('LINK',d,k[len(root):],rows[k][-1])
        for i in range(1,rows[k][-1]+1):tree(k+'.H'+str(i))
    tree(root+'.H2')
    tree(root+'.H3')
    print('ALL',d,[(t[len(root):],v[-1]) for t,v in rows.items() if t.startswith(root+'.') and not any(t.startswith(y+'.') for y in sub)][:80])
