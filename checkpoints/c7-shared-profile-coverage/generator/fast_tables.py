import pathlib,re,json,sys
src=pathlib.Path(sys.argv[1] if len(sys.argv)>1 else 'C7CoverCore.lean')
dst=pathlib.Path(sys.argv[2] if len(sys.argv)>2 else 'C7FastCore.lean')
p=src.read_text()
def parse(name):
    m=re.search(r'^def '+name+r' : [^\n]+ := #\[\n([\s\S]*?)\n\]',p,re.M)
    assert m,name
    rows=m.group(1).splitlines()
    rows=[s.strip().rstrip(',') for s in rows]
    return m,rows
def tree(rows, v, empty, off=0):
    if len(rows)==1: return rows[0]
    mid=len(rows)//2
    return f'if {v} < {off+mid} then ({tree(rows[:mid],v,empty,off)}) else ({tree(rows[mid:],v,empty,off+mid)})'
def make(name,decl,v,empty):
    global p
    m,rows=parse(name)
    print(name,len(rows))
    t=tree(rows,v,empty)
    p=p[:m.start()]+f'def {decl} := if {v} < {len(rows)} then ({t}) else {empty}'+p[m.end():]
make('stateData','state (i : Nat) : List Nat','i','[]')
make('routeData','routeRow (i : Nat) : Array Nat','i','#[]')
make('permData','permFast (i : Nat) : Nat × Nat','i','(0,0)')
p=p.replace('def state (i : Nat) := stateData[i]?.getD []\n','')
p=p.replace('def route (i x : Nat) := (routeData[i]?.getD #[])[x]?.getD 0','def route (i x : Nat) := (routeRow i)[x]?.getD 0')
p=p.replace('def perm (code : Nat) := permData[coeff code]?.getD (0,0)','def perm (code : Nat) := permFast (coeff code)')
dst.write_text(p)
