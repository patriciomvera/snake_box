"""Check all 51 bank slots and emit exact closed subgraphs."""
import pathlib,runpy,json,contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    a=runpy.run_path(str(pathlib.Path(__file__).with_name('verify.py')))
globals().update({k:v for k,v in a.items() if not k.startswith('__')})
banks=dict(R7=(0,1),R21=(1,2),G7=(2,23),G9=(23,27),G11=(27,45),G25=(45,48),G33=(48,51))
assert [i for l,r in banks.values() for i in range(l,r)]==list(range(51))
for name in ['G9','G33']:
    target=roots[name]
    nodes=[];missing=[];coverage(target,nodes,missing)
    assert not missing and seals[name]['closed']
    ancestors=chain(target)
    graph=[[t,*rows[t][:3]] for t in nodes]
    assert H(json.dumps(graph,separators=(',',':')).encode())==seals[name]['digest']
    print('BANK',name,json.dumps(dict(**seals[name],interval=banks[name],ancestors=ancestors,graph=graph),separators=(',',':')))
print('LEDGER',json.dumps(dict(root=seal(T),bank=banks,donors=seals,detached=sorted(set(rows)-set(seen)),closedSlots=[i for n,(l,r) in banks.items() if seals[n]['closed'] for i in range(l,r)]),separators=(',',':')))
