#!/usr/bin/env python3
"""Read-only exact official receipt auditor. No source generation, no checker invocation.

Input: artifact ZIP, immutable source stage directory, exact group or key list,
expected ZIP digest from provider API, checker pin, run/job/artifact IDs.
Output: accepted-only JSON plus explicit rejected/missing rows and exact raw bytes base64.
Precondition: caller verified stage bytes from immutable Git, not a mutable working tree.
"""
import argparse,base64,hashlib,json,pathlib,re,zipfile
P=pathlib.Path
H=lambda b:hashlib.sha256(b).hexdigest()
ALLOWED={'propext','Classical.choice','Quot.sound'}
RAW_REQUIRED={'check.log','lint.log','verdict.json','checked.sha256','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json'}
def need(ok,label):
    if not ok: raise ValueError(label)
def parse(args):
    stage=P(args.stage);cases=json.loads((stage/'cases.json').read_bytes())
    pinf=stage/'CHAIN-PINS.json'
    if pinf.exists():pins={x['path']:x['sha256'] for x in json.loads(pinf.read_bytes())}
    else:pins=json.loads((stage/'PARENTS.json').read_bytes())
    if args.group:
        selectors=json.loads((stage/'SELECTORS.json').read_bytes())
        keys=selectors[args.group]
    else:keys=args.keys
    need(bool(keys) and len(set(keys))==len(keys),'exact selector missing/duplicate')
    data=P(args.zip).read_bytes();need(H(data)==args.zip_sha,'provider ZIP SHA')
    accepted=[];unverified=[];rawfiles={}
    with zipfile.ZipFile(args.zip) as z:
        need(z.testzip() is None,'ZIP CRC')
        names=z.namelist();need(len(names)==len(set(names)),'duplicate ZIP entry')
        for fn in ('cases.json','SELECTORS.json','CHAIN-PINS.json','SHA256SUMS','PARENTS.json'):
            embedded=[n for n in names if n.endswith('/'+fn) or n==fn]
            if embedded:
                need(len(embedded)==1 and (stage/fn).exists() and z.read(embedded[0])==(stage/fn).read_bytes(),'embedded immutable '+fn)
        for key in keys:
            c=cases[key]
            try:
                source=(stage/c['file']).read_bytes()
                need(H(source)==c['sha256'],'source SHA')
                expected=[(P(f).name,pins[f]) for f in c['inputs']]
                for f,h in zip(c['inputs'],expected):need(H((stage/f).read_bytes())==h[1],'ancestor source '+f)
                prefix=[n[:-len('verdict.json')] for n in names if n.endswith('/'+key+'/verdict.json') or n==key+'/verdict.json']
                need(len(prefix)==1,'missing/ambiguous verdict')
                pre=prefix[0]
                raw={f[len(pre):]:z.read(f) for f in names if f.startswith(pre) and f[len(pre):] in RAW_REQUIRED|{'tests/candidate','metrics.txt'}}
                need(RAW_REQUIRED<=set(raw),'required raw receipt missing')
                for line in raw['checked.sha256'].decode().splitlines():
                    h,f=line.split(maxsplit=1);need(f in raw and H(raw[f])==h,'checked SHA '+f)
                v,l,li,a=[json.loads(raw[f]) for f in ['verdict.json','tests/lint.json','tests/lineage.json','tests/ancestors.json']]
                need(v['verdict']=='accepted' and v['ok'] and l['ok'] and 'OMA guard: ok' in v['log'],'not actual accepted/guard')
                need('Client exit 0' in raw['check.log'].decode(),'client nonzero')
                need(all(v.get(k)==l.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']),'lint/verdict mismatch')
                n=c['subgoals'];rid=P(c['file']).stem
                need(v['file']==c['file'] and v['problem']==(rid if n else c['target']) and len(v.get('hypotheses',[]))==n,'target/subgoals')
                need(v['theorem'].endswith('.main') if n else v['theorem']=='OMA.solution','theorem')
                axes=[x.strip() for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(',') if x.strip()]
                need(set(axes)<=ALLOWED,'unapproved axiom')
                need(li['rev']==args.checker and li['sha256']==c['sha256'] and not li['present'],'lineage')
                order=re.findall(r'^Proposed ancestor (\S+) ([0-9a-f]{64})$',raw['lint.log'].decode(),re.M)
                need(order==expected,'ordered ancestor SHA')
                need(a['ok'] and len(a['checked'])==len(order)+4,'checked ancestor count')
                # Some providers retain the actual staged OMA source tree; when present it must match.
                if pre+'oma/'+c['file'] in names:need(H(z.read(pre+'oma/'+c['file']))==c['sha256'],'staged candidate mismatch')
                for f,h in expected:
                    if pre+'oma/reductions/'+f in names:need(H(z.read(pre+'oma/reductions/'+f))==h,'staged ancestor mismatch')
                timing=re.search(r'lean=([0-9.]+).*total=([0-9.]+)',raw['check.log'].decode())
                row=dict(key=key,target=c['target'],file=c['file'],sourceSHA=c['sha256'],subgoals=n,expectedChildren=[rid+'.H'+str(i) for i in range(1,n+1)],orderedAncestors=[dict(file=f,sha256=h) for f,h in order],guard=True,axes=axes,verdictSHA=H(raw['verdict.json']),raw={f:H(b) for f,b in raw.items()},run=args.run,job=args.job,artifact=args.artifact,zipSHA=args.zip_sha,sourceRef=args.source_ref,checker=args.checker)
                if timing:row.update(leanSeconds=float(timing[1]),seconds=float(timing[2]))
                if 'metrics.txt' in raw:
                    m=re.search(r'Maximum resident set size \(kbytes\): (\d+)',raw['metrics.txt'].decode())
                    if m:row['rssKiB']=int(m[1])
                accepted.append(row);rawfiles[key]={f:base64.b64encode(b).decode() for f,b in raw.items()}
            except (ValueError,KeyError,AttributeError,IndexError) as err:
                unverified.append(dict(key=key,target=c['target'],sourceSHA=c['sha256'],status='NOT_STRICT_ACCEPTED',reason=str(err)))
    return dict(schema='q7.strict-acceptance-ledger.v1',status='ACTUAL_ACCEPTED_ONLY',checker=args.checker,run=args.run,job=args.job,artifact=args.artifact,sourceRef=args.source_ref,exactKeys=keys,actual=len(accepted),expected=len(keys),rows=accepted,unverified=unverified,noMissing=not unverified,noDuplicates=len(set(r['sourceSHA'] for r in accepted))==len(accepted),rawFiles=rawfiles)
def main():
    a=argparse.ArgumentParser()
    for x in ('zip','zip-sha','stage','checker','source-ref'):a.add_argument('--'+x,required=True)
    for x in ('run','job','artifact'):a.add_argument('--'+x,type=int,required=True)
    g=a.add_mutually_exclusive_group(required=True);g.add_argument('--group');g.add_argument('--keys',nargs='+')
    print(json.dumps(parse(a.parse_args()),ensure_ascii=False))
if __name__=='__main__':main()
