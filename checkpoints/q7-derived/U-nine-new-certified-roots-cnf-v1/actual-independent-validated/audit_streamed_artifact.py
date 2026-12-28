import array,gzip,hashlib,json,os,pathlib,re,sys,zipfile
p,g,expected_zip,expected_cnf,expected_audit,expected_masks,roots=sys.argv[1:]
roots=int(roots)
def sha_stream(f):
    h=hashlib.sha256(); n=0
    while True:
        b=f.read(1<<20)
        if not b: break
        n+=len(b); h.update(b)
    return h.hexdigest(),n
with open(p,'rb') as f: outer,nzip=sha_stream(f)
assert outer==expected_zip
with zipfile.ZipFile(p) as z:
    names={i.filename for i in z.infolist()}
    rec=z.read('receipt.sha256'); rd={}
    for line in rec.decode().splitlines():
        h,f=line.split(None,1); f=f.removeprefix('./'); assert f in names and f not in rd
        with z.open(f) as inp: actual,_=sha_stream(inp)
        assert actual==h,(f,actual,h); rd[f]=h
    assert set(rd)==names-{'receipt.sha256'}
    cnf=g+'-NEW-certified-roots.cnf'; gz=g+'-NEW.lrat.gz'; lrat=g+'-NEW.lrat'
    assert rd[cnf]==expected_cnf and rd['NEW-CNF-EXACT-AUDIT.json']==expected_audit
    a=json.loads(z.read('NEW-CNF-EXACT-AUDIT.json'))
    assert a['cnf']['masks_ordered_sha256']==expected_masks and a['cnf']['clauses']==roots and a['group']==g and not a['historical_input']
    assert z.read(cnf).splitlines()[0]==f'p cnf 3564 {roots}'.encode()
    assert z.read('solver.exit').strip()==b'20' and z.read('verifier.exit').strip()==b'0'
    sl=z.read('solver.log').decode(); vl=z.read('verifier.log').decode()
    assert 's UNSATISFIABLE' in sl.splitlines() and 'c VERIFIED' in vl.splitlines()
    assert '14593f819cb242082b127396218bd60889409737' in z.read('provenance.log').decode()
    assert '2e3b2dc0ecf938addbd779d42877b6ed69d9a985' in z.read('provenance.log').decode()
    assert rd[gz]==z.read('compressed-trace.sha256').decode().split()[0]
    expected_raw=z.read('new-trace.sha256').decode().split()[0]
    expected_bytes=int(z.read('new-trace.bytes').decode().split()[0])
    # Stream exact gzip bytes once. Retain only compact ordered ref graph, not clause data.
    offsets=array.array('I',[0])*(roots+1)
    lengths=array.array('I',[0])*(roots+1)
    rat=bytearray(roots+1); seen=bytearray([1])*(roots+1); refs=array.array('I')
    last=roots; added=deleted=del_lines=rat_adds=negative=0; final_empty=None; h=hashlib.sha256(); raw_bytes=0
    with z.open(gz) as zf,gzip.GzipFile(fileobj=zf) as f:
        for line in f:
            h.update(line); raw_bytes+=len(line); a=line.split()
            if not a: continue
            i=int(a[0]); assert i>0
            if a[1]==b'd':
                assert a[-1]==b'0'; deleted+=len(a)-3;del_lines+=1; continue
            assert i>last and i<2**32
            x=list(map(int,a[1:])); zero=x.index(0); assert x[-1]==0 and 0 not in x[zero+1:-1]
            hints=x[zero+1:-1]; assert all(0<abs(v)<i for v in hints)
            for v in hints: assert abs(v)<=roots or (abs(v)<len(seen) and seen[abs(v)])
            gap=i-len(offsets)+1
            if gap:
                assert gap>0 and gap<10000000
                offsets.extend(array.array('I',[0])*gap);lengths.extend(array.array('I',[0])*gap);rat.extend(b'\0'*gap);seen.extend(b'\0'*gap)
            offsets[i]=len(refs);lengths[i]=len(hints);seen[i]=1;refs.extend(abs(v) for v in hints)
            assert len(refs)<2**32
            nrat=sum(v<0 for v in hints);rat[i]=bool(nrat)
            rat_adds+=bool(nrat);negative+=nrat;added+=1;last=i
            if zero==0: final_empty=i
    assert h.hexdigest()==expected_raw and raw_bytes==expected_bytes and final_empty is not None
    live=bytearray(len(offsets)); stack=[final_empty]; rootset=set();live_adds=live_hints=live_rat=0
    while stack:
        i=stack.pop()
        if i<=roots:rootset.add(i);continue
        if live[i]:continue
        assert seen[i];live[i]=1;live_adds+=1;live_hints+=lengths[i];live_rat+=rat[i]
        start=offsets[i];stack.extend(refs[start:start+lengths[i]])
    def elapsed(log): return re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): ([^\r\n]+)',log)[1].strip()
    def rss(log):return int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',log)[1])
    print(json.dumps(dict(group=g,zip_sha256=outer,zip_bytes=nzip,receipt_sha256=hashlib.sha256(rec).hexdigest(),receipt_entries=len(rd),receipt_hashes=rd,cnf_sha256=expected_cnf,masks_ordered_sha256=expected_masks,lrat_sha256=expected_raw,lrat_bytes=raw_bytes,gzip_sha256=rd[gz],solver_exit=20,verifier_exit=0,independent_verified=True,solver_elapsed=elapsed(sl),verifier_elapsed=elapsed(vl),solver_rss_kib=rss(sl),verifier_rss_kib=rss(vl),adds=added,hints=len(refs),deleted=deleted,delete_lines=del_lines,rat_adds=rat_adds,negative_hints=negative,empty_id=final_empty,trimmed_live_adds=live_adds,trimmed_live_hints=live_hints,trimmed_live_rat_adds=live_rat,trimmed_root_frontier=len(rootset),trimmed_root_ids=sorted(rootset)),separators=(',',':')))
