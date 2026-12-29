"""Exact p96 inherited-only residual + p97 canonical boundary source-only.
The accepted p96 root and fresh-only H2 are immutable and must not be rerun.
"""
from pathlib import Path
import json,hashlib,re
p=Path.cwd();sha=lambda b:hashlib.sha256(b).hexdigest()
oldroot=(p/'G33-p96-actual-root.lean').read_bytes();assert sha(oldroot)=='2e2f8d57d180af3459abccc15a7c00365c418ef7e1a8c185f9e3c50678204bcc'
source=(p/'emit-g9-archive64-79-indexed-v5.py').read_text();part=source[source.index('p=Path.cwd();D='):source.index("files.append(('proofs/'+split+'.H2.lean',s));out=")]
out=p/'G33-p96-inherited-p97-source-only';out.mkdir(exist_ok=True)
for i in [96,97]:
 key=f'g33_v6_p{i}';D=json.load(open(p/(key+'-META.json')));C=json.load(open(p/(key+'-exact-packet.json')))
 assert C['independent_original_stream_roundtrip']['all_tokens_same_order']and C['independent_original_stream_roundtrip']['all_outputs_equal']
 E=dict(globals());exec(part,E);files=E['files']+[('proofs/'+E['split']+'.H2.lean',E['s'])]
 if i==96:
  b=oldroot.decode();t=b[b.index('theorem c6OutRefBank'):b.index('def H1')];bits=int(re.search(r'v >>> \((\d+)\*\(i%64\)\)',t)[1]);pages=[int(x,16)for x in re.findall(r'0x[0-9a-f]+',t)];refs=[(pages[j//64]>>(bits*(j%64)))&((1<<bits)-1)for j in range(C['output_count'])];assert refs==C['outrefs']
  files=files[1:6];assert len(files)==5 and all('runProg' not in s for f,s in files);assert all('.H1.R1.' in f for f,s in files)
 else:assert len(files)==7
 rec=[]
 for f,s in files:
  b=s.encode();assert len(b)<=524288
  q=out/f;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b);rec.append({'file':f,'sha256':sha(b),'bytes':len(b)})
 audit={'status':'source-only exact archived proof, independent pinned lint and kernel required','archive_index':i,'original_source':D['source_record'],'exact_archive_roundtrip':C['independent_original_stream_roundtrip'],'new_archived_replay_ops':0 if i==96 else C['summary']['exact_ops'],'inherited_outputs':C['summary']['inherited_outputs'],'new_outputs':C['summary']['new_outputs'],'records':rec,'no_repeat_accepted_p96_root_or_H2':True}
 (out/f'PACKET{i}-AUDIT.json').write_text(json.dumps(audit,indent=2)+'\n');print(i,len(rec),max(r['bytes']for r in rec),audit['new_archived_replay_ops'],rec[0]['sha256'])
