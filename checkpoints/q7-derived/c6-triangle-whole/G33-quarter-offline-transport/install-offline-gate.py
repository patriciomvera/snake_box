import pathlib,hashlib,sys
p=pathlib.Path(__file__).resolve().parent
d=pathlib.Path(sys.argv[1]).resolve()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha((d/'SHA256SUMS').read_bytes())=='0bcf33aafd3c483325b065c88f845538ea41a5f75e54ae3ced58eb033d2b428b'
assert sha((d/'verify-prerequisites.py').read_bytes())=='1d074a6e024feed8562e6220917ad254bf08aed5481e77bdd94b1a3844f0546a'
v=(p/'verify-prerequisites-v2.py').read_bytes();assert sha(v)=='4ddabc66a0274b0236fbecdc08243164bd02f0783512f3bbc9d44c04c8c248ec'
m=(p/'RAW-RECEIPTS.json').read_bytes();assert sha(m)=='5df49aeb7ae397c53edba0d4501e3bea73a2fcc849075739294ad37b30ac3090'
(d/'verify-prerequisites.py').write_bytes(v)
(d/'RAW-RECEIPTS.json').write_bytes(m)
s=(d/'SHA256SUMS').read_text()
a='1d074a6e024feed8562e6220917ad254bf08aed5481e77bdd94b1a3844f0546a  verify-prerequisites.py'
assert s.count(a)==1
s=s.replace(a,'4ddabc66a0274b0236fbecdc08243164bd02f0783512f3bbc9d44c04c8c248ec  verify-prerequisites.py')
s+='5df49aeb7ae397c53edba0d4501e3bea73a2fcc849075739294ad37b30ac3090  RAW-RECEIPTS.json\n'
(d/'SHA256SUMS').write_text(s)
print('Q7 G33 TRANSPORT ONLY exact pinned raw receipt verifier replaced',sha(v),sha(m))
