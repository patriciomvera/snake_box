"""Use the same signed geometry template for the other five direct odd donors.
python -B more4.py BANK OUT 1 2 3 41 421
"""
import io,zipfile,json,hashlib,lzma,re,sys
from pathlib import Path
args=sys.argv[3:]
del sys.argv[3:]
import static4 as core
here=core.here
terminal=here.parents[2]/'q7-terminal'
cases=json.loads((terminal/'cases.json').read_text())
def read(tag):
    item=cases['odd4_delivery'+tag]
    path=terminal/item['file']
    assert core.sha(path)==item['sha256']
    return path.read_text()
tmp=read("421113442").splitlines(keepends=True)
assert cases["odd4_delivery421113442"]["sha256"]=="193f4941261fbe4c85799e8590a08d5ac6458180961c4598a870ccd601ec5ec4"
archives=dict(zip("ABC",["4dc94b68f7743462a410c71de5fe1aac1259598fea075d6263887ac6d49e769f","a043e10c5014acf257c9fcfc5417ae642d2a3fd13228ea8714ead57e57e2f01f","78ef8159288f4a02e27cbad1795c37b6f09e4bc0e04cc285268f67db13a86795"]))
for letter,h in archives.items():assert core.sha(core.bank/("Q7-four-"+letter+".zip"))==h
bridges=core.out/"bridges"
bridges.mkdir(exist_ok=True,parents=True)
core.here=bridges
codes=dict(zip(['1','2','3','41','421','4221','4222','4223','42241'],'012456 033455 112446 133445 012447 003456 013446 123444 344456'.split()))
for key,code in codes.items():
    parent=read(key[:-1] or "0")
    target=parent.split('def H'+key[-1]+' : Prop :=\n')[1].split('\ndef H')[0].split('\nset_option')[0].strip()
    assert target.endswith("→ False")
    name=parent.split("namespace ")[1].splitlines()[0]+".H"+key[-1]
    header="import Std\ndef "+name+" : Prop :=\n"+target+"\n"
    ports=str(list(map(int,re.search(r'↔ w ∈ \(\[([0-9,]+)\]',target)[1].split(','))))
    zkey="Q7-"+code+".zip"
    def arc():
        for f in core.bank.glob('Q7-four-?.zip'):
            with zipfile.ZipFile(f) as archive:
                if zkey in archive.namelist():return zipfile.ZipFile(io.BytesIO(archive.read(zkey)))
    with arc() as z:
        def source(kind):
            lines=z.read('Z'+code+kind+'.lean').decode().splitlines(keepends=True)
            return ''.join(line for line in lines if not line.startswith(('import ','#print ')))
        def section(i,j):
            return ''.join(tmp[i:j]).replace('012447',code).replace('[0, 34, 36, 56]',ports)
        body=source("Geometry")+section(148,429)+source("Logic")+source("Roots")+source("Rules")+section(812,1127)+source("Model").replace("open SnakeCut SnakeOneCrossing SnakePairPacking ", "open ")+source("Link")+section(1449,1491)
        ref=(here/'Bridge4222.lean').read_text()
        end=ref[ref.rindex('\nopen Q7.Orbit013446'):].replace('013446',code).replace(ref.split('def ')[1].split(' : Prop')[0],name)
        src=header+body+end
        dest=bridges/('Bridge'+key+'.lean')
        dest.write_text(src)
        if key.startswith('422'):
            assert src==(here/dest.name).read_text(),key
        else:
            core.pins[key]=hashlib.sha256(lzma.decompress(z.read('p.lrat.xz'))).hexdigest()
            core.cases[key]=dict(code=code,goal=int(z.read('trim.log').splitlines()[1].split()[1]),roots=len(z.read('root_ids').splitlines()),manifest=hashlib.sha256(z.read('PARTS.sha256')).hexdigest())
for key in args:core.convert(key)

