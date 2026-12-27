"""Convert one registered 422 group in a fresh private directory with Q7-four-?.zip.
Supply its digits as argument two. --audit verifies all source-to-DAG associations.
Argument: local snake_box checkout at 877937c839bd3412561f77691e7b629f8b107a85. Python 3.11+.
Keep generated files private except authorized Lean candidates and public hashes.
"""
import re,sys,hashlib
from pathlib import Path
assert __debug__ and not Path('stage').exists() and not Path('out').exists()
repo=Path(sys.argv[1])
def source(rel,sha):
 b=(repo/'checkpoints/q7-terminal'/rel).read_bytes()
 assert hashlib.sha256(b).hexdigest()==sha
 return b.decode()
s=source('proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.lean','88ce9627875b79a3dca8aa6a9ce31472eda04254999528a7343a307cc6cc5ede')
Path('tmpl').write_text(s[s.index('namespace Q7'):s.index('private def s2749050')].rsplit('\n',2)[0]+'\n@@\n'+s[s.index('theorem endpointIff'):s.index('theorem OMA.solution')])
parents={"4221":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1","file":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.lean","sha256":"138e7d65c3471ae4a1eab1e96e2820ada55e002db0cf39d3d6604cc29777b292","inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean"],"subgoals":3},"4222":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2","file":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.lean","sha256":"7611fc7af036d51a7d8a83689697960100355f9330404bdf3deecfbb62375f7c","inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean"],"subgoals":4},"4223":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3","file":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.lean","sha256":"aecc3dacb8255d05a9643c4140e0ac307cd417681fb8fca2d29536fe4b5d814f","inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean"],"subgoals":4},"42212":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2","file":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean","sha256":"4e1d770d46c90b260efefc9376b72a5f1dc40792b395b6effd206f636b3c29ad","inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.lean"],"subgoals":4},"42241":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1","file":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.lean","sha256":"e3e1b1546c273349463f0bf17c40d9529643cbf2f71c3bbb7d41e1d11e931e1b","inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.lean"],"subgoals":4}}
group=sys.argv[2]
assert group not in ('42221','422124'), 'Use convert.py for the two published trees'
audit=group=='--audit'
bridges={}
def parent_text(gr):
 doc=parents[gr[:-1]]
 s=source(doc['file'],doc['sha256'])
 typ=re.split(r'(?m)^(?:def H|section|theorem)',s.split('def H'+gr[-1]+' : Prop :=\n')[1])[0].strip()
 return s.split('namespace ')[1].splitlines()[0],typ
def geometry(g):return '4221' if g.startswith('4221') else g[:-1]
def rule_text(k):
 bridge=(repo/f'checkpoints/q7-derived/delivery17/portable/Bridge{k}.lean').read_text()
 assert hashlib.sha256(bridge.encode()).hexdigest()==dict(zip(('4221','4222','4223','42241'),('f3538b96cb97fecf333f7ef8361bb3095e3c4bd15220dc143511a36963f94330','870eb88cc10a71878265dad7bd18fdde8a68ed54e1c4612129fb0172a8e72bb7','d2fe62942b028d4fb3326414c1016824c62a211439ee5272e1b45d059c0975df','8b9af9fea6005d03b04ecdad1b9f80e080f25e94220c3aecea68b5ee43879ea8')))[k]
 bridges[k]=bridge
 return re.findall(r'\(m\.\w+.*?\(by decide\)\)',bridge)
"""Reconstruct ugraph.py's ordered DAG using disk-backed masks and exact comparisons."""
from array import array
from pathlib import Path
from tempfile import TemporaryFile
from mmap import mmap
import hashlib


def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def mask(lits):
    return sum(1 << (2*abs(x)+(x < 0)) for x in set(lits))


class Masks:
    def __init__(self, n, width, scratch):
        self.width = width
        self.data=mmap(-1,n*width)
        self.n=0

    def __getitem__(self, i):
        assert 0 <= i < self.n
        return int.from_bytes(self.data[i*self.width:(i+1)*self.width], "little")

    def __setitem__(self, i, m):
        assert 0 <= i < self.n
        self.data[i*self.width:(i+1)*self.width] = m.to_bytes(self.width, "little")

    def append(self, m):
        self.n += 1
        self[self.n-1] = m

    def close(self):
        self.data.close()
        self.file.close()


def graph(p, scratch):
    with (p/"p.cnf").open() as f:
        _, _, variables, count = next(f).split()
        variables = int(variables)
        base = [0] + [mask(map(int, row.split()[:-1])) for row in f]
        assert len(base) == int(count)+1
    log = (p/"trim.log").read_text().splitlines()
    expected = int(log[1].split()[1])
    ids, offsets, refs = array("I"), array("I", [0]), array("I")
    targets = []
    with (p/"p.lrat").open("rb") as f:
        for row in f:
            fields = row.split()
            if fields[1] == b"d":
                continue
            h = fields.index(b"0")
            ids.append(int(fields[0]))
            targets.append(mask(map(int, fields[1:h])))
            refs.extend(map(int, fields[h+1:-1]))
            offsets.append(len(refs))
    use = {ids[-1]}
    for j in reversed(range(len(ids))):
        if ids[j] in use:
            use.update(refs[offsets[j]:offsets[j+1]])
    print(p.name, "reachable LRAT", len(use), flush=True)
    masks = Masks(expected+1, (variables*2+9)//8, scratch)
    A, B, K = (array("I", [0])*len(base) for _ in range(3))
    slots = (expected*2).bit_length()
    cache = array("Q", [0]) * (1 << slots)
    def locate(m):
        # Fold the high bits too. Hash hits always compare the complete clause.
        key = hash(m.to_bytes(masks.width, "little")) & ((1 << 64)-1)
        tag = key >> 32
        h = key & (len(cache)-1)
        while (word := cache[h]):
            i = word & 0xffffffff
            if word >> 32 == tag and masks[i] == m:
                return h, tag, i
            h = (h+1) & (len(cache)-1)
        return h, tag, 0
    for i, m in enumerate(base):
        masks.append(m)
        if i:
            h, tag, _ = locate(m)
            cache[h] = (tag << 32) | i
    out = dict(enumerate(range(len(base))))
    even = sum(1 << (2*i) for i in range(variables+1))
    for j, target in enumerate(targets):
        if ids[j] not in use:
            continue
        stack, ass = [], target
        for r in refs[offsets[j]:offsets[j+1]]:
            idx = out[r]
            u = masks[idx]
            v = u & ~ass
            if not v:
                break
            assert v.bit_count() == 1
            q = v << 1 if v & even else v >> 1
            if not q & ass:
                stack.append((idx, v, q))
                ass |= q
        else:
            raise ValueError(ids[j])
        for b, v, q in reversed(stack):
            if not q & u:
                continue
            u = (u ^ q) | (masks[b] ^ v)
            h, tag, old = locate(u)
            if old:
                idx = old
                continue
            a, b = (idx, b) if q & even else (b, idx)
            idx = len(A)
            masks.append(u)
            cache[h] = (tag << 32) | idx
            A.append(a)
            B.append(b)
            K.append((v.bit_length()-1)//2)
        assert not u & ~target
        out[ids[j]] = idx
    goal = out[ids[-1]]
    assert goal == expected == len(A)-1 and masks[goal] == 0
    vis = bytearray(len(A))
    vis[goal] = 1
    for i in reversed(range(len(base), len(A))):
        if vis[i]:
            vis[A[i]] = vis[B[i]] = 1
    roots = [(i, m) for i, m in enumerate(base) if vis[i]]
    assert dict(roots) == dict(tuple(map(int, row.split())) for row in (p/"root_ids").read_text().splitlines())
    print(p.name, "matched", goal, len(roots), flush=True)
    return base, masks, A, B, K, vis, goal, roots

import zipfile,io,lzma,json
class File:
 def __init__(self,b):self.b=b
 def open(self,m='r'):return io.BytesIO(self.b) if m=='rb' else io.StringIO(self.read_text())
 def read_text(self):return self.b.decode()
class Bank:
 def __init__(self,code):
    self.name=code
    for path in Path('.').glob('Q7-four-?.zip'):
        z=zipfile.ZipFile(path)
        if 'Q7-'+code+'.zip' in z.namelist():break
    self.z=zipfile.ZipFile(io.BytesIO(z.read('Q7-'+code+'.zip')))
    for line in self.z.read('SOURCE.sha256').decode().splitlines():
        h,n=line.split()
        assert hashlib.sha256(self.z.read(n)).hexdigest()==h
 def __truediv__(self,n):
    if n=='p.lrat':
        b=lzma.decompress(self.z.read(n+'.xz'))
        assert hashlib.sha256(b).hexdigest()==pins[k]
        return File(b)
    return File(self.z.read(n))
pins = dict(zip(("4221","4222","4223","42241"),(
"51d3350bd8d26f72759d1fa770d55cfc7004e53912cfaafcbdcbb48259c79be9",
"ca9dfd431d26c0df915a1cd862bd7cd6b8e9a9f5ec2a4f935cdc10df41108cc8",
"d13c4ea093b36ee524c68399a9f573894127040d9201d9d6fd9938a87bc03c86",
"6d307dbd6eacfc2730b265f50f9a879a2917334c624e41562b9e4760ebe7e634")))

groups={"42213":[2728372,1011687,118095,1652298,2569906,1562897,2569932,2570404,2614025,2722931,2743190,2756147,2696166,2753347,2755664],"42221":[2487486,2486738,2483651,2487030,2486847,2455115,2487121,2486550,2486949,2487442,2485730,1007347,2485119],"42222":[2486687,2487349,2483341,2481350,2486802,2478455,2481345,2442044,2320383,2457262,2484979,2465526,2478536,2488222,4469,2482635,2486088,1307667,2478099],"42223":[2305115,2305171,2478501,2486756,2039369,2478410,2478041,2478605,2478207,2478404,2481207,2478301,2478463,2478061,2478316,2478386,1453878,1936020,1955895,1955897,2478315,2481078,2487357,2480439,1954949,1955902,2478036],"42224":[2478369,2478469,311016,1846767,1862849,2304743,2305422,2478454,1955888,1955889,2304742,2313460,2478430,2478472,2478101,2478461,2483202,2483620,5785,2304741,2478037,2478043,2478049,2478118,2478241,2478313,2478341,2488261,4363,1724142,2304738,2305139,2478474,2478545,2487531,2304740,2478513,2479498,2480411,2487529,2478130,2488244],"42232":[2478114,2477615,2478446,2477573,2478963,2477881,2339279,2477285,2290576,2163588,2448415,102567,2223706,2476099],"42233":[2366579,862636,2398605,77773,1428599,2223037,2223039,2368193,1691868,2223870,2477037,1691686,2358505,2368195,1866923,1866941,1679250,1866955,1977156,2223612,2398691,1866752,1866759,1866764,1866766,2223141],"42234":[5993,6011,1178880,1759651,1866757,1866773,1866780,1866783,1866827,2223214,4558,2398580,2476683,2398516,5988,2478989,2479021,2479024,2479068,2479071,2479085,4487,4495,4496,1095579,2223028,2223197,2398505,4470,4472,4473,4474,1544203,1866781,2398529,2466246,2474028,2458784,2458786,2471395,2471401,2474030,2474032,2477949,2479042,2479043,2438095,2471399],"422124":[2751150,2752537,2755179,2733714,2753350,2592824,2743185,2732124,2566788,2570120,2570541,1399936,2570235,2570154,2081034],"422411":[2570587,2577907,2570547,2577867,2577452,2570649,2570496,2577385,2575633,2577751],"422412":[2573316,2577720,2570532,2570095,2570698,2574515,2571230,1909557,1908857,1992542,2242484,2577990,2570493,2577047,1274280,2570515,1428847,1674421,2577753],"422413":[358421,358954,2577946,2232576,1213538,2569751,2570234,2241822,2575463,17847,1908709,306125,1380845,2404417,630692,10098,2189386,2404526,438288,1283625,1603218,1914643,1945033,1951305,2317137,2404612,1995364],"422414":[2241669,2404288,106612,2568399,1674340,2241589,4497,2404676,2577396,4286,4322,8501,8505,2577939,4305,2577941,2404124,2457770,2546965,2568065,2577749,2577962,2577968,4359,4360,4361,8453,8454,8455,2242575,2404126,2521677,2577758,4181,4184,4186,8452,1314898,2404127,2404131,2577928,2577936,2577937,2577938,2577053,2577757,2578004]}
cases={
  "4221": {
    "parent": "45fd8a1fee36117adc4984cc5316cee7c33fbfa17b307da5847c8888263821e2",
    "target": "8ce26c0f7f0eadee7b65022cfd95e9efdf75d263a2af0130b7e3996091ea8cbe",
    "chars": 561,
    "code": "003456",
    "ports": [
      0,
      20,
      36,
      56
    ],
    "link": "afc08d3d8e664ff50db7eed841ecdee806862be7434fd0889609a9c04a73afb7",
    "goal": 2756188,
    "roots": 2857,
    "blocks": 35,
    "manifest": "9cf6f0060b9d2e3e6263738ba3504b00b09f962d6ee91e94a046a13134a75bfe"
  },
  "4222": {
    "parent": "45fd8a1fee36117adc4984cc5316cee7c33fbfa17b307da5847c8888263821e2",
    "target": "a33339affda750c0b6e62e0d89ed1b0652c1f1dc76ede00e01f1e5adb8662761",
    "chars": 560,
    "code": "013446",
    "ports": [
      0,
      6,
      36,
      56
    ],
    "link": "c9ce909b9fb113c4ceb6efa449f397452b89d285cbc3a4e930762113c00e81c4",
    "goal": 2488311,
    "roots": 2827,
    "blocks": 31,
    "manifest": "80adfbd0f828c5034d2c8a3c13ed75718b93d0ce803cb1835f2542c530ac62d4"
  },
  "4223": {
    "parent": "45fd8a1fee36117adc4984cc5316cee7c33fbfa17b307da5847c8888263821e2",
    "target": "2f232792eda2bc360acaee1a79641f72b757fafe2999ee320b3963f9a59c0587",
    "chars": 559,
    "code": "123444",
    "ports": [
      0,
      5,
      6,
      56
    ],
    "link": "1659707e6bc3bc0a0643e80d0ad6ad468677e5491660b50c830e73a1a26b0d2a",
    "goal": 2479088,
    "roots": 2792,
    "blocks": 31,
    "manifest": "a83dbc5087b813e68c836116f450e24baa5572807fa9d65a31fc5773f91d4eea"
  },
  "42241": {
    "parent": "bdb95dd0768be48bf61498bbf440d0493a689641d40f1321c514ae2ee189b67b",
    "target": "21f09c8666cb924891cab5c370ea9f278b06b6f674f3f6d8f20461feda3755bc",
    "chars": 561,
    "code": "344456",
    "ports": [
      0,
      17,
      33,
      62
    ],
    "link": "ac973a3145ddf2d2f5dfc81adcf7bb1a8c397f8fd2549897ae168db4d14d441f",
    "goal": 2578012,
    "roots": 2738,
    "blocks": 33,
    "manifest": "04d5a05818279148070c406b09d0e3a5f0025083c359da00f6b7e32334dd86ee"
  },
  "42242": {
    "parent": "bdb95dd0768be48bf61498bbf440d0493a689641d40f1321c514ae2ee189b67b",
    "target": "cbd381d89f1fb48e2fd75c1de00c6466bd8f47e0af487403b725f09cdbdbb545",
    "chars": 1185
  }
}

def run(k):
 p=Bank(cases[k]['code'])
 base,m,A,B,K,vis,goal,roots=graph(p,None)
 E=sum(1<<(2*i) for i in range(220))
 def flip(a):return ((a&E)<<1)|((a>>1)&E)
 import collections
 def restrict(a,t,old=None):
    u={}
    def reduce(i,r):
        v=r&~a
        e='Z'+str(i)
        for j in bits(r^v):
            h=j//2
            e=f'(R {e} u{h} {h})' if j%2==0 else f'(R u{h} {e} {h})'
        return e
    while True:
        b=a
        for i,r in roots:
            v=r&~a
            if not v:return {},{},(reduce(i,r),u),None
            if v.bit_count()==1 and not a&flip(v):
                u[(v.bit_length()-1)//2]=reduce(i,r)
                a|=flip(v)
        if a==b:break
    tasks={t};order=[]
    for i in (reversed(old) if old is not None else range(t,len(base)-1,-1)):
        if i not in tasks:continue
        x,y,p=old[i] if old is not None else (A[i],B[i],K[i])
        n=2*p
        if not a>>(n+1)&1:tasks.add(x)
        if not a>>n&1:tasks.add(y)
        order.append((i,x,y,p))
    D={i:(i,r&~a) for i,r in roots}
    edges={}
    tbl={}
    for i,L,R,p in reversed(order):
        n=2*p
        if a>>n&1:D[i]=D[L];continue
        if a>>(n+1)&1:D[i]=D[R];continue
        x,v=D[L];y,w=D[R]
        if not v>>n&1:D[i]=(x,v);continue
        if not w>>(n+1)&1:D[i]=(y,w);continue
        r=(v^(1<<n))|(w^(2<<n))
        if r not in tbl:tbl[r]=i;edges[i]=(x,y,p)
        D[i]=(tbl[r],r)
        if not r:break
    z,r=D[i]
    assert not r
    used=set();q=[z]
    while q:
        w=q.pop()
        if w in used:continue
        used.add(w)
        if w in edges:q.extend(edges[w][:2])
    return {i:e for i,e in edges.items() if i in used},{i:(r&~a,reduce(i,r)) for i,r in roots if i in used},(z,u),D
 def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x-=b
 import re,heapq
 out=Path('out');out.mkdir(exist_ok=True)

 rules=rule_text(k)
 assert len(rules)==len(roots)
 assert sorted(i for i,r in roots)==[int(s.split()[0]) for s in (p/'root_ids').read_text().splitlines()]
 code=cases[k]['code']
 names=dict(zip((i for i,r in roots),rules))
 tmpl=Path('tmpl').read_text().rstrip()+'\n'
 tmpl=tmpl.replace('003456',code).replace('0, 0, 3, 4, 5, 6',', '.join(code))
 ports=dict(zip(('20','36','56'),cases[k]['ports'][1:]))
 tmpl=re.sub(r'\b(20|36|56)\b',lambda q:str(ports[q[1]]),tmpl)
 assert all(line in bridges[k] or line.startswith('set_option') for line in tmpl.split('open Q7.Orbit'+code+' Cert')[0].splitlines())
 def clause(a):return '('+''.join(('¬' if b%2==0 else '')+f'f {b//2} → ' for b in bits(a))+'False)'
 for g,row in groups.items():
    if geometry(g)!=k:continue
    ns,typ=parent_text(g)
    pre,tail=typ.rsplit('\n ',1)
    assert ' ∧ '.join(clause(m[t]) for t in row)==tail,(g,tail[:40])
    assert all(vis[t] for t in row)
    report[g]=dict(geometry=code,target=ns+'.H'+g[-1],body_sha256=hashlib.sha256(typ.encode()).hexdigest(),ids=row,source=parents[g[:-1]]['sha256'],lrat=pins[k])
    print('matched',g,len(row),flush=True)
 if audit:return
 ns,typ=parent_text(group)
 pre,tail=typ.rsplit('\n ',1)
 def terminal(name,a,edges,src,z,u):
    imports='import OMAReductions.'+name[4:].rsplit('.',1)[0]+'\nimport Mathlib\n'
    body=['  intro z inj adj a b c d e len hb hc hd sh he','  have ord : Good z := ⟨inj,adj⟩','  have witness := physicalSet len ord sh hb hc hd he','  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2','  have m := witness.model cut','  let f := assign z','  dsimp only']
    req=' '.join(v for r,v in src.values()) if edges else z
    need=set(map(int,re.findall(r'u(\d+)',req)))
    for i,e in reversed(u.items()):
        if i in need:need.update(map(int,re.findall(r'u(\d+)',e)))
    req+=' '+' '.join(e for i,e in u.items() if i in need)
    for i in sorted(set(map(int,re.findall(r'Z(\d+)',req)))):
        body.append(f'  have Z{i} := {names[i]}')
    body.append('  intro '+' '.join('h'+str(b//2) for b in bits(a)))
    for b in bits(a):
        i=b//2
        if i not in need:continue
        assert 1<=i<=192
        cell=f'(cell (p:=z) (x:={(i-1)%64}) (s:={(i-1)//64}) (by decide) (by decide))' if i<=128 else f'(endpointIff z {i-129} (by decide))'
        term=f'posOk (f:=f) (i:={i}) ({cell}.mpr h{i})' if b%2 else f'negOk (f:=f) (i:={i}) (fun eq => h{i} ({cell}.mp eq))'
        body.append(f'  have u{i} := {term}')
    for i,e in u.items():
        if i in need:body.append(f'  have u{i} := {e}')
    defs=''
    if not edges:body.append(f'  exact Cert{code}.empty f {z}')
    else:
        slots={i:j for j,i in enumerate(src)}
        count=collections.Counter(v for x,y,p in edges.values() for v in (x,y))
        free=[];cap=len(src);tokens=[];val={i:r for i,(r,e) in src.items()}
        acc=None
        for i,(x,y,p) in edges.items():
            l,r=val[x],val[y];n=2*p
            assert l>>n&1 and r>>(n+1)&1
            assert (l&(r>>1)&E)==1<<n and not (r&(l>>1)&E)
            val[i]=(l^(1<<n))|(r^(2<<n))
            if acc==y:x,y=y,x
            if acc!=x:tokens.append(4*slots[x]+1)
            tokens.append(4*slots[y]+2)
            for v in (x,y):
                count[v]-=1
                if not count[v]:heapq.heappush(free,slots[v])
            if not free:free.append(cap);cap+=1
            slots[i]=heapq.heappop(free)
            if i!=z:tokens.append(4*slots[i]+3)
            acc=i
        assert acc==z and val[z]==0 and cap<=8192
        depth=((cap-1).bit_length()+1)//2
        def tree(v):
            if len(v)==1:
                r,e=v[0]
                assert r and r.bit_count()<=64
                return '(lf '+str(sum(b<<(13*j) for j,b in enumerate(bits(r))))+')',e
            q=list(zip(*(tree(v[i::4] or v[:1]) for i in range(4))))
            return '(node '+' '.join(q[0])+')','⟨'+','.join(q[1])+'⟩'
        store,good=tree(list(src.values()))
        tokens.extend([0]*(-len(tokens)%16))
        words=[hex(sum(tokens[i+j]<<(15*j) for j in range(4))) for i in range(0,len(tokens),4)]
        prog=['(w '+' '.join(words[i:i+4])+')' for i in range(0,len(words),4)]
        while len(prog)>1:prog=[f'(q {prog[j]} {prog[j+1]})' if j+1<len(prog) else prog[j] for j in range(0,len(prog),2)]
        defs=f'''set_option maxRecDepth 65536 in
private def s{z} : Store4 := {store}
set_option maxRecDepth 65536 in
private def p{z} : Prog := {prog[0]}
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok{z} : (runProg {depth} (evenMask 217) (s{z},get4 s{z} 0) p{z}).2 = 0 := by rfl'''
        body.extend([f'  have good : Claims4 f s{z} := {good}',f'  exact refute (finish_target {depth} 217 (init4 good) p{z} ok{z})'])
    return imports+tmpl.replace('@@',defs)+f'theorem OMA.solution : {name} := by\n'+'\n'.join(body)+'\n'
 meta={}
 def save(key,name,src,cl,ops):
    b=src.encode()
    assert len(b)<=524288
    (out/(key+'.lean')).write_bytes(b)
    meta[key]=[name,len(b),hashlib.sha256(b).hexdigest(),ops,len(cl)]
 def visit(key,name,items):
    cl=' ∧ '.join(clause(a) for t,a,old in items)
    assert len(pre)+2+len(cl)<=2000
    if len(items)==1:
        t,a,old=items[0]
        edges,src,(z,u),D=restrict(a,t,old)
        del D
        cand=terminal(name,a,edges,src,z,u) if len(edges)<26000 else None
        if cand and len(cand.encode())<=524288:
            save(key,name,cand,cl,len(edges))
            return
        p=collections.Counter(e[2] for e in edges.values() if e[2]<=192).most_common(1)[0][0]
        assert not (a>>(2*p)&3)
        children=[];routes={}
        for d in range(2):
            ax=a|(1<<(2*p+d))
            if len(key)<10:
                children.append([(z,ax,edges)])
                routes[d]=(None,len(children))
                continue
            sub,initial,(target,proof),detail=restrict(ax,z,edges)
            del detail
            test=terminal(name,ax,sub,initial,target,proof) if len(sub)<26000 else None
            if test and len(test.encode())+16<=524288:
                children.append([(z,ax,edges)])
                routes[d]=(None,len(children))
            else:
                pivot=collections.Counter(e[2] for e in sub.values() if e[2]<=192).most_common(1)[0][0]
                assert not ax>>(2*pivot)&3
                children.extend([[(target,ax|(1<<(2*pivot+q)),sub)] for q in range(2)])
                routes[d]=(pivot,len(children)-1)
    else:
        n=min(4,len(items))
        children=[items[i*len(items)//n:(i+1)*len(items)//n] for i in range(n)]
    mod=name.replace('.H','_H')+'_R1'
    s='import OMAReductions.'+name[4:].rsplit('.',1)[0]+'\nimport Mathlib\nnamespace '+mod+'\n'
    for j,child in enumerate(children,1):
        s+=f'def H{j} : Prop :=\n'+pre+'\n '+' ∧ '.join(clause(a) for t,a,old in child)+'\n'
    s+='section\nset_option maxHeartbeats 8000000 in\ntheorem main : '+''.join('H'+str(i+1)+' → ' for i in range(len(children)))+name+' := by\n  intro '+''.join('g'+str(i+1)+' ' for i in range(len(children)))+'z inj adj a b c d e len hb hc hd sh he\n'
    args=' z inj adj a b c d e len hb hc hd sh he'
    if len(items)>1:
        ids=[]
        for j,child in enumerate(children,1):
            labels=['v'+str(len(ids)+i) for i in range(len(child))]
            ids+=labels
            s+=('  obtain ⟨'+','.join(labels)+'⟩' if len(labels)>1 else '  have '+labels[0])+f' := g{j}'+args+'\n'
        s+='  exact ⟨'+','.join(ids)+'⟩\n'
    else:
        s+='  '+('let f := '+pre.split('\n let f := ')[1]).replace('\n','\n  ')+'\n'
        s+='  intro '+' '.join('h'+str(b//2) for b in bits(a))+f'\n  by_cases h{p} : f {p}\n'
        def apply(j):
            return f'exact g{j}'+args+' '+' '.join('h'+str(b//2) for b in bits(children[j-1][0][1]))+'\n'
        for d in (1,0):
            pivot,start=routes[d]
            if pivot is None:s+='  · '+apply(start)
            else:s+=f'  · by_cases h{pivot} : f {pivot}\n    · '+apply(start+1)+'    · '+apply(start)
    s+='end\nend '+mod+'\n'
    assert len((mod[4:]+'.olean.private.hash').encode())<=255,(key,mod)
    save(key,name,s,cl,None)
    for j,child in enumerate(children,1):visit(key+str(j),mod+'.H'+str(j),child)
 visit(group,ns+'.H'+group[-1],[(t,m[t],None) for t in groups[group]])
 (out/'manifest.json').write_text(json.dumps(meta,sort_keys=True,indent=1))
 print(len(meta),max(v[1] for v in meta.values()),max(map(len,meta)))
report={}
if audit:
 for k in pins:run(k)
 assert report.keys()==groups.keys()
 Path('targets.json').write_text(json.dumps(report,sort_keys=True,indent=1)+'\n')
 sys.exit(0)
k=geometry(group);run(k)

import json,hashlib,re,sys,subprocess,os
from pathlib import Path
out=Path('out').resolve()
m=json.loads((out/'manifest.json').read_text())
root=parents[group[:-1]]['target']+'.R1'
d={}
for key,(name,n,h,ops,_) in sorted(m.items()):
    target=root+''.join('.H'+x+'.R1' for x in key[len(group)-1:])[:-3]
    assert 'OMA.R_'+target[:-3].replace('.','_')+target[-3:]==name
    path=('proofs/'+target if ops is not None else 'reductions/'+target+'.R1')+'.lean'
    s=(out/(key+'.lean')).read_text()
    assert hashlib.sha256(s.encode()).hexdigest()==h
    if ops is None and 'by_cases hp' in s:
        s=s.replace('  intro h','  dsimp only\n  intro h')
    b=s.encode()
    anc=[d[key[:i]]['sha256'] for i in range(len(group),len(key))]
    d[key]=dict(file=path,target=target,bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),blob=hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest(),resolutions=ops,ancestors=anc)
    file=Path("stage")/path
    file.parent.mkdir(parents=True,exist_ok=True)
    file.write_bytes(b)
    if ops is None:
        hs=re.findall(r'^def H[1-4] : Prop :=\n(.*?)(?=^def H|^section)',s,re.M|re.S)
        assert 2<=len(hs)<=4 and max(map(len,hs))<=2000
        assert [key+str(j+1) for j in range(len(hs))]==sorted(t for t in m if t[:-1]==key)
Path('stage/manifest.json').write_text(json.dumps(d,sort_keys=True,indent=1)+'\n')
print(len(d))

from pathlib import Path
import re,json,hashlib
m=json.loads(Path('stage/manifest.json').read_text())
for k,v in m.items():
 if not v['resolutions'] or k=='4222111':continue
 p=Path('stage')/v['file']
 src=p.read_text()
 orig=re.search(r'(?m)^private def p\d+ : Prog := (.+)$',src)[1]
 ts=[(int(h,16)>>b)&32767 for h in re.findall(r'0x[a-f0-9]+',orig) for b in (0,15,30,45)]
 def decode(ts):
    graph=[];s={};acc=-1
    for t in ts:
        op=t%4; i=t//4
        if op==1:acc=s.get(i,-i-1)
        elif op==2:graph.append((acc,s.get(i,-i-1)));acc=len(graph)
        elif op==3:s[i]=acc
    return graph,acc
 live=set();res=[];a=0
 for t in reversed(ts):
    op=t%4;i=t//4
    if op in (1,2):live.add(i)
    elif op==3:
        a+=1
        if i not in live:continue
        live.remove(i)
    if op:res.append(t)
 res.reverse()
 assert decode(ts)==decode(res)
 print(k,a,sum(t%4==3 for t in res))
 res.extend([0]*(-len(res)%16))
 words=[hex(sum(res[i+j]<<(15*j) for j in range(4))) for i in range(0,len(res),4)]
 prog=['(w '+' '.join(words[i:i+4])+')' for i in range(0,len(words),4)]
 while len(prog)>1:prog=[f'(q {prog[j]} {prog[j+1]})' if j+1<len(prog) else prog[j] for j in range(0,len(prog),2)]
 b=src.replace(orig,prog[0]).encode()
 v.update(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),blob=hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest())
 p.write_bytes(b)
Path('stage/manifest.json').write_text(json.dumps(m,sort_keys=True,indent=1)+'\n')

