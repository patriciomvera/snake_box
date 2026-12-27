"""Read exact immutable private compact graph with verification of all hashes."""
from pathlib import Path
from array import array
import hashlib,json,sys

def sha(p):
    with open(p,"rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()

class G:
    def __init__(self,group):
        assert __debug__ and sys.byteorder=="little" and array("I").itemsize==4
        d=Path(group+"-compact");self.group=group
        a=json.loads((d/"meta.json").read_text())
        assert a["group"]==group
        for f,h in a["sha256"].items():assert sha(d/f)==h,(d,f)
        self.base=a["base"];self.n=a["nodes"];self.goal=a["goal"]
        self.A,self.B,self.K=(array("I") for _ in range(3))
        for vec,name in ((self.A,"left"),(self.B,"right"),(self.K,"pivot")):
            with (d/name).open("rb") as f:vec.fromfile(f,self.n)
        self.roots=dict(tuple(map(int,line.split())) for line in (d/"reconstructed_root_ids.txt").read_text().splitlines())
        assert len(self.roots)==a["root_count"]
