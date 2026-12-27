"""Produce a local diagnostic candidate from either exact timed-out input."""
import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
assert 'def segment {n k : Nat}' in text and 'short≤min' in text
text = re.sub(r'\bsegment\b','q7Segment',text)
text = re.sub(r'≤(?=[a-zA-Z])',' ≤ ',text)
text = text.replace('List.getElem?_append_left (by simp),','List.getElem?_append_left (by simp only [List.length_append,List.length_replicate]; omega),')
text = text.replace('0<i.val','0 < i.val')
text = text.replace('  simp [getW,h]','  simp only [getW,dif_pos h,Function.comp_apply]')
assert len(text.encode()) <= 524288
if '--prefix' in sys.argv:
    text = 'import Lean\nimport Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph\nimport Mathlib.Data.Finset.SymmDiff\n' + text.split('\n',2)[2]
    text = text.split('theorem treeSix')[0]+'theorem treeSix'+text.split('theorem treeSix')[1].split('end C3Sat')[0]+'end C3Sat\nend\n#print axioms C3Sat.treeSix\n'
sys.stdout.write(text)
