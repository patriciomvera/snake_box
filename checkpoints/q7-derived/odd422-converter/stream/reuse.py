"""Factor the archived declaration bodies once per genuine unsealed group."""
from pathlib import Path
import re
GROUPS={'42222','42223','42224','42233','42234'}
def extract(s):
    def segment(start,end):
        assert s.count(start)==1 and s.count(end)==1
        return s[s.index(start):s.index(end)]
    return segment('private theorem partition (','def columns '),segment('theorem lsb_pow2 (','def evenMask ')
def factor(group,key,s,proof):
    if group not in GROUPS or (key!=group and not proof):return s
    common=extract((Path(group)/'tmpl').read_text())
    if proof:
        assert key!=group and extract(s)==common
        for part in common:
            assert s.count(part)==1
            s=s.replace(part,'')
        return s
    assert key==group and s.count('def H') in (2,3,4)
    # Identical theorem names remain in the original namespaces and are visible
    # transitively through the sole parent import. Export only these proofs.
    orbit='Q7.Orbit'+('013446' if group.startswith('4222') else '123444')
    geo=common[0].replace('private theorem ','theorem ')
    assert geo.count('theorem ')==2 and common[1].count('theorem ')==1
    suffix='\nnamespace '+orbit+'\n'+geo+'end '+orbit+'\nnamespace ReplayFast\n'+common[1]+'end ReplayFast\n'
    assert not re.search(r'(?m)^\s*(def|abbrev|structure|instance|class|inductive)\b',suffix)
    return s+suffix

