from pack_c7 import PACKED,emit,parse_words
import re,hashlib
def packed(s):
    matches=list(re.finditer(r'(?m)^private def p\d+ : Prog := (.+)$',s))
    assert len(matches)==1 and s.count('end ReplayFast')==1
    m=matches[0]
    words=parse_words(m[1])
    expr,count=emit(words,6)
    assert count>0
    out=s[:m.start(1)]+expr+s[m.end(1):]
    out=out.replace('end ReplayFast',PACKED+'\nend ReplayFast')
    out=out.replace('set_option maxRecDepth 65536 in','set_option maxRecDepth 524288 in').replace('set_option maxHeartbeats 400000000 in','set_option maxHeartbeats 2000000000 in')
    assert out.split('theorem OMA.solution :')[1]==s.split('theorem OMA.solution :')[1]
    return out,hashlib.sha256(b''.join(w.to_bytes(8,'little') for w in words)).hexdigest()

