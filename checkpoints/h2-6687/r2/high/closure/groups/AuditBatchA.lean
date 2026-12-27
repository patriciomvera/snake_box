module
public import BatchBase
import BatchA

public theorem verified1231 : Chunks.done [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] := port1231
#print axioms verified1231
public theorem verified1221 : Chunks.done [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] := port1221
#print axioms verified1221
public theorem verified127 : Chunks.done [0, 12, 48, 7] [11, 19, 20] := port127
#print axioms verified127
public theorem verified409 : Chunks.done [0, 40, 48, 9] [17, 24] := port409
#print axioms verified409
