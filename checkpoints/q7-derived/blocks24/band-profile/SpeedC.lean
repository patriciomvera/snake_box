import Test32
import BandC
def runB (e : Dispatch3.Row) := FastBand.band 7 9 e.2 15 e.1.1.x e.1.1.free e.1.1.selected e.1.2
open Dispatch3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000000 in
theorem probe347 : runB e347 = true := by decide +kernel
#print axioms probe347
set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000000 in
theorem probe330 : runB e330 = true := by decide +kernel
#print axioms probe330
set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000000 in
theorem probe300 : runB e300 = true := by decide +kernel
#print axioms probe300
set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000000 in
theorem probe250 : runB e250 = true := by decide +kernel
#print axioms probe250
set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000000 in
theorem probe200 : runB e200 = true := by decide +kernel
#print axioms probe200
set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000000 in
theorem probe150 : runB e150 = true := by decide +kernel
#print axioms probe150
set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000000 in
theorem probe100 : runB e100 = true := by decide +kernel
#print axioms probe100
set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000000 in
theorem probe50 : runB e50 = true := by decide +kernel
#print axioms probe50
set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000000 in
theorem probe0 : runB e0 = true := by decide +kernel
#print axioms probe0
