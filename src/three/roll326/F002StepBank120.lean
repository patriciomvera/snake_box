import Extra452
import Far0254
import Far0239
import Far0255
import Far0252
import Far0253
import Far0257
import Far0389
import Far0419
namespace C24Bank.F002
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem ready15718696519972712651 : Closed 15718696519972712651 := by
  intro r x y z mark
  have a : Bank [5288716007419982987] := add (fun t => C24Far.donor419 t) empty
  have b := transport (images:=[(15718696519972712651,5288716007419982987,10,[(0, 1), (1, 3), (2, 5), (3, 4)])]) a (by decide +kernel)
  exact b 15718696519972712651 (by decide +kernel) mark
end C24Bank.F002
