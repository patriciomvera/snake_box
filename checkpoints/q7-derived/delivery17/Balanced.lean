import Stage
import Pin
import Segment0
import Segment4
import Segment8
import Segment12
import Segment16
import Segment20
import Segment24
import Segment28
import Segment32
import Segment36
import Segment40
import Segment44
import Segment48
import Segment52
import Segment56
import Segment60
open Replay
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
open Replay.Compact
private theorem atom {s : Store} {n i c : Nat} {b : List Nat}
    (h : fits (run n s i (Compact.unpack n i c)) b = true) :
    Verified s [⟨n,i,c,b⟩] (carry s b) :=
  Verified.step (p := ⟨n,i,c,b⟩) h (.nil _)
theorem stagedControl : Higher.Seven.Done [0, 36, 40, 48, 33] [(31, 34)] := by
  apply Q7.VReach.finish rfl (by decide) (by decide)
  intro p d t h ori sub fit
  have ht := Q7.VReach.PackedPin.assemble h ori sub fit
  have tape := (Replay.Compact.join (Replay.Compact.join (Replay.Compact.join (Replay.Compact.join (Replay.Compact.join (Replay.Compact.join (atom ok0) (atom ok1)) (Replay.Compact.join (atom ok2) (atom ok3))) (Replay.Compact.join (atom ok4) (Replay.Compact.join (atom ok5) (atom ok6)))) (Replay.Compact.join (Replay.Compact.join (atom ok7) (Replay.Compact.join (atom ok8) (atom ok9))) (Replay.Compact.join (atom ok10) (Replay.Compact.join (atom ok11) (atom ok12))))) (Replay.Compact.join (Replay.Compact.join (Replay.Compact.join (atom ok13) (Replay.Compact.join (atom ok14) (atom ok15))) (Replay.Compact.join (atom ok16) (Replay.Compact.join (atom ok17) (atom ok18)))) (Replay.Compact.join (Replay.Compact.join (atom ok19) (Replay.Compact.join (atom ok20) (atom ok21))) (Replay.Compact.join (Replay.Compact.join (atom ok22) (atom ok23)) (Replay.Compact.join (Replay.Compact.join (atom ok24) (atom ok25)) (Replay.Compact.join (atom ok26) (atom ok27))))))) (Replay.Compact.join (Replay.Compact.join (Replay.Compact.join (Replay.Compact.join (Replay.Compact.join (atom ok28) (Replay.Compact.join (atom ok29) (atom ok30))) (Replay.Compact.join (Replay.Compact.join (atom ok31) (atom ok32)) (atom ok33))) (Replay.Compact.join (Replay.Compact.join (Replay.Compact.join (atom ok34) (atom ok35)) (atom ok36)) (Replay.Compact.join (atom ok37) (atom ok38)))) (Replay.Compact.join (Replay.Compact.join (Replay.Compact.join (atom ok39) (atom ok40)) (Replay.Compact.join (atom ok41) (atom ok42))) (Replay.Compact.join (atom ok43) (Replay.Compact.join (atom ok44) (atom ok45))))) (Replay.Compact.join (Replay.Compact.join (Replay.Compact.join (Replay.Compact.join (atom ok46) (atom ok47)) (Replay.Compact.join (atom ok48) (atom ok49))) (Replay.Compact.join (atom ok50) (Replay.Compact.join (atom ok51) (atom ok52)))) (Replay.Compact.join (Replay.Compact.join (Replay.Compact.join (atom ok53) (atom ok54)) (Replay.Compact.join (atom ok55) (atom ok56))) (Replay.Compact.join (Replay.Compact.join (atom ok57) (atom ok58)) (Replay.Compact.join (atom ok59) (atom ok60)))))))
  exact refutation tape (i := 31996) (by decide +kernel) ht
#print axioms stagedControl
