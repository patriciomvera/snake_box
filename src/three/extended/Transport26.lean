import ExtDonor0
import ExtDonor1
import ExtDonor2
import ExtDonor3
import ExtDonor4
import ExtDonor5
import ExtDonor6
import ExtDonor7
import ExtDonor8
import ExtDonor9
import ExtDonor10
import ExtDonor11
import ExtDonor12
import ExtDonor13
import ExtDonor14
import ExtDonor15
import ExtendRule
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Affine
set_option maxRecDepth 40000
set_option maxHeartbeats 200000000
def Closed (m : Nat) := ∀ {s x y z}, Marked 26 s m x y z → LightExcluded 0 22 m x y z
def Bank (ms : List Nat) := ∀ m ∈ ms, Closed m
theorem add {m ms} (h : Closed m) (hs : Bank ms) : Bank (m::ms) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|h'
  · exact h
  · exact hs v h'
theorem empty : Bank [] := by simp [Bank]
theorem transport {m d t : Nat} {p : Moves}
    (h : valid [d] (m,d,t,p) = true) (don : Closed d) : Closed m := by
  intro s x y z mark
  refine useAny h ?_ mark
  intro n hn u v w h'
  rw [List.mem_singleton.mp hn] at h' ⊢
  exact don h'
theorem out0 : Closed 6416268772469163147 := (fun h => donor0 h)
theorem out1 : Closed 9917834937763153035 := (fun h => donor1 h)
theorem out2 : Closed 10638799968620798411 := transport (d:=14494073920542782603) (t:=1) (p:=[(2, 3), (1, 2), (0, 1)]) (by decide +kernel) (fun h => donor14 h)
theorem out3 : Closed 11640446539105882251 := (fun h => donor2 h)
theorem out4 : Closed 11640447621437640843 := (fun h => donor3 h)
theorem out5 : Closed 11640448600690184331 := (fun h => donor4 h)
theorem out6 : Closed 13878729782008795275 := transport (d:=9917834937763153035) (t:=34) (p:=[(2, 3), (0, 2)]) (by decide +kernel) (fun h => donor1 h)
theorem out7 : Closed 13878729919447748747 := (fun h => donor5 h)
theorem out8 : Closed 13878737478590189707 := transport (d:=11640448600690184331) (t:=36) (p:=[(2, 3), (1, 2), (0, 1)]) (by decide +kernel) (fun h => donor4 h)
theorem out9 : Closed 13878737616029143179 := (fun h => donor6 h)
theorem out10 : Closed 13882094425029526667 := (fun h => donor7 h)
theorem out11 : Closed 13882128509889987723 := transport (d:=13878729919447748747) (t:=45) (p:=[(1, 2), (0, 2)]) (by decide +kernel) (fun h => donor5 h)
theorem out12 : Closed 13946279652714926219 := transport (d:=6416268772469163147) (t:=34) (p:=[(0, 2)]) (by decide +kernel) (fun h => donor0 h)
theorem out13 : Closed 13946279652851238027 := transport (d:=13878737616029143179) (t:=22) (p:=[(1, 3), (0, 2)]) (by decide +kernel) (fun h => donor6 h)
theorem out14 : Closed 13946279652985193611 := transport (d:=11640448600690184331) (t:=25) (p:=[(2, 3), (0, 1)]) (by decide +kernel) (fun h => donor4 h)
theorem out15 : Closed 13946279653117576331 := transport (d:=13878729919447748747) (t:=62) (p:=[(1, 3)]) (by decide +kernel) (fun h => donor5 h)
theorem out16 : Closed 13946279653250748555 := (fun h => donor8 h)
theorem out17 : Closed 13946279653251531915 := transport (d:=9917834937763153035) (t:=25) (p:=[(2, 3), (1, 2), (0, 2)]) (by decide +kernel) (fun h => donor1 h)
theorem out18 : Closed 13946281851738181771 := (fun h => donor9 h)
theorem out19 : Closed 13946281852274004107 := transport (d:=6416268772469163147) (t:=25) (p:=[(1, 3), (0, 2)]) (by decide +kernel) (fun h => donor0 h)
theorem out20 : Closed 13946323616000159883 := (fun h => donor10 h)
theorem out21 : Closed 13953571614366942347 := (fun h => donor11 h)
theorem out22 : Closed 14059829242421604555 := (fun h => donor12 h)
theorem out23 : Closed 14059830324736848075 := (fun h => donor13 h)
theorem out24 : Closed 14095156551022047435 := transport (d:=14059830324736848075) (t:=37) (p:=[(2, 5), (1, 4)]) (by decide +kernel) (fun h => donor13 h)
theorem out25 : Closed 14486711608135697547 := transport (d:=13878729919447748747) (t:=22) (p:=[(1, 3), (0, 2)]) (by decide +kernel) (fun h => donor5 h)
theorem out26 : Closed 14486711608402035851 := transport (d:=13882094425029526667) (t:=22) (p:=[(2, 3), (1, 3), (0, 1)]) (by decide +kernel) (fun h => donor7 h)
theorem out27 : Closed 14493440619564024971 := transport (d:=13953571614366942347) (t:=22) (p:=[(2, 3), (1, 3), (0, 1)]) (by decide +kernel) (fun h => donor11 h)
theorem out28 : Closed 14494073920542782603 := (fun h => donor14 h)
theorem out29 : Closed 15064016785503208587 := transport (d:=11640447621437640843) (t:=25) (p:=[(2, 3), (0, 1)]) (by decide +kernel) (fun h => donor3 h)
theorem out30 : Closed 15097520004313171083 := transport (d:=6416268772469163147) (t:=62) (p:=[(2, 3), (1, 2), (0, 1)]) (by decide +kernel) (fun h => donor0 h)
theorem out31 : Closed 15098919682481374347 := transport (d:=11640448600690184331) (t:=56) (p:=[(2, 3), (1, 3), (0, 3)]) (by decide +kernel) (fun h => donor4 h)
theorem out32 : Closed 15098919682615329931 := transport (d:=11640446539105882251) (t:=25) (p:=[(2, 3), (0, 1)]) (by decide +kernel) (fun h => donor2 h)
theorem out33 : Closed 15099456244289684619 := (fun h => donor15 h)
theorem out34 : Closed 15099490329150145675 := transport (d:=13946281851738181771) (t:=25) (p:=[(2, 3), (0, 1)]) (by decide +kernel) (fun h => donor9 h)
theorem out35 : Closed 15566457315395683467 := transport (d:=13946323616000159883) (t:=25) (p:=[(2, 3), (0, 1)]) (by decide +kernel) (fun h => donor10 h)
theorem out36 : Closed 15637389009510253707 := transport (d:=13946279653250748555) (t:=22) (p:=[(1, 3), (0, 2)]) (by decide +kernel) (fun h => donor8 h)
theorem out37 : Closed 15639351637765833867 := transport (d:=9917834937763153035) (t:=56) (p:=[(1, 3), (0, 3)]) (by decide +kernel) (fun h => donor1 h)
theorem out38 : Closed 16216096063932911755 := transport (d:=15099456244289684619) (t:=22) (p:=[(2, 3), (0, 1)]) (by decide +kernel) (fun h => donor15 h)
theorem checkedBank : Bank restored :=
  add out0 (add out1 (add out2 (add out3 (add out4 (add out5 (add out6 (add out7 (add out8 (add out9 (add out10 (add out11 (add out12 (add out13 (add out14 (add out15 (add out16 (add out17 (add out18 (add out19 (add out20 (add out21 (add out22 (add out23 (add out24 (add out25 (add out26 (add out27 (add out28 (add out29 (add out30 (add out31 (add out32 (add out33 (add out34 (add out35 (add out36 (add out37 (add out38 (empty)))))))))))))))))))))))))))))))))))))))
#print axioms checkedBank
end Q7Extend
