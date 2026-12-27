import Count0
import Count1
import Count2
import Count3
import Count4
import Count5
import Count6
import Count7
import Count8
import Count9
import Count10
import Count11
import Count12
import Count13
import Count14
import Count15
import Count16
import Count17
import Count18
import Count19
import Count20
import Count21
import Count22
import Count23
import Count24
import Count25
import Count26
import Count27
import Count28
import Count29
import Count30
import Count31
import Pair25
import Pair47
import Pair63
import Pair64
import Pair125
import Pair162
import Pair163
import Pair214
import Pair216
import Pair278
import Pair279
import Pair280
import Pair474
import Pair560
import Pair561
import Pair582
import Pair750
import Pair752
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def finalPairs : List Joint24.Entry := kept0 ++ kept1 ++ kept2 ++ kept3 ++ kept4 ++ kept5 ++ kept6 ++ kept7 ++ kept8 ++ kept9 ++ kept10 ++ kept11 ++ kept12 ++ kept13 ++ kept14 ++ kept15 ++ kept16 ++ kept17 ++ kept18 ++ kept19 ++ kept20 ++ kept21 ++ kept22 ++ kept23 ++ kept24 ++ kept25 ++ kept26 ++ kept27 ++ kept28 ++ kept29 ++ kept30 ++ kept31
theorem append_pass {a b c d : List Joint24.Entry}
    (x : a.filter CenterDegree.pass = c) (y : b.filter CenterDegree.pass = d) :
    (a ++ b).filter CenterDegree.pass = c ++ d :=
  (List.filter_append a b).trans (congrArg₂ List.append x y)
theorem filter_eq : residual.filter CenterDegree.pass = finalPairs :=
  (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass (append_pass counted0 counted1) counted2) counted3) counted4) counted5) counted6) counted7) counted8) counted9) counted10) counted11) counted12) counted13) counted14) counted15) counted16) counted17) counted18) counted19) counted20) counted21) counted22) counted23) counted24) counted25) counted26) counted27) counted28) counted29) counted30) counted31)
theorem pass_cons {m t : Nat} {xs : List Joint24.Entry} (v : Joint24.verify m t = true)
    (r : xs.all (fun p => Joint24.verify p.1 p.2) = true) :
    ((m,t)::xs).all (fun p => Joint24.verify p.1 p.2) = true := Bool.and_eq_true_iff.mpr ⟨v,r⟩
theorem armSeals : finalPairs.all (fun p => Joint24.verify p.1 p.2) = true :=
  (pass_cons pair25 (pass_cons pair47 (pass_cons pair63 (pass_cons pair64 (pass_cons pair125 (pass_cons pair162 (pass_cons pair163 (pass_cons pair214 (pass_cons pair216 (pass_cons pair278 (pass_cons pair279 (pass_cons pair280 (pass_cons pair474 (pass_cons pair560 (pass_cons pair561 (pass_cons pair582 (pass_cons pair750 (pass_cons pair752 (show ([] : List Joint24.Entry).all (fun p => Joint24.verify p.1 p.2) = true from rfl)))))))))))))))))))
theorem degreeSize : finalPairs.length = 18 := by decide +kernel
theorem allArms (p : Joint24.Entry) (hp : p ∈ catalogueRows) (ok : CenterDegree.pass p = true) : Joint24.verify p.1 p.2 = true := by
  by_cases h : Joint24.roomAt p = true
  · have a : p ∈ Joint24.alive := List.mem_filter.mpr ⟨hp,h⟩
    rw [← residual_eq] at a
    have b : p ∈ residual.filter CenterDegree.pass := List.mem_filter.mpr ⟨a,ok⟩
    rw [filter_eq] at b
    exact List.all_eq_true.mp armSeals p b
  · exact Joint24.cut (by simpa using h)
#print axioms allArms
#print axioms degreeSize
