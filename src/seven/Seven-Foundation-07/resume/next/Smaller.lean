import Select24
import Select36
import Select20
import Select60
import next7
namespace Higher
open SnakeForestOrbit
set_option maxHeartbeats 3000000
def fifths : List (List Nat) := [[0, 24, 40, 48, 7], [0, 24, 40, 48, 9], [0, 24, 40, 48, 11], [0, 36, 40, 48, 7], [0, 36, 40, 48, 13], [0, 36, 40, 48, 33], [0, 36, 40, 48, 35], [0, 20, 40, 48, 7], [0, 20, 40, 48, 12], [0, 20, 40, 48, 13], [0, 20, 40, 48, 19], [0, 20, 40, 48, 25], [0, 60, 12, 48, 7], [0, 60, 12, 48, 21]]
theorem fifthCount : fifths.length = 14 ∧ fifths.Nodup := by decide +kernel
theorem subsetTight (a : Banned 7 [6,40,48]) : Banned 7 [0,6,40,48] := by
  exact fun p g e d => a p g e (fun x hx => d x (List.mem_cons_of_mem _ hx))
theorem smaller (a : Banned 7 [0,6,40,48]) (done : Banned 7 [0,12,21,31,47,48,51])
    (h : Left 7 fifths [0,12,21,31,47,48,51]) :
    Left 7 lastFour [0,12,21,31,47,48,51] := by
  have b0 := a
  have ex := useDonor done h
  have b3 : Banned 7 [0, 24, 40, 48, 7] := ex _ (by unfold fifths; decide)
  have b4 : Banned 7 [0, 24, 40, 48, 9] := ex _ (by unfold fifths; decide)
  have b5 : Banned 7 [0, 24, 40, 48, 11] := ex _ (by unfold fifths; decide)
  have b6 : Banned 7 [0, 36, 40, 48, 7] := ex _ (by unfold fifths; decide)
  have b7 : Banned 7 [0, 36, 40, 48, 13] := ex _ (by unfold fifths; decide)
  have b8 : Banned 7 [0, 36, 40, 48, 33] := ex _ (by unfold fifths; decide)
  have b9 : Banned 7 [0, 36, 40, 48, 35] := ex _ (by unfold fifths; decide)
  have b10 : Banned 7 [0, 20, 40, 48, 7] := ex _ (by unfold fifths; decide)
  have b11 : Banned 7 [0, 20, 40, 48, 12] := ex _ (by unfold fifths; decide)
  have b12 : Banned 7 [0, 20, 40, 48, 13] := ex _ (by unfold fifths; decide)
  have b13 : Banned 7 [0, 20, 40, 48, 19] := ex _ (by unfold fifths; decide)
  have b14 : Banned 7 [0, 20, 40, 48, 25] := ex _ (by unfold fifths; decide)
  have b15 : Banned 7 [0, 60, 12, 48, 7] := ex _ (by unfold fifths; decide)
  have b16 : Banned 7 [0, 60, 12, 48, 21] := ex _ (by unfold fifths; decide)
  rintro d _ ⟨r,hr,sub⟩ _ p g e dbl
  simp only [lastFour,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact select24 b3 b4 b5 p g e (fun x hx => dbl x (sub hx))
  · exact select36 b0 b4 b6 b7 b8 b9 p g e (fun x hx => dbl x (sub hx))
  · exact select20 b0 b4 b10 b11 b12 b13 b14 p g e (fun x hx => dbl x (sub hx))
  · exact select60 b0 b11 b15 b16 p g e (fun x hx => dbl x (sub hx))
#print axioms smaller
#print axioms fifthCount
