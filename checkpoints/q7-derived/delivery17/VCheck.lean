import SoloLink
open Cert26 Cert26.I
open Q6TwoAxis Q6TwoAxis.Pair26 Q6TwoAxis.Pair26.Solo
set_option maxRecDepth 30000 in
theorem validate (labels26 : List (Nat × Nat)) (read : ∀ d h : Nat, (d,h) ∈ labels26 → d < 2^32 ∧ h < 2^32 ∧ d &&& h = 0 ∧ ∃ i code, Cert26.I.result d h i code) : ValidRows labels26 := by
  intro p hp S U
  obtain ⟨d,h,dis,i,code,yes⟩ := read p.1 p.2 hp
  obtain ⟨hit,proof⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨d,h,dis,i,hit,?_⟩
  intro w v inj bound occurs link one lo hi ha hb
  have g : Cert26.I.Graph 25 w v := ⟨rfl,inj,bound,occurs,link⟩
  have fit : Fits v (p.1 ||| (p.1 <<< 32)) (U ||| (U <<< 32)) := ⟨lo,hi⟩
  change Supported v
  refine Classical.byContradiction fun no => ?_
  have zero := Cert26.I.sound v S g.bd one g.degree (g.reject no) 28 _ _ code
    (Cert26.up fit g.bd i (i+32) ha hb)
  exact Nat.zero_ne_one (zero.symm.trans (eq_of_beq proof))
#print axioms validate
