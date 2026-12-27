namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
abbrev Row := DonorSeed.Rule × Nat
def root : List Nat := [0,12,48,7]
def checkRows (cut : Nat) (rows : List Row) : Bool :=
  rows.all fun t =>
    let dst := Replay.readBits 16 t.2
    let delta := t.1.val ^^^ dst
    decide (t.1.good root) && (((delta &&& cut) == delta) && (prune t.1.val delta == dst))
theorem checkAppend (cut : Nat) (a b : List Row) :
    checkRows cut (a++b) = (checkRows cut a && checkRows cut b) := by
  simp only [checkRows,List.all_append]
theorem checkJoin (cut : Nat) (a b : List Row) (ha : checkRows cut a = true) (hb : checkRows cut b = true) :
    checkRows cut (a ++ b) = true := by
  rw [checkAppend,ha,hb]; rfl
theorem cutSub {f : Nat → Bool} {delta cut : Nat} (hh : delta &&& cut = delta)
    (hf : ∀ k, cut.testBit k = true → f (k/2) ≠ (k%2 == 0)) :
    ∀ k, delta.testBit k = true → f (k/2) ≠ (k%2 == 0) := by
  intro k hk
  apply hf k
  have e := congrArg (fun n => n.testBit k) hh
  simpa only [Nat.testBit_and,hk,Bool.true_and] using e
theorem rowsSound {p : Path} {w d : List Nat} (h : Sheet p 6 w d) (c : crossings p=6)
    (sub : root ⊆ d) (cut : Nat) (rows : List Row) (checked : checkRows cut rows = true)
    (hf : ∀ k, cut.testBit k = true → model p d w (k/2) ≠ (k%2 == 0)) :
    ∀ u ∈ rows.map Prod.snd, Replay.Sat (model p d w) (Replay.readBits 16 u) := by
  intro u hu
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp hu
  subst u
  have a := List.all_eq_true.mp checked t ht
  obtain ⟨good,rest⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨subset,eq⟩ := Bool.and_eq_true_iff.mp rest
  rw [←beq_iff_eq.mp eq]
  exact pruneSound (DonorSeed.Rule.sound h c sub (by decide) (by decide) rfl t.1 (of_decide_eq_true good)) (cutSub (beq_iff_eq.mp subset) hf)
theorem satPow {f : Nat → Bool} {k : Nat} (h : Replay.Sat f (2^k)) :
    f (k/2) = (k%2 == 0) := by
  obtain ⟨i,hi,e⟩ := h
  have same : i = k := by simpa [Nat.testBit_two_pow, eq_comm] using hi
  subst i
  exact e
end C6Projection
