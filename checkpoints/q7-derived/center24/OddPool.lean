import Degree
namespace CenterDegree
open SFS SPP SPL SnakePairCounts SnakePairParity SnakePairSecond SnakePairTail
  LeftToSolvePilot SnakeForestJointBudget Joint24
def safe (u o : Nat) := u &&& (l6.all ^^^ three o (List.range 6))
def room10 (u o : Nat) := decide (10 ≤ popBytes 8 (o &&& innerMask l6 (safe u o)))
def allows (u pool : Nat) := decide (12 < popBytes 8 pool) || room10 u pool ||
  !visit (fun w => !room10 u (pool ^^^ oneBit w)) 12 pool

theorem selectBits {l : List Nat} {pool u : Nat} (nd : l.Nodup)
    (hi : 11 ≤ l.length) (ft : ∀ v ∈ l, v<64 ∧ pool.testBit v=true)
    (good : ∀ o : Nat, (∀ v < 64, o.testBit v=true ↔ v ∈ l) → room10 u o = true) :
    allows u pool = true := by
  by_cases big : 12 < popBytes 8 pool
  · simp [allows,big]
  let f := (List.range 64).filter fun v => pool.testBit v
  have bound : f.length ≤ 12 := by
    rw [popBytes_exact,countBits,List.countP_eq_length_filter] at big
    exact Nat.le_of_not_gt big
  have sub : l.toFinset ⊆ f.toFinset := by
    intro v hv
    obtain ⟨b,t⟩ := ft v (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr b,t⟩)
  have sz : (f.toFinset \ l.toFinset).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset sub,List.toFinset_card_of_nodup nd]
    have hf := List.toFinset_card_le (l:=f)
    omega
  have eq (v : Nat) (b : v < 64) :
      v ∈ f.toFinset \ l.toFinset ↔ pool.testBit v = true ∧ v ∉ l := by
    simp [Finset.mem_sdiff,f,b]
  by_cases atOne : (f.toFinset \ l.toFinset).card = 1
  · obtain ⟨w,hw⟩ := Finset.card_eq_one.mp atOne
    have wb : w ∈ f.toFinset \ l.toFinset := hw.symm ▸ Finset.mem_singleton_self w
    have wm := Finset.mem_sdiff.mp wb
    have wp := (List.mem_filter.mp (List.mem_toFinset.mp wm.1)).2
    have ok := good (pool ^^^ oneBit w) (by
      intro v b
      rw [Nat.testBit_xor,oneBitTest]
      by_cases e : w=v
      · subst v
        have no : w ∉ l := by simpa using wm.2
        simp [wp,no]
      · have ne : v ∉ f.toFinset \ l.toFinset := by simp [hw,Ne.symm e]
        have t := eq v b
        simp only [e,decide_false,Bool.xor_false]
        exact ⟨fun z => Classical.byContradiction fun n => ne (t.mpr ⟨z,n⟩),fun h => (ft v h).2⟩)
    apply Bool.or_eq_true_iff.mpr
    right
    simp only [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro h
    have k := visit_ok h wp
    simp [ok] at k
  have emp := Finset.card_eq_zero.mp (show (f.toFinset \ l.toFinset).card = 0 by omega)
  have ok := good pool (by
    intro v b
    have ne : v ∉ f.toFinset \ l.toFinset := by simp [emp]
    exact ⟨fun z => Classical.byContradiction fun n => ne ((eq v b).mpr ⟨z,n⟩),fun h => (ft v h).2⟩)
  simp [allows,ok]
end CenterDegree
#print axioms CenterDegree.selectBits
