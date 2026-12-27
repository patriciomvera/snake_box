import Light3
import Pin25
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
open Cert26 Cert26.L3

def along (b : Nat) (i j : Fin 25) :=
  (i.val + 1 = j.val ∧ i.val ≠ b) ∨ (j.val + 1 = i.val ∧ j.val ≠ b)
instance (b : Nat) (i j : Fin 25) : Decidable (along b i j) := by unfold along; infer_instance
def mark (b : Nat) (i : Fin 25) := i.val = 0 ∨ i.val = b ∨ i.val = b+1
instance (b : Nat) (i : Fin 25) : Decidable (mark b i) := by unfold mark; infer_instance
def deg25 (b : Nat) (i : Fin 25) :=
  ((List.finRange 25).filter fun j => decide (along b i j)).length

set_option maxHeartbeats 35000000 in
theorem ranges : ∀ b : Fin 25, 2 ≤ b.val → b.val ≤ 23 → ∀ i : Fin 25,
    let y := if mark b.val i then 1 else 2
    deg25 b.val i ≤ y ∧ y ≤ deg25 b.val i + if i = 24 then 1 else 0 := by decide +kernel

theorem lengths {α : Type} {s t : List α} (a : s.Nodup) (b : t.Nodup) (h : ∀ z, z ∈ s ↔ z ∈ t) :
    s.length = t.length :=
  Nat.le_antisymm (a.length_le_of_subset (fun z e => (h z).mp e))
    (b.length_le_of_subset (fun z e => (h z).mpr e))

def light (t : Fin 25 → Nat) (z : Nat) := decide (∃ i, t i = z)
theorem good (t : Fin 25 → Nat) (b m : Nat) (bb : 2 ≤ b ∧ b ≤ 23)
    (inj : Function.Injective t) (bd : ∀ i, t i < 64)
    (link : ∀ i j, t j ∈ Cert26.adj (t i) ↔ along b i j)
    (pins : ∀ i, m.testBit (t i) = true ↔ mark b i) :
    Valid m (light t) (t 24) := by
  have nd : ((List.finRange 25).map t).Nodup := (List.nodup_finRange _).map inj
  have inside (z) (hz : light t z) : z < 64 := by
    obtain ⟨i,rfl⟩ := of_decide_eq_true hz
    exact bd i
  have both (i : Fin 25) :
      ((Cert26.adj (t i)).filter (light t)).length ≤ budget m (t i) ∧
      budget m (t i) ≤ ((Cert26.adj (t i)).filter (light t)).length + if t i = t 24 then 1 else 0 := by
    have n : ∀ x : Fin 64, (Cert26.adj x.val).Nodup := by decide +kernel
    let l := (List.finRange 25).filter fun j => decide (along b i j)
    have eq : ((Cert26.adj (t i)).filter (light t)).length = (l.map t).length := by
      refine lengths ((n ⟨_,bd i⟩).filter _) (((List.nodup_finRange _).filter _).map inj) ?_
      intro z
      simp only [List.mem_filter,light,decide_eq_true_eq,List.mem_map,l,List.mem_finRange,true_and]
      constructor
      · rintro ⟨a,j,rfl⟩
        exact ⟨j,(link i j).mp a,rfl⟩
      · rintro ⟨j,h,rfl⟩
        exact ⟨(link _ _).mpr h,j,rfl⟩
    rw [eq,List.length_map,budget]
    simp only [pins,inj.eq_iff]
    exact ranges ⟨b,by omega⟩ bb.1 bb.2 i
  refine ⟨inside,?_,?_,?_⟩
  · rw [lengths ((List.nodup_range).filter _) nd (by
      intro z
      simp only [List.mem_filter,List.mem_map,List.mem_finRange,true_and,List.mem_range]
      exact ⟨fun h => of_decide_eq_true h.2,fun h => ⟨inside z (decide_eq_true h),decide_eq_true h⟩⟩)]
    simp
  · intro z h
    obtain ⟨i,rfl⟩ := of_decide_eq_true h
    exact (both i).1
  · intro z h
    obtain ⟨i,rfl⟩ := of_decide_eq_true h
    exact (both i).2

def touch (b : Nat) (i : Fin 27) (j : Fin 25) :=
  (i.val = 26 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = b) ∨ (i.val = 25 ∧ j.val = b+1)

def hiMask (host m : Nat) := ((2^64-1) ^^^ host) ||| m
def Reject (host m : Nat) := ∀ {v : Nat → Bool} {a : Nat}, Valid m v a → Fits v m (hiMask host m) → False

theorem sceneFit (host b : Nat) (bb : 2 ≤ b ∧ b ≤ 23)
    (z : X)  (y : Fin 25 → Word) (hy : Function.Injective y)
    (ey : ∀ i j, edge6 (y i) (y j) ↔ along b i j)
    (meet : ∀ i j, z i = y j ↔ touch b i j)
    (f : Word → Nat) (hf : Iso f) (hm : ∀ a, host.testBit (f a) = true ↔ ∃ i, z i = a)
    (m : Nat)
    (pin : ∀ i, m.testBit i = true ↔ i=f (z 26) ∨ i=f (z 0) ∨ i=f (z 25)) :
    Fits (light (f ∘ y)) m (hiMask host m) := by
  let t := f ∘ y
  have eq (i j) : t j = f (z i) ↔ touch b i j := by
    rw [←meet,←hf.inj.eq_iff,eq_comm]
    rfl
  have p (j) : m.testBit (t j) = true ↔ mark b j := by
    rw [pin,eq,eq,eq]
    unfold touch mark
    omega
  constructor
  · intro i h
    apply decide_eq_true
    rw [pin] at h
    rcases h with h|h|h
    · exact ⟨0,(eq 26 0).mpr (by unfold touch; omega) |>.trans h.symm⟩
    · exact ⟨⟨b,by omega⟩,((eq 0 _).mpr (by unfold touch; dsimp; omega)).trans h.symm⟩
    · exact ⟨⟨b+1,by omega⟩,((eq 25 _).mpr (by unfold touch; dsimp; omega)).trans h.symm⟩
  · intro i h
    obtain ⟨j,rfl⟩ := of_decide_eq_true h
    change (((2^64-1) ^^^ host) ||| m).testBit (f (y j)) = true
    rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (hf.bd _)]
    cases he : host.testBit (f (y j))
    · rfl
    obtain ⟨i,hi⟩ := (hm _).mp he
    have a := (meet i j).mp hi
    exact Bool.or_eq_true_iff.mpr (.inr ((p j).mpr (by unfold touch at a; unfold mark; omega)))

def Classifies := ∀ z : X, ordered 25 z →
    ∃ a ∈ Cert26.I.donors, ∃ f, Iso f ∧ ∀ b, a.testBit (f b) = true ↔ ∃ i, z i = b
theorem scene (cl : Classifies) (cuts : ∀ p ∈ targets, Reject p.1 p.2) (b : Nat) (bb : 2 ≤ b ∧ b ≤ 23)
    (z : X) (hz : ordered 25 z) (y : Fin 25 → Word) (hy : Function.Injective y)
    (ey : ∀ i j, edge6 (y i) (y j) ↔ along b i j)
    (meet : ∀ i j, z i = y j ↔ touch b i j) : False := by
  obtain ⟨host,m,mem,f,hf,hm,pin⟩ := pinMap z hz (cl z hz)
  let t := f ∘ y
  have eq (i j) : t j = f (z i) ↔ touch b i j := by
    rw [←meet,←hf.inj.eq_iff,eq_comm]
    rfl
  have p (j) : m.testBit (t j) = true ↔ mark b j := by
    rw [pin,eq,eq,eq]
    unfold touch mark
    omega
  have valid := good t b m bb (hf.inj.comp hy) (fun i => hf.bd _) (fun i j => (hf.link _ _).trans (ey _ _)) p
  exact cuts (host,m) mem valid (sceneFit host b bb z y hy ey meet f hf hm m pin)

#print axioms scene
end Q6TwoAxis.Pair26.Solo
end
