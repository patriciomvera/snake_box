import Light2
import PinMap
import Choices2
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26 Cert26.L2

def along (b : Nat) (i j : Fin 24) :=
  (i.val + 1 = j.val ∧ i.val ≠ b) ∨ (j.val + 1 = i.val ∧ j.val ≠ b)
instance (b : Nat) (i j : Fin 24) : Decidable (along b i j) := by unfold along; infer_instance
def mark (b : Nat) (i : Fin 24) := i.val = 0 ∨ i.val = b ∨ i.val = b+1
instance (b : Nat) (i : Fin 24) : Decidable (mark b i) := by unfold mark; infer_instance
def deg24 (b : Nat) (i : Fin 24) :=
  ((List.finRange 24).filter fun j => decide (along b i j)).length

set_option maxHeartbeats 9000000 in
theorem ranges : ∀ b : Fin 24, 2 ≤ b.val → ∀ i : Fin 24,
    let y := if mark b.val i then 1 else 2
    deg24 b.val i ≤ y ∧ y ≤ deg24 b.val i + if b.val < 23 ∧ i = 23 then 1 else 0 := by decide +kernel

theorem lengths {α : Type} {s t : List α} (a : s.Nodup) (b : t.Nodup) (h : ∀ z, z ∈ s ↔ z ∈ t) :
    s.length = t.length :=
  Nat.le_antisymm (a.length_le_of_subset (fun z e => (h z).mp e))
    (b.length_le_of_subset (fun z e => (h z).mpr e))

def light (t : Fin 24 → Nat) (z : Nat) := decide (∃ i, t i = z)
theorem good (t : Fin 24 → Nat) (b m : Nat) (bb : 2 ≤ b ∧ b ≤ 23) (bx : b = 23)
    (inj : Function.Injective t) (bd : ∀ i, t i < 64)
    (link : ∀ i j, t j ∈ Cert26.adj (t i) ↔ along b i j)
    (pins : ∀ i, m.testBit (t i) = true ↔ mark b i) :
    Valid m (light t) (t 23) := by
  have nd : ((List.finRange 24).map t).Nodup := (List.nodup_finRange _).map inj
  have inside (z) (hz : light t z) : z < 64 := by
    obtain ⟨i,rfl⟩ := of_decide_eq_true hz
    exact bd i
  have both (i : Fin 24) :
      ((Cert26.adj (t i)).filter (light t)).length ≤ budget m (t i) ∧
      budget m (t i) ≤ ((Cert26.adj (t i)).filter (light t)).length + 0 := by
    have n : ∀ x : Fin 64, (Cert26.adj x.val).Nodup := by decide +kernel
    let l := (List.finRange 24).filter fun j => decide (along b i j)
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
    simp only [pins]
    have w := ranges ⟨b,by omega⟩ bb.1 i
    simpa [l,deg24,bx] using w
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

def touch (b : Nat) (i : Fin 28) (j : Fin 24) :=
  (i.val = 13 ∧ j.val = 0) ∨ (i.val = 14 ∧ j.val = b) ∨ (i.val = 27 ∧ j.val = b+1)

def hiMask (host m : Nat) := ((2^64-1) ^^^ host) ||| m
def Reject (host m : Nat) := ∀ {v : Nat → Bool} {a : Nat}, Valid m v a → Fits v m (hiMask host m) → False

theorem sceneFit (host b : Nat) (bb : 2 ≤ b ∧ b ≤ 23)
    (z : X)  (y : Fin 24 → Word) (hy : Function.Injective y)
    (ey : ∀ i j, edge6 (y i) (y j) ↔ along b i j)
    (meet : ∀ i j, z i = y j ↔ touch b i j)
    (f : Word → Nat) (hf : Iso f) (hm : ∀ a, host.testBit (f a) = true ↔ ∃ i, z i = a)
    (m : Nat)
    (pin : ∀ i, m.testBit i = true ↔ i=f (z 13) ∨ i=f (z 14) ∨ (b<23 ∧ i=f (z 27))) :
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
    rcases h with h|h|⟨l,h⟩
    · exact ⟨0,(eq 13 0).mpr (by unfold touch; omega) |>.trans h.symm⟩
    · exact ⟨⟨b,by omega⟩,((eq 14 _).mpr (by unfold touch; dsimp; omega)).trans h.symm⟩
    · exact ⟨⟨b+1,by omega⟩,((eq 27 _).mpr (by unfold touch; dsimp; omega)).trans h.symm⟩
  · intro i h
    obtain ⟨j,rfl⟩ := of_decide_eq_true h
    change (((2^64-1) ^^^ host) ||| m).testBit (f (y j)) = true
    rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (hf.bd _)]
    cases he : host.testBit (f (y j))
    · rfl
    obtain ⟨i,hi⟩ := (hm _).mp he
    have a := (meet i j).mp hi
    exact Bool.or_eq_true_iff.mpr (.inr ((p j).mpr (by unfold touch at a; unfold mark; omega)))

theorem scene (cuts : ∀ p ∈ targets, Reject p.1 p.2) (b : Nat) (bb : 2 ≤ b ∧ b ≤ 23) (bx : b = 23)
    (z : X) (hz : ordered 13 z) (y : Fin 24 → Word) (hy : Function.Injective y)
    (ey : ∀ i j, edge6 (y i) (y j) ↔ along b i j)
    (meet : ∀ i j, z i = y j ↔ touch b i j) : False := by
  obtain ⟨host,m,mem,f,hf,hm,hg⟩ := pinMap _ _ menu (by decide +kernel) z hz
  have pin (i) : m.testBit i = true ↔ i=f (z 13) ∨ i=f (z 14) ∨ (b<23 ∧ i=f (z 27)) := by
    rw [hg]
    simp [bx]
  let t := f ∘ y
  have eq (i j) : t j = f (z i) ↔ touch b i j := by
    rw [←meet,←hf.inj.eq_iff,eq_comm]
    rfl
  have p (j) : m.testBit (t j) = true ↔ mark b j := by
    rw [pin,eq,eq,eq]
    unfold touch mark
    omega
  have valid := good t b m bb bx (hf.inj.comp hy) (fun i => hf.bd _) (fun i j => (hf.link _ _).trans (ey _ _)) p
  exact cuts (host,m) mem valid (sceneFit host b bb z y hy ey meet f hf hm m pin)

#print axioms scene
end Q6TwoAxis.Pair26
end
