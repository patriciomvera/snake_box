import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
import Mathlib
noncomputable section
open scoped Classical
namespace Q6TwoAxis

abbrev W := Fin 5 → Bool
abbrev X := Fin 28 → Fin 6 → Bool

def edge (u v : W) : Prop :=
  ∃ a, u a ≠ v a ∧ ∀ b, b ≠ a → u b = v b

def A (f : W → ℤ) (u : W) : ℤ := ∑ v, if edge u v then f v else 0

theorem sumL {α : Type} [Fintype α] (z : ℤ) (f : α → ℤ) :
    z * (∑ i, f i) = ∑ i, z * f i := by
  suffices aux : ∀ s : Finset α, z * (∑ i ∈ s, f i) = ∑ i ∈ s, z * f i from aux _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h,Int.mul_add,ih]

end Q6TwoAxis
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis

theorem finS {n : Nat} (f : Fin (n+1) → ℤ) :
    (∑ i, f i) = f 0 + ∑ j : Fin n, f j.succ := by
  rw [Fin.univ_succ,Finset.sum_cons,Finset.sum_map]
  rfl

theorem finE {n : Nat} (f : Fin (n+1) → ℤ) :
    (∑ i, f i) = f (Fin.last n) + ∑ j : Fin n, f j.castSucc := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [finS,ih (fun j => f j.succ),finS (fun j => f j.castSucc)]
    simp only [Fin.succ_castSucc,Fin.succ_last,Fin.castSucc_zero]
    exact (add_left_comm _ _ _)

end Q6TwoAxis
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis
def color (x : W) : Bool := x 0 ^^ x 1 ^^ x 2 ^^ x 3 ^^ x 4

theorem oddStep {x y : W} (h : edge x y) : color y = !(color x) := by
  obtain ⟨k,diff,same⟩ := h
  have flip : y k = !(x k) := Bool.eq_not_iff.mpr diff.symm
  unfold color
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by
    simp only [Fin.ext_iff]; omega) with rfl|rfl|rfl|rfl|rfl
  · rw [flip,same 1 (by decide),same 2 (by decide),same 3 (by decide),same 4 (by decide)]
    simp only [Bool.not_xor]
  · rw [flip,same 0 (by decide),same 2 (by decide),same 3 (by decide),same 4 (by decide)]
    simp only [Bool.not_xor,Bool.xor_not]
  · rw [flip,same 0 (by decide),same 1 (by decide),same 3 (by decide),same 4 (by decide)]
    simp only [Bool.not_xor,Bool.xor_not]
  · rw [flip,same 0 (by decide),same 1 (by decide),same 2 (by decide),same 4 (by decide)]
    simp only [Bool.not_xor,Bool.xor_not]
  · rw [flip,same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide)]
    simp only [Bool.xor_not]

def tone (v : W) : ℤ := if color v then -1 else 1

theorem toneFlip {u v : W} (e : edge u v) : tone v = -tone u := by
  unfold tone
  rw [oddStep e]
  cases color u <;> decide

theorem tonesSum : ∑ v, tone v = 0 := by
  let f : W → W := fun v k => if k = 0 then !(v k) else v k
  have inv (v : W) : f (f v) = v := by
    funext k; by_cases h : k = 0 <;> simp [f,h]
  let e : W ≃ W := ⟨f,f,inv,inv⟩
  have flip (v : W) : tone (e v) = -tone v := by
    apply toneFlip
    change edge v (f v)
    exact ⟨0,by simp [f], fun k h => by simp [f,h]⟩
  have re := Equiv.sum_comp e tone
  simp only [flip,Finset.sum_neg_distrib] at re
  omega

end Q6TwoAxis
end


noncomputable section
open scoped Classical
namespace Q6TwoAxis

theorem monotoneZ {α : Type} [Fintype α] (f g : α → ℤ)
    (h : ∀ a, f a ≤ g a) : ∑ a, f a ≤ ∑ a, g a := by
  suffices z : ∀ s : Finset α, ∑ a ∈ s, f a ≤ ∑ a ∈ s, g a from z _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Int.add_le_add (h a) ih

theorem sharpZ {α : Type} [Fintype α] (f g : α → ℤ)
    (h : ∀ a, f a ≤ g a) (t : ∑ a, g a ≤ ∑ a, f a) (a : α) : f a = g a := by
  have l := monotoneZ (fun b => f b + if a = b then g b - f b else 0) g (by
    intro b
    by_cases e : a = b
    · rw [if_pos e]; omega
    · rw [if_neg e, Int.add_zero]; exact h b)
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq] at l
  have := h a
  omega

private def changeAt (x : W) (i : Fin 5) : W :=
  fun j => if j = i then !(x j) else x j

theorem five (u : W) : A (fun _ => 1) u = 5 := by
  have unique (i j : Fin 5) (e : changeAt u i = changeAt u j) : i = j := by
    by_contra h
    have t := congrFun e i
    simp [changeAt,h] at t
  have split (v : W) :
      (if edge u v then (1:ℤ) else 0) =
        ∑ i : Fin 5, if changeAt u i = v then 1 else 0 := by
    by_cases h : edge u v
    · rw [if_pos h]
      obtain ⟨i,ne,eq⟩ := h
      have e : changeAt u i = v := by
        funext j
        by_cases z : j = i
        · subst j
          exact (by simpa [changeAt] using (Bool.eq_not_iff.mpr ne.symm).symm)
        · simp [changeAt,z,eq j z]
      have f (j : Fin 5) : changeAt u j = v ↔ i = j :=
        ⟨fun a => unique i j (e.trans a.symm), fun a => a ▸ e⟩
      simp only [f,Fintype.sum_ite_eq]
    · have f (i : Fin 5) : changeAt u i ≠ v := by
        rintro rfl
        exact h ⟨i, by simp [changeAt], fun j z => by simp [changeAt,z]⟩
      simp [h,f]
  unfold A
  simp only [split]
  rw [Finset.sum_comm]
  simp

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis

def flip (w : W) (i : Fin 5) : W :=
  fun j => if j = i then !(w j) else w j

def shift (u w : W) : W := fun i => u i ^^ w i

def view (p : Fin 5 ≃ Fin 5) (u : W) : W ≃ W where
  toFun w := fun i => u i ^^ w (p i)
  invFun w := fun i => u (p.symm i) ^^ w (p.symm i)
  left_inv w := by
    funext i
    simp only [Equiv.apply_symm_apply, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  right_inv w := by
    funext i
    simp only [Equiv.symm_apply_apply, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem edge_flip (w v : W) : edge w v ↔ ∃ i, flip w i = v := by
  constructor
  · rintro ⟨i,ne,h⟩
    refine ⟨i,funext fun j => ?_⟩
    by_cases e : j = i
    · subst j; simpa [flip] using (Bool.eq_not_iff.mpr ne.symm).symm
    · simp [flip,e,h j e]
  · rintro ⟨i,rfl⟩
    exact ⟨i, by simp [flip], fun j z => by simp [flip,z]⟩

theorem view_flip (p : Fin 5 ≃ Fin 5) (u w : W) (i : Fin 5) :
    view p u (flip w (p i)) = flip (view p u w) i := by
  funext j
  change (u j ^^ flip w (p i) (p j)) = if j = i then !(u j ^^ w (p j)) else u j ^^ w (p j)
  by_cases e : j = i <;> simp [flip,e]

theorem view_edge (p : Fin 5 ≃ Fin 5) (u w v : W) :
    edge (view p u w) (view p u v) ↔ edge w v := by
  rw [edge_flip,edge_flip]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨p i,(view p u).injective ((view_flip p u w i).trans h)⟩
  · rintro ⟨i,h⟩
    exact ⟨p.symm i,by rw [← view_flip,p.apply_symm_apply,h]⟩

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis

abbrev N := Fin 32

def labels : List (N × N × N) :=
  [(7,3,3), (7,3,5), (7,3,9), (7,3,12), (7,3,24),
   (7,9,9), (7,9,17), (7,9,10), (7,9,18), (7,9,24), (7,24,24),
   (31,3,3), (31,3,5), (31,3,12)]

def near (i j : N) : Bool := [1,2,4,8,16].contains (i.val ^^^ j.val)

def single (d a b i : N) : Bool :=
  i != 0 && i != d && (!near 0 i || (i.val &&& a.val != 0)) &&
    (!near d i || ((i.val ^^^ d.val) &&& b.val != 0))

def m (d a b i : N) : ℤ :=
  if single d a b i then 1 else if i = 0 ∨ i = d then 2 else 0

def stencil (f : N → ℤ) (u : N) : ℤ := ∑ v, if near u v then f v else 0

end Q6TwoAxis
end

namespace Q6TwoAxis

def bits (i : N) : W := fun j => i.val.testBit j.val
def pack (w : W) : N :=
  ⟨(w 0).toNat + 2*(w 1).toNat + 4*(w 2).toNat + 8*(w 3).toNat + 16*(w 4).toNat, by
    have h (i : Fin 5) : (w i).toNat ≤ 1 := by cases w i <;> decide
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4
    omega⟩

theorem pack_bits : ∀ n : N, pack (bits n) = n := by decide +kernel

theorem bits_pack (w : W) : bits (pack w) = w := by
  have join : ∀ a b c d e : Bool,
      let v : W := fun i => match i.val with
        | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
      ∀ j : Fin 5, bits (pack v) j = v j := by decide +kernel
  let v : W := fun i => match i.val with
    | 0 => w 0 | 1 => w 1 | 2 => w 2 | 3 => w 3 | _ => w 4
  have h : w = v := by
    funext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by
      simp only [Fin.ext_iff]; omega) with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [h]
  exact funext (join (w 0) (w 1) (w 2) (w 3) (w 4))

def cube : N ≃ W := ⟨bits,pack,pack_bits,bits_pack⟩
end Q6TwoAxis

noncomputable section
open scoped Classical
namespace Q6TwoAxis

theorem bits_zero : bits 0 = fun _ => false := by
  exact funext (by decide +kernel : ∀ j : Fin 5, bits 0 j = false)

set_option maxHeartbeats 2000000 in
theorem mask_flip : ∀ (i : N) (k : Fin 5),
    (pack (flip (bits i) k)).val ^^^ i.val = 2 ^ k.val := by
  decide +kernel

theorem flip_code (i j : N) (k : Fin 5) :
    flip (bits i) k = bits j ↔ j.val ^^^ i.val = 2 ^ k.val := by
  have t := mask_flip i k
  constructor
  · intro h
    rwa [h,pack_bits] at t
  · intro h
    have aux := congrArg (fun n : Nat => n ^^^ i.val) (t.trans h.symm)
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at aux
    have eq : pack (flip (bits i) k) = j := Fin.ext aux
    exact (bits_pack _).symm.trans (congrArg bits eq)

theorem near_edge (i j : N) : near i j = true ↔ edge (bits i) (bits j) := by
  have test (n : Nat) :
      [1,2,4,8,16].contains n = true ↔ ∃ k : Fin 5, n = 2 ^ k.val := by
    simp only [List.contains_iff_mem, List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
    · rintro ⟨k,rfl⟩
      exact (by decide +kernel : ∀ k : Fin 5,
        2 ^ k.val = (1:Nat) ∨ 2 ^ k.val = 2 ∨ 2 ^ k.val = 4 ∨
        2 ^ k.val = 8 ∨ 2 ^ k.val = 16) k
  unfold near
  rw [edge_flip,Nat.xor_comm,test]
  exact exists_congr fun k => (flip_code i j k).symm

theorem near_bit (i j a : N) (k : Fin 5) (he : flip (bits i) k = bits j) :
    ((j.val ^^^ i.val) &&& a.val != 0) = bits a k := by
  have bit : ∀ (a : N) (k : Fin 5), ((2 ^ k.val : Nat) &&& a.val != 0) = bits a k := by
    decide +kernel
  rw [(flip_code i j k).mp he]
  exact bit a k

end Q6TwoAxis
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis

theorem stencil_transport (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j)) (f : W → ℤ) (i : N) :
    stencil (fun j => f (E j)) i = A f (E i) := by
  unfold A stencil
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [hE]

end Q6TwoAxis
end

namespace Q6TwoAxis

def picks : Nat → List N → List (List N)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, a :: t => ((picks k t).map (a :: ·)) ++ picks (k+1) t

end Q6TwoAxis

noncomputable section
open scoped Classical
namespace Q6TwoAxis
namespace Area

def score (f : N → ℤ) (l : List N) := (l.map f).sum

theorem score_filter (f : N → ℤ) (p : N → Bool) :
    score f ((List.finRange 32).filter p) = ∑ i : N, if p i then f i else 0 := by
  have all : (List.finRange 32).toFinset = Finset.univ := by
    ext a; simp
  rw [←all,List.sum_toFinset _ (List.nodup_finRange 32)]
  suffices aux : ∀ l : List N, score f (l.filter p) =
      (l.map fun i => if p i then f i else 0).sum from aux _
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [score,List.filter,h] at ih ⊢ <;> exact ih

def parity (i : N) := color (bits i)

theorem frameColor (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (i : N) : color (E i) = (color (E 0) ^^ parity i) := by
  have step : ∀ i : N, i ≠ 0 → ∃ j : N, j < i ∧ near j i = true := by decide +kernel
  suffices t : ∀ n : Nat, ∀ k : N, k.val = n → color (E k) = (color (E 0) ^^ parity k) from
    t _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k e
    by_cases hz : k = 0
    · rw [hz,show parity 0 = false from rfl,Bool.xor_false]
    obtain ⟨j,l,adj⟩ := step k hz
    have p := oddStep ((hE j k).mp adj)
    have c : parity k = !(parity j) := oddStep ((near_edge j k).mp adj)
    rw [p,c,ih j.val (by subst n; exact l) j rfl,Bool.xor_not]

def neighbors (i : N) := (List.finRange 32).filter (near i)
def side (c : Bool) := (List.finRange 32).filter (fun i => parity i == c)

end Area
end Q6TwoAxis
end

namespace Q6TwoAxis.Area

def takeH (f : N → ℤ) (l : List N) : List N := l.filter fun i => f i == 1

theorem take_len (f : N → ℤ) (b : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (l : List N) :
    ((takeH f l).length : ℤ) = score f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have z : f a = 0 ∨ f a = 1 := by have := b a; omega
    rcases z with z|z <;> simp [takeH,score,List.filter,z] at ih ⊢ <;> omega

theorem selected (f : N → ℤ) (l : List N) :
    takeH f l ∈ picks (takeH f l).length l := by
  induction l with
  | nil => simp [takeH,picks]
  | cons a l ih =>
    by_cases h : f a = 1
    · have t : takeH f (a :: l) = a :: takeH f l := by simp [takeH,h]
      rw [t,List.length_cons,picks]
      exact List.mem_append_left _ (List.mem_map_of_mem ih)
    · have t : takeH f (a :: l) = takeH f l := by simp [takeH,h]
      rw [t]
      generalize (takeH f l).length = k at *
      cases k with
      | zero => simpa only [picks] using ih
      | succ k => rw [picks]; exact List.mem_append_right _ ih

theorem pick (f : N → ℤ) (b : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (l : List N) (k : Nat)
    (t : score f l = k) : takeH f l ∈ picks k l := by
  have len : (takeH f l).length = k := by
    have := (take_len f b l).trans t
    omega
  rw [←len]
  exact selected f l

theorem liftH (l : List N) (yes no : List N) (f : N → ℤ)
    (h : ∀ i : N, i ∈ yes ∨ i ∈ no ∨ i ∈ l)
    (on : ∀ i ∈ yes, f i = 1) (off : ∀ i ∈ no, f i = 0) (i : N) :
    i ∈ yes ++ takeH f l ↔ f i = 1 := by
  simp only [takeH,List.mem_append,List.mem_filter,beq_iff_eq]
  constructor
  · rintro (e | ⟨_,r⟩)
    · exact on i e
    · exact r
  · intro e
    rcases h i with a|a|a
    · exact .inl a
    · have := off i a; omega
    · exact .inr ⟨a,e⟩

end Q6TwoAxis.Area

noncomputable section
open scoped Classical
namespace Q6TwoAxis
namespace Stabilizer

-- A certificate word stores the origin, five coordinate indices and a
-- 32-entry cache. The cache is checked against the isometry itself.
def origin (t : Nat) : N := ⟨t % 32,Nat.mod_lt _ (by decide)⟩
def ix (t : Nat) (i : Fin 5) : Fin 5 :=
  ⟨((t >>> (5+3*i.val)) % 8) % 5, Nat.mod_lt _ (by decide)⟩
def entry (t : Nat) (i : N) : N :=
  ⟨(t >>> (20+5*i.val)) % 32,Nat.mod_lt _ (by decide)⟩

def Rule (D t : Nat) :=
  (∀ i j, ix t i = ix t j → i=j) ∧
  (∀ i : N, D.testBit i.val = D.testBit (entry t i).val) ∧
  (∀ i : N, ∀ k : Fin 5,
     bits (entry t i) k = (bits (origin t) k ^^ bits i (ix t k)))
instance (D t : Nat) : Decidable (Rule D t) := by unfold Rule; infer_instance

def bitmap (t : Nat) : List N → Nat
  | [] => 0
  | i :: xs => (1 <<< (entry t i).val) ||| bitmap t xs

theorem sound (D t : Nat) (hr : Rule D t) :
    ∃ G : N ≃ N, (∀ i, G i = entry t i) ∧
      (∀ i j, near (G i) (G j) = near i j) ∧
      (∀ i, D.testBit (G i).val = D.testBit i.val) := by
  obtain ⟨inj,port,cache⟩ := hr
  let p := Equiv.ofBijective (ix t)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨@fun i j => inj i j,rfl⟩)
  let G := cube.trans ((view p (bits (origin t))).trans cube.symm)
  have step (i : N) : bits (G i) = view p (bits (origin t)) (bits i) :=
    bits_pack _
  have lookup (i : N) : G i = entry t i := by
    apply cube.injective
    change bits (G i) = bits (entry t i)
    exact (step i).trans (funext (cache i)).symm
  refine ⟨G,lookup,?_,?_⟩
  · intro i j
    rw [Bool.eq_iff_iff,near_edge,near_edge,step,step,view_edge]
  · intro i
    rw [lookup]
    exact (port i).symm

theorem image (t : Nat) (G : N ≃ N) (same : ∀ i, G i = entry t i)
    (l : List N) (i : N) :
    (bitmap t l).testBit i.val = true ↔ G.symm i ∈ l := by
  induction l with
  | nil => simp [bitmap]
  | cons j tail ih =>
    simp only [bitmap,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,List.mem_cons,ih,G.symm_apply_eq,same]
    rw [← Fin.ext_iff,eq_comm]

end Stabilizer
end Q6TwoAxis
end
namespace Cert26
def bits (m : Nat) := (List.range 64).filter (fun i => m.testBit i)
def adj (i : Nat) : List Nat :=
  [i ^^^ 1, i ^^^ 2, i ^^^ 4, i ^^^ 8, i ^^^ 16, i ^^^ 32]
def deg (m i : Nat) : Nat := ((adj i).filter m.testBit).length
def sep (m t : Nat) : Bool := (bits m).all fun i =>
  (adj i).all fun j => !m.testBit j || t.testBit i == t.testBit j
def tip (n t : Nat) := (List.range n).map fun i => (t >>> (6*i)) % 64
def bad (l h n p t : Nat) : Bool :=
  let xs := tip n t
  decide xs.Nodup && xs.all fun i => l.testBit i && deg h i ≤ p
def saved (m : Nat) := m = 14499974248376049297
instance (m : Nat) : Decidable (saved m) := by unfold saved; infer_instance
def separated (m a : Nat) := sep m a &&
    ((bits m).any a.testBit && ((bits m).filter a.testBit).length < 27)
def doneAt (l h k t : Nat) : Bool :=
  if k = 97 then bad l h 3 1 t
  else l == h && (if k = 96 then decide (saved l) else separated l (t % 18446744073709551616))

def run : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | fuel+1, single, lo, hi, code =>
    let k := code % 128
    let t := code >>> 7
    if k < 32 then
      if single.testBit k then
        let r := run fuel single (lo ||| (1 <<< k)) (hi &&& (18446744073709551615 ^^^ (1 <<< (k+32)))) t
        if r = 0 then 0 else
        run fuel single (lo ||| (1 <<< (k+32))) (hi &&& (18446744073709551615 ^^^ (1 <<< k))) (r-1)
      else 0
    else if k < 96 then
      let i := k - 32
      if lo.testBit i && (2 < deg lo i || deg hi i == 0) then t+1 else 0
    else if doneAt lo hi k t then
      (t >>> (if k = 97 then 18 else if k = 96 then 0 else 64)) + 1
    else 0

def result (d h i code : Nat) : Bool :=
  let single := 4294967295 ^^^ (d ||| h)
  let u := 4294967295 ^^^ h
  single.testBit i && (run 28 single ((d ||| (d <<< 32)) ||| (1 <<< i))
    ((u ||| (u <<< 32)) &&& (18446744073709551615 ^^^ (1 <<< (i+32)))) code == 1)
end Cert26
namespace Cert26
def Fits (v : Nat → Bool) (l h : Nat) :=
  (∀ i, l.testBit i → v i) ∧ ∀ i, v i → h.testBit i

def oriented (v : Nat → Bool) (S : Nat) :=
  ∀ i, i < 32 → S.testBit i →
    (v i = true ∧ v (i+32) = false) ∨ (v (i+32) = true ∧ v i = false)

theorem up {v : Nat → Bool} {l h : Nat} (e : Fits v l h)
    (bd : ∀ i, v i → i < 64) (a b : Nat) (ha : v a) (hb : v b = false) :
    Fits v (l ||| (1 <<< a)) (h &&& (18446744073709551615 ^^^ (1 <<< b))) := by
  constructor
  · intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq, Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with h' | h'
    · exact e.1 i h'
    · exact (of_decide_eq_true h' : a = i) ▸ ha
  · intro i hi
    have ne : b ≠ i := by rintro rfl; simp [hb] at hi
    change (h &&& ((2^64-1) ^^^ (1 <<< b))).testBit i = true
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,bd i hi,e.2 i hi]

theorem mon (l : List Nat) (a b : Nat → Bool) (h : ∀ i, a i → b i) :
    (l.filter a).length ≤ (l.filter b).length := by
  induction l with
  | nil => simp
  | cons i t ih =>
    have := h i
    simp only [List.filter_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | simp_all

set_option maxHeartbeats 1500000 in
theorem sound (v : Nat → Bool) (S : Nat)
    (bd : ∀ i, v i → i < 64) (one : oriented v S)
    (degree : ∀ i, v i → 1 ≤ ((adj i).filter v).length ∧ ((adj i).filter v).length ≤ 2)
    (reject : ∀ m r k t, Fits v m r → doneAt m r k t → False)
    (fuel l h code : Nat) (e : Fits v l h) : run fuel S l h code = 0 := by
  induction fuel generalizing l h code with
  | zero => rfl
  | succ fuel ih =>
    rw [run]
    dsimp only
    split
    next less =>
      split
      next hit =>
        rcases one _ less hit with ⟨a,b⟩|⟨a,b⟩
        · rw [ih _ _ _ (up e bd _ _ a b), if_pos rfl]
        · split
          · rfl
          · exact ih _ _ _ (up e bd _ _ a b)
      next => rfl
    next =>
      split
      · split
        next bad =>
          obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp bad
          have d := degree _ (e.1 _ yes)
          have small := Nat.le_trans (mon _ _ _ e.1) d.2
          have large := Nat.le_trans d.1 (mon _ _ _ e.2)
          simp only [Bool.or_eq_true,beq_iff_eq,deg] at no
          rcases no with lt|zero
          · have := of_decide_eq_true lt; omega
          · omega
        next => rfl
      · split
        next ok => exact False.elim (reject _ _ _ _ e ok)
        next => rfl
end Cert26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

abbrev Word := Fin 6 → Bool
abbrev X := Fin 27 → Word

def edge6 (x y : Word) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def seq (u : Nat) (i j : Fin 27) :=
  (i.val + 1 = j.val ∧ i.val ≠ u) ∨ (j.val + 1 = i.val ∧ j.val ≠ u)

def ordered (u : Nat) (x : X) :=
  Function.Injective x ∧ ∀ i j, edge6 (x i) (x j) ↔ seq u i j

def q (x : X) (i : Fin 27) : W := fun a => x i a.succ
def wt (x : X) (i : Fin 27) : ℤ := if x i 0 then -1 else 1

def last (u : Nat) (i : Fin 27) : ℤ :=
  (if i = 0 then 1 else 0) + (if i.val = u then 1 else 0) +
  (if i.val = u+1 then 1 else 0) + (if i = 26 then 1 else 0)

def push (x : X) (f : Fin 27 → ℤ) (v : W) : ℤ :=
  ∑ i, if q x i = v then f i else 0

def mass (x : X) := push x (fun _ => 1)
def spin (x : X) := push x (wt x)
def occ (x : X) (v : W) : ℤ := if ∃ i, q x i = v then 1 else 0
def hole (x : X) (v : W) : ℤ := 1 - occ x v
def doubl (x : X) (v : W) : ℤ := mass x v - occ x v

def flips (u : Nat) (x : X) (a : Fin 6) : ℤ :=
  ∑ i : Fin 26, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then 1 else 0
def count (u : Nat) (x : X) : ℤ := flips u x 0

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem adjPush (x : X) (f : Fin 27 → ℤ) (u : W) :
    A (push x f) u = ∑ i, if edge u (q x i) then f i else 0 := by
  unfold A push
  calc
    _ = ∑ v, ∑ i, if q x i = v then (if edge u v then f i else 0) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro v _
      by_cases h : edge u v <;> simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem adj (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 27) :
    seq u i j ↔
      (x i 0 = x j 0 ∧ edge (q x i) (q x j)) ∨
      (x i 0 ≠ x j 0 ∧ q x i = q x j) := by
  rw [← hx.2]
  constructor
  · rintro ⟨a,ne,r⟩
    cases a using Fin.cases with
    | zero => exact .inr ⟨ne,funext fun b => r _ (Fin.succ_ne_zero b)⟩
    | succ a =>
      exact .inl ⟨r 0 (Ne.symm (Fin.succ_ne_zero a)), a, ne,
        fun b hb => r b.succ (fun e => hb (Fin.succ_inj.mp e))⟩
  · rintro (⟨h,a,ne,r⟩|⟨ne,e⟩)
    · refine ⟨a.succ,ne,?_⟩
      intro b
      cases b using Fin.cases with
      | zero => exact fun _ => h
      | succ b => exact fun hb => r b (fun e => hb (congrArg Fin.succ e))
    · refine ⟨0,ne,?_⟩
      intro b
      cases b using Fin.cases with
      | zero => exact fun h => False.elim (h rfl)
      | succ b => exact fun _ => congrFun e b

theorem degree (u : Nat) (hu : u = 27) (i : Fin 27) :
    (∑ j, if seq u i j then (1 : ℤ) else 0) = 2 - last u i := by
  have prev : (∑ j : Fin 27, if j.val+1=i.val ∧ j.val ≠ u then (1:ℤ) else 0) =
      if i = 0 ∨ i.val = u+1 then 0 else 1 := by
    by_cases z : i = 0 ∨ i.val = u+1
    · have no (j : Fin 27) : ¬(j.val+1=i.val ∧ j.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 27 := ⟨i.val-1,by omega⟩
      have e (j : Fin 27) : j.val+1=i.val ∧ j.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have next : (∑ j : Fin 27, if i.val+1=j.val ∧ i.val ≠ u then (1:ℤ) else 0) =
      if i = 26 ∨ i.val = u then 0 else 1 := by
    by_cases z : i = 26 ∨ i.val = u
    · have no (j : Fin 27) : ¬(i.val+1=j.val ∧ i.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 27 := ⟨i.val+1,by omega⟩
      have e (j : Fin 27) : i.val+1=j.val ∧ i.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have split (j : Fin 27) : (if seq u i j then (1:ℤ) else 0) =
      (if i.val+1=j.val ∧ i.val ≠ u then 1 else 0) +
      (if j.val+1=i.val ∧ j.val ≠ u then 1 else 0) := by
    unfold seq
    split <;> split <;> split <;> omega
  simp only [split,Finset.sum_add_distrib,prev,next]
  unfold last
  split <;> split <;> split <;> split <;> try omega

theorem atMostTwo (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 27) (e : q x i = q x j) :
    i = j ∨ seq u i j := by
  by_cases z : x i 0 = x j 0
  · exact .inl (hx.1 (funext fun k => Fin.cases z (fun t => congrFun e t) k))
  · exact .inr ((adj u x hx i j).mpr (.inr ⟨z,e⟩))


theorem crossing (u : Nat) (x : X) (hx : ordered u x) (i : Fin 26) :
    q x i.castSucc = q x i.succ ↔ i.val ≠ u ∧ x i.castSucc 0 ≠ x i.succ 0 := by
  have a : i.castSucc.val = i.val := rfl
  have b : i.succ.val = i.val+1 := rfl
  constructor
  · intro same
    have s := atMostTwo u x hx _ _ same
    unfold seq at s
    refine ⟨by omega,fun h => ?_⟩
    have eq := hx.1 (show x i.castSucc = x i.succ from
      funext fun k => Fin.cases h (fun t => congrFun same t) k)
    omega
  · rintro ⟨h,e⟩
    exact ((adj u x hx i.castSucc i.succ).mp (.inl ⟨rfl,h⟩) |>.resolve_left fun g => e g.1).2

theorem columnTypes (u : Nat) (x : X) (hx : ordered u x) (v : W) :
    (occ x v = 0 ∧ mass x v = 0 ∧ spin x v = 0 ∧ doubl x v = 0) ∨
    (occ x v = 1 ∧ mass x v = 1 ∧ (spin x v = -1 ∨ spin x v = 1) ∧ doubl x v = 0) ∨
    (occ x v = 1 ∧ mass x v = 2 ∧ spin x v = 0 ∧ doubl x v = 1) := by
  by_cases two : ∃ i : Fin 26, q x i.castSucc = v ∧ q x i.succ = v
  · right; right
    obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 27) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
        unfold seq at l r
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        omega
      · rintro (rfl|rfl) <;> assumption
    have pushTwo (f : Fin 27 → ℤ) : push x f v = f i.castSucc + f i.succ := by
      unfold push
      have eq (j : Fin 27) : (if q x j = v then f j else 0) =
        (if j = i.castSucc then f j else 0) + (if j = i.succ then f j else 0) := by
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        have e := sites j
        by_cases l : j = i.castSucc
        · have r : j ≠ i.succ := by omega
          rw [if_pos (e.mpr (.inl l)), if_pos l, if_neg r, add_zero]
        by_cases r : j = i.succ
        · rw [if_pos (e.mpr (.inr r)),if_neg l,if_pos r,zero_add]
        rw [if_neg (fun h => (e.mp h).elim l r),if_neg l,if_neg r,zero_add]
      simp only [eq,Finset.sum_add_distrib,Fintype.sum_ite_eq']

    have ne := ((crossing u x hx i).mp (hi.trans hj.symm)).2
    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    refine ⟨oe,me,?_,by unfold doubl; rw [me,oe]; decide⟩
    unfold spin; rw [pushTwo]; unfold wt
    cases h : x i.castSucc 0 <;> cases e : x i.succ 0 <;>
      simp only [e,h] at ne <;> first | contradiction | decide
  have notBoth (i : Fin 26) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
  by_cases yes : ∃ i, q x i = v
  · right; left
    obtain ⟨i,hi⟩ := yes
    have unique (j) : q x j = v ↔ j=i := by
      refine ⟨?_, fun h => h.symm ▸ hi⟩
      intro h
      rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
      · exact eq
      · let k : Fin 26 := ⟨j.val,by omega⟩
        have a : k.castSucc = j := Fin.ext rfl
        have b : k.succ = i := Fin.ext e.1
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
      · let k : Fin 26 := ⟨i.val,by omega⟩
        have a : k.castSucc = i := Fin.ext rfl
        have b : k.succ = j := Fin.ext e.1
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨hi,h⟩))
    have singleton (f) : push x f v = f i := by simp only [push,unique,Fintype.sum_ite_eq']
    have me : mass x v = 1 := singleton _
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    refine ⟨oe,me,?_,by unfold doubl; rw [me,oe]; decide⟩
    unfold spin
    rw [singleton]
    unfold wt; split <;> simp
  · left
    have never (i) : q x i ≠ v := fun e => yes ⟨i,e⟩
    have me : mass x v = 0 := by simp [mass,push,never]
    have oe : occ x v = 0 := if_neg yes
    exact ⟨oe,me,by simp [spin,push,never],by unfold doubl; rw [me,oe]; decide⟩

end Q6TwoAxis.Pair26
end
namespace Cert26.L
def budget (m i : Nat) : Nat := if m.testBit i then 1 else 2
def low (m l h i : Nat) := l.testBit i && deg h i < budget m i
def out (m l h k t : Nat) : Bool :=
  let i := t % 64
  let j := (t >>> 6) % 64
  if k = 64 then (bits h).length < 25
  else if k = 65 then 25 < (bits l).length
  else if k = 66 then l.testBit i && budget m i < deg l i
  else
    let p := (t >>> 12) % 64
    i ≤ j && j ≤ p && i < p && low m l h i && low m l h j && low m l h p &&
      (i != j || deg h i + 1 < budget m i) && (j != p || deg h j + 1 < budget m j)

def verify : Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_ => 0
  | fuel+1,m,l,h,c =>
    let k := c%128
    let t := c >>> 7
    if k < 64 then
      let r := verify fuel m (l ||| (1 <<< k)) h t
      if r = 0 then 0 else
      verify fuel m l (h &&& (18446744073709551615 ^^^ (1 <<< k))) (r-1)
    else if out m l h k t then
      (t >>> (if k ≤ 65 then 0 else if k ≤ 67 then 6 else 18)) + 1
    else 0

structure Valid (m : Nat) (v : Nat → Bool) (b z : Nat) : Prop where
  bd : ∀ i, v i → i < 64
  size : ((List.range 64).filter v).length = 25
  upper : ∀ i, v i → ((adj i).filter v).length ≤ budget m i
  lower : ∀ i, v i → budget m i ≤ ((adj i).filter v).length + (if i = b then 1 else 0) + (if i = z then 1 else 0)

theorem noOut {m b z : Nat} {v : Nat → Bool} (good : Valid m v b z)
    (l h k t : Nat) (fit : Fits v l h) (e : out m l h k t) : False := by
  have ge (i : Nat) (hi : l.testBit i) : budget m i ≤ deg h i + (if i = b then 1 else 0) + (if i = z then 1 else 0) :=
    (good.lower i (fit.1 _ hi)).trans (Nat.add_le_add_right (Nat.add_le_add_right (mon _ _ _ fit.2) _) _)
  have eq (i : Nat) (hit : low m l h i) : (i = b ∨ i = z) ∧ (deg h i + 1 < budget m i → i = b ∧ i = z) := by
    obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp hit
    have w := ge i a
    have y := of_decide_eq_true d
    split_ifs at w <;> omega
  unfold out at e
  dsimp only at e
  split at e
  · have z : 25 ≤ (bits h).length := good.size ▸ mon _ _ _ fit.2
    exact Nat.not_lt_of_ge z (of_decide_eq_true e)
  split at e
  · have z : (bits l).length ≤ 25 := (mon _ _ _ fit.1).trans good.size.le
    exact Nat.not_lt_of_ge z (of_decide_eq_true e)
  split at e
  · obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp e
    exact Nat.not_lt_of_ge ((mon _ _ _ fit.1).trans (good.upper _ (fit.1 _ a))) (of_decide_eq_true d)
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨a,d⟩,f⟩,gi⟩,gj⟩,gp⟩,r⟩,s⟩ := e
  have x := eq _ gi
  have y := eq _ gj
  have w := eq _ gp
  omega

theorem impossible {m b z : Nat} {v : Nat → Bool} (good : Valid m v b z)
    (fuel l h c : Nat) (fit : Fits v l h) : verify fuel m l h c = 0 := by
  induction fuel generalizing l h c with
  | zero => rfl
  | succ fuel ih =>
    rw [verify]
    dsimp only
    split
    · by_cases a : v (c%128)
      · have inc : Fits v (l ||| (1 <<< (c%128))) h := by
          refine ⟨?_,fit.2⟩
          intro i hi
          rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
          rcases Bool.or_eq_true_iff.mp hi with h'|h'
          · exact fit.1 _ h'
          · exact (of_decide_eq_true h' : c%128 = i) ▸ a
        rw [ih _ _ _ inc,if_pos rfl]
      split
      · rfl
      · refine ih _ _ _ ⟨fit.1,?_⟩
        intro i hi
        have ne : c%128 ≠ i := fun e => a (e.symm ▸ hi)
        change (h &&& ((2^64-1) ^^^ (1 <<< (c%128)))).testBit i = true
        rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
          Nat.one_mul,Nat.testBit_two_pow]
        simp [ne,good.bd i hi,fit.2 i hi]
    · split
      next e => exact False.elim (noOut good _ _ _ _ fit e)
      next => rfl
end Cert26.L
namespace Cert26.L.Pair25
def available (l h m i : Nat) : Bool :=
  h.testBit i && (l.testBit i ||
    (deg l i ≤ 2 && (adj i).all fun j => !l.testBit j || deg l j < budget m j))

theorem preserves {v : Nat → Bool} {l h m : Nat}
    (fit : Fits v l h) (bd : ∀ i, v i → i < 64)
    (upper : ∀ i, v i → ((adj i).filter v).length ≤ budget m i) :
    ∀ i, v i → available l h m i := by
  intro i vi
  refine Bool.and_eq_true_iff.mpr ⟨fit.2 _ vi, Bool.or_eq_true_iff.mpr ?_⟩
  by_cases hit : l.testBit i
  · exact .inl hit
  have le := (mon _ _ _ fit.1).trans (upper _ vi)
  have cap : budget m i ≤ 2 := by unfold budget; split <;> decide
  refine .inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (le.trans cap),List.all_eq_true.mpr ?_⟩)
  intro j hj
  by_cases e : l.testBit j
  · have vj := fit.1 _ e
    have sym : ∀ a b : Fin 64, b.val ∈ adj a.val → a.val ∈ adj b.val := by decide +kernel
    have n : ∀ a : Fin 64, (adj a.val).Nodup := by decide +kernel
    have s : i :: (adj j).filter l.testBit ⊆ (adj j).filter v := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|t
      · exact List.mem_filter.mpr ⟨sym ⟨_,bd _ vi⟩ ⟨_,bd j vj⟩ hj,vi⟩
      obtain ⟨a,b⟩ := List.mem_filter.mp t
      exact List.mem_filter.mpr ⟨a,fit.1 z b⟩
    have nd := List.nodup_cons.mpr ⟨show i ∉ (adj j).filter l.testBit from
      fun u => hit (List.mem_filter.mp u).2,(n ⟨_,bd _ vj⟩).filter _⟩
    exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (show deg l j < budget m j from
      (nd.length_le_of_subset s).trans (upper _ vj))))
  · simp [e]

theorem quota {v : Nat → Bool} {l h m : Nat}
    (fit : Fits v l h) (bd : ∀ i, v i → i < 64)
    (upper : ∀ i, v i → ((adj i).filter v).length ≤ budget m i)
    (color : List Nat) (eq : (color.filter v).length = 13) :
    (color.filter l.testBit).length ≤ 13 ∧ 13 ≤ (color.filter (available l h m)).length := by
  rw [←eq]
  exact ⟨mon _ _ _ fit.1, mon _ _ _ (preserves fit bd upper)⟩
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def shade (i : Nat) := (7608434000728254870 : Nat).testBit i
def track (t : Fin 26 → Nat) (i : Nat) := decide (∃ j, t j = i)
def pool (c : Bool) := (List.range 64).filter fun i => shade i == c

theorem flip : ∀ i : Fin 64, ∀ j ∈ adj i.val, shade i.val = !shade j := by decide +kernel
theorem demand (t : Fin 26 → Nat) (inj : Function.Injective t) (bd : ∀ i, t i < 64)
    (steps : ∀ i j : Fin 26, i.val+1 = j.val → shade (t i) = !shade (t j)) (c : Bool) :
    ((pool c).filter (track t)).length = 13 := by
  have alt (i : Fin 26) : shade (t i) = (shade (t 0) ^^ decide (i.val % 2 = 1)) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := steps i.castSucc i.succ rfl
      rw [ih] at h
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      cases a : shade (t 0) <;> cases b : shade (t i.succ) <;> simp [a,b] at h ⊢ <;> omega
  let s := (List.finRange 26).filter fun i => shade (t i) == c
  have same (z) : z ∈ (pool c).filter (track t) ↔ z ∈ s.map t := by
    simp only [pool,track,s,List.mem_map,List.mem_filter,List.mem_range,beq_iff_eq,decide_eq_true_eq,List.mem_finRange,true_and]
    constructor
    · rintro ⟨⟨_,e⟩,i,rfl⟩
      exact ⟨i,e,rfl⟩
    · rintro ⟨i,e,rfl⟩
      exact ⟨⟨bd i,e⟩,i,rfl⟩
  have a : ((pool c).filter (track t)).Nodup := ((List.nodup_range).filter _).filter _
  have b := ((List.nodup_finRange 26).filter (fun i => shade (t i) == c)).map inj
  have eq : ((pool c).filter (track t)).length = (s.map t).length :=
    Nat.le_antisymm (a.length_le_of_subset (fun z hz => (same z).mp hz)) (b.length_le_of_subset (fun z hz => (same z).mpr hz))
  rw [eq,List.length_map]
  have count : ∀ d e : Bool, ((List.finRange 26).filter fun i => (d ^^ decide (i.val % 2 = 1)) == e).length = 13 := by decide +kernel
  unfold s
  have fe : (fun i : Fin 26 => shade (t i) == c) = (fun i : Fin 26 => (shade (t 0) ^^ decide (i.val % 2 = 1)) == c) := funext fun i => congrArg (· == c) (alt i)
  rw [fe]
  exact count _ _
end Cert26.L.Pair25
namespace Cert26.L.Pair25

theorem opposite (x : Fin 26 → Nat) (bd : ∀ i, x i < 64)
    (ord : ∀ i j : Fin 26, i.val + 1 = j.val → x j ∈ adj (x i)) :
    shade (x 0) = !shade (x 25) := by
  have alt (i : Fin 26) : shade (x i) = (shade (x 0) ^^ decide (i.val % 2 = 1)) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := flip ⟨_,bd i.castSucc⟩ _ (ord i.castSucc i.succ rfl)
      change shade (x i.castSucc) = !shade (x i.succ) at h
      rw [ih] at h
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      cases a : shade (x 0) <;> cases b : shade (x i.succ) <;> simp [a,b] at h ⊢ <;> omega
  rw [alt 25]; simp

theorem pairedQuota (x y : Fin 26 → Nat) (a : Nat)
    (hx : ∀ i, x i < 64) (hy : ∀ i, y i < 64) (inj : Function.Injective y)
    (ord : ∀ i j : Fin 26, i.val + 1 = j.val → x j ∈ adj (x i))
    (outer : ∀ i j : Fin 26, i.val + 1 = j.val → i.val ≠ a → y j ∈ adj (y i))
    (left : ∀ i : Fin 26, i.val = a → y i = x 0)
    (right : ∀ j : Fin 26, j.val = a+1 → y j = x 25)
    {l h m : Nat} (fit : Fits (track y) l h)
    (upper : ∀ i, track y i → ((adj i).filter (track y)).length ≤ budget m i)
    (c : Bool) :
    ((pool c).filter l.testBit).length ≤ 13 ∧ 13 ≤ ((pool c).filter (available l h m)).length := by
  have bd (i) (hit : track y i) : i < 64 := by
    obtain ⟨j,rfl⟩ := of_decide_eq_true hit
    exact hy j
  apply quota fit bd upper
  apply demand y inj hy
  intro i j s
  by_cases e : i.val = a
  · rw [left i e,right j (by omega)]
    exact opposite x hx ord
  exact flip ⟨_,hy i⟩ _ (outer i j s e)
end Cert26.L.Pair25
noncomputable section
open scoped Classical
namespace Cert26.L.Pair25
open Cert26 Cert26.L

def along (b : Nat) (i j : Fin 26) :=
  (i.val + 1 = j.val ∧ i.val ≠ b) ∨ (j.val + 1 = i.val ∧ j.val ≠ b)
instance (b : Nat) (i j : Fin 26) : Decidable (along b i j) := by unfold along; infer_instance
def mark (b : Nat) (i : Fin 26) := i.val = b ∨ i.val = b+1
instance (b : Nat) (i : Fin 26) : Decidable (mark b i) := by unfold mark; infer_instance
def deg26 (b : Nat) (i : Fin 26) :=
  ((List.finRange 26).filter fun j => decide (along b i j)).length

set_option maxHeartbeats 35000000 in
theorem ranges : ∀ b : Fin 26, b.val ≤ 24 → ∀ i : Fin 26,
    let y := if mark b.val i then 1 else 2
    deg26 b.val i ≤ y ∧ y ≤ deg26 b.val i + (if i = 0 then 1 else 0) + (if i = 25 then 1 else 0) := by decide +kernel

theorem lengths {α : Type} {s t : List α} (a : s.Nodup) (b : t.Nodup) (h : ∀ z, z ∈ s ↔ z ∈ t) :
    s.length = t.length :=
  Nat.le_antisymm (a.length_le_of_subset (fun z e => (h z).mp e))
    (b.length_le_of_subset (fun z e => (h z).mpr e))

structure Tight (m : Nat) (v : Nat → Bool) (b z : Nat) : Prop where
  bd : ∀ i, v i → i < 64
  size : ((List.range 64).filter v).length = 26
  upper : ∀ i, v i → ((adj i).filter v).length ≤ budget m i
  lower : ∀ i, v i → budget m i ≤ ((adj i).filter v).length + (if i = b then 1 else 0) + (if i = z then 1 else 0)

theorem good (t : Fin 26 → Nat) (b m : Nat) (bb : b ≤ 24)
    (inj : Function.Injective t) (bd : ∀ i, t i < 64)
    (link : ∀ i j, t j ∈ Cert26.adj (t i) ↔ along b i j)
    (pins : ∀ i, m.testBit (t i) = true ↔ mark b i) :
    Tight m (track t) (t 0) (t 25) := by
  have nd : ((List.finRange 26).map t).Nodup := (List.nodup_finRange _).map inj
  have inside (z) (hz : track t z) : z < 64 := by
    obtain ⟨i,rfl⟩ := of_decide_eq_true hz
    exact bd i
  have both (i : Fin 26) :
      ((Cert26.adj (t i)).filter (track t)).length ≤ budget m (t i) ∧
      budget m (t i) ≤ ((Cert26.adj (t i)).filter (track t)).length + (if t i = t 0 then 1 else 0) + (if t i = t 25 then 1 else 0) := by
    have n : ∀ x : Fin 64, (Cert26.adj x.val).Nodup := by decide +kernel
    let l := (List.finRange 26).filter fun j => decide (along b i j)
    have eq : ((Cert26.adj (t i)).filter (track t)).length = (l.map t).length := by
      refine lengths ((n ⟨_,bd i⟩).filter _) (((List.nodup_finRange _).filter _).map inj) ?_
      intro z
      simp only [List.mem_filter,track,decide_eq_true_eq,List.mem_map,l,List.mem_finRange,true_and]
      constructor
      · rintro ⟨a,j,rfl⟩
        exact ⟨j,(link i j).mp a,rfl⟩
      · rintro ⟨j,h,rfl⟩
        exact ⟨(link _ _).mpr h,j,rfl⟩
    rw [eq,List.length_map,budget]
    simp only [pins]
    have w := ranges ⟨b,by omega⟩ bb i
    simpa [l,deg26,inj.eq_iff] using w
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

end Cert26.L.Pair25
end
namespace Cert26.L.Pair25
structure ValidPair (m : Nat) (v : Nat → Bool) (b z : Nat) : Prop extends Tight m v b z where
  ends : shade b = !shade z
  balanced : ∀ c, ((pool c).filter v).length = 13

theorem fromRuns (x y : Fin 26 → Nat) (a m : Nat) (ha : a ≤ 24)
    (hx : ∀ i, x i < 64) (hy : ∀ i, y i < 64) (inj : Function.Injective y)
    (ord : ∀ i j : Fin 26, i.val + 1 = j.val → x j ∈ adj (x i))
    (outer : ∀ i j, y j ∈ adj (y i) ↔ along a i j)
    (left : ∀ i : Fin 26, i.val = a → y i = x 0)
    (right : ∀ j : Fin 26, j.val = a+1 → y j = x 25)
    (pins : ∀ i, m.testBit (y i) = true ↔ mark a i) :
    ValidPair m (track y) (y 0) (y 25) := by
  have steps (i j : Fin 26) (s : i.val+1 = j.val) : shade (y i) = !shade (y j) := by
    by_cases e : i.val = a
    · rw [left i e,right j (by omega)]
      exact opposite x hx ord
    exact flip ⟨_,hy i⟩ _ ((outer i j).mpr (.inl ⟨s,e⟩))
  refine ⟨good y a m ha inj hy outer pins,?_,demand y inj hy steps⟩
  have r (i : Fin 26) : shade (y i) = (shade (y 0) ^^ decide (i.val % 2 = 1)) := by
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      have h := steps j.castSucc j.succ rfl
      rw [ih] at h
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      cases g : shade (y 0) <;> cases f : shade (y j.succ) <;> simp [g,f] at h ⊢ <;> omega
  rw [r 25]; simp

variable {m l h b z : Nat} {v : Nat → Bool}
theorem sameFull {s : List Nat} (nd : s.Nodup) {a c : Nat → Bool}
    (sub : ∀ i, a i → c i) (eq : (s.filter c).length ≤ (s.filter a).length)
    {i : Nat} (hi : i ∈ s) (ci : c i) : a i := by
  by_contra no
  have dis : i ∉ s.filter a := fun e => no (List.mem_filter.mp e).2
  have t : i :: s.filter a ⊆ s.filter c := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|r
    · exact List.mem_filter.mpr ⟨hi,ci⟩
    obtain ⟨u,w⟩ := List.mem_filter.mp r
    exact List.mem_filter.mpr ⟨u,sub _ w⟩
  have n := (List.nodup_cons.mpr ⟨dis,nd.filter _⟩).length_le_of_subset t
  simp only [List.length_cons] at n
  omega

theorem fullPool (p : ValidPair m v b z) (fit : Fits v l h) (i : Nat) (bi : i < 64)
    (eq : ((pool (shade i)).filter h.testBit).length ≤ 13) (hi : h.testBit i) : v i := by
  refine sameFull (s := pool (shade i)) ((List.nodup_range).filter _) fit.2 ?_ ?_ hi
  · rw [p.balanced]; exact eq
  · simp [pool,bi]

theorem saturatedPool (p : ValidPair m v b z) (fit : Fits v l h) (i : Nat)
    (eq : 13 ≤ ((pool (shade i)).filter l.testBit).length) (vi : v i) : l.testBit i := by
  refine sameFull (s := pool (shade i)) ((List.nodup_range).filter _) fit.1 ?_ ?_ vi
  · rw [p.balanced]; exact eq
  · simp [pool,p.bd i vi]

theorem shortEnd (p : ValidPair m v b z) (fit : Fits v l h) {i : Nat}
    (hit : l.testBit i) (e : deg h i < budget m i) : i = b ∨ i = z := by
  have low := p.lower i (fit.1 _ hit)
  have up : ((adj i).filter v).length ≤ deg h i := mon _ _ _ fit.2
  split_ifs at low <;> omega

theorem deficit (p : ValidPair m v b z) (fit : Fits v l h) {i j : Nat}
    (a : l.testBit i) (c : l.testBit j) (color : shade i = shade j)
    (ei : deg h i < budget m i) (ej : deg h j < budget m j) : i = j := by
  have ne : shade b ≠ shade z := by rw [p.ends]; cases shade z <;> decide
  rcases shortEnd p fit a ei with rfl|rfl <;> rcases shortEnd p fit c ej with u|u <;> grind

theorem forceNeighbor (p : ValidPair m v b z) (fit : Fits v l h) {i j k : Nat}
    (a : l.testBit i) (c : l.testBit j) (color : shade i = shade j) (ne : i ≠ j)
    (ei : deg h i < budget m i) (ej : deg h j ≤ budget m j)
    (adjacent : k ∈ adj j) (avail : h.testBit k) : v k := by
  have diff : shade b ≠ shade z := by rw [p.ends]; cases shade z <;> decide
  have e := shortEnd p fit a ei
  have jb : j ≠ b := by grind
  have jz : j ≠ z := by grind
  have bound := p.lower j (fit.1 j c)
  simp only [if_neg jb,if_neg jz,Nat.add_zero] at bound
  have nd : ∀ x : Fin 64, (adj x.val).Nodup := by decide +kernel
  exact sameFull (nd ⟨_,p.bd _ (fit.1 _ c)⟩) fit.2 (ej.trans bound) adjacent avail
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def dirs : List Nat := [1,2,4,8,16,32]
def stripe (d : Nat) : Nat := (2^64-1) / (2^d+1)
def permute (x d : Nat) := ((x >>> d) &&& stripe d) ||| ((x &&& stripe d) <<< d)
def moveIdx (i d : Nat) := if (stripe d).testBit i then i+d else i-d
theorem moves : ∀ i : Fin 64, ∀ d ∈ dirs,
    (moveIdx i.val d = i.val ^^^ d) ∧
    ((stripe d).testBit i.val = true ↔ ¬ (d ≤ i.val ∧ (stripe d).testBit (i.val-d))) := by
  decide +kernel

theorem shift (x i d : Nat) (hi : i < 64) (hd : d ∈ dirs) :
    (permute x d).testBit i = x.testBit (i ^^^ d) := by
  have t := moves ⟨i,hi⟩ d hd
  change moveIdx i d = i ^^^ d ∧ ((stripe d).testBit i = true ↔ ¬ (d ≤ i ∧ (stripe d).testBit (i-d))) at t
  rw [←t.1]
  simp only [permute,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,moveIdx]
  cases a : (stripe d).testBit i <;> cases b : (stripe d).testBit (i-d) <;>
    by_cases r : d ≤ i <;> simp [a,b,r,Nat.add_comm] at *

def layers : List Nat → Nat × Nat × Nat
  | [] => (0,0,0)
  | x::xs =>
    let (a,b,c) := layers xs
    (x ||| a,(x &&& a) ||| b,(x &&& b) ||| c)

theorem bitLayers (l : List Nat) (i : Nat) :
    let n := (l.filter (fun x => x.testBit i)).length
    ((layers l).1.testBit i ↔ 1 ≤ n) ∧
    ((layers l).2.1.testBit i ↔ 2 ≤ n) ∧
    ((layers l).2.2.testBit i ↔ 3 ≤ n) := by
  induction l with
  | nil => simp [layers]
  | cons x l ih =>
    dsimp only at *
    rw [layers]
    cases h : layers l with
    | mk a bc =>
      cases bc with
      | mk b c =>
        rw [h] at ih
        dsimp only at ih ⊢
        cases e : x.testBit i <;>
          simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
            List.filter_cons,e,↓reduceIte,List.length_cons,ih.1,ih.2.1,ih.2.2] <;> simp ; omega

def counts (x : Nat) := layers (dirs.map (permute x))
theorem counts_ok (x i : Nat) (hi : i < 64) :
    ((counts x).1.testBit i ↔ 1 ≤ deg x i) ∧
    ((counts x).2.1.testBit i ↔ 2 ≤ deg x i) ∧
    ((counts x).2.2.testBit i ↔ 3 ≤ deg x i) := by
  have eq (s : List Nat) (sub : s ⊆ dirs) :
      ((s.map (permute x)).filter (fun y => y.testBit i)).length =
      ((s.map (fun d => i ^^^ d)).filter x.testBit).length := by
    induction s with
    | nil => rfl
    | cons d s ih =>
      have t := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.filter_cons,shift x i d hi (sub (by simp))]
      split <;> simp [t]
  have r := bitLayers (dirs.map (permute x)) i
  dsimp only at r
  rw [eq dirs (fun _ h => h)] at r
  exact r

def mask : Nat := 18446744073709551615
def dropBits (a b : Nat) := (a &&& mask) &&& (mask ^^^ b)
theorem drops {a b i : Nat} (hi : i < 64) :
    (dropBits a b).testBit i ↔ a.testBit i ∧ ¬ b.testBit i := by
  change ((a &&& (2^64-1)) &&& ((2^64-1) ^^^ b)).testBit i = true ↔ _
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]; simp [hi]
def reached (m : Nat) (c : Nat × Nat × Nat) := (m &&& c.1) ||| c.2.1
def overCap25 (m : Nat) (c : Nat × Nat × Nat) := (m &&& c.2.1) ||| c.2.2
theorem reached_ok (m x i : Nat) (hi : i < 64) :
    (reached m (counts x)).testBit i ↔ budget m i ≤ deg x i := by
  obtain ⟨a,b,_⟩ := counts_ok x i hi
  simp only [reached,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,a,b,budget]
  cases m.testBit i <;> simp ; omega
theorem over_ok (m x i : Nat) (hi : i < 64) :
    (overCap25 m (counts x)).testBit i ↔ budget m i < deg x i := by
  obtain ⟨_,a,b⟩ := counts_ok x i hi
  simp only [overCap25,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,a,b,budget]
  cases m.testBit i <;> simp <;> omega

def shrink (m l h : Nat) :=
  let c := counts l
  let full := l &&& reached m c
  dropBits h (c.2.2 ||| dropBits (counts full).1 l)

variable {m l h b z : Nat} {v : Nat → Bool}
theorem shrink_ok (p : ValidPair m v b z) (fit : Fits v l h) :
    Fits v l (shrink m l h) := by
  refine ⟨fit.1,?_⟩
  intro i vi
  have hi := p.bd i vi
  have a := preserves fit p.bd p.upper i vi
  have up := (mon _ _ _ fit.1).trans (p.upper i vi)
  change deg l i ≤ budget m i at up
  have ub : budget m i ≤ 2 := by unfold budget; split <;> decide
  refine (drops hi).mpr ⟨fit.2 _ vi,?_⟩
  rw [Nat.testBit_or,Bool.or_eq_true,(counts_ok l i hi).2.2,drops hi]
  rintro (e|⟨e,ne⟩)
  · omega
  rw [(counts_ok _ i hi).1] at e
  obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos e
  obtain ⟨adjacent,hit⟩ := List.mem_filter.mp hj
  rw [Nat.testBit_and,Bool.and_eq_true] at hit
  have avail := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).2).resolve_left ne
  have lt := List.all_eq_true.mp (Bool.and_eq_true_iff.mp avail).2 j adjacent
  have ge := (reached_ok m l j (p.bd j (fit.1 j hit.1))).mp hit.2
  simp [hit.1] at lt
  omega
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def tint (c : Bool) : Nat := if c then 7608434000728254870 else 10838310072981296745
theorem tint_ok (i : Nat) (hi : i < 64) (c : Bool) : (tint c).testBit i ↔ shade i = c := by
  have t : ∀ i : Fin 64, ∀ c, (tint c).testBit i.val ↔ shade i.val = c := by decide +kernel
  exact t ⟨i,hi⟩ c

def owing (m l h : Nat) := dropBits l (reached m (counts h))
def needy (m l h : Nat) := dropBits l (overCap25 m (counts h))
def bill (q : Nat) (c : Bool) := q &&& tint c
def once (q : Nat) := q &&& (q-1) == 0
def urgent (m l h : Nat) :=
  let a := owing m l h
  let r := (if bill a true == 0 then 0 else tint true) |||
           (if bill a false == 0 then 0 else tint false)
  needy m l h &&& r
def grow (m l h : Nat) := l ||| ((h &&& mask) &&& (counts (urgent m l h)).1)
variable {m l h b z : Nat} {v : Nat → Bool}

theorem existsBit {q : Nat} (ne : q ≠ 0) : ∃ i, q.testBit i := by
  by_contra! e
  apply ne
  exact Nat.eq_of_testBit_eq (fun i => by simp [e i])

theorem boundDrop {x y i : Nat} (e : (dropBits x y).testBit i) : i < 64 := by
  have t := (Bool.and_eq_true_iff.mp (Nat.testBit_and _ _ _ ▸ e : ((x &&& mask).testBit i && (mask ^^^ y).testBit i) = true)).1
  change (x &&& (2^64-1)).testBit i = true at t
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one] at t
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp t).2

theorem owing_ok {i : Nat} {c : Bool} (hit : (bill (owing m l h) c).testBit i) :
    l.testBit i ∧ deg h i < budget m i ∧ shade i = c := by
  rw [bill,Nat.testBit_and,Bool.and_eq_true] at hit
  have hi := boundDrop hit.1
  rw [owing,drops hi,reached_ok m h i hi,tint_ok i hi,not_le] at hit
  exact ⟨hit.1.1,hit.1.2,hit.2⟩

theorem oneDebt (p : ValidPair m v b z) (fit : Fits v l h) (c : Bool) :
    once (bill (owing m l h) c) := by
  generalize eq : bill (owing m l h) c = q
  by_cases e : q = 0
  · simp [once,e]
  obtain ⟨i,hi⟩ := existsBit e
  have be := owing_ok (eq.symm ▸ hi : (bill (owing m l h) c).testBit i)
  have qe : q = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow]
    by_cases ij : i = j
    · subst j; simp [hi]
    have hj : ¬ q.testBit j := by
      intro hj
      have r := owing_ok (eq.symm ▸ hj : (bill (owing m l h) c).testBit j)
      exact ij (deficit p fit be.1 r.1 (be.2.2.trans r.2.2.symm) be.2.1 r.2.1)
    simp [ij,hj]
  rw [qe,once,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases eq : i = j <;> simp [eq]

theorem urgent_ok {j : Nat} (hj : (urgent m l h).testBit j) :
    l.testBit j ∧ deg h j ≤ budget m j ∧ ∃ i, l.testBit i ∧ shade i = shade j ∧ deg h i < budget m i := by
  unfold urgent at hj
  dsimp only at hj
  rw [Nat.testBit_and,Bool.and_eq_true] at hj
  have lt := boundDrop hj.1
  rw [needy,drops lt,over_ok m h j lt,not_lt,Nat.testBit_or,Bool.or_eq_true] at hj
  refine ⟨hj.1.1,hj.1.2,?_⟩
  have f (c : Bool) (e : (if bill (owing m l h) c == 0 then 0 else tint c).testBit j) :
      ∃ i, l.testBit i ∧ shade i = shade j ∧ deg h i < budget m i := by
    split at e
    · simp at e
    next n =>
      obtain ⟨i,h⟩ := existsBit (mt (beq_iff_eq.mpr) n)
      have r := owing_ok h
      exact ⟨i,r.1,r.2.2.trans ((tint_ok j lt c).mp e).symm,r.2.1⟩
  exact hj.2.elim (f true) (f false)

theorem grow_ok (p : ValidPair m v b z) (fit : Fits v l h) :
    Fits v (grow m l h) h := by
  refine ⟨?_,fit.2⟩
  intro k hit
  rw [grow,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at hit
  rcases hit with a|⟨hh,near⟩
  · exact fit.1 _ a
  change (h &&& (2^64-1)).testBit k = true at hh
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true] at hh
  have kt : k < 64 := of_decide_eq_true hh.2
  have hk := hh.1
  rw [(counts_ok _ k kt).1] at near
  obtain ⟨j,t⟩ := List.exists_mem_of_length_pos near
  obtain ⟨kj,must⟩ := List.mem_filter.mp t
  obtain ⟨jl,degj,i,il,col,lowi⟩ := urgent_ok must
  have jb := p.bd j (fit.1 _ jl)
  have sym : ∀ a b : Fin 64, b.val ∈ adj a.val → a.val ∈ adj b.val := by decide +kernel
  have aj := sym ⟨_,kt⟩ ⟨_,jb⟩ kj
  by_cases eq : i = j
  · subst i
    have diff : b ≠ z := by
      intro e
      have w := p.ends
      rw [e] at w
      cases shade z <;> simp_all
    have low := p.lower j (fit.1 _ jl)
    have nd : ∀ x : Fin 64, (adj x.val).Nodup := by decide +kernel
    have ge : deg h j ≤ ((adj j).filter v).length := by split_ifs at low <;> omega
    exact sameFull (nd ⟨_,jb⟩) fit.2 ge aj hk
  exact forceNeighbor p fit il jl col eq lowi degj aj hk
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def sparse : Nat → Nat
  | 0 => 0
  | n+1 => 1+256*sparse n

def lane (n x : Nat) := (x &&& sparse n) % 255
theorem lane_ok (n x : Nat) (le : n ≤ 8) :
    lane n x = ((List.range n).filter fun j => x.testBit (j*8)).length := by
  induction n generalizing x with
  | zero => simp [lane,sparse]
  | succ n ih =>
    have q := ih (x / 256) (by omega)
    have b := List.length_filter_le (fun j => (x / 256).testBit (j*8)) (List.range n)
    rw [List.length_range] at b
    have lo : (x &&& sparse (n+1)) % 256 = x%2 := by
      change (x &&& sparse (n+1)) % 2^8 = _
      rw [Nat.and_mod_two_pow]
      change x%256 &&& ((1+256*sparse n)%256) = _
      rw [show (1+256*sparse n)%256 = 1 by omega,Nat.and_one_is_mod]
      omega
    have hi : (x &&& sparse (n+1)) / 256 = (x/256 &&& sparse n) := by
      change (x &&& sparse (n+1)) / 2^8 = _
      rw [Nat.and_div_two_pow]
      change (x/256 &&& ((1+256*sparse n)/256)) = _
      rw [show (1+256*sparse n)/256 = sparse n by omega]
    have tt : (fun j : Nat => x.testBit ((j+1)*8)) = fun j => (x/256).testBit (j*8) := by
      funext j
      rw [show x/256 = x >>> 8 by rw [Nat.shiftRight_eq_div_pow]]
      rw [Nat.testBit_shiftRight,show (j+1)*8 = 8+j*8 by omega]
    rw [List.range_succ_eq_map,List.filter_cons,List.filter_map]
    simp only [Function.comp_def,Nat.succ_eq_add_one,tt,Nat.zero_mul,Nat.testBit_zero]
    unfold lane at *
    split <;> simp_all only [List.length_cons,List.length_map,decide_eq_true_eq] <;> omega

def cells (j : Nat) := (List.range 8).map fun i => j + i*8
def rows := cells 0 ++ cells 1 ++ cells 2 ++ cells 3 ++ cells 4 ++ cells 5 ++ cells 6 ++ cells 7
def pop (x : Nat) :=
  (x &&& 72340172838076673) % 255 +
  ((x >>> 1) &&& 72340172838076673) % 255 +
  ((x >>> 2) &&& 72340172838076673) % 255 +
  ((x >>> 3) &&& 72340172838076673) % 255 +
  ((x >>> 4) &&& 72340172838076673) % 255 +
  ((x >>> 5) &&& 72340172838076673) % 255 +
  ((x >>> 6) &&& 72340172838076673) % 255 +
  ((x >>> 7) &&& 72340172838076673) % 255

theorem pop_ok (x : Nat) : pop x = (rows.filter x.testBit).length := by
  have t (j : Nat) : ((x >>> j) &&& 72340172838076673) % 255 = ((cells j).filter x.testBit).length := by
    change lane 8 (x >>> j) = _
    rw [lane_ok _ _ (by decide),cells,List.filter_map,List.length_map]
    simp only [Function.comp_def,Nat.testBit_shiftRight]
  have z := t 0
  rw [Nat.shiftRight_zero] at z
  simp only [pop,rows,List.filter_append,List.length_append,z,t]

def fast (c : Bool) (x : Nat) := pop (x &&& tint c)
theorem fast_ok (c : Bool) (x : Nat) :
    fast c x = ((pool c).filter x.testBit).length := by
  rw [fast,pop_ok]
  have nd : rows.Nodup := by decide +kernel
  have r : ∀ i ∈ rows, i < 64 := by decide +kernel
  have u : ∀ i : Fin 64, i.val ∈ rows := by decide +kernel
  apply lengths (nd.filter _) (((List.nodup_range).filter _).filter _)
  intro i
  simp only [List.mem_filter,List.mem_range,Nat.testBit_and,Bool.and_eq_true,beq_iff_eq]
  by_cases h : i < 64
  · rw [tint_ok i h]
    have m : i ∈ rows := u ⟨i,h⟩
    tauto
  · have n : i ∉ rows := fun a => h (r _ a)
    tauto
end Cert26.L.Pair25
namespace Cert26.L.Pair25
variable {m l h b z : Nat} {v : Nat → Bool}
def tintCount (c : Bool) (x : Nat) := fast c x
def raise (c : Bool) (l h : Nat) :=
  if tintCount c h == 13 then l ||| (h &&& tint c) else l
def lower (c : Bool) (l h : Nat) :=
  if tintCount c l == 13 then dropBits h (dropBits (tint c) l) else h
def enough (c : Bool) (l h : Nat) := tintCount c l ≤ 13 && 13 ≤ tintCount c h

theorem quotaRound (p : ValidPair m v b z) (fit : Fits v l h) (c : Bool) :
    enough c l h ∧ Fits v (raise c l h) (lower c l h) := by
  unfold enough raise lower tintCount
  simp only [fast_ok]
  constructor
  · have a := mon (pool c) _ _ fit.1
    have d := mon (pool c) _ _ fit.2
    rw [p.balanced] at a d
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true a,decide_eq_true d⟩
  constructor
  · intro i hi
    split at hi
    next e =>
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at hi
      rcases hi with u|⟨u,t⟩
      · exact fit.1 _ u
      have lt : i < 64 := by
        have cst : ∀ c, tint c < 2^64 := by decide
        by_contra! g
        have bb := Nat.testBit_lt_two_pow (show tint c < 2^i from
          (cst c).trans_le (Nat.pow_le_pow_right (by decide) g))
        simp [bb] at t
      have eq := (tint_ok i lt c).mp t
      exact fullPool p fit i lt (by rw [eq]; exact (beq_iff_eq.mp e).le) u
    exact fit.1 _ hi
  · intro i vi
    split
    next e =>
      have lt := p.bd i vi
      rw [drops lt,drops lt,tint_ok i lt]
      exact ⟨fit.2 _ vi,fun t => t.2 (saturatedPool p fit i (by rw [t.1]; exact (beq_iff_eq.mp e).ge) vi)⟩
    exact fit.2 _ vi

def safe (m l h : Nat) : Bool :=
  let q := owing m l h
  once (bill q true) && once (bill q false) &&
    (l &&& overCap25 m (counts l)) == 0 &&
    dropBits (dropBits l m) (counts h).1 == 0

theorem safe_ok (p : ValidPair m v b z) (fit : Fits v l h) : safe m l h := by
  simp only [safe,Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨⟨oneDebt p fit true,oneDebt p fit false⟩,?_⟩,?_⟩
  · by_contra n
    obtain ⟨i,t⟩ := existsBit n
    rw [Nat.testBit_and,Bool.and_eq_true] at t
    have vi := fit.1 i t.1
    exact Nat.not_lt_of_ge ((mon _ _ _ fit.1).trans (p.upper i vi)) ((over_ok _ _ _ (p.bd i vi)).mp t.2)
  · by_contra n
    obtain ⟨i,t⟩ := existsBit n
    have lt := boundDrop t
    rw [drops lt,drops lt,(counts_ok _ _ lt).1] at t
    have a := p.lower i (fit.1 _ t.1.1)
    rw [budget,if_neg t.1.2] at a
    have ge : ((adj i).filter v).length ≤ deg h i := mon _ _ _ fit.2
    have ne : b ≠ z := by
      intro e
      have w := p.ends
      rw [e] at w
      cases shade z <;> simp_all
    split_ifs at a <;> omega

def step (m l h : Nat) : Option (Nat × Nat) :=
  let r := shrink m l h
  if !enough false l r then none else
  let u := raise false l r
  let w := lower false l r
  if !enough true u w then none else
  let a := raise true u w
  let c := lower true u w
  if safe m a c then some (grow m a c,c) else none

theorem step_ok (p : ValidPair m v b z) (fit : Fits v l h) :
    ∃ a c, step m l h = some (a,c) ∧ Fits v a c := by
  have e := quotaRound p (shrink_ok p fit) false
  have f := quotaRound p e.2 true
  unfold step
  simp only [e.1,f.1,Bool.not_true,Bool.false_eq_true,↓reduceIte,safe_ok p f.2]
  exact ⟨_,_,rfl,grow_ok p f.2⟩
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def hosts25 : List (Nat × Nat) := [
  (80646784714829861,140737488355329),
  (80654481296224293,72057594037927937),
  (80670767686375941,4503599627370497),
  (80670784865982981,4503599627370497),
  (80670784899529221,4503599627370497),
  (84825365158077125,72057594037927937),
  (89656173338588195,140737488355329),
  (89656173573454883,140737488355329),
  (89662718886310947,72057594037927937),
  (89662719305737251,16385),
  (89678112468511779,17592186044417),
  (156860144140007433,33554433),
  (161103075553655841,33554433),
  (161384533366159461,2049),
  (168486527996093985,140737488355329),
  (169616993529903145,2147483649),
  (233156495332675265,1125899906842625),
  (240564540131657185,72057594037927937),
  (240565639643283937,16385),
  (241691767116401889,2147483649),
  (241709218375928515,129),
  (256067809273972193,36028797018963969),
  (9240425018132022371,268435457),
  (9304018674500399685,1125899906842625),
  (9304018691680268805,16385),
  (9308267738096480781,4398046511105),
  (9308267738096481797,524289),
  (9312486495490817061,1125899906842625),
  (9312486512670685221,2049),
  (9313028141700365411,4503599627370497),
  (9326561549992612525,72057594037927937),
  (9384806460756069433,274877906945),
  (9384806460756069465,2097153),
  (9387354724963262177,140737488355329),
  (9391858564842481185,2097153),
  (9392968650379842729,140737488355329),
  (9392980234291656745,2049),
  (9392984078268577481,140737488355329),
  (9392984112627791561,140737488355329),
  (9392984490538253353,4503599627370497),
  (9392984628043198509,4398046511105),
  (9392992874380406829,274877906945),
  (9393001709110830793,2097153),
  (9394110390426688045,4398046511105),
  (9456581222574198481,4503599627370497),
  (9463893063826307593,16385),
  (9465024045394515113,140737488355329),
  (9465028619599088865,137438953473),
  (9465046070051212515,17592186044417),
  (9470104854017432137,140737488355329),
  (9470113650177492043,17592186044417)]
end Cert26.L.Pair25
namespace Q6TwoAxis.Pair26
structure Iso (f : Word → Nat) : Prop where
  bd : ∀ i, f i < 64
  inj : Function.Injective f
  link : ∀ i j, f j ∈ Cert26.adj (f i) ↔ edge6 i j
end Q6TwoAxis.Pair26
open Q6TwoAxis.Pair26
namespace Cert26.L.Pair25
def upperMask (h markBits : Nat) := ((2^64-1) ^^^ h) ||| markBits
theorem link :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → b = 25 → a ≤ c →
    ∀ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      (∀ k, m 0 k = false) →
      (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
        ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) →
      ord a l → ord b m → ord c r →
      (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) →
      (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) →
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k)) →
    ∀ (f : Word → Nat), Iso f → ∀ (host pins : Nat),
      (∀ t, host.testBit t = true ↔ ∃ j, f (m j) = t) →
      (∀ t, pins.testBit t = true ↔ t = f (m 0) ∨ t = f (m (Fin.last b))) →
      ∃ v first last, ValidPair pins v first last ∧ Fits v pins (upperMask host pins) := by
  intro edge ord a b c sum hb ha l m r _ _ hl hm hr lm mr sep f hf host pins occ pin
  subst b
  have el (i j) : edge6 (l i) (l j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val := hl.2 i j
  have er (i j) : edge6 (r i) (r j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val := hr.2 i j
  let z := fun i : Fin 26 => if h : i.val ≤ a then l ⟨i.val,by omega⟩ else r ⟨i.val-(a+1),by omega⟩
  have both (i j : Fin 26) : (z i = z j → i = j) ∧ (edge6 (z i) (z j) ↔ along a i j) := by
    dsimp only [z,along]
    split_ifs
    · rw [el]; refine ⟨fun e => Fin.ext (congrArg (@Fin.val (a+1)) (hl.1 e)),?_⟩; dsimp; omega
    · have e := sep ⟨i.val,by omega⟩ ⟨j.val-(a+1),by omega⟩
      exact ⟨fun t => False.elim (e.1 t),iff_of_false e.2 (by omega)⟩
    · have e := sep ⟨j.val,by omega⟩ ⟨i.val-(a+1),by omega⟩
      refine ⟨fun t => False.elim (e.1 t.symm),iff_of_false ?_ (by omega)⟩
      rintro ⟨a,n,t⟩
      exact e.2 ⟨a,n.symm,fun j ne => (t j ne).symm⟩
    · rw [er]
      exact ⟨fun e => by have := congrArg Fin.val (hr.1 e); dsimp at this; omega,by dsimp; omega⟩
  let x := f ∘ m
  let y := f ∘ z
  have touch (i j : Fin 26) : y i = x j ↔ (i.val = a ∧ j.val = 0) ∨ (i.val = a+1 ∧ j.val = 25) := by
    simp only [x,y,Function.comp_apply,hf.inj.eq_iff,z]
    split
    · rw [lm]; dsimp; omega
    · rw [eq_comm,mr]; dsimp; omega
  have left (i : Fin 26) (hi : i.val = a) : y i = x 0 := (touch _ _).mpr (by omega)
  have right (i : Fin 26) (hi : i.val = a+1) : y i = x 25 := (touch _ _).mpr (by omega)
  have ends (t) : pins.testBit t = true ↔ t = x 0 ∨ t = x 25 := pin t
  have selected (i) : pins.testBit (y i) = true ↔ mark a i := by
    rw [ends,touch,touch]
    unfold mark; omega
  have path (i j : Fin 26) (h : i.val+1 = j.val) : x j ∈ adj (x i) :=
    (hf.link _ _).mpr ((hm.2 _ _).mpr (.inl h))
  refine ⟨track y,y 0,y 25,fromRuns x y a pins (by omega) (fun i => hf.bd _) (fun i => hf.bd _)
    (hf.inj.comp (show Function.Injective z from fun {i j} => (both i j).1))
    path (fun i j => (hf.link _ _).trans (both i j).2) left right selected,?_,?_⟩
  · intro t ht
    apply decide_eq_true
    rcases (ends t).mp ht with h|h
    · exact ⟨⟨a,by omega⟩,(left _ rfl).trans h.symm⟩
    · exact ⟨⟨a+1,by omega⟩,(right _ rfl).trans h.symm⟩
  · intro t ht
    obtain ⟨i,rfl⟩ := of_decide_eq_true ht
    rw [upperMask,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (show y i < 64 from hf.bd _)]
    cases h : host.testBit (y i)
    · rfl
    obtain ⟨j,e⟩ := (occ _).mp h
    have k := (touch i j).mp e.symm
    exact Bool.or_eq_true_iff.mpr (.inr ((selected _).mpr (by unfold mark; omega)))
end Cert26.L.Pair25
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25

abbrev Word := Fin 6 → Bool
abbrev X := Fin 26 → Word

def edge6 (x y : Word) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def seq (u : Nat) (i j : Fin 26) :=
  (i.val + 1 = j.val ∧ i.val ≠ u) ∨ (j.val + 1 = i.val ∧ j.val ≠ u)

def ordered (u : Nat) (x : X) :=
  Function.Injective x ∧ ∀ i j, edge6 (x i) (x j) ↔ seq u i j

def q (x : X) (i : Fin 26) : W := fun a => x i a.succ
def wt (x : X) (i : Fin 26) : ℤ := if x i 0 then -1 else 1

def last (u : Nat) (i : Fin 26) : ℤ :=
  (if i = 0 then 1 else 0) + (if i.val = u then 1 else 0) +
  (if i.val = u+1 then 1 else 0) + (if i = 25 then 1 else 0)

def push (x : X) (f : Fin 26 → ℤ) (v : W) : ℤ :=
  ∑ i, if q x i = v then f i else 0

def mass (x : X) := push x (fun _ => 1)
def spin (x : X) := push x (wt x)
def occ (x : X) (v : W) : ℤ := if ∃ i, q x i = v then 1 else 0
def hole (x : X) (v : W) : ℤ := 1 - occ x v
def doubl (x : X) (v : W) : ℤ := mass x v - occ x v

def flips (u : Nat) (x : X) (a : Fin 6) : ℤ :=
  ∑ i : Fin 25, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then 1 else 0
def count (u : Nat) (x : X) : ℤ := flips u x 0

end Q6TwoAxis.Mid25
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25

theorem adjPush (x : X) (f : Fin 26 → ℤ) (u : W) :
    A (push x f) u = ∑ i, if edge u (q x i) then f i else 0 := by
  unfold A push
  calc
    _ = ∑ v, ∑ i, if q x i = v then (if edge u v then f i else 0) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro v _
      by_cases h : edge u v <;> simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem adj (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 26) :
    seq u i j ↔
      (x i 0 = x j 0 ∧ edge (q x i) (q x j)) ∨
      (x i 0 ≠ x j 0 ∧ q x i = q x j) := by
  rw [← hx.2]
  constructor
  · rintro ⟨a,ne,r⟩
    cases a using Fin.cases with
    | zero => exact .inr ⟨ne,funext fun b => r _ (Fin.succ_ne_zero b)⟩
    | succ a =>
      exact .inl ⟨r 0 (Ne.symm (Fin.succ_ne_zero a)), a, ne,
        fun b hb => r b.succ (fun e => hb (Fin.succ_inj.mp e))⟩
  · rintro (⟨h,a,ne,r⟩|⟨ne,e⟩)
    · refine ⟨a.succ,ne,?_⟩
      intro b
      cases b using Fin.cases with
      | zero => exact fun _ => h
      | succ b => exact fun hb => r b (fun e => hb (congrArg Fin.succ e))
    · refine ⟨0,ne,?_⟩
      intro b
      cases b using Fin.cases with
      | zero => exact fun h => False.elim (h rfl)
      | succ b => exact fun _ => congrFun e b

theorem degree (u : Nat) (hu : u = 26) (i : Fin 26) :
    (∑ j, if seq u i j then (1 : ℤ) else 0) = 2 - last u i := by
  have prev : (∑ j : Fin 26, if j.val+1=i.val ∧ j.val ≠ u then (1:ℤ) else 0) =
      if i = 0 ∨ i.val = u+1 then 0 else 1 := by
    by_cases z : i = 0 ∨ i.val = u+1
    · have no (j : Fin 26) : ¬(j.val+1=i.val ∧ j.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 26 := ⟨i.val-1,by omega⟩
      have e (j : Fin 26) : j.val+1=i.val ∧ j.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have next : (∑ j : Fin 26, if i.val+1=j.val ∧ i.val ≠ u then (1:ℤ) else 0) =
      if i = 25 ∨ i.val = u then 0 else 1 := by
    by_cases z : i = 25 ∨ i.val = u
    · have no (j : Fin 26) : ¬(i.val+1=j.val ∧ i.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 26 := ⟨i.val+1,by omega⟩
      have e (j : Fin 26) : i.val+1=j.val ∧ i.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have split (j : Fin 26) : (if seq u i j then (1:ℤ) else 0) =
      (if i.val+1=j.val ∧ i.val ≠ u then 1 else 0) +
      (if j.val+1=i.val ∧ j.val ≠ u then 1 else 0) := by
    unfold seq
    split <;> split <;> split <;> omega
  simp only [split,Finset.sum_add_distrib,prev,next]
  unfold last
  split <;> split <;> split <;> split <;> try omega

theorem atMostTwo (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 26) (e : q x i = q x j) :
    i = j ∨ seq u i j := by
  by_cases z : x i 0 = x j 0
  · exact .inl (hx.1 (funext fun k => Fin.cases z (fun t => congrFun e t) k))
  · exact .inr ((adj u x hx i j).mpr (.inr ⟨z,e⟩))


theorem crossing (u : Nat) (x : X) (hx : ordered u x) (i : Fin 25) :
    q x i.castSucc = q x i.succ ↔ i.val ≠ u ∧ x i.castSucc 0 ≠ x i.succ 0 := by
  have a : i.castSucc.val = i.val := rfl
  have b : i.succ.val = i.val+1 := rfl
  constructor
  · intro same
    have s := atMostTwo u x hx _ _ same
    unfold seq at s
    refine ⟨by omega,fun h => ?_⟩
    have eq := hx.1 (show x i.castSucc = x i.succ from
      funext fun k => Fin.cases h (fun t => congrFun same t) k)
    omega
  · rintro ⟨h,e⟩
    exact ((adj u x hx i.castSucc i.succ).mp (.inl ⟨rfl,h⟩) |>.resolve_left fun g => e g.1).2

theorem columnTypes (u : Nat) (x : X) (hx : ordered u x) (v : W) :
    (occ x v = 0 ∧ mass x v = 0 ∧ spin x v = 0 ∧ doubl x v = 0) ∨
    (occ x v = 1 ∧ mass x v = 1 ∧ (spin x v = -1 ∨ spin x v = 1) ∧ doubl x v = 0) ∨
    (occ x v = 1 ∧ mass x v = 2 ∧ spin x v = 0 ∧ doubl x v = 1) := by
  by_cases two : ∃ i : Fin 25, q x i.castSucc = v ∧ q x i.succ = v
  · right; right
    obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 26) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
        unfold seq at l r
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        omega
      · rintro (rfl|rfl) <;> assumption
    have pushTwo (f : Fin 26 → ℤ) : push x f v = f i.castSucc + f i.succ := by
      unfold push
      have eq (j : Fin 26) : (if q x j = v then f j else 0) =
        (if j = i.castSucc then f j else 0) + (if j = i.succ then f j else 0) := by
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        have e := sites j
        by_cases l : j = i.castSucc
        · have r : j ≠ i.succ := by omega
          rw [if_pos (e.mpr (.inl l)), if_pos l, if_neg r, add_zero]
        by_cases r : j = i.succ
        · rw [if_pos (e.mpr (.inr r)),if_neg l,if_pos r,zero_add]
        rw [if_neg (fun h => (e.mp h).elim l r),if_neg l,if_neg r,zero_add]
      simp only [eq,Finset.sum_add_distrib,Fintype.sum_ite_eq']

    have ne := ((crossing u x hx i).mp (hi.trans hj.symm)).2
    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    refine ⟨oe,me,?_,by unfold doubl; rw [me,oe]; decide⟩
    unfold spin; rw [pushTwo]; unfold wt
    cases h : x i.castSucc 0 <;> cases e : x i.succ 0 <;>
      simp only [e,h] at ne <;> first | contradiction | decide
  have notBoth (i : Fin 25) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
  by_cases yes : ∃ i, q x i = v
  · right; left
    obtain ⟨i,hi⟩ := yes
    have unique (j) : q x j = v ↔ j=i := by
      refine ⟨?_, fun h => h.symm ▸ hi⟩
      intro h
      rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
      · exact eq
      · let k : Fin 25 := ⟨j.val,by omega⟩
        have a : k.castSucc = j := Fin.ext rfl
        have b : k.succ = i := Fin.ext e.1
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
      · let k : Fin 25 := ⟨i.val,by omega⟩
        have a : k.castSucc = i := Fin.ext rfl
        have b : k.succ = j := Fin.ext e.1
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨hi,h⟩))
    have singleton (f) : push x f v = f i := by simp only [push,unique,Fintype.sum_ite_eq']
    have me : mass x v = 1 := singleton _
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    refine ⟨oe,me,?_,by unfold doubl; rw [me,oe]; decide⟩
    unfold spin
    rw [singleton]
    unfold wt; split <;> simp
  · left
    have never (i) : q x i ≠ v := fun e => yes ⟨i,e⟩
    have me : mass x v = 0 := by simp [mass,push,never]
    have oe : occ x v = 0 := if_neg yes
    exact ⟨oe,me,by simp [spin,push,never],by unfold doubl; rw [me,oe]; decide⟩

end Q6TwoAxis.Mid25
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25.Wide
open Area

structure Shape (k : ℤ) (D : Nat) (f : N → ℤ) : Prop where
  bit : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  total : score f (List.finRange 32) = 6 + k
  cap : ∀ c, score f (side c) ≤ 5
  port : ∀ i : N, D.testBit i.val → f i = 0 ∧ 3 ≤ score f (neighbors i)

theorem ofPair (u : Nat) (x : X) (hx : ordered u x) (k : ℤ)
    (total : (∑ y, hole x y) = 6 + k)
    (capacity : ∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ 5)
    (need : ∀ y, doubl x y = 1 → 3 ≤ A (hole x) y)
    (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j)) (D : Nat)
    (d : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) :
    Shape k D (fun i => hole x (E i)) := by
  constructor
  · intro i
    have := columnTypes u x hx (E i)
    unfold hole; omega
  · have all : (List.finRange 32).toFinset = Finset.univ := by ext; simp
    unfold score
    rw [←List.sum_toFinset _ (List.nodup_finRange 32),all]
    exact (E.sum_comp (hole x)).trans total
  · intro c
    rw [side,score_filter]
    have t := capacity (color (E 0) ^^ c)
    rw [← E.sum_comp] at t
    have same (i : N) : color (E i) = (color (E 0) ^^ c) ↔ parity i = c := by
      rw [frameColor E hE i]; cases color (E 0) <;> simp
    simpa only [beq_iff_eq,same] using t
  · intro i h
    have dbl := (d i).mp h
    constructor
    · have := columnTypes u x hx (E i)
      unfold hole; omega
    · rw [neighbors,score_filter]
      change 3 ≤ stencil (fun j => hole x (E j)) i
      rw [stencil_transport E hE (hole x) i]
      exact need (E i) dbl

end Q6TwoAxis.Mid25.Wide
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25


theorem dblSteps (u : Nat) (x : X) (hx : ordered u x) (v : W) :
    doubl x v = ∑ i : Fin 25, if q x i.castSucc = v ∧ q x i.succ = v then 1 else 0 := by
  by_cases two : ∃ i : Fin 25, q x i.castSucc = v ∧ q x i.succ = v
  · obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 26) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
        unfold seq at l r
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        omega
      · rintro (rfl|rfl) <;> assumption
    have pushTwo (f : Fin 26 → ℤ) : push x f v = f i.castSucc + f i.succ := by
      unfold push
      have eq (j : Fin 26) : (if q x j = v then f j else 0) =
        (if j = i.castSucc then f j else 0) + (if j = i.succ then f j else 0) := by
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        have e := sites j
        by_cases l : j = i.castSucc
        · have r : j ≠ i.succ := by omega
          rw [if_pos (e.mpr (.inl l)), if_pos l, if_neg r, add_zero]
        by_cases r : j = i.succ
        · rw [if_pos (e.mpr (.inr r)),if_neg l,if_pos r,zero_add]
        rw [if_neg (fun h => (e.mp h).elim l r),if_neg l,if_neg r,zero_add]
      simp only [eq,Finset.sum_add_distrib,Fintype.sum_ite_eq']

    have row (j : Fin 25) : q x j.castSucc = v ∧ q x j.succ = v ↔ j=i := by
      have a : i.castSucc.val = i.val := rfl
      have b : j.castSucc.val = j.val := rfl
      have c : i.succ.val = i.val + 1 := rfl
      have d : j.succ.val = j.val + 1 := rfl
      rw [sites,sites]; omega

    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    simp only [doubl,me,oe,row,Fintype.sum_ite_eq']
    decide
  have no (i : Fin 25) : ¬(q x i.castSucc = v ∧ q x i.succ = v) :=
    fun h => two ⟨i,h⟩
  have z : doubl x v = 0 := by
    have notBoth (i : Fin 25) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
    by_cases yes : ∃ i, q x i = v
    · obtain ⟨i,hi⟩ := yes
      have unique (j) : q x j = v ↔ j=i := by
        refine ⟨?_, fun h => h.symm ▸ hi⟩
        intro h
        rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
        · exact eq
        · let k : Fin 25 := ⟨j.val,by omega⟩
          have a : k.castSucc = j := Fin.ext rfl
          have b : k.succ = i := Fin.ext e.1
          exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
        · let k : Fin 25 := ⟨i.val,by omega⟩
          have a : k.castSucc = i := Fin.ext rfl
          have b : k.succ = j := Fin.ext e.1
          exact False.elim (notBoth k (by rw [a,b]; exact ⟨hi,h⟩))

      have me : mass x v = 1 := by simp only [mass,push,unique,Fintype.sum_ite_eq']
      have oe : occ x v = 1 := if_pos ⟨_,hi⟩
      unfold doubl; rw [me,oe]; decide
    · have never (i) : q x i ≠ v := fun e => yes ⟨i,e⟩
      simp [doubl,mass,push,never,occ]
  simp [no,z]

def crossed (x : X) (i : Fin 25) : Prop := q x i.castSucc = q x i.succ

theorem sumDoubl (u : Nat) (x : X) (hx : ordered u x) (f : W → ℤ) :
    ∑ v, doubl x v * f v =
      ∑ i : Fin 25, if crossed x i then f (q x i.castSucc) else 0 := by
  have dist (v : W) : doubl x v * f v =
      ∑ i : Fin 25, if q x i.castSucc = v then
        (if crossed x i then f (q x i.castSucc) else 0) else 0 := by
    rw [dblSteps u x hx v]
    rw [Int.mul_comm, sumL]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold crossed
    by_cases h : q x i.castSucc = v
    · rw [h]; by_cases e : q x i.succ = v
      · simp [e]
      · simp [e,Ne.symm e]
    · simp [h]
  simp only [dist]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Fintype.sum_ite_eq (q x i.castSucc) (fun _ => _))

theorem sumPush (x : X) (g : Fin 26 → ℤ) (f : W → ℤ) :
    ∑ v, push x g v * f v = ∑ i, g i * f (q x i) := by
  simp only [push,Int.mul_comm (∑ _ : Fin 26, _),sumL,mul_ite,Int.mul_zero]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq,Int.mul_comm]

theorem massEq (x : X) (v : W) : mass x v = occ x v + doubl x v := by
  unfold doubl; omega

theorem total (u : Nat) (x : X) (hx : ordered u x) :
    (∑ v, doubl x v) = count u x ∧ (∑ v, hole x v) = 6 + count u x := by
  have d := sumDoubl u x hx (fun _ => 1)
  simp only [Int.mul_one,crossed,crossing u x hx] at d
  have a := sumPush x (fun _ => 1) (fun _ => 1)
  change (∑ v, mass x v * 1) = _ at a
  simp only [Int.mul_one,massEq, Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  refine ⟨d,?_⟩
  unfold hole
  change (∑ v, doubl x v) = count u x at d
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,← d]
  have card : Fintype.card W = 32 := by unfold W; rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; rfl
  rw [card,nsmul_eq_mul]
  omega

theorem charge (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x) :
    tone (q x 0) + tone (q x 25) = -2 * ∑ v, hole x v * tone v := by
  have alt (i : Fin 25) : tone (q x i.castSucc) + tone (q x i.succ) =
      2 * (if crossed x i then tone (q x i.castSucc) else 0) := by
    have ne : i.val ≠ u := by omega
    rcases (adj u x hx i.castSucc i.succ).mp (.inl ⟨rfl,ne⟩) with ⟨_,ed⟩|⟨_,eq⟩
    · have no : ¬crossed x i := by
        intro e
        obtain ⟨k,d,_⟩ := ed
        exact d (congrFun e k)
      rw [toneFlip ed,if_neg no]; omega
    · rw [if_pos (show crossed x i from eq),eq]; omega
  have a := sumPush x (fun _ => 1) tone
  change (∑ v, mass x v * tone v) = ∑ i, 1 * tone (q x i) at a
  simp only [Int.one_mul,massEq,Int.add_mul,Finset.sum_add_distrib,sumDoubl u x hx tone] at a
  have b := finS (fun i : Fin 26 => tone (q x i))
  have c := finE (fun i : Fin 26 => tone (q x i))
  rw [show Fin.last 25 = 25 from rfl] at c
  have d := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Fin 25) _ => alt i)
  rw [Finset.sum_add_distrib,← sumL] at d
  have e : 2 * (∑ i : Fin 26, tone (q x i)) =
      2 * (∑ i : Fin 25, if crossed x i then tone (q x i.castSucc) else 0) +
      tone (q x 0) + tone (q x 25) := by
    rw [← d, show ∀ n : ℤ, 2*n=n+n from fun n => by omega]
    refine (congrArg₂ (· + ·) b c).trans ?_
    exact (show ∀ a b c d : ℤ, (a+b)+(d+c)=c+b+a+d by intros; omega) _ _ _ _
  simp only [hole,Int.sub_mul,Int.one_mul,Finset.sum_sub_distrib,tonesSum]
  omega
end Q6TwoAxis.Mid25
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25

theorem massNear (n : Nat) (x : X) (hn : n = 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    A (mass x) u ≤ 2 := by
  obtain ⟨a,h₁,h₂⟩ : ∃ a : Fin 25, q x a.castSucc = u ∧ q x a.succ = u := by
    by_contra h
    have z (a : Fin 25) : ¬(q x a.castSucc = u ∧ q x a.succ = u) := fun w => h ⟨a,w⟩
    rw [dblSteps n x hx u] at hu; simp [z] at hu
  let i := a.castSucc
  let j := a.succ
  have ii : q x i = u := h₁
  have jj : q x j = u := h₂
  have pair := (crossing n x hx a).mp (ii.trans jj.symm)
  have diff : x i 0 ≠ x j 0 := pair.2
  have distinct : i ≠ j := by intro e; exact diff (by rw [e])
  have ij : seq n i j := .inl ⟨rfl,pair.1⟩
  have ji : seq n j i := .inr ⟨rfl,pair.1⟩
  have no : ¬edge u u := by rintro ⟨l,n,_⟩; exact n rfl
  have bound := monotoneZ
    (fun k : Fin 26 => (if edge u (q x k) then 1 else 0) +
      (if i = k then 1 else 0) + (if j = k then 1 else 0))
    (fun k => (if seq n i k then 1 else 0) + (if seq n j k then 1 else 0)) (by
    intro k
    by_cases s : i = k
    · subst k; simp [ii,no,distinct.symm,ji]; split <;> omega
    by_cases t : j = k
    · subst k; simp [jj,no,distinct,ij]; split <;> omega
    rw [if_neg s, if_neg t]
    by_cases link : edge u (q x k)
    · rw [if_pos link]
      by_cases p : x i 0 = x k 0
      · have e := (adj n x hx i k).mpr (.inl ⟨p,ii.symm ▸ link⟩)
        rw [if_pos e]; split <;> omega
      · have r : x j 0 = x k 0 := by
          cases h : x i 0 <;> cases b : x j 0 <;> cases c : x k 0 <;> simp_all
        have e := (adj n x hx j k).mpr (.inl ⟨r,jj.symm ▸ link⟩)
        rw [if_pos e]; split <;> omega
    · rw [if_neg link]; split <;> split <;> omega)
  simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq,degree n hn] at bound
  unfold mass
  rw [adjPush]
  have pos (i : Fin 26) : 0 ≤ last n i := by unfold last; split <;> split <;> split <;> split <;> omega
  have gi := pos i
  have gj := pos j
  omega

theorem need3 (n : Nat) (x : X) (hn : n = 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    5 ≤ A (mass x) u + A (hole x) u ∧ 3 ≤ A (hole x) u := by
  have b := massNear n x hn hx u hu
  suffices h : 5 ≤ A (mass x) u + A (hole x) u by omega
  rw [← five u]
  unfold A
  rw [← Finset.sum_add_distrib]
  apply monotoneZ
  intro v
  have ht := columnTypes n x hx v
  unfold hole
  by_cases e : edge u v
  · rw [if_pos e,if_pos e,if_pos e]
    dsimp only
    omega
  · rw [if_neg e,if_neg e,if_neg e]; decide

theorem stepOfDouble (n : Nat) (x : X) (_hn : n = 26) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    ∃ a : Fin 25, q x a.castSucc = u ∧ q x a.succ = u := by
  by_contra h
  have no (a : Fin 25) : ¬(q x a.castSucc = u ∧ q x a.succ = u) :=
    fun w => h ⟨a,w⟩
  rw [dblSteps n x hx u] at hu; simp [no] at hu

theorem independent (n : Nat) (x : X) (hn : n = 26) (hx : ordered n x) (u v : W)
    (hu : doubl x u = 1) (hv : doubl x v = 1) : ¬edge u v := by
  obtain ⟨a,ha,ha'⟩ := stepOfDouble n x hn hx u hu
  obtain ⟨b,hb,hb'⟩ := stepOfDouble n x hn hx v hv
  intro e
  have ne : u ≠ v := by
    rintro rfl
    obtain ⟨i,n,_⟩ := e
    exact n rfl
  have dis (i j : Fin 26) (h : q x i = u) (g : q x j = v) : i ≠ j :=
    fun eq => ne (h.symm.trans ((congrArg (q x) eq).trans g))
  have dis0 := dis _ _ ha hb
  have dis1 := dis _ _ ha hb'
  have dis2 := dis _ _ ha' hb
  have av : a.castSucc.val = a.val := rfl
  have au : a.succ.val = a.val + 1 := rfl
  have bv : b.castSucc.val = b.val := rfl
  have bu : b.succ.val = b.val + 1 := rfl
  have sides := ((crossing n x hx b).mp (hb.trans hb'.symm)).2
  have around (i : Fin 26) (h : q x i = u) : seq n i b.castSucc ∨ seq n i b.succ := by
    by_cases he : x i 0 = x b.castSucc 0
    · exact .inl ((adj n x hx _ _).mpr (.inl ⟨he,by rwa [h,hb]⟩))
    · have hh := (Bool.eq_not_iff.mpr he).trans (Bool.eq_not_iff.mpr sides.symm).symm
      exact .inr ((adj n x hx _ _).mpr (.inl ⟨hh,by rwa [h,hb']⟩))
  have s := around _ ha
  have t := around _ ha'
  unfold seq at s t
  omega

end Q6TwoAxis.Mid25
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25

theorem colorEq (u : Nat) (x : X) (hx : ordered u x) (c : Bool) :
    2 * (∑ y, if color y = c then hole x y else 0) =
      6 + count u x + (if c then -1 else 1) * (∑ y, hole x y * tone y) := by
  have b (v : W) :
      2 * (if color v = c then hole x v else 0) =
      hole x v + (if c then -1 else 1) * (hole x v * tone v) := by
    unfold tone
    cases color v <;> cases c <;> simp <;> omega
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => b v)
  rw [← sumL, Finset.sum_add_distrib, ← sumL, (total u x hx).2] at eq
  exact eq

theorem toneBound (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x) :
    -1 ≤ (∑ v, hole x v * tone v) ∧ (∑ v, hole x v * tone v) ≤ 1 := by
  have l (y : W) : -1 ≤ tone y ∧ tone y ≤ 1 := by unfold tone; split <;> omega
  have q0 := l (q x 0)
  have q3 := l (q x 25)
  have h := charge u x hu hx
  omega

theorem capBound (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x)
    (hi : count u x ≤ 4) (c : Bool) :
    (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 2 then 4 else 5) := by
  have b := toneBound u x hu hx
  have h := colorEq u x hx c
  cases c <;> simp only [Bool.false_eq_true,if_true,if_false,Int.neg_mul,Int.one_mul] at h <;>
    split <;> omega

theorem bounds (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x)
    (hi : count u x ≤ 4) :
    (∀ y, 0 ≤ doubl x y ∧ doubl x y ≤ 1) ∧
    (∀ y, 0 ≤ hole x y ∧ hole x y ≤ 1) ∧
    (∑ y, doubl x y) = count u x ∧ (∑ y, hole x y) = 6 + count u x ∧
    (∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 2 then 4 else 5)) ∧
    (∀ y, doubl x y = 1 → 3 ≤ A (hole x) y) ∧
    (∀ y z, doubl x y = 1 → doubl x z = 1 → ¬edge y z) := by
  obtain ⟨d,h⟩ := total u x hx
  exact ⟨fun y => by have := columnTypes u x hx y; omega,
    fun y => by have := columnTypes u x hx y; unfold hole; omega,
    d,h,capBound u x hu hx hi,fun y e => (need3 u x hu hx y e).2,independent u x hu hx⟩

end Q6TwoAxis.Mid25
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25
theorem neighbor (x : X) (hx : ordered 26 x) (v : W) (d : doubl x v = 1) :
    ∃ w, edge v w ∧ hole x w = 0 := by
  obtain ⟨j,a,b⟩ := stepOfDouble 26 x rfl hx v d
  have key (i t z : Fin 26) (gi : q x i = v) (gz : q x z = v)
      (s : seq 26 i t) (n : ¬(t = z ∨ seq 26 t z)) : edge v (q x t) := by
    rcases (adj 26 x hx i t).mp s with ⟨_,e⟩|⟨_,eq⟩
    · exact gi ▸ e
    exact False.elim (n (atMostTwo 26 x hx t z (eq.symm.trans (gi.trans gz.symm))))
  have hole0 (i : Fin 26) : hole x (q x i) = 0 := by
    unfold hole occ
    rw [if_pos (show ∃ k, q x k = q x i from ⟨i,rfl⟩)]; decide
  by_cases h : j.val = 0
  · exact ⟨_,key j.succ 2 j.castSucc b a (by unfold seq; simp [h]) (by simp [seq,h,Fin.ext_iff]),hole0 _⟩
  let t : Fin 26 := ⟨j.val-1,by omega⟩
  exact ⟨_,key j.castSucc t j.succ a b (by unfold seq; dsimp [t]; omega)
    (by simp [seq,t,Fin.ext_iff]; omega),hole0 _⟩

theorem four (x : X) (hx : ordered 26 x) (v : W) (d : doubl x v = 1) :
    A (hole x) v ≤ 4 := by
  obtain ⟨w,e,h⟩ := neighbor x hx v d
  by_contra! bad
  have t := five v
  unfold A at bad t
  have r := sharpZ (fun y => if edge v y then hole x y else 0) (fun y => if edge v y then 1 else 0)
    (by intro i; have := columnTypes 26 x hx i; unfold hole; split <;> omega)
    (by rw [t];omega)
  have q := r w
  simp [e,h] at q
end Q6TwoAxis.Mid25
end
namespace Q6TwoAxis.Mid25
open Area
def perColor (k : ℤ) : ℤ := if k ≤ 2 then 4 else 5
theorem atChart (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4)
    (D : Nat) (E : N ≃ W) (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) :
    Wide.Shape (count u x) D (fun i => hole x (E i)) ∧
      (∀ c, score (fun i => hole x (E i)) (side c) ≤ perColor (count u x)) ∧
      ∀ i : N, D.testBit i.val → score (fun i => hole x (E i)) (neighbors i) ≤ 4 := by
  obtain ⟨_,_,_,ct,ch,need,indep⟩ := bounds u x hu hx hi
  have cap : ∀ c : Bool, (∑ z, if color z = c then hole x z else 0) ≤ 5 := fun c => by have := ch c; split_ifs at * <;> omega
  let f := fun i => hole x (E i)
  have hw : Wide.Shape (count u x) D f := Wide.ofPair u x hx _ ct cap need E hE D db
  refine ⟨hw,?_,?_⟩
  · intro c
    rw [side,score_filter]
    have t := ch (color (E 0) ^^ c)
    rw [← E.sum_comp] at t
    have same (i : N) : color (E i) = (color (E 0) ^^ c) ↔ parity i = c := by
      rw [frameColor E hE i]; cases color (E 0) <;> simp
    simp only [beq_iff_eq,same] at t ⊢
    unfold perColor
    split_ifs at * <;> omega
  · intro i h
    rw [neighbors,score_filter]
    change stencil (fun j => hole x (E j)) i ≤ 4
    rw [stencil_transport E hE (hole x) i]
    exact four x (hu ▸ hx) _ ((db i).mp h)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Area

def sites (d : Nat) := (List.finRange 32).filter fun i => d.testBit i.val
def eligible (d : Nat) (c : Bool) (l : List N) : Bool :=
  (sites d).all fun i =>
    if parity i == c then !(l.contains i)
    else
      let num := ((neighbors i).filter fun j => l.contains j).length
      3 ≤ num && num ≤ 4
def pool (d : Nat) (c : Bool) (r : Nat) := (picks r (side c)).filter (eligible d c)
def options (d r s : Nat) := (pool d false r).flatMap fun l => (pool d true s).map (l ++ ·)
def menu (d : Nat) (k : ℤ) :=
  if k=1 then options d 3 4 ++ options d 4 3 else if k=2 then options d 4 4 else
  if k=3 then options d 4 5 ++ options d 5 4 else options d 5 5

theorem fromPort (d : Nat) (c : Bool) (f : N → ℤ) (k : ℤ) (hw : Wide.Shape k d f)
    (hi : ∀ i : N, d.testBit i.val → score f (neighbors i) ≤ 4) :
    eligible d c (takeH f (side c)) := by
  apply List.all_eq_true.mpr
  intro i h
  have port := (List.mem_filter.mp h).2
  obtain ⟨a,b⟩ := hw.port _ port
  dsimp
  split
  · simp [takeH,a]
  next ne =>
    have diff : ∀ i : N, ∀ j ∈ neighbors i, parity j ≠ parity i := by decide +kernel
    have eq : (neighbors i).filter (fun j => (takeH f (side c)).contains j) = takeH f (neighbors i) := by
      apply List.filter_congr
      intro j hj
      have p := diff i j hj
      have same : parity j = c := by
        cases z : parity i <;> cases y : parity j <;> cases c <;> simp_all only [z,y,ne_eq,beq_self_eq_true,not_true_eq_false,Bool.false_eq_true,not_false_eq_true]
      apply Bool.eq_iff_iff.mpr
      simp [takeH,side,same]
    rw [eq]
    have q := take_len f hw.bit (neighbors i)
    have t := hi _ port
    simp only [Bool.and_eq_true,decide_eq_true_eq]; omega

theorem menuMem (d : Nat) (f : N → ℤ) (k : ℤ) (hk : 1 ≤ k ∧ k ≤ 4) (hw : Wide.Shape k d f)
    (cap : ∀ c, score f (side c) ≤ perColor k)
    (hi : ∀ i : N, d.testBit i.val → score f (neighbors i) ≤ 4) :
    ∃ l ∈ menu d k, ∀ i, i ∈ l ↔ f i = 1 := by
  let a := takeH f (side false)
  let b := takeH f (side true)
  have r (c) := take_len f hw.bit (side c)
  have tot : score f (side false) + score f (side true) = 6 + k := by
    rw [side,side,score_filter,score_filter,← Finset.sum_add_distrib,←hw.total]
    have e (i : N) : (if (parity i == false) = true then f i else 0) +
        (if (parity i == true) = true then f i else 0) = f i := by cases parity i <;> simp
    simp only [e]
    have all : (List.finRange 32).toFinset = Finset.univ := by ext; simp
    rw [score,←List.sum_toFinset _ (List.nodup_finRange 32),all]
  have t := cap false
  have u := cap true
  have la : (a.length : ℤ) = score f (side false) := r _
  have lb : (b.length : ℤ) = score f (side true) := r _
  have ok : a ++ b ∈ options d a.length b.length :=
    List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨selected f _,fromPort d false f k hw hi⟩,
      List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨selected f _,fromPort d true f k hw hi⟩,rfl⟩⟩
  refine ⟨a ++ b,?_,fun i => ?_⟩
  · unfold menu
    unfold perColor at t u
    have h : (k=1 ∧ ((a.length=3 ∧ b.length=4) ∨ (a.length=4 ∧ b.length=3))) ∨
        (k=2 ∧ a.length=4 ∧ b.length=4) ∨
        (k=3 ∧ ((a.length=4 ∧ b.length=5) ∨ (a.length=5 ∧ b.length=4))) ∨
        (k=4 ∧ a.length=5 ∧ b.length=5) := by split_ifs at * <;> omega
    rcases h with ⟨rfl,⟨i,j⟩|⟨i,j⟩⟩|⟨rfl,i,j⟩|⟨rfl,⟨i,j⟩|⟨i,j⟩⟩|⟨rfl,i,j⟩ <;>
      rw [i,j] at ok <;> simp [ok]
  · cases h : parity i <;> simp [a,b,takeH,side,h]
end Q6TwoAxis.Mid25

namespace Cert26.P25
open Cert26
open Q6TwoAxis.Mid25
structure Graph (u : Nat) (w : Fin 26 → Nat) (v : Nat → Bool) : Prop where
  hu : u = 26
  inj : Function.Injective w
  bound : ∀ i, w i < 64
  occurs : ∀ x, v x = true ↔ ∃ i, w i = x
  link : ∀ i j, w j ∈ adj (w i) ↔ seq u i j

variable {u : Nat} {w : Fin 26 → Nat} {v : Nat → Bool}
theorem Graph.inside (g : Graph u w v) (i : Fin 26) : v (w i) :=
  (g.occurs _).mpr ⟨i,rfl⟩
theorem Graph.bd (g : Graph u w v) (x : Nat) (hx : v x) : x < 64 := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  exact g.bound i

end Cert26.P25
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25
def site (i : N) (a : Bool) : Nat := if a then i.val+32 else i.val
set_option maxHeartbeats 6000000 in
theorem nearby : ∀ i j : N, ∀ a b : Bool,
    site j b ∈ Cert26.adj (site i a) ↔
    (a = b ∧ near i j = true) ∨ (a ≠ b ∧ i = j) := by decide +kernel

theorem siteInj {i j : N} {a b : Bool} (e : site i a = site j b) : i = j ∧ a = b := by
  exact (by decide +kernel : ∀ i j : N, ∀ a b : Bool, site i a = site j b → i = j ∧ a = b) i j a b e

def physical (x : X) (G : N ≃ W) (r : Bool) (i : Fin 26) :=
  site (G.symm (q x i)) (x i 0 ^^ r)
def present (w : Fin 26 → Nat) (z : Nat) : Bool := decide (∃ i, w i = z)

theorem graph (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x)
    (G : N ≃ W) (hG : ∀ i j, near i j = true ↔ edge (G i) (G j)) (r : Bool) :
    Cert26.P25.Graph u (physical x G r) (present (physical x G r)) := by
  constructor
  · exact hu
  · intro i j e
    obtain ⟨a,b⟩ := siteInj e
    have h := G.symm.injective a
    have t : x i 0 = x j 0 := by cases r <;> simpa using b
    exact hx.1 (funext fun k => Fin.cases t (fun l => congrFun h l) k)
  · intro i; unfold physical site; split <;> omega
  · intro z; simp [present]
  · intro i j
    unfold physical
    rw [nearby,hG,Equiv.apply_symm_apply,Equiv.apply_symm_apply,adj u x hx]
    cases r <;> simp [Ne]

theorem massPair (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x)
    (G : N ≃ W) (hG : ∀ i j, near i j = true ↔ edge (G i) (G j)) (r : Bool) (a : N) :
    let v := present (physical x G r)
    mass x (G a) = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0) := by
  let w := physical x G r
  let v := present w
  have g := graph u x hu hx G hG r
  have cnt (z : Nat) : (∑ i, if w i = z then (1:ℤ) else 0) = if v z then 1 else 0 := by
    by_cases hv : v z
    · obtain ⟨i,rfl⟩ := (g.occurs _).mp hv
      unfold w; simp only [if_pos hv,g.inj.eq_iff,Fintype.sum_ite_eq']
    · have ne (i) : w i ≠ z := fun h => hv ((g.occurs _).mpr ⟨i,h⟩)
      simp [ne,hv]
  change mass x (G a) = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0)
  rw [←cnt,←cnt,←Finset.sum_add_distrib]
  unfold mass push
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : q x i = G a ↔ G.symm (q x i) = a := by rw [Equiv.symm_apply_eq]
  simp only [eq]
  exact (by decide +kernel : ∀ a b : N, ∀ c : Bool, (if b=a then (1:ℤ) else 0) =
    (if site b c = a.val then 1 else 0) + (if site b c = a.val+32 then 1 else 0)) a (G.symm (q x i)) (x i 0 ^^ r)

def embed (p : Fin 6 ≃ Fin 6) (G : N ≃ W) (r : Bool) (x : Word) :=
  site (G.symm (fun i => x (p i.succ))) (x (p 0) ^^ r)

theorem fullIso (p : Fin 6 ≃ Fin 6) (G : N ≃ W)
    (hG : ∀ i j, near i j = true ↔ edge (G i) (G j)) (r : Bool) :
    Q6TwoAxis.Pair26.Iso (embed p G r) := by
  constructor
  · intro i; unfold embed site; split <;> omega
  · intro x y e
    obtain ⟨a,b⟩ := siteInj e
    have h := G.symm.injective a
    have t : x (p 0) = y (p 0) := by cases r <;> simpa using b
    funext k
    obtain ⟨l,rfl⟩ := p.surjective k
    exact Fin.cases t (fun j => congrFun h j) l
  · intro i j
    unfold embed
    rw [nearby,hG,Equiv.apply_symm_apply,Equiv.apply_symm_apply,G.symm.injective.eq_iff]
    have eq : (i (p 0) ^^ r) = (j (p 0) ^^ r) ↔ i (p 0) = j (p 0) := by cases r <;> simp
    simp only [Ne,eq]
    constructor
    · rintro (⟨h,a,ne,t⟩|⟨ne,e⟩)
      · refine ⟨p a.succ,ne,?_⟩
        intro b
        obtain ⟨l,rfl⟩ := p.surjective b
        cases l using Fin.cases with
        | zero => exact fun _ => h
        | succ b => exact fun hb => t b (fun e => hb (congrArg p (congrArg Fin.succ e)))
      · refine ⟨p 0,ne,?_⟩
        intro b
        obtain ⟨l,rfl⟩ := p.surjective b
        cases l using Fin.cases with
        | zero => exact fun h => False.elim (h rfl)
        | succ b => exact fun _ => congrFun e b
    · rintro ⟨a,ne,t⟩
      obtain ⟨l,rfl⟩ := p.surjective a
      cases l using Fin.cases with
      | zero => exact .inr ⟨ne,funext fun b => t _ (p.injective.ne (Fin.succ_ne_zero b))⟩
      | succ a => exact .inl ⟨t _ (p.injective.ne (Ne.symm (Fin.succ_ne_zero a))),a,ne,
          fun b hb => t _ (fun e => hb (Fin.succ_inj.mp (p.injective e)))⟩

end Q6TwoAxis.Mid25
namespace Cert26.L.Pair25
open Q6TwoAxis.Pair26

def HasChart (x : Fin 26 → Word) :=
  ∃ (f : Word → Nat), Iso f ∧ ∃ entry ∈ hosts25,
    (∀ t, entry.1.testBit t = true ↔ ∃ j, f (x j) = t) ∧
    (∀ t, entry.2.testBit t = true ↔ t = f (x 0) ∨ t = f (x 25))

end Cert26.L.Pair25
namespace Cert26.L.Pair25
open Q6TwoAxis.Pair26
set_option maxHeartbeats 8000000 in
theorem endTable : ∀ t ∈ hosts25, (bits t.2).length = 2 ∧ t.2 < 2^64 ∧
    ∀ i : Fin 64, t.1.testBit i.val → deg t.1 i.val = 1 → t.2.testBit i.val := by decide +kernel

theorem markEnds (x : Fin 26 → Word)
    (inj : Function.Injective x)
    (ind : ∀ i j, edge6 (x i) (x j) ↔ i.val+1=j.val ∨ j.val+1=i.val)
    (f : Word → Nat) (hf : Iso f) (t : Nat × Nat) (mem : t ∈ hosts25)
    (occ : ∀ a, t.1.testBit a = true ↔ ∃ j, f (x j) = a) : HasChart x := by
  refine ⟨f,hf,t,mem,occ,?_⟩
  obtain ⟨sz,bd,info⟩ := endTable _ mem
  let w := f ∘ x
  have nd : ∀ i : Fin 64, (Cert26.adj i.val).Nodup := by decide +kernel
  have tip (i j : Fin 26) (e : ∀ k : Fin 26, (i.val+1=k.val ∨ k.val+1=i.val) ↔ k = j) :
      w i ∈ bits t.2 := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),info ⟨_,hf.bd _⟩ ((occ _).mpr ⟨i,rfl⟩) ?_⟩
    refine lengths ((nd ⟨_,hf.bd _⟩).filter t.1.testBit) (List.nodup_singleton (w j)) ?_
    intro a
    rw [List.mem_filter,occ,List.mem_singleton]
    constructor
    · rintro ⟨ad,k,rfl⟩
      have h := (e k).mp ((ind i k).mp ((hf.link _ _).mp ad))
      subst k
      rfl
    · rintro rfl
      exact ⟨(hf.link _ _).mpr ((ind _ _).mpr ((e j).mpr rfl)),j,rfl⟩
  have l := tip 0 1 (by intro k; omega)
  have r := tip 25 24 (by intro k; omega)
  have ne : w 0 ≠ w 25 := (hf.inj.comp inj).ne (by decide)
  intro a
  constructor
  · intro hit
    have lt : a < 64 := by
      by_contra! h
      have g := Nat.testBit_lt_two_pow (bd.trans_le (Nat.pow_le_pow_right (by decide) h))
      simp [g] at hit
    have u : a ∈ bits t.2 := List.mem_filter.mpr ⟨List.mem_range.mpr lt,hit⟩
    change a = w 0 ∨ a = w 25
    by_contra! h
    have n : [a,w 0,w 25].Nodup := by simp [ne,h.1,h.2]
    have sub : [a,w 0,w 25] ⊆ bits t.2 := by simp [List.cons_subset,u,l,r]
    have big := n.length_le_of_subset sub
    rw [sz] at big
    contradiction
  · rintro (rfl|rfl)
    · exact (List.mem_filter.mp l).2
    · exact (List.mem_filter.mp r).2
end Cert26.L.Pair25
namespace Cert26.L.Pair25
open Q6TwoAxis.Mid25

theorem middleValid (x : Fin 26 → Nat) (bd : ∀ i, x i < 64) (inj : Function.Injective x)
    (links : ∀ i j, x j ∈ adj (x i) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ValidPair 0 (track x) (x 0) (x 25) := by
  have al (i j : Fin 26) (s : i.val+1 = j.val) : shade (x i) = !shade (x j) :=
    flip ⟨_,bd _⟩ _ ((links i j).mpr (.inl s))
  have sz : ((List.range 64).filter (track x)).length = 26 := by
    have eq : ((List.range 64).filter (track x)).length = ((List.finRange 26).map x).length := by
      refine lengths ((List.nodup_range).filter _) ((List.nodup_finRange 26).map inj) ?_
      intro a
      simp only [List.mem_filter,List.mem_range,track,decide_eq_true_eq,List.mem_map,List.mem_finRange,true_and]
      exact ⟨And.right,fun h => ⟨by obtain ⟨j,rfl⟩ := h; exact bd _,h⟩⟩
    simpa using eq
  have val (i : Fin 26) :
      ((adj (x i)).filter (track x)).length =
        (if i = 0 ∨ i = 25 then 1 else 2) := by
    let neighbors := fun i : Fin 26 => (List.finRange 26).filter
      fun j => decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    have sizes : ∀ j, (neighbors j).length = (if j = 0 ∨ j = 25 then 1 else 2) := by
      unfold neighbors
      decide +kernel
    have nd : ∀ a : Fin 64, (adj a.val).Nodup := by decide +kernel
    rw [←sizes i,←List.length_map (f := x)]
    refine lengths ((nd ⟨_,bd i⟩).filter _) (((List.nodup_finRange 26).filter _).map inj) ?_
    intro a
    simp only [neighbors,List.mem_map,List.mem_filter,List.mem_finRange,true_and,track,decide_eq_true_eq]
    constructor
    · rintro ⟨e,j,rfl⟩; exact ⟨j,(links i j).mp e,rfl⟩
    · rintro ⟨j,e,rfl⟩; exact ⟨(links i j).mpr e,j,rfl⟩
  refine ⟨⟨?_,sz,?_,?_⟩,opposite x bd (fun i j e => (links i j).mpr (.inl e)),demand x inj bd al⟩
  · intro a h; obtain ⟨i,rfl⟩ := of_decide_eq_true h; exact bd _
  · intro a h; obtain ⟨i,rfl⟩ := of_decide_eq_true h; rw [val]; simp [budget]; split <;> omega
  · intro a h; obtain ⟨i,rfl⟩ := of_decide_eq_true h
    rw [val]
    simp only [budget,Nat.zero_testBit,Bool.false_eq_true,↓reduceIte,inj.eq_iff]
    split_ifs <;> omega
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def swap32 (x : Nat) := ((x &&& 4294967295) <<< 32) ||| ((x >>> 32) &&& 4294967295)
def mate (i : Nat) := if i < 32 then i+32 else i-32
theorem swap32_ok (x i : Nat) (hi : i < 64) :
    (swap32 x).testBit i = x.testBit (mate i) := by
  unfold swap32
  rw [show 4294967295 = (2:Nat)^32-1 by decide,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_and,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight]
  by_cases a : i < 32
  · simp [mate,a,show ¬32 ≤ i by omega,Nat.add_comm]
  · simp [mate,a,show 32 ≤ i by omega,show i-32 < 32 by omega]
def single (s : Nat) := (s &&& 4294967295) ||| ((s &&& 4294967295) <<< 32)
theorem paired {v : Nat → Bool} {s i : Nat} (g : oriented v s) (hit : (single s).testBit i) :
    i < 64 ∧ mate i < 64 ∧ v i = !v (mate i) := by
  unfold single at hit
  rw [show 4294967295 = (2:Nat)^32-1 by decide,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_and,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one] at hit
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hit
  rcases hit with ⟨a,b⟩|⟨a,b,c⟩
  · simp only [mate,if_pos b]
    exact ⟨by omega,by omega,by rcases g i b a with h|h <;> simp [h]⟩
  · have j := g (i-32) c b
    rw [Nat.sub_add_cancel a] at j
    simp only [mate,if_neg (Nat.not_lt.mpr a)]
    exact ⟨by omega,by omega,by rcases j with h|h <;> simp [h]⟩

def assign (s l h : Nat) :=
  let r := dropBits h (swap32 l &&& single s)
  (l ||| dropBits (single s) (swap32 r),r)

variable {v : Nat → Bool} {s l h b z : Nat}
theorem assign_ok (p : ValidPair 0 v b z) (fit : Fits v l h) (g : oriented v s) :
    Fits v (assign s l h).1 (assign s l h).2 := by
  let r := dropBits h (swap32 l &&& single s)
  have u (i : Nat) (a : v i) : r.testBit i := by
    have hi := p.bd _ a
    unfold r; rw [drops hi,Nat.testBit_and,swap32_ok _ _ hi,Bool.and_eq_true]
    refine ⟨fit.2 i a,fun t => ?_⟩
    have eq := (paired g t.2).2.2
    simp [a,fit.1 _ t.1] at eq
  refine ⟨?_,u⟩
  intro i hit
  change (l ||| dropBits (single s) (swap32 r)).testBit i = true at hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with a|a
  · exact fit.1 _ a
  have hi := boundDrop a
  rw [drops hi,swap32_ok _ _ hi] at a
  rw [(paired g a.1).2.2]
  have n := mt (u (mate i)) a.2
  simpa using n
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def scan (s l h : Nat) : Option (Nat × Nat) :=
  match step 0 l h with
  | none => none
  | some (a,r) =>
    let (x,y) := assign s a r
    if dropBits x y == 0 then some (x,y) else none

variable {v : Nat → Bool} {s l h b z : Nat}
theorem scan_ok (p : ValidPair 0 v b z) (fit : Fits v l h) (g : oriented v s) :
    ∃ a r, scan s l h = some (a,r) ∧ Fits v a r := by
  obtain ⟨x,y,e,f⟩ := step_ok p fit
  have u := assign_ok p f g
  have noneLeft : dropBits (assign s x y).1 (assign s x y).2 = 0 := by
    by_contra ne
    obtain ⟨i,h⟩ := existsBit ne
    rw [drops (boundDrop h)] at h
    exact h.2 (u.2 _ (u.1 _ h.1))
  simp only [scan,e,noneLeft,beq_self_eq_true,↓reduceIte]
  exact ⟨_,_,rfl,u⟩
def read25 : Nat → List Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_,_ => 0
  | fuel+1,bank,s,l,h,c =>
    match scan s l h with
    | none => c+1
    | some (a,r) =>
      if a != l || r != h then read25 fuel bank s a r c else
      if a == r then (if bank.contains a then c+1 else 0) else
      let k := c%32
      if s.testBit k then
        let n := read25 fuel bank s (a ||| (1 <<< k))
          (r &&& (18446744073709551615 ^^^ (1 <<< (k+32)))) (c >>> 5)
        if n = 0 then 0 else
        read25 fuel bank s (a ||| (1 <<< (k+32)))
          (r &&& (18446744073709551615 ^^^ (1 <<< k))) (n-1)
      else 0

def reaches (bank : List Nat) (v : Nat → Bool) := ∃ x ∈ bank, Fits v x x
theorem read_ok (p : ValidPair 0 v b z) (g : oriented v s)
    (bank : List Nat) (avoid : ¬ reaches bank v)
    (fuel l h c : Nat) (fit : Fits v l h) : read25 fuel bank s l h c = 0 := by
  induction fuel generalizing l h c with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨a,r,e,f⟩ := scan_ok p fit g
    rw [read25,e]
    dsimp only
    split
    · exact ih _ _ _ f
    split
    next eq =>
      split
      next h =>
        exact False.elim (avoid ⟨a,List.contains_iff_mem.mp h,by rwa [beq_iff_eq.mp eq] at f ⊢⟩)
      next => rfl
    split
    next bit =>
      rcases g _ (Nat.mod_lt _ (by decide)) bit with ⟨u,t⟩|⟨u,t⟩
      · rw [ih _ _ _ (up f p.bd _ _ u t),if_pos rfl]
      · split
        · rfl
        · exact ih _ _ _ (up f p.bd _ _ u t)
    next => rfl
def singles (d h : Nat) := 4294967295 ^^^ (d ||| h)
def baseLow (d i : Nat) := (d ||| (d <<< 32)) ||| (1 <<< i)
def baseHigh (h i : Nat) :=
  let y := 4294967295 ^^^ h
  (y ||| (y <<< 32)) &&& (18446744073709551615 ^^^ (1 <<< (i+32)))
def verify25 (d h i c : Nat) (bank : List Nat) : Bool :=
  let s := singles d h
  s.testBit i && read25 72 bank s (baseLow d i) (baseHigh h i) c == 1
theorem certify (d h i c : Nat) (bank : List Nat) (ok : verify25 d h i c bank)
    (p : ValidPair 0 v b z) (g : oriented v (singles d h))
    (f : Fits v (baseLow d i) (baseHigh h i)) : reaches bank v := by
  by_contra n
  have e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
  rw [read_ok p g _ n _ _ _ _ f] at e
  contradiction
end Cert26.L.Pair25
namespace Cert26.L.Pair25
abbrev Item := Nat × Nat × Nat × List Nat
def passes (d : Nat) (r : Item) := (r.1 < 2^32 && (d &&& r.1) == 0) &&
  verify25 d r.1 r.2.1 r.2.2.1 r.2.2.2
theorem unpack {d : Nat} {xs : List Item} (h : xs.all (passes d))
    (r : Item) (hr : r ∈ xs) : r.1 < 2^32 ∧ d &&& r.1 = 0 ∧
    verify25 d r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h r hr)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  exact ⟨of_decide_eq_true a,beq_iff_eq.mp b,c⟩
theorem first {d h i code : Nat} {bank : List Nat} (yes : verify25 d h i code bank) :
    (singles d h).testBit i := (Bool.and_eq_true_iff.mp yes).1
end Cert26.L.Pair25
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25
theorem bitBound (d i : Nat) (hd : d < 2^32) (hi : 32 ≤ i) : d.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) hi))

theorem layers (d : Nat) (hd : d < 2^32) (v : Nat → Bool)
    (both : ∀ i : N, d.testBit i.val → v i.val = true ∧ v (i.val+32) = true) :
    ∀ z, (d ||| (d <<< 32)).testBit z → v z := by
  intro z h
  rw [Nat.testBit_or,Nat.testBit_shiftLeft] at h
  by_cases l : z < 32
  · exact (both ⟨z,l⟩ (by simpa [Nat.not_le.mpr l] using h)).1
  rw [bitBound _ _ hd (by omega)] at h
  have e : d.testBit (z-32) = true := by simpa [Nat.le_of_not_gt l] using h
  have r : z-32 < 32 := by by_contra! a; rw [bitBound _ _ hd a] at e; contradiction
  simpa [Nat.sub_add_cancel (Nat.le_of_not_gt l)] using (both ⟨z-32,r⟩ e).2
def cell25 (D H : Nat) (i : N) : ℤ :=
  if D.testBit i.val then 2 else if H.testBit i.val then 0 else 1

set_option maxRecDepth 2048 in
theorem layerRoot (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x)
    (D H : Nat) (G : N ≃ W)
    (hG : ∀ i j, near i j = true ↔ edge (G i) (G j))
    (hm : ∀ i, cell25 D H i = mass x (G i))
    (d : D < 2^32) (h : H < 2^32) (dis : D &&& H = 0)
    (i code : Nat) (bank : List Nat) (yes : Cert26.L.Pair25.verify25 D H i code bank) :
    ∃ r, Cert26.L.Pair25.reaches bank (present (physical x G r)) := by
  let S := 4294967295 ^^^ (D ||| H)
  let U := 4294967295 ^^^ H
  have hit := Cert26.L.Pair25.first yes
  change S.testBit i = true at hit
  have short : i < 32 := by
    by_contra! e
    unfold S at hit; rw [show (4294967295:Nat) = 2^32-1 by decide] at hit
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_or,bitBound _ _ d e,bitBound _ _ h e] at hit
    simp [Nat.not_lt.mpr e] at hit
  have mono (a : N) (ha : S.testBit a.val) : mass x (G a) = 1 := by
    rw [←hm,cell25]
    simp only [S,show (4294967295:Nat) = 2^32-1 by decide,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one,decide_eq_true a.isLt] at ha
    cases da : D.testBit a.val <;> cases dh : H.testBit a.val <;> simp [da,dh] at ha ⊢
  have m := mono ⟨i,short⟩ hit
  have occ1 : occ x (G ⟨i,short⟩) = 1 := by have := columnTypes u x hx (G ⟨i,short⟩); omega
  unfold occ at occ1
  split at occ1
  case isFalse => contradiction
  next ex =>
    obtain ⟨j,hj⟩ := ex
    let r := x j 0
    let v := present (physical x G r)
    have g := graph u x hu hx G hG r
    have both (a : N) := massPair u x hu hx G hG r a
    have one : Cert26.oriented v S := by
      intro n hn sn
      have t : mass x (G ⟨n,hn⟩) = (if v n then 1 else 0) + (if v (n+32) then 1 else 0) := both ⟨n,hn⟩
      rw [mono ⟨n,hn⟩ sn] at t
      cases c : v n <;> cases b : v (n+32) <;> simp [c,b] at t ⊢
    have ha : v i := (g.occurs i).mpr ⟨j,by simp [physical,hj,r,site]⟩
    have hb : v (i+32) = false := by
      rcases one i short hit with t|t
      · exact t.2
      · simp [ha] at t
    have fit : Cert26.Fits v (D ||| (D <<< 32)) (U ||| (U <<< 32)) := by
      constructor
      · apply layers D d
        intro a da
        have t : cell25 D H a = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0) :=
          (hm a).trans (both a)
        rw [cell25,if_pos da] at t
        split_ifs at t <;> first | exact ⟨by assumption,by assumption⟩ | omega
      · have alive (a : N) (hv : v a.val = true ∨ v (a.val+32) = true) : U.testBit a.val := by
          have t : cell25 D H a = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0) :=
            (hm a).trans (both a)
          have no := congrArg (fun z : Nat => z.testBit a.val) dis
          simp only [Nat.testBit_and,Nat.zero_testBit] at no
          simp only [U,show (4294967295:Nat) = 2^32-1 by decide,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true a.isLt]
          unfold cell25 at t
          cases da : D.testBit a.val <;> cases dh : H.testBit a.val <;> simp [da,dh] at no t ⊢
          rcases hv with hv|hv <;> rw [if_pos hv] at t <;> split_ifs at t <;> omega
        intro z hz
        rw [Nat.testBit_or,Nat.testBit_shiftLeft]
        by_cases l : z < 32
        · exact Bool.or_eq_true_iff.mpr (.inl (alive ⟨z,l⟩ (.inl hz)))
        have b := g.bd z hz
        refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),alive ⟨z-32,by omega⟩ (.inr ?_)⟩))
        simpa [Nat.sub_add_cancel (Nat.le_of_not_gt l)] using hz
    have ok := Cert26.L.Pair25.middleValid _ g.bound g.inj (by
      intro a b
      rw [g.link,seq]
      omega)
    exact ⟨r,Cert26.L.Pair25.certify _ _ _ _ _ yes ok one (Cert26.up fit g.bd i (i+32) ha hb)⟩
end Q6TwoAxis.Mid25
end
namespace Cert26
def act (t i : Nat) : Nat := (t >>> (6*i)) % 64
def CheckMap (t m a : Nat) : Bool := (List.range 64).all fun i =>
  let j := act t i
  (a.testBit j == m.testBit i) &&
    (((adj i).map (act t)).all fun b => (adj j).contains b)

def InvMap (t r : Nat) : Bool :=
  (List.range 64).all fun i => act r (act t i) == i
structure Move (f : Nat → Nat) (m a : Nat) : Prop where
  bd : ∀ i, f i < 64
  inj : ∀ i j, i < 64 → j < 64 → f i = f j → i = j
  adj' : ∀ i j, i < 64 → j < 64 → (f j ∈ adj (f i) ↔ j ∈ adj i)
  bit : ∀ i, i < 64 → a.testBit (f i) = m.testBit i

theorem forward {t m a : Nat} (ok : CheckMap t m a) (i j : Nat) (h : i < 64) (e : j ∈ adj i) :
    act t j ∈ adj (act t i) := by
  have s := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_range.mpr h))
  exact List.contains_iff_mem.mp (List.all_eq_true.mp s.2 _ (List.mem_map_of_mem e))

theorem moveOf {t r m a : Nat} (ok : CheckMap t m a) (rev : CheckMap r a m) (inv : InvMap t r) :
    Move (act t) m a := by
  have b (i) : act t i < 64 := Nat.mod_lt _ (by decide)
  have v (i) (h : i < 64) : act r (act t i) = i :=
    beq_iff_eq.mp (List.all_eq_true.mp inv _ (List.mem_range.mpr h))
  refine ⟨b,fun i j hi hj e => (v i hi).symm.trans ((congrArg (act r) e).trans (v j hj)),?_,?_⟩
  · intro i j hi hj
    refine ⟨fun e => ?_,forward ok i j hi⟩
    simpa only [v i hi,v j hj] using forward rev _ _ (b i) e
  · intro i hi
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))).1
end Cert26
namespace Cert26.L.Pair25
open Q6TwoAxis.Pair26
abbrev Direction := Nat × Nat × Nat × Nat
def moveTest (a : Direction) : Bool :=
  let (x,y,t,r) := a
  CheckMap t x y && CheckMap r y x && InvMap t r &&
    hosts25.any (fun p => p.1 == y) && InvMap r t && y < 2^64
def sepTest (q : Nat × Nat) : Bool :=
  sep q.1 q.2 && (bits q.1).any q.2.testBit && (bits q.1).any fun i => !q.2.testBit i
def cycleTest (m : Nat) : Bool := (bits m).all fun i => deg m i == 2
end Cert26.L.Pair25
namespace Cert26.L.Pair25
open Q6TwoAxis.Pair26
def Middle (x : Fin 26 → Word) :=
  Function.Injective x ∧ ∀ i j, edge6 (x i) (x j) ↔ i.val+1=j.val ∨ j.val+1=i.val
def Lands (m : Nat) :=
  ∀ x, Middle x → ∀ f, Iso f → (∀ i, m.testBit i ↔ ∃ j, f (x j) = i) → HasChart x

theorem transfer (a : Direction) (ok : moveTest a) : Lands a.1 := by
  obtain ⟨m,n,t,r⟩ := a
  simp only [moveTest,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨u,w⟩,iv⟩,p,mem,rfl⟩,rev⟩,bd⟩ := ok
  have g := moveOf u w iv
  intro x hx f hf occ
  let F := act t ∘ f
  have hF : Iso F :=
    ⟨fun i => g.bd _,fun i j h => hf.inj (g.inj _ _ (hf.bd i) (hf.bd j) h),
     fun i j => (g.adj' _ _ (hf.bd i) (hf.bd j)).trans (hf.link i j)⟩
  refine markEnds x hx.1 hx.2 F hF p mem ?_
  intro i
  constructor
  · intro e
    have le : i < 64 := by
      by_contra! h
      have ne := Nat.testBit_lt_two_pow (bd.trans_le (Nat.pow_le_pow_right (by decide) h))
      simp [ne] at e
    have eq := beq_iff_eq.mp (List.all_eq_true.mp rev i (List.mem_range.mpr le))
    have h := g.bit (act r i) (Nat.mod_lt _ (by decide))
    rw [eq,e] at h
    obtain ⟨j,hj⟩ := (occ _).mp h.symm
    exact ⟨j,(congrArg (act t) hj).trans eq⟩
  · rintro ⟨j,rfl⟩
    exact (g.bit _ (hf.bd _)).trans ((occ _).mpr ⟨j,rfl⟩)

theorem broken (a : Nat × Nat) (ok : sepTest a) : Lands a.1 := by
  obtain ⟨m,t⟩ := a
  simp only [sepTest,Bool.and_eq_true,List.any_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨div,i,hi,hit⟩,j,hj,miss⟩ := ok
  intro x hx f hf occ
  have fixed (k : Fin 26) : t.testBit (f (x k)) = t.testBit (f (x 0)) := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have s := (hf.link _ _).mpr ((hx.2 _ _).mpr (.inl (show k.castSucc.val+1=k.succ.val by rfl)))
      have e := List.all_eq_true.mp (List.all_eq_true.mp div _ (List.mem_filter.mpr
        ⟨List.mem_range.mpr (hf.bd _),(occ _).mpr ⟨k.castSucc,rfl⟩⟩)) _ s
      have h := (occ _).mpr ⟨k.succ,rfl⟩
      simp only [h,Bool.not_true,Bool.false_or,beq_iff_eq] at e
      exact e.symm.trans ih
  obtain ⟨k,rfl⟩ := (occ _).mp (List.mem_filter.mp hi).2
  obtain ⟨l,rfl⟩ := (occ _).mp (List.mem_filter.mp hj).2
  rw [fixed k,←fixed l,miss] at hit
  contradiction

theorem circuit (m : Nat) (ok : cycleTest m) : Lands m := by
  intro x hx f hf occ
  have h := beq_iff_eq.mp (List.all_eq_true.mp ok (f (x 0))
      (List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),(occ _).mpr ⟨0,rfl⟩⟩))
  have n : ∀ i : Fin 64, (adj i.val).Nodup := by decide +kernel
  have sub : (adj (f (x 0))).filter m.testBit ⊆ [f (x 1)] := by
    intro i hi
    obtain ⟨e,t⟩ := List.mem_filter.mp hi
    obtain ⟨j,rfl⟩ := (occ _).mp t
    have ne := (hx.2 _ _).mp ((hf.link _ _).mp e)
    have eq : j = 1 := by omega
    simp [eq]
  have le := ((n ⟨_,hf.bd _⟩).filter m.testBit).length_le_of_subset sub
  unfold deg at h
  simp only [List.length_singleton] at le
  omega
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def broken25 : List (Nat × Nat) := [
(5670438757431411137, 5620617679283945472),
(5526332365448577473, 5476511287301111808),
(3299291630027573765, 3526527488),
(3306047029467056645, 2369016824177098752),
(3288033180713388549, 2351002975423430656),
(3281277781273905669, 3526527488),
(8101567817445372609, 155035435597825),
(8110259456860918209, 39687976011174145),
(10002905995982831825, 1949171712),
(8371770394793768453, 8371628757328330752),
(14353676546798804483, 13369344),
(1058757137050534337, 1008936058903068672),
(10002905994925867217, 892207104),
(1855829124843488273, 54044020162166784),
(13046506805858956805, 15728640),
(3832141970404308485, 3832000332938870784),
(1058757137050534083, 1008936058903068672),
(772778560779092163, 3041165504),
(2507482522283311299, 57420895248973824),
(2498475323030667459, 2639298752),
(14501919421873701905, 14429580347656110080),
(6431468891504821265, 2785985536),
(14587201134298841283, 49344),
(5984897588245055043, 176609055211520),
(6675243401158115649, 6629362423163781120),
(8371782145840083009, 8371628757328330752),
(14089918258839193795, 205818048),
(6070442736253759553, 6070289347742007296),
(14073362911727737539, 279990464),
(15072000979388953737, 771781632),
(12792831023284138377, 74766790688768),
(7190401466651280777, 271712256),
(11584801996157387145, 1580335104),
(6540132697933399065, 5818703495120814080),
(12792831022210658697, 74766790688768),
(12790588018489995657, 242614272),
(2698967935413867657, 268456960),
(12737688315989500569, 1140850688),
(15033923792065053849, 570425344),
(14587728229865152601, 14587722143006457856),
(5630257689117412425, 5630062484166541312),
(13260925283833395225, 1205993472),
(12808602692945621145, 1310851072),
(13258674033775523865, 13258597302978740224),
(2713950980362342857, 2315386880),
(11255205242809708617, 1166995253442379776),
(11111103248906937417, 536879104),
(1023075270317395017, 1022880065366523904),
(6098776086144663881, 6052895073790590976),
(3793531211793211721, 3225460800),
(1019697570596867145, 1019502365645996032),
(13260925282759915545, 132513792),
(12808602691872141465, 237371392),
(13258674032702044185, 13258597302978740224),
(6492468868888789449, 2686582784),
(11918215428194230809, 11538785195276632064),
(6675232440384799561, 6629351428047503360),
(6098773887121408329, 6052892874767335424),
(5963665898331750729, 2686500928),
(15169023534533232969, 538968064),
(11278476405869037897, 1152976480188235776),
(11137738917546477897, 2228224),
(6492468868872013257, 2686582784),
(6492468868872014937, 2686582784),
(11846162232202813977, 11538785195276632064),
(6067654409511455817, 6067474597974900736),
(5816648549332814937, 2718040064),
(12808602691738968729, 67371008),
(3373605696786301313, 3014656),
(3085384116727611777, 3014656),
(4234892737041301649, 4179441609269575680),
(3082006416806543505, 3026555289034817536),
(5522392265514583425, 5476511287301111808),
(8109697056696996225, 8070571478526984192),
(10129005136218852225, 1886257152),
(12719674432981476225, 1283063808),
(3658434181731098769, 3602983055989407744),
(6098787044872208529, 6052906068906868736),
(3658434183761133713, 3602983055989407744),
(6092031645315285125, 6052906068906868736),
(14353676323586325699, 805318656),
(5130374655475727555, 805318656),
(5670439307187192003, 2969567232),
(5526332915204358339, 2969567232),
(12057403464115436229, 1479162368),
(16432547421861600387, 16432546523763441664),
(4330954409346683414, 3463444107257466896),
(11926433508812964374, 11565296689708318736),
(16217855977993967766, 76842737361489936),
(14485082827627078806, 73464986101351428),
(11944447907322413590, 11583311088217767952),
(11079730390757564950, 9853889197147176964),
(6493137427794965654, 5769181562818015376),
(4330813671858328214, 3463303369769111696),
(7084835212034906774, 2450556342495087234),
(11900217853079996054, 11538785204043252354),
(11032135830966915734, 9802647548096152194),
(14557131625870304406, 1407392130532356),
(12394807869933666966, 844433553621506),
(16145798384224475286, 4785143591997456),
(15571764254215623318, 5514738335748),
(16169630298485147286, 18760418263056),
(14436857148118258326, 5514738335748),
(10780109074111681046, 9262391514663748098),
(7233401223080886806, 4917935210471669764),
(10503410375976043030, 9277569182332108804),
(10503410375942496790, 9277569182332108804),
(7089881968193217686, 2458967604166566018),
(7233401220933403286, 4917935208324186244),
(7364583953212349590, 4901112680422608004),
(7220503949508582550, 4901112680422608004),
(14318071409787185494, 14173954013141139540),
(15176007138601511254, 15031889742155219028),
(5952846759880499286, 144117398591709186),
(5094911031068197206, 144117398793486594),
(5952846759882522966, 144117398593732866),
(5808732671316271190, 3310027481090),
(14269286078873143894, 14124607931286552660),
(13999070101230914134, 13854391953644322900),
(7396127294814914646, 2281736192),
(6505054484507460438, 2694840320),
(6492332526771022089, 722865157948090376),
(425213072464438809, 184752481509896),
(4945909556985503755, 4899991161369788416),
(6044578409379620041, 4296081409),
(6787664101385530441, 4311810049),
(7386858355963765065, 4899991161369788416),
(5900464320815391945, 5900279565616480257),
(4891658004284400841, 4891473249085489153),
(5900464318701462729, 5900279565616480257),
(11943876380320784397, 360582677960589325),
(11655716372980342797, 1580335104),
(281097885763855561, 280913130564943873),
(14169234862180458825, 52776563433536),
(914640334368710985, 864818675029418048),
(6067093658161739849, 6066917149891428353),
(14169234862448369739, 52777016418368),
(15033925990702178379, 251658240),
(425213072464503369, 184752481509896),
(425213074343027401, 425028318640799745),
(5089743270051357001, 4899991161369788416),
(14304319211736457545, 14159322210749644808),
(5081017545773326665, 4899991161369788416),
(4945909556952211785, 4899991161369788416),
(5900464318164592329, 5900279565616480257),
(4945909556985241675, 4899991161369788416),
(321626434781586009, 321449925256675409),
(11584784403971350921, 1580335104),
(9278958986943701385, 9278822611561742593),
(11049758746965337753, 1140868096),
(10474423894568756889, 1140868096),
(12394298465358882841, 281479271677969),
(11854992135094970457, 11565279611575117832),
(11818963612962301977, 1407320064),
(10124501570463901785, 281480670609489),
(2041436340240927833, 2041256531435061248),
(1880783122915007513, 1157706583774334993),
(15710000984763796569, 1407379193331793),
(1887647923777579577, 1887571194186825728),
(2041295740191525977, 2041256531435061248),
(1464975590084987993, 1464795781279121408),
(11111019960623966777, 11110943231033212928),
(11264667777037913177, 11264628568281448448),
(7360359988295410025, 2458965570625249320),
(6348211156618086761, 578747910974375976),
(7216253596312576361, 2314859178642415656),
(5807779201333627241, 38315955689916456),
(9478318448995211625, 216454399631823137),
(11830041879913904233, 291608114694916105),
(14000178765475698793, 146929976699324425),
(4333967427634897257, 866107338087072009),
(9463893600546325334, 9223512774343131136),
(240591932435727190, 211106232532992),
(14173957321222957398, 14173954013141139540),
(15031893050037283158, 15031889742155219028),
(13885797313815423318, 13885794005733605460),
(5808591381926685014, 5808588074044620884),
(4950655653112359254, 4950652345030541396),
(13877071589337639254, 13871157221045305344),
(14074458116039413910, 216741255596736518),
(10503401579883053590, 9277560386239119364),
(1282008663958274582, 153949948919812),
(1280038339121299990, 54043195528445952),
(7364724690700702870, 4901253417910961284),
(14074458115905196694, 216741255462519302),
(11904283846948066454, 361417194434855942),
(11904283846914577558, 361417194401367046),
(262847147283226710, 45035996273704960),
(2514365485404555606, 1358954752),
(16241687892774667414, 72076354741338128),
(16241687892506297494, 72076354472968208),
(14508914742139408534, 72063108793040900),
(1866205582136010262, 576469548396445696),
(16217855977979255062, 134219776),
(1289885567320942102, 149533581377536),
(115376251419889942, 38280596832649216),
(16217855978111408278, 76842737646702608),
(16241687892372080278, 72076354472968208),
(14101968996417579094, 13885794005733605460),
(13957854907853350998, 13885794005733605460),
(14071127695268776534, 13854391953644322900),
(14071101306788389462, 13854365565365256276),
(14071127695000406614, 13854391953644322900),
(14071093060451181142, 13854357319028047956),
(14071093060652501590, 13854357319028047956),
(4847756208169814614, 4631020466545360980),
(6504904399156520342, 721138899602677890),
(5352053263293851030, 721138899602677890),
(6490324874972993942, 721138899604244610),
(5355417768875628950, 721138899604244610),
(6348461486710823318, 579275511342073986),
(5213554380613458326, 579275511342073986),
(5352159366435308374, 4631020466545360980),
(1856358354036776990, 54043195528445952),
(6404712501645271070, 536928256),
(1838344505251651614, 36029346774777856),
(1838344505283108894, 36029346774777856),
(7155200601894250121, 2522052079775719937),
(7657641131786659481, 3026462966573703816),
(14087649450686572873, 216491645319913729),
(3045955388237178521, 3026462966573703816),
(9558111794782331145, 9268460810767753216),
(5467783404873098505, 4674859560663556096),
(408107971955274121, 360820138112463105),
(408107971955273881, 360820138112462865),
(15034484542544601417, 1416209816355081),
(15005045118717753417, 3378838071478281),
(15034484542611185739, 251658240),
(5884480719717544393, 5837192886948475137),
(5019789591262409161, 4972501758493339905),
(5884480717637169609, 5837192886948475137),
(10134629721823160409, 123179662092296),
(1037571504883687449, 53881723740177),
(14427672871199746137, 14413880592921831432),
(1272799100410147273, 1225511266567598337),
(1272799098329772489, 1225511266567598337),
(14583273282832229401, 53880448672785),
(14997897193692651595, 251658240),
(14999982967250513995, 251658240),
(6530894049082386521, 766210655094089736),
(1887683110297182219, 76729590743051),
(11137721325628860505, 2228224),
(6530894049082354265, 766210655094057480),
(1289341249959061193, 64176294690029568),
(1416494617868935179, 47362945130168331),
(5828406724395099849, 5828221971846987777),
(2166625910573410329, 1157706584862883857),
(1288778300005639881, 63613344736608256),
(2175983578100361801, 12599360),
(2175983580247763545, 176505976007176),
(1246618901977114265, 1224980203860657169),
(10791796827816609225, 46218143090121),
(11264632457382743129, 3886945422425),
(11111019962779830809, 76729590745625),
(10823983381310688329, 289356276058554368)]
def cycles25 : List Nat := [3793531211777483289, 5963665898316022809, 5828566155879301209, 3770820799110466137, 12403833430185091641, 14575093879191258201, 6357477116954816657, 5821637089404683030, 5670421747213295945, 12125212235709571737, 12125212234635830937, 6099334635504329033, 6008549955430544395, 334801880467286105, 10402368500845923417]
set_option maxHeartbeats 80000000 in
theorem disc25 : broken25.all sepTest := by decide +kernel
theorem circ25 : cycles25.all cycleTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves0 : List Direction := [
(6948681497479041729,168486527996093985,0x800904882986c10d14c92d96a08b0ca8ab8ee18f1ce9af9e8419458c39c7c51d55cd3dd7a49b4dacbbcfe59f5dedbfdf,0x611650e31e74715754f35f726936d2eb3ef67977d6fb7ff0201240a21a64305344b25b622832c2aa3ae63873c6ba7be),
(6966345151775150529,168486527996093985,0x800904882986a08b0ca8ab8ec10d14c92d96e18f1ce9af9e8419458c39c7a49b4dacbbcfc51d55cd3dd7e59f5dedbfdf,0x611650e31e726936d2eb3ef4715754f35f767977d6fb7ff0201240a21a622832c2aa3ae4305344b25b663873c6ba7be),
(7218884074827437573,80646784714829861,0x8008418828c3c10c51c92cd3a08a49a8aacbe18e59e9aedb9049459869c7d14d55d96dd7b0cb4db8ebcff1cf5df9efdf,0x43147863967453557c73d7724b34fa6bb6f65b75fe7bf7f002106822926412516c32d3620a30ea2ab2e61a71ee3af3e),
(6966345151775150275,9391858564842481185,0x800904882986a08b0ca8ab8ec10d14c92d96e18f1ce9af9e8419458c39c7a49b4dacbbcfc51d55cd3dd7e59f5dedbfdf,0x611650e31e726936d2eb3ef4715754f35f767977d6fb7ff0201240a21a622832c2aa3ae4305344b25b663873c6ba7be),
(7218884074827437571,9304018691680268805,0x4004414824c3c20c61ca2ce35045455865c7d24d65da6de760864968a6cbe28e69eaaeeb70c74d78e7cff2cf6dfaefef,0x43147453557863967c73d77002106412516822926c32d3624b34f65b75fa6bb6fe7bf7f20a30e61a71ea2ab2ee3af3e),
(1840066526151361553,256067809273972193,0xebe69ee3c61ccb6496c34414eff6dfe7d65dcf74d7c75455aae28ea2c20c8a6086824004aef2cfa6d24d8e70c7865045,0xbbeababffafb9b68b29f78f339e29a3df2db1960921d70d3b3ca38b7da7993483097587131c21835d259114010155051),
(2679255650437977605,89662718886310947,0x2c32822412003c73863453046d36926516107d7796755714ae3aa2a61a20be7ba6b65b24ef3eb2e71e30ff7fb6f75f34,0x1c50c13cd2c918408038c2885d54d17dd6d959449079c6989e58e1bedae99a48a0bacaa8df5cf1ffdef9db4cb0fbceb8),
(2711499859706695683,9392984490538253353,0x5d57dd1c53cd59479c18438cdf5ffd9e5beddb4fbc9a4bac4d16d90c12c9490698080288cf1ef98e1ae9cb0eb88a0aa8,0xb65b24345304be7ba63c7386a61a20241200ae3aa22c3282f75f34755714ff7fb67d7796e71e30651610ef3eb26d3692),
(2679255650437977603,240564540131657185,0x3491413081003cb1c338a182b69961b28920beb9e3baa9a27595517185107db5d379a592f79d71f38d30ffbdf3fbadb2,0x1c33cb18238a1413491003089e3beb9a2baa961b69920b285d37db59279a551759510718df3ffbdb2fbad71f79d30f38),
(7218816384012127397,9326561549992612525,0x4c3ce35c7de7441c61545d65482ca2586da6400c20504d246cbeeb7cffef649e6974df6d68aeaa78efae608e2870cf2c,0x64944174d545e69c61f6dd6560840070c504e28c20f2cd246cb4c37cf5c7eebce3fefde768a48278e586eaaca2faeda6),
(7083710456806771397,9326561549992612525,0x6df65d2cf24deffe7daefa6d69e61c28e20cebee3caaea2c4d74550c7045cf7c758e7865496414086004cb6c348a6824,0xda6d24de7d655865045c7545ca2c20ce3c614824004c3441faef2cfeff6d78e70c7cf74deaae28eebe6968a6086cb649),
(13046506806924305957,9465028619599088865,0x516d36106926557d7714796771ef3e30eb2e75ff7f34fb6f412c32002822453c7304386361ae3a20aa2a65be7b24ba6b,0x92c96d10c14dd3cd7d51c55d828869008049c38c794184599ae9ef18e1cfdbedff59e5df8aa8eb08a0cbcbacfb49a4db),
(5363899468335710403,241691767116401889,0x412c32002822453c7304386361ae3a20aa2a65be7b24ba6b516d36106926557d7714796771ef3e30eb2e75ff7f34fb6f,0x10c14d92c96d51c55dd3cd7d008049828869418459c38c7918e1cf9ae9ef59e5dfdbedff08a0cb8aa8eb49a4dbcbacfb),
(15208234438580266563,241691767116401889,0x5345b61241a65755f71651e773c7be32c3ae77d7ff36d3ef4304b20200a24714f30610e36386ba2282aa6796fb2692eb,0x92c9ae10c18ed3cdbe51c59e8288aa00808ac38cba41849a96d9ef14d1cfd7ddff55d5df8698eb0490cbc79cfb4594db),
(8658816528151785489,9392984078268577481,0x39e29a31c218bbeabab3ca383df2db35d259bffafbb7da791960921140109b68b29348301d70d31550519f78f3975871,0x9b68b29348301960921140109f78f39758711d70d3155051bbeabab3ca3839e29a31c218bffafbb7da793df2db35d259),
(14018986564724623555,9387354724963262177,0x1a60a21240201e70e31650615b64b25344305f74f35754713ae2aa32c2283ef2eb36d2697be6ba73c6387ff6fb77d679,0x18e08a10c0089ae8aa92c82859e49a51c418dbecbad3cc381cf0cb14d0499ef8eb96d8695df4db55d459dffcfbd7dc79),
(14001321879636298435,9392984112627791561,0x1a60a21240205b64b25344301e70e31650615f74f35754713ae2aa32c2287be6ba73c6383ef2eb36d2697ff6fb77d679,0x1960921140109b68b293483039e29a31c218bbeabab3ca381d70d31550519f78f39758713df2db35d259bffafbb7da79),
(6357477118565462033,9470104854017432137,0x35d15531c114b7d975b3c9343df1d739e196bff9f7bbe9b6259051218010a79871a388302db0d329a092afb8f3aba8b2,0x9a2db2182592920d301005109e3df31c35d3961d71141551baafba38a79ab28f38308718bebffb3cb7dbb69f79349759),
(14001322909892627139,9392968650379842729,0x38cbac3cdbed79cfbc7ddffd288aa82c9ae9698eb86d9ef91849a41c59e5594db45d5df50808a00c18e1490cb04d1cf1,0xc75c34865824455414045004e7de3ca6da2c65d61c24d20ccf7cb68e78a64d74960c7086effebeaefaae6df69e2cf28e),
(14001321879100476099,9465024045394515113,0x38cbac3cdbed79cfbc7ddffd288aa82c9ae9698eb86d9ef91849a41c59e5594db45d5df50808a00c18e1490cb04d1cf1,0xc75c34865824455414045004e7de3ca6da2c65d61c24d20ccf7cb68e78a64d74960c7086effebeaefaae6df69e2cf28e)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso0 : moves0.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves1 : List Direction := [
(10002901596862581969,84825365158077125,0xaa88a0ae98e1bac9a4bed9e5eb8cb0ef9cf1fbcdb4ffddf52880802c90c138c1843cd1c56984906d94d179c5947dd5d5,0x8e78a6aefaae865824a6da2ccf7cb6effebec75c34e7de3c0c70862cf28e04500424d20c4d74966df69e45541465d61c),
(11564334587211624585,9304018674500399685,0x619e3971df3d209a2930db2d69bebb79ffbf28baab38fbaf411c31515d35001821105925493cb3597db70838a31879a7,0xa29e39b2df3d20961930d71d821c31925d35001411105515aabebbbaffbf28b69b38f79f8a3cb39a7db7083493187597),
(5395938017382548505,80670784899529221,0x800c10841c51882c928c3cd3904d14945d55986d969c7dd7a08e18a49e59a8ae9aacbedbb0cf1cb4df5db8ef9ebcffdf,0x4524d45565d865a6dc75e7d0c72cf4d76df8e7aefcf7eff00420c41461c824a2cc34e3c08628e49669e8a6aaecb6ebe),
(6540124451596190745,9312486495490817061,0x41149300108361969b20928bc31cb38218a3e39ebba29aab51559710518771d79f30d38fd35db79259a7f3dfbfb2dbaf,0x1051879259a730d38fb2dbaf0010838218a320928ba29aab515597d35db771d79ff3dfbf411493c31cb361969be39ebb),
(12737688316123717785,80670767686375941,0x608e2868aeaa649e696cbeeb70cf2c78efae74df6d7cffef400c20482ca2441c614c3ce3504d24586da6545d655c7de7,0x86996dc79d7d04914d45955d82892cc38d3c00810c41851c8eb9efcfbdff0cb1cf4db5df8aa9aecbadbe08a18e49a59e),
(12708248892297326745,80670784865982981,0xa08e18a8ae9aa49e59acbedbb0cf1cb8ef9eb4df5dbcffdf800c10882c92841c518c3cd3904d14986d96945d559c7dd7,0x86996dc79d7d04914d45955d8eb9efcfbdff0cb1cf4db5df82892cc38d3c00810c41851c8aa9aecbadbe08a18e49a59e),
(6499470009168051225,9312486512670685221,0x411493001083c31cb38218a361969b20928be39ebba29aab515597105187d35db79259a771d79f30d38ff3dfbfb2dbaf,0x1051879259a7515597d35db70010838218a3411493c31cb330d38fb2dbaf71d79ff3dfbf20928ba29aab61969be39ebb),
(11564334587077407369,161103075553655841,0x4d25d60c21c66da7de2ca3cecf2df68e29e6efaffeaeabee45055404014465875c24834cc70d74860964e78f7ca68b6c,0x9641449e61c6b6c34cbee3ce8600408e20c2a68248aea2cad74554df65d6f7c75cffe7dec70450cf24d2e78658efa6da),
(13869577262405604489,161103075553655841,0x4d74960c70866df69e2cf28ecf7cb68e78a6effebeaefaae45541404500465d61c24d20cc75c34865824e7de3ca6da2c,0x9a41849e51c5bac38cbed3cd8a00808e10c1aa8288ae92c9db4594df55d5fbc79cffd7ddcb0490cf14d1eb8698ef96d9),
(4891658004552828105,80654481296224293,0x400c20441c61482ca24c3ce3608e28649e6968aeaa6cbeeb504d24545d65586da65c7de770cf2c74df6d78efae7cffef,0x4524d865a6d45565dc75e7d00420c824a2c41461cc34e3c0c72cf8e7aef4d76dfcf7eff08628e8a6aae49669ecb6ebe),
(14569784200103503961,9393001709110830793,0x1875979a7db7105515925d350834938a3cb3001411821c3138f79fbaffbf30d71db2df3d28b69baabebb209619a29e39,0x619411209001e39c31a2982169b49328b083ebbcb3aab8a371d51530d105f3dd35b2d92579f59738f187fbfdb7baf9a7),
(281097886032282825,89656173338588195,0x1c33cb18238a1413491003089e3beb9a2baa961b69920b285d37db59279a551759510718df3ffbdb2fbad71f79d30f38,0x3491413081003cb1c338a182b69961b28920beb9e3baa9a27595517185107db5d379a592f79d71f38d30ffbdf3fbadb2),
(6098784332481872201,9456581222574198481,0x411515493597001105083187c31d35cb3db78219258a39a761971d69b79f20930d28b38fe39f3debbfbfa29b2daabbaf,0x20930d28b38fa29b2daabbaf0011050831878219258a39a761971d69b79fe39f3debbfbf411515493597c31d35cb3db7),
(5828568354902556761,240565639643283937,0x3453c72412c3b65be7a61ae3304386200282b24ba6a20aa27557d76516d3f75ff7e71ef3714796610692f34fb6e30eb2,0x5455c74414c3504586400482d65de7c61ce3d24da6c20ca274d7cf6496cb70c78e60868af6dfefe69eebf2cfaee28eaa),
(3523323480551104601,240565639643283937,0x5d57dddf5ffd4d16d9cf1ef959479cdb4fbc490698cb0eb81c53cd9e5bed0c12c98e1ae918438c9a4bac0802888a0aa8,0xe69e28c61c20eebeaace3ca26496084414006cb68a4c3482f6df2cd65d24feffaede7da674d70c5455047cf78e5c7586),
(3552461913069853721,9313028141700365411,0xe9ae18f9ef1cedbe59fdff5da8aa08b8eb0cacba49bcfb4dc92c10d96d14cd3c51dd7d558828009869048c38419c7945,0xcfbc79dffd7d4db4595df55d8eb8699ef96d0cb0491cf14dcbac38dbed3c49a41859e51c8aa8289ae92c08a00818e10c),
(12775798762465539225,89662719305737251,0x9e3beb961b69df3ffbd71f799a2baa920b28db2fbad30f381c33cb1413495d37db55175918238a10030859279a510718,0xd65c61d24c20de7ce3da6ca2f6de69f2ce28fefeebfaeeaa5454415044005c74c358648274d64970c6087cf6cb78e68a),
(12413085820538505241,9308267738096480781,0x5345b65755f71241a61651e773c7be77d7ff32c3ae36d3ef4304b24714f30200a20610e36386ba6796fb2282aa2692eb,0xa2caae20c28ee3cebe61c69e8248a6004086c34cb6414496a6daef24d2cfe7deff65d6df8658e70450c7c75cf74554d7),
(6675240686722007881,9308267738096481797,0x4304b26386ba0200a22282aa4714f36796fb0610e32692eb5345b673c7be1241a632c3ae5755f777d7ff1651e736d3ef,0x21829aa38aba31c39eb3cbbe0100928308b21141969349b62592dba79afb35d3dfb7dbff0510d38718f31551d79759f7),
(6098782133458616649,156860144140007433,0x450c70040860658e78248a684d2cf20c28e26daefa2caaea554d7414496475cf7c34cb6c5d6df61c69e67deffe3cebee,0x144554964d7434c75cb6cf7c040450860c70248658a68e781c65d69e6df63ce7debeeffe0c24d28e2cf22ca6daaeaefa)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso1 : moves1.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves2 : List Direction := [
(3552461913069853209,161384533366159461,0x59279a510718db2fbad30f385d37db551759df3ffbd71f7918238a1003089a2baa920b281c33cb1413499e3beb961b69,0x9758719348309f78f39b68b21550511140101d70d3196092b7da79b3ca38bffafbbbeaba35d25931c2183df2db39e29a),
(12413085820538473497,9384806460756069433,0x63873c67977d22832c26936d6ba7be6fb7ff2aa3ae2eb3ef4305344715750201240611654b25b64f35f70a21a60e31e7,0xa2ce3caaeebe20c61c28e69e824c348a6cb6004414086496a6de7daefeff24d65d2cf6df865c758e7cf70454550c74d7),
(6069905659569327177,9384806460756069465,0x4305344b25b64715754f35f70201240a21a60611650e31e763873c6ba7be67977d6fb7ff22832c2aa3ae26936d2eb3ef,0x41851c49a59ec38d3ccbadbe00810c08a18e82892c8aa9ae45955d4db5dfc79d7dcfbdff04914d0cb1cf86996d8eb9ef),
(3484912041827895897,233156495332675265,0x714755304345f34f75b24b657967d73863c7fb6ff7ba6be7610651200241e30e71a20a616926d32822c3eb2ef3aa2ae3,0x967d77147557926d36106516863c73043453822c32002412b6ff7f34f75fb2ef3e30e71ea6be7b24b65ba2ae3a20a61a),
(6357477116954816643,9394110390426688045,0x5d51c57dd3cddf59e5ffdbed59418479c38cdb49a4fbcbac4d10c16d92c9cf18e1ef9ae9490080698288cb08a0eb8aa8,0xce3ca24c3482de7da65c7586c61c20441400d65d24545504eebeaa6cb68afeffae7cf78ee69e28649608f6df2c74d70c),
(7796129809583476881,9463893063826307593,0x41245361a65b51655771e75fc32c73e3ae7bd36d77f3ef7f00204320a24b10614730e34f822863a2aa6b926967b2eb6f,0x822863a2aa6b926967b2eb6f00204320a24b10614730e34fc32c73e3ae7bd36d77f3ef7f41245361a65b51655771e75f),
(6362243499851825297,9392980234291656745,0x945d559c7dd7b4df5dbcffdf904d14986d96b0cf1cb8ef9e841c518c3cd3a49e59acbedb800c10882c92a08e18a8ae9a,0xc61d65441545e69f6d64974dce3de74c35c7eebfef6cb7cfc20d24400504e28f2c60870cca2da6482586eaafae68a78e),
(7796129807440187537,9463893063826307593,0x1c35d39e3df3141551961d713cb7dbbebffb349759b69f791825929a2db2100510920d3038a79abaafba308718b28f38,0xa49841a08800e59c51e18c10acb8c3a8a882edbcd3e9ac92b4d945b0c904f5dd55f1cd14bcf9c7b8e986fdfdd7f9ed96),
(12479546866009021073,9240425018132022371,0x554144d74964450040c7086075c34cf7cb6c658248e78a685d61c6df69e64d20c2cf28e27de3ceffebee6da2caefaaea,0x2caaea0c28e26daefa4d2cf2248a68040860658e78450c703cebee1c69e67deffe5d6df634cb6c14496475cf7c554d74),
(6357477119093936273,9240425018132022371,0x986d969c7dd7882c928c3cd3b8ef9ebcffdfa8ae9aacbedb904d14945d55800c10841c51b0cf1cb4df5da08e18a49e59,0xa6d24d865045e7d65dc75455aef2cf8e70c7eff6dfcf74d7a2c20c824004e3c61cc34414aae28e8a6086ebe69ecb6496),
(7796129809583476869,241709218375928515,0x5d54d17dd6d9df5cf1ffdef959449079c698db4cb0fbceb81c50c13cd2c99e58e1bedae918408038c2889a48a0bacaa8,0xce3ca2c61c20de7da6d65d244c34824414005c7586545504eebeaae69e28feffaef6df2c6cb68a6496087cf78e74d70c),
(12180390642877631109,241709218375928515,0x24d2cf0450c720c28e004086a6daef8658e7a2caae8248a665d6df4554d761c69e414496e7deffc75cf7e3cebec34cb6,0x3043863453c72002822412c3b24ba6b65be7a20aa2a61ae37147967557d76106926516d3f34fb6f75ff7e30eb2e71ef3),
(6362243499851825285,9313028141700365411,0x5d61c67de3ce4d20c26da2cadf69e6ffebeecf28e2efaaea55414475c34c450040658248d74964f7cb6cc70860e78a68,0xaea2ca8e20c2bee3ce9e61c6a68248860040b6c34c964144efa6dacf24d2ffe7dedf65d6e78658c70450f7c75cd74554),
(6357477116938040465,9392992874380406829,0xe9af9ea8ab8eedbfdfacbbcfe18f1ca08b0ce59f5da49b4dc92d96882986cd3dd78c39c7c10d14800904c51d55841945,0xd7d96ddff9ef55d14d5df1cfc79869cfb8eb4590494db0cbd3c92cdbe9ae51c10c59e18ec38828cba8aa41800849a08a),
(3198736341724188305,9392992874380406829,0x1960929b68b21140109348301d70d39f78f315505197587139e29abbeaba31c218b3ca383df2dbbffafb35d259b7da79,0x29a092218010aba8b2a388302db0d3259051afb8f3a7987139e19631c114bbe9b6b3c9343df1d735d155bff9f7b7d975),
(5952156245090906307,9392984628043198509,0x5d51c5df59e57dd3cdffdbed594184db49a479c38cfbcbac4d10c1cf18e16d92c9ef9ae9490080cb08a0698288eb8aa8,0xce3ca24c3482eebeaa6cb68ac61c20441400e69e28649608de7da65c7586feffae7cf78ed65d24545504f6df2c74d70c),
(7220642490255350806,80646784714829861,0x69879ceb8fbc28838caa8bac6d97ddef9ffd2c93cdae9bed490594cb0db40801848a09a44d15d5cf1df50c11c58e19e5,0xa79a38afbaba2592182db29a8718308f38b20510100d3092b7db3cbffbbe35d31c3df39e9759349f79b61551141d7196),
(14629187020884976790,89656173338588195,0xe18e9aa08a8af1cf9eb0cb8ee59edba49acbf5dfdfb4dbcfc10c92800882d14d96904986c51cd38418c3d55dd79459c7,0x9759f7b7dbff1551d735d3df8718f3a79afb0510d32592db9349b6b3cbbe11419631c39e8308b2a38aba01009221829a),
(16434519142578821270,9384806460756069433,0xbff9f73df1d7b7d97535d155bbe9b639e196b3c93431c114afb8f32db0d3a79871259051aba8b229a092a38830218010,0xfaeda678e586f2cd2470c504fefde77cf5c7f6dd6574d545eaaca268a482e28c20608400eebce36cb4c3e69c61649441),
(15566437120465740950,9384806460756069433,0xbff3df9f71d7b7d35d975155bbe39e9b6196b3c31c934114afb2db8f30d3a79259871051aba29a8b2092a38218830010,0xfaeda678e586eaaca268a482fefde77cf5c7eebce36cb4c3f2cd2470c504e28c20608400f6dd6574d545e69c61649441)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso2 : moves2.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves3 : List Direction := [
(16146359135171287190,9393001709110830793,0xa2a822e3ac32b2e926f3ed3620a00261a41230e10671e516a6b863e7bc73b6f967f7fd7724b04365b45334f14775f557,0x4b24f36ba6fb4304716386795b65f77be7ff53457573c77d0a20e32aa2eb0200612282691a61e73ae3ef12416532c36d),
(7220642490251156630,89662718886310947,0x557d7775ff7f453c7365be7b516d3671ef3e412c3261ae3a14796734fb6f04386324ba6b10692630eb2e00282220aa2a,0xe28e69c20c61f2cf6dd24d6560864940044170c74d504545eaaeebca2ce3faefefda6de768a6cb4824c378e7cf5865c7),
(16439846276412523670,9384806460756069465,0xbff9f73df1d7bbe9b639e196b7d97535d155b3c93431c114afb8f32db0d3aba8b229a092a79871259051a38830218010,0xfb6ba6796386f34b24714304ff7be77d73c7f75b65755345eb2aa2692282e30a20610200ef3ae36d32c3e71a61651241),
(15571764254299443350,9384806460756069465,0xbff3df9f71d7bbe39e9b6196b7d35d975155b3c31c934114afb2db8f30d3aba29a8b2092a79259871051a38218830010,0xfb6ba6796386eb2aa2692282ff7be77d73c7ef3ae36d32c3f34b24714304e30a20610200f75b65755345e71a61651241),
(16169630298770293910,9456581222574198481,0xbff9f7bbe9b63df1d739e196b7d975b3c93435d15531c114afb8f3aba8b22db0d329a092a79871a38830259051218010,0xfbabaa79a38af38b28718308ffbbeb7db3cbf79b69759349db29a2592182d30920510100df39e35d31c3d71961551141),
(15571764254232400022,9308267738096481797,0xbff3dfafb2dbbbe39eaba29a9f71d78f30d39b61968b2092b7d35da79259b3c31ca38218975155871051934114830010,0xfb6796eb2692ba6386aa2282ff77d7ef36d3be73c7ae32c3f34714e30610b24304a20200f75755e71651b65345a61241),
(16169630298501923990,9312486495490817061,0xbffafbbbeaba3df2db39e29a9f78f39b68b21d70d3196092b7da79b3ca3835d25931c218975871934830155051114010,0xfba79af38718baa38ab28308ffb7dbf79759beb3cbb69349db2592d305109a2182920100df35d3d715519e31c3961141),
(14436857148135035030,9312486495490817061,0xbffbbeafbaba3df39e2db29a9f79b68f38b21d71960d3092b7db3ca79a3835d31c259218975934871830155114051010,0xfbc79ceb8698bac38caa8288ffd7ddef96d9bed3cdae92c9db4594cb04909a41848a0080df55d5cf14d19e51c58e10c1),
(14070952872969282710,256067809273972193,0x8418828c3808a49a8aacba049459869c790cb4db8ebcfb10c51c92cd3c18e59e9aedbe14d55d96dd7d1cf5df9efdff,0x10218830a38051259871a7909229a8b2aba0d32db8f3afb11431c934b3c15535d975b7d19639e9b6bbe1d73df9f7bff),
(14646850675185198230,89656173573454883,0xe18e9aa08a8af1cf9eb0cb8ee59edba49acbf5dfdfb4dbcfc10c92800882d14d96904986c51cd38418c3d55dd79459c7,0x9759f7b7dbff1551d735d3df8718f3a79afb0510d32592db9349b6b3cbbe11419631c39e8308b2a38aba01009221829a),
(14629187020817868182,80654481296224293,0xbe7b65ae3a61ff7f75ef3e71ba6b24aa2a20fb6f34eb2e303c73452c32417d77556d3651386304282200796714692610,0xde7d65ce3c61da6d24ca2c20feff6deebe69faef2ceaae285c75454c34415865044824007cf74d6cb64978e70c68a608),
(15566437120398632342,9308267738096480781,0xbff3dfafb2db9f71d78f30d3bbe39eaba29a9b61968b2092b7d35da79259975155871051b3c31ca38218934114830010,0xfae78eeaa68ada6586ca2482fef7cfeeb6cbde75c7ce34c3f2c70ce28608d24504c20400f6d74de69649d65545c61441),
(14413585984535963030,9312486512670685221,0xbffbbeafbaba9f79b68f38b23df39e2db29a1d71960d3092b7db3ca79a3897593487183035d31c259218155114051010,0xfbc79ceb8698db4594cb0490ffd7ddef96d9df55d5cf14d1bac38caa82889a41848a0080bed3cdae92c99e51c58e10c1),
(16146359134902851990,9312486512670685221,0xbffafbbbeaba9f78f39b68b23df2db39e29a1d70d3196092b7da79b3ca3897587193483035d25931c218155051114010,0xfba79af38718db2592d30510ffb7dbf79759df35d3d71551baa38ab283089a2182920100beb3cbb693499e31c3961141),
(11944447907154676246,9304018691680268805,0x8a0cb0aa8eb80804902886988e1cf1ae9ef90c14d12c96d99a4db4bacfbc18459438c79c9e5df5bedffd1c55d53cd7dd,0x259218a79a3835d31cb7db3c2db29aafbaba3df39ebffbbe0510108718301551149759340d30928f38b21d71969f79b6),
(16286513882260481174,9392968650379842729,0xe71a61e30a20651241610200ef3ae3eb2aa26d32c3692282f75b65f34b24755345714304ff7be7fb6ba67d73c7796386,0x3cb7dbbebffb38a79abaafba349759b69f79308718b28f381c35d39e3df31825929a2db2141551961d71100510920d30),
(14052728467604808854,89662718886310947,0xe28eaa60868af2cfae70c78ee69eeb6496cbf6dfef74d7cfc20ca2400482d24da6504586c61ce34414c3d65de75455c7,0x9759f7b7dbff1551d735d3df9349b6b3cbbe11419631c39e8718f3a79afb0510d32592db8308b2a38aba01009221829a),
(16430033135000666774,9392968650379842729,0xe69c61e28c20649441608400eebce3eaaca26cb4c368a482f6dd65f2cd2474d54570c504fefde7faeda67cf5c778e586,0x3cb7dbbebffb349759b69f7938a79abaafba308718b28f381c35d39e3df3141551961d711825929a2db2100510920d30),
(11890404711668171414,89662718886310947,0xe3aa2a61a20af3eb2e71e30ee7ba6b65b24bf7fb6f75f34fc32822412002d36926516106c73863453043d77967557147,0x9b69f7bbebff1961d739e3df934975b3cb7d11415531c35d8b28f3abaafb0920d329a2db830871a38a79010051218259),
(16289878387842259094,9465024045394515113,0xe71e30a61a20651610241200ef3eb2ae3aa26d36922c3282f75f34b65b24755714345304ff7fb6be7ba67d77963c7386,0x3cd7ddbedffd38c79cbacfbc2c96d9ae9ef9288698aa8eb81c55d59e5df51845949a4db40c14d18e1cf10804908a0cb0)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso3 : moves3.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves4 : List Direction := [
(16146919885967105174,9240425018132022371,0x6586dae78efa2482caa68aea75c7def7cffe34c3ceb6cbee4504d2c70cf20400c28608e25545d6d74df61441c69649e6,0xa68aeae78efa2482ca6586da8608e2c70cf20400c24504d2b6cbeef7cffe34c3ce75c7de9649e6d74df61441c65545d6),
(16145798384107034774,9470104854017432137,0xcb3db78a39a7ebbfbfaabbaf49359708318769b79f28b38fc31d35821925e39f3da29b2d41151500110561971d20930d,0xd35515db7597f3d71dfbf79fc31411cb3493e39619ebb69b9251059a7187b2d30dbaf38f8210018a3083a29209aab28b),
(5772711020997063830,240564540131657185,0xaabbafebbfbfa29b2de39f3d8a39a7cb3db7821925c31d3528b38f69b79f20930d61971d083187493597001105411515,0xe39c31ebbcb3a29821aab8a3f3dd35fbfdb7b2d925baf9a761941169b49320900128b08371d51579f59730d10538f187),
(16439846276009936534,9392984112627791561,0xc73e7b863a6b45365b04324bd77f7f967b6f55775f14734fc32e3a822a2a41261a00220ad36f3e926b2e51671e10630e,0xb0cb4df1cf5db8ebcff9efdfa08a49e18e59a8aacbe9aedb904945d14d559869c7d96dd7800841c10c518828c3c92cd3),
(16169630298367706774,9392984078268577481,0xc73e7b863a6b45365b04324bd77f7f967b6f55775f14734fc32e3a822a2a41261a00220ad36f3e926b2e51671e10630e,0xb0cb4df1cf5db8ebcff9efdfa08a49e18e59a8aacbe9aedb904945d14d559869c7d96dd7800841c10c518828c3c92cd3),
(16430033134967112598,9387354724963262177,0xc61e69d65f6dce3eebde7fef44164954574d4c36cb5c77cfc20e28d24f2cca2eaada6fae40060850470c48268a58678e,0xc51e59d55f5dcd3edbdd7fdfc10e18d14f1cc92e9ad96f9e841a49945b4d8c3acb9c7bcf800a08904b0c882a8a986b8e),
(11890404711634617238,80646784714829861,0xbed9e5ae98e1ffddf5ef9cf1bac9a4aa88a0fbcdb4eb8cb03cd1c52c90c17dd5d56d94d138c18428808079c594698490,0xde7da6ce3ca2d65d24c61c20feffaeeebeaaf6df2ce69e285c75864c34825455044414007cf78e6cb68a74d70c649608),
(9486219184137969750,80670767686375941,0x49341169b61908300128b209cb3c31ebbe398a3821aaba2959751579f71d18710538f30ddb7d35fbff3d9a7925bafb2d,0x28b209aaba2938f30dbafb2d0830018a38211871059a792569b619ebbe3979f71dfbff3d493411cb3c31597515db7d35),
(14097764463936186454,80654481296224293,0x4b24305b65340a20201a61244f34715f75750e30611e71656ba6387be73c2aa2283ae32c6fb6797ff77d2eb2693ef36d,0x29a21839e31cabaa38bbeb3c0920101961148b28309b69342db2593df35dafba79bffb7d0d30511d71558f38719f7975),
(262847697039007830,80670784865982981,0x49341169b61908300128b209cb3c31ebbe398a3821aaba2959751579f71d18710538f30ddb7d35fbff3d9a7925bafb2d,0x28b209aaba2938f30dbafb2d0830018a38211871059a792569b619ebbe3979f71dfbff3d493411cb3c31597515db7d35),
(2784582014949591126,89678112468511779,0xc10c92800882c51cd38418c3d14d96904986d55dd79459c7e18e9aa08a8ae59edba49acbf1cf9eb0cb8ef5dfdfb4dbcf,0x14d1cf55d5df96d9efd7ddff0490cb4594db8698ebc79cfb10c18e51c59e92c9aed3cdbe00808a41849a8288aac38cba),
(1929397264229409366,89662719305737251,0xc10800c92882d14904d96986c51841cd38c3d55945dd79c7e18a08e9aa8af1cb0cf9eb8ee59a49edbacbf5db4dfdfbcf,0xd31d72db3df8f39f7afbbff05115525935d871975a79b7d09219629a39e8b29b6ababbe01011421831c830934a38b3c),
(14088757814237505622,89656173573454883,0x14d55d1cf5df0494590cb4db10c51c18e59e00841808a49a96dd7d9efdff869c798ebcfb92cd3c9aedbe828c388aacba,0x60870c40050464974d44154568a78e4825866cb7cf4c35c7e28f2cc20d24e69f6dc61d65eaafaeca2da6eebfefce3de7),
(14088757814437259350,89656173338588195,0x14d1cf55d5df0490cb4594db10c18e51c59e00808a41849a96d9efd7ddff8698ebc79cfb92c9aed3cdbe8288aac38cba,0x60868a4004826496cb4414c370c78e50458674d7cf5455c7e28eaac20ca2e69eebc61ce3f2cfaed24da6f6dfefd65de7),
(2496633113775046998,80670784899529221,0x3c73453863042c3241282200be7b65ba6b24ae3a61aa2a207d77557967146d3651692610ff7f75fb6f34ef3e71eb2e30,0x3cb3491c314138a308182100bebb699e3961baab289a29207db7595d355179a718592510ffbf79df3d71fbaf38db2d30),
(4891658002405876809,240565639643283937,0x800c10841c51a08e18a49e59882c928c3cd3a8ae9aacbedb904d14945d55b0cf1cb4df5d986d969c7dd7b8ef9ebcffdf,0x45455865c7524d65da6de7d0c74d78e7cf72cf6dfaefeff004414824c3420c61ca2ce3c0864968a6cb628e69eaaeebe),
(4891658002405352649,233156495332675265,0x8b29b60921968f39f70d31d7ababbe29a39eafbbff2db3df830934010114871975051155a38b3c21831ca79b7d25935d,0x92c10c9ae18ed3c51cdbe59e96d14d9ef1cfd7d55ddff5df8280088aa08ac38418cba49a8690498eb0cbc79459cfb4db),
(12416465719282294797,241709218375928515,0x4d1490cf1cb00c10808e18a06d9698ef9eb82c9288ae9aa85d5594df5db41c51849e59a47dd79cffdfbc3cd38cbedbac,0x2c9288ae9aa86d9698ef9eb80c10808e18a04d1490cf1cb03cd38cbedbac7dd79cffdfbc1c51849e59a45d5594df5db4),
(281097883885331529,9304018674500399685,0x1c33cb14134918238a1003089e3beb961b699a2baa920b285d37db55175959279a510718df3ffbd71f79db2fbad30f38,0x3452413042003c72c3386282b65a61b24a20be7ae3ba6aa27556517146107d76d3796692f75e71f34e30ff7ef3fb6eb2),
(281097883884807369,161103075553655841,0xa38aba21829aa79afb2592dbb3cbbe31c39eb7dbff35d3df8308b20100928718f30510d39349b61141969759f71551d7,0x92c9aed3cdbe10c18e51c59e96d9efd7ddff14d1cf55d5df8288aac38cba00808a41849a8698ebc79cfb0490cb4594db)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso4 : moves4.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves5 : List Direction := [
(14169234862448894025,9465046070051212515,0x4d24506da658cf2c70efae780c20402ca2488e2860aeaa685d65547de75cdf6d74ffef7c1c61443ce34c9e6964beeb6c,0x4d2450cf2c705d6554df6d740c20408e28601c61449e69646da658efae787de75cffef7c2ca248aeaa683ce34cbeeb6c),
(15004486566842300489,168486527996093985,0x3457553047143c77d73867962416512006102c36d3282692b65f75b24f34be7ff7ba6fb6a61e71a20e30ae3ef3aa2eb2,0x5517591413495107181003085d37db1c33cb59279a18238ad71f79961b69d30f38920b28df3ffb9e3bebdb2fba9a2baa),
(6069344908219611209,169616993529903145,0x5d55941c5184df5db49e59a47dd79c3cd38cffdfbcbedbac4d14900c1080cf1cb08e18a06d96982c9288ef9eb8ae9aa8,0x9e59a41c5184df5db45d55948e18a00c1080cf1cb04d1490bedbac3cd38cffdfbc7dd79cae9aa82c9288ef9eb86d9698),
(15033925990669148489,168486527996093985,0x54574d50470c5c77cf58678e4416494006084c36cb48268ad65f6dd24f2cde7fefda6faec61e69c20e28ce3eebca2eaa,0x5517591413495d37db1c33cb51071810030859279a18238ad71f79961b69df3ffb9e3bebd30f38920b28db2fba9a2baa),
(14169234862415339849,169616993529903145,0x515597105187d35db79259a771d79f30d38ff3dfbfb2dbaf411493001083c31cb38218a361969b20928be39ebba29aab,0x9259a7105187d35db75155978218a3001083c31cb3411493b2dbaf30d38ff3dfbf71d79fa29aab20928be39ebb61969b),
(15004486566808746057,241691767116401889,0x1c59e50c18e13cdbed2c9ae91849a40808a038cbac288aa85d5df54d1cf17ddffd6d9ef9594db4490cb079cfbc698eb8,0x54550444140074d70c649608d65d24c61c20f6df2ce69e285c75864c34827cf78e6cb68ade7da6ce3ca2feffaeeebeaa),
(15033925990635594057,241691767116401889,0x9459c78418c3b4dbcfa49acb904986800882b0cb8ea08a8ad55dd7c51cd3f5dfdfe59edbd14d96c10c92f1cf9ee18e9a,0x5455c74414c374d7cf6496cbd65de7c61ce3f6dfefe69eeb50458640048270c78e60868ad24da6c20ca2f2cfaee28eaa),
(14139795438353610825,9392984628043198509,0x61ae3a71ef3e20aa2a30eb2e65be7b75ff7f24ba6b34fb6f412c32516d36002822106926453c73557d77043863147967,0xa38a79b3cb7d21825931c35d830871934975010051114155abaafbbbebff29a2db39e3df8b28f39b69f70920d31961d7),
(1565251601210421705,9470113650177492043,0x6fb6792eb2696ba6382aa2287ff77d3ef36d7be73c3ae32c4f34710e30614b24300a20205f75751e71655b65341a6124,0xba6b24fb6f34386304796714aa2a20eb2e30282200692610be7b65ff7f753c73457d7755ae3a61ef3e712c32416d3651),
(6067093656047810633,9470113650177492043,0x515d3571df3d10592530db2d597db779ffbf1879a738fbaf411c31619e39001821209a29493cb369bebb0838a328baab,0xa29e39209619b2df3d30d71d821c31001411925d35105515aabebb28b69bbaffbf38f79f8a3cb30834939a7db7187597),
(6067093658195226699,9392992874380406829,0x5d55941c5184df5db49e59a47dd79c3cd38cffdfbcbedbac4d14900c1080cf1cb08e18a06d96982c9288ef9eb8ae9aa8,0x9e59a41c5184df5db45d55948e18a00c1080cf1cb04d1490bedbac3cd38cffdfbc7dd79cae9aa82c9288ef9eb86d9698),
(14574266083846448139,9392992874380406829,0x515597d35db71051879259a771d79ff3dfbf30d38fb2dbaf411493c31cb30010838218a361969be39ebb20928ba29aab,0xa29aab20928be39ebb61969b8218a3001083c31cb3411493b2dbaf30d38ff3dfbf71d79f9259a7105187d35db7515597),
(425213074611446473,89656173573454883,0x55d45951c41814d04910c008d7dc79d3cc3896d86992c8285df4db59e49a1cf0cb18e08adffcfbdbecba9ef8eb9ae8aa,0x38abaa308b283cbbeb349b691829a21009201c39e314196179afba718f387dbffb759f79592db2510d305d3df3551d71),
(425213072463979209,161384533366159461,0xa38aba21829aa79afb2592dbb3cbbe31c39eb7dbff35d3df8308b20100928718f30510d39349b61141969759f71551d7,0x92c9aed3cdbe10c18e51c59e96d9efd7ddff14d1cf55d5df8288aac38cba00808a41849a8698ebc79cfb0490cb4594db),
(14016159204666515785,9384806460756069433,0x54574d441649d65f6dc61e6950470c400608d24f2cc20e285c77cf4c36cbde7fefce3eeb58678e48268ada6faeca2eaa,0x545d65441c615c7de74c3ce3504d24400c20586da6482ca274df6d649e697cffef6cbeeb70cf2c608e2878efae68aeaa),
(14016159204665993545,9308267738096480781,0x4c35c7441545ce3de7c61d65482586400504ca2da6c20d246cb7cf64974deebfefe69f6d68a78e60870ceaafaee28f2c,0x5454415c74c3d65c61de7ce3504400586482d24c20da6ca274d6497cf6cbf6de69fefeeb70c60878e68af2ce28faeeaa),
(14089905098790938713,9387354724963262177,0x79f59738f18771d51530d105fbfdb7baf9a7f3dd35b2d92569b49328b083619411209001ebbcb3aab8a3e39c31a29821,0xbaf9a738f187b2d92530d105aab8a328b083a29821209001fbfdb779f597f3dd3571d515ebbcb369b493e39c31619411),
(14087653848733067353,9392968650379842729,0x59279a18238adb2fba9a2baa510718100308d30f38920b285d37db1c33cbdf3ffb9e3beb551759141349d71f79961b69,0x5751655341245f71e75b61a64710614300204f30e34b20a277d36d73c32c7ff3ef7be3ae6792696382286fb2eb6ba2aa),
(321626434513232457,169616993529903145,0xf38fbaf79ffb71879a7597dbd30db2d71df35105925515d3b28baab69beb30838a3493cb9209a29619e31001821411c3,0xe7deffe3cebea6daefa2caae65d6df61c69e24d2cf20c28ec75cf7c34cb68658e78248a64554d74144960450c7004086),
(321626434513166937,9465046070051212515,0x8e78658a68240c7045086004cf7c75cb6c344d7455496414aefa6daaea2c2cf24d28e20ceffe7debee3c6df65d69e61c,0x38a3083cb349baab28bebb6979a7187db759fbaf38ffbf791821001c31419a29209e39615925105d3551db2d30df3d71)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso5 : moves5.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves6 : List Direction := [
(321626432634118745,9394110390426688045,0x61ce3c69eebe20ca2c28eaae65de7d6dfeff24da6d2cfaef414c34496cb60048240868a6455c754d7cf70458650c78e7,0xa38b3ca79b7d21831c25935d830934871975010114051155ababbeafbbff29a39e2db3df8b29b68f39f70921960d31d7),
(14016159204129644905,9393001709110830793,0xdb4fbcdf5ffd9a4bac9e5bed59479c5d57dd18438c1c53cdcb0eb8cf1ef98a0aa88e1ae94906984d16d90802880c12c9,0xe7de3c65d61ceffebe6df69ec75c34455414cf7cb64d7496a6da2c24d20caefaae2cf28e8658240450048e78a60c7086),
(14016159204129122665,9312486512670685221,0xca2da6c20d24ce3de7c61d654825864005044c35c7441545eaafaee28f2ceebfefe69f6d68a78e60870c6cb7cf64974d,0x55d4595df4dbd7dc79dffcfb51c41859e49ad3cc38dbecba14d0491cf0cb96d8699ef8eb10c00818e08a92c8289ae8aa),
(15072036163761038473,9392984078268577481,0x30d20971d619105001515411b2da29f3de39925821d35c3138f28b79f69b187083597493bafaabfbfebb9a78a3db7cb3,0x28baab209a290838a300182138fbaf30db2d1879a710592569bebb619e39493cb3411c3179ffbf71df3d597db7515d35),
(15072036163760972953,9392984112627791561,0x30d20971d619105001515411b2da29f3de39925821d35c3138f28b79f69b187083597493bafaabfbfebb9a78a3db7cb3,0x28baab209a290838a300182138fbaf30db2d1879a710592569bebb619e39493cb3411c3179ffbf71df3d597db7515d35),
(15072036163224171657,84825365158077125,0x69e61c496414ebee3ccb6c346df65d4d7455effe7dcf7c7528e20c086004aaea2c8a68242cf24d0c7045aefa6d8e7865,0x9b69349f79758b28308f38711961141d71550920100d3051bbeb3cbffb7dabaa38afba7939e31c3df35d29a2182db259),
(9855415341066397065,169616993529903145,0x2cf28e0c7086aefaae8e78a66df69e4d7496effebecf7cb624d20c045004a6da2c86582465d61c455414e7de3cc75c34,0x9a41849e51c58a00808e10c1db4594df55d5cb0490cf14d1bac38cbed3cdaa8288ae92c9fbc79cffd7ddeb8698ef96d9),
(15072036163224168073,9470104854017432137,0x30e10671e51620a00261a412b2e926f3ed36a2a822e3ac3234f14775f55724b04365b453b6f967f7fd77a6b863e7bc73,0x2aa2eb0a20e32282690200613ae3ef1a61e732c36d1241656ba6fb4b24f36386794304717be7ff5b65f773c77d534575),
(15072036163224102553,9465024045394515113,0x1c39e35d3df33cbbeb7dbffb141961551d71349b69759f791829a2592db238abaa79afba100920510d30308b28718f38,0xc51841c10800e59a49e18a08d55945d14904f5db4df1cb0ccd38c3c92882edbacbe9aa8add79c7d96986fdfbcff9eb8e),
(1246618903856167961,9392980234291656745,0x38f28b187083bafaab9a78a379f69b597493fbfebbdb7cb330d209105001b2da2992582171d619515411f3de39d35c31,0x9a71879251058a3083821001db7597d35515cb3493c31411baf38fb2d30daab28ba29209fbf79ff3d71debb69be39619),
(15169005942482690377,9312486495490817061,0x2822003863042c32413c7345aa2a20ba6b24ae3a61be7b656926107967146d36517d7755eb2e30fb6f34ef3e71ff7f75,0xcb0491cf14d08a00818e10c8eb8699ef96d8aa8289ae92c4db4595df55d49a41859e51ccfbc79dffd7dcbac38dbed3c),
(15169005942482168137,9308267738096481797,0x282200386304aa2a20ba6b242c32413c7345ae3a61be7b65692610796714eb2e30fb6f346d36517d7755ef3e71ff7f75,0xd30511d71550920101961148f38719f79758b28309b69342db2593df35d29a21839e31cafba79bffb7dabaa38bbeb3c),
(15169005941945852233,156860144140007433,0xa79259b7d35da38218b3c31cafb2dbbff3dfaba29abbe39e8710519751558300109341148f30d39f71d78b20929b6196,0xaa2eb2ba6fb6282692386796ae3ef3be7ff72c36d33c77d7a20e30b24f34200610304714a61e71b65f75241651345755),
(1067747328769270057,9456581222574198481,0x4144964554d761c69e65d6dfc34cb6c75cf7e3cebee7deff0040860450c720c28e24d2cf8248a68658e7a2caaea6daef,0x8248a68658e7a2caaea6daef0040860450c720c28e24d2cfc34cb6c75cf7e3cebee7deff4144964554d761c69e65d6df),
(15574336093067175577,9384806460756069465,0x1840809a48a038c288bacaa81c50c19e58e13cd2c9bedae9594490db4cb079c698fbceb85d54d1df5cf17dd6d9ffdef9,0xd30920510102db29a2592188f38b2871830afbabaa79a381d71961551143df39e35d31c9f79b6975934bffbbeb7db3c),
(12737108048054887065,89678112468511779,0x9e3beb961b699a2baa920b28df3ffbd71f79db2fbad30f381c33cb14134918238a1003085d37db55175959279a510718,0xb65a61b24a20be7ae3ba6aa2f75e71f34e30ff7ef3fb6eb23452413042003c72c33862827556517146107d76d3796692),
(11264807827339889753,9392984490538253353,0xb2dbaf30d38f9259a7105187a29aab20928b8218a3001083f3dfbf71d79fd35db7515597e39ebb61969bc31cb3411493,0x71d79f30d38f515597105187f3dfbfb2dbafd35db79259a761969b20928b411493001083e39ebba29aabc31cb38218a3),
(11264773192723614809,256067809273972193,0x55d45951c4185df4db59e49a14d04910c0081cf0cb18e08ad7dc79d3cc38dffcfbdbecba96d86992c8289ef8eb9ae8aa,0x59279a5107185d37db55175918238a1003081c33cb141349db2fbad30f38df3ffbd71f799a2baa920b289e3beb961b69),
(9478283264623122793,256067809273972193,0x1c35d39e3df31825929a2db2141551961d71100510920d303cb7dbbebffb38a79abaafba349759b69f79308718b28f38,0x651241610200e71a61e30a206d32c3692282ef3ae3eb2aa2755345714304f75b65f34b247d73c7796386ff7be7fb6ba6),
(4333967424472260969,9392984490538253353,0x863c73967d77a6be7bb6ff7f04345314755724b65b34f75f822c32926d36a2ae3ab2ef3e00241210651620a61a30e71e,0xc10c51d14d55e18e59f1cf5dc92cd3d96dd7e9aedbf9efdf800841904945a08a49b0cb4d8828c39869c7a8aacbb8ebcf)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso6 : moves6.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves7 : List Direction := [
(254981596512524649,9392984490538253353,0x822926c32d36002106412516a2ab2ee3af3e20a30e61a71e863967c73d77043147453557a6bb6fe7bf7f24b34f65b75f,0x2282692aa2eb6386796ba6fb32c36d3ae3ef73c77d7be7ff0200610a20e34304714b24f31241651a61e75345755b65f7),
(4366420256408113430,9392984490538253353,0x20930d61971d001105411515a29b2de39f3d821925c31d3528b38f69b79f083187493597aabbafebbfbf8a39a7cb3db7,0x209a2928baab0018210838a330db2d38fbaf1059251879a7619e3969bebb411c31493cb371df3d79ffbf515d35597db7),
(5963500477666853654,240564540131657185,0xc31411821001e39619a29209cb34938a3083ebb69baab28bd35515925105f3d71db2d30ddb75979a7187fbf79fbaf38f,0x1875979a7db738f79fbaffbf0834938a3cb328b69baabebb105515925d3530d71db2df3d001411821c31209619a29e39),
(3793326208709723414,240564540131657185,0xc10c51800841e18e59a08a49c92cd38828c3e9aedba8aacbd14d55904945f1cf5db0cb4dd96dd79869c7f9efdfb8ebcf,0x147557967d7734f75fb6ff7f043453863c7324b65ba6be7b106516926d3630e71eb2ef3e002412822c3220a61aa2ae3a),
(5819666764567708438,9304018691680268805,0x3cd2c91c50c138c288184080bedae99e58e1bacaa89a48a07dd6d95d54d179c698594490ffdef9df5cf1fbceb8db4cb0,0x3c73863453042c3282241200be7ba6b65b24ae3aa2a61a207d77967557146d3692651610ff7fb6f75f34ef3eb2e71e30),
(5821637087257215766,9304018674500399685,0x9a4db4bacfbc9e5df5bedffd18459438c79c1c55d53cd7dd8a0cb0aa8eb88e1cf1ae9ef90804902886980c14d12c96d9,0xc79c38459418d7dd3c55d51ccfbcba4db49adffdbe5df59e86982804900896d92c14d10c8eb8aa0cb08a9ef9ae1cf18e),
(5821637087257199510,240565639643283937,0xaabbafebbfbf8a39a7cb3db7a29b2de39f3d821925c31d3528b38f69b79f08318749359720930d61971d001105411515,0xe39a29ebbaabc31821cb38a3f3db2dfbfbafd35925db79a761920969b28b41100149308371d30d79f38f515105597187),
(9486148815393824854,80670784865982981,0x8a6824aaea2c08600428e20ccb6c34ebee3c49641469e61c8e7865aefa6d0c70452cf24dcf7c75effe7d4d74556df65d,0x2aa2282eb2693ae32c3ef36d6ba6386fb6797be73c7ff77d0a20200e30611a61241e71654b24304f34715b65345f7575),
(280580070815998038,89678112468511779,0x865824a6da2c04500424d20cc75c34e7de3c45541465d61c8e78a6aefaae0c70862cf28ecf7cb6effebe4d74966df69e,0x288aa82c9ae938cbac3cdbed698eb86d9ef979cfbc7ddffd0808a00c18e11849a41c59e5490cb04d1cf1594db45d5df5),
(262777328294862934,80670767686375941,0x8a6824aaea2c08600428e20ccb6c34ebee3c49641469e61c8e7865aefa6d0c70452cf24dcf7c75effe7d4d74556df65d,0x2aa2282eb2693ae32c3ef36d6ba6386fb6797be73c7ff77d0a20200e30611a61241e71654b24304f34715b65345f7575),
(16241687892539786390,156860144140007433,0xba6aa2be7ae3b24a20b65a61fb6eb2ff7ef3f34e30f75e713862823c72c33042003452417966927d76d3714610755651,0xaef8e7a6d865aae8a6a2c824effcf7e7dc75ebecb6e3cc342cf0c724d04528e08620c0046df4d765d45569e49661c414),
(14508914742172897430,156860144140007433,0xba6be7aa2ae3b24b65a20a61fb6ff7eb2ef3f34f75e30e713863c72822c33043452002417967d76926d3714755610651,0xb6f967a6b863b2e926a2a822f7fd77e7bc73f3ed36e3ac3234f14724b04330e10620a00275f55765b45371e51661a412),
(16223463487178968214,9391858564842481185,0x4b24304f34710a20200e30615b65345f75751a61241e71656ba6386fb6792aa2282eb2697be73c7ff77d3ae32c3ef36d,0x28e20c69e61caaea2cebee3c0860044964148a6824cb6c342cf24d6df65daefa6deffe7d0c70454d74558e7865cf7c75),
(16223463487410179222,241709218375928515,0x9b61968b20929f71d78f30d3934114830010975155871051bbe39eaba29abff3dfafb2dbb3c31ca38218b7d35da79259,0x59e18e49a08adbe9aecba8aa5df1cf4db0cbdff9efcfb8eb51c10c418008d3c92cc3882855d14d459049d7d96dc79869),
(16217855977876527254,84825365158077125,0xd65545f6d74dde75c7fef7cfd24504f2c70cda6586fae78ec61441e69649ce34c3eeb6cbc20400e28608ca2482eaa68a,0xce3eeb4c36cbde7fef5c77cfca2eaa48268ada6fae58678ec61e69441649d65f6d54574dc20e28400608d24f2c50470c),
(13953649275877107798,233156495332675265,0x8e78a6865824cf7cb6c75c340c70860450044d7496455414aefaaea6da2ceffebee7de3c2cf28e24d20c6df69e65d61c,0x5944905d54d1db4cb0df5cf179c6987dd6d9fbceb8ffdef91840801c50c19a48a09e58e138c2883cd2c9bacaa8bedae9),
(13944642626178426966,161384533366159461,0xa79a38871830afbaba8f38b22592180510102db29a0d3092b7db3c975934bffbbe9f79b635d31c1551143df39e1d7196,0x59479cdb4fbc490698cb0eb85d57dddf5ffd4d16d9cf1ef918438c9a4bac0802888a0aa81c53cd9e5bed0c12c98e1ae9),
(13944642626378180694,161103075553655841,0xa6ba2a863822e7be3ac73c3224b20a04300265b61a453412b6fb2e967926f7ff3ed77d3634f30e14710675f71e557516,0x5945d5db4df54904d1cb0cf179c7ddfbcffd6986d9eb8ef91841c59a49e50800c18a08e138c3cdbacbed2882c9aa8ae9),
(11079721594798530590,80670784899529221,0x8a0aa8cb0eb80802884906989a4bacdb4fbc18438c59479c8e1ae9cf1ef90c12c94d16d99e5beddf5ffd1c53cd5d57dd,0x2692286796382eb2aa6fb6ba36d32c77d73c3ef3ae7ff7be0610204714300e30a24f34b21651245755341e71a65f75b6),
(1808974350693445662,89656173573454883,0xc78e72cfaef0868a628eaae04586524da6d00482420ca2c4d7cf76dfeff496cb669eebe455c7565de7d414c3461ce3c,0x610200651241714304755345e30a20e71a61f34b24f75b656922826d32c37963867d73c7eb2aa2ef3ae3fb6ba6ff7be7)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso7 : moves7.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves8 : List Direction := [
(11061707746013405214,89678112468511779,0x1651e736d3ef0610e32692eb1241a632c3ae0200a22282aa5755f777d7ff4714f36796fb5345b673c7be4304b26386ba,0x60868a40048270c78e504586e28eaac20ca2f2cfaed24da66496cb4414c374d7cf5455c7e69eebc61ce3f6dfefd65de7),
(11061707746044862494,89662719305737251,0x14796734fb6f04386324ba6b10692630eb2e00282220aa2a557d7775ff7f453c7365be7b516d3671ef3e412c3261ae3a,0x60864940044170c74d504545e28e69c20c61f2cf6dd24d6568a6cb4824c378e7cf5865c7eaaeebca2ce3faefefda6de7),
(5670421749092344137,9312486512670685221,0x41849a4594db51c59e55d5dfc38cbac79cfbd3cdbed7ddff00808a0490cb10c18e14d1cf8288aa8698eb92c9ae96d9ef,0x8248a6a2caae8658e7a6daef00408620c28e0450c724d2cfc34cb6e3cebec75cf7e7deff41449661c69e4554d765d6df),
(14016717756573442377,9312486512670685221,0x3453c72412c3304386200282b65be7a61ae3b24ba6a20aa27557d76516d3714796610692f75ff7e71ef3f34fb6e30eb2,0x3453c72412c3304386200282b65be7a61ae3b24ba6a20aa27557d76516d3714796610692f75ff7e71ef3f34fb6e30eb2),
(14016717756572920137,9393001709110830793,0x24d20c04500465d61c455414a6da2c865824e7de3cc75c342cf28e0c70866df69e4d7496aefaae8e78a6effebecf7cb6,0x1849a41c59e50808a00c18e138cbac3cdbed288aa82c9ae9594db45d5df5490cb04d1cf179cfbc7ddffd698eb86d9ef9),
(5670421747212773705,9384806460756069465,0x8f3afb0d32db9f7bff1d73df8b2aba09229a9b6bbe19639e871a79051259975b7d15535d830a38010218934b3c11431c,0xd24504f2c70cda6586fae78ed65545f6d74dde75c7fef7cfc20400e28608ca2482eaa68ac61441e69649ce34c3eeb6cb),
(4054761703461642905,9308267738096480781,0x288080aa88a038c184bac9a42c90c1ae98e13cd1c5bed9e5698490eb8cb079c594fbcdb46d94d1ef9cf17dd5d5ffddf5,0xd30922db29a0510102592188f38b2afbaba871830a79a381d71963df39e15511435d31c9f79b6bffbbe975934b7db3c),
(12124931860244488857,9456581222574198481,0xe71a61e30a20f75b65f34b24651241610200755345714304ef3ae3eb2aa2ff7be7fb6ba66d32c36922827d73c7796386,0x5d3df37dbffb592db279afba551d71759f79510d30718f381c39e33cbbeb1829a238abaa141961349b69100920308b28),
(1058740126831896905,9308267738096481797,0xa79b7d25935dafbbff2db3dfa38b3c21831cababbe29a39e8719750511558f39f70d31d78309340101148b29b6092196,0xd24f2cda6fae50470c58678ed65f6dde7fef54574d5c77cfc20e28ca2eaa40060848268ac61e69ce3eeb4416494c36cb),
(4054761702387902105,9384806460756069433,0x1821009a292038a308baab281c31419e39613cb349bebb69592510db2d3079a718fbaf385d3551df3d717db759ffbf79,0xd30510920102db25929a2188f38718b2830afba79abaa381d71551961143df35d39e31c9f79759b6934bffb7dbbeb3c),
(12124931859170748057,9312486495490817061,0xd71961d30920df39e3db29a25511415101005d31c3592182f79b69f38b28ffbbebfbabaa7593497183087db3cb79a38a,0x5d37db59279adf3ffbdb2fba551759510718d71f79d30f381c33cb18238a9e3beb9a2baa141349100308961b69920b28),
(5438343979167200393,9391858564842481185,0x9a48a09e58e1bacaa8bedae9db4cb0df5cf1fbceb8ffdef91840801c50c138c2883cd2c95944905d54d179c6987dd6d9,0x8e78a6865824aefaaea6da2ccf7cb6c75c34effebee7de3c0c70860450042cf28e24d20c4d74964554146df69e65d61c),
(6009675580459480075,9465028619599088865,0x5c7586de7da6545504d65d244c3482ce3ca2441400c61c207cf78efeffae74d70cf6df2c6cb68aeebeaa649608e69e28,0x6d94d12c90c1ef9cf1ae98e1698490288080eb8cb0aa88a07dd5d53cd1c5ffddf5bed9e579c59438c184fbcdb4bac9a4),
(6009667334122271755,9391858564842481185,0xb4da49f5de59945841d55c51b0ca08f1ce18904800d14c10bcfacbfdfedb9c78c3dd7cd3b8ea8af9ee9a986882d96c92,0x6cbeeb649e694c3ce3441c617cffef74df6d5c7de7545d6568aeaa608e28482ca2400c2078efae70cf2c586da6504d24),
(14140353990262618185,9326561549992612525,0x9a48a0bacaa818408038c288db4cb0fbceb859449079c6989e58e1bedae91c50c13cd2c9df5cf1ffdef95d54d17dd6d9,0x2eb2aa2692283ef3ae36d32c6fb6ba6796387ff7be77d73c0e30a20610201e71a61651244f34b24714305f75b6575534),
(14169793414089466185,9326561549992612525,0x32c73c1245343ae7be1a65b62286380204302aa6ba0a24b236d77d1655753ef7ff1e75f72696790614712eb6fb0e34f3,0x53473c12432c4306380202285b67be1a63ae4b26ba0a22aa57577d16536d4716790612695f77ff1e73ef4f36fb0e32eb),
(6067652207956817993,9394110390426688045,0xf2c70ce28608fae78eeaa68ad24504c20400da6586ca2482f6d74de69649fef7cfeeb6cbd65545c61441de75c7ce34c3,0x5f77ff4f36fb1e73ef0e32eb5b67be4b26ba1a63ae0a22aa57577d47167916536d06126953473c43063812432c020228),
(911258234724198489,9465046070051212515,0x308349b28b69718759f38f79100141920961510551d30d7138a3cbbaabeb79a7dbfbaffb1821c39a29e35925d3db2df3,0x453c73412c3204386300282265be7b61ae3a24ba6b20aa2a557d77516d3614796710692675ff7f71ef3e34fb6f30eb2e),
(6008549955430805515,9326561549992612525,0x34c3ce75c7deb6cbeef7cffe1441c65545d69649e6d74df62482ca6586daa68aeae78efa0400c24504d28608e2c70cf2,0xc70cf24504d28608e20400c2d74df65545d69649e61441c6e78efa6586daa68aea2482caf7cffe75c7deb6cbee34c3ce),
(321063482816489561,9240425018132022371,0x34f24bb6fa6b75f65bf7fe7b147043967863557453d77c7330e20ab2ea2a71e61af3ee3a106002926822516412d36c32,0xc92cd3c10c518828c3800841e9aedbe18e59a8aacba08a49d96dd7d14d559869c7904945f9efdff1cf5db8ebcfb0cb4d)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso8 : moves8.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
def moves9 : List Direction := [
(15580243631597332569,9392992874380406829,0xb28baa30838ab69beb3493cb9209a21001829619e31411c3f38fba71879af79ffb7597dbd30db2510592d71df35515d3,0x55d5df51c59e14d1cf10c18ed7ddffd3cdbe96d9ef92c9ae4594db41849a0490cb00808ac79cfbc38cba8698eb8288aa),
(14427392495734663257,9470113650177492043,0x18e10c59e51c9ae92cdbed3c08a00849a4188aa828cbac381cf14d5df55d9ef96ddffd7d0cb0494db4598eb869cfbc79,0x4b24300a20204f34710e30615b65341a61245f75751e71656ba6382aa2286fb6792eb2697be73c3ae32c7ff77d3ef36d),
(1487653015123452233,9465028619599088865,0x2412003453042c32823c7386a61a20b65b24ae3aa2be7ba66516107557146d36927d7796e71e30f75f34ef3eb2ff7fb6,0xc12c91c53cd08028818438c8e1ae99e5bed8a0aa89a4bac4d16d95d57dd49069859479ccf1ef9df5ffdcb0eb8db4fbc),
(6062590056422537289,9465046070051212515,0x241200345304a61a20b65b242c32823c7386ae3aa2be7ba6651610755714e71e30f75f346d36927d7796ef3eb2ff7fb6,0xc14d11c55d50804901845948e1cf19e5df58a0cb09a4db42c96d93cd7dd28869838c79cae9ef9bedffdaa8eb8bacfbc),
(910136732863866969,9470113650177492043,0xf34714b24304e30610a20200f75755b65345e71651a61241fb6796ba6386eb2692aa2282ff77d7be73c7ef36d3ae32c3,0x3dfbff1d79f739ebbe1969b62dbafb0d38f329aaba0928b235db7d15597531cb3c114934259a79051871218a38010830),
(14583273283100140555,9392980234291656745,0x658450e78c706da4d2efacf275c554f7cd747de5d6ffedf6248040a688602ca0c2aea8e234c144b6c9643ce1c6bee9e6,0x8e2aeacf2efa860a68c70e780c22ca4d26da0402484506589e6beedf6ffe964b6cd74f7c1c63ce5d67de14434c55475c),
(6008549955296588811,9392984628043198509,0x418459c38c7949a4dbcbacfb51c55dd3cd7d59e5dfdbedff00804982886908a0cb8aa8eb10c14d92c96d18e1cf9ae9ef,0x822a2ac32e3a863a6bc73e7b00220a41261a04324b45365b926b2ed36f3e967b6fd77f7f10630e51671e14734f55775f),
(1397989836909999115,9394110390426688045,0x8600408e20c2a68248aea2ca9641449e61c6b6c34cbee3cec70450cf24d2e78658efa6dad74554df65d6f7c75cffe7de,0xc21c64d25d62ca3ce6da7de8e29e6cf2df6aeabeeefaffe04014445055424834c65875c860964c70d74a68b6ce78f7c),
(15577990182516205657,9465028619599088865,0x828c38008418869c7904945992cd3c10c51c96dd7d14d55d8aacba08a49a8ebcfb0cb4db9aedbe18e59e9efdff1cf5df,0x10c92c51cd3c14d96d55dd7d18e9ae59edbe1cf9ef5dfdff008828418c38049869459c7908a8aa49acba0cb8eb4dbcfb),
(5954434467276038155,241709218375928515,0x6496cb60868a74d7cf70c78e4414c34004825455c7504586e69eebe28eaaf6dfeff2cfaec61ce3c20ca2d65de7d24da6,0x5515d37597db1411c33493cb51059271879a10018230838ad71df3f79ffb9619e3b69bebd30db2f38fba9209a2b28baa),
(1213971927839154905,9240425018132022371,0xb65f75a61e71b24f34a20e30be7ff7ae3ef3ba6fb6aa2eb23457552416513047142006103c77d72c36d3386796282692,0xb65f75a61e71b24f34a20e30be7ff7ae3ef3ba6fb6aa2eb23457552416513047142006103c77d72c36d3386796282692),
(11255064507192222297,240565639643283937,0x73c63853443032c2281240207be6ba5b64b23ae2aa1a60a277d67957547136d2691650617ff6fb5f74f33ef2eb1e70e3,0x3ae7be32c73c2aa6ba2286381a65b61245340a24b20204303ef7ff36d77d2eb6fb2696791e75f71655750e34f3061471),
(10688347077183949913,240564540131657185,0x882986800904a8ab8ea08b0cc92d96c10d14e9af9ee18f1c8c39c7841945acbbcfa49b4dcd3dd7c51d55edbfdfe59f5d,0x1650611e70e336d2693ef2eb5754715f74f377d6797ff6fb1240201a60a232c2283ae2aa5344305b64b273c6387be6ba),
(10688312442567674969,89662718886310947,0x50470c40060854574d441649d24f2cc20e28d65f6dc61e6958678e48268a5c77cf4c36cbda6faeca2eaade7fefce3eeb,0x14d96d0498691cf9ef0cb8eb10c92c00882818e9ae08a8aa55dd7d459c795dfdff4dbcfb51cd3c418c3859edbe49acba)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
theorem iso9 : moves9.all moveTest := by decide +kernel
end Cert26.L.Pair25
namespace Cert26.L.Pair25
set_option maxRecDepth 8000 in
def transfers := moves0 ++ moves1 ++ moves2 ++ moves3 ++ moves4 ++ moves5 ++ moves6 ++ moves7 ++ moves8 ++ moves9
theorem moved : transfers.all moveTest := by
  simp only [transfers,List.all_append,iso0,iso1,iso2,iso3,iso4,iso5,iso6,iso7,iso8,iso9,Bool.and_self]
def bank25 := (transfers.map Prod.fst) ++ (broken25.map Prod.fst) ++ cycles25
theorem lands25 : ∀ m ∈ bank25, Lands m := by
  intro m hm
  simp only [bank25,List.mem_append,List.mem_map] at hm
  rcases hm with ((⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)|e)
  · exact transfer t (List.all_eq_true.mp moved _ ht)
  · exact broken t (List.all_eq_true.mp disc25 _ ht)
  · exact circuit m (List.all_eq_true.mp circ25 _ e)

theorem size25 : bank25.length = 464 := by decide +kernel
end Cert26.L.Pair25
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Mid25
open Stabilizer
def rowM (ids ts : List Nat) (l : List N) (j : Nat) : Bool :=
  match ts[j]? with
  | none => false
  | some t => ids.contains (bitmap t l)

def certified (d : Nat) (k : ℤ) (ids ts refs : List Nat) : Prop :=
  ts.all (fun t => decide (Rule d t)) ∧
  (menu d k).length = refs.length ∧
  ((menu d k).zip refs).all (fun a => rowM ids ts a.1 a.2)
instance (d : Nat) (k : ℤ) (ids ts refs : List Nat) : Decidable (certified d k ids ts refs) := by
  unfold certified
  infer_instance

theorem resolve (d : Nat) (k : ℤ) (ids ts refs : List Nat) (cert : certified d k ids ts refs)
    (l : List N) (hl : l ∈ menu d k) :
    ∃ H ∈ ids, ∃ F : N ≃ N, (∀ i j, near i j = near (F i) (F j)) ∧
      (∀ i, d.testBit i.val = d.testBit (F i).val) ∧
      (∀ i : N, H.testBit i.val = true ↔ F i ∈ l) := by
  obtain ⟨auth,len,good⟩ := cert
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp hl
  have lt' : i < ((menu d k).zip refs).length := by
    simpa only [List.length_zip,←len,min_self]
  have h := List.all_eq_true.mp good _ (List.getElem_mem lt')
  rw [List.getElem_zip] at h
  change rowM ids ts (menu d k)[i] refs[i] = true at h
  unfold rowM at h
  split at h
  next => contradiction
  next t ht =>
    obtain ⟨G,look,iso,port⟩ := Stabilizer.sound d t (of_decide_eq_true (List.all_eq_true.mp auth _ (List.mem_of_getElem? ht)))
    refine ⟨_,List.contains_iff_mem.mp h,G.symm,?_,?_,Stabilizer.image t G look _⟩
    · intro a b
      simpa only [G.apply_symm_apply] using iso (G.symm a) (G.symm b)
    · intro a
      simpa only [G.apply_symm_apply] using port (G.symm a)
end Q6TwoAxis.Mid25
end
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25

def Blocked (D H : Nat) :=
  ∃ i code bank, verify25 D H i code bank ∧ (∀ m ∈ bank, m ∈ bank25)

theorem routed (z : X) (hz : Middle z) (p : Fin 6 ≃ Fin 6)
    (D H : Nat) (G : N ≃ W)
    (hG : ∀ i j, near i j = true ↔ edge (G i) (G j))
    (d : D < 2^32) (h : H < 2^32) (dis : D &&& H = 0)
    (check : Blocked D H) :
    let x : X := fun i j => z i (p j)
    ordered 26 x → (∀ i, cell25 D H i = mass x (G i)) → HasChart z := by
  intro x hx hm
  obtain ⟨i,c,B,ok,sub⟩ := check
  obtain ⟨r,m,mem,fit⟩ := layerRoot 26 x rfl hx D H G hG hm d h dis i c B ok
  have g := graph 26 x rfl hx G hG r
  apply lands25 m (sub m mem) z hz _ (fullIso p G hG r)
  intro j
  exact (Iff.intro (fit.1 j) (fit.2 j)).trans (g.occurs j)

theorem fromMenu (z : X) (hz : Middle z) (p : Fin 6 ≃ Fin 6)
    (D : Nat) (k : ℤ) (E : N ≃ W)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (l : List N) (h : l ∈ menu D k)
    (ids ts refs : List Nat) (checked : certified D k ids ts refs)
    (table : ∀ H ∈ ids, D < 2^32 ∧ H < 2^32 ∧ D &&& H = 0 ∧ Blocked D H) :
    let x : X := fun i j => z i (p j)
    ordered 26 x →
    (∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) →
    (∀ i, i ∈ l ↔ hole x (E i) = 1) → HasChart z := by
  intro x hx db inl
  obtain ⟨H,hl,F,adj,fix,hit⟩ := resolve _ _ _ _ _ checked l h
  obtain ⟨d,b,dis,t⟩ := table _ hl
  refine routed z hz p D H (F.trans E) (fun i j => ?_) d b dis t hx ?_
  · change near i j = true ↔ edge (E (F i)) (E (F j))
    rw [adj i j,hE]
  intro i
  change cell25 D H i = mass x (E (F i))
  have u := columnTypes 26 x hx (E (F i))
  have ind := (hit i).trans (inl (F i))
  unfold hole at ind
  rw [cell25,fix i]
  split
  next a => have := (db _).mp a; omega
  next a =>
    have := mt (db _).mpr a
    split
    next b => have := ind.mp b; omega
    next b => have := mt ind.mpr b; omega
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
def routeTest (d : Nat) (r : Item) := passes d r && r.2.2.2.all (fun m => bank25.contains m)
theorem tested (D : Nat) (rows : List Item) (d : D < 2^32) (ok : rows.all (routeTest D)) :
    ∀ H ∈ rows.map Prod.fst, D < 2^32 ∧ H < 2^32 ∧ D &&& H = 0 ∧ Blocked D H := by
  intro H h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  have a : rows.all (passes D) :=
    List.all_eq_true.mpr (fun t e => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ e)).1)
  obtain ⟨lt,dis,hit⟩ := unpack a _ hr
  have sub := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hr)).2
  exact ⟨d,lt,dis,_,_,_,hit,fun m e => List.contains_iff_mem.mp (List.all_eq_true.mp sub m e)⟩

def RoutedChart (D : Nat) (k : ℤ) :=
  ∀ z, Middle z → ∀ p : Fin 6 ≃ Fin 6, ∀ E : N ≃ W,
  (∀ i j, near i j = true ↔ edge (E i) (E j)) →
  ∀ l ∈ menu D k, let x : X := fun i j => z i (p j);
  ordered 26 x → (∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) →
  (∀ i, i ∈ l ↔ hole x (E i) = 1) → HasChart z

theorem completeChart (D : Nat) (k : ℤ) (rows : List Item) (ts refs : List Nat)
    (d : D < 2^32) (ok : rows.all (routeTest D))
    (cert : certified D k (rows.map Prod.fst) ts refs) : RoutedChart D k :=
  fun z hz p E hE l h => fromMenu z hz p D k E hE l h _ _ _ cert (tested D rows d ok)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
def chunk2105353_0 : List Item := [
(537002998,10,0x1b85f4b,[]),
(537019126,8,0x1a9e978,[]),
(570557174,8,0x35a55d6c,[]),
(604111606,8,0x3de75d6c,[]),
(805438198,8,0x35addd6c,[9558111794782331145,5467783404873098505]),
(537004918,7,0x17,[]),
(537527158,7,0xf,[]),
(537021046,7,0x4b17,[]),
(537528950,7,0xf,[]),
(541198966,7,0x6b17,[]),
(570559094,7,0x17,[]),
(604113526,7,0x17,[]),
(805440118,7,0x257,[]),
(2684488310,7,0x6b17,[5438343979167200393]),
(537021286,4,0x14,[]),
(537070438,4,0xc,[]),
(541199206,4,0x14,[]),
(570559334,4,0x14,[]),
(604113766,4,0x14,[]),
(805440358,4,0x14,[]),
(537543526,4,0x14,[]),
(571081574,4,0x14,[]),
(604636006,4,0x14,[]),
(805962598,4,0x14,[]),
(537005042,2,0x0,[]),
(537527282,2,0x1a,[]),
(537529202,2,0x0,[]),
(537594722,2,0xc,[]),
(537005044,1,0x6b54,[]),
(537527284,1,0x3d4a79cf,[]),
(537529204,1,0x51cf,[]),
(537594724,1,0xc,[]),
(537920502,10,0x22b,[]),
(537922294,8,0x3b0c,[]),
(537936630,8,0x178,[]),
(537985782,8,0x5d6c,[]),
(538444534,8,0xad616c,[]),
(542114550,8,0x456c,[]),
(605029110,8,0x456c,[]),
(806355702,8,0x456c,[]),
(2685403894,8,0x456c,[]),
(537922422,7,0x17,[]),
(538444662,7,0x3cf,[]),
(537938550,7,0x17,[]),
(537987702,7,0x17,[]),
(538446454,7,0xf,[]),
(542116470,7,0x17,[]),
(571476598,7,0x17,[]),
(605031030,7,0x17,[]),
(806357622,7,0x17,[408107971955274121]),
(2685405814,7,0x357,[]),
(538460790,7,0x1ed620f,[]),
(538509942,7,0xf,[]),
(542638710,7,0x30f,[]),
(571998838,7,0x3cf,[])]
def chunk2105353_1 : List Item := [
(605553270,7,0x63cf,[]),
(806879862,7,0x694f,[]),
(2685928054,7,0x6b0f,[]),
(537922534,4,0x3cc,[]),
(537936870,4,0x8ad6c,[]),
(537986022,4,0x1b,[]),
(538444774,4,0xf3bcc,[]),
(542114790,4,0x456c,[]),
(605029350,4,0x456c,[]),
(806355942,4,0x456c,[]),
(2685404134,4,0x456c,[]),
(537987814,4,0x3cc,[]),
(538002150,4,0x6d6c,[]),
(538510054,4,0x3cc,[]),
(542180070,4,0x36c,[]),
(571540198,4,0x2ec,[]),
(605094630,4,0x2ec,[]),
(806421222,4,0x6b6c,[]),
(2685469414,4,0x14c,[]),
(537938790,4,0xb9e2c,[]),
(537987942,4,0x0,[]),
(538446694,4,0xc,[]),
(542116710,4,0x44ec,[]),
(571476838,4,0x5cec,[]),
(605031270,4,0x5cec,[]),
(806357862,4,0x5cec,[408107971955273881]),
(2685406054,4,0x44ec,[]),
(538461030,4,0xd2d6c,[]),
(538510182,4,0x0,[]),
(542638950,4,0x696c,[]),
(571999078,4,0x16c,[]),
(605553510,4,0x16c,[]),
(806880102,4,0x696c,[]),
(2685928294,4,0x696c,[]),
(538004070,4,0x5cec,[]),
(538511974,4,0xc,[]),
(542181990,4,0xc,[]),
(571542118,4,0xc,[]),
(605096550,4,0xc,[]),
(806423142,4,0xc,[]),
(2685471334,4,0x2ec,[]),
(538526310,4,0x796c,[]),
(542704230,4,0xc,[]),
(572064358,4,0xc,[]),
(605618790,4,0xc,[]),
(806945382,4,0xc,[]),
(2685993574,4,0xc,[]),
(537922546,2,0x0,[]),
(538444786,2,0x0,[]),
(537987826,2,0x0,[]),
(538510066,2,0x0,[]),
(538446706,2,0x0,[]),
(538511986,2,0x0,[]),
(537988066,2,0x0,[]),
(538510306,2,0x1e,[])]
def chunk2105353_2 : List Item := [
(538512226,2,0xc,[]),
(537922548,1,0x0,[]),
(538444788,1,0x1a,[]),
(537987828,1,0x1a,[]),
(538510068,1,0xc,[]),
(538446708,1,0x1a,[]),
(538511988,1,0xc2bcc,[]),
(537988068,1,0x1a,[]),
(538510308,1,0x3cc,[6009675580459480075]),
(538512228,1,0xc,[6009667334122271755]),
(537924086,9,0xb,[]),
(537925878,8,0x9c758,[]),
(537940214,8,0x169,[]),
(605032694,8,0x169,[]),
(806359286,8,0x169,[]),
(2685407478,8,0x169,[]),
(537926006,7,0x17,[]),
(538448246,7,0xf,[]),
(537942134,7,0x17,[]),
(538450038,7,0xf,[]),
(542120054,7,0x17,[]),
(605034614,7,0x17,[]),
(806361206,7,0x17,[]),
(2685409398,7,0x357,[]),
(537926118,4,0x0,[]),
(537940454,4,0x271,[]),
(537989606,4,0x0,[]),
(538448358,4,0xf,[]),
(542118374,4,0x271,[]),
(605032934,4,0x271,[]),
(806359526,4,0x271,[]),
(2685407718,4,0x271,[]),
(537942374,4,0x271,[]),
(537991526,4,0x0,[]),
(538450278,4,0xf,[]),
(542120294,4,0x271,[]),
(571480422,4,0x271,[]),
(605034854,4,0x271,[]),
(806361446,4,0x271,[]),
(2685409638,4,0x271,[]),
(538464614,4,0x68f1,[]),
(542642534,4,0xf1,[]),
(572002662,4,0x68f1,[]),
(605557094,4,0xf1,[]),
(806883686,4,0x68f1,[]),
(2685931878,4,0x68f1,[]),
(537926130,2,0x0,[]),
(538448370,2,0x0,[]),
(538450290,2,0x0,[]),
(537991650,2,0x0,[]),
(538515810,2,0xf,[]),
(537926132,1,0x0,[]),
(538448372,1,0x0,[]),
(538450292,1,0x0,[]),
(537991652,1,0x0,[])]
def chunk2105353_3 : List Item := [
(538515812,1,0x0,[]),
(545264118,9,0xb,[]),
(545265910,8,0x4758,[]),
(545280246,8,0x169,[]),
(612372726,8,0x169,[]),
(813699318,8,0x169,[]),
(545266038,7,0x422f,[]),
(545788278,7,0xf,[]),
(545282166,7,0x8a10f,[]),
(545331318,7,0x450f,[]),
(545790070,7,0x8,[]),
(549460086,7,0x8a10f,[]),
(612374646,7,0x8a10f,[]),
(813701238,7,0x114690f,[]),
(2692749430,7,0x8a10f,[]),
(545804406,7,0xf,[]),
(545853558,7,0xf,[]),
(549982326,7,0xf,[]),
(612896886,7,0xf,[]),
(814223478,7,0xf,[]),
(2693271670,7,0xf,[]),
(545282406,4,0x14,[]),
(545331558,4,0x1f3,[]),
(545790310,4,0x14,[]),
(549460326,4,0x14,[]),
(612374886,4,0x14,[]),
(813701478,4,0x14,[]),
(2692749670,4,0x14,[]),
(545804646,4,0x14,[]),
(579342694,4,0x14,[]),
(612897126,4,0x14,[]),
(814223718,4,0x14,[]),
(545347686,4,0x13f2674,[]),
(578885734,4,0x9be74,[]),
(612440166,4,0x13f3e74,[]),
(813766758,4,0x13f3e74,[]),
(545266162,2,0x0,[]),
(545788402,2,0x0,[]),
(545331442,2,0x0,[]),
(545790322,2,0x0,[]),
(545855602,2,0x0,[]),
(545855842,2,0xf,[]),
(545266164,1,0x0,[]),
(545788404,1,0x0,[]),
(545331444,1,0x0,[]),
(545790324,1,0x0,[]),
(545855604,1,0x0,[]),
(545855844,1,0x0,[]),
(537003958,6,0x5296,[]),
(537020086,6,0x14,[]),
(537069238,6,0x2f6,[]),
(541198006,6,0xc,[]),
(604112566,6,0x3296,[15034484542544601417,15005045118717753417]),
(805439158,6,0x147baf6,[14140353990262618185,14169793414089466185]),
(537005878,6,0x2e7,[])]
def chunk2105353_4 : List Item := [
(537528118,6,0x1e7,[]),
(537022006,6,0x347,[]),
(537071158,6,0x2e7,[]),
(537529910,6,0x3ec7,[]),
(541199926,6,0x1e7,[]),
(604114486,6,0x2e7,[]),
(805441078,6,0x6ae7,[]),
(2684489270,6,0x6ae7,[6099334635504329033]),
(537544246,6,0x7c2c7,[]),
(537593398,6,0x1e7,[]),
(541722166,6,0x7,[]),
(604636726,6,0x1e7,[]),
(805963318,6,0x1e7,[]),
(2685011510,6,0x1e7,[6067652207956817993]),
(537022246,4,0x14,[]),
(537071398,4,0x5cec,[]),
(541200166,4,0x14,[]),
(604114726,4,0x14,[]),
(805441318,4,0x14,[]),
(537544486,4,0x14,[]),
(537593638,4,0xec,[]),
(541722406,4,0x14,[]),
(604636966,4,0x14,[]),
(805963558,4,0x14,[]),
(2685011750,4,0x14,[]),
(537609766,4,0x2cc,[]),
(541787686,4,0xc,[]),
(604702246,4,0xc,[]),
(806028838,4,0xc,[]),
(537006002,2,0x0,[]),
(537528242,2,0x0,[]),
(537593522,2,0xc,[]),
(537530162,2,0x0,[]),
(537595442,2,0x0,[]),
(537595682,2,0x0,[]),
(537006004,1,0x14,[]),
(537528244,1,0x7bd4a79cf,[15034484542611185739]),
(537593524,1,0x14f5fcc,[]),
(537530164,1,0x51cf,[]),
(537595444,1,0x3cc,[]),
(537595684,1,0xc,[]),
(537921462,6,0x3fb73e33,[]),
(537923254,6,0x5e33,[]),
(537937590,6,0x277,[]),
(537986742,6,0x73ef3,[]),
(538445494,6,0x761cc,[]),
(542115510,6,0xc,[]),
(605030070,6,0x1173e33,[]),
(537923382,6,0x2e7,[]),
(538445622,6,0x1e7,[]),
(537939510,6,0x7,[]),
(537988662,6,0x2e7,[]),
(538447414,6,0x3dc7,[]),
(542117430,6,0x1e7,[]),
(605031990,6,0x2e7,[5884480719717544393])]
def chunk2105353_5 : List Item := [
(806358582,6,0x2e7,[5019789591262409161]),
(2685406774,6,0x2e7,[5884480717637169609]),
(538461750,6,0x3e07,[]),
(538510902,6,0x1e7,[]),
(542639670,6,0x7,[]),
(605554230,6,0x1e7,[]),
(806880822,6,0x1e7,[]),
(2685929014,6,0x59e7,[]),
(537923494,4,0x3fe379cc,[]),
(537937830,4,0x8ae2c,[]),
(537986982,4,0x1cc,[]),
(538445734,4,0x1ef396c,[10134629721823160409]),
(542115750,4,0x456c,[]),
(605030310,4,0x456c,[]),
(806356902,4,0x456c,[]),
(537988774,4,0x3cc,[]),
(538003110,4,0x175ceec,[]),
(538511014,4,0xc,[]),
(542181030,4,0x36c,[]),
(605095590,4,0x2ec,[]),
(806422182,4,0x5f6c,[]),
(2685470374,4,0x5fcc,[]),
(537939750,4,0x5cec,[]),
(537988902,4,0x2ec,[]),
(538447654,4,0x18ec,[]),
(542117670,4,0x44ec,[]),
(605032230,4,0x5cec,[]),
(806358822,4,0x5cec,[]),
(2685407014,4,0x44ec,[]),
(538461990,4,0xec,[]),
(538511142,4,0xc,[]),
(542639910,4,0xec,[]),
(605554470,4,0xec,[]),
(806881062,4,0xec,[]),
(2685929254,4,0x3dac18ec,[911258234724198489]),
(538005030,4,0x5cec,[]),
(538512934,4,0xc,[]),
(542182950,4,0xc,[]),
(605097510,4,0xc,[]),
(806424102,4,0xcc,[]),
(2685472294,4,0xcc,[1037571504883687449]),
(538527270,4,0xf64ec,[]),
(542705190,4,0xc,[]),
(605619750,4,0xc,[]),
(806946342,4,0xc,[]),
(2685994534,4,0xc,[]),
(537923506,2,0x0,[]),
(538445746,2,0x0,[]),
(537988786,2,0x0,[]),
(538511026,2,0xc,[]),
(538447666,2,0x0,[]),
(538512946,2,0x1e,[]),
(537989026,2,0x0,[]),
(538511266,2,0x1e,[]),
(538513186,2,0x0,[])]
def chunk2105353_6 : List Item := [
(537923508,1,0x0,[]),
(538445748,1,0x16,[]),
(537988788,1,0x16,[]),
(538511028,1,0x3cc,[]),
(538447668,1,0x16,[]),
(538512948,1,0x3cc,[]),
(537989028,1,0x16,[]),
(538511268,1,0xcc,[6008549955430805515]),
(538513188,1,0xc,[]),
(1184694,6,0x1d,[]),
(1186486,6,0x1d,[]),
(1200822,6,0x1d,[]),
(68293302,6,0x1d,[]),
(1186614,6,0x1d,[]),
(1708854,6,0x1d,[]),
(1202742,6,0x1d,[]),
(1710646,6,0x1d,[]),
(5380662,6,0x1d,[]),
(68295222,6,0x1d,[]),
(2148670006,6,0x2e7,[]),
(1186726,4,0x1d,[]),
(1201062,4,0x1d,[]),
(1250214,4,0x1d,[]),
(1708966,4,0x1d,[]),
(5378982,4,0x1d,[]),
(68293542,4,0x1d,[]),
(269620134,4,0x1d,[]),
(1202982,4,0x1d,[]),
(1252134,4,0x1d,[]),
(1710886,4,0x1d,[]),
(5380902,4,0x1d,[]),
(68295462,4,0x1d,[]),
(269622054,4,0x1d,[]),
(2148670246,4,0x1d,[]),
(1725222,4,0x1d,[]),
(5903142,4,0x1d,[]),
(68817702,4,0x1d,[]),
(270144294,4,0x1d,[]),
(2149192486,4,0x1d,[]),
(1186738,2,0x0,[]),
(1708978,2,0x0,[]),
(1710898,2,0x0,[]),
(1252258,2,0x0,[]),
(1776418,2,0x0,[]),
(1186740,1,0x1d,[]),
(1708980,1,0x1d,[]),
(1710900,1,0x1d,[]),
(1252260,1,0x1d,[]),
(1776420,1,0x1d,[]),
(8524726,6,0x1d,[]),
(8526518,6,0x1d,[]),
(8540854,6,0x1d,[]),
(75633334,6,0x1d,[]),
(8526646,6,0x1d,[]),
(9048886,6,0x1d,[])]
def chunk2105353_7 : List Item := [
(8542774,6,0x1d,[]),
(8591926,6,0x1d,[]),
(9050678,6,0x1d,[]),
(12720694,6,0x1d,[]),
(75635254,6,0x1d,[]),
(2156010038,6,0x1d,[]),
(9065014,6,0x1d,[]),
(9114166,6,0x1d,[]),
(13242934,6,0x1d,[]),
(76157494,6,0x1d,[]),
(2156532278,6,0x1d,[]),
(8543014,4,0x14,[]),
(8592166,4,0x1d,[]),
(9050918,4,0x14,[]),
(12720934,4,0x14,[]),
(75635494,4,0x14,[]),
(276962086,4,0x14,[]),
(2156010278,4,0x14,[]),
(9065254,4,0x14,[]),
(76157734,4,0x14,[]),
(277484326,4,0x14,[]),
(8608294,4,0x1d,[]),
(75700774,4,0x1d,[]),
(277027366,4,0x1d,[]),
(9049010,2,0x0,[]),
(8592050,2,0x1a,[]),
(9050930,2,0x0,[]),
(9116210,2,0x0,[]),
(9116450,2,0x0,[]),
(8526772,1,0x1d,[]),
(9049012,1,0x3dd,[]),
(8592052,1,0x3dd,[]),
(9050932,1,0x1d,[]),
(9116212,1,0x1d,[]),
(9116452,1,0x1d,[]),
(537007030,6,0x296,[]),
(537008822,6,0x296,[]),
(537023158,6,0x14,[]),
(537531062,6,0x296,[]),
(541201078,6,0xb,[]),
(604115638,6,0x2e96,[]),
(537008950,6,0x2e7,[]),
(537531190,6,0x1e7,[]),
(537025078,6,0x7,[]),
(537074230,6,0x2e7,[]),
(537532982,6,0x7,[]),
(541202998,6,0x7,[]),
(604117558,6,0x2e7,[]),
(2684492342,6,0x2e7,[]),
(537547318,6,0x7,[]),
(537596470,6,0x1e7,[]),
(541725238,6,0x147,[]),
(604639798,6,0x1e7,[]),
(2685014582,6,0x59e7,[]),
(537009062,4,0x14,[])]
def chunk2105353_8 : List Item := [
(537023398,4,0x14,[]),
(537072550,4,0x28b,[]),
(537531302,4,0x14,[]),
(541201318,4,0x14,[]),
(604115878,4,0x14,[]),
(805442470,4,0x14,[]),
(537074342,4,0x5a74,[]),
(537088678,4,0x1bdda74,[]),
(537596582,4,0x3fe37ad4,[]),
(541266598,4,0x1adbe74,[]),
(604181158,4,0xeb3e74,[]),
(805507750,4,0x1adbe74,[]),
(537025318,4,0x14,[]),
(537074470,4,0x2e7,[]),
(537533222,4,0x14,[]),
(541203238,4,0x14,[]),
(604117798,4,0x14,[]),
(805444390,4,0x14,[]),
(2684492582,4,0x14,[]),
(537547558,4,0x14,[]),
(537596710,4,0x7,[]),
(541725478,4,0x14,[]),
(604640038,4,0x14,[]),
(805966630,4,0x14,[]),
(2685014822,4,0x14,[]),
(537090598,4,0xf4,[]),
(537598502,4,0xf4,[]),
(541268518,4,0xf4,[]),
(604183078,4,0xf4,[]),
(805509670,4,0xf4,[]),
(2684557862,4,0x68f4,[]),
(537612838,4,0x3cf4,[]),
(541790758,4,0x53cf4,[]),
(604705318,4,0x3cf4,[]),
(806031910,4,0x53cf4,[]),
(2685080102,4,0x3cf4,[321063482816489561]),
(537533234,2,0x0,[]),
(537598514,2,0x0,[]),
(537074594,2,0x0,[]),
(537596834,2,0x0,[]),
(537598754,2,0x0,[]),
(537009076,1,0x14,[]),
(537531316,1,0x1af5a8f,[]),
(537074356,1,0x3fe7fad7,[]),
(537596596,1,0x694f,[]),
(537533236,1,0x28f,[]),
(537598516,1,0x5aef,[]),
(537074596,1,0x354,[]),
(537596836,1,0x1a75a8f,[]),
(537598756,1,0x28f,[]),
(9458358,6,0x1d,[]),
(13636278,6,0x1d,[]),
(76550838,6,0x1d,[]),
(9444150,6,0x1d,[]),
(9966390,6,0x1d,[])]
def chunk2105353_9 : List Item := [
(9460278,6,0x1d,[]),
(9509430,6,0x1d,[]),
(9968182,6,0x1d,[]),
(13638198,6,0x1d,[]),
(76552758,6,0x1d,[]),
(2156927542,6,0x1d,[]),
(9982518,6,0x1d,[]),
(10031670,6,0x1d,[]),
(14160438,6,0x1d,[]),
(77074998,6,0x1d,[]),
(2157449782,6,0x1d,[]),
(9444262,4,0x3dd,[]),
(9458598,4,0x1d,[]),
(9507750,4,0x1d,[]),
(9966502,4,0x3dd,[]),
(13636518,4,0x1d,[]),
(76551078,4,0x1d,[]),
(277877670,4,0x1d,[]),
(9509542,4,0x3dd,[]),
(9523878,4,0x1d,[]),
(10031782,4,0x1d,[]),
(13701798,4,0x1d,[]),
(76616358,4,0x1d,[]),
(277942950,4,0x1d,[]),
(9460518,4,0x1d,[]),
(9509670,4,0x1d,[]),
(9968422,4,0x1d,[]),
(13638438,4,0x1d,[]),
(76552998,4,0x1d,[]),
(277879590,4,0x1d,[]),
(2156927782,4,0x1d,[]),
(9982758,4,0x1d,[]),
(10031910,4,0x1d,[]),
(14160678,4,0x1d,[]),
(77075238,4,0x1d,[]),
(278401830,4,0x1d,[]),
(2157450022,4,0x2f1d,[]),
(9525798,4,0x1d,[]),
(10033702,4,0x1d,[]),
(13703718,4,0x1d,[]),
(76618278,4,0x1d,[]),
(277944870,4,0x1d,[]),
(2156993062,4,0x1d,[]),
(10048038,4,0x1d,[]),
(14225958,4,0x1d,[]),
(77140518,4,0x1d,[]),
(278467110,4,0x1d,[]),
(2157515302,4,0x2f1d,[]),
(9968434,2,0x0,[]),
(10033714,2,0x0,[]),
(10032034,2,0x0,[]),
(10033954,2,0x0,[]),
(9444276,1,0x0,[]),
(9966516,1,0x0,[]),
(9509556,1,0x0,[])]
def chunk2105353_10 : List Item := [
(10031796,1,0x0,[]),
(9968436,1,0x0,[]),
(10033716,1,0x0,[]),
(9509796,1,0x0,[]),
(10032036,1,0x0,[]),
(10033956,1,0x0,[]),
(537940662,6,0x277,[]),
(542118582,6,0xb,[]),
(605033142,6,0x73e33,[]),
(537926454,6,0x2e7,[]),
(538448694,6,0x1e7,[]),
(537942582,6,0x7,[]),
(537991734,6,0x2e7,[]),
(538450486,6,0x7,[]),
(542120502,6,0x7,[]),
(605035062,6,0x2e7,[]),
(2685409846,6,0x2e7,[]),
(538464822,6,0x7,[]),
(538513974,6,0x1e7,[]),
(542642742,6,0x147,[]),
(605557302,6,0x1e7,[]),
(2685932086,6,0x29e7,[]),
(537940902,4,0x271,[]),
(537990054,4,0x1cb,[]),
(538448806,4,0x6971,[]),
(542118822,4,0x271,[]),
(605033382,4,0x271,[]),
(806359974,4,0x271,[]),
(537991846,4,0x39d3,[]),
(538006182,4,0x6ef3,[]),
(538514086,4,0xb,[]),
(542184102,4,0x1adbf73,[]),
(605098662,4,0x1773ef3,[]),
(806425254,4,0x1adbef3,[]),
(537942822,4,0x271,[]),
(537991974,4,0x0,[]),
(538450726,4,0x68f1,[]),
(542120742,4,0x271,[]),
(605035302,4,0x271,[]),
(806361894,4,0x271,[]),
(2685410086,4,0x271,[]),
(538465062,4,0xd3cf1,[]),
(538514214,4,0x0,[]),
(542642982,4,0x3cf1,[]),
(605557542,4,0x3cf1,[]),
(806884134,4,0xd3cf1,[]),
(2685932326,4,0xd3cf1,[]),
(538008102,4,0x5ef3,[]),
(538516006,4,0xe6,[]),
(542186022,4,0x5ef3,[]),
(605100582,4,0x5ef3,[]),
(806427174,4,0x5ef3,[]),
(2685475366,4,0x17d1af3,[]),
(538530342,4,0x3de7,[]),
(542708262,4,0x51cef,[])]
def chunk2105353_11 : List Item := [
(605622822,4,0xf1cef,[]),
(806949414,4,0x51cef,[]),
(2685997606,4,0x3bce6,[]),
(538516258,2,0x0,[]),
(537926580,1,0x0,[]),
(538448820,1,0x1a,[]),
(537991860,1,0x1a,[]),
(538514100,1,0x3ef,[]),
(538450740,1,0x1a,[]),
(538516020,1,0x3ef,[]),
(537992100,1,0x1a,[]),
(538514340,1,0x3ef,[]),
(538516260,1,0x92b4f,[]),
(545280694,6,0x214,[]),
(549458614,6,0x36b,[]),
(612373174,6,0x4630,[]),
(545788726,6,0x1e7,[]),
(545282614,6,0x4227,[]),
(545331766,6,0x7f9c7,[]),
(545790518,6,0x7,[]),
(549460534,6,0x1a845c7,[]),
(612375094,6,0x211b79c7,[]),
(2692749878,6,0x108c227,[]),
(545804854,6,0x7,[]),
(549982774,6,0x7,[]),
(612897334,6,0x1e7,[]),
(2693272118,6,0x53f47,[]),
(545280934,4,0x354,[]),
(545330086,4,0x28b,[]),
(545788838,4,0x354,[]),
(549458854,4,0x14,[]),
(612373414,4,0x14,[]),
(813700006,4,0x354,[14427672871199746137]),
(545346214,4,0xad6e74,[15580243631597332569]),
(549524134,4,0xdbe74,[]),
(612438694,4,0x1cf9be74,[]),
(813765286,4,0x6df3d6e74,[14427392495734663257]),
(545282854,4,0x14,[]),
(545332006,4,0x14,[]),
(545790758,4,0x354,[]),
(549460774,4,0x14,[]),
(612375334,4,0x14,[]),
(813701926,4,0x14,[]),
(2692750118,4,0x14,[]),
(545805094,4,0x354,[]),
(545854246,4,0xb,[]),
(549983014,4,0x14,[]),
(612897574,4,0x14,[]),
(814224166,4,0x354,[]),
(2693272358,4,0x354,[]),
(545348134,4,0x346d4e74,[]),
(545856038,4,0x39bd4,[]),
(549526054,4,0x1a7ce74,[]),
(612440614,4,0x34e74,[]),
(813767206,4,0x1a36ac69aa74,[])]
def chunk2105353_12 : List Item := [
(2692815398,4,0xd1b5634e74,[]),
(545870374,4,0xf7acf4,[]),
(550048294,4,0x75bcf4,[]),
(612962854,4,0xeb7bcf4,[]),
(814289446,4,0xeb7bcf4,[]),
(2693337638,4,0x1de733cf4,[]),
(545856290,2,0x0,[]),
(545266612,1,0x0,[]),
(545788852,1,0x1a,[]),
(545331892,1,0x1a,[]),
(545854132,1,0x14f,[]),
(545790772,1,0x1a,[]),
(545856052,1,0x59cf,[]),
(545332132,1,0x1a,[]),
(545854372,1,0x1cf,[]),
(545856292,1,0xf,[]),
(553796278,6,0x14,[]),
(620888758,6,0x518e,[]),
(553798198,6,0x367,[]),
(554306102,6,0x3dc7,[]),
(557976118,6,0x1e7,[]),
(620890678,6,0x2e7,[]),
(2701265462,6,0x2e7,[]),
(553796518,4,0x14,[]),
(553845670,4,0xa396c,[]),
(557974438,4,0x14,[]),
(620888998,4,0x14,[]),
(822215590,4,0x14,[]),
(553798438,4,0x14,[]),
(553847590,4,0x5cec,[]),
(554306342,4,0x14,[]),
(557976358,4,0x14,[]),
(620890918,4,0x14,[]),
(822217510,4,0x14,[]),
(2701265702,4,0x14,[]),
(554320678,4,0x14,[]),
(558498598,4,0x14,[]),
(621413158,4,0x14,[]),
(822739750,4,0x14,[]),
(2701787942,4,0x14,[]),
(554371874,2,0x0,[]),
(553782196,1,0x14,[]),
(554304436,1,0x7a8aa79cf,[]),
(554306356,1,0x51cf,[]),
(553847716,1,0x5dcc,[]),
(554371876,1,0xc,[]),
(1677853366,6,0x16a3988,[]),
(1610762806,6,0x7,[]),
(1611270710,6,0x3dc7,[]),
(1614940726,6,0x1e7,[]),
(1677855286,6,0x2e7,[]),
(3758230070,6,0x2e7,[1487653015123452233]),
(1610763046,4,0x14,[]),
(1610812198,4,0x5cec,[]),
(1614940966,4,0x14,[])]
def chunk2105353_13 : List Item := [
(1677855526,4,0x14,[]),
(1879182118,4,0x14,[]),
(1611285286,4,0x14,[]),
(1678377766,4,0x14,[]),
(1879704358,4,0x14,[]),
(1611336482,2,0x0,[]),
(1610746804,1,0x14,[]),
(1611269044,1,0xd6f14351cf,[]),
(1611270964,1,0x51cf,[]),
(1611336484,1,0xc,[]),
(538200630,6,0x7,[]),
(538708534,6,0x3dc7,[]),
(542378550,6,0x7a1c7,[]),
(605293110,6,0x5fc7,[1272799100410147273]),
(2685667894,6,0x75d07,[1272799098329772489]),
(538722870,6,0x1e7,[]),
(542900790,6,0x7,[]),
(605815350,6,0x1e7,[]),
(2686190134,6,0x69e7,[6062590056422537289]),
(538198950,4,0x8ad6c,[]),
(538248102,4,0xbadcc,[]),
(542376870,4,0x456c,[]),
(605291430,4,0x456c,[]),
(538264230,4,0x16c,[]),
(542442150,4,0xc,[]),
(605356710,4,0xc,[]),
(806683302,4,0xc,[]),
(538200870,4,0xf5cec,[]),
(538250022,4,0x5dcc,[]),
(538708774,4,0xf38ec,[]),
(542378790,4,0x44ec,[]),
(605293350,4,0x5cec,[]),
(806619942,4,0xf5cec,[]),
(2685668134,4,0x44ec,[]),
(538723110,4,0xec,[]),
(538772262,4,0xc,[]),
(542901030,4,0xec,[]),
(605815590,4,0xec,[]),
(807142182,4,0xec,[]),
(2686190374,4,0xb68ec,[910136732863866969]),
(538266150,4,0xc,[]),
(538774054,4,0xc,[]),
(542444070,4,0xc,[]),
(605358630,4,0xc,[]),
(806685222,4,0xc,[14583273282832229401]),
(2685733414,4,0xc,[]),
(538788390,4,0xc,[]),
(542966310,4,0xc,[]),
(605880870,4,0xc,[]),
(807207462,4,0xc,[]),
(2686255654,4,0xc,[]),
(538774306,2,0x0,[]),
(538184628,1,0x0,[]),
(538706868,1,0x6dcf,[14997897193692651595]),
(538249908,1,0xc799f,[14999982967250513995])]
def chunk2105353_14 : List Item := [
(538772148,1,0xc,[]),
(538708788,1,0x3c6e79cf,[]),
(538774068,1,0xc,[14583273283100140555]),
(538250148,1,0x3799f,[]),
(538772388,1,0xc,[6008549955430544395]),
(538774308,1,0xc,[]),
(546327094,6,0x4507,[]),
(546834998,6,0x1c7,[]),
(550505014,6,0x1c7,[]),
(613419574,6,0x1f18a1c7,[]),
(546849334,6,0x7,[]),
(551027254,6,0x7,[]),
(613941814,6,0x1e7,[]),
(546327334,4,0x44ec,[]),
(546376486,4,0xc,[]),
(550505254,4,0x113c5cc,[]),
(613419814,4,0x319cc,[]),
(814746406,4,0x19cc,[]),
(546849574,4,0x16c,[]),
(546898726,4,0xc,[]),
(551027494,4,0x16c,[]),
(613942054,4,0x16c,[]),
(815268646,4,0x16c,[]),
(2694316838,4,0x16c,[]),
(546914854,4,0xc,[]),
(551092774,4,0xc,[]),
(614007334,4,0xc,[]),
(815333926,4,0xc,[]),
(546900770,2,0x0,[]),
(546311092,1,0x0,[]),
(546833332,1,0x0,[]),
(546898612,1,0xc,[]),
(546835252,1,0x0,[]),
(546900532,1,0xc,[]),
(546900772,1,0xc,[]),
(554715702,6,0x7,[]),
(558893622,6,0x1e7,[]),
(621808182,6,0x2e7,[]),
(555237942,6,0x1e7,[]),
(559415862,6,0x7,[]),
(622330422,6,0x1e7,[]),
(558891942,4,0x456c,[]),
(621806502,4,0x456c,[]),
(554779302,4,0xc,[]),
(558957222,4,0xc,[]),
(621871782,4,0xc,[]),
(554715942,4,0xf5cec,[]),
(554765094,4,0x1cc,[]),
(555223846,4,0x38ec,[]),
(558893862,4,0x44ec,[]),
(621808422,4,0x5cec,[]),
(823135014,4,0xf5cec,[]),
(2702183206,4,0x44ec,[]),
(555238182,4,0xec,[]),
(555287334,4,0xc,[])]
def chunk2105353_15 : List Item := [
(559416102,4,0xec,[]),
(622330662,4,0xec,[]),
(823657254,4,0xec,[]),
(2702705446,4,0xec,[]),
(554781222,4,0xc,[]),
(555289126,4,0xc,[]),
(558959142,4,0xc,[]),
(621873702,4,0xc,[]),
(823200294,4,0xc,[]),
(2702248486,4,0xc,[]),
(555303462,4,0xc,[]),
(559481382,4,0xc,[]),
(622395942,4,0xc,[]),
(823722534,4,0xc,[]),
(2702770726,4,0xc,[]),
(555289378,2,0x0,[]),
(554699700,1,0x0,[]),
(555221940,1,0x16,[]),
(554764980,1,0x16,[]),
(555287220,1,0xc,[]),
(555223860,1,0x16,[]),
(555289140,1,0xc,[]),
(554765220,1,0x16,[]),
(555287460,1,0xc,[]),
(555289380,1,0xc,[]),
(676334134,6,0x1e7,[]),
(739248694,6,0x2e7,[]),
(672678454,6,0x1e7,[]),
(739770934,6,0x1e7,[]),
(739247014,4,0x115c5cc,[]),
(672219814,4,0x4eec,[]),
(739312294,4,0xc,[]),
(672156454,4,0x5cec,[]),
(672205606,4,0x5dcc,[]),
(672664358,4,0xf38ec,[]),
(676334374,4,0x44ec,[]),
(739248934,4,0x5cec,[]),
(940575526,4,0x5cec,[]),
(2819623718,4,0x44ec,[]),
(672678694,4,0xec,[]),
(672727846,4,0xc,[]),
(676856614,4,0xec,[]),
(739771174,4,0xec,[]),
(941097766,4,0xec,[]),
(2820145958,4,0x58ec,[334801880467286105]),
(672221734,4,0xc,[]),
(672729638,4,0xc,[]),
(676399654,4,0xc,[]),
(739314214,4,0xc,[]),
(940640806,4,0xc,[]),
(2819688998,4,0xc,[]),
(672743974,4,0xc,[]),
(676921894,4,0xc,[]),
(739836454,4,0xc,[]),
(941163046,4,0xc,[])]
def chunk2105353_16 : List Item := [
(2820211238,4,0xc,[]),
(672729890,2,0x0,[]),
(672140212,1,0x0,[]),
(672662452,1,0x16,[]),
(672205492,1,0x16,[]),
(672727732,1,0xc,[]),
(672664372,1,0x16,[]),
(672729652,1,0xc,[]),
(672205732,1,0x16,[]),
(672727972,1,0xc,[6008549955296588811]),
(672729892,1,0xc,[]),
(1678772790,6,0x2e7,[]),
(1679295030,6,0x1e7,[]),
(1678836390,4,0xc,[]),
(1611680550,4,0x5cec,[]),
(1611729702,4,0x2ec,[]),
(1612188454,4,0x18ec,[]),
(1615858470,4,0x44ec,[]),
(1678773030,4,0x5cec,[]),
(1880099622,4,0x5cec,[]),
(3759147814,4,0x44ec,[]),
(1612202790,4,0xec,[]),
(1612251942,4,0xc,[]),
(1616380710,4,0xec,[]),
(1679295270,4,0xec,[]),
(1880621862,4,0xec,[]),
(3759670054,4,0xec,[]),
(1611745830,4,0xc,[]),
(1612253734,4,0xc,[]),
(1615923750,4,0xc,[]),
(1678838310,4,0xc,[]),
(1880164902,4,0xc,[]),
(3759213094,4,0xc,[]),
(1612268070,4,0xc,[]),
(1616445990,4,0xc,[]),
(1679360550,4,0xc,[]),
(1880687142,4,0xc,[]),
(3759735334,4,0xc,[]),
(1612253986,2,0x0,[]),
(1611664308,1,0x0,[]),
(1612186548,1,0x1a,[]),
(1611729588,1,0x1a,[]),
(1612251828,1,0xc,[]),
(1612188468,1,0x1a,[]),
(1612253748,1,0xc,[]),
(1611729828,1,0x1a,[]),
(1612252068,1,0xc,[1397989836909999115]),
(1612253988,1,0xc,[]),
(537943334,4,0x6a71,[]),
(537992486,4,0x2e7,[]),
(538451238,4,0x1cf1,[]),
(542121254,4,0x271,[]),
(605035814,4,0x271,[]),
(806362406,4,0x271,[]),
(2685410598,4,0x271,[])]
def chunk2105353_17 : List Item := [
(538465574,4,0x3bcf1,[]),
(538514726,4,0x1e7,[]),
(542643494,4,0x3cf1,[]),
(605558054,4,0x3cf1,[]),
(806884646,4,0x3bcf1,[]),
(2685932838,4,0x3bcf1,[]),
(538008614,4,0x3dce9,[]),
(538516518,4,0x31ce9,[]),
(542186534,4,0x3dce9,[]),
(605101094,4,0x3dce9,[]),
(806427686,4,0x3dce9,[]),
(2685475878,4,0x7cdce9,[]),
(538530854,4,0x169,[]),
(542708774,4,0x169,[]),
(605623334,4,0x169,[]),
(2685998118,4,0x169,[]),
(538516770,2,0x0,[]),
(537927092,1,0x0,[]),
(538449332,1,0x0,[]),
(537992372,1,0x0,[]),
(538514612,1,0x0,[]),
(538451252,1,0x0,[]),
(538516532,1,0x0,[]),
(537992612,1,0x0,[]),
(538514852,1,0x0,[]),
(538516772,1,0x78df,[]),
(545283366,4,0x14,[]),
(545332518,4,0x4e74,[]),
(545791270,4,0x3d4,[]),
(549461286,4,0x14,[]),
(612375846,4,0x14,[]),
(545805606,4,0x334,[]),
(545854758,4,0x79fd4,[]),
(549983526,4,0x14,[]),
(612898086,4,0x14,[]),
(814224678,4,0x1934,[]),
(2693272870,4,0xd4,[]),
(545348646,4,0x1934e74,[]),
(545856550,4,0xe7ca7d4,[]),
(549526566,4,0xd97ce74,[]),
(612441126,4,0x1e34e74,[]),
(813767718,4,0x1e34e74,[]),
(545870886,4,0xda5a534,[15577990182516205657]),
(550048806,4,0xa1969,[]),
(612963366,4,0x5a534,[]),
(545856802,2,0x0,[]),
(545267124,1,0x0,[]),
(545789364,1,0x0,[]),
(545332404,1,0x0,[]),
(545854644,1,0x0,[]),
(545791284,1,0x0,[]),
(545856564,1,0x39a,[]),
(545332644,1,0x0,[]),
(545854884,1,0x39a,[]),
(545856804,1,0x3c6,[])]
def chunk2105353_18 : List Item := [
(9492774,4,0x1d,[]),
(9541926,4,0x1d,[]),
(13670694,4,0x1d,[]),
(76585254,4,0x1d,[]),
(10015014,4,0x1d,[]),
(77107494,4,0x1d,[]),
(10066210,2,0x0,[]),
(9476532,1,0x0,[]),
(9998772,1,0x0,[]),
(10000692,1,0x0,[]),
(10066212,1,0x0,[]),
(537975078,4,0x271,[]),
(538024230,4,0x7,[]),
(538482982,4,0x68f1,[]),
(542152998,4,0x271,[]),
(605067558,4,0x271,[]),
(538497318,4,0x6b79d98f1,[]),
(542675238,4,0x1b498f1,[]),
(605589798,4,0x1ef18f1,[]),
(538040358,4,0x4e29,[]),
(538548262,4,0x9,[]),
(542218278,4,0xd4e29,[]),
(605132838,4,0x4e29,[]),
(538562598,4,0x5d69,[]),
(542740518,4,0x1969,[]),
(605655078,4,0x1969,[]),
(537958836,1,0x0,[]),
(538481076,1,0x0,[]),
(538024116,1,0x0,[]),
(538546356,1,0x0,[]),
(538482996,1,0x0,[]),
(538548276,1,0x0,[]),
(538024356,1,0x0,[]),
(538546596,1,0x0,[]),
(538548516,1,0x1a,[]),
(554719526,4,0x7a71,[]),
(558897446,4,0x271,[]),
(621812006,4,0x271,[]),
(555241766,4,0x3bcf1,[]),
(559419686,4,0x3bcf1,[]),
(622334246,4,0x3cf1,[]),
(554703284,1,0x0,[]),
(555225524,1,0x0,[]),
(555227444,1,0x0,[]),
(554768804,1,0x0,[]),
(555292964,1,0xcf8df,[]),
(676337958,4,0x271,[]),
(739252518,4,0x271,[]),
(672682278,4,0x3bcf1,[]),
(676860198,4,0x3cf1,[]),
(739774758,4,0x3cf1,[]),
(672143796,1,0x0,[]),
(672666036,1,0x0,[]),
(672667956,1,0x0,[]),
(672209316,1,0x0,[])]
def chunk2105353_19 : List Item := [
(672733476,1,0x33f,[]),
(1678776614,4,0x271,[]),
(1612206374,4,0x3bcf1,[]),
(1616384294,4,0x3cf1,[]),
(1679298854,4,0x3cf1,[]),
(1611667892,1,0x0,[]),
(1612190132,1,0x0,[]),
(1612192052,1,0x0,[]),
(1611733412,1,0x0,[]),
(1612257572,1,0x1f,[]),
(562581798,4,0x14,[]),
(566759718,4,0x14,[]),
(629674278,4,0x14,[]),
(562124838,4,0xc9a74,[]),
(629217318,4,0x1a74,[]),
(562043316,1,0x0,[]),
(562565556,1,0x0,[]),
(562108596,1,0x0,[]),
(562630836,1,0x0,[]),
(562567476,1,0x0,[]),
(562632756,1,0x0,[]),
(562108836,1,0x0,[]),
(562631076,1,0x0,[]),
(562632996,1,0x6,[]),
(1686638886,4,0x14,[]),
(1686181926,4,0x1a74,[]),
(1619007924,1,0x0,[]),
(1619530164,1,0x0,[]),
(1619073204,1,0x0,[]),
(1619532084,1,0x0,[]),
(1619597364,1,0x0,[]),
(1619597604,1,0x6,[]),
(538057620,1,0x5a5f,[]),
(538579860,1,0x37f,[]),
(538581780,1,0x0,[]),
(538123140,1,0x0,[]),
(538647300,1,0x0,[]),
(545919892,1,0x795855bce,[]),
(545462932,1,0xf6d5855bce,[]),
(545921812,1,0x0,[]),
(545987092,1,0x0,[]),
(545987332,1,0x0,[]),
(546839316,1,0x0,[]),
(546904596,1,0x0,[]),
(546902916,1,0x0,[]),
(546904836,1,0x0,[]),
(546937092,1,0x0,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def rows2105353 := chunk2105353_0 ++ chunk2105353_1 ++ chunk2105353_2 ++ chunk2105353_3 ++ chunk2105353_4 ++ chunk2105353_5 ++ chunk2105353_6 ++ chunk2105353_7 ++ chunk2105353_8 ++ chunk2105353_9 ++ chunk2105353_10 ++ chunk2105353_11 ++ chunk2105353_12 ++ chunk2105353_13 ++ chunk2105353_14 ++ chunk2105353_15 ++ chunk2105353_16 ++ chunk2105353_17 ++ chunk2105353_18 ++ chunk2105353_19
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_0 : chunk2105353_0.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_1 : chunk2105353_1.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_2 : chunk2105353_2.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_3 : chunk2105353_3.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_4 : chunk2105353_4.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_5 : chunk2105353_5.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_6 : chunk2105353_6.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_7 : chunk2105353_7.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_8 : chunk2105353_8.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_9 : chunk2105353_9.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_10 : chunk2105353_10.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_11 : chunk2105353_11.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_12 : chunk2105353_12.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_13 : chunk2105353_13.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_14 : chunk2105353_14.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_15 : chunk2105353_15.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_16 : chunk2105353_16.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_17 : chunk2105353_17.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_18 : chunk2105353_18.all (routeTest 2105353) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok2105353_19 : chunk2105353_19.all (routeTest 2105353) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
private theorem joinRows2105353 {l r : List Item}
    (a : l.all (routeTest 2105353)) (b : r.all (routeTest 2105353)) :
    (l ++ r).all (routeTest 2105353) := by
  rw [List.all_append, a, b]
  rfl

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem pass2105353 : rows2105353.all (routeTest 2105353) :=
  (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 ok2105353_0 ok2105353_1) ok2105353_2) ok2105353_3) ok2105353_4) ok2105353_5) ok2105353_6) ok2105353_7) ok2105353_8) ok2105353_9) ok2105353_10) ok2105353_11) ok2105353_12) ok2105353_13) ok2105353_14) ok2105353_15) ok2105353_16) ok2105353_17) ok2105353_18) ok2105353_19)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
-- Back references and literal blocks reconstruct a packed word.
-- None of the coverage proofs depend on trusting the compressor.
def inflate25 : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k+1, code, x =>
    let n := (code % 256)+1
    let b := 8*n
    let start := code >>> 9
    let back := code.testBit 8
    let source := if back then x >>> (8*(start%65536)) else start
    let rest := start >>> (if back then 16 else b)
    inflate25 k rest ((x <<< b) ||| (source % (1 <<< b)))

def bytes25 : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => (x%256) :: bytes25 n (x >>> 8)

def refs25 (size blocks data : Nat) := bytes25 size (inflate25 blocks data 0)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
def Segment (ids ts : List Nat) (l : List (List N)) (refs : List Nat) : Prop :=
  l.length = refs.length ∧ (l.zip refs).all (fun a => rowM ids ts a.1 a.2)
instance (ids ts : List Nat) (l : List (List N)) (refs : List Nat) : Decidable (Segment ids ts l refs) := by
  unfold Segment; infer_instance
def grid (l r : List (List N)) := l.flatMap (fun a => r.map (a ++ ·))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem together {ids ts : List Nat} {l k rhs : List (List N)} {r s : List Nat}
    (a : Segment ids ts (grid l rhs) r) (b : Segment ids ts (grid k rhs) s) :
    Segment ids ts (grid (l ++ k) rhs) (r ++ s) := by
  unfold Segment grid at *
  rw [List.flatMap_append,List.length_append,List.length_append,List.zip_append a.1,List.all_append,a.1,b.1,a.2,b.2]
  exact ⟨rfl,rfl⟩
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25.D2105353
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def iso2105353 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1530900852477531365737186836795318132733217603450245376, 1387233643014898192800282554312399730683396617917747235, 1387233643014538503361597230791071852725678157583552547, 901048960338315929977707937512106566115082261916423277, 901048960338181046438200941191608611880937839291143053, 517936401770334963642802321500783152761643739605128309, 517936401770200080103295325180285198527499316979848085]
def leftIds := rows2105353.map Prod.fst
def rightK : List (List N) := [[1, 2, 4, 7, 8], [1, 2, 4, 7, 11], [1, 2, 4, 7, 14], [1, 2, 4, 7, 16], [1, 2, 4, 7, 19], [1, 2, 4, 7, 22], [1, 2, 4, 7, 25], [1, 2, 4, 7, 26], [1, 2, 4, 7, 28], [1, 2, 4, 7, 31], [1, 2, 4, 8, 11], [1, 2, 4, 8, 19], [1, 2, 4, 11, 14], [1, 2, 4, 11, 16], [1, 2, 4, 11, 19], [1, 2, 4, 11, 22], [1, 2, 4, 11, 25], [1, 2, 4, 11, 26], [1, 2, 4, 11, 28], [1, 2, 4, 11, 31], [1, 2, 4, 14, 19], [1, 2, 4, 16, 19], [1, 2, 4, 19, 22], [1, 2, 4, 19, 25], [1, 2, 4, 19, 26], [1, 2, 4, 19, 28], [1, 2, 4, 19, 31], [1, 2, 7, 8, 11], [1, 2, 7, 8, 14], [1, 2, 7, 8, 16], [1, 2, 7, 8, 19], [1, 2, 7, 8, 22], [1, 2, 7, 8, 25], [1, 2, 7, 8, 26], [1, 2, 7, 8, 28], [1, 2, 7, 8, 31], [1, 2, 7, 11, 16], [1, 2, 7, 14, 16], [1, 2, 7, 16, 19], [1, 2, 7, 16, 22], [1, 2, 7, 16, 25], [1, 2, 7, 16, 26], [1, 2, 7, 16, 28], [1, 2, 7, 16, 31], [1, 2, 8, 11, 14], [1, 2, 8, 11, 16], [1, 2, 8, 11, 19], [1, 2, 8, 11, 22], [1, 2, 8, 11, 25], [1, 2, 8, 11, 26], [1, 2, 8, 11, 28], [1, 2, 8, 11, 31], [1, 2, 8, 14, 19], [1, 2, 8, 16, 19], [1, 2, 8, 19, 22], [1, 2, 8, 19, 25], [1, 2, 8, 19, 26], [1, 2, 8, 19, 28], [1, 2, 8, 19, 31], [1, 2, 11, 14, 16], [1, 2, 11, 16, 19], [1, 2, 11, 16, 22], [1, 2, 11, 16, 25], [1, 2, 11, 16, 26], [1, 2, 11, 16, 28], [1, 2, 11, 16, 31], [1, 2, 14, 16, 19], [1, 2, 16, 19, 22], [1, 2, 16, 19, 25], [1, 2, 16, 19, 26], [1, 2, 16, 19, 28], [1, 2, 16, 19, 31], [1, 4, 7, 8, 11], [1, 4, 7, 8, 19], [1, 4, 7, 11, 16], [1, 4, 7, 16, 19], [1, 4, 8, 11, 19], [1, 4, 11, 16, 19], [1, 7, 8, 11, 16], [1, 7, 8, 16, 19], [1, 8, 11, 16, 19], [2, 4, 7, 8, 11], [2, 4, 7, 8, 19], [2, 4, 7, 11, 16], [2, 4, 7, 16, 19], [2, 4, 8, 11, 19], [2, 4, 11, 16, 19], [2, 7, 8, 11, 16], [2, 7, 8, 16, 19], [2, 8, 11, 16, 19]]
def leftK0 : List (List N) := [[5, 6, 9, 17, 29], [5, 6, 9, 20, 29]]
def leftK1 : List (List N) := [[5, 6, 9, 23, 29], [5, 6, 12, 17, 29]]
def leftK2 : List (List N) := [[5, 6, 12, 20, 29], [5, 6, 12, 23, 29]]
def leftK3 : List (List N) := [[5, 6, 15, 17, 29], [5, 6, 15, 20, 29]]
def leftK4 : List (List N) := [[5, 6, 15, 23, 29], [5, 9, 10, 17, 29]]
def leftK5 : List (List N) := [[5, 9, 10, 20, 29], [5, 9, 10, 23, 29]]
def leftK6 : List (List N) := [[5, 9, 12, 17, 20], [5, 9, 12, 17, 23]]
def leftK7 : List (List N) := [[5, 9, 12, 17, 29], [5, 9, 12, 20, 23]]
def leftK8 : List (List N) := [[5, 9, 12, 20, 29], [5, 9, 12, 23, 29]]
def leftK9 : List (List N) := [[5, 9, 15, 17, 20], [5, 9, 15, 17, 23]]
def leftK10 : List (List N) := [[5, 9, 15, 17, 29], [5, 9, 15, 20, 23]]
def leftK11 : List (List N) := [[5, 9, 15, 20, 29], [5, 9, 15, 23, 29]]
def leftK12 : List (List N) := [[5, 9, 17, 18, 29], [5, 9, 17, 20, 29]]
def leftK13 : List (List N) := [[5, 9, 17, 23, 29], [5, 9, 17, 24, 29]]
def leftK14 : List (List N) := [[5, 9, 17, 27, 29], [5, 9, 17, 29, 30]]
def leftK15 : List (List N) := [[5, 9, 18, 20, 29], [5, 9, 18, 23, 29]]
def leftK16 : List (List N) := [[5, 9, 20, 23, 29], [5, 9, 20, 24, 29]]
def leftK17 : List (List N) := [[5, 9, 20, 27, 29], [5, 9, 20, 29, 30]]
def leftK18 : List (List N) := [[5, 9, 23, 24, 29], [5, 9, 23, 27, 29]]
def leftK19 : List (List N) := [[5, 9, 23, 29, 30], [5, 10, 12, 17, 29]]
def leftK20 : List (List N) := [[5, 10, 12, 20, 29], [5, 10, 12, 23, 29]]
def leftK21 : List (List N) := [[5, 10, 15, 17, 29], [5, 10, 15, 20, 29]]
def leftK22 : List (List N) := [[5, 10, 15, 23, 29], [5, 12, 15, 17, 20]]
def leftK23 : List (List N) := [[5, 12, 15, 17, 23], [5, 12, 15, 17, 29]]
def leftK24 : List (List N) := [[5, 12, 15, 20, 23], [5, 12, 15, 20, 29]]
def leftK25 : List (List N) := [[5, 12, 15, 23, 29], [5, 12, 17, 18, 29]]
def leftK26 : List (List N) := [[5, 12, 17, 20, 29], [5, 12, 17, 23, 29]]
def leftK27 : List (List N) := [[5, 12, 17, 24, 29], [5, 12, 17, 27, 29]]
def leftK28 : List (List N) := [[5, 12, 17, 29, 30], [5, 12, 18, 20, 29]]
def leftK29 : List (List N) := [[5, 12, 18, 23, 29], [5, 12, 20, 23, 29]]
def leftK30 : List (List N) := [[5, 12, 20, 24, 29], [5, 12, 20, 27, 29]]
def leftK31 : List (List N) := [[5, 12, 20, 29, 30], [5, 12, 23, 24, 29]]
def leftK32 : List (List N) := [[5, 12, 23, 27, 29], [5, 12, 23, 29, 30]]
def leftK33 : List (List N) := [[5, 15, 17, 18, 29], [5, 15, 17, 20, 29]]
def leftK34 : List (List N) := [[5, 15, 17, 23, 29], [5, 15, 17, 24, 29]]
def leftK35 : List (List N) := [[5, 15, 17, 27, 29], [5, 15, 17, 29, 30]]
def leftK36 : List (List N) := [[5, 15, 18, 20, 29], [5, 15, 18, 23, 29]]
def leftK37 : List (List N) := [[5, 15, 20, 23, 29], [5, 15, 20, 24, 29]]
def leftK38 : List (List N) := [[5, 15, 20, 27, 29], [5, 15, 20, 29, 30]]
def leftK39 : List (List N) := [[5, 15, 23, 24, 29], [5, 15, 23, 27, 29]]
def leftK40 : List (List N) := [[5, 15, 23, 29, 30], [9, 12, 17, 20, 29]]
def leftK41 : List (List N) := [[9, 12, 17, 23, 29], [9, 12, 20, 23, 29]]
def leftK42 : List (List N) := [[9, 15, 17, 20, 29], [9, 15, 17, 23, 29]]
def leftK43 : List (List N) := [[9, 15, 20, 23, 29], [12, 15, 17, 20, 29]]
def leftK44 : List (List N) := [[12, 15, 17, 23, 29], [12, 15, 20, 23, 29]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK : pool 2105353 false 5 = (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33 ++ leftK34 ++ leftK35 ++ leftK36 ++ leftK37 ++ leftK38 ++ leftK39 ++ leftK40 ++ leftK41 ++ leftK42 ++ leftK43 ++ leftK44) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK : pool 2105353 true 5 = rightK := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem groupOK : iso2105353.all (fun t => decide (Rule 2105353 t)) := by decide +kernel
def clues0 := refs25 180 19 0x16c10000402003f050000000101801d4100400004304000003010101010102010101010302030000000301000200000000020000030303030303030202020202020302021680004200c08040004040a00030604000000c6018000001100000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0 : Segment leftIds iso2105353 (grid leftK0 rightK) clues0 := by decide +kernel
def clues1 := refs25 180 18 0x60a0c0000018402000000240000113000084800041008080808080800030505000000c801c000001080000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1 : Segment leftIds iso2105353 (grid leftK1 rightK) clues1 := by decide +kernel
def clues2 := refs25 180 34 0x2e0a0800001f8402000002a0a0a000009838300000420c02020e02000582000041400000200270401000000410000004040404040c000108000100010001010300094141000007b04001784000000028000014000608060606060c04001782000f41400000000100800150600048281818183818181400021000060600000600000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2 : Segment leftIds iso2105353 (grid leftK2 rightK) clues2 := by decide +kernel
def clues3 := refs25 180 23 0xc141c0000030f05000000464000226000109000082010101018181818181c002e0a04000001828080808082010009e0a00150500018301010103010101010101010382c002e1002000001828080808280c00021002040402020202020408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3 : Segment leftIds iso2105353 (grid leftK3 rightK) clues3 := by decide +kernel
def clues4 := refs25 180 30 0x2e0a0404040c03002b8282000002e0a0a00000b8283010180800220c0404040606060e060008828002c1c00ce080606060606060500008400010181018101810181024007a160041060500000001800dc10005e0c04040e04040404060017820200000460a0800000e82010000028000010101030102800021000040400000004000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4 : Segment leftIds iso2105353 (grid leftK4 rightK) clues4 := by decide +kernel
def clues5 := refs25 180 34 0xa0e0c08010018838012c1c005e0c0029060700000ac1800020c080000078283000000608000a0100008480004100000000000080025070400000fc1c007e0a040a01000684800ac18001e0c00030504000003c1418000003040207008000424000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5 : Segment leftIds iso2105353 (grid leftK5 rightK) clues5 := by decide +kernel
def clues6 := refs25 180 26 0xca0a020000000c080008070055820010c14041402008904010107010101010600000605002842404000061040100000041400000404041404040e0001080000000001000100010104801ec1000001c10060037040018828183018183018181818180028002834005a0a0000000008000000000e09000c8203800002018181838181818000028181800184400120800060600000600000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6 : Segment leftIds iso2105353 (grid leftK6 rightK) clues6 := by decide +kernel
def clues7 := refs25 180 21 0x1f040026998000414013e140a0a010055838004c1818100010001c14001810003f0704000013c141400002f06001483000000000380000381c00020c00000000080400088380030000028302020000000282c000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7 : Segment leftIds iso2105353 (grid leftK7 rightK) clues7 := by decide +kernel
def clues8 := refs25 180 25 0xa109002083000cc10013e14002b05003d8e0280001520a0a0000528380184181018100010001c140018120041060600050005000500000404800bc1800001c001c0018180e003f0400008302000004a0a0c00000c8203830282038302020000000382c000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8 : Segment leftIds iso2105353 (grid leftK8 rightK) clues8 := by decide +kernel
def clues9 := refs25 180 26 0x808080400170501060080214100804140414040404041004101600170400068301010380801461004040202080202040700078280014101404041804080007050102020101010101038015c1408080c140c140c0c0c08100810080808080c08181008182c003105060000044180808081c060011050004840181818381818101010302400021004060406040604060408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9 : Segment leftIds iso2105353 (grid leftK9 rightK) clues9 := by decide +kernel
def clues10 := refs25 180 23 0x101010100c00b25a000f05004988038303808014e0e001306040206020705020603800fc1c007e0a0a040a020015840300000560c0e000009820000c14003a0c0c0000098201010102038302030101010382c000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10 : Segment leftIds iso2105353 (grid leftK10 rightK) clues10 := by decide +kernel
def clues11 := refs25 180 31 0x27c28100000a3080500002ac10180000a10907000020c6000a20800a9050500002941c00c20c080c08040c040e0a040c09002182800fc1414081404002b080600000ac181c0000130400018282000004a0a0c00000c8203830282038302030101010382c000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11 : Segment leftIds iso2105353 (grid leftK11 rightK) clues11 := by decide +kernel
def clues12 := refs25 180 27 0x18080818081000e60800e11000018201838181818181818183024007a0a08000016820180818181838181801421206000000840082008181808080808180828002a0c0e00001f838200000860a005706010101010701010701010101060101060780004181000001d0500078280808080828282020080808282c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12 : Segment leftIds iso2105353 (grid leftK12 rightK) clues12 := by decide +kernel
def clues13 := refs25 180 20 0x1a838382804010e0c0a060a060606060806080015840300000220c0e000009820000c1400360c0c0000088201818181838303830181818382c0002080000000e02020e020e020c0c00000c000e00000c020a020a020a020008000800000a0008080c080008020e0a000c08060606060633000282008000000200008001c00020a000200020002020000000e0c0a080a0a08080202020a020217
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13 : Segment leftIds iso2105353 (grid leftK13 rightK) clues13 := by decide +kernel
def clues14 := refs25 180 6 0xc140c140c140c08100810080814081010181008180c1c1408181034009310020202010004414001e0a000604020002020000000e0c0a080a0a08080602020a02020402020a0206040600000806020004000008000400000e06060e060e060c0c04040c040e04040c020a020a020a020008000800000a0008080c0800080a0e0a080c08040604060406040604040e0c0a080e0c0e0c0606060e06060404040c04060478
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14 : Segment leftIds iso2105353 (grid leftK14 rightK) clues14 := by decide +kernel
def clues15 := refs25 180 20 0x70000070007000606060006000700000600050005000500000400040000050004040604040405070504060415800141000720c002505060000064101c181410141810100000001416000104060406060707050606040000000000070001c101c08081c081c081818080818081c0808180814081408140810100810083800130400018282000004a0a0c00000c8203830282038302030101010382c000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15 : Segment leftIds iso2105353 (grid leftK15 rightK) clues15 := by decide +kernel
def clues16 := refs25 180 21 0xa1090003820026c3010000800001c1c081c081c081818180818081c0808280035050400000bc1008080818080800ab0402000027c281c001c001c001818180018001c181818141400140014001010001000101400101018101010141c141018100008080000000862003f0400008302000004a0a0c00000c8203830282028302020000000282c000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16 : Segment leftIds iso2105353 (grid leftK16 rightK) clues16 := by decide +kernel
def clues17 := refs25 180 16 0x4b87000202000200014013a16000c0c0c0004002c9680184181c001c1c1c1c1818181818181c181818141400141414141010001010101410101018101010141c14101852003f0400008302000004a0a0c00000c8203830282028302020000000282c000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17 : Segment leftIds iso2105353 (grid leftK17 rightK) clues17 := by decide +kernel
def clues18 := refs25 180 20 0x4b870200001520a0a00005582030000142120e00002e9580184181c1c081c081c081818180818081c1808181414081408140810100810081014101010181018181c1c1418185400130400018282000004a0a0c00000c8203830282038302030101010382c000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18 : Segment leftIds iso2105353 (grid leftK18 rightK) clues18 := by decide +kernel
def clues19 := refs25 180 18 0x1c1c081c1c1c1c1818180818181c1818181414081414141410101010101014101010181018181c1c1418181056001304001c83000941418000019040706050407060406020202070580004101c041c041c041818040418041c04041804140414041404041004100404140410101c141414141c1410181008080808085e000f0404000000c14041c02000105000c8203830282028283820080808282c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19 : Segment leftIds iso2105353 (grid leftK19 rightK) clues19 := by decide +kernel
def clues20 := refs25 180 19 0x2ac10181010101408008f120600002643400020c009b05000082800641014141010001400140e00a109002b8200038383838383838303030303030383830302828282828282820202020202028202020382020203838282030ac000a08080000000c0805001282838302820383020203828003800003000003044000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20 : Segment leftIds iso2105353 (grid leftK20 rightK) clues20 := by decide +kernel
def clues21 := refs25 180 19 0x2ac101c0c1c0c18180c0c180c1c0c0c1814140c140c140c0c100c100c0c140c10101c141c1c1c46000b0606000000c1400460c0a00000c8203830282038283830181818382c0002080c0a0c0c0a0e0a0c0c0806060606060e000282038383838383838303030303030383030302828282828282820202020207000220a0c040404040804080404040c080c000c8203830282028302030382810282c000208040404040404
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21 : Segment leftIds iso2105353 (grid leftK21 rightK) clues21 := by decide +kernel
def clues22 := refs25 180 24 0x707070707070706060606060607060606050505050505050404040404040504040406040606070705060604158004c1000060a002306060000064101c1814101c181c181c08081c16000104010107050105010705010604020202020208000d414100000430505000008c1418040418060015040005830080808200c004e08000105000c8203808080828283820080808282c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22 : Segment leftIds iso2105353 (grid leftK22 rightK) clues22 := by decide +kernel
def clues23 := refs25 180 23 0x3828183818382818302024010e0c08060100218281818280800260c0c00000a820002c180c1802000f050002820004c1401220806060a060e0a0e0c07000082038282828283828203020181818181838000e080e060e060e060c0c0c060c060e06060c0a0a020a020a0208080208021b001f8202000007e08020606020202020602020e0c0a080a0a0e080602020a02020202020a0206020606060e0623
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece23 : Segment leftIds iso2105353 (grid leftK23 rightK) clues23 := by decide +kernel
def clues24 := refs25 180 8 0x2c968100001520a020a02020c0a020a0206040e08000806021000508480038200020002800302000200000000038383838383838303030303030383030302828282828282820202020202028202020302020202838282030200018100800080800000114000608000000000000000000080e0c0a080a0a08080e0a000a00000c18
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece24 : Segment leftIds iso2105353 (grid leftK24 rightK) clues24 := by decide +kernel
def clues25 := refs25 180 17 0x404040404040404040c0e0c0a080e0c0e0c0e0a040e04040c0a040c040e040e08040e0404040c08040c040404040e0e0e0e0e0e0e0c0c0c0c0c0c0e0c0c0c0a0a0a0a0a0a0a0808080808080a0808080c080c0c0e0e0a0c0c08590009838080838280c006a0a003f0d010600800441800160c080000018283800001e0a0001050105008000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece25 : Segment leftIds iso2105353 (grid leftK25 rightK) clues25 := by decide +kernel
def clues26 := refs25 180 26 0x4041c140414041c140418101600350504000010c141400002305070101070107010106010106058012c1000060a020e0100008280064101c18141014141c100404041416000104040705030703070503060401010101010780164101c0c1c0c0c180c0c180c0c0c0c180c140c140c140c0c100c1030000b0604000000c1400460c0a00000c8203830282038283820181818382c000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece26 : Segment leftIds iso2105353 (grid leftK26 rightK) clues26 := by decide +kernel
def clues27 := refs25 180 20 0x4e8580800014610020000558200800014a0e0200002a978015c101c041c1c1c1c1818180418041c1c181814140414141404101004100414141010101c141414141c14101852000f0404000000c14041c02000105000c8203830282028283820080808282c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece27 : Segment leftIds iso2105353 (grid leftK27 rightK) clues27 := by decide +kernel
def clues28 := refs25 180 24 0x49880080001520a02000052838080001421200ad0a07000024c401c00009d0b002b820203828282828382820302400e2080e0e0e0e0e0e0e0c0c0c0c0c0c0e0e0c0c0a0a0a0a0a0a0a080808081b0001828000410041002000105000c8203830282028282020080808282c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece28 : Segment leftIds iso2105353 (grid leftK28 rightK) clues28 := by decide +kernel
def clues29 := refs25 180 17 0xab040407070701802ac101000007b1c00258201818183020181400460c0e0c0a080e0a0e080e0a060e0606060a060a110000820203828282828382820302018181818183c00e20808020e0e0e0e0e0e0e0c0c0c0c0c0c0e0e0c0c0a0a0a0a0a0a0a080808081d0002820083820082008080830200006080202020202020202020a0e0c0a080a0a08080e0a020a02020c18
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece29 : Segment leftIds iso2105353 (grid leftK29 rightK) clues29 := by decide +kernel
def clues30 := refs25 180 6 0xba56000000448a8080001122a000200020002020000080e0c0a080a0a08080e0a020a0a020c0a020a020e020e080008000a000c080008000c08080e0e0e0e0e0e0e0c0c0c0c0c0c0e0c0c0c0a0a0a0a0a0a0a0808080808080a0808080c0808080a0e0a080c0859
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece30 : Segment leftIds iso2105353 (grid leftK30 rightK) clues30 := by decide +kernel
def clues31 := refs25 180 14 0x156080c0808080a0400478903000011e24000000518400828282830280828083808280156080a00005383030303030303838303028282828282828202020202020282020203820202038382820302000080008000808a8006208000000000000000000080e0c0a080e0a08080e0a0e0e0e0e0c0a000a0a0e000e080008000a000c080808080c08080e0e0e30
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece31 : Segment leftIds iso2105353 (grid leftK31 rightK) clues31 := by decide +kernel
def clues32 := refs25 180 12 0x5482838380400ba56060c060e0c0e08060e060a060b00518403038040156080606060606060606060e09002d8203030303030383830302828282828282820202020202028202020382020203878006208000606000006000000080e0c0a080e0a08080e0a0e0e0e0e0c0a000a0a0e0c0e0800080e0a080c080808080c08080e0e0e30
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece32 : Segment leftIds iso2105353 (grid leftK32 rightK) clues32 := by decide +kernel
def clues33 := refs25 180 30 0x6a0e0e0a01004383000fc1c1400000f08000f8601830040006160a00000182018380400021200010404070501050107050106040303030303078010c101404140414040410041012000505060000044101c041c04000b0606000000c14041c02000105000c8203830282028283830080808282c000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece33 : Segment leftIds iso2105353 (grid leftK33 rightK) clues33 := by decide +kernel
def clues34 := refs25 180 17 0xe0a060e060e0a060c0809004383018182818281828181820182800260c0c000008830015cb81c0c1c1c1c0c1818180c180c1c1c181814140c1414141410100c100c14141010101c141c1c1c1c1418181054000f0406000000c1400460c0a00000c8203830282038283830181818382c000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece34 : Segment leftIds iso2105353 (grid leftK34 rightK) clues34 := by decide +kernel
def clues35 := refs25 180 16 0x50848001c100c1c1c0c1814140c1414140c10100c100c2000ab040307030100144c41c0c1c1c1c1c1818180c18181c1c18181414141414141410100c101014141010101c141c1c1c1c1418181054000f0406000000c1400460c0a00000c8203830282038283830181818382c000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece35 : Segment leftIds iso2105353 (grid leftK35 rightK) clues35 := by decide +kernel
def clues36 := refs25 180 21 0xab04000d820023c481800009b0c001f820280808083808083808080830200830380032080e0c0a080a0a0e0c0e0a020a0b000082038283838383828303020080808080838000a080e0e0e0e0e0e0e0c0c0c0c0c0c0e0e0c0c0a0a0a0a0a0a0a08080808081c0009820002c1400460c0c00000c8203830282038303830181818382c000208060606060604
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece36 : Segment leftIds iso2105353 (grid leftK36 rightK) clues36 := by decide +kernel
def clues37 := refs25 180 11 0x2ac101c141c1c1c08008f12070000264341c141818100c0c0c0c0c0c0c0c0c1c1c1814101c181c181c140c1c0c0c18140c180c0c0c1c100c1c0c0c0c18100c180c180c0c64001b0400028202828202020202018009e080202020202020202020a0e0c0a080a0a080c0e0a0a0a0a0a0c0a020a020e020e080208020a080c080c0c0c0c080c0e0e0e0e0e0e0e0c0c0c0c0c0c0e0c0c0c3e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece37 : Segment leftIds iso2105353 (grid leftK37 rightK) clues37 := by decide +kernel
def clues38 := refs25 180 13 0xa90506060080174ac0818081c081c10081c1c14081600a308060700802ac101c14181810080808080808080808181c001b0400028202828202020202018009e080204040202020202040a0e0c0a080a0a080c0e0a0a0a0a0a0c0a020a0a0e0c0e0802080e0a080c080c0c0c0c080c0e0e0e0e0e0e0e0c0c0c0c0c0c0e0c0c0c3e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece38 : Segment leftIds iso2105353 (grid leftK38 rightK) clues38 := by decide +kernel
def clues39 := refs25 180 6 0xba560c0000448a8380001122a0406040604060406040c0e0c0a080e0c0e0c0e0a060e06060c0a040c040e040e08060e060a060c08040c040c08040e0e0e0e0e0e0e0c0c0c0c0c0c0e0c0c0c0a0a0a0a0a0a0a0808080808080a0808080c080c0c0e0e0a0c0c0859
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece39 : Segment leftIds iso2105353 (grid leftK39 rightK) clues39 := by decide +kernel
def clues40 := refs25 180 9 0xc0c0e0e0a0c0c0807003691810181018101810181030383028203830383038281838383830281030103810382018381828183020103030302030b400b608080a01001f8282828282020202020202824008608000200020002020000080e0c0a080a0a08080e0a0a0a0a0a0c0a0a0a0a0e0c0e0808080e0a080c080808080c08080e0e0e0e0e0e0e0c0c0c0c0c0c0e0c0c3d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece40 : Segment leftIds iso2105353 (grid leftK40 rightK) clues40 := by decide +kernel
def clues41 := refs25 180 16 0x2d820016410011e240e00003a8f82828280800e2080e0a08080e0a05005482800181800003800001c00b608080a01001f82828282020202020202820009e0800000c00000a0c0808080e0c0a080a0c08080e0a0a0a0a0a0c0a0c0c0a0e0c0e0808080e0a080c080808080c08080e0e0e0e0e0e0e0c0c0c0c0c0c0e0c0c0c3e
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece41 : Segment leftIds iso2105353 (grid leftK41 rightK) clues41 := by decide +kernel
def clues42 := refs25 180 12 0x5060604018019414000a08006527070607040404028017c10009e080e0e0a0c0c0802040402020a02020c0a0e0c0a080a0a080c0e18002582030303030303830303028282828282828202020202020282020600062080406040604060406040c0e0c0a080e0c0e0c0e0a0e0e0e0e0c0a0c0c0a0e0c0e080e0e0e0a080c080c0c0c0c080c0e0e0e30
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece42 : Segment leftIds iso2105353 (grid leftK42 rightK) clues42 := by decide +kernel
def clues43 := refs25 180 21 0xc0c0e0e0a0c0c0807007a82020280401321a0c00004c86830303030203014008e0808080100558202830300800e2080e0a010004820101010102038302030303830283000b608007304000282028282820202020201c008608020e0202020a0a0e080a0e0c0a080a0a0e080e0a0a0a0a0a0c0a0a0a0a0e0c0e080e0e0e0a080c080808080c08080e0e0e0e0e0e0e0c0c0c0c0c0c0e0e0c3d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece43 : Segment leftIds iso2105353 (grid leftK43 rightK) clues43 := by decide +kernel
def clues44 := refs25 180 24 0x506060401801cc10026a0a00990d070000264341818181810180a004704070700802941c00e2080a00000482018181828183828383038383028203400b608080a01001f828202020280c00ea080a0000218203828282828283028282828383038202020382820302020202030202038383838383838303030303030383030ac00060e000e0c0a080a0a08080809
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece44 : Segment leftIds iso2105353 (grid leftK44 rightK) clues44 := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem gridOK : certified 2105353 4 leftIds iso2105353 (clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22 ++ clues23 ++ clues24 ++ clues25 ++ clues26 ++ clues27 ++ clues28 ++ clues29 ++ clues30 ++ clues31 ++ clues32 ++ clues33 ++ clues34 ++ clues35 ++ clues36 ++ clues37 ++ clues38 ++ clues39 ++ clues40 ++ clues41 ++ clues42 ++ clues43 ++ clues44) := by
  refine ⟨groupOK,?_⟩
  have eq : menu 2105353 4 = grid (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33 ++ leftK34 ++ leftK35 ++ leftK36 ++ leftK37 ++ leftK38 ++ leftK39 ++ leftK40 ++ leftK41 ++ leftK42 ++ leftK43 ++ leftK44) rightK := by
    rw [menu,if_neg (by decide),if_neg (by decide),if_neg (by decide),options,leftOK,rightOK]
    rfl
  rw [eq]
  exact (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22) piece23) piece24) piece25) piece26) piece27) piece28) piece29) piece30) piece31) piece32) piece33) piece34) piece35) piece36) piece37) piece38) piece39) piece40) piece41) piece42) piece43) piece44)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem route2105353 : RoutedChart 2105353 4 :=
  completeChart _ _ _ _ _ (by decide) pass2105353 gridOK
end Q6TwoAxis.Mid25.D2105353
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
def chunk268443657_0 : List Item := [
(537924086,9,0xb,[]),
(537925878,8,0x18,[]),
(537940214,8,0x18,[]),
(537989366,8,0x169,[]),
(538448118,8,0x18,[]),
(540020982,8,0x18,[]),
(542118134,8,0x18,[]),
(571478262,8,0x18,[]),
(605032694,8,0x18,[]),
(2685407478,8,0x18,[]),
(537926006,7,0xf7eef,[]),
(538448246,7,0xf,[]),
(537942134,7,0xc6117,[]),
(537991286,7,0x610f,[]),
(538450038,7,0x610f,[]),
(540022902,7,0x610f,[]),
(542120054,7,0x610f,[]),
(571480182,7,0x610f,[]),
(605034614,7,0x610f,[]),
(2685409398,7,0xc230f,[]),
(538464374,7,0xf,[]),
(538513526,7,0xf,[]),
(540545142,7,0xf,[]),
(542642294,7,0xf,[]),
(572002422,7,0xf,[]),
(605556854,7,0xf,[]),
(2685931638,7,0x30f,[]),
(537926118,4,0x358,[]),
(537940454,4,0x5ef58,[]),
(537989606,4,0x0,[]),
(538448358,4,0xf,[]),
(540021222,4,0x5ef58,[]),
(542118374,4,0x5ef58,[]),
(571478502,4,0x9cb58,[]),
(605032934,4,0x7bd78,[]),
(2685407718,4,0x9cb58,[]),
(537991398,4,0x358,[]),
(538005734,4,0x169,[]),
(538513638,4,0x0,[]),
(540086502,4,0x169,[]),
(542183654,4,0x169,[]),
(571543782,4,0x169,[]),
(605098214,4,0x169,[]),
(2685472998,4,0x169,[]),
(537942374,4,0x9cb58,[]),
(537991526,4,0x0,[]),
(538450278,4,0x3ef,[]),
(540023142,4,0x4b58,[]),
(542120294,4,0x9ef58,[]),
(571480422,4,0x9cb58,[]),
(605034854,4,0x3ef8de78,[]),
(2685409638,4,0x9cb58,[]),
(538464614,4,0x5ef58,[]),
(538513766,4,0x0,[]),
(540545382,4,0x5ef58,[])]
def chunk268443657_1 : List Item := [
(542642534,4,0x5ef58,[]),
(572002662,4,0x4b58,[]),
(605557094,4,0x7bd78,[]),
(2685931878,4,0x5a758,[]),
(538007654,4,0x358,[]),
(538515558,4,0xf,[]),
(540088422,4,0x358,[]),
(542185574,4,0x358,[]),
(571545702,4,0x2b58,[]),
(605100134,4,0x7ce9,[]),
(2685474918,4,0x358,[]),
(538529894,4,0x169,[]),
(540610662,4,0x169,[]),
(542707814,4,0x169,[]),
(572067942,4,0x169,[]),
(605622374,4,0x169,[]),
(2685997158,4,0x169,[]),
(537926130,2,0x0,[]),
(538448370,2,0x0,[]),
(537991410,2,0x0,[]),
(538513650,2,0x0,[]),
(538450290,2,0x0,[]),
(538515570,2,0x0,[]),
(537991650,2,0x0,[]),
(538513890,2,0x0,[]),
(538515810,2,0x34f,[]),
(537926132,1,0x0,[]),
(538448372,1,0x0,[]),
(537991412,1,0x0,[]),
(538513652,1,0x0,[]),
(538450292,1,0x1a,[]),
(538515572,1,0x0,[]),
(537991652,1,0x0,[]),
(538513892,1,0x0,[]),
(538515812,1,0x1f,[]),
(553652726,9,0xb,[]),
(553654518,8,0x272b5289,[]),
(553668854,8,0x169,[]),
(553718006,8,0x9,[]),
(554176758,8,0x6969,[]),
(557846774,8,0x169,[]),
(587206902,8,0x169,[]),
(620761334,8,0x169,[]),
(2701136118,8,0x169,[]),
(553654646,7,0xf7eef,[]),
(554176886,7,0xf,[]),
(553670774,7,0x351b5117,[]),
(553719926,7,0xda2ef,[]),
(554178678,7,0xb510f,[]),
(555751542,7,0x490f,[]),
(557848694,7,0x450f,[]),
(587208822,7,0x2d4a22ef,[]),
(620763254,7,0x236a22ef,[]),
(2701138038,7,0x11a232f,[]),
(554193014,7,0x34f,[])]
def chunk268443657_2 : List Item := [
(554242166,7,0xf,[]),
(556273782,7,0xf,[]),
(558370934,7,0xf,[]),
(587731062,7,0xf,[]),
(621285494,7,0xf,[]),
(2701660278,7,0xf,[]),
(553654758,4,0x14,[]),
(553669094,4,0x5e54,[]),
(553718246,4,0x0,[]),
(554176998,4,0x14,[]),
(555749862,4,0x14,[]),
(557847014,4,0x234,[]),
(587207142,4,0x14,[]),
(620761574,4,0x14,[]),
(2701136358,4,0x4e54,[]),
(553720038,4,0x2d4,[]),
(553734374,4,0x5a6f4,[]),
(554242278,4,0x14,[]),
(555815142,4,0x169,[]),
(557912294,4,0x169,[]),
(587272422,4,0x2d4,[]),
(620826854,4,0x2d34,[]),
(2701201638,4,0x5a554,[]),
(553671014,4,0x2f4,[]),
(553720166,4,0x0,[]),
(554178918,4,0x14,[]),
(555751782,4,0x14,[]),
(557848934,4,0x234,[]),
(620763494,4,0x14,[]),
(2701138278,4,0x4e54,[]),
(554193254,4,0x2f4,[]),
(554242406,4,0x0,[]),
(556274022,4,0x14,[]),
(558371174,4,0x6e34,[]),
(587731302,4,0x14,[]),
(621285734,4,0x14,[]),
(2701660518,4,0x254,[]),
(553736294,4,0x19bdaf4,[]),
(554244198,4,0x1f4,[]),
(555817062,4,0x7d34,[]),
(557914214,4,0x7d2eb9d34,[]),
(587274342,4,0x2d4,[]),
(620828774,4,0x2d4,[]),
(2701203558,4,0x19b3d54,[]),
(554258534,4,0x5a6f4,[]),
(556339302,4,0x169,[]),
(558436454,4,0x169,[]),
(587796582,4,0x7ed4,[]),
(621351014,4,0x2d34,[]),
(2701725798,4,0x5a554,[]),
(553654770,2,0x0,[]),
(554177010,2,0x0,[]),
(553720050,2,0x0,[]),
(554242290,2,0x0,[]),
(554178930,2,0x0,[])]
def chunk268443657_3 : List Item := [
(554244210,2,0x0,[]),
(553720290,2,0x1a,[]),
(554242530,2,0x0,[]),
(554244450,2,0x28f,[]),
(553654772,1,0x0,[]),
(554177012,1,0x0,[]),
(553720052,1,0x0,[]),
(554242292,1,0x0,[]),
(554178932,1,0x16,[]),
(554244212,1,0x0,[]),
(553720292,1,0x0,[]),
(554242532,1,0x0,[]),
(554244452,1,0x2d4,[5954434467276038155]),
(1610617334,9,0xb,[]),
(1610619126,8,0x18,[]),
(1610633462,8,0x18,[]),
(1610682614,8,0x169,[]),
(1611141366,8,0x178,[]),
(1614811382,8,0x18,[]),
(1644171510,8,0x18,[]),
(1677725942,8,0x18,[]),
(3758100726,8,0x18,[]),
(1610619254,7,0x7eef,[]),
(1611141494,7,0xf,[]),
(1610635382,7,0xc6117,[]),
(1610684534,7,0x610f,[]),
(1611143286,7,0x610f,[]),
(1614813302,7,0x610f,[]),
(1644173430,7,0x610f,[]),
(1677727862,7,0x610f,[]),
(3758102646,7,0x610f,[]),
(1611157622,7,0xf,[]),
(1611206774,7,0xf,[]),
(1613238390,7,0x30f,[]),
(1615335542,7,0x30f,[]),
(1644695670,7,0xf,[]),
(1678250102,7,0xf,[]),
(3758624886,7,0x30f,[]),
(1610619366,4,0x14,[]),
(1610633702,4,0x374,[]),
(1610682854,4,0x17,[]),
(1611141606,4,0x14,[]),
(1612714470,4,0x14,[]),
(1614811622,4,0x14,[]),
(1677726182,4,0x14,[]),
(3758100966,4,0x334,[]),
(1610684646,4,0x4cf74,[]),
(1610698982,4,0x2d34,[]),
(1611206886,4,0x14,[]),
(1612779750,4,0x169,[]),
(1614876902,4,0x169,[]),
(1644237030,4,0x2d34,[]),
(1677791462,4,0x2d34,[]),
(3758166246,4,0x2d34,[]),
(1610635622,4,0x14,[])]
def chunk268443657_4 : List Item := [
(1610684774,4,0x17,[]),
(1611143526,4,0x14,[]),
(1612716390,4,0x14,[]),
(1614813542,4,0x14,[]),
(1677728102,4,0x14,[]),
(3758102886,4,0x14,[]),
(1611157862,4,0x14,[]),
(1611207014,4,0x17,[]),
(1613238630,4,0x14,[]),
(1615335782,4,0x14,[]),
(1644695910,4,0x14,[]),
(1678250342,4,0x14,[]),
(3758625126,4,0x1f4,[]),
(1610700902,4,0x6534,[]),
(1611208806,4,0x3f74,[]),
(1612781670,4,0x194cf74,[]),
(1614878822,4,0x194cf74,[]),
(1644238950,4,0x6934,[]),
(1677793382,4,0x6534,[]),
(3758168166,4,0xca774,[]),
(1611223142,4,0x2d34,[]),
(1613303910,4,0x169,[]),
(1615401062,4,0x169,[]),
(1644761190,4,0x2d34,[]),
(1678315622,4,0x2d34,[]),
(3758690406,4,0x2d34,[]),
(1610619378,2,0x0,[]),
(1611141618,2,0x0,[]),
(1610684658,2,0x0,[]),
(1611206898,2,0x0,[]),
(1611143538,2,0x0,[]),
(1611208818,2,0x0,[]),
(1610684898,2,0x1a,[]),
(1611207138,2,0x0,[]),
(1611209058,2,0x28f,[]),
(1610619380,1,0x0,[]),
(1611141620,1,0x0,[]),
(1610684660,1,0x0,[]),
(1611206900,1,0x0,[]),
(1611143540,1,0x0,[]),
(1611208820,1,0x0,[]),
(1610684900,1,0x0,[]),
(1611207140,1,0x0,[]),
(1611209060,1,0x14,[]),
(17830838,6,0x1d,[]),
(17832630,6,0x1d,[]),
(17846966,6,0x1d,[]),
(17896118,6,0x1d,[]),
(18354870,6,0x1d,[]),
(22024886,6,0x1d,[]),
(51385014,6,0x1d,[]),
(84939446,6,0x1d,[]),
(2165314230,6,0x2ddd,[]),
(18354998,6,0x1d,[]),
(17848886,6,0x1d,[])]
def chunk268443657_5 : List Item := [
(17898038,6,0x1d,[]),
(18356790,6,0x1d,[]),
(22026806,6,0x1d,[]),
(51386934,6,0x2e7,[]),
(84941366,6,0x1d,[]),
(2165316150,6,0x3a7,[]),
(18371126,6,0x1d,[]),
(18420278,6,0x1d,[]),
(22549046,6,0x1d,[]),
(51909174,6,0x1e7,[]),
(85463606,6,0x1d,[]),
(2165838390,6,0x1e7,[]),
(17898150,4,0x1d,[]),
(17912486,4,0x1d,[]),
(18420390,4,0x1d,[]),
(19993254,4,0x1d,[]),
(22090406,4,0x1d,[]),
(51450534,4,0x1d,[]),
(85004966,4,0x1d,[]),
(2165379750,4,0x2d7d,[]),
(18436646,4,0x1d,[]),
(20517414,4,0x1d,[]),
(22614566,4,0x1d,[]),
(2165903910,4,0x1cfd,[]),
(17832882,2,0x0,[]),
(18355122,2,0x0,[]),
(17898162,2,0x16,[]),
(18420402,2,0x0,[]),
(18422322,2,0x0,[]),
(17832884,1,0x0,[]),
(18355124,1,0x1d,[]),
(17898164,1,0x1d,[]),
(18420404,1,0x1d,[]),
(18422324,1,0x1d,[]),
(537924534,6,0x3f73,[]),
(537926326,6,0x13,[]),
(537940662,6,0x21e,[]),
(537989814,6,0x7db73,[]),
(538448566,6,0x3a18,[]),
(542118582,6,0x1e,[]),
(571478710,6,0x1e73df3,[]),
(605033142,6,0x1e73df3,[]),
(2685407926,6,0x1e7e373,[]),
(537926454,6,0x2e7,[]),
(538448694,6,0x1e7,[]),
(537942582,6,0x7,[]),
(537991734,6,0x5ae7,[]),
(538450486,6,0x7,[]),
(542120502,6,0x7,[]),
(571480630,6,0x2e7,[]),
(605035062,6,0x2e7,[]),
(2685409846,6,0x1ac5f07,[]),
(538464822,6,0x7,[]),
(538513974,6,0x1e7,[]),
(542642742,6,0x7,[])]
def chunk268443657_6 : List Item := [
(572002870,6,0x1e7,[]),
(605557302,6,0x1e7,[]),
(2685932086,6,0x29e7,[]),
(537926566,4,0x4b58,[]),
(537940902,4,0x2729ef58,[]),
(537990054,4,0x1cb,[]),
(538448806,4,0x5ef58,[]),
(540021670,4,0x9ef58,[]),
(542118822,4,0x9ef58,[]),
(605033382,4,0x1cf8be78,[]),
(2685408166,4,0x4b58,[]),
(537991846,4,0x9ef58,[]),
(538006182,4,0x2779ef58,[]),
(538514086,4,0x5ab58,[]),
(540086950,4,0x9ef58,[]),
(542184102,4,0x9ef58,[]),
(571544230,4,0x1b5ab58,[]),
(605098662,4,0x16e7be78,[]),
(2685473446,4,0x1b5ab58,[]),
(537942822,4,0x1394b58,[]),
(537991974,4,0xe,[]),
(538450726,4,0x4b58,[]),
(540023590,4,0x4b58,[]),
(542120742,4,0x119ef58,[]),
(605035302,4,0x675e78,[]),
(2685410086,4,0x4b58,[]),
(538465062,4,0x24f5ef58,[]),
(538514214,4,0x0,[]),
(540545830,4,0xf5ef58,[]),
(542642982,4,0xf5ef58,[]),
(605557542,4,0x39df8,[]),
(2685932326,4,0x4b58,[]),
(538008102,4,0x4ef79ef58,[]),
(538516006,4,0x72b58,[]),
(540088870,4,0x1c69ef58,[]),
(542186022,4,0x1cf9ef58,[]),
(571546150,4,0x72b58,[]),
(605100582,4,0x675e78,[]),
(2685475366,4,0x72b58,[]),
(538530342,4,0x1ef5ef58,[]),
(540611110,4,0xf5ab58,[]),
(542708262,4,0xf5ab58,[]),
(572068390,4,0xf5ab58,[]),
(605622822,4,0xb3adf8,[]),
(2685997606,4,0xf5ab58,[6530894049082386521]),
(538448818,2,0x0,[]),
(537991858,2,0x0,[]),
(538514098,2,0x0,[]),
(538450738,2,0x0,[]),
(538516018,2,0x0,[]),
(537992098,2,0x1a,[]),
(538514338,2,0x1a,[]),
(538516258,2,0x0,[]),
(537926580,1,0x0,[]),
(538448820,1,0x1a,[])]
def chunk268443657_7 : List Item := [
(537991860,1,0x1a,[]),
(538514100,1,0x30f,[]),
(538450740,1,0x1a,[]),
(538516020,1,0x76b0f,[]),
(537992100,1,0x1a,[]),
(538514340,1,0x79cf,[]),
(538516260,1,0xf,[]),
(1074797238,6,0x1d,[]),
(1074811574,6,0x1d,[]),
(1074860726,6,0x1d,[]),
(1075319478,6,0x1d,[]),
(1078989494,6,0x1d,[]),
(1108349622,6,0x1d,[]),
(1141904054,6,0x1d,[]),
(3222278838,6,0x1d,[]),
(1075319606,6,0x1d,[]),
(1074813494,6,0x1d,[]),
(1074862646,6,0x1d,[]),
(1075321398,6,0x1d,[]),
(1078991414,6,0x1d,[]),
(1108351542,6,0x2e7,[]),
(1141905974,6,0x1d,[]),
(3222280758,6,0x3a7,[]),
(1075335734,6,0x1d,[]),
(1075384886,6,0x1d,[]),
(1079513654,6,0x1d,[]),
(1108873782,6,0x1e7,[]),
(1142428214,6,0x1d,[]),
(3222802998,6,0x1e7,[]),
(1074797478,4,0x23d,[]),
(1074811814,4,0x1d,[]),
(1074860966,4,0x1d,[]),
(1075319718,4,0x1d,[]),
(1076892582,4,0x1d,[]),
(1078989734,4,0x1d,[]),
(1141904294,4,0x1d,[]),
(3222279078,4,0x23d,[]),
(1074862758,4,0x1d,[]),
(1074877094,4,0x1d,[]),
(1075384998,4,0x1d,[]),
(1076957862,4,0x1d,[]),
(1079055014,4,0x1d,[]),
(1108415142,4,0x1d,[]),
(1141969574,4,0x1d,[]),
(3222344358,4,0x17d,[]),
(1074813734,4,0x1d,[]),
(1074862886,4,0x1d,[]),
(1075321638,4,0x1d,[]),
(1076894502,4,0x1d,[]),
(1078991654,4,0x1d,[]),
(1141906214,4,0x1d,[]),
(3222280998,4,0x23d,[]),
(1075335974,4,0x1d,[]),
(1075385126,4,0x1d,[]),
(1077416742,4,0x1d,[])]
def chunk268443657_8 : List Item := [
(1079513894,4,0x1d,[]),
(1142428454,4,0x1d,[]),
(3222803238,4,0x2e3d,[]),
(1074879014,4,0x1d,[]),
(1075386918,4,0x1d,[]),
(1076959782,4,0x1d,[]),
(1079056934,4,0x1d,[]),
(1108417062,4,0x1d,[]),
(1141971494,4,0x1d,[]),
(3222346278,4,0xfd,[]),
(1075401254,4,0x1d,[]),
(1077482022,4,0x1d,[]),
(1079579174,4,0x1d,[]),
(1108939302,4,0x1d,[]),
(1142493734,4,0x1d,[]),
(3222868518,4,0xfd,[]),
(1075319730,2,0x0,[]),
(1074862770,2,0x0,[]),
(1075385010,2,0x0,[]),
(1075321650,2,0x0,[]),
(1075386930,2,0x0,[]),
(1074863010,2,0x1a,[]),
(1075385250,2,0x0,[]),
(1075387170,2,0x0,[]),
(1074797492,1,0x0,[]),
(1075319732,1,0x0,[]),
(1074862772,1,0x1d,[]),
(1075385012,1,0x1d,[]),
(1075321652,1,0x0,[]),
(1075386932,1,0x1d,[]),
(1074863012,1,0x1d,[]),
(1075385252,1,0x1d,[]),
(1075387172,1,0x1d,[]),
(1610619574,6,0x6310,[]),
(1610633910,6,0x214,[]),
(1610683062,6,0x7db73,[]),
(1611141814,6,0xc5b10,[]),
(1614811830,6,0xb,[]),
(1644171958,6,0x6310,[]),
(1677726390,6,0x6310,[]),
(3758101174,6,0x6310,[]),
(1611141942,6,0x1e7,[]),
(1610635830,6,0x7,[]),
(1610684982,6,0x5ae7,[]),
(1611143734,6,0x7,[]),
(1614813750,6,0x7,[]),
(1644173878,6,0x2e7,[]),
(1677728310,6,0x2e7,[]),
(3758103094,6,0x212c5f07,[]),
(1611158070,6,0x7,[]),
(1611207222,6,0x1e7,[]),
(1615335990,6,0x7,[]),
(1644696118,6,0x1e7,[]),
(1678250550,6,0x1e7,[]),
(3758625334,6,0x3e07,[])]
def chunk268443657_9 : List Item := [
(1610685094,4,0xe74f74,[]),
(1610699430,4,0x2d6dee74,[]),
(1611207334,4,0x2d74,[]),
(1612780198,4,0x6b6fdcf74,[]),
(1614877350,4,0x35b7ee74,[]),
(1644237478,4,0xd29ef9ed74,[]),
(1677791910,4,0x66cf7cd74,[]),
(3758166694,4,0x1eadcd74,[]),
(1611223590,4,0xf79d74,[]),
(1613304358,4,0xeb7bd74,[]),
(1615401510,4,0x75bd74,[]),
(3758690854,4,0x1de733d74,[]),
(1610685106,2,0x0,[]),
(1611207346,2,0x0,[]),
(1611209266,2,0x0,[]),
(1610619828,1,0x0,[]),
(1611142068,1,0x0,[]),
(1610685108,1,0x16,[]),
(1611207348,1,0x30f,[]),
(1611209268,1,0x76b0f,[1887683110297182219]),
(554699446,6,0xc,[]),
(554713782,6,0x25e,[]),
(554762934,6,0xc,[]),
(555221686,6,0xc,[]),
(558891702,6,0x0,[]),
(588251830,6,0xc,[]),
(621806262,6,0xc,[]),
(2702181046,6,0xc,[]),
(554715702,6,0x2e7,[]),
(554764854,6,0x187,[]),
(555223606,6,0x7,[]),
(558893622,6,0x7,[]),
(588253750,6,0x187,[]),
(621808182,6,0x187,[]),
(2702182966,6,0x187,[]),
(555237942,6,0x1e7,[]),
(555287094,6,0x1e7,[]),
(559415862,6,0x7,[]),
(588775990,6,0x1e7,[]),
(622330422,6,0x1e7,[]),
(2702705206,6,0x1e7,[]),
(554764966,4,0x0,[]),
(554779302,4,0x0,[]),
(555287206,4,0x0,[]),
(556860070,4,0x0,[]),
(558957222,4,0x0,[]),
(588317350,4,0x0,[]),
(621871782,4,0x0,[]),
(2702246566,4,0x0,[]),
(555303462,4,0x0,[]),
(557384230,4,0x0,[]),
(559481382,4,0x0,[]),
(2702770726,4,0x0,[]),
(554764978,2,0x0,[]),
(555287218,2,0x0,[])]
def chunk268443657_10 : List Item := [
(555289138,2,0x0,[]),
(554699700,1,0x0,[]),
(555221940,1,0xc,[]),
(554764980,1,0x0,[]),
(555287220,1,0x0,[]),
(555289140,1,0x0,[]),
(1611664054,6,0xc,[]),
(1611678390,6,0xc,[]),
(1611727542,6,0xc,[]),
(1612186294,6,0xc,[]),
(1615856310,6,0x0,[]),
(1645216438,6,0xc,[]),
(1678770870,6,0xc,[]),
(3759145654,6,0xc,[]),
(1611680310,6,0x2e7,[]),
(1611729462,6,0x187,[]),
(1612188214,6,0x7,[]),
(1615858230,6,0x7,[]),
(1645218358,6,0x5d87,[]),
(1678772790,6,0x187,[]),
(3759147574,6,0x4587,[]),
(1612202550,6,0x1e7,[]),
(1612251702,6,0x1e7,[]),
(1616380470,6,0x7,[]),
(1645740598,6,0x1e7,[]),
(1679295030,6,0x1e7,[]),
(3759669814,6,0x1e7,[]),
(1611664294,4,0x6,[]),
(1611678630,4,0x36b,[]),
(1611727782,4,0x0,[]),
(1612186534,4,0x0,[]),
(1613759398,4,0x1b,[]),
(1615856550,4,0x1b,[]),
(1678771110,4,0x1b,[]),
(3759145894,4,0x6,[]),
(1611729574,4,0x0,[]),
(1611743910,4,0x0,[]),
(1612251814,4,0x0,[]),
(1613824678,4,0x0,[]),
(1615921830,4,0x0,[]),
(1645281958,4,0x0,[]),
(1678836390,4,0x0,[]),
(3759211174,4,0x0,[]),
(1611680550,4,0x66dacc6e7,[]),
(1611729702,4,0x0,[]),
(1612188454,4,0x0,[]),
(1613761318,4,0x6,[]),
(1615858470,4,0x2e6,[]),
(1678773030,4,0x6,[]),
(3759147814,4,0x6,[]),
(1612202790,4,0x7,[]),
(1612251942,4,0x0,[]),
(1614283558,4,0x0,[]),
(1616380710,4,0x0,[]),
(1679295270,4,0x0,[])]
def chunk268443657_11 : List Item := [
(3759670054,4,0x0,[]),
(1611745830,4,0x0,[]),
(1612253734,4,0x0,[]),
(1613826598,4,0x0,[]),
(1615923750,4,0x0,[]),
(1645283878,4,0x0,[]),
(1678838310,4,0x0,[]),
(3759213094,4,0x0,[]),
(1612268070,4,0x0,[]),
(1614348838,4,0x0,[]),
(1616445990,4,0x0,[]),
(1645806118,4,0x0,[]),
(1679360550,4,0x0,[]),
(3759735334,4,0x0,[]),
(1611729586,2,0x0,[]),
(1612251826,2,0x0,[]),
(1612253746,2,0x0,[]),
(1611729826,2,0x0,[]),
(1612252066,2,0x0,[]),
(1612253986,2,0x0,[]),
(1612186548,1,0x1a,[]),
(1611729588,1,0x0,[]),
(1612251828,1,0x0,[]),
(1612188468,1,0x1a,[]),
(1612253748,1,0x0,[]),
(1611729828,1,0x1a,[]),
(1612252068,1,0x0,[]),
(1612253988,1,0x0,[]),
(537926838,6,0x10b4313,[]),
(537941174,6,0x21e,[]),
(537990326,6,0x4db73,[]),
(538449078,6,0x5a18,[]),
(542119094,6,0x16f,[]),
(571479222,6,0x3df3,[]),
(605033654,6,0x2533,[]),
(2685408438,6,0x4e133,[]),
(537943094,6,0x922e7,[]),
(537992246,6,0x75ae7,[]),
(538450998,6,0x7e107,[]),
(542121014,6,0x1e7,[]),
(571481142,6,0x3ae7,[]),
(605035574,6,0x3ae7,[]),
(2685410358,6,0x248762e7,[]),
(538465334,6,0x7e327,[]),
(538514486,6,0x1e7,[]),
(542643254,6,0x7,[]),
(572003382,6,0x1e7,[]),
(605557814,6,0x1e7,[]),
(2685932598,6,0x3fc7,[]),
(537927078,4,0x139cb58,[]),
(537941414,4,0x2729ef58,[]),
(537990566,4,0x3f73,[]),
(538449318,4,0x5ef58,[]),
(540022182,4,0x9ef58,[]),
(542119334,4,0x9ef58,[])]
def chunk268443657_12 : List Item := [
(605033894,4,0x7be78,[]),
(2685408678,4,0x139cb58,[]),
(537992358,4,0x358,[]),
(538006694,4,0x169,[]),
(538514598,4,0x169,[]),
(540087462,4,0x169,[]),
(542184614,4,0x169,[]),
(571544742,4,0x169,[]),
(605099174,4,0x169,[]),
(2685473958,4,0x6569,[]),
(537943334,4,0x4e539cb58,[]),
(537992486,4,0x3ae7,[]),
(538451238,4,0x6b4b58,[]),
(540024102,4,0x9cb58,[]),
(542121254,4,0x119ef58,[]),
(605035814,4,0x675e78,[]),
(2685410598,4,0x139cb58,[]),
(538465574,4,0x3e4f5ef58,[]),
(538514726,4,0x1e7,[]),
(540546342,4,0xf5ef58,[]),
(542643494,4,0xf5ef58,[]),
(605558054,4,0x5adf8,[]),
(2685932838,4,0x5a758,[]),
(538008614,4,0x9df58,[]),
(538516518,4,0x358,[]),
(540089382,4,0x358,[]),
(542186534,4,0x358,[]),
(571546662,4,0x1d73a758,[]),
(605101094,4,0x1d7398e9,[]),
(2685475878,4,0xd9b58,[]),
(538530854,4,0xcdd69,[]),
(540611622,4,0x169,[]),
(542708774,4,0x169,[]),
(572068902,4,0x169,[]),
(605623334,4,0x169,[]),
(2685998118,4,0x169,[]),
(537992370,2,0x16,[]),
(538514610,2,0x0,[]),
(538516530,2,0x0,[]),
(537992610,2,0x3d6,[]),
(538514850,2,0x7bef,[]),
(538516770,2,0x0,[]),
(537992372,1,0x0,[]),
(538514612,1,0x0,[]),
(538516532,1,0x0,[]),
(537992612,1,0x0,[]),
(538514852,1,0x0,[]),
(538516772,1,0x6,[]),
(553655478,6,0xf7ad3,[]),
(553669814,6,0x14,[]),
(553718966,6,0x4db73,[]),
(554177718,6,0x3d6,[]),
(557847734,6,0x16f,[]),
(620762294,6,0x2533,[]),
(2701137078,6,0x2533,[])]
def chunk268443657_13 : List Item := [
(553671734,6,0x2e7,[]),
(553720886,6,0x1eb5ae7,[]),
(554179638,6,0x7ac7,[]),
(557849654,6,0x1e7,[]),
(587209782,6,0xf5ae7,[]),
(620764214,6,0xa5ae7,[]),
(2701138998,6,0x292b5ae7,[]),
(554193974,6,0x7fac7,[]),
(554243126,6,0x1e7,[]),
(558371894,6,0x7,[]),
(587732022,6,0x1e7,[]),
(621286454,6,0x1e7,[]),
(2701661238,6,0x3fc7,[]),
(553655718,4,0x14,[]),
(553670054,4,0x14,[]),
(553719206,4,0x3ed4,[]),
(554177958,4,0x14,[]),
(555750822,4,0x14,[]),
(557847974,4,0x14,[]),
(620762534,4,0x14,[]),
(2701137318,4,0x14,[]),
(553720998,4,0x9ded4,[]),
(553735334,4,0xb4a6d4,[]),
(554243238,4,0x26d4,[]),
(555816102,4,0x169,[]),
(557913254,4,0x169,[]),
(587273382,4,0x99ded4,[]),
(620827814,4,0x5a6d4,[]),
(2701202598,4,0xb49ad4,[]),
(553671974,4,0x14,[]),
(553721126,4,0x2d4,[]),
(554179878,4,0x14,[]),
(557849894,4,0xf4,[]),
(620764454,4,0x14,[]),
(2701139238,4,0x14,[]),
(554194214,4,0x14,[]),
(554243366,4,0x3ed4,[]),
(556274982,4,0x14,[]),
(558372134,4,0xf4,[]),
(621286694,4,0x14,[]),
(2701661478,4,0x14,[]),
(553737254,4,0x2779ded4,[]),
(554245158,4,0x39ad4,[]),
(555818022,4,0x1739ad4,[]),
(557915174,4,0x6ce63a4f4,[]),
(587275302,4,0x9ded4,[]),
(620829734,4,0x9ded4,[]),
(2701204518,4,0x2e731ad4,[]),
(554259494,4,0xb49ad4,[]),
(556340262,4,0x169,[]),
(558437414,4,0x169,[]),
(587797542,4,0xf39ad4,[]),
(621351974,4,0xf39ad4,[]),
(2701726758,4,0x12731ad4,[]),
(553721010,2,0x16,[])]
def chunk268443657_14 : List Item := [
(554243250,2,0x0,[]),
(554245170,2,0x16,[]),
(553721250,2,0x0,[]),
(554243490,2,0x0,[]),
(554245410,2,0x0,[]),
(553721012,1,0x0,[]),
(554243252,1,0x0,[]),
(554245172,1,0x0,[]),
(553721252,1,0x0,[]),
(554243492,1,0x0,[]),
(554245412,1,0x1ad4,[]),
(1610620086,6,0x6310,[]),
(1610634422,6,0x214,[]),
(1610683574,6,0x4db73,[]),
(1611142326,6,0x6310,[]),
(1614812342,6,0x16f,[]),
(1677726902,6,0x6310,[]),
(3758101686,6,0x6310,[]),
(1610636342,6,0x84ae7,[]),
(1610685494,6,0x12b5ae7,[]),
(1611144246,6,0x7e107,[]),
(1614814262,6,0x45e7,[]),
(1677728822,6,0x10a5ae7,[]),
(3758103606,6,0x5212b62e7,[]),
(1611158582,6,0x1e7,[]),
(1611207734,6,0x1e7,[]),
(1615336502,6,0x7,[]),
(1644696630,6,0x1e7,[]),
(1678251062,6,0x1e7,[]),
(3758625846,6,0x3e07,[]),
(1610620326,4,0x14,[]),
(1610634662,4,0x2f4,[]),
(1610683814,4,0x7d9f4,[]),
(1611142566,4,0x334,[]),
(1614812582,4,0x14,[]),
(1677727142,4,0x14,[]),
(3758101926,4,0x2f4,[]),
(1610685606,4,0x13da774,[]),
(1610699942,4,0x2d34,[]),
(1611207846,4,0x134,[]),
(1612780710,4,0x169,[]),
(1614877862,4,0x169,[]),
(1644237990,4,0x2574,[]),
(1677792422,4,0x134,[]),
(3758167206,4,0x2d34,[]),
(1610636582,4,0x14,[]),
(1610685734,4,0x16b9cf4,[]),
(1611144486,4,0xd4,[]),
(1614814502,4,0x14,[]),
(1677729062,4,0x14,[]),
(3758103846,4,0x14,[]),
(1611158822,4,0x2f4,[11137721325628860505]),
(1611207974,4,0x79cf4,[]),
(1613239590,4,0x14,[]),
(1615336742,4,0x14,[])]
def chunk268443657_15 : List Item := [
(1678251302,4,0x14,[]),
(3758626086,4,0xd4,[]),
(1610701862,4,0x4ad7d9d34,[]),
(1611209766,4,0x31d34,[]),
(1612782630,4,0xbd8db3a774,[]),
(1614879782,4,0x11d9d34,[]),
(1644239910,4,0x16b9d34,[]),
(1677794342,4,0x16b9d34,[]),
(3758169126,4,0xd9d34,[]),
(1611224102,4,0x2f632d34,[]),
(1613304870,4,0x169,[]),
(1615402022,4,0x169,[]),
(1644762150,4,0x134,[]),
(1678316582,4,0x134,[]),
(3758691366,4,0x2d34,[]),
(1610685618,2,0x16,[]),
(1611207858,2,0x0,[]),
(1611209778,2,0x0,[]),
(1610685858,2,0x0,[]),
(1611208098,2,0x16,[]),
(1611210018,2,0x0,[]),
(1610685620,1,0x0,[]),
(1611207860,1,0x0,[]),
(1611209780,1,0x0,[]),
(1610685860,1,0x0,[]),
(1611208100,1,0x0,[]),
(1611210020,1,0x14,[]),
(17864886,6,0x1d,[]),
(17879222,6,0x1d,[]),
(17928374,6,0x1d,[]),
(18387126,6,0x1d,[]),
(22057142,6,0x1d,[]),
(84971702,6,0x1d,[]),
(2165346486,6,0x1d,[]),
(17881142,6,0x1d,[]),
(17930294,6,0x1d,[]),
(18389046,6,0x1d,[]),
(22059062,6,0x1d,[]),
(84973622,6,0x1d,[]),
(2165348406,6,0x1d,[]),
(18403382,6,0x1d,[]),
(18452534,6,0x1d,[]),
(22581302,6,0x1d,[]),
(85495862,6,0x1d,[]),
(2165870646,6,0x1d,[]),
(17865126,4,0x1d,[]),
(17879462,4,0x1d,[]),
(17928614,4,0x1d,[]),
(18387366,4,0x1d,[]),
(22057382,4,0x1d,[]),
(84971942,4,0x1d,[]),
(2165346726,4,0x1d,[]),
(17930406,4,0x1d,[]),
(17944742,4,0x1d,[]),
(18452646,4,0x1d,[])]
def chunk268443657_16 : List Item := [
(20025510,4,0x1d,[]),
(22122662,4,0x1d,[]),
(51482790,4,0x1d,[]),
(85037222,4,0x1d,[]),
(2165412006,4,0x1d,[]),
(17881382,4,0x1d,[]),
(17930534,4,0x1d,[]),
(18389286,4,0x1d,[]),
(22059302,4,0x23d,[]),
(84973862,4,0x2fd,[]),
(2165348646,4,0x23d,[]),
(18403622,4,0x1d,[]),
(18452774,4,0x1d,[]),
(22581542,4,0x1d,[]),
(85496102,4,0x1d,[]),
(2165870886,4,0x6a3d,[]),
(17946662,4,0x2fd,[]),
(18454566,4,0x1d,[]),
(20027430,4,0x1d,[]),
(22124582,4,0x1d,[]),
(51484710,4,0x1d,[]),
(85039142,4,0x2fd,[]),
(2165413926,4,0x23d,[]),
(18468902,4,0x1d,[]),
(20549670,4,0x1d,[]),
(22646822,4,0x1d,[]),
(52006950,4,0x1d,[]),
(85561382,4,0x1d,[]),
(2165936166,4,0xdd,[]),
(17930418,2,0x0,[]),
(18452658,2,0x0,[]),
(18454578,2,0x0,[]),
(17930658,2,0x356,[]),
(18452898,2,0x0,[]),
(18454818,2,0x0,[]),
(17930420,1,0x0,[]),
(18452660,1,0x0,[]),
(18454580,1,0x0,[]),
(17930660,1,0x0,[]),
(18452900,1,0x0,[]),
(18454820,1,0x0,[]),
(537958582,6,0x13,[]),
(537972918,6,0x11e,[]),
(538022070,6,0x4db73,[]),
(538480822,6,0x5918,[]),
(542150838,6,0x1e,[]),
(605065398,6,0x42533,[]),
(2685440182,6,0x42533,[]),
(537974838,6,0x4b07,[]),
(538023990,6,0x11eb5ec7,[]),
(538482742,6,0x107,[]),
(542152758,6,0x3c7,[]),
(605067318,6,0x8f5ae7,[]),
(2685442102,6,0x3d2b5f07,[]),
(538497078,6,0xf2127,[])]
def chunk268443657_17 : List Item := [
(538546230,6,0x2527,[]),
(542674998,6,0x52127,[]),
(605589558,6,0x84a127,[]),
(2685964342,6,0x84a127,[]),
(537958822,4,0x9cb58,[]),
(537973158,4,0x2729ef58,[]),
(538022310,4,0x36b,[]),
(538481062,4,0x5ef58,[]),
(542151078,4,0x27b9ef58,[]),
(605065638,4,0x4c678,[]),
(2685440422,4,0x9cb58,[]),
(538024102,4,0x358,[]),
(538038438,4,0x6d69,[]),
(538546342,4,0x9,[]),
(540119206,4,0x6d69,[]),
(542216358,4,0x6d69,[]),
(571576486,4,0x9,[]),
(605130918,4,0x6d69,[]),
(2685505702,4,0x6169,[]),
(537975078,4,0x2729cb58,[]),
(538024230,4,0x367,[]),
(538482982,4,0x4b58,[]),
(542152998,4,0x5cd19ef58,[]),
(605067558,4,0x6b5e78,[]),
(2685442342,4,0x9cb58,[]),
(538497318,4,0x2495ef58,[]),
(538546470,4,0xb,[]),
(542675238,4,0x6cc95ef58,[]),
(605589798,4,0x1649cd8,[]),
(2685964582,4,0xda758,[]),
(538040358,4,0x5f58,[]),
(538548262,4,0x358,[]),
(540121126,4,0x358,[]),
(542218278,4,0x2b58,[]),
(571578406,4,0x2b58,[]),
(605132838,4,0x309,[]),
(2685507622,4,0x358,[]),
(538562598,4,0x6169,[]),
(540643366,4,0x6169,[]),
(542740518,4,0xc1969,[]),
(572100646,4,0x9,[]),
(605655078,4,0x6169,[]),
(2686029862,4,0x6169,[6530894049082354265]),
(538546354,2,0x0,[]),
(538548274,2,0x0,[]),
(538546594,2,0x0,[]),
(538548514,2,0x0,[]),
(538024116,1,0x0,[]),
(538546356,1,0x0,[]),
(538548276,1,0x0,[]),
(538024356,1,0x0,[]),
(538546596,1,0x0,[]),
(538548516,1,0x1a,[]),
(1074829494,6,0x1d,[]),
(1074843830,6,0x1d,[])]
def chunk268443657_18 : List Item := [
(1075351734,6,0x1d,[]),
(1079021750,6,0x1d,[]),
(1141936310,6,0x1d,[]),
(3222311094,6,0x1d,[]),
(1074845750,6,0x1d,[]),
(1074894902,6,0x1d,[]),
(1075353654,6,0x1d,[]),
(1079023670,6,0x1d,[]),
(1141938230,6,0x1d,[]),
(3222313014,6,0x1d,[]),
(1075367990,6,0x1d,[]),
(1075417142,6,0x1d,[]),
(1079545910,6,0x1d,[]),
(1142460470,6,0x1d,[]),
(3222835254,6,0x1d,[]),
(1074829734,4,0x1d,[]),
(1074844070,4,0x1d,[]),
(1074893222,4,0x1d,[]),
(1075351974,4,0x1d,[]),
(1079021990,4,0x1d,[]),
(1141936550,4,0x1d,[]),
(3222311334,4,0x1d,[]),
(1074895014,4,0x1d,[]),
(1074909350,4,0x1d,[]),
(1075417254,4,0x1d,[]),
(1076990118,4,0x1d,[]),
(1079087270,4,0x1d,[]),
(1108447398,4,0x17d,[]),
(1142001830,4,0x1d,[]),
(3222376614,4,0x1d,[]),
(1074845990,4,0x1d,[]),
(1075353894,4,0x1d,[]),
(1079023910,4,0x1d,[]),
(1141938470,4,0x1d,[]),
(3222313254,4,0x1d,[]),
(1075368230,4,0x1d,[]),
(1075417382,4,0x1d,[]),
(1079546150,4,0x1d,[]),
(1142460710,4,0x1d,[]),
(3222835494,4,0x1d,[]),
(1074911270,4,0x1d,[]),
(1075419174,4,0x1d,[]),
(1076992038,4,0x1d,[]),
(1079089190,4,0x1d,[]),
(1108449318,4,0x2fd,[]),
(1142003750,4,0x1d,[]),
(3222378534,4,0x1d,[]),
(1075433510,4,0x1d,[]),
(1077514278,4,0x1d,[]),
(1079611430,4,0x1d,[]),
(1108971558,4,0x17d,[]),
(1142525990,4,0x1d,[]),
(3222900774,4,0x1d,[]),
(1075417266,2,0x0,[]),
(1075419186,2,0x0,[])]
def chunk268443657_19 : List Item := [
(1075417506,2,0x0,[]),
(1075419426,2,0x0,[]),
(1074895028,1,0x0,[]),
(1075417268,1,0x0,[]),
(1075419188,1,0x0,[]),
(1074895268,1,0x0,[]),
(1075417508,1,0x0,[]),
(1075419428,1,0x0,[]),
(553687222,6,0x13,[]),
(553701558,6,0x14,[]),
(554209462,6,0x3d6,[]),
(557879478,6,0x17e,[]),
(620794038,6,0xda533,[]),
(2701168822,6,0xda533,[]),
(553703478,6,0x4ac7,[]),
(553752630,6,0x1eb5ec7,[]),
(554211382,6,0x7ac7,[]),
(557881398,6,0x23c7,[]),
(620795958,6,0xa5ae7,[]),
(2701170742,6,0x292b5ec7,[]),
(554225718,6,0xa52c7,[]),
(554274870,6,0x9f7ac7,[]),
(558403638,6,0xa87927,[]),
(621318198,6,0x213e4fac7,[]),
(2701692982,6,0x109f26c7,[]),
(553687462,4,0x14,[]),
(553701798,4,0x14,[]),
(553750950,4,0x36b,[]),
(554209702,4,0x14,[]),
(557879718,4,0x14,[]),
(620794278,4,0x14,[]),
(2701169062,4,0x14,[]),
(553752742,4,0x9ded4,[]),
(553767078,4,0xb4a6d4,[]),
(554274982,4,0x26d4,[]),
(555847846,4,0x169,[]),
(557944998,4,0x169,[]),
(587305126,4,0x99ded4,[]),
(620859558,4,0xb49ad4,[]),
(2701234342,4,0x5a6d4,[]),
(553703718,4,0x14,[]),
(554211622,4,0x14,[]),
(557881638,4,0xf4,[]),
(620796198,4,0x14,[]),
(2701170982,4,0x14,[]),
(554225958,4,0x14,[]),
(554275110,4,0xcb,[]),
(558403878,4,0xf4,[]),
(621318438,4,0x14,[]),
(2701693222,4,0x14,[]),
(553768998,4,0x2779ded4,[]),
(554276902,4,0x39ad4,[]),
(555849766,4,0x1739ad4,[]),
(557946918,4,0xd24f4,[]),
(587307046,4,0x9ded4,[])]
def chunk268443657_20 : List Item := [
(620861478,4,0x13b9ad4,[]),
(2701236262,4,0x1739ad4,[]),
(554291238,4,0xb49ad4,[]),
(556372006,4,0x1969,[]),
(558469158,4,0xd5169,[]),
(587829286,4,0x939ad4,[]),
(621383718,4,0x12731ad4,[]),
(2701758502,4,0x939ad4,[]),
(554276914,2,0x16,[]),
(554275234,2,0x0,[]),
(553752756,1,0x0,[]),
(554274996,1,0x0,[]),
(554276916,1,0x0,[]),
(553752996,1,0x0,[]),
(554275236,1,0x0,[]),
(554277156,1,0xd6,[]),
(1090558134,6,0x1d,[]),
(1090572470,6,0x1d,[]),
(1091080374,6,0x1d,[]),
(1094750390,6,0x1d,[]),
(1157664950,6,0x1d,[]),
(3238039734,6,0x1d,[]),
(1090574390,6,0x1d,[]),
(1091082294,6,0x1d,[]),
(1094752310,6,0x1d,[]),
(1157666870,6,0x1d,[]),
(3238041654,6,0x1d,[]),
(1091096630,6,0x1d,[]),
(1091145782,6,0x1d,[]),
(1095274550,6,0x1d,[]),
(1158189110,6,0x1d,[]),
(3238563894,6,0x1d,[]),
(1090558374,4,0x14,[]),
(1090572710,4,0x14,[]),
(1091080614,4,0x14,[]),
(1094750630,4,0x14,[]),
(1157665190,4,0x14,[]),
(3238039974,4,0x14,[]),
(1090623654,4,0x1d,[]),
(1090637990,4,0x1d,[]),
(1091145894,4,0x1d,[]),
(1092718758,4,0x1d,[]),
(1094815910,4,0x1d,[]),
(1124176038,4,0x14,[]),
(1157730470,4,0x1d,[]),
(3238105254,4,0x14,[]),
(1090574630,4,0x14,[]),
(1091082534,4,0x14,[]),
(1094752550,4,0x14,[]),
(1157667110,4,0x14,[]),
(3238041894,4,0x14,[]),
(1091096870,4,0x14,[]),
(1091146022,4,0x1d,[]),
(1095274790,4,0x14,[]),
(1158189350,4,0x14,[])]
def chunk268443657_21 : List Item := [
(3238564134,4,0x14,[]),
(1090639910,4,0x1d,[]),
(1091147814,4,0x1d,[]),
(1092720678,4,0x37d,[]),
(1094817830,4,0x1d,[]),
(1124177958,4,0x2f4,[]),
(1157732390,4,0x1d,[]),
(3238107174,4,0x14,[]),
(1091162150,4,0x1d,[]),
(1093242918,4,0x37d,[]),
(1095340070,4,0x1d,[]),
(1124700198,4,0x14,[]),
(1158254630,4,0x1d,[]),
(3238629414,4,0x14,[]),
(1091147826,2,0x0,[]),
(1091146146,2,0x0,[]),
(1090623668,1,0x0,[]),
(1091145908,1,0x0,[]),
(1091147828,1,0x0,[]),
(1090623908,1,0x0,[]),
(1091146148,1,0x0,[]),
(1091148068,1,0x0,[]),
(1610651830,6,0x6310,[]),
(1610666166,6,0x214,[]),
(1611174070,6,0x6310,[]),
(1614844086,6,0x8,[]),
(1677758646,6,0x6310,[]),
(3758133430,6,0x6310,[]),
(1610668086,6,0x4b07,[]),
(1611175990,6,0x2107,[]),
(1614846006,6,0x107,[]),
(1677760566,6,0x10a5ae7,[]),
(3758135350,6,0x212b5f07,[]),
(1611190326,6,0xa2127,[]),
(1611239478,6,0x2527,[]),
(1615368246,6,0x2127,[]),
(1678282806,6,0x84a127,[]),
(3758657590,6,0x84a127,[]),
(1610652070,4,0x14,[]),
(1610666406,4,0x2f4,[]),
(1611174310,4,0x334,[]),
(1614844326,4,0x14,[]),
(1677758886,4,0x14,[]),
(3758133670,4,0x2f4,[]),
(1610717350,4,0x134,[]),
(1610731686,4,0x2d34,[]),
(1611239590,4,0x134,[]),
(1612812454,4,0x6d69,[]),
(1614909606,4,0x6d69,[]),
(1644269734,4,0x134,[]),
(1677824166,4,0x134,[]),
(3758198950,4,0x2d34,[]),
(1610668326,4,0x14,[]),
(1611176230,4,0xd4,[]),
(1614846246,4,0x14,[])]
def chunk268443657_22 : List Item := [
(1677760806,4,0x14,[]),
(3758135590,4,0x14,[]),
(1611190566,4,0x2f4,[]),
(1611239718,4,0xcb,[]),
(1615368486,4,0x14,[]),
(1678283046,4,0x14,[]),
(3758657830,4,0xd4,[]),
(1610733606,4,0x134,[]),
(1611241510,4,0x134,[]),
(1612814374,4,0x134,[]),
(1614911526,4,0x134,[]),
(1644271654,4,0x6934,[]),
(1677826086,4,0x134,[]),
(3758200870,4,0x134,[]),
(1611255846,4,0x2d34,[]),
(1613336614,4,0x6169,[]),
(1615433766,4,0xc1969,[]),
(1644793894,4,0x134,[]),
(1678348326,4,0x134,[]),
(3758723110,4,0x2d34,[]),
(1610717364,1,0x0,[]),
(1611239604,1,0x0,[]),
(1611241524,1,0x0,[]),
(1610717604,1,0x0,[]),
(1611239844,1,0x0,[]),
(1611241764,1,0x0,[]),
(538056886,6,0x3918,[]),
(538071222,6,0x11e,[]),
(538579126,6,0x3d2b,[]),
(542249142,6,0x16f,[]),
(605163702,6,0x252b,[]),
(2685538486,6,0x252b,[]),
(538073142,6,0x45ec7,[]),
(538581046,6,0x7e107,[]),
(542251062,6,0x7ebe7,[]),
(605165622,6,0xeb5ec7,[]),
(2685540406,6,0xeb5ec7,[]),
(538595382,6,0x1e7,[]),
(542773302,6,0x7,[]),
(605687862,6,0x1e7,[]),
(2686062646,6,0x1e7,[]),
(538057126,4,0x9cb58,[]),
(538071462,4,0x125ef58,[]),
(538579366,4,0x5ef58,[]),
(542249382,4,0xb5ef58,[]),
(605163942,4,0x137bd78,[]),
(2685538726,4,0x9cb58,[]),
(538122406,4,0x358,[]),
(538136742,4,0x169,[]),
(538644646,4,0x169,[]),
(540217510,4,0x169,[]),
(542314662,4,0x169,[]),
(571674790,4,0x169,[]),
(605229222,4,0x169,[]),
(2685604006,4,0x6969,[])]
def chunk268443657_23 : List Item := [
(538073382,4,0x95afb9cb58,[]),
(538581286,4,0xb4b58,[]),
(542251302,4,0xd29ef58,[]),
(605165862,4,0x133c9d6b9cd8,[]),
(2685540646,4,0x1b9cb58,[]),
(538595622,4,0x24f5ef58,[]),
(542773542,4,0x16f5ef58,[]),
(605688102,4,0x7bd78,[]),
(2686062886,4,0x2758,[]),
(538138662,4,0x35f58,[]),
(538646566,4,0x358,[]),
(540219430,4,0x358,[]),
(542316582,4,0x2b58,[]),
(571676710,4,0x2b58,[]),
(605231142,4,0x18e9,[]),
(2685605926,4,0x358,[]),
(538660902,4,0x169,[]),
(540741670,4,0x169,[]),
(542838822,4,0x169,[]),
(572198950,4,0x169,[]),
(605753382,4,0x169,[]),
(2686128166,4,0x169,[]),
(538122420,1,0x0,[]),
(538644660,1,0x0,[]),
(538646580,1,0x0,[]),
(538122660,1,0x1bd69de,[]),
(538644900,1,0x1a,[]),
(538646820,1,0x2b66,[]),
(553785526,6,0x7bd6,[]),
(554307766,6,0x12b,[]),
(557977782,6,0x16f,[]),
(620892342,6,0x252b,[]),
(2701267126,6,0x252b,[]),
(553801782,6,0x5ec7,[]),
(554309686,6,0x7ac7,[]),
(557979702,6,0x7ebe7,[]),
(620894262,6,0xeb5ec7,[]),
(2701269046,6,0x1d4b5ec7,[]),
(554324022,6,0x1e7,[]),
(558501942,6,0x7,[]),
(621416502,6,0x1e7,[]),
(2701791286,6,0x1e7,[]),
(553785766,4,0x14,[]),
(553800102,4,0x14,[]),
(554308006,4,0x14,[]),
(557978022,4,0x14,[]),
(620892582,4,0x14,[]),
(2701267366,4,0x14,[]),
(553851046,4,0x2d4,[]),
(553865382,4,0x9a6d4,[]),
(554373286,4,0x2d4,[]),
(555946150,4,0x169,[]),
(558043302,4,0x169,[]),
(587403430,4,0x3ad4,[]),
(620957862,4,0x3ad4,[])]
def chunk268443657_24 : List Item := [
(2701332646,4,0x3ad4,[]),
(554309926,4,0x14,[]),
(557979942,4,0x14,[]),
(620894502,4,0x14,[]),
(2701269286,4,0x14,[]),
(554324262,4,0x14,[]),
(558502182,4,0x14,[]),
(621416742,4,0x14,[]),
(2701791526,4,0x14,[]),
(553867302,4,0x35ed4,[]),
(554375206,4,0x2d4,[]),
(555948070,4,0x3f739ad4,[]),
(558045222,4,0x31d34,[]),
(587405350,4,0x2d4,[]),
(620959782,4,0x2d4,[]),
(2701334566,4,0x2d4,[]),
(554389542,4,0x1ad4,[]),
(556470310,4,0x169,[]),
(558567462,4,0x169,[]),
(587927590,4,0x3ed4,[]),
(621482022,4,0x3ed4,[]),
(2701856806,4,0x2d4,[]),
(553851060,1,0xe,[]),
(554373300,1,0x0,[]),
(554375220,1,0xe,[]),
(553851300,1,0x2d4,[]),
(554373540,1,0xe,[]),
(554375460,1,0x2d4,[]),
(1610750134,6,0x4218,[]),
(1611272374,6,0x3d2b,[]),
(1614942390,6,0x16f,[]),
(1677856950,6,0x252b,[]),
(3758231734,6,0xc252b,[]),
(1611274294,6,0x7e107,[]),
(1614944310,6,0x3fe7,[]),
(1677858870,6,0x308b5ec7,[]),
(3758233654,6,0x308b5ec7,[]),
(1611288630,6,0x1e7,[]),
(1615466550,6,0x7,[]),
(1678381110,6,0x1e7,[]),
(3758755894,6,0x3f07,[1289341249959061193]),
(1610750374,4,0x14,[]),
(1611272614,4,0x14,[]),
(1614942630,4,0x14,[]),
(1677857190,4,0x14,[]),
(3758231974,4,0x14,[]),
(1610815654,4,0x9e534,[]),
(1610829990,4,0x2d34,[]),
(1611337894,4,0x2d34,[]),
(1612910758,4,0x169,[]),
(1615007910,4,0x169,[]),
(1644368038,4,0x16d2d34,[]),
(1677922470,4,0x2d34,[]),
(3758297254,4,0x2d34,[]),
(1611274534,4,0x14,[])]
def chunk268443657_25 : List Item := [
(1614944550,4,0x14,[]),
(1677859110,4,0x14,[]),
(3758233894,4,0x14,[]),
(1611288870,4,0x14,[]),
(1615466790,4,0x14,[]),
(1678381350,4,0x14,[]),
(3758756134,4,0x14,[]),
(1610831910,4,0xb9d34,[]),
(1611339814,4,0x1d34,[]),
(1612912678,4,0x63a774,[]),
(1615009830,4,0x31d34,[]),
(1644369958,4,0x6ae731d34,[]),
(1677924390,4,0x31d34,[]),
(3758299174,4,0x31d34,[]),
(1611354150,4,0x2d34,[]),
(1613434918,4,0x169,[]),
(1615532070,4,0x169,[]),
(1644892198,4,0x2d34,[]),
(1678446630,4,0x2d34,[]),
(3758821414,4,0x2d34,[]),
(1610815668,1,0x0,[]),
(1611337908,1,0x0,[]),
(1611339828,1,0x0,[]),
(1610815908,1,0xb7f34,[1416494617868935179]),
(1611338148,1,0x1a,[]),
(1611340068,1,0xd4,[]),
(538187958,6,0x3918,[]),
(538710198,6,0x3d2b,[]),
(542380214,6,0x16f,[]),
(605294774,6,0x252b,[]),
(2685669558,6,0x252b,[]),
(538712118,6,0x7e107,[]),
(542382134,6,0x1e7,[]),
(605296694,6,0x73ee7,[]),
(2685671478,6,0x75ae7,[]),
(542904374,6,0x7,[]),
(605818934,6,0x1e7,[]),
(2686193718,6,0x1e7,[]),
(538188198,4,0x9ef58,[]),
(538710438,4,0x16b5ef58,[]),
(542380454,4,0x2d6b5ef58,[]),
(605295014,4,0x137bd78,[]),
(2685669798,4,0x4ccb5ef58,[]),
(538253478,4,0x358,[]),
(538267814,4,0x169,[]),
(538775718,4,0x169,[]),
(540348582,4,0x169,[]),
(542445734,4,0x169,[]),
(571805862,4,0x169,[]),
(605360294,4,0x169,[]),
(2685735078,4,0x6569,[]),
(538712358,4,0xfef58,[]),
(542382374,4,0x3319ef58,[]),
(605296934,4,0x1e699dd6b9cd8,[]),
(2685671718,4,0xf34758,[])]
def chunk268443657_26 : List Item := [
(542904614,4,0x5adeb5ef58,[]),
(605819174,4,0x1697bd78,[]),
(2686193958,4,0x65a758,[]),
(538269734,4,0x5f58,[]),
(538777638,4,0x358,[]),
(540350502,4,0x358,[]),
(542447654,4,0x2b58,[]),
(571807782,4,0x672b58,[]),
(605362214,4,0x18e9,[]),
(2685736998,4,0x358,[]),
(538791974,4,0x169,[]),
(540872742,4,0x169,[]),
(542969894,4,0x169,[]),
(572330022,4,0x169,[]),
(605884454,4,0x169,[]),
(2686259238,4,0x169,[]),
(538253492,1,0x0,[]),
(538775732,1,0x0,[]),
(538777652,1,0x0,[]),
(538253732,1,0x0,[]),
(538775972,1,0x0,[]),
(538777892,1,0x6,[]),
(553916598,6,0xe4dade,[]),
(554438838,6,0x392b,[]),
(558108854,6,0x16f,[]),
(621023414,6,0x252b,[]),
(554440758,6,0xb5107,[]),
(558110774,6,0x1e7,[]),
(621025334,6,0x75ae7,[]),
(2701400118,6,0x75ae7,[]),
(558633014,6,0x7,[]),
(621547574,6,0x1e7,[]),
(2701922358,6,0x51e7,[5828406724395099849]),
(553916838,4,0x14,[]),
(554439078,4,0x174,[]),
(558109094,4,0x3e74,[]),
(621023654,4,0x174,[]),
(2701398438,4,0xd4,[]),
(553982118,4,0x9ded4,[]),
(553996454,4,0x2d34,[]),
(554504358,4,0x72d34,[]),
(556077222,4,0x169,[]),
(558174374,4,0x169,[]),
(587534502,4,0x2699ded4,[]),
(621088934,4,0x2d34,[]),
(2701463718,4,0x2d34,[]),
(554440998,4,0xd4,[]),
(558111014,4,0xbccf4,[]),
(621025574,4,0x2f4,[]),
(558633254,4,0x1e67acf4,[]),
(621547814,4,0x174,[]),
(2701922598,4,0xd4,[2166625910573410329]),
(553998374,4,0x39ee6bd8f4,[]),
(554506278,4,0x39ad4,[]),
(556079142,4,0xf739ad4,[])]
def chunk268443657_27 : List Item := [
(558176294,4,0x63a4f4,[]),
(587536422,4,0x73ded4,[]),
(621090854,4,0x73ded4,[]),
(2701465638,4,0x1739ad4,[]),
(554520614,4,0x2d34,[]),
(556601382,4,0x169,[]),
(558698534,4,0x169,[]),
(588058662,4,0xef39ad4,[]),
(621613094,4,0x2d34,[]),
(2701987878,4,0x2d34,[]),
(553982132,1,0x0,[]),
(554504372,1,0x0,[]),
(554506292,1,0x0,[]),
(553982372,1,0x0,[]),
(554504612,1,0x0,[]),
(554506532,1,0x1d4,[]),
(1610881206,6,0x83a18,[]),
(1611403446,6,0x3d2b,[]),
(1615073462,6,0x16f,[]),
(1677988022,6,0x252b,[]),
(1611405366,6,0x7e107,[]),
(1615075382,6,0x1e7,[]),
(1677989942,6,0x1843ee7,[]),
(1615597622,6,0x7,[]),
(1678512182,6,0x1e7,[]),
(3758886966,6,0x3f07,[1288778300005639881,2175983578100361801]),
(1610881446,4,0x274,[]),
(1611403686,4,0x334,[]),
(1615073702,4,0x3e74,[]),
(1677988262,4,0x7de74,[]),
(1610946726,4,0xca5d4,[]),
(1610961062,4,0x2d34,[]),
(1611468966,4,0x72d34,[]),
(1613041830,4,0x169,[]),
(1615138982,4,0x169,[]),
(1644499110,4,0x2d34,[]),
(1678053542,4,0x2d34,[]),
(3758428326,4,0x2d34,[]),
(1611405606,4,0xd4,[]),
(1615075622,4,0x5e74,[]),
(1677990182,4,0x2f4,[]),
(1615597862,4,0x334,[]),
(1678512422,4,0xd4,[]),
(3758887206,4,0xd4,[]),
(1610962982,4,0x6534,[]),
(1611470886,4,0x6534,[]),
(1613043750,4,0xca774,[]),
(1615140902,4,0x6534,[]),
(1644501030,4,0x2e731d34,[]),
(1678055462,4,0x6534,[]),
(3758430246,4,0x6534,[]),
(1611485222,4,0x2d34,[2175983580247763545]),
(1613565990,4,0x169,[]),
(1615663142,4,0x169,[]),
(1645023270,4,0x2d34,[])]
def chunk268443657_28 : List Item := [
(1678577702,4,0x2d34,[]),
(3758952486,4,0x2d34,[]),
(1610946740,1,0x0,[]),
(1611468980,1,0x0,[]),
(1611470900,1,0x0,[]),
(1610946980,1,0x0,[]),
(1611469220,1,0x0,[]),
(1611471140,1,0x14,[]),
(546314422,6,0x3918,[]),
(546836662,6,0x3d2b,[]),
(550506678,6,0x16f,[]),
(613421238,6,0x252b,[]),
(546838582,6,0x6107,[]),
(550508598,6,0x6107,[]),
(613423158,6,0x7e107,[]),
(551030838,6,0x7,[]),
(613945398,6,0x1e7,[]),
(546314662,4,0x9cb58,[]),
(546836902,4,0x5ef58,[]),
(550506918,4,0x5ef58,[]),
(613421478,4,0x7bd78,[]),
(546379942,4,0x358,[]),
(546394278,4,0x169,[]),
(546902182,4,0x169,[]),
(548475046,4,0x169,[]),
(550572198,4,0x169,[]),
(579932326,4,0x169,[]),
(613486758,4,0x169,[]),
(2693861542,4,0x6969,[]),
(546838822,4,0x4b58,[]),
(550508838,4,0x119ef58,[]),
(613423398,4,0x1c771cd8,[]),
(551031078,4,0xf5ef58,[]),
(613945638,4,0x7bd78,[]),
(546396198,4,0xd9b58,[]),
(546904102,4,0x358,[]),
(548476966,4,0x358,[]),
(550574118,4,0x358,[]),
(579934246,4,0x2b58,[]),
(613488678,4,0x18e9,[]),
(2693863462,4,0x358,[]),
(546918438,4,0x169,[]),
(548999206,4,0x169,[]),
(551096358,4,0x169,[]),
(580456486,4,0x169,[]),
(614010918,4,0x169,[]),
(2694385702,4,0x169,[]),
(546379956,1,0x0,[]),
(546902196,1,0x0,[]),
(546904116,1,0x0,[]),
(546380196,1,0x19,[]),
(546902436,1,0x0,[]),
(546904356,1,0x6,[]),
(554703030,6,0x1f3,[]),
(555225270,6,0x1eb,[])]
def chunk268443657_29 : List Item := [
(621809846,6,0x252b,[]),
(555227190,6,0x3dc7,[]),
(558897206,6,0x1e7,[]),
(621811766,6,0x3ae7,[]),
(559419446,6,0x7,[]),
(622334006,6,0x1e7,[]),
(554703270,4,0x939d3,[]),
(555225510,4,0x39cb,[]),
(558895526,4,0x6deb,[]),
(621810086,4,0x3deb,[]),
(554768550,4,0x73a69,[]),
(554782886,4,0x169,[]),
(555290790,4,0x169,[]),
(556863654,4,0x169,[]),
(558960806,4,0x169,[]),
(588320934,4,0x169,[]),
(621875366,4,0x169,[]),
(2702250150,4,0x169,[]),
(555227430,4,0x1de,[]),
(558897446,4,0xcffc5f3,[]),
(559419686,4,0x3deb,[]),
(622334246,4,0x3deb,[]),
(554784806,4,0x5ce9,[]),
(555292710,4,0x1ce9,[]),
(556865574,4,0xe398e9,[]),
(558962726,4,0xe398e9,[]),
(588322854,4,0x38e9,[]),
(621877286,4,0x18e9,[]),
(2702252070,4,0x1c7f18e9,[]),
(555307046,4,0x5969,[]),
(557387814,4,0x169,[]),
(559484966,4,0x169,[]),
(588845094,4,0x169,[]),
(622399526,4,0x169,[]),
(2702774310,4,0x169,[]),
(554768564,1,0x0,[]),
(555290804,1,0x0,[]),
(555292724,1,0x0,[]),
(554768804,1,0x0,[]),
(555291044,1,0x0,[]),
(555292964,1,0x6,[]),
(672665782,6,0x3918,[]),
(739250358,6,0x6308,[]),
(672667702,6,0x7e107,[]),
(676337718,6,0x1e7,[]),
(739252278,6,0x3ae7,[]),
(676859958,6,0x7,[]),
(739774518,6,0x1e7,[]),
(672666022,4,0x2758,[]),
(676336038,4,0x2758,[]),
(739250598,4,0x7bd78,[]),
(672209062,4,0x358,[]),
(672223398,4,0x169,[]),
(672731302,4,0x169,[]),
(674304166,4,0x169,[])]
def chunk268443657_30 : List Item := [
(676401318,4,0x169,[]),
(705761446,4,0x169,[]),
(739315878,4,0x169,[]),
(2819690662,4,0x7969,[]),
(672667942,4,0x4b58,[]),
(676337958,4,0x4758,[]),
(676860198,4,0x2758,[]),
(739774758,4,0x5adf8,[]),
(672225318,4,0x5f58,[]),
(672733222,4,0x358,[]),
(674306086,4,0x358,[]),
(676403238,4,0x358,[]),
(705763366,4,0x672b58,[]),
(739317798,4,0x18e9,[]),
(2819692582,4,0x358,[1246618901977114265]),
(672747558,4,0x169,[]),
(674828326,4,0x169,[]),
(676925478,4,0x169,[]),
(706285606,4,0x169,[]),
(739840038,4,0x169,[]),
(2820214822,4,0x169,[]),
(672209076,1,0x0,[]),
(672731316,1,0x0,[]),
(672733236,1,0x0,[]),
(672209316,1,0x356,[]),
(672731556,1,0x0,[]),
(672733476,1,0x6,[]),
(1612189878,6,0x1eb,[]),
(1612191798,6,0x1e7,[]),
(1615861814,6,0x1e7,[]),
(1678776374,6,0xc22e7,[]),
(1616384054,6,0x7,[]),
(1679298614,6,0x1e7,[]),
(1612190118,4,0x1f8,[]),
(1615860134,4,0xdbd78,[]),
(1678774694,4,0x2d38,[]),
(1611733158,4,0x138,[]),
(1611747494,4,0x169,[]),
(1612255398,4,0x169,[]),
(1613828262,4,0x169,[]),
(1615925414,4,0x169,[]),
(1645285542,4,0x169,[]),
(1678839974,4,0x169,[]),
(3759214758,4,0x6569,[]),
(1612192038,4,0x18,[]),
(1616384294,4,0x7bd78,[]),
(1679298854,4,0x2d38,[]),
(1611749414,4,0x1d38,[]),
(1612257318,4,0x18,[]),
(1613830182,4,0x1d38,[]),
(1615927334,4,0x1d38,[]),
(1645287462,4,0x158,[]),
(1678841894,4,0x18e9,[]),
(3759216678,4,0x1d38,[]),
(1612271654,4,0x169,[])]
def chunk268443657_31 : List Item := [
(1614352422,4,0x169,[]),
(1616449574,4,0x169,[]),
(1645809702,4,0x169,[]),
(1679364134,4,0x169,[]),
(3759738918,4,0x169,[]),
(1611733172,1,0x0,[]),
(1612255412,1,0x0,[]),
(1612257332,1,0x0,[]),
(1611733412,1,0x0,[]),
(1612255652,1,0x0,[]),
(1612257572,1,0x6,[]),
(562567222,6,0x75107,[]),
(566237238,6,0xf3907,[]),
(629151798,6,0xf75107,[]),
(566759478,6,0x7,[]),
(629674038,6,0x1e7,[]),
(562565542,4,0x14,[]),
(566235558,4,0x14,[]),
(629150118,4,0x14,[]),
(562108582,4,0x2d4,[]),
(562122918,4,0x2d34,[]),
(562630822,4,0x72d34,[]),
(564203686,4,0x169,[]),
(566300838,4,0x169,[]),
(595660966,4,0x3ad4,[]),
(629215398,4,0x2d34,[]),
(2709590182,4,0x2d34,[]),
(566759718,4,0x14,[]),
(629674278,4,0x14,[]),
(562124838,4,0x1999ad4,[]),
(562632742,4,0x2d4,[]),
(564205606,4,0x26771ad4,[]),
(566302758,4,0x72674,[]),
(595662886,4,0x9bad4,[]),
(629217318,4,0x9bad4,[]),
(2709592102,4,0x199bad4,[]),
(562647078,4,0x2d34,[]),
(564727846,4,0x169,[]),
(566824998,4,0x169,[]),
(596185126,4,0x3ad4,[]),
(629739558,4,0x2d34,[]),
(2710114342,4,0x2d34,[]),
(562108596,1,0x0,[]),
(562630836,1,0x0,[]),
(562632756,1,0x0,[]),
(562108836,1,0x19,[]),
(562631076,1,0x0,[]),
(562632996,1,0x1d4,[]),
(1619531830,6,0x6107,[]),
(1686116406,6,0x7e107,[]),
(1623724086,6,0x307,[]),
(1686638646,6,0x1e7,[]),
(1619530150,4,0x14,[]),
(1623200166,4,0x14,[]),
(1619073190,4,0x6534,[])]
def chunk268443657_32 : List Item := [
(1619087526,4,0x2d34,[]),
(1619595430,4,0xd2d34,[]),
(1621168294,4,0x169,[]),
(1623265446,4,0x169,[]),
(1652625574,4,0x2d34,[]),
(1686180006,4,0x2d34,[]),
(3766554790,4,0x2d34,[]),
(1623724326,4,0x14,[]),
(1686638886,4,0x14,[]),
(1619089446,4,0x6534,[]),
(1619597350,4,0x6534,[]),
(1621170214,4,0x6534,[]),
(1623267366,4,0x6534,[]),
(1652627494,4,0x1a31d34,[]),
(1686181926,4,0x6534,[]),
(3766556710,4,0x6534,[]),
(1619611686,4,0x2d34,[]),
(1621692454,4,0x169,[]),
(1623789606,4,0x169,[]),
(1653149734,4,0x2d34,[]),
(1686704166,4,0x2d34,[]),
(3767078950,4,0x2d34,[]),
(1619073204,1,0x0,[]),
(1619595444,1,0x0,[]),
(1619597364,1,0x0,[]),
(1619073444,1,0x19,[]),
(1619595684,1,0x0,[]),
(1619597604,1,0x14,[]),
(688396342,6,0x7ac7,[]),
(754980918,6,0x3ae7,[]),
(755503158,6,0x1e7,[]),
(688394662,4,0x14,[]),
(692064678,4,0x14,[]),
(687937702,4,0x9ded4,[]),
(687952038,4,0xb4a6d4,[]),
(688459942,4,0x5a6d4,[]),
(690032806,4,0x169,[]),
(692129958,4,0x169,[]),
(721490086,4,0x1c99ded4,[]),
(755044518,4,0x5a6d4,[]),
(2835419302,4,0x5a6d4,[]),
(692588838,4,0xf4,[]),
(687953958,4,0xf735ed4,[]),
(688461862,4,0x39ad4,[]),
(690034726,4,0x1739ad4,[]),
(692131878,4,0x63a4f4,[]),
(721492006,4,0x3ded4,[]),
(755046438,4,0x3ded4,[]),
(2835421222,4,0x1739ad4,[1213971927839154905]),
(688476198,4,0xb49ad4,[]),
(690556966,4,0x169,[]),
(692654118,4,0x169,[]),
(722014246,4,0xf39ad4,[]),
(755568678,4,0xf39ad4,[]),
(2835943462,4,0x939ad4,[])]
def chunk268443657_33 : List Item := [
(687937716,1,0x0,[]),
(688459956,1,0x0,[]),
(688461876,1,0x0,[]),
(687937956,1,0x16,[]),
(688460196,1,0x0,[]),
(688462116,1,0x1ad4,[]),
(1627920438,6,0x3ec7,[]),
(1695027254,6,0x1e7,[]),
(1627918758,4,0x14,[]),
(1627461798,4,0x2d4,[]),
(1627476134,4,0x2d34,[]),
(1627984038,4,0x14,[]),
(1629556902,4,0x169,[]),
(1631654054,4,0x169,[]),
(1661014182,4,0x3ed4,[]),
(1694568614,4,0x2d34,[]),
(3774943398,4,0x2d34,[]),
(1632112934,4,0x14,[]),
(1627478054,4,0x5cf4,[]),
(1627985958,4,0x1f4,[]),
(1629558822,4,0x173dcf4,[]),
(1631655974,4,0x5cf4,[]),
(1661016102,4,0x5cf4,[]),
(1694570534,4,0x5cf4,[]),
(3774945318,4,0x58f4,[]),
(1628000294,4,0x24f4,[]),
(1630081062,4,0x169,[]),
(1632178214,4,0x169,[]),
(1661538342,4,0x3cf4,[]),
(1695092774,4,0x3cf4,[]),
(3775467558,4,0x24f4,[]),
(1627461812,1,0x0,[]),
(1627984052,1,0x0,[]),
(1627985972,1,0x0,[]),
(1627462052,1,0x0,[]),
(1627984292,1,0x0,[]),
(1627986212,1,0x14,[]),
(1812467766,6,0x1e7,[]),
(1744902310,4,0x13ca5d4,[]),
(1744916646,4,0x2d34,[]),
(1745424550,4,0x2d34,[]),
(1746997414,4,0x169,[]),
(1749094566,4,0x169,[]),
(1778454694,4,0xb9ad2d2d34,[]),
(1812009126,4,0x2d34,[]),
(3892383910,4,0x2d34,[]),
(1749553446,4,0x14,[]),
(1744918566,4,0xb9d34,[]),
(1745426470,4,0x1d34,[]),
(1746999334,4,0xc74baf4,[]),
(1749096486,4,0x31d34,[]),
(1778456614,4,0x2e731d34,[]),
(1812011046,4,0x31d34,[]),
(3892385830,4,0x31d34,[]),
(1745440806,4,0x2d34,[])]
def chunk268443657_34 : List Item := [
(1747521574,4,0x169,[]),
(1749618726,4,0x169,[]),
(1778978854,4,0x2d34,[]),
(1812533286,4,0x2d34,[]),
(3892908070,4,0x2d34,[]),
(1744902324,1,0x0,[]),
(1745424564,1,0x0,[]),
(1745426484,1,0x0,[]),
(1744902564,1,0x16,[]),
(1745424804,1,0x0,[]),
(1745426724,1,0x14,[]),
(554797222,4,0x0,[]),
(554811558,4,0x0,[]),
(555319462,4,0x0,[]),
(556892326,4,0x0,[]),
(558989478,4,0x0,[]),
(588349606,4,0x0,[]),
(621904038,4,0x0,[]),
(2702278822,4,0x0,[]),
(554813478,4,0x0,[]),
(555321382,4,0x0,[]),
(556894246,4,0x0,[]),
(558991398,4,0x0,[]),
(588351526,4,0x0,[]),
(621905958,4,0x0,[]),
(2702280742,4,0x0,[]),
(555335718,4,0x0,[]),
(557416486,4,0x0,[]),
(559513638,4,0x0,[]),
(588873766,4,0x0,[]),
(622428198,4,0x0,[]),
(2702802982,4,0x0,[]),
(554797236,1,0x0,[]),
(555319476,1,0x0,[]),
(555321396,1,0x0,[]),
(554797476,1,0x0,[]),
(555319716,1,0x0,[]),
(555321636,1,0x0,[]),
(1611761830,4,0x0,[]),
(1611776166,4,0x0,[]),
(1612284070,4,0x0,[]),
(1613856934,4,0x0,[]),
(1615954086,4,0x0,[]),
(1645314214,4,0x0,[]),
(1678868646,4,0x0,[]),
(3759243430,4,0x0,[]),
(1611778086,4,0x0,[]),
(1612285990,4,0x0,[]),
(1613858854,4,0x0,[]),
(1615956006,4,0x0,[]),
(1645316134,4,0x0,[]),
(1678870566,4,0x0,[]),
(3759245350,4,0x0,[]),
(1612300326,4,0x0,[]),
(1614381094,4,0x0,[])]
def chunk268443657_35 : List Item := [
(1616478246,4,0x0,[]),
(1645838374,4,0x0,[]),
(1679392806,4,0x0,[]),
(3759767590,4,0x0,[]),
(1612284084,1,0x0,[]),
(1612286004,1,0x0,[]),
(1612284324,1,0x0,[]),
(1612286244,1,0x0,[]),
(1627490470,4,0x0,[]),
(1627504806,4,0x0,[]),
(1628012710,4,0x0,[]),
(1629585574,4,0x0,[]),
(1631682726,4,0x0,[]),
(1661042854,4,0x0,[]),
(1694597286,4,0x0,[]),
(3774972070,4,0x0,[]),
(1627506726,4,0x0,[]),
(1628014630,4,0x0,[]),
(1629587494,4,0x0,[]),
(1631684646,4,0x0,[]),
(1661044774,4,0x0,[]),
(1694599206,4,0x0,[]),
(3774973990,4,0x0,[]),
(1628028966,4,0x0,[]),
(1630109734,4,0x0,[]),
(1632206886,4,0x0,[]),
(1661567014,4,0x0,[]),
(1695121446,4,0x0,[]),
(3775496230,4,0x0,[]),
(1628014644,1,0x0,[]),
(1628012964,1,0x0,[]),
(538024134,4,0x305,[]),
(538038470,4,0x6d65,[]),
(538546374,4,0x305,[]),
(540119238,4,0x9,[]),
(542216390,4,0x18d6d65,[]),
(571576518,4,0x5d65,[]),
(605130950,4,0x5d65,[]),
(2685505734,4,0xce165,[]),
(538040390,4,0x6705,[]),
(538548294,4,0x5,[]),
(540121158,4,0x5,[]),
(542218310,4,0x6705,[]),
(571578438,4,0x1f45,[]),
(605132870,4,0xce0e5,[]),
(2685507654,4,0x6705,[]),
(538562630,4,0xce165,[]),
(540643398,4,0x5,[]),
(542740550,4,0xce165,[]),
(572100678,4,0x2f45,[]),
(605655110,4,0xce165,[]),
(2686029894,4,0xce165,[]),
(553752774,4,0xb4,[]),
(553767110,4,0x2cef4,[]),
(554275014,4,0xb4,[])]
def chunk268443657_36 : List Item := [
(557945030,4,0x6d65,[]),
(587305158,4,0xb4,[]),
(620859590,4,0xb4,[]),
(2701234374,4,0xb4,[]),
(553769030,4,0xb6e85,[]),
(554276934,4,0x285,[]),
(555849798,4,0x5345,[]),
(557946950,4,0x677fbd225,[]),
(620861510,4,0x5a85,[]),
(2701236294,4,0x5a85,[]),
(554291270,4,0x1bbd165,[]),
(556372038,4,0x5165,[]),
(558469190,4,0x55165,[]),
(587829318,4,0x165,[]),
(621383750,4,0x5165,[]),
(2701758534,4,0x5165,[]),
(1610717382,4,0x2cf74,[]),
(1610731718,4,0xb4,[]),
(1611239622,4,0xb4,[]),
(1614909638,4,0x11a6d65,[]),
(1677824198,4,0xb4,[]),
(3758198982,4,0xb4,[]),
(1610733638,4,0x6685,[]),
(1611241542,4,0x285,[]),
(1614911558,4,0x6e85,[]),
(1677826118,4,0x6685,[]),
(3758200902,4,0x6685,[]),
(1611255878,4,0x5165,[]),
(1613336646,4,0x5dec5,[]),
(1615433798,4,0x46fba2e25,[]),
(1644793926,4,0xa2f45,[]),
(1678348358,4,0x5165,[]),
(3758723142,4,0xdd165,[]),
(538155142,4,0x6b05,[]),
(538169478,4,0xd6d65,[]),
(538677382,4,0x6165,[]),
(542347398,4,0x18d6d65,[]),
(605261958,4,0x6d65,[]),
(2685636742,4,0xd6165,[]),
(538171398,4,0xd5ce5,[]),
(538679302,4,0x60e5,[]),
(542349318,4,0x18e5,[]),
(605263878,4,0x18e5,[]),
(2685638662,4,0x18e5,[]),
(538693638,4,0xc1965,[]),
(542871558,4,0x1965,[]),
(605786118,4,0x1965,[]),
(2686160902,4,0x1965,[]),
(1610848390,4,0x13c9774,[]),
(1611370630,4,0x2cb4,[]),
(1615040646,4,0xa6d65,[]),
(1677955206,4,0xcacb4,[]),
(3758329990,4,0xcacb4,[]),
(1611386886,4,0x35165,[]),
(1615564806,4,0x1965,[])]
def chunk268443657_37 : List Item := [
(3758854150,4,0x1ba1965,[]),
(538286214,4,0x6705,[]),
(538808454,4,0x6165,[]),
(542478470,4,0xc6d65,[]),
(605393030,4,0x6d65,[]),
(2685767814,4,0xce165,[]),
(538810374,4,0x60e5,[]),
(542480390,4,0x18e5,[]),
(605394950,4,0x18e5,[]),
(2685769734,4,0x18e5,[]),
(543002630,4,0x1965,[]),
(605917190,4,0x1965,[]),
(2686291974,4,0x1965,[]),
(1610979462,4,0xc9774,[]),
(1611501702,4,0x2cb4,[]),
(1615171718,4,0xa6d65,[]),
(1678086278,4,0xcacb4,[]),
(1615695878,4,0x1965,[]),
(3758985222,4,0x37435965,[]),
(546412678,4,0x6705,[]),
(546934918,4,0x6165,[]),
(550604934,4,0x18d6d65,[]),
(613519494,4,0x6d65,[]),
(546936838,4,0x6705,[]),
(550606854,4,0x6705,[]),
(613521414,4,0x18e5,[]),
(551129094,4,0x1965,[]),
(614043654,4,0x1965,[]),
(554801286,4,0xe74dc5,[]),
(555323526,4,0x165,[]),
(621908102,4,0x6d65,[]),
(559517702,4,0x6f3965,[]),
(672764038,4,0x165,[]),
(739348614,4,0x19c2dc5,[]),
(672765958,4,0x60e5,[]),
(676435974,4,0x18e5,[]),
(676958214,4,0x18e5,[]),
(739872774,4,0x18e5,[]),
(1612288134,4,0x165,[]),
(1612290054,4,0xe5,[]),
(1616482310,4,0x1965,[]),
(1679396870,4,0x1965,[]),
(1623822342,4,0x32dc5,[]),
(1686736902,4,0x1965,[])]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def rows268443657 := chunk268443657_0 ++ chunk268443657_1 ++ chunk268443657_2 ++ chunk268443657_3 ++ chunk268443657_4 ++ chunk268443657_5 ++ chunk268443657_6 ++ chunk268443657_7 ++ chunk268443657_8 ++ chunk268443657_9 ++ chunk268443657_10 ++ chunk268443657_11 ++ chunk268443657_12 ++ chunk268443657_13 ++ chunk268443657_14 ++ chunk268443657_15 ++ chunk268443657_16 ++ chunk268443657_17 ++ chunk268443657_18 ++ chunk268443657_19 ++ chunk268443657_20 ++ chunk268443657_21 ++ chunk268443657_22 ++ chunk268443657_23 ++ chunk268443657_24 ++ chunk268443657_25 ++ chunk268443657_26 ++ chunk268443657_27 ++ chunk268443657_28 ++ chunk268443657_29 ++ chunk268443657_30 ++ chunk268443657_31 ++ chunk268443657_32 ++ chunk268443657_33 ++ chunk268443657_34 ++ chunk268443657_35 ++ chunk268443657_36 ++ chunk268443657_37
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_0 : chunk268443657_0.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_1 : chunk268443657_1.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_2 : chunk268443657_2.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_3 : chunk268443657_3.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_4 : chunk268443657_4.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_5 : chunk268443657_5.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_6 : chunk268443657_6.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_7 : chunk268443657_7.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_8 : chunk268443657_8.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_9 : chunk268443657_9.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_10 : chunk268443657_10.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_11 : chunk268443657_11.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_12 : chunk268443657_12.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_13 : chunk268443657_13.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_14 : chunk268443657_14.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_15 : chunk268443657_15.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_16 : chunk268443657_16.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_17 : chunk268443657_17.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_18 : chunk268443657_18.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_19 : chunk268443657_19.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_20 : chunk268443657_20.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_21 : chunk268443657_21.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_22 : chunk268443657_22.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_23 : chunk268443657_23.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_24 : chunk268443657_24.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_25 : chunk268443657_25.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_26 : chunk268443657_26.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_27 : chunk268443657_27.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_28 : chunk268443657_28.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_29 : chunk268443657_29.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_30 : chunk268443657_30.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_31 : chunk268443657_31.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_32 : chunk268443657_32.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_33 : chunk268443657_33.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_34 : chunk268443657_34.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_35 : chunk268443657_35.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_36 : chunk268443657_36.all (routeTest 268443657) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem ok268443657_37 : chunk268443657_37.all (routeTest 268443657) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
private theorem joinRows268443657 {l r : List Item}
    (a : l.all (routeTest 268443657)) (b : r.all (routeTest 268443657)) :
    (l ++ r).all (routeTest 268443657) := by
  rw [List.all_append, a, b]
  rfl

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem pass268443657 : rows268443657.all (routeTest 268443657) :=
  (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 (joinRows268443657 ok268443657_0 ok268443657_1) ok268443657_2) ok268443657_3) ok268443657_4) ok268443657_5) ok268443657_6) ok268443657_7) ok268443657_8) ok268443657_9) ok268443657_10) ok268443657_11) ok268443657_12) ok268443657_13) ok268443657_14) ok268443657_15) ok268443657_16) ok268443657_17) ok268443657_18) ok268443657_19) ok268443657_20) ok268443657_21) ok268443657_22) ok268443657_23) ok268443657_24) ok268443657_25) ok268443657_26) ok268443657_27) ok268443657_28) ok268443657_29) ok268443657_30) ok268443657_31) ok268443657_32) ok268443657_33) ok268443657_34) ok268443657_35) ok268443657_36) ok268443657_37)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25.D268443657
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def iso268443657 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1530900663897394314649119918822676262572675626300905728, 890562676090281467612404969627712729548672983998059533, 890562864670778208139157211121682477666933421481565197]
def leftIds := rows268443657.map Prod.fst
def rightK : List (List N) := [[1, 2, 4, 7, 8], [1, 2, 4, 7, 11], [1, 2, 4, 7, 14], [1, 2, 4, 7, 16], [1, 2, 4, 7, 19], [1, 2, 4, 7, 21], [1, 2, 4, 7, 22], [1, 2, 4, 7, 25], [1, 2, 4, 7, 26], [1, 2, 4, 7, 31], [1, 2, 4, 8, 11], [1, 2, 4, 8, 19], [1, 2, 4, 11, 14], [1, 2, 4, 11, 16], [1, 2, 4, 11, 19], [1, 2, 4, 11, 21], [1, 2, 4, 11, 22], [1, 2, 4, 11, 25], [1, 2, 4, 11, 26], [1, 2, 4, 11, 31], [1, 2, 4, 14, 19], [1, 2, 4, 16, 19], [1, 2, 4, 19, 21], [1, 2, 4, 19, 22], [1, 2, 4, 19, 25], [1, 2, 4, 19, 26], [1, 2, 4, 19, 31], [1, 2, 7, 8, 11], [1, 2, 7, 8, 14], [1, 2, 7, 8, 16], [1, 2, 7, 8, 19], [1, 2, 7, 8, 21], [1, 2, 7, 8, 22], [1, 2, 7, 8, 25], [1, 2, 7, 8, 26], [1, 2, 7, 8, 31], [1, 2, 7, 11, 16], [1, 2, 7, 14, 16], [1, 2, 7, 16, 19], [1, 2, 7, 16, 21], [1, 2, 7, 16, 22], [1, 2, 7, 16, 25], [1, 2, 7, 16, 26], [1, 2, 7, 16, 31], [1, 2, 8, 11, 14], [1, 2, 8, 11, 16], [1, 2, 8, 11, 19], [1, 2, 8, 11, 21], [1, 2, 8, 11, 22], [1, 2, 8, 11, 25], [1, 2, 8, 11, 26], [1, 2, 8, 11, 31], [1, 2, 8, 14, 19], [1, 2, 8, 16, 19], [1, 2, 8, 19, 21], [1, 2, 8, 19, 22], [1, 2, 8, 19, 25], [1, 2, 8, 19, 26], [1, 2, 8, 19, 31], [1, 2, 11, 14, 16], [1, 2, 11, 16, 19], [1, 2, 11, 16, 21], [1, 2, 11, 16, 22], [1, 2, 11, 16, 25], [1, 2, 11, 16, 26], [1, 2, 11, 16, 31], [1, 2, 14, 16, 19], [1, 2, 16, 19, 21], [1, 2, 16, 19, 22], [1, 2, 16, 19, 25], [1, 2, 16, 19, 26], [1, 2, 16, 19, 31], [1, 4, 7, 8, 11], [1, 4, 7, 8, 19], [1, 4, 7, 11, 16], [1, 4, 7, 16, 19], [1, 4, 8, 11, 19], [1, 4, 11, 16, 19], [1, 7, 8, 11, 16], [1, 7, 8, 16, 19], [1, 8, 11, 16, 19], [2, 4, 7, 8, 11], [2, 4, 7, 8, 19], [2, 4, 7, 11, 16], [2, 4, 7, 16, 19], [2, 4, 8, 11, 19], [2, 4, 11, 16, 19], [2, 7, 8, 11, 16], [2, 7, 8, 16, 19], [2, 8, 11, 16, 19]]
def leftK0 : List (List N) := [[5, 6, 12, 20, 29], [5, 6, 12, 24, 29]]
def leftK1 : List (List N) := [[5, 6, 12, 29, 30], [5, 9, 12, 20, 24]]
def leftK2 : List (List N) := [[5, 9, 12, 20, 29], [5, 9, 12, 20, 30]]
def leftK3 : List (List N) := [[5, 9, 12, 24, 29], [5, 9, 12, 24, 30]]
def leftK4 : List (List N) := [[5, 9, 12, 29, 30], [5, 9, 20, 24, 29]]
def leftK5 : List (List N) := [[5, 9, 20, 29, 30], [5, 9, 24, 29, 30]]
def leftK6 : List (List N) := [[5, 10, 12, 20, 29], [5, 10, 12, 24, 29]]
def leftK7 : List (List N) := [[5, 10, 12, 29, 30], [5, 12, 15, 20, 24]]
def leftK8 : List (List N) := [[5, 12, 15, 20, 29], [5, 12, 15, 20, 30]]
def leftK9 : List (List N) := [[5, 12, 15, 24, 29], [5, 12, 15, 24, 30]]
def leftK10 : List (List N) := [[5, 12, 15, 29, 30], [5, 12, 17, 20, 29]]
def leftK11 : List (List N) := [[5, 12, 17, 24, 29], [5, 12, 17, 29, 30]]
def leftK12 : List (List N) := [[5, 12, 18, 20, 29], [5, 12, 18, 24, 29]]
def leftK13 : List (List N) := [[5, 12, 18, 29, 30], [5, 12, 20, 23, 29]]
def leftK14 : List (List N) := [[5, 12, 20, 24, 29], [5, 12, 20, 27, 29]]
def leftK15 : List (List N) := [[5, 12, 20, 29, 30], [5, 12, 23, 24, 29]]
def leftK16 : List (List N) := [[5, 12, 23, 29, 30], [5, 12, 24, 27, 29]]
def leftK17 : List (List N) := [[5, 12, 24, 29, 30], [5, 12, 27, 29, 30]]
def leftK18 : List (List N) := [[5, 15, 20, 24, 29], [5, 15, 20, 29, 30]]
def leftK19 : List (List N) := [[5, 15, 24, 29, 30], [6, 9, 12, 20, 29]]
def leftK20 : List (List N) := [[6, 9, 12, 24, 29], [6, 9, 12, 29, 30]]
def leftK21 : List (List N) := [[6, 12, 15, 20, 29], [6, 12, 15, 24, 29]]
def leftK22 : List (List N) := [[6, 12, 15, 29, 30], [9, 10, 12, 20, 29]]
def leftK23 : List (List N) := [[9, 10, 12, 24, 29], [9, 10, 12, 29, 30]]
def leftK24 : List (List N) := [[9, 12, 15, 20, 24], [9, 12, 15, 20, 29]]
def leftK25 : List (List N) := [[9, 12, 15, 20, 30], [9, 12, 15, 24, 29]]
def leftK26 : List (List N) := [[9, 12, 15, 24, 30], [9, 12, 15, 29, 30]]
def leftK27 : List (List N) := [[9, 12, 17, 20, 29], [9, 12, 17, 24, 29]]
def leftK28 : List (List N) := [[9, 12, 17, 29, 30], [9, 12, 18, 20, 29]]
def leftK29 : List (List N) := [[9, 12, 18, 24, 29], [9, 12, 18, 29, 30]]
def leftK30 : List (List N) := [[9, 12, 20, 23, 29], [9, 12, 20, 24, 29]]
def leftK31 : List (List N) := [[9, 12, 20, 27, 29], [9, 12, 20, 29, 30]]
def leftK32 : List (List N) := [[9, 12, 23, 24, 29], [9, 12, 23, 29, 30]]
def leftK33 : List (List N) := [[9, 12, 24, 27, 29], [9, 12, 24, 29, 30]]
def leftK34 : List (List N) := [[9, 12, 27, 29, 30], [9, 15, 20, 24, 29]]
def leftK35 : List (List N) := [[9, 15, 20, 29, 30], [9, 15, 24, 29, 30]]
def leftK36 : List (List N) := [[10, 12, 15, 20, 29], [10, 12, 15, 24, 29]]
def leftK37 : List (List N) := [[10, 12, 15, 29, 30], [12, 15, 17, 20, 29]]
def leftK38 : List (List N) := [[12, 15, 17, 24, 29], [12, 15, 17, 29, 30]]
def leftK39 : List (List N) := [[12, 15, 18, 20, 29], [12, 15, 18, 24, 29]]
def leftK40 : List (List N) := [[12, 15, 18, 29, 30], [12, 15, 20, 23, 29]]
def leftK41 : List (List N) := [[12, 15, 20, 24, 29], [12, 15, 20, 27, 29]]
def leftK42 : List (List N) := [[12, 15, 20, 29, 30], [12, 15, 23, 24, 29]]
def leftK43 : List (List N) := [[12, 15, 23, 29, 30], [12, 15, 24, 27, 29]]
def leftK44 : List (List N) := [[12, 15, 24, 29, 30], [12, 15, 27, 29, 30]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK : pool 268443657 false 5 = (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33 ++ leftK34 ++ leftK35 ++ leftK36 ++ leftK37 ++ leftK38 ++ leftK39 ++ leftK40 ++ leftK41 ++ leftK42 ++ leftK43 ++ leftK44) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK : pool 268443657 true 5 = rightK := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem groupOK : iso268443657.all (fun t => decide (Rule 268443657 t)) := by decide +kernel
def clues0 := refs25 180 10 0x21000012a0001950000000180c00064e04000000898000424000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0 : Segment leftIds iso268443657 (grid leftK0 rightK) clues0 := by decide +kernel
def clues1 := refs25 180 22 0x120a008d09001188000043c08000001100000868012c1c001616000504000e82800000000181000420c003304001b820000c1000020c020202020202040600098280008080800021002020200020000000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1 : Segment leftIds iso268443657 (grid leftK1 rightK) clues1 := by decide +kernel
def clues2 := refs25 180 15 0x3428006a7e00710f0005820009410000a08004f0a00018a8000418080000030e03000000418000208000000000004
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2 : Segment leftIds iso268443657 (grid leftK2 rightK) clues2 := by decide +kernel
def clues3 := refs25 180 16 0x6850019c98001216003b15000f830002c10003a1000010603000000c2400022c00010f02000000418000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3 : Segment leftIds iso268443657 (grid leftK3 rightK) clues3 := by decide +kernel
end Q6TwoAxis.Mid25.D268443657
namespace Q6TwoAxis.Mid25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem joinGrid {ids ts : List Nat} {l k : List (List N)} {r s : List Nat}
    (a : Segment ids ts l r) (b : Segment ids ts k s) :
    Segment ids ts (l ++ k) (r ++ s) := by
  unfold Segment at *
  rw [List.length_append,List.length_append,List.zip_append a.1,List.all_append,a.1,b.1,a.2,b.2]
  exact ⟨rfl,rfl⟩
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem joinRight {ids ts : List Nat} {l r s : List (List N)} {i j : List Nat}
    (a : Segment ids ts (grid l r) i) (b : Segment ids ts (grid l s) j) (hl : l.length = 1) :
    Segment ids ts (grid l (r ++ s)) (i ++ j) := by
  have e : grid l (r ++ s) = grid l r ++ grid l s := by
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hl
    simp [hx,grid]
  rw [e]
  exact joinGrid a b
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer
inductive Keys where
  | tip (v : Nat)
  | fork (p : Nat) (l r : Keys)

def Keys.vals : Keys → List Nat
  | .tip v => [v]
  | .fork _ l r => l.vals ++ r.vals

def Keys.has (n : Nat) : Keys → Bool
  | .tip v => n == v
  | .fork p l r => if n < p then l.has n else r.has n

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem Keys.sound (n : Nat) (t : Keys) (h : t.has n) : n ∈ t.vals := by
  induction t with
  | tip v => simpa [has,vals] using h
  | fork p l r il ir =>
    rw [vals,List.mem_append]
    rw [has] at h
    split at h
    · exact Or.inl (il h)
    · exact Or.inr (ir h)

def indexedRow (t : Keys) (ts : List Nat) (l : List N) (j : Nat) : Bool :=
  match ts[j]? with
  | none => false
  | some a => t.has (bitmap a l)

def indexedSegment (t : Keys) (ts : List Nat) (ls : List (List N)) (refs : List Nat) : Bool :=
  ls.length == refs.length && (ls.zip refs).all (fun p => indexedRow t ts p.1 p.2)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem fromIndex {t : Keys} {ids ts : List Nat} {ls : List (List N)} {refs : List Nat}
    (eq : t.vals = ids) (ok : indexedSegment t ts ls refs) : Segment ids ts ls refs := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨beq_iff_eq.mp len,List.all_eq_true.mpr ?_⟩
  intro p hp
  have h := List.all_eq_true.mp all p hp
  change indexedRow t ts p.1 p.2 = true at h
  change rowM ids ts p.1 p.2 = true
  unfold indexedRow at h
  unfold rowM
  cases e : ts[p.2]? with
  | none => simp [e] at h
  | some a =>
    rw [e] at h
    exact List.contains_iff_mem.mpr (eq ▸ Keys.sound (bitmap a p.1) t h)
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer
def Keys.readAt (x : Nat) : Keys → Nat
  | .tip v => v
  | .fork p l r => if x < p then l.readAt x else r.readAt x

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem Keys.memRead (x : Nat) (t : Keys) : t.readAt x ∈ t.vals := by
  induction t with
  | tip v => simp [readAt,vals]
  | fork p a b ha hb =>
    rw [vals,List.mem_append, readAt]
    split
    · exact Or.inl ha
    · exact Or.inr hb

def hintedRow (t h : Keys) (ts : List Nat) (l : List N) (j : Nat) : Bool :=
  match ts[j]? with
  | none => false
  | some a => t.readAt (h.readAt (bitmap a l)) == bitmap a l

def hintedSegment (t h : Keys) (ts : List Nat) (ls : List (List N)) (refs : List Nat) : Bool :=
  ls.length == refs.length && (ls.zip refs).all (fun p => hintedRow t h ts p.1 p.2)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem fromHint {t h : Keys} {ids ts : List Nat} {ls : List (List N)} {refs : List Nat}
    (eq : t.vals = ids) (ok : hintedSegment t h ts ls refs) : Segment ids ts ls refs := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨beq_iff_eq.mp len,List.all_eq_true.mpr ?_⟩
  intro p hp
  have test := List.all_eq_true.mp all p hp
  change hintedRow t h ts p.1 p.2 = true at test
  change rowM ids ts p.1 p.2 = true
  unfold hintedRow at test
  unfold rowM
  cases e : ts[p.2]? with
  | none => simp [e] at test
  | some a =>
    rw [e] at test
    have mem := Keys.memRead (h.readAt (bitmap a p.1)) t
    rw [beq_iff_eq.mp test,eq] at mem
    exact List.contains_iff_mem.mpr mem
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25.D268443657
def raw : Keys := (.fork 1039 (.fork 519 (.fork 259 (.fork 129 (.fork 64 (.fork 32 (.fork 16 (.fork 8 (.fork 4 (.fork 2 (.fork 1 (.tip 537924086) (.tip 537925878)) (.fork 3 (.tip 537940214) (.tip 537989366))) (.fork 6 (.fork 5 (.tip 538448118) (.tip 540020982)) (.fork 7 (.tip 542118134) (.tip 571478262)))) (.fork 12 (.fork 10 (.fork 9 (.tip 605032694) (.tip 2685407478)) (.fork 11 (.tip 537926006) (.tip 538448246))) (.fork 14 (.fork 13 (.tip 537942134) (.tip 537991286)) (.fork 15 (.tip 538450038) (.tip 540022902))))) (.fork 24 (.fork 20 (.fork 18 (.fork 17 (.tip 542120054) (.tip 571480182)) (.fork 19 (.tip 605034614) (.tip 2685409398))) (.fork 22 (.fork 21 (.tip 538464374) (.tip 538513526)) (.fork 23 (.tip 540545142) (.tip 542642294)))) (.fork 28 (.fork 26 (.fork 25 (.tip 572002422) (.tip 605556854)) (.fork 27 (.tip 2685931638) (.tip 537926118))) (.fork 30 (.fork 29 (.tip 537940454) (.tip 537989606)) (.fork 31 (.tip 538448358) (.tip 540021222)))))) (.fork 48 (.fork 40 (.fork 36 (.fork 34 (.fork 33 (.tip 542118374) (.tip 571478502)) (.fork 35 (.tip 605032934) (.tip 2685407718))) (.fork 38 (.fork 37 (.tip 537991398) (.tip 538005734)) (.fork 39 (.tip 538513638) (.tip 540086502)))) (.fork 44 (.fork 42 (.fork 41 (.tip 542183654) (.tip 571543782)) (.fork 43 (.tip 605098214) (.tip 2685472998))) (.fork 46 (.fork 45 (.tip 537942374) (.tip 537991526)) (.fork 47 (.tip 538450278) (.tip 540023142))))) (.fork 56 (.fork 52 (.fork 50 (.fork 49 (.tip 542120294) (.tip 571480422)) (.fork 51 (.tip 605034854) (.tip 2685409638))) (.fork 54 (.fork 53 (.tip 538464614) (.tip 538513766)) (.fork 55 (.tip 540545382) (.tip 542642534)))) (.fork 60 (.fork 58 (.fork 57 (.tip 572002662) (.tip 605557094)) (.fork 59 (.tip 2685931878) (.tip 538007654))) (.fork 62 (.fork 61 (.tip 538515558) (.tip 540088422)) (.fork 63 (.tip 542185574) (.tip 571545702))))))) (.fork 96 (.fork 80 (.fork 72 (.fork 68 (.fork 66 (.fork 65 (.tip 605100134) (.tip 2685474918)) (.fork 67 (.tip 538529894) (.tip 540610662))) (.fork 70 (.fork 69 (.tip 542707814) (.tip 572067942)) (.fork 71 (.tip 605622374) (.tip 2685997158)))) (.fork 76 (.fork 74 (.fork 73 (.tip 537926130) (.tip 538448370)) (.fork 75 (.tip 537991410) (.tip 538513650))) (.fork 78 (.fork 77 (.tip 538450290) (.tip 538515570)) (.fork 79 (.tip 537991650) (.tip 538513890))))) (.fork 88 (.fork 84 (.fork 82 (.fork 81 (.tip 538515810) (.tip 537926132)) (.fork 83 (.tip 538448372) (.tip 537991412))) (.fork 86 (.fork 85 (.tip 538513652) (.tip 538450292)) (.fork 87 (.tip 538515572) (.tip 537991652)))) (.fork 92 (.fork 90 (.fork 89 (.tip 538513892) (.tip 538515812)) (.fork 91 (.tip 553652726) (.tip 553654518))) (.fork 94 (.fork 93 (.tip 553668854) (.tip 553718006)) (.fork 95 (.tip 554176758) (.tip 557846774)))))) (.fork 112 (.fork 104 (.fork 100 (.fork 98 (.fork 97 (.tip 587206902) (.tip 620761334)) (.fork 99 (.tip 2701136118) (.tip 553654646))) (.fork 102 (.fork 101 (.tip 554176886) (.tip 553670774)) (.fork 103 (.tip 553719926) (.tip 554178678)))) (.fork 108 (.fork 106 (.fork 105 (.tip 555751542) (.tip 557848694)) (.fork 107 (.tip 587208822) (.tip 620763254))) (.fork 110 (.fork 109 (.tip 2701138038) (.tip 554193014)) (.fork 111 (.tip 554242166) (.tip 556273782))))) (.fork 120 (.fork 116 (.fork 114 (.fork 113 (.tip 558370934) (.tip 587731062)) (.fork 115 (.tip 621285494) (.tip 2701660278))) (.fork 118 (.fork 117 (.tip 553654758) (.tip 553669094)) (.fork 119 (.tip 553718246) (.tip 554176998)))) (.fork 124 (.fork 122 (.fork 121 (.tip 555749862) (.tip 557847014)) (.fork 123 (.tip 587207142) (.tip 620761574))) (.fork 126 (.fork 125 (.tip 2701136358) (.tip 553720038)) (.fork 127 (.tip 553734374) (.fork 128 (.tip 554242278) (.tip 555815142))))))))) (.fork 194 (.fork 161 (.fork 145 (.fork 137 (.fork 133 (.fork 131 (.fork 130 (.tip 557912294) (.tip 587272422)) (.fork 132 (.tip 620826854) (.tip 2701201638))) (.fork 135 (.fork 134 (.tip 553671014) (.tip 553720166)) (.fork 136 (.tip 554178918) (.tip 555751782)))) (.fork 141 (.fork 139 (.fork 138 (.tip 557848934) (.tip 620763494)) (.fork 140 (.tip 2701138278) (.tip 554193254))) (.fork 143 (.fork 142 (.tip 554242406) (.tip 556274022)) (.fork 144 (.tip 558371174) (.tip 587731302))))) (.fork 153 (.fork 149 (.fork 147 (.fork 146 (.tip 621285734) (.tip 2701660518)) (.fork 148 (.tip 553736294) (.tip 554244198))) (.fork 151 (.fork 150 (.tip 555817062) (.tip 557914214)) (.fork 152 (.tip 587274342) (.tip 620828774)))) (.fork 157 (.fork 155 (.fork 154 (.tip 2701203558) (.tip 554258534)) (.fork 156 (.tip 556339302) (.tip 558436454))) (.fork 159 (.fork 158 (.tip 587796582) (.tip 621351014)) (.fork 160 (.tip 2701725798) (.tip 553654770)))))) (.fork 177 (.fork 169 (.fork 165 (.fork 163 (.fork 162 (.tip 554177010) (.tip 553720050)) (.fork 164 (.tip 554242290) (.tip 554178930))) (.fork 167 (.fork 166 (.tip 554244210) (.tip 553720290)) (.fork 168 (.tip 554242530) (.tip 554244450)))) (.fork 173 (.fork 171 (.fork 170 (.tip 553654772) (.tip 554177012)) (.fork 172 (.tip 553720052) (.tip 554242292))) (.fork 175 (.fork 174 (.tip 554178932) (.tip 554244212)) (.fork 176 (.tip 553720292) (.tip 554242532))))) (.fork 185 (.fork 181 (.fork 179 (.fork 178 (.tip 554244452) (.tip 1610617334)) (.fork 180 (.tip 1610619126) (.tip 1610633462))) (.fork 183 (.fork 182 (.tip 1610682614) (.tip 1611141366)) (.fork 184 (.tip 1614811382) (.tip 1644171510)))) (.fork 189 (.fork 187 (.fork 186 (.tip 1677725942) (.tip 3758100726)) (.fork 188 (.tip 1610619254) (.tip 1611141494))) (.fork 191 (.fork 190 (.tip 1610635382) (.tip 1610684534)) (.fork 192 (.tip 1611143286) (.fork 193 (.tip 1614813302) (.tip 1644173430)))))))) (.fork 226 (.fork 210 (.fork 202 (.fork 198 (.fork 196 (.fork 195 (.tip 1677727862) (.tip 3758102646)) (.fork 197 (.tip 1611157622) (.tip 1611206774))) (.fork 200 (.fork 199 (.tip 1613238390) (.tip 1615335542)) (.fork 201 (.tip 1644695670) (.tip 1678250102)))) (.fork 206 (.fork 204 (.fork 203 (.tip 3758624886) (.tip 1610619366)) (.fork 205 (.tip 1610633702) (.tip 1610682854))) (.fork 208 (.fork 207 (.tip 1611141606) (.tip 1612714470)) (.fork 209 (.tip 1614811622) (.tip 1677726182))))) (.fork 218 (.fork 214 (.fork 212 (.fork 211 (.tip 3758100966) (.tip 1610684646)) (.fork 213 (.tip 1610698982) (.tip 1611206886))) (.fork 216 (.fork 215 (.tip 1612779750) (.tip 1614876902)) (.fork 217 (.tip 1644237030) (.tip 1677791462)))) (.fork 222 (.fork 220 (.fork 219 (.tip 3758166246) (.tip 1610635622)) (.fork 221 (.tip 1610684774) (.tip 1611143526))) (.fork 224 (.fork 223 (.tip 1612716390) (.tip 1614813542)) (.fork 225 (.tip 1677728102) (.tip 3758102886)))))) (.fork 242 (.fork 234 (.fork 230 (.fork 228 (.fork 227 (.tip 1611157862) (.tip 1611207014)) (.fork 229 (.tip 1613238630) (.tip 1615335782))) (.fork 232 (.fork 231 (.tip 1644695910) (.tip 1678250342)) (.fork 233 (.tip 3758625126) (.tip 1610700902)))) (.fork 238 (.fork 236 (.fork 235 (.tip 1611208806) (.tip 1612781670)) (.fork 237 (.tip 1614878822) (.tip 1644238950))) (.fork 240 (.fork 239 (.tip 1677793382) (.tip 3758168166)) (.fork 241 (.tip 1611223142) (.tip 1613303910))))) (.fork 250 (.fork 246 (.fork 244 (.fork 243 (.tip 1615401062) (.tip 1644761190)) (.fork 245 (.tip 1678315622) (.tip 3758690406))) (.fork 248 (.fork 247 (.tip 1610619378) (.tip 1611141618)) (.fork 249 (.tip 1610684658) (.tip 1611206898)))) (.fork 254 (.fork 252 (.fork 251 (.tip 1611143538) (.tip 1611208818)) (.fork 253 (.tip 1610684898) (.tip 1611207138))) (.fork 256 (.fork 255 (.tip 1611209058) (.tip 1610619380)) (.fork 257 (.tip 1611141620) (.fork 258 (.tip 1610684660) (.tip 1611206900)))))))))) (.fork 389 (.fork 324 (.fork 291 (.fork 275 (.fork 267 (.fork 263 (.fork 261 (.fork 260 (.tip 1611143540) (.tip 1611208820)) (.fork 262 (.tip 1610684900) (.tip 1611207140))) (.fork 265 (.fork 264 (.tip 1611209060) (.tip 17830838)) (.fork 266 (.tip 17832630) (.tip 17846966)))) (.fork 271 (.fork 269 (.fork 268 (.tip 17896118) (.tip 18354870)) (.fork 270 (.tip 22024886) (.tip 51385014))) (.fork 273 (.fork 272 (.tip 84939446) (.tip 2165314230)) (.fork 274 (.tip 18354998) (.tip 17848886))))) (.fork 283 (.fork 279 (.fork 277 (.fork 276 (.tip 17898038) (.tip 18356790)) (.fork 278 (.tip 22026806) (.tip 51386934))) (.fork 281 (.fork 280 (.tip 84941366) (.tip 2165316150)) (.fork 282 (.tip 18371126) (.tip 18420278)))) (.fork 287 (.fork 285 (.fork 284 (.tip 22549046) (.tip 51909174)) (.fork 286 (.tip 85463606) (.tip 2165838390))) (.fork 289 (.fork 288 (.tip 17898150) (.tip 17912486)) (.fork 290 (.tip 18420390) (.tip 19993254)))))) (.fork 307 (.fork 299 (.fork 295 (.fork 293 (.fork 292 (.tip 22090406) (.tip 51450534)) (.fork 294 (.tip 85004966) (.tip 2165379750))) (.fork 297 (.fork 296 (.tip 18436646) (.tip 20517414)) (.fork 298 (.tip 22614566) (.tip 2165903910)))) (.fork 303 (.fork 301 (.fork 300 (.tip 17832882) (.tip 18355122)) (.fork 302 (.tip 17898162) (.tip 18420402))) (.fork 305 (.fork 304 (.tip 18422322) (.tip 17832884)) (.fork 306 (.tip 18355124) (.tip 17898164))))) (.fork 315 (.fork 311 (.fork 309 (.fork 308 (.tip 18420404) (.tip 18422324)) (.fork 310 (.tip 537924534) (.tip 537926326))) (.fork 313 (.fork 312 (.tip 537940662) (.tip 537989814)) (.fork 314 (.tip 538448566) (.tip 542118582)))) (.fork 319 (.fork 317 (.fork 316 (.tip 571478710) (.tip 605033142)) (.fork 318 (.tip 2685407926) (.tip 537926454))) (.fork 321 (.fork 320 (.tip 538448694) (.tip 537942582)) (.fork 322 (.tip 537991734) (.fork 323 (.tip 538450486) (.tip 542120502)))))))) (.fork 356 (.fork 340 (.fork 332 (.fork 328 (.fork 326 (.fork 325 (.tip 571480630) (.tip 605035062)) (.fork 327 (.tip 2685409846) (.tip 538464822))) (.fork 330 (.fork 329 (.tip 538513974) (.tip 542642742)) (.fork 331 (.tip 572002870) (.tip 605557302)))) (.fork 336 (.fork 334 (.fork 333 (.tip 2685932086) (.tip 537926566)) (.fork 335 (.tip 537940902) (.tip 537990054))) (.fork 338 (.fork 337 (.tip 538448806) (.tip 540021670)) (.fork 339 (.tip 542118822) (.tip 605033382))))) (.fork 348 (.fork 344 (.fork 342 (.fork 341 (.tip 2685408166) (.tip 537991846)) (.fork 343 (.tip 538006182) (.tip 538514086))) (.fork 346 (.fork 345 (.tip 540086950) (.tip 542184102)) (.fork 347 (.tip 571544230) (.tip 605098662)))) (.fork 352 (.fork 350 (.fork 349 (.tip 2685473446) (.tip 537942822)) (.fork 351 (.tip 537991974) (.tip 538450726))) (.fork 354 (.fork 353 (.tip 540023590) (.tip 542120742)) (.fork 355 (.tip 605035302) (.tip 2685410086)))))) (.fork 372 (.fork 364 (.fork 360 (.fork 358 (.fork 357 (.tip 538465062) (.tip 538514214)) (.fork 359 (.tip 540545830) (.tip 542642982))) (.fork 362 (.fork 361 (.tip 605557542) (.tip 2685932326)) (.fork 363 (.tip 538008102) (.tip 538516006)))) (.fork 368 (.fork 366 (.fork 365 (.tip 540088870) (.tip 542186022)) (.fork 367 (.tip 571546150) (.tip 605100582))) (.fork 370 (.fork 369 (.tip 2685475366) (.tip 538530342)) (.fork 371 (.tip 540611110) (.tip 542708262))))) (.fork 380 (.fork 376 (.fork 374 (.fork 373 (.tip 572068390) (.tip 605622822)) (.fork 375 (.tip 2685997606) (.tip 538448818))) (.fork 378 (.fork 377 (.tip 537991858) (.tip 538514098)) (.fork 379 (.tip 538450738) (.tip 538516018)))) (.fork 384 (.fork 382 (.fork 381 (.tip 537992098) (.tip 538514338)) (.fork 383 (.tip 538516258) (.tip 537926580))) (.fork 386 (.fork 385 (.tip 538448820) (.tip 537991860)) (.fork 387 (.tip 538514100) (.fork 388 (.tip 538450740) (.tip 538516020))))))))) (.fork 454 (.fork 421 (.fork 405 (.fork 397 (.fork 393 (.fork 391 (.fork 390 (.tip 537992100) (.tip 538514340)) (.fork 392 (.tip 538516260) (.tip 1074797238))) (.fork 395 (.fork 394 (.tip 1074811574) (.tip 1074860726)) (.fork 396 (.tip 1075319478) (.tip 1078989494)))) (.fork 401 (.fork 399 (.fork 398 (.tip 1108349622) (.tip 1141904054)) (.fork 400 (.tip 3222278838) (.tip 1075319606))) (.fork 403 (.fork 402 (.tip 1074813494) (.tip 1074862646)) (.fork 404 (.tip 1075321398) (.tip 1078991414))))) (.fork 413 (.fork 409 (.fork 407 (.fork 406 (.tip 1108351542) (.tip 1141905974)) (.fork 408 (.tip 3222280758) (.tip 1075335734))) (.fork 411 (.fork 410 (.tip 1075384886) (.tip 1079513654)) (.fork 412 (.tip 1108873782) (.tip 1142428214)))) (.fork 417 (.fork 415 (.fork 414 (.tip 3222802998) (.tip 1074797478)) (.fork 416 (.tip 1074811814) (.tip 1074860966))) (.fork 419 (.fork 418 (.tip 1075319718) (.tip 1076892582)) (.fork 420 (.tip 1078989734) (.tip 1141904294)))))) (.fork 437 (.fork 429 (.fork 425 (.fork 423 (.fork 422 (.tip 3222279078) (.tip 1074862758)) (.fork 424 (.tip 1074877094) (.tip 1075384998))) (.fork 427 (.fork 426 (.tip 1076957862) (.tip 1079055014)) (.fork 428 (.tip 1108415142) (.tip 1141969574)))) (.fork 433 (.fork 431 (.fork 430 (.tip 3222344358) (.tip 1074813734)) (.fork 432 (.tip 1074862886) (.tip 1075321638))) (.fork 435 (.fork 434 (.tip 1076894502) (.tip 1078991654)) (.fork 436 (.tip 1141906214) (.tip 3222280998))))) (.fork 445 (.fork 441 (.fork 439 (.fork 438 (.tip 1075335974) (.tip 1075385126)) (.fork 440 (.tip 1077416742) (.tip 1079513894))) (.fork 443 (.fork 442 (.tip 1142428454) (.tip 3222803238)) (.fork 444 (.tip 1074879014) (.tip 1075386918)))) (.fork 449 (.fork 447 (.fork 446 (.tip 1076959782) (.tip 1079056934)) (.fork 448 (.tip 1108417062) (.tip 1141971494))) (.fork 451 (.fork 450 (.tip 3222346278) (.tip 1075401254)) (.fork 452 (.tip 1077482022) (.fork 453 (.tip 1079579174) (.tip 1108939302)))))))) (.fork 486 (.fork 470 (.fork 462 (.fork 458 (.fork 456 (.fork 455 (.tip 1142493734) (.tip 3222868518)) (.fork 457 (.tip 1075319730) (.tip 1074862770))) (.fork 460 (.fork 459 (.tip 1075385010) (.tip 1075321650)) (.fork 461 (.tip 1075386930) (.tip 1074863010)))) (.fork 466 (.fork 464 (.fork 463 (.tip 1075385250) (.tip 1075387170)) (.fork 465 (.tip 1074797492) (.tip 1075319732))) (.fork 468 (.fork 467 (.tip 1074862772) (.tip 1075385012)) (.fork 469 (.tip 1075321652) (.tip 1075386932))))) (.fork 478 (.fork 474 (.fork 472 (.fork 471 (.tip 1074863012) (.tip 1075385252)) (.fork 473 (.tip 1075387172) (.tip 1610619574))) (.fork 476 (.fork 475 (.tip 1610633910) (.tip 1610683062)) (.fork 477 (.tip 1611141814) (.tip 1614811830)))) (.fork 482 (.fork 480 (.fork 479 (.tip 1644171958) (.tip 1677726390)) (.fork 481 (.tip 3758101174) (.tip 1611141942))) (.fork 484 (.fork 483 (.tip 1610635830) (.tip 1610684982)) (.fork 485 (.tip 1611143734) (.tip 1614813750)))))) (.fork 502 (.fork 494 (.fork 490 (.fork 488 (.fork 487 (.tip 1644173878) (.tip 1677728310)) (.fork 489 (.tip 3758103094) (.tip 1611158070))) (.fork 492 (.fork 491 (.tip 1611207222) (.tip 1615335990)) (.fork 493 (.tip 1644696118) (.tip 1678250550)))) (.fork 498 (.fork 496 (.fork 495 (.tip 3758625334) (.tip 1610685094)) (.fork 497 (.tip 1610699430) (.tip 1611207334))) (.fork 500 (.fork 499 (.tip 1612780198) (.tip 1614877350)) (.fork 501 (.tip 1644237478) (.tip 1677791910))))) (.fork 510 (.fork 506 (.fork 504 (.fork 503 (.tip 3758166694) (.tip 1611223590)) (.fork 505 (.tip 1613304358) (.tip 1615401510))) (.fork 508 (.fork 507 (.tip 3758690854) (.tip 1610685106)) (.fork 509 (.tip 1611207346) (.tip 1611209266)))) (.fork 514 (.fork 512 (.fork 511 (.tip 1610619828) (.tip 1611142068)) (.fork 513 (.tip 1610685108) (.tip 1611207348))) (.fork 516 (.fork 515 (.tip 1611209268) (.tip 554699446)) (.fork 517 (.tip 554713782) (.fork 518 (.tip 554762934) (.tip 555221686))))))))))) (.fork 779 (.fork 649 (.fork 584 (.fork 551 (.fork 535 (.fork 527 (.fork 523 (.fork 521 (.fork 520 (.tip 558891702) (.tip 588251830)) (.fork 522 (.tip 621806262) (.tip 2702181046))) (.fork 525 (.fork 524 (.tip 554715702) (.tip 554764854)) (.fork 526 (.tip 555223606) (.tip 558893622)))) (.fork 531 (.fork 529 (.fork 528 (.tip 588253750) (.tip 621808182)) (.fork 530 (.tip 2702182966) (.tip 555237942))) (.fork 533 (.fork 532 (.tip 555287094) (.tip 559415862)) (.fork 534 (.tip 588775990) (.tip 622330422))))) (.fork 543 (.fork 539 (.fork 537 (.fork 536 (.tip 2702705206) (.tip 554764966)) (.fork 538 (.tip 554779302) (.tip 555287206))) (.fork 541 (.fork 540 (.tip 556860070) (.tip 558957222)) (.fork 542 (.tip 588317350) (.tip 621871782)))) (.fork 547 (.fork 545 (.fork 544 (.tip 2702246566) (.tip 555303462)) (.fork 546 (.tip 557384230) (.tip 559481382))) (.fork 549 (.fork 548 (.tip 2702770726) (.tip 554764978)) (.fork 550 (.tip 555287218) (.tip 555289138)))))) (.fork 567 (.fork 559 (.fork 555 (.fork 553 (.fork 552 (.tip 554699700) (.tip 555221940)) (.fork 554 (.tip 554764980) (.tip 555287220))) (.fork 557 (.fork 556 (.tip 555289140) (.tip 1611664054)) (.fork 558 (.tip 1611678390) (.tip 1611727542)))) (.fork 563 (.fork 561 (.fork 560 (.tip 1612186294) (.tip 1615856310)) (.fork 562 (.tip 1645216438) (.tip 1678770870))) (.fork 565 (.fork 564 (.tip 3759145654) (.tip 1611680310)) (.fork 566 (.tip 1611729462) (.tip 1612188214))))) (.fork 575 (.fork 571 (.fork 569 (.fork 568 (.tip 1615858230) (.tip 1645218358)) (.fork 570 (.tip 1678772790) (.tip 3759147574))) (.fork 573 (.fork 572 (.tip 1612202550) (.tip 1612251702)) (.fork 574 (.tip 1616380470) (.tip 1645740598)))) (.fork 579 (.fork 577 (.fork 576 (.tip 1679295030) (.tip 3759669814)) (.fork 578 (.tip 1611664294) (.tip 1611678630))) (.fork 581 (.fork 580 (.tip 1611727782) (.tip 1612186534)) (.fork 582 (.tip 1613759398) (.fork 583 (.tip 1615856550) (.tip 1678771110)))))))) (.fork 616 (.fork 600 (.fork 592 (.fork 588 (.fork 586 (.fork 585 (.tip 3759145894) (.tip 1611729574)) (.fork 587 (.tip 1611743910) (.tip 1612251814))) (.fork 590 (.fork 589 (.tip 1613824678) (.tip 1615921830)) (.fork 591 (.tip 1645281958) (.tip 1678836390)))) (.fork 596 (.fork 594 (.fork 593 (.tip 3759211174) (.tip 1611680550)) (.fork 595 (.tip 1611729702) (.tip 1612188454))) (.fork 598 (.fork 597 (.tip 1613761318) (.tip 1615858470)) (.fork 599 (.tip 1678773030) (.tip 3759147814))))) (.fork 608 (.fork 604 (.fork 602 (.fork 601 (.tip 1612202790) (.tip 1612251942)) (.fork 603 (.tip 1614283558) (.tip 1616380710))) (.fork 606 (.fork 605 (.tip 1679295270) (.tip 3759670054)) (.fork 607 (.tip 1611745830) (.tip 1612253734)))) (.fork 612 (.fork 610 (.fork 609 (.tip 1613826598) (.tip 1615923750)) (.fork 611 (.tip 1645283878) (.tip 1678838310))) (.fork 614 (.fork 613 (.tip 3759213094) (.tip 1612268070)) (.fork 615 (.tip 1614348838) (.tip 1616445990)))))) (.fork 632 (.fork 624 (.fork 620 (.fork 618 (.fork 617 (.tip 1645806118) (.tip 1679360550)) (.fork 619 (.tip 3759735334) (.tip 1611729586))) (.fork 622 (.fork 621 (.tip 1612251826) (.tip 1612253746)) (.fork 623 (.tip 1611729826) (.tip 1612252066)))) (.fork 628 (.fork 626 (.fork 625 (.tip 1612253986) (.tip 1612186548)) (.fork 627 (.tip 1611729588) (.tip 1612251828))) (.fork 630 (.fork 629 (.tip 1612188468) (.tip 1612253748)) (.fork 631 (.tip 1611729828) (.tip 1612252068))))) (.fork 640 (.fork 636 (.fork 634 (.fork 633 (.tip 1612253988) (.tip 537926838)) (.fork 635 (.tip 537941174) (.tip 537990326))) (.fork 638 (.fork 637 (.tip 538449078) (.tip 542119094)) (.fork 639 (.tip 571479222) (.tip 605033654)))) (.fork 644 (.fork 642 (.fork 641 (.tip 2685408438) (.tip 537943094)) (.fork 643 (.tip 537992246) (.tip 538450998))) (.fork 646 (.fork 645 (.tip 542121014) (.tip 571481142)) (.fork 647 (.tip 605035574) (.fork 648 (.tip 2685410358) (.tip 538465334))))))))) (.fork 714 (.fork 681 (.fork 665 (.fork 657 (.fork 653 (.fork 651 (.fork 650 (.tip 538514486) (.tip 542643254)) (.fork 652 (.tip 572003382) (.tip 605557814))) (.fork 655 (.fork 654 (.tip 2685932598) (.tip 537927078)) (.fork 656 (.tip 537941414) (.tip 537990566)))) (.fork 661 (.fork 659 (.fork 658 (.tip 538449318) (.tip 540022182)) (.fork 660 (.tip 542119334) (.tip 605033894))) (.fork 663 (.fork 662 (.tip 2685408678) (.tip 537992358)) (.fork 664 (.tip 538006694) (.tip 538514598))))) (.fork 673 (.fork 669 (.fork 667 (.fork 666 (.tip 540087462) (.tip 542184614)) (.fork 668 (.tip 571544742) (.tip 605099174))) (.fork 671 (.fork 670 (.tip 2685473958) (.tip 537943334)) (.fork 672 (.tip 537992486) (.tip 538451238)))) (.fork 677 (.fork 675 (.fork 674 (.tip 540024102) (.tip 542121254)) (.fork 676 (.tip 605035814) (.tip 2685410598))) (.fork 679 (.fork 678 (.tip 538465574) (.tip 538514726)) (.fork 680 (.tip 540546342) (.tip 542643494)))))) (.fork 697 (.fork 689 (.fork 685 (.fork 683 (.fork 682 (.tip 605558054) (.tip 2685932838)) (.fork 684 (.tip 538008614) (.tip 538516518))) (.fork 687 (.fork 686 (.tip 540089382) (.tip 542186534)) (.fork 688 (.tip 571546662) (.tip 605101094)))) (.fork 693 (.fork 691 (.fork 690 (.tip 2685475878) (.tip 538530854)) (.fork 692 (.tip 540611622) (.tip 542708774))) (.fork 695 (.fork 694 (.tip 572068902) (.tip 605623334)) (.fork 696 (.tip 2685998118) (.tip 537992370))))) (.fork 705 (.fork 701 (.fork 699 (.fork 698 (.tip 538514610) (.tip 538516530)) (.fork 700 (.tip 537992610) (.tip 538514850))) (.fork 703 (.fork 702 (.tip 538516770) (.tip 537992372)) (.fork 704 (.tip 538514612) (.tip 538516532)))) (.fork 709 (.fork 707 (.fork 706 (.tip 537992612) (.tip 538514852)) (.fork 708 (.tip 538516772) (.tip 553655478))) (.fork 711 (.fork 710 (.tip 553669814) (.tip 553718966)) (.fork 712 (.tip 554177718) (.fork 713 (.tip 557847734) (.tip 620762294)))))))) (.fork 746 (.fork 730 (.fork 722 (.fork 718 (.fork 716 (.fork 715 (.tip 2701137078) (.tip 553671734)) (.fork 717 (.tip 553720886) (.tip 554179638))) (.fork 720 (.fork 719 (.tip 557849654) (.tip 587209782)) (.fork 721 (.tip 620764214) (.tip 2701138998)))) (.fork 726 (.fork 724 (.fork 723 (.tip 554193974) (.tip 554243126)) (.fork 725 (.tip 558371894) (.tip 587732022))) (.fork 728 (.fork 727 (.tip 621286454) (.tip 2701661238)) (.fork 729 (.tip 553655718) (.tip 553670054))))) (.fork 738 (.fork 734 (.fork 732 (.fork 731 (.tip 553719206) (.tip 554177958)) (.fork 733 (.tip 555750822) (.tip 557847974))) (.fork 736 (.fork 735 (.tip 620762534) (.tip 2701137318)) (.fork 737 (.tip 553720998) (.tip 553735334)))) (.fork 742 (.fork 740 (.fork 739 (.tip 554243238) (.tip 555816102)) (.fork 741 (.tip 557913254) (.tip 587273382))) (.fork 744 (.fork 743 (.tip 620827814) (.tip 2701202598)) (.fork 745 (.tip 553671974) (.tip 553721126)))))) (.fork 762 (.fork 754 (.fork 750 (.fork 748 (.fork 747 (.tip 554179878) (.tip 557849894)) (.fork 749 (.tip 620764454) (.tip 2701139238))) (.fork 752 (.fork 751 (.tip 554194214) (.tip 554243366)) (.fork 753 (.tip 556274982) (.tip 558372134)))) (.fork 758 (.fork 756 (.fork 755 (.tip 621286694) (.tip 2701661478)) (.fork 757 (.tip 553737254) (.tip 554245158))) (.fork 760 (.fork 759 (.tip 555818022) (.tip 557915174)) (.fork 761 (.tip 587275302) (.tip 620829734))))) (.fork 770 (.fork 766 (.fork 764 (.fork 763 (.tip 2701204518) (.tip 554259494)) (.fork 765 (.tip 556340262) (.tip 558437414))) (.fork 768 (.fork 767 (.tip 587797542) (.tip 621351974)) (.fork 769 (.tip 2701726758) (.tip 553721010)))) (.fork 774 (.fork 772 (.fork 771 (.tip 554243250) (.tip 554245170)) (.fork 773 (.tip 553721250) (.tip 554243490))) (.fork 776 (.fork 775 (.tip 554245410) (.tip 553721012)) (.fork 777 (.tip 554243252) (.fork 778 (.tip 554245172) (.tip 553721252)))))))))) (.fork 909 (.fork 844 (.fork 811 (.fork 795 (.fork 787 (.fork 783 (.fork 781 (.fork 780 (.tip 554243492) (.tip 554245412)) (.fork 782 (.tip 1610620086) (.tip 1610634422))) (.fork 785 (.fork 784 (.tip 1610683574) (.tip 1611142326)) (.fork 786 (.tip 1614812342) (.tip 1677726902)))) (.fork 791 (.fork 789 (.fork 788 (.tip 3758101686) (.tip 1610636342)) (.fork 790 (.tip 1610685494) (.tip 1611144246))) (.fork 793 (.fork 792 (.tip 1614814262) (.tip 1677728822)) (.fork 794 (.tip 3758103606) (.tip 1611158582))))) (.fork 803 (.fork 799 (.fork 797 (.fork 796 (.tip 1611207734) (.tip 1615336502)) (.fork 798 (.tip 1644696630) (.tip 1678251062))) (.fork 801 (.fork 800 (.tip 3758625846) (.tip 1610620326)) (.fork 802 (.tip 1610634662) (.tip 1610683814)))) (.fork 807 (.fork 805 (.fork 804 (.tip 1611142566) (.tip 1614812582)) (.fork 806 (.tip 1677727142) (.tip 3758101926))) (.fork 809 (.fork 808 (.tip 1610685606) (.tip 1610699942)) (.fork 810 (.tip 1611207846) (.tip 1612780710)))))) (.fork 827 (.fork 819 (.fork 815 (.fork 813 (.fork 812 (.tip 1614877862) (.tip 1644237990)) (.fork 814 (.tip 1677792422) (.tip 3758167206))) (.fork 817 (.fork 816 (.tip 1610636582) (.tip 1610685734)) (.fork 818 (.tip 1611144486) (.tip 1614814502)))) (.fork 823 (.fork 821 (.fork 820 (.tip 1677729062) (.tip 3758103846)) (.fork 822 (.tip 1611158822) (.tip 1611207974))) (.fork 825 (.fork 824 (.tip 1613239590) (.tip 1615336742)) (.fork 826 (.tip 1678251302) (.tip 3758626086))))) (.fork 835 (.fork 831 (.fork 829 (.fork 828 (.tip 1610701862) (.tip 1611209766)) (.fork 830 (.tip 1612782630) (.tip 1614879782))) (.fork 833 (.fork 832 (.tip 1644239910) (.tip 1677794342)) (.fork 834 (.tip 3758169126) (.tip 1611224102)))) (.fork 839 (.fork 837 (.fork 836 (.tip 1613304870) (.tip 1615402022)) (.fork 838 (.tip 1644762150) (.tip 1678316582))) (.fork 841 (.fork 840 (.tip 3758691366) (.tip 1610685618)) (.fork 842 (.tip 1611207858) (.fork 843 (.tip 1611209778) (.tip 1610685858)))))))) (.fork 876 (.fork 860 (.fork 852 (.fork 848 (.fork 846 (.fork 845 (.tip 1611208098) (.tip 1611210018)) (.fork 847 (.tip 1610685620) (.tip 1611207860))) (.fork 850 (.fork 849 (.tip 1611209780) (.tip 1610685860)) (.fork 851 (.tip 1611208100) (.tip 1611210020)))) (.fork 856 (.fork 854 (.fork 853 (.tip 17864886) (.tip 17879222)) (.fork 855 (.tip 17928374) (.tip 18387126))) (.fork 858 (.fork 857 (.tip 22057142) (.tip 84971702)) (.fork 859 (.tip 2165346486) (.tip 17881142))))) (.fork 868 (.fork 864 (.fork 862 (.fork 861 (.tip 17930294) (.tip 18389046)) (.fork 863 (.tip 22059062) (.tip 84973622))) (.fork 866 (.fork 865 (.tip 2165348406) (.tip 18403382)) (.fork 867 (.tip 18452534) (.tip 22581302)))) (.fork 872 (.fork 870 (.fork 869 (.tip 85495862) (.tip 2165870646)) (.fork 871 (.tip 17865126) (.tip 17879462))) (.fork 874 (.fork 873 (.tip 17928614) (.tip 18387366)) (.fork 875 (.tip 22057382) (.tip 84971942)))))) (.fork 892 (.fork 884 (.fork 880 (.fork 878 (.fork 877 (.tip 2165346726) (.tip 17930406)) (.fork 879 (.tip 17944742) (.tip 18452646))) (.fork 882 (.fork 881 (.tip 20025510) (.tip 22122662)) (.fork 883 (.tip 51482790) (.tip 85037222)))) (.fork 888 (.fork 886 (.fork 885 (.tip 2165412006) (.tip 17881382)) (.fork 887 (.tip 17930534) (.tip 18389286))) (.fork 890 (.fork 889 (.tip 22059302) (.tip 84973862)) (.fork 891 (.tip 2165348646) (.tip 18403622))))) (.fork 900 (.fork 896 (.fork 894 (.fork 893 (.tip 18452774) (.tip 22581542)) (.fork 895 (.tip 85496102) (.tip 2165870886))) (.fork 898 (.fork 897 (.tip 17946662) (.tip 18454566)) (.fork 899 (.tip 20027430) (.tip 22124582)))) (.fork 904 (.fork 902 (.fork 901 (.tip 51484710) (.tip 85039142)) (.fork 903 (.tip 2165413926) (.tip 18468902))) (.fork 906 (.fork 905 (.tip 20549670) (.tip 22646822)) (.fork 907 (.tip 52006950) (.fork 908 (.tip 85561382) (.tip 2165936166))))))))) (.fork 974 (.fork 941 (.fork 925 (.fork 917 (.fork 913 (.fork 911 (.fork 910 (.tip 17930418) (.tip 18452658)) (.fork 912 (.tip 18454578) (.tip 17930658))) (.fork 915 (.fork 914 (.tip 18452898) (.tip 18454818)) (.fork 916 (.tip 17930420) (.tip 18452660)))) (.fork 921 (.fork 919 (.fork 918 (.tip 18454580) (.tip 17930660)) (.fork 920 (.tip 18452900) (.tip 18454820))) (.fork 923 (.fork 922 (.tip 537958582) (.tip 537972918)) (.fork 924 (.tip 538022070) (.tip 538480822))))) (.fork 933 (.fork 929 (.fork 927 (.fork 926 (.tip 542150838) (.tip 605065398)) (.fork 928 (.tip 2685440182) (.tip 537974838))) (.fork 931 (.fork 930 (.tip 538023990) (.tip 538482742)) (.fork 932 (.tip 542152758) (.tip 605067318)))) (.fork 937 (.fork 935 (.fork 934 (.tip 2685442102) (.tip 538497078)) (.fork 936 (.tip 538546230) (.tip 542674998))) (.fork 939 (.fork 938 (.tip 605589558) (.tip 2685964342)) (.fork 940 (.tip 537958822) (.tip 537973158)))))) (.fork 957 (.fork 949 (.fork 945 (.fork 943 (.fork 942 (.tip 538022310) (.tip 538481062)) (.fork 944 (.tip 542151078) (.tip 605065638))) (.fork 947 (.fork 946 (.tip 2685440422) (.tip 538024102)) (.fork 948 (.tip 538038438) (.tip 538546342)))) (.fork 953 (.fork 951 (.fork 950 (.tip 540119206) (.tip 542216358)) (.fork 952 (.tip 571576486) (.tip 605130918))) (.fork 955 (.fork 954 (.tip 2685505702) (.tip 537975078)) (.fork 956 (.tip 538024230) (.tip 538482982))))) (.fork 965 (.fork 961 (.fork 959 (.fork 958 (.tip 542152998) (.tip 605067558)) (.fork 960 (.tip 2685442342) (.tip 538497318))) (.fork 963 (.fork 962 (.tip 538546470) (.tip 542675238)) (.fork 964 (.tip 605589798) (.tip 2685964582)))) (.fork 969 (.fork 967 (.fork 966 (.tip 538040358) (.tip 538548262)) (.fork 968 (.tip 540121126) (.tip 542218278))) (.fork 971 (.fork 970 (.tip 571578406) (.tip 605132838)) (.fork 972 (.tip 2685507622) (.fork 973 (.tip 538562598) (.tip 540643366)))))))) (.fork 1006 (.fork 990 (.fork 982 (.fork 978 (.fork 976 (.fork 975 (.tip 542740518) (.tip 572100646)) (.fork 977 (.tip 605655078) (.tip 2686029862))) (.fork 980 (.fork 979 (.tip 538546354) (.tip 538548274)) (.fork 981 (.tip 538546594) (.tip 538548514)))) (.fork 986 (.fork 984 (.fork 983 (.tip 538024116) (.tip 538546356)) (.fork 985 (.tip 538548276) (.tip 538024356))) (.fork 988 (.fork 987 (.tip 538546596) (.tip 538548516)) (.fork 989 (.tip 1074829494) (.tip 1074843830))))) (.fork 998 (.fork 994 (.fork 992 (.fork 991 (.tip 1075351734) (.tip 1079021750)) (.fork 993 (.tip 1141936310) (.tip 3222311094))) (.fork 996 (.fork 995 (.tip 1074845750) (.tip 1074894902)) (.fork 997 (.tip 1075353654) (.tip 1079023670)))) (.fork 1002 (.fork 1000 (.fork 999 (.tip 1141938230) (.tip 3222313014)) (.fork 1001 (.tip 1075367990) (.tip 1075417142))) (.fork 1004 (.fork 1003 (.tip 1079545910) (.tip 1142460470)) (.fork 1005 (.tip 3222835254) (.tip 1074829734)))))) (.fork 1022 (.fork 1014 (.fork 1010 (.fork 1008 (.fork 1007 (.tip 1074844070) (.tip 1074893222)) (.fork 1009 (.tip 1075351974) (.tip 1079021990))) (.fork 1012 (.fork 1011 (.tip 1141936550) (.tip 3222311334)) (.fork 1013 (.tip 1074895014) (.tip 1074909350)))) (.fork 1018 (.fork 1016 (.fork 1015 (.tip 1075417254) (.tip 1076990118)) (.fork 1017 (.tip 1079087270) (.tip 1108447398))) (.fork 1020 (.fork 1019 (.tip 1142001830) (.tip 3222376614)) (.fork 1021 (.tip 1074845990) (.tip 1075353894))))) (.fork 1030 (.fork 1026 (.fork 1024 (.fork 1023 (.tip 1079023910) (.tip 1141938470)) (.fork 1025 (.tip 3222313254) (.tip 1075368230))) (.fork 1028 (.fork 1027 (.tip 1075417382) (.tip 1079546150)) (.fork 1029 (.tip 1142460710) (.tip 3222835494)))) (.fork 1034 (.fork 1032 (.fork 1031 (.tip 1074911270) (.tip 1075419174)) (.fork 1033 (.tip 1076992038) (.tip 1079089190))) (.fork 1036 (.fork 1035 (.tip 1108449318) (.tip 1142003750)) (.fork 1037 (.tip 3222378534) (.fork 1038 (.tip 1075433510) (.tip 1077514278)))))))))))) (.fork 1559 (.fork 1299 (.fork 1169 (.fork 1104 (.fork 1071 (.fork 1055 (.fork 1047 (.fork 1043 (.fork 1041 (.fork 1040 (.tip 1079611430) (.tip 1108971558)) (.fork 1042 (.tip 1142525990) (.tip 3222900774))) (.fork 1045 (.fork 1044 (.tip 1075417266) (.tip 1075419186)) (.fork 1046 (.tip 1075417506) (.tip 1075419426)))) (.fork 1051 (.fork 1049 (.fork 1048 (.tip 1074895028) (.tip 1075417268)) (.fork 1050 (.tip 1075419188) (.tip 1074895268))) (.fork 1053 (.fork 1052 (.tip 1075417508) (.tip 1075419428)) (.fork 1054 (.tip 553687222) (.tip 553701558))))) (.fork 1063 (.fork 1059 (.fork 1057 (.fork 1056 (.tip 554209462) (.tip 557879478)) (.fork 1058 (.tip 620794038) (.tip 2701168822))) (.fork 1061 (.fork 1060 (.tip 553703478) (.tip 553752630)) (.fork 1062 (.tip 554211382) (.tip 557881398)))) (.fork 1067 (.fork 1065 (.fork 1064 (.tip 620795958) (.tip 2701170742)) (.fork 1066 (.tip 554225718) (.tip 554274870))) (.fork 1069 (.fork 1068 (.tip 558403638) (.tip 621318198)) (.fork 1070 (.tip 2701692982) (.tip 553687462)))))) (.fork 1087 (.fork 1079 (.fork 1075 (.fork 1073 (.fork 1072 (.tip 553701798) (.tip 553750950)) (.fork 1074 (.tip 554209702) (.tip 557879718))) (.fork 1077 (.fork 1076 (.tip 620794278) (.tip 2701169062)) (.fork 1078 (.tip 553752742) (.tip 553767078)))) (.fork 1083 (.fork 1081 (.fork 1080 (.tip 554274982) (.tip 555847846)) (.fork 1082 (.tip 557944998) (.tip 587305126))) (.fork 1085 (.fork 1084 (.tip 620859558) (.tip 2701234342)) (.fork 1086 (.tip 553703718) (.tip 554211622))))) (.fork 1095 (.fork 1091 (.fork 1089 (.fork 1088 (.tip 557881638) (.tip 620796198)) (.fork 1090 (.tip 2701170982) (.tip 554225958))) (.fork 1093 (.fork 1092 (.tip 554275110) (.tip 558403878)) (.fork 1094 (.tip 621318438) (.tip 2701693222)))) (.fork 1099 (.fork 1097 (.fork 1096 (.tip 553768998) (.tip 554276902)) (.fork 1098 (.tip 555849766) (.tip 557946918))) (.fork 1101 (.fork 1100 (.tip 587307046) (.tip 620861478)) (.fork 1102 (.tip 2701236262) (.fork 1103 (.tip 554291238) (.tip 556372006)))))))) (.fork 1136 (.fork 1120 (.fork 1112 (.fork 1108 (.fork 1106 (.fork 1105 (.tip 558469158) (.tip 587829286)) (.fork 1107 (.tip 621383718) (.tip 2701758502))) (.fork 1110 (.fork 1109 (.tip 554276914) (.tip 554275234)) (.fork 1111 (.tip 553752756) (.tip 554274996)))) (.fork 1116 (.fork 1114 (.fork 1113 (.tip 554276916) (.tip 553752996)) (.fork 1115 (.tip 554275236) (.tip 554277156))) (.fork 1118 (.fork 1117 (.tip 1090558134) (.tip 1090572470)) (.fork 1119 (.tip 1091080374) (.tip 1094750390))))) (.fork 1128 (.fork 1124 (.fork 1122 (.fork 1121 (.tip 1157664950) (.tip 3238039734)) (.fork 1123 (.tip 1090574390) (.tip 1091082294))) (.fork 1126 (.fork 1125 (.tip 1094752310) (.tip 1157666870)) (.fork 1127 (.tip 3238041654) (.tip 1091096630)))) (.fork 1132 (.fork 1130 (.fork 1129 (.tip 1091145782) (.tip 1095274550)) (.fork 1131 (.tip 1158189110) (.tip 3238563894))) (.fork 1134 (.fork 1133 (.tip 1090558374) (.tip 1090572710)) (.fork 1135 (.tip 1091080614) (.tip 1094750630)))))) (.fork 1152 (.fork 1144 (.fork 1140 (.fork 1138 (.fork 1137 (.tip 1157665190) (.tip 3238039974)) (.fork 1139 (.tip 1090623654) (.tip 1090637990))) (.fork 1142 (.fork 1141 (.tip 1091145894) (.tip 1092718758)) (.fork 1143 (.tip 1094815910) (.tip 1124176038)))) (.fork 1148 (.fork 1146 (.fork 1145 (.tip 1157730470) (.tip 3238105254)) (.fork 1147 (.tip 1090574630) (.tip 1091082534))) (.fork 1150 (.fork 1149 (.tip 1094752550) (.tip 1157667110)) (.fork 1151 (.tip 3238041894) (.tip 1091096870))))) (.fork 1160 (.fork 1156 (.fork 1154 (.fork 1153 (.tip 1091146022) (.tip 1095274790)) (.fork 1155 (.tip 1158189350) (.tip 3238564134))) (.fork 1158 (.fork 1157 (.tip 1090639910) (.tip 1091147814)) (.fork 1159 (.tip 1092720678) (.tip 1094817830)))) (.fork 1164 (.fork 1162 (.fork 1161 (.tip 1124177958) (.tip 1157732390)) (.fork 1163 (.tip 3238107174) (.tip 1091162150))) (.fork 1166 (.fork 1165 (.tip 1093242918) (.tip 1095340070)) (.fork 1167 (.tip 1124700198) (.fork 1168 (.tip 1158254630) (.tip 3238629414))))))))) (.fork 1234 (.fork 1201 (.fork 1185 (.fork 1177 (.fork 1173 (.fork 1171 (.fork 1170 (.tip 1091147826) (.tip 1091146146)) (.fork 1172 (.tip 1090623668) (.tip 1091145908))) (.fork 1175 (.fork 1174 (.tip 1091147828) (.tip 1090623908)) (.fork 1176 (.tip 1091146148) (.tip 1091148068)))) (.fork 1181 (.fork 1179 (.fork 1178 (.tip 1610651830) (.tip 1610666166)) (.fork 1180 (.tip 1611174070) (.tip 1614844086))) (.fork 1183 (.fork 1182 (.tip 1677758646) (.tip 3758133430)) (.fork 1184 (.tip 1610668086) (.tip 1611175990))))) (.fork 1193 (.fork 1189 (.fork 1187 (.fork 1186 (.tip 1614846006) (.tip 1677760566)) (.fork 1188 (.tip 3758135350) (.tip 1611190326))) (.fork 1191 (.fork 1190 (.tip 1611239478) (.tip 1615368246)) (.fork 1192 (.tip 1678282806) (.tip 3758657590)))) (.fork 1197 (.fork 1195 (.fork 1194 (.tip 1610652070) (.tip 1610666406)) (.fork 1196 (.tip 1611174310) (.tip 1614844326))) (.fork 1199 (.fork 1198 (.tip 1677758886) (.tip 3758133670)) (.fork 1200 (.tip 1610717350) (.tip 1610731686)))))) (.fork 1217 (.fork 1209 (.fork 1205 (.fork 1203 (.fork 1202 (.tip 1611239590) (.tip 1612812454)) (.fork 1204 (.tip 1614909606) (.tip 1644269734))) (.fork 1207 (.fork 1206 (.tip 1677824166) (.tip 3758198950)) (.fork 1208 (.tip 1610668326) (.tip 1611176230)))) (.fork 1213 (.fork 1211 (.fork 1210 (.tip 1614846246) (.tip 1677760806)) (.fork 1212 (.tip 3758135590) (.tip 1611190566))) (.fork 1215 (.fork 1214 (.tip 1611239718) (.tip 1615368486)) (.fork 1216 (.tip 1678283046) (.tip 3758657830))))) (.fork 1225 (.fork 1221 (.fork 1219 (.fork 1218 (.tip 1610733606) (.tip 1611241510)) (.fork 1220 (.tip 1612814374) (.tip 1614911526))) (.fork 1223 (.fork 1222 (.tip 1644271654) (.tip 1677826086)) (.fork 1224 (.tip 3758200870) (.tip 1611255846)))) (.fork 1229 (.fork 1227 (.fork 1226 (.tip 1613336614) (.tip 1615433766)) (.fork 1228 (.tip 1644793894) (.tip 1678348326))) (.fork 1231 (.fork 1230 (.tip 3758723110) (.tip 1610717364)) (.fork 1232 (.tip 1611239604) (.fork 1233 (.tip 1611241524) (.tip 1610717604)))))))) (.fork 1266 (.fork 1250 (.fork 1242 (.fork 1238 (.fork 1236 (.fork 1235 (.tip 1611239844) (.tip 1611241764)) (.fork 1237 (.tip 538056886) (.tip 538071222))) (.fork 1240 (.fork 1239 (.tip 538579126) (.tip 542249142)) (.fork 1241 (.tip 605163702) (.tip 2685538486)))) (.fork 1246 (.fork 1244 (.fork 1243 (.tip 538073142) (.tip 538581046)) (.fork 1245 (.tip 542251062) (.tip 605165622))) (.fork 1248 (.fork 1247 (.tip 2685540406) (.tip 538595382)) (.fork 1249 (.tip 542773302) (.tip 605687862))))) (.fork 1258 (.fork 1254 (.fork 1252 (.fork 1251 (.tip 2686062646) (.tip 538057126)) (.fork 1253 (.tip 538071462) (.tip 538579366))) (.fork 1256 (.fork 1255 (.tip 542249382) (.tip 605163942)) (.fork 1257 (.tip 2685538726) (.tip 538122406)))) (.fork 1262 (.fork 1260 (.fork 1259 (.tip 538136742) (.tip 538644646)) (.fork 1261 (.tip 540217510) (.tip 542314662))) (.fork 1264 (.fork 1263 (.tip 571674790) (.tip 605229222)) (.fork 1265 (.tip 2685604006) (.tip 538073382)))))) (.fork 1282 (.fork 1274 (.fork 1270 (.fork 1268 (.fork 1267 (.tip 538581286) (.tip 542251302)) (.fork 1269 (.tip 605165862) (.tip 2685540646))) (.fork 1272 (.fork 1271 (.tip 538595622) (.tip 542773542)) (.fork 1273 (.tip 605688102) (.tip 2686062886)))) (.fork 1278 (.fork 1276 (.fork 1275 (.tip 538138662) (.tip 538646566)) (.fork 1277 (.tip 540219430) (.tip 542316582))) (.fork 1280 (.fork 1279 (.tip 571676710) (.tip 605231142)) (.fork 1281 (.tip 2685605926) (.tip 538660902))))) (.fork 1290 (.fork 1286 (.fork 1284 (.fork 1283 (.tip 540741670) (.tip 542838822)) (.fork 1285 (.tip 572198950) (.tip 605753382))) (.fork 1288 (.fork 1287 (.tip 2686128166) (.tip 538122420)) (.fork 1289 (.tip 538644660) (.tip 538646580)))) (.fork 1294 (.fork 1292 (.fork 1291 (.tip 538122660) (.tip 538644900)) (.fork 1293 (.tip 538646820) (.tip 553785526))) (.fork 1296 (.fork 1295 (.tip 554307766) (.tip 557977782)) (.fork 1297 (.tip 620892342) (.fork 1298 (.tip 2701267126) (.tip 553801782)))))))))) (.fork 1429 (.fork 1364 (.fork 1331 (.fork 1315 (.fork 1307 (.fork 1303 (.fork 1301 (.fork 1300 (.tip 554309686) (.tip 557979702)) (.fork 1302 (.tip 620894262) (.tip 2701269046))) (.fork 1305 (.fork 1304 (.tip 554324022) (.tip 558501942)) (.fork 1306 (.tip 621416502) (.tip 2701791286)))) (.fork 1311 (.fork 1309 (.fork 1308 (.tip 553785766) (.tip 553800102)) (.fork 1310 (.tip 554308006) (.tip 557978022))) (.fork 1313 (.fork 1312 (.tip 620892582) (.tip 2701267366)) (.fork 1314 (.tip 553851046) (.tip 553865382))))) (.fork 1323 (.fork 1319 (.fork 1317 (.fork 1316 (.tip 554373286) (.tip 555946150)) (.fork 1318 (.tip 558043302) (.tip 587403430))) (.fork 1321 (.fork 1320 (.tip 620957862) (.tip 2701332646)) (.fork 1322 (.tip 554309926) (.tip 557979942)))) (.fork 1327 (.fork 1325 (.fork 1324 (.tip 620894502) (.tip 2701269286)) (.fork 1326 (.tip 554324262) (.tip 558502182))) (.fork 1329 (.fork 1328 (.tip 621416742) (.tip 2701791526)) (.fork 1330 (.tip 553867302) (.tip 554375206)))))) (.fork 1347 (.fork 1339 (.fork 1335 (.fork 1333 (.fork 1332 (.tip 555948070) (.tip 558045222)) (.fork 1334 (.tip 587405350) (.tip 620959782))) (.fork 1337 (.fork 1336 (.tip 2701334566) (.tip 554389542)) (.fork 1338 (.tip 556470310) (.tip 558567462)))) (.fork 1343 (.fork 1341 (.fork 1340 (.tip 587927590) (.tip 621482022)) (.fork 1342 (.tip 2701856806) (.tip 553851060))) (.fork 1345 (.fork 1344 (.tip 554373300) (.tip 554375220)) (.fork 1346 (.tip 553851300) (.tip 554373540))))) (.fork 1355 (.fork 1351 (.fork 1349 (.fork 1348 (.tip 554375460) (.tip 1610750134)) (.fork 1350 (.tip 1611272374) (.tip 1614942390))) (.fork 1353 (.fork 1352 (.tip 1677856950) (.tip 3758231734)) (.fork 1354 (.tip 1611274294) (.tip 1614944310)))) (.fork 1359 (.fork 1357 (.fork 1356 (.tip 1677858870) (.tip 3758233654)) (.fork 1358 (.tip 1611288630) (.tip 1615466550))) (.fork 1361 (.fork 1360 (.tip 1678381110) (.tip 3758755894)) (.fork 1362 (.tip 1610750374) (.fork 1363 (.tip 1611272614) (.tip 1614942630)))))))) (.fork 1396 (.fork 1380 (.fork 1372 (.fork 1368 (.fork 1366 (.fork 1365 (.tip 1677857190) (.tip 3758231974)) (.fork 1367 (.tip 1610815654) (.tip 1610829990))) (.fork 1370 (.fork 1369 (.tip 1611337894) (.tip 1612910758)) (.fork 1371 (.tip 1615007910) (.tip 1644368038)))) (.fork 1376 (.fork 1374 (.fork 1373 (.tip 1677922470) (.tip 3758297254)) (.fork 1375 (.tip 1611274534) (.tip 1614944550))) (.fork 1378 (.fork 1377 (.tip 1677859110) (.tip 3758233894)) (.fork 1379 (.tip 1611288870) (.tip 1615466790))))) (.fork 1388 (.fork 1384 (.fork 1382 (.fork 1381 (.tip 1678381350) (.tip 3758756134)) (.fork 1383 (.tip 1610831910) (.tip 1611339814))) (.fork 1386 (.fork 1385 (.tip 1612912678) (.tip 1615009830)) (.fork 1387 (.tip 1644369958) (.tip 1677924390)))) (.fork 1392 (.fork 1390 (.fork 1389 (.tip 3758299174) (.tip 1611354150)) (.fork 1391 (.tip 1613434918) (.tip 1615532070))) (.fork 1394 (.fork 1393 (.tip 1644892198) (.tip 1678446630)) (.fork 1395 (.tip 3758821414) (.tip 1610815668)))))) (.fork 1412 (.fork 1404 (.fork 1400 (.fork 1398 (.fork 1397 (.tip 1611337908) (.tip 1611339828)) (.fork 1399 (.tip 1610815908) (.tip 1611338148))) (.fork 1402 (.fork 1401 (.tip 1611340068) (.tip 538187958)) (.fork 1403 (.tip 538710198) (.tip 542380214)))) (.fork 1408 (.fork 1406 (.fork 1405 (.tip 605294774) (.tip 2685669558)) (.fork 1407 (.tip 538712118) (.tip 542382134))) (.fork 1410 (.fork 1409 (.tip 605296694) (.tip 2685671478)) (.fork 1411 (.tip 542904374) (.tip 605818934))))) (.fork 1420 (.fork 1416 (.fork 1414 (.fork 1413 (.tip 2686193718) (.tip 538188198)) (.fork 1415 (.tip 538710438) (.tip 542380454))) (.fork 1418 (.fork 1417 (.tip 605295014) (.tip 2685669798)) (.fork 1419 (.tip 538253478) (.tip 538267814)))) (.fork 1424 (.fork 1422 (.fork 1421 (.tip 538775718) (.tip 540348582)) (.fork 1423 (.tip 542445734) (.tip 571805862))) (.fork 1426 (.fork 1425 (.tip 605360294) (.tip 2685735078)) (.fork 1427 (.tip 538712358) (.fork 1428 (.tip 542382374) (.tip 605296934))))))))) (.fork 1494 (.fork 1461 (.fork 1445 (.fork 1437 (.fork 1433 (.fork 1431 (.fork 1430 (.tip 2685671718) (.tip 542904614)) (.fork 1432 (.tip 605819174) (.tip 2686193958))) (.fork 1435 (.fork 1434 (.tip 538269734) (.tip 538777638)) (.fork 1436 (.tip 540350502) (.tip 542447654)))) (.fork 1441 (.fork 1439 (.fork 1438 (.tip 571807782) (.tip 605362214)) (.fork 1440 (.tip 2685736998) (.tip 538791974))) (.fork 1443 (.fork 1442 (.tip 540872742) (.tip 542969894)) (.fork 1444 (.tip 572330022) (.tip 605884454))))) (.fork 1453 (.fork 1449 (.fork 1447 (.fork 1446 (.tip 2686259238) (.tip 538253492)) (.fork 1448 (.tip 538775732) (.tip 538777652))) (.fork 1451 (.fork 1450 (.tip 538253732) (.tip 538775972)) (.fork 1452 (.tip 538777892) (.tip 553916598)))) (.fork 1457 (.fork 1455 (.fork 1454 (.tip 554438838) (.tip 558108854)) (.fork 1456 (.tip 621023414) (.tip 554440758))) (.fork 1459 (.fork 1458 (.tip 558110774) (.tip 621025334)) (.fork 1460 (.tip 2701400118) (.tip 558633014)))))) (.fork 1477 (.fork 1469 (.fork 1465 (.fork 1463 (.fork 1462 (.tip 621547574) (.tip 2701922358)) (.fork 1464 (.tip 553916838) (.tip 554439078))) (.fork 1467 (.fork 1466 (.tip 558109094) (.tip 621023654)) (.fork 1468 (.tip 2701398438) (.tip 553982118)))) (.fork 1473 (.fork 1471 (.fork 1470 (.tip 553996454) (.tip 554504358)) (.fork 1472 (.tip 556077222) (.tip 558174374))) (.fork 1475 (.fork 1474 (.tip 587534502) (.tip 621088934)) (.fork 1476 (.tip 2701463718) (.tip 554440998))))) (.fork 1485 (.fork 1481 (.fork 1479 (.fork 1478 (.tip 558111014) (.tip 621025574)) (.fork 1480 (.tip 558633254) (.tip 621547814))) (.fork 1483 (.fork 1482 (.tip 2701922598) (.tip 553998374)) (.fork 1484 (.tip 554506278) (.tip 556079142)))) (.fork 1489 (.fork 1487 (.fork 1486 (.tip 558176294) (.tip 587536422)) (.fork 1488 (.tip 621090854) (.tip 2701465638))) (.fork 1491 (.fork 1490 (.tip 554520614) (.tip 556601382)) (.fork 1492 (.tip 558698534) (.fork 1493 (.tip 588058662) (.tip 621613094)))))))) (.fork 1526 (.fork 1510 (.fork 1502 (.fork 1498 (.fork 1496 (.fork 1495 (.tip 2701987878) (.tip 553982132)) (.fork 1497 (.tip 554504372) (.tip 554506292))) (.fork 1500 (.fork 1499 (.tip 553982372) (.tip 554504612)) (.fork 1501 (.tip 554506532) (.tip 1610881206)))) (.fork 1506 (.fork 1504 (.fork 1503 (.tip 1611403446) (.tip 1615073462)) (.fork 1505 (.tip 1677988022) (.tip 1611405366))) (.fork 1508 (.fork 1507 (.tip 1615075382) (.tip 1677989942)) (.fork 1509 (.tip 1615597622) (.tip 1678512182))))) (.fork 1518 (.fork 1514 (.fork 1512 (.fork 1511 (.tip 3758886966) (.tip 1610881446)) (.fork 1513 (.tip 1611403686) (.tip 1615073702))) (.fork 1516 (.fork 1515 (.tip 1677988262) (.tip 1610946726)) (.fork 1517 (.tip 1610961062) (.tip 1611468966)))) (.fork 1522 (.fork 1520 (.fork 1519 (.tip 1613041830) (.tip 1615138982)) (.fork 1521 (.tip 1644499110) (.tip 1678053542))) (.fork 1524 (.fork 1523 (.tip 3758428326) (.tip 1611405606)) (.fork 1525 (.tip 1615075622) (.tip 1677990182)))))) (.fork 1542 (.fork 1534 (.fork 1530 (.fork 1528 (.fork 1527 (.tip 1615597862) (.tip 1678512422)) (.fork 1529 (.tip 3758887206) (.tip 1610962982))) (.fork 1532 (.fork 1531 (.tip 1611470886) (.tip 1613043750)) (.fork 1533 (.tip 1615140902) (.tip 1644501030)))) (.fork 1538 (.fork 1536 (.fork 1535 (.tip 1678055462) (.tip 3758430246)) (.fork 1537 (.tip 1611485222) (.tip 1613565990))) (.fork 1540 (.fork 1539 (.tip 1615663142) (.tip 1645023270)) (.fork 1541 (.tip 1678577702) (.tip 3758952486))))) (.fork 1550 (.fork 1546 (.fork 1544 (.fork 1543 (.tip 1610946740) (.tip 1611468980)) (.fork 1545 (.tip 1611470900) (.tip 1610946980))) (.fork 1548 (.fork 1547 (.tip 1611469220) (.tip 1611471140)) (.fork 1549 (.tip 546314422) (.tip 546836662)))) (.fork 1554 (.fork 1552 (.fork 1551 (.tip 550506678) (.tip 613421238)) (.fork 1553 (.tip 546838582) (.tip 550508598))) (.fork 1556 (.fork 1555 (.tip 613423158) (.tip 551030838)) (.fork 1557 (.tip 613945398) (.fork 1558 (.tip 546314662) (.tip 546836902))))))))))) (.fork 1819 (.fork 1689 (.fork 1624 (.fork 1591 (.fork 1575 (.fork 1567 (.fork 1563 (.fork 1561 (.fork 1560 (.tip 550506918) (.tip 613421478)) (.fork 1562 (.tip 546379942) (.tip 546394278))) (.fork 1565 (.fork 1564 (.tip 546902182) (.tip 548475046)) (.fork 1566 (.tip 550572198) (.tip 579932326)))) (.fork 1571 (.fork 1569 (.fork 1568 (.tip 613486758) (.tip 2693861542)) (.fork 1570 (.tip 546838822) (.tip 550508838))) (.fork 1573 (.fork 1572 (.tip 613423398) (.tip 551031078)) (.fork 1574 (.tip 613945638) (.tip 546396198))))) (.fork 1583 (.fork 1579 (.fork 1577 (.fork 1576 (.tip 546904102) (.tip 548476966)) (.fork 1578 (.tip 550574118) (.tip 579934246))) (.fork 1581 (.fork 1580 (.tip 613488678) (.tip 2693863462)) (.fork 1582 (.tip 546918438) (.tip 548999206)))) (.fork 1587 (.fork 1585 (.fork 1584 (.tip 551096358) (.tip 580456486)) (.fork 1586 (.tip 614010918) (.tip 2694385702))) (.fork 1589 (.fork 1588 (.tip 546379956) (.tip 546902196)) (.fork 1590 (.tip 546904116) (.tip 546380196)))))) (.fork 1607 (.fork 1599 (.fork 1595 (.fork 1593 (.fork 1592 (.tip 546902436) (.tip 546904356)) (.fork 1594 (.tip 554703030) (.tip 555225270))) (.fork 1597 (.fork 1596 (.tip 621809846) (.tip 555227190)) (.fork 1598 (.tip 558897206) (.tip 621811766)))) (.fork 1603 (.fork 1601 (.fork 1600 (.tip 559419446) (.tip 622334006)) (.fork 1602 (.tip 554703270) (.tip 555225510))) (.fork 1605 (.fork 1604 (.tip 558895526) (.tip 621810086)) (.fork 1606 (.tip 554768550) (.tip 554782886))))) (.fork 1615 (.fork 1611 (.fork 1609 (.fork 1608 (.tip 555290790) (.tip 556863654)) (.fork 1610 (.tip 558960806) (.tip 588320934))) (.fork 1613 (.fork 1612 (.tip 621875366) (.tip 2702250150)) (.fork 1614 (.tip 555227430) (.tip 558897446)))) (.fork 1619 (.fork 1617 (.fork 1616 (.tip 559419686) (.tip 622334246)) (.fork 1618 (.tip 554784806) (.tip 555292710))) (.fork 1621 (.fork 1620 (.tip 556865574) (.tip 558962726)) (.fork 1622 (.tip 588322854) (.fork 1623 (.tip 621877286) (.tip 2702252070)))))))) (.fork 1656 (.fork 1640 (.fork 1632 (.fork 1628 (.fork 1626 (.fork 1625 (.tip 555307046) (.tip 557387814)) (.fork 1627 (.tip 559484966) (.tip 588845094))) (.fork 1630 (.fork 1629 (.tip 622399526) (.tip 2702774310)) (.fork 1631 (.tip 554768564) (.tip 555290804)))) (.fork 1636 (.fork 1634 (.fork 1633 (.tip 555292724) (.tip 554768804)) (.fork 1635 (.tip 555291044) (.tip 555292964))) (.fork 1638 (.fork 1637 (.tip 672665782) (.tip 739250358)) (.fork 1639 (.tip 672667702) (.tip 676337718))))) (.fork 1648 (.fork 1644 (.fork 1642 (.fork 1641 (.tip 739252278) (.tip 676859958)) (.fork 1643 (.tip 739774518) (.tip 672666022))) (.fork 1646 (.fork 1645 (.tip 676336038) (.tip 739250598)) (.fork 1647 (.tip 672209062) (.tip 672223398)))) (.fork 1652 (.fork 1650 (.fork 1649 (.tip 672731302) (.tip 674304166)) (.fork 1651 (.tip 676401318) (.tip 705761446))) (.fork 1654 (.fork 1653 (.tip 739315878) (.tip 2819690662)) (.fork 1655 (.tip 672667942) (.tip 676337958)))))) (.fork 1672 (.fork 1664 (.fork 1660 (.fork 1658 (.fork 1657 (.tip 676860198) (.tip 739774758)) (.fork 1659 (.tip 672225318) (.tip 672733222))) (.fork 1662 (.fork 1661 (.tip 674306086) (.tip 676403238)) (.fork 1663 (.tip 705763366) (.tip 739317798)))) (.fork 1668 (.fork 1666 (.fork 1665 (.tip 2819692582) (.tip 672747558)) (.fork 1667 (.tip 674828326) (.tip 676925478))) (.fork 1670 (.fork 1669 (.tip 706285606) (.tip 739840038)) (.fork 1671 (.tip 2820214822) (.tip 672209076))))) (.fork 1680 (.fork 1676 (.fork 1674 (.fork 1673 (.tip 672731316) (.tip 672733236)) (.fork 1675 (.tip 672209316) (.tip 672731556))) (.fork 1678 (.fork 1677 (.tip 672733476) (.tip 1612189878)) (.fork 1679 (.tip 1612191798) (.tip 1615861814)))) (.fork 1684 (.fork 1682 (.fork 1681 (.tip 1678776374) (.tip 1616384054)) (.fork 1683 (.tip 1679298614) (.tip 1612190118))) (.fork 1686 (.fork 1685 (.tip 1615860134) (.tip 1678774694)) (.fork 1687 (.tip 1611733158) (.fork 1688 (.tip 1611747494) (.tip 1612255398))))))))) (.fork 1754 (.fork 1721 (.fork 1705 (.fork 1697 (.fork 1693 (.fork 1691 (.fork 1690 (.tip 1613828262) (.tip 1615925414)) (.fork 1692 (.tip 1645285542) (.tip 1678839974))) (.fork 1695 (.fork 1694 (.tip 3759214758) (.tip 1612192038)) (.fork 1696 (.tip 1616384294) (.tip 1679298854)))) (.fork 1701 (.fork 1699 (.fork 1698 (.tip 1611749414) (.tip 1612257318)) (.fork 1700 (.tip 1613830182) (.tip 1615927334))) (.fork 1703 (.fork 1702 (.tip 1645287462) (.tip 1678841894)) (.fork 1704 (.tip 3759216678) (.tip 1612271654))))) (.fork 1713 (.fork 1709 (.fork 1707 (.fork 1706 (.tip 1614352422) (.tip 1616449574)) (.fork 1708 (.tip 1645809702) (.tip 1679364134))) (.fork 1711 (.fork 1710 (.tip 3759738918) (.tip 1611733172)) (.fork 1712 (.tip 1612255412) (.tip 1612257332)))) (.fork 1717 (.fork 1715 (.fork 1714 (.tip 1611733412) (.tip 1612255652)) (.fork 1716 (.tip 1612257572) (.tip 562567222))) (.fork 1719 (.fork 1718 (.tip 566237238) (.tip 629151798)) (.fork 1720 (.tip 566759478) (.tip 629674038)))))) (.fork 1737 (.fork 1729 (.fork 1725 (.fork 1723 (.fork 1722 (.tip 562565542) (.tip 566235558)) (.fork 1724 (.tip 629150118) (.tip 562108582))) (.fork 1727 (.fork 1726 (.tip 562122918) (.tip 562630822)) (.fork 1728 (.tip 564203686) (.tip 566300838)))) (.fork 1733 (.fork 1731 (.fork 1730 (.tip 595660966) (.tip 629215398)) (.fork 1732 (.tip 2709590182) (.tip 566759718))) (.fork 1735 (.fork 1734 (.tip 629674278) (.tip 562124838)) (.fork 1736 (.tip 562632742) (.tip 564205606))))) (.fork 1745 (.fork 1741 (.fork 1739 (.fork 1738 (.tip 566302758) (.tip 595662886)) (.fork 1740 (.tip 629217318) (.tip 2709592102))) (.fork 1743 (.fork 1742 (.tip 562647078) (.tip 564727846)) (.fork 1744 (.tip 566824998) (.tip 596185126)))) (.fork 1749 (.fork 1747 (.fork 1746 (.tip 629739558) (.tip 2710114342)) (.fork 1748 (.tip 562108596) (.tip 562630836))) (.fork 1751 (.fork 1750 (.tip 562632756) (.tip 562108836)) (.fork 1752 (.tip 562631076) (.fork 1753 (.tip 562632996) (.tip 1619531830)))))))) (.fork 1786 (.fork 1770 (.fork 1762 (.fork 1758 (.fork 1756 (.fork 1755 (.tip 1686116406) (.tip 1623724086)) (.fork 1757 (.tip 1686638646) (.tip 1619530150))) (.fork 1760 (.fork 1759 (.tip 1623200166) (.tip 1619073190)) (.fork 1761 (.tip 1619087526) (.tip 1619595430)))) (.fork 1766 (.fork 1764 (.fork 1763 (.tip 1621168294) (.tip 1623265446)) (.fork 1765 (.tip 1652625574) (.tip 1686180006))) (.fork 1768 (.fork 1767 (.tip 3766554790) (.tip 1623724326)) (.fork 1769 (.tip 1686638886) (.tip 1619089446))))) (.fork 1778 (.fork 1774 (.fork 1772 (.fork 1771 (.tip 1619597350) (.tip 1621170214)) (.fork 1773 (.tip 1623267366) (.tip 1652627494))) (.fork 1776 (.fork 1775 (.tip 1686181926) (.tip 3766556710)) (.fork 1777 (.tip 1619611686) (.tip 1621692454)))) (.fork 1782 (.fork 1780 (.fork 1779 (.tip 1623789606) (.tip 1653149734)) (.fork 1781 (.tip 1686704166) (.tip 3767078950))) (.fork 1784 (.fork 1783 (.tip 1619073204) (.tip 1619595444)) (.fork 1785 (.tip 1619597364) (.tip 1619073444)))))) (.fork 1802 (.fork 1794 (.fork 1790 (.fork 1788 (.fork 1787 (.tip 1619595684) (.tip 1619597604)) (.fork 1789 (.tip 688396342) (.tip 754980918))) (.fork 1792 (.fork 1791 (.tip 755503158) (.tip 688394662)) (.fork 1793 (.tip 692064678) (.tip 687937702)))) (.fork 1798 (.fork 1796 (.fork 1795 (.tip 687952038) (.tip 688459942)) (.fork 1797 (.tip 690032806) (.tip 692129958))) (.fork 1800 (.fork 1799 (.tip 721490086) (.tip 755044518)) (.fork 1801 (.tip 2835419302) (.tip 692588838))))) (.fork 1810 (.fork 1806 (.fork 1804 (.fork 1803 (.tip 687953958) (.tip 688461862)) (.fork 1805 (.tip 690034726) (.tip 692131878))) (.fork 1808 (.fork 1807 (.tip 721492006) (.tip 755046438)) (.fork 1809 (.tip 2835421222) (.tip 688476198)))) (.fork 1814 (.fork 1812 (.fork 1811 (.tip 690556966) (.tip 692654118)) (.fork 1813 (.tip 722014246) (.tip 755568678))) (.fork 1816 (.fork 1815 (.tip 2835943462) (.tip 687937716)) (.fork 1817 (.tip 688459956) (.fork 1818 (.tip 688461876) (.tip 687937956)))))))))) (.fork 1949 (.fork 1884 (.fork 1851 (.fork 1835 (.fork 1827 (.fork 1823 (.fork 1821 (.fork 1820 (.tip 688460196) (.tip 688462116)) (.fork 1822 (.tip 1627920438) (.tip 1695027254))) (.fork 1825 (.fork 1824 (.tip 1627918758) (.tip 1627461798)) (.fork 1826 (.tip 1627476134) (.tip 1627984038)))) (.fork 1831 (.fork 1829 (.fork 1828 (.tip 1629556902) (.tip 1631654054)) (.fork 1830 (.tip 1661014182) (.tip 1694568614))) (.fork 1833 (.fork 1832 (.tip 3774943398) (.tip 1632112934)) (.fork 1834 (.tip 1627478054) (.tip 1627985958))))) (.fork 1843 (.fork 1839 (.fork 1837 (.fork 1836 (.tip 1629558822) (.tip 1631655974)) (.fork 1838 (.tip 1661016102) (.tip 1694570534))) (.fork 1841 (.fork 1840 (.tip 3774945318) (.tip 1628000294)) (.fork 1842 (.tip 1630081062) (.tip 1632178214)))) (.fork 1847 (.fork 1845 (.fork 1844 (.tip 1661538342) (.tip 1695092774)) (.fork 1846 (.tip 3775467558) (.tip 1627461812))) (.fork 1849 (.fork 1848 (.tip 1627984052) (.tip 1627985972)) (.fork 1850 (.tip 1627462052) (.tip 1627984292)))))) (.fork 1867 (.fork 1859 (.fork 1855 (.fork 1853 (.fork 1852 (.tip 1627986212) (.tip 1812467766)) (.fork 1854 (.tip 1744902310) (.tip 1744916646))) (.fork 1857 (.fork 1856 (.tip 1745424550) (.tip 1746997414)) (.fork 1858 (.tip 1749094566) (.tip 1778454694)))) (.fork 1863 (.fork 1861 (.fork 1860 (.tip 1812009126) (.tip 3892383910)) (.fork 1862 (.tip 1749553446) (.tip 1744918566))) (.fork 1865 (.fork 1864 (.tip 1745426470) (.tip 1746999334)) (.fork 1866 (.tip 1749096486) (.tip 1778456614))))) (.fork 1875 (.fork 1871 (.fork 1869 (.fork 1868 (.tip 1812011046) (.tip 3892385830)) (.fork 1870 (.tip 1745440806) (.tip 1747521574))) (.fork 1873 (.fork 1872 (.tip 1749618726) (.tip 1778978854)) (.fork 1874 (.tip 1812533286) (.tip 3892908070)))) (.fork 1879 (.fork 1877 (.fork 1876 (.tip 1744902324) (.tip 1745424564)) (.fork 1878 (.tip 1745426484) (.tip 1744902564))) (.fork 1881 (.fork 1880 (.tip 1745424804) (.tip 1745426724)) (.fork 1882 (.tip 554797222) (.fork 1883 (.tip 554811558) (.tip 555319462)))))))) (.fork 1916 (.fork 1900 (.fork 1892 (.fork 1888 (.fork 1886 (.fork 1885 (.tip 556892326) (.tip 558989478)) (.fork 1887 (.tip 588349606) (.tip 621904038))) (.fork 1890 (.fork 1889 (.tip 2702278822) (.tip 554813478)) (.fork 1891 (.tip 555321382) (.tip 556894246)))) (.fork 1896 (.fork 1894 (.fork 1893 (.tip 558991398) (.tip 588351526)) (.fork 1895 (.tip 621905958) (.tip 2702280742))) (.fork 1898 (.fork 1897 (.tip 555335718) (.tip 557416486)) (.fork 1899 (.tip 559513638) (.tip 588873766))))) (.fork 1908 (.fork 1904 (.fork 1902 (.fork 1901 (.tip 622428198) (.tip 2702802982)) (.fork 1903 (.tip 554797236) (.tip 555319476))) (.fork 1906 (.fork 1905 (.tip 555321396) (.tip 554797476)) (.fork 1907 (.tip 555319716) (.tip 555321636)))) (.fork 1912 (.fork 1910 (.fork 1909 (.tip 1611761830) (.tip 1611776166)) (.fork 1911 (.tip 1612284070) (.tip 1613856934))) (.fork 1914 (.fork 1913 (.tip 1615954086) (.tip 1645314214)) (.fork 1915 (.tip 1678868646) (.tip 3759243430)))))) (.fork 1932 (.fork 1924 (.fork 1920 (.fork 1918 (.fork 1917 (.tip 1611778086) (.tip 1612285990)) (.fork 1919 (.tip 1613858854) (.tip 1615956006))) (.fork 1922 (.fork 1921 (.tip 1645316134) (.tip 1678870566)) (.fork 1923 (.tip 3759245350) (.tip 1612300326)))) (.fork 1928 (.fork 1926 (.fork 1925 (.tip 1614381094) (.tip 1616478246)) (.fork 1927 (.tip 1645838374) (.tip 1679392806))) (.fork 1930 (.fork 1929 (.tip 3759767590) (.tip 1612284084)) (.fork 1931 (.tip 1612286004) (.tip 1612284324))))) (.fork 1940 (.fork 1936 (.fork 1934 (.fork 1933 (.tip 1612286244) (.tip 1627490470)) (.fork 1935 (.tip 1627504806) (.tip 1628012710))) (.fork 1938 (.fork 1937 (.tip 1629585574) (.tip 1631682726)) (.fork 1939 (.tip 1661042854) (.tip 1694597286)))) (.fork 1944 (.fork 1942 (.fork 1941 (.tip 3774972070) (.tip 1627506726)) (.fork 1943 (.tip 1628014630) (.tip 1629587494))) (.fork 1946 (.fork 1945 (.tip 1631684646) (.tip 1661044774)) (.fork 1947 (.tip 1694599206) (.fork 1948 (.tip 3774973990) (.tip 1628028966))))))))) (.fork 2014 (.fork 1981 (.fork 1965 (.fork 1957 (.fork 1953 (.fork 1951 (.fork 1950 (.tip 1630109734) (.tip 1632206886)) (.fork 1952 (.tip 1661567014) (.tip 1695121446))) (.fork 1955 (.fork 1954 (.tip 3775496230) (.tip 1628014644)) (.fork 1956 (.tip 1628012964) (.tip 538024134)))) (.fork 1961 (.fork 1959 (.fork 1958 (.tip 538038470) (.tip 538546374)) (.fork 1960 (.tip 540119238) (.tip 542216390))) (.fork 1963 (.fork 1962 (.tip 571576518) (.tip 605130950)) (.fork 1964 (.tip 2685505734) (.tip 538040390))))) (.fork 1973 (.fork 1969 (.fork 1967 (.fork 1966 (.tip 538548294) (.tip 540121158)) (.fork 1968 (.tip 542218310) (.tip 571578438))) (.fork 1971 (.fork 1970 (.tip 605132870) (.tip 2685507654)) (.fork 1972 (.tip 538562630) (.tip 540643398)))) (.fork 1977 (.fork 1975 (.fork 1974 (.tip 542740550) (.tip 572100678)) (.fork 1976 (.tip 605655110) (.tip 2686029894))) (.fork 1979 (.fork 1978 (.tip 553752774) (.tip 553767110)) (.fork 1980 (.tip 554275014) (.tip 557945030)))))) (.fork 1997 (.fork 1989 (.fork 1985 (.fork 1983 (.fork 1982 (.tip 587305158) (.tip 620859590)) (.fork 1984 (.tip 2701234374) (.tip 553769030))) (.fork 1987 (.fork 1986 (.tip 554276934) (.tip 555849798)) (.fork 1988 (.tip 557946950) (.tip 620861510)))) (.fork 1993 (.fork 1991 (.fork 1990 (.tip 2701236294) (.tip 554291270)) (.fork 1992 (.tip 556372038) (.tip 558469190))) (.fork 1995 (.fork 1994 (.tip 587829318) (.tip 621383750)) (.fork 1996 (.tip 2701758534) (.tip 1610717382))))) (.fork 2005 (.fork 2001 (.fork 1999 (.fork 1998 (.tip 1610731718) (.tip 1611239622)) (.fork 2000 (.tip 1614909638) (.tip 1677824198))) (.fork 2003 (.fork 2002 (.tip 3758198982) (.tip 1610733638)) (.fork 2004 (.tip 1611241542) (.tip 1614911558)))) (.fork 2009 (.fork 2007 (.fork 2006 (.tip 1677826118) (.tip 3758200902)) (.fork 2008 (.tip 1611255878) (.tip 1613336646))) (.fork 2011 (.fork 2010 (.tip 1615433798) (.tip 1644793926)) (.fork 2012 (.tip 1678348358) (.fork 2013 (.tip 3758723142) (.tip 538155142)))))))) (.fork 2046 (.fork 2030 (.fork 2022 (.fork 2018 (.fork 2016 (.fork 2015 (.tip 538169478) (.tip 538677382)) (.fork 2017 (.tip 542347398) (.tip 605261958))) (.fork 2020 (.fork 2019 (.tip 2685636742) (.tip 538171398)) (.fork 2021 (.tip 538679302) (.tip 542349318)))) (.fork 2026 (.fork 2024 (.fork 2023 (.tip 605263878) (.tip 2685638662)) (.fork 2025 (.tip 538693638) (.tip 542871558))) (.fork 2028 (.fork 2027 (.tip 605786118) (.tip 2686160902)) (.fork 2029 (.tip 1610848390) (.tip 1611370630))))) (.fork 2038 (.fork 2034 (.fork 2032 (.fork 2031 (.tip 1615040646) (.tip 1677955206)) (.fork 2033 (.tip 3758329990) (.tip 1611386886))) (.fork 2036 (.fork 2035 (.tip 1615564806) (.tip 3758854150)) (.fork 2037 (.tip 538286214) (.tip 538808454)))) (.fork 2042 (.fork 2040 (.fork 2039 (.tip 542478470) (.tip 605393030)) (.fork 2041 (.tip 2685767814) (.tip 538810374))) (.fork 2044 (.fork 2043 (.tip 542480390) (.tip 605394950)) (.fork 2045 (.tip 2685769734) (.tip 543002630)))))) (.fork 2062 (.fork 2054 (.fork 2050 (.fork 2048 (.fork 2047 (.tip 605917190) (.tip 2686291974)) (.fork 2049 (.tip 1610979462) (.tip 1611501702))) (.fork 2052 (.fork 2051 (.tip 1615171718) (.tip 1678086278)) (.fork 2053 (.tip 1615695878) (.tip 3758985222)))) (.fork 2058 (.fork 2056 (.fork 2055 (.tip 546412678) (.tip 546934918)) (.fork 2057 (.tip 550604934) (.tip 613519494))) (.fork 2060 (.fork 2059 (.tip 546936838) (.tip 550606854)) (.fork 2061 (.tip 613521414) (.tip 551129094))))) (.fork 2070 (.fork 2066 (.fork 2064 (.fork 2063 (.tip 614043654) (.tip 554801286)) (.fork 2065 (.tip 555323526) (.tip 621908102))) (.fork 2068 (.fork 2067 (.tip 559517702) (.tip 672764038)) (.fork 2069 (.tip 739348614) (.tip 672765958)))) (.fork 2074 (.fork 2072 (.fork 2071 (.tip 676435974) (.tip 676958214)) (.fork 2073 (.tip 739872774) (.tip 1612288134))) (.fork 2076 (.fork 2075 (.tip 1612290054) (.tip 1616482310)) (.fork 2077 (.tip 1679396870) (.fork 2078 (.tip 1623822342) (.tip 1686736902)))))))))))))
def hint : Keys := (.fork 688461862 (.fork 554176886 (.fork 538516018 (.fork 537974838 (.fork 20517414 (.fork 18355124 (.fork 17898164 (.fork 17879222 (.fork 17846966 (.fork 17832882 (.fork 17832630 (.tip 264) (.tip 265)) (.fork 17832884 (.tip 299) (.tip 304))) (.fork 17864886 (.fork 17848886 (.tip 266) (.tip 274)) (.fork 17865126 (.tip 852) (.tip 870)))) (.fork 17896118 (.fork 17881142 (.fork 17879462 (.tip 853) (.tip 871)) (.fork 17881382 (.tip 859) (.tip 885))) (.fork 17898150 (.fork 17898038 (.tip 267) (.tip 275)) (.fork 17898162 (.tip 287) (.tip 301))))) (.fork 17930534 (.fork 17930294 (.fork 17928374 (.fork 17912486 (.tip 306) (.tip 288)) (.fork 17928614 (.tip 854) (.tip 872))) (.fork 17930418 (.fork 17930406 (.tip 860) (.tip 877)) (.fork 17930420 (.tip 909) (.tip 915)))) (.fork 17946662 (.fork 17930660 (.fork 17930658 (.tip 886) (.tip 912)) (.fork 17944742 (.tip 918) (.tip 878))) (.fork 18354998 (.fork 18354870 (.tip 896) (.tip 268)) (.fork 18355122 (.tip 273) (.tip 300)))))) (.fork 18452534 (.fork 18403622 (.fork 18387366 (.fork 18371126 (.fork 18356790 (.tip 305) (.tip 276)) (.fork 18387126 (.tip 281) (.tip 855))) (.fork 18389286 (.fork 18389046 (.tip 873) (.tip 861)) (.fork 18403382 (.tip 887) (.tip 865)))) (.fork 18420404 (.fork 18420390 (.fork 18420278 (.tip 891) (.tip 282)) (.fork 18420402 (.tip 289) (.tip 302))) (.fork 18422324 (.fork 18422322 (.tip 307) (.tip 303)) (.fork 18436646 (.tip 308) (.tip 295))))) (.fork 18454578 (.fork 18452774 (.fork 18452658 (.fork 18452646 (.tip 866) (.tip 879)) (.fork 18452660 (.tip 910) (.tip 916))) (.fork 18452900 (.fork 18452898 (.tip 892) (.tip 913)) (.fork 18454566 (.tip 919) (.tip 897)))) (.fork 18468902 (.fork 18454818 (.fork 18454580 (.tip 911) (.tip 917)) (.fork 18454820 (.tip 914) (.tip 920))) (.fork 20025510 (.fork 19993254 (.tip 903) (.tip 290)) (.fork 20027430 (.tip 880) (.tip 898))))))) (.fork 85463606 (.fork 51385014 (.fork 22090406 (.fork 22057142 (.fork 22024886 (.fork 20549670 (.tip 296) (.tip 904)) (.fork 22026806 (.tip 269) (.tip 277))) (.fork 22059062 (.fork 22057382 (.tip 856) (.tip 874)) (.fork 22059302 (.tip 862) (.tip 888)))) (.fork 22581302 (.fork 22124582 (.fork 22122662 (.tip 291) (.tip 881)) (.fork 22549046 (.tip 899) (.tip 283))) (.fork 22614566 (.fork 22581542 (.tip 867) (.tip 893)) (.fork 22646822 (.tip 297) (.tip 905))))) (.fork 84941366 (.fork 51484710 (.fork 51450534 (.fork 51386934 (.tip 270) (.tip 278)) (.fork 51482790 (.tip 292) (.tip 882))) (.fork 52006950 (.fork 51909174 (.tip 900) (.tip 284)) (.fork 84939446 (.tip 906) (.tip 271)))) (.fork 84973862 (.fork 84971942 (.fork 84971702 (.tip 279) (.tip 857)) (.fork 84973622 (.tip 875) (.tip 863))) (.fork 85037222 (.fork 85004966 (.tip 889) (.tip 293)) (.fork 85039142 (.tip 883) (.tip 901)))))) (.fork 537927078 (.fork 537926118 (.fork 537924086 (.fork 85496102 (.fork 85495862 (.tip 285) (.tip 868)) (.fork 85561382 (.tip 894) (.tip 907))) (.fork 537925878 (.fork 537924534 (.tip 0) (.tip 309)) (.fork 537926006 (.tip 1) (.tip 10)))) (.fork 537926454 (.fork 537926132 (.fork 537926130 (.tip 27) (.tip 72)) (.fork 537926326 (.tip 81) (.tip 310))) (.fork 537926580 (.fork 537926566 (.tip 318) (.tip 333)) (.fork 537926838 (.tip 383) (.tip 633))))) (.fork 537942374 (.fork 537940902 (.fork 537940454 (.fork 537940214 (.tip 654) (.tip 2)) (.fork 537940662 (.tip 28) (.tip 311))) (.fork 537941414 (.fork 537941174 (.tip 334) (.tip 634)) (.fork 537942134 (.tip 655) (.tip 12)))) (.fork 537943334 (.fork 537942822 (.fork 537942582 (.tip 44) (.tip 320)) (.fork 537943094 (.tip 349) (.tip 641))) (.fork 537958822 (.fork 537958582 (.tip 670) (.tip 921)) (.fork 537972918 (.tip 939) (.fork 537973158 (.tip 922) (.tip 940))))))))) (.fork 538253732 (.fork 538007654 (.fork 537991846 (.fork 537991286 (.fork 537989814 (.fork 537989366 (.fork 537975078 (.tip 928) (.tip 954)) (.fork 537989606 (.tip 3) (.tip 29))) (.fork 537990326 (.fork 537990054 (.tip 312) (.tip 335)) (.fork 537990566 (.tip 635) (.tip 656)))) (.fork 537991526 (.fork 537991410 (.fork 537991398 (.tip 13) (.tip 36)) (.fork 537991412 (.tip 74) (.tip 83))) (.fork 537991652 (.fork 537991650 (.tip 45) (.tip 78)) (.fork 537991734 (.tip 87) (.tip 321))))) (.fork 537992370 (.fork 537992098 (.fork 537991860 (.fork 537991858 (.tip 341) (.tip 376)) (.fork 537991974 (.tip 385) (.tip 350))) (.fork 537992246 (.fork 537992100 (.tip 380) (.tip 389)) (.fork 537992358 (.tip 642) (.tip 662)))) (.fork 537992612 (.fork 537992486 (.fork 537992372 (.tip 696) (.tip 702)) (.fork 537992610 (.tip 671) (.tip 699))) (.fork 538006182 (.fork 538005734 (.tip 705) (.tip 37)) (.fork 538006694 (.tip 342) (.tip 663)))))) (.fork 538057126 (.fork 538024134 (.fork 538022310 (.fork 538008614 (.fork 538008102 (.tip 59) (.tip 362)) (.fork 538022070 (.tip 683) (.tip 923))) (.fork 538024102 (.fork 538023990 (.tip 941) (.tip 929)) (.fork 538024116 (.tip 946) (.tip 982)))) (.fork 538038470 (.fork 538024356 (.fork 538024230 (.tip 1956) (.tip 955)) (.fork 538038438 (.tip 985) (.tip 947))) (.fork 538040390 (.fork 538040358 (.tip 1957) (.tip 965)) (.fork 538056886 (.tip 1964) (.tip 1236))))) (.fork 538136742 (.fork 538073382 (.fork 538071462 (.fork 538071222 (.tip 1251) (.tip 1237)) (.fork 538073142 (.tip 1252) (.tip 1242))) (.fork 538122420 (.fork 538122406 (.tip 1265) (.tip 1257)) (.fork 538122660 (.tip 1287) (.tip 1290)))) (.fork 538171398 (.fork 538155142 (.fork 538138662 (.tip 1258) (.tip 1274)) (.fork 538169478 (.tip 2013) (.tip 2014))) (.fork 538188198 (.fork 538187958 (.tip 2019) (.tip 1401)) (.fork 538253478 (.tip 1413) (.fork 538253492 (.tip 1418) (.tip 1446)))))))) (.fork 538480822 (.fork 538450038 (.fork 538448372 (.fork 538448118 (.fork 538269734 (.fork 538267814 (.tip 1449) (.tip 1419)) (.fork 538286214 (.tip 1433) (.tip 2036))) (.fork 538448358 (.fork 538448246 (.tip 4) (.tip 11)) (.fork 538448370 (.tip 30) (.tip 73)))) (.fork 538448818 (.fork 538448694 (.fork 538448566 (.tip 82) (.tip 313)) (.fork 538448806 (.tip 319) (.tip 336))) (.fork 538449078 (.fork 538448820 (.tip 375) (.tip 384)) (.fork 538449318 (.tip 636) (.tip 657))))) (.fork 538450998 (.fork 538450486 (.fork 538450290 (.fork 538450278 (.tip 14) (.tip 46)) (.fork 538450292 (.tip 76) (.tip 85))) (.fork 538450738 (.fork 538450726 (.tip 322) (.tip 351)) (.fork 538450740 (.tip 378) (.tip 387)))) (.fork 538464822 (.fork 538464374 (.fork 538451238 (.tip 643) (.tip 672)) (.fork 538464614 (.tip 20) (.tip 52))) (.fork 538465334 (.fork 538465062 (.tip 327) (.tip 356)) (.fork 538465574 (.tip 648) (.tip 677)))))) (.fork 538514100 (.fork 538513650 (.fork 538497078 (.fork 538482742 (.fork 538481062 (.tip 924) (.tip 942)) (.fork 538482982 (.tip 930) (.tip 956))) (.fork 538513526 (.fork 538497318 (.tip 934) (.tip 960)) (.fork 538513638 (.tip 21) (.tip 38)))) (.fork 538513892 (.fork 538513766 (.fork 538513652 (.tip 75) (.tip 84)) (.fork 538513890 (.tip 53) (.tip 79))) (.fork 538514086 (.fork 538513974 (.tip 88) (.tip 328)) (.fork 538514098 (.tip 343) (.tip 377))))) (.fork 538514726 (.fork 538514486 (.fork 538514338 (.fork 538514214 (.tip 386) (.tip 357)) (.fork 538514340 (.tip 381) (.tip 390))) (.fork 538514610 (.fork 538514598 (.tip 649) (.tip 664)) (.fork 538514612 (.tip 697) (.tip 703)))) (.fork 538515570 (.fork 538514852 (.fork 538514850 (.tip 678) (.tip 700)) (.fork 538515558 (.tip 706) (.tip 60))) (.fork 538515810 (.fork 538515572 (.tip 77) (.tip 86)) (.fork 538515812 (.tip 80) (.fork 538516006 (.tip 89) (.tip 363)))))))))) (.fork 542478470 (.fork 540086502 (.fork 538595382 (.fork 538546374 (.fork 538516772 (.fork 538516518 (.fork 538516258 (.fork 538516020 (.tip 379) (.tip 388)) (.fork 538516260 (.tip 382) (.tip 391))) (.fork 538516532 (.fork 538516530 (.tip 684) (.tip 698)) (.fork 538516770 (.tip 704) (.tip 701)))) (.fork 538546230 (.fork 538530342 (.fork 538529894 (.tip 707) (.tip 66)) (.fork 538530854 (.tip 369) (.tip 690))) (.fork 538546354 (.fork 538546342 (.tip 935) (.tip 948)) (.fork 538546356 (.tip 978) (.tip 983))))) (.fork 538548514 (.fork 538548262 (.fork 538546594 (.fork 538546470 (.tip 1958) (.tip 961)) (.fork 538546596 (.tip 980) (.tip 986))) (.fork 538548276 (.fork 538548274 (.tip 966) (.tip 979)) (.fork 538548294 (.tip 984) (.tip 1965)))) (.fork 538579126 (.fork 538562598 (.fork 538548516 (.tip 981) (.tip 987)) (.fork 538562630 (.tip 972) (.tip 1971))) (.fork 538581046 (.fork 538579366 (.tip 1238) (.tip 1253)) (.fork 538581286 (.tip 1243) (.tip 1266)))))) (.fork 538775718 (.fork 538660902 (.fork 538644900 (.fork 538644646 (.fork 538595622 (.tip 1247) (.tip 1270)) (.fork 538644660 (.tip 1259) (.tip 1288))) (.fork 538646580 (.fork 538646566 (.tip 1291) (.tip 1275)) (.fork 538646820 (.tip 1289) (.tip 1292)))) (.fork 538710198 (.fork 538679302 (.fork 538677382 (.tip 1281) (.tip 2015)) (.fork 538693638 (.tip 2020) (.tip 2024))) (.fork 538712118 (.fork 538710438 (.tip 1402) (.tip 1414)) (.fork 538712358 (.tip 1406) (.tip 1426))))) (.fork 538810374 (.fork 538777652 (.fork 538775972 (.fork 538775732 (.tip 1420) (.tip 1447)) (.fork 538777638 (.tip 1450) (.tip 1434))) (.fork 538791974 (.fork 538777892 (.tip 1448) (.tip 1451)) (.fork 538808454 (.tip 1440) (.tip 2037)))) (.fork 540022182 (.fork 540021222 (.fork 540020982 (.tip 2041) (.tip 5)) (.fork 540021670 (.tip 31) (.tip 337))) (.fork 540023142 (.fork 540022902 (.tip 658) (.tip 15)) (.fork 540023590 (.tip 47) (.fork 540024102 (.tip 352) (.tip 673)))))))) (.fork 542120294 (.fork 540545830 (.fork 540121126 (.fork 540088870 (.fork 540087462 (.fork 540086950 (.tip 39) (.tip 344)) (.fork 540088422 (.tip 665) (.tip 61))) (.fork 540119206 (.fork 540089382 (.tip 364) (.tip 685)) (.fork 540119238 (.tip 949) (.tip 1959)))) (.fork 540348582 (.fork 540217510 (.fork 540121158 (.tip 967) (.tip 1966)) (.fork 540219430 (.tip 1260) (.tip 1276))) (.fork 540545142 (.fork 540350502 (.tip 1421) (.tip 1435)) (.fork 540545382 (.tip 22) (.tip 54))))) (.fork 540872742 (.fork 540611622 (.fork 540610662 (.fork 540546342 (.tip 358) (.tip 679)) (.fork 540611110 (.tip 67) (.tip 370))) (.fork 540643398 (.fork 540643366 (.tip 691) (.tip 973)) (.fork 540741670 (.tip 1972) (.tip 1282)))) (.fork 542118822 (.fork 542118374 (.fork 542118134 (.tip 1441) (.tip 6)) (.fork 542118582 (.tip 32) (.tip 314))) (.fork 542119334 (.fork 542119094 (.tip 338) (.tip 637)) (.fork 542120054 (.tip 659) (.tip 16)))))) (.fork 542216390 (.fork 542152998 (.fork 542121254 (.fork 542120742 (.fork 542120502 (.tip 48) (.tip 323)) (.fork 542121014 (.tip 353) (.tip 644))) (.fork 542151078 (.fork 542150838 (.tip 674) (.tip 925)) (.fork 542152758 (.tip 943) (.tip 931)))) (.fork 542185574 (.fork 542184102 (.fork 542183654 (.tip 957) (.tip 40)) (.fork 542184614 (.tip 345) (.tip 666))) (.fork 542186534 (.fork 542186022 (.tip 62) (.tip 365)) (.fork 542216358 (.tip 686) (.tip 950))))) (.fork 542316582 (.fork 542249382 (.fork 542218310 (.fork 542218278 (.tip 1960) (.tip 968)) (.fork 542249142 (.tip 1967) (.tip 1239))) (.fork 542251302 (.fork 542251062 (.tip 1254) (.tip 1244)) (.fork 542314662 (.tip 1267) (.tip 1261)))) (.fork 542380454 (.fork 542349318 (.fork 542347398 (.tip 1277) (.tip 2016)) (.fork 542380214 (.tip 2021) (.tip 1403))) (.fork 542382374 (.fork 542382134 (.tip 1415) (.tip 1407)) (.fork 542445734 (.tip 1427) (.fork 542447654 (.tip 1422) (.tip 1436))))))))) (.fork 553655478 (.fork 546836902 (.fork 542773542 (.fork 542674998 (.fork 542642742 (.fork 542642294 (.fork 542480390 (.tip 2038) (.tip 2042)) (.fork 542642534 (.tip 23) (.tip 55))) (.fork 542643254 (.fork 542642982 (.tip 329) (.tip 359)) (.fork 542643494 (.tip 650) (.tip 680)))) (.fork 542708774 (.fork 542707814 (.fork 542675238 (.tip 936) (.tip 962)) (.fork 542708262 (.tip 68) (.tip 371))) (.fork 542740550 (.fork 542740518 (.tip 692) (.tip 974)) (.fork 542773302 (.tip 1973) (.tip 1248))))) (.fork 546314662 (.fork 542904614 (.fork 542871558 (.fork 542838822 (.tip 1271) (.tip 1283)) (.fork 542904374 (.tip 2025) (.tip 1410))) (.fork 543002630 (.fork 542969894 (.tip 1430) (.tip 1442)) (.fork 546314422 (.tip 2045) (.tip 1548)))) (.fork 546394278 (.fork 546379956 (.fork 546379942 (.tip 1557) (.tip 1561)) (.fork 546380196 (.tip 1587) (.tip 1590))) (.fork 546412678 (.fork 546396198 (.tip 1562) (.tip 1574)) (.fork 546836662 (.tip 2054) (.tip 1549)))))) (.fork 550506918 (.fork 546904356 (.fork 546902196 (.fork 546838822 (.fork 546838582 (.tip 1558) (.tip 1552)) (.fork 546902182 (.tip 1569) (.tip 1563))) (.fork 546904102 (.fork 546902436 (.tip 1588) (.tip 1591)) (.fork 546904116 (.tip 1575) (.tip 1589)))) (.fork 548475046 (.fork 546934918 (.fork 546918438 (.tip 1592) (.tip 1581)) (.fork 546936838 (.tip 2055) (.tip 2058))) (.fork 548999206 (.fork 548476966 (.tip 1564) (.tip 1576)) (.fork 550506678 (.tip 1582) (.tip 1550))))) (.fork 551031078 (.fork 550574118 (.fork 550508838 (.fork 550508598 (.tip 1559) (.tip 1553)) (.fork 550572198 (.tip 1570) (.tip 1565))) (.fork 550606854 (.fork 550604934 (.tip 1577) (.tip 2056)) (.fork 551030838 (.tip 2059) (.tip 1555)))) (.fork 553654518 (.fork 551129094 (.fork 551096358 (.tip 1572) (.tip 1583)) (.fork 553652726 (.tip 2061) (.tip 90))) (.fork 553654758 (.fork 553654646 (.tip 91) (.tip 99)) (.fork 553654770 (.tip 116) (.fork 553654772 (.tip 160) (.tip 169)))))))) (.fork 553721250 (.fork 553718006 (.fork 553671734 (.fork 553669814 (.fork 553668854 (.fork 553655718 (.tip 708) (.tip 728)) (.fork 553669094 (.tip 92) (.tip 117))) (.fork 553670774 (.fork 553670054 (.tip 709) (.tip 729)) (.fork 553671014 (.tip 101) (.tip 133)))) (.fork 553701558 (.fork 553687222 (.fork 553671974 (.tip 715) (.tip 744)) (.fork 553687462 (.tip 1053) (.tip 1070))) (.fork 553703478 (.fork 553701798 (.tip 1054) (.tip 1071)) (.fork 553703718 (.tip 1059) (.tip 1085))))) (.fork 553720166 (.fork 553719926 (.fork 553718966 (.fork 553718246 (.tip 93) (.tip 118)) (.fork 553719206 (.tip 710) (.tip 730))) (.fork 553720050 (.fork 553720038 (.tip 102) (.tip 125)) (.fork 553720052 (.tip 162) (.tip 171)))) (.fork 553720998 (.fork 553720292 (.fork 553720290 (.tip 134) (.tip 166)) (.fork 553720886 (.tip 175) (.tip 716))) (.fork 553721012 (.fork 553721010 (.tip 736) (.tip 769)) (.fork 553721126 (.tip 775) (.tip 745)))))) (.fork 553785526 (.fork 553752742 (.fork 553736294 (.fork 553734374 (.fork 553721252 (.tip 772) (.tip 778)) (.fork 553735334 (.tip 126) (.tip 737))) (.fork 553750950 (.fork 553737254 (.tip 147) (.tip 756)) (.fork 553752630 (.tip 1072) (.tip 1060)))) (.fork 553767078 (.fork 553752774 (.fork 553752756 (.tip 1077) (.tip 1110)) (.fork 553752996 (.tip 1977) (.tip 1113))) (.fork 553768998 (.fork 553767110 (.tip 1078) (.tip 1978)) (.fork 553769030 (.tip 1095) (.tip 1984))))) (.fork 553867302 (.fork 553851046 (.fork 553800102 (.fork 553785766 (.tip 1293) (.tip 1307)) (.fork 553801782 (.tip 1308) (.tip 1298))) (.fork 553851300 (.fork 553851060 (.tip 1313) (.tip 1342)) (.fork 553865382 (.tip 1345) (.tip 1314)))) (.fork 553982132 (.fork 553916838 (.fork 553916598 (.tip 1329) (.tip 1452)) (.fork 553982118 (.tip 1463) (.tip 1468))) (.fork 553996454 (.fork 553982372 (.tip 1495) (.tip 1498)) (.fork 553998374 (.tip 1469) (.fork 554176758 (.tip 1482) (.tip 94))))))))))) (.fork 571478262 (.fork 555307046 (.fork 554309926 (.fork 554243252 (.fork 554209462 (.fork 554178930 (.fork 554177718 (.fork 554177010 (.fork 554176998 (.tip 100) (.tip 119)) (.fork 554177012 (.tip 161) (.tip 170))) (.fork 554178678 (.fork 554177958 (.tip 711) (.tip 731)) (.fork 554178918 (.tip 103) (.tip 135)))) (.fork 554193014 (.fork 554179638 (.fork 554178932 (.tip 164) (.tip 173)) (.fork 554179878 (.tip 717) (.tip 746))) (.fork 554193974 (.fork 554193254 (.tip 109) (.tip 140)) (.fork 554194214 (.tip 722) (.tip 750))))) (.fork 554242290 (.fork 554225718 (.fork 554211382 (.fork 554209702 (.tip 1055) (.tip 1073)) (.fork 554211622 (.tip 1061) (.tip 1086))) (.fork 554242166 (.fork 554225958 (.tip 1065) (.tip 1090)) (.fork 554242278 (.tip 110) (.tip 127)))) (.fork 554242532 (.fork 554242406 (.fork 554242292 (.tip 163) (.tip 172)) (.fork 554242530 (.tip 141) (.tip 167))) (.fork 554243238 (.fork 554243126 (.tip 176) (.tip 723)) (.fork 554243250 (.tip 738) (.tip 770)))))) (.fork 554274870 (.fork 554244452 (.fork 554244198 (.fork 554243490 (.fork 554243366 (.tip 776) (.tip 751)) (.fork 554243492 (.tip 773) (.tip 779))) (.fork 554244212 (.fork 554244210 (.tip 148) (.tip 165)) (.fork 554244450 (.tip 174) (.tip 168)))) (.fork 554245410 (.fork 554245170 (.fork 554245158 (.tip 177) (.tip 757)) (.fork 554245172 (.tip 771) (.tip 777))) (.fork 554258534 (.fork 554245412 (.tip 774) (.tip 780)) (.fork 554259494 (.tip 154) (.tip 763))))) (.fork 554276914 (.fork 554275110 (.fork 554274996 (.fork 554274982 (.tip 1066) (.tip 1079)) (.fork 554275014 (.tip 1111) (.tip 1979))) (.fork 554275236 (.fork 554275234 (.tip 1091) (.tip 1109)) (.fork 554276902 (.tip 1114) (.tip 1096)))) (.fork 554291238 (.fork 554276934 (.fork 554276916 (.tip 1108) (.tip 1112)) (.fork 554277156 (.tip 1985) (.tip 1115))) (.fork 554307766 (.fork 554291270 (.tip 1102) (.tip 1990)) (.fork 554308006 (.tip 1294) (.fork 554309686 (.tip 1309) (.tip 1299)))))))) (.fork 554768550 (.fork 554504612 (.fork 554375460 (.fork 554373300 (.fork 554324262 (.fork 554324022 (.tip 1321) (.tip 1303)) (.fork 554373286 (.tip 1325) (.tip 1315))) (.fork 554375206 (.fork 554373540 (.tip 1343) (.tip 1346)) (.fork 554375220 (.tip 1330) (.tip 1344)))) (.fork 554440758 (.fork 554438838 (.fork 554389542 (.tip 1347) (.tip 1336)) (.fork 554439078 (.tip 1453) (.tip 1464))) (.fork 554504358 (.fork 554440998 (.tip 1456) (.tip 1476)) (.fork 554504372 (.tip 1470) (.tip 1496))))) (.fork 554703270 (.fork 554520614 (.fork 554506292 (.fork 554506278 (.tip 1499) (.tip 1483)) (.fork 554506532 (.tip 1497) (.tip 1500))) (.fork 554699700 (.fork 554699446 (.tip 1489) (.tip 515)) (.fork 554703030 (.tip 551) (.tip 1593)))) (.fork 554764854 (.fork 554715702 (.fork 554713782 (.tip 1601) (.tip 516)) (.fork 554762934 (.tip 523) (.tip 517))) (.fork 554764978 (.fork 554764966 (.tip 524) (.tip 536)) (.fork 554764980 (.tip 548) (.tip 553)))))) (.fork 555225510 (.fork 554797476 (.fork 554782886 (.fork 554768804 (.fork 554768564 (.tip 1605) (.tip 1630)) (.fork 554779302 (.tip 1633) (.tip 537))) (.fork 554797222 (.fork 554784806 (.tip 1606) (.tip 1617)) (.fork 554797236 (.tip 1881) (.tip 1902)))) (.fork 555221686 (.fork 554811558 (.fork 554801286 (.tip 1905) (.tip 2063)) (.fork 554813478 (.tip 1882) (.tip 1889))) (.fork 555223606 (.fork 555221940 (.tip 518) (.tip 552)) (.fork 555225270 (.tip 525) (.tip 1594))))) (.fork 555289138 (.fork 555287094 (.fork 555227430 (.fork 555227190 (.tip 1602) (.tip 1596)) (.fork 555237942 (.tip 1613) (.tip 530))) (.fork 555287218 (.fork 555287206 (.tip 531) (.tip 538)) (.fork 555287220 (.tip 549) (.tip 554)))) (.fork 555291044 (.fork 555290790 (.fork 555289140 (.tip 550) (.tip 555)) (.fork 555290804 (.tip 1607) (.tip 1631))) (.fork 555292724 (.fork 555292710 (.tip 1634) (.tip 1618)) (.fork 555292964 (.tip 1632) (.fork 555303462 (.tip 1635) (.tip 544))))))))) (.fork 558043302 (.fork 556601382 (.fork 555818022 (.fork 555335718 (.fork 555321382 (.fork 555319476 (.fork 555319462 (.tip 1624) (.tip 1883)) (.fork 555319716 (.tip 1903) (.tip 1906))) (.fork 555321636 (.fork 555321396 (.tip 1890) (.tip 1904)) (.fork 555323526 (.tip 1907) (.tip 2064)))) (.fork 555751782 (.fork 555750822 (.fork 555749862 (.tip 1896) (.tip 120)) (.fork 555751542 (.tip 732) (.tip 104))) (.fork 555816102 (.fork 555815142 (.tip 136) (.tip 128)) (.fork 555817062 (.tip 739) (.tip 149))))) (.fork 556273782 (.fork 555946150 (.fork 555849766 (.fork 555847846 (.tip 758) (.tip 1080)) (.fork 555849798 (.tip 1097) (.tip 1986))) (.fork 556077222 (.fork 555948070 (.tip 1316) (.tip 1331)) (.fork 556079142 (.tip 1471) (.tip 1484)))) (.fork 556340262 (.fork 556274982 (.fork 556274022 (.tip 111) (.tip 142)) (.fork 556339302 (.tip 752) (.tip 155))) (.fork 556372038 (.fork 556372006 (.tip 764) (.tip 1103)) (.fork 556470310 (.tip 1991) (.tip 1337)))))) (.fork 557849894 (.fork 557416486 (.fork 556892326 (.fork 556863654 (.fork 556860070 (.tip 1490) (.tip 539)) (.fork 556865574 (.tip 1608) (.tip 1619))) (.fork 557384230 (.fork 556894246 (.tip 1884) (.tip 1891)) (.fork 557387814 (.tip 545) (.tip 1625)))) (.fork 557847974 (.fork 557847014 (.fork 557846774 (.tip 1897) (.tip 95)) (.fork 557847734 (.tip 121) (.tip 712))) (.fork 557848934 (.fork 557848694 (.tip 733) (.tip 105)) (.fork 557849654 (.tip 137) (.tip 718))))) (.fork 557915174 (.fork 557881638 (.fork 557879718 (.fork 557879478 (.tip 747) (.tip 1056)) (.fork 557881398 (.tip 1074) (.tip 1062))) (.fork 557913254 (.fork 557912294 (.tip 1087) (.tip 129)) (.fork 557914214 (.tip 740) (.tip 150)))) (.fork 557946950 (.fork 557945030 (.fork 557944998 (.tip 759) (.tip 1081)) (.fork 557946918 (.tip 1980) (.tip 1098))) (.fork 557978022 (.fork 557977782 (.tip 1987) (.tip 1295)) (.fork 557979702 (.tip 1310) (.fork 557979942 (.tip 1300) (.tip 1322)))))))) (.fork 558989478 (.fork 558469158 (.fork 558370934 (.fork 558110774 (.fork 558108854 (.fork 558045222 (.tip 1317) (.tip 1332)) (.fork 558109094 (.tip 1454) (.tip 1465))) (.fork 558174374 (.fork 558111014 (.tip 1457) (.tip 1477)) (.fork 558176294 (.tip 1472) (.tip 1485)))) (.fork 558403638 (.fork 558371894 (.fork 558371174 (.tip 112) (.tip 143)) (.fork 558372134 (.tip 724) (.tip 753))) (.fork 558436454 (.fork 558403878 (.tip 1067) (.tip 1092)) (.fork 558437414 (.tip 156) (.tip 765))))) (.fork 558891702 (.fork 558567462 (.fork 558501942 (.fork 558469190 (.tip 1104) (.tip 1992)) (.fork 558502182 (.tip 1304) (.tip 1326))) (.fork 558633254 (.fork 558633014 (.tip 1338) (.tip 1460)) (.fork 558698534 (.tip 1479) (.tip 1491)))) (.fork 558897446 (.fork 558895526 (.fork 558893622 (.tip 519) (.tip 526)) (.fork 558897206 (.tip 1603) (.tip 1597))) (.fork 558960806 (.fork 558957222 (.tip 1614) (.tip 540)) (.fork 558962726 (.tip 1609) (.tip 1620)))))) (.fork 562630822 (.fork 559517702 (.fork 559419686 (.fork 559415862 (.fork 558991398 (.tip 1885) (.tip 1892)) (.fork 559419446 (.tip 532) (.tip 1599))) (.fork 559484966 (.fork 559481382 (.tip 1615) (.tip 546)) (.fork 559513638 (.tip 1626) (.tip 1898)))) (.fork 562122918 (.fork 562108596 (.fork 562108582 (.tip 2066) (.tip 1724)) (.fork 562108836 (.tip 1747) (.tip 1750))) (.fork 562565542 (.fork 562124838 (.tip 1725) (.tip 1734)) (.fork 562567222 (.tip 1721) (.tip 1716))))) (.fork 564205606 (.fork 562632756 (.fork 562631076 (.fork 562630836 (.tip 1726) (.tip 1748)) (.fork 562632742 (.tip 1751) (.tip 1735))) (.fork 562647078 (.fork 562632996 (.tip 1749) (.tip 1752)) (.fork 564203686 (.tip 1741) (.tip 1727)))) (.fork 566300838 (.fork 566235558 (.fork 564727846 (.tip 1736) (.tip 1742)) (.fork 566237238 (.tip 1722) (.tip 1717))) (.fork 566759478 (.fork 566302758 (.tip 1728) (.tip 1737)) (.fork 566759718 (.tip 1719) (.fork 566824998 (.tip 1732) (.tip 1743)))))))))) (.fork 605753382 (.fork 588349606 (.fork 572330022 (.fork 571578406 (.fork 571543782 (.fork 571480182 (.fork 571478710 (.fork 571478502 (.tip 7) (.tip 33)) (.fork 571479222 (.tip 315) (.tip 638))) (.fork 571480630 (.fork 571480422 (.tip 17) (.tip 49)) (.fork 571481142 (.tip 324) (.tip 645)))) (.fork 571546150 (.fork 571544742 (.fork 571544230 (.tip 41) (.tip 346)) (.fork 571545702 (.tip 667) (.tip 63))) (.fork 571576486 (.fork 571546662 (.tip 366) (.tip 687)) (.fork 571576518 (.tip 951) (.tip 1961))))) (.fork 572002870 (.fork 571805862 (.fork 571674790 (.fork 571578438 (.tip 969) (.tip 1968)) (.fork 571676710 (.tip 1262) (.tip 1278))) (.fork 572002422 (.fork 571807782 (.tip 1423) (.tip 1437)) (.fork 572002662 (.tip 24) (.tip 56)))) (.fork 572068902 (.fork 572067942 (.fork 572003382 (.tip 330) (.tip 651)) (.fork 572068390 (.tip 69) (.tip 372))) (.fork 572100678 (.fork 572100646 (.tip 693) (.tip 975)) (.fork 572198950 (.tip 1974) (.tip 1284)))))) (.fork 587405350 (.fork 587272422 (.fork 587206902 (.fork 579934246 (.fork 579932326 (.tip 1443) (.tip 1566)) (.fork 580456486 (.tip 1578) (.tip 1584))) (.fork 587208822 (.fork 587207142 (.tip 96) (.tip 122)) (.fork 587209782 (.tip 106) (.tip 719)))) (.fork 587305126 (.fork 587274342 (.fork 587273382 (.tip 130) (.tip 741)) (.fork 587275302 (.tip 151) (.tip 760))) (.fork 587307046 (.fork 587305158 (.tip 1082) (.tip 1981)) (.fork 587403430 (.tip 1099) (.tip 1318))))) (.fork 587829286 (.fork 587731302 (.fork 587536422 (.fork 587534502 (.tip 1333) (.tip 1473)) (.fork 587731062 (.tip 1486) (.tip 113))) (.fork 587796582 (.fork 587732022 (.tip 144) (.tip 725)) (.fork 587797542 (.tip 157) (.tip 766)))) (.fork 588251830 (.fork 587927590 (.fork 587829318 (.tip 1105) (.tip 1993)) (.fork 588058662 (.tip 1339) (.tip 1492))) (.fork 588317350 (.fork 588253750 (.tip 520) (.tip 527)) (.fork 588320934 (.tip 541) (.fork 588322854 (.tip 1610) (.tip 1621)))))))) (.fork 605132838 (.fork 605035062 (.fork 605032694 (.fork 588873766 (.fork 588775990 (.fork 588351526 (.tip 1886) (.tip 1893)) (.fork 588845094 (.tip 533) (.tip 1627))) (.fork 595662886 (.fork 595660966 (.tip 1899) (.tip 1729)) (.fork 596185126 (.tip 1738) (.tip 1744)))) (.fork 605033654 (.fork 605033142 (.fork 605032934 (.tip 8) (.tip 34)) (.fork 605033382 (.tip 316) (.tip 339))) (.fork 605034614 (.fork 605033894 (.tip 639) (.tip 660)) (.fork 605034854 (.tip 18) (.tip 50))))) (.fork 605098214 (.fork 605065398 (.fork 605035574 (.fork 605035302 (.tip 325) (.tip 354)) (.fork 605035814 (.tip 646) (.tip 675))) (.fork 605067318 (.fork 605065638 (.tip 926) (.tip 944)) (.fork 605067558 (.tip 932) (.tip 958)))) (.fork 605100582 (.fork 605099174 (.fork 605098662 (.tip 42) (.tip 347)) (.fork 605100134 (.tip 668) (.tip 64))) (.fork 605130918 (.fork 605101094 (.tip 367) (.tip 688)) (.fork 605130950 (.tip 952) (.tip 1962)))))) (.fork 605393030 (.fork 605261958 (.fork 605165622 (.fork 605163702 (.fork 605132870 (.tip 970) (.tip 1969)) (.fork 605163942 (.tip 1240) (.tip 1255))) (.fork 605229222 (.fork 605165862 (.tip 1245) (.tip 1268)) (.fork 605231142 (.tip 1263) (.tip 1279)))) (.fork 605296694 (.fork 605294774 (.fork 605263878 (.tip 2017) (.tip 2022)) (.fork 605295014 (.tip 1404) (.tip 1416))) (.fork 605360294 (.fork 605296934 (.tip 1408) (.tip 1428)) (.fork 605362214 (.tip 1424) (.tip 1438))))) (.fork 605589558 (.fork 605557302 (.fork 605556854 (.fork 605394950 (.tip 2039) (.tip 2043)) (.fork 605557094 (.tip 25) (.tip 57))) (.fork 605557814 (.fork 605557542 (.tip 331) (.tip 360)) (.fork 605558054 (.tip 652) (.tip 681)))) (.fork 605623334 (.fork 605622374 (.fork 605589798 (.tip 937) (.tip 963)) (.fork 605622822 (.tip 70) (.tip 373))) (.fork 605655110 (.fork 605655078 (.tip 694) (.tip 976)) (.fork 605687862 (.tip 1975) (.fork 605688102 (.tip 1249) (.tip 1272))))))))) (.fork 621613094 (.fork 620828774 (.fork 614010918 (.fork 613423158 (.fork 605884454 (.fork 605818934 (.fork 605786118 (.tip 1285) (.tip 2026)) (.fork 605819174 (.tip 1411) (.tip 1431))) (.fork 613421238 (.fork 605917190 (.tip 1444) (.tip 2046)) (.fork 613421478 (.tip 1551) (.tip 1560)))) (.fork 613519494 (.fork 613486758 (.fork 613423398 (.tip 1554) (.tip 1571)) (.fork 613488678 (.tip 1567) (.tip 1579))) (.fork 613945398 (.fork 613521414 (.tip 2057) (.tip 2060)) (.fork 613945638 (.tip 1556) (.tip 1573))))) (.fork 620764214 (.fork 620762294 (.fork 620761334 (.fork 614043654 (.tip 1585) (.tip 2062)) (.fork 620761574 (.tip 97) (.tip 123))) (.fork 620763254 (.fork 620762534 (.tip 713) (.tip 734)) (.fork 620763494 (.tip 107) (.tip 138)))) (.fork 620795958 (.fork 620794038 (.fork 620764454 (.tip 720) (.tip 748)) (.fork 620794278 (.tip 1057) (.tip 1075))) (.fork 620826854 (.fork 620796198 (.tip 1063) (.tip 1088)) (.fork 620827814 (.tip 131) (.tip 742)))))) (.fork 621088934 (.fork 620894262 (.fork 620861478 (.fork 620859558 (.fork 620829734 (.tip 152) (.tip 761)) (.fork 620859590 (.tip 1083) (.tip 1982))) (.fork 620892342 (.fork 620861510 (.tip 1100) (.tip 1988)) (.fork 620892582 (.tip 1296) (.tip 1311)))) (.fork 621023414 (.fork 620957862 (.fork 620894502 (.tip 1301) (.tip 1323)) (.fork 620959782 (.tip 1319) (.tip 1334))) (.fork 621025334 (.fork 621023654 (.tip 1455) (.tip 1466)) (.fork 621025574 (.tip 1458) (.tip 1478))))) (.fork 621351014 (.fork 621286454 (.fork 621285494 (.fork 621090854 (.tip 1474) (.tip 1487)) (.fork 621285734 (.tip 114) (.tip 145))) (.fork 621318198 (.fork 621286694 (.tip 726) (.tip 754)) (.fork 621318438 (.tip 1068) (.tip 1093)))) (.fork 621416502 (.fork 621383718 (.fork 621351974 (.tip 158) (.tip 767)) (.fork 621383750 (.tip 1106) (.tip 1994))) (.fork 621482022 (.fork 621416742 (.tip 1305) (.tip 1327)) (.fork 621547574 (.tip 1340) (.fork 621547814 (.tip 1461) (.tip 1480)))))))) (.fork 672667942 (.fork 622428198 (.fork 621877286 (.fork 621810086 (.fork 621808182 (.fork 621806262 (.tip 1493) (.tip 521)) (.fork 621809846 (.tip 528) (.tip 1595))) (.fork 621871782 (.fork 621811766 (.tip 1604) (.tip 1598)) (.fork 621875366 (.tip 542) (.tip 1611)))) (.fork 622330422 (.fork 621905958 (.fork 621904038 (.tip 1622) (.tip 1887)) (.fork 621908102 (.tip 1894) (.tip 2065))) (.fork 622334246 (.fork 622334006 (.tip 534) (.tip 1600)) (.fork 622399526 (.tip 1616) (.tip 1628))))) (.fork 672209062 (.fork 629217318 (.fork 629151798 (.fork 629150118 (.tip 1900) (.tip 1723)) (.fork 629215398 (.tip 1718) (.tip 1730))) (.fork 629674278 (.fork 629674038 (.tip 1739) (.tip 1720)) (.fork 629739558 (.tip 1733) (.tip 1745)))) (.fork 672225318 (.fork 672209316 (.fork 672209076 (.tip 1646) (.tip 1671)) (.fork 672223398 (.tip 1674) (.tip 1647))) (.fork 672666022 (.fork 672665782 (.tip 1658) (.tip 1636)) (.fork 672667702 (.tip 1643) (.tip 1638)))))) (.fork 676401318 (.fork 672764038 (.fork 672733222 (.fork 672731316 (.fork 672731302 (.tip 1654) (.tip 1648)) (.fork 672731556 (.tip 1672) (.tip 1675))) (.fork 672733476 (.fork 672733236 (.tip 1659) (.tip 1673)) (.fork 672747558 (.tip 1676) (.tip 1665)))) (.fork 674828326 (.fork 674304166 (.fork 672765958 (.tip 2067) (.tip 2069)) (.fork 674306086 (.tip 1649) (.tip 1660))) (.fork 676337718 (.fork 676336038 (.tip 1666) (.tip 1644)) (.fork 676337958 (.tip 1639) (.tip 1655))))) (.fork 687937716 (.fork 676860198 (.fork 676435974 (.fork 676403238 (.tip 1650) (.tip 1661)) (.fork 676859958 (.tip 2070) (.tip 1641))) (.fork 676958214 (.fork 676925478 (.tip 1656) (.tip 1667)) (.fork 687937702 (.tip 2071) (.tip 1793)))) (.fork 688394662 (.fork 687952038 (.fork 687937956 (.tip 1815) (.tip 1818)) (.fork 687953958 (.tip 1794) (.tip 1802))) (.fork 688459942 (.fork 688396342 (.tip 1791) (.tip 1788)) (.fork 688459956 (.tip 1795) (.fork 688460196 (.tip 1816) (.tip 1819)))))))))))) (.fork 1615009830 (.fork 1610685858 (.fork 1079545910 (.fork 1075319606 (.fork 755568678 (.fork 721492006 (.fork 692129958 (.fork 690032806 (.fork 688462116 (.fork 688461876 (.tip 1803) (.tip 1817)) (.fork 688476198 (.tip 1820) (.tip 1809))) (.fork 690556966 (.fork 690034726 (.tip 1796) (.tip 1804)) (.fork 692064678 (.tip 1810) (.tip 1792)))) (.fork 705761446 (.fork 692588838 (.fork 692131878 (.tip 1797) (.tip 1805)) (.fork 692654118 (.tip 1801) (.tip 1811))) (.fork 706285606 (.fork 705763366 (.tip 1651) (.tip 1662)) (.fork 721490086 (.tip 1668) (.tip 1798))))) (.fork 739774518 (.fork 739252278 (.fork 739250358 (.fork 722014246 (.tip 1806) (.tip 1812)) (.fork 739250598 (.tip 1637) (.tip 1645))) (.fork 739317798 (.fork 739315878 (.tip 1640) (.tip 1652)) (.fork 739348614 (.tip 1663) (.tip 2068)))) (.fork 754980918 (.fork 739840038 (.fork 739774758 (.tip 1642) (.tip 1657)) (.fork 739872774 (.tip 1669) (.tip 2072))) (.fork 755046438 (.fork 755044518 (.tip 1789) (.tip 1799)) (.fork 755503158 (.tip 1807) (.tip 1790)))))) (.fork 1074862646 (.fork 1074829494 (.fork 1074811574 (.fork 1074797478 (.fork 1074797238 (.tip 1813) (.tip 392)) (.fork 1074797492 (.tip 414) (.tip 464))) (.fork 1074813494 (.fork 1074811814 (.tip 393) (.tip 415)) (.fork 1074813734 (.tip 401) (.tip 430)))) (.fork 1074845750 (.fork 1074843830 (.fork 1074829734 (.tip 988) (.tip 1005)) (.fork 1074844070 (.tip 989) (.tip 1006))) (.fork 1074860726 (.fork 1074845990 (.tip 994) (.tip 1020)) (.fork 1074860966 (.tip 394) (.tip 416))))) (.fork 1074879014 (.fork 1074862886 (.fork 1074862770 (.fork 1074862758 (.tip 402) (.tip 422)) (.fork 1074862772 (.tip 457) (.tip 466))) (.fork 1074863012 (.fork 1074863010 (.tip 431) (.tip 461)) (.fork 1074877094 (.tip 470) (.tip 423)))) (.fork 1074895028 (.fork 1074894902 (.fork 1074893222 (.tip 443) (.tip 1007)) (.fork 1074895014 (.tip 995) (.tip 1012))) (.fork 1074909350 (.fork 1074895268 (.tip 1047) (.tip 1050)) (.fork 1074911270 (.tip 1013) (.fork 1075319478 (.tip 1030) (.tip 395)))))))) (.fork 1075417268 (.fork 1075384886 (.fork 1075335734 (.fork 1075321398 (.fork 1075319730 (.fork 1075319718 (.tip 400) (.tip 417)) (.fork 1075319732 (.tip 456) (.tip 465))) (.fork 1075321650 (.fork 1075321638 (.tip 403) (.tip 432)) (.fork 1075321652 (.tip 459) (.tip 468)))) (.fork 1075353654 (.fork 1075351734 (.fork 1075335974 (.tip 408) (.tip 437)) (.fork 1075351974 (.tip 990) (.tip 1008))) (.fork 1075367990 (.fork 1075353894 (.tip 996) (.tip 1021)) (.fork 1075368230 (.tip 1000) (.tip 1025))))) (.fork 1075386930 (.fork 1075385126 (.fork 1075385010 (.fork 1075384998 (.tip 409) (.tip 424)) (.fork 1075385012 (.tip 458) (.tip 467))) (.fork 1075385252 (.fork 1075385250 (.tip 438) (.tip 462)) (.fork 1075386918 (.tip 471) (.tip 444)))) (.fork 1075401254 (.fork 1075387170 (.fork 1075386932 (.tip 460) (.tip 469)) (.fork 1075387172 (.tip 463) (.tip 472))) (.fork 1075417254 (.fork 1075417142 (.tip 450) (.tip 1001)) (.fork 1075417266 (.tip 1014) (.tip 1043)))))) (.fork 1077416742 (.fork 1075419428 (.fork 1075419174 (.fork 1075417506 (.fork 1075417382 (.tip 1048) (.tip 1026)) (.fork 1075417508 (.tip 1045) (.tip 1051))) (.fork 1075419188 (.fork 1075419186 (.tip 1031) (.tip 1044)) (.fork 1075419426 (.tip 1049) (.tip 1046)))) (.fork 1076957862 (.fork 1076892582 (.fork 1075433510 (.tip 1052) (.tip 1037)) (.fork 1076894502 (.tip 418) (.tip 433))) (.fork 1076990118 (.fork 1076959782 (.tip 425) (.tip 445)) (.fork 1076992038 (.tip 1015) (.tip 1032))))) (.fork 1079021990 (.fork 1078989734 (.fork 1077514278 (.fork 1077482022 (.tip 439) (.tip 451)) (.fork 1078989494 (.tip 1038) (.tip 396))) (.fork 1078991654 (.fork 1078991414 (.tip 419) (.tip 404)) (.fork 1079021750 (.tip 434) (.tip 991)))) (.fork 1079056934 (.fork 1079023910 (.fork 1079023670 (.tip 1009) (.tip 997)) (.fork 1079055014 (.tip 1022) (.tip 426))) (.fork 1079089190 (.fork 1079087270 (.tip 446) (.tip 1016)) (.fork 1079513654 (.tip 1033) (.fork 1079513894 (.tip 410) (.tip 440))))))))) (.fork 1141971494 (.fork 1092718758 (.fork 1091080614 (.fork 1090574390 (.fork 1090558134 (.fork 1079579174 (.fork 1079546150 (.tip 1002) (.tip 1027)) (.fork 1079611430 (.tip 452) (.tip 1039))) (.fork 1090572470 (.fork 1090558374 (.tip 1116) (.tip 1132)) (.fork 1090572710 (.tip 1117) (.tip 1133)))) (.fork 1090623908 (.fork 1090623654 (.fork 1090574630 (.tip 1122) (.tip 1146)) (.fork 1090623668 (.tip 1138) (.tip 1171))) (.fork 1090639910 (.fork 1090637990 (.tip 1174) (.tip 1139)) (.fork 1091080374 (.tip 1156) (.tip 1118))))) (.fork 1091146022 (.fork 1091096870 (.fork 1091082534 (.fork 1091082294 (.tip 1134) (.tip 1123)) (.fork 1091096630 (.tip 1147) (.tip 1127))) (.fork 1091145894 (.fork 1091145782 (.tip 1151) (.tip 1128)) (.fork 1091145908 (.tip 1140) (.tip 1172)))) (.fork 1091147826 (.fork 1091146148 (.fork 1091146146 (.tip 1152) (.tip 1170)) (.fork 1091147814 (.tip 1175) (.tip 1157))) (.fork 1091148068 (.fork 1091147828 (.tip 1169) (.tip 1173)) (.fork 1091162150 (.tip 1176) (.tip 1163)))))) (.fork 1108447398 (.fork 1094817830 (.fork 1094750630 (.fork 1093242918 (.fork 1092720678 (.tip 1141) (.tip 1158)) (.fork 1094750390 (.tip 1164) (.tip 1119))) (.fork 1094752550 (.fork 1094752310 (.tip 1135) (.tip 1124)) (.fork 1094815910 (.tip 1148) (.tip 1142)))) (.fork 1108349622 (.fork 1095274790 (.fork 1095274550 (.tip 1159) (.tip 1129)) (.fork 1095340070 (.tip 1153) (.tip 1165))) (.fork 1108415142 (.fork 1108351542 (.tip 397) (.tip 405)) (.fork 1108417062 (.tip 427) (.tip 447))))) (.fork 1141904054 (.fork 1108971558 (.fork 1108873782 (.fork 1108449318 (.tip 1017) (.tip 1034)) (.fork 1108939302 (.tip 411) (.tip 453))) (.fork 1124177958 (.fork 1124176038 (.tip 1040) (.tip 1143)) (.fork 1124700198 (.tip 1160) (.tip 1166)))) (.fork 1141936310 (.fork 1141905974 (.fork 1141904294 (.tip 398) (.tip 420)) (.fork 1141906214 (.tip 406) (.tip 435))) (.fork 1141938230 (.fork 1141936550 (.tip 992) (.tip 1010)) (.fork 1141938470 (.tip 998) (.fork 1141969574 (.tip 1023) (.tip 428)))))))) (.fork 1610634662 (.fork 1158189350 (.fork 1142525990 (.fork 1142428454 (.fork 1142003750 (.fork 1142001830 (.tip 448) (.tip 1018)) (.fork 1142428214 (.tip 1035) (.tip 412))) (.fork 1142460710 (.fork 1142460470 (.tip 441) (.tip 1003)) (.fork 1142493734 (.tip 1028) (.tip 454)))) (.fork 1157667110 (.fork 1157665190 (.fork 1157664950 (.tip 1041) (.tip 1120)) (.fork 1157666870 (.tip 1136) (.tip 1125))) (.fork 1157732390 (.fork 1157730470 (.tip 1149) (.tip 1144)) (.fork 1158189110 (.tip 1161) (.tip 1130))))) (.fork 1610619574 (.fork 1610619254 (.fork 1610617334 (.fork 1158254630 (.tip 1154) (.tip 1167)) (.fork 1610619126 (.tip 178) (.tip 179))) (.fork 1610619378 (.fork 1610619366 (.tip 187) (.tip 203)) (.fork 1610619380 (.tip 246) (.tip 255)))) (.fork 1610633462 (.fork 1610620086 (.fork 1610619828 (.tip 473) (.tip 510)) (.fork 1610620326 (.tip 781) (.tip 800))) (.fork 1610633910 (.fork 1610633702 (.tip 180) (.tip 204)) (.fork 1610634422 (.tip 474) (.tip 782)))))) (.fork 1610683814 (.fork 1610666166 (.fork 1610636342 (.fork 1610635622 (.fork 1610635382 (.tip 801) (.tip 189)) (.fork 1610635830 (.tip 219) (.tip 482))) (.fork 1610651830 (.fork 1610636582 (.tip 788) (.tip 815)) (.fork 1610652070 (.tip 1177) (.tip 1193)))) (.fork 1610682614 (.fork 1610668086 (.fork 1610666406 (.tip 1178) (.tip 1194)) (.fork 1610668326 (.tip 1183) (.tip 1207))) (.fork 1610683062 (.fork 1610682854 (.tip 181) (.tip 205)) (.fork 1610683574 (.tip 475) (.tip 783))))) (.fork 1610684982 (.fork 1610684660 (.fork 1610684646 (.fork 1610684534 (.tip 802) (.tip 190)) (.fork 1610684658 (.tip 211) (.tip 248))) (.fork 1610684898 (.fork 1610684774 (.tip 257) (.tip 220)) (.fork 1610684900 (.tip 252) (.tip 261)))) (.fork 1610685494 (.fork 1610685106 (.fork 1610685094 (.tip 483) (.tip 495)) (.fork 1610685108 (.tip 507) (.tip 512))) (.fork 1610685618 (.fork 1610685606 (.tip 789) (.tip 807)) (.fork 1610685620 (.tip 840) (.fork 1610685734 (.tip 846) (.tip 816)))))))))) (.fork 1611501702 (.fork 1611207140 (.fork 1611141494 (.fork 1610750374 (.fork 1610717364 (.fork 1610699942 (.fork 1610698982 (.fork 1610685860 (.tip 843) (.tip 849)) (.fork 1610699430 (.tip 212) (.tip 496))) (.fork 1610701862 (.fork 1610700902 (.tip 808) (.tip 233)) (.fork 1610717350 (.tip 827) (.tip 1199)))) (.fork 1610731718 (.fork 1610717604 (.fork 1610717382 (.tip 1230) (.tip 1996)) (.fork 1610731686 (.tip 1233) (.tip 1200))) (.fork 1610733638 (.fork 1610733606 (.tip 1997) (.tip 1217)) (.fork 1610750134 (.tip 2002) (.tip 1348))))) (.fork 1610881446 (.fork 1610829990 (.fork 1610815668 (.fork 1610815654 (.tip 1361) (.tip 1366)) (.fork 1610815908 (.tip 1395) (.tip 1398))) (.fork 1610848390 (.fork 1610831910 (.tip 1367) (.tip 1382)) (.fork 1610881206 (.tip 2028) (.tip 1501)))) (.fork 1610961062 (.fork 1610946740 (.fork 1610946726 (.tip 1511) (.tip 1515)) (.fork 1610946980 (.tip 1542) (.tip 1545))) (.fork 1610979462 (.fork 1610962982 (.tip 1516) (.tip 1529)) (.fork 1611141366 (.tip 2048) (.tip 182)))))) (.fork 1611157622 (.fork 1611142566 (.fork 1611141814 (.fork 1611141618 (.fork 1611141606 (.tip 188) (.tip 206)) (.fork 1611141620 (.tip 247) (.tip 256))) (.fork 1611142068 (.fork 1611141942 (.tip 476) (.tip 481)) (.fork 1611142326 (.tip 511) (.tip 784)))) (.fork 1611143540 (.fork 1611143526 (.fork 1611143286 (.tip 803) (.tip 191)) (.fork 1611143538 (.tip 221) (.tip 250))) (.fork 1611144246 (.fork 1611143734 (.tip 259) (.tip 484)) (.fork 1611144486 (.tip 790) (.tip 817))))) (.fork 1611176230 (.fork 1611158822 (.fork 1611158070 (.fork 1611157862 (.tip 196) (.tip 226)) (.fork 1611158582 (.tip 489) (.tip 794))) (.fork 1611174310 (.fork 1611174070 (.tip 821) (.tip 1179)) (.fork 1611175990 (.tip 1195) (.tip 1184)))) (.fork 1611206886 (.fork 1611190566 (.fork 1611190326 (.tip 1208) (.tip 1188)) (.fork 1611206774 (.tip 1212) (.tip 197))) (.fork 1611206900 (.fork 1611206898 (.tip 213) (.tip 249)) (.fork 1611207014 (.tip 258) (.fork 1611207138 (.tip 227) (.tip 253)))))))) (.fork 1611239844 (.fork 1611209060 (.fork 1611207860 (.fork 1611207348 (.fork 1611207334 (.fork 1611207222 (.tip 262) (.tip 490)) (.fork 1611207346 (.tip 497) (.tip 508))) (.fork 1611207846 (.fork 1611207734 (.tip 513) (.tip 795)) (.fork 1611207858 (.tip 809) (.tip 841)))) (.fork 1611208806 (.fork 1611208098 (.fork 1611207974 (.tip 847) (.tip 822)) (.fork 1611208100 (.tip 844) (.tip 850))) (.fork 1611208820 (.fork 1611208818 (.tip 234) (.tip 251)) (.fork 1611209058 (.tip 260) (.tip 254))))) (.fork 1611223142 (.fork 1611209778 (.fork 1611209268 (.fork 1611209266 (.tip 263) (.tip 509)) (.fork 1611209766 (.tip 514) (.tip 828))) (.fork 1611210018 (.fork 1611209780 (.tip 842) (.tip 848)) (.fork 1611210020 (.tip 845) (.tip 851)))) (.fork 1611239590 (.fork 1611224102 (.fork 1611223590 (.tip 240) (.tip 503)) (.fork 1611239478 (.tip 834) (.tip 1189))) (.fork 1611239622 (.fork 1611239604 (.tip 1201) (.tip 1231)) (.fork 1611239718 (.tip 1998) (.tip 1213)))))) (.fork 1611339814 (.fork 1611272614 (.fork 1611241764 (.fork 1611241524 (.fork 1611241510 (.tip 1234) (.tip 1218)) (.fork 1611241542 (.tip 1232) (.tip 2003))) (.fork 1611255878 (.fork 1611255846 (.tip 1235) (.tip 1224)) (.fork 1611272374 (.tip 2007) (.tip 1349)))) (.fork 1611288870 (.fork 1611274534 (.fork 1611274294 (.tip 1362) (.tip 1353)) (.fork 1611288630 (.tip 1374) (.tip 1357))) (.fork 1611337908 (.fork 1611337894 (.tip 1378) (.tip 1368)) (.fork 1611338148 (.tip 1396) (.tip 1399))))) (.fork 1611405366 (.fork 1611370630 (.fork 1611340068 (.fork 1611339828 (.tip 1383) (.tip 1397)) (.fork 1611354150 (.tip 1400) (.tip 1389))) (.fork 1611403446 (.fork 1611386886 (.tip 2029) (.tip 2033)) (.fork 1611403686 (.tip 1502) (.tip 1512)))) (.fork 1611469220 (.fork 1611468966 (.fork 1611405606 (.tip 1505) (.tip 1523)) (.fork 1611468980 (.tip 1517) (.tip 1543))) (.fork 1611470900 (.fork 1611470886 (.tip 1546) (.tip 1530)) (.fork 1611471140 (.tip 1544) (.fork 1611485222 (.tip 1547) (.tip 1536))))))))) (.fork 1612290054 (.fork 1612189878 (.fork 1611733158 (.fork 1611727782 (.fork 1611678630 (.fork 1611664294 (.fork 1611664054 (.tip 2049) (.tip 556)) (.fork 1611678390 (.tip 577) (.tip 557))) (.fork 1611680550 (.fork 1611680310 (.tip 578) (.tip 564)) (.fork 1611727542 (.tip 593) (.tip 558)))) (.fork 1611729588 (.fork 1611729574 (.fork 1611729462 (.tip 579) (.tip 565)) (.fork 1611729586 (.tip 585) (.tip 619))) (.fork 1611729826 (.fork 1611729702 (.tip 626) (.tip 594)) (.fork 1611729828 (.tip 622) (.tip 630))))) (.fork 1611776166 (.fork 1611745830 (.fork 1611733412 (.fork 1611733172 (.tip 1686) (.tip 1710)) (.fork 1611743910 (.tip 1713) (.tip 586))) (.fork 1611749414 (.fork 1611747494 (.tip 606) (.tip 1687)) (.fork 1611761830 (.tip 1697) (.tip 1908)))) (.fork 1612186548 (.fork 1612186294 (.fork 1611778086 (.tip 1909) (.tip 1916)) (.fork 1612186534 (.tip 559) (.tip 580))) (.fork 1612188454 (.fork 1612188214 (.tip 625) (.tip 566)) (.fork 1612188468 (.tip 595) (.tip 628)))))) (.fork 1612253986 (.fork 1612251826 (.fork 1612202550 (.fork 1612191798 (.fork 1612190118 (.tip 1677) (.tip 1683)) (.fork 1612192038 (.tip 1678) (.tip 1694))) (.fork 1612251702 (.fork 1612202790 (.tip 571) (.tip 600)) (.fork 1612251814 (.tip 572) (.tip 587)))) (.fork 1612252068 (.fork 1612251942 (.fork 1612251828 (.tip 620) (.tip 627)) (.fork 1612252066 (.tip 601) (.tip 623))) (.fork 1612253746 (.fork 1612253734 (.tip 631) (.tip 607)) (.fork 1612253748 (.tip 621) (.tip 629))))) (.fork 1612268070 (.fork 1612255652 (.fork 1612255398 (.fork 1612253988 (.tip 624) (.tip 632)) (.fork 1612255412 (.tip 1688) (.tip 1711))) (.fork 1612257332 (.fork 1612257318 (.tip 1714) (.tip 1698)) (.fork 1612257572 (.tip 1712) (.tip 1715)))) (.fork 1612284324 (.fork 1612284070 (.fork 1612271654 (.tip 613) (.tip 1704)) (.fork 1612284084 (.tip 1910) (.tip 1929))) (.fork 1612286004 (.fork 1612285990 (.tip 1931) (.tip 1917)) (.fork 1612286244 (.tip 1930) (.fork 1612288134 (.tip 1932) (.tip 2073)))))))) (.fork 1613858854 (.fork 1613238630 (.fork 1612782630 (.fork 1612779750 (.fork 1612714470 (.fork 1612300326 (.tip 2074) (.tip 1923)) (.fork 1612716390 (.tip 207) (.tip 222))) (.fork 1612780710 (.fork 1612780198 (.tip 214) (.tip 498)) (.fork 1612781670 (.tip 810) (.tip 235)))) (.fork 1612912678 (.fork 1612814374 (.fork 1612812454 (.tip 829) (.tip 1202)) (.fork 1612910758 (.tip 1219) (.tip 1369))) (.fork 1613043750 (.fork 1613041830 (.tip 1384) (.tip 1518)) (.fork 1613238390 (.tip 1531) (.tip 198))))) (.fork 1613565990 (.fork 1613304870 (.fork 1613303910 (.fork 1613239590 (.tip 228) (.tip 823)) (.fork 1613304358 (.tip 241) (.tip 504))) (.fork 1613336646 (.fork 1613336614 (.tip 835) (.tip 1225)) (.fork 1613434918 (.tip 2008) (.tip 1390)))) (.fork 1613826598 (.fork 1613761318 (.fork 1613759398 (.tip 1537) (.tip 581)) (.fork 1613824678 (.tip 596) (.tip 588))) (.fork 1613830182 (.fork 1613828262 (.tip 608) (.tip 1689)) (.fork 1613856934 (.tip 1699) (.tip 1911)))))) (.fork 1614844326 (.fork 1614812342 (.fork 1614381094 (.fork 1614348838 (.fork 1614283558 (.tip 1918) (.tip 602)) (.fork 1614352422 (.tip 614) (.tip 1705))) (.fork 1614811622 (.fork 1614811382 (.tip 1924) (.tip 183)) (.fork 1614811830 (.tip 208) (.tip 477)))) (.fork 1614813750 (.fork 1614813302 (.fork 1614812582 (.tip 785) (.tip 804)) (.fork 1614813542 (.tip 192) (.tip 223))) (.fork 1614814502 (.fork 1614814262 (.tip 485) (.tip 791)) (.fork 1614844086 (.tip 818) (.tip 1180))))) (.fork 1614909606 (.fork 1614877350 (.fork 1614846246 (.fork 1614846006 (.tip 1196) (.tip 1185)) (.fork 1614876902 (.tip 1209) (.tip 215))) (.fork 1614878822 (.fork 1614877862 (.tip 499) (.tip 811)) (.fork 1614879782 (.tip 236) (.tip 830)))) (.fork 1614942390 (.fork 1614911526 (.fork 1614909638 (.tip 1203) (.tip 1999)) (.fork 1614911558 (.tip 1220) (.tip 2004))) (.fork 1614944310 (.fork 1614942630 (.tip 1350) (.tip 1363)) (.fork 1614944550 (.tip 1354) (.fork 1615007910 (.tip 1375) (.tip 1370))))))))))) (.fork 1749618726 (.fork 1644793926 (.fork 1621692454 (.fork 1615858470 (.fork 1615401062 (.fork 1615171718 (.fork 1615075382 (.fork 1615073462 (.fork 1615040646 (.tip 1385) (.tip 2030)) (.fork 1615073702 (.tip 1503) (.tip 1513))) (.fork 1615138982 (.fork 1615075622 (.tip 1506) (.tip 1524)) (.fork 1615140902 (.tip 1519) (.tip 1532)))) (.fork 1615336502 (.fork 1615335782 (.fork 1615335542 (.tip 2050) (.tip 199)) (.fork 1615335990 (.tip 229) (.tip 491))) (.fork 1615368246 (.fork 1615336742 (.tip 796) (.tip 824)) (.fork 1615368486 (.tip 1190) (.tip 1214))))) (.fork 1615564806 (.fork 1615433798 (.fork 1615402022 (.fork 1615401510 (.tip 242) (.tip 505)) (.fork 1615433766 (.tip 836) (.tip 1226))) (.fork 1615466790 (.fork 1615466550 (.tip 2009) (.tip 1358)) (.fork 1615532070 (.tip 1379) (.tip 1391)))) (.fork 1615695878 (.fork 1615597862 (.fork 1615597622 (.tip 2034) (.tip 1508)) (.fork 1615663142 (.tip 1526) (.tip 1538))) (.fork 1615856550 (.fork 1615856310 (.tip 2052) (.tip 560)) (.fork 1615858230 (.tip 582) (.tip 567)))))) (.fork 1616482310 (.fork 1615956006 (.fork 1615923750 (.fork 1615861814 (.fork 1615860134 (.tip 597) (.tip 1684)) (.fork 1615921830 (.tip 1679) (.tip 589))) (.fork 1615927334 (.fork 1615925414 (.tip 609) (.tip 1690)) (.fork 1615954086 (.tip 1700) (.tip 1912)))) (.fork 1616384294 (.fork 1616380710 (.fork 1616380470 (.tip 1919) (.tip 573)) (.fork 1616384054 (.tip 603) (.tip 1681))) (.fork 1616449574 (.fork 1616445990 (.tip 1695) (.tip 615)) (.fork 1616478246 (.tip 1706) (.tip 1925))))) (.fork 1619595430 (.fork 1619087526 (.fork 1619073204 (.fork 1619073190 (.tip 2075) (.tip 1759)) (.fork 1619073444 (.tip 1782) (.tip 1785))) (.fork 1619530150 (.fork 1619089446 (.tip 1760) (.tip 1769)) (.fork 1619531830 (.tip 1757) (.tip 1753)))) (.fork 1619597364 (.fork 1619595684 (.fork 1619595444 (.tip 1761) (.tip 1783)) (.fork 1619597350 (.tip 1786) (.tip 1770))) (.fork 1619611686 (.fork 1619597604 (.tip 1784) (.tip 1787)) (.fork 1621168294 (.tip 1776) (.fork 1621170214 (.tip 1762) (.tip 1771)))))))) (.fork 1629585574 (.fork 1627918758 (.fork 1627461798 (.fork 1623724086 (.fork 1623265446 (.fork 1623200166 (.tip 1777) (.tip 1758)) (.fork 1623267366 (.tip 1763) (.tip 1772))) (.fork 1623789606 (.fork 1623724326 (.tip 1755) (.tip 1767)) (.fork 1623822342 (.tip 1778) (.tip 2077)))) (.fork 1627478054 (.fork 1627462052 (.fork 1627461812 (.tip 1824) (.tip 1846)) (.fork 1627476134 (.tip 1849) (.tip 1825))) (.fork 1627504806 (.fork 1627490470 (.tip 1833) (.tip 1933)) (.fork 1627506726 (.tip 1934) (.tip 1941))))) (.fork 1628000294 (.fork 1627984292 (.fork 1627984038 (.fork 1627920438 (.tip 1823) (.tip 1821)) (.fork 1627984052 (.tip 1826) (.tip 1847))) (.fork 1627985972 (.fork 1627985958 (.tip 1850) (.tip 1834)) (.fork 1627986212 (.tip 1848) (.tip 1851)))) (.fork 1628014644 (.fork 1628012964 (.fork 1628012710 (.tip 1840) (.tip 1935)) (.fork 1628014630 (.tip 1955) (.tip 1942))) (.fork 1629556902 (.fork 1628028966 (.tip 1954) (.tip 1948)) (.fork 1629558822 (.tip 1827) (.tip 1835)))))) (.fork 1644237478 (.fork 1632112934 (.fork 1631654054 (.fork 1630081062 (.fork 1629587494 (.tip 1936) (.tip 1943)) (.fork 1630109734 (.tip 1841) (.tip 1949))) (.fork 1631682726 (.fork 1631655974 (.tip 1828) (.tip 1836)) (.fork 1631684646 (.tip 1937) (.tip 1944)))) (.fork 1644171958 (.fork 1632206886 (.fork 1632178214 (.tip 1832) (.tip 1842)) (.fork 1644171510 (.tip 1950) (.tip 184))) (.fork 1644173878 (.fork 1644173430 (.tip 478) (.tip 193)) (.fork 1644237030 (.tip 486) (.tip 216))))) (.fork 1644499110 (.fork 1644269734 (.fork 1644238950 (.fork 1644237990 (.tip 500) (.tip 812)) (.fork 1644239910 (.tip 237) (.tip 831))) (.fork 1644368038 (.fork 1644271654 (.tip 1204) (.tip 1221)) (.fork 1644369958 (.tip 1371) (.tip 1386)))) (.fork 1644696118 (.fork 1644695670 (.fork 1644501030 (.tip 1520) (.tip 1533)) (.fork 1644695910 (.tip 200) (.tip 230))) (.fork 1644761190 (.fork 1644696630 (.tip 492) (.tip 797)) (.fork 1644762150 (.tip 243) (.fork 1644793894 (.tip 837) (.tip 1227))))))))) (.fork 1678251302 (.fork 1677728822 (.fork 1652627494 (.fork 1645287462 (.fork 1645218358 (.fork 1645023270 (.fork 1644892198 (.tip 2010) (.tip 1392)) (.fork 1645216438 (.tip 1539) (.tip 561))) (.fork 1645283878 (.fork 1645281958 (.tip 568) (.tip 590)) (.fork 1645285542 (.tip 610) (.tip 1691)))) (.fork 1645806118 (.fork 1645316134 (.fork 1645314214 (.tip 1701) (.tip 1913)) (.fork 1645740598 (.tip 1920) (.tip 574))) (.fork 1645838374 (.fork 1645809702 (.tip 616) (.tip 1707)) (.fork 1652625574 (.tip 1926) (.tip 1764))))) (.fork 1677725942 (.fork 1661042854 (.fork 1661014182 (.fork 1653149734 (.tip 1773) (.tip 1779)) (.fork 1661016102 (.tip 1829) (.tip 1837))) (.fork 1661538342 (.fork 1661044774 (.tip 1938) (.tip 1945)) (.fork 1661567014 (.tip 1843) (.tip 1951)))) (.fork 1677727142 (.fork 1677726390 (.fork 1677726182 (.tip 185) (.tip 209)) (.fork 1677726902 (.tip 479) (.tip 786))) (.fork 1677728102 (.fork 1677727862 (.tip 805) (.tip 194)) (.fork 1677728310 (.tip 224) (.tip 487)))))) (.fork 1677857190 (.fork 1677792422 (.fork 1677760566 (.fork 1677758646 (.fork 1677729062 (.tip 792) (.tip 819)) (.fork 1677758886 (.tip 1181) (.tip 1197))) (.fork 1677791462 (.fork 1677760806 (.tip 1186) (.tip 1210)) (.fork 1677791910 (.tip 217) (.tip 501)))) (.fork 1677824198 (.fork 1677794342 (.fork 1677793382 (.tip 813) (.tip 238)) (.fork 1677824166 (.tip 832) (.tip 1205))) (.fork 1677826118 (.fork 1677826086 (.tip 2000) (.tip 1222)) (.fork 1677856950 (.tip 2005) (.tip 1351))))) (.fork 1677989942 (.fork 1677924390 (.fork 1677859110 (.fork 1677858870 (.tip 1364) (.tip 1355)) (.fork 1677922470 (.tip 1376) (.tip 1372))) (.fork 1677988022 (.fork 1677955206 (.tip 1387) (.tip 2031)) (.fork 1677988262 (.tip 1504) (.tip 1514)))) (.fork 1678086278 (.fork 1678053542 (.fork 1677990182 (.tip 1507) (.tip 1525)) (.fork 1678055462 (.tip 1521) (.tip 1534))) (.fork 1678250342 (.fork 1678250102 (.tip 2051) (.tip 201)) (.fork 1678250550 (.tip 231) (.fork 1678251062 (.tip 493) (.tip 798)))))))) (.fork 1679396870 (.fork 1678773030 (.fork 1678381350 (.fork 1678316582 (.fork 1678283046 (.fork 1678282806 (.tip 825) (.tip 1191)) (.fork 1678315622 (.tip 1215) (.tip 244))) (.fork 1678348358 (.fork 1678348326 (.tip 838) (.tip 1228)) (.fork 1678381110 (.tip 2011) (.tip 1359)))) (.fork 1678577702 (.fork 1678512182 (.fork 1678446630 (.tip 1380) (.tip 1393)) (.fork 1678512422 (.tip 1509) (.tip 1527))) (.fork 1678771110 (.fork 1678770870 (.tip 1540) (.tip 562)) (.fork 1678772790 (.tip 583) (.tip 569))))) (.fork 1678870566 (.fork 1678838310 (.fork 1678776374 (.fork 1678774694 (.tip 598) (.tip 1685)) (.fork 1678836390 (.tip 1680) (.tip 591))) (.fork 1678841894 (.fork 1678839974 (.tip 611) (.tip 1692)) (.fork 1678868646 (.tip 1702) (.tip 1914)))) (.fork 1679298854 (.fork 1679295270 (.fork 1679295030 (.tip 1921) (.tip 575)) (.fork 1679298614 (.tip 604) (.tip 1682))) (.fork 1679364134 (.fork 1679360550 (.tip 1696) (.tip 617)) (.fork 1679392806 (.tip 1708) (.tip 1927)))))) (.fork 1744902324 (.fork 1694568614 (.fork 1686638646 (.fork 1686180006 (.fork 1686116406 (.tip 2076) (.tip 1754)) (.fork 1686181926 (.tip 1765) (.tip 1774))) (.fork 1686704166 (.fork 1686638886 (.tip 1756) (.tip 1768)) (.fork 1686736902 (.tip 1780) (.tip 2078)))) (.fork 1695027254 (.fork 1694597286 (.fork 1694570534 (.tip 1830) (.tip 1838)) (.fork 1694599206 (.tip 1939) (.tip 1946))) (.fork 1695121446 (.fork 1695092774 (.tip 1822) (.tip 1844)) (.fork 1744902310 (.tip 1952) (.tip 1853))))) (.fork 1745426484 (.fork 1745424550 (.fork 1744916646 (.fork 1744902564 (.tip 1875) (.tip 1878)) (.fork 1744918566 (.tip 1854) (.tip 1862))) (.fork 1745424804 (.fork 1745424564 (.tip 1855) (.tip 1876)) (.fork 1745426470 (.tip 1879) (.tip 1863)))) (.fork 1746999334 (.fork 1745440806 (.fork 1745426724 (.tip 1877) (.tip 1880)) (.fork 1746997414 (.tip 1869) (.tip 1856))) (.fork 1749094566 (.fork 1747521574 (.tip 1864) (.tip 1870)) (.fork 1749096486 (.tip 1857) (.fork 1749553446 (.tip 1865) (.tip 1861)))))))))) (.fork 2701856806 (.fork 2685931878 (.fork 2685410358 (.fork 2165413926 (.fork 2165314230 (.fork 1812009126 (.fork 1778456614 (.fork 1778454694 (.tip 1871) (.tip 1858)) (.fork 1778978854 (.tip 1866) (.tip 1872))) (.fork 1812467766 (.fork 1812011046 (.tip 1859) (.tip 1867)) (.fork 1812533286 (.tip 1852) (.tip 1873)))) (.fork 2165348406 (.fork 2165346486 (.fork 2165316150 (.tip 272) (.tip 280)) (.fork 2165346726 (.tip 858) (.tip 876))) (.fork 2165379750 (.fork 2165348646 (.tip 864) (.tip 890)) (.fork 2165412006 (.tip 294) (.tip 884))))) (.fork 2685407926 (.fork 2165903910 (.fork 2165870646 (.fork 2165838390 (.tip 902) (.tip 286)) (.fork 2165870886 (.tip 869) (.tip 895))) (.fork 2685407478 (.fork 2165936166 (.tip 298) (.tip 908)) (.fork 2685407718 (.tip 9) (.tip 35)))) (.fork 2685409398 (.fork 2685408438 (.fork 2685408166 (.tip 317) (.tip 340)) (.fork 2685408678 (.tip 640) (.tip 661))) (.fork 2685409846 (.fork 2685409638 (.tip 19) (.tip 51)) (.fork 2685410086 (.tip 326) (.tip 355)))))) (.fork 2685538486 (.fork 2685473958 (.fork 2685442102 (.fork 2685440182 (.fork 2685410598 (.tip 647) (.tip 676)) (.fork 2685440422 (.tip 927) (.tip 945))) (.fork 2685472998 (.fork 2685442342 (.tip 933) (.tip 959)) (.fork 2685473446 (.tip 43) (.tip 348)))) (.fork 2685505702 (.fork 2685475366 (.fork 2685474918 (.tip 669) (.tip 65)) (.fork 2685475878 (.tip 368) (.tip 689))) (.fork 2685507622 (.fork 2685505734 (.tip 953) (.tip 1963)) (.fork 2685507654 (.tip 971) (.tip 1970))))) (.fork 2685669558 (.fork 2685604006 (.fork 2685540406 (.fork 2685538726 (.tip 1241) (.tip 1256)) (.fork 2685540646 (.tip 1246) (.tip 1269))) (.fork 2685636742 (.fork 2685605926 (.tip 1264) (.tip 1280)) (.fork 2685638662 (.tip 2018) (.tip 2023)))) (.fork 2685735078 (.fork 2685671478 (.fork 2685669798 (.tip 1405) (.tip 1417)) (.fork 2685671718 (.tip 1409) (.tip 1429))) (.fork 2685767814 (.fork 2685736998 (.tip 1425) (.tip 1439)) (.fork 2685769734 (.tip 2040) (.fork 2685931638 (.tip 2044) (.tip 26)))))))) (.fork 2701169062 (.fork 2686193718 (.fork 2685997606 (.fork 2685932838 (.fork 2685932326 (.fork 2685932086 (.tip 58) (.tip 332)) (.fork 2685932598 (.tip 361) (.tip 653))) (.fork 2685964582 (.fork 2685964342 (.tip 682) (.tip 938)) (.fork 2685997158 (.tip 964) (.tip 71)))) (.fork 2686062646 (.fork 2686029862 (.fork 2685998118 (.tip 374) (.tip 695)) (.fork 2686029894 (.tip 977) (.tip 1976))) (.fork 2686128166 (.fork 2686062886 (.tip 1250) (.tip 1273)) (.fork 2686160902 (.tip 1286) (.tip 2027))))) (.fork 2701136358 (.fork 2693861542 (.fork 2686259238 (.fork 2686193958 (.tip 1412) (.tip 1432)) (.fork 2686291974 (.tip 1445) (.tip 2047))) (.fork 2694385702 (.fork 2693863462 (.tip 1568) (.tip 1580)) (.fork 2701136118 (.tip 1586) (.tip 98)))) (.fork 2701138278 (.fork 2701137318 (.fork 2701137078 (.tip 124) (.tip 714)) (.fork 2701138038 (.tip 735) (.tip 108))) (.fork 2701139238 (.fork 2701138998 (.tip 139) (.tip 721)) (.fork 2701168822 (.tip 749) (.tip 1058)))))) (.fork 2701334566 (.fork 2701234374 (.fork 2701202598 (.fork 2701170982 (.fork 2701170742 (.tip 1076) (.tip 1064)) (.fork 2701201638 (.tip 1089) (.tip 132))) (.fork 2701204518 (.fork 2701203558 (.tip 743) (.tip 153)) (.fork 2701234342 (.tip 762) (.tip 1084)))) (.fork 2701267366 (.fork 2701236294 (.fork 2701236262 (.tip 1983) (.tip 1101)) (.fork 2701267126 (.tip 1989) (.tip 1297))) (.fork 2701269286 (.fork 2701269046 (.tip 1312) (.tip 1302)) (.fork 2701332646 (.tip 1324) (.tip 1320))))) (.fork 2701661478 (.fork 2701465638 (.fork 2701400118 (.fork 2701398438 (.tip 1335) (.tip 1467)) (.fork 2701463718 (.tip 1459) (.tip 1475))) (.fork 2701660518 (.fork 2701660278 (.tip 1488) (.tip 115)) (.fork 2701661238 (.tip 146) (.tip 727)))) (.fork 2701726758 (.fork 2701693222 (.fork 2701692982 (.tip 755) (.tip 1069)) (.fork 2701725798 (.tip 1094) (.tip 159))) (.fork 2701758534 (.fork 2701758502 (.tip 768) (.tip 1107)) (.fork 2701791286 (.tip 1995) (.fork 2701791526 (.tip 1306) (.tip 1328))))))))) (.fork 3758166246 (.fork 3222344358 (.fork 2709592102 (.fork 2702252070 (.fork 2702181046 (.fork 2701922598 (.fork 2701922358 (.tip 1341) (.tip 1462)) (.fork 2701987878 (.tip 1481) (.tip 1494))) (.fork 2702246566 (.fork 2702182966 (.tip 522) (.tip 529)) (.fork 2702250150 (.tip 543) (.tip 1612)))) (.fork 2702770726 (.fork 2702280742 (.fork 2702278822 (.tip 1623) (.tip 1888)) (.fork 2702705206 (.tip 1895) (.tip 535))) (.fork 2702802982 (.fork 2702774310 (.tip 547) (.tip 1629)) (.fork 2709590182 (.tip 1901) (.tip 1731))))) (.fork 3222278838 (.fork 2820214822 (.fork 2819690662 (.fork 2710114342 (.tip 1740) (.tip 1746)) (.fork 2819692582 (.tip 1653) (.tip 1664))) (.fork 2835421222 (.fork 2835419302 (.tip 1670) (.tip 1800)) (.fork 2835943462 (.tip 1808) (.tip 1814)))) (.fork 3222311094 (.fork 3222280758 (.fork 3222279078 (.tip 399) (.tip 421)) (.fork 3222280998 (.tip 407) (.tip 436))) (.fork 3222313014 (.fork 3222311334 (.tip 993) (.tip 1011)) (.fork 3222313254 (.tip 999) (.tip 1024)))))) (.fork 3238563894 (.fork 3222868518 (.fork 3222802998 (.fork 3222376614 (.fork 3222346278 (.tip 429) (.tip 449)) (.fork 3222378534 (.tip 1019) (.tip 1036))) (.fork 3222835254 (.fork 3222803238 (.tip 413) (.tip 442)) (.fork 3222835494 (.tip 1004) (.tip 1029)))) (.fork 3238041654 (.fork 3238039734 (.fork 3222900774 (.tip 455) (.tip 1042)) (.fork 3238039974 (.tip 1121) (.tip 1137))) (.fork 3238105254 (.fork 3238041894 (.tip 1126) (.tip 1150)) (.fork 3238107174 (.tip 1145) (.tip 1162))))) (.fork 3758102646 (.fork 3758100966 (.fork 3238629414 (.fork 3238564134 (.tip 1131) (.tip 1155)) (.fork 3758100726 (.tip 1168) (.tip 186))) (.fork 3758101686 (.fork 3758101174 (.tip 210) (.tip 480)) (.fork 3758101926 (.tip 787) (.tip 806)))) (.fork 3758103846 (.fork 3758103094 (.fork 3758102886 (.tip 195) (.tip 225)) (.fork 3758103606 (.tip 488) (.tip 793))) (.fork 3758133670 (.fork 3758133430 (.tip 820) (.tip 1182)) (.fork 3758135350 (.tip 1198) (.fork 3758135590 (.tip 1187) (.tip 1211)))))))) (.fork 3758821414 (.fork 3758428326 (.fork 3758200902 (.fork 3758169126 (.fork 3758167206 (.fork 3758166694 (.tip 218) (.tip 502)) (.fork 3758168166 (.tip 814) (.tip 239))) (.fork 3758198982 (.fork 3758198950 (.tip 833) (.tip 1206)) (.fork 3758200870 (.tip 2001) (.tip 1223)))) (.fork 3758233894 (.fork 3758231974 (.fork 3758231734 (.tip 2006) (.tip 1352)) (.fork 3758233654 (.tip 1365) (.tip 1356))) (.fork 3758299174 (.fork 3758297254 (.tip 1377) (.tip 1373)) (.fork 3758329990 (.tip 1388) (.tip 2032))))) (.fork 3758657830 (.fork 3758625334 (.fork 3758624886 (.fork 3758430246 (.tip 1522) (.tip 1535)) (.fork 3758625126 (.tip 202) (.tip 232))) (.fork 3758626086 (.fork 3758625846 (.tip 494) (.tip 799)) (.fork 3758657590 (.tip 826) (.tip 1192)))) (.fork 3758723110 (.fork 3758690854 (.fork 3758690406 (.tip 1216) (.tip 245)) (.fork 3758691366 (.tip 506) (.tip 839))) (.fork 3758755894 (.fork 3758723142 (.tip 1229) (.tip 2012)) (.fork 3758756134 (.tip 1360) (.tip 1381)))))) (.fork 3759669814 (.fork 3759147574 (.fork 3758952486 (.fork 3758886966 (.fork 3758854150 (.tip 1394) (.tip 2035)) (.fork 3758887206 (.tip 1510) (.tip 1528))) (.fork 3759145654 (.fork 3758985222 (.tip 1541) (.tip 2053)) (.fork 3759145894 (.tip 563) (.tip 584)))) (.fork 3759214758 (.fork 3759211174 (.fork 3759147814 (.tip 570) (.tip 599)) (.fork 3759213094 (.tip 592) (.tip 612))) (.fork 3759243430 (.fork 3759216678 (.tip 1693) (.tip 1703)) (.fork 3759245350 (.tip 1915) (.tip 1922))))) (.fork 3774943398 (.fork 3759767590 (.fork 3759735334 (.fork 3759670054 (.tip 576) (.tip 605)) (.fork 3759738918 (.tip 618) (.tip 1709))) (.fork 3766556710 (.fork 3766554790 (.tip 1928) (.tip 1766)) (.fork 3767078950 (.tip 1775) (.tip 1781)))) (.fork 3775467558 (.fork 3774972070 (.fork 3774945318 (.tip 1831) (.tip 1839)) (.fork 3774973990 (.tip 1940) (.tip 1947))) (.fork 3892383910 (.fork 3775496230 (.tip 1845) (.tip 1953)) (.fork 3892385830 (.tip 1860) (.fork 3892908070 (.tip 1868) (.tip 1874)))))))))))))
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rawOK : raw.vals = leftIds := by decide +kernel
def clues4 := refs25 180 16 0x4f850000000329a0600000884018000000101014003a0a0000000006040010830013c1400000000060003040000830080808080808101800260a02020200020000000002020200040000060400020214
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4 : Segment leftIds iso268443657 (grid leftK4 rightK) clues4 := fromHint (h := hint) rawOK (by decide +kernel)
def clues5 := refs25 180 27 0x180000320800250403000000c1400ca100003150000830100000020c001308020000030180024100c0000000000000000100019040012820080808100c00020c020202020604000588800041800460e001d0700048200808180800020802020202020202020408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5 : Segment leftIds iso268443657 (grid leftK5 rightK) clues5 := fromHint (h := hint) rawOK (by decide +kernel)
def clues6 := refs25 180 19 0x1800002a0c008f1200028a001ec70010e1a001705030000000302000003040015c18000000000600130d00018380004180800000104000082000000000001000021000000000040000060608
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6 : Segment leftIds iso268443657 (grid leftK6 rightK) clues6 := fromHint (h := hint) rawOK (by decide +kernel)
def clues7 := refs25 180 18 0x12222007b06004a87801e43400e242000d0a0302008000c1400b6080000060003000389800041808000804000104000082000000000001000021000000000040000060608
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7 : Segment leftIds iso268443657 (grid leftK7 rightK) clues7 := fromHint (h := hint) rawOK (by decide +kernel)
def clues8 := refs25 180 18 0xc06008716000489001949c00420a060001000482818100400060a005b0400000300018004c34000e0a000106020002010000410000208000000000400000606000004000400060606000000000016
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8 : Segment leftIds iso268443657 (grid leftK8 rightK) clues8 := fromHint (h := hint) rawOK (by decide +kernel)
def clues9 := refs25 180 20 0x4d8600000013e1400090400229b8008414000a0e0604010004820180000b608060001000b820006428000e0a000106020002010000410000208000000000400000606040004000406060606000000000016
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9 : Segment leftIds iso268443657 (grid leftK9 rightK) clues9 := fromHint (h := hint) rawOK (by decide +kernel)
def clues10 := refs25 180 19 0x25c3800020c008f12003d86001d47c010e080000000283818001800180018101c00ba08060001000a828004c3400080200030502000202018000410000208000000000400000606040404060406060606000000000016
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece10 : Segment leftIds iso268443657 (grid leftK10 rightK) clues10 := by decide +kernel
def clues11 := refs25 180 21 0x9d0b00000025c38000000433800438200000000a0e0604010004820180000ba08060001000a828006c24000e0a00030502000202018000410000208000000000400000606040404060406060606000000000016
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece11 : Segment leftIds iso268443657 (grid leftK11 rightK) clues11 := by decide +kernel
def clues12 := refs25 180 20 0x300800141c00ee3c007f0a0038908021c10000c0c000600070402000001c140c00005f040300008005414002a180009040200020202020002038000410000208000000000400000606040404060406060606000000000016
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece12 : Segment leftIds iso268443657 (grid leftK12 rightK) clues12 := by decide +kernel
def clues13 := refs25 180 19 0x204640000007f1a004082001fc68010e08000000028381000000a0c006104000202000300030003800543000080804000504020002020202000b410000208000000000400000606040404060406060606000000000016
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece13 : Segment leftIds iso268443657 (grid leftK13 rightK) clues13 := by decide +kernel
def clues14 := refs25 180 16 0x300802444401260e003b3c000d828000c100800000506003082000101010180018001c002a180007050200020202020203000b410000208000000000400000606040404060406060606000000000016
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece14 : Segment leftIds iso268443657 (grid leftK14 rightK) clues14 := by decide +kernel
def clues15 := refs25 180 17 0x1d040031940000000be540001040300001ec10000a0c006104000202020300030003800543008000001040200020202020203000b410000208000000000400000606040404060406060606000000000016
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece15 : Segment leftIds iso268443657 (grid leftK15 rightK) clues15 := by decide +kernel
def clues16 := refs25 180 17 0x8f12005782001f46c00ee0a00771e000c83001ec10001a08060601003082000101010180018181c002a18040000008200000001010100010101010102c000208000000000400000606040404060406060606000000000016
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece16 : Segment leftIds iso268443657 (grid leftK16 rightK) clues16 := by decide +kernel
def clues17 := refs25 180 17 0x990d00000025c380000003f3a000582801e4140c0c0c0400010403000303030303030005c14003214040000008200000001010100010101010102c000208000000000400000606040404060406060606000000000016
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece17 : Segment leftIds iso268443657 (grid leftK17 rightK) clues17 := by decide +kernel
def clues18 := refs25 180 13 0xf520000008011c10001a140001050000820181818181810001a20000104000082000000010101010101c000208000004000400060606040404060406060606000000000016
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece18 : Segment leftIds iso268443657 (grid leftK18 rightK) clues18 := by decide +kernel
def clues19 := refs25 180 25 0xd0a00008280004100c0c0c0c0c08000d10000082000041000000008080808080e00010400000000000200024100c08000800080c0c0c0c0808080c1a0017050101010202010103038000418040404040c0800130d0001838100000260c000104000082008080808081000021002020202040202060408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece19 : Segment leftIds iso268443657 (grid leftK19 rightK) clues19 := by decide +kernel
def clues20 := refs25 180 23 0x2a414004a080400000182801dc20000a28006925001082800141c08080200050400008201800001e10001d080001838100000260c000104000082008080808081000021002020202040202060408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece20 : Segment leftIds iso268443657 (grid leftK20 rightK) clues20 := by decide +kernel
def clues21 := refs25 180 23 0x2c1400f20a00970e000a86002444401660a00a5070300000042001260e000b0b00008200004100c0c0c0c0c0800170b0000000003020000410000208040404040404000482000000000000000001c00021004040406040606060408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece21 : Segment leftIds iso268443657 (grid leftK21 rightK) clues21 := by decide +kernel
def clues22 := refs25 180 19 0x342800020a0001040303030303020006c24003e0c000104000082000000000000000001000180000101010101044000210040406040606060607002c828080808180c00064e04000000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece22 : Segment leftIds iso268443657 (grid leftK22 rightK) clues22 := by decide +kernel
def clues23 := refs25 180 13 0x112000092800044800b62400010903000008c4000021e04000000898000424000208020202020204
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece23 : Segment leftIds iso268443657 (grid leftK23 rightK) clues23 := by decide +kernel
def clues24 := refs25 180 19 0x80808180c010e2c00091200408c800042001560800210503010080024140404040808080001060101030103020002c44006a08001b040201008000410000208020202020402020604040204020406060604020202020216
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece24 : Segment leftIds iso268443657 (grid leftK24 rightK) clues24 := by decide +kernel
def clues25 := refs25 180 20 0x3010103018028c200c00009f0a0007840007c2c00f6380402040204060500528380034280404040808080001060101030103020003c3c00020c001b040201008000410000208020202020402020604020204020402060604020202020216
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece25 : Segment leftIds iso268443657 (grid leftK25 rightK) clues25 := by decide +kernel
def clues26 := refs25 180 21 0x9b0c01000027c28001208005b2c002782802ac1000420a00050701030102020200004180c040c04001704000c850000c1c0800001b040201008000410000208020202020402020604040404060406060604020202020216
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece26 : Segment leftIds iso268443657 (grid leftK26 rightK) clues26 := by decide +kernel
def clues27 := refs25 180 18 0xc040c0400771e0011850016cb0040c02000905002682008180400060a06020606030007840007c2c040000030502010202018000410000208020202020402020604040404060406060604020202020216
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece27 : Segment leftIds iso268443657 (grid leftK27 rightK) clues27 := by decide +kernel
def clues28 := refs25 180 19 0x81804000a0e00ab04000182802344c00fa16006b240103030103020001c10040c0c0808080005040301030303020005414002a180009040201020202020102038000410000208020202020402020604040404060406060604020202020216
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece28 : Segment leftIds iso268443657 (grid leftK28 rightK) clues28 := by decide +kernel
def clues29 := refs25 180 20 0x10300800141c015608000504004c868008c2801160c006925010300800141c080802000904030103030303010303800441c002a140009040201020202020102038000410000208020202020402020604040404060406060604020202020216
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece29 : Segment leftIds iso268443657 (grid leftK29 rightK) clues29 := by decide +kernel
def clues30 := refs25 180 23 0x18181808002a0a00a706004682802141804080200170b005982802941c080000771e000c8200800002a080206060404040002820081010081808180818181828002a180007050201020202020203000b410000208020202020402020604040404060406060604020202020216
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece30 : Segment leftIds iso268443657 (grid leftK30 rightK) clues30 := by decide +kernel
def clues31 := refs25 180 19 0x2742c000e0a0200005682818080400460e0089150100001dc7800121402060604040400008201010101808181818181824001e0a00270800008200808081010100810101010102c000208020202020402020604040404060406060604020202020216
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece31 : Segment leftIds iso268443657 (grid leftK31 rightK) clues31 := by decide +kernel
def clues32 := refs25 180 22 0x3a0800c90600038280800015e0800a9050100000543000120800a5070100001d47c000a120606060404040000820180818181818181800221000270800008200808081010100810101010102c000208020202020402020604040404060406060604020202020216
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece32 : Segment leftIds iso268443657 (grid leftK32 rightK) clues32 := by decide +kernel
def clues33 := refs25 180 18 0x40c02000706004e858025418012a1e00050600339301818180800220a020606040406050002820081010101808180818181828004a0800270802010202020202020202010205800b410000208020202020402020604040404060406060604020202020216
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece33 : Segment leftIds iso268443657 (grid leftK33 rightK) clues33 := by decide +kernel
def clues34 := refs25 180 19 0x264340c0c0c040600850403010301018009c14013e1400a50b010200801d47c0016160001040000820181818181810001a20000104000082008080810101010101c000208020202020402020604040404060406060604020202020216
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece34 : Segment leftIds iso268443657 (grid leftK34 rightK) clues34 := by decide +kernel
def clues35 := refs25 180 13 0x1350004c820100810080c0016160001040000820181818181810001a20000104000082008080810101010101c000208020204020402060604040404060406060604020202020216
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece35 : Segment leftIds iso268443657 (grid leftK35 rightK) clues35 := fromHint (h := hint) rawOK (by decide +kernel)
def clues36 := refs25 180 21 0xb05003c82801fc680c000087160035840180000021000930700058580004100002080606060606040006880000410000208020202040404040407000082008080808081000021004040406040606060408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece36 : Segment leftIds iso268443657 (grid leftK36 rightK) clues36 := fromHint (h := hint) rawOK (by decide +kernel)
def clues37 := refs25 180 22 0x1a1400930f000d848007c18012e1c020202020202020204020602020c000482001141001260e000d0a00008280004100c0c0c0c0c0800130700138400004100002080004040404040500008280000100018001400021004040406040606060608
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece37 : Segment leftIds iso268443657 (grid leftK37 rightK) clues37 := fromHint (h := hint) rawOK (by decide +kernel)
def clues38 := refs25 180 17 0x6f220013840025c3c00020a009d050048888002c2c0002080001040303030303020004420000008000c000c000e000105000082000081000180008081008180810101010104000021004040406040606060408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece38 : Segment leftIds iso268443657 (grid leftK38 rightK) clues38 := fromHint (h := hint) rawOK (by decide +kernel)
def clues39 := refs25 180 24 0x582801e414012e1c001b0a001082802543c0c0002000105030000020002000042001260e000b0b00008200004100c0c0c0c0c08001b0a001082800041400020806020404040404060000828080810080c00021004040406040606060408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece39 : Segment leftIds iso268443657 (grid leftK39 rightK) clues39 := fromHint (h := hint) rawOK (by decide +kernel)
def clues40 := refs25 180 17 0xb0b002a9780008100018101008100818082c001208004504004983800342800020a000104002c82000642c005e08000105000082018001000181810001000180010101010104000021004040406040606060608
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece40 : Segment leftIds iso268443657 (grid leftK40 rightK) clues40 := fromHint (h := hint) rawOK (by decide +kernel)
def clues41 := refs25 180 24 0x6850024c3c01a2120087160103010100054100408000400070500228200254180002140083040000828016c10002a0c0031050300020303020000414000208000600040404040407000a820180010000c00021004040406040606060608
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece41 : Segment leftIds iso268443657 (grid leftK41 rightK) clues41 := fromHint (h := hint) rawOK (by decide +kernel)
def clues42 := refs25 180 25 0x104003b83002344c005e0c060406060300498800000018e0c0606000400040000840024c1c0016160001040000820181818180c002a0c0031050301020303020000414000208020602040404040407000a820100810080c00021004040406040606060408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece42 : Segment leftIds iso268443657 (grid leftK42 rightK) clues42 := fromHint (h := hint) rawOK (by decide +kernel)
def clues43 := refs25 180 23 0x41000620c008517001c830024c40018a0e0606000400040000840024c1c00161600010400008201818181818100036140023040300000041400020806020404040404060000828100810080c00021004040406040606060408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece43 : Segment leftIds iso268443657 (grid leftK43 rightK) clues43 := fromHint (h := hint) rawOK (by decide +kernel)
def clues44 := refs25 180 20 0x3a8f800bc180116280200003d8e0002c2c0002080001040303030303020006c28007a080600000083000041000020a0400000a820100810080c00021004040406040606060408
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece44 : Segment leftIds iso268443657 (grid leftK44 rightK) clues44 := fromHint (h := hint) rawOK (by decide +kernel)
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem gridOK : certified 268443657 4 leftIds iso268443657 (clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22 ++ clues23 ++ clues24 ++ clues25 ++ clues26 ++ clues27 ++ clues28 ++ clues29 ++ clues30 ++ clues31 ++ clues32 ++ clues33 ++ clues34 ++ clues35 ++ clues36 ++ clues37 ++ clues38 ++ clues39 ++ clues40 ++ clues41 ++ clues42 ++ clues43 ++ clues44) := by
  refine ⟨groupOK,?_⟩
  have eq : menu 268443657 4 = grid (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22 ++ leftK23 ++ leftK24 ++ leftK25 ++ leftK26 ++ leftK27 ++ leftK28 ++ leftK29 ++ leftK30 ++ leftK31 ++ leftK32 ++ leftK33 ++ leftK34 ++ leftK35 ++ leftK36 ++ leftK37 ++ leftK38 ++ leftK39 ++ leftK40 ++ leftK41 ++ leftK42 ++ leftK43 ++ leftK44) rightK := by
    rw [menu,if_neg (by decide),if_neg (by decide),if_neg (by decide),options,leftOK,rightOK]
    rfl
  rw [eq]
  exact (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22) piece23) piece24) piece25) piece26) piece27) piece28) piece29) piece30) piece31) piece32) piece33) piece34) piece35) piece36) piece37) piece38) piece39) piece40) piece41) piece42) piece43) piece44)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem route268443657 : RoutedChart 268443657 4 :=
  completeChart _ _ _ _ _ (by decide) pass268443657 gridOK
end Q6TwoAxis.Mid25.D268443657
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def rows2415919113 : List Item := [
(1610650038,6,0x5290,[]),
(1610657974,6,0x6310,[]),
(1610666166,6,0x214,[]),
(1610715318,6,0x6f73,[]),
(1612746934,6,0x6310,[]),
(1614844086,6,0x6310,[]),
(1644204214,6,0x6310,[]),
(1677758646,6,0x6310,[]),
(1610651958,6,0x2e7,[]),
(1611174198,6,0xdd2c7,[]),
(1610659894,6,0x2e7,[]),
(1610668086,6,0x7,[]),
(1610717238,6,0x2e7,[]),
(1611175990,6,0x52c7,[]),
(1612748854,6,0x2e7,[]),
(1614846006,6,0x7,[]),
(1644206134,6,0x2e7,[]),
(1677760566,6,0x2e7,[]),
(1611182134,6,0xdd2c7,[]),
(1611190326,6,0x14852c7,[]),
(1611239478,6,0x379452c7,[10791796827816609225]),
(1613271094,6,0x1b852c7,[]),
(1615368246,6,0xc6207,[]),
(1644728374,6,0xbd2c7,[]),
(1678282806,6,0xbd2c7,[]),
(1610717478,4,0x5cf4,[]),
(1612749094,4,0x14,[]),
(1614846246,4,0x14,[]),
(1644206374,4,0x14,[]),
(1677760806,4,0x14,[]),
(1611182374,4,0x14,[]),
(1611190566,4,0x14,[]),
(1611239718,4,0xb6cf4,[]),
(1613271334,4,0x14,[]),
(1615368486,4,0x14,[]),
(1644728614,4,0x14,[]),
(1678283046,4,0x14,[]),
(1611247654,4,0x1ab1d56d9cd4,[11264632457382743129,11111019962779830809]),
(1611255846,4,0xcdf594ed74,[]),
(1613336614,4,0x1b399d4,[]),
(1615433766,4,0x6368d94ed74,[]),
(1644793894,4,0x14751cd4,[]),
(1678348326,4,0x12749cd4,[]),
(1610652082,2,0x0,[]),
(1611174322,2,0x0,[]),
(1611239602,2,0x0,[]),
(1611176242,2,0x0,[]),
(1611241522,2,0x0,[]),
(1611241762,2,0x0,[]),
(1610652084,1,0x0,[]),
(1611174324,1,0x0,[]),
(1611239604,1,0x0,[]),
(1611176244,1,0x0,[]),
(1611241524,1,0x19,[]),
(1611241764,1,0x14,[]),
(1619005878,6,0xdc36b,[]),
(1619007670,6,0x6310,[]),
(1652560054,6,0x6f6b,[]),
(1686114486,6,0x6f6b,[]),
(1619007798,6,0xdd1c7,[]),
(1619530038,6,0x1e7,[]),
(1619015734,6,0x24ade310c21c7,[]),
(1619023926,6,0xc6207,[]),
(1619073078,6,0xdd1c7,[]),
(1619531830,6,0xc21c7,[]),
(1621104694,6,0x378449c7,[]),
(1623201846,6,0x118c41c7,[]),
(1652561974,6,0xf451c7,[]),
(1686116406,6,0x1f8451c7,[]),
(1619537974,6,0x1e7,[]),
(1619546166,6,0x7,[]),
(1619595318,6,0x1e7,[]),
(1621626934,6,0x3f07,[]),
(1623724086,6,0x307,[]),
(1653084214,6,0x1e7,[]),
(1686638646,6,0x1e7,[]),
(1619073318,4,0x76cf4,[]),
(1619532070,4,0x14,[]),
(1621104934,4,0x14,[]),
(1623202086,4,0x14,[]),
(1619538214,4,0x14,[]),
(1619546406,4,0x1f4,[]),
(1653084454,4,0x14,[]),
(1686638886,4,0x14,[]),
(1619081254,4,0x94727d9cd4,[]),
(1619089446,4,0x1a51cee74,[11255064507192222297]),
(1652627494,4,0x38ee79cd4,[]),
(1686181926,4,0x38ee79cd4,[]),
(1619007922,2,0x0,[]),
(1619530162,2,0x0,[]),
(1619073202,2,0x0,[]),
(1619532082,2,0x0,[]),
(1619597362,2,0x0,[]),
(1619597602,2,0x0,[]),
(1619007924,1,0x0,[]),
(1619530164,1,0x0,[]),
(1619073204,1,0x0,[]),
(1619532084,1,0x0,[]),
(1619597364,1,0x19,[]),
(1619597604,1,0xf,[]),
(1744834998,6,0x5290,[]),
(1744836790,6,0x6310,[]),
(1744900278,6,0x7db08,[]),
(1745359030,6,0xc5b10,[]),
(1778389174,6,0x6310,[]),
(1811943606,6,0x6310,[]),
(1744836918,6,0x2e7,[]),
(1745359158,6,0x1e7,[]),
(1744902198,6,0x2e7,[]),
(1745360950,6,0x1e7,[]),
(1746933814,6,0x84ae7,[]),
(1749030966,6,0x1e7,[]),
(1778391094,6,0x2e7,[]),
(1811945526,6,0x2e7,[]),
(1745367094,6,0x29e7,[10823983381310688329]),
(1745375286,6,0x1e7,[]),
(1745424438,6,0x1e7,[]),
(1778913334,6,0x1e7,[]),
(1812467766,6,0x1e7,[]),
(1744837030,4,0x14,[]),
(1744900518,4,0xcded4,[]),
(1745359270,4,0x14,[]),
(1746932134,4,0x14,[]),
(1749029286,4,0x14,[]),
(1778389414,4,0x14,[]),
(1811943846,4,0x14,[]),
(1744902310,4,0x1ad7b5e74,[]),
(1744908454,4,0x72af935b46b2974,[]),
(1744916646,4,0xca6fad5b39b2574,[]),
(1745424550,4,0x4bdc9b3d74,[10688347077183949913]),
(1778454694,4,0x1cabb8c6b68d653d74,[]),
(1812009126,4,0x194ddb98b8c6b64d64bd74,[10402368500845923417]),
(1744902438,4,0x5cf4,[]),
(1745361190,4,0x14,[]),
(1746934054,4,0x14,[]),
(1749031206,4,0x14,[]),
(1745424678,4,0x3cf4,[]),
(1747456294,4,0x14,[]),
(1749553446,4,0x14,[]),
(1745426470,4,0x79cd4,[]),
(1746999334,4,0x2e7338f4,[]),
(1749096486,4,0x17b9cf4,[]),
(1745432614,4,0xea79cd4,[10688312442567674969]),
(1745440806,4,0x7bcf4,[]),
(1744837042,2,0x0,[]),
(1745359282,2,0x0,[]),
(1744902322,2,0x0,[]),
(1745424562,2,0x0,[]),
(1745361202,2,0x0,[]),
(1745426482,2,0x0,[]),
(1744902562,2,0x0,[]),
(1745424802,2,0x0,[]),
(1745426722,2,0x0,[]),
(1744837044,1,0x0,[]),
(1745359284,1,0x0,[]),
(1744902324,1,0x0,[]),
(1745424564,1,0x0,[]),
(1745361204,1,0x0,[]),
(1745426484,1,0x19,[]),
(1744902564,1,0x16,[]),
(1745424804,1,0xe,[]),
(1745426724,1,0xf,[]),
(1761608118,6,0xebd9eb,[]),
(1795162294,6,0xea5988,[]),
(1828716726,6,0xea5988,[]),
(1761610038,6,0x2e7,[]),
(1762132278,6,0x1e7,[]),
(1762134070,6,0x1e7,[]),
(1761675558,4,0xc,[]),
(1763707174,4,0xf4,[]),
(1765804326,4,0xf4,[]),
(1761610162,2,0x0,[]),
(1762132402,2,0x0,[]),
(1762134322,2,0x0,[]),
(1762199842,2,0x0,[]),
(1761610164,1,0x0,[]),
(1762132404,1,0xe,[]),
(1762134324,1,0x16,[]),
(1762199844,1,0xc,[]),
(546345366,5,0x1e,[]),
(546347286,5,0x1e,[]),
(546869526,5,0x1e,[]),
(546871318,5,0x1e,[]),
(546412806,4,0x1e,[]),
(546347410,2,0x0,[]),
(546869650,2,0x0,[]),
(546871570,2,0x0,[]),
(546937090,2,0x0,[]),
(546347412,1,0x0,[]),
(546869652,1,0x0,[]),
(546871572,1,0x0,[]),
(546937092,1,0x0,[]),
(672174486,5,0x1e,[]),
(672176278,5,0x1e,[]),
(672239766,5,0x1e,[]),
(672698518,5,0x1e,[]),
(672698646,5,0x1e,[]),
(672241686,5,0x1e,[]),
(672763926,5,0x1e,[]),
(672240006,4,0x1e,[]),
(672764038,4,0x1e,[]),
(672698770,2,0x0,[]),
(672241810,2,0x0,[]),
(672765970,2,0x0,[]),
(672764290,2,0x1e,[]),
(672698772,1,0x0,[]),
(672241812,1,0x0,[]),
(672765972,1,0x0,[]),
(672764292,1,0x1e,[]),
(1611698582,5,0x6f73,[]),
(1611700374,5,0x113,[]),
(1611763862,5,0x6f73,[]),
(1612222614,5,0x118,[]),
(1612222742,5,0x10aeea7,[]),
(1611765782,5,0x2e7,[]),
(1612224534,5,0x107,[]),
(1612288022,5,0xaeea7,[]),
(1611764102,4,0x6f73,[]),
(1612222854,4,0xa4e778,[]),
(1611765894,4,0x2f8,[]),
(1612288134,4,0x1aca778,[]),
(1611766022,4,0x5ef3,[]),
(1612224774,4,0xb8,[]),
(1612288262,4,0x163d4e5,[]),
(1612290054,4,0xb8,[]),
(1746407702,5,0x25e7,[]),
(1746409494,5,0x1e7,[]),
(1745949062,4,0x5b95eb,[]),
(1746407814,4,0x15f8,[])]
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem pass2415919113 : rows2415919113.all (routeTest 2415919113) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
def iso2415919113 : List Nat := [1530900852477891055175872160316646010690936063784440064, 1385783832008018416201096534951902764123875563907109123, 146711708857870442157250492198406419494863558276600092, 1594688387997803182474866833663172927803058399269151, 1530900852477531365737186836795318132733217603450245376, 1385783832007658726762411211430574886166157103572914435, 146711708858230131595935815719734297452582018610565404, 1594688388357492621160190354991050885521518733234463, 1530900663897394314649119918822676262572675626300905728, 1385783643427521675674344293457933016005615126423574787, 146711897438367182684002733692376167613123995760105756, 1594876968494543709227108327632921046063495882774815, 1530900663896854780491091933540684445636097935799656704, 1385783643426982141516316308175941199069037435922325763, 146711897438906716842030718974367984549701686261096732, 1594876969034077867255093609624737982641186383765791, 1530900286736041144156930112313408888378436290999556352, 1385783266266168505182154486948665641811375791122225411, 146712274599720353176192540201643541807363331060996380, 1595254129847714201416914836900295240302831183665439, 1530900286735861299437587450552744949399577060832502016, 1385783266265988660462811825188001702832516560955171075, 146712274599900197895535201962307480786222561228022044, 1595254130027558920759576597564234219162061350691103, 1529451041471011278576686140956149044131415009773801504, 1387233643014898192800282554312399730683396617917747235, 145261897850990665558064472837909452935342504265961532, 3044499394877579781660886194160139487324112409907263, 1529451041470651589138000817434821166173696549439606816, 1387233643014538503361597230791071852725678157583552547, 145261897851350354996749796359237330893060964599926844, 3044499395237269220346209715488017445042572743872575, 1529450852890514538049933899462179296013154572290267168, 1387233454434401452273530312818429982565136180434212899, 145262086431487406084816714331879201053602941749467196, 3044687975374320308413127688129887605584549893412927, 1529450852889975003891905914180187479076576881789018144, 1387233454433861918115502327536438165628558489932963875, 145262086432026940242844699613871017990180632250458172, 3044687975913854466441112970121704542162240394403903, 1529450475729161367557744092952911921818915236988917792, 1387233077273048281781340506309162608370896845132863523, 145262463592840576577006520841146575247842277050357820, 3045065136727490800602934197397261799823885194303551, 1529450475728981522838401431192247982840056006821863456, 1387233077272868437061997844548498669392037614965809187, 145262463593020421296349182601810514226701507217383484, 3045065136907335519945595958061200778683115361329215]
def leftIds := rows2415919113.map Prod.fst
def rightK : List (List N) := [[1, 2, 4, 7, 8], [1, 2, 4, 7, 11], [1, 2, 4, 7, 13], [1, 2, 4, 7, 14], [1, 2, 4, 7, 16], [1, 2, 4, 7, 19], [1, 2, 4, 7, 21], [1, 2, 4, 7, 22], [1, 2, 4, 7, 25], [1, 2, 4, 7, 26], [1, 2, 4, 8, 11], [1, 2, 4, 8, 19], [1, 2, 4, 11, 13], [1, 2, 4, 11, 14], [1, 2, 4, 11, 16], [1, 2, 4, 11, 19], [1, 2, 4, 11, 21], [1, 2, 4, 11, 22], [1, 2, 4, 11, 25], [1, 2, 4, 11, 26], [1, 2, 4, 13, 19], [1, 2, 4, 14, 19], [1, 2, 4, 16, 19], [1, 2, 4, 19, 21], [1, 2, 4, 19, 22], [1, 2, 4, 19, 25], [1, 2, 4, 19, 26], [1, 2, 7, 8, 11], [1, 2, 7, 8, 13], [1, 2, 7, 8, 14], [1, 2, 7, 8, 16], [1, 2, 7, 8, 19], [1, 2, 7, 8, 21], [1, 2, 7, 8, 22], [1, 2, 7, 8, 25], [1, 2, 7, 8, 26], [1, 2, 7, 11, 16], [1, 2, 7, 13, 16], [1, 2, 7, 14, 16], [1, 2, 7, 16, 19], [1, 2, 7, 16, 21], [1, 2, 7, 16, 22], [1, 2, 7, 16, 25], [1, 2, 7, 16, 26], [1, 2, 8, 11, 13], [1, 2, 8, 11, 14], [1, 2, 8, 11, 16], [1, 2, 8, 11, 19], [1, 2, 8, 11, 21], [1, 2, 8, 11, 22], [1, 2, 8, 11, 25], [1, 2, 8, 11, 26], [1, 2, 8, 13, 19], [1, 2, 8, 14, 19], [1, 2, 8, 16, 19], [1, 2, 8, 19, 21], [1, 2, 8, 19, 22], [1, 2, 8, 19, 25], [1, 2, 8, 19, 26], [1, 2, 11, 13, 16], [1, 2, 11, 14, 16], [1, 2, 11, 16, 19], [1, 2, 11, 16, 21], [1, 2, 11, 16, 22], [1, 2, 11, 16, 25], [1, 2, 11, 16, 26], [1, 2, 13, 16, 19], [1, 2, 14, 16, 19], [1, 2, 16, 19, 21], [1, 2, 16, 19, 22], [1, 2, 16, 19, 25], [1, 2, 16, 19, 26], [1, 4, 7, 8, 11], [1, 4, 7, 8, 19], [1, 4, 7, 11, 16], [1, 4, 7, 16, 19], [1, 4, 8, 11, 19], [1, 4, 11, 16, 19], [1, 7, 8, 11, 16], [1, 7, 8, 16, 19], [1, 8, 11, 16, 19], [2, 4, 7, 8, 11], [2, 4, 7, 8, 19], [2, 4, 7, 11, 16], [2, 4, 7, 16, 19], [2, 4, 8, 11, 19], [2, 4, 11, 16, 19], [2, 7, 8, 11, 16], [2, 7, 8, 16, 19], [2, 8, 11, 16, 19]]
def leftK0 : List (List N) := [[5, 12, 15, 29, 30], [5, 12, 23, 29, 30], [5, 12, 27, 29, 30], [5, 15, 20, 29, 30], [5, 15, 24, 29, 30], [5, 20, 23, 29, 30], [5, 20, 27, 29, 30], [5, 23, 24, 29, 30], [5, 24, 27, 29, 30]]
def leftK1 : List (List N) := [[6, 12, 15, 29, 30], [6, 12, 23, 29, 30], [6, 12, 27, 29, 30], [6, 15, 20, 29, 30], [6, 15, 24, 29, 30], [6, 20, 23, 29, 30], [6, 20, 27, 29, 30], [6, 23, 24, 29, 30], [6, 24, 27, 29, 30]]
def leftK2 : List (List N) := [[9, 12, 15, 29, 30], [9, 12, 23, 29, 30], [9, 12, 27, 29, 30], [9, 15, 20, 29, 30], [9, 15, 24, 29, 30], [9, 20, 23, 29, 30], [9, 20, 27, 29, 30], [9, 23, 24, 29, 30], [9, 24, 27, 29, 30]]
def leftK3 : List (List N) := [[10, 12, 15, 29, 30], [10, 12, 23, 29, 30], [10, 12, 27, 29, 30], [10, 15, 20, 29, 30], [10, 15, 24, 29, 30], [10, 20, 23, 29, 30], [10, 20, 27, 29, 30], [10, 23, 24, 29, 30], [10, 24, 27, 29, 30]]
def leftK4 : List (List N) := [[12, 15, 17, 29, 30], [12, 15, 18, 29, 30], [12, 15, 20, 23, 29], [12, 15, 20, 23, 30], [12, 15, 20, 27, 29], [12, 15, 20, 27, 30], [12, 15, 20, 29, 30], [12, 15, 23, 24, 29], [12, 15, 23, 24, 30]]
def leftK5 : List (List N) := [[12, 15, 23, 29, 30], [12, 15, 24, 27, 29], [12, 15, 24, 27, 30], [12, 15, 24, 29, 30], [12, 15, 27, 29, 30], [12, 17, 23, 29, 30], [12, 17, 27, 29, 30], [12, 18, 23, 29, 30], [12, 18, 27, 29, 30]]
def leftK6 : List (List N) := [[12, 20, 23, 27, 29], [12, 20, 23, 27, 30], [12, 20, 23, 29, 30], [12, 20, 27, 29, 30], [12, 23, 24, 27, 29], [12, 23, 24, 27, 30], [12, 23, 24, 29, 30], [12, 23, 27, 29, 30], [12, 24, 27, 29, 30]]
def leftK7 : List (List N) := [[15, 17, 20, 29, 30], [15, 17, 24, 29, 30], [15, 18, 20, 29, 30], [15, 18, 24, 29, 30], [15, 20, 23, 24, 29], [15, 20, 23, 24, 30], [15, 20, 23, 29, 30], [15, 20, 24, 27, 29], [15, 20, 24, 27, 30]]
def leftK8 : List (List N) := [[15, 20, 24, 29, 30], [15, 20, 27, 29, 30], [15, 23, 24, 29, 30], [15, 24, 27, 29, 30], [17, 20, 23, 29, 30], [17, 20, 27, 29, 30], [17, 23, 24, 29, 30], [17, 24, 27, 29, 30], [18, 20, 23, 29, 30]]
def leftK9 : List (List N) := [[18, 20, 27, 29, 30], [18, 23, 24, 29, 30], [18, 24, 27, 29, 30], [20, 23, 24, 27, 29], [20, 23, 24, 27, 30], [20, 23, 24, 29, 30], [20, 23, 27, 29, 30], [20, 24, 27, 29, 30], [23, 24, 27, 29, 30]]
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem leftOK : pool 2415919113 false 5 = (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9) := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem rightOK : pool 2415919113 true 5 = rightK := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem groupOK : iso2415919113.all (fun t => decide (Rule 2415919113 t)) := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer Cert26.L.Pair25
def clues0 := refs25 810 96 0x23c18011e2403091019000f0e018013c2803aa0c0031070000840c80002ca0800ab04132b1d1d018045c380076081c00015a858e8e8980801120a3a00003c0c040010830e800001e0800a9050000840e8e80000e800140016080015062e1600010003c209838000000a8480c00410900260e0000132b030004c100c6c2c8c00001c7c0000003c9c0c6c000000983826000107000082150902020b978c8c800000000003002921a0059061700003d424280000630819071f0100074101010100810101064640c1200ab040000840031c106410646406002b040f2719191919132b03801ac105cbc640c64a8486464581c140017041a02220a19191a02190a190f271e060b1919260e1e06191919190f271902132b191719191912000041c000208083232323232050022838043c440352180015040019848e8e80400321002110504000000420740000af050005820006410b85810101008000f08172f0403042a12030011c1800460816460808080e3e080808081e4e08040e000882018d91050202038f910502400020e0001041d040404040402800ac10184c7474745cbc740c6c2c8c7474741c7474487474b858747474744cac380041040f1d1e060b231d1d0e1e061d1d1d1d260e1a02132b0a001fc1068082c8c74740a000107000082018105850202038111050e879381830591821307038300000c8007870d0111050e8b978c8f0309958e8c93070c818d859182170b038f9509000207938000000009890e820b8b0c800e8e8e8e8e930000210003a3208000808000008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece0 : Segment leftIds iso2415919113 (grid leftK0 rightK) clues0 := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer Cert26.L.Pair25
def clues1 := refs25 810 95 0x80808c00c00420a01c31000fd880787004001a0a00590600e18600004204cac1414b858606004040460600404600420009704008a850c0c05808055e200087061e0000014100c14020019040505050201802ac100002100001042e161818050505030006410b85860606008006b0403182a1218181607038004c180c6c2c8c60601c7c6028603c9c0c6c2c606098381c7c60606060983860084cac605c606060184a00010700008215090e0e0b9780808c0c0c0c0c030009e081e0000a9830081410700000f50c003084838f804000a08001d0800ec828001c1401660c0202383803001582000e4143c9c040406000f08172f0101012a12030010424043c9c04044cac0c0005041a02220a01011a020101010f271e06010101260e09800041c000208380202020202050021840043c40034e1a000107001683000d4107070707014080211050003828037c10141414707014700c00070606131c1c1c172f1c031b2a121c1c1c071c1c121c1c2e161c1c1c1c2a0d801041070381c7c707070703c9c680888281a011f04031b220a1c1c071f220a1c0f1c06000041c0002080a383838383805001582170b02828282899581c002a0a003704172f05030502001042414141414983814084cac1200050405051e060b2302801fc1068082c8c14140a00010700008201810585028283811105028793818305918e130703830080808c07870d011105028b97808f0309958280930700818d85918e170b038f95090c0e07938c0c00808989028e0b8b008c0282828282930000210020a0238300a020a0208
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece1 : Segment leftIds iso2415919113 (grid leftK1 rightK) clues1 := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer Cert26.L.Pair25
def clues2 := refs25 810 98 0x6f20a00150d00018380074200032124200006785008b410001e0a06040100008400da410848402000507132b008000c182000009b04260e0803080b23082e040011c1820202020983820084cac205cbc180001060808081e060200234140156080001080019848b0404040415090404170b02806760a0013070800000941400761002a7042903080808080808071f08080580aa41405560a0001050000829094840414840401800560806365424425c2c4242422442421e4e42424242542414003b82108b97909090899081c042608006b041a02220a2121071f210a210f211e060b2121210e071f0a800041800460e000d042121210f2110212121132b2121172f070012c108440402c40400a0265070a10212121020074c10041e0c01e305212121212102002ac1068088804000108260e0706080829100f0e1a02130a29172f211e06132b0810172f21031b0b12102e16071f2a1229212e160808030213122108171621081010102110102110211f0047c103c9c02007f040108828000420a420208420200a0177040b23292929071f292929290f271a02220a291729291e0613292929260e29031b2a12292916071f291229290f27292929292a1229292e161b0004410a40c6c8828a4a41c7c88281400db09009384079388080808099588080b9782c00420820063616462020200e08000983001041040404040983868084cac120005041a020b2310101a02100a1010101e060b1008000042000760e0041052900001342000920e0041050003838001c1000760c20200e0c200400128281810585080814949494949482c00021020202052522052202008
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece2 : Segment leftIds iso2415919113 (grid leftK2 rightK) clues2 := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer Cert26.L.Pair25
def clues3 := refs25 810 104 0x17160920018000c14004e0800270c20000003440001a0a00cf0600db8280ae4140c0000010500008284900484900481400120a40404040265605004b82170b101010010009e0a00170420172f2020201303010b4140c6c2c8c80801c7c8028803c8078182c8080803878188080808032000104000083000dc1c80808080a8488080b85812033b06003882100710088885814004608004f04260e1111110a0280b1414440c6c80808080800e026507031b0b23018000420808002023d0409112001000ac103c9c24242424a8480e001505172f0903092a12092e16048011c183c9c24088828245cbc100011050002820029c186808882824241c7c0e000107000a858484899584848b9781c00de0c0067050030828b80004ca0a1212501212120500e882940f03048481004060a00150409020080814140002104c1c0e0c121222501e1c34042614222e5e123c0c265640502e5e1206361624505c2c0e3e542422125c2c40400604262412402e2c12405050121212121250123e008f82079380400fe0802110500008407938888888895090888970b08888894048888848490048580042080c222222224c1c22063654242222220e0f00ca8288888887938d011101c00260816222202000882088888818d91050888838f888503001ae1200bb0628031b0b23282816071f281228280f2728282828132b2828172f0c8005c10a0a0a0a0983868084caca05ca0a078184c200005042828281a020b2328281a02220a2828281e060b2309800041c006e0e00130800288300004144400005b04000f83941408941401000720e5050505050500e0c07000a8201810585088888888882000021022505022222222502208
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece3 : Segment leftIds iso2415919113 (grid leftK3 rightK) clues3 := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer Cert26.L.Pair25
def clues4 := refs25 810 80 0x2d0c0f16251407061312250c1716250c07802a414945cbc3078184cac94505c38b40c6ca848302200a9052d1400802a414500000a90503020b0a0c0c071f220a2d05000042054903c5834b01c184c4834905c58349050505030b4303094303000a9050d172f241e06132b0d2c170e15031b2a122408802a41454b00200a9052c0000de4140c082c2834341c7c88285414000108042e160000030213121d0417161900150d2c15150d240d0d0b80b0c1874645cbc640c6ca84810120377061d00002a41464000200a9050400002a414740000a1090000840c0e170b0c0c01810989028e0b8b008c000e8c82000202000006001520a0a022e5e0206365424380901bb8302800058e08060416142e2c0e0444140a1e4e060c1646384c1c0e0c262402301e1a000084000082808e0c0280828082402d61042001e2c00420500a985000b97908f03099590800b871083001520a4242010054829080001520a4200004f85048c078b0c04838f95090c0c170b0c0c0380078010950000078f8010800709000008001520a121e4e06361646124c1c0e3e542412121e4e34044414302e5e123c0c265612302e1c12063654243027005582170b00000384848184950b8c078f81048484890c0b0b018d910507868008e0c00005c2c0004005482800b97800f03099580000b9787818d95090004401ae08004c1c3c0c542400004c090054828c8b978c8c8f05879113150b9717031193850709178b0b0d011105170b038f91050008400560832101e2c1010050054828c8b978c8f0309958c840b8704018d85918c84401520a1010010054828400001520a1000004f85008b9780808f04040184098b8c8b8301040404158c8b0540056083c021e02402602022e0c0240021c5602021c340416462e1c34044414401e4e3c0c1646404c1c3c0c265640404c1c34042656022e5e023c0c265602402e1c4006361646025c2c0e3e542402401e2c40404f
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece4 : Segment leftIds iso2415919113 (grid leftK4 rightK) clues4 := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer Cert26.L.Pair25
def clues5 := refs25 810 92 0x172f0101018011c180404b858040800a90501172f011e06132b0101172f0f031b0b23010880b141404040202c5050100002a414a4843c9c20201c184c4884205c5884201c2c3c88984c5cb85c7c8c9c2838acbc58bc0c6c2c8c5cbc1c7c8828045800a90510260e21031b0b1210040057c10a45cbc840600a905291000802a414400000a9052900002842400060e22121e4e40400e0c262412402e2c12400e20205210104210100c1900548285891400802be0840500100ad8314130703830585089407870d0109850883c01520a060416141e1c0e3e4414220a000183970b0b8b0394048888848490048303400920a10101e4e1010050054828f031509040413070d010995840b97840f0309958404130704018d950904074015608061e4e3c0c0400f2828076c105cbc5c5878683c0c98a85cb89818089c6c3848bc582800490509090f27090902802ac100898381c7c4cac24243c9c68084cac245cbc2478184cac24249838240c6ca84824b842001104071a0f032613172e0f1f02271b0e2b2f1627031b0b230f27071f220a030f0e8002c100076084a4a5c2c4a4a050055821285919292810002a0a1c3c0c4a4a4a4a4c1c4a4a26564a2e4a4a3c0c265614000683018d859192928d011105128782c00020e000104252525252502000141c581c7ca848b4b4b858b4b4b4b418004d062d260e1a02220a2d172d2d1e06132b2d2d260e090004c100c6c2c8cb4b41c7cb4b4b43c9c0c6cb4b4b4983826000107000082170b0686969696969682000720a1a16461a1a1a0e1a54241a1a5c2c1a1a0f000a828309958080082081a1a1a1a3c0c1a1a1a1a4c1c1a1a26560f000782818d859186868d01068502400020e0001040d0d0d0d0d020001c18485454b85854545454a81200530403150b2315020005414549838540888285454545478184c1a001304031b0b231515071f1515150f15031b151515150e09800041c0002082a2a2a2a2a04
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece5 : Segment leftIds iso2415919113 (grid leftK5 rightK) clues5 := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer Cert26.L.Pair25
def clues6 := refs25 810 102 0x2b20e360000a4829280001520a16244a0200ae82928b97928f0309959282001520a4a4a010054829280001520a4a00004f8505821102058202170d9182050209020203c00120a1a385c2c383806365424380a005482868e13070e018d85890682408560c141a01005582090686808085e081a000054828680002ba0a06161a1a0e1638265c361a0c141a2424382c06361646150002838202170b02020d0101c013e1408084c1c080400558200afc207818a84810100a00a1090001820d058791131515099701119385070909158b0d0111051705804220a00085c2c001c06365424090107831509004042608083c0c265600000601b7851509004056a1a01b7041a1e22262a2a2e2e1b02060a0e12121616031b22098002c10184cacb4b40802b1052d00002a414b40002c1072d172f2d1e06132b2d04002a41440400200a9052d00002a414b400009f0a102310100180b1c1068400c1c2c40400c000b0415282e1628280306132b151505802a414545cbc5478184cac54a09838a00c6c2c8c542200a905282800802a414088828543c9c0c182c8c541401590703151e03070b151326060206151f23121508002941c20b858203878180c00950f08000057c1001361801510b009882850711890b070d01059182402be0806245c2c1a1c0636265626245c2c2e2c3c343c444c165416004f850995858b97868f030995858313070783801520a0e3e164603005582018d80401461006161e060e162e264c36464e363e465e561c0636164615000283858b97880f0309958808130708018d859185170b038f95090808170b08080f0307c005e083c343c060e442e5c4c0c040c363e145e2c1c340444144c1c0e3e4414061e4e3c0c1646044c1c3c0c44140e0c4c2c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece6 : Segment leftIds iso2415919113 (grid leftK6 rightK) clues6 := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer Cert26.L.Pair25
def clues7 := refs25 810 83 0xb97860600c002a0c1e4e180200028203099586060b9786060615090606060383c0082081834041814181818063616181818180e3e181818181e4e181844141a015d82000041c000208281818181818050015820a0a0a0995810006e0828283c0c262828282e5e28062816462828280e3e28241500178207938a00800060a2834042828281e283c0c282828281c0e01fb82000041c0002082e5e4848282828282808000b82800d4140156081e480636164648481c0e3e484848481e4e48484414482e48483c0c265648482e5e48484854244848270000828081c1000020e0001042c2424242424028009c18b0b03c9cb0b0b0b00e00ab042c2c1e06132b2c2c172f2c031b0b232c2c0800dd41cb0000005042c1a022c2c2c0f271e062c2c2c260e0700d0c1000020e0001041d0c0f270c1d1a02132b1d1d172f1d1d2c2c2c2c2c0a002a414305cbc7478184cac74305cbc740c6c2c48302200a9050c0c00802a414300000a9050c000027c2830301c4c744c5c08301828302848741c00a109240f2724051a02030029c182c48900400ab042400002941c28900200ab04240f271e060b2324260e1e06130a242407802a414013e080a34160a440a260a0a2e04460a140a140a0a11001383028287938282818d81c01520a52281e4e28520e04542428282e5e525206161e444c2654262e36464e141c5624565e063616462e5e34044414061e4e06361646044c1c0e3e26560a0a1e4e34042656162e5e0a3c0c26560a0a2e5e0a0636542414530054828a0b97948f030995948a0b9794818d95090a04401520a5252010054828a00001520a2800004f85160b97888f03099588960b9788818d950916170b038f95090896079396088381150916160b978888838a0f0183910a09878101030a0f85090a0e0005e080e3422060e4422221e04040c36221422224e340444141e4e0e044414581e4e060c1646584c1c0e3e441422221e2c
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece7 : Segment leftIds iso2415919113 (grid leftK7 rightK) clues7 := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer Cert26.L.Pair25
def clues8 := refs25 810 90 0x14a0e141e4e181c340406004a87860f0309958981401361801510b003e82801cc10686878889888a8b83c08081828382848582000a90507090f27110e071f2a12048029c18a8480200ab04091e06132b0902030054c28882802015b06031b008055c2004043c9c143868084cac4c485cbc5c581c2c3c0c1c885c4c3c7c8c9c6c7c28bcac9c0c6c88284a009f0a132b0b172f011e06132b0501172f0f07002a41478184cac06009d0b111a0b0f0307131713170223271b1f2b2f2b2f1a020b23172f1a020d0009c181c68780c1c2c5cb83c7c08186c7c8cbc589c0c6c2c8c3c9c1c7c88280c3c9c78182c8c0898381c7c2c8c1c183c9c680888282c5cbc4478184cac44445cbc440c6c2c8c28b8581c7ca84844443c9c44441c7ca20009050c0c0c1312020007c20000e0800010525000009410003e0c0029052525250c25250706038004c1400e60818160100018380004143030a848b430b858303030943030941c000d090c0c2d2d2d2a120c2d2d048012c101c7cb4b4b4303c9c3030302830303030b420011504031b008004c140c6c882830301c0c000108252525140f1425142525132b2514172f25252d0c0c0c2d0c0c2d0c0d0003410945050385094942c8c100045081e0625251425251e0614142514260e14141308802d4145068082c8c5050500e0001082525142501800fc100056082828282624040002828000414b4000035040016838007c185050b4b4b4b450b4b41c185050b4503c382000170403021414141402800042090505050b4b45050b45012002b04240d0d1312020004c38009a0a002504000f8300014141c1802001f04000d82068685850686921212120240002101a1a48481a1a481a1a08
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece8 : Segment leftIds iso2415919113 (grid leftK8 rightK) clues8 := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer Cert26.L.Pair25
def clues9 := refs25 810 88 0x2a1215242e162424038001c109054903c06006f0524150e15151515120380124141c7c545454903c9c909088289090901c011305031b220a1515071f242415242403068000420bc3434545490545490905454160247040d2c0d0d01800441c342c343434340a005d060013828f031616069613071616099586830003e081a0c01003a820d01059186868d0101c0002101a581a1a1a581a1a070048830a960a8a898901400020e0033061500000041cb000001f06152c151507061515152c0f0e058006c14b0b002001304030215010000420b4303c5894500c084c4894305c58943054b0b0545454b054543000a9052514170e2d031b0b230c048056c1894000021052d1400802a414500000a9052d000028424903c5834b00c084c4834905c5834900c505030b42c30943008505030b4283094304002c3062c170e15031b0b2324040057c10345cbc90060021052c260e07060b0a152c0400574145400007f040c0c030d2c15150b240d0d020d2c15150a240d0d03020b0a0f0c005641c3030b85830300a009f0a0b172f0c1e06132b0c0c172f0c060053434303c9c78182c8c300e0003040d0d1a0b1e2207222a132e0223060a1f0a122b161a02220a2e0c005641c3434b85834340a00a905220a0b172f0d1e06132b0d0d172f0d031b0b230a09805442c340000a90514140f27140e1a022a1213122e161414030b1e22070b2a13171b23060a1f23122b2f031b0b23172f071f220a0d16002a414a848500400ab0414172f141e06132b1414048008414781888281c180a00a109000182011307038f8591838307938d0109958a8b978a8f0309958a8a930707818d85918a970b038f95090a8a87938a87018d899589890b978a8a8d0d0f0183911509930101030d8f850915870d0111051313400220806343c060e1654261e36040c363e4624564e063616461e4e34044414061e1d
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem piece9 : Segment leftIds iso2415919113 (grid leftK9 rightK) clues9 := by decide +kernel
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem gridOK : certified 2415919113 4 leftIds iso2415919113 (clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9) := by
  refine ⟨groupOK,?_⟩
  have eq : menu 2415919113 4 = grid (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9) rightK := by
    rw [menu,if_neg (by decide),if_neg (by decide),if_neg (by decide),options,leftOK,rightOK]
    rfl
  rw [eq]
  exact (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem route2415919113 : RoutedChart 2415919113 4 :=
  completeChart _ _ _ _ _ (by decide) pass2415919113 gridOK
end Q6TwoAxis.Mid25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem reached {d : Nat} {k : ℤ} (lo : 1≤k) (hi : k≤4) (route : RoutedChart d k)
    (z : X) (hz : Middle z) (p : Fin 6 ≃ Fin 6) (E : N ≃ W)
    (ct : count 26 (fun i j => z i (p j)) = k)
    (hE : ∀ i j, near i j = true ↔ edge (E i) (E j))
    (db : ∀ i : N, d.testBit i.val = true ↔ doubl (fun i j => z i (p j)) (E i) = 1) : HasChart z := by
  subst k
  have hx : ordered 26 z := by
    refine ⟨hz.1,fun i j => ?_⟩
    rw [show edge6 (z i) (z j) ↔ _ from hz.2 i j,seq]
    omega
  let y : X := fun i j => z i (p j)
  have hy : ordered 26 y := by
    constructor
    · intro i j eq
      apply hx.1
      funext k
      obtain ⟨l,rfl⟩ := p.surjective k
      exact congrFun eq l
    · intro i j
      rw [← hx.2]
      constructor
      · rintro ⟨k,d,g⟩
        refine ⟨p k,d,fun b ne => ?_⟩
        obtain ⟨l,rfl⟩ := p.surjective b
        exact g l (fun e => ne (congrArg p e))
      · rintro ⟨k,d,g⟩
        obtain ⟨l,rfl⟩ := p.surjective k
        exact ⟨l,d,fun b ne => g _ (fun h => ne (p.injective h))⟩
  obtain ⟨sh,col,top⟩ := atChart 26 y rfl hy lo hi d E hE db
  obtain ⟨l,mem,holes⟩ := menuMem d _ _ ⟨lo,hi⟩ sh col top
  exact route z hz p E hE l mem hy db holes
end Q6TwoAxis.Mid25
open Q6TwoAxis.Mid25 Cert26.L.Pair25
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 30000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj fr
  obtain ⟨r,inc,p,E,ct,hE,db⟩ := fr
  have h : HasChart z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
    rcases inc with rfl|rfl|rfl
    · exact reached (by decide) (by decide) D2105353.route2105353 z ⟨inj,adj⟩ p E ct hE db
    · exact reached (by decide) (by decide) D268443657.route268443657 z ⟨inj,adj⟩ p E ct hE db
    · exact reached (by decide) (by decide) route2415919113 z ⟨inj,adj⟩ p E ct hE db
  obtain ⟨f,hf,t,ht,occ,pin⟩ := h
  have m : t.1 ∈ hosts25.map Prod.fst := List.mem_map.mpr ⟨t,ht,rfl⟩
  exact ⟨f,hf.bd,hf.inj,hf.link,t.1,m,occ⟩
