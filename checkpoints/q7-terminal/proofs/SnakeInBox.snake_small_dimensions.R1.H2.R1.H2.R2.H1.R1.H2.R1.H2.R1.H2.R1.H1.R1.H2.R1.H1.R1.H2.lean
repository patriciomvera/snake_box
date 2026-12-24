import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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

/-- Any coordinate separating u and v leaves exactly one candidate common
    neighbor obtained by changing that coordinate from each base. -/
theorem common (u v : W) (ne : u ≠ v) (f : W → ℤ)
    (b : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    (∑ z, if edge u z ∧ edge v z then f z else 0) ≤ 2 := by
  obtain ⟨k,hk⟩ : ∃ k, u k ≠ v k := by
    by_contra nope
    apply ne
    exact funext (fun i => Classical.byContradiction (fun h => nope ⟨i,h⟩))
  let t := fun (w : W) (i : Fin 5) => if i = k then !(w i) else w i
  have different : t u ≠ t v := by
    intro e
    have h := congrFun e k
    exact hk (by simpa [t] using h)
  have unique (w z : W) (e : edge w z) (diff : w k ≠ z k) : z = t w := by
    obtain ⟨j,_,same⟩ := e
    have kj : k = j := Classical.byContradiction fun h => diff (same k h)
    subst j
    funext i
    by_cases h : i = k
    · subst i
      exact (Bool.eq_not_iff.mpr diff.symm).trans (by simp [t])
    · exact (same i h).symm.trans (by simp [t,h])
  have candidates (z : W) (h : edge u z ∧ edge v z) : z = t u ∨ z = t v := by
    by_cases e : u k = z k
    · exact .inr (unique v z h.2 (fun e' => hk (e.trans e'.symm)))
    · exact .inl (unique u z h.1 e)
  let g := fun (z : W) => if edge u z ∧ edge v z then f z else 0
  have splitWeight (z : W) :
      g z = (if z = t u then g z else 0) + (if z = t v then g z else 0) := by
    by_cases a : z = t u
    · rw [if_pos a, if_neg (fun h => different (a.symm.trans h)),add_zero]
    by_cases d : z = t v
    · rw [if_neg a,if_pos d,zero_add]
    rw [if_neg a,if_neg d,zero_add]
    exact if_neg (fun e => (candidates z e).elim a d)
  have upper (z : W) : g z ≤ 1 := by
    unfold g
    split
    · exact (b z).2
    · decide
  change (∑ z, g z) ≤ 2
  rw [Finset.sum_congr rfl (fun z _ => splitWeight z),Finset.sum_add_distrib,
    Fintype.sum_ite_eq',Fintype.sum_ite_eq']
  have l := upper (t u)
  have r := upper (t v)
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

theorem view_zero (p : Fin 5 ≃ Fin 5) (u : W) : view p u (fun _ => false) = u := by
  funext i
  exact Bool.xor_false _

theorem color_shift (u v : W) : color (shift u v) = (color u ^^ color v) := by
  have join (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
    rw [Bool.xor_assoc,Bool.xor_left_comm b c,← Bool.xor_assoc]
  unfold color shift
  rw [join (u 0) (v 0), join _ _ (u 2) (v 2), join _ _ (u 3) (v 3),join _ _ (u 4) (v 4)]

theorem sum_five (g : Fin 5 → ℤ) : ∑ i, g i = g 0 + g 1 + g 2 + g 3 + g 4 := by
  simp only [finS]
  simp only [Finset.univ_eq_empty,Finset.sum_empty, Int.add_zero, Int.add_assoc]
  rfl

theorem stencil_five (f : W → ℤ) (u : W) :
    A f u = f (flip u 0) + f (flip u 1) + f (flip u 2) + f (flip u 3) + f (flip u 4) := by
  have unique (i j : Fin 5) (e : flip u i = flip u j) : i = j := by
    by_contra h
    have t := congrFun e i
    simp [flip,h] at t
  have split (v : W) :
      (if edge u v then f v else 0) =
        ∑ i : Fin 5, if flip u i = v then f v else 0 := by
    by_cases h : edge u v
    · rw [if_pos h]
      obtain ⟨i,e⟩ := (edge_flip u v).mp h
      have g (j : Fin 5) : flip u j = v ↔ i = j :=
        ⟨fun a => unique i j (e.trans a.symm), fun a => a ▸ e⟩
      simp only [g,Fintype.sum_ite_eq]
    · rw [edge_flip] at h
      have g (i : Fin 5) : flip u i ≠ v := fun e => h ⟨i,e⟩
      simp [g,edge_flip]
  unfold A
  simp only [split]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq]
  exact sum_five (fun i => f (flip u i))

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

def Model (d a b : N) (s : N → ℤ) (p q : N) : Prop :=
  (∀ i, if single d a b i then s i = -1 ∨ s i = 1 else s i = 0) ∧
  (∀ i, m d a b i * stencil s i + s i * stencil (m d a b) i =
    4 * s i - 2 * ((if i = p then 1 else 0) + (if i = q then 1 else 0)))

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

noncomputable section
namespace Q6TwoAxis

def occupancy (D H : Nat) (i : N) : ℤ :=
  if D.testBit i.val then 2 else if H.testBit i.val then 0 else 1

end Q6TwoAxis
end

def Q6TwoAxis.Linked (r s : Q6TwoAxis.N → ℤ) : Prop :=
  ∃ i j : Q6TwoAxis.N, i.val ^^^ j.val = 2 ∧ r i ≠ 0 ∧ r j ≠ 0 ∧
    (r i = 2 ∨ r j = 2 ∨ s i = s j)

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
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26


theorem dblSteps (u : Nat) (x : X) (hx : ordered u x) (v : W) :
    doubl x v = ∑ i : Fin 26, if q x i.castSucc = v ∧ q x i.succ = v then 1 else 0 := by
  by_cases two : ∃ i : Fin 26, q x i.castSucc = v ∧ q x i.succ = v
  · obtain ⟨i,hi,hj⟩ := two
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

    have row (j : Fin 26) : q x j.castSucc = v ∧ q x j.succ = v ↔ j=i := by
      have a : i.castSucc.val = i.val := rfl
      have b : j.castSucc.val = j.val := rfl
      have c : i.succ.val = i.val + 1 := rfl
      have d : j.succ.val = j.val + 1 := rfl
      rw [sites,sites]; omega

    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    simp only [doubl,me,oe,row,Fintype.sum_ite_eq']
    decide
  have no (i : Fin 26) : ¬(q x i.castSucc = v ∧ q x i.succ = v) :=
    fun h => two ⟨i,h⟩
  have z : doubl x v = 0 := by
    have notBoth (i : Fin 26) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
    by_cases yes : ∃ i, q x i = v
    · obtain ⟨i,hi⟩ := yes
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

      have me : mass x v = 1 := by simp only [mass,push,unique,Fintype.sum_ite_eq']
      have oe : occ x v = 1 := if_pos ⟨_,hi⟩
      unfold doubl; rw [me,oe]; decide
    · have never (i) : q x i ≠ v := fun e => yes ⟨i,e⟩
      simp [doubl,mass,push,never,occ]
  simp [no,z]

def crossed (x : X) (i : Fin 26) : Prop := q x i.castSucc = q x i.succ

theorem sumDoubl (u : Nat) (x : X) (hx : ordered u x) (f : W → ℤ) :
    ∑ v, doubl x v * f v =
      ∑ i : Fin 26, if crossed x i then f (q x i.castSucc) else 0 := by
  have dist (v : W) : doubl x v * f v =
      ∑ i : Fin 26, if q x i.castSucc = v then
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

theorem sumPush (x : X) (g : Fin 27 → ℤ) (f : W → ℤ) :
    ∑ v, push x g v * f v = ∑ i, g i * f (q x i) := by
  simp only [push,Int.mul_comm (∑ _ : Fin 27, _),sumL,mul_ite,Int.mul_zero]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq,Int.mul_comm]

theorem massEq (x : X) (v : W) : mass x v = occ x v + doubl x v := by
  unfold doubl; omega

theorem total (u : Nat) (x : X) (hx : ordered u x) :
    (∑ v, doubl x v) = count u x ∧ (∑ v, hole x v) = 5 + count u x := by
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

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem colorEq (u : Nat) (x : X) (hx : ordered u x) (c : Bool) :
    2 * (∑ y, if color y = c then hole x y else 0) =
      5 + count u x + (if c then -1 else 1) * (∑ y, hole x y * tone y) := by
  have b (v : W) :
      2 * (if color v = c then hole x v else 0) =
      hole x v + (if c then -1 else 1) * (hole x v * tone v) := by
    unfold tone
    cases color v <;> cases c <;> simp <;> omega
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => b v)
  rw [← sumL, Finset.sum_add_distrib, ← sumL, (total u x hx).2] at eq
  exact eq

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Wide
open Area

structure Shape (k : ℤ) (D : Nat) (f : N → ℤ) : Prop where
  bit : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  total : score f (List.finRange 32) = 5 + k
  cap : ∀ c, score f (side c) ≤ 5
  port : ∀ i : N, D.testBit i.val → f i = 0 ∧ 3 ≤ score f (neighbors i)

theorem ofPair (u : Nat) (x : X) (hx : ordered u x) (k : ℤ)
    (total : (∑ y, hole x y) = 5 + k)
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

end Q6TwoAxis.Pair26.Wide
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
theorem degree (u : Nat) (hu : u = 25) (i : Fin 27) :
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

theorem charge (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x) :
    tone (q x 0) + tone (q x ⟨u,by omega⟩) + tone (q x ⟨u+1,by omega⟩) + tone (q x 26)
      = -2 * ∑ v, hole x v * tone v := by
  let j : Fin 26 := ⟨u,by omega⟩
  have alt (i : Fin 26) : tone (q x i.castSucc) + tone (q x i.succ) =
      2 * (if crossed x i then tone (q x i.castSucc) else 0) +
      if i = j then tone (q x i.castSucc) + tone (q x i.succ) else 0 := by
    by_cases h : i = j
    · subst i
      have no : ¬crossed x j := fun e => ((crossing u x hx j).mp e).1 rfl
      simp [no]
    · have ne : i.val ≠ u := fun e => h (Fin.ext e)
      rw [if_neg h]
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
  have b := finS (fun i : Fin 27 => tone (q x i))
  have c := finE (fun i : Fin 27 => tone (q x i))
  rw [show Fin.last 26 = 26 from rfl] at c
  have d := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Fin 26) _ => alt i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← sumL,Fintype.sum_ite_eq'] at d
  have e : 2 * (∑ i : Fin 27, tone (q x i)) =
      2 * (∑ i : Fin 26, if crossed x i then tone (q x i.castSucc) else 0) +
      (tone (q x j.castSucc) + tone (q x j.succ)) + tone (q x 0) + tone (q x 26) := by
    rw [← d, show ∀ n : ℤ, 2*n=n+n from fun n => by omega]
    refine (congrArg₂ (· + ·) b c).trans ?_
    exact (show ∀ a b c d : ℤ, (a+b)+(d+c)=c+b+a+d by intros; omega) _ _ _ _
  change tone (q x 0) + tone (q x j.castSucc) + tone (q x j.succ) + tone (q x 26) = _
  simp only [hole,Int.sub_mul,Int.one_mul,Finset.sum_sub_distrib,tonesSum]
  omega

end Q6TwoAxis.Pair26.Solo
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo

theorem massNear (n : Nat) (x : X) (hn : n = 25) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    A (mass x) u ≤ 2 := by
  obtain ⟨a,h₁,h₂⟩ : ∃ a : Fin 26, q x a.castSucc = u ∧ q x a.succ = u := by
    by_contra h
    have z (a : Fin 26) : ¬(q x a.castSucc = u ∧ q x a.succ = u) := fun w => h ⟨a,w⟩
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
    (fun k : Fin 27 => (if edge u (q x k) then 1 else 0) +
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
  have pos (i : Fin 27) : 0 ≤ last n i := by unfold last; split <;> split <;> split <;> split <;> omega
  have gi := pos i
  have gj := pos j
  omega

theorem need3 (n : Nat) (x : X) (hn : n = 25) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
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

theorem stepOfDouble (n : Nat) (x : X) (_hn : n = 25) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    ∃ a : Fin 26, q x a.castSucc = u ∧ q x a.succ = u := by
  by_contra h
  have no (a : Fin 26) : ¬(q x a.castSucc = u ∧ q x a.succ = u) :=
    fun w => h ⟨a,w⟩
  rw [dblSteps n x hx u] at hu; simp [no] at hu

theorem independent (n : Nat) (x : X) (hn : n = 25) (hx : ordered n x) (u v : W)
    (hu : doubl x u = 1) (hv : doubl x v = 1) : ¬edge u v := by
  obtain ⟨a,ha,ha'⟩ := stepOfDouble n x hn hx u hu
  obtain ⟨b,hb,hb'⟩ := stepOfDouble n x hn hx v hv
  intro e
  have ne : u ≠ v := by
    rintro rfl
    obtain ⟨i,n,_⟩ := e
    exact n rfl
  have dis (i j : Fin 27) (h : q x i = u) (g : q x j = v) : i ≠ j :=
    fun eq => ne (h.symm.trans ((congrArg (q x) eq).trans g))
  have dis0 := dis _ _ ha hb
  have dis1 := dis _ _ ha hb'
  have dis2 := dis _ _ ha' hb
  have av : a.castSucc.val = a.val := rfl
  have au : a.succ.val = a.val + 1 := rfl
  have bv : b.castSucc.val = b.val := rfl
  have bu : b.succ.val = b.val + 1 := rfl
  have sides := ((crossing n x hx b).mp (hb.trans hb'.symm)).2
  have around (i : Fin 27) (h : q x i = u) : seq n i b.castSucc ∨ seq n i b.succ := by
    by_cases he : x i 0 = x b.castSucc 0
    · exact .inl ((adj n x hx _ _).mpr (.inl ⟨he,by rwa [h,hb]⟩))
    · have hh := (Bool.eq_not_iff.mpr he).trans (Bool.eq_not_iff.mpr sides.symm).symm
      exact .inr ((adj n x hx _ _).mpr (.inl ⟨hh,by rwa [h,hb']⟩))
  have s := around _ ha
  have t := around _ ha'
  unfold seq at s t
  omega

end Q6TwoAxis.Pair26.Solo
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo

theorem toneBound (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x) :
    -2 ≤ (∑ v, hole x v * tone v) ∧ (∑ v, hole x v * tone v) ≤ 2 := by
  have l (y : W) : -1 ≤ tone y ∧ tone y ≤ 1 := by unfold tone; split <;> omega
  have q0 := l (q x 0)
  have q1 := l (q x ⟨u,by omega⟩)
  have q2 := l (q x ⟨u+1,by omega⟩)
  have q3 := l (q x 26)
  have h := charge u x hu hx
  omega

theorem capBound (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
    (hi : count u x ≤ 4) (c : Bool) :
    (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 2 then 4 else 5) := by
  have b := toneBound u x hu hx
  have h := colorEq u x hx c
  cases c <;> simp only [Bool.false_eq_true,if_true,if_false,Int.neg_mul,Int.one_mul] at h <;>
    split <;> omega

theorem bounds (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
    (hi : count u x ≤ 4) :
    (∀ y, 0 ≤ doubl x y ∧ doubl x y ≤ 1) ∧
    (∀ y, 0 ≤ hole x y ∧ hole x y ≤ 1) ∧
    (∑ y, doubl x y) = count u x ∧ (∑ y, hole x y) = 5 + count u x ∧
    (∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 2 then 4 else 5)) ∧
    (∀ y, doubl x y = 1 → 3 ≤ A (hole x) y) ∧
    (∀ y z, doubl x y = 1 → doubl x z = 1 → ¬edge y z) := by
  obtain ⟨d,h⟩ := total u x hx
  exact ⟨fun y => by have := columnTypes u x hx y; omega,
    fun y => by have := columnTypes u x hx y; unfold hole; omega,
    d,h,capBound u x hu hx hi,fun y e => (need3 u x hu hx y e).2,independent u x hu hx⟩

end Q6TwoAxis.Pair26.Solo
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
theorem neighbor (x : X) (hx : ordered 25 x) (v : W) (d : doubl x v = 1) :
    ∃ w, edge v w ∧ hole x w = 0 := by
  obtain ⟨j,a,b⟩ := stepOfDouble 25 x rfl hx v d
  have key (i t z : Fin 27) (gi : q x i = v) (gz : q x z = v)
      (s : seq 25 i t) (n : ¬(t = z ∨ seq 25 t z)) : edge v (q x t) := by
    rcases (adj 25 x hx i t).mp s with ⟨_,e⟩|⟨_,eq⟩
    · exact gi ▸ e
    exact False.elim (n (atMostTwo 25 x hx t z (eq.symm.trans (gi.trans gz.symm))))
  have hole0 (i : Fin 27) : hole x (q x i) = 0 := by
    unfold hole occ
    rw [if_pos (show ∃ k, q x k = q x i from ⟨i,rfl⟩)]; decide
  by_cases h : j.val = 0
  · exact ⟨_,key j.succ 2 j.castSucc b a (by unfold seq; simp [h]) (by simp [seq,h,Fin.ext_iff]),hole0 _⟩
  let t : Fin 27 := ⟨j.val-1,by omega⟩
  exact ⟨_,key j.castSucc t j.succ a b (by unfold seq; dsimp [t]; omega)
    (by simp [seq,t,Fin.ext_iff]; omega),hole0 _⟩

theorem four (x : X) (hx : ordered 25 x) (v : W) (d : doubl x v = 1) :
    A (hole x) v ≤ 4 := by
  obtain ⟨w,e,h⟩ := neighbor x hx v d
  by_contra! bad
  have t := five v
  unfold A at bad t
  have r := sharpZ (fun y => if edge v y then hole x y else 0) (fun y => if edge v y then 1 else 0)
    (by intro i; have := columnTypes 25 x hx i; unfold hole; split <;> omega)
    (by rw [t];omega)
  have q := r w
  simp [e,h] at q
end Q6TwoAxis.Pair26.Solo
end
namespace Q6TwoAxis.Pair26.Solo
open Area
def perColor (k : ℤ) : ℤ := if k ≤ 2 then 4 else 5
theorem shaped (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x) (lo : 1 ≤ count u x) (hi : count u x ≤ 4)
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
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26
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
  if k=1 then options d 3 3 else if k=2 then options d 3 4 ++ options d 4 3 else
  if k=3 then options d 4 4 else options d 4 5 ++ options d 5 4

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

end Q6TwoAxis.Pair26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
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
end Q6TwoAxis.Pair26
end
namespace Q6TwoAxis.Pair26.Solo
open Area
def extra (d : Nat) (k : ℤ) :=
  if k=1 then options d 2 4 ++ options d 4 2 else
  if k=3 then options d 3 5 ++ options d 5 3 else []
theorem menuMem (d : Nat) (f : N → ℤ) (k : ℤ) (hk : 1 ≤ k ∧ k ≤ 4) (hw : Wide.Shape k d f)
    (cap : ∀ c, score f (side c) ≤ perColor k)
    (hi : ∀ i : N, d.testBit i.val → score f (neighbors i) ≤ 4)
    (eq : k = 1) (sideCount : (takeH f (side false)).length ≠ 3) :
    ∃ l ∈ extra d k, ∀ i, i ∈ l ↔ f i = 1 := by
  let a := takeH f (side false)
  let b := takeH f (side true)
  have r (c) := take_len f hw.bit (side c)
  have tot : score f (side false) + score f (side true) = 5 + k := by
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
  · change a.length ≠ 3 at sideCount
    subst k
    unfold perColor at t u
    have h : (a.length=2 ∧ b.length=4) ∨ (a.length=4 ∧ b.length=2) := by split_ifs at t u <;> omega
    rcases h with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at ok <;> simp [extra,ok]
  · cases h : parity i <;> simp [a,b,takeH,side,h]
end Q6TwoAxis.Pair26.Solo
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
namespace Cert26.I
def saved (m : Nat) := m ∈ ([4423248158396281349,12198685975206201989,11846327408063505089,10978284968369015489,3858567573670108165,14023208706420935875,3899770457777252965,11326696847106272305,15178848289519428617,13026129867160805897,4369987566034396697,11834551733022044297,4875676603046564297,4891658004552045257,13046015909349701897,4346155651507309145,14096348580660290953,11943594973929587593,13551690582902352137,13026129866087064137,3873142244670588329,6025900112008848329,14499974248376049297,10634140637880529345,1410838969769931201,3373588138959741257,15139593525410163017,15072036438102078601,15169025733155152201,3276475698604353161,3274232694883690121,15072036438102075017,970773426879014537,1067465922512068937,1067747328769270121,15169010339992330601,15169010339991808361,1414812365078430601,4333967426616598889,11902100572394829929,8938133803418096150,8938133801274757654,8938133801270612630,2568407033549825302,16220107777690212502,7795978476523295766,7845604931684451478,11030025318468505630,7845604933831394710,3550641119801991817,3274232694615466649,12125494810197910169,3550641118728251017,12125494809124169369,11265230729113586761,4170698575302263713,4957123991471177827,10648396295220316897,4882269927063859267,7220643589766978582,3790523003945963542,3790523003950076182,2856637409949000982,14436892332574167190,14638194220072609174,2568688508773999894,14436892332507123862,4369785311745680662,7220643589762784406,5952846759750480918,16292130187655944342,16148050183920720022,5808732671186252822,16439855072102958742,407181689641059862,16169639094460728982,9486219184137970006,14071102406283305558,16503760062687647894,2784582014949599318,3218141164771643798,2496633113775055190,8937993063782273686,4082805904947712406,425213074611447497,15719257773089350217] : List Nat)
instance (m : Nat) : Decidable (saved m) := by unfold saved; infer_instance
def separated (m a : Nat) := sep m a &&
    (1 < ((bits m).filter a.testBit).length && ((bits m).filter a.testBit).length < 26)
def doneAt (l h k t : Nat) : Bool :=
  if k = 97 then bad l h 4 1 t
  else if k = 98 then bad l h 2 0 t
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
      if lo.testBit i && 2 < deg lo i then t+1 else 0
    else if doneAt lo hi k t then
      (t >>> (if k = 97 then 24 else if k = 98 then 12 else if k = 96 then 0 else 64)) + 1
    else 0

def result (d h i code : Nat) : Bool :=
  let single := 4294967295 ^^^ (d ||| h)
  let u := 4294967295 ^^^ h
  single.testBit i && (run 28 single ((d ||| (d <<< 32)) ||| (1 <<< i))
    ((u ||| (u <<< 32)) &&& (18446744073709551615 ^^^ (1 <<< (i+32)))) code == 1)
end Cert26.I
namespace Cert26.I
theorem sound (v : Nat → Bool) (S : Nat)
    (bd : ∀ i, v i → i < 64) (one : oriented v S)
    (degree : ∀ i, v i → ((adj i).filter v).length ≤ 2)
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
          have small := Nat.le_trans (mon _ _ _ e.1) d
          exact False.elim <| Nat.not_lt_of_ge small (of_decide_eq_true no)
        next => rfl
      · split
        next ok => exact False.elim (reject _ _ _ _ e ok)
        next => rfl
end Cert26.I
namespace Cert26.I
open Q6TwoAxis.Pair26
structure Graph (u : Nat) (w : Fin 27 → Nat) (v : Nat → Bool) : Prop where
  hu : u = 25
  inj : Function.Injective w
  bound : ∀ i, w i < 64
  occurs : ∀ x, v x = true ↔ ∃ i, w i = x
  link : ∀ i j, w j ∈ adj (w i) ↔ seq u i j

variable {u : Nat} {w : Fin 27 → Nat} {v : Nat → Bool}
theorem Graph.inside (g : Graph u w v) (i : Fin 27) : v (w i) :=
  (g.occurs _).mpr ⟨i,rfl⟩
theorem Graph.bd (g : Graph u w v) (x : Nat) (hx : v x) : x < 64 := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  exact g.bound i

theorem Graph.nearby (g : Graph u w v) (i j : Fin 27) :
    w j ∈ (adj (w i)).filter v ↔ seq u i j := by
  simp only [List.mem_filter,g.link,g.inside,and_true]

theorem Graph.degree (g : Graph u w v) (x : Nat) (hx : v x) :
    ((adj x).filter v).length ≤ 2 := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  have hu := g.hu
  · let f := fun n : Nat => w ⟨n%27,by omega⟩
    have nd : ∀ i : Fin 64, (adj i.val).Nodup := by decide +kernel
    have sub : (adj (w i)).filter v ⊆ [f (i.val-1), f (i.val+1)] := by
      intro y hy
      obtain ⟨e,hy⟩ := List.mem_filter.mp hy
      obtain ⟨k,rfl⟩ := (g.occurs _).mp hy
      have s := (g.link i k).mp e
      unfold seq at s
      simp only [List.mem_cons,List.not_mem_nil,or_false,f,g.inj.eq_iff,Fin.ext_iff]
      omega
    exact ((nd ⟨w i,g.bound i⟩).filter v).length_le_of_subset sub

theorem Graph.tipBound (g : Graph u w v) (x : Nat) (hx : v x)
    (one : ((adj x).filter v).length ≤ 1) :
    x ∈ [w 0,w 25,w 26] := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  simp only [List.mem_cons,List.not_mem_nil,or_false,g.inj.eq_iff,Fin.ext_iff]
  by_contra bad
  have hu := g.hu
  have h0 : (0:Fin 27).val = 0 := rfl
  have h26 : (26:Fin 27).val = 26 := rfl
  have h25 : (25:Fin 27).val = 25 := rfl
  let a : Fin 27 := ⟨i.val-1,by omega⟩
  let b : Fin 27 := ⟨i.val+1,by omega⟩
  have ne : w a ≠ w b := g.inj.ne (by simp [a,b,Fin.ext_iff])
  have sub : [w a,w b] ⊆ (adj (w i)).filter v := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact (g.nearby _ _).mpr (.inr (by dsimp [a]; omega))
    · exact (g.nearby _ _).mpr (.inl ⟨rfl,by omega⟩)
  have le := (show [w a,w b].Nodup by simp [ne]).length_le_of_subset sub
  simp at le; omega

def root (u : Nat) (i : Fin 27) : Fin 27 :=
  if i.val ≤ u then 0 else ⟨(u+1)%27,by omega⟩

theorem Graph.fixed (g : Graph u w v) (m : Nat) (fit : Fits v m m)
    (t : Nat) (div : sep m t) (i : Fin 27) :
    t.testBit (w i) = t.testBit (w (root u i)) := by
  have hu := g.hu
  induction i using Fin.induction with
  | zero => simp [root]
  | succ i ih =>
    by_cases e : i.val=u
    · have eq : root u i.succ = i.succ := by
        simp only [root,Fin.val_succ]
        split
        · omega
        · apply Fin.ext; simp only [Fin.val_succ]; omega
      rw [eq]
    have step := (g.link i.castSucc i.succ).mpr (.inl ⟨rfl,e⟩)
    have a := List.all_eq_true.mp (List.all_eq_true.mp div (w i.castSucc)
      (List.mem_filter.mpr ⟨List.mem_range.mpr (g.bound _),fit.2 _ (g.inside _)⟩)) _ step
    have h := fit.2 _ (g.inside i.succ)
    simp only [h,Bool.not_true,Bool.false_or,beq_iff_eq] at a
    have r : root u i.succ = root u i.castSucc := by
      unfold root; simp only [Fin.val_succ,Fin.val_castSucc]; split_ifs <;> first | rfl | omega
    exact a.symm.trans (ih.trans (by rw [r]))

theorem Graph.noSmall (g : Graph u w v) (m : Nat) (fit : Fits v m m)
    (a : Nat) (h : separated m a) : False := by
  obtain ⟨div,j,r⟩ := (show sep m a = true ∧ 1 < ((bits m).filter a.testBit).length ∧
      ((bits m).filter a.testBit).length < 26 by simpa only [separated,Bool.and_eq_true,decide_eq_true_eq] using h)
  have ht (i : Fin 27) (lt : i.val < 26) : a.testBit (w i) = a.testBit (w 0) := by
    rw [g.fixed m fit a div i]
    have := g.hu
    rw [show root u i = 0 by unfold root; split; rfl; omega]
  by_cases v0 : a.testBit (w 0)
  · let f : Fin 26 → Nat := fun i => w i.castSucc
    have sub : (List.finRange 26).map f ⊆ (bits m).filter a.testBit := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (g.bound _),fit.2 _ (g.inside _)⟩,
        (ht i.castSucc i.isLt).trans v0⟩
    have inj : Function.Injective f := fun _ _ e => Fin.ext (congrArg (@Fin.val 27) (g.inj e))
    have l := ((List.nodup_finRange 26).map inj).length_le_of_subset sub
    simp at l; omega
  have sub : (bits m).filter a.testBit ⊆ [w 26] := by
    intro x hx
    obtain ⟨mem,t⟩ := List.mem_filter.mp hx
    obtain ⟨i,rfl⟩ := (g.occurs x).mp (fit.1 x (List.mem_filter.mp mem).2)
    by_cases h : i.val < 26
    · exact False.elim (v0 ((ht i h).symm.trans t))
    rw [show i = 26 by omega]
    simp
  have l := (((List.nodup_range).filter m.testBit).filter a.testBit).length_le_of_subset sub
  change ((bits m).filter a.testBit).length ≤ 1 at l
  omega

theorem Graph.zero (g : Graph u w v) (x : Nat) (hx : v x)
    (z : ((adj x).filter v).length ≤ 0) : x ∈ [w 26] := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  by_cases h : i = 26
  · simp [h]
  have := g.hu
  have h' : ∃ j, seq u i j := by
    by_cases e : i.val = 0
    · exact ⟨1,.inl (by simp [e]; omega)⟩
    · exact ⟨⟨i.val-1,by omega⟩,.inr (by simp; omega)⟩
  obtain ⟨j,t⟩ := h'
  have a := List.length_pos_of_mem ((g.nearby _ _).mpr t)
  omega

def Supported (v : Nat → Bool) := ∃ m, saved m ∧ Fits v m m

theorem Graph.reject (g : Graph u w v) (avoid : ¬ Supported v)
    (m r k t : Nat) (fit : Fits v m r) (yes : doneAt m r k t) : False := by
  have few (n p : Nat) (xs : List Nat) (count : xs.length < n)
      (lim : ∀ x, v x → ((adj x).filter v).length ≤ p → x ∈ xs) (h : bad m r n p t) : False := by
    obtain ⟨nd,all⟩ := Bool.and_eq_true_iff.mp h
    have sub : tip n t ⊆ xs := by
      intro x hx
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all x hx)
      exact lim x (fit.1 x a) ((mon _ _ _ fit.2).trans (of_decide_eq_true b))
    have le := (of_decide_eq_true nd).length_le_of_subset sub
    simp [tip] at le
    omega
  unfold doneAt at yes
  split at yes
  · exact few 4 1 [w 0,w 25,w 26] (by simp) g.tipBound yes
  split at yes
  · exact few 2 0 [w 26] (by simp) g.zero yes
  obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp yes
  have eq := beq_iff_eq.mp e
  subst r
  split at h
  · exact avoid ⟨m,of_decide_eq_true h,fit⟩
  exact g.noSmall m fit _ h
end Cert26.I
namespace Cert26.I
end Cert26.I
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
def site (i : N) (a : Bool) : Nat := if a then i.val+32 else i.val
set_option maxHeartbeats 6000000 in
theorem nearby : ∀ i j : N, ∀ a b : Bool,
    site j b ∈ Cert26.adj (site i a) ↔
    (a = b ∧ near i j = true) ∨ (a ≠ b ∧ i = j) := by decide +kernel

theorem siteInj {i j : N} {a b : Bool} (e : site i a = site j b) : i = j ∧ a = b := by
  exact (by decide +kernel : ∀ i j : N, ∀ a b : Bool, site i a = site j b → i = j ∧ a = b) i j a b e

def physical (x : X) (G : N ≃ W) (r : Bool) (i : Fin 27) :=
  site (G.symm (q x i)) (x i 0 ^^ r)
def present (w : Fin 27 → Nat) (z : Nat) : Bool := decide (∃ i, w i = z)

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
end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
theorem graph (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
    (G : N ≃ W) (hG : ∀ i j, near i j = true ↔ edge (G i) (G j)) (r : Bool) :
    Cert26.I.Graph u (physical x G r) (present (physical x G r)) := by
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

theorem massPair (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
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

end Q6TwoAxis.Pair26.Solo
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26
def host : Nat := 14499974248376049297
structure Iso (f : Word → Nat) : Prop where
  bd : ∀ i, f i < 64
  inj : Function.Injective f
  link : ∀ i j, f j ∈ Cert26.adj (f i) ↔ edge6 i j

def embed (p : Fin 6 ≃ Fin 6) (G : N ≃ W) (r : Bool) (x : Word) :=
  site (G.symm (fun i => x (p i.succ))) (x (p 0) ^^ r)

theorem fullIso (p : Fin 6 ≃ Fin 6) (G : N ≃ W)
    (hG : ∀ i j, near i j = true ↔ edge (G i) (G j)) (r : Bool) :
    Iso (embed p G r) := by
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

def Cap := ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False

end Q6TwoAxis.Pair26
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
namespace Cert26.I
def donors : List Nat := [9308267738095433417,9384806460739304553,9312486787547544673,9456598883261626049,9384734613479373929,9308242757874104009,9384806460756077673,9308242757907658441,9308242758611384009,9308242758812710601,9308267738096481929,9384735712991000681,9456598883278402241,9240409358647704673,9240409358681257057,9312486787548593185,9387389771899997921,9312486787045272673,9387352362249241705,9387352361980814441,9312464753662377057,9236187362892986057]
def route (p : Nat × Nat × Nat × Nat) : Bool :=
  let (m,a,t,r) := p
  if a = 0 then (bits m).all fun i => 0 < deg m i
  else donors.contains a && CheckMap t m a && CheckMap r a m && InvMap t r
def rm0 : List (Nat × Nat × Nat × Nat) := [(4423248158396281349,9308267738095433417,0x3ce1c67de5d62ca0c26da4d2bee9e6ffedf6aea8e2efacf234c14475c554248040658450b6c964f7cd74a68860e78c70,0xaea2ca8e20c2a68248860040bee3ce9e61c6b6c34c964144efa6dacf24d2e78658c70450ffe7dedf65d6f7c75cd74554), (12198685975206201989,9308267738095433417,0x345304241200755714651610b65b24a61a20f75f34e71e303c73862c32827d77966d3692be7ba6ae3aa2ff7fb6ef3eb2,0x1c59e50c18e11849a40808a03cdbed2c9ae938cbac288aa85d5df54d1cf1594db4490cb07ddffd6d9ef979cfbc698eb8), (11846327408063505089,9384806460739304553,0x2c90c1ae98e16d94d1ef9cf1288080aa88a0698490eb8cb03cd1c5bed9e57dd5d5ffddf538c184bac9a479c594fbcdb4,0x4c3482ce3ca2441400c61c206cb68aeebeaa649608e69e285c7586de7da6545504d65d247cf78efeffae74d70cf6df2c), (10978284968369015489,9384806460739304553,0x2c9ae90c18e16d9ef94d1cf1288aa80808a0698eb8490cb03cdbed1c59e57ddffd5d5df538cbac1849a479cfbc594db4,0x545504d65d24441400c61c2074d70cf6df2c649608e69e285c7586de7da64c3482ce3ca27cf78efeffae6cb68aeebeaa), (3858567573670108165,9312486787547544673,0xb8e986f9ed96bcf9c7fdfdd7a8a882e9ac92acb8c3edbcd3b0c904f1cd14b4d945f5dd55a08800e18c10a49841e59c51,0xcfb4db8eb0cbc79459869049dff5df9ef1cfd7d55d96d14dcba49a8aa08ac38418828008dbe59e9ae18ed3c51c92c10c), (14023208706420935875,9312486787547544673,0xb0c904f1cd14a08800e18c10b4d945f5dd55a49841e59c51b8e986f9ed96a8a882e9ac92bcf9c7fdfdd7acb8c3edbcd3,0x2dbafb0d38f3259a790518713dfbff1d79f735db7d15597529aaba0928b2218a3801083039ebbe1969b631cb3c114934), (3899770457777252965,9384734613479373929,0x3c72c3386282be7ae3ba6aa27d76d3796692ff7ef3fb6eb2345241304200b65a61b24a20755651714610f75e71f34e30,0x9e31c39611419a2182920100df35d3d71551db2592d30510beb3cbb69349baa38ab28308ffb7dbf79759fba79af38718), (11326696847106272305,9456598883261626049,0xb2da2930d209f3de3971d619925821105001d35c31515411bafaab38f28bfbfebb79f69b9a78a3187083db7cb3597493,0x597db7515d351879a710592579ffbf71df3d38fbaf30db2d493cb3411c310838a300182169bebb619e3928baab209a29)]
set_option maxHeartbeats 25000000 in
theorem okrm0 : rm0.all route := by decide +kernel
def rm8 : List (Nat × Nat × Nat × Nat) := [(15178848289519428617,9308242757874104009,0x1c39e31419611829a21009205d3df3551d71592db2510d303cbbeb349b6938abaa308b287dbffb759f7979afba718f38,0x345241304200b65a61b24a20755651714610f75e71f34e303c72c3386282be7ae3ba6aa27d76d3796692ff7ef3fb6eb2), (13026129867160805897,9308242757874104009,0x1e70e31650611a60a21240205f74f35754715b64b25344303ef2eb36d2693ae2aa32c2287ff6fb77d6797be6ba73c638,0x386282304200ba6aa2b24a20796692714610fb6eb2f34e303c72c3345241be7ae3b65a617d76d3755651ff7ef3f75e71), (4369987566034396697,9384806460756077673,0x3c7be7345b657d7ff7755f75386ba6304b24796fb6714f342c3ae3241a616d3ef3651e71282aa2200a20692eb2610e30,0xd65c61545441d24c20504400f6de6974d649f2ce2870c608de7ce35c74c3da6ca2586482fefeeb7cf6cbfaeeaa78e68a), (11834551733022044297,9384806460756077673,0x2eb0e32690616fb4f36794712aa0a22280206ba4b26384303ef1e736d1657ff5f777d5753ae1a632c1247be5b673c534,0x586482da6ca2504400d24c2078e68afaeeaa70c608f2ce285c74c3de7ce3545441d65c617cf6cbfefeeb74d649f6de69), (4875676603046564297,9308242757907658441,0x3ef2eb3ae2aa36d26932c2287ff6fb7be6ba77d67973c6381e70e31a60a21650611240205f74f35b64b2575471534430,0xbaa9a2b2892038a182308100fbadb2f38d3079a592718510beb9e3b699613cb1c3349141ffbdf3f79d717db5d3759551), (4891658004552045257,9308242758611384009,0x3ef3ae2eb2aa7ff7be6fb6ba36d32c26922877d73c6796381e71a60e30a25f75b64f34b2165124061020575534471430,0xdb49a4cb08a0594184490080fbcbaceb8aa879c38c698288df59e5cf18e15d51c54d10c1ffdbedef9ae97dd3cd6d92c9), (13046015909349701897,9308242758812710601,0x1e71a61651245f75b65755340e30a20610204f34b24714303ef3ae36d32c7ff7be77d73c2eb2aa2692286fb6ba679638,0x594490184080db4cb09a48a079c69838c288fbceb8bacaa85d54d11c50c1df5cf19e58e17dd6d93cd2c9ffdef9bedae9), (4346155651507309145,9308267738096481929,0x3cbbeb1c39e338abaa1829a27dbffb5d3df379afba592db2349b69141961308b28100920759f79551d71718f38510d30,0xb65345b24304a61241a20200f75755f34714e71651e30610be73c7ba6386ae32c3aa2282ff77d7fb6796ef36d3eb2692)]
set_option maxHeartbeats 25000000 in
theorem okrm8 : rm8.all route := by decide +kernel
def rm16 : List (Nat × Nat × Nat × Nat) := [(14096348580660290953,9456598883278402241,0x9ef9ae8eb8aa1cf18e0cb08adffdbecfbcba5df59e4db49a96d92c86982814d10c049008d7dd3cc79c3855d51c459418,0xbac38caa8288bed3cdae92c9fbc79ceb8698ffd7ddef96d99a41848a00809e51c58e10c1db4594cb0490df55d5cf14d1), (11943594973929587593,9384735712991000681,0x5c77cf4c36cb58678e48268ade7fefce3eebda6faeca2eaa54574d44164950470c400608d65f6dc61e69d24f2cc20e28,0xb65345a61241be73c7ae32c3b24304a20200ba6386aa2282f75755e71651ff77d7ef36d3f34714e30610fb6796eb2692), (13551690582902352137,9240409358647704673,0x5b64b21a60a25f74f31e70e35344301240205754711650617be6ba3ae2aa7ff6fb3ef2eb73c63832c22877d67936d269,0x59e18e51c10cdbe9aed3c92c49a08a418008cba8aac388285df1cf55d14ddff9efd7d96d4db0cb459049cfb8ebc79869), (13026129866087064137,9240409358681257057,0x5b64b25344301a60a21240205f74f35754711e70e31650617be6ba73c6383ae2aa32c2287ff6fb77d6793ef2eb36d269,0x39e29a31c218bbeabab3ca381960921140109b68b29348303df2db35d259bffafbb7da791d70d31550519f78f3975871), (3873142244670588329,9312486787548593185,0xbaabeb38a3cb9a29e31821c3fbaffb79a7dbdb2df35925d3b28b69308349920961100141f38f79718759d30d71510551,0xb6f34fb2e30e967147926106f7f75ff3e71ed77557d36516a6b24ba2a20a863043822002e7b65be3a61ac73453c32412), (6025900112008848329,9312486787548593185,0xbafaab38f28b9a78a3187083fbfebb79f69bdb7cb3597493b2da2930d209925821105001f3de3971d619d35c31515411,0xbaf38fb2d30d9a7187925105fbf79ff3d71ddb7597d35515aab28ba292098a3083821001ebb69be39619cb3493c31411), (14499974248376049297,0,0,0), (10634140637880529345,9387389771899997921,0x4c36cb44164948268a400608ce3eebc61e69ca2eaac20e285c77cf54574d58678e50470cde7fefd65f6dda6faed24f2c, 0x345241b65a613c72c3be7ae3304200b24a20386282ba6aa2755651f75e717d76d3ff7ef3714610f34e30796692fb6eb2)]
set_option maxHeartbeats 25000000 in
theorem okrm16 : rm16.all route := by decide +kernel
def rm24 : List (Nat × Nat × Nat × Nat) := [(1410838969769931201,9387389771899997921,0x8c39c7882986841945800904cd3dd7c92d96c51d55c10d14acbbcfa8ab8ea49b4da08b0cedbfdfe9af9ee59f5de18f1c, 0x3491413cb1c3b69961beb9e37595517db5d3f79d71ffbdf330810038a182b28920baa9a271851079a592f38d30fbadb2), (3373588138959741257,9384806460739304553,0x3c77d7be7ff72c36d3ae3ef3386796ba6fb6282692aa2eb2345755b65f75241651a61e71304714b24f34200610a20e30,0xe69649c61441e28608c20400eeb6cbce34c3eaa68aca2482f6d74dd65545f2c70cd24504fef7cfde75c7fae78eda6586), (15139593525410163017,9308267738095433417,0x1c35d31415519e3df3961d711825921005109a2db2920d303cb7db349759bebffbb69f7938a79a308718baafbab28f38,0x545441504400d65c61d24c205c74c3586482de7ce3da6ca274d64970c608f6de69f2ce287cf6cb78e68afefeebfaeeaa), (15072036438102078601,9384734613479373929,0x2c3ae36d3ef3241a61651e71282aa2692eb2200a20610e303c7be77d7ff7345b65755f75386ba6796fb6304b24714f34,0x649441e69c61608400e28c2074d545f6dd6570c504f2cd246cb4c3eebce368a482eaaca27cf5c7fefde778e586faeda6), (15169025733155152201,9384734613479373929,0x8c3acb841a49cd3edbc51e59882a8a800a08c92e9ac10e189c7bcf945b4ddd7fdfd55f5d986b8e904b0cd96f9ed14f1c, 0x545441d65c615c74c3de7ce374d649f6de697cf6cbfefeeb504400d24c20586482da6ca270c608f2ce2878e68afaeeaa), (3276475698604353161,9384806460756077673,0x5c77cf4c36cbde7fefce3eeb58678e48268ada6faeca2eaa54574d441649d65f6dc61e6950470c400608d24f2cc20e28,0xd65545c61441de75c7ce34c3d24504c20400da6586ca2482f6d74de69649fef7cfeeb6cbf2c70ce28608fae78eeaa68a), (3274232694883690121,9308267738096481929,0x6cb7cf64974deebfefe69f6d68a78e60870ceaafaee28f2c4c35c7441545ce3de7c61d65482586400504ca2da6c20d24,0xd65c61de7ce35454415c74c3d24c20da6ca2504400586482f6de69fefeeb74d6497cf6cbf2ce28faeeaa70c60878e68a), (15072036438102075017,9456598883261626049,0xaa2eb2ae3ef3a20e30a61e712826922c36d3200610241651ba6fb6be7ff7b24f34b65f753867963c77d7304714345755,0x65d455e7dc7561c414e3cc346df4d7effcf769e496ebecb624d045a6d86520c004a2c8242cf0c7aef8e728e086aae8a6)]
set_option maxHeartbeats 25000000 in
theorem okrm24 : rm24.all route := by decide +kernel
def rm32 : List (Nat × Nat × Nat × Nat) := [(970773426879014537,9384735712991000681,0x9c7bcf945b4ddd7fdfd55f5d986b8e904b0cd96f9ed14f1c8c3acb841a49cd3edbc51e59882a8a800a08c92e9ac10e18,0xd65c61545441de7ce35c74c3f6de6974d649fefeeb7cf6cbd24c20504400da6ca2586482f2ce2870c608faeeaa78e68a), (1067465922512068937,9312486787547544673,0xbaafbabebffbb28f38b69f7938a79a3cb7db3087183497599a2db29e3df3920d30961d711825921c35d3100510141551,0xe7dc75e3cc3465d45561c414effcf7ebecb66df4d769e496a6d865a2c82424d04520c004aef8e7aae8a62cf0c728e086), (1067747328769270121,9456598883278402241,0xba6fb6be7ff7b24f34b65f753867963c77d7304714345755aa2eb2ae3ef3a20e30a61e712826922c36d3200610241651,0xe7dc7565d455e3cc3461c414effcf76df4d7ebecb669e496a6d86524d045a2c82420c004aef8e72cf0c7aae8a628e086), (15169010339992330601,9456598883278402241,0xca2eaac20e28ce3eebc61e6948268a4006084c36cb441649da6faed24f2cde7fefd65f6d58678e50470c5c77cf54574d, 0x55d459d7dc795df4dbdffcfb51c418d3cc3859e49adbecba14d04996d8691cf0cb9ef8eb10c00892c82818e08a9ae8aa), (15169010339991808361,9312486787548593185,0xca2da6c20d24ce3de7c61d654825864005044c35c7441545eaafaee28f2ceebfefe69f6d68a78e60870c6cb7cf64974d, 0x55d4595df4dbd7dc79dffcfb51c41859e49ad3cc38dbecba14d0491cf0cb96d8699ef8eb10c00818e08a92c8289ae8aa), (1414812365078430601,9312486787045272673,0x30e20a71e61ab2ea2af3ee3a106002516412926822d36c3234f24b75f65bb6fa6bf7fe7b147043557453967863d77c73,0x4b24f34304710a20e30200615b65f75345751a61e71241656ba6fb6386792aa2eb2282697be7ff73c77d3ae3ef32c36d), (4333967426616598889,9312486787045272673,0x9e39a2bebbaa1c31823cb38adf3db2ffbfba5d35927db79a961920b69b28141100349308d71d30f79f38551510759718,0xae92c9aa8288bed3cdbac38cef96d9eb8698ffd7ddfbc79c8e10c18a00809e51c59a4184cf14d1cb0490df55d5db4594), (11902100572394829929,9312486787045272673,0x8a39a7aabbaf08318728b38fcb3db7ebbfbf49359769b79f821925a29b2d00110520930dc31d35e39f3d41151561971d, 0xa29209aab28bb2d30dbaf38fe39619ebb69bf3d71dfbf79f8210018a30839251059a7187c31411cb3493d35515db7597)]
set_option maxHeartbeats 25000000 in
theorem okrm32 : rm32.all route := by decide +kernel
def rm40 : List (Nat × Nat × Nat × Nat) := [(8938133803418096150,9308242758812710601,0x759349551141f79b69d71961718308510100f38b28d309207db3cb5d31c3ffbbebdf39e379a38a592182fbabaadb29a2,0x5c7de7586da64c3ce3482ca2545d65504d24441c61400c207cffef78efae6cbeeb68aeaa74df6d70cf2c649e69608e28), (8938133801274757654,9387352362249241705,0xcd38c3c51841edbacbe59a49c92882c10800e9aa8ae18a08dd79c7d55945fdfbcff5db4dd96986d14904f9eb8ef1cb0c, 0x5c74c3de7ce37cf6cbfefeeb545441d65c6174d649f6de69586482da6ca278e68afaeeaa504400d24c2070c608f2ce28), (8938133801270612630,9308242758611384009,0xeb8aa8cb08a0ef9ae9cf18e16982884900806d92c94d10c1fbcbacdb49a4ffdbeddf59e579c38c5941847dd3cd5d51c5,0x5df59edffdbe4db49acfbcba55d51cd7dd3c459418c79c381cf18e9ef9ae0cb08a8eb8aa14d10c96d92c049008869828), (2568407033549825302,9384735712991000681,0xe3ca2cebeaaee7da6deffaef61c20c69e28e65d24d6df2cfc34824cb68a6c75865cf78e74140044960864550454d70c7,0xcbadbecfbdff49a59e4db5dfc38d3cc79d7d41851c45955d8aa9ae8eb9ef08a18e0cb1cf82892c86996d00810c04914d), (16220107777690212502,9384734613479373929,0xc34cb68248a6414496004086c75cf78658e74554d70450c7e3cebea2caae61c69e20c28ee7deffa6daef65d6df24d2cf, 0x31c39e35d3dfb3cbbeb7dbff21829a2592dba38abaa79afb1141961551d79349b69759f70100920510d38308b28718f3), (7795978476523295766,9308242757874104009,0x74d545649441f6dd65e69c6170c504608400f2cd24e28c207cf5c76cb4c3fefde7eebce378e58668a482faeda6eaaca2,0x5c7de74c3ce3545d65441c61586da6482ca2504d24400c207cffef6cbeeb74df6d649e6978efae68aeaa70cf2c608e28), (7845604931684451478,9387352361980814441,0xcd3c92c51c108c3882841800dd7d96d55d149c7986945904edbe9ae59e18acba8aa49a08fdff9ef5df1cbcfb8eb4db0c, 0x3cd2c97dd6d9bedae9ffdef91c50c15d54d19e58e1df5cf138c28879c698bacaa8fbceb81840805944909a48a0db4cb0), (11030025318468505630,9240409358681257057,0x7d77966d36923c73862c3282ff7fb6ef3eb2be7ba6ae3aa2755714651610345304241200f75f34e71e30b65b24a61a20,0xbed3cdae92c9bac38caa82889e51c58e10c19a41848a0080ffd7ddef96d9fbc79ceb8698df55d5cf14d1db4594cb0490)]
set_option maxHeartbeats 25000000 in
theorem okrm40 : rm40.all route := by decide +kernel
def rm48 : List (Nat × Nat × Nat × Nat) := [(7845604933831394710,9387352362249241705,0x79a59271851038a182308100fbadb2f38d30baa9a2b289207db5d37595513cb1c3349141ffbdf3f79d71beb9e3b69961,0x3ef2eb3ae2aa36d26932c2281e70e31a60a21650611240207ff6fb7be6ba77d67973c6385f74f35b64b2575471534430), (3550641119801991817,9312486787548593185,0x1cf14d18e10c0cb04908a0089ef96d9ae92c8eb8698aa8285df55d59e51c4db45949a418dffd7ddbed3ccfbc79cbac38,0x38a3081821003cb3491c3141baab289a2920bebb699e396179a7185925107db7595d3551fbaf38db2d30ffbf79df3d71), (3274232694615466649,9456598883278402241,0x7597db5515d371879a510592f79ffbd71df3f38fbad30db23493cb1411c330838a100182b69beb9619e3b28baa9209a2,0xb65be7b24ba6a61ae3a20aa23453c73043862412c3200282f75ff7f34fb6e71ef3e30eb27557d77147966516d3610692), (12125494810197910169,9456598883278402241,0x34f24b30e20a147043106002b6fa6bb2ea2a96786392682275f65b71e61a557453516412f7fe7bf3ee3ad77c73d36c32,0x38a3cb3083491821c3100141baabebb28b699a29e392096179a7db7187595925d3510551fbaffbf38f79db2df3d30d71), (3550641118728251017,9308267738096481929,0x9ae92c18e10c8aa82808a0089ef96d1cf14d8eb8690cb049dbed3c59e51ccbac3849a418dffd7d5df55dcfbc794db459,0x39e31c1961143df35d1d7155bbeb3c9b6934bffb7d9f797529a2180920102db2590d3051abaa388b2830afba798f3871), (12125494809124169369,9384806460756077673,0xaaea2c28e20c8a6824086004aefa6d2cf24d8e78650c7045ebee3c69e61ccb6c34496414effe7d6df65dcf7c754d7455,0x39e31c3df35d1961141d7155bbeb3cbffb7d9b69349f797529a2182db2590920100d3051abaa38afba798b28308f3871), (11265230729113586761,9312464753662377057,0xcb6c344964148a6824086004ebee3c69e61caaea2c28e20ccf7c754d74558e78650c7045effe7d6df65daefa6d2cf24d, 0x3ae32c3ef36d7be73c7ff77d1a61241e71655b65345f75752aa2282eb2696ba6386fb6790a20200e30614b24304f3471), (4170698575302263713,9236187362892986057,0xacba49bcfb4da8aa08b8eb0cedbe59fdff5de9ae18f9ef1c8c38419c7945882800986904cd3c51dd7d55c92c10d96d14,0xae3a61be7b652c32413c7345ef3e71ff7f756d36517d7755aa2a20ba6b24282200386304eb2e30fb6f34692610796714)]
set_option maxHeartbeats 25000000 in
theorem okrm48 : rm48.all route := by decide +kernel
def rm56 : List (Nat × Nat × Nat × Nat) := [(4957123991471177827,9312464753662377057,0xeaafae68a78ee28f2c60870ceebfef6cb7cfe69f6d64974dca2da6482586c20d24400504ce3de74c35c7c61d65441545,0xb7d975bff9f735d1553df1d7b3c934bbe9b631c11439e196a79871afb8f32590512db0d3a38830aba8b221801029a092), (10648396295220316897,9312486787045272673,0xc92d96c10d14cd3dd7c51d558829868009048c39c7841945e9af9ee18f1cedbfdfe59f5da8ab8ea08b0cacbbcfa49b4d, 0x55d4595df4dbd7dc79dffcfb14d0491cf0cb96d8699ef8eb51c41859e49ad3cc38dbecba10c00818e08a92c8289ae8aa), (4882269927063859267,9312486787045272673,0xe9af9eedbfdfe18f1ce59f5da8ab8eacbbcfa08b0ca49b4dc92d96cd3dd7c10d14c51d558829868c39c7800904841945,0xe7dc75effcf765d4556df4d7a6d865aef8e724d0452cf0c7e3cc34ebecb661c41469e496a2c824aae8a620c00428e086), (7220643589766978582,9236187362892986057,0x74d545649441f6dd65e69c6170c504608400f2cd24e28c207cf5c76cb4c3fefde7eebce378e58668a482faeda6eaaca2,0x5c7de74c3ce3545d65441c61586da6482ca2504d24400c207cffef6cbeeb74df6d649e6978efae68aeaa70cf2c608e28), (3790523003945963542,9240409358647704673,0x967926b6fb2e14710634f30ed77d36f7ff3e55751675f71e863822a6ba2a04300224b20ac73c32e7be3a45341265b61a, 0xaa8ae92882c9bacbed38c3cdeb8ef96986d9fbcffd79c7dd8a08e10800c19a49e51841c5cb0cf14904d1db4df55945d5), (3790523003950076182,9387352361980814441,0x9a78a3bafaab18708338f28bdb7cb3fbfebb59749379f69b925821b2da2910500130d209d35c31f3de3951541171d619,0xaab28ba29209baf38fb2d30debb69be39619fbf79ff3d71d8a30838210019a7187925105cb3493c31411db7597d35515), (2856637409949000982,9312486787548593185,0x55d51c5df59ed7dd3cdffdbe14d10c1cf18e96d92c9ef9ae4594184db49ac79c38cfbcba0490080cb08a8698288eb8aa, 0xcb0db4490594cf1df54d15d58a09a40801848e19e50c11c5eb8fbc69879cef9ffd6d97ddaa8bac28838cae9bed2c93cd), (14436892332574167190,9456598883278402241,0x4554144d7496c75c34cf7cb60450040c70868658248e78a665d61c6df69ee7de3ceffebe24d20c2cf28ea6da2caefaae, 0x4905944d15d5cb0db4cf1df50801840c11c58a09a48e19e569879c6d97ddeb8fbcef9ffd28838c2c93cdaa8bacae9bed)]
set_option maxHeartbeats 25000000 in
theorem okrm56 : rm56.all route := by decide +kernel
def rm64 : List (Nat × Nat × Nat × Nat) := [(14638194220072609174,9308242757907658441,0xc32822e3aa2a41200261a20ac73863e7ba6b45304365b24bd36926f3eb2e51610671e30ed77967f7fb6f55714775f34f, 0x29a2dbabaafb39e3dfbbebff218259a38a7931c35db3cb7d0920d38b28f31961d79b69f7010051830871114155934975), (2568688508773999894,9308267738096481929,0xd3c51cdbe59ed7d55ddff5df92c10c9ae18e96d14d9ef1cfc38418cba49ac79459cfb4db8280088aa08a8690498eb0cb, 0xcbadbe49a59ecfbdff4db5df8aa9ae08a18e8eb9ef0cb1cfc38d3c41851cc79d7d45955d82892c00810c86996d04914d), (14436892332507123862,9384806460756077673,0xc32412d36516c73453d77557822002926106863043967147e3a61af3e71ee7b65bf7f75fa2a20ab2e30ea6b24bb6f34f, 0x49a4db59e5dfcbacfbdbedff08a0cb18e1cf8aa8eb9ae9ef41845951c55dc38c79d3cd7d00804910c14d82886992c96d), (4369785311745680662,9312486787045272673,0x55751675f71ed77d36f7ff3e14710634f30e967926b6fb2e45341265b61ac73c32e7be3a04300224b20a863822a6ba2a, 0xcb0cf14904d1db4df55945d58a08e10800c19a49e51841c5eb8ef96986d9fbcffd79c7ddaa8ae92882c9bacbed38c3cd), (7220643589762784406,9312464753662377057,0x75c554658450f7cd74e78c7034c144248040b6c964a688607de5d66da4d2ffedf6efacf23ce1c62ca0c2bee9e6aea8e2,0x5d6df64d2cf2554d74450c701c69e60c28e21449640408607deffe6daefa75cf7c658e783cebee2caaea34cb6c248a68), (5952846759750480918,9312464753662377057,0x9649e6b6cbee1441c634c3ced74df6f7cffe5545d675c7de8608e2a68aea0400c22482cac70cf2e78efa4504d26586da, 0xa68aea2482cab6cbee34c3cee78efa6586daf7cffe75c7de8608e20400c29649e61441c6c70cf24504d2d74df65545d6), (16292130187655944342,9312486787547544673,0x45365b41261a04324b00220ac73e7bc32e3a863a6b822a2a55775f51671e14734f10630ed77f7fd36f3e967b6f926b2e, 0x308349b28b6938a3cbbaabeb1001419209611821c39a29e3718759f38f7979a7dbfbaffb510551d30d715925d3db2df3), (16148050183920720022,9456598883261626049,0x4554d74144960450c7004086c75cf7c34cb68658e78248a665d6df61c69e24d2cf20c28ee7deffe3cebea6daefa2caae, 0x30838a3493cbb28baab69beb1001821411c39209a29619e371879a7597dbf38fbaf79ffb5105925515d3d30db2d71df3)]
set_option maxHeartbeats 25000000 in
theorem okrm64 : rm64.all route := by decide +kernel
def rm72 : List (Nat × Nat × Nat × Nat) := [(5808732671186252822,9236187362892986057,0xd24da6f2cfae50458670c78ed65de7f6dfef5455c774d7cfc20ca2e28eaa40048260868ac61ce3e69eeb4414c36496cb, 0xa79afb2592dbb7dbff35d3dfa38aba21829ab3cbbe31c39e8718f30510d39759f71551d78308b20100929349b6114196), (16439855072102958742,9308267738095433417,0xc38cba41849ac79cfb4594db8288aa00808a8698eb0490cbd3cdbe51c59ed7ddff55d5df92c9ae10c18e96d9ef14d1cf, 0x51c59ed3cdbe55d5dfd7ddff10c18e92c9ae14d1cf96d9ef41849ac38cba4594dbc79cfb00808a8288aa0490cb8698eb), (407181689641059862,9308267738095433417,0xd36f3e51671e926b2e10630ed77f7f55775f967b6f14734fc32e3a41261a822a2a00220ac73e7b45365b863a6b04324b, 0xb3cb7d31c35dbbebff39e3df9349751141559b69f71961d7a38a79218259abaafb29a2db8308710100518b28f30920d3), (16169639094460728982,9384806460739304553,0xc32d36412516c73d77453557822926002106863967043147e3af3e61a71ee7bf7f65b75fa2ab2e20a30ea6bb6f24b34f, 0x51c55d59e5dfd3cd7ddbedff10c14d18e1cf92c96d9ae9ef41845949a4dbc38c79cbacfb00804908a0cb8288698aa8eb), (9486219184137970006,9308242758611384009,0x7db3cb5d31c3ffbbebdf39e379a38a592182fbabaadb29a2759349551141f79b69d71961718308510100f38b28d30920,0xde75c7da6586ce34c3ca2482d65545d24504c61441c20400fef7cffae78eeeb6cbeaa68af6d74df2c70ce69649e28608), (14071102406283305558,9308242757907658441,0x7db5d33cb1c379a59238a182ffbdf3beb9e3fbadb2baa9a2759551349141718510308100f79d71b69961f38d30b28920,0xbe73c7ba6386b65345b24304ae32c3aa2282a61241a20200ff77d7fb6796f75755f34714ef36d3eb2692e71651e30610), (16503760062687647894,9240409358681257057,0x8698eb8288aa0490cb00808ac79cfbc38cba4594db41849a96d9ef92c9ae14d1cf10c18ed7ddffd3cdbe55d5df51c59e, 0x30838ab28baa3493cbb69beb71879af38fba7597dbf79ffb1001829209a21411c39619e3510592d30db25515d3d71df3), (2784582014949599318,9387352362249241705,0x9ae8aa9ef8ebdbecbadffcfb18e08a1cf0cb59e49a5df4db92c82896d869d3cc38d7dc7910c00814d04951c41855d459,0xcb6496c34414cf74d7c75455ebe69ee3c61ceff6dfe7d65d8a60868240048e70c7865045aae28ea2c20caef2cfa6d24d)]
set_option maxHeartbeats 25000000 in
theorem okrm72 : rm72.all route := by decide +kernel
def rm80 : List (Nat × Nat × Nat × Nat) := [(3218141164771643798,9240409358647704673,0x759551718510349141308100f79d71f38d30b69961b289207db5d379a5923cb1c338a182ffbdf3fbadb2beb9e3baa9a2,0x3cbbeb38abaa349b69308b281c39e31829a21419611009207dbffb79afba759f79718f385d3df3592db2551d71510d30), (2496633113775055190,9308242757874104009,0xd3c92cdbe9aed7d96ddff9ef51c10c59e18e55d14d5df1cfc38828cba8aac79869cfb8eb41800849a08a4590494db0cb, 0xcbadbe49a59ecfbdff4db5dfc38d3c41851cc79d7d45955d8aa9ae08a18e8eb9ef0cb1cf82892c00810c86996d04914d), (8937993063782273686,9308242758812710601,0xeb8aa8cb08a0ef9ae9cf18e16982884900806d92c94d10c1fbcbacdb49a4ffdbeddf59e579c38c5941847dd3cd5d51c5,0x5df59edffdbe4db49acfbcba55d51cd7dd3c459418c79c381cf18e9ef9ae0cb08a8eb8aa14d10c96d92c049008869828), (4082805904947712406,9387352361980814441,0x79c69859449038c288184080fbceb8db4cb0bacaa89a48a07dd6d95d54d13cd2c91c50c1ffdef9df5cf1bedae99e58e1,0x3ef3ae36d32c2eb2aa2692281e71a61651240e30a20610207ff7be77d73c6fb6ba6796385f75b65755344f34b2471430), (425213074611447497,9387352361980814441,0x5d5df51c59e57ddffd3cdbed594db41849a479cfbc38cbac4d1cf10c18e16d9ef92c9ae9490cb00808a0698eb8288aa8,0xd65d24545504f6df2c74d70cc61c20441400e69e28649608de7da65c7586feffae7cf78ece3ca24c3482eebeaa6cb68a), (15719257773089350217,9387352362249241705,0x4d1cf10c18e1490cb00808a05d5df51c59e5594db41849a46d9ef92c9ae9698eb8288aa87ddffd3cdbed79cfbc38cbac, 0x345304755714b65b24f75f34241200651610a61a20e71e303c73867d7796be7ba6ff7fb62c32826d3692ae3aa2ef3eb2)]
set_option maxHeartbeats 25000000 in
theorem okrm80 : rm80.all route := by decide +kernel
def mapped := rm0 ++ rm8 ++ rm16 ++ rm24 ++ rm32 ++ rm40 ++ rm48 ++ rm56 ++ rm64 ++ rm72 ++ rm80
theorem mergeR {a b : List (Nat × Nat × Nat × Nat)} (x : a.all route) (y : b.all route) :
    (a ++ b).all route := by rw [List.all_append,x,y]; rfl
theorem routeAll : mapped.all route := (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR okrm0 okrm8) okrm16) okrm24) okrm32) okrm40) okrm48) okrm56) okrm64) okrm72) okrm80)
set_option maxRecDepth 5000 in
theorem routeEq : mapped.map Prod.fst = [4423248158396281349,12198685975206201989,11846327408063505089,10978284968369015489,3858567573670108165,14023208706420935875,3899770457777252965,11326696847106272305,15178848289519428617,13026129867160805897,4369987566034396697,11834551733022044297,4875676603046564297,4891658004552045257,13046015909349701897,4346155651507309145,14096348580660290953,11943594973929587593,13551690582902352137,13026129866087064137,3873142244670588329,6025900112008848329,14499974248376049297,10634140637880529345,1410838969769931201,3373588138959741257,15139593525410163017,15072036438102078601,15169025733155152201,3276475698604353161,3274232694883690121,15072036438102075017,970773426879014537,1067465922512068937,1067747328769270121,15169010339992330601,15169010339991808361,1414812365078430601,4333967426616598889,11902100572394829929,8938133803418096150,8938133801274757654,8938133801270612630,2568407033549825302,16220107777690212502,7795978476523295766,7845604931684451478,11030025318468505630,7845604933831394710,3550641119801991817,3274232694615466649,12125494810197910169,3550641118728251017,12125494809124169369,11265230729113586761,4170698575302263713,4957123991471177827,10648396295220316897,4882269927063859267,7220643589766978582,3790523003945963542,3790523003950076182,2856637409949000982,14436892332574167190,14638194220072609174,2568688508773999894,14436892332507123862,4369785311745680662,7220643589762784406,5952846759750480918,16292130187655944342,16148050183920720022,5808732671186252822,16439855072102958742,407181689641059862,16169639094460728982,9486219184137970006,14071102406283305558,16503760062687647894,2784582014949599318,3218141164771643798,2496633113775055190,8937993063782273686,4082805904947712406,425213074611447497,15719257773089350217] := by decide +kernel
theorem toDonor (m : Nat) (h : saved m) (iso : ∃ i ∈ bits m, deg m i = 0) :
    ∃ a ∈ donors, ∃ f, Move f m a := by
  unfold saved at h
  rw [←routeEq] at h
  obtain ⟨⟨b,a,t,r⟩,u,rfl⟩ := List.mem_map.mp h
  have p := List.all_eq_true.mp routeAll _ u
  unfold route at p
  dsimp only at p
  split at p
  · obtain ⟨i,hi,eq⟩ := iso
    have t := of_decide_eq_true (List.all_eq_true.mp p i hi)
    change deg b i = 0 at eq
    omega
  · simp only [Bool.and_eq_true] at p
    exact ⟨a,List.contains_iff_mem.mp p.1.1.1,_,moveOf p.1.1.2 p.1.2 p.2⟩
end Cert26.I

namespace Q6TwoAxis.Pair26.Solo
def ValidRows (rows : List (Nat × Nat)) : Prop :=
  let adj := fun i : Nat => [i ^^^ 1,i ^^^ 2,i ^^^ 4,i ^^^ 8,i ^^^ 16,i ^^^ 32]
  ∀ p ∈ (rows : List (Nat × Nat)),
    let S := 4294967295 ^^^ (p.1 ||| p.2)
    let U := 4294967295 ^^^ p.2
    p.1 < 2^32 ∧ p.2 < 2^32 ∧ p.1 &&& p.2 = 0 ∧ ∃ i, S.testBit i = true ∧
    ∀ (w : Fin 27 → Nat) (v : Nat → Bool), Function.Injective w →
      (∀ j, w j < 64) → (∀ n, v n = true ↔ ∃ j, w j = n) →
      (∀ a b, w b ∈ adj (w a) ↔ (a.val+1=b.val ∧ a.val ≠ 25) ∨ (b.val+1=a.val ∧ b.val ≠ 25)) →
      (∀ j, j < 32 → S.testBit j →
        (v j = true ∧ v (j+32) = false) ∨ (v (j+32) = true ∧ v j = false)) →
      (∀ j, (p.1 ||| (p.1 <<< 32)).testBit j → v j) →
      (∀ j, v j → (U ||| (U <<< 32)).testBit j) →
      v i → v (i+32) = false →
      ∃ m ∈ ([4423248158396281349,12198685975206201989,11846327408063505089,10978284968369015489,3858567573670108165,14023208706420935875,3899770457777252965,11326696847106272305,15178848289519428617,13026129867160805897,4369987566034396697,11834551733022044297,4875676603046564297,4891658004552045257,13046015909349701897,4346155651507309145,14096348580660290953,11943594973929587593,13551690582902352137,13026129866087064137,3873142244670588329,6025900112008848329,14499974248376049297,10634140637880529345,1410838969769931201,3373588138959741257,15139593525410163017,15072036438102078601,15169025733155152201,3276475698604353161,3274232694883690121,15072036438102075017,970773426879014537,1067465922512068937,1067747328769270121,15169010339992330601,15169010339991808361,1414812365078430601,4333967426616598889,11902100572394829929,8938133803418096150,8938133801274757654,8938133801270612630,2568407033549825302,16220107777690212502,7795978476523295766,7845604931684451478,11030025318468505630,7845604933831394710,3550641119801991817,3274232694615466649,12125494810197910169,3550641118728251017,12125494809124169369,11265230729113586761,4170698575302263713,4957123991471177827,10648396295220316897,4882269927063859267,7220643589766978582,3790523003945963542,3790523003950076182,2856637409949000982,14436892332574167190,14638194220072609174,2568688508773999894,14436892332507123862,4369785311745680662,7220643589762784406,5952846759750480918,16292130187655944342,16148050183920720022,5808732671186252822,16439855072102958742,407181689641059862,16169639094460728982,9486219184137970006,14071102406283305558,16503760062687647894,2784582014949599318,3218141164771643798,2496633113775055190,8937993063782273686,4082805904947712406,425213074611447497,15719257773089350217] : List Nat), (∀ j, m.testBit j → v j) ∧ ∀ j, v j → m.testBit j
end Q6TwoAxis.Pair26.Solo
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
set_option maxHeartbeats 1500000 in
theorem reject (rows : List (Nat × Nat)) (valid : ValidRows rows) (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
    (D H : Nat) (lab : (D,H) ∈ rows) (G : N ≃ W)
    (hG : ∀ i j, near i j = true ↔ edge (G i) (G j))
    (hm : ∀ i, occupancy D H i = mass x (G i)) : ∃ r, Cert26.I.Supported (present (physical x G r)) := by
  obtain ⟨d,h,dis,i,hit,yes⟩ := valid (D,H) lab
  let S := (2^32-1) ^^^ (D ||| H)
  let U := (2^32-1) ^^^ H
  change S.testBit i = true at hit
  have short : i < 32 := by
    by_contra! e
    unfold S at hit
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_or,bitBound _ _ d e,bitBound _ _ h e] at hit
    simp [Nat.not_lt.mpr e] at hit
  have mono (a : N) (ha : S.testBit a.val) : mass x (G a) = 1 := by
    rw [←hm,occupancy]
    simp only [S,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one,decide_eq_true a.isLt] at ha
    cases da : D.testBit a.val <;> cases dh : H.testBit a.val <;> simp [da,dh] at ha ⊢
  have m := mono ⟨i,short⟩ hit
  have occ1 : occ x (G ⟨i,short⟩) = 1 := by have := columnTypes u x hx (G ⟨i,short⟩); omega
  unfold occ at occ1
  split at occ1
  case isFalse => simp at occ1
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
        have t : occupancy D H a = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0) :=
          (hm a).trans (both a)
        rw [occupancy,if_pos da] at t
        cases ca : v a.val <;> cases cb : v (a.val+32) <;> simp [ca,cb] at t ⊢
      · have alive (a : N) (hv : v a.val = true ∨ v (a.val+32) = true) : U.testBit a.val := by
          have t : occupancy D H a = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0) :=
            (hm a).trans (both a)
          have no := congrArg (fun z : Nat => z.testBit a.val) dis
          simp only [Nat.testBit_and,Nat.zero_testBit] at no
          simp only [U,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true a.isLt]
          unfold occupancy at t
          cases da : D.testBit a.val <;> cases dh : H.testBit a.val <;> simp [da,dh] at no t ⊢
          rcases hv with hv|hv <;> rw [if_pos hv] at t <;> split_ifs at t <;> omega
        intro z hz
        rw [Nat.testBit_or,Nat.testBit_shiftLeft]
        by_cases l : z < 32
        · exact Bool.or_eq_true_iff.mpr (.inl (alive ⟨z,l⟩ (.inl hz)))
        have b := g.bd z hz
        refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),alive ⟨z-32,by omega⟩ (.inr ?_)⟩))
        simpa [Nat.sub_add_cancel (Nat.le_of_not_gt l)] using hz
    exact ⟨r,yes _ _ g.inj g.bound g.occurs (by subst u; exact g.link) one fit.1 fit.2 ha hb⟩
end Q6TwoAxis.Pair26.Solo
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
open Cert26.I
open Cert26 (bits deg adj)
theorem isolated (z : X) (hz : ordered 25 z) (f : Word → Nat) (hf : Iso f)
    (m : Nat) (occ : ∀ i, m.testBit i = true ↔ ∃ j, f (z j) = i) :
    ∃ i ∈ Cert26.bits m, deg m i = 0 := by
  refine ⟨f (z 26),List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),(occ _).mpr ⟨26,rfl⟩⟩,?_⟩
  unfold Cert26.deg
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨e,p⟩ := List.mem_filter.mp hy
  obtain ⟨j,rfl⟩ := (occ _).mp p
  have step := (hz.2 _ _).mp ((hf.link _ _).mp e)
  unfold Pair26.seq at step
  omega

end Q6TwoAxis.Pair26.Solo
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
open Cert26 Cert26.I
def targets : List (Nat × Nat) := [(9236187362892986057,422212465065985), (9240409358647704673,140737505132545), (9240409358681257057,140737488356353), (9308242757874104009,140737488356353), (9308242757907658441,140737488355841), (9308242758611384009,140737488359425), (9308242758812710601,140737488356353), (9308267738095433417,2098177), (9308267738096481929,1153), (9312464753662377057,140746078289921), (9312486787045272673,17592186175489), (9312486787547544673,4503599627371521), (9312486787548593185,274877907969), (9384734613479373929,9223374235878031361), (9384735712991000681,9223372036854777857), (9384806460739304553,33554497), (9384806460756077673,8257), (9387352361980814441,140737505132545), (9387352362249241705,140737488355361), (9387389771899997921,8590458881), (9456598883261626049,72057594037928001), (9456598883278402241,4398046511169)]
def maskOK (h m : Nat) :=
  m < 2^64 ∧ (Cert26.bits m).length = 3 ∧ (Cert26.bits h).length = 27 ∧
    ∀ i : Fin 64, h.testBit i.val → deg h i.val ≤ 1 → m.testBit i.val
instance (h m : Nat) : Decidable (maskOK h m) := by unfold maskOK; infer_instance
set_option maxHeartbeats 80000000 in
theorem members : donors.all (fun h => targets.any (fun x => x.1 == h && decide (maskOK h x.2))) := by decide +kernel
theorem pinMap (z : X) (hz : ordered 25 z)
    (cl : ∃ a ∈ donors, ∃ f, Iso f ∧ ∀ b, a.testBit (f b) = true ↔ ∃ i, z i = b) :
    ∃ host m, (host,m) ∈ targets ∧ ∃ f, Iso f ∧
      (∀ a, host.testBit (f a) = true ↔ ∃ i, z i = a) ∧
      ∀ i, m.testBit i = true ↔ i=f (z 26) ∨ i=f (z 0) ∨ i=f (z 25) := by
  obtain ⟨host,h,f,hf,hm⟩ := cl
  obtain ⟨⟨x,m⟩,mem,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp members _ h)
  change (x == host && decide (maskOK host m)) = true at ok
  obtain ⟨r,proof⟩ := Bool.and_eq_true_iff.mp ok
  have eq : x = host := beq_iff_eq.mp r
  subst x
  obtain ⟨mb,len,hn,good⟩ := of_decide_eq_true proof
  refine ⟨host,m,mem,f,hf,hm,?_⟩
  let w := f ∘ z
  have hit (i) : host.testBit (w i) := (hm _).mpr ⟨i,rfl⟩
  have cover (a) (ha : host.testBit a) : ∃ i, w i = a := by
    have nd := (List.nodup_finRange 27).map (hf.inj.comp hz.1)
    have sub : (List.finRange 27).map w ⊆ Cert26.bits host := by
      intro x h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),hit i⟩
    have eq : ((List.finRange 27).map w).length = (Cert26.bits host).length := by rw [List.length_map,List.length_finRange,hn]
    have all : ∀ h ∈ donors, h < 2^64 := by
      simp [donors]
    have bd : a < 64 := by
      by_contra! l
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (all _ h) (Nat.pow_le_pow_right (by decide) l))] at ha
      contradiction
    have h : a ∈ Cert26.bits host := List.mem_filter.mpr ⟨List.mem_range.mpr bd,ha⟩
    by_contra no
    have no' : a ∉ (List.finRange 27).map w := fun e => no (by simpa using e)
    have n : (a :: (List.finRange 27).map w).Nodup := List.nodup_cons.mpr ⟨no',nd⟩
    have big := n.length_le_of_subset (show a :: (List.finRange 27).map w ⊆ Cert26.bits host by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hh
      · exact h
      · exact sub hh)
    simp only [List.length_cons] at big; omega
  have iff (i : Fin 27) (a : Nat) :
      a ∈ (Cert26.adj (w i)).filter host.testBit ↔ ∃ j, Pair26.seq 25 i j ∧ w j = a := by
    rw [List.mem_filter]
    constructor
    · rintro ⟨e,t⟩
      obtain ⟨j,rfl⟩ := cover _ t
      exact ⟨j,(hz.2 _ _).mp ((hf.link _ _).mp e),rfl⟩
    · rintro ⟨j,e,rfl⟩
      exact ⟨(hf.link _ _).mpr ((hz.2 _ _).mpr e),hit j⟩
  let ends : List (Fin 27) := [26,0,25]
  have sub : ends.map w ⊆ Cert26.bits m := by
    intro y hy
    obtain ⟨i,e,rfl⟩ := List.mem_map.mp hy
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _), good ⟨_,hf.bd _⟩ (hit i) ?_⟩
    let j : Fin 27 := if i = 0 then 1 else 24
    have one : ∀ k, Pair26.seq 25 i k → k = j := by
      simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at e
      unfold Pair26.seq j
      intro k a
      split <;> omega
    have n : ∀ i : Fin 64, (Cert26.adj i.val).Nodup := by decide +kernel
    refine ((n ⟨_,hf.bd _⟩).filter host.testBit).length_le_of_subset (show _ ⊆ [w j] from ?_)
    intro u a
    obtain ⟨k,r,rfl⟩ := (iff i u).mp a
    simp [one k r]
  have nd := (show ends.Nodup by decide).map (hf.inj.comp hz.1)
  intro i
  have eq : i ∈ Cert26.bits m ↔ i ∈ ends.map w := by
    refine ⟨fun hi => ?_,fun hh => sub hh⟩
    by_contra no
    have b := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset (show i :: ends.map w ⊆ Cert26.bits m by
      intro j e
      rcases List.mem_cons.mp e with rfl|h'
      · exact hi
      · exact sub h')
    simp [len,ends] at b
  have bound (hi : m.testBit i) : i < 64 := by
    by_contra! l
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le mb (Nat.pow_le_pow_right (by decide) l))] at hi
    contradiction
  have r : m.testBit i = true ↔ i ∈ Cert26.bits m :=
    ⟨fun e => List.mem_filter.mpr ⟨List.mem_range.mpr (bound e),e⟩,fun h => (List.mem_filter.mp h).2⟩
  rw [r,eq]
  simp [ends,w]
end Q6TwoAxis.Pair26.Solo
end
namespace Cert26.I
abbrev Entry := Nat × Nat × Nat × Nat
def test (x : Entry) := result x.1 x.2.1 x.2.2.1 x.2.2.2
end Cert26.I
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
open Stabilizer
def rowM (ids ts : List Nat) (l : List N) (j : Nat) : Bool :=
  match ts[j]? with
  | none => false
  | some t => ids.contains (bitmap t l)

def certified (d : Nat) (k : ℤ) (ids ts refs : List Nat) : Prop :=
  ts.all (fun t => decide (Rule d t)) ∧
  (extra d k).length = refs.length ∧
  ((extra d k).zip refs).all (fun a => rowM ids ts a.1 a.2)
instance (d : Nat) (k : ℤ) (ids ts refs : List Nat) : Decidable (certified d k ids ts refs) := by
  unfold certified
  infer_instance

def Block (ids ts : List Nat) (l : List (List N)) (refs : List Nat) : Prop :=
  l.length = refs.length ∧ (l.zip refs).all (fun a => rowM ids ts a.1 a.2)
instance (ids ts : List Nat) (l : List (List N)) (refs : List Nat) : Decidable (Block ids ts l refs) := by
  unfold Block; infer_instance
theorem combine {ids ts : List Nat} {l k : List (List N)} {r s : List Nat}
    (a : Block ids ts l r) (b : Block ids ts k s) : Block ids ts (l ++ k) (r ++ s) := by
  unfold Block
  rw [List.length_append,List.length_append,List.zip_append a.1,List.all_append,a.1,b.1,a.2,b.2]
  exact ⟨rfl,rfl⟩

theorem resolve (d : Nat) (k : ℤ) (ids ts refs : List Nat) (cert : certified d k ids ts refs)
    (l : List N) (hl : l ∈ extra d k) :
    ∃ H ∈ ids, ∃ F : N ≃ N, (∀ i j, near i j = near (F i) (F j)) ∧
      (∀ i, d.testBit i.val = d.testBit (F i).val) ∧
      (∀ i : N, H.testBit i.val = true ↔ F i ∈ l) := by
  obtain ⟨auth,len,good⟩ := cert
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp hl
  have lt' : i < ((extra d k).zip refs).length := by
    simpa only [List.length_zip,←len,min_self]
  have h := List.all_eq_true.mp good _ (List.getElem_mem lt')
  rw [List.getElem_zip] at h
  change rowM ids ts (extra d k)[i] refs[i] = true at h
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
end Q6TwoAxis.Pair26.Solo
end
namespace Q6TwoAxis.Pair26.Solo
def ids1 : List Nat := [190,318,2110,16446,33554494,67108926,2147483710,430,2350,8494,16686,65838,524590,2097454,4194606,33554734,67109166,268435758,2147483950,65962,67882,82218,33620266,67174698,2147549482,444,2364,16700,65852,524604,4194620,33554748,67109180,2147483964,65964,67884,74028,82220,33620268,67174700,268501292,2147549484,4254,4382,6174,12318,69662,528414,2101278,33558558,268439582,2147487774,69774,77838,593934,2166798,268505102,2147553294,69786,71706,593946,2166810,4263962,67178522,2147553306,32926,33054,34846,40990,98334,557086,2129950,33587230,268468254,2147516446,98446,106510,622606,2195470,268533774,2147581966,33178,98458,41242,49434,98586,557338,2130202,4227354,268468506,2147516698,100378,106522,114714,622618,2195482,4292634,33652762,67207194,268533786,2147581978,98712,106776,622872,2195736,268534040,2147582232,536871070,536871198,536872990,536879134,536887326,570425374,603979806,805306398,2684354590,536871322,536879386,536887578,536936730,537395482,538968346,541065498,805306650,2684354842,536871324,536879388,536887580,536936732,537395484,538968348,541065500,805306652,2684354844,536936856,536944920,536953112,805372184,2684420376,8421526,8421654,8423446,41975830,2155905046,8421766,8423686,8429830,8487174,8945926,10518790,41976070,276857094,2155905286,8487298,8489218,8503554,42041602,75596034,2155970818]
def ts1 : List Nat := [1530804487567815157094562719724898700892415850808019456,1530804487568174846533248043246226578850134311142214144,1530900852477891055175872160316646010690936063784440064,1530900852477531365737186836795318132733217603450245376,1526455054547175827297004661643407801213852688776102432,1526455054547535516735689985164735679171571149110297120,1529451041471011278576686140956149044131415009773801504,1529451041470651589138000817434821166173696549439606816,1530900663897394314649119918822676262572675626300905728,1530804204697429735743119681005271956672743654916918016,1530900286736041144156930112313408888378436290999556352,1530803827536076565250929874496004582478504319615568640,1529450852890514538049933899462179296013154572290267168,1526454771676790405945561622923781056994180492885000992,1529450475729161367557744092952911921818915236988917792,1526454394515437235453371816414513682799941157583651616,1520318203320140384167945075361832742283725033223752288,1526117494492783675696377213177313045551374358637200192,1526117447347659490564689152803820608521809249266319968,1520318250465264569299633135735325179313290142594632512,1530900663896854780491091933540684445636097935799656704,1530900286735861299437587450552744949399577060832502016,1530804204696800279225420364842948170246736349332147200,1530803827535806798171915881855008674010215474364992512,1529450852889975003891905914180187479076576881789018144,1529450475728981522838401431192247982840056006821863456,1526454771676160949427862306761457270568173187300230176,1526454394515167468374357823773517774331652312333075488,1520318203319465966470410093759342971113002920097221248,1526117494492154219178677897014989259125367053052429376,1526117447346985072867154171201330837351087136139788928,1520318250464635112781933819573001392887282837009861696,1520317543287727374626777248530448852699091388904770432,1526116787315291442203356991412602703681890412489098336,1526116787315246481023521325972436718937175604947338112,1520317543287772335806612913970614837443806196446530656,1526406872092317722975692603108198085293451812454990144,1526406872092677412414377926629525963251170272789184832,1529306494106436965612749965350519896370212380810463296,1529306494106077276174064641829192018412493920476268608,1530611569168245688721247567611417967050270368374217216,1530611474877997318457871446864433092991140149632455424,1530225732368027683658561292820472865492824022503856640,1530225638077779313395185172073487991433693803762094848,1520414568229856592810569192432252174124526785865978208,1526406542076808116492561504015078904044214507193008480,1529113575706507807800749489715711284570348438042466368,1520462797829838882263569311340954327074492771557970720,1528727738906289802738063214924766183012902092172105792,1525731657692565670633690938386367943993928012766839616,1530611569167706154563219582329426150113692677872968192,1530225732367847838939218631059808926513964792336802304,1530611474877367861940172130702109306565132844047684608,1530225638077509546316171179432492082965404958511518720,1520414568229182175113034210829762402953804672739447168,1526406542076133698795026522412589132873492394066477440,1529113575705968273642721504433719467633770747541217344,1520462797829209425745869995178630540648485465973199904,1528727738906109958018720553164102244034042862005051456,1525731657692295903554676945745372035525639167516263488,1525731327676426607632860523130924976318683401920087136,1525731327676381646453024857690758991573968594378326912,1519739353829430122771032546107932261654280873051296640,1519739353829475083950868211548098246398995680593056864,1529113434271135252405685308595233973481653109929824352,1529306164090567669690933542736072837163256615214286944,1520414709665229148205633373552729485213222113978620224,1520462892120087252526945432087939201133622990299732512,1508478567264831034670771002413018367100008212344150560,1508478472974582664407394881666033493040877993602388768,1508430384809972930349458943877808651179607336023038272,1508333925610008351443458706060404345279675364639050560,1529113434270460834708150326992744202310930996803293312,1529306164089893251993398561133583065992534502087755904,1520414709664689614047605388270737668276644423477371200,1520462892119547718368917446805947384197045299798483488,1508478567264651189951428340652354428121148982177096224,1508478472974312897328380889025037584572589148351812640,1508430384809793085630116282117144712200748105855983936,1508333925609738584364444713419408436811386519388474432,1508333595593869288442628290804961377604430753792298080,1508333595593824327262792625364795392859715946250537856,1508140865774436871157380056664122513922827248507835488,1508140865774391909977544391223956529178112440966075264,1526406164915454946000371697505811529849975171891659104,1529305786929214499198743736226805462969017279912937568,1525731610547441485502002878012875506964362903395959392,1528727597470917247342999033804288871924206764059463776,1530225449497012805789418937938522334847144521027984384,1530225449497102728149090268818854304336574136111506176,1530610909135967562719586737100532031699781146680517376,1530610909135877640359915406220200062210351531596995584,1526406164915140217741522039424649636636971519099322752,1520414002487691953532777486347853158599023360288758144,1529112868529105496667400598831332912190294106977886304,1520462232087719204165613270696721296293704153522510880,1525731610547126757243153219931713613751359250603623040,1528727408890240662096904130549655184827087096408875104,1519739448119678493034408666854917135713411091793058432,1519739495264847639345932392668575557487691008705698880,1508333878464884166311770645686911908250110255268170336,1508430243374600374954394762757331340090912007910396256,1529305786928899770939894078145643569756013627120601216,1529112868528970613127893602510834957956149684352604288,1520414002487826837072284482668351112833167782914040160,1520462232087809126525284601577053265783133768606032672,1508478284393816156801628647531067836454328710868278304,1508478284393906079161299978411399805943758325951800096,1508333878464569438052920987605750015037106602475833984,1508430054793923789708299859502697652993792340259807584,1508140960064640280240920511970941403237242659707837056,1508141007209809426552444237784599825011522576620477504,1528727597470602519084149375723126978711203111267127424,1528727408890105778557397134229157230592942673783593088,1519739448119813376573915663175415089947555514418340448,1519739495264937561705603723548907526977120623789220672,1508430243374285646695545104676169446877908355118059904,1508430054793788906168792863182199698759647917634525568,1508140960064775163780427508291439357471387082333119072,1508141007209899348912115568664931794500952191703999296]
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def SetD1A0 : List (List N) := [[3,5], [3,6], [3,9], [3,10], [3,12], [3,15], [3,17], [3,18], [3,20], [3,23], [3,24], [3,27], [3,29], [3,30], [5,6]]
def SetD1A1 : List (List N) := [[5,9], [5,10], [5,12], [5,15], [5,17], [5,18], [5,20], [5,23], [5,24], [5,27], [5,29], [5,30], [6,9], [6,10], [6,12]]
def SetD1A2 : List (List N) := [[6,15], [6,17], [6,18], [6,20], [6,23], [6,24], [6,27], [6,29], [6,30], [9,10], [9,12], [9,15], [9,17], [9,18], [9,20]]
def SetD1A3 : List (List N) := [[9,23], [9,24], [9,27], [9,29], [9,30], [10,12], [10,15], [10,17], [10,18], [10,20], [10,23], [10,24], [10,27], [10,29], [10,30]]
def SetD1A4 : List (List N) := [[12,15], [12,17], [12,18], [12,20], [12,23], [12,24], [12,27], [12,29], [12,30], [15,17], [15,18], [15,20], [15,23], [15,24], [15,27]]
def SetD1A5 : List (List N) := [[15,29], [15,30], [17,18], [17,20], [17,23], [17,24], [17,27], [17,29], [17,30], [18,20], [18,23], [18,24], [18,27], [18,29], [18,30]]
def SetD1A6 : List (List N) := [[20,23], [20,24], [20,27], [20,29], [20,30], [23,24], [23,27], [23,29], [23,30], [24,27], [24,29], [24,30], [27,29], [27,30], [29,30]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
theorem SetD1A : pool 1 false 2 = SetD1A0 ++ SetD1A1 ++ SetD1A2 ++ SetD1A3 ++ SetD1A4 ++ SetD1A5 ++ SetD1A6 := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def SetD1B0 : List (List N) := [[1,2,4,7], [1,2,4,8], [1,2,4,11], [1,2,4,13], [1,2,4,14], [1,2,4,16], [1,2,4,19], [1,2,4,21], [1,2,4,22], [1,2,4,25], [1,2,4,26], [1,2,4,28], [1,2,4,31], [1,2,7,8], [1,2,7,16], [1,2,8,11], [1,2,8,13], [1,2,8,14], [1,2,8,16], [1,2,8,19], [1,2,8,21], [1,2,8,22], [1,2,8,25], [1,2,8,26], [1,2,8,28], [1,2,8,31], [1,2,11,16], [1,2,13,16], [1,2,14,16], [1,2,16,19], [1,2,16,21], [1,2,16,22], [1,2,16,25], [1,2,16,26], [1,2,16,28], [1,2,16,31], [1,4,7,8], [1,4,7,16], [1,4,8,11], [1,4,8,13], [1,4,8,14], [1,4,8,16], [1,4,8,19], [1,4,8,21], [1,4,8,22], [1,4,8,25], [1,4,8,26], [1,4,8,28], [1,4,8,31], [1,4,11,16], [1,4,13,16], [1,4,14,16], [1,4,16,19], [1,4,16,21], [1,4,16,22], [1,4,16,25], [1,4,16,26], [1,4,16,28], [1,4,16,31], [1,7,8,16], [1,8,11,16], [1,8,13,16], [1,8,14,16], [1,8,16,19], [1,8,16,21], [1,8,16,22], [1,8,16,25], [1,8,16,26], [1,8,16,28], [1,8,16,31], [2,4,7,8], [2,4,7,16], [2,4,8,11], [2,4,8,13], [2,4,8,14], [2,4,8,16], [2,4,8,19], [2,4,8,21], [2,4,8,22], [2,4,8,25], [2,4,8,26], [2,4,8,28], [2,4,8,31], [2,4,11,16], [2,4,13,16], [2,4,14,16], [2,4,16,19], [2,4,16,21], [2,4,16,22], [2,4,16,25], [2,4,16,26], [2,4,16,28], [2,4,16,31], [2,7,8,16], [2,8,11,16], [2,8,13,16], [2,8,14,16], [2,8,16,19], [2,8,16,21], [2,8,16,22], [2,8,16,25], [2,8,16,26], [2,8,16,28], [2,8,16,31], [4,7,8,16], [4,8,11,16], [4,8,13,16], [4,8,14,16], [4,8,16,19], [4,8,16,21], [4,8,16,22], [4,8,16,25], [4,8,16,26], [4,8,16,28], [4,8,16,31]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
theorem SetD1B : pool 1 true 4 = SetD1B0 := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def Grp1_0R : List Nat := [0,1,2,1,1,0,3,0,0,0,3,0,0,2,3,2,2,2,3,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,1,0,1,1,1,0,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,2,1,1,3,0,0,0,3,0,0,1,0,2,1,1,0,2,1,1,1,2,1,1,3,0,0,3,0,0,0,3,0,0,3,2,2,2,3,3,3,3,3,3,3,0,1,1,1,0,0,0,0,0,0,0,4,5,6,5,5,4,7,4,4,7,4,4,4,6,7,6,6,6,7,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,5,4,6,5,5,4,6,5,5,6,5,5,5,7,4,4,7,4,4,7,4,4,4,7,6,6,6,7,7,7,7,7,7,7,5,4,5,5,5,4,5,5,5,5,5,5,5,4,4,4,4,4,4,4,4,4,4,4,6,5,5,7,4,4,7,4,4,4,4,5,5,5,4,4,4,4,4,4,4,8,9,8,8,8,10,8,8,8,8,8,8,8,8,10,11,9,9,11,10,11,10,11,11,11,11,10,10,10,10,10,10,10,10,10,10,9,8,9,9,9,11,9,9,9,9,9,9,9,11,9,9,10,11,10,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,8,8,9,9,9,11,8,9,8,9,9,9,9,10,8,8,10,10,10,10,10,10,10,10,11,11,11,10,11,10,11,11,11,11,9,11,9,9,11,11,11,11,11,11,11,12,13,12,12,12,14,12,12,12,12,12,12,12,12,14,15,13,13,15,14,14,15,15,15,15,15,14,14,14,14,14,14,14,14,14,14,12,12,13,13,13,15,12,12,13,13,13,13,13,14,12,12,14,14,14,14,14,14,14,14,15,15,15,14,14,15,15,15,15,15,13,12,13,13,13,15,13,13,13,13,13,13,13,15,13,13,14,14,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,13,15,13,13,15,15,15,15,15,15,15,6,16,6,2,6,6,6,2,6,2,6,6,6,12,6,12,8,12,12,12,8,12,8,12,12,12,12,8,12,12,2,6,8,12,12,12,17,2,18,18,18,18,18,17,17,18,18,18,18,2,17,17,2,17,2,17,17,17,17,8,8,18,18,8,18,18,18,8,18,18,19,6,16,16,16,16,16,19,19,16,16,16,16,6,19,19,6,6,19,19,19,19,19,12,12,16,16,12,16,16,12,16,16,16,19,16,18,16,16,17,19,18,16,16,16,6,12,6,2,6,6,6,2,6,2,6,6,6,12,6,12,8,12,12,12,8,12,8,12,12,12,12,8,12,12,2,6,8,12,12,12,2,2,8,8,8,8,8,2,2,8,8,8,8,2,2,2,2,2,2,2,2,2,2,8,8,8,8,8,8,8,8,8,8,8,6,6,12,12,12,12,12,6,6,12,12,12,12,6,6,6,6,6,6,6,6,6,6,12,12,12,12,12,12,12,12,12,12,12,6,12,8,12,12,2,6,8,12,12,12,20,21,20,20,20,22,20,20,20,20,20,20,20,21,20,21,21,21,23,21,21,21,21,21,21,21,21,23,21,23,22,22,23,23,23,23,20,22,21,23,21,23,23,22,22,23,23,23,23,22,22,22,22,22,22,22,22,22,22,23,23,23,23,23,23,23,23,23,23,23,20,20,21,21,21,23,21,20,20,21,21,21,21,20,22,20,22,22,22,22,22,22,22,21,21,23,21,23,23,23,23,23,23,23,22,23,23,23,23,22,22,23,23,23,23,24,25,24,24,24,26,24,24,24,24,24,24,24,25,24,25,25,25,27,25,25,25,25,25,25,25,25,25,27,27,26,26,27,27,27,27,24,24,25,25,25,27,25,24,24,25,25,25,25,24,24,26,26,26,26,26,26,26,26,25,25,25,27,27,27,27,27,27,27,27,24,26,25,25,27,27,27,26,26,27,27,27,27,26,26,26,26,26,26,26,26,26,26,27,27,27,27,27,27,27,27,27,27,27,26,27,27,27,27,26,26,27,27,27,27,7,7,7,3,7,28,7,3,7,3,7,7,7,7,24,24,3,7,24,24,20,24,20,24,24,24,24,20,24,24,20,24,20,24,24,24,3,29,3,29,3,30,3,29,29,29,29,29,29,30,29,29,30,30,30,30,30,30,30,20,20,30,30,20,30,30,30,20,30,30,7,31,7,7,31,28,7,31,31,31,31,31,31,28,31,31,28,28,28,28,28,28,28,24,24,28,28,24,28,28,24,28,28,28,31,28,29,31,28,30,28,30,28,28,28,7,7,7,3,7,24,7,3,7,3,7,7,7,7,24,24,3,7,24,24,20,24,20,24,24,24,24,20,24,24,20,24,20,24,24,24,3,3,3,3,3,20,3,3,3,3,3,3,3,20,3,3,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,7,7,7,7,7,24,7,7,7,7,7,7,7,24,7,7,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,7,24,3,7,24,20,24,20,24,24,24,25,14,14,10,14,25,25,21,25,21,25,25,25,14,25,14,10,14,32,14,10,14,10,14,14,14,25,21,25,25,21,25,21,25,25,25,10,21,10,33,10,34,10,33,33,33,33,33,33,21,34,34,21,34,21,34,34,34,34,34,33,33,33,34,34,34,34,34,34,34,14,25,14,14,35,32,14,35,35,35,35,35,35,25,32,32,25,25,32,32,32,32,32,32,35,35,35,32,32,32,32,32,32,32,32,35,33,35,32,34,32,34,32,32,32,25,14,14,10,14,25,25,21,25,21,25,25,25,14,25,14,10,14,25,14,10,14,10,14,14,14,25,21,25,25,21,25,21,25,25,25,10,21,10,10,10,21,10,10,10,10,10,10,10,21,21,21,21,21,21,21,21,21,21,21,10,10,10,21,21,21,21,21,21,21,14,25,14,14,14,25,14,14,14,14,14,14,14,25,25,25,25,25,25,25,25,25,25,25,14,14,14,25,25,25,25,25,25,25,25,14,10,14,25,21,25,21,25,25,25,3,8,2,2,2,20,3,3,3,3,3,3,3,8,20,10,8,8,21,10,10,10,10,10,10,10,21,21,21,21,20,20,21,21,21,21,2,3,8,8,8,21,8,2,2,8,8,8,8,20,3,3,20,20,20,20,20,20,20,21,10,10,10,21,21,21,21,21,21,21,2,3,8,8,8,21,8,2,2,8,8,8,8,20,3,3,20,20,20,20,20,20,20,21,10,10,10,21,21,21,21,21,21,21,3,10,8,8,21,20,20,21,21,21,21,7,12,6,6,6,24,7,7,7,7,7,7,7,12,24,14,12,12,25,14,14,14,14,14,14,14,25,25,25,25,24,24,25,25,25,25,6,7,12,12,12,25,12,6,6,12,12,12,12,24,7,7,24,24,24,24,24,24,24,25,14,14,14,25,25,25,25,25,25,25,6,7,12,12,12,25,12,6,6,12,12,12,12,24,7,7,24,24,24,24,24,24,24,25,14,14,14,25,25,25,25,25,25,25,7,14,12,12,25,24,24,25,25,25,25,36,37,37,38,37,36,36,39,36,39,36,36,36,37,36,37,38,37,36,37,38,37,38,37,37,37,36,39,36,36,39,36,39,36,36,36,38,39,38,38,38,39,38,38,38,38,38,38,38,39,39,39,39,39,39,39,39,39,39,39,38,38,38,39,39,39,39,39,39,39,37,36,37,37,37,36,37,37,37,37,37,37,37,36,36,36,36,36,36,36,36,36,36,36,37,37,37,36,36,36,36,36,36,36,36,37,38,37,36,39,36,39,36,36,36]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem Grp1_0 : Block ids1 ts1 (SetD1A0.flatMap fun l => SetD1B0.map (l ++ ·)) Grp1_0R := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def Grp1_15R : List Nat := [40,41,40,40,40,42,40,40,40,40,40,40,40,41,40,41,41,41,43,41,41,41,41,41,41,41,41,43,41,43,42,42,43,43,43,43,40,42,41,43,41,43,43,42,42,43,43,43,43,42,42,42,42,42,42,42,42,42,42,43,43,43,43,43,43,43,43,43,43,43,40,40,41,41,41,43,41,40,40,41,41,41,41,40,42,40,42,42,42,42,42,42,42,41,41,43,41,43,43,43,43,43,43,43,42,43,43,43,43,42,42,43,43,43,43,38,44,1,38,38,38,1,38,38,1,38,38,38,13,1,45,45,45,45,13,45,13,45,45,45,45,13,1,13,13,1,1,13,13,13,13,46,38,40,46,46,46,40,46,46,40,46,46,46,40,46,46,1,46,38,40,46,46,46,40,45,40,45,45,40,45,45,45,40,45,47,38,44,44,44,44,47,44,47,44,44,44,44,47,38,47,38,38,38,38,47,47,38,47,45,44,44,13,44,47,45,44,44,44,46,44,46,44,44,46,44,46,44,44,44,46,17,46,46,46,48,46,46,46,46,46,46,46,46,46,17,17,17,49,46,46,17,17,17,17,17,46,48,46,48,48,48,48,48,48,48,46,48,17,49,17,49,48,48,49,49,49,49,49,48,48,48,48,48,48,48,48,48,48,48,49,49,49,48,48,49,49,49,49,49,17,46,17,17,17,49,17,17,17,17,17,17,17,17,49,17,48,48,49,49,49,49,49,17,17,49,17,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,38,46,1,38,38,38,1,38,38,1,38,38,38,1,1,40,40,40,40,1,40,1,40,40,40,40,1,1,1,1,1,1,1,1,1,1,46,38,40,46,46,46,40,46,46,40,46,46,46,40,46,46,1,46,38,40,46,46,46,40,40,40,40,40,40,40,40,40,40,40,38,38,46,46,46,46,38,46,38,46,46,46,46,38,38,38,38,38,38,38,38,38,38,38,40,46,46,1,46,38,40,46,46,46,46,46,46,46,46,46,46,46,46,46,46,50,51,50,50,50,52,50,50,50,50,50,50,50,50,52,53,51,51,53,52,53,52,53,53,53,53,52,52,52,52,52,52,52,52,52,52,51,50,51,51,51,53,51,51,51,51,51,51,51,53,51,51,52,53,52,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,50,50,51,51,51,53,50,51,50,51,51,51,51,52,50,50,52,52,52,52,52,52,52,52,53,53,53,52,53,52,53,53,53,53,51,53,51,51,53,53,53,53,53,53,53,39,39,0,39,39,54,0,39,39,0,39,39,39,0,26,26,0,0,55,26,0,26,26,26,26,26,26,55,26,55,55,55,55,55,55,55,39,56,0,56,39,56,50,56,56,50,56,56,56,50,56,56,50,56,56,50,56,56,56,50,55,50,55,55,50,55,55,55,50,55,39,57,39,39,39,54,57,39,57,39,57,57,39,57,54,57,54,54,54,54,54,54,54,57,26,54,57,55,54,54,55,54,54,54,56,54,56,54,54,56,54,56,54,54,54,56,58,56,56,56,29,56,56,56,56,56,56,56,56,56,58,58,58,59,56,58,56,58,58,58,58,56,56,29,29,29,29,29,29,29,29,58,56,58,58,58,59,58,58,58,58,58,58,58,58,58,59,29,59,29,59,59,59,59,58,58,58,59,59,59,59,59,59,59,59,56,29,58,58,59,59,29,59,29,59,59,59,59,29,29,29,29,29,29,29,29,29,29,29,59,59,59,29,59,29,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,39,39,0,39,39,56,0,39,39,0,39,39,39,0,0,0,0,0,50,0,0,0,0,0,0,0,0,50,0,50,50,50,50,50,50,50,39,56,0,56,39,56,50,56,56,50,56,56,56,50,56,56,50,56,56,50,56,56,56,50,50,50,50,50,50,50,50,50,50,50,39,39,39,39,39,56,39,39,39,39,39,39,39,39,56,39,56,56,56,56,56,56,56,39,0,56,39,50,56,56,50,56,56,56,56,56,56,56,56,56,56,56,56,56,56,58,48,42,48,48,58,51,58,58,51,58,58,58,42,51,60,42,42,61,60,42,60,60,60,60,60,61,51,61,61,51,51,61,61,61,61,48,58,42,48,48,62,42,48,48,42,48,48,48,51,58,58,51,58,58,51,58,58,58,61,60,60,60,61,61,61,61,61,61,61,48,58,48,48,63,62,63,48,63,63,63,63,63,62,58,62,58,58,62,62,62,62,62,62,60,63,63,61,62,62,61,62,62,62,62,63,63,63,62,62,62,62,62,62,62,0,40,1,1,1,50,0,0,0,0,0,0,0,1,0,40,40,40,51,1,40,1,40,40,40,40,0,50,0,50,50,50,50,50,50,50,40,50,40,42,40,51,42,42,42,42,42,42,42,51,51,51,50,51,50,51,51,51,51,51,42,42,42,51,51,51,51,51,51,51,1,0,40,40,40,51,1,40,1,40,40,40,40,0,50,0,50,50,50,50,50,50,50,0,40,42,40,50,51,50,51,51,51,51,51,42,42,42,51,51,51,51,51,51,51,58,48,42,48,48,58,51,58,58,51,58,58,58,42,51,42,42,42,51,42,42,42,42,42,42,42,51,51,51,51,51,51,51,51,51,51,48,58,42,48,48,58,42,48,48,42,48,48,48,51,58,58,51,58,58,51,58,58,58,51,42,42,42,51,51,51,51,51,51,51,48,58,48,48,48,58,48,48,48,48,48,48,48,58,58,58,58,58,58,58,58,58,58,58,42,48,48,51,58,58,51,58,58,58,58,48,48,48,58,58,58,58,58,58,58,39,46,38,38,38,56,39,39,39,39,39,39,39,38,39,46,46,46,58,38,46,38,46,46,46,46,39,56,39,56,56,56,56,56,56,56,46,56,46,48,46,58,48,48,48,48,48,48,48,58,58,58,56,58,56,58,58,58,58,58,48,48,48,58,58,58,58,58,58,58,38,39,46,46,46,58,38,46,38,46,46,46,46,39,56,39,56,56,56,56,56,56,56,39,46,48,46,56,58,56,58,58,58,58,58,48,48,48,58,58,58,58,58,58,58,37,64,5,37,37,37,5,37,37,37,5,37,37,9,5,65,65,65,65,9,9,65,65,65,65,65,9,9,5,5,5,5,9,9,5,5,41,37,64,64,64,64,41,41,64,64,64,64,64,41,41,37,37,37,37,41,37,41,37,41,65,64,64,9,41,64,64,65,64,64,66,37,67,66,66,66,67,66,66,66,67,66,66,67,66,66,5,37,66,66,67,66,66,67,65,65,67,65,65,67,65,65,67,65,66,64,64,66,64,64,66,64,66,64,64,67,47,67,67,67,68,67,67,67,67,67,67,67,47,67,47,47,47,69,47,47,47,47,47,47,47,47,47,69,69,68,68,69,69,69,69,67,67,47,47,47,69,47,67,67,47,47,47,47,67,67,68,68,68,68,68,68,68,68,47,47,47,69,69,69,69,69,69,69,69,67,68,47,47,69,69,69,68,68,69,69,69,69,68,68,68,68,68,68,68,68,68,68,69,69,69,69,69,69,69,69,69,69,69,68,69,69,69,69,68,68,69,69,69,69,66,19,66,66,66,70,66,66,66,66,66,66,66,66,66,19,19,19,71,66,19,66,19,19,19,19,66,66,70,70,70,70,70,70,70,70,19,66,19,19,19,71,19,19,19,19,19,19,19,19,19,71,70,71,70,71,71,71,71,19,19,19,71,71,71,71,71,71,71,71,66,70,19,19,71,71,70,71,70,71,71,71,71,70,70,70,70,70,70,70,70,70,70,70,71,71,71,70,71,70,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem Grp1_15 : Block ids1 ts1 (SetD1A1.flatMap fun l => SetD1B0.map (l ++ ·)) Grp1_15R := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def Grp1_30R : List Nat := [37,66,5,37,37,37,5,37,37,37,5,37,37,5,5,67,67,67,67,5,5,67,67,67,67,67,5,5,5,5,5,5,5,5,5,5,37,37,66,66,66,66,37,37,66,66,66,66,66,37,37,37,37,37,37,37,37,37,37,37,67,66,66,5,37,66,66,67,66,66,66,37,67,66,66,66,67,66,66,66,67,66,66,67,66,66,5,37,66,66,67,66,66,67,67,67,67,67,67,67,67,67,67,67,66,66,66,66,66,66,66,66,66,66,66,36,36,4,36,36,72,4,36,36,36,4,36,36,4,22,4,4,4,73,22,22,4,22,22,4,4,22,22,73,73,73,73,73,73,73,73,36,52,36,36,36,72,52,52,36,52,36,52,36,52,52,72,72,72,72,72,72,72,72,52,22,52,72,73,72,72,72,73,72,72,36,74,4,36,74,74,75,74,74,74,75,74,74,75,74,74,75,74,74,74,75,74,74,75,73,73,75,73,73,75,73,73,75,73,74,72,72,74,72,72,74,72,74,72,72,75,76,75,75,75,57,75,75,75,75,75,75,75,75,57,77,76,76,77,57,57,77,77,77,77,77,57,57,57,57,57,57,57,57,57,57,75,75,76,76,76,77,75,75,76,76,76,76,76,57,75,75,57,57,57,57,57,57,57,57,77,77,77,57,57,77,77,77,77,77,76,75,76,76,76,77,76,76,76,76,76,76,76,77,76,76,57,57,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,76,77,76,76,77,77,77,77,77,77,77,74,78,74,74,74,31,74,74,74,74,74,74,74,74,74,78,78,78,79,74,74,78,78,78,78,78,74,31,74,31,31,31,31,31,31,31,74,31,78,79,78,79,31,31,79,79,79,79,79,31,31,31,31,31,31,31,31,31,31,31,79,79,79,31,31,79,79,79,79,79,78,74,78,78,78,79,78,78,78,78,78,78,78,78,79,78,31,31,79,79,79,79,79,78,78,79,78,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,36,36,4,36,36,74,4,36,36,36,4,36,36,4,4,4,4,4,75,4,4,4,4,4,4,4,4,4,75,75,75,75,75,75,75,75,36,36,36,36,36,74,36,36,36,36,36,36,36,36,36,74,74,74,74,74,74,74,74,36,4,36,74,75,74,74,74,75,74,74,36,74,4,36,74,74,75,74,74,74,75,74,74,75,74,74,75,74,74,74,75,74,74,75,75,75,75,75,75,75,75,75,75,75,74,74,74,74,74,74,74,74,74,74,74,78,70,68,70,70,78,76,78,78,78,76,78,78,68,76,80,68,68,81,80,80,68,80,80,80,80,81,81,76,81,76,76,81,81,81,81,70,78,70,82,70,83,82,82,70,82,82,82,82,83,83,78,78,83,78,83,83,83,83,83,80,82,82,81,83,83,83,81,83,83,70,78,68,70,70,83,68,70,70,70,68,70,70,76,78,78,76,78,78,78,76,78,78,81,80,80,80,81,81,81,81,81,81,81,83,82,82,82,83,83,83,83,83,83,83,4,67,5,5,5,75,4,4,4,4,4,4,4,5,4,67,67,67,76,5,5,67,67,67,67,67,4,4,75,75,75,75,75,75,75,75,5,4,67,67,67,76,5,5,67,67,67,67,67,4,4,75,75,75,75,75,75,75,75,4,67,67,68,75,75,76,76,76,76,76,67,75,67,67,68,76,68,68,68,68,68,68,68,76,76,76,75,75,76,76,76,76,76,76,68,68,68,76,76,76,76,76,76,76,76,68,68,68,76,76,76,76,76,76,76,36,66,37,37,37,74,36,36,36,36,36,36,36,37,36,66,66,66,78,37,37,66,66,66,66,66,36,36,74,74,74,74,74,74,74,74,37,36,66,66,66,78,37,37,66,66,66,66,66,36,36,74,74,74,74,74,74,74,74,36,66,66,70,74,74,78,78,78,78,78,66,74,66,66,70,78,70,70,70,70,70,70,70,78,78,78,74,74,78,78,78,78,78,78,70,70,70,78,78,78,78,78,78,78,78,70,70,70,78,78,78,78,78,78,78,78,70,68,70,70,78,76,78,78,78,76,78,78,68,76,68,68,68,76,68,68,68,68,68,68,68,76,76,76,76,76,76,76,76,76,76,70,78,70,70,70,78,70,70,70,70,70,70,70,78,78,78,78,78,78,78,78,78,78,78,68,70,70,76,78,78,78,76,78,78,70,78,68,70,70,78,68,70,70,70,68,70,70,76,78,78,76,78,78,78,76,78,78,76,68,68,68,76,76,76,76,76,76,76,78,70,70,70,78,78,78,78,78,78,78,45,45,45,65,45,84,45,65,45,65,45,45,45,45,84,84,65,45,84,84,85,84,85,84,84,84,84,85,84,84,85,84,85,84,84,84,65,65,65,65,65,85,65,65,65,65,65,65,65,85,65,65,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,45,45,45,45,45,84,45,45,45,45,45,45,45,84,45,45,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,45,84,65,45,84,85,84,85,84,84,84,18,18,64,18,18,86,64,18,18,64,18,18,18,64,64,64,64,64,87,64,64,64,64,64,64,64,64,87,64,87,87,87,87,87,87,87,18,86,64,86,18,86,87,86,86,87,86,86,86,87,86,86,87,86,86,87,86,86,86,87,87,87,87,87,87,87,87,87,87,87,18,18,18,18,18,86,18,18,18,18,18,18,18,18,86,18,86,86,86,86,86,86,86,18,64,86,18,87,86,86,87,86,86,86,86,86,86,86,86,86,86,86,86,86,86,41,64,9,41,41,41,9,41,41,41,9,41,41,9,9,65,65,65,65,9,9,65,65,65,65,65,9,9,9,9,9,9,9,9,9,9,41,41,64,64,64,64,41,41,64,64,64,64,64,41,41,41,41,41,41,41,41,41,41,41,65,64,64,9,41,64,64,65,64,64,64,41,65,64,64,64,65,64,64,64,65,64,64,65,64,64,9,41,64,64,65,64,64,65,65,65,65,65,65,65,65,65,65,65,64,64,64,64,64,64,64,64,64,64,64,88,89,90,89,89,88,91,88,88,88,91,88,88,90,91,90,90,90,91,90,90,90,90,90,90,90,91,91,91,91,91,91,91,91,91,91,89,88,89,89,89,88,89,89,89,89,89,89,89,88,88,88,88,88,88,88,88,88,88,88,90,89,89,91,88,88,88,91,88,88,89,88,90,89,89,88,90,89,89,89,90,89,89,91,88,88,91,88,88,88,91,88,88,91,90,90,90,91,91,91,91,91,91,91,88,89,89,89,88,88,88,88,88,88,88,27,85,11,11,11,92,27,27,27,11,27,27,27,11,27,85,85,85,93,11,11,85,85,85,85,85,27,92,27,92,92,92,92,92,92,92,11,92,85,94,85,94,90,90,94,94,94,94,94,90,90,92,92,92,92,90,92,90,92,90,94,94,94,90,90,94,94,94,94,94,85,27,85,85,85,93,95,85,95,85,95,95,85,95,93,95,92,92,93,93,93,93,93,95,95,93,95,93,93,93,93,93,93,93,93,94,94,93,93,94,93,94,93,93,93,59,87,43,43,43,96,59,59,59,43,59,59,59,43,96,97,87,87,97,89,89,97,97,97,97,97,89,89,96,96,96,96,89,89,96,96,43,59,87,87,87,98,43,43,87,87,87,87,87,96,59,59,96,96,96,96,96,96,96,89,97,97,97,89,89,97,97,97,97,97,87,59,87,87,87,98,87,99,99,87,99,99,87,98,99,99,96,96,98,98,98,98,98,98,97,97,98,97,98,98,97,98,98,98,99,98,99,99,98,98,98,98,98,98,98]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem Grp1_30 : Block ids1 ts1 (SetD1A2.flatMap fun l => SetD1B0.map (l ++ ·)) Grp1_30R := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def Grp1_45R : List Nat := [41,41,9,41,41,89,9,41,41,41,9,41,41,9,11,11,9,9,90,11,11,11,11,11,11,11,11,90,11,90,90,90,90,90,90,90,41,43,41,43,41,89,43,43,43,43,43,43,43,89,43,43,89,89,89,89,89,89,89,89,90,89,89,90,89,89,89,90,89,89,41,41,9,41,41,89,9,41,41,41,9,41,41,11,43,41,90,89,89,89,90,89,89,11,11,90,11,90,90,90,90,90,90,90,43,89,43,43,89,89,89,89,89,89,89,97,97,94,97,97,60,94,97,97,97,94,97,97,94,94,94,94,94,33,94,94,94,94,94,94,94,94,94,33,33,33,33,33,33,33,33,97,97,97,97,97,60,97,97,97,97,97,97,97,97,97,60,60,60,60,60,60,60,60,97,94,97,60,33,60,60,60,33,60,60,97,60,94,97,60,60,33,60,60,60,33,60,60,33,60,60,33,60,60,60,33,60,60,33,33,33,33,33,33,33,33,33,33,33,60,60,60,60,60,60,60,60,60,60,60,11,85,11,11,11,90,11,11,11,11,11,11,11,11,11,85,85,85,94,11,11,85,85,85,85,85,11,90,11,90,90,90,90,90,90,90,11,90,85,94,85,94,90,90,94,94,94,94,94,90,90,90,90,90,90,90,90,90,90,90,94,94,94,90,90,94,94,94,94,94,85,11,85,85,85,94,85,85,85,85,85,85,85,85,94,85,90,90,94,94,94,94,94,85,85,94,85,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,43,87,43,43,43,89,43,43,43,43,43,43,43,43,89,97,87,87,97,89,89,97,97,97,97,97,89,89,89,89,89,89,89,89,89,89,43,43,87,87,87,97,43,43,87,87,87,87,87,89,43,43,89,89,89,89,89,89,89,89,97,97,97,89,89,97,97,97,97,97,87,43,87,87,87,97,87,87,87,87,87,87,87,97,87,87,89,89,97,97,97,97,97,97,97,97,97,97,97,97,97,97,97,97,87,97,87,87,97,97,97,97,97,97,97,64,64,65,64,64,97,65,64,64,64,65,64,64,65,85,85,65,65,94,85,85,85,85,85,85,85,85,94,85,94,94,94,94,94,94,94,64,87,64,87,64,97,87,87,87,87,87,87,87,97,87,87,97,97,97,97,97,97,97,97,94,97,97,94,97,97,97,94,97,97,64,64,65,64,64,97,65,64,64,64,65,64,64,85,87,64,94,97,97,97,94,97,97,85,85,94,85,94,94,94,94,94,94,94,87,97,87,87,97,97,97,97,97,97,97,16,16,44,16,16,100,44,16,16,16,44,16,16,44,44,44,44,44,101,44,44,44,44,44,44,44,44,44,101,101,101,101,101,101,101,101,16,16,16,16,16,100,16,16,16,16,16,16,16,16,16,100,100,100,100,100,100,100,100,16,44,16,100,101,100,100,100,101,100,100,16,100,44,16,100,100,101,100,100,100,101,100,100,101,100,100,101,100,100,100,101,100,100,101,101,101,101,101,101,101,101,101,101,101,100,100,100,100,100,100,100,100,100,100,100,47,44,13,47,47,47,13,47,47,13,47,47,47,13,13,45,45,45,45,13,45,13,45,45,45,45,13,13,13,13,13,13,13,13,13,13,44,47,45,44,44,44,45,44,44,45,44,44,44,45,44,44,13,44,47,45,44,44,44,45,45,45,45,45,45,45,45,45,45,45,47,47,44,44,44,44,47,44,47,44,44,44,44,47,47,47,47,47,47,47,47,47,47,47,45,44,44,13,44,47,45,44,44,44,44,44,44,44,44,44,44,44,44,44,44,15,84,15,15,15,102,23,23,23,23,15,15,15,15,23,84,84,84,103,15,84,15,84,84,84,84,23,23,102,102,102,102,102,102,102,102,84,23,84,84,84,103,91,91,84,91,84,91,84,91,91,103,102,103,102,103,103,103,103,91,91,91,103,103,103,103,103,103,103,103,15,102,84,84,104,104,105,104,105,104,104,104,104,105,102,105,102,102,102,102,105,105,102,105,104,104,104,105,104,105,104,104,104,104,103,104,103,104,103,103,104,103,104,103,103,106,107,105,107,107,106,95,106,106,95,106,106,106,105,95,105,105,105,95,105,105,105,105,105,105,105,95,95,95,95,95,95,95,95,95,95,107,106,105,107,107,106,105,107,107,105,107,107,107,95,106,106,95,106,106,95,106,106,106,95,105,105,105,95,95,95,95,95,95,95,107,106,107,107,107,106,107,107,107,107,107,107,107,106,106,106,106,106,106,106,106,106,106,106,105,107,107,95,106,106,95,106,106,106,106,107,107,107,106,106,106,106,106,106,106,79,101,69,69,69,108,79,79,79,79,69,79,79,69,108,109,101,101,109,107,109,107,109,109,109,109,107,108,107,108,108,108,107,107,108,108,101,79,101,101,101,110,101,111,111,111,101,111,101,110,111,111,108,110,108,110,110,110,110,110,109,110,109,109,110,110,110,109,110,110,69,79,101,101,101,110,69,101,69,101,101,101,101,108,79,79,108,108,108,108,108,108,108,107,109,109,109,107,109,107,109,109,109,109,111,110,111,111,110,110,110,110,110,110,110,47,47,13,47,47,107,13,47,47,13,47,47,47,13,15,15,13,13,105,15,15,15,15,15,15,15,15,15,105,105,105,105,105,105,105,105,47,47,13,47,47,107,13,47,47,13,47,47,47,15,47,69,105,107,107,105,107,107,107,15,15,15,105,105,105,105,105,105,105,105,47,69,47,47,69,107,69,69,69,69,69,69,69,107,69,69,107,107,107,107,107,107,107,107,105,107,107,105,107,107,105,107,107,107,69,107,69,69,107,107,107,107,107,107,107,109,109,104,109,109,80,104,109,109,104,109,109,109,104,104,104,104,104,35,104,104,104,104,104,104,104,104,35,104,35,35,35,35,35,35,35,109,80,104,80,109,80,35,80,80,35,80,80,80,35,80,80,35,80,80,35,80,80,80,35,35,35,35,35,35,35,35,35,35,35,109,109,109,109,109,80,109,109,109,109,109,109,109,109,80,109,80,80,80,80,80,80,80,109,104,80,109,35,80,80,35,80,80,80,80,80,80,80,80,80,80,80,80,80,80,15,84,15,15,15,105,15,15,15,15,15,15,15,15,15,84,84,84,104,15,84,15,84,84,84,84,15,15,105,105,105,105,105,105,105,105,84,15,84,84,84,104,84,84,84,84,84,84,84,84,84,104,105,104,105,104,104,104,104,84,84,84,104,104,104,104,104,104,104,104,15,105,84,84,104,104,105,104,105,104,104,104,104,105,105,105,105,105,105,105,105,105,105,105,104,104,104,105,104,105,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,44,44,45,44,44,109,45,44,44,45,44,44,44,45,84,84,45,45,104,84,84,84,84,84,84,84,84,84,104,104,104,104,104,104,104,104,44,44,45,44,44,109,45,44,44,45,44,44,44,84,44,101,104,109,109,104,109,109,109,84,84,84,104,104,104,104,104,104,104,104,44,101,44,44,101,109,101,101,101,101,101,101,101,109,101,101,109,109,109,109,109,109,109,109,104,109,109,104,109,109,104,109,109,109,101,109,101,101,109,109,109,109,109,109,109,69,101,69,69,69,107,69,69,69,69,69,69,69,69,107,109,101,101,109,107,109,107,109,109,109,109,107,107,107,107,107,107,107,107,107,107,101,69,101,101,101,109,101,101,101,101,101,101,101,109,101,101,107,109,107,109,109,109,109,109,109,109,109,109,109,109,109,109,109,109,69,69,101,101,101,109,69,101,69,101,101,101,101,107,69,69,107,107,107,107,107,107,107,107,109,109,109,107,109,107,109,109,109,109,101,109,101,101,109,109,109,109,109,109,109]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem Grp1_45 : Block ids1 ts1 (SetD1A3.flatMap fun l => SetD1B0.map (l ++ ·)) Grp1_45R := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def Grp1_60R : List Nat := [19,16,19,17,19,19,19,17,19,17,19,19,19,16,19,16,18,16,16,16,18,16,18,16,16,16,16,18,16,16,17,19,18,16,16,16,17,17,18,18,18,18,18,17,17,18,18,18,18,17,17,17,17,17,17,17,17,17,17,18,18,18,18,18,18,18,18,18,18,18,19,19,16,16,16,16,16,19,19,16,16,16,16,19,19,19,19,19,19,19,19,19,19,16,16,16,16,16,16,16,16,16,16,16,19,16,18,16,16,17,19,18,16,16,16,49,86,49,49,49,112,53,53,53,53,49,49,49,86,53,86,86,86,113,88,88,86,88,88,86,86,88,88,113,113,112,112,113,113,113,113,49,53,86,86,86,113,86,49,49,86,86,86,86,53,53,112,112,112,112,112,112,112,112,88,88,88,113,113,113,113,113,113,113,113,49,112,86,86,114,114,114,115,115,114,114,114,114,112,115,115,112,112,112,112,115,115,112,113,113,114,114,113,113,114,113,113,114,113,115,114,114,114,114,115,115,114,114,114,114,71,100,71,71,71,116,77,77,77,71,77,71,71,100,77,100,100,100,117,106,100,106,106,106,100,100,106,117,106,117,116,116,117,117,117,117,71,116,100,118,100,118,118,119,119,118,118,118,118,116,119,119,116,116,116,119,116,119,116,117,117,118,118,117,118,117,117,117,118,117,71,77,100,100,100,117,100,71,71,100,100,100,100,77,116,77,116,116,116,116,116,116,116,106,106,117,106,117,117,117,117,117,117,117,119,118,118,118,118,119,119,118,118,118,118,111,119,119,115,119,111,111,99,111,99,111,111,111,119,111,119,115,119,111,119,115,119,115,119,119,119,111,99,111,111,99,111,99,111,111,111,115,99,115,115,115,99,115,115,115,115,115,115,115,99,99,99,99,99,99,99,99,99,99,99,115,115,115,99,99,99,99,99,99,99,119,111,119,119,119,111,119,119,119,119,119,119,119,111,111,111,111,111,111,111,111,111,111,111,119,119,119,111,111,111,111,111,111,111,111,119,115,119,111,99,111,99,111,111,111,19,19,19,17,19,119,19,17,19,17,19,19,19,19,19,19,17,19,119,19,17,19,17,19,19,19,19,49,71,119,115,119,115,119,119,119,17,49,17,49,17,115,49,49,49,49,49,49,49,49,49,115,115,115,115,115,115,115,115,49,49,49,115,115,115,115,115,115,115,115,19,71,19,19,71,119,71,71,71,71,71,71,71,71,119,71,119,119,119,119,119,119,119,71,71,119,71,119,119,119,119,119,119,119,119,119,115,119,119,115,119,115,119,119,119,118,118,118,114,118,82,118,114,118,114,118,118,118,118,82,82,114,118,82,82,63,82,63,82,82,82,82,63,82,82,63,82,63,82,82,82,114,114,114,114,114,63,114,114,114,114,114,114,114,63,114,114,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,118,118,118,118,118,82,118,118,118,118,118,118,118,82,118,118,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,118,82,114,118,82,63,82,63,82,82,82,16,16,16,18,16,118,16,18,16,18,16,16,16,16,16,16,18,16,118,16,18,16,18,16,16,16,16,86,100,118,114,118,114,118,118,118,18,86,18,86,18,114,86,86,86,86,86,86,86,86,86,114,114,114,114,114,114,114,114,86,86,86,114,114,114,114,114,114,114,114,16,100,16,16,100,118,100,100,100,100,100,100,100,100,118,100,118,118,118,118,118,118,118,100,100,118,100,118,118,118,118,118,118,118,118,118,114,118,118,114,118,114,118,118,118,49,86,49,49,49,115,49,49,49,49,49,49,49,86,49,86,86,86,114,86,86,86,86,86,86,86,86,86,114,114,115,115,114,114,114,114,49,49,86,86,86,114,86,49,49,86,86,86,86,49,49,115,115,115,115,115,115,115,115,86,86,86,114,114,114,114,114,114,114,114,49,115,86,86,114,114,114,115,115,114,114,114,114,115,115,115,115,115,115,115,115,115,115,114,114,114,114,114,114,114,114,114,114,114,115,114,114,114,114,115,115,114,114,114,114,71,100,71,71,71,119,71,71,71,71,71,71,71,100,71,100,100,100,118,100,100,100,100,100,100,100,100,118,100,118,119,119,118,118,118,118,71,119,100,118,100,118,118,119,119,118,118,118,118,119,119,119,119,119,119,119,119,119,119,118,118,118,118,118,118,118,118,118,118,118,71,71,100,100,100,118,100,71,71,100,100,100,100,71,119,71,119,119,119,119,119,119,119,100,100,118,100,118,118,118,118,118,118,118,119,118,118,118,118,119,119,118,118,118,118,52,88,22,52,52,52,22,52,52,52,22,52,52,23,22,91,91,91,91,23,91,23,91,91,91,91,23,23,23,23,22,22,23,23,23,23,53,52,88,88,88,88,88,53,53,88,88,88,88,53,53,53,52,53,52,53,53,53,53,88,91,88,88,91,88,88,88,91,88,88,52,52,91,88,88,88,23,53,52,88,91,88,88,22,52,52,22,52,52,52,22,52,52,23,91,91,91,23,91,23,91,91,91,91,53,88,88,88,88,53,53,88,88,88,88,57,106,26,57,57,57,26,57,57,26,57,57,57,27,26,95,95,95,95,27,27,95,95,95,95,95,27,27,27,27,26,26,27,27,27,27,57,57,95,106,106,106,27,57,77,95,106,106,106,26,57,57,26,57,57,26,57,57,57,27,95,95,95,27,27,95,95,95,95,95,77,57,106,106,106,106,106,77,77,106,106,106,106,77,77,77,57,57,77,77,77,77,77,106,95,106,106,95,106,106,95,106,106,106,77,106,106,106,106,77,77,106,106,106,106,31,111,31,29,31,31,31,29,31,29,31,31,31,31,31,111,99,111,111,31,59,79,99,111,111,111,31,29,31,31,29,31,29,31,31,31,59,29,99,99,99,99,59,59,99,99,99,99,99,59,59,59,29,59,29,59,59,59,59,59,99,99,99,59,59,99,99,99,99,99,79,31,111,111,111,111,79,111,79,111,111,111,111,79,79,79,31,31,79,79,79,79,79,79,111,111,111,79,111,79,111,111,111,111,111,111,99,111,111,99,111,99,111,111,111,36,37,6,38,37,36,7,39,36,0,4,36,36,6,7,6,2,6,7,6,2,6,2,6,6,6,7,3,7,7,3,7,3,7,7,7,38,39,1,38,38,39,1,38,38,1,38,38,38,0,39,39,0,39,39,0,39,39,39,0,2,1,1,3,0,0,0,3,0,0,37,36,5,37,37,36,5,37,37,37,5,37,37,4,36,36,4,36,36,36,4,36,36,4,6,5,5,7,4,4,7,4,4,4,36,37,38,37,36,39,36,39,36,36,36,82,82,35,63,82,82,35,63,82,60,80,82,82,35,35,35,33,35,35,35,33,35,33,35,35,35,35,33,35,35,33,35,33,35,35,35,63,63,60,63,63,63,60,63,63,60,63,63,63,60,63,63,60,63,63,60,63,63,63,60,33,60,60,33,60,60,60,33,60,60,82,82,80,82,82,82,80,82,82,82,80,82,82,80,82,82,80,82,82,82,80,82,82,80,35,80,80,35,80,80,35,80,80,80,82,82,63,82,82,63,82,63,82,82,82,12,45,12,8,12,14,12,8,12,8,12,12,12,12,14,84,65,45,84,14,11,15,85,84,84,84,14,10,14,14,10,14,10,14,14,14,9,8,65,65,65,85,9,9,65,65,65,65,65,11,9,9,10,11,10,11,11,11,11,11,85,85,85,11,11,85,85,85,85,85,13,12,45,45,45,84,13,45,13,45,45,45,45,15,13,13,14,14,15,15,15,15,15,15,84,84,84,15,84,15,84,84,84,84,45,84,65,45,84,85,84,85,84,84,84]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem Grp1_60 : Block ids1 ts1 (SetD1A4.flatMap fun l => SetD1B0.map (l ++ ·)) Grp1_60R := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def Grp1_75R : List Nat := [46,18,40,46,46,48,40,46,46,40,46,46,46,41,40,64,64,64,87,41,41,64,64,64,64,64,41,43,41,43,42,42,43,43,43,43,46,48,64,86,18,86,43,48,49,87,86,86,86,42,48,48,42,48,48,42,48,48,48,43,87,87,87,43,43,87,87,87,87,87,17,46,18,18,18,86,18,17,17,18,18,18,18,17,49,17,48,48,49,49,49,49,49,18,64,86,18,87,86,86,87,86,86,86,49,86,86,86,86,49,49,86,86,86,86,66,16,67,66,66,70,67,66,66,66,67,66,66,47,67,44,44,44,101,47,44,47,44,44,44,44,47,47,69,69,68,68,69,69,69,69,19,66,16,16,16,100,16,19,19,16,16,16,16,19,19,71,70,71,70,71,71,71,71,16,44,16,100,101,100,100,100,101,100,100,66,70,44,16,100,100,69,71,70,100,101,100,100,68,70,70,68,70,70,70,68,70,70,69,101,101,101,69,101,69,101,101,101,101,71,100,100,100,100,71,71,100,100,100,100,55,92,55,73,55,55,55,73,55,73,55,55,55,92,55,92,102,92,92,92,102,92,102,92,92,92,92,102,92,92,73,55,102,92,92,92,73,73,102,102,102,102,102,73,73,102,102,102,102,73,73,73,73,73,73,73,73,73,73,102,102,102,102,102,102,102,102,102,102,102,55,55,92,92,92,92,92,55,55,92,92,92,92,55,55,55,55,55,55,55,55,55,55,92,92,92,92,92,92,92,92,92,92,92,55,92,102,92,92,73,55,102,92,92,92,30,96,72,30,30,30,72,30,30,72,30,30,30,72,72,112,112,112,112,72,112,72,112,112,112,112,72,72,72,72,72,72,72,72,72,72,96,30,112,96,96,96,112,96,96,112,96,96,96,112,96,96,72,96,30,112,96,96,96,112,112,112,112,112,112,112,112,112,112,112,30,30,96,96,96,96,30,96,30,96,96,96,96,30,30,30,30,30,30,30,30,30,30,30,112,96,96,72,96,30,112,96,96,96,96,96,96,96,96,96,96,96,96,96,96,52,52,22,52,52,72,22,52,52,52,22,52,52,22,22,22,22,22,73,22,22,22,22,22,22,22,22,22,73,73,73,73,73,73,73,73,52,52,52,52,52,72,52,52,52,52,52,52,52,52,52,72,72,72,72,72,72,72,72,52,22,52,72,73,72,72,72,73,72,72,52,72,22,52,72,72,73,72,72,72,73,72,72,73,72,72,73,72,72,72,73,72,72,73,73,73,73,73,73,73,73,73,73,73,72,72,72,72,72,72,72,72,72,72,72,113,61,103,113,113,113,103,113,113,113,103,113,113,103,103,34,34,34,34,103,103,34,34,34,34,34,103,103,103,103,103,103,103,103,103,103,113,113,61,61,61,61,113,113,61,61,61,61,61,113,113,113,113,113,113,113,113,113,113,113,34,61,61,103,113,61,61,34,61,61,61,113,34,61,61,61,34,61,61,61,34,61,61,34,61,61,103,113,61,61,34,61,61,34,34,34,34,34,34,34,34,34,34,34,61,61,61,61,61,61,61,61,61,61,61,23,91,23,23,23,102,23,23,23,23,23,23,23,23,23,91,91,91,103,23,91,23,91,91,91,91,23,23,102,102,102,102,102,102,102,102,91,23,91,91,91,103,91,91,91,91,91,91,91,91,91,103,102,103,102,103,103,103,103,91,91,91,103,103,103,103,103,103,103,103,23,102,91,91,103,103,102,103,102,103,103,103,103,102,102,102,102,102,102,102,102,102,102,102,103,103,103,102,103,102,103,103,103,103,103,103,103,103,103,103,103,103,103,103,103,53,88,53,53,53,112,53,53,53,53,53,53,53,88,53,88,88,88,113,88,88,88,88,88,88,88,88,88,113,113,112,112,113,113,113,113,53,53,88,88,88,113,88,53,53,88,88,88,88,53,53,112,112,112,112,112,112,112,112,88,88,88,113,113,113,113,113,113,113,113,53,112,88,88,113,113,113,112,112,113,113,113,113,112,112,112,112,112,112,112,112,112,112,113,113,113,113,113,113,113,113,113,113,113,112,113,113,113,113,112,112,113,113,113,113,72,113,73,72,72,72,73,72,72,72,73,72,72,102,73,103,103,103,103,102,103,102,103,103,103,103,102,102,102,102,73,73,102,102,102,102,112,72,113,113,113,113,113,112,112,113,113,113,113,112,112,112,72,112,72,112,112,112,112,113,103,113,113,103,113,113,113,103,113,113,72,72,103,113,113,113,102,112,72,113,103,113,113,73,72,72,73,72,72,72,73,72,72,102,103,103,103,102,103,102,103,103,103,103,112,113,113,113,113,112,112,113,113,113,113,28,108,54,28,28,28,54,28,28,28,54,28,28,54,54,116,116,116,116,54,54,116,116,116,116,116,54,54,54,54,54,54,54,54,54,54,28,28,108,108,108,108,28,28,108,108,108,108,108,28,28,28,28,28,28,28,28,28,28,28,116,108,108,54,28,108,108,116,108,108,108,28,116,108,108,108,116,108,108,108,116,108,108,116,108,108,54,28,108,108,116,108,108,116,116,116,116,116,116,116,116,116,116,116,108,108,108,108,108,108,108,108,108,108,108,57,57,26,57,57,54,26,57,57,26,57,57,57,26,26,26,26,26,55,26,26,26,26,26,26,26,26,55,26,55,55,55,55,55,55,55,57,54,26,54,57,54,55,54,54,55,54,54,54,55,54,54,55,54,54,55,54,54,54,55,55,55,55,55,55,55,55,55,55,55,57,57,57,57,57,54,57,57,57,57,57,57,57,57,54,57,54,54,54,54,54,54,54,57,26,54,57,55,54,54,55,54,54,54,54,54,54,54,54,54,54,54,54,54,54,117,81,93,117,117,117,93,117,117,93,117,117,117,93,93,32,32,32,32,93,32,93,32,32,32,32,93,93,93,93,93,93,93,93,93,93,81,117,32,81,81,81,32,81,81,32,81,81,81,32,81,81,93,81,117,32,81,81,81,32,32,32,32,32,32,32,32,32,32,32,117,117,81,81,81,81,117,81,117,81,81,81,81,117,117,117,117,117,117,117,117,117,117,117,32,81,81,93,81,117,32,81,81,81,81,81,81,81,81,81,81,81,81,81,81,27,95,27,27,27,92,27,27,27,27,27,27,27,27,27,95,95,95,93,27,27,95,95,95,95,95,27,92,27,92,92,92,92,92,92,92,27,92,95,93,95,93,92,92,93,93,93,93,93,92,92,92,92,92,92,92,92,92,92,92,93,93,93,92,92,93,93,93,93,93,95,27,95,95,95,93,95,95,95,95,95,95,95,95,93,95,92,92,93,93,93,93,93,95,95,93,95,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,54,117,55,54,54,54,55,54,54,55,54,54,54,92,55,93,93,93,93,92,92,93,93,93,93,93,92,92,92,92,55,55,92,92,92,92,54,54,93,117,117,117,92,54,116,93,117,117,117,55,54,54,55,54,54,55,54,54,54,92,93,93,93,92,92,93,93,93,93,93,116,54,117,117,117,117,117,116,116,117,117,117,117,116,116,116,54,54,116,116,116,116,116,117,93,117,117,93,117,117,93,117,117,117,116,117,117,117,117,116,116,117,117,117,117,77,106,77,77,77,116,77,77,77,77,77,77,77,106,77,106,106,106,117,106,106,106,106,106,106,106,106,117,106,117,116,116,117,117,117,117,77,116,106,117,106,117,117,116,116,117,117,117,117,116,116,116,116,116,116,116,116,116,116,117,117,117,117,117,117,117,117,117,117,117,77,77,106,106,106,117,106,77,77,106,106,106,106,77,116,77,116,116,116,116,116,116,116,106,106,117,106,117,117,117,117,117,117,117,116,117,117,117,117,116,116,117,117,117,117]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem Grp1_75 : Block ids1 ts1 (SetD1A5.flatMap fun l => SetD1B0.map (l ++ ·)) Grp1_75R := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def Grp1_90R : List Nat := [31,31,31,29,31,28,31,29,31,29,31,31,31,31,28,28,29,31,28,28,30,28,30,28,28,28,28,30,28,28,30,28,30,28,28,28,29,29,29,29,29,30,29,29,29,29,29,29,29,30,29,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,31,31,31,31,31,28,31,31,31,31,31,31,31,28,31,31,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,31,28,29,31,28,30,28,30,28,28,28,110,83,110,98,110,110,110,98,110,98,110,110,110,83,110,83,62,83,83,83,62,83,62,83,83,83,83,62,83,83,98,110,62,83,83,83,98,98,62,62,62,62,62,98,98,62,62,62,62,98,98,98,98,98,98,98,98,98,98,62,62,62,62,62,62,62,62,62,62,62,110,110,83,83,83,83,83,110,110,83,83,83,83,110,110,110,110,110,110,110,110,110,110,83,83,83,83,83,83,83,83,83,83,83,110,83,62,83,83,98,110,62,83,83,83,28,110,28,30,28,28,28,30,28,30,28,28,28,28,28,110,98,110,110,28,96,108,98,110,110,110,28,30,28,28,30,28,30,28,28,28,96,30,98,98,98,98,96,96,98,98,98,98,98,96,96,96,30,96,30,96,96,96,96,96,98,98,98,96,96,98,98,98,98,98,108,28,110,110,110,110,108,110,108,110,110,110,110,108,108,108,28,28,108,108,108,108,108,108,110,110,110,108,110,108,110,110,110,110,110,110,98,110,110,98,110,98,110,110,110,59,99,59,59,59,96,59,59,59,59,59,59,59,59,96,98,99,99,98,96,96,98,98,98,98,98,96,96,96,96,96,96,96,96,96,96,59,59,99,99,99,98,59,59,99,99,99,99,99,96,59,59,96,96,96,96,96,96,96,96,98,98,98,96,96,98,98,98,98,98,99,59,99,99,99,98,99,99,99,99,99,99,99,98,99,99,96,96,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,99,98,99,99,98,98,98,98,98,98,98,79,111,79,79,79,108,79,79,79,79,79,79,79,79,108,110,111,111,110,108,110,108,110,110,110,110,108,108,108,108,108,108,108,108,108,108,111,79,111,111,111,110,111,111,111,111,111,111,111,110,111,111,108,110,108,110,110,110,110,110,110,110,110,110,110,110,110,110,110,110,79,79,111,111,111,110,79,111,79,111,111,111,111,108,79,79,108,108,108,108,108,108,108,108,110,110,110,108,110,108,110,110,110,110,111,110,111,111,110,110,110,110,110,110,110,83,83,32,62,83,83,32,62,83,61,81,83,83,32,32,32,34,32,32,32,34,32,34,32,32,32,32,34,32,32,34,32,34,32,32,32,62,62,61,62,62,62,61,62,62,61,62,62,62,61,62,62,61,62,62,61,62,62,62,61,34,61,61,34,61,61,61,34,61,61,83,83,81,83,83,83,81,83,83,83,81,83,83,81,83,83,81,83,83,83,81,83,83,81,32,81,81,32,81,81,32,81,81,81,83,83,62,83,83,62,83,62,83,83,83,24,25,24,20,24,55,24,20,24,20,24,24,24,25,24,25,21,25,92,25,21,25,21,25,25,25,25,23,27,92,73,55,102,92,92,92,20,22,21,23,21,102,23,22,22,23,23,23,23,22,22,73,73,73,73,73,73,73,73,23,23,23,102,102,102,102,102,102,102,102,24,26,25,25,27,92,27,26,26,27,27,27,27,26,55,26,55,55,55,55,55,55,55,27,27,92,27,92,92,92,92,92,92,92,55,92,102,92,92,73,55,102,92,92,92,56,58,50,56,56,30,50,56,56,50,56,56,56,50,52,53,51,51,112,52,53,52,53,53,53,53,52,52,72,72,72,72,72,72,72,72,58,56,51,58,58,96,51,58,58,51,58,58,58,53,58,59,72,96,30,112,96,96,96,53,53,53,112,112,112,112,112,112,112,112,56,29,58,58,59,96,29,59,29,59,59,59,59,30,29,29,30,30,30,30,30,30,30,30,112,96,96,72,96,30,112,96,96,96,59,96,59,59,96,96,96,96,96,96,96,74,78,75,74,74,28,75,74,74,74,75,74,74,75,57,77,76,76,116,57,57,77,77,77,77,77,57,54,57,54,54,54,54,54,54,54,74,31,78,79,78,108,31,31,79,79,79,79,79,28,31,31,28,28,28,28,28,28,28,28,116,108,108,54,28,108,108,116,108,108,78,74,76,78,78,108,76,78,78,78,76,78,78,77,79,78,54,28,108,108,116,108,108,77,77,116,77,116,116,116,116,116,116,116,79,108,79,79,108,108,108,108,108,108,108,32,35,35,33,35,32,32,34,32,34,32,32,32,35,32,35,33,35,32,35,33,35,33,35,35,35,32,34,32,32,34,32,34,32,32,32,33,34,33,33,33,34,33,33,33,33,33,33,33,34,34,34,34,34,34,34,34,34,34,34,33,33,33,34,34,34,34,34,34,34,35,32,35,35,35,32,35,35,35,35,35,35,35,32,32,32,32,32,32,32,32,32,32,32,35,35,35,32,32,32,32,32,32,32,32,35,33,35,32,34,32,34,32,32,32,62,63,60,63,63,62,61,62,62,61,62,62,62,60,61,60,60,60,61,60,60,60,60,60,60,60,61,61,61,61,61,61,61,61,61,61,63,62,60,63,63,62,60,63,63,60,63,63,63,61,62,62,61,62,62,61,62,62,62,61,60,60,60,61,61,61,61,61,61,61,63,62,63,63,63,62,63,63,63,63,63,63,63,62,62,62,62,62,62,62,62,62,62,62,60,63,63,61,62,62,61,62,62,62,62,63,63,63,62,62,62,62,62,62,62,83,82,80,82,82,83,81,83,83,83,81,83,83,80,81,80,80,80,81,80,80,80,80,80,80,80,81,81,81,81,81,81,81,81,81,81,82,83,82,82,82,83,82,82,82,82,82,82,82,83,83,83,83,83,83,83,83,83,83,83,80,82,82,81,83,83,83,81,83,83,82,83,80,82,82,83,80,82,82,82,80,82,82,81,83,83,81,83,83,83,81,83,83,81,80,80,80,81,81,81,81,81,81,81,83,82,82,82,83,83,83,83,83,83,83,88,97,90,89,89,113,91,88,88,88,91,88,88,90,91,94,94,94,34,90,90,94,94,94,94,94,91,91,103,103,103,103,103,103,103,103,89,88,97,97,97,61,89,89,97,97,97,97,97,88,88,113,113,113,113,113,113,113,113,88,94,97,60,103,113,61,61,34,61,61,97,113,94,97,60,61,33,60,60,60,33,60,60,34,61,61,103,113,61,61,34,61,61,34,33,33,33,34,34,34,34,34,34,34,61,60,60,60,61,61,61,61,61,61,61,106,109,105,107,107,117,95,106,106,95,106,106,106,105,95,104,104,104,32,105,104,105,104,104,104,104,95,93,95,93,93,93,93,93,93,93,109,117,104,80,109,81,35,80,80,35,80,80,80,32,81,81,93,81,117,32,81,81,81,32,35,35,35,32,32,32,32,32,32,32,107,106,109,109,109,81,107,109,107,109,109,109,109,106,117,106,117,117,117,117,117,117,117,106,104,80,109,93,81,117,32,81,81,81,81,80,80,80,81,81,81,81,81,81,81,111,118,119,115,119,110,111,99,111,99,111,111,111,118,110,82,114,118,83,82,63,82,63,82,82,82,83,62,83,83,98,110,62,83,83,83,115,99,114,114,114,62,114,115,115,114,114,114,114,98,99,99,98,98,98,98,98,98,98,62,63,63,63,62,62,62,62,62,62,62,119,111,118,118,118,83,118,119,119,118,118,118,118,110,111,111,110,110,110,110,110,110,110,83,82,82,82,83,83,83,83,83,83,83,111,82,114,118,83,98,110,62,83,83,83]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
theorem Grp1_90 : Block ids1 ts1 (SetD1A6.flatMap fun l => SetD1B0.map (l ++ ·)) Grp1_90R := by decide +kernel
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26.Solo
def refs1 := Grp1_0R ++ Grp1_15R ++ Grp1_30R ++ Grp1_45R ++ Grp1_60R ++ Grp1_75R ++ Grp1_90R
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work1 : certified 1 1 ids1 ts1 refs1 := by
  have e : options 1 4 2 = [] := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  change Block ids1 ts1 (extra 1 1) refs1
  simp only [extra,show (1 : ℤ) = 1 by rfl,if_true,show (3 : ℤ) ≠ 1 by decide,if_false,e,List.nil_append,List.append_nil]
  simp only [options,SetD1A,SetD1B,List.flatMap_append,refs1,List.append_assoc]
  exact (combine Grp1_0 (combine Grp1_15 (combine Grp1_30 (combine Grp1_45 (combine Grp1_60 (combine Grp1_75 Grp1_90))))))
end Q6TwoAxis.Pair26.Solo
namespace Q6TwoAxis.Pair26
open Area
def labels26 : List (Nat × Nat) :=
  Solo.ids1.map (fun h => (1,h))
end Q6TwoAxis.Pair26
namespace Cert26.I
def b0 : List Entry := [(1,190,24,0x1029d3a355c9d334ab3a3c6ae5c9923fe749b08972647360c78edd932645eeb46d8c279d1a14b478b1b6ba6138568d1276e698ccae16c18f3834e4e9919a378a45990f061d156a43c187958a122dc1a7064e373e58a9b2f56ad4acf0f1cb56a548ff9ca6c225c991cd831e376e4c9917bac9d6309e787062b1e345d6d944e1562c49bb596332785b063ce0e393664564ee2916643a146c65c90e851e5a3048d7071c1934dcf963a5e449b3224d9bde758b184f3c38ecf9d563c68c7468d8b155b2c554f096ad5a5658a6361746cd62f1436174685373e7ab485c3170a6e7cf0e0cdcb171322d487224d8cb921c893b8a78b1571393a6eb623625c383372c5c60a7071c1a32549b028c093022425cb9335c9d332a73a3c6ae5ca943fe6c9b0917264b2e0c78edda34685eeac6d8c279d1a24d4b932b63aa2385a952276e594cc6e15c18f3834e4e99296378a859a0f0a1d256a83c2879992224dc1a7064e2f3e3869b1f366cc9cf0f1cb56a950ff9aa6c245c992cb831e376e8d1a17baa9d6309e7870a332e549d4da48e1664c89bb5553317857063ce0e393664954ee2a16683a246ca5ca0e891e6a508957071c1934bcf8e3a3e75549a5e11d3a750a1468d2996361a55346c3fed48d84e9b2a4f61b117284a955496361746cd52f2436174689115e7cf4ea0d8a3624bcf9e2c1978e1f4978a9371393a6e74ea46c541b146c48b1e0cbc70f7071c1a32345a818a05281280808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p0 : b0.all test = true := by decide +kernel
def b1 : List Entry := [(1,318,21,0x50a1428d3af5d5487030de5e39f9e1e1dc89762cfb93a6e9ba3668cb0a24061615480c2f0e9cb2c2898185e1c3ae8d9ac53480c38aa90185c9d378a898185c1c746cd192746cb3364d8512030debd52890185d0a1c7dd1e746cd5edb1500c279b9f666c9debded890185e0c1cdc99f7879c1a3865a9d2f7a6612030dede6600c27c9de998540c2f4e9f323a9ba36c899a6c19b1e6871b172c60914a142a56af595486030867c38fbc3ac2a90185e1d666d89926e8d1e612440c36fdcd20309f6a74ce6962379a488185c197478d33265ce30922061b76df44b030d4b220619d1180c2bc3861ff548818473a142cfba3ce8d9abf6e95520308bb8e8f383869c893ee4eb93666ddbdd8540c31f77d8030b63c1af2f1cfcf0f7a34eeec620e2cfdbdf4600c27ce3336c8d31324eddbbed8f353a68cb73ec2488185d1a7264db3265cb182562edea4c289018491ebb5b061403092614440c2c28981849ba24e8d9e1a68f98a162ce6922061664cd9a257eb56612180c339d0a3536c9c6030af0e3fdc2c0308d1cf0606247de1e3072957af6df487030af1e2f3512030fb9a406138e4c1b0f5df487030bea24061f5f480c27178e1f71448c0308c7429f0e7461f1c3c1dd9b347c9312666c5dbb72f3ec627d8440c3bbec01849e0fb0061246d78f1c32947dd84c0c2fcd8f9981c0c21db067c389b624786ddb8fb068185f60c030fcfb00611c26cad123d844c030d4c220611ce853b16ec9ba246c60d7c78d1f31429b93662fdc8ef8f883b60d7307cc030e133e0611c31c896c187b93660fb63c4989332d0e166a75a972846b56b9674c605709938c0c1ead5ae40a983615c38657d31815c24de9f7a64e066060f1d255ab52a702e80d867d5020361169c787b8b863e3839d0a7461f9f366b19e01b0b70edcf930c7acd9b39c0da586e71a6706138e8f1a12fcf9d376adc0caa9617a74f9ecf1812c26f8c60570dcb7c6354185d0a16f4fba3678ef1a630613868cd9666ed5bb53f1819570cf7a34e8e9e078ac2b870f6e1c50b6e7cf3336c8d1926c0c122f72e53c60553c24d812307ae58b3940aa18591236f8f9a3d4f18154f0936048c698c0ae13276e5dd31815c265b123d72f53bda6554185d0a1c6dc1934c0918a73ffd26830b60cf8d0eff49e0c23cdb62478eb70edcfb7265f45715fbf4f481b570b2344b4c6057093363ecd9d20549c224dbe34f0c1e7a35e9f7a64edfd27815c23e9cfd27815c23df0e6c18dbe34d891eb73ffd278308f7a34dbd3275b876e7db932e70b53c60553c3632c604f09a3b8a78ab6303c9e1767cf3b346cc93b34a9dcbb73181e330f18d50611c306ba14ec5bb3e78d9ab976e4fc60653c33dd8b363a781e330ae1c3db871835b9f3c4ccb53a5d81868718126858a56a566e71a67061386da9d345ee58a7a6502d86e6994066118e853e1cf8f9e3669a973b4ed5ad206cac229f0e7c7cf71a65061346ecddb3a67039867be1c7b4ce78308f6e1c48d6e7cdb53a5ce16624d81260618996050890)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p1 : b1.all test = true := by decide +kernel
def b2 : List Entry := [(1,2110,18,0x40a142c58b36673c3d5238872818a05093b528923873a9b470fd9d48e13ed8f16cd1c45dd0a3670d5d9b36d715528e134f0f0f583940a18729512470d7d69511c2f4e1f2dae74a384bb936769511370d2a62b8d8f161965289b8560c39ad2a2385e9c3a36edd9b6bbe2a4709a502879f5030e291ae4eb93624cd8b15ebda9b6940a12f061ef73a52c2e449bf52c43439f3866bd7b3dbea2587ba944b0ba147bdef84b09c339a89238734911f0d9cea491c2a05090ce8f1c7664d873e6ae363cd0e166a75a972b62c57ed4c47cd19af5eceaa248e1ef5511c268edab54b2a2585409147bbe1f530be3c69e9d321cf9cb4d8f32345acb53ac4c95665d99b26508cd9b3273c3c72f5a7e6cfdba9d6d8c26df9f3d42d73654de17e7cd917851e1e3942d5ba5e512c2d8b137e7cf393651c917070c8e3a3e8d9b34685eea96d8c279e9f665ca3d3854e9b276e96d24709bb36ed4eaa960dc239f8f3cf4e1f3accd932372e52a246e16c58f14a14695315a6c78b39364de9528e489d7070c8d9ce8f59b9670a94470b52a74a3a3ce0e11746dc191c6940c502940930224489162cba366ac5eb555c9dd0ac454db2265aae98aa5612af0e9eb57eab8a944e12aec99f7274dae1eb06ae3c38e53b95af77c143613eb870638e8f176459d1b644cd19605181118284b03080410),(1,16446,16,0x489122c58b56eada7878ee25622ac0a1360449566144e1bf571ad52b0957850f55a4d0b302453d2b115764cf8dacac43dc9d7244d9c326138acda6144e13b59851384d9cb8c98513858112969851384ed66144e137c1851384e19b359851386cd6e144e17479814604889c377ee5ca6ca6615849b022f8b147448f7bc3e5617c78e1fbee8f3b3e6ccad3ab478d3562c5db94ee302847b331137448f1fbf4f1b53330937448f53b8c0a3a3c4bb331133ee489d3466c59b36b461385e1e60518122274d5ab57eab2a985612a7de1d3cc0a30224aff7c3e6617c78fdf7879e9f3a68c9cb2b4ea9323559b563c589182a9d3a355c9d334ab3a3c6af5c91239d323308918e851d7064d4cf36c61d3199ec265b067468f370edcfe8de2b5a36a958643c1875589156643c18ac5097874f0b6e1db9f7069c193858a9b2f56ad4acf0f1cbd6ad48e74c8ac225e0c146dc193933ceb1872c667b0996c19e1c3cdc3b73f93b8ae64ea666190e851b5a2465990e852d1825d1b3c35b876e7dc1c7064d163a5ecc991664c8c5830ac231e9c1a7453b342cdd6ad3e7d6c674c6c38cef0d85d1a367868b6e7e71b10f6e1c317cb1553c2dcb96136b12b15ac53c58bc99585b962e7858ab98998a462a985611435c8918e4e9b7071c1a32549b028c09302261008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p2 : b2.all test = true := by decide +kernel
def b3 : List Entry := [(1,33554494,8,0x50a142be6a248e12f5d11f1579d3940c147db1e1f323887076c19b172d62bd7b5ee692384dcdb6bc5bf363de0c3dea5886873e72bd77d4491c3725a89225e116a04be1c31d0a3def092384e66a248e1e33491c271d1e361cf9ab8d8f343859a9d6a5cad8af5fb7d4470f7aa88e13b2eeaf1afce8f7428f76a62161cf9aaf5df512470da9aa2489b846a812f87281828f77c288e135aa8923878d544709a7878e873e72d363cc8d16bf62d5a9aa04d94a46e150246be1ca060a3c725cbb9ef7c1387def8b308d38a060f1373def87f09c747857753ed61b9552a178540918f8e1eeeac43950a166ac3438c8d163ed4e95665d99b2650911972e6ca98e0e1aa4da589d6d84b0d0b1b491c245e1439ff4da584f16256bf75b630bc387a83adb0a61c5d6d8c255e1c28ccbb322489d0bd42a75447091a0d48952c51d127479c1c3439f9f3b2a73a3c6ae52db06e17468f594b6c61a16554a986852ea88e16a5489628e893a3c68eaf0ebcfd8de2b5652d9b86bbd2a7599725652d9b85e1d3c4d7875e7dc1a383868f37366cc9cf0f1cb54bac1785e1c3d552eb186d59552961a14b6923859932259e1424f0f1c36bc3af3f53b8ae554ba5e1aeec99b6a5ca554ba5e1746cf155e1d79f7070d0e3a3e74ea46c53a83628d892f3e7a99f1172cbc3861f5526978578f1c345a818a05281261010),(1,67108926,16,0x4891227cf9f62cd9adb289c3956513849b024c0a113672e5c78c287c2f2861585b952f91850f85b172cc09302250f7bc143e1ab3bde0a1b0867878a56adc5c50d8431e6049c9b60508b726dcb17f4ac454e190e7d69d1b5985138568d1f62cda6144e15a34e9c9f3fb7cc2b0dced930ac2c08943ddda61584e87eccc44cfcfef830ac27ce291a6559b563c5d8b972fd6cad98cc2598127a54fb93651c915a34e999f5ab302453e271163f3fee0a2709f337eb566048a47d267dcc3f696cd84eb72adc997d2f987c21da142c7d59b16b069c5c1971e5c3c70a1826b56ad529cc786c4f3660d85e3313ca98361f1e306c27468b4e3c38c90b852e1839f9f37962f3185b9fc5ec52170a5c307373e64995ab66cdd90f2a50d8570e1435f9f36f06092af0eb8327031e2f4e9d1d326d8c2dcfe8de2d326d5c3239d326f0897831e1e3adc38b6e7ce15aba658ab84ab93ae0e19365eae58aa9e12b5727714f9f21d6132f0c899d616c2b832e3c28d8cb994ceb185b063cb4609163b29dd6308f1b2244ed329cac23e7fda656611bf6994f8478e1425e0c7878e489196299587bcb14f08b1431c89726dc1c32dc3b73e75b952e4cb3024c0a302261008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p3 : b3.all test = true := by decide +kernel
def b4 : List Entry := [(1,2147483710,25,0x102448913e7d65c7a61f116ad5981424b8f4c5123e1ca6247c26a62891f0b2344a62891f0e53123e134c09116e55b935c78b170eb830e3cc289c2b870fb13eada6049e1e2969812726d81423e9588a87393ee5ca6ca6615849b02251d123def0c95869f0e34561f785cac2f8b1e2ec49b024c0a11e3164ac2c4895394ee7bc5656138e8f17764dd127244d87357171e587072d3ab478db13e9dc6051d1e2571814727581223d9988987353ed5aaacaa61584ab028c08923ddf0c99869f0e34661ef85ccc2f8b1e2ec4ab028c0911e3164cc2c48933556d77c5a66134f0f177a55e147244e87396971e546872b36ac7a91a2c60a1322449bcf158a5f4f185613773c615847963d2ee2e3ce4e9b5c3c70da756ad4ef2c53c258b9dc53c55bbc5e4f09e6e58b9527569d2b9d698ab84f162e55c9d764cd8b182a9daaae4edcc68553c231c9d2a289b93625c1c6051c1a60498113042850a15ebce6c7a61f10e9d3940c14d8f4c9223e1aa6447c26a64911f0aa3429b1e5e3578b1c3c3b60c597512470b62c5ec4db4a053c3c33d4b10d395ee4b65448bc22dd0a3def0ca584e4bb9ef19a584e3a3c3dd8b7428d873571b1e6870b353ad4b95b12ee2818e8f0aed4c42cd57b56a6b2a246e11aa060a3ddf0ca984d4db5df1aa984d3c3c3de8d7830e873969b1e6468b3336ccbb12a4ed4bb8e3489f8544913f0b62c7b8b2a4708eafc38d2587de123f0be1c783b42cd4b95afc38d2987be143f0be1c783b22cccbb12a4ce393a3d48d5030d3936a45a81424a12232e8509b2e55ceaca4dc27870f1ae4e9424e489b9b3665aa143caa92f09424e489e1c3dc9b3b4978a75aa5ec539b062c48f2f1c3e93714ea1d52f1b84939227978e1ee4e9b1a2dc1c5031c1a50294093080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p4 : b4.all test = true := by decide +kernel
def b5 : List Entry := [(1,430,27,0x408912a54ad7ab66e2a361e335c6c2f4f9de06c464bb226c08ba14c0c1a2566956e335c6c2f8f9734c49b024478c551b0b12265e1d7860f15394ea51b5c6480d84d383064e5ebda6480d85c183869b9f2ad8f17b16ad5cd94361b2f0eab122c51e3973244c1b0e4a98361c9d306c33f2a8c1b08b5a3c6be3e75b172ae851ee32686c3c6450d867f19523611aecfab1eac48b14f8f1c3552d557275b173dc64e0d85c9d7c78d1c6254cb03046f5ab557154a1b0957875c196046f3b3e2c51839537c8c1b095b595c50d8453e3ef0c1c6c5cf4fc8fc566eb12a4569d5a2468f767dd99762cd13ab7af6fa2a3613ec0c1c6c7991a2ad8bb022c89922d2e7d4ad6b8a891b09a606091cb56981825f6551385912345ad3930ecd193f7169d5870689b569818257efd6cea5c6c24ae51caa74cc37d5497856891a5581131c6553585c1838c89163aecc97764dd9f342d71e5c3d70a1c30353a34aef1aaea613bc2f88e3b3e6a25ab9c6b92f85d9f3a69b1e18d0e360c58cd2b372e718ae661c69657c33f8c6a5f08e5a3c4bb16e850d18ecf9e32d4eb43869a162a5ecd9b169e1e3993a99387275727097767f2271169f1324c91b0e4b923612f7db1e6c5cb061cecfad1eb460d762cd58998da613846658a64e16a5dd9f5a3d68c1aec59a6870a9d136ad4fc6b3cac23dd9f3d6a22e18b831e1cec58ab569e2b1445c317061cec58a767cf3438d0b157668c9360618126044a10a142854cd8491c2e8d16cd8491c2e8d157264c50cd1c59b092385d1a2ae4c982ecc992233a74e3cac55bc79586b98f2b096acac4246bf3e7a73a3c6958b1e2a950acccb91277ab6764c9612e72c7533096131433b264b0917860e1eaa648ec2e853a3c6ab50ea6612c2f0e187468f332ecc8932572e51d66611c245c993a62850998c4e4c9130f8d362479a156870b0e48312062880804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p5 : b5.all test = true := by decide +kernel
def b6 : List Entry := [(1,2350,23,0x40a142866c248e1a952dfb9d29617227d4b10d3ed4e9c2a66a54b75b3712470a41818fba3cd4eb83270a9acd8491c36f3612470e74a48e17225b877274e372a7cccecea991c371c9d7070cd53620e39d0a34d8f360c59b612470ba34e4c9b30cc992233a34e9cf158a96cf24561247283a30e891a14fcf8f0e7af5ca3426b91261e8d335944913b0b326488bf1ed4a9d3f76edda142c7984b0ba3448c196a44695a342879b6aa612460ceaea88e1b1435ab13a1448d3930648b52a766dcbec60dc2f8d18b26347c21c6bf1efce9f3d766d6bb36c9d2270f764e4e13425f9b32497871ef8f1fa0f0c56cec491c2cc99222f0f1dad7ec9d74b0d8be2beccd9334bc38fbec38dc2bc79f2576850db5b12c249f1a2265e187c7cf5078635b31117a7de1e3a35a15383a75ca1435998470b9326089d6855b121cd8f34385920c4818a048912a549f3eb7b3aa36160449597e6de183cdc9fa3623235e9d3f38d887de9f7ece6f36361e336c6c2688f18aa3616244c9b6e4de181af0e9e6e7d38f0f5ad59a89c4278ab119644cd2e14b87ac1ac0c30224971e1c54e5eb97aa372a7cc1ab56af556045b957874f9815478d3243095e32711c3c6b92384ef1a64e616a74a91a7c64e21878c90330bd1af4a9d767cdf1938d61e33c9cc26fee327309fe35c9ac2e4dbd3e7589522678ca71b0b70edcab73e4dc183472d6554ed61a99553ab872aa76b0e554ede136e0c9d6e7cab02263ecaa9f09ccaac44cd2e14b87a60e39b1e6c48b0c0d4a9d1b2d4e95bd1b6a9e1b086e2a5d4c3738c6a330c6c6fa87c21d70f1ab830c2bad4ba985a953a39d0a3cecff0be2bbc538ab5f4e3c344e365c6c2f87067830f091b5b8d571b0cd7225e8d4e3de0c1c19e1e3a1dd9f6854e19366acd9b2e938b575b270eb93a4e134f0f1c89abaa138676b6364e1d72b09c26873c3c7168f0cb460d12fcf9b3b6ad5a78ac5c62f1584e445c317061c29d9f3c6f8cb14f0bb3668cd96a76e5cbb8d38afe2f62b4b850e7668dad1e2468c6e7cf353ad0e192a4ed51b94ef44d72a9ac3c6b95385c895c3c50c1cd833b3e6ce99b97a2655629fae4d27875ca9770ad12ecc9b1ab878a6e1c60e6c19b9f3a4cd363cd0e342a5981860498112880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p6 : b6.all test = true := by decide +kernel
def b7 : List Entry := [(1,8494,4,0x50a142a54ad5d8552470fa96232f0e9fb7eb0aa585e1d3eccdb1324dd1a3d9b092386dfa9623ed4e99cd2c46edfb9a48e16a74fba36e0cba3c699932e54e54b97ae5e8f6970a7e6c7ccc620e9030e187da973b6f36124709bb71f7615130eec2a66118fce8fdd8c41df0e3eccd936c19b173c56ddbb76aad8c22561fac611c239e0c3ba3ec2b85e9d2a2859f665c9e6c248e1664cddbeac604c26df1f7875e0c7c39b063c72dd49d3920c0ce857c8e21c72dce9c90606faa611c3f5588e0e74285b72e54fba3cc89ba366a5cbb76eab12accb933ee8d0a1f72a52c2a9616c5d8932a7afd5ce9491c2cc997f69c454fdf6c5df1f3c72e3a3ce0e1a16e44b93ae4d992c609119d3a746acf2450f85d1a254b67922b092a0e8c3a2469f9f2f42c5048ac562450f85997666c9913363c9158579f566c5ba3449e18381e852a0c158984cf2b0d2c26561613289c225c9d3ee4d9968548936c5edd95625f9d3f42952c265616c5c9915624cab362dd1a30d8934385850f3d5af5cad7a5dc7e747d47625e3c5ba367cbba1460d12a542b52976e84b72248991f435b2a530b52a44593746df1f2ee8518356184b158f30961b77d8c258578f167fab184b09b2763cc2586ddf6309615e3c59feac612c26ec6134b0ed6309612f858c25848f5630961364cc98b1725d096e44911f42aa7139124459d7c7dd1b32e853a306891e8f5ee5caf64ceb186c9964f0d93309e1646893922649af16fcd983af8f1f1f42e5099d611c2e4c983a45b126c78bcc3e2bb64ce8f84eaf3e3ee6b64cee13adcfb63c5c3b42a5ab56bd6258a851b563e91d87db274b08f14dc3bc3a64c3322ccd933f433b12470b32646ed1d70b11c245d1b3ee0cbc3a60d122f42858afb6b62584bbe3ef0e992249f1a7860f342ad0b1c1c906240c51010)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p7 : b7.all test = true := by decide +kernel
def b8 : List Entry := [(1,16686,17,0x40a142a54ab5ec612470fc8e2347de1eb11c435e0c3b33092387ece64709acd1c46db1e991c41db062e72a55b7f6692384fb63c5dc9d7068e393664b54ad5ac612470e76389616a74ce696236906062f358491270b93226c4b10d7875e0c3c72b54ad9d892385c19483031c2ee8f1a8f5d8592470beb2a9617274ce732c9613733eb2b866616470b93277ed265b09c746cd4cc248e1998552c2e4ebe3865f9b7468f1f1f30f8984911f0dbde6447c27dd1b357f79951f09f7275c9b323c3dcaff6962587ed2c470b832e8d9a3e71b1e48313070d7da9d6d8491c2e4cba346db9f6c79b876c18b962b52a55b7f58c2385e0c3ef0f393274e32345ab54ad630aa585e1d7468f24187035bb7bbec2b86d5c99858ac29030c14763ef330ae17e747b60c785eec620e7edfdbe8c617c78f9c6468b31325599b665c998254ab50a55b5614470ddbbdeb629846b70e7cceac288e17264eb336f0e1e3460b93afae692384bd7af59e5121f0d93243e13932888f87b9941f0997461f1c34ccd9e3f5eb5db26447c364c90f85f1a32f0c1c7e74f2f1a7c787665c992af1ebd0b9330b2385c993b3309a386ed93309e11ae4e997e6df1a3c62e5cc26611c2e4c983ad8f123e3c9d0b9accc2385c993ad8f186c48bcc3e2bbacce8f86e3ac223e17264c3f3c7ceddd6c987c27579f1a3e85cd66c475b1e30dc9b6245c3b4385ab56b983cc2585d1a30d4e9e68709352ed0b1548312062812244a952b56a5678ce71b09b6a75899347ab52b3c6660d878ccd1b0f19d436174284a71e35b9f36d4eb13268f072ec49953952e58a772be553a661742b2a8c1f0ba14b44ad1e343be3e74d9a6265b173cc4995af56d7dc64b6134f0f1d0f6bee32470fdc64d61fb8cf2c26fee311f3269b1e2f4ed68daa361d1b54cc3a36a8f86cad123c6877c7de1d3dc6992d85f1e346f49dc1b0b63cdc3b53a5d8992b6aabc3ad8b9ebbf7192d87ee35cb0973bf6588fbe3c69899625499c2cc0c3024303302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p8 : b8.all test = true := by decide +kernel
def b9 : List Entry := [(1,65838,30,0x1122468c60f8a71850e061c8c1c0c269b121436eda60e0613aa18381877307030957e74fb624a1838186ed260e06132bc5ad125569d5e7c68f6c5c3968ca0f8ab2890e061a941c0c268915bbaa838184ea860e061bd41c0c235f9d3ea1838186ee2a0e06132dc9b52235a9d6e7ca970f6a3ccc0e0610ed8bbe3e61b127c68b2e1eb850e7870a0c991264f9c6943018453e347ebcea0c061f67180c254fce3622e3de1d1af0c4cb349a30184cce34a180c36559b526458a135efd7b3592301844fbc0c061324cdaf16553975e7c7bc3a35e180ed8b143952a57acaa43018493e347e7ce60c061f67180c234fce3621e5de1d2af0c1c50c180c2f0e14a952ce2a8c06133595486030d9666d89926488cf9f7e9346030d9cd1180c2444fbc0c06132dc99b163538f6e7cbbc3a55e1838a1830185e1c281ea5db8c2a60184c3e347e7dd6980611f3f7307030877e3cf9da6aa6601849dca6aa260185c993792a60184998233e7d260e06116b44875a3de9f3a34adabef0edc562b4acd8b1ef8f8a7861f1a38d8bb624d8a16191265db8c2868184c3e347ebedaa80612f5ef507030877e5cf9d96a1a581845dc96a1a48185c993752868184598135ebe2a0e06126d48876a5de9f3a546dabef0eec962b4ccd932ef8f927861f1a38b87b62c5170a5c307069d3a34c3cac4f8f9cb903050984c590142613903c795869c099a56126fcdbf3a7da156c5da1c295c0795869d702656126fcb9facac46c48db903050984c6901426138d8bb6284b280f2b0be3ee8dba246a6690142617c69a14396ecba306afd77a54ed33c02616c50b995e7c6ab36ac48b2d326dbae03cac26df9f3b5c05138449cb75c0f1586b9a02b096acac424daf3e36b56b76f8ca02b0996e549bf3e5ca653405612ce8c3a24e8d9a9936cf14c026132f0c2b36f0a2f3e74e2b12bc68b0e3c546ad5aa3c9626e7e75baa0792c22dd1b6e7c7ba30e851a6e4caddb3c4090f84cbf36dc9be34fc79f9fa40f25878d204b09a6e4c7b73e55e1d5835e183848b879f1e7ce9f4eda26965615224c916e4db127e6df1a1629b957e74f971b76d80f3309daba40a9984abf3a7e780f330bf3e5ee5db2fcdbe347eee94c07e12b574a60570957e5cfddd29815c3a533c184b955e7c59930b44ad3a347ce9a0287c334060f86fd33403e15a24e8d1734050f85f1a3e2a680c1f0dd9f4cd00f845ad1275b951adcf979a0307c376d9a03309d6e7cbdd9a0547c2dcb955e7d69d1a3c3dd7c7e7dde34815c3a4f01f85b872e647be3e55e1d5835f1a7860e164850656ad52e5c798484c2e8d186a45f9f3a56c812130be3470b928f3e7c0ba86e1b2980dc3754991256c817530b52a7458d9b72c818370be3462e590306e17c68c091afce9f2f36bff3c07e12efcf9dbb03a79385f9f3b76bda818549c2e48987c69f9b2afcb9fb603c9c2fcf9d3226bcf02ea61bb8d93c184cb52257fb278309d2ebcf8daf54f03d84baf3f5eeff54f0613a5d79f34bc68b5c287d69a0487c3340a0f86fe33403e16a44e952734090f85f1a3e4a6c0ea83e16a54ed93403e11b340a0f85b953e5eec0ea83e1af8cd00f849b52256681d530b52a5d78b5c28eaf3ebc68f0f75f1f6855e1daf778b20370d93c0be15e1c7992ef8fb42af0e8d7c69e183852e4d030261315da156c5ca3e3ef8d5c9a0604c26261f15a9a0607c261b125c287b62e51f1f7c683be385ab54ad3e5d50245e116fcdb726f8d3f3a7eecfaa6807c22ceb73e1cb95253df1f987c576681d1f0b72a75b9f2e1cb2e1eb06ae1490a2c383075c9972a3cc627a7e756fe0798c25de9f1ee893a1469e992a746989f3ec80d1b0bd3a7c6d7afa4f00d84a9f9e03c6c364f00d846bf3e5c7ce9f640f1586c80d2b0bd3a7e7be3e686cd9b3e02891f0be34acdbd32f4abf2e7ce89b2980dc3640f1586fb202b09fb2070dc3c5900f86ceb6408e122f4a977a7ceba306959b526448d162ab57afa6302b86fb336474c60570e903c961b3a5b0138449a666c8bd32f0c3d1a74a93aba40aa585f1a2afceaf1a7c9272e3c39cb932e57a7940c27849bf36f4cbe34fc79f9f5f4ca7830931ef4f953a34c577c7e7d7d329e0c24c7be3ef8d1538d89362e98396b952e4f97540c17845bf36f4cbe34fcb9faf3ecaa78308b2ef4f8d3a54c4f7c7ebcfb2a9e0c22cbbe3ef8d0d38b852e1e983a62c392144830304)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p9 : b9.all test = true := by decide +kernel
def b10 : List Entry := [(1,524590,18,0x40a142a54ad7ab5e9b3a5893071f6258869f6a74ba41838330922261798491c2c2a923876612470973e1ac6124708e9b65291b846b912e4d997831e1d3c54e54ad52b5f9dc491c2dc39f746da9d2e5520c0ce0cba3c70d54ab76ed8e2226158306b70ed831f6c78bb0922261bd3a7612470a60efcdbd1a3db173e1ac6124708e9df595238473a14e8d9a7831e1e3a72e5d615491c2d8b9f3d7b76124709fb6db092384deec248e13ed831e6a5cee8c248e13972e4eaa6611c2392061876fe8faa8e16e5cfdf6a5de9f3a71d0a746dd1e3456e54b97f76154b09f6c5c6360c54f5fb52dc48a130ac9225614913cac2dc397f7448ac25560d1935c48d2b08d483030f97f4c915853061e3a97d22f0f74a45615e387fbdd29611a2c51fbed8bbe3e78e5c7479c1c34e44b936e4e992c44c4e9d3922b146792c561e6522b0ab12bc6bc3a65e1838bcf87566c58f147af5ead36c9d74b0af0e3f5b123b0bf1e76c4b10d6854b9f396184b15db1e612c2366d8c246e11b358512270b0aa44e172457877e5caae142578b5e347cdb1848dc235f8f367fc7984b0cd7e3de8d3ee44b922e4d9d3262c5d6856c4b10d7c7de1d32f0c1c3c3a74e7428f56b97ae6aa247617e3da953a7cc5d9b64eba5857871e7e86b6248e122f0c1d5d238dc362f897871f62471b8578f3fad8ba585e9f3a35a15385ec5c972e83922247d0a94491c2d4a9116e8dbe3e74cba14e8c3e387871a9d72e578f33ac258666123b0ccc2456114e4499faa98ec2e851a7e6d78b5e3479f987c533090f86fba366979f1e1db176854e981cd8f34385920c4818a048912a54b37af56b33e7f18d45e1c6da89c22550a161d60d5c3cd973439e9f7878ef18aa961e31c469e9d3254e5caba62e2b86f5a5c2873d3e778d31570992ad8b9c6c7991a2cc08b030303302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p10 : b10.all test = true := by decide +kernel
def b11 : List Entry := [(1,2097454,17,0x40a142a248e2b75ab5bcea491c2e850b48303173ee8f3a366ab5bad6ecbec248e1612449c2bc68f122d20c7c3833c3a7dd1a3cccbb3364eddbf69491c2e448b3ee4ed6ad7e6b91365291b85c891af871f727520c0c7999726e4db83464e5bcd8491c26eddb9d3a72418187d48e21ce850b3ee8f3a366addbddf611c3737616470a40c30ec7babc6bf3abc70f6c18f6ec620e2cfb32f6f7d184709f665ce3336c8d13b972fdba58491c22e3eec1e661de960cc22fdde96308d1fbccc0f843937c38fb62e31b063d7e6cd9da248958747d62b0b32e4fdd292b08b149030f58386594b86e1583069fbed8bbe3e78e5c7479c1c34e44b93ae4d992c6094e9d3a34c78ac4bc5d07461d1234bcf8da16122b15bdd2287c2ccb9f666c9bc922561792287c2ccb935e7d59b1665d1a24f0c1c0f3283056279844ac2bcfab362edd2dd84cac2d8b933f4b06958548916e4db93a65d1a30d890d6870b0a3c3eb5eb9854a1d85d0a3068952a14ab4ba98511c32dc89323ea50e2f0d53aea615e1c78b7428bbe3ee8d93306ac60c289613162e4b7226aa542f0b9122dd0a3af8fba3665d183448f56ad9d8923859932e4a8589b6f3b124709bb4b8533364df1f1ef0e9924f8d3c307ab56cec491c2cc9972542c58962beccbb3364df1f7874c927c69e183c34e5cb933ac238584716f3308e16e5c99f99d611c3f4cc2384ff33308e13784cc23849653308e1644899a7264e98a0c238a3ccc268e1bb33ac2384e9b7c7c7b62e4e95f7275f1f6c5c9b93664c3e34d891eb97266314c8e2ca6611c2c891334e4c9d31426631529984c7c2d8b93726cc987c69b123c1da1c2c3920c4818a048912a56ad3ed3f36f8d1f9c6c43e7dfa5c66b8d84d33266c6d26e4df1a3ef0ea71e1cbae1c78e5cb961d3313e3e6a9b936c49996c5cedcb1672751330cf762c99b7c7cd4fbee4d8b7a7ccad12d8bad1e746ae1c7ad71a648e1e34c9ac3c6992d85997767cd93e34c9ac3c6993985c9d767cdb12664d5ab53e7df6c5de1d1a2cdbe3f6ae2b12b166df1f1e29f1a3d6bee34cb09a5c7871c2cc0c3024303302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p11 : b11.all test = true := by decide +kernel
def b12 : List Entry := [(1,4194606,24,0x102850612c552ddbdd8552c31e66efb09619bbb09138449e1c90606bcbc73f3c3de8d3bbb18838b3eccb95666c9dbcd8491c26eddbaba30aa584ada61244ac36309238470a7a35e0c7879e953a2d9973eccd933972a5cbf3beaa66308e4819e8d3ed4b8c2a76dce9c9030cfaa491c238fdf9d39206192e4fc4e212bc68ffaac42d60c1c7d9972671d0a7479d1b356edcd9b4b091986752922561d2948ac25453c3c71787481978e183e94b10d167eab32ec4a93b8e8f383869c897275c9b32488ce9d3273c562798c54bd8948932acd8b60ac56de6132b0bcc2856162548937e5d78732fcebf36bc59f746850d1e7a3cf9f32ea1b86c98e370d93306e1a4dc4a44993c56c997530b52a7458db9acca1d85a953b36c9983708d7e766d93306e11afce997e6df1a3c7cbddbb726ccc284e1998549c2fcb95724570a12bc5bf36f8d1e3e66f5b5e2df9b3f33ceb185f9f3d33ac2986fd07448db52ed4895936ccc13844af16fcd9ff26758c2f8f9e3542ddb5e2cfde99e612c27a66144b0bd2abc5bf3c7c9cba6638bc22dd0a7478d12726dc897244c9db976ed933cc61bf6553cd84bba366970a2a64f5bb266d8c354cc1d85d0a7478d1bb29998c32e83a24e48ae3c28d3936656893abc5af3e347cc3e2998387c37e63b13a146cd4cf303e1bfacca0f85a953ae8d9a3d4665111f0916e4db953e5eedeb72e83a24e488a7224cc9989c425c99366bc99e630d533ac6196e4499746cd2e147978b3abcfaf1a3c38e9d36edd9bf593138578b726c4af0ee0d193e3ec98e370d7b27997c25d79f1f64d8838d1cf0f342af0e9c481920c2812244a860d8a7aa60e3616e5cfaa662b55306c2753971e1e7aa3629d5306c25de9d3f3aa60d8569d1ea9838d86ee2a9836132dcf97bde3c60d84f3d3ef4c9dbb8aa60d84caf3e9cbad3a3c38db96a5d3a9d6ccc32d6891afcf979f2d6891aecf9337954d17869e553a661caaa4bc2b448d2eecf9bcaac44c5b8326970a5c3ceae3c38ad5b37e9e58aa9e1267ecdad15286c2b870a125de1e3655e1d7069c1938c090660446302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p12 : b12.all test = true := by decide +kernel
def b13 : List Entry := [(1,33554734,24,0x102850a952b57615491c2f0e9fad7fd6154b09f787599b48303137468f66c248e1ad9b892385a9d746d20c0ce8f1a664cb953952e5eb97a3db330b611f331883ac1a7da973a9030e18c2488985e612470db8ec0f883b0aa48e17e7478bcd8491c26cf8c998491c23afdfb6f3ac098696312d1235e758330ad1a326758130af1ab860e163cec7dd8544c3bb0a9987ddd85708d18fce8fdd8c41df0e3eccd936c19b173c5674e9d7985912b0a2562664cbfba305612a513884bc3ab06bec2c561a6760ac25d5895e1de1d583559b167c78a1964cc098560c1d3a75e61244ac33b08958749d82b095666c9d33b0561562578d566c5a60ed8b9f1e2920c4c3834ee98284c229e0c7c39b063c72a57ab39e0cf91c438e9f9d9d5323847360c5dd0a746ce5f7d8551c37274cc2c8e11c9030c3ba3eaa385e9d387efb53adcf977429d1b2ac89ba3c68b11253a74e60ac53296312b123458f147af5eb91e67585b0cceb096199d60ec333ac158452f164c93f36bc68fd6660ec2fc797998c41da153a7cb52612c4f30a2586bbcc243e10e563b03e20f2d8271095e3570a5e2d7871f1d81f1077e3cd9fd9e612c3b30a2585b953ecc8b3365c992a55e66310768549be3ed8bb62458f0e9d39d0a3d72b5eadab0a1d85f8f6a54b9f255e3fd33ac615e3479fa1accc23848b6245e61f14ceb03e15e7c7eb33ac616e7cb876854b1dad4a5d0a98511c2d4a911f42a614470b52a445ba364df1f2ee853a24f8b1e1c6a756ad766cd9d8489c3f5939384d3f362578b5e1c79fbded8c2584fd8762bee8daf3e3dd0a3435e1d6854b921cf0f342c7120c4818a048912a567878e54a77af53b93e7e58d33e15a2458d4c1d70f3a6cd0e6e7db1e2f962aa785b972656d55a7a62dab85b9f2fa658ab849957874dbc3ce0d1c2cc08b024303302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p13 : b13.all test = true := by decide +kernel
def b14 : List Entry := [(1,67109166,18,0x40a142a54ad5abd79aaa468f846b0aa48e19ae44995e2df9b5e347877c38fbc3a7920c0d9b092386fdbce948bc335e0ca52c43478b3d36b240cf0f0cf52c434fb9126734b11b6a74b95a95ab5fb2c2a91386c6154b08d12f871f7874f3336906066264ab32e4ce54b976e5d8ec0f883d95a25f9b5e1c79f6c5cf2c1c35206196db6124709bb931f0e3d6e3b03e20f6b09238478bcd8491c26d20618f469fbf7edbceb0261a5e604c2b44af0e35e758330ad1a32a6312e143858f6c18f479e98706b9bdac2d8520618fcf0fdd8c41de8d3eccd936a5ce95ab9b0923859932ec2a92386fefa30ae13eccd93cd8491c2cc9972b5fe6124709fcd8491c25efb0b222619df4ec23853077a34786fac611c238fb336ccb93bf7db612470b3266c7bd1af4fb52e55e1e7830e9ca972e5f61548cc34b0aa5846be1c7db173c9030c624cad5bff6692384fb63cd8317bfee8aa584fdf6c79b9f2e56ab32ec4a9338e44b936e4e992c608ce9d1a724562792287c3b3c91584baf3e2c5071e7abd6af5d21f12f1e1cf9e6870adeb9473512470916a54e9fd9e5d2c333c90f843ed53c9615c287cddac48dc235f9d7e3cf9ea39d8923848b42a70b8e9d3a34e792287c2f2450f86aa48943e1ed2287c26599b22bc6bc3a7da1539b3c91585b9f2f3178d792287c3b3c91584bbc3aacd9c5e7c58a0e3cf56af5e67921f0872b1e6cc91a3e11b3664891f0f73243e13226c9921f08d7e6ce87af7715534b0b12265f9b2abc6bf3abc38f3f5da157c7ce1ea146cb53a568b42a72ef6c289613fab0a2584edcc5e612c279b9f6a74adffbbb12c27de1e7875a153864c3336cc8971c4e75cb947099847091a37fb9984f09f726c9b92264eb42ad8b981cd8f34385920c4818a048912a59a95af4fb3c66da584db7261d70f1cf4f977879e8d2a76a70ae2e31552c3c63889977a74a993956e59e15c464e53b9c68dab85e9f7a64e363c6ce956c5d9132cc0c3022303302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p14 : b14.all test = true := by decide +kernel
def b15 : List Entry := [(1,268435758,20,0x10274e9d6eddb9b5a651386b4ca270a89144e16c5893930c4a91131aafb6265616c488965e1fd2b1151afce9926fcb9f78ac542b7982b0986c48b3f3f5958849bb166dd97e74f913136dc6a54bc91584907274bce9585a152cfcf9db2978ac2bcf8d32ac4ab362e83a30e893a366851e1f5ab57b26487c21e3d7976ac6122709812b852f16fcd9f1f64c90f84393972efdb6544e13af8f891f7ebd954c3e10e75f1f16e8dba1468f128f5ebcd932feb262b08a32fcd9dfac989c226c9964f0b224ecd9a7c7978b3e4da151f30f8abddb26747c2749b42abcfaf163c396a3428d0b18512c32eca943b0ba3c3fbb2a5308b7428d186c5999b2648ccdbbad93a3866eb64e4e112bc5997e6d7877e78f8fd6c751c33686b63aa617e7db1624e4c0f7225c9b32748d0a1366b0962b18489c36d79f16e4d99b18489c364ec258578716ccdb73e4eca98270d951c4e17479c9b337d79f747959b16e851a123da9d3049a916858a978f46851a13e5cb61448ac2e8d0a127e950d2f0a9122cc362cccd932466c3716b6226e1a163089b85c9930cc933364c4eb6623a46c37150a163091b86ca8e370ba1468c126a444b53ad0b152f60f8a95931c3e1a14ac98d1f0d93283e16a54eb3364c8be3e78d593243e1b26507c2dca932564d88b170f5ebb42a5addbb764eba9872b279b0b2245a850c6caa7c2e851824c48b42c5499a33428d1f73b27c265a9d2a4a96764f3612d9d988911a0cc933224cd975e1d78b5e7c78d1c906240c12cd9b2e938ab569f6d6e938479e0cd4bb42c567c49f59d5091f0bcd923e1b2a247c26970a2a7ac754270b52a5d3160e1968c1cb478db53a771548661181a9d16a54bbb2638d2b14ac78bad6a8bb2669a152cfcf3f2efc79f1274ddab56a7cfa6fcbbb2635f9d3fc56f1585f9f1f49d938dc3c50f843b60c5958f767c5c45c317065c3c70a3c6e9f19629e1274e7cf9fc2ea0f878a57530dfe365d4c279c9d121affbc635617428f353a578ca61f0a60cd0a960e347568d1170c1c7b89f1270e1a270662fb8c8cc23b8ca9670ad3ab448d18d83363cd0a961eec5bb3e5dd933668cb030c09302280210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p15 : b15.all test = true := by decide +kernel
def b16 : List Entry := [(1,2147483950,26,0x102244a95ab4fa9ef138d85e1d2a3671b10f2f5aa70aa0361b36736c91b0f19d43611625d0a364715501b0b12265e1d6e4caa71e5c3ae1c78e5ca7529dcc9d306c3be4e99843cbaa930bc22d68f5a246ba147589936548b62eb871efb8c90c3f7193587ee326b0f1936561b3f7191987ee32a708d3aac7ab122c51b23f7192187ee325b0fdc64d61fb8cf2c26cbb12a44cf1954d615c2873e3c72e5455340cc2c48956c5d70e3df7192187ee325b0fdc64d61666cbb12a478cb119fb2c439f1e384cb0c0d4e9d1b976e46917506c21a9657530bcba8661bea5d4c23968f121dd0a6c58f0d19c6aba98626b93a661e35ca9c2346360cd8f167224ebb17c2f8ab447830f4ee17286c22b8a9a5f0fdc38be15c3050ee365c6c2f871e9af063d1ae44bc3c7538f0cec5876858e19b372e718bc6618dc6350f8570f0eb830e762dd0a1878cb53ad0e342c54b9bad1ab4689954a0f8570f5c2863e3838f372a1cbd7b3c658a784cd5ad93aa2785e1c3c75d99361f29d71b0d9e32c53c266cd9d72749c276ce4ea84e1e35c89c27168c3a344bb16ecc9b4e3c397b366b59cb14c9c2ec5893cd0e352e74df19629e1766cc950d9278aad9c9d4c9c2ec5893aecc9b891ae7dae4ee1e35cb1c264e8e18dc3b60cd8f176871a152c4d8112912a44a94e9dc9df6554f847653983615c387ba1475c1936dc3b63c5cad4cb1553c2dcb9526c08862c31c1c6050c44a912a59b35acf19da4e112f46977478e9bf78c55c2f4e992ac89b02230e0664598146060910a142852ad5b5614470ddd6950dc2e448d32eb0a2385c993af0e1e666da952e4e75c99d611c2e4c9d1d39d0a7c38f342ad0e1622906240c50c50a172c5cd54491c35fbd541f08726ba8923859932ed4a9d746cc9e9d5ac5d2470b3265c74e7429f0e3cd0a9cb8d8f3438588a41890314972e74e483035bad5a8d96a74ab3225d20c2953eb2a2709c485120c0cc8b13b2a609c3f5951384e2c183685c727520c7070a39226470f133a724181ab54762ad71d5d43b0b52a76caa73b09c2ebc6af0e3d20c2954c70986854b9f5532d85a973a5488cfaa98ec290614aa6c41feab11c644cb54a152b595248e1664cb9522e0ca418712144c5830e16e8f3a36e85182480804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p16 : b16.all test = true := by decide +kernel
def b17 : List Entry := [(1,65962,30,0x1021428d3e74fb961e993bd3091587add82b093e8ac46cc0d7c7061fab55244f2b0db666c9bf3e748dcd18284c2634b952b0da7985615a34ee9730561303342b11c2a3db17ab56bdb4912cac2e44997e6df8f3f7edd2794261b693cac231c98a5e284c2f4e2d1835589323e73a898561ef730ac267760c2b098be92cac2b448d18f8e3f1e7d99b26748dcd18284c262e58d1e30ac2f4fbd1a64ef5a305613032768914261df4284c24d59b1f7f4b952b08f787463e3e70ab62e2db142d366cfb691448985448a270bd2a51848a270987a70cbf36f8b1fb76efe2ba4261d715d2c251b162f7ee3528f4e172a4dc917260cd6af4da912a51f97acea891387bbd44b099bd8512c2631bd34b0b52254a3f2e4df1c7c58fab362ce89b972c58f289617a7de953276e58b1e512c2f4fbd2a64e936c58a75630561eafb18c22fa6311bb2960dc3d58c158548b13652c1b85c893664c58962ad62450986fb121308b666cbdfdac48dc25de1d28f8f937c58e0d5c3d70c1ce8d12152a7429572cd9b4f246c2b46893bc5258d87870f1b0f169e3613aa468932f8f9c7461b16746cd121e2e95ca566cd6e0a246c33ec70d1b0d8ba23616a54e8d563c5be3e5c491adc6298d8787171b0f1aae3613ac4a917c7cb99746c99c7460d449143617468952a6e8d9aab5665c60ac54b08958796112b08916e4cba34606da9f756795847cfb2934ac2ac48d563c59b7861f1f7c68e1d23737d182b0ba346342b16fa265619fbe96158469bdf4b8ac23df1f16f8d1c2a4db176c48b0a852a5ba366a6cda97184b162c244e1e58489c2449b932e8d182b6abe762e9612f5f1b154b0b32255997266de187c7df1a38744dcbec612c2e8d18b12c54a469786fb122f0df6246e1aef4a9d665cda93225f1f26f8d1c1a2d70f24b85262c392144830304891234f9d3ed587664df8c28661f3760cc257c3311d302df1a147e9d35113ccc375a9d2afcf9b236b260c0b098cae4ccc359e6158558b3795cc1984c0ac8cc46898f6c5e9d3af75444d330b91265f9d7e3cfdfbb49e60586ba4f3308a7262978c0b0bb34ac50b5a24c8f9cda261587ddcc2b099dd830ac262fa4d330ab122c53e34fc79f6a74a9b236b260c0b098b563278c2b0bb3eec59937e64c1984c0a9d928605877c8c0b0955a747dfcae4ccc23dd1b14f8f9a26d8b8d6c48b4b973eea8612161512309c2ec992614309c260cbf3af8d3e2c7eeddbf8aea05873c57530926c58bdfb4cc93b345c9957245c98335abd566449927e5eb36a244e1f6f512c266f6144b098c6f554c2cc89324fcb957c69f163eb4e8d3626d5ab153ca2585d9f764cc9bb562a7944b0bb3eec9993655b1625e54c1987cbea6308df18c476aa582f0f953066152344d54b05e17224e99315298ab54a18161bea502c235a9d2f7f6a942f097746c93e3e55f16342d70f5c2873c385064c9d1265ab366b3c91b0ab1624df149a361e1a3c6c3c5678d84da91624cbe3e69e186c59e1d385078da96aa59b35b83091b0cfa9a2c6c352e88d85993362d68f1af8f971246b718aa361e1a5c6c3c66b8d84db12645f1f2e65e1d2a69e183922860d85e1c294e9d4aaf0e9c9569833152c22661e5844cc2246b932f0e1817727dd69e6611f3eaa4c2f0ad122d68f1a75d187c7df1c3454d91b5537c98330957870c54c8cc5be4a99867ef95466116777cae3308f7c7c6957c70d136c5db142c3224b97326bc3a7295a614c58b0a13879614270912ae4cbc38609dcafad4ba984bd7c6a513c2d48936a5ca9d7461f1f7c70d0d3626d4cbea614c235e1c3132a53152a1a5e1bea50dc37d4a1786bbb266da973aa4c897c7ca8d7c70d0b5c3ca2e1898b0e444910a0c80202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p17 : b17.all test = true := by decide +kernel
def b18 : List Entry := [(1,67882,4,0x42851a34e9d7af68b143e16e5cfac1a712141e30a1f13c50e261d0a1c4c272e78a1f0e97143e13832e5c6143e15e3463f3af8e3f367c7b62ed8a1e0f3a34eb9674b4a27089d16287c3c6879585b9f2fc6988a99746d9135834e3a303c3a42831d1e345a356ac90f89e48a1f0de9143e13f62450f84e137468f149b34e2891f0df746cd245123e17468f5e7123e17e78f9d9a91448f8784891f09ac4e247c291448f85d1a3cdcab73e4dc9b7261c913a644df61c3e1792287c2e8d1ebec387c362450f85d1a3c72fb121f0b7267c697ad5af5ebbc6b63b875b174b0f1ae366127c6b88899746ceb42ae8c1c34bcf9728b8f2f1a3c3dcd2c284c272e74c1426130f8e1eb9f6960984e3a3c6ae5cbd6ecb09944e113ab089584893e9838ac2fc79ba78b0995849b922e4d993e75b176855d1a30d8f343850b56b972f5b7d858ac2dcb93e9858ac2fcb9b609c425f6162b0d2c245616e4cbb922f4ab912e4d993ee8d183a5971e58712145c3d60d183890a9d0a54eb966dd9afa4e78d86ce969e4e112f46872accb912676fcee1e3614e1cbf07e2aef4aa72e1de8d3a65d1b7c7ce3a30d8b1e34487d2a57347162b0ced2758ac23cc1cb932e30562a4ac4e44993a34c577c7f42b115387a74e5621ed8f172698396bc9158a27922b0c4f24561892286c312450f86e8922b08f0e7f68922b097ea248ac26fa8922b098384cf5c9da4f115847a60e71b1e2c4ab5ca55acd9e3544ac2d4a913bdf0e15867f171e5611ef46bd2a74cbe3e5dd1b2671d183d727693ac561d273cac3f6939584fe93e22a5c79cb8e8c3e38793072d73889c2b0ba3071d1e24685429b367d7ad618271187c68f3d3856e5939c4e138fcf173e766cfa8f4abd387ce991372e54af736b27630987a65a912ef4f953a7ab593a4761b2a9cec268bd7dac9d2c25df1f7c68f1c1b5971eb964e91f86d3f367ecaa73f0fd6553e13e6ac9f10d38b8f171e4ae56ad3ec9e2730cdb27889c225e953a7cb92ad5a78922b0d93c4e617460d172434e2e3cb878a4c1d3161c90a241819002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p18 : b18.all test = true := by decide +kernel
def b19 : List Entry := [(1,82218,2,0x112246ad5943315dbd4307c2bc79ff3550cc2746d2a7771794330996a75b9f3669a916e4cabc3878bd6307c4a0f89e50c1f0d4a183e134546bc387ab28662794307c352860f84d15794307c2bcf8d7870f0f50cc576f50c1f0af1e7f550c1f0ad1f9a88998489d1b6a8e75288e123c54d29878cea5309be2ac42cc9a7861e1d7878e5ed9e50cc27af5fb3c678d584cba306cd3c3c71b9f6a75a912b6b6794330bc387999b64699916e549974428907b56983315abb36b60c2b08f762dc893ee4e9b3260565518161a76e7e539e6611edc39f2f724984e2133edacf3308f767dc893275d1836a858ac8cc44cd47bbe5a79984edda7be4999849bf36f8d157e74f8f307c576d98c1f09d994307c3bcc60f84abf3a7c7876c5cf5ab56af5d61654cc2c2c899848e4c2c66126dcb95f1850cc2f4aad1eb449d3e6ed5ea5830ac2ec5b9127dc9d3664c0acaa302c34edfd9286616e55b873e5ee59c9444cc2d4a91e32a4cc26568f5a24eba306d50b15954605865df7d64ccc2dcb9f5a747df7d64ccc2dcb9f5a3c4dcbf3db872eb47bb3eb449d7665d1836a858a266a3d7af769553330b12264995974f24cc2b09314fcdbe34bc59f5a2569d1f7fc98c1f09dbe6307c27e650c1f0dda66307c26578b5a24aad3abcf8f0ed8b9e1b6a8fdc648e1235fee326b0ddbff71953856891e34d97fb8c47ccbc3ad0addfb2c47f8cb1197875a152669e187878e5ab57983315dc5854cc2e48957274c9f36d8bb2276af5db2fb0a998568f139b089984895f1850cc2f4a9d7d834cc34b0a1987da58330955e1c7bb16e44b93a64f9b6c5d9131af0e186c7991a44289162832254ad6aa56b3678a8c270d5392361e2a6c9c2dc9875a3c689376f8caa6b093e31a95c32ffe33ab08f72248bb266ccbe3ef0e972b52b59b3c67523848bb266f8ab1197c7de1d2e5459a7860f1c196ad52b4f318985314b798509c225f8f762cabf3afcb9fc5e614c2e48b93aecf99364de1c307ab4faa7686c32ea9c91b0d53923617664689764cd9faa73c6c354ed0d85f9b3e3e5cb9f7afeb654a616a5568c3a706d1a94449c245d996e55b933e24da71e1cbcb976edce99e361cb1a93c3954a2785895221ea9cf1b0a70e5cc93a7954a2785f1c26fcb9f1e26e57d6a794c25df9f3b548a198465caf954f29849b52efcf9daa450cc230ad9bbc59513846897c7de1dafb54ba9878db1ab0b52254bbb3ef0ebb2665e0c38e8c1b3d5a768b1b0d53ae361764cdced16361766cfd53e21f7ef5fd6a5d4c2d4a9d38ec99bbea68bc2ecd9f4e3c397a74f5a94470b52a44bd49e2caa513c37fbcaa4f09f6a758992a472aa71b0ed9545e14e3c3f7b655613e5c9d7daa794c3b54ba986cb52255e1d38eccba305dd9f764cd9e1668a44af4e9d7b5698551330b93261f9d7c70f7d954b617c78d1f3644adab56aa30662c9854cc3e64c1984e8d6154ccc2c48992af0e18367a5e554e9e11f3f2aa73f08f767cde556216689da9ff6554f84fd53b45e19f7eaa672f0ad12746bb3e6f2ab1131669b1eb59553b5872aa73f0bf3e6f29f113aa7c42cd363c3cb8cb55e9d3aff6552385d99762cf9b22572a9a4f0cfcaa9cfc23dd9f379558859334d8f362e513072c889221419004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p19 : b19.all test = true := by decide +kernel
def b20 : List Entry := [(1,33620266,30,0x40850a346287c53ae3a6143e1a47c4b448d48c287c3b9850f849d23e25a246bf367ceb03e2313d60d7c7ce0c176eb6ca1f09bb755f9ddcac455f1c26fcd9fb77de74a1f0e94943e138ac49d5e349ab36bcf8b1e1db176c50b46487c55ae3aa243e1c47c4d48959691448f844f77a43e116fcd9f3ac0f88c576855f1f38509dbcdb487c26edcd7e76f4b10d7c705bf367eddf79d487c38d890f84e332275b9516ccdb73e4cb87b91d81f1076c5df1f30d8a3e385970f5c3073a344854cb952e3cc62317213a24e851834f4f953a365429d2abd7bf5f4c554f0f1a525e1e34b49c2248953abc68727c4f893872ee8d8b7c7c7ba3048d5248ac513c915867d91245611b7449158479fea248ac26c9c4f24561892286c312450f843ed1245612f7449158479fea248ac26e27922b0f71245613f744915847f5124561364c592ad4a7cf9fc58e1b86ca4d2f0f18d89e1e35b11c2444b72a7468717c4f893871ee8d937c7cbba24e8c1a14721529f7182b118d2e9cac2707cfb5db099584c3e38ecd9fba74cac2acd8f164ee3a30f8e1a4c1db1714d8916852abdc612c4636b274b09c2f5ed76c245e130f8e3b367f69d22f0b3365c98bb8e8c3e38693075c3c92e1498b0e485120c0c122448d1a7183e2b4d9850f8691f12b122db30a1f0e46143e12748f8958916fce9f36c0f88c4f542df1f343455db5d307c276ed37e6f7331137c68abf3a7eedf79b307c395260f84d2d126d78b2ab4eaf3e347876c5db122d1ab283e2b4da890f8711f133224e5923e2bd4247c2344df5283e116fce9f36c0f88c57644df1f345495dd5d507c276ecb7e6ef5310b7c686bf3a7eedf79b507c38d4a0f84d35226db931ad4eb73e54b87b51d81f1076c5df1f30d893e345970f5c2873c385064ab54ad3cc62316a23c28f061838ecf93362e6449d32bd7bf5f2c554f0f19526e1e32ac9c22489336bc5872bc4f893872ef0e8d7c7c7bc3050e5450cc523ca19867d522866117748a198479ff2450cc274ac8f28661914306c322860f843ed2286612f748a198479ff2450cc2764794330fb2286613f748a19847f92286613a54694ad527cf9fc54d1786aa4d2f0f18d4ae1e33a91c2444b7266c5871bc4f893871ef0e957c7cbbc28f0c1c186a24ab56aa30662a58c53fd615330ad3a7d58f1234abc3860d8baf3f2ba73308f26f8fbe38693076c5c636285a252b56a630a62c58c55fd614370b53a7d99722546bc3860d939f5f6aa75309716f8fbe38693075c3ca2e1898b0e444910a0c80202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p20 : b20.all test = true := by decide +kernel
def b21 : List Entry := [(1,67174698,30,0x40850a346287c53afbc6143e1bf4bc50f855893634ed5d15287c255230a1f0ee6143e12749650f856897a65e951afcd9d3f3d60d7c7ce0c16f1438986e78a1f08caba1438985e0c3ba1588a9cb971850f8578d18fcebe387efdbb365d60a1f0bc3860893a5e287c3a5250f84e19562578d3aacdaf3e2c7876c5db142d1921f156bef2890f86fe2f243e16644d953b36c48d1f08d9691448f86c48a1f08d13dde90f845bf3674fd76855f1f38509bc90e261d9e487c2526d890e2617850ed89621a726d891a3e11afcebe387efdbb365d6121f0bc386048bc5e487c38d890f84e196645b953accdb73e4cb878f72fdc9981c4c260d9d0ed8bbe3ed8a3e385970f5c307121572654b8f3188c3d32546cca8f4a8d7e3cf9d853a557aebc39f9d2c49c3979de486c35f47954b0f1a3c9617861e993a5578d0fdce90d85787766cfed3a43614e1cb93163c94f9f61a50d84d2b1586943e1a49158893726fcdb72a5c4877a7469f78f286c35f4b9e2b0950ef1e50d853872f574b952b0957e75f973e3e7d8f14361b1e287c363c695878b1e2b0bc30f4cbd2a74b871b5a248a1b0c49143e10fdc491585d9b264a6d2696561b1c34ac363069584c293225f9b1afce973f378b9e2b0bc3076ca5e2b08d9afceaf1a7d589566c78b147214f9972778f2b0bf3e746e974e561383e7dc995fbc932b0bb364de951a75f1c3f4ee9d32b093566c78b4c1db1714d8916855ea5c9de5d2c2fcf9d2bb593a584e17af72a4feea48bc2ecd8b7a34a9d7c70fcbaa748bc22d99b2e4d3075c3c92e1498b0e485120c0c122448d18c1f14ea74f278c1f0a88983e1df2307c255f9d3e44d8a1b4f278c1f0bf3e6f278c1f0af3e347878d90f8b233164f183e15e7c68f0e4db176c48b4b971941f154a0e161a9e507c2a1848f86fa941f08d7e74f922b53ca0f85f9f2e1e7df6c5d69d1af8f96126e3543e2a94c553ca0f85b9f2a5c3c7a87c41db177c7cb0b5c3d70a1cf0e14193224e9966cd6f364e1562df9f3626bd7bf5fde327b09336bc5872bb4ef0d853872f5d787f78c455f973e65e18787468f2872a48f28661295aa59b39bcda3859937e7cd919f3e7fbc54f61161c6dd3bc3614e1c7cf6e1fde310d7e3cf997861e1d2a5de143832257a94e7e552a66116fcebf1e6cabe387d307a99198a7ef92a6617a74fe574e6611e34acfab95d3ab84abc3a3df1f38983936c5c636285a24f992ebe55286e126fcebf2e6c6be387d307995298abdf5286e17a74fed54ea612e546d79b65539b846bc3a5df1f389838b5c3ca2e1898b0e444910a0c80202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p21 : b21.all test = true := by decide +kernel
def b22 : List Entry := [(1,2147549482,30,0x40850a346287c53ae5878c287c37bc50f846993af3050f84c55787741f1155835e1838305bc50e261d0a1c4c272e78a1f0e97143e13831e287130e850e2613972450f877b8a1f09318bc6ab12acd8b1ed8b876c50b46487c55ae589af2690f85c91726c4d8f243e11a64ebcc243e13135e1db07c435e1838509db6d2287c26e6de9123e19b7bc90f86fb121f09c7261c913a6559b137a58868bb78a450f84ccd9aea448f871bd21f0993a26fb121f08d16dcab322ccd932e1ee479981c4c21db1730f8e36285970f5c3073a344855c9549e6122b0921509d127428d18852a54eb366cda9224e1ef8b49c24c8ad1a744f13a4361a75fbe344b095229cb87ef8c44ccba363c5ba3068952a55acd9b3aa251387be354708b12d4a9d23c4e50d865cfef8b0ac2344a71e1fbe310b32e8d9726e8c1a89e48ac2e8d1214721529f74e795847cfab8aa99584ada7984cac3a5899584e18234bc69586ca4d2b09ca5e34ac365269584e1d76655893636e9d32b0ab363c593b8e8c3e3869b174c1c536245a14aafb4eba584bd79b4a4697846da79848bc3a5891784e18138bcaa5871b154b09cc5e552c38d8aa584e1d7665991365769d22f0b3365c98bb8e8c3e386970f4c1c92e1498b0e485120c0c122448d1a7183e2b561e30a1f0def183e11664dbcc183e1314dd1bc87c44d50b7460d0d14f183858723070b09ab9e307c395c60f84d0a78c1c2c391838584d5ca183e1dee307c25452f16b44ad3a347b62e1db122d1ab283e2b5625bcaa83e17245c9d1353ca0f8459936f30a0f84c4b746ea1f10b7460d15252e5a86123e1bd4247c37bca0f86fa941f09a7261c9132b4e8d3626fa941f08bbb8a860f84ccb96da848f871bd41f0993626fa941f08b1adc9b522d4e952e1ed479981c2c21db1730f8d36245970f5c2873c385065a9951e614330941911e147830e18893264eb366cd6da24e1e32ac9c24c8ab166c4f13a8361ab5fde3253093229cb87f78c454cbc3a3c6bc3070a54a95acd9b39b6893878cea4708b12cc99b23c4e60d866cff78a8cc22c4a71e1fde310d32f0e972af0c1c91e50cc2f0e14186a25aa92ad3066279854cc3e3cc1984ecef306611e35e615330b922ec999362cabc3862a53a7732751330cfcaa44cc22d68f1ae4c9d7460d912b5323314fdf2a8cc22f2ba73308f1a549be3869b174c1c636285a25a994ad30a6279850dc3e3cc2984ecef30a612e55e614370b912ec599364c6bc386264b9772a754270d4da84e1caa509c24da972ae4c9d7460d891b32a53157cafa94c24efaa7530972a345be386970f4c1ca2e1898b0e444910a0c80202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p22 : b22.all test = true := by decide +kernel
def b23 : List Entry := [(1,444,20,0x40a1428d1a75d5512070faaa40e138ec59f72758552070b93ad0e167468db2ba40e1b74b29038459f614481c39ae90387dcd20709f7878e1b6a759512070b53ae0e3a3669b162f6e9db977ae54a2466118387a91a7dd1e6a75c1c6c58bba146948b726c4992b46ad7513481c3da898384d3d1a7dc9b6144c1c2e4db23459e1c3ac2890386f4b742bb5310b3ee8f1a654481c2f0eb8347199b6c58bdd9b6eadeb55a89158450e7879b162e7c7bc18e0d1c5235c9d522dc9b1266cb0a240e1615481c2f0e9c7468dde6144d2c3d30a2584d9e6154d2c37b76154b09f7878dbc3a72cdedd8513c27dd1e7870eba36684e29a40e1c55481c2e4ebb166f1513070b838e8d9abfbe2aa784fb93aa45b93624cdedd8c5be2c2785d9b327db1e687191a2d66fbcc289617871d1a3c65a9d6e7d99b6c58b952660958b342c59cd4491c35fed734709f6c78b6b9e22ecc99b3449e0c3a72eeac288e1d5d614c2c298b56144f0eb830a6124ecd9a3e4e96ac289e1e75614c26c9eb830a6125ab0a23875c9853093d70614c248d16d54c5ab18b5998530b60cd8f1a6c48b173b7673c3d61b8875db33acacd2b08a36bc59f787aeaf3e387bc1835e1d3862852a54eeddd6950dc34bea1b875a54330af1c3fbd695308b1834fb63ce4eb8385dc9b3458c57af3a74eb75cc91584dcca18561fb898ac271d18746cd53328661a667ccc2f0e9c5e3559b163050f3ed8f57b584cfa585c9d3133eca987ed665309dfb0994c263e9b11c359cca2587ece64b09c7261d9a367db1e1cd8316cd7512c2d8b1724c4999b366edda59e0c2584952b92e6616330eec183610cbc70f7429d8b18e8f167448d0d3f4b3c184b0ba3449a16386da97624cc353ac4c95422488183468d9b166b64ea64e19f9549938472d1e35d0a762dd9f3cd4b9d34d0e1b6858a93a34e953b976e4fe2a997c2b830e5a3c60d7429d9f3cd4eb438ec59b34d0b172b6b8c944f0f09e23992788b1aaae4e9bb56ab5d42b0f15ae56138ecfb93a29d8b37c64a27878c994f0f1ae49e13a71d9b3569b1ee32693c2d8f3438ecd9a2c5ed719629e1355b17954f0bb3e79c9d7668ddcbb72fcfb4b850e522dd9a36b478c1adcf9e6a74bb438d0b15266581860484b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p23 : b23.all test = true := by decide +kernel
def b24 : List Entry := [(1,2364,18,0x40a1428d1bcc2aa2587c6144b09d3d7985534b0b0aa40e1bd5ac6154b0bc1818709367de1e7874e59bddb0a2784fba3cf0e1d746cd59666da9d2e549d1a75e9552070b9127dc9d377b66144b09ebd7a6d2ca40e1f6c9d2c2bc3897e6c7d89621af060e3ef0f1c6a74b956144d2c355e1d38c289a58715534b0bc3a70aded98512c27af5eeec512c2f060e3ef0f3c3a72f3cc289617870f373ed4e952f79e6144b0bc3879d9f665cd93a37bb5311f746c9de7d5512c37bba944b0ba1438bbeaa89e16e5c9bd3a7dd1b2ae8f383868cdea346f47de6615c3bccc2785f9b3abc68f998c41cf95277a3d5b9330a9984615998512c3330a2785c9b26f4a9d5e347cc3e25e3c39f323aabc3ad0a9ca6e8db22669b066c79b172c60a58b362cd0cd4491c3ae6da387ed734709f2cd4a947478e9cb1675cdb470b52ae8f3f3e74e17366ade6db09613766dce9d3ada98330ad1af0e0c0cfcb8fa9530a2584a54b9f54c198463d1a57ec2a63094fb3a98c25cb547a55e14faac458e0e7429d1e3e75d1b3462cd9b7535c1853094a936d4e60f286c201620003629d01878c386fac60ac23850f7831e8d2cf0a3c3c70fd7a9deb82984a3a3c7d9163475895665cc33364eecdbb36ad7af4cc60f85b065e383bc30d8f16299d2919869719330e74a46617068c36285b3aa99f0ae14b832f0e39f9e7e6cb8f3e30e50d69512c35f5a544b0f7ad2a61726cd363cf4e1f2d9d2a2585b162e51c983ac4ad7ab5ebccf9a3e15e3c3b60cd8f1f285addfce95d2c2d8b1e35533a544b094a943dce94b0b83461b1e38d8a163f9d388d97a14a98abbd3ed8b9628f4e3930758951ac499942248818346cd1b166b68daa4e17a7cf3d1a74e15665cdb234c8b13b972a5bb96bc6138463d1a4dc9b7a7ca9d3d6af56e33712c25dd933ee4e9bab5abf1a62ae127ef1a2b84f86e34552c3c698ab849fbc68ae13e5cad5a36b878a270f16144e11c29e0c7a3599b26f4f977a54e9e3972e54a7738b4c2708c7a34bb226e4dbd3e54e9ea3c2b8b8d1c570f1a32ae1746df1f3c5de9d2ac899c3546e5ca6e4db62e78ee8ae2e34715c2d8f177a74e15644d91a2c644b030c0a302280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p24 : b24.all test = true := by decide +kernel
def b25 : List Entry := [(1,16700,30,0x1020d1a35ab4f9f3aa98d8677931b0e53a63613476a9de1b0ab14ecd1b1a2e71b10f6e1c3373e5f4c954f0b72e5ac59b393c99385d8b767da973a6cd3438c0c342c52cd8b3a3ca9385e8d7a7ce9c665cdb234c0c322cc0a122a4ed5a9f3efd1ade6cac2dcb15ade40ac2f158b8ade2b09c28dcb372a4cb871b4df97764cfb93b595887ab1628dd4b96eddab8f19886291a28593726de9f3a568f1a2a9617a74adab75716552b0957a74ff0f32561ef864ac27eaf163c5617830bbd2af4f9d563d48d162aaf1a62ae12accbf5c5656114ec59b26728d3b9a2b88e393a6db172ac89966050953bb738a90330d1e2a78cc2d0b1528b478c1aecfb93ae853b166eb56e324c6c218a71926861e32513c3c658a784a942f9278b8c93430b6285cb3b364e8d3b96ee5466218a46ba142de9f3a5cab22cc0a3a36c8992ad5b81b153a3c6880d84abb166f8c901b0934e3c3862f568f19329e1766c9976855e1d294e8f1a32ae17a74a97644dd1b605093e3ef8b1c354eaaa9e2c5e553c2dcb172ae4eb028e0e13726d8127068c19135ab52a9c4eb8d84e5ce349c6c271a9d6264a9aa96b8ca71b09a666d89938c4a939c6c43cbd6a55385d11b0dfe355c6c2778cd71b09b32f8f9cb7738d331b09c6a74db132dcf953552edae35c86c26999b3ac4cb73e71895269c7970e1ad5a930b6513844dcabc6999584b9c72758957224cc9ae1289c225899266ed58b3274b0d2b0bc1834ebe3e72bdce34ccac271c9d2ec4abb3ec4999563d589362c55cb95f5c9d33097d3274cc2c4cb52e55f1f3b72cc9caa30bc2e850b372f2a4c2f08b726ccad1ef8fad127468cb971d3315992ec59b5a2468c7c7ceb132c4a937c70d1660618146048890a14283cc289617871d1a30d8b142562859746c91aa54295df35614c275b176254b14276facd84b09bb766db05e2e982cac229f8f3e745b3364c950b3d66c258599336f0e927850e4ba8bc542cf95305e13af0e141e2dd0a746dd123462852a14dc9b30d8b9629528557274c362e5abeb9a89612ed8b1424c4ab126650892280801)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p25 : b25.all test = true := by decide +kernel
def b26 : List Entry := [(1,65852,1,0x166cd9bd7af4981b601c32e060a0708a26f4a8da336060c0708c7a34abb262df972cfc78e3f036c03860758070d30300e11bfc0c038478b7e7cf5eb20601c23a6bf1ef469f7851e0c7878e5eaa0601c23a5bf1eec59f9d6550038473c1871d127429d1e3460e9bb366ddbb77b28184f0dabd03ec178578f1c2891660bc503059586a30a6228f8b0e14fc79eb4cc93f3c5d895262cfdbb76ed4dbd0309958748182b0bc2848b3f2ebc70f78305312a4de8d167de1e396efdeaa060bc2a850e1e2e5c9976ef40c265616448b312afcb935a3052f1c347d50305e19d0306178462a1c2a65b03066118bc72f1a3c59f97540c17845ba147addfb77eb6ba650612ccc917625498f17364cead3b49e01b0af0e18b3f2e2978e163de957a34fbc28f063c3c70d183b265cf9e6958acc0c1a5613032f3d38fcf1d0e7e7ceb37b280c2b0967a70eba30e890c764cfba3c6ac80d2b0d881834ac26161c193e06ca1f0e70365612e1efd7ca06cac2cc9166254f332e4ec7303056130f4e3f3c7ced9bf9c0da385a95664cbdcadf6502385e952cfcb8c764de9c3ee891d7461d1e3438559bb76fd781b615c2d0a163d9c0db184bdfd3381bc2d4a3a24e85177478d312654e4aae060ac22abd79d94f00d85d120c59d0a2aec99a5e1df977e7978e3e62f40eb68e1affe903785a942c56bd7ff281dc2cc9072cc4a93ff381bc2cc9973d7a7595c0561146ac81b470d7ff4b20c2f0a1627feb64184b9e7a54e5eb9cd903184c1aaf5d89527fd93c184b9e5e1ebeb64f0612ebc3bd2a7072d18fcf9d1e36fd7af5efcfa66807c23661f10e9fa5300f85a947a706a61c18f160e54ed2bd9d50178550a1d9d501785d0a3c6af550365e1bf9c0da385a953a2874f9a06c7c21f39a06f08e6c51b063d7f3ca0470b52a772aa02f0ba14f871e345b34b15eaa048bc2a850e7478d5fd73811c2d4a9d6c78b122f36cd30306e130366de81130bc30226158453d2a72c730306613154089786bdace0491c248b0a7861e953838657b14c0c2384c3d3859e951afcf1d9b9d301b846bf3a5dd9a3f7af5ace0491c37738154b0b42870aaf1afce922cfcb9faf5ebddff481bc2d4a1d5e343952dfe703784bbf3e7af4ebd3afdb5406615a34ed53c03614e1cb8c3818b59affe554184b7f9d50612e75d187448f3b3e6aed7aa781bc25d7873abc6af3f76be754f0612ebc39d5e3579f343958a1f76bd7bf94d00f867e54c03e11a987063d6bfca07709e562978d1e1dd9a6648b1d6255d9f665c98b36465cbb76f180a070933f03250386f40c940e17060e1d819281c332030a0708c7a71e8d3a7e064a070ba3078d5b819281c303250386060a070987a70eaf1a7efdbc604c1c38c0e83871b200709cc66801c25aca600708dacd4a372cf46952e4cecde20641c35be9a0070967e5de9530f4e1d5e34f9a5c317065c7870a1f4c0583869819070d3b74e05d2070d303a0e1d29801c27299a00708e6c19b146c78b634c00e12a48d17c69801c24e9d30260e126fcbbd2a7ce8fa602c1c34c0c8386bd33c00e12ef4a9d5e1d78e5e7c78d172e06ca070cfa60281c234fcf767cd40d940e1a70245038494d80d281c235f9d2e7e6c06940e11ab862e0c7afdf9fc5300385c987a71e951a74bbb3ee8f1a1c2abd7af4f1815070c0da40e1e31801c269c987a71e8d3a48b072b76ecd80f301c38c0d83871aa00709ac66801c2597065c2971e1c30e15bb5605d4070d30360e1ca9801c26a99a00708e6c19b126c78b14398d300384a8dfe06c1c3ff100384d3931fc0d8387fe200709a7260f1d2f571815070957e75f973e3ead7ab5f1807070e30280e1e31801c2707872859c983b771a600708db5fe300384f3930759922f8c0a83867deff1801c279e9c72607bd1a76f4fc67801c23db873cdcb33245cabb3eecd139b3e6cfa601c1c34c0603878a600709c2e1c60e7260eddc69801c256d7f4c00e13ce4c1d56287d301a0e1af7bfa600709e7a71c982ef4a9dbd5e99e0070975e1cf2f1cac50f1aecfbb34ec98b375ebd7a755f1f1360d6eef103ece17060e2f1a6978b1ed8f14974c058f845dab9c6b02984a2f1669f9e1ee4c3d38f469d25566d301a3e11b72d719c096124bc69c7e787b930ecd14762dc9d361cf96b776980d2f0d33c0be15e1c78d172edcbbbc40c9585c18394cf015857871b3570c5e3470a7e78d0f9b766d33c06611871f9e5e397871f4c06978578f1a2cfd4b96f8d72830b62469f9f3c5addbe35a60c22cd3d3e71c98d54c56b8d605309a6c78b5be35c469e9f38e4c143b4ad5de34ce0c2d8a1c7e7cf16bb778ce98308d762ce3b3e69c98cd2c5738ce04b09c6c78b5de33c471d9f34e4c127274d9762558932266cd9b76eddeaa060bc36af40fb09e16e5cb12143984f140c2696198c198863e1c5893f2e7ad2b14fcf0f26a468b3f6eddbb53ac8184f0c0fb09e1b20612c2dcb17785090e783158f14f4a93523459f7878e5bbf6c0eb18548d1e2edcbca0613c2e890ab60609c2b468f2732d8183308caa060bc2a850e996998862f1c3d48d167e9e50309e126e893a147addfb77e75b6550611cac517263d48d17568d69d5ac9e01b0b70e1873f1e49b96265de957a34fbc28f063c3c70d183b469b6962af03690f86b81b4b08f0e7ebd6b37aa8144b08e7a70eba3051d0a3ee8f1aaf03690f86b81b4b08f0f036aa58606d2270bd1afc7bf3c74fd9bf5c0d938568d1f7277d5404e17a3473f1e51e9c3e75d187429d1e34589596d8c5036c1386fcf81b60dc2b060e3d5c0db18478d3976fd70364e1b2b81bc2b463a14347ba3c70d4f9f4a06d84b092ad54f00d8433a24e851a6e59f9e1c35b877e3cf989f61b631187a706ff5c0de11ed4a4f9f7ae2d18e8c3a2479b960ef4e0dfeb81bc23da9434fcf9d2e567cf9f7efd7c66807c25661f116af8d900f8568c7a70aa62c18f1dbb52c81d530946e5af4d01c3e1ad95902984a0635fd903785f1a3ccc9372c7168c3adca970e386d5b38c0c2b84c159f3e68091f0c09923e1812247c2493160c1c758bdcd90318568c1c61e9c7a546bf3c76edeb576b80d2b0ac187050e6649b967e786b72afce977668fcabd3af4e80f309c2b468c38199122d67fcab8309d7462cff9570613af8e3a3059d123cecf9ab56ab81b630d70304e15e35f9d3f5c0db186b818270af1afce9f665ce18255c0d9386cae06f08d5c317067e7cf5faea809c2b469dcabaa0c2cc917cabaa0c2e891e767cd0eacac595701585d12767dd1e355c0d9586b80a270af1a7eb655e22ce893b3e6970c5c1971e1c287939f3aecdb2f0c0c38fce9e7668fdda336ed9b5540c25849187c78e0c2aec99f9f7ef4d01c3e14c18b17aa6807c3540d8f86a81d1f0e35403e12a4d3160dfd503787faa0770b72a4cb9e0f46c73540c6130f4e157e5dd937e78f9dbb467dfa6e891ebd34070f86b675409612418e7f540ee17c70f3528dcb170e55d933aecf9a1cac5291aac78b373e7cf9735f1f12e0d6eef103ece17060e372a69b932eb8f0ca78c098f849dab9c5b019846372669f9e2ee4c3d38f4a9d1536ae302a3e12b72d715c056114dca9c7e78bb930ecd0c764dc9d361cf8eb77718154f0e33c07e16e1cb95274edd3bbc40ca585c18398cf02585b872b55b146e54b127e78d17ab76ae33c0a612871f9e6e59b872f8c0aa785b972a4cfccb96f8b6a830ae1469f9f3c3addbe31b60c24cd3d3e71c98b4cc56b8b603309a5c7875be2dc469e9f38e4c0c3b2ad5de2cae0c2b861c7e7cf0ebb778c6b83095764ce3b3e69c98acac5738ae02b09c5c7875de2bc471d9f34e4c0a7274d8f523548b3284889)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p26 : b26.all test = true := by decide +kernel
def b27 : List Entry := [(1,524604,21,0x408366cd8b95ab5c790306c2b870c7428317b9a648198463e1ce85167449f9f3c6a7db5b64e11ef4fcf9fa54d93878d2a2709a1cac5077a7d58f16f469c3676b56ad76cbf367edf2f36c6136fcf9db3a36a938746d5270d8daa6e1783158f1aac50b7e7cdbc3a72cdbcaa786c353a593872b2a2f08d5c3170f1ce850b7e7ceba36e0e1a3c18be9930ae1b5ce993184de99304e1b7a64db184dbd3eb460d3c77457159d326d5c2dcf9b2f6b9d322709b7831e8d7878e9cb965d1b3d732b4c270ad1a32de9954ae19dfe9955847b60c5df0e74285be3ee8d9e3ae0e1a2cc0918b9727e36aa6619f3ee5b3183e15c19b963c38397176998ae2e3c387bd3ee4d8c7a34ef1a62ae17a74e5cb56b154c2b0ae1c28f3936e0d302431c9d7070c19b362b59ad5f275b270e4d923e15a3c6e553c361a9d247c37d950f846ae18ac78e16e85070cfcf9b3c69a973b72e5dad8aa60d8434f6e1df8f2e7eb5db4b853e34dc3ae1e7cbae0c3a7cfc55307c2dcb873f6b8cb1ab09a5c297061cb47a9163461ead6aff19636e11e69c9b7a7cf352ef469d32d0e3030d0b3024504d99372c599372b352f95461785d0a7c39a972c79d9f5a3c59b3431e9c1a76b5cad5acddd216c9c36958a17c6994384d0d7e7cd863c71a9d2f62d5ad3285bc2f8f9b3c72e5cb90ba6138568d18f8fb52e78ee99623868b09626581860498142242850a0c258af3ec2a961615481c35985521b0d8c2a9617830706126cfbc3cf0e9c978a4503845634a40e1178aa90385c9d376f17d54b0b0aa8961f71552c2707a91a7dc9d522dc9b126584b15eb366f4db12c435e0c1cfc7b70e24d9f7878e62c28961bd366fb8ce9611ee4d89f52c435e0c6e1cfbc3c70cb53a5ecd9bd7aa6144b08e7a35a973ef0e1d137b1a944b08e7070cba36e853a3c6af47bdbccc2584f8f998487c21c74e8f7fedea9b09f746efba36bcf8b1fbd530f8438e7428d360cd8f3438d8b963048a50a0c258acdead5a76121b0b70e18b9f9b63091b846bc19d258851e3759a977878e9ca966b352ee8f1d38e8d9ab97776154b09f3d7ae6ec2466118f469fb7cb6c2584dc77e3e66121f0877e6cfb60c78ee8c2a961b7a36c2584dbd3ef0f1d3966fdc93deec198458c7a35e9c3ee8f1d746cd5dbb6746d84b0ba346c6b63c71b9f6a74b962462cd9bb76f5cbdbbec1b8578f1c30b306e2f1b60dc3e52c1b8458c7e3cf5cad2f7c98330af1c3dd0a762cb3a2431d1e3434fdfad5b06121b0e16309617830706746891f7879a16386da9730d4e9462650892280801)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p27 : b27.all test = true := by decide +kernel
def b28 : List Entry := [(1,4194620,20,0x102850a3469dbb74b29038548916dc39f6a74bb0a240e19b4a4683846bc18f0f1c7275c89374efdc9ca2460d8437d5289611c31d0a6e1cfba3cd4eb8385dd1b3464ad1ab76ed2ca80e152246b70e7d99b2ec28903865d2a160e116e853a3c69c9b7224ed5bf6a7289143610df58a258473c1829b873ef0f3336e0d177874e19b2c28903858552070bc3a71d1a36c289a58585544b0f2c289613a6d85534b0dfdd8552c27de1e36f0e9cb37f76144f09f7479e1c3ae8d9a138a6903871552070b93aec59bc544c1c2e0e3a366afef8aa9e13ee4ea916e4d893366fdf798512c2f0e3a347a71b15f5c787061e65a9d6e7d99b6e1cb952660958a0a258aed2ca89611b5ebdcd5448cc23355121f0bf1e783bd1a7f5531173b71d1e7274d9a624c919bac298b5614470eb930a6127ae0c298491ad54c45cedd976edcba7ad2a158578e7478bba2428d1f1ec49b9374a98858d7274c98a166c59cd4491c2cc99b7878d1db74a891786d52ca89617874f0a175ebdacd448ac22b35121f0bf1e783bb167f34b1177274df0ca8961e35512c2778cd44b09b34c4999253674eb14346c2187d86e2bb652a1b84caf3e3c73c3c35e0c7874c1cb366edda4c258895c7d850dc339850c1b0865e1d78e1ee853b1631d1e7448d0d3f36fce9d64e68d8432f0ebc58ffbdb0dc238fbc3c35e0c386da97624cc353ac4c95422488183468d86872cd9c89c5727e56264e11cb479e767da975a3069d6871d8b3668a93a34e9dcb9767cf99e6c7c395530f84d2e14b83071cb47a91635f9f3c31a9d6870d972b6ad5a9eecfd65621f3ecacd2b0ae18e4e8d767d70f1c7853b166f24f1719289e1e32c53c254bf196238ecd9a266581812c09302280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p28 : b28.all test = true := by decide +kernel
def b29 : List Entry := [(1,33554748,21,0x1020dcb86138ae5ae984e196fcdae147cf0eb49c43ee5ae984e1b55309c2fcbbf367cf5cb6a309c2b851e1d6998ae2e3c3878b5a3461dad4b8d31430933d5af5ae34cd2c26db933e5f8d154b0dbe34552c2f4e9fe34cd2c26cbf1a62ae1e34c49c36b8d31570f1a624e17a34eab1e285b73eccd972678956ad5b8d101b0be1c19f1f2e7ab53746cf56e349c6c37afe99b8ae1e34cc9c2f469d369c78e6e7c386b7c6952b878d2a270bd1af061d7c39d0a16f8fba3678bb22648d5ab5c6881585f0e147a9e8ae2e346d5c2f4f9d376b8d336f0b73e6db1e2ec8992e34c468b1ca74e9567478d5cd1b615c2e8d1ebdfe8db184f5ecaa6c9c33f2b2a3b0ad183558f1639d0a7478d1d6e1db9fd1bc56a7360cac7be1cf0e9e56285b73ee0d1c2c6cbd6ad3db9f9c6c43eb4fc6a9c6c2b850b6e7cf565c7878e6e1c317cb1553c2dcb9626c0918a74ae53bb71e6cc270f15364e11dc54f1986c53a030c02c400071df54c3e10eb830e16e852d1e306bf3e6cf1a6a74bd6ad6b8cb14f09ab55a65138558b15c658a784d1b0c7ae5db93e7dfb4ac53b346c5ae0c39b875a3c60d6e7cf353a5c9b42cc093438c0c14135a95c6a76b56d275c6c37f8d331b09b4e3c3be1c19f1f6a74f1c345ee5cb94ebda79b30ac2b870ae34c8cc2f871a0efcf9b1879a973b6ad5ad1bc5c68d9585f0e562458a7c7cd9ee34c468e16624d81260618142242850a0c258af4dbded8c2584709f52c435e0c3ef0ebc3c729dfbd530a258474ef6ca92c239e0c38dc39f6a75d0a7478bba366a9debd1e66154b0bf3a3e6631071cd831f36d8f53746cd3438d8b96c58512c38b0aa585e1d7878e5fad2e5f78a6361ef1a93c238789ef1a93c22dd0a0c7dd1e746cd5f8d7f19d84b0ba347876d8ce3610c3da9d6e7d99b6e1cbdebdbe3331847633303e10ed831f6c79a1c6469b172c4c9182942950a54efcbb93983cc1b080468000c6b94061e30e1bea983308ef6960cc2bc70d183dd0a762cfb53ae8f34386cd186a5cb14a0c258ab57f58552c27de1d3d6f3a584b08bcd2c46cb9ca95afcd9bee73a585b871e33dce94b08d3ed4e977478e3a366ae5eb8c198ad30918561a5848cc22c566c24661363863d1a7ced78f6e96154b0bf3a2df9b1ef871f998487c21db063d6df6154b0bd3a7f4cd84b09bd18552c2f0e9e397e5f75525e116e851f7479d1b356efb53ad8f1a6e7f3631699b096138e8d1b6e1db062e58c57af6df48b1f0af1e2ef569bee690d8578e1fea5886863936948d1f08d7e3cf1bad2df48b1f08b96fa450d8452f1cbc6af163c34ba5448bc22dd0a7461f1c3d5ae7bc6696138e8c067478d9a0e7efdcbd84cc25847360d2e97d82f08b7429b06746cd183ed8f343859a9d6a5ca12624d0892280801)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p29 : b29.all test = true := by decide +kernel
def b30 : List Entry := [(1,67109180,28,0x4083668d9a3c68d9385e9f266ecd1e34a89c2ac53b3eac793362de8d6850a9d13664c9b35f5cdb47097ad5f8d321f0af1e1cb332e4de9f362de951a778851270d9abc670a384b9b1bc42893878b21470ad1834ed6b3c699c384db53a5f8d32870962b5acf1ae50e13accd97e34ca1c259895262581260508c1ab46af1926861bd7f8b6c7308f1d3ffe2d2708f9fc558a7f164c3e10eb830a1dff7c5b8478b3cc8b12bfc5b887bc3c31e9f2ee4d937a34ef0ae2e34550c3c68aa5878d3157093245f8d31167a74ad1abc2789c9b3b778c994f0bb367f8c994f0dfcacadcc2b460fe32b1ec3c598873c1879d9f36a458de35c93c2e4dbc18f469d2ed0b136049a152826ad6adc2f8afcde335cdc235c89369c787e06c536c70d1b08d9bc4260d844f0c9a361f78846c22468c4e3c3be1cfcd9f0c7a6dde34c9cc2f8f1f19958e1b878d32730f1a64ce1e34cf2c26db067c7cf2c1c306f1a650e11258bc9a73e6df7878607adff1aaf84f71ae99612c3de9f2e2dc9b7a35c893ac49b024c4ab02844cc1a3474c954f0d6d32553c3a64a93874cac570bc1834db73ef0e9e2fa6588b136048a8970658116050c10a142859b3ae69238599336f06352a76beb9a89612f5ebf13243e10ed833d3a7db1e6c5cb312ac499942249112942854ad5ece6c2a961367de1d3d6734b11b6a74b95ab5fe6124709f7878ee6c248e12fa30aa586de6db096136f4fbc3cf063d1a774cd84b0972a5acd4bf266cefbb60ac22978e1e2de0c7a34fbc3cccb963accdb12a4ea55bf3bece74b08ffb3992c239b876c18fb63c5cb3936e4eb12ac499942249119b426d1bb4585534b0b0aa44e1562cdb72e4cfb42c56fd1a71bdb274b08e9d2c419b872ed0b15abdcea2585b876c58bfbde29616858a933ee4da9166479242444ce9d3ac34a1b0d86940e1bff5869584fb62e45a156c48b595b05615264486b2934ac2a448b143ec3715fbf5ac9d237092b2798dc25ac9f1062ebc39b5e2d79f1f46858962b3630aa585997364c9342c55091526448e1af0ebc3cf06143080801)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p30 : b30.all test = true := by decide +kernel
def b31 : List Entry := [(1,2147483964,20,0x40a1428d1bcf30a2584f30aa6961615481c37ab58c2a961783030e12f0f1b7874e59b37ab54c289e1742830e7479e1c3a25d1b3565a9d666cb9527469d7554481c3eaa90384e077275c893779e6144b09ebd36da916e4d89b12c435e0c1cf0f1c6a74b95bcf30a2584f5eb5632903866d95a45611ea4589652341c2a448d783050e7875e1e39571552070957275997762dc89364e8de977548d72744d4a6216e850e746c9de972ee5b528661183d48d72744d2a160e152245ba1439d1b2ae8f383868cdea3463ef3309e1de6615c3bccc03879de6630893a6c7ccc620e549c7998512c34e66154b0b93a6cad5998513c2e4d9ddf1998c25498f987c53303838666121f0ccc263e126e4d895e3578b1e1cc8eaaf0eb42a729ba36c899a6c19b1e6c5cb182562cd8a1673512470fdae68e16c78b6b9e22ecc99b2468e9cbbabac2984edd9cf0f599d3ac60d2b0ba342831b78787d86e2b3636c1b87eb2a370ba14697877878daf163c73c1835e1d3862cd9a5836c2584952bb7274e60f306c3bb6c19843d54b066116187fd536c61faaa58c22c73a14306ba3c59d12354b06d84b0ba3449a16386da97624cc353a56950a54eecb97ad2a1b86950c2b0ae1c3050fef5a54c22c6b63ce4eb8385dc9b3460b57cd7512c25ebce9d3a648a1f0cca183e1fb8987c271d1b7460d0c143e61f15b97f4ca0f87e9b11c746051ace6507c3f6730f84e393a6d78d5e2c78e0ed83363cd8b9624c49b12a6508922060d1a366c59ad93a993867595264e11cb463a14b478d762cf1b34d4b9d6871a162a4e95ab569e2b1715bc561395ae7165656138b86393a5d7065c3c70a3cec59b27729f19349e126e4d9da7469dce1e309c3ef0f19846f15184e1f78a97c37d530f8438d5c1970f1c31d0a6a74b95762cdf7c649e1766c99ea3df192785d9b26d0a9c3546d55b4d8f177274df7c649e1766cd136855a1c2c6581860484b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p31 : b31.all test = true := by decide +kernel
def b32 : List Entry := [(1,65964,30,0x1026448932cd942444f149a3615224cbc3035e1d6c583143976edda7367a91625f8f2f3dd8b7e3cde266226c4895327e79e662b5d3ccc36d279984c8bb4cc4247cf30bc566cf8c185e13046a52a185e128f4a99154ecdac26661304d09152644bf2e2df9b7e3cf9dbb3eed27980e16244a8fbb8d2603858912a2d4893366cddb2db069986960d3308b7468c3f2ec4995226e5caa4d30ac229d9a377d269984599b376a44dd5306c21b7571132d67c6153309828fcb9536848a916a4c89b32eea4c2b08a32fcdaf16b448f3f3e978c2f0d54985e1b2e8c0a3562979833098aa930bc2e851a3753ca54330947a54c8b977d2617845bf36f4c9f5a3d6893a36254b36508923c62a8d8589132f0c157876d5a9f59e50d847df6c5d58f16f0ebe3e6c53c30d893e345833c28706448932edea1a3613f5f55d41b0979752858d845bf36f8d3f2e7cecb50d2c6c22eedea1a3613ea4ca91626fd7c5e506c38d4a0d84d1336f4cb522d4bbd3e74a8d9b7e5d26963611763668d85499522c49b1af0ebe3ef8d1c5c29b1628b87868976ecb9775499126ef5310b1a7ec5aafabcba984bb922fcf9b33e2988c1dbb5f5a97530973af8f9abb7efdda5e50dc2a4499365c6cdbb2f1554330bf2e8489b522cc89972ec797b0a6130a4c89374a8697854891634fd6af4df9b3fe62a25849926a5da913b2e5cfbaa4cad3a3449bbfe54a1784ed6baeccb53a5dd12362df1f3456fdfb5e3189c9930d891d36d8bbe3ef8d165c29e1c28b87ae0c30701997274eb97582b12f167e0b079a561b6c2869586660d2b0967e5d895267dc9b22f3079586dd6c265617e5c9b9227dc9b134b0695854891665d1a30287a40c5274f9d71e60a1b0dbe9e60ac26efb62ee4d992ce8d18142d2140d064dbb3530897867655305e174492140c4dd0a306a75cff9798c2e8d18485032b146c5dcaf5f5ca64f0b624903132dabcba985b162e51c987a55c9b32456891f3aa55a6d8958c984d1c2d89187c689bf36f4c916c5cb3d2a90a067e3cf9d1b3ab4eacf2450985d1a2429f9f2e3e54eb56e6dba70b890d85c9822644af1afcebf2e7ed3cc24361bfb3c90d84b999b5745521b0957e5c4af1a7de1d304c9419363c68d87fb1e1b09d1b36978d1b08d7274c915625f9f363c5dbb76e4d86943611b34f2891b08ff6c286c2344937a74c9f9ef1e50d847cdb0d286c235f9d7e3cf9bb76efdcf143611fc3c50d85e183a4cccdb0d286c2366d984a246c24582891b0987a644bd1a766ab12bc6bf3a3cfcdb0d286c23558f5624d8b157efddbba3878d85c183256ed8e2e3617060ce961a361b0f246c3a58a8d874b211b0911627dd2c1b0992a34b8fb36ecf10a2361e21246c3c5908d84693222c4cfe0fc55f85cf1b0977a5458f7a34cbc3076756ff8706c2e8c7fc1e361ff8a86c22ffe31197460e9774487ba146df1f341aaddd2c984c235b062f56bdbb5a6489584533246f8d324f0f1a4c2616c1893936649919dfe9309847b60c5de183b7efe8ae2bba58a9b874b21570891bc68e2b85c98624cc911e6e74ed26284c2287b60c5e7db93a5a7938449b7a65e181ef469d2af8fbe345a74eb75bc79584dd9ab5eb70ca4561ae148ac22491322fcb997e6cfd99b4b2695846ab126559b1776ed7e17c5c6562f85d12265c6ba3665f1f34f0c0a1ed0abc3a903342c50e56ad51e4b15b836f1792330a91a2c499664599b276ee5b79848bc2f309158450b7e3cc197e75f9b6e4cfdc9d6bc7998568d1ee8dbf3e75d187428d15b79bcba584dd99b3e770ca4561ce148ac24450b12fc7997e6cfd9ab8b2aa584ab3226599b27767dde0fc5c6951f85d0a16547ba3665f1f34f0c2c1af0e9c245e54eb56addd5e35f9d3f7fc99e6309dab330a9984aaf1afce9f6c5cc982506c5de66798c274c5c7261c9d32455897e7cd8f176eddbab564bd1ae44913bb9588ab72e4cc9f9f33c795847cfaba4ca9584abf2e35f9d7e3cf9bb76efdd33c5611f07299e2b0ccf16561ba678ac23d99724e4c312a46678c2b0a91a24e933372660b2b0b06144e1be660ac2344ccc1656199830ac2a46893262630b2b0db318561137cc595856891afcb9dba630ac2bc6bf3a3cfc1b1d4cc1584c5c7261c9d767cc91563d589362c55db976fc1bb7edd54cc5e174285b1265ca915a2478d3066ddb930665932f0ccea25e16a54b915a3c6cce984e15a344b2244c5c19f6cc799847cbe2998bc22d68f1a478b66330ad1a260b922e4498327675cb663ccc2b469d746323f15c746169d1aec59374487ba146df1f35767dde3498fc2647955835f1f7875e187c68e1648512061972e54ad066798130d67448d393225a917e7cbdb92f36c13844d4f305e1e6a798c22459b977d4c17845bf367e5d4f305e116e4dbd3e665dfa8bc5530b9786a6132f0ba244da91726449716e8dbe3e6970a5c3c315998c505c917225f1f726ccbe34983163076d5aa55aef933cc613afcf97266ed417245c897274d99316edcc91c5e15e3c59faf33cba584bd79b32471b846bf1e55f9d7e5cf9bb533cc2586dd5330961167e0ccf3096199848ec33309138578d1f54cc258459f72744ccc289616255c9d2264c41b1d4cc2584c5c7261c9d767cc89665d991364c95bbf6efccf2ea616a54b993a2e7d933c5611b36c99e3708d562459b976edcdb2634ac236650a270bd2ae48bd1a7499913366d6be6489c34dc91337cc91387bbe64b0992649f971276fb26370d8bd8c461e993a345cdbec98dc235f9d367d70f1576e5dbf2ecaa6530d954cae1b2a997c38d954d849972ae48895c2978b1e34c19b76e4d954c5e11b54ce9386a98e2f0ad1e3449354285c1e35994c2d4a919f54c7178550a17c5b54d8570a1fc5932985e95522d68f1ae488982e48b91260c9dad73faa63b0d532ea616a5479d7460bba255aa5f15c7461a9d2a5dd9374485ba146df1f3576bcc9e2d72993c2468c17224ce533a8e1726489b2675a156c5df1f6c49f1a2c903149b36eddd2c984c2d0a155c28c895c187cd9f6ed595244e124ac51be2ca8bc3c593098570614e4d991626b7f64c2612eb830f7861e143b7ec3715fbb636693874bec3708b6850ad8dae6e1b565669584533244dc91726148b325c49bb7260f164c6e17260899ae66c9c3c595cd85c983224daf16b852e0c3ebdba3ad8ba3848ff6621e6de997860bbd2af0a1d1af8fbe34f8b1ca95ab4cf2e9619754c917845bf367e67974b0bf3e76ecb99e48bc22d99b3adcf939f76a2f15b54c5e112e8d9d16f8f9a24b85172ab87ac1b767cc5e2b6a98bc2264c17244cd533a4e1726449b167560d5c3df1f5c29f1a2c9032428b0e0c1c80084)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p32 : b32.all test = true := by decide +kernel
def b33 : List Entry := [(1,67884,12,0x408d1234e307c538a1f1646143e13429b121af0e1ebd7a7286143e1dcc287c256d30a1f09d1468fddb4f307c276ed37e6f7331137c68abf3a7db123d7aedd54c1c1c2c48995a24a9e5e7d69d1b7eadde29307c2f0c31268449922bc69f7875a157878e0fbd3aeddbf7b8a71383068d995a246b42af0e8f38dcfb63c5c3942d5ebd7546c58c8a8d84a183627a35e9c3b88d88cb1225499f9f3ef5e9d53d9ca1b0959e4286c25051a7a74e54914306c252a597863d1b1192af0a1c7e6df9d3c34fce3621e5ef56bd7ab7123e361e24486c2ec99be247c6c2ecd99786091a7874f943952450c1b094a95acf18aa36132f0c12af65e184224fb126c4c917874abc2870f5ebd7a754914286c251b956e4c51a387e7d4794306c252a5fb34b668d8508923c5268d8548932f0c1b6e4cabc28f0e9c1b5369141b0946e55f9d3e7938f2e1ef5eb9772915330dd62648e466226d89156c5ca4f9d53730a1f09590c287c2505372e1ecdac180e1cad60cc2eb089986da98330ba1455b1425ddac198499131ddb49984cda66212fcdbf2e3cedcca47ccc34e4511330e54c86614224a917664dc8fa6661766c9b624d8b949d52450c2b0947a5453d32b44ad1e7469f357efce798361bd7f8b4f330bc306cd5ebf69e61385c9936684875a3479dab66cd99cc2a6138568d1ea95885537449d93346049bf74c55c266cd9d1b615c3a64b2b85d123460da112c49b13244ad5b33e72c6143e144c287c2cc992e0c287c2685077e3cdbc30844bd3245e8d7a54e9fb57ad55ce7286c2dc3bf1e45b957e74db7267c55fb74f8d726b0b12a45c183276fe539e3614e1c7d1e34c9bc2578cf26f0919f95a799847bd1af4ab92265e183a6feca71b0b70edca9f9f94f887b70edcab73e4cd36245efd5b36b8ca99309a32f0c3624844913ef0eb42ad8b943952eaa662bac4c917c68fcfbad3ccc23e7d37e6f7331137c683bf1e7ced3c554ccc24eed3b0db0a9984c3e346cfb132c49919f7de6cc1f0e54983e1346de995a243ad1ef4f9d1a56adfa78dcaa7849d3d2e6d5c26d893223cabc3af8fbe3471b126c5db143c583448d5941f156a94487c350f88d2e1448abc38b879ebd7a860f86f5310d5e3cfd4f283e1bea507c27ea5311a5c2970f3d7aeddc6f507c265a911ab879e6e7da9d2b5af5ea243e16e5578f6e4cfddbadca9fe2ac57fee2f1f09f5c3c51934f0c125835e1d7878e170f7efdebf6d4e9986daa93309936b851abd6d58970a342568d1e76e5dab7697d4370af1e8448d2266ec7607c41d78f1b77ebdf630af1e34d53c58595c38b0aa58493b346f17d54f0bb364d8913254c47994307c21ebdb5286615c29f9b275ed513330bf364d09112bc38f8f78f883ad1e363df3183e10f65f9ba76a6613849bf36257871ef4cb522f46953a7ef5abb6aed2c280e152246b92260cb72afce9b6e4cfdfcaa694c2d4a9dbb772c6a6b0e58d4661aa9c4a448d3065a912bae552985a953a6fecaa530b72a7efdfa3c6b92985c9833ae7929848b52a74dddfb2bd4c237ed725309d6e55b873eb878abb9558a7eb9289e1d72754c2ecc9b1ab878a6e1f5cb1113adcab73e4cd36245e3dfbf6970af07c461b1236f8d1d0eb87be3ed8b9ebb76d5aabf719a58589322d8b9237f7188d3c3064fb42ab06bc3af0f1c2c52d5ab57af56a99d4aa58734b1112ab06bc3acc9977850f9cbf72a54c2a661e6a60cc245e8d2a76e393a66ae953eae12ab06bc3a70fb62e983b62858c123752f54a62ad548fa986a914330bd1a7494f2283616e1da9d2e54f94ad5aa5ffaa9c6c2dc39f9f7f3a9b4b0bd326db936a443bd3e74a97257e6fdc55261786049f7874a2c1a72fdca973ea98330bd3261e8d2a77ecaa930b62453eab11c3f52e4fcaa9dac39553b785e9936d488d3adcf95fb2aa7c2732ab1136c49b142e9839634b852e1eb8f061c06b568d5aa3c9626e4ee5be1e48cc2f46b52264eba30e8db72669b9f2b39e5d23f0e8f247e12afcf8f48ac42aeb72adcf93bb3eef1a247e16e4dd1b2a3ccbe3e69e185835e1d38483973d7ae4ebd7275ab185615a3479d3f7ae4e7e3ce9f2ee890a306aaddbf05689bb7ee39306d8935a24c911e34ad5af5e674c1f0df99d447c2e4c9b1ae9e60f8568d1e1c9919fa5a799847c7837e7693143e1146c8bd32b44875a3c6953b3aad9a7a62aa7849997e6ed5a615491c3be8c2b849e8c2a961624cc9824fcd912afce8faaa958ae68c2a5613044ac7287c41df8f3a29f1a3f6ad5df1e6d8c275f9f376aee8f30ae17244ab93afcf9b3262ee8f18561b7a3cd9584db72634abce985619f33c50f843ad1e369e8f3656136dc9b52254eddaa8958ad3089a5617224c197e6db9322dc3bf1e35b957e74f8aa76eedcbb7f4ca73f0b70e3c6982bc6b92385c986a54e99237273a1595a7998568d1e75d1837767ff94e7e11edc39d6e549be3e69b122e7aadd9d5749d13f0e93a27e16e4cc916e1c7be3c7cbce93074b563f0eba5a7e12ee4d917a7ccda4e2d2d3c9c2f4f99123de1e3b3a7685625953cac3a1f89b872fa2ca9585b973e6850f9fa1f8a654f1f0b72e1c7be3e7a7687e2d2d98fc21c7bd3ef0f1d2ab069c2d5ab54ad76dcdb553091384c0932dc3bf367edd4f3696136d48bf3e767b70edcf93bb3ea9921f0b726d48873af8f9a5c289152eb879eb9727c7a333ac2385c9922dc9b72a5cfc982e4899b49c4e4c891e60ecf7c7d70f3d72e4c3e299dc57dc9b32dcab73e5ef553625c28d2f3e3cc1d987c57667715199d447c245b936c49f1a32dca9d6e7cbae1e78396583561c1c90a240c80084)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p33 : b33.all test = true := by decide +kernel
def b34 : List Entry := [(1,74028,23,0x40891a344bd7a860f8578f3f75d50c1f09dbd4307c27d70a5c3cf5ebb8a860f84cae1e79b9f6a75b936a44ad6bd6b3bd21f0af1e6db933f66cd942248b3266efdfe33a92c2b852f17c67888b3263cdf17be3e15e3dd9b3e64d3c3049e1d7878e0c1c1ca54a9127fb3983617a74fce3621f7afcfb39d260d8508923ef060d84cbc30dc98b36f0e9e6e7d38f0f5af5af73552c2f4ee6962226db933f2e5f19d496174604cb42248b3266efe752a961e33a92c2e8c3b32773ab111664cdfd7d45e1766cf8b344970a5c3d71e1c30e15bd7af5caa450cc2b852e1e328ceea83616e1c9d3db5512c24bbd715309333aa9888bf1efcd9d347c74c50cc43295abbabcea984eb322fcf9b27775a9d5309d7c7cd2e14b87ae183b6531123d7a748a183611938d887ce914306c23138f0e7ef5fbbc58e2985c18326f8d6c530bc31c6b62985e182274d593a8361bec7d4c347dbec53099cefb14c244db7277d8fa9868df6288e122ecc9b6e4c587b27506c29c38fb2f0c3f36f4cd978610897e6de9922fc79d3f7ed71548a6134f0c2e147d70f787460eda7506c33b650a1b0f1b28361342938f0f6970a7c6873c31b0d8a72891436174685271e1f6b144b0be3439e1824f063c3a78e59b366edebd7246143308c1ce89372669f9e3f7af5f9cf246c2ac5a70e3cd0e9cfc7fb64e3611cdc3b7267de0c7878e1836269dbf76c52c27effbb629613fb62ca585d183c6895ea5c6d8a985d18359e2a258491ebd7afe33ae3614e1c7b83068752f78db1c2e0c1adb3c52c249e0c3c72f3b34fcf52db3c52c249d9a7e78e1f377e7bb166f19f10f6e1db9f2665a9d6a44a940d1225ebd19b873e6a34ebd7eef191e661762dc1832dc99b343db9f0ef0eb42a72f5abb69850c070b912ec5b92260cbf3adcab70efc7b7266cfd3d7250cc2d4a91bf93aa1985a953b54e799872aa633087caa9ccc2bc38b5c287fd9286616e55d8b6e1df8f3e6eee4ea86613adcab73e4cd5abbf7193586ff1954d615c29d8b1eec99b3366cfdc6b961226fee31193e69e187875a153839b1218d8f14897af546e54f9abd6a7ce9cc286c2285b70efc7b7266cfd3b7f6489985b953f952d1985c1832844919f3e75fa393a899848bb3275b95142c3ce7983614e1c7e53983616e1df8f3e6f29cc1b0b70edcab73e4cd1cb53fecaa9f09faa768bc37ea9dd330fd9553e13875d99767cde5562262cd2e14b87a60e39b1218d8f362818b01ad5a35bb73af48a1f08a16fc79f792c5474cde4b095cd2c444e3f3e6ea372b568d8f242617830c9d6e5599138dcfb3364e74ea8f2479986a7923308b6e4cad97876dd56e5599127c54ca5878cea4b091ef8a99c2cc89316f0e9938e8c0c746df9f1ee851a0f6edd4bec484c37d49178570a18fce95bd2c41c5bf1ef8e1fa3460e6f2a961d33552c271c9872744992b9a5888bf3e6e0dba2dca9fb77ed58f24261e2c484c27170c14e4c1daa7484c2b862b14bc38f1751f1c6e54f9912cc8b3364ea4bb754e7898570c6e1d991263ee5cb3078a922f0f18d45e12624cb522b878c3ae8c0b7428aba36f8fbe38687123d3a34e9cf158addd79d50ac275b9526acd8bb9abcea985a953ae8c3a24e8d9abbc58f15878b0f2b0f1652ce156245ba24e8d9a7860cbc3ad0a9c14fcf8f0e7af5cd6c50ec2fc7b52a74fcfbf63aba985a953b654f1d860e763cbe1664c8ab122aca973b0bb26a851a362ec9941f0ddbf06e393025b933665a916a74a87b2778fc36553bd845ff64ef613765539f86caa75f0e56553e1dacaa7c2489ff6553e1362cd5bfec99ec26edd954ca616e549ff655361366978b0eb850fb976cb522568c1b18509c37d8c29845896e1c9eb630a61234b6b184b0926e4da912a64c3f36f8d3f3afc79f3d5af58962a3638ca5860dab12289c3ef76258458a12dc3987a74cb322ccd933f7f3b174b0b3266e8d1e2cc4e0c19666c9eb66222768e76248e12347ef7bb309966449fd9d8961664cdd1d6cc445e997e6ce9f344aedfb4b850fa306d595944e114ec58966489e762e8e1664c89b7c69e1832f0ebe3e79a15383920c2972a5cb8f318a0b91264c5c9d3bc78d853871ee853a3660d3522fcf9d2a7af4eb27706c2fcea70e3cfcf9f3addfb1e74ac3c58f1585e183275b9527073b1e2b0b32645589377edf19589e1cac751c2d4a9127478cac4f093d6ca4bc2e44917a54cba30e891d746cd0a161ec9cf1b0a70e3e759394361b6dc987ab6e744a1b0b70e4fdb112b0fbdd856126648fba585612a2c53f36f8d3f3afc79f3c72e54b93e0d954ef61b93bac1385c99306970a122da914c1d70f7e7ce953d5af5fb275d2c2cc99b356258a77dc4b0d17a64eb72acc8b3364feb274b0d93bee61a2f4c9d6e55991279d93a5859933668f929f65539786caa75f0d954ebe1d2caa7c255d996645992266c5ae14f8d3e3e7ac9f10f4c1ce0e48312140d468d58372e5ae32753c269b12187ad71a649e16c48f719626448d1c7261c9b12dcf9d32dc393b76edcefaf991c23ae7da4e8e138fceaf1c3c5be3c69b873f6b361647098bb9bada384ebf3e7b3c96470ddcf2751c275f1f3c6b347112376eddfd6944bc3c6b4a385c981ee449dbbae4ea384ebe38f8736247859ab93ad4f61130bc2e448b30d893e3431f8f7c38f4ef749d1c23fdd264708e7c78e5c7261f9e7a70eb70e7ee71a668e138e4c5cd33711c2e4c1c6c7893912e4e9b336addabb3f4ca73f08f7c38e393a60cb73e7999bbf7f5ca75b09d1f3eee53ba7e13af8e0f7c38f373eccd9a6649b872646e5ed2c984c3460dc72604991839a913b4e8c1b8e4c393a24c9bbb72e5b9f94e799847be1c69c9b3030cb53a45b123cdc9b73f46fdff749d5c23cdbd3a66fdfd339d6c3a678890f36d4e919f6ffd273f09b7c69b121ef871e6e4db9f38dc3959d728d1d6c99dc2dcf9333726758470b93261b12d66c41c89d1c906363cd0e342a52724197276964e561d32b27c269b1215a4f88a9c48307b63c987260e90a062c80084)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p34 : b34.all test = true := by decide +kernel
def b35 : List Entry := [(1,82220,12,0x40bb76ed354cc54f1552330927668a1ba918c1b1066e1ca372c5f1331136244a9f3326cd960cc551989d60c2f0daeb06611efb061785844c2f0b52a5f260c2f093a76b0999849bf2e3cfba24e8f0a34608ba6629f7cc1f13a60e36179d307c393a60f84d3624d8a160c7aa372cd4a3726d48970f6d4e998558a1e56c3066230ecd3f3cfc79f362ea54898aa603867306070b70ed8f17c4cc44de9f0c58aa8662754301c34d44cc07093a6a246038493b34ec99bf14301c278feaa180e12e5a9e2a180e1a78a4603878c4c070b93069b1e2458de266226f4fb52e54a5450cc5abaa19869eaa24661e3550cc269b1e247dc9b624f5331172ce4c146254899b5d309c2e998a7dae983e1a8dcb35285c395176583315ac184e1a8cc54ed613330937449d1e142cd189f69848f843d1b0c1988c3b3455d9316fcbbf3c6cfcfa8a198a7daa183e16e5c3967260a3d2a7dc9b522cca123699887893b66ed9b376e3cc2a66161534cc2fc7963d7ad30562a5830ac22c566c24661245bc60d330bf1e78a546e59a942ec499f3766edcadf64c1984b3a24ec5b126d4b947478f9b3460a91972eddb64c281c2c48933f7e964c2b0ba307a964c2b0dca5430ac395261584b3a2450c52c985617460f2f0e7cd0a1f771a4c070b122565daa58301c2e48987e787d2698561ae930ac23dd9314ecd1f3749a61786fdfbb4b2603858912a5cf0fa4d30bc2bc79fbd4bd8aed2f180e16244abb2658f3b34ecf9b1666ed9b376e30ae27e5cf5e7d854cc2dcb96f1854cc2fcb9e28c158852d1ea459f3766edc7d854cc359850c1b0866e58bba24ec9ad1ea45947478f9b3460aa122a4c899749858386ddfa5d30bc2c4a9726445cf976182b118bf7ae3aa185616a54a162ee8c3a3c68507b34b060384c52ea2661a97e257be9307c21c31e2cd4a15a5d44cc2d4a97a94baa1984a312accb93222cdd4af7a860f843eaa180e1d54c444bd9a32d430a0708a7669f9e762c99bd5f50cc32f550c2b08abe950cc22cdf9aa86613c47550c070cba5430bc22df9b6c788972c51e953f2ea52a180e128f4ab9226ea52a62a5430bc35dd9337ad2a1984b9628f4a8b7a7ccad1eb449d1b12a56aea8d8abb12644fbc3a7a7dfbf3e99cd1b0a9122cd9e1b36754c1b0a12227d9d51b0fb39a36142248fa3623235b933f3de8d7a7cece3621e5eb56b3c62a8d84cbc304acbc30844b13245e1d3d7efd9b284491e31546c2c48997860d9eb77ab669183612468dbd32f0f3522f469d6e4d38f6e7cb872b7efdf9366d716d466134ac5111755c917a57ee2d3309a32f0c567984e1562dc9912b468f3676d5aabf68fab84abc3a60955b3f68c2b84c7ba62ae13367ed185709842258936264895ab26bde8983e10eec9bf1e2de8d4225e1822f4cbd2a74dd5fb47d5c256ad94225e1822f4cbd2a76afcae293f7ba2b846a11244ad192f46a11245e953aec5bb32ec99b347ed5ab57e72b1270e3eab6c2256172648b72adc99fbf36960d2b08d7664fab1eac48b14f0e9b317edfdc64d617060c9dbff6538d853871f47ee34cb095fb8cf2c247ee32070b912f4ab92265e183a6feca71b0b70edca93fb29c6c2dc3b72adc99f34d8917ab7e9e58aa9e126d891b7c6afd94225e186c49f1a624cdb13244abc3af8fb62e78b06b365091136af5ab49158853b16ec9923e6efd6e247c6c21bee19530fdc6aa6123ef18b3858912a5cfdfbeba87998593cc070b122578a59070e74aea61625488db6b3ccc2a46891eec5bb265dd9f3668cdfb556d57ce6487c21db06664c9113766ad9422489bfb8c464d1fb577ee326b0ddfb8ca9c2a448d764cd99b367ee35cb09137f7188c9f34d89360c5da152cf0c3c3cf0e943806b56ad51e4b15b836f1792330a91a2c499664599b276ee5b798552c39bcc258488b7e3db873065f9d7e6db933f72cc1e2d78cc2b468932d48ba36fcf9d7460d15b79bcda5878cde4b09937666dbe2a48bc3c329158738522b091142c4bf1e65f9b3f66ae2caa9612acc899666c9ddbb7f8d2a3f0f156216e850f2ae8d997c7cd3c30b06bc3a7091e2f1ebd79953ccc305689bac4c911b6cc7998568d3a4cadcb6658cc2b469dab669e332a9e12665f9b7c6ae69330ae130fcdbe3444abf3a78fd5d2d98fc3a5b32d85e1e3e7745716932a7e1d26595c2f8f1f23a5b31f85e9f3a5560d383eedcbb56eda99844dc2e44986c49f1a6e4df9b3245f8f1a78fdeb94667584709182e44b922e4d99306ade533cee1b594cf3184c192733ce99867c1ff599ec2445ad1237f9e67b08f3747299747091a3066753330ad1a24ce533a8e1e35ca6c2e4c192345d996644d9334d891ea36fed664709ab8e4c1922dc9bf36fc7bf3c7cedcbb76e5382e449bd26798c3a6531b874ca79b08f7224d393644c196c4869ea3074b66330ad1ae4d8932d489d6e4db9f2b76addfb4991c2dc99922f8f1f9f6cf31f847c9d2d989c225e997e3cfbc30f0f1d58367e93cc7e11eb06b73e54e17987c572658c1f0ad1a76ed5d26547c2546db3183e15a34e9e9331848f844af16bc69faba5b30f84ee93622ab069c1f4664715bb754d8aedd5834e71acc8e17261c893a2859abba6732384e393a6cc916e4db9f6e54b872c903242880084)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p35 : b35.all test = true := by decide +kernel
def b36 : List Entry := [(1,33620268,20,0x408d12356507c55921f1623e262449df746df1f344970a2af0e1ebd7ab3ea243e1d54487c27735121f09b6e4c91a3f7757541f09dbb2df9bbd4c42df1a1afce9f5c28f5ebb7de6d41f0e35283e134b851b6e4da911ad4e9e6e7cadf9b5b85121f0b0a243e131f2890f84d126e4d09112dca9f787560d7878e17ad7aedfbd5b8cf14b0927860d1b6e4da912af0eac1a7179f2eb8f0f0e3074f9f3e91b129123459faf5ebe236262449953f38d88b8fbd7a748f8e361787461c3f5efbca0e3617870e9598a1838d8464cf4d1c6c2f0e8d7830e1f3d7af4ebdc48a0d85e1834f0eb72a30e1f9f3f6a4d1b0ed4c836118a448d174a648a1836118dcabe38fcd9a6e4cfcf9fb53894891a2f64b16ca243617c71d1b34dc99f2478bdebd7ab4ce24306c23178d5e2e73a14f06182468e1faf5f17941b0ccf71546c235e1d7830e31224caccba4306c23178d7e6d78b3e793971e1ef5eaf5abf6fa83e1766c9925e3c3dc99729eac2896125ae2c2984998d54c445f9b1afc79d97548a19869914370f1548a61aa4614c261091764c48d7e74dd4a6216b852e1e30bd6b931e8d3b548fa986a9144b0bb266e47d42f0bb362d70a5c3c612b93c8a0d85b875c3c6353a5ca9f357efdebfc6aea9878d6c5308d36f0c1abdc6b89e183445a953a5eb57af8bea8d85e9d6244a93afebe90f85e9d2b35f48d1f08de1f487c2f0c1dc54487c3be290f84ab322ec59b2737ee141f0bd2a778bec1f08d9b63e68f846bc3ae8d98341c94dd67506c2d4a9db27346c2f4e8d9b7d8a1b846cda7b6aa25849097e6e6a11245e8d3adc9b72a1cb9fbd6abcdae7246c224abf3abc6af0efcb9b5e2cfdfaa7686c29c397af7ebd7e31c4c48932a7578d0fc4f893872e6f8aa71b0af0ebc69fbf7ea9cf1b0d954e3611ae89270e5cdcdaa7246c2bc3895e34fbc3a62bd53e22ebc3af1abcf8b34b850fbf36d7dc5526134f0c2122b85093ef0eac1ab878c3932edc614c461f1a3f5f6d5d53097af2df9bbd4c42df1a0efcb9f3b2e93710b9773161437098372ee62c286e1306c9a122a4589af5f15131f0e2f283e1c6a507c268d936a443b52ef4f9d2a366dfbfb5949b876b1b370a91624d971af0ebe3ef8d1c5c2970f5c30f0e0d1234e307c538a1f1523e252245df746df1f34d890a1af0e1e9cd8f17bd7a73e6143e1b4c287c276b30a1f09b5e2c51a3f76d74c1f09dbb4df9bdccc44df1a2afce9f6c48f5ebb7de6cc1f0e54983e134d891b5e2d6892ab4e9e5e7c6dfab3b830a1f0b06143e131f1850f84d0a5e2d08922bc69f7875a157878e5ebb7ef4ee2ba4ac229e18346d78b5a246bc3ad0a9c6e7db1e2e3c3dfbfabaa19875a5d530ad1235a953a5e3ccf983e1754307c3bcc60f84a9dbe67c7c37cca0f85e953b78f8858d0f76e5ab4db0a1586963129122c51bfb2614c268c0da6fcddad72511c269f9b2275b126e4db956e1cb9fb57ad5db4db091987163131224c9157e7578d5e1df9736bc59f317ede554ed616e1d912265efdb53a6615a34ee554ede1caa99bc21f2aa7530b72adc3936c48b9b976d4613844ddb9f54c1984c3b2655f9d37f5539984baf0ebc69fbb6d4e9984eaf1abcf8b34b850f8f7efda607c461b125c28dbe34743b62ef8fae1e7aedab5378aca270ab162570f146de18fb8c4f0c1a3ed0abc3ab06bc3c7070cbd7ad5ab53a67b5b05611af0e8f7830c4eb4f0c0c563c58a36d0a9f394e9d7bcd0e159f2e7652143e118283e53a2361bb3329113308c38bc68799c6521987291833098ca990cc2346343855f9d1eec59f422489b997b2913330bb367c671962bfde4fa785d9b3ef0ebc1861a15384cd5fb56ad4cb95f26142b0bb164de953a36bfd930561762c9b42a70c2e1828dd3af4ee7d948fe118d4e912aec59bef27d3c2ecd93aed0afd9622670d1fb55fecaa9f09f9954ed2786e553baa61c6a9d3c2c48953a6d79f1bf6554f84e13af955889af3e2cd2e14b860f4c1c73624d8f362e18b019d3a74698f158978bad6f27942b0b72a4cbba24e8daf166979f1b5e4944e212bc69fe1e3cac3c58f15846bf3e5eeaf1abcf8baf778b172b0f195856174489ba36bc58d2ef8f9a7861e1d6854e079972d3ceb656136fcf9d60ac462baf0ebcf8baf76bccea63e10ee8d9d26f8f9a6c49a156c5c6b4385851e1f5af5ca37bbd543b09a7e6db8727aa889d848bf1ed4a9d3e5e3d7bf5f19931f0e33263e199e487c2e8d12364da913a543cf9f62ea1b860b5237eca8e370ab146c495b1d5d4c2d4a9d16366ccea83e16a54ed931a3e199d507c2d4a9d1a1cbdc8f6ab243e2992287c37cc90f845932429f9b0efcb9d8ec0f883cd60dc563069386fb183708b1235f9d7e6cb987c68fdab55f379b4b0977e7cddaaf33c90f843b32efcf9b264abccf303e10f6e779b6309baa7798c22edccf36c6136bc5872f258271095e35f9b5e2d7877e5cf989776da9d2709dbf654a1386caa7270af0e54bad3a344d6b8e8c6b53aa616a54e977448ddda9dc55d7876a5ca9d5e345be3e6970a1e7ab56bb366d93a44e1fac9c9c269f9b5e2c4af0e3cfd183c6b61385e18666f8d6c270bc30ccd8b124f3b12470b32644e922f75f1f7874f342b5ab5fb275d2c362f8afb3364cd2f0e3fdb0e370af1e7ef716627860d3d3e74917af7ec37158d9a4e1b2a38dc2ac50b126f8b275f0af0e3de187c68bbe3ef0e9e685469c8f5ee49b66749c22578b5e34ebe3c7c7dca33f59e67708fd6c99dc235b9f27aa38b599d470b73e4c89d6c78bcc3e2bb33b8978d3abcf8fb933b8b5b267708d3adcfb63c5c3b42ad0e161c906240c80084)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p36 : b36.all test = true := by decide +kernel
def b37 : List Entry := [(1,67174700,30,0x409d3a3498326e5c7260ee9614261395ebe45626c489bf36f4e9f6c5da156870a192236b3ca270dfae73cac25ee5dabc5709585c982265a1528f8e3f2e7d69d1b59588d892d260c9b77ebccf143e17a70b1dc9e284c3ae4f1584a3324dcb1762549f159a5617261c9d36648af3e34a2714ce0ac559448985e147245c9d3070cdbbf6de2b1595bc56138dcb132eb4e995e7c6d6562362438f9d064cc9bc3c509878d0a130967a55e147a7dc983a70cc6af5d64ca130b42856baa694261d1e284c2f4e1d6264ab628489e53942616c49b142e597875e7c6ab36455891e2c5568d5aa3c9626e7cac9a30a489384889e12c465e1d5835e183952abc3a71b9566449970e4a74993720cb726c89832b4e8db4f309c2b46898326ed4f1e661d2a54cc2dcb9f2b53c79985f9f3a66eddd2aa5ec264aaf3eb4e8d2353c79986adb52a6612afcb9fa9e3ccc2fcf9d5a3448b937667951f0b72e5579f5a746db3184e15a344d533c6615e7d78d161c7c983267cb98d287c2e4e9b0f72e7982b0d5b9854ac255f975e1cfb9366169d1e6488d9f598513847cf287c533c50f85b9f2e1d68f1a260c99b3fb30b2b0b936f4a9f3b73c61587bb8c2b09fbad30ac27559b1e663cfbb49a59585d9b32fceb72a7cbcc6943e199e287c37cc50f84f9dd26287c256678a1f0b73edca970f774b9e2b0955e7d69d5e1c78d233e7cc6143e10e7ecddb30b08958748582b095227cc2d3aa4c8d566d58f122c55dbaf8f99baf8ff1a623255e1d5835e183859214195ab54b9478792130bcc242613065f9f6a44e95b17484c3324389843d95242615c287d89621af8f9c2f5a0d1a9578b12130b93074e199f3d548d130d8f242617a70ea932345d53a42615c287b70edcf95666c4b3225c992932ebd954ef612ebcfaf0e3c6dd79d389c32df9b3f53ce9385f9f1ec1388c1d9b2dc9b3b76e54c284e1a98549c2e48957e5d78730fcd9fb6a789c2fcf9d1e665d953c761b2a38dc2fce9f375ecaa77b0975e7d69d5e1c78d13066c99b5f5ab1176a54e995e1c7d471a5e15e3c6919b3e678e1f0878f31c58f843bf2efcd9f3b5eedb54ef613a5d79f5e1c7d951c6e1b2a78ec37d951d84f9da98c4614995e3c689171e7cf79750dc305a912af2ea1b85a953b7ec797530b52a7559b12345cdb8c1b8a0d8c286e16a548993172c614370d16e4da912b6306958548b326048d7e74f97ac90f8a67921f0cc9143e1be6487c22cf932533c50f866ccf1a3e11b7e67941f0b52a7559b122e6cca1a3e11afceb72a7cb875c3c54dbad0add7c7da153225e1dbaf8ff166232d0abc3a35e183852e5c99d604c364cc09846d53302615c287c17245c893260ed76855b1728f8fdcb93318a0b922e4499307661f15daa6747c2b85342a7578d1ed8b947c7c3be385a5cfaa6247c21d60d12b87cd9306a2f1393644c9dad5258ab549edcfb70e559912e4c94f7c7ea9b1072c2560d5c3c5ae1490a2c383075c9972a3cc627a7de992a746989d5ebe93aa3617a74a9f9de3c6c354ef0d845bf3e5eb5797574552270957e7578d12fcdaf167ebe8f2a961d1e552c3261792270896265e8d3accd912b2eae8aa44e12afceaf1a25f9b5e2cf93249cb871f260c934ac5758695847bd3a6488d9f756513847cf9f61a50f86ad909a56122dca977a74f87bacacac23c68983364cde2e78ac2f4fbd2ae4c1d323ead8f1a561b0d2cac2fcd9f2fa5869584ad889a5617a65e953b64e50d857871e348cf9b3f82891f0bf2e1de187a64e9fb1e34ac363869586c60d2b0983fc58f1585e187a7cea9323559b563c48b14729d7b95e63d1a7ced77c7ce15237265cc98c505c917224c9d1a62bbe3fa6588a9c26d8ba60ed8916973ee4fa8f4a9f3b3df1f38344dca972a6314d7a35c893274a989ef8fd95621a705ae1e983ae1498b0e485120c0c122448d1a9983e29d91850f8452112369e4f183e17e7cda11393c60f8579f1a3c8e43e2c8cc593c60f8579f1a3c9b62e1db122d2e5cfa94309c3771a943309532fcebe2c7ecf9536c61f2a614c3e54c2985f162a7cc2d3aa4c8d36848895c3e3543e2a94c553ca0f85b9f2a5c3c7a87c41db177c7cb2e1e2d70a1cf0e14193224cb36509113c0d88cbc3a36659b284889e29346c2a449978746877861b162872a54b36508923c0d88cbc3a55e1838f2860d85e1c2952a59b284491e31546c2c48997874abc3071e50c1b0bc38503d3a752abc3a72ce4f366617e7ceb0662c9854cc3ce4c1984e8d31c6992b85e187874e313254da11245b17a98aa999858912b572571312255e1d7c7ce362e4db126c50b0c97125cc9af0e9cb353cda985f9f3ac298aa614370f3530a613a54c716546e17861e1d38a4c8d36d8b1442444ae1f12652a1a5e152246cda8dc4a448d7875f1f38d8b145c3c5ae14b860e0c80201)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p37 : b37.all test = true := by decide +kernel
def b38 : List Entry := [(1,268501292,14,0x1024cd83266f16545e1b4b8f0ae2ac4a851a726179f726ce9922bc38f173e6cf8f65471785f9ba8ec46ad58c1c4e17264c2a34acd8a7e78b9f3a2e8d1d2c244c35ab57b154c9c2fcdbf3a7cf12b273c9c2dcfb53a5da1628549d90a24e1b213c9c364248986b5b7c69f9b3cd0b352e50f95b6c849c2748dae2cac9c26f8b2a2709aa34ec9cf270fb64e4e13e5cad5b273c9c364e71385f9e3e5ec549130d8aa64e1c6c9c9c25da1628549b936e4eb92262caca270f16564e1a7656993849ba24e489834b8f716564e17260d8a336aca98270dab2a612c3654c1d86ee3654c612a789af3ee4e927244c98566efdb6547613b5ecaa7270f1562b2a9c4c354eba986caa75f0d954e9e126d489528e8918336d954f84e977c58f2f3eacd9a562858fb261c4c35ac98e1f0cdb26507c364c90f86c9891f0d93263e1aa6387c2ac51b17bd930f84f936a44a9d3c48a4db261c4c364ca0f84a5930e2616a50a9d2f76c99d2709d5e7eed9312261995247c36ecae62709b6e4cbd93424e12250adb64c4e13abcf995e2c7e964c261987c5375b261f09d2f3138aed933a4e13abcf995e2c7b42a50b071336b2e3d26f553e234b8f2f3e2d70a2e3e7cd9f5aca923b092ad5f4b2a4b09524fcb9efaca8ec2f8f1aad5ac9d2270f164e9617260cceea44e1eec9d2c2659916e54992546959b2eb8f0a3e745d65c7ab4e4e2b27489c364e91386caa72709a666d9912666caa74b0d53e2342c92e3cb85171e2531648513070d1e0d86e2d6c344c3ad988a352a748d87629f2df9b3f65471786d54da4761664c93f3e6ec631185266cab11a167a7d871a261ad62871b87db0e370952452c98e37096b0d289c3ed869584cbf36f8d3e2c7ac38a270fd61c4e134fcdbd32fcf3d2a74fd9b7699922646c63118546959b526458a125ec1f15930e261b26507c364c68f85a9d2a50bd93622c1e0c9bf6e5df5c785312a4cbf161c6e1b563691b85993247acacd2b08ae2cc469c98372edf166234e4c0a726de953a648d7af64ca8985a142c56ddbbf6f8b315954e9e17449c91306970a3c4ccd95cebe1ae76c9c3ed95cf84c95b2b9e1c246cae7270f16573e17261d9a335cea8986cae73b0ff6573e13c51b962acc933224ecaf10a365d69d12bcfaf16bc38faf5eb6962a6e17a74f1f2b06c3716b64e6e16a54e919f2ec9ce370bf3afcf1b3f6acaa74b092b18c462cab11a52645d69f6258beb274b09ab277cdc345e993adcab322ccd933f6258ad593b096130acd9354685925c785092f5971eb27c45c7a62c90a260e186c98326d4d7274c4d7274ddab4e4c1b5c797871fc558aa2f15f727579f5c787b93660d4db4b8f2a34e4c39367570f146488bad5ab4fa9e5d2c36aa6122f0987e6cfd4f245e1b553091784c1f666c9cf7c7cd0b9f2df9b3f54c90f86a98b1f0ba36f8f9a161cbae1eb851e251e7cfa3a4d0a3848b726f8f1f165eae96cd0e123a5b313874b6a9b08b5c2971e3a3e3cf6e7cbe96cc4e1d2daa6c22f4b711d5c2971e1e5661f1519a1447c245b932fa5b3138578b1fa4d88a872c2560d48512061812244af5ebd59b59d5131f0baa123e1762cdf18a83e17260c92513c5b2898f8493f36784df6283e11a766d8a1a3e11a844915e3cf930f3759d41b09db27506c23675310f9b35d531516e4cfcfb5c2988d3936fcf1f522dc9832848893aa1b8b5b143709da3775b1d5309d6e7c9a932848a916246a71e1cbd7af8aaa0d871506070cfc544c6c2ecd8bb67506c23c4bd1a74fd7c55506c2f4e9f324e6cea1a3611ad4ecea0c0e19d43c6c34e75121b0927e6db933f54ea0d84589b27506c235a9d5c7970a1e5e9d3aeaa890f854487070a891c3e148a247c2ac58a12c2588c3d3276c5121f08dd94487c27978f3e6e9d7faa512c27dd1e7428d9a25366e2ea83e1df1507c27ce89c6c507c2364dec6a509c26979f5c784af1abc5ae143e6cdc544c1c379d9a36b8f2f3e3ced94a80e11b367bd3e76fe36a89e1726ceaf3eb8f2e143d48b5234499277e9d29b654a1b846f1b54a617461d9916b851a37b258afba366891e6e7da9d6e4d38f2e1ebd9af37db143708d3e6da9d62643b52ec49a11244ad7a76ad53af36c7d83708d6a74a91a6e489930b878a374e9d7b3f6553185d0a30844b132d4e95226cd1fb56afe4fb09e1fb260ac2ec5bb326cfae1e6055ffb2aa7c2b850ffb2c47cd136c5db124c1db1e2c503448d6ad47b526fad3abcf8dad8309c2b46896d848cc35306038599126bcfaf1aac48b376affcc180e15e3578b3ee4eb922e449b323db17304a7d7fb2aa7c25fecaa5b0fd9553e12e4ebb226d8b921f1fecaa3b0b6245e5c97664dfd6d466112bc68f3f1fecaa3b0b6245fecaa330d7644db1725f5b519844af1a3feab11f166a3dab4db0a1587e6142b09f9ff30a1984fd2c280e1d69614c2446ab122cddabff30a0384fb93ae44b9226cc989ea85cf97f64a1b85f9d374549942444b7263550b3e6afb53adcfb726d48956c48bae1e2ad476c5d70f30f8d3624b851e2d5941f156972d21f162a243e126e8d1b42444d4a243e1a87c4685ae1478a92bff4c70f87e9961f0dafa6287c3f5f30f8459bfa6607c26090af87c468fdab4c0f8afb93a64c1b7c69b125c29f1f3c5a5cb9ea1848f85438c1f0bf3c65f9d6e4cfd1badcfad3a4d4991a6d0911352870f86d54c283e1307aa5121f092a94c4685d6512c5c2890f85d18357d99b6e7d991264971e157f59941f09d6e7db1e2d7efcf50d1c1c2f36a0f86a6d41f09a526448da9e507c3c54a0f85d187665d12342d70a3679b9f6a75b936e59a912a5e5c9bb7eb66a2466124dc9b72c5caf16980e17261c913a64ddfb6b309c36d6a19871b6b330954244c9bb5d50cc37edacc1f09b6a5caa122744af3eb8f2f16b852f1a3c394972e7cfa959b972b22860f86450c270d2512c449d9a32fceb7265e450c1f0b72e54a262c1cfd9bf6a8fadb09612b5717d857095665c9923f7e8fded4c612aec9ba247cd185a754991a6d091136ad5aa9830bc3552c17846d4c24661beccbbb3e4d09152344de767efb62eecf96764dc91326c918a8bc57efcee985e1aa99cbc236a74c2f0df5525e11a98b073aecc97764dd9f3766da8c2f09d9f76da9d3309d0eecf9b5265091523449a16b87ae3cb85061880201)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p38 : b38.all test = true := by decide +kernel
def b39 : List Entry := [(1,2147549484,29,0x1024cc9b32244b4f0c7d54e361faac458d2e14bc3ae3c5030e1e71d3314f8860f89a9728e9858386cbac180e1306ea6ee983e16a5cb352844307b5d301c312d74c1b0d3b5d48cc366d7583309834d8f12b5d6ccc36d4e9984d5d6ba6613cac51b624da972c19a94223cad4754c4ea860387575433091b5d50cc23e4754330862c51d30b070d9758301c260dc4a953a6178570a624d3076a5d71e2c19a942312d74c070b522517061e54759b312f54acd4b95356a7da6d230ac2cc9920eac78a9df7191985d1215f71699847bb2668b5afb8a8bc26970a5c3c73c3c18d917861e1438305c48932cbac280e131abaa238757541b0baa1a3e15e3c393d54c45c8d9bcf30a0384f59ace893a3c6cd186a5da912b72d5a6d834ac37d2c1b845b62e983ae1e28db6254dd614470b52a45b17fb260dc3f653b1847a60ed8b936c48d186c78b0eb366bd666489dafb8d72c269b122cf0f1bb39aea238599336f0f362c5c8bc30f4a9c281a2469d1ac59754307c2d4a9135e0f88c362e1cf16292e7cbb0c1588c5eb921850385d50c2b0b52a44a167461d1e342839ba4c2c1c366960c070983752a4ea6d891ea4c2cac395261786cba3048d0abd55261786e3a3028d52f36661aa930bc2e851a6c48f1b624da972c564754330b52a5088b0d12a59b339b2b15a66489da6d244ac2cc99217f7192387ee322b0bb164dd123428d917861e1e2cf4a867850e448d7baa0f843c6bd41c1c21da976a44acb9763c6d82b098b3f6aea985a9522e8c1a146e3df4baa616a54bdf4cc3e10e2ec3e35e3189f1a3078b14977d5497845ae14b8f06587072d1e306cc8932259b55b65138558b15f70ea986b7dc544e1fb8a92c2ec98b74289352e54d5a6c4a8fd96264489b42a68b1b787830e7860a1cb5d309c2e998a7dae983e1b5d306c2eaa60f85b972d6c8e9984a060e545cf893e759786159b141de1e0cf0a0b3952d754330948952d74c270db53a6615c285a60eb8f160d6baa19863cce983e10f6c8e99843166a5ca158966d7dc5b56134b851b786171e0cf0a1c1d6998a259acf309c2ac59b7861e1e0cf0a1c896bb8ad754330dae984e1b6a74cc22d70a2cd4bae3c55e1c28b830e1e322449939e1e3946bdeea83e10f2f57542b0d9d5d614c260d2e3c2b575b530eb93aa6135b6aea984f33246cb93a393aa2785b1226983b62ed8f16b97ab54c287617429d1b2468c4bb0f36c2984c53c6a513c24dd127460d1b5c28f5cb6db18b7c5b63093374f2c584f0936c48d184c1db1e2cd4b95b346c6d43b0d6da856115f7162984d5a6c4becb1322468b1336f0c3c3cf4a9c1c5168f522c32d1835091133224c8936d2e15f715298570afb8c458d2e3c3c30e7861e9528722468d38c1f1362e7af4eb4f30ac3ddb4998559b1628d796983e16c5cf0f0e58a4f9f4ba603871a4c07095a64301c252a48ea866128c4a910e2cf3315a798361b5d3ccc3bda79984adb21e66128593970f6d260386da5d330b12a4458f0d1233aa183e1b5d50cc23c3e2a180e16244acb9f318383843b9226dd50c070e34980e12b4baa1985895222e5dab6a301c269c987244ddb55266116b850fb4d892e14f8d78c180e17245f1a30b879e2c525d54985e116b852e3cb87861d5225aab69b122ee489bfb8301c3934b1986bfdc183e1fb8b4cc23c392fb8d4cc25d893726c8fdc621c69e1e0c59e187a55e143832a44992e950d070b9226e99d41b0af0eb8f0f1c1a5cb50c281c34a8503878a540709a5c797061c29c987244dad1e3224cb95f1a54070937244c260ed8bb63c3834b96a1850386950a070f14a80e134b8f2e0c3853930e489b5a3c61628f4ad4a54c51265f4a86e15e3c706a54301c37d2a038476b4a85e1726d893d69c45c8ad1e30b147a545bd3836ddab5331b4c2b08cb5117065c30f0e242a64fb52d70a3c3b1b710f18f4e1527327cb893f8b4c1f08728b832e3c2875a662b6a68cc2b852e3c3878c8932254d287619ff70a0f87ee35530970e2bee2d5308f0df7188b0e7878a4fa9f7188b3c3c3b8b710f785063d2a70d3930e4da916848a91a24c8193064ce9d3ae3cc1a5617468c0a3c90a068f63a89b85a952f63a89b86b5f6226e1b2a34bc2b85133cd4b954c592140d64c68f853060e3a7469d65e6112b0bcc14261f1e60ac2509ba346159b1458f5cb8f3189e758470e93bcc612ad89362e5aa9d82f0ba14e8d9a30792140cbc3af1c3e74eb1134bc362269785b44d2b0ba346de1814792140d5ec9d7470975e1c7ce9d62269786c44d2f0d889a5617468dbc3028f24281a746d2c444c259e143d64e88d874b2747096d6c9d1c25d2140cbc38f277d889b8578f1cf4a9c9d3aa566a5cac7447c41de7512b0eb93a8e134d89178f33a88f843eaea25e1666cb938fa5f30f843b52e54b0a3c90a240cb072d1eb0e0c16446cc749c53e67491f0a60c1e8dcb5d244c2b831ead6ba99385e752270db53a4e1344970a3cd4bb42c90314276c2e938488f2a3a7cfb26247c2983071c7938a75a7922617850f56acf24793878b4f2709a24f0c1e4e5d3164850307b6c749c36d848985a142b6d9093848d939e4e14c1d71e4c592140c3879c9ee938a7cce923e10e55214481961c1d6938878c9946175127091a372e3ac164e1758244c2b830ae5d609c26ea758270aa1468c1e8f33a48f843b52ed0b240c509dcb90bac1384c1e6a508db53a4e1562959b1e5474e9d3e75985e289c35a1751270b52a5dd123445e18566c5262c1cf24281a8e96122616850ad909226185d449c2d0a94235ab4eeae4e1d2c9c9c254917b2a2c9c36aca922709236f0c3e34b851e4c1d316485030e9d3ad716d44e134f0c1e485035b6544e11cac52b363ce4f9d5ad9891f0969ce9848f85e1c3c5d59b141e8c2ea24e12346cdaeb04e1316d4e938558a364ed85d270912ab0e0e48512069d6ba61385e1c3d6d4e938561c1cac524289032b363c60b9d3a75c798c4c158adbcc265616c489b62e983ab362cb3a34628d7b215d1c25f4b214709685e44ac3c590a384d696428e12c4de1822f4a9c14792140d468d8712261b963048984c1e8f64c48f843b52ed0b142656c849130c2ea24e16a54a118f63ab8986fb0e130df62e261ad66fb1813098666c9133cd4895b1d5d4c2d4a94bec984c37d933b85a152858bdf64c3e10e2ee54b963cc1386ca9e6308b5c2a5d95305e116b853a3668c260e54f262c90a06a36238ac851130d79e15d1c25d3074c5836b6428e1284c8bd2a7072d1eb460d1306d5ab56de2b15c932d68f1a31b146c18b4b5c3c713792c571e512470b52a5170c5c1875c79244ac3a3c91584ab62eb870c6c19b142d5357944b094b8f3a61587ba5e2b08d5c386360cd8a16665d895262e4cde1e48ac3c6850985b062cf4abc28b870f16f46bc187090a3d265dcb92f57942b0f1ae45612ce896af285616c58ba40cb870a3cd4a945a3078db9df1aa385a952972a566a5caf7c185e1ef8b4cc23fbe292f0ad1e34b77c545e154287240c792141972e54ef2c4c89163c32e77c6aa61e35c93c2c89164818f77ae22e90614625498b9337be1c470d7e355d1c25df163ddf162384777c6a8e1283eb77c688e12c9032c1cf0f242831e95ef8c44c5bd1a70d3930e4d91b56ad5b78ac571e30a270ad1a31b146c18b5c792289c363c915846b62c5170f5c1970c1c4e65af185611971e7544b0d36a5cabcea8961ef1792c2549b62c517065c3072b1ea468ba35787922b0f16242615c187362c5c9bd2af0a3d1af061c2428f5cb93272d1e365cfe26247c21c5716d44e15c287cba3df16298498a7a5568f1af8b0e4818f149f2ee2428b8f0a1d72d3cc270ae1c792141eb468ca34ee5ca7df16a585b16247ae77c5a6615c38f0f18d4a172b72e4ceeac4a850e3c52e77c5a661e2da8bc2a850e4818f2429ddb8878c26a468ba357be1c270cfe2d3c9c23df0e3ddf1a1384b179ddf1613847240cd0b3c3c53be2d2708cef8c42c9bd2af469c34e4c3936e48893280084)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p39 : b39.all test = true := by decide +kernel
def b40 : List Entry := [(1,4254,17,0x40a142c58b976757977548d13da9885937e5c7a83620cf873a147dd1b3d7a6d7977950e15da9885937e5c7a82e20af469f974a8591845ba1479c89726ce9a3362baea248e12f66bd9acd2888d84334a222e10af46a81424fb32ef0f1d666c99aaeba892384bdaaf6aab2a242e10aca890d8433e1ca048a3eccb9e666c9df714491c3df0e298499f714491c2cc9bb3e6ebf1b2ea612ef8fba3678d5eafc6aba984bb93669e9f7878e99393a758bd6a64912b0b326ac59b3e66cba375e67d9470cca227e17a35e9c3a7dd1b32c89aa16687a8122ad58b16b3992470b3266cc9c1554c89d859135428d0e6c19b1e6c5cb4d9b62ed9ae5449c2cc9ab166cf9ab56e57da4b0caa247e17c39f1c3dbcafb585b1e2c7cd3936c49a916647a81426cd8b1673952470b3266cd1c134ca91b858935224cdc6c79a1c2c35a856a5da9d2a5094bb56ecdbb552a6e5e2665cb15f0bc451e1c7e3cf1f3a4c90b932e552cdb491c24ad52a1e4cdb185e1c28ccbae0c58f33244d79f1c3c6d2a56a85d758511c2d4a9d7870a332eecf9e2c4d247166da48e1ab9e092384a739a48e13a7cb668e22f9b692386b678248e129d6692384f739a48e13a7f36d2470ef9a48e13fce692384ee78248e1285b34b166da48e16e7da9d6a50b172acc992166e5d99d43c2f1147448f5ebd39d44b1b0ef5163612a19f972cbc69fa0ea889785a9528e893f3e787d45e2a9dc542fb52ee8f126a50aaf1abcf8f1c745d0a55999727265ddbbbca89b85a97764d78e6a14a9fe5d511c2d4abf3e7478dbbcd4a2384edd767da9d2aec98b2c51d127478db8386a5da9b76d5da5e48bc3bd291784b3f2ec49955e38f1f70707d25e2b77d99726bcf8f1ae4e9216e4db8346540a5024c089122c58b35aefda64e613e59d1e375addbad5b2b971b0865438b9316f8fba367b4c9c470e9938d61e74c9cc26c9be3c58ed6b359a973ae8d9ed1cc5a64e2d85a977a7cebe3c58a9c3572d56d3271ac25a9dbbaa468b2ef8fbe2c78d3936c499c727589532c0a3024284b03080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p40 : b40.all test = true := by decide +kernel
def b41 : List Entry := [(1,4382,24,0x146850a2c289018584d2030deb2c24481844bb167de1e36f0e9cb2c2898185e1c3ae8d9ab2d4eb3365ef47bdbccc018470f6c1b7631073ed8f3438c8d362e589922856bd7af4d8491030db7d1c4fa258185d0a3abc78b7478d12aac2888186add7d8440c3f3e88184d2f1e342bc3c70a72c2206196e853b16e891ae51c425f9e7e3ce9b0e7cb5bb76eed9bb4be7d103096cdf440c24978f1a25f1e394a830a220617870a16a912c0c2e85127e79f8f3a2cf9aa54a84e991380c239d0a6c19b1e2858d668e2246cbdbb776a30a220612876abec220617878a309a2061612440c36aab088a0610af468a2cf0a127878e9c167e8289a2061c93440c258a54c14440c251916246a830a22061ace8f1a614440c376d3089406114ec59f7879e1d39779c910309d767dd1e3458a33246e830a22061614440c376b2888c0610cdc39f7879e1d386adddd72440c274d373e58a3324ccd972742a5cbb763ccc0e0610f6d78b7e6c7b60cf870d3ed8b9eb8e8f1a2d598491030dbb766b3090c0610cf8709167d99b26e8d1ecd2440c2cc997612440c3a3888185d1e746cd5bdf4600c27d99b64689e99a2061664cb96384aedd958340c36ef2f1cfcf1b5e2e3cac0c0610cbc72f16687b068e0615e3c38d3f7eb56c18480c31e57c703087b383e30187095f03087742848f746cd06247de1e6858e350ad4b94a152b3c3c718491030dbb753088185d0a16f469f7479d1b356f4cd10309b7a7de1e396e3dbbcbc70b7a35f9e1fbb1883bd387d99b64689966a149352ed4a1d2a46850a357c513030b936758512030de977bba940308e7e747ba15da9885b70e7dd1e34ccd97ab7aaa890a0610adc39f787999b7068bbc3a72ab0a260617871c9b3ac8d362e589d3af5e6d291a0611b7978e7e787b912ec5873ee4e9ba6e8d9ac53480c37bac520309e767dc9d377fbc530309f7479d1b344eddb9b2a4681846de5e39f9e1e2db873f36548d0308d7224ddebd52890185d0a1cdc39f7479c1c746cd5fdb1480c2e8d1e6e7d99b26d42b53a5ef5e7d8380c3330a81866605030855e347ef3300610e39e9d3f4dd1b644cd360cd8f3438d8b962a5095fb74ad506c50f166648997ab558505030cd7d4140c36b07c5030922cfa228185f4c5030e0f8a061244d78b0e3de1e394be681869445030d2a0a061974942818451626bc38f7cd2c0c2bc78b1a14a52cd2440c24a9372ccc9132e7ea5dbb4a8681865d2a140615e39d1e143fba540308b1a7ca38386afd3b6fa458186baf0e3e94b10d176df48b030cda52140c2157871fed29018468b2d725d2f96061173657cd0308d6a147947071d1e3448fd09b4ca681846b50a49a942ec49957225c9d726c899ab56ad4acf0f1ca36f281d170cfca9805c2b448b5a3c6b70e6db9fca0745c2dc3b73ee0e1a274f2c604f093726dc1a7070c960a74bd6ad5a95bc60786c33f1aa01b0ae142d70f1cdc39b6e7f181e1b0b70edcfb838649d3cb1813c24dd1b7065c1c3418f17a7963027849d3bba40db186f69955061742873a3c69a853b72ee98d306172246b60c79c1a7274cb70edcf9b6e4cbd9b36a070a270ab162aedf9edc397ae06c9c2ac58f7c386be3e7849bb57ad5f9edc397ae06cac2ac58f1439e8d7a7cdbc3c75c1a7064e162ac0a3024c0890)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p41 : b41.all test = true := by decide +kernel
def b42 : List Entry := [(1,6174,24,0x102851b346cd0f18512c37af79bd4c611cf469f2dd30a2585b163cf0e143accb95364c952b54ad50f18511c376ef9bd2c611a7caf2c288e16a54ebc3850f332e58d93b79b692384ddbb36aa549ad42bf1ef873d1a58ae0c288e16a54a3c3878e9f665d99b26488de9d7a75db966ed0aa9446c2ec9915e1db172a6db122836cd4f2a511c25285489e361dea951c21da85644c93d1ad4a1522fcbbf367479f0c5a850b2e8df95288e16a54e9422e891e7072ed9bb55271b8578f1a6cfdea142a754470b52a44a5b644dd1b245acd4f2a511c252a50a9f44ec332c89d8540440006959b05071865e1c7b50af46b22649a972cd4a1523439a913b0bb2645d127e3cd9f3b42cba37e5588e947c59d123ce0e0e35766dd9b7ae5abd42aa52170bb26497876a5cb1b6a44a0eb553ca544b094a14a478b877a664b0876c1989322f8736285893f2efcd9e1e7c295a142d3937e52a2585b163c509392275c1cbd6af5549c6e15e3c71b3f76850a5e512c2d8b12296d893726c895b553ca544b094a94297d2370caaa46e130110001c366a121c6157871ed833e1cc49916c5cab62858950ea948dc2ec9927245f8f367cf50b4e4df94e23c51e957244eb83835c1a32a05281222ad5ab52b3c3c728dbc9d6c5c32326ca1708a5a2568f1adc39b6e7dd17164ea62e190e851b5a2568f1adc3b73ee0e1a274ed799629e13c4dc9b7069c1c325829d2f5ab56a56f179b1b0c8c5b246c22570a5c3c7370e6db9f786c58bc98d86439126d70a5c3c7370edcfb838649d3b3e658a784e93746dc197070d063c5e9e99629e1274eedef346d8c27af69954de11ce85350ae8f1a3b72ee98d2de11ae44b60c79c1a7274cb70e6db9f6e4cbd9b3a138ad50e144e115a378b2c5b270937c7cf0d126ed68de2d32c5bc24cdbd3ef0f1d7069c193858ab028c09302280410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p42 : b42.all test = true := by decide +kernel
def b43 : List Entry := [(1,12318,17,0x102850b162e5ea5a508c37950e154a9885b9127dc9b3b5f351247097af2e5d7ab813860a1c7be1ce4e89ed4c42cfb32e4dd0a746cf1a335ebd7b362b59694449c3534a23845a8142433c3c68ed5f54485c3df0a0b84d057a74c873eccd93cd4491c2cc9973962c5aaf9b892385c9d3ecc99b3272c57af3aca812e8d8a991c43839f395ebce99f447c34cca23878a664709c502550b1e2a66913b0aa14383bb367ccb22669b066c79b172d1e3d7af6599b626499f6c5830fb162ce72a48e1664cd9a392a58abfb2a8961f65c471d9b3e698933371b1e6870b076a15a9d6a5ca94252ed529225e1b76acf94b05e17870ed97e7479e3eccb93242e54bb59b692385993254b36d247092a542ef2eb6c613af0e14665cb33244df9f3c3c752a56a85de69758c275e1c28ecf9e665cb13ce9491c2cc992166e5d99de5549784f554ba5e1bd3aaa4b1b0865e1df972c7fcaa92f09e1f5178aaa5d2f0af3e3c71d1742956665c9cbbd77ce6a7709d1d75f9d8f2a278d87eaa54708e0d2ac88f840234000635ca07071865e383b50ad4e957e5dd933e3eaa54470debad4e8e767da972aec98b2c51d127478db8386a5dab54978addd62549d29225e1f6948bc256ad22e20ac4a935e1df975e38f8f7275c1c3c485b936e0d19502540a3022448b162dd9ad938d1386dbe3e78be44e22c75895275b2adc270967478d9cb165d71a270d6c9c689c258fd6757449c33eb5ce923610c1c9977c59f1f3d6d8937a7caab1ea871d38acd8b356a9dcada64e3584b70e2e4e1beac78b7c7df163c71c9d2e69c9b624d895322581460485303080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p43 : b43.all test = true := by decide +kernel
def b44 : List Entry := [(1,69662,26,0x12244bb72adbec12061f9f240c2722dac120617a70ada4e20a76eb72afce9726bc3be3c3a52f1c34f8fbf7fc60b030bc3878ed944b240c2c1648185f2c9030be3c70ab08960617d12c0c2f8f1ced12c0c24e73e7160611cfb058185f1c7c38f226960616a15b876e4cb951a4671c5920611cc1648185e1c7c38f4e60e2c0c23bc60b0309e5a15e957a7069d3f6efdf758240c2f0e1e5a34eddbb66fdd8d74e3018432f0ed4a3324dcb1c5e38f112a36d749030e36920616a45b872ae9228185a950ab469d2e4eecebb65f246030ce48c0612e44afc48c0612c19f1e3916d609030bd3856d245030857e5df9e3abc3af1cbc69f1e2e54f9e7138ab4d4e15f9d2e98b060eec99fbb6d648184ed6c12061fab240c271f9d3e3eb4c7120612d5ab5fe4e240c2754389030fc71206138ec9bf3a7ca17c8e240c258356c12061bb7eb949030ad0abc3972a7169d5e7c78d1d3aff351c0613a3958f767c5ba24e8f1b972afddc5f240c38b4481871489030926e58bf7892061265578d3f76edbbf96298185d126e58b932a35f1f3c387ddbb4e9f78a40616e59d1e245fbc71133e5548d16e48b838e4eb936644989162cd9b6893891289030fc8920611d5a2481847937a55f1e7a34fdf9f39f449030a248c0616e58b860fda2481849bd2af469f9f7edcfca5440c2b428778519927c589977a546be3e7950e563c5913b3eb289030fd5920611c7eb709030d6512061bf3eb949030ad0a1cbbd2a39e9f3ae890dac9c55b84818569d1a3dd1e562cd9cbf3efcfbf527f92a80615a143947c58bbd2af4e0e3c34ecfb8fb848184e3e3c3ae70fb806139727bea14061654280c2a22501848b7265c3faa140612a51d127c59f1c7c38f0d9f727bea12061694240c2a2448184937265c3fca120612c51c917a55e9c7c7873d1a74fdbbf6d64818568d3b7eeaca030ae1c7adac9030ad1a74b93b95b848184e565120615c38f5cadc280c272eaca0309e5a157875e386db5920615a34e9f1f3e7d3b9c3ee0184e537448f393a466cebaf8e1e4e182de7a71f9e3adcb372a5fb7f15def77c0c255f1c3dde298185c917a54eb72e4c39f543948d563c5df7479c9d767ee715b806138e8f393aecf8f562cd99135ab56bd7d70f1d7acd9511180c2d4a9112fa830185b954e3c3bc3ae0c9c976f2a0903093a1f500c2e4eb838644aa16b878e3e50317a74eddb9d922301843595625f9d1edc3aa1c2db953f7ee64a2206128dca9f7275c1c7224c912f7f24f1649a2061df24c0c257bc9303099227efdfb7272758030d9d32440c2f0a115a14e2a1c35589177a4e332606172457065a146b912a858e7070c9d6e55b871edcf972659d127479d1b302acd9b36e5db0344e17e7968d1e7e7d50345e19f54058f86a80b1b0860efcbbe2cf8e1e3f6d502386daa06b0db5408e1b6a81dc3a5b54184e133d6d503585f9e3ed4a352e56a811170b52a147c0d1c5e1aa074bc2f8e1e81a38bc2f8f1fb6a811c316daa06b0c75c18f352e56dab1055e1c9af3e3c7291a2c89d1366cc99703689186bcb0224610eccb9381b448c394b011859927a709defe5808c279e9c5e383b52e556857e7c78daa0448c2ec9bb3e2c89d9f3e7dfbaf8e1eaa5807c354b01d87faa58309e2f54b01d86a9601f0ff54b0612ee893e2c79e9c2ab429d0e386d9bb5e044d1f0dd81f711c2f8f1c0a1c6cf811247c33ea8112708e0a1e740fa27611d5a7a889a3e14a143947449f167c71f0e3c34a919d5aa9a03b096aa0386c3540d1d86a8123b0920ff5501d84b061cfcf1d9d72a81c3b09c1cfcf3f3a5dd933f76edde2b960c2b42953836dae0270ad1a76e715c0e6138fcf3f3a7c7cfbb3efd77c58f54762aa074ec3c5501d84e262c1bfaa0770be3878bbb261ce8e5235d9f563c5893772e5dbf8c0ca985a916c58b95bb032a11854891af877103ea61819508c3c40a1f878960530f16c0a610a1d48d13c550298458f97540a17845bf1e5df0e2af8b1f287ae71034a61e3281ac258a5ce20694c37f881a530bd2a7db17644cb14252e980b2308b976f8c6d830b9224d48d1ea458997c55017845bf1ef871f3c76e5db9778a60230a91234a157448f4bbdc550118477fc404613ce488f7224ebb26ecfbb166f881c6b0dfbf2eef07e2b6dc9872aa46898192c8c2a448b2ef8b0f7c39f1f3d7eff0d62bdc550358475be2a81ac22d9132c48b8f9f5ffe20230ffc5b061125df1678507be1c79e8d7a55e9f3b7eff0e62bb4c0e11854891b7b8aa07308e6858a942e3e7d7ff8808c3ff15c1844977c59d121ef871e975ffe20230977a55c917a347b91275d93767dd8b3670ccbb33bcaa02f09ea8bc43acdebd3aa80b1b0865e1df972cbc69ff2a80bc2788d503a5e15e3579f1c3ce8b9726edebb4f2816470cb0226e16a157872844abb26fcb965e38fdebd955037872aa0770e554b0612bfe554184bad0abc3932c39f9f3a347debb7aa80e2f0e5540ee15e347bb2658e8e767c5ba24e8f1b70714097064c4b9f664deb93e68141f0d1ca0511c2d8911764c3072859f977a55e9c1a75d993ee8f1bb326cdeb3c57023848ad0af4a9c7e7ce8d7478ddeb97ae710287e1abc40a23878de053093236c0a0b842872859f977a55e8d3a7e356e2e81ec2fcf970fc6574184b3a25c5d00d878cae83096744831ebcecfba3c6f881c670dfbdc1f8adb7261cb177a55e8d3bc40e3385e9d3f1ab5be32ba0c24cbba241f8bb1067c59f1f3d7b8cab830ba2459d9f7478d9c323d50e542d4095060508)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p44 : b44.all test = true := by decide +kernel
def b45 : List Entry := [(1,528414,18,0x102850b162cddb376754e227611d556857e5d78e1e7dd1e36a458d50284d75d4491c25ecc9762cdd7aca2488d8544913b08eb54491c23c307d54491c25d40a12f469fbf5efce742a64710e1e1cdceb2a04ba362be4710e3ed83362e59e1e3a70d28962714491c35d751247097b529d8b375eaa89222e151244dc236e5124708f0a1f651247097502453e1c7cf5a726de1e3a72e5ded4491c2e8d9f3d7bb5124709ff14491c279c9b7224ef0a248e1386ac5ab57eab89222e199c491c21c2bb167dc9d36a048a3972fb4a2246197da889f877994470877a347aa1c2bba544708b3ee4db91276ffdc388e13f7dc9b7a7ce9c34d83363cd8b963362c5eb53657123708d7224d9fbf5efcd722654b10d1e1cdcdb4a05393627d4b10d3e78e19b166cdface2488d865712470870cec59f7478da81424e5cbeca8911865f6a247e1de5512c21df0e1ea4689eea512c22cfba36e851ebfef0e2584fdf746df1f3c70c9ab8d8f343859a856a5da9d2a44a5eb57af59491c559c4913b0bf1e5f04913b0cd95244dc235a850cd4b942a46a3d2af0a1d387cd8e96da58a5bf1e7cddb48bc565f9d1e7fa6d22f0f4f36961eaa6d2c2387cda5234bc235f9d7e3cf9b167af54512c5e62a2587cc144b0912be2588e943ce0e19b52e549bd7dc6d74b0e8e369612ad8a17a0da3888bd2af0a1d5e1ce0d1c3e5ca92bc68e1e7ef54db09616d238bc376854da48e122f0a1d5e3479c1d3aa48e2f08ebb777d1c4b0b42855f9738bc6bf3abc70f3e2cdd0a955b177874e4a9d6fa6d24709bdd244bc2fcd9f1e2e6612470be3839b066c5ca916c50f5eb57a5dcbb377c52170855e1dc916c5ca945e347bb167dc9d363a854bf2f7a522f08b3ee4db62ee4e9522d8a1e7070c96976673a3d5178875eeea44bc27dc1c747acd4ea25e1707178d3abcfba3c3879116e8db8326940a5024c089122c59746cd55ab567cfef1b45c22cfda2e21f531b57170bd3e731b66170964e1938f0eb4685726cb9db1a62e25874c71167a74e5ce34c5cc271d1e6458d1532c08b028284b03080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p45 : b45.all test = true := by decide +kernel
def b46 : List Entry := [(1,2101278,17,0x40a142c58b97af54d28461542873d1ae449f726ced75d4491c25ebcb51244bc22d4491230a89223e1512445c21544911b0865235c9d12bc58f0f9a892384bbe1c7efcba542c8c22dc893b2e5c6506c41b79541f0ef6a82e10bb5ca0d843077c3948d1ee4e89ed4c42cfb32e4dd0a746cf1a3362cdba94491c22d40a139a892384dd9b37eb34a224e1a9a511c22c33d1a7de1e3accba8142599b266ad5bf54491c2f0e9f3d9a892384ddab57fd6544b09f7875997502451e666c9f0a248e1bfc3ee2985e9d3eccb93cd4491c2cc99bbf7d7512470b3265c7be1ce853c3af8fba3678d193962c5acd2448c39b892385c9d14e44b3266cc9cb16ecd99d33489d847281424e9f9d54c89d8473a146ce5fb91df5111f0878f6a888b842ef3288e10e3de8d7224ef0fb88e17a74e1fbee4ebb3e6ccb22669b066c5db1e2c5095ba49238b36d2470e6da48e1cd244bc33b34911b0865e1d78e1e7facd24709e179a388b96246e5d9a9d44bc28978aa7512f0af1afcf0f3e745d2a12e4dd75b511c27672889a361511185c21432f0efcbaf1cfce9f1a3ef548e21cecf8b2859d1e7448db8386a5dab76acf8c225e17870eb32e78fdbb565f9d3c7c792174ad50f18511c2f0e14665cf166648dcbb33bca912f09ea8bc43aa7512f0f75225e13fe5489784f54ea25e15e7c70f3a2eecb937b9a9d4708e1a3cebb3ee8f3324ec59b7070d13976a6b93b497886ddb535244b170f74962e126fcb855e1d78e3c7dc1c727694912f0df665dc9d26bcf8d1e485b936e0d1950294093022448b162b5bb75accf9fa6528f872ba51b0865a1438d543958f3a5c98b7c7dd1b3da64e23874cb1137c78b1c356a9dcadc68e2f85f1f3dc6993984b1c7274b9a726d89332c0a3024284b03080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p46 : b46.all test = true := by decide +kernel
def b47 : List Entry := [(1,33558558,28,0x102850a15f351247097af5e74e99244ac3f7132384d2f1aa04af16287cc8e21cd83073ed8f362e5abd7b56aabea248e1b94491c23d4090af870a7874f77c288e1341cfda6c7991a2cccdb32e4ebd7f65491c21cfd7f78491c27cd5f9b36d70fb8d617c78d2814247c78fe8d8978e0cbc58ff65c41c69f666c9b50ad4eb52ed0b152248a5ab52a5deaf337893060f4336f1116c50bdfa0cc8bc2875997265a6d7ab5eab3224ca16ad5eb4e90c2e10c4ca7ba382e16850b150abc3bf2efceaf1a7c78e9d5527178475ebd552da586fd06645e143a4eaa5b4b0b3265d7872c3af4ea5c486c2d8a065e1dd937e5cb3f3abc71f1f3aaa4e2f08ebcbc72f3e3c68b364a850a955b172d5e6caf69491c22df0e1fea58869fb7ee692384fe6962365efcbee948bc22cfb336ccb93bf2afd2da48e1664cdfba525e1f7ad29c26c68b1ef873e3ed8b962a45e1d24f0a1e502540a7068c089122d5aadc289c2ac59b60509144e29f3ead56044a5b6e4df9b2e1df16f4ac455e9d3f7565138478db75b651384dbe3eb878eb56efd5ab6ba48b8568d0a76fcf6e1de8d3a54b93a75717122b0957e74bd5aafce97ef4c4ac2549be1c7edb226f8f96604558f605092b362cf4f9f3eb566050956ad37ee1a270bf36753850c53ee1c270b02849b936e54b87f89c458f8ee2b709c3c5b59384ef15944e1fb8ac9c238fd64e2363e7f0e144e17a74fdfe2b709c37e7f15ca4e15a143977a55d123a6fde1c270bd3a7c7715b84e15a778adc270ad3ae891b1e36fcea74fbe1c6b0b02844bf7c383616051916241bbe326b0b2244cfab36ac7aa1c2e7dd5944e11f7e7cfbf5b8ba51b0865a15e957850e8d0e5d58f16e8dbe3ef8b3a24f871e3424555ad56d5abd55b5ca170b6b1c5614c183e95b65611fa3ad8b8696d7170e97d2de10e35589563c5e99622e16e1c9851cfcf9b145cb3c3c76956ad5b11b1698a6361953fdd311b08d166d70a5c3c7066e1de1d6e7cf17274e9e8de2b53f4c5c6f0cf7a34e8e563c54fff4c5bc23df0e6c19e1d3c2db876e7cd97d31c44cb15604581270698143080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p47 : b47.all test = true := by decide +kernel
def b48 : List Entry := [(1,268439582,18,0x102850af5ebd8b3665baa224e15a347f75288e116a05093a6ad5a96f289158570e1fdd2a25845a81228f4b96a0509975b8b941b0867478555e2d505c215c9d50284af1cbc68fed4c42cd190e7d99b279a8923859932f62d66a248e1664cd99af5fe994470873f5fee144709f32c899a6c19b1e6c5cb58b39a892385993366abd7f65512c21cfd7f78512c27cd312666fc7de6947c21db063ed8f166a15a9d6a5ca94232ecb09225e1b766d309225e19cd833e1c5a6b50af46953c759973f6ecda7e78eaf1abc3b32e7c793222e5c99545b61247091b34656d84b0cd2b6c6195b615c2d8a062cb42af0eccb953acc8935e7c70d1f468d9a179e6144b09ebf7a67583b0b60cbc3af1a387b63c59a852875d9f665ca93cd8491c2cc991166e5cdb536852a162e16a54a053ce489da4bc436d5ba5e48bc37e97932f0b92275b172d4bc91786aa662f0965c197871c4e6bc9162e1aad8a16f692c5c2542af0efcbbf3abc71f3d6a97b152f245e1bf4bc99785c913a4db172c7978e5e7c68f17428d5665c9cb9536ff4f289616c58f352e16be34a8961bed8f16279d2da5859932ebc38daebc3cdfbd485c2157876c78b3f2eec9af1a7c70faf9d2a2584bbb3f7db1e767db172cec98b2a51c9d7244d99976673a3d517887599d7adb22659244b1b0f751636126fcbfd5163612cbc3af1a7c31d747addf665dd1e26bcf8e1e445ba36e0c9a50294093022448b165d1b3556adab76e7cfab6bce8b842871ca46ab1e2c9bf3ed8b1e2ee4d9da78d69158558b37a6291586de98b29617a74f8bd33c52c26cbd6ad73c50d8570e0c7addac5ec5a62f33867b70ea469d1cac79e16dcfb3365c9d3d31acac2ac59bb58d6d958558b6e7cdb63c5d9132c569d6ab5675c6170a70e14edbe34c46c2a870be34c59c2f4e9f2a19d1e2ec89ba36c8b1a32c0a3022284b03080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p48 : b48.all test = true := by decide +kernel
def b49 : List Entry := [(1,2147487774,19,0x40a142858b15e5de5439d1e157548d727540a13da9885873466bd8b366b4b694449c2b468fa9a511c22c3281425e1e3a6ad5aab2d95122b0ae1c3e96544b08b0aa048a7874f4b975b8b941b0861ea873a3c2a5d5e2d505c2147a91ae4ea81427be29530a9122cd190e72d363cc8d16b2d4eb1325599b665ca122342cd1a167c6144b0dede660ec2d830e2cf30a2585b163cf0e1d665ca157468d92b54a85af18511c3777958370b50a34abac288e16a54ebc38799972858dcbb369d6112f0bcc245e1f3760bc258af85e228f0e1e3accbd9b4eb089785e6122f0f9bb05e12c57cc182f0947870f1d665c78b666c9509767ceea2f09d17265d6bb93aa2384eef94a6e16a177971250a1da9d2a599971e35d1e762cd949766f54c2a50bc2507322ce8f1d16ccd927070d11a1425daf3ba4bc2785ca9756f62f289613dbe331d85b06de6c4983076c78b15665c78e7275d8b365094bb576a614a85e12835895727490b726c8b838e0d1950294093022448b162cd6e204e1cab4c9c3956e13872add270d6ad7246c3957293843865a1568f1a74bb42a51d1e562cdd6ad66b6572e361b8a246c3de570d845a70a9c7870cf871d2ec4aba36798142272c7da64e617c79a1438599123562d56e20561c6b4cac38d6e15871ade2b0d5ad7285c38d7315843855c1970f1c78bb42c51c9d562cdd5ab6aae36ae2e1b4a245c3de368b845a70c9c7870af469e2ec8b3936758142473bcb14f0bb36c891ab1ee98b985e9d6850e779629e1766d912345589132284d5ab56a567878e49b5d245c2272c53170b936e4499912724cb170e4eb02e1d32285c3a6578b8473c3c70d8bcb14c5c2e4d995a3c52d1235b87745c593a98b8643a146d6891adc3b838e0c9a2c14e97ad5ab4ab9e286c22b2c531b0ba36e851a3d5a44ac532c6c38bcc0d874c491b0e98de3611af0e9c362f2c531b0ba366970f12b851e1c19b872fa658a785b972d6b14f156c5ec5597061c79b962e2a449b9ef589584f0d762c53912e4e9b7071c1a325581460498113080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p49 : b49.all test = true := by decide +kernel
def b50 : List Entry := [(1,69774,26,0x102cd9b36e5dad224e18bbdad1384adad122e10afcb937e7968d1e7e7ce9d52a50b1b0947c5833e3878fc588d4a15b45c4d4a851f53471786a7715f6a5cabe387aa68e2f0be3c7edc588d4a15b6ac4149af3e3c7291a2c89d1366cc99712bb6ba24612f5e264d224616c78332245999726d4a945a15f9f1e36bd4ba24612f11a856a51a972aec9bb3e2c89db376edd711c53aa7113b08ee2b711c23ca3e3c706bb267eeddbf11685bed4b941f3f8ae53f0ad0a3df0e3c706dcadbe8e2384b56cdc491c249a162872e5d8ca2268d85a850cf873f1e35d127c58a3e387ae719b88e138fcf17764cf95237ae5ea9d389c311685bed8b861b53a7938568d1e58a0e9f6d6793847ce897e22ea1c3616c5831728f4aad0a3968f1a72a57f1d5d4c25ebe58a89e16a449b52e54a4fff2acfc23df0e2d52b446a14b957851f1638e891e9d5beaa63b0967e5dd93a9a386c352470d8495ccaa68ec2d8914fb8a8ec270b3f2eec9861cfc7bf3c7cecfbb7ea3b154b9c361caa68ec2d89160c5ea7953aa6128f8b3a24f8e1e764ce8e523558f767c5893772e5dbf75950d230a91235a856c58b958ca0d8833e1d1995081b0cbe2e506c23d48b13c6ca0d84b867c38abe2c7ca1eb979a5313d2a7e9f1934a616a54be4d62265af5ee2a694c239e953f7e9f0d288e122f4a9f6c5d9132c48a4baa92c8c22e5c589e7169f84a15b4fc4178b6a3f08e1ea46a916265f7c545e116fc7be1c7cf1db972edd97c52a11878ca9230961ea448d7448a943d2ef5ce2a508c3c54a11878c6a230952c50753744bfe17230ffc624612ae89173ce488f7224ebb26ecfbb166eff0e62e1ac5c38d2987de1c6b095fb871ac2589143f7e3703620cf8b0f7c39f1f3d178171057a35e957a7cedfe1cc57f85f164e34be16c48b70e2e7e1e2a717c239a162a5ca0f9fc1f8b8a4f230a912347be1c7a5f07e2e2a3c8c2387bd1ae449d764dd9f762cd9c332eccea9527f95525e11af8f962be1788a1eb37a75e7512c6c3bd458d84abf2e5832f1a7edd4ea25e188d429575444bc2d4a9426fcf9e223ea2f154ee2b311a856a508955e3579f1e38e8b932eedeb93aed3df2446c245d936c5ca86285978e3f7af44f32a9bc25168589132a9d530ef9552e12ad8b8628b42932c39f9f3a3c6debb7b2a8e2f0d4ee2896d4e8b842f9954ee1285578d1eec9963a39d9f16e893a3c6dc1c5025c193166cc9b33ef715a27e17a54e0fad52764a223610c51e9c2cfcbbd2aec9bf1e7dd122234eba3c6e5deb9722daa1e2e10af4a947a34e9f8d138b993f0f9c5c7e13bc5d49f846947c7cb5c362e2e3c6c2f8f960c787de767dd1e372f87193f0f07e27a34ef0e62e19c5c38c9f878a5c6708df78719c2548947a74ff07e2e2ea4fc235f1f3c3e7f07e2e2ba4fc2347bb3ee8f1b386550e542d40950605089122dcb956eed9bbf68e1385a142a44e55e6d449c2477b6527095b49c415f973a4df1e1d2978e1a3cfd9bb7675ec225e17c70f5f5225e11cbc78d3f7eedfb777294d2f0e994a261cae946c21978e1e9428d66489977c59a14387ae564819a976858a56d1c691c39b892384937265f7d1f730b72e59a143976560d2f0af1e9428d7c70f1f2a46ddfbf6bac1386adaea24e122f0a1cc6d949c2d4895b5d245c2d4a852eb468fad93ac2f872c584f0b52254bf99305e17583c9c2b468f7c38b3a2559d617530b52a5d206f32c459d1228f0e1e2739838b2708e9d6b048d86d758270db2b04e12afcba4285834e48182af1c3e754c1c5e11cb478d9d51c593847557e5e7240c1578e1ef4abc28f469c9de3058d8433e2d3920628fc7be1cf0e1e3e745ca9e7138ab242898b06764cfddb6b3c9c276ed67e5fe2711638fce9f1f5a63b116ac90a262c1aeddae5709c2d0a155a14e2d3abcf8f1a3a75fbfcd531d879a973b0a62c18bbb267472b1eecf8b7449d1e372a5dfbb72694e270a40cd0b240a50aaf1a7eeddb78cb889a50a546be3e7878ebb769d3b9de32a58520528dcb3a3c48bf78e2267caa91a2dc917071c9d726cc893122c59b36d12714ff9c449c3322713852064814a7c4e22c3adad12708f26f4abe3cf469fbf39f711270ae892361d1c449c258ba40a90a069ddb8893852140c4de957a34fcfaaba38b2957470b3244cbbe2cb42bc28f4a8d7c7cf2b1ea870b22767cfad5cc7138520628e897c4e22c38fd64e21f7eb655b84e12d592066858a3b267e7dfae55c9c395729384b177a556851cf4f9d744ab7315dadc289c2bc71f6854a2d3a3c6ba3cac59b397efdd59e5615c3879eb956ad5adc6933984b240c44297f78d1cc256ad5ace2e9238599324452062e902b42cd0a943972b4f95434ac3eca69584aa40a35f8f2ee89240cf8b147c39f1c3c7eddfaf92788b3a247afdb59e4e15a347e58ae9e1cb14cac2f873e38d8a167448f172772acf994389c3f4c71384b240c39f8f2e902949ef873f1e79e9c7a34fdb9f6d6793847bd1a4de9f2ae489d9f3675c4851f1c3c90305a7727240c51f9e2ef4ab922f4e1d9b3ae2428f8e1e48182dc9c90314ed3c4e893f2e79e957245e9c3a4cfaa1cac7a91a2efdcadcc55b8793878ae5730a40a35a1528707ba3cecfb93aac59b3226b564818a53a76edd9ca87d1c2ac7899d930897872a1847089fb4c91c271205485033f1e7550e16dca9fbf72ee52a26e148146946e54fb93ae0e391264897bf7eddf937b4ca54f0e994a8e122b42b428706ab123d50e16dca9d2f9278b7c93470ef9622a45b973f7324f15ec66593c29830e6e7cbe58e22ae48b91276f6532c9e16e5cfe53621c903147070c932ce893a3ce8d981480404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p50 : b50.all test = true := by decide +kernel
def b51 : List Entry := [(1,77838,25,0x1025cbb76a346b7bdd495849877e5cb5d4b25617e7432e1c78fdeb972f4689c52a0b84287e2ea54c219f972cf4a943a7e3717527e17c7cb71752361e32ba9c259d120c7a97193f0dfbdc1f8adb7261cb177a54ef14b8ce17a74ff17527e17c7cf1c5438d0f156a54b8912d247902e1512205c34b6911871a52230b1224caa72e1db162414a2e0cfcf8f1c7ad5ebd7b8a5c4b0bd3a7073b267ef5e897f8ae9730d7e2ba66c21da153a3db17293d3075c3c31c1d12257a52285c34cc90b84707b8d4eb43854294b9c52e2584e36281a23628d8317764cf96253eba4f2b08f9f12252a0e2e1bed4e95a5e505c3c52a0b84e352a5eff94cc3e13af8e362e58a050eb832e1e3a7c68912964a1f0a250e2e16a548856c48a3e385aea4a1b0dc6c51f1c2c183d28d7d290f843ae0c49f167c7073b26fcbbf3afc79f3c2ae5cbd7b8aa9230aa1439c912c50ecbe293c8c3c554918473a243dd0a3d2f8a4f230f15524611c3e7f15d27e11ea870a97c52791847be1ce851e38ec9bb3e68ddab56a35d4a43610d11b146c18b125438f0aaa92c8c2a851ab56a94b1446c51b066c5cb123d7a7d7bf5e9e34bc96124e48bd3854e968d11b142d752f0d85b160c5c39e543958f14ec9bb3eecd1b176ad4ab57e7e6da4761db36d2c2183b62ccc997895f3adb4b097c6b512c31a256f28961e31ad2c270287665ca936c58a2e0c3ead4f71512c251f1c2afcbbe2cec9bf1e7c93922e4e8e3c6e5dcb94f2c5a4f093bd6d9132d4f16944f0937e5e9b226d8b967a54f927244e94b71b8b8f1b086bfc6299f85c913b113854e18b87891a257c6a513c2c48954e5c28728f8b2e0c389dc8dc5ca0d8433e2c51f9d7c38f9e1f72e5da7138db1530866a15b162ee893b26e489528ecf9e7274dcbe1ac57eddfbd538a9a530947a54717645899df7871ac2f4e9f251b8b8f1b0867c59f0e7c7cf0fbf7f873155e2b705c2178c6b73095283cbcfa7ff159f84bbe2ce890f7c38f3922ec9bb3ee4e9b386948b50284cb952ef55b9ee34a9869fb8d29612458a157e5dd933f762798d2de1898d2f29872c694f0b62459a970a4ca2e0c55f9f3ce48b93ae0e0f1c6ed525e2b56e97b1446c51b066c5cb4688d8a165e1d7061c4e35d4963610cbc3bf2efceaf1c7c90f3d7aed7a7d634a584916a911b062d8d2f2985b16285dd937244a9e767dc9d36e0e0b5029c1a5024c089122c5ab56fd48a270be2cf4ebe1c7efdbbf5715d2170e2f24561c6f992c2383a40c159917a55e146c58b933b5fd7122b0fbb24561285fd4b115f7b48ac24df167a75f0e3eac78b247a7fb5944e13f595887d6e144e1bf3eb98a270872ef8b2e0cf8f9e7246b70a270ae3c3c7393aac59b397efdfb759e51386b56ea84e1e31ac9c270a635cc4e12cb830eb8d4a3d3855c91265ce8f9d3eb5ce1c289c270ba42898b070d5a356d144e1ad2289c249b930e5eb3ca270d73144e10f59e51385b872e5aeaca270861f5ab568f29c48f843a40a48a17fa6389c25ab5cfb8709c270ba428983a62c1ab56b9c56e1384e3f3a50bfd5cc4e12cbc3ae0c3c71fb75ab24281ab468eb878eca5289c394d29384707c654c9c2c48954814a657144e15c38317275ab4650a247c2902b72afceb7261df8f2e52e547a54ea429756513847867c71f0e3f6e7d67944e11ef87137c7cb3a247afceb9df0fb985e9d3890a5cedcc4f4e9c48509863f7efcfa7de58a7849b9221cb9da77235f2a83e14815b950e903147e75f1c2f5bbcae4f086b919b874819b9528fce977c709be2c7dd123cac7aa1c2efb93b738adc2709c72747bb3ee8f2b166cd0a1322dcbb77ad5ed1f70ac2d0a372e5893d3a72356eae48ac2483dcc1e561ba660ac21df1c2cfcedc5620cfcb9e276ed56ad7b16522b0b322902b42af0e9c285e3ccb142e1d2658ac2552140adcb96244d7875c1971e1c3cfdabd7afa522f0af1e38fdfb77a998e2f0ded2999cc3a634cd859916e54e9c6c517871e39b06265e9d2fa45e1a5f48ac2bc70f72748d2f96561ee960ac3a52b1585a1438bc38f99f38bc2bc78eee960ac3de949584e2428983a61c189d2916561a5848ac3a5291584e0f99238bc2bc78e6e55b146e1db066e4cb9f2c4addfbf4bcc1585e1c3b7e97982b0bc387432e1c3eb794bcc617870a5d4bc5615c383758d2961664494fba93cac23f2a662f0ae1e39b956c51b876c19b122c5c9c6be92cac21e960b2b0be385aea4b2b0868d752c1585f1c7e5cb2f0f56ea652b0954815f9d7e5d7870c3e3df4b05e17c70bdf4cc5e10ef8b2e0cb878e3e785d5aa90294a7d629158495eeb16cac27af372cfcf1f2f89588995ab55205294fac522b092bf8d6d95847f58b65613dee2c15874c5c2b0b42871f8f7e78f97bf7d70f3d7a7b70eb87ae0c79b966648bbb3e4ca8ebf7e955eb4c69c255b146c18b759d2961245dd933cac7bb3e2dc917274dcbbd7ef5bbf94ce9f85b956e1d3062e4cb1d1d7a9dcc993cac3922795848a40adc3a40cd0a947e74bf79265616e5c996ad4ee53fb2991c2452056854a3f3a5feef29b0935e1cb2e0c38f8fbd7a9d3ef2a51c2dcab93a44bf7962267cb2a1c2dd127071d1e746cd0aab55205294e9dbb7ee2c2587d4b11c16dcb1fbf7277b8a47611c903146e58fba3ce0e3a1468917bf8a78bdc584f0fbde29e1344bdc711c3f7efdb956b17984b0fba62961398bcc2585a1c28497061cac50bc533c9c3de58a7845ba14e893838687b70e79b966e7cb932ae48b93ae4d893080404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p51 : b51.all test = true := by decide +kernel
def b52 : List Entry := [(1,593934,11,0x40b366ca25e288d4a350a5489d31366cf9f55271786aa4b230f95525e17070c1ea8bc468707ee92c5c2f4a9f0a7692f10d3366c5a8912cb689646122182bc28fcf9e38766d2d9a5e11b367cfa9b38bc2eb6c1785e1c3c383859d4b671784752db05e17870f0d3b36244b34a2697848940d66944d2f0910a367448953071785e1c2816d5491c5e124fcb861cfcf1d3e627599f5525918469d7460f5fa8ec57ef547164617060e655626c48b170c76cd4a942c8c251f167c70eba307873b3e6a6da9f5525918471e7260edfa4dc57eed26964617060e634e26a44a970a7ad54a542c8c251e957a70f3930746bb3eecd1937162459b12cd9bde6373b84f3c3860ddef31ba9c279e9c32d48944e5d79f3a5578e0c1eeddee92c5c2ecd9f3366cd79dd5c5c25df9f3661117111af4ceb8b84bdb4962e1766df973e64eddb36635ede7185c25832f1cfcf187669f97367eed2c902e17060e52c962e1766cfc4a67185c34ce58b86fce78c2e15c38f3b346f7a671709f2cd4b866a50899898db38b85a916a5c3352874ac69d12d5abbe656bd84ebc3860dddf32b6ac275f1c34d89144e5d79f3c5978e4e183858d7abd33ae3612e7acd9bb7aea5b1b09e7068e18371625e6871b1e6a5ca155a14e960cbc3af3f1a91b15fa67346c34cf88297ba92c6c35e25d4ce3610ad8a157668db62e7a2bd2ab429d2c197875e7ccaf1c347d9b362cde8b3911715edf2445c3ba488b849164e5c3860af469f9f12979b470c4ba96d1c218b0578506bf3e7a7bd1af4f952270e9b9b3ed4dee92c5c2f4a857a70f3b367cedab54a58a23628d8316247af4fa4dc57e3446c50b270c5d2950b53ca5e530947a55e9c3a1cf3b3e6c699b36a346897e26575b4e16c48a1d4e5d78d0abcf872d6ae4b1362c4aea710d0c78cab363d50e506151a156ad58b57634d486c5777c521b0ee92236122553970e1433e1c7e7c4a9d6d2c312da9b4b0852a19e141cfcf9d9ef873e3e5891c3c6e74fb33bba8b1b0be2c19f1c3aecd9f3d66cd48e288d4a350a5489dbb3ea3b15f8b11a942a9c2974c58354ee2a9e54ea984a3e2c55f1c3c1cebb3e6c71ab5662c5897e26375b5616a44a1e4e5d78e0cbcf872b66d471352a46dab10e0a74d2b363d48d5061499502848891224d9bac1b8aea52a14f9bb7658471117a54fdef3a6d8c27af5ebe660ec2983167e5de951cfcf1f3676cd944dc52b089b84a91b2db089b86ab8c226e17e78ba50e90a1f2294a85376ef5e99b60ec2983167a55e141c6de9f7878e9cb37e75eef260bc2e89160cf4e1f747950e3ae8d9ab36ef59bd92389d122cf0a117a5568538e8f1a5e7ceab36bc70f1b7efdff3160bc2e48979b4b0697846a40a51e1c3c766f749a5e11b37bc582f0b922f4e2428f4a857a34e9fbf7e34d4e1578d0f73cc15874cae2b09c6c49b142c5e6dd49a5611a902865c38f45ab7bfc6e2b09e5e393862e1eadb3ae2e14e1cba42816ae34ae5615e38baf0eb428dbd73cc158570e3cf4e3d1a55c913b3635cef470ac273bb982b0be38792142c90305bcf4e3f3c757875e3978d3e3e6dfbfd6349b85c912fd52c1b86ab92290a1c4a5429e1ae4ebb3eac79bbf79c1c54387deef2c4e8916707150e3ee8f3a3668c98152255abcc1d8af262c18fab1e6edda612c449f165e3cfddf396d8c276eddbe560dc2942951afce9f563cd9eb56923b14cc247612c4ad36c24761ace3091d85f9d2e983a4287c9262c1958f376eedd95b60dc29429578506ab1e6df1f7874f1c1d7efdff3260bc2e89179d530717847240c902947870f1db3da259387b6112f0f6fa25e17c78e0ded12c9c32a2697852851a548cea8e2c9c23bb60b270bc38f871eabe76c1784a72c225e122f4e3d2ab428d3a7eedfbb76fc69e55c6c2197872ef8b34285568538bc71e1b16d758270cebc98b067878e2f1c1efdaeb04e1d31b49c271a916a50bdaeb04e17870f15b5dc53aa74e2708e7878e56d2d589c395b89d123c59a974a1caa428903055a34edd9d17bd1c270a428552050cf8f1c9d17bb58270bd38fcb950d392060afcf1d5e1d78e5e34f8f9d7eff3954761744b93b1112fcd4c1d86b3a2490a1c4c5831d1ce8f3b3eac79b3556aa42816d4ab58a58afb62ef8f962438f5d7073bc711f3455c915235c9d726cc98b16eedda2560dc2942951b7af513307614c18b0eaac23888f94304e17a34abf2fe3188a1e3b668611270d0fb08e1a1844ac2f871e1ba50c2385a142a46adb4304e10b430893848bd2af0a3d1af0f1d387cc59b166fce8bdb8893852140e902867a34fcfaaba38b2957470ba241cbbe2cf0a2d0a35f1f3d3de8d7a7ca913876fcead3e3d5c91c445b952e353072ce892428902863ee8f185438d5ab16afcd8ddb8915852140e903057c38fcfacba58b19974b0b9221cbbd2af0a2e0c39e9f3b3df0e7c7cb12387afcdab3e3d6c52c449b962e392872ae48a428903053ee4e989ea874f9b3ae2428f8e3a30792060b3ae24281aad548502bf2e79c917a55e9c7260e875438f9a5234cab36ac78a1280404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p52 : b52.all test = true := by decide +kernel
def b53 : List Entry := [(1,2166798,26,0x40b366cdbb753489786a7512f0be387ada9a470bf3c3ea4710e5234f8bb72ed691270bf3cb468f3f53a89787ba912f09f8916da9d470af3e1c35b5222e10a3ea7512f0f75225e13f6d4ea38579f1e3948d164c89d1366cc997122576d7448c25e56d12308728196857e7c78da912c8c353a891878a912309cfea448c2787d48e21cecf8b97272691230ff9224613d12264d224616c78a062ccc92d0accb8d1eecfbb164c89d9f3e7df88b429dbf54a70f86a95d3b0f154a761385d3165a14e86bb122552baa612898b065a14ebe387838e1b667568f54c70f843967e5e9d491c361ad52891d84a079f1d6851a9839624fcb861cfcf1d9c89d8aa44e1b0d4d22761a9244ec2483e75227612ff5489d84b061d3911b14fa8a2388a3e38fce8d74483bf2ef8b067c38f11764cfcebd7ab70f270f1a56e61bed8b941b5ba7938568d3a70b068951c48b8568d0b7b8aea730d753a4e15a34e9caf957535859122711b14aea9c5c214ba60e5830e8d75678d86eadb1b0e5756361269cb870d772add6f09d7c72eff956ee13af8e132d1ab444e14b875c19f161ce891eb912cb88e222ec986b3c56e23848bb2650e3f3afcf1f1f3eed4ee2e2a74ec2f8f1c3a3948d767d58f1624ddcb97af71534a611c7f8c9a530cea9a50ec239b062458a1db97efdda59508c2a448d1e5efb62e58a4baa92c8c22e5c58975ae9f8570e0c1f8b5d1708552347a91624ed48ca0d8a5d4a1636117c5ca0d847870c51f167c38f9eb92ef5ce2a508c25070f7224ecbbb738a54230941b4dc91ff8c48c2e48973b538a94230947c5870fbaa46b93a25d123cec9bb3eec59be1ac513873170e34361e2a71ac239e9f3a1b871a530dee2a694c238ef0e34a617a74f94e3471ac33b8a9a3b08e6c18a322658946e06c52f8a8b1b08bbf113857850ea72e3c3867c59f0e7c7cf4b9d7abdf8993479185b12289c2bd1a743ae7903614e1cb960dc54e11878c6a230b922f469d1c3efdfe1cc5c635b985c91285d48d1ee4e899f1abf172e3612e19f1674487be1c79d93767dd8b3670ccbb33a754f2a74bc2f8f96f0bc45031ea8bc43acd4ea25e1a9d44bc2bc6bf3c7ea7512f0f75225e13fe5489784f132353b8978d5e7c70f3a2e5c9bb7af6553ade189132a9d530944c1c32d0a4cb0e3b7a75ca792888d848bb26d8baf0e503165e39f9d3e347debb7aa77165552ee11a58e8e767c5ba24e8f1b70714097064c4b9f3a7c9b37ae59df2511c2d8911764ca372e59e9c3a343867664fba3c6ecc9b37a27175636189c6575785b126c5ca160cb429c7e7ce8d7478ddeb972f4689bdaa0b84287cae694c2d89067e5cb147a34e9f8d12371732a61f38b94c275b170e51f1f2d52e53114b795d889be3e59d120c7af3b3ee8f1bbf7aff07e2b6dc9872e59e8d3bef0e3385e9d3f19f16e2ec419f1f3d7a24689c655ad853970a1ca7195d5e10cec9ba2459d9f7478d9c323d50e542d409506050891225db956eb6f31c4e12d77268e270d9664491c7e75b962f5ae693b84e138fce97485131648143135e1df1e1d2978e1a7c7dfbfe3ac1785e1c3a7a754f9c5e1a9a38bc35a3ca7163e10e90294245ea98e2f0968f53471786a38b270d529c5e11a492142e902a60e98b061d3ab5d95834bc29028d7e74bba2490a3e38f8b067c38f1fb77efdaeb04e1d2d749c2f0a4ee922e14e1c29c5a34e97ad1aee56ba4e13abc6872f5ae9d71b0a70e5d2140d5b2a97270af1abc3975c1875df32758c275f1c7c38b3a24789cead3b048d8749c91b09c2f72d7582709dfb4709c3f6969384e9c2c90a240a1aebe38fce9e5e1d78e5e34f8f172a79c4e29e983863f76dadd2709dbb59f97f89c458e3f3a7c7d6ca6389c25ab242898b06bb7eb957270e55ca4e12c5d7875a14e2d3abcf8f1a3a756caa98ec25ab242898b061cac7bb3e2dd127478dd3bf4ee4ec5448ec2392066c58a173ee8f12972afdcef1389c2903145e34fddbf8caba785d125a157872ef8b2e0c35f1f3c387dd5237bc711f164dc917275c1c726cc893122c59b36edce9f2b8893852144c592050e1950e7a3558f7c78f8bb73e7cc89c4e14c183fc4e22c3adad12708f7c79e8d3f7e74fddf449c2dcb870cf469f9f7eb6995c8e10cf0a3324f8b171af8f9e543958f164c89d9f3eb4f4c1c33a25f1388b0e3f7e7cf94e247c2983075a1471df6b709c2f4e9f74486d64e2ae5709c2b42ad3a347ba3cac59b397e7cfbf3e694d1f0cd2ae3e1c65c4e48937a70ea50a34b877c597061c7a74f9f2be69585e9d48146a62c1c356ad5a3cd29c3e10e90294245e3cff667cec2f4e8d2f33e70f85b970e5a7dcf787dcc271e9d1a983a62c1874fb919434a1f0a40a1d2067c58a3e38f4e8d7c38f1fb77efe36d64e15a34e97c6eacac2b871ebf7f2bab2b0b3245efae7943614e1db162e1970e3ce4e91271ab5cadc289c271f9d5e34b878e79448b8568d0b738adc2b09c7e75b932fbd731585b970e5ae5d5b85613890a240a1ae715b84e1391df97b6b245c215e9c3abc6af0eb830e8d59d127e5c3be2d712147e75f1c7e5df160cb871e3e3e7cf9d36e2428f4e1d48143539b712140adcb3f3a5dd127c70f778e2edfc536e242815f1c3ce4e916e5c9873ea87291aac78bbee4eba3cecfdcadcc5c56e1586b3a249030e6858a1c7275d1e767c7ab166cc89ad592140d4e9dbb73a7e994a8e148506a40a1a4af1aac48f6e1d50e167efdc9b94a89b846a40adc3a40c50fb93ae0e391264897bf6efc9b37b4cb1342870e8d6e1d50e562478b2f9278b7c93470916e5cfe58e2bfbe4fa785b97ef2c42cfb93ae44917070c932ce893a3ce8d981480404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p53 : b53.all test = true := by decide +kernel
def b54 : List Entry := [(1,268505102,25,0x40b56ad5b971a2362859e48a1b0b62c1970e1e7e7cd9bc5258b85e950a74fc688d8a16a5e486c2d8b061fc52f1786964d2f0bd3a7f8ba97b0af3e3c6aa1c2c91e156ad4a971223ca244616c58a055c19f9f1e3b8a52230bb26ecf8b247a7cf9f12fae3d793165c78e86bfc5271b862714a86e128793862f5eff18d23e15c18f1389c6b4a984a270c5dc913a94a850e386c79fef149b85e9d1a166f149a3e11b367d798e1c5c2983167e7873922f4a9df78a4dc2f4e8d0a1e6fbc526e11afce97764cfcdbb7eb78f2b0ae1c7ab9cf170a70e5ca858b6d6e8b842f18d6de18b12eacf2b0ae1c183f18db5e10bff18d784b932ae489de2ba4dc35f8ae92b0af1c9c307ae99c5c29c397f78ae9c2542c58955c914e5c3077a556853a36d715a4561acb830e9bc5690b87de2b4b0950bc574a58469624ec9bf2efcf3f3a7c7cf543af52f629fc52f1b86bbd2a7623628d8317764c3963ca870d767d58f1628dcbaa92c8c22e5dbbf7b8cb1322458bc6e32c4c8916e2ec418f138d1a244fb8505c3c6efb385a9d2a5178d0adcb872dc0d8a6c57a54eaf1a9c2a72e1fee2e1b0cd8af4a9d5e353850fc5d38d853872e583467c5b8bb1063c7d50e1ea858a975ebd78912ff189e4616a45e8d3ad8f144c38344bf8b279185a917c38f353a5128d4e182962a1e2c5e29348c2f4e951b1b8aa72308ee27c4182c44e193850e5c7cfbd5efd37244e878d113850fc65757843172ce890f5439d1e14ec9bb3eec59b352e6cdb56a7d54a45e1c6aa4bc24c7529162e1a532c5c24df977a54f927244f1d0b497886dab56e97922f0c46c51b066c5cb44aa92c5c2bc3855c187139b1a72c6170865e1c2bf3abc71f247ad52f62b5197876c189163cbc72f3e3478b972aecdc5b3c5c37ebd3c666d2c248b1e4e183ced9e2e14e1cbdf88f2878b8717944f0e2f28961241f14cf170e58cc9e10ed891628b831ec673c5c29c3972614ac5f71a4dc256ac6894cea0b84a169d7185c369b122cb8f062fee34b786fc6899634a785b1228597063dee34cf84b932a157871b36abf2f5fef7117096764df972abc3857e7978d3e387cdbb36bce8d4f1a5e4b0922c7978e4e183e34ce2e14e1cbbb2614a8fbf49b8afd5a5434bc2531a4d2f0953c14bdea5ec55e3360c5d7872c7978e1eec98d767c5b922e4e9b5029c1a316a55ab53eafbc629612afcbbe2cec99fbb8d6da5862718db5e10ab83332e4cabf3e3c93922787393aa46a9166d40a976efdde31c4c48952f178c713122578b71053a4e2c58913de141b0f1bbed616c78b145e383372e1caf02e2b5f685c319f163cbc7270c9cb87f78b45c33a33e2c7978e4e183f16ce2e14e1cb950b15e95e2dc414e9f1f3eed7bf4dd123c1e2c44e183f18db5e10a5dd937244a8f767dc9d36a46a916a051a506048891225db936ead548502de6e59f9e2e4d787f4ac455e9d5e3869f1f7efdfb78bac17871a582f08d9ad42bd1a55c91265cf1d9b36ad6d182c5c2dc3964819f9e2e90a3922f4a853b4b069785e9d1a7eddfbf73cc158570e3c766c5bda62f3184f372cd4a312254edea5e60ac27978e1b1ab2e3c3b49d8170e94cec611a5b4c67630b1225521448182cdc5d60ac2bc7270ce48b72a7578d4e1439727362bd2a76368c142e1f7460ac2f4eb72e552142c903055e1d78e5e34f8f17267fac1a5613f7ab7982b09ef6b60ac27c7d595834ac256aa42894a85bd5ccc1584b2e0cb8f2f3e3c70d9b56995837095aa90a252a146ab1eecf8b7245c9d372e4dfbf6ef565c187699629e1c533cac3963327847240c51c916e1cb132ef4aad0a76ad5ab1bdc8d2b0964818a112f1bef722b09648182af0feca695852852af4eaf1c7c68fbf3a9d39b4be697846b93a44bd64853bcb1162618fdebf7e9b92276ff79629e17245b953adc3932e5a9cd8df7794f84b240c9c3857e74bd6ad592140c5fbcb11626bc69f1ea870b7449d1e746cd0a3122d5ab76e7cf7cd287c2942b72e1fd2b1157a746d6f24561d2eacac2d8a167e76e2b1067e5c793b71e648a1f0878f3f16522b0b32294aad3a342b70e5c9ae0cf8b2e1e38fcfbf3e67921f0db99e752c2dca932f7db172c1d7063a3a7cdaae48bf2ef4a9d792287c2f3291585e4912b0917e75b932fa4c50f85b172c90a252a903050f1ef9921f0879b557491170df3248e10e474c594b0b5229439548502bf3a5e3df3243e10f1f1652170b322dcabf3a15b872e4d7067c5871f523558f1648f4f9f567a50e15c91f4ac455c9d1a7e7df9f29a50f852850eb831e1b367d73144e10e90305ab56aa42814bfb8d65612a35d933ee48b93a3ab2b15abd7e66d22b0b3265cb569144e1764d78d3e49c91727571e5c1870f562cdcfbf7e7cfe26947c29830e0e5de955a14e8d9f3f898e270a60c1f898e270a60c59f1e1d56ad58fc4a68f843a40c508978f3fde1f3b0be3c38ba40c94385f7894dc2942957a7469fb77f8b6b270ad1a778acf270dfbab3cac2b871e5a746d739e4e15a342ddb6b749c2778ae52b0af1cb4e8d6e593866e553850e5c9d58bc565138578e4e18397f78ac9c2578b6b27085e2dac9c276afbc565615e397872fef15cb84aad0ab4e8d3e3e7cfa737be1f470a52a15c9d23367554851c910cfcf1d9d592147449f9d3c903056e59b952fd8f8a6d57245e953a1a7567449f163c903056e5c9873ea87291aac78b9f7dd1e72746bb3f7eed55a146f18d6561acb830ee32c6bc258aba24e48bb265dd1e7275d9f1eac59b342aad548502d3a76fdc584b09fbf37dc52270fbde2961163eb2428903056e1fdc654b0a50a35b963ee8f3a1468917bf8a78bdc584f0fbde29e1344bdc710d3f7efdb958bcc278717984b0925c187291aac50b95a658a78714cf270e58ca9e11a902945c187779629e116e853a2468f372cdc38f6e7cb932ae48b93ae4d981280404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p54 : b54.all test = true := by decide +kernel
def b55 : List Entry := [(1,2147553294,28,0x408912a55ab5ece4ea22e16648ddaea22e113c6498b86d363c4b81711a726dc89324c89d9ff4ee0b85b1e1d38b88797ab56bd9716445c392230b85f0e3dc6488b84d33246c9ad1e45e995a24ed5b594ee0b84d362446ccee222e122f4cad1275b1e9dcc4d8f2d3a3cb8d2d5ab57b58bc90d859913773c90d845718a6361b2d4e91e06c465d1b7428d13255abda715486c38a430b85e8d3bc6290d84cb3226c9ae1e49f1a5c2871eb3c68e0b84cdae34705c26940a1366ccffbdd1cc23948b5a3c889f5cc4646dad2e706c229b127c69f0e3d667cfd2da85c23940a17a5b38b847896a45e997a34e96b3c633b984cb522d4e972b2e4cb9db3c6c366771b470da66489915c7969d1c3c69bb369e1e3b66d3c3c747dda969d6d2170d566449b62e48b3c3c766d99cf185c354ee0b8571e1cd4b911f5ad68da42e1df4c45c24c9167879a976a44e959d49a58d85e1d3d7d5497847533b8361a67786c27a99c6170e94ce3612b4cee0d85b1e2e5969d5e3878d362dc1a5029c195024c54ab567ceb4d893e34f0c1eb569d711170b9326c95ab9d445c2e4c9b6c48f2a34a0c0a9d6ba88b854993ca050917665b68e2e1c6d1c2e8f1a154a259186fa5b470aa342859b9ca053c3c62ce4e2c8e1df2448c3be57238451ee37c91c269992373940a7878c137a656891a44ea61c5a6ceac98b0e9f66cd679c486c2e8d12b4d893e3458d9152645d6b4da58b871b4b099bea712c22cddac5c552c2cc89b2649f1a4c5871e502941813664d99d7d47178473c3ce0d1b5028598b33ed70e270d26d2c44b1b5b270937c68f262c3a756b5e486c2e8d12b4d893e3458f5b538761ad7db5258493e34793161c2cda814a0c097a65a913a946954e5d38f0e182c48b16cd98f5ecfb59e361364ed7153836134b8f0e502948b1ed4b9113c5268d8548932f4e8d6858ac5ab678a5437099aaba889b865b3364d40a522c8a9322538f6c58bd9b35ed7dc648e134d8916cd7511c2d8b173766b5ae37c91c268b3324ccb9b264675abea50ec2693161ca052916b47897879e993a366cd95c1e48d87de0f1b099356bee2a7309a5c78759566d4995e385a8143c4d9b367d94d1f0fb5ca3615e3879b522d40a22278a65370a912646d9ad6acf0da44e1e2a486c3f715258470be37c49c2ec593366940a2425a917a65e1e7a34ed99a9c7fbc632e11a65a916a74bb42c54386bb36af13b22e12f1a37dc382e17c78b0ee27905c21888f9fc5a78b847a916a0509e05c46a6d5ad1b8508170ae1438f70e2c2e1e1c205c3c38c8b878adc170ab166c512b5c5cc8b86b3ca170ab166c53624f871e2c453974e187daab2b870e170f0a1c2e16c58f0e4e1938f2ee489b522d40a1336ad68cf871efb8705c2f8f16229cba70c3e5cfa9c385c2f8f0e7244dd5e2d3c5c3c5b50b8473936453974e187a916a0509341ccd9f78a48c3ef14b387de29670fbc526e1f78ae9c23c89b15ef149187de29370fbc52ce1f78ae9c26c7aa1c28d7bc52461f78a4dc3ef14b38559b1ea870ae29c468599b32db47170da22e1afc64da384b6b9b68e12e1f8cdb47092356b8c94470e4e348e17c78b1a6649997266d68f522d40a22a4c891b1a35ab51feb4f170aa16a048f6c5c90af85c468716914185c36b8ca41709a6c49b172c1ab46d54385c29c78e2f67575117091b56ad70da42e1e29485c22f8df1170937244d8a253a77dc5a2e11e2bee310e346674c70e2e11d3ad98e1708e50287899dacc70b847271e5cb56914485c322830b864512170f12282e134389929d3ed3624a8d0b50245261c593974e3c307b35ebd99d32270f8476b2368e1d72911c269b124c3831b2c1f547117b35ad71ae48e13459992376599b2e4d68f22f4cad1235e1e3b669d3f78c52c249a1636d4bfbc629e1f78c52c24b8c711a6859a9727c634b3854891a65a916a74a85b366d66da48e1664c93c3c6dc1a50288bc3ae0ca81260a089122c59b36eae4ea24e16648bdaea24e10ba6499386b3a3c4b4271166a5da852a4c89d9ff56e1385d1e1d5938879bb356dd571a449c392251385f0e3da6489384b33245c9ad1e45e955a14ed9ad956e1384b3a2446ad6e224e122f4aad0a75d1eadcc4e8f2d3a3cd8d356ad5bad8bc915859912f73c915843698a6561aae4e91d0ac455b176c18b13255add671948ac38a451385e8d3ba6291584ab3225c9ae1e49f165c1871eabc68e1384ad6e34709c2592060b56acffbde1cc2392875a3c885f5cc4546d6e2e70ac219d127c59f0e3d567cfe2d989c2392060fc5b593847857245e957a34e9aaba635b984ab922e4e9b3362cd99eea248f851247130baba24e14c58317edd449c24f49491f0b52e56d751270a52a143d58eba38b4717470b63c5834a88e261be55d1c298b060e5eae4e348e1adde57238431eef4c91c2599922e4d6857a546913aa871a9b3ad2a343a7d5ab59e7122b0ba344b499c2b0be3458b914a543d6acba58b47174b095be6712c21cbd6c5c652c2cc8972649f16546871e48182d5ab3ed70e170d25d2c44b1b57170937c58f2a343a756b5e48ac2e8d12d2d98ac2f8d163d6cce1d86b5f6cc96124a8d1ed2fb66c2587072e903057245e953aa4699566d58f16284d5ab56b66ba48e1256b36d84709bfb4c91c26b4cd1130b60c48b3c3c5ead6d32611c3f6992384d167879992666cb93726489dad5ab68ba4261d25484c21f1552130b322dc393746893c3a78bd6afa62aa78716154b0ba344b157119275eb68c2a9617468931324c8bc3a7a6cdd273c9c3a4ea938673c91b0e93b84e15c78711566d58a17a633ab85c91323c4fba4a6e1f74955c3ee929b87dd279708f2227dd25370e98caae172444b834646c9ad3ed9cf2708f9ec24713874a8e2709aa18489c2a8d0a1da5b3938478b24d48897a65e1e7a34e979b5a6ced28949c229a9172644977878ed6d2e955c2f0e9e4e5c7a61dee929b87dd25370fba4aae14e5c7894c3bd971197a746870d1e3d3b2daa4898558b13274b49130897a34ee98aa2617274c9b9da2450985d1a15f69309847363c4a6e889226172644fba4a2611ad4e916e4c797d26944c21e3ca9523ed0f270e92b8ae15a746b832acd89166b42b16972c561d2e3cac3a5d29584692566d58917a6572d85d12342a53e35a5d8851e1f2ad685629ba4a695846ab12ac78b362a9c8953958f1625d0a37f69923848b83269b936c49b1e2e987260e18b15ad56ad7d32591c3a30b238591a244dc9922f0f1d2d5a3565d2c5559912649f1a787471eab76ce99ae8e137a2e893874617470e992e8e135a66ba384d8bd335d1c24968f13674c98470e4e2c8e17c78d09666d992263644997ee93958478d9b39e50b8749e61708e1fa5269787dd299f08f1a2dc9b706853912648c99126d68ba42e1ef4c45c24c939362c53834e4899b5d245c2e4c899df6931d8472d1ef4cad1235e1e3a58bd6ad1ab4895a2e91d86d9d74b08f1627ad174b08a6a474c584b0fba6296132cc89324f8d0e3c946b53a5e3c99323dd0f2b0e9338b615c7873834acd8a16674271696aa4e1d2d3c9c3a5b31384711566d58a17a636ab85c9132264bd33a5b8849d1f26ce84e29da4c7138472b14ac78b36269c8933558f1629c8937ee98a5849383465b936a45a9d2e946962b566ddaae4899129c797ad3b4b665b0a72e3fed263b0fda4c761fb4b66c23c57d3623438b3c3c7528d4a543a40c14c478b1e348acba58a43a306892e3c2aaae8e291ed6ba38453930648ad3a26456ab21e183acc8925c78555ad21e185c28f33244569d124d78b1c3c697ab59e1e3b2245db159d5d2270d966449ba3648d3c3c766d5acf289c35cce138571e1ce4d911f6ab70ba44e1ef8c49c24c91a7879c9b7244e999d29a50f85e1d3d7cd28f847572b8561ae578ac27ab94a270f15ca561335cae1585d1e366969d5e3878d9b3af98e1f08e7878ecebe5347c2f0e9ebe6947c2386ab36ac78b1426ad6cd7491c2cc99222f0f3c3a60b87685920668552052880404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p55 : b55.all test = true := by decide +kernel
def b56 : List Entry := [(1,69786,27,0x40850a54abd7a470d8578f3f5f35d21b097af75f1cbd2c435d997e74abf2e7d70f3d7abdfc522c6c2f3a90d874c521b0bc287141852344b322ecc9d2ab879e767d997276afdebf574b5d170855e3656d54b0dada42e10b9b6923848e98caae1d31b45c21599126bc6953a707de91c5e1764d78f3f79c1c767ccb628d8ba81261b1e2c385de94ec59fbdc3840d86ef0e1c361e2b706c23d48b1a26ca4890361664c8cfbeba470d859932e36b3c91b0ad1a3f8a8e1b0ab1e2c49d3891c40d864af1a3ebd67d2386c2a2470d85e9c3a50ae691c3612f5a448d8578d7e75f971e25d93762cfdeaf9ae90d84bbb26ec59c767cc8eb95fee347309fd1cc57f470f1b0fdc68e611c3de8d7a7cef1a623254e3628d8bb22659d1e7460d062566cd892da38ad52d1b44ac2f873c28599973ccc9137a7de951b7a6a22e2764c2bd2af469f9f4a96d247092a50aea511b0862cccbb3244de951afcf9e563d50e16724c2bd49d933f3eeacf1b08fb8a2268d8544461708528f4e3f2ef4abb26fc79f2c1950e7479d121aa859a2276952b50a7d67943611eb8706767cf16277af5e712c53697123708de2b712c23ca3d3a7071faf9b6ba584bd79bd5291b846bf1e55f9d7e5cf9ebd7b871b4b0cfadb48fc23de8d3a7075ce34712c3573712470916854a1cab55448a170a891c2e16c1873f1e15e8d28e48bd2af4e1db9c66e2584e3f3a5cfd7eb46d2c256e3f3af8e3f1ef871f6c51b066c5cf16ab5eadeab3edacf1708f0af469c6c78a16767ceb32f7eff58d6ce11e7a7e27e2bcf4e2e3c387bd1a75d9f665cab3224c94f543af52a52c5d5291b86bbd2a75b172c49d933ca870d563dd9f174af4f8575678d8430f38a873b3ee8f16764dd12542cd1950614091422448952af5ec1c4e1bd8c434fddf39758c3cbac1387ce6f6308d2be3188a72c622276edec621afce9f3d6af5f3307613f31d88b220c4aeddbf7cac1b86f6d85f0e98dec6127d697b1849352215e147c58b951af0ebe3e78e2b1e385ca9e7138ab5dbba38713866b50a50a9c7e74ba62c19d933f76dacf2709dbb59f97f89c458e3f3a7c7cc712161ad5afb0a1c4e17870eb0a1c4e1faf389c271d937e74f942e98b06bb76fca712161ae5709c32b6b93871ae5270936a44a06cab949c258bad0a54e2d3abcf8f1a3a75fbf54c705879a973b0a62c18bbb267472b1eecf8b7479d1234e4c98135a956ad77c7975309dbb231ad7530ab1625e1832f0e9cb18bcc2985e1c30d4ec9c6b949c22719710d6a15d8b6a74c9528cc8bf3e5c99ebd3a4c8935ccc1587dae62b09c1ae4e98335ccb1585f9712ac58f3f3eb98f2b08f9f23a99e630f53306e17874e754cc6e17274c981aac4ab1e2ec5deb7998c257a9982b0bb1664c3e38fcebf2efc79f3d6a4d13304e11326fdebf5ccdaf871ae66f095cb1ae6c24cb9c1f7cc71b8578f3ee488d7275c8932627d8998c5d4cc1b85c897274c987c706ae1ef8f9e542c716ad3a43a31957313872ae63f0bb3e65d18cabc44c48f2ce8f2a1ca859a44191121480402)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p56 : b56.all test = true := by decide +kernel
def b57 : List Entry := [(1,71706,27,0x40850a55eb57abdeda47615e3c3d9cd2c445f9d2ea04b83270c1fafb66da584bd7af36ecdc6f552c38dea2584a3922a0c0932f8e05bd2c435f9d2a1df973eb879ebd6af59acf0a1d5024e187664fd7af7f179b4b0e98b69617850e758b69613076fd2f244617225e8d7a71c983a64a87ab66ca81260abf3aecc9f5c3cf3322ccb93b57ebdeaf7f4c5b3f0b322f469d2a7098f8f55b48e170d566449df49c2e11a7747d83b0e8c1c2e17a34ee8fb87617a74e150b72acdd27705c21578d2a71f9d1e7ee393ae0e196c514094c1db1730d8f161d7a757764ee70e2436138fcebb261df971eecc9fbd7ea71b4b0b3265ebd7d31a9cc35f8c6a3b0f18d52e14e1578d1e1ca3322549e7536961664cb9d395efa923b0af1e1ece75248e122fce97764cfdeafc6752584bbb2671d9f323ae57fb8d1cc27f473171a38de17a7cef1a623254e3628d8bb22659d1e7460d120d66cd8a59b692384952b50ae6d12b0ae1c19e147c7cf16665d992274b36d247092b54a1697365615c383342858f33244da977a7ca9c857a93b267ef57e336d1c25f471b470b42856ff195c8e1cae716c2d0a151eccb93395e6bab222e1754445c253ee111709c0b7d2b2386fa54470947a706bf1e1ee3528f4e157e5dd933e5832a1ce8f3a246889d9b36edda5c3cac37f8d29730b5285c75d49e5615c38f1c2b72d714b8961764c91c7e78f851f5ead7af571a53170d2ea82e1e31a45c271b1e2450b070a4e9674b6961254ad426c18f166648997a55ead2a24561a5448ec2fc78e6c18a3d38fcf1624ec9bf2e7e9634b6961257b1a5e4f0c2a5e4cac2b87062d8d2f2587ad31a70b628589526e599922e79e9c26f4f957244ed2857a7f17527e11e7150e0cecfba3c59d937448d5ce2970ac3c52e1b86f42bf4b989b142e48b2e0c3c71cbb72952f289612509b066c49b172c50af149a561e2ea4ac23e1714a46e124f8b2e0cb878e387a952962b9c52e2584e5c6c51f1c3d733a5c4b09c6c78b9624ec99fbd5ebd5f31a54c250b13fe978ac30baa5e4b0b62c497061dfd3887977245e953cf4e3d3e76942bdc5388e2a1c19d9f7478b3b26e891a1a65409506050891225304e2bb68e27156998389c259f975e1c7a20c49f1e3f6b960e270a20c49e1e3a70756ad5aebac284e17870eddbb35a857e3db876a45b932a71f9d3e50b86a7ce4893848dde726c9c276eb72afce9f2f913889967479d12352aeddbd8389c31ef6d8270cac1a4e1ad7b0a1384a0526889262c19f973d7b1883955e3cfd1aaeb6c1385f9f2e4f995827095e58c4456855a3ceda6d8389c37b071384fb6c1c4e15e7c7a20c4aee8db04e17850abe3e7b96d8270bd3ef0f1d383ab56ad7aa614270ddbf54f293856854c1c7957874e0e9d7d47138473f1eec9bf3a7ca170d4f9c9127091c9b609c377271b270b42854e739364e13b473c91270916e55f9d3e5efdf5a3cedd9d9547138472d1e75b956644bbb3e4cb3a3ce891a1ae4c89315a956ad77ff1e5309dbb22ed5c57505c38bca15871be65308e0eb47851a25e1832f0e9cb1d62db184c353b1a3b50ab878e6e1da9d3254a3322fcf97267ad5e9d7b47162b0d5aac2c89585c992215a1528fce9c7e5c79f8f1ebe9330b61d16c470aac2e2d26585c25578d3f5ef3438558594170fd32c2e138fceccc2c2e16871a9d2abc69f28147debf336c1d85c993b336c2f85c6d85b0b42857f99b6309d99b5cfc34ccdaf846cce36b616850ab922e44b93a67299b630e3338b61cb198fc35719e6170851a51c9d32cc8b72a4c79c8edb070b866b91266f98e1708d0afceb72adc9bf1e7cbccb62996387c37afbc3a707ccb1c3e15e3cf9499bc57ef5d5e35b95383dc9d32dc9b73e5c38e315ebd399b44ac333650f86e99b2b08f7274c912a1e3e571e5611f94c50f872ba62b08f0e4ec74db05613162468e3656172744e8e365617a74a9caba62d9584ab922e44b93a60ccfcae3cac23db876e549b6285e3d8998287c261f1c7e743bf1efcb9f8f3e3d8ea66d8c3d4cc0b87a99b630b72655c9d3261f1c0a34bd8998c5d4cc0f86eb72a5dc9d3261f1c0eb87be3e38f16ad3a45871b3c9c3f64e1384fdad9e4e17e7ce9cb16727112709138b4e8dbf734c9c5b0e4e1e4e1aab428d6854a392270bb93aecf99123dd189d624644e2c9c589c3659912eb4e8d1271d9974607bb3e4cb3a3ca871a44491061480402)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p57 : b57.all test = true := by decide +kernel
def b58 : List Entry := [(1,593946,18,0x40852a55ab579848e2f0cd48e34bc236b3c28fcbbd1a74e3b32bc79f36a049848bc569418135f65d21b097af7db48b1f0e2da45e16a45a940b4b6917846bceb696195b487c3a5ada5842bc287141852344e29627244c9d2b57fd974b09d9bfed2a584eca9621a5764b1144e14b87376ac3b326d22f174c245e17664da81261f1c3eb879e163a75e957b86921b0b8307178dec6c465d9b172978b0e7c7dcb97abb4a24761512388c2a2470f852389170ad1a144bb166d447111e1448ec26578f0fb2891d85f8f2e7cedcbd8b4a258715123b0bf1e6da917a65a973e74a94e1c488c3c38d2586b59e1c491c244bd9e1c491c244a1b13c3491d86df1534961163efae91c361e1748ec3c4a91d84aa70a1cbf0da4461e2b6d2c2278a92230ab122c79bb357ee144b0947e5cdfdc248e122f4a9f3bc398b87144b0f18e2bfef0e2584fb52e44a94afc2f8b85d23b0a71e1cbbd2af4f9d32725d491c5e1bcbcf8f16e8da812e0cb8386074a9fda458d84fd79d7486c25fbb921b09f1e91640d867f69163613ea46a93226bdfba5486c29c2af1a74aa72ebcf8f0e2e5d4916461b353a91785f1c5234ea932245ae1ef8f8e746dd183c6a55a956afc748e2c5c3a2471784a857664fdeafa38da58716d54b0e8da48e1233b690b842af1a75c192a7179f1e6c5a812613071d3a55fb9c68e1184e3a30eccab126ecb4590361b3da258d848b83860ed9eed686c27541812bc6f74963615224cbb36bc39f163efdcb92ea7ce2f08b746dc193a638d1c3b0b83070fd7bf72fba3663ee34730b83070e95b92d409746cc7dc68e617060e2f167c7a60e38d3628d8bb63c58359b362ca48e2d1b491c2f4fb5285489c3a6ef5abd79c4b14da5c48dc2378adc4b08f28f4e9c3e6d50b1d1a5c69fd52da5846cda52347c235f9d7e5cf8736b87aa163ae8921b0ae1c18f19b366c596d1c57950e1726744922361de2491c21c32a1cac78b7a35f973fd3692385f1f3da3692385e9f6850a913874ddabd7b871b4b0cf7a34ef15b69611e7074e892286c3bc491585b170e1a6d291c6e11b3e648e1f0b72e1de9c7a34ecf89f48dc2f4e8d6c5d3070c3ae715b896138fce8f3f7950e767c59b8d72ad5792447c373c923847ee9223e17e3cfb936442efa3c9617a7ca9dab3f8d2e4b08f7a35e9f3bc6fa2584a9c0f723cb99b487c26d50b0eb87be3e75f1c1cd8a362ed831e325accbbd72f5c8ddf1ba9843b60c51e957e5cb3d1a74fdfbd7e371a387e16c513856e543b60c5cb3d1a77be1c670bd3a7ce3a3ca870f32e8daa16694185024508912254ab4c1d89b6123b0d671848ec2c2891d863b50adc39528fce973f1f49983b0b6285e63b1072c71c9936c2471787a6123b09b61238bc2db091d84dbe3ef0e9cbfda471784fb93aa46b936663b62f31c58f87a98e1f09b6c5c3be3e58f5ab776bddd315d2c2f0a392254bbe2c71c9d32bcf9e566d78d5e1c78e173ab5f97dd47178459f746cbd6ad7afbc3a71850e270aea1c4e1b2d489538fcef6a1c4e17071c9d32bc6af0ebc59f28e8d971e39d1e6458d1812883221480402)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p58 : b58.all test = true := by decide +kernel
def b59 : List Entry := [(1,2166810,27,0x102142952af5a61238bc367448e2f0a891c5e128fcbbd1a7524711138a04bb3260fd7db35d2c25ebdd7c72f4b10d7e75d990efcb9f3d7abdfc522c8c3d6291784c62f3a961d31752c2f0a1c506148d12cc89d76643b32e79d9f277ed3e91c5e18e91c58b8429d49138bc2454097664c3b267db174c1db1e2d7abdabb7b1a089a94c40004071b3236cee8b842b62870eaf1a61d9956249b62e983965e7d71e1e385de94ec59fbd7ecf15b84e1e2b706c2bc38d562c48fbf9ae91d859932f26bceb903612ebc38db6b749c2b4689e2a748c2bc6ab122c79d3966cd7aca2471386f5123b08de1448ec270a077e5df8f3a2734911b0e69227615e3c3e68e22e45d93762cfdeafc66ba584bbb26ec59c767cc8eb9a398b8d1c230d79d2958b1e98707fb8d1cc27c4e88e222778d311938d8a362ec89967479d183448359b34ac248e2d11c59b6923864ce543958f16f469f6c19b1e299a388b96384a4d2853e7ca8e2df4591c20118000b58a04bc38ca057a703bf2e7eeadb470bf3e3d50e0ce8f161ae892a166a152b573cea386e6d12b0cfdf4b91c21c5e97621ed8a1c5c39f9f3c5ab4fcaead1c23d50e2ce8f2a16ecf9a665c333244c89da54ad429f8dd887ae1c19d9f3c5a95a853f4bab2b0b628e4e8f5c383332eecf9e2c449debd7bde1c4b0bd3a7071faf9b6ba584bd79bd5291b846bf3a1df8f7e5cf9ebd7b471b4b0f0da4761e2b6d2c23db176c18a1c1d3a248a1b0ef1245610e1a3cc91c3e10f3e27d2370bd3a353070c3ae715b896138fce8f9d3f3a523b08d6e1c7360cfc7973f73ad1b4b0bf3e77ae344b09c6c51b176c18f16bf3e3cfeb1a47c2343ae0c38f5eeb1ad2c27af5ec6b719c38d6e2d878c6b3f0ef8d73610e51e8d3a717061d8dd5958570e3c587b32eecfb3224c94f543af4fa65c54a94b1754a43e16c5db062c49d930a1cf2a1c35d9f563c5d2857a7e9756e61bab3c6c3c5d5b9869b922743b62e5079c543833b3ee8f16764dd12542cd1950614091422448952af30762b4889063f77ce5d6309dbb5dd93bd8c41df977c586bf3a7cf5abd5b36123b097764cfc7ce660ec25d91398ec41cb12b488906bb7f460e0b0f5a30761254b4c585f0b3224d1124c1c33c285df161af0ebe3e78e0e563c5ca9e7138a7a60e18fddb6b749c276ed67e5fe2711638fce9f1f5a63890b0969f5ab2ea1c4e128ba2713848bf3aec9973e983a62c1aedfae55c9c395729384b2d0a5d78738b4eaf3e3c68e9d5aa98e0b096ad52e71386ff352e7613a35d932e983a62c1872b1eecf8b7479d1234e4c98135a956b1d62f3186b3c2870c56c54c522b7942b0cfc6b994c21c7635e21ee4e897860e14762ccb322fcf97267ad5e9d264fb5b0561f6b58ac2fcbaf0e71c9d1a66860a270b9322558b1e7e7c79f34a71b85b60e170fb31c2e13215f9d1adc9973f264dfbd5cce2d87dc6b9b0b92250e17727579f1a668998270b932247ccb1c3e199bc57dc9d32dc997996387c2dcb9f92bc6d736212bcf8f0ea858e313e7cf9134a68f87a99e630f5a4cc617850e754cc6e17274c8530355890e2e4c8eaeacac260cd6d944e1bab78ac3756e15871bab2b0b922d8b947274e3930644ab163e3d8de6607c261f1cdf2987c24c3bf2efc79f9f3e697158998c5d4cc1b85c9d7224c987c7028d0ea85ae1ef8f8e3c5ab4e90e8c564e2b1956e138569d3836f71956e617274e3b3e65d18cabc44c48f2ce8f2a1ca859a44491061480402)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p59 : b59.all test = true := by decide +kernel
def b60 : List Entry := [(1,4263962,9,0x10244a956addab733071785106264978f3e7af30762b4889063f77ce5e6309dbb763c7a7cdec23848a224ec9860b7b1883bf2e546bf3a7cf2b1e6ed5b7c7cf4cc1c1618f33091d859932e4a63b107b488906bb76fe92b06e1d1b617c3a658b18599226d4885be560dc2942872ef0a151af0ebe3e7958f367070b976e55dfad609c277e2711c7c7874a5e3869f1f4e9dbbb93089785f6912f0be3c7178f1bce489785f8f3a7cbd3b7a64c2387271a470be3c71a946a15b873ed4e972a46ce49e2c9a4cbc2eb099785e1c3d6ba9938568d1fde499785f8f3fa658a785a946a15b876e7ca973b7f9c932f0f39225e16a54b9def22c9c3de48978727d32f0b72e546f7ce45e13a7eeddbf7f295e630e99626a50e1e5e396855e1cb951bce56938568d3bde4893877c93270b72e579cad2709d5e1d78e5e34f8f224edcefaa98ec2391067478fb226485ca9ff6471384fe55b64e1fb2ac9c27c7cc7121619ff6471384fa60e1b2adb270af3e3c68e9d7f9caa3b09d1cac7bb3e2dd1e959138aff391c4e13b956c1387ecab2709c5a7478d1ce8f3b3eec5937448d9a956a55a9f33071785f1c3f6eedfc66798c3a6389e14385ca935e7c7dfbe638bc27d78f0e8831e1c4948d172e55fbb76de58e264489951a7aed3cb1689c38cc713851065e1c917fbbc49c24caaf1af8f1f1c3eedda74ee4d9c8832f1cbc38f6a14a3a3c48bf78e2267caa91a2dc1c34e48b93ae4d99316ed5bcb1a13c2e489330667ce9f5cc51386b98a1f0bf2efce8d0e78fcf9f1ed5744c76130fcebf3c5c69fb144cc1384c5ab13efd7336be1c6b99bc2572c6b9b0937244b8d7275f1f3879c98321c758a18289c262d5d5bc5617e7cf393066d513304e17264c2e3d5cd8838e1e6ed4eb76f2a1e630e54309e1d32a18c2f0a117874e133f3e7cda78d1327849b922143b93a7d48d3278c2b1ea872b362edd3b74e7cf99f691c3732994470947c70f0d6e543dccab71ac271f9e1e5cfb93ae4c113339d1eac9c5632adc2709c5a746dce32adcc271c9d767ccba3ce8c0f373e74fca64c7c2dcb873c7ede44e2b395741384c2d3a34fdfada3c9c2b469dcaead3c395d59f872bab9b0872f6d67938568d3a7bbcab6b0f795d5e13c7ef779574613ee0e3a3c60c8f9ce8f655e21e6c9aa1ca859a4449106140a142956a55ab1767e8eb6961d12c455e140e75f1f387aedab13eaefa629612af0a3322ccb873878ebb3e4d48d563c71b52645d9b36edcb95f5ad138571e1cb468f3e4eda4896361a9244bc23ad4911b0af1c3cfdbd1a491c3a2489785f8f3cd4a350af4e352e7cadfb5d446c36ba88d8578e0e3fb44b1b0f7ba25e10fdda88d857871e7ee5fb5e746c2b870fef7d0bc2fc79f3d7f4b5c6b0e975a3615c38f0f7a7ce3528d4295665c9a91a2c89d957e7cfbf9b691d859932e1c69db973e5123b0947e5cefdc2476138ec99fbb73ee2b7309c1b59e48d86dadd270db5ca4e12a9cb873c9185c29c3855a34edcfb8adcc271f9d3e3c74ebf3efe75247612eec9875234e8e563dd9f16e8f1b952e7bb3e6ee5ce2d694c251c919da185c29c385726ceae3c3e7fdc38d61fb8b5ac277ee2b730b93a6c7fdc623ef8f1c52347291664d120ca0c281480108)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p60 : b60.all test = true := by decide +kernel
def b61 : List Entry := [(1,67178522,10,0x40b366cd7af5e1669223e12535b44a170dc754445c253ee111709c1616e2889a3e16d444ac37d2a23845856c48a3d383530e0cfcf160efc79f8549b47136ba23619f9d2da384687563d50e16fcfb628d8f160d9a388917855ae7911b0bf3e7abcfbf736895872ba94708b3c372b9d470f195c8e139fe572384f0f0f3f7c912b0877e3dd8b3e5a4dfb95bec944709628f4e1f5c786ae1ea858e0ccc9332e4eb56ce2491c2cc9920d723c7d2e786c2b87061f37fd257708f95e6cac3a532bd845cade2df495bc24d50b1c343bf3e7a6c9562c7bd1af4f9c2cd4a350ad4b95226cecd9b3e7aa1c2e7cb9f72bbb27f70a0b84b147e7873f2e6cfcfe292c5c2ecd9f5438587bf3e7cf54385873cf4fdf9f3e7aa1c2c39e7a7c9b52ed48950a765dcb9c52a1b86ff149a5617c38fb62e58a5ce2950dc37f8a4d2b0be1c7db172c5029e9f3ebd5e31a54c2509c2ce96d2c2cc992a97971e2898b062ee488e0ef4abd3e74dc69d1a1523e2abc52f0f85e9f3ad8a252a15b172458f07a5934bc37e7d329a5e14e143977a54ef7c525e13f3ef71752f613c1dd9f764cd86543858d8d1a15eb97385122b0f1ba85612651e957e6d78d3a7ee7173c5617e7ceb6287afdee2ea5ec27978d3abcfab362ef363cdcf97241cb5eb97ae53cae513c24db1228f4abd1afcdbf2e7ce96e2e786c372bf1a5cf612bc6573d849bf3e75b146c49b172c78342b972b5e7e7cbc7e2d505c2b4685e26754c2bcfaf1a1db172dc62a2586bf18cc9610fc62ca7863d734a3e10ed429b26d4b966a45e8d7a7ca943ab8f125c1950b1c3e6cde05c51a37dc382e12cb8f0eba7185c2b87713e22e18ac2bb1b470a170d5e1c285c2d8f11285978e5e2cfc6acb8f0ee34c4d0a162a493864e5c3851f0a3709628dc5291b8578f1c4c392e29286c3c52e1b8571e5c3c706e1cc5c52e1b86ff14b8ce1e2ba5cc26cb8ff78a5cc27da15293f8ba92b08f7c7df0e3c5b8a710b1b367cf5438585af5ebd5ab7de1e726ca11b4f285c216ff7c5d4e13cacd8b857fee2b9b09b5c789260ca858e0e4cb45e05c416170962e34712c2d8a363c5a355e31512c251991542c7372c4c9270c9c2872e3de8d7a7de953a70ca830a0488ad5ab5dbb763c6974d751117091ef2505c24c4aa16382d350dc5aa889b842a889a3e179444ac37cca2384705726148b1245b930efcd991afc79f9161e5314ff26794c21d70f542c73f3ee48b936644f8a623076459adb509c2fcf9bbb3efd6f28561e2b994c238d87e2b5d4c3c655a9849ffc56a61363c6c69fef0a15846877e3df0e3e6635fa767be144709922dc99f566c3ab1ea870b12f0c3c3a72cd9f28614c2f0e18134e7cdc656cdc23477f8d6de11f36995e3708d563d50e56245bf3e6e3c65c387b70edcf9332d48b50ad4e952878bc78f3e7aa163a7ce9f4eebe39de488b84c917e6c5bf3a78fcfca6385c2f8f1f542c70dbf3e7aa1c2cdb73f7e7cf543859b6e7ce353ad4a150a5e753a794c88f86fe53143e1762cfb93a648d3ca6447c37f298a1f0bb167dc9d324429b9f3eadfcf2991c26c8c8ca6798c2f0e18a36d59b22a4c893ad8a0b1adcab73e5cf49972644c6e2ca6347c394cd9b85b9f2ee48a52a15c9d3064d8da795730f84dcfb795733784d8d6e7db952e2550b1c1e4c9916e9d3c9844ac3ee489584e116e55f9e5e1cb9fa7956d9585f9f2ee489bbf6f2ae66f09b5e1cbaf3eb8f0eb6e4dbd3e74c0d334edd3cab449c3732adc4709c7261c9d3245b956e1df9e3e5f2adb270d3bbc655b784e658d6de12afcfb9305dc917274c9b13229d3b36df9f3b56fc55e34fb63c5329d1170859a9c2af1a1dc9d33a64c23874c983f0e9952c611ba64e2d866dd4ca6e11ad429e38d4e996a51b876e7ca912eacd98562550e163e3c79326457c53285c392c50b8724ca170b936508af1c7f2c71312254c2d3a646e49e2ad3245c2b4691cabc46c4e49e2915fbc931709fd32593c2d4a153045589543959b16147c8939318a4e53303e15e3c59c1a63298a270e53263e1566d58f162724f1653263e1bf94cb27872ba64f09e3a3f7ca64f09f62548cfcab98ac23dd9f762cd99ca6c4383c79f3d50b1c16eddbb962795874c8f2b0df6c7999b284673ca17085bff655cd84dae3c3a45fef2ba9c27959b30a44aa1c2c69c33264c8ab962c2984a392261e9c32b428db79635a785c913395788d89919318b2c584f0b922662e9930b617a646e53ac2e10af0f3c2870c2b12acdaa1c2ce8f6e1db9f6e54b932c889220c80402)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p61 : b61.all test = true := by decide +kernel
def b62 : List Entry := [(1,2147553306,25,0x102142952922f15a5c787cda522c8c2e4c1db579c1c30b8f0f37dd291785d9b277d29178578f1aa448b1d7ae5c972f8512230bb263cdd54a846117c3ad298548d726d48b13c62a258716944f0bb364da916a5ca943a3a577c3c361172fbe2a2f08b5c3c73a367b81b14e95c5240d85489163c3cb97f7091185d931e6f8aa92308b97f70e1d85c9d37f70e3587ee2d6b09dfb8adcc2e4e9b1ea46a9162474aa4b206c2a448b746df0e3c71c18352ad4ab571c9d362d4094c1dc1c303ae7dc68e6138e0c1a6c51b1e6c5cb120d6adcbb51a35cca6561ab56d3ca170ad1a14e916c52e6532b0b12255b170e59e48a1b0b62c1970e3c3c992a54a15a9f3f7ba92b08d6c5c3d6794361deeacac21db146c5c7ae1c78316271a33691c3e1e9b487c27b36d23b0f59b69613d9a588897ad9d6da584bae3c3c38e6d2286c37b889b4b09c5c3d71e1c1a34ee9b48ac27ab6d22b08f0f1f36d23b09799b48ec21ebc76d23c5c35d2da5846852b9d6da584bd73369610e3e3ccda43e10ed8bae1e7875c89c6d2c271b146c79b170c5aad5ab7b17944b09ee31512c272f62ea82e1c69505c2377c66530871d1bee311708ee37c45c21de8d38d8f360c58a053accbc68d5badf14b09e1c1f18921b0ef8c49610e1a3478f8d678b877c6ba708d0ab8f0f1dbe98c585b146c7836f8e20e599972acc893246e6cf9b0a34eab49638b85c9b23be948f84ab628d8b9e2c4ad531162e1254a989217092764cddeba9786c3bdd4bd84b1e7a70aa72e182873b6ad468d752ca586ea52470e97529612a47bdeea70936c51b170e5a27921b0b62c18f12566c7aa1d6ad52f245e18d7d258f85b170ed83163c4a9529629d1babe94b0873d7b8a624b09c6c5db1e0c5893b266ed5a8cbc3dd4e20c7892b363d50e1a2e5dcbd72146a6ea889f878a544708d6a548b62ec8987254f2b9a4f0936c5db120c50b1d84e897173c361b94f8cae4f0936c5ceb62859d120c787de85729dc6c50bb92275d930c59d127478dcb8d0a353e1c651c3f7089f85e8d3bbe8e2d85a142a47ee34730b6285d9130e48b70362adc5d10d849272e1fee2e6b0fdc5d1612458342744b8bb1063c3e1529f3f8a5c370bd3a343fdc5d5e11e59d930ce893a3c6ce2a1ca859a50614091422448956a55a9b1d738b1709798e2c5c21f148e2f0f789c5e126542d38ab8b882bcc2e961f715d2c270a978bde368b842c7c6d4c5c217bc5e630fbde98e17850e172a4d7871f4db17644cb1e1c8831252345ca97769d3ad8a871384a17441991674789658a64e16448995ab4e3fb8cabe16458ba20c4bdef1970932ab42af0e3478ebb4e9dc9d8d4a1d847220c51d1e6458b92ef1c44caa91a2dc1c34e48b93ae4d98135ab56a519e5315a915bca158558b12cc8bc3a6de1838dca87976a8798530bc38604d8c5e614c262455ad7505c38d73298438572744bc30723b50adc3956644dae1ea858e271a44fa6f2ea238785d44709c6a548f793ca61ef8c94c271b952636eade530f1756a61395ca793871bab970b522dc98d2a9c28f746d50b121dd185438d143c5e45ab5627d73144e1f6b98ac2e4e8d0f59e51387dbab2b08d7245c9d1ef871c3cac59b13265dbb595c795872ba62b0875c38f131f4ead56d850ac3336c298477adae2e1f666cac3f7b3378470738d8f140bee2db187dd31342871b872a5ead5ab8b0a0b87dcb11709c6c78a056e1cbef9629e16e5ca937245c9d3636d4f8f1e95cb170e54962e1274da916e4cab62814b8d9b33cc1785e1c3b7d331784687a74e6dd39e2e10ae4e912fde571f849d3a7752ba387dd2ea70956c51c9d225fbcaea70931b4e6d37244eb72a9c297ef2ba6c24d78d0e3cf4ea736ae34ca6e12b574c69370956c5028d7274bb922ec99e563cdaa1c2ed53cb1a13c24dc917274f393624c53a7225c9b8ba889f872994470876a54a393ae0e0d1ee8f18b9938d2384e5c6c51f1c3d3f2acf270fb9567e11a3db872ae4eb93024897913a9dce32adcc271c9d2ee488f74784ba306e44b937325944f0f79287e16e1cbe58e26244a94ef2c53c2e489d707068f7478c4eef2adac23e7e53263e16e5c3f795d5e11ef8e1e9dde55d1847ba3c604bb364d50b5438d1644491061480402)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p62 : b62.all test = true := by decide +kernel
def b63 : List Entry := [(1,32926,24,0x40ab56ac893224da30b285c2b871e1629c1a726cc8c993245aac5c4ac59b14e0d0e7878e5a2e2182642d18b448d0a5ced6ad5a44a912acdd2963616a14e8b12e0cba366864c992251b159ac6c4ac59b0a25c191af0e9cb86c4305485c3170a1c18b9e9122e4cb93269712e0c39e9f3cb428d3a284d3a776f48ff9d32c225d0a35ff9a4b85a853c7645dc6554dc373feb4c709e0a3453912e4eb83465b9f365f4cb1630e99629e16e5cd699629e16e5dc1a324c659b566d3c3c74509916643c187455a90f061ed2bc4ac58a126dc1a7064e162ac0a3024c08909b3664e7878e50a32cb1710b726cc949352258b845b932447506a51a916a5ca853b3a750a52cb1b10b746cd14954a458d845ba344a83628d89362e5831ea972854b2538dc364ac1b85f1a3cd4b966a148bd3274acbb3468592b66e195b60dc2e8d332e4c93d3ed42953aa238a647158a227616c78316b1444ec3630a2385d1a3cccbb32532889d86c5113b0b63c199976648b1394dc4d4eb50a548d949c6e1a1d5949b849392279c9d7068c9bb2aa4bc22ca4bb0bc42e859a0f0a1d256a83c287b3b12470b3264889b7069c1938386a818a05281280808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p63 : b63.all test = true := by decide +kernel
def b64 : List Entry := [(1,33054,21,0x50a1428d3af5d8512030fafa40617878e3b16e44873ee4e9ba6e8d9a32c289018584d2030de7d8480c27de1e36f0e9cb2c2898185e1c3ae8d9ac53480c37bac520309e767dc9d378a898185c1c746cd192746cb3364d8512030de7d4480c27dd1e746cd5edb1500c279b9f666c9de9af067a9621a7ef373e4de1e7068e196a15a9d2f46f5ede6600c27c713bd7a67d8030bd3a7c719a6e8db22669b066c79a1c6c5cb182452850a95abd6486c492230187d4860309978303867c38fbc3b6df6120309f787599b62649ba34798491030dbf73480c27da9d339a588de69220617065d1e34cc99738c2488186dbec22061d1f440c271f611030bd3874fba3ce8d9abf73dd1f0309c7d8480c2f8e3a3478fb93ae4d99b76f77d8030c7ddf600c2d8f067a35a853a2f7631073f6f7d180309f38ccdb234c4c93b76efb63cd4e9a32dcfb09220617469c9936cc9972c60958bb2b0a0184698a162ce6922061664cd9a257eb56b33657cd0308d78304862559f612030ba3448d9f7878c1ca55ebca90e0610e7c9312666c5dbb1e57d8030b63c1a5607030873e34c50a6e4d98b97e3be3e20ed8339367cc363c4989332d0e166a15a9d6a5ca11ad5ab58b98c0f2585e9fc5ec57170c1cf4f933a669d7d20552c2f4e9f37a63027874c60570ffa630617a7ce9be34c60c26499ca6e8db226683303078956ad4a9d9e31810c265d18b371d40c270ad1a338d204309c13c6302184cba14d42ba3075f9f366b19e01b0b70edcf930c7acd9ce06d2c3738d338309c359c0da585d1a3cfcf9d376ade30329617a74f9ecf1812c26ee5cff8c60c2f4fba3678ef1a630613868cd9666ed5ab78c0f3387fc607b09de34c60c27058a6e1db9f3cccdb234649b03048bdcb94f18154f0936048c1eb9634ca0430b22468f53cb1813c24d812314e9dcff4c60c2f4f9e36c8d30304b2c604f0b2244cc9db9769ffa630613665b123d72f53ff4ca0c26dc1934c0918a7fe903787fd328309aff4c60c265b0636d891e6a14eb70edcfb7265f457159a78c0aa7849b024634c60570990b7e9d9d206c9c225818646896302c9e1644899bb367fd202708936f8d3c3079e8d7a7de993b7ecddb35c0d9386d2b142c48d6049c1a31a6303985c18326e9ffa40de1ff4c60c265f0e6c18dbe34d891eb7fe903787fd328309aff4ce0c249e8d6a17fd311e36f4c9d6e1db9f6e4cb9c2d4ecd8cb1813c268ee29e2ad8c0f2785d9f3cecd1b324ecd2a773fe31830bb3e78d9ab9771960370e32c0f61cb1960c2686370ed428d6e7cf1332d4e976061a1c6049a16295a959b9c699c184e1b6a74d17b9629e9940b61ff4ca0c2f8f9e3669a973b4ed5ad206cac229f0e7c7cf71a65061346ecddd33960c2d428d6e7cdb53a5ce16624d81260618996050890)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p64 : b64.all test = true := by decide +kernel
def b65 : List Entry := [(1,34846,17,0x102850b162e5cbb4a9894091a30f5cbd4a892387b531133e32aa54230d54a8661195298873a147a95310d7225c9b3a68cd7af5ecd8edf511c2f0f1a3bdbea2587be1f5309a7a74c873eccd93cd4491c2cc9973962c5acdb491c39be92384fb93acc99b3272c579d3940a19f238871f395fb7d4470f7c3e8e139dbea2385e9c3aecd9f32c899a6c19b1e6c5cb58b16736d2470e6fa48e13ee8f33266cd1cb15e6cd502467a9621a7ce57edf512c3df0fa584e76fa89617c70f3b367cd312666e363cd0e166a15a9d6a5ca9425369611370dca6560dc2d42942a3664d758445c2d4a851d52961447094b95285be696d8c26de9f6a5c9163cd4a151a766cea167ab293709b24f0a1eb2aa4dc2386ceb56b9b2a3b09b78509595527611a39e1e3a7274ca166aa54470b52a75d1b28e890d3d72e54a227616a54a1da15298acba36d4e9528f8b3a2478738386a6dcb96a9512370b62c49c9b28786b93ae0e38346540a502540c30224489162c5dad65d1b3da1388b15ada6569384b3c3c76cd6c9c289c259d1e36b072d3a34e1ab956d55e2d245c2b468534e4d97624ce393ac4a99142581460486303080410),(1,40990,24,0x102ad5ab5a8e53ba2e16e7c9dab523c9cc1708c7224f0a7069c9b7070c969c5c41ab53a2e4c9b6e4db9f2c9c3070a74bd6ad5a44f2983611974f28d8454e3620b4e93a346db936e7d3850f2170c5c287062e7a9e99629e1274eedcff474cc233475b630ba34d831e3b7246989856114e44dcff4c4cc27870c7275c1a32dc3b73e6db932f4f4cb14f093a7a378ad487830f5990f061d562450b36dc3b73edc9977069c193858ab028c0930224274eaf5ebcb2c6c42e53a34ec5bf3aecc9b3e4cad0a52cb1b10b746cd14a9b4f28d84aec362284a71b1052f4294baa92c6c22dd1b345255291636116e8d120f41b146c49b172c18f54a972850b91da853a46c98e1f0876c19b1724f8d1e2c565d9a346847b25506c2d8b06947c564aa0f853160c1da85244da972a7544715db1d511c274b58a22761b18511c2e8d1e6649997bb63aa2384eb324ccb962776e592a88e1b25614c2e8d33244ec9541f0876a15f163c7da976a74a91a172ca544b0b62c79c9d24e48b83464dd95525e116525d85e217428d1a165e1d28ccb95264ad507850f676248e1664c91136e0d38327072818a04a81480808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p65 : b65.all test = true := by decide +kernel
def b66 : List Entry := [(1,98334,24,0x4891264dbb6c1850187d7ca030bc3c71e9d3e4d830a030def6b280c27de1e38e48b93a6ef3e6140617a74fba3ce0e3a366af4cc140612d5a9dbca67c0c27dc9d2332c98186fe33260617245b955a14eb73e5f29b1072659d12746cd2e0cb8f2c3838c8d9336edd30b280c3d9858184d3b367ca8530b280c37bb30b0309f7478d3922e4d9dbc61650185d9b3ef0f3834f0e9cb491858186b3c2871830b030df99f2c0c27de1d38c1858186fccf960613ef0e9c0e5895ebd774996030cd9e6140c2dc3852e55e142ce4e9c767cdae0cb8f2a3438cb061406160b280c37acb0894061764c89f7878dbc3a72cb06160617870eba366a92ca030deba9280c279d9f7274dd26160617071d1b3466f5e9982c0c31e67d8030ad3a16eb72afce97764cd9f998c41cb2e0d7a9998030965c18cae3cb0e2a343868b182a44a956edb0612061f9f240c2f0e9c7c78f9360c240c377eac90309f7874e3a24e8f1b3438630512061b7956481849ba246ab2711b152254abb2b048184aad0ab4eac386870c60a240c36f2ac9030937448d305120617468d8a1b218309030b0612061ba61648185d9b3ef0f3c3a70d3061206160b240c376d30912061764c91f36f0f3c3a72a2c9030ddb6a240c275d9f7478d9a1d76560c030dd9582c0c31e57d8030ae3c1af372cfcf17764cd9f958c41c75d9582c0c2ecd9fbb2b058185d9b3e1cd15953aae928c061d25180c3a4b883962af0a067878d2c1c716855a7468cb76ecddbafb189f60a030dc7d8500c2f8b141d43ec018461e6e5ca8d236af5e7d8240c371f614030bd2a506d0fb006118dcb961c4984f174c2606125cb0881879609030bd1ad4a1522fcb9e3b66d3ec220617d8480c3bbec0184b15665c930512061613280c2c2250185b952ec245018493e2cf0a0d7c39e0c3c46d30512061613240c2c2448185b962ec22481848bd2af0a0e7a35e0c24f0f1d387c9cc993ab5ead3be30185f506030b72adc9872e7de1d294edfd9220613e46ff793e0613f7f29c6030b70e5de9f3a4cb061a72860c030dfb35b2a1f03096785089f7874e0c747950e7448d2b36285ca912aebe6120617c78fd5a76f195f0309f747894aaa6061bf8ca98185d126e597063cdcf97c65c41c9955a1468e18e0e1ab78d6501849dfb95d0f818461f7479c1c342a44ab4c1858185e1c3c3aef66160613f51858184738386864c9936addab3be28185f505030b72cdc9872e7de1e294edfb8a40613e4aff78be0613f7f19c5030b70e5df1f3c4ca851c72860c030dfb5571a1f03095785091f7878e0c997687cc0309f747950e18e0e1a14a468b7275c9b7244c8997265590306e1b2060ec3640db185f9f3c76c37159b2044dc3a5901b85a942a442d90367617a7de1e3a7074eb2a80ec239d1e7070d0d9536ca603708d7275c1c1ce0d193766ccd8112c5c2d4a85a6044bc36add30305e17a70f922755301784d0d3a466ccaa980bc238eb839497886b834666cd99540c178474eaa038bc239e1e3814ece9d4c0c1786ca602f09c0c7aaa602f08e1b39d1eaa038bc2e8f383838d4d7276980d2f0b93ae0e0d7068c9b16a062814a0488)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p66 : b66.all test = true := by decide +kernel
def b67 : List Entry := [(1,557086,10,0x409122c58b35938acd6e144e160508ac1ce8f0d562cddbb36d6893848bd2a7eb2711bb36b46138581222acdaa1c2de14787968d3a70d58b55958b1aca270b9223958b3759851386d5cc98561604492b362de145c38f5ab7edd59584f9eacac46d48b58386da726de1e5a34e9cb972ee26626044a94b97566158548b746ca0d5c38f55cb1b4cc2c0914b4cc4171331157245c9bb96d66138550b726ca2e3c3968d3b56ef0fb86613ee4d91e3470cc2578cb1330b024d0b3022d0a94bfc56f9384ff18d64e17245d9f36a858ee32b8cc2e893e2cf0a2e1c7aff15be5613fc5d59584f2d0bc6359585c91767dd1e36a45ac1c36af18da2e10ae48bd2af0a3c3cb469d3868c8c1356ad5a959e1e397ad3f367ffc9d630bf3e7a4656922e15a344bc18f0f1c918da60b8568d18e44b83864b052e76b56ad8dc50d8570e0c5cf69962c61b366b6ca270ab166c4c8d32c49c2f46897831e1e3a70b5cb98dc6158570e187a462662b4e4dae3c39e8d18e449d7070c95ace8f5cb966da0c270ad1a25d1b1875d1e7071c192c6981260458143042850a162cba366ac5e9b69c9b3b6258868e9b65291b846bc3a7ad5f7dc491c27dc9d36d8bb42ad8f16397275eef8486c27db160ca85ba3671d1e5438d192444a2818a04a83080808),(1,2129950,17,0x102850b162e5eb92d42f10b726ceac1a3940a502464b50bc42ee393aa06291626fcb50bc42dc893b2e6291aa0609ed4c42df0e3eccb937429d1b3c68cd8b36d44912f08b50284e6a248e13766cdf7da511c27de1e3accba818a0509666c99ab56ada89225e116a048a3d9a892384ddab57df6544b09f78759975031409147999b27c2892386ff7c3ea613eccb93cd4491c2cc99bbf3b8d941b0862ef8fbc3af873c18e853a3678d193962c5ab53a64913b08e503053912cc99b3272c5b7d1c567e7da470a81424e9f9d54c89d8473a146ce5fb9ef0fa384e5c7da511c2a053d1a31c897a70e9fbee4ebb3e6ccb22669b066c5db1e2c5095ba49238b36d2470e69225e1179a388b96246e5a25e2173a950a9444ec250b548e21639d1e7448db8386a5dab56ecb09225e1dd844bc259e1c3accb9f3c485d2b542730a227611cd833c38519973c59992372e74caa944bc235d123d5178870b9d26ca913b08d1ce8f3b16cc91b7070d13976a6b93b4978869e70705b936e0d19503140a5024c089122458b15ab597875d1b0cb871ed32691c39568938558b37a65889be3c58e1ab54ee56e34b97c2b873e3e7b4c9c6b0be3c58e393a5cd3936c4999605181218284b03080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p67 : b67.all test = true := by decide +kernel
def b68 : List Entry := [(1,33587230,16,0x122448b16ad56562ac9c4b068e562cdb0284aeaca270daaba6371584ab02370d8aae37143612ac08876c5833c3a4959b16f0a2e1c78e5cb97b2b4c27096b6b309c2a858e5a34eb02450c27156ad1a9dc9984e126c08872e532b8c27096b8cc41959b16e895cab8dd29984ab02370d8ae94c1b0876c5832d0ae8d945a75d121ab871eacc289c3c3461386b5eef8309c27cbb226c0a322c4959b1756ab022538d25730b428556855a746d6acc0a12e2b989c259706ac9c46d50b5834756ad70d8aae974a3612a9c2877875d1b7c7cb867851f16744970e3c70d09182aad5ab52b3c3c729de916ba60b8568d18e851afdd6d8c2e8d1e7e7cde58bac616e7f2771485a2568c1adcf9a276ad5e915b65138558b1239f9f36f060a7879c1a385829d2f4e9d2ace8f1ad316d8c373fd32c709d7478d370edcfe8de2b5a62d958644dc676c5c21560d787462b123857fa62de13c2db876e7dc1a3858d97ad5ab6236290b862e1439b870cdcf9e2fa658a785b972c4cab022c0a302461008),(1,268468254,17,0x40a142be6a248e12f62bd7994447c21db063ed8f1aaf32888f843b60c65b172d5e55121f0878f366a8123251f10d0ed83166a75a856a5cad7af66c59754449c32a888f856851b528897845a818a05093476abea62b4fb2a258540915df0fa984d1e0aa0f8a6cb50bc42d40a181b5512170f1aa82e13415e8d7224e990e7ed363cc8d16b2d4eb1325599b665c992292654b9ce8f1b352ec6d8470daa542c9983b0b60c50b1e26db0923859932561d8a859528761faca8ec258a067479d12346c70db335d44b170b52a1674eb2960bc365549784d1e0d6178870d3b366b08962e16a5429db2960bc23673a3d65489785d93744acab10d1c68d8b9735c9da4bc4345b936e0d1950294095030c089122458b795661386cad3a349d64e2aba5729384aad0ab4e8d3766d74c270e96984e12b6998829db2b4e8d543959b166aadaabc5a60b8568d0a69c9b2ee4eb12ac4999604850960506303080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p68 : b68.all test = true := by decide +kernel
def b69 : List Entry := [(1,2147516446,12,0x102448b166dd9cadac9c2749b02446cad3a34d5ab76b1bab2b09e26c0892b4b8f0eacc289c372dacc2709dfb8ac9c2717065c7875cab8d72b384ab02253de2b2b0ac1c716855a7469a335b651386b27158b35b85138581422e8f2c1c7169d744869aacc289c35958ad56e144e1605092e3c38e53b959851387ee2b2708e38e8f17764dd123557dc6b970955a146b93ae48993762cd8b36b461385e1e5a34eb0287181222a871ab562d5cc98561787570e3cc0a1c6044953b8c0a3a3c4ae3028e4eb02447b33113a75b8b8c1b08664598147478955e2d305c2158956051c9d60488f7c62661624499c5438d291a6559b16284d3a7528d57274c96a559d1e3566edc95b615c2e8d1e5a14689936ba613844c991a4adb185d1a142d6891ad429db922e78c2b0ae1c29c896c18f3834e4e996e1cb15365ead4ab56d74c170ad1a172771555a146b83268e962f66ee32aa9e1ad3caa8d843370edcb175a1468993664c8958553c35b195e6309e6e58bb0aa63e16e5c38a766859b5a146dae984e15a3449db58a78ab3c9985615c38f372c5c54893ee35958468a762dc897274db83464a93ab66b3c3d6acd0d944e1562cd8a7069e1e2c24abc3ae0c9c60518126044c10a142858b165e1d386ac5a7878e4bb8e8f393acc99beeaa4bc2ecd8b9b3b8506170b62c19a950af0f2c1cf0eac1a70d1928488a814a04a83080808),(1,98446,12,0x1025c99566cc488a0d89a95c94446c2d4ade767db1e26d891628196853ab0e1134b070d956ad4488a0b89b16c54485c2d8b5d767da9d26d489528157063cb0e12583475cb9529ba24e4895a911a852a5cf1daf5e9dec6a98ec2d830e6c7895de2994dc2d428d6a748962b778a57530f14ca6e16a14a8dbdc54ba9878aa63b0b60c5960d1de70ba985a957449c913c74b94767e24d88f0a1d0dc0b8b8c59170c4e1c185c3c5c30b84f352e19a9422f4e950aecfac1cb069c764cd193766d715525e13549788699b3662c46a50ada8962e16a542d8aa944bc2ec99a587069d236ad57a5748bc25e23628d83362e58f3b3eec992b56a97922f0bb2649d9f5870f2c1c35d9a326c5a830a05281222ad5ab26439306512715aba24e1b66449c2585daea24e1accc9372c7d99bad6cc89384b3324ccd8b26e4c89a9226958470b932616892cb0e0d3a5c8c991224cda72b091785d1a24f0e632985e1c6694bc239e9f78709b936e489d326050bad5ab4a90e8c1aba548ac2e8d0a9134ac2585d1a30b852c3838f1725a4d299867487860f4d2944e1a74e6951270e934aae17275c9832488efa4d2e127a4d29386fe974d2e13cf4e996e7db932eacd8b147349a5570e96cd2e13ba4d2ab874b669709d31774b669709d6e7db932eb0e0e2c2644e952255dace893e2c7dd1b52645ad3a24d1e317242d1276e5d2b05617468f4ac62bcf4fba3c696897a64e9814b0e2c1c34aa428903240a80404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p69 : b69.all test = true := by decide +kernel
def b70 : List Entry := [(1,106510,12,0x102cd9b35ebd7b51111f16a88e2e10a5223a8982e1fb8445c2702b4a226617871b122898706762cd077e78b1fb5fe6ea385f9f359a388917b55dd9fc9dc5c64ea384e3b3e58d3324ccb9388d42b528d4b952274dcbb52a244b54a890b86352a243e10ed4eb52f8d2a25858912655b162414a2e0cb0e0e3d5ebd789138c691f0b522502dee2ea4cc27930e0c1cb15b972a446a14a9d3dc52ba9878a54330f1552a611cd8f16e31a59c2d4eb52254a17767ebd7bef4ebe3c58ace88f0a1ea675c6c37b8ba91b09e0fc654b585b1e6c49b142c18bac1cecf9c764cd1ba4bc56ad52962af11b066c50ab62e5893b26ecf9e7668d8b32a04a830a0508ab56adbb76eb4844bc5ca25938449890ea261387ed112709c12c2c89985e1c7448c2a1c29b872c2df9e347eb7f9ba8e17e7cb668e2246eb5b6e7f27716993a8e138dcf9a2ccc933364e43912e4c39366489d2f1eb469122b4ac244e1958489c32b0917845b93ae4de32b09616244999746890930b852c3838f5bb76e448d3194bc2e4898137b4ba53309e543850b3466e5cb121c893274f692b6c61d2560cc3a4d2b18473a3c6b4c65570b93ae4899306db9fb76efbd3af8f1a333a43c307ab95b2b0ded2e94ac2785e994ab617479d127460d0a36b07373e71b932c5e51f156ad2a58adc87429d1832e8d9a24dc9b73e79b962e1caa40a90a240c80404),(1,622606,12,0x40b366cc48b122a88e2b192389b12345961c0eb07061a524da8962e116b468588d4a350ad4b95226cedab56a246891944b1629626a44aac381d60d0a38a4aa522c6c22d70e0d11b146c19b172c48d9ea972254b9c6369985f0e3cd4b966a442bd1a74acbe2aa4bc22ee5dbbc634b3862717526e10cd42912ab070d3d5f8c5753097e32c54c356f718d4a611cd8f056c5c91689178c541f0f1be23e12c1da970cd42bd1a55c913aecfbb166ca449b11e143a1a7447850f4be0bc42f89c6170ddbf8dcc8d86b3a24d4a117c58f15aae48bc28f4a9d4e5c3bb3eec59b0c1560e5834e1a32a0c2814a0488ab56ac893224b08e2a992389d122c6961c16b070a1a622da8923e10eb468990e4c3912e4d99225ced6ad5a44a912984b1629627244cac382d60d1238c46952287c21d70e1521d187429d1b3448b9e8fa4d28f843dcb922c48b196389b123429a913224f1db976ee98caae191a5d29b845391244cac1c34f5bd316d8c26f4cb1630d9bda63331847363c25d1b246a449d3160bc3de989784d0b726c53912f46996a44e986e7db872f226c87860e8a9d21e183d1f41f107d2b289c376fe372a561d32b8ac2d89393045f1a3c674c6d270b522f0c3d327559b16dcfb70e5c509583960d3858aa428903240a80404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p70 : b70.all test = true := by decide +kernel
def b71 : List Entry := [(1,2195470,10,0x409122b60a270cc996edfd9564e126e891f7478e0eb76eb7d3270d6ac903142f5be99385b972ce8f1f26e890d356e9ba246a6635944e17068e62562b7ee359584f8eb8e8f3838686b93a4dc91335b051385d1a7264dcc996eddcb3725611370a40a5089eb57185123b0cd2b07612c90314251df975c18f4ac620eb429d3e4c70db76eccdd18449c290a05f5f611c3eb089585f0e3c348ccb5a3091387ed1827096785090e7879e8d3a7c99c9932756744a9e88e223a65889ba2459214ace89262c90a07481433a3c706aa1c6a64c9b5ab5beb4c52c2e489324f8f9ed2670ec2f8f1648192140a71c9d54687291a6559b16604c68f72f6992eb61d327d6c34f4c96470913ae8d9fbcdcf937448d18b1a5cc1584c6995cbe17c7ee7fa657613ae8db73e4dd1834d891e93226bc3a605e95944e1bf7b4b5d270f1a636e17244cbc3068ed9d11c447dd1f730fba50fe13066ce88e222f0c3d3275b933eacd8b1322eaca270da566c5896c49f1a7860f2c1a70b96ada4d28f84b56ad2a450f85d1a247b49a51f0962f28f8ab56792287c2e8d123da4d28f84b175870687ad1ee5cd26758c394cead85d1235a4cc2d8749984b092d32996c2e891a7e6db933e74c17d26947c21cb2e3cb0e2c1a3920648512051812244893264d936b8ae71709b5c7951a327550b9b26f3d3ea8d2e3c98b193aa8587383a64ea0c2e1b594e30b84d3624d8bb63c5af56bce2868d85e9d3e4950b3572868d85e1d3d6a9d3e32ad1c2478caba709937be4d27878df2af09bdf2c47c9aa1669b126c78b272e1ce5cb56acad44b0b62c48d9c5c7951a542c70d50614090c502a81880208),(1,268533774,12,0x102cd9b36ad66da48e1664c966eb68e1664da952efcf9e93c54617878a912f0bb26385c489c2888d86bfdc288e13f934a238591226d8bb63c59a95281960e5a1469a2274ddab56a5714985e1e2948bc2ec98d1712270a242e1afef0a2584fe2ca896162449b52ed4e956c58a0558357061c48f1b97c17885d7af5e244bfc6260f85a917a34eb63c5130e0d7f2c59330f1a646616a508ba24f871ea7c698db85a947478935227528d0a1cb15bb362633b22e14e1c33528d48852b178b5d1708588d4a350a55c91ff8c478ede9dc654b585b120c5bfe297b0ffc654e12ce891ebd122362818b3922b42bd2bff188f1d5838697767dd93762cd9a32a0c2814a0488ab56ad6ad9ae92385993259baba3859937264dbf3e7a2e93183e1d26447c2dc98e0f22468c22561d1d611c3f68c2384fe4c2c8e164489ba36e8f1a7264c0a58396891a5889d2f5ab568da4a60f8749521f0b726343c891a309138747984b0fba309613f8b0aa58589126e4db93a65d1a302560d5c287123c5e3e83e20f6eddb9122fe98985e16a45e8d3ae8f18543855fcb154cc3c6991985c9822d893e1c7a9f1a636e17261b1e24d489d523448b3466ecd918d6a938558b14e4c392224cc9d2d749c22643930e44996a47fd311e3b7a76994ab61744851aff495ec3fe994b84d36247af4890e8c0a34d48ad12f4cffa623c7560e1a6db9f6e4db872e58aa428903240a80404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p71 : b71.all test = true := by decide +kernel
def b72 : List Entry := [(1,2147581966,5,0x1022449932e5cbb4bca1b854097068c985c28f5cbd53aa1d8540a7064d1879d508c353aa1184d3ceb0a61f2a754c268c4ba5e508c3552a1184d3922e4c1ba54c42ccae14796893a386cc9d4185c35e6ddab69c9be2a505c26940a22a0c191359448e170daad4485c2a859b502457dc282e13449e187878e934e5c38eb37ac50e370a81439c1a7878c7b4a86e13366cd6da88e1511185c35b6a23872ad44709a66483b32e4cda916a0511506149913654446170d7b359992364c3a888c2e14e1cb917879e187a656893a34e4c9972be53a82e126b449d1a9838e9d32d719386e1a3c6b923848f19349e1fb8cabc2a859b2677ee32a709934a0c28123455ab4a0c0afb29c5c2693071c71b126c79b172d3265caf8cea0d849ae14787250e366ccb3c62e1d86971b6296125c62ca787de31af0a9166c99ef78c6ac268ca830a050e1366ca83027dc671b0994a1c69cb8d8f343859a916a75a972a503599366cba8962e16a5489b1676d5ab52a978c2f08b88f2890b85e512170bca243e10ed4bbcca896162449b53a55b1628b830e95c5291785d9316f0eac1c7091e3776e5c96c97885d37449a97764dd8b36d489e28578b5d170dca9138bad330867c38b1e6a50a9d9dc0b8aad5914185c3f7120b84b11289cb87f78706c3ef1a3984b7bc483616858a150d5227bc5c3610c55f167850f54fb8b45c259e147a55e1e3ab071c3466cdcb92a5f14bca61e32a54c25b8c69670b52255d12764cd9aa4bc54bd8ad362459d9a362cf1432b4eac1cb0e0d506140a5024608912244cb8b4e8d9976ab92266d74e270bc3ce4c9dad5ab75a4e96124943977875d1a3df6931d85f1e2c54755aaba38b49d747096ada653a384b3324ccd9372648974a1d69d4a5469c3090a0a12903241880404)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p72 : b72.all test = true := by decide +kernel
def b73 : List Entry := [(1,33178,24,0x102850a54ab5ead7a5b0a224e172644d4a62163910a0c7d99b2f77c6144709dbb2dc89ed4c42df0e3ee4e997429d1b3c4e956bb59f694470a21418fb3365c9bc3ae0cbc3c70d52a76e66910b0db542c54c8e21cd831f6c78bdde58511c276ece7833e4710e3ef0e9c7429d1e366aeb0a268e1e58511c26cedabbbbec2384f9b7879e1d38c289a386ee4fa68e13ef0f3c3a72ebac288e17870ebb3ee8f1b356eebac288e17870e9a6e7d99b2e4e95abafb0a2784fb62ef0e1e2776ed2fa88e1a5f513c24e97d4470b7265df1e3e35c1c34e44b936e4e992d36ecd7830e393226952ad2b0a2785d1b7870f1a62649cac62bbbcafb185f1e3e6a9b936c49996870b0d6a15a976a74a94233af56b57ac99f3b0d9324761664cbd87621af0e9f36f0614383a54ea8f30a1984a3c38305d4614c533cc2986eccc289617d8513c3b4cc2984b93c26614c247a9985309b1a7fc9985309d3333cc2986ecac62b3d4cc2984db5221469ff26614c27666144b0e3330a6127d4cc2984de1330a6123e4cc2984e992a52a50ad64d29d85a852e468569a538dc2d42972235e1d2af063c287071e9d4254e99844cc333089986660c2f0b93664abc38305b62ec89916c50f5a98ec53318a84cc28761bd33ec1d84fb62ee4e9528e4899a133089d85c9922f0a1c186e854998c56df1f726ccb62e548b628f8e1e644c7169d5ab5532e761b754ca1d85c1c327ea98e2f08b2ec89ba365073a3cc8b1a441910a240a142a559d1e354aadabd56f7fa58ee1abfe960b8428d5c3071d7064e373e6db1e2fbe98a785b972a4e9d9ab962b2784ae4ea6361b6a858e6e7db952e75d1e70709ba36e0c9a2c1981460445302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p73 : b73.all test = true := by decide +kernel
def b74 : List Entry := [(1,98458,12,0x40912254aad5bc9940b0947870f5bad4e65d43b0ccba8761c6650ec254f9728e48b83865913746dd1e2594c70585f1e6448b56ad7985d4270d37244cb4c284e1ef2694c2649b0ba84e17265d93374eb614270b9326da916e4da9d2a7cbbc385171e4c591120c6874a9d7af64d185e1766cfe466226591120cc1859386ed37247b331133ee4e99746dd123d3aeb46164e1766cfbc3ae0ca22419e1e386ab56994302c251e1c3d33071986b3c2872660c270ccc185e1726ccbc387aa98e2f0ba36e8f1a256a660c0b0bc387b2aa60b09a9982c9c36adbe3e78cccc62998389c2f0f1c7264db226c8d122d6ab56bcd2861785d9b3e5de1c286971e4c591120c3aed57850e4ac62bb6657d82f0cac185e17c38f11766cf9a953ab2225a4b88b067878d2c1cf0a1c2ab42ad3aa4c8d16604d6ad5943315cf28661ba550cc2d429f6a74a97ad73ca198643cba8661b1756a198548b746cc9f5a744ba306ae954330b50a54b8d7870a1eb57af6933eb61787745b1153f7ad55ce6591c245e1d6e54db7267cbbc2870c589162d5d5cc561562cd9912f0a1cba660cc2f0e183d4edd3b7232991330b838632ae64708932dca917c78f9790e8c655cc4e1cab996c3957319878cab9b09c767cbb92265d1812e8f1b93224deef298cc27dc1c32606d73184e1cab9a5c2b428d1395d31985f1c7460f4874632af1097478d93542cd16acb8f5ab5264deae6616c333ec2d86b998530b72a5dc91764ca1f727561c1a66b9b10936a85985c7951a2c391124418502850a54a2c6c579d9f7479d993766968b1b099b39a258d848b226ecc9b6c78b0b356ae5cbd5df6941b0bb364f66941b0bf365d417105b2d48bd32d4b953ed8b143a6971e587160d1ca0c1250243281480108)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p74 : b74.all test = true := by decide +kernel
def b75 : List Entry := [(1,41242,17,0x102852a542ebac288e13b765f74bea617478539374a9885b9127dc9d335ab59694449c22510a0cf0eb3365de1e7064e56ad2b0a2785a856a75e1c0ce8dba1479a976264a982668a4e8d3aa2866294cc4d42952941e187850e0c0e7ab57af28f89a850e54a5bb75238859aa99a8923873a944709ab1444ec39a889d85e1e1870a19a95adbe3ef8d1e6a74e352857347150ce9511c252aa512f08b7225c9d7260cd4ad9d98a83c3030f353a71a942a6cbdab559853157998507c21ccdba9850bc22d8992af0e14665cf18646999b26391064428950a14aebac288e13b7673c3d6238873c187de1d386aebac288e13b930a2384d5d9d64c89d8473c187de1d7878e13977697d6530bec28561746a97d43308c7c38f52fa88e16e4db1e2e7ed3834f0f1c154978a95aab4a658b842aa1cd8b9e26a8d0a16e44b93ae4d998f28f883b50ad4eb438d4b952862d5bb749789c891664c57ce6447c21ec4e60cc43339984708ed33611c2d0a1c3056c5aa0d8a1e7274e393066d668e2cd8c5a66c2384e157265b1430d8f17368853234c8992a14275eb4c2889985f3313ec22661764cdb53a55f3313936e4e99347de1c18d8f362e5130e4c1cc2214889062c0a142b972e5c6625c3861d3d4ab56e2e9c6c34acf171236112c4cb336c4a930ef8f973c6ad5ad2eacac357fd2e2b09d16d8bbe3e6cf5dfb8d1cc27eaf1a2c2e10bc6938d878d1d470b73edc9872e75f1ea755c9d37a4ed0d878d1c6b0f1a52d617224eb73e1f4ceb2b0bb166cbbe3cc4999354a9e95ac561e34716c3c692ad85a853aecf8b37c6938d85b872ef8f1a624d8992a5ac73156d2c716c3a593b984bd82e20a983e96622a58eae3cb860e38c0c30282832004c0910)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p75 : b75.all test = true := by decide +kernel
def b76 : List Entry := [(1,49434,19,0x102850a14ab57ad5e5a89a24e172644d4a6216885070c7dd1b3d7756144709dbb765f74bea617478552a6216e448d3ee4e99666cbd6bbf3ea2384fbc3accdb8325de1e386aeb0a268e1e58511c26cedabbf3ec2384f9b7879e1d38c289a387ec93470bc3cf0e9cbaeb0a2385e1c3aecfba3c6cd5fb5de4fa784d3ec289e17871f1a3c7dc9d726ccdabfae532385c993a69b1e6e7d99b6e1db062e5a956798513c2fb0a2784fba36f0e1e3576ec7de57d8c2d8f06958c41cf8dbb777ca56309f1a69a1c2cd42b53ac4cb52e54c14235ab58794c55de6141f0873e6285a666c8bc307283cc62798513c3d3cc2984d9fc5e614c265e1c31630798530bc3861899666c8953c52850b5b3cc2985e1c3c60a3322ccd97442991a4419916240a142a55aba6362ace8f1b6044a948b56ad9fe75c6c2ecf9be319c6c2658183a52ad4ad60d89e0c3c718183ac4cb336c0a111b8ce98d86cff8ce3613ae8c1b6e7f11b1196244ace3620a5eb59e314c6c265818ace8f1b6044a55ab678c531b0996060e94ad56a5bb3ff160d85e0c122d81838758993cc0a11ab56f71594361762d8183875d997478a33226db9f4e15b952e1cd26562b4c0c119366cd5c6b4cac2558143a62cd8d2b58ac361589e0c3c718143ac4ab030446e35a65616244cd6562126ed55d314cac25581431698182366cd5d314cac2558143a62d59b15eaffa5856178302876050e1d6254f3030455897665d9f362ead9e32c53c26581829a658a785a142b56ad9b53245c2b46890a75818626581462548dfcab4cac3956b158581462548e55944e112ec59d767dd1e7665d18366aad5b794ed0d85b1e6060d373e7599b62648ce2e29ca185c394e30b84d373ed8f0d0adc3b72ad8a172c28355b352adaff8c5ec2f4f9e3a70cb3365ecd8b35bfd317b0bd3e78e9c665cdd6ad88d8ad44994361158bd8b4c5e1b09c767cd870c7ad62f62e34c5ec271b9f3cccd973255818646981464598112480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p76 : b76.all test = true := by decide +kernel
def b77 : List Entry := [(1,98586,30,0x10a1468c50f8aaca50e0612ad8a0bab551287030dbdca1c0c27d99b26748e850e0612ad8a55aa8943818512870309650e0617224cee50e0613eccd933a474287030956c505856c5c3968d5eb2890e06128f8e1fb7d6690184ddbb9b2890184a3f3af8e0b7e6cf97aca243818654870309529594487030e290e0616a44a940b6ede2f24061c6c480c273fc520309d32dcab3222d99b6e7cb930f73a612030f4c14061b772960b030b91274c8b27d318ae393a64db62ef8f986c51f1c2cb860e746890a950a516362b36512c6030d7ecb180c27d99726748f058c06132e8c09746c5cab349630184cba3166ca258c06144b180c258e30185a852bd9630184fb32e4ce91e0b180c265d1812e8d8b0ed8b12357143018695c98c061ba7180c25dd1b26e8c1aba2180c24ae286030d2b93180c373c301878b860309c6e553856e7cbba364dd183574430184907a572650186eaca0309bb93280c373c501874b8a0309c7665589767cd8b2771d187c70d362ed8a36245ae1b15c50c061a572630185e306030f170c06138dcaa70adcf97746c9ba306ae886030920f4ae2b15c99406178c280c3a5c50184e3b32ac4bb3e6c593a7726601849ba36f8fba30f8e1a6c5db146c48b0c150a55bb4c2458184c3e387ebed9a40612f5ee6ca2406128fcebe381df973e6ed30916061a522c0c264c5a6122c0c38a458185c9132604d7af8bc901871b120309cff1480c275d992acc887665dd9f364c5dcd94180c3b2890186bdc9541c0c2d429d2ae8d930fb298ae353a54bbe3e51d187c70d362c4970c5c287069d1ab56814302c2f0e142f2ab3ca183e17870a56794307c2f0e140b03c91786dd30245e1336ed309185e17870c19127f381e4b0bf3e6e078c2f0da7860e373eccd932e2ebd6814307c251f1c3f6edf15405e1322ecdcda050cc250cbf3af8e1f2ee8db226e8c1a241e55ab503060585e1c306c5e50181617c70d4ab76a060c2f0987c70fd7afa4d00f84a87ab734818330982afcebe387cdb62ec89b6282d91a2458646ad5a93ca62b5fc0f2984dbc30f063c3a71b956e7c9dbb34f88144709132fceb72af8e1fca0794c3c6502984e372adcf937461d1b542cd142e1e3d7a75e9dcba058cc231a9d7c71a942254d9faf940995872c604f0db626488bcab80ac396302786ee54c0b616a506b53a45d99562459b2b6b28184f098cab80ac2ec59b7c70f930b6eeffa40be139fe903d86b81b2b0cda6580dc23558917fe93c18429c2bfc0f2f87fd205f09cff481ec3fe988e153a6edd3b76aac0c222e10a61f1c7e74c916e545bf367eddab796302787281e630d5ca7805c214e393a44c981756ae53c02e10a7599136dcab73e4db142f4e9cd0223e19a5807c25668111f0cd2c03e12afcebe387c89bca6807c24e9d39a0447c3340b0f85a942b34088f8779a01f0957e75f1c3e44de53403e12616dddff49a0c273f9a07b0ffa4d0613875b956c50db73edc9970f6df1fb7c6502786e7fc650613ad8a370e5df1c32e8c3e3e4dd1b542cd164448556ad4ad5a798502c2f0e186645f9f364ea8140b0be38f8f9a2e52bd78f5eb58c60614c26207d44f0bb3665a9d7c71a91285429f276f38174b09bb7540917845bf367ed5bb78d501784599a9b40c2984a3e38dca9f30cc8b3364cbd69a0507c334b00f84a94ad340a0f8668121f0e33403e126d4ea51ad48952816de7340961376e68122f08b7e6cfdbaa680bc22d99b6e7c9970f6df1f644dd1baf5178adf15405e17460c892ef8fb226e8d8b344ad4d030161315d9136c5c93e38f8fda9a0602c262dd7d26807c254db226d8a362e49f1c7c7c3be345ab52ad6ed30a62bb640c298469930dc3bf3adcabe387ecff8d706133fd702985a953acc8ff5c0a61ff1ae0c257faf11d66444bf3e6cb93296eb9a06f0e55cd06127fd734184bd7340de1cab9a0c24ffae683097126df1fb75cd00f87fae683097ae6c424dbe3e1df1c2cb862a168892a342874ab54ad3cc62adfc0f3184bbc28f063c3a71d9930ecf93362ebd7ca04c6c2ecd9f273c0b8d869c0ba2361b93c060d846352855f9d7c708bf367f29e01b0939e05c6c34d7446170b52a45f9b3f94f00d849852f5abd3af4e58111f0bb32d42912aec59b3f5f2c604f0df6a748e58c09e1ca0794c394b00f85a8538d4e917665d18762cd95ca0513c2f8e3b367c994b76eaa602f099b74ea81a2f0b93044c891777fe205f099bbff12c184cd9ce5811c247fe25830991a568e702e8e123ff102f84cd9fe5809c2278c6583099fe5c435a946a44a9d7460dd3baf8e3f3b576814470947e74c916e55f9b3f2ede58c09e1bb572960530941ae4e9132272aa02f08bab576ca0530947664eb322ec59b6e55b9f269c2970e6a55ab55ead3d20611c244abf3aeccbe387ebe503cc61d32818c2eccbc3a70abb3e4cc1b175df1fafa6502786e7fa650613ae8c3b166df1c2af8f9334d8a362e98396b54ad57acc298aed9030a611a54a3b16fcebb32f8e1fabfe33c184aff3c0c617264eb3233c0b8b87fc6783095fe7c4759910afcf97364cc57aa7817c39553c1849ff54f0613754f02f872aa783093fea9e0c26c2977c7ebd53c05e1fea9e0c26ea9f1052ef8f8b7c70d2e18983a62c391124428302)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p77 : b77.all test = true := by decide +kernel
def b78 : List Entry := [(1,557338,17,0x102850a4a238ab56bb76754a227611cf060d3e5d10a0cf0f3c3a70d308e2b56aedd9d33089d8473c1834f9b441853c3cf0e9cc98511c376efd9588e1783069f7879e1d3868b52b575f614470b62e7de1c3c5aeddee9511c27c6ddca9511c234b383869c89726dc9d334ab56befb0a23865b91353ea17845997c38fba36885067870f1abb7779584709f1b7729584708d357ed77be4fe1351e57d81f0876c19f1a3c7dc9b32d0e166a15a976a74a98293ab5eb585891d85e0c3070a0e8d2a75479448cc25283c30f0a1c182c3d4a942b4d6a16548e370b50a35e0c7c7cbbc3a60e15b0c2892384c58b55d7512470977c7cdbc3a65e18391e69521f0876a15a9d6a5ca941c7a756ad52889d85a952e50750b165e1d39765f6a224e19dda88998460d13528897845be1c7e5a85e216e449dbf1b77d41f0877c38fb52ed4e959cf063e1c70cba3651d183c6a75ab533089d85c993660750a955e1d39763eec222e19dbb08998460d0b33088f843be1c7e3b03e20ed429dbf1e56efb05e1161667d81f0877c38fb936e4e999cf063e1c70ab62e61b143cc8d164429106240a142a55ab5ce2e9c6c272e1b10c9c6c415d1bb9c5ce0d87fe2e1b09d7c7eaf172e3617a7ceb12a64e54aaf0e9cb2d4eb132546270ae8d872eb871e356ad5cd2eacac272e2b10cacac426e69738561ff4b8ac275f1fd2e70ac3a5cd9585e9f3ac4c953962cbc3a72ab93ac4a9918ac48b36d8bae1c7ae5cb995c8998462e1c78ef1a648e13972e5ce32b8cc23170e3c778d32730f1a64d61726cebe3c70cdcb9734cae3308c5c38f1de34c9cc3c6992d85a973af8f1c6264a9a2cc0c3028283302480110),(1,2130202,20,0x40a142952ad7ab5eaa7694c29839f666cb8e4428330a221616144d1c3b30a2384bd4c288e11c1a5a85e216e44b93a65d0a746cf13ad4ab5f7da511c27de1d666cb93442833832f0f1c354a9dbb6d225858550a16dc3b60c7db1e2ec2888586f4e61444cc231d8b4c1cfb62e987069d65489d8473c18f0e9c7429d1e366ad30a221616144d1c2d8b8a6c18f5edd8511c27eebac288e13bbb0a2384fb60c79997376ad5f7d8591c27de1d665d106146de1e39930a2386ffd93e8e13ef0ebc3c72fbac288e17870ebb3eccbba14e8f1b344e95ab57df6144f09f6c5c5360cf0e1e277e9e4fa89e12771f511330d2fa88e11a31b876c19b932e7efb62ef8f9e7070d3912e4eb93664b11317ac30a629cf30a198463cc28961b6c289178459fc58513c3b62c2984be0f30a61c1f614c27dc9d665c893e98512c3d62c29849b912e48b93a6c719307a756a9750ec2a1d8adcba9a50ec353ea1d85c9d3024ce7528761375298858c3e5c758a139433146511307c2ca8899856895a742871a32dd4a6216f8f8e2265d1b7460f32266a75ab57ab58a24761664cb9f36f06181d62d50cd4491c2cc9917874d997860f4ead654a1d86854a2276122f0c0c2e3a73c18f871e644cd1c9d6ad578e70b8ac98e1708d0b330a1d85e1c187e63b130a1c3e178706076c5d91336607363cc8d164429106240a142a54acd6bd7acffc635e1542ce8e38ecf977478df18a89e1e31c471d9b324cd5aa7962d2786f5c5c3073b3e6f8cb14f09926d8b9a6c79a1c2cc08b030283302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p78 : b78.all test = true := by decide +kernel
def b79 : List Entry := [(1,4227354,16,0x42854ad5ab93286c2b871eb572650d8570e3c5d8113050d8a4d9b35a650d86b94a1b0a70a5f1aca1b0956050e98b362d5d5943613c719976254eb030446e35943616244cd6562121ef5cf143613cecfab12ecc8bb572ad5ff4b1dc2fcf97ab5675c6170a70e14bbd3e34ee98d8e61d31b13c3fe98d984bbd3e774b310d2ae0c9c605170c6044c2e3c38d93b972e18362bd72860d85e953e34e941966cf1a34361605089db3c68e0d858142366b1b12b1626be93ae3612fa0d88ab02846bbd2afcbbb267ce9be06c464e5cb932cf17283617a54cb02234e94b366df195c3612645f1f3bc0d88c9cb86c431d1b3d72e5e306c5556856045e951a7ceba36e0c8c6051c1c7478c5cb972f5ca18361b9a306c34da97764cdbd32558113f7ae50c1b0bd2a7c69d2832cd9e34686c2c0a113b678d1c1b0b02846cd6512361562c4f1a22361e34c86c24f49471b0b50ad4bb12655814234fee111b0bd2a45f97764cf9d377f87da1b09fbf4f16931b093e1a5c6c2c49917a353857a54bbd3e778aca1b0bb16ecfbb266cc9cb972659e2e506c2f4a99604469d2966cdbe32b86c24c8be3e76fcdb25346c2353852fc6970d85e147a34ebe3e64e5c662b3656893bc5c60d84c8db2f0ef1762327063a367ae5cbd4ee4cc1b0936046e94c1b0ad0ac08bd2a34f9d746dc1918c0a3838e8f180f72e302863ee2c6b0b83072e7dc595e138e8c1b5c3150b5c7871a0c2aad5ab46cb3364ee5cb5d305c2b468ccde5d2c2cc9ba346df9f3da4eb8b86168ba42e1e34c45c24ffe341709b149c3077a7de8de345c5c2f4fbd1ac899a38642973b72e5cb165d1b35a62f1985e9fc4cc44e12e0cb850e7a34c8c3c76cd9b3a138a15a95fe96138570c1c7b8d091b0f1a544e11ce8f32266832b142c4bd1af4f9b3bc698a5874c7113e34c469e9d3270ab028c0c302249002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p79 : b79.all test = true := by decide +kernel
def b80 : List Entry := [(1,268468506,24,0x102850a54ab56af5d8513470f6fa89e17274c877c38fba367910a0d5985110b0ba1479a614470ecc288e13d530a2384722141afcb50bc42dd0a3d2eb220ce8f0aed4c42cfb912e4e99666cb9334c238a9d7f98511c27dd1e7428d9aa6e4d996144d1c2c28885858594470f4c288e13d330a238470ab4d8f221418de4c288e1357df6144f0e4fa89e134fb0a2785f1a3c7dc9d726cc93a56999b276fe6144709fcd8511c26effcfa88e13ee4eb93666fbac288e17264eb73eccd9334d8f360c5cb52a55ab5f7d8513c27dd1b3c8850634c4c93a56f77d84f09fbf1d81f1076c18f47b4885363c1b7631073e6c9d3bff3ec2384fba3ce851bbf93ec2784fdf7479d9f364cd53726d8933259a856a75a972a508dbb56edb05e2acc298985132f0e0c285e12254a516e559912e2459f3c4e73cc628dd3cc0f843bf3afcb9f3d7ab66c24761664cb9fa346874f30a61b35b0a13844bb16fce9f2855997279b092385993227871bb7458471699b08e1cf0611c250ae6c622e44db2265ad5b94f1789e6132f0ce78cc43148d2ee4eb92224593954bcc178673cc185e118a46b93ae4889167e851798513c2fb0a2786bb0a263e10e74fecf30a61ab3b0a0b842b70efce9f2e4e9ecc289612f8b0a27876c58530972654a4baa960bc22dc89727488e3d428d57275997275fd6144b09fcd8512c25eb62f30a613cecfb32e4dc897274a947244ddaa76e552fb05e172245b93af871f22d8b9ea146fce99f60ec238fb63ce4eb62e54a39226d9132c66756ad46a5113b091644cbd6a9850ec37ea7d43b09f6a75d1b32c89b5225ca941ce8f322c6910a4418902850a9567478d55ab5671716964e2e15a316891a9c3856c78e97a5a62c27874c71196e5c9d3d32c53c24dd1b7064d152cc0a3022283302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p80 : b80.all test = true := by decide +kernel
def b81 : List Entry := [(1,2147516698,28,0x102850a14ab4ea9444ec23910a0ce0c9abb3a722141beb18470fd66234386da726dc1a325ab352ed0b157831e1e78748982942b54a15b3612470dbf7348bc22da9d32db092385c9936cc9972255d1a3c62d58a16b3512470d7f73487c21da9d2aba892385a952ecc99b2264f4ead6b3b123b0b3266cbbc3b61d886bc1839e1e3142756fb3a8ec25c74e7831f0e3c4677d654761783073a3c6191334528509d6bece63b09b1d39e0c7c38f11313ad7d64c7617830c0e6c78a3226c8d164429106240a142a54acd6ad66cd64e2e2cac9c2b462d0a344bb1674bb42a51d1e375ab59ba75c6c366e7491b0dd64a3611a25e0c4e1439d2ec4aba36b871e6050893a5df18a785d9b62449997060d52ab6ad55ab38b8b4b27170ad18b448d0adc39d36e0c986c78bdad2e4cac356eadb2b0d5b9d285c37594958468578315891674db132d8bae1c79818224fee34430fdc68e61fb8d11c3f71a658499d23f71a2187ee345b0fdc68d61fb8d33c26cbb12644cf1a58e615c3073e3ce0c1aa5be98a785b9762449fdc68861fb8d16c3f71a3985a9d2ec4991e34c467ed310e7c79c183455a142c28355ab568d9666c9f13ae2e1ad0a358ba42e1e31b05c24d70c1c28f270c1de8d5c5c55a13a14793860ef46b22668cd1b50b8d33170bd1a29b0636d8f3234659132c14b9db366ccae34ac9c26ab2710a856a558da44e1d31b09c24d70c1c7ab71a664e12ee8f32266832b142cd897a34efbc698e17a74cd3b365b2715a84d831e56285897a34ef1a62ae17a74c9b856a37da66de1e34cf1c2647370e6c5360cd8f17644d91a2c5581160618142480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p81 : b81.all test = true := by decide +kernel
def b82 : List Entry := [(1,100378,25,0x40912244ab569e60c270ddc58309c254fd5c65612c32b0aa787195e630b73e5e69581f08726556851b4db17644cb125c19e1c3c3aed39c8833a3c4b133113c6a309c238ad5a74ef778cafe13ee8f322c5c9658ca9e164489955a146b83869c91726c6393a24c56ad5a946794c4dcfc87831e1838dca87912265dc58513c2e489f726c6b93a271798530b73ed4eb12255e1c30b860e272234850cc573ca1987bb943309f5a746890ee8ddcf286618cdc39f9174aa1985685746c48d6a74abc3831d185438d143c5ed58916a45572474c6e2b0b92255e1412f8f9b787463e1c70f5a917af4cfb0b61bb4ccc2d869998530941adca97764cf8eab4f4c5b5b0b73e5f4c71132af0a1c72446393ae449b997306158464c917ede58a65617245b95265df1f726c48d7875e0c392265fb8d8a177c7dc9b1ae4e895c31f1c1c78c4e91732b4c270ad1a769d3bfc64fb584fb93a44bdfe32309c3556851b962e2d85a142ae4897767dc9d36704d3bd4fbc9f330b93a45b873e5dd1b7070c0ca7224657184e1b8d8a2d3a3448c7c71f1f2ee8dba307bbc964f0dfbddf193585c1838dca9d2f23bcae3308c7c71d183dde588fbb364d50e34591124418502850a55abce0e18b573f79b4b0bf3e778b1b4b0be3e70dcdb74dc917e5cfb9367694b10d5025c1c30b861eb579c1c316abd7b9fe2f2584ef18d896138559910eecfb32e6e6d4c69512c2531a5e4b0bd3e55c91726ced94a46e1b29792c2f4fb936746a812e0e185c30f131d7ae5cbdc554b585d9b3ea04ac1a7460eb93291b1291234ef1752361502465c99c5240d854891a778ba91b0a812303dcb9c6d52984a3e3e7570c1ce8d9e9d79f6991b0bb36f4e9f583540919c5951d8560c1dc0d8afd77a54ed5ff8d86c2776d251b0954e178db1142e1df1f746df0e3c71c18352ad5c5031c1c303ae55aec89bd3e778d311538e0c1a6c51b1e6c5cb120d366ccb90ae52a242e16a55b1628497063ca8d0eafc5338b84bd7af6ad714942e1e2ca45c238d92e29285c2f871e265a1714a42e19d4cc70b847363c589270c5c3bd3fc0b8a757bf5dd9336593970d0b8ba9170867449d1b3c1de9f5438d3d2a7029db972e52a6284d833624d8b9628f4abd3e78ef16526e17a74e5cb90ae71752a6128f4abd3ee8d86744950e3c778a711c343540c50254181480108)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p82 : b82.all test = true := by decide +kernel
def b83 : List Entry := [(1,106522,8,0x10a14a956673a3ca0618a4bc466ce74a25e122eccba30ec99b9d66cdcd942c6c2538b0b1b09c3a46cd9b9b2858d84a716163613874887746db163ca4ca830a0609166ae5cb9b58ea9876b144b0be347f653117dac954c2d42b52e54e946c58f4ab2960bc34978aca522f0bb266cc8bb92eaa4e2f08b746ceb832e8f1a5024c5a956ac4b157a522c8c366bff8d89612a744b322ecc87665dd9f266c5b62c7b8b0e230f161c4e1e2ca8ec22c4fdc587612dc5988cbe3c6a5585e2b2938bc3d5949784f1b70645a812e0d18396ae5cbd5ebcb50bc42dd9b261e5a85e216fcd97b2d48bd32d4b953e75b16286971e5871418502460e241a3428d3aab62928f88adcd2c287c271b140ad8bba3478b120f66cd9b1656d9586d595c4561247eeb2b2b09e39738b2b470f1656361e32b2bc259d9f2671d1e7448d1d226ed53124561b575311584f13254aba4a1b0dababa4ac278b13ae988ac248ddce2ea59c372ea541b0b62c50eba24e8d9ee2ca5ac3c594c5849717594e13dc595d384d9c346435c8562e5cb29512c2d8b143a6492e0c7ad5ab366b6d2470b32644ef16574e1326c9428d6258adf565696136f8f930ef8b125c18f1c5468759b166cde9d6a9892470b3264831fb29751c3fe965384ad94ba8e16a54bbc28fcf9e2274e1b546ad5ab971e5122f0b62c50ef16525e13878952bd4a58a3754a43e10ed8bb60c58f3b3e49d9336a8d1954385a830a06281229002)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p83 : b83.all test = true := by decide +kernel
def b84 : List Entry := [(1,114714,25,0x102142952ef5c6c50b57e33486c25efd77a54eb62e58e3b3ee8f3b266dc18356a6da7922c6c2d8b1e3ae0e2818638aa92f0b8306a92f10da522c6c36af3838ecfb92261b1e2cec9bb346c5920d366dcb8a0b8a13624d83163d721289142e1746893aa0c2e1aea1430b8785061709a26fcd9f4e5c3426c49b062c783b52a538b0a170f02e2b77ebbe2c7a1636322e166449270c5c9f16562e136f4f8734f4a9c0a76e5cb9652f298613624d83362e59e9f3cf4a943bc5949b85e9d38366cdb56ae52a162e16a54a716525e13878952bdd52f2584f5ce2ca52c273fea94b09e2c49d937245d9f3614eaa3572e5cb29794c2f4a947a7cf1db29c47151a1a2d40c506054a850ae5cb9c6ca0d84a362c79c9b3b36c9c6170dfb1f71ac2f8f1f4e5c385b7c6360d859167a55c9126f4f9de2cadcc2e8f3922ec9b93a6ce291aa06062469418522d40a12224489126dda79830ac2f3061586660c2b0967a74fbc38789d2a75ccd9586b98d2b0cf3142e10adcabf3c7eb99b2b0b73e1cb96c6b4cac35b061586abc2870be35a6561ad8d6f1584f372c5cabb3e4dc917274d8db4f3061786660c2f096a5830bc235e1c3d4a9dd9b3cc60b84295a6660cc3a5332d85e1439ff54cd84f0d7275d9fbb34a68f869998330d57850e051ae4eb72adcf872e59c91764cd8b935a9dbca67ccc27dc9d2332c99986fe33266617245b955a14eb73e5f29b1072659d1e70706ba36a859a44486220c60548912aedda78be61385d1e25899889953f569dbc657ccc27dd1e258ca9998591226556851ae0e1abb7717cc2f0d361230bc38d461784d370e883372c48be26622654fda7879c1a38a468b7275c9b7244618b56f1ad32b0b9224cc48ada309c376b56a184e128f8b1f3d6d661384ef15984e13972e56f28661adf50cc35b2a1986b511330e55a86612644b9fae550cc2572ae633096287a3dbe2b7dac2f8f1fad59e143dc655cd84b132f5cd28f8439c5a1569d1a329e58d69e126e48983522c5aada5731584b3c2878e5cadc655cd84b1c7479d9f764cd393ae488c7260ddaa7553171633a62e12f8cc98b84385c53c55b17b1698bc9e17850e1e6e59b9f2e55c9d52349b9226159b54685a2248830a1280402)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p84 : b84.all test = true := by decide +kernel
def b85 : List Entry := [(1,622618,9,0x10244a912ab56f32502c2f0e143d5ab653aea61cb19d4c2d48957870a5b3922e15a342974c1d71e0d94c70585f1eca6c41d3062d5af5650e309c2c2871387b7d43b0995a746e2fa87616a45a856e1da9d2a5cfba36f0e146459d1e441891a303865ab76ead5ab6b1ad8530bc38d8b1e2e502da99ee3595846dd5d0561195ab635b0a6128f8e177c5871e2ae4e9f7244c98ad1ab5691756a1985e1c18e8c17281cf2a1d3a43a307b2acc270c7bf95d593872bab330be38e8c193d572471779568e13245b953e5eb9a51f0875a756851a3150e2c6ac48b156d3c3c531af1157274e0c7244cd6db04e17264c56747b2af116346d10644485489176d60c2709dbb6b061384e8ebb76b56ac883122fbe8f9385b972cf0f1f2af0a3c3a72ae36962e10b6a55ac5830bc2f0e1e4418712ef130bc2e0e1a2ae4eb922e4d99bb2aecafb05e195f60bc32b05858656122f0926e58bae0c7a3de6e59f9e2f691125c7831b3e3aef72b05e1766cf9a958c577b9582f0bb367cd072b5654ed32946c3a6588b222419e1e352a7564c591120cf0f1a0e55e145838e2d3ab42a93234c0cb56a64cb759e147c58fbc3aa4c8d39750c1985e1c1878c2b36a8d2a1c883222428582850a54a993acd9e1d44bc3c6889785a942a45f1f3aa4cba3678e291a2cd5a956ac5dfec6d2c275f1f38a4c9b523459eb4d8f16b9c5891d84e5cb95f65121b0caa243e16a143953af8feca62b8d4e957c7cb947c70f5caba5938b842e96387616c78a9c6c5db144c1cb1a1ca0c2818189281480108)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p85 : b85.all test = true := by decide +kernel
def b86 : List Entry := [(1,2195482,30,0x102448912a55ab76eb596645f9d2ec2988a1f6458992ad5bacd84b0b3265c930a622977999d6309d7c7cb1b16b834abac1858585f60c2f0e2c185e17244bb0a185e12849f163ee4ea91ab830b726cc8e94c1859386eb0616161b9830bc219850c2f0947c58fad3a345d6f18502c2517067c58753c53c5962985871b93330ae1c1b1531142f96388b137245c9d32e8dba2469e1c30304d6ad62930a62c54c521e614330ae1c31c89666c8992662646b122ead4330aa1625d1b321dd1818a871a90f0c3c1870a17992244cb6db05138558b376d48b726ccbe3ef0e8d12f0a183961833149b9830bc3d5cc1984d8bba860cc2246c9b9830bc3d5cc1984d8bba860cc226e798330fb7306613fd5cc1984df97306613b750c198448d3262c5a91a578958b126ccbc30f0a1c192244cae6609c2a858d1322dbe3ea85b93624c987c7170c1d22c48caeaccc2a8589746cc8c7c71d185438d164449106140a142952922f15a50604dcb9d3091785c993aa0498512c452be762e9612ef8f9c362e55ab76584d22f0b09225e122fcb9d7c70fcdc4bc4e489da4bc435c1c3262d283026be2916461eb148bc262c59ff1b12c274e28302599176643bb3eccb9b164d70c1d2acf14963613332cf0e963617c7ce9c523540c526448bb95ee57d9d508c2ea98b6b1d5308d138a98b8d94230b91244c873a4f6531177c7ca2e18f8e0e746dd1834d8b120d62e5ca4a258b15313ca62b6a858e991b75121f087542d7061cf469f665d99b224c9426c19b122c50e99b366cd2cdb491c24a942ff4b91c219e142ccc9132367f471332644bbf3e74ddab76fde192b0bd3a7c9cde2948bc38d2c97866f14962e10accb9126f4f9de2ca4bc2345928d0bae2b2b0922dc5d5958434da5d714a58493b26ecf9de2ca4dc2f4e8d166ccc29b26df1656961366550b7c7ced8962b7d595a584dbe3e4d50b1a49f165c1871c856665d4b26e1b7752ca786e71752a6128449bd3e746d2b994c6c3c0d8b8b931b0f174a3614e14b8722f8f937c58e19746d50b0ce892a1c6941850314091480108)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p86 : b86.all test = true := by decide +kernel
def b87 : List Entry := [(1,4292634,12,0x102448952ad5b9982c2c333091785830b270ccfb05e1b2cc8975a146f93305e13b3318839324b831f3d7ad4cc247614419d93247e660c270dd8eb42bf2e7c6f9cccc613b331883ae0c78d8b1d2ad5d956be612270bb264859f36f0f2c1a39e1d392ade44e2644898e956fe7d8270be3c7d61c1cb4e8d60c2c9c376ed995f60bc32b089785b932efb058f85b970e456852a7c6b06164e15a34edf9d93ed17851120df54f978471f7879e1d382e55e767c5e55b04e1bbce553184ebb3e2c751e74c91c246efda644e13f2afce9e55c6c3a4b883865a14bbb3e2d60e1a55e147874e3a3d9138a5655b04e1587072d3a35d8b26e891b352a55a79830bc377160c2f0953ef0e1e1ca468bbb2b2c4c2f0ce4419d1e258998898ba777ec5f3309f74789658e2644898e2b2aad3b7ee32bf84fba3c4b2c7132244caad0a3948b1ae0e1a7245c9d726cc981362d58b5234bab2b0bc28e48ab1625e1d3664f1cbd73cc1984f5abd56ad5d33611c2cc9b932442979326cfba308e122ec98b1b4305138558b1325d8bf74c435c893255e147874f9b7878e18b74e9db9126e64fa86612835c9d7071d1e31956899878cab4709cd32accc3c6995784e3528d42b70e55c9d726049f2e44cc874632acc270d64e2b3956893848ad3a34e5ebfc655af878cb1af0957244bb93a71d9f32e8f3a3024daa1726449bdde4f9985e9d3e35d1e7070c19c89c5672ae8270985a746e4662cab68cc395d59984f2d3a378cab6b0f195d5e13c732ae8330b83860c8990e8c655e2126d50b266ad5a9326f5733ec61b95ccc2984a55994c451b950e5dc91764cfb93ab0e0d3344cc1385c9912a859b30b8f2a34391124418502850a55a5c7874ab3c5258d84cdee122c6c271d9f7479d937664d8bb972cbaa6292ec59f372d42f10be1d512c2ec9bb16ecf9b33678c544b0b4ca89e1766c9996a45a976a14a943ab06ae3cb0e0e344832830a04a81480108)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p87 : b87.all test = true := by decide +kernel
def b88 : List Entry := [(1,33652762,24,0x102448952ad5e99838bc3336c1d86bc738c245c2b46852b9ccc1d84bccc620e7d9133688316256a956fde602c2ecf97266d830b270f4c184e137518531148f2bcc1787a95e6309bf6560bc2fcd9f2f2b1883955a1569d1a4abc760c245c2b46852b33058587f9980b09b6c48bccc620ef8f965c18f0b1d2ad4a60e2c9c35a660e270967850d8b787510624b068e7878e4ebd93061386f4a69830bc2ecd8b3eb4e8d4448b06ad5ab30ba87617d850ec3e30a1d84ea88e2227dd1b644cbd6bcfb0a1d85a9d3ee8db2265ca9425330705859122d5ab5e614309c3567614470915a746cea620a9839f2f5af633b0a616a45a854c1db933ed4e972a511124c5830e94c1859386ecac185e12bdb061784fad0ab4e8d175ab78c28161285df1f5c19f161ce8dba247a55dab5ab222418bfc4e22c7eb5644483684e22c5474eada6461384b22241aed4f964e1766cfe951c4e1ac88906fb4a89c258a8e173ab555a17dd325b0fba64d6195ee994b85685166db932fee988f952c8890658386bc28f0ebc3c70d09195ab30a62ad4b163135224cb95287af5abd224d7330b61ae66d8c2dc997998c41c68cad8c42550b3e6c74c60cc573cc1986e616330dcc2866129edcc1984ad5611c445b936c51b952e7fcb983309d1a32648ae6609c2a85891ab860e3c5ab567850f5a9d7b47d85b0d5cd8591c245b932fee8c2d84abc28f0e9f19224ac1a32b99827089542c71bab32ac8ab6f36d84709bd32611c24c8890a35f1f2ef0ecc91ee8c2d86df5a36c6136dc99712f8f8d7874abc28f063e1c78b1cad3a9dba793089987ec9f470bc3a708b72adc39f542cbba377bbc983309fc96c57de1d6e7cbbc287150b746c98c2ce8f2a1c691124418502850a54ab49178a6d2c245e17870e936c58f4d9b4b071787aa582f09eb2938bc2f0f1c0a74dd94b05e1b29c47068b1d3a5d549c5e116e8d8e7479c1c34a049250303281480108)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p88 : b88.all test = true := by decide +kernel
def b89 : List Entry := [(1,67207194,12,0x102448bb76ec7acf3060d8570e3d94ac198530e2c889068d2b07058656123b092b754ac17845bf367874ac18361ad3cac2984a2e3c391120cdc9b72c5e5631073eb42951b6b06138568d3b76b5dad591120c7cbddfb4609c27cb159d2aad6444b4ca5630a224983962ab428b0cb070d7851e1e7874e5d958b0617845d3bb4f1612330b72c48f97bbde2c1984f931c56555c65615c36fdc656309f2f2b0aa786fe32bcc616e597063cdcf97c65c41c9955a147291636fd5a78bf88995abee98bf84abc285cfbc3c71c91726dc9d32604d6ad1ab5cf286617870a072e7a9d3af5f29911f0873f5e43930e449f7274ce4dac8e1cae6d1c27b27d6470e57226617c70f1fd32591c2d4a1d90e4c3912e4e992a44dde8a60b882dcb9930a1984c14a32184711822f4cad12b429d1adcab70e7efddbb22abc28e4898cab6cac2a45891a674c9b5b0e9962b61d33c96c244cb70ed0a1537232b56330ad1a25e18d3258cc2f46957850efda64b619147244c270d9fb3c91c26c691fb8c8cc3f7bc658469912f0c14fb4c96c2f0a1d6e55b873e72edcf3a6617e7cee995c6612b95cf1986ed3cae44cc244cbf367f2b9e330bf3e774cae330951ba6571986ac878616890a35f1f78764657184e1b3a6573784d8de34caec2644bc30dc3b73ef0e9538d8a1e2f92d8af64662c9f58cc392ca1985e953a34fdffb27d6c27de1d6854e14c8cc595cf19872b96330e572866129be571984a9f9195cc1984c2d12746dfd32b96c2f0a1b7875f1f387af5dbf76ae58ce2e10acc89936364656ac6615a344bc30f0a1d3995cf19874cae330d5cae9c5c2146bc3a71b143cdcfb72adc397265ab53cab996c26e4c89394cc2d872998530dbae66d8c26db9f2a529b922e4d9d32606dbfb2ae6c27f2ae66f0fd9573613e6c4dbcab99bc26e2e53cc2e10ab06b72a7ce17542f29961f0dbcab99bc26db9f2ea85878f92d8b2996170dfca67d6c27da9d6870a940b7edc9918ccc2785c9130b428d99d309c2b4689d32996c2f0a1c32764e58d73616644ce55e2126db956e7cbaa1794d883932cb8f0e4449106140a14295678a4c2f0d25e21bc1788e19b36734912f0b32644ef14985e1e2948bc2ec98de2948bc2ec9ac1a70c9b1772e5e512c55df7544b0c9762cdf0fa8961766cc8796a17885b3365c99fbd65a917a64fb52e55b16287571e583561c1ca0c1250243281480108)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p89 : b89.all test = true := by decide +kernel
def b90 : List Entry := [(1,268533786,11,0x102448912ad5bb56eb30a627d850bc2a185938568d3a54a596645f9d2e7cf322c4d10624c1848585838c270f4c184e13d33061384b12bb56d51611c44599324fcf173f1ef4d2b07612dfcaf3187f9a5630963decac1d85f9e3e5e5631072ab42ad3a36d2e3c889063639830b270d9ab6eab0a225e1287cbe4c225e164489df95f60bc27f49582f0b5285e560b1f0cac225e16e4cb872a456855a746de9d93061386fddd3260cc2d8a152eb4e8d0c5ab54c1c161aa7617c2983862ff6553184b0e767dd1e764dd12366a55dab4fb7cc2f0ba3c4bb331132e7e9d39ce8f220cc8b1725899889957245c9d3569838c2f0b09185e1c5830bc24e660c2f0963c88312bbdd461784fe35185e12a69c9172747291ae4d9930304d6ad4a356794c451b950f19b873e4cb9eb57a44860cc54d859133091a2c23888b72afce971a31d9330ecc9f5624ddab76d84f164c265e1c984d1c3be4c2784a8922dcb9f2722e60c2f08c99750c19846291a24c9891264757306613066475730661303462b126cf165439106444951a140a142956922f15a506049ebd69848e2f0a818a04bb3260fcdb1e48bc2fcf9db1e6d2c35ece76248e12255f9d3fb6762584ba830a4c89b12c43570c3c6ed589164619b36c6122f0d94a45e13214e98b0bc43570cb4a0c093d7abd7c6c792c2cc8955c3039e767d997364c759b33aca8e2f08e5030eba3c6382f1383066cd99c92258d85e74b1b0f7c163613eccb934912c6c2f3a58d87be0b1b09f665c9873dc59517847115030ea91aa0c293226bdee33a92c2e8c0e2eecfba3cec99b3556ad5953a488b8749cb170b3364d3071d5f47d12f0bb367d913344429d956ad6961c5e15031409309839b1d7fed1f2f09fbf5e759d3344bc24540918987077461d993aecf9b644cd156c51b1e6c5cb120d66cd99b49d49117092b4f3a88b84f3324ccbbb3e4da950b4aca5247092b29751c2ecfb32ecc913bdfd94bd84f3d3e546913a6e6cdb56b8a5e2f0f14962e17a54f9e257bfe297b09e767cd853bc594978697165296124ec99b1a6540c543941854694091480108)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p90 : b90.all test = true := by decide +kernel
def b91 : List Entry := [(1,2147581978,12,0x102448952ad5ab6c1859386cbcc225e1acf30a1784a332e548ad3a3591626497063d6af4cdb0761644d1062c49e6d80b0d6acf30a0584a33225c9bcc184e1bbd4af31856852ab4e8d24c1848586ecd2b01612ab42ad3a37a99b630b2264a6631072cb831e362c74ab569b60e270ddd18389c2f0a15166d10624f0eac1af0f0e3975d60c2709dbb1e74af30661958302c2c89163d72ccac1c1617448db52252b4ac2816128e893e2c78717958309c32b061786560c1b0e52b06612ce8f1b175ab4f2b0a61285d3165c78722241a51f14ac0e161958307c32b070f8473a3ce8d926e4db962f7a57983309e4c591124c383075a14aad3a36ed6ac88312fb4309c3f69887162b3ab555a17ef74cb0952c8890658386bc28f0f3c3a70d4a956ad5dc5830bc255e1c3c883121ca468bbb2bbc4c2f08ba74eb62a1c661285d1066459d1e25962999859122638acaab4fdc653b0a20cc8b3a3c4bdef1970932ab428e522c6b83869c917275c9b32604d6ad1ab5cf286617870a072e7af5aaaf0edaab574616470b9324429b7874be8b62b5a36c2d87dd315b0b92265b877874db7265cabc2860e58b9e60cc262c48ab6b4bab2b0ab166cb8932f0ed891ee971987dd310d1265e1d2af0a3c3070f53b74e449b992889985a9528e4e8d7071d1e31956899878cab4709cd32accc3c6995784e3528d42b70e55c9d7260491325e43a31956d93869dcfb8cabc271c9d2ee489974604ba3c6d50bc8cc5224f792c661ef250cc3ef791984a94cb14ccc2e489d32632ada330e55d066130b4e891b23ecab6b08993957413844b83260e58ef2b8cc265d187c70f4874632af1097478daa164cd16ad6ad49935ccc2d86b998530e35ccc612ae48d7330a61c6b998c255c910e51c9d587069999b609c2e4c89542cd982cb8f2a34391124418502850a55a5c7874ab3df149784cd94912c6c367344b1b0e6ea25e1d3344bc271b140e74b668e22f65244b1b0e99a25e12cd4a350a76cb53a5ca917479d937664d8bb971d53157e1d694c2ecd93e36754c25ccd9e31512c2d32a2785d9b2665a916a15a972ad8b143ab06ae3cb0e0e34a0c1250243281480108)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p91 : b91.all test = true := by decide +kernel
def b92 : List Entry := [(1,98712,5,0x102eddbb066c92c5c4f9858b86e30b1709e444950e546853b362c611ab46abea262e1b488532344b8654170bc30f8d1e6e58a3b364cbf10be2e1b569112147b81711a7261c9b2224f9c33260c92c5c569c98444951a142dc9b22668c28922e12346e282e2b544c5c2c891629c5a98b86d22144b81711a38e4c13726dc913368b886093b06cdd93658471308962e1a533088b851065438b22242aabc28fcb9e3861d9a167eec9762cfb32ecc913374e95fbacae88b85c183878d5bc97445c268b527d7445c3517511170947c70f1ab56ad5b6112c5c22c5186c51f1c3d93e88b85f1e3458f97974a258b845a2144ad5ab55ab6ac282e17870a17ca6605c394c98b87298a170d33162e1165df1f3994cc0b85f1c1c591063c60557c9f4c5c27efddc995c5c2e0c1c3d2eb54d72505c251f1c5438f220c2b2a4b1708b3e5efe4fa62e13f7eebe3879b9f2e58d4bbf4be58b84fb32e2d10a6468913b976bd5b55a888b85d8b14d89142cfcbbb267cf5ab48890ab5c6688b85993254ab332e4f8991170f194c2e126f8716441911215ef088b85d933e78e5d767ebe6ba22e12eecfbb2670d39306cc91a376c8511709c2346ad5bb72e30a262e1d98505c24b2513170b22468c1e6e58fcae2c645c2e0c1ab2b4c5c28890abf6df1a3d63e70b85f1e3f65698b85112546850e39765716562e172619921cecd716562e17261112766851c767cd942e4ee716422e138e4c39364548b32b4609832512f15b5468558611c462a44b1709ab0c2388c2a342abd8ba22e12ef4f9c362e4d96112c5c352258b84d18b56ec308962e130f4e1f3ca872224a8d0aaf93a88b872b111709cff2445c278b3b3eccbbb34cc91b164ee5caef4feaa622e7ae6aa222e1d72505c24de9f6c5db123c58a3930f4e195a308ad12746c1a366d4c9170b52eb469db376eef5922e16e5dd8b3e72e5db95b0a1385d8b29bb188b372e7cf5c7478d4e9c8830ab18553c3a58f3185b9f2fd6963184969958c616448b3c287a73a14e8f1ab561d89106256578950b15630aa787fd2c63097eb4b18c249f167851f1f3d95951d859125429d1e3438e2d1834c5b5922e1b5d245c3a5a48b84e3528e9848b874b491709c6a5063b34ac53b3e2da975a34e9b274e9d6b76d948b170b09162e1d122c5c270c0b3f738d191709c7460d1eb4d8f323459a94441910a2e4afe2fa62e13f7eee98a62e16a50e1e6e59b9f2f6ad62f302e17d84c5c2dcb9fc554c5c3a6248b874c4b1708b6e7cbbc28711063cc8b18442991a244ee5da72ab489170be2c39d8b442893f2eec99f3d6b8ac9170ab162ad4ae1e485c2ec98be26485c3c6330b8498ee34985c2d0a1644189715922e1562c553f78485c2f8b127e5dd933e78e5d767f8ac9170bb16ecfbb2670d39306ee5cb97e9ef8be9e1267da973c60a5fb7ef163385c18347a77b656fe1152bdb2b2b08a7c68f7b6621c7ce5cf78b2bc271c98b9ef165784e3930883222428dad18a458da78da98b849b52ef4fb936b469d3226b56441895cb973460c170dddf47d8c3be8c238776311336f8d1f5a246dfdf47d8c2f8d1f726d8937224c98187afe8fe2df47d1c3be98899b3f7eed9d2c60dc2f06189d2b4b21730e9642c61302d1120d0b65138558b14b46097c386be346df1f3d4f8d1c5b0dae34996c28833e1c29f1f3dc6988d3930e449b9d6f8d339b0b9306df1f3da4d8872214c8d220c498933270b3528d4bb53a44a82b3668d992eb189d9fbd63ac0b8473c18ecfbc3c71d9a170a942bd7b7b184f0b72e7c75cc143615c38f062c2aab0a62bd7b7b185308e3ed8f1628ccb9284e853a246af4e7428d55ad0a17fa58c6174685062ccc917785073c3cf4f9c5a30698266ced5ab76ecde1f645c34b365217092764cdf0ce2766cd3c30f0f0c3e72ecb654c4cb0a158697d9530ba3c68c0abcecd3f3c6cfcbe29654c34b2a1585c1a302a952ba89612549d9a664899b3909b066c48b52a62a5950bc34af89d9f764cd9c84d8336245858d285e9d35d2c56d748b1708b356e15ba572c5c22c5360cd8f1a2d51751217094b96a460b8615ac982e1746051ab66305c2386360cd8a167e79e9c3e5c942855544c6170dacb14c5c269b1e2c5030a850b14c6170dacb14c5c269b1e6e7cb06145e5634962e1176e618562198b250b87160a17098c53285c2fcb9e1cf4e1fc692c5c22c557ef14c5c27f1757170e2cae2e17060e7f8ae2e13d535c54170947a71f9e3e5d91634489deb57ae566142e11839d8b147ebff8ba2e127fbab8b87fc5d170932efcf9eb57ad5eaf9ae90b84be35942e1762d997265890e1555e14ff85c5c3ff1a0b84b3c28f06173cf4f9cafc3ab8b84bbb3eec9d7ff85c5c25dd9f764ce1a7260dcbb76ef636529e1c6ca59c38d94a785d12305c757cb1a53c25bfc694f0977448f13342ae57958d74958453b344ee7fad2a61285cf39306e92f15eb74bc595871b292f08e267af714b25e17460f2a1c68557b8e4c7f4e23c5dd93362de9f5a31e9c1a74cd9b326cc29509848b1b0e8eb05e1df460bc27db1e2c18712a4c258bad184b096257bac5d6309e767c98a84e893a146ab3c3d7ac60e2f0e9630b61eb4b18c24850e84e893a1469e0c7878b3d3e70c3528d4b8b36766d3a7738d316709cbb8b291985b963fa62ca5874c594b0b83458e186a50b92bb2b1acc2b08a7669d8b3f4a1718d6ce1762c538306af7b8a4661958d69158453b1638fe98b29617861e143da62aa5874cf14b097d31552c2d8b9e6850b5fe33c59c25dd9f7479c183448e1b194e9d7b9fe98a585d1a3ce4c3d38d4a1624f4f9b6a5cecdc59c575f653330b72e7ed5ff717d9c27c93c3ce0d1c3176562562bf79b962eb8f0e14ecd3b1671d9f3632fe29e2ad88d8a5d299636116b852e183836fa629e12c48f5c95fe35958451e7669c98762cdb528f4e3d3ed4b9d266528d2a848a11280101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p92 : b92.all test = true := by decide +kernel
def b93 : List Entry := [(1,106776,5,0x102bd7af93e98b8531715ab593098b84c3e38f87220c2889ea324917109762c8bb326cfe42e234c89132d1ab569d4385c25110a253ae28586d4eb8a1617e7d991364e75d2170d1836aaed3a82e128e4e98126599b26ba488b85993224aa9d7170be3e6a956505c560b8970c38509a224a8d0a3c3a8d18394e98b86b9c9170bb16e4e9b6e7f21711a12659122688b8ad4eba22e1b53b088b84c3628f8e3f3a7cf653a22e1359ce88b84d99b594e88b8729c50b0dbb53bcc0b874ca71709c7274c3628a870b1465b9f3cccde42e2344f39d1170b226488969c5c418bd6af5ab3ca0e2e1b4c2838b84c517665991367d10aab5df507170b3367c8bc3a8851c3cc8d14264a74cb0e2e1444854e98c1c5c2328cc98e2e12732238b872987170932394c38b84d222428f4c70e2e19961c5c28892a342aecce8e2e13af8e3e34f8f9e1c5abd6ad5de513170ca762cde4a262e1766cd28662187d10a4c38f56ab5ed3c30f8d1f22f0ea2149871e38509a22498b06a3460d6ad75d5131709d6544c5c2f0c3c3a70a1ebd6ed3cc162e1aaf0a1c7274c0b4428f32344ab5dabff0a0b85c982870f3b34e4eb3246db9f12649d6ad775511170b7267f55311d3d5b5b14170bc18f0c3c3a78e14cd2445c39ae88b86dd48962e1167d10a359a388de69222e19d32270b847719a22e17460f1a442b3491170f19a22e134e4c2214e44b93a6ccb326488d1b79cc88b84db73f6f2991170b2246b39911709b6e7cc916e4e8cc8e2b794c88b859127c78d673222e136dcf9922dc98e2c9c3170f068d9b69938adb23448fb52e7655ab55b099384c1ead5acf55b04e130d4e943c883322c487655a64e16448d573922e16e1db9f6a75b966648bd64e2146ecd6d324c9c259a94b6fa659386c309964e130f4e1e3e8853234c8b126a5cedab575d6132709d6154c9c2f0a3c3a70c1ebd5eb3ca123e1b2f0c1c6a74a074418f322c4ad5db3fe8c1384c352870f372cd4eb3245dd9f766958a362c9d3a76abd7ad2247c2ec58794ec5be1c70fdcf78d15c271b142c7ab3a3cc8b1a726110a441891bbfee2fa784fdf958d6993871ac9170d73123e10e883322c49c981c79d9ac6b4c9c28893b3429d8b767cd93b972e3c662a78bc999849ba24e851aa6f3091985d1a24dc99facf3091987d6123309fc5e60cc2dcf93746892e14b830e18e4d983d7ef7bc68e617060d1ba76fde34670b830689698ce2e16e1c9ffef1a617260d9ef749c5c2dc3b7267ce5ca7fe938b84db726d89370ed83373e7bdd27170b70edcfb72670b35285e9dfada658a784b352879e9cbd591066a51e9c3cc8d322c489b936f4fb52e74c89ad591120d72e5cbac1989f1a3f7fdd1f3309f726d89333a4cc1986fb93665f1f4c1870c307afe8fe2f747d1c3eefa3f8499b3f7e54ed16302c39b68998591324f0c0c17a36b23874c96170e532c3e10e4d112153b688b874ca7170934c1d112442833e1cf8d1b7c7cf5fbf5f8d261f0a60c1dc987c68f1bf74c47d8933270b3528d4eb52e44a82b3668d9aaea989d6313ac289e16449d1e345985314a75850ac229d8b2cfcf3b347de1c28eb18a13a14cc93a3c6ab42d27745c29c3862cf0a3324f0f1c7e7cb98266cecbb76f1a532b0d33942e16e1cb9fb78d29958699ca170b70e5cf8e274f1a594f0c2ab8d2a27872c694f0962818ec2a674c5c29c3862e4ee3a3dc3388e5ce29654c251d1eb7c634b3849bd3ee8f1c3ae8c12342a542b95f8ce977097767ceba3d2a157a675c5c29c397767c30e7478e3a30ec992357a9574a456124ec99f8d0baae92b0922d7574958431e855d291586ba522b0e35d256126589595d25615c30342eaba4ac2497063c3a9d2854ceb8b853870cecfba3c58bbb26e891a146e92f152c694cbc24e9d2962b73a458b85b876c18fb63c58be34a65e1c6948bc38d2c97871a5d2f0e98d25e16c50e1d6e7db1e2c5c9928d0a9c6bf7b8a71383070eb73e1cbb22648b5eee92c6c27e9e34a65e1274db17644c9160d4f1a532f0937448f2a1c68552a52c55e1674a4561abfe74a584eb628385360cd8f17767cb127669d93362ccd9b36693096275b612c37b4b184b0e8c246611839f9e3e58952d31613c25ab758b09613da62eb1877d316309feb4c58c278b12275a13a14e89167478d57af1b1b271b086d2cc439e0c26f0f167a7ce186a50d9da74ebd7f71a52c2ecd3d3a7cb12372f14f1634a65618d3c498d843322c6890aaf2b1ae92b08a7668b3b3e6f1a710b2666342b8d4eb63d1a159d31a67c265a9d1439b1e38d4a372648b59c699c6c3a634cf84b35294cf885e33e22665a9d0c5d2872a844a12280101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p93 : b93.all test = true := by decide +kernel
def b94 : List Entry := [(1,622872,25,0x1020c1bb36ec9ed12c5c2ecd8b93da258b85d9b161cf8c3976e5cbd72f54fa88e1726d50a346075c7d8511c3dbea2384d6afa88e12ee4d982c50655af5944911f0bea223e1746df0e34885127de511c329d8b3793ea2385d9b348892214987060f9288858727d4470d6a22561762cd8a7c69b127c39b062c52a6aca88e1d58511c263551247092ef5511c268a5a9d8445c2dc3b60c61b127c69b142cfcd973c7e74e442834ead62889b84a656226e12c8890ae2c44dc369c9b3195889b84d656226e12c889221418f5889c6e1b1138dc2885262c1abd8ba26e12ef8b3e3e7874ead6ad3936638cb1383068b22242ad719348e17060d222488506ab1ab70ca48e1797491c2fcf9b44289075d1185c29c386e34c91c2d893e3ed83162f5675d1170d6e195d1c2e8da214493860ef8f977c58d3c30f0a1e583861c1b26d548962e13569112546850bb972beaa622faa888b8665111f0876c19b172c50f2d18f4fbd3835c98726cec99b77b7cc2f0bb367eb56ac889063d7fddf47f09fbfc68617878d2e3308a7c39c987668dbe3e78b1c182eb56444835cb972ffbbe8fe13ee4d98187afdf95c69497845f1a64b61444857bc693e10cf873930f8d1b3dee988f9c2c9438d6a51a976a74a852306ad5bb7675d4170e53be2e1e329c5c2e4c1bc85c469b126c78b4e2e20d5a74ca1c2e11c885129dc32a0b85e184449f9b7c6853c18f871e4e19b960e7ce5cbb7255ab18512c24873cc28561b2b614c239106444854e5d4185c29c3867c39d0a3461f9b3e7ae363c5a74e5d4185c29c3866c58f4e8d656ca985e18444acad7530bf3e6c3b62c791061561d89750e170a60e1add6daea6136f8d3e3e7ac3b1260cd8f16b7656f9d85f1e3ea8d595e2368830a1c7168c522c6942f7141715c996cca0b847360c78b14b55ed9d7170977a7cf702e23471c98b45c432e5c996cca0b853061c7ad994170a60c58a5ab56911214f4f9ebf3ac98e1708e4e18bd5ff8b45c25de147c38f3d3e68e39316998ad98c170a60c3ad3c3dc5b88d1c7260607726d68d3b76e5cc6d50cc38daf9985a972c52e636be6616a5ca0e195ab22241ab62f28961c5f512c35a891385d8b363a6636a866118f871a442895ab4e4c1b9975aa198463e1c6910a4448314998da60b8463e1cf8d6f8cc3e14c183968d72d9cc1708c1d72d9cc1708c0cdc3bf36d4a372c5cf1fad591120d5ab4ed31b0ec23910a245eb698ce2e14e1cba22418f68e62bfa62fb984fb936e0d189d962b2b872c67170b70e5d112157f19d5170a60e6db17442833e34f8fbe1c78b5fad591120c7efd7adc6290f8495a444910a4c38307373ab22242ad2224885067c38fdfad8ce30b872c6b270bb161d10a7c3833a246df1f34f0c1e6a5da16295ab22241b8d31b70bc307b4c6d330e98db3611da636998530e0da6369985f0e3c5ad718da961257f8c6d7f09f6a5cd3c3cd0b3c305061cb972fdcf717d4c3eef8bf84b1e3ee4d986a5ca4ef71b27c21a77b8d95e115ee364f8431e9dee364f84346c6c9c6c219f163c7effb8d93e12f5f1b275f0977c58f7b6623e38e2d18a45a50e36e3930d4a5cb4cc55b1b66330966a5de9f5c297061c79c986a5063d38b469d2a16d5a444855cbb76e77c226617c3968518a458d3e7aff7c3e8e13f76ff0be2abc2ea2384a710ae8e10a1df0e522df162e35f1f3c70d5ab48890ab972ff7c3ea617c58fb52ed42943d7fdef87f09fbf1ab4ee34307c3c6928f8468c4428907e34c9ac2889221419f0e6a15a947c58bbe3e78e1a2ae4c3936e4e91120aad5ab76ecde317d9c36b1ad92b0bb1628df0ce2766cd3c30f0f0c3e723426c48b4eba83616c583250e34a170b56ac59b8a860385e1c181f1a54070bd3834a179972f5cbd2e156ef5c54c25c33a242b1a542f08b726cd183f7316143b0e2eb0a61b58b0a258491f150a13a242a1658baa61cb17d4c27db17542c5362418d393660b14850aa289622955b176c50b3a3448542a9b62a2584a362c4970a0c787636ba661bd7bbc6d330bb3668b1f8d0b1bad3308a2d8dd6998431e850b1b52330e36a4661e31b4cc2e8c1a2c48542c6d48cc355b176c50b125c283425c297063c38657ab7ebdae31487c2d831285c6358f8454ae31acac22930e0cec59a7261e0c0e6ca16c675c5c35b5c57530944e183c285a62915874c522b0e34a45e117fe98a584d8ee34c59c2e8db83068512c675c5c29c38684d89360c50b17abff18b385e18ff8c57c3ff1a6384b7fc6234e4c1b2ef0a3c1879e9f395f1a675f0974a1de9f5a31e9c1a14ecda65341c2366e2662bb7317f162fa8661df17ccc259d9a36d4b9484b852e0c78f8e8d0a3698e26850b2e3c28762362af8cef8d84fae3c3b4c7134285b19f1170c706250e946859b8998af5e850afe98980e16a5150b6e1cbba3648542bf8aa60385b14762d30736d8b925c2831a2d0970a5c18f0e195efdc7260dc6850ae698b09613049f1a5c3050e858dd38d8570e14d89063c59a944a1da970af4fbd38f469d2b36ad550dc571b1e2d2aca4d2b08ab0dc438e14ab4aea1b86950d330dca5f50dc2e4d981d2d434c2b0ae1c29f9b3c7eec26c49b063ed8f1695c526958454ae2934ac22960e7878d3c3070a0ca4dc55695315d7d434bc2ecd9f6c78b7149a5e1e2934ac2b070a787b8a711a7860e14182cb8d8b361183e28d7ae74c1f09e6e7cb17156a55c662147af77c18361ddf307c2dcb963f28c2f10bb8cc428f1a0d0ad70e983e1e1f307c27e15cd54307c250917542cd2e3c2ad4ba5a30bc22d70a34b8f061d69e1ebf5b85cc1b0cba5a5cbc22d70a1c1a142e34307c3c6930f8470a25a64d1985b124c383167850bbd3ef0f1a38303db977b8b29370debf0ae362848b965c1860e85c5d4958570e0ce891e146a92f15ab54a58aab628d8b96247bbe292f09a142de9f7a706b930e4d9d42158952356ac5ab0b1ad41f08ac5d5d4c36bbe315309a7e78f8684d89360c5adf18aea6184d89360c59e0c7878d3d3e71c9828a45b9361cba91a750859b8998aedcb98bf8b17d4330b72c5dc9b305212e0cb851e3e3a54295c6389c1834b8f061d8958ade35be5613eb8f0ee31c4e0c1ac6bc46c51c196efdc6a50bca850ae6d8a89612849f165c3030e858dd5958570e0ce890a3cf4e393069e9f726cea916a46a10a550911280101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p94 : b94.all test = true := by decide +kernel
def b95 : List Entry := [(1,2195736,22,0x102d5ab57af4ed16c54736164709182e44b92265b877875b932ef0a0c3e724c17244cd73304e172644aa1638c1b156ad4a9cc1989830b0b0bcc18161a2c23888bb267d69d1235830b0b0b91265e1c182eecceb01613af8fc17245c8932f8e0e306ed5bb7be4c2785b973e4edbe3ef0a1c830665cc182e1196e9cec222e16e1cb9fc9e613c33bcc0b85b872f93ec2785b973e4c68572748d3cb1613c24dc9172744dbd32593c36e6d949a5e11b1741710552344bc182db872e4df1f7875e143864c53af33688f843d8611c461f1c7e74fc1af33c88f8789911f09c0f27dad12b08d762df1c3e15c9d7261c893246edceb4798c260cd1d11c4460e95e2562c4ffa668e12264e3629a3ceb7860b912e4899ff4c471b143afcf978f264bb322eb1712b16260b68942e1c9e445c36726111709839fe488b84e8bcab285c2ec5b93a648e55942e1562c48d0bbe530f843c7cab285c2ec585df2987c21cfc1ff29c5c2159916e1db9f2e4cddb93260d95cc2e10a34cd78f95730b84293b8d8a7f5e23a5c49b542edc993060d95cc6e172748851a66b9b10936a85877c7d70c7c7070a3d4e9dbb6d225858550a16dc3be3c7efdb6912c2c2a850b7224ec1ca7445c21727da470b930e4e896e1cfdba912c2c2a850b6c51f1c7c39f1f3c648979d54c7058474983956b23873cab470977275d9f2266751ad1c4478cab330f15e23865d18182550b543854ebb93a60584ed798c1c2c21ffc8c0b0971ae8c0c7c71f1f7c39d0a3c6e74cd1c1611d3af3eb266616e5cfe9962b2f0ef196232f0c14383150b543854ec8cc5926605874c8c0b0b628dc3971a32dc193078c994f0f1a64ce16c50bdce32513c2d8b945a30e851a478cab4f0f1a655e16c51b872e24cba30a858a7c71f1f7c38f49cab242c395788509762dd9f7664d93356adcab706d3ec225e17275f1c3044cdba769c98226448b7c38fb62e7a75a60ec571c9d33a1d8abfd64c7613ed8b943862d51611c4460b912e48998ba0b882ac1af0a1c303263b15a998c505c897244ce93627850e18181c74a9d27478c2f0bb3e66edaf3a6613b75d997e74f898307344c2f0915a742d1d3344cc245499123460baf30f8b499b1f0dcd26607c260cffa4c3e13a143be3e3abe83e2953b499b1f0f1a4c3e132f0c3c3a305850ef8fbe1c71b146c5cf1b644d10a646895ab52ad419d82c5c2168b08e223a64f3185d9f26260b922e4499af774cac6308d7831e1d76649be3e71b14302cdb62e7a753af4e4e55a24e112ecc91762cf9b8b060e994e8e16c5169dca7691c2e4d9922246ce2e28394e88b848ad1234297195df1f6c5cf4ebf93ed2784fdebfa6589e143a71d9f377b4cb1362871b9f2e32fe49e2c9d4d1c3a64d2785c983244ec9d32ac9c225d997461d8b36d8a3e38f8fb62e7899a4c1d30e44291120c0a142bd3af46d16287c2dcb873f6af46ddf287c21de1d6c5cf9b7860a0c396addb7d8c51f17d84f0a1221667d81f0873adcb9f276edfdbbec616e5cf93397ae68fb0b617d8512c3bbec29849941971b142f8bec258716122b0d2c245e1165f17d84f0b72e4dc917a35c893a7ede98e262449dfd297cbc27eca4e2f0bc18f4f9dd29c4345e95a4561d31c484893522c4dff6c7cec2f06362e7de1d2870c98af34a90f86f5f996487c332470f85e0c28844a51a74e2122143c7b365d612170d8c247615a306fdd309613860ee35a4561762cca11284885de6487c21cfdeb8fce9fd336d2c3a678a584cfda669613e71b14bd71f9d3fa6788e3628842a11244bdfbd66b6d62b0ab16274c585b098b38d6d958558b12f0c1438763ef8d6561762d0890bbe330f8439fbf7b8c6b2b0bb16e44b93070ebb3e65991665c99b1d1b494a1f0ccb8c287c23128d4224287b973ad1d630f5a30961d31613c2c4893726cc983ab863e3e3a3683e2d0ac5a1650f87ad0a1f09b42445a51a844850ef8fbe1c71b146c5cf469d7b77cc1f0b72e7ecd942248f1a62bfc6ef8f84fb62e50c9c181eddcb772e7dc2866128f468c3e76dfdc623e70caa1639d18644dd1b7478d0a250a95ab7bdc99584fe3726561b932cac2844b132445b62eb871eb57af6f5b05617665b97762cf9cb97b7ad82b0bb16dcb9f3b71c9d6244ce9638b61b1d616c2e4c9ddf4b16c27e6ffa593e13ba4f882b73e5f4b310dbff6f63f84fbc3b7fddec7f09f78746b62e50e2e189838e31a5d59585b14b8ac432b2b109d2e78ac336ca4d2b08dff4b8ac274e362973c615874bb11c6c5063b32ac4bb3e2db175c38f1b274e9ded277c6c372e9cc1b08c3adc39fb76749d11b0b70ef469d3fc6989c183271b144215089225efef93e9e13f7b4ca71b0b6287319d31b0a12215b876e7cb93b97a9c9b95a26158460d762d08922fcbbb267ced9b3278d1d470bb3eec98be34946c3a4b883bd3e3508522774af12b16269d99b64a89b846a10af061d42248dfe32acac2ec59d767c9b62e50e5e767f8d315fa6e489d6c5ca715e212ec5bb3eec99c32e8c1bb9729dfc9f513c27c9b62e50c5ffb4b27c2d8a17fb4c54f2b1f4f0936c5ca1f3973ee2caf09c7462e7dc595e138e8c21228428936b862a169838ea796372786cba30844b132449b62ef8fba36b871e342ae5cb97af5a95a30917879d184b089764c5a60e6ed393664fae143afd3d1f611c2e4c913ee8db226e851a3030ecab56a557fb4612c2ecc9fbf8d8c1d85e0c6644ebb32ecf93166cc260e3af68562d227cac3a4491585d93362cfcd9ba59125874c6c8b093d31b22c2650913a26c9e217085d2cc43570c4c1c70abfa3f8a9fda3e8e122f4c9dfb4c438fcabf5e759d3344bc2474b5d330a91a246073aecf8bae983fda623e3b8d31197461d0a36c899a38d8a362ed8f120c80101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p95 : b95.all test = true := by decide +kernel
def b96 : List Entry := [(1,268534040,20,0x4083062c5507c559447152e14c4e4c1a7274cddb7c2989c9834a4599ff5507c27599b6e7c99ecd4447c2cc9922f5ead8a223e15a31c993a4d44715b95c2989c98347dc9b522dc9d3379e5316d93ca613479b9f265d30e44291120d5665111f0b9327665111f0b726d89174c18b071b166983e2994307c330f88b0e1936b5ca183e13c885261c311124c583078f5ebd6f5e506c3ee4a0d84d7b6286e15c3071e3e4efdafbdc9fc268fb63c98716444910a0d5ab4aa1a3e1954307c23269541f08e3c885129a5347c334a60f8464c3e21c5ab4aa223e195e507c3bcaa0f84f933c9872214889262c183df726e9dbf78c4e4c1a442892916e4d9f624cc8d6a5da9d2a444d7505c51ac53141d67505c2456891838697ad5eb579cf2860f846559944c7c2fcd9db5330a0f84c33364471f3cc8d22144c9518346b5db1e502c2f298b2b1e5309a156298872d1836d754170ad1a74f5eb7b3ca178510a167991a666c9373e64493bbaa888b85b933ea238acb3364eb52e14c5aa888585d0a726cc1ad5e654c3abcc2984c6b932a61d72502c2e851834ccdb73e4cf6b9a88e1664c919d6c854c2b46091baa988e912e1ebcea622f5eb57aaa2789f9b3b6a53b166e5e50a89e113528997845bb366889f3c4d30e4e5c3a21488906af5f2513170e4a222e17d44c5c2ecd99d72505c2748e42e2347d912270759d4170919c60b8864f3282e11c25b1e6c48bd7af92898b85f594170e4a0a1617d44c5c392888b85d993629f0e3dae4a0b84e91c96505c2f8f1a3ec891383acea0b848d93a82e15a3169d12d8f36245c6ce9941c2c2d891ea332898f849cca223e1ca6507c24c8a2242a8eb3288e122dc9b6245e8a898e16164489cca0e161994447c2c89922332ca0f86dd73283e136f8f9e542d51a4448551d66511c245b936c48b8e0f5f29d4170934449b174c1c3168346ed9b2c1388c3b355938853b166cf93ad5ebfb8a82e13e4c953cb14c5c24ebd3f6b245c2ec59b3ec89922d4f19d317093444910a0d5ab4eb54307c232bfb3283e13f8cca0f8498e3c885129d4f19931f093444855b3183e11964c70f86b9891f0aa162ad98c1f08c1c5a9dfc5f513c27eb513270bb16ecf9b26889262c183998d3a9cecac793c3958fa784fd95a6561562cde49e2746cd1e268890a2d4e74ea263616c58f13444910a0d5abd8762afed8a1d84f9e4428992a39593278591227ed931d869e364c9e126d891ef6cc47cc96a764ea27849a224885262c1872d189438d6a5da9d12d48950a0a3283e2850a355a2a258b85313a3068cdeb7c2989d1832a859aff6507c27999b6e7c99dcd4487c2cc9911c289170f5e2a8362b14c50b69d41b0925c2860e1a5ead7ab5e6baa183e1195a55131f0bf367accac283e130ccd921a7ceb1328449323566a866285b286038492e1438651754c4dcf9395c56a1584570a6234e4da916e4c1913465754070b73e4e995407099a364aea98568c6e7c9a9322469d9b35433142db550cc24970a1c30ed2b3acaea985b9f3accdb1324f39544b0b326486a11244b870d0a3d585566983e2994307c23864aa1a3e1954307c23269541f08e1ad8f1d14844910ed8b92ab0aac5af5ed30a1436131f64a0d84d7d6286e15c30731327c98d9b72860f84657954447c2f4c9f95d507c3bcaa0f84fb1324c6a61c1db1e3a2908922d8bb62418b468f09b122e5abd7c544c6c38aaa0d866cec62506c22b6c541b09e1260d8863d1a74962362327c9c2da7506c24a698362193caa0d8468a6a74bd7af8a898d8715541b0e2a0c0e17d44c6c38a890d85d9a37b62a0d84f097a34e92c55506c2f4e993e4e16d3a83612564ea0d8570c5c785353a5c753856afe58be9e13e6ad30994361c6c613c2b860e31962aa7878cb14f0ba3075d9f346f14f162994361bf69c983a39d9f7668d996c785136c49b172c1a1428d5a55121f0ba347874e307c4329cd2a43e17468de334a3e12639b1e2c48542954487c2dc9926e58bcd9b298383846352e766d9bac2a60f85b973e6255729856114a459984aa860f876954330975c789262cb850e194a55131f093954487c38caa0f84992c65507c2669e32a63e126d89166a5ce890d28f8a14aa243e16e4c9372c5ecd329a0e13366ccac0e0e1306de9f6a5de993b665592e2852b8ae5530ba30689262c307572e2146edcab25c4b460eae5c428dbd3ed4b9d522d49912186879b66c95837098b31d850d1b0d7f6560dc27db122cc49866a5e560d1f0b52e1cc0c1ad4eb132844912b1a1428d5ead6aea2690f85f9b7468f9e3a4e8a8962e14c4e8c1a3375d5316b8baa613275b9f265c70a2494687af3a988bd7ab5eb289e27e6cf5992ec59b978c4a2784552a265e116ecd99247ce934a353970e1a142ab1abd7f9d505c3f62a0b84cfd6287615a306b2347c98e9d6a860f8464cea83e1fa6507c27e67541f0ef3283e13ec8d131c946876c78e8a6c5c9538556fd9c5f513c264fd792ea89958530e76685e2ea89e13294687b2c2899585d8b30ecd3b327cdb63c745136c5db120c5accda78a891986342afee2f9984fae3c287360c589626628d0a15fdf17ccc27d71e1448b429d4306c2d8b125c2830e26d4ba50e30cb53a9469542450890a80101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p96 : b96.all test = true := by decide +kernel
def b97 : List Entry := [(1,2147582232,11,0x4083064d944bc56d51a1476ed96d844bc349b611370b6c2c8e17850674db08e13ca87220c591121552269786a44b0b0d6caa44bc259e140c32a4710e7479d125428d1838eb689786a7512f09ab0c2388c2a342a74eb1b44bc365489784d3c30f0a1e444834eb1e6d1c3a58da385e142c79106444951a156238871c5a30e9bb36582f158c225e139dd489784d185a32cbac225e1b4f0f1c308892a3428edabaeb089784edaaaf0a3c3a78e18ad56ed9c98591c2f0f183852764f3a8e1cac591c2f0a1c3cb461d5438b220c299977669992364c6dab56aa285e2295574912f0b3265de143955b146c5d9132c791067274c12eea44bc3d978899ab59a489787344b170cc8963e10e88316b4ba489785b163c8831724e4c393aec9bb346ed5aa8f2988a567850e3cc162e1a5e60bc236acdb2934bc235e0c2ef0a1c2ce4e983d4ad5da5e44dc34bc8998460d9b72260b8467bc528e11a70f3930e4e96764cdaa1c8832224a8d0a3326cd9b972b3cc625c3833cc185e1aa660bc23ae798330aa1c2b49d82f0a21418b0c3d71d1e355ab22241bdd16470fba668e125be992d8591227ee93978510a0c58e184a1cd8d9b70c2f154c185e1a8bc468753444950e14e4d98ad59106254ed71a38b61e34b8cc2a871e14e4c3b346f42f17ba665e136885220c48b1c195ee5cb9ee949785c9b3030f164a1eba50fee988b1c1ac49996a51a9d6a5ca910b460d1b36a659385a975a34edab576e3cc289e1df2613c2592876a5ca2d1836d758270ad1a74f5ad18553c35a7609170e964ec611af06270e18be4c2a9e16e5cb3c28f0e9e3862b56b3d3cc2985e1c30d4e943c883322cccb927668d930a56d5bb559e63154f305e11d59e1438799974419916304c94e9d1aa2c70b0d65112c2c2d4a942f52258f86a5d12f097b2f2261785e1c3a55d18644c907caa2c2c2c8916187a9d4ba25e1caa44bc258bd3a9a44bc353489785e6112f0e95225e1387b2a912f0966a50c353ad42972bde5517849a2241aa44b0b0e5516161275238aa44e2f0d79912c7c21cf675225e12e55916644c9539d744bc25fbcaa2f0934c1d316444830e356aeddb5cb6c2386b72f30a6129cef93184b332e4ee3528b46053c34af2c623b6b9611270f36308e11b4ab332e4e768db08e1df4c98c24d3076c5c33e1c58abc28f061eb4f0f1d386336d2470d799b447c21d1062d9a388be6da48e18f33688f843e70b68e10a59106cdb491c3a66da384b3528883353ad42972acc9928b16a4470b0d7cea5d1c25d3160c1c6d50a2161af542ba384be55428e12c182ce7479106255238874e9d5b3a910b097caa442c25863a307ab57acf2888f878a911f09c7461a9d281cf56cea791c3a6752384e3a3079a946a74bc59d95489987dcaa4709c19954aa385b147c70f739548e13b9553a384b8d4c1cb06ad9550a384b3528d4eb52e1673a3c88312ad9d488584bd53221612d5ea9d7470974c1d3160d5b2aa1470966a51a9d6a5c2e7522761747b3ab11764591062438abb2668d9183162cdb5df151784d3930303b126e4db93a548d1b56bb60b170d5b555e143cc8b1738e4e9825dd458b84d3b364ed5ab531e3310ca9e60bc23ab4eb2a38bc239e0c2ef0a1ca6d8bb22658f220c60953a73a34eb6a30bc23039eadc54c9785d187c70f3528391066458b92ef1a8bc24cd5ab531e3310ca9e48ec353c9198460ef78792c3ef15258471cb9ef1a2b84e3628d8b963c883127261d937668dccb4e4c776d45e1343ad3315b5185e11c31e9c726ce95b5c5509784d3930e4eb936442a91a66d5a798c54bb7984f0937244cd67850e5bc9e613c393cc27872798470b72a5c893b7674c98470e4c2c9e16e5cabc28f0611787499ca706aef9629e12ae4ea91a160e53a62e16e1c2b72a5c9b92264b183ca87220cacda224a8d0a120a142956922f15a60bc563091784e774a45e1326170c26d8b1e1d66cd9a8a1788a555d244bc2cc9977850e566a51a97624ca9d4215d1e3047ba522f0f65e226669d5b366e3ac185e1a6560bc2346183ba1788e313255b144215b1e22d8bb22658d4abd69b6122f0d291c5e1a522c1c3571a522f095785028ca52c435c9d7244c983965b6122f098cdb48bc2466cda5e48bc365291784e3930750910b4a5886995c30f59bcf3091784f59acf0a3c3c74e18665d99176649dab972aceeb05e10aeb06178699582f08dd2760bc214a8c3bf68c1784e55c6948bc255c91764cc986c513076c5db1e2c3acd9cd244bc355b142d5ae71a665e13859a942ae8f1db2ba489785a953ae8f362c5d08522e8c3b26ecc9a3648359b365d63152eb6c61a5d601c30a99dd63086ea9758c2492875a302931b35d60c0708ca65601c23693adb0961258bac2787ac5d6309226943b52ed4a251a14ad5a3569429dd605c36533b1846a70e18b33245c9859b59a978d630b1d8474ec14361d2c9d8c2383250ed4b960af46957851e0c7878e3a3460e9b9b35d33158758c46151a5c797061c326d9ab4b8cdd4709a75b491c2e8d12664cb9b7861e141870ed9bb56cd2c1a5617468c14b0dc43aad97860a2c1c30e1bb34bac178696112f0daaaf0a332e49e1e267213ac16361acf0a1ca5d60bc365269785e0c3859d1e543833a2468c52a50aadaa5d614c2f0e186c78a062cccb93a5b491c2cc992a50a9751370d2ea266119f714a384e3a3ca87062ce8c3b26e891a36746dbb34ecba3049a973a6a95795b487c21e3cada43e10f9c4da584316cd2c51a6cada46e11ad4eb63c39b876c18b172566942b9f71a2d84e3528e8f2a1c18b352e75d187448d1b624caa10a466cd8b56abaa180e17870a17a54a458f8695d22f097b4ea461785e1c3c58977c525e134e4c3126e4d910f8d260385e9c6244a8c3b766d5e2964bc34b8a594b092764cdf0ce2766cd3c305061ca58d2997849d3a5748bc34b291785d6122f0e94a45e13861b146c79b062c5fbc692f093254e9f14b25e17460b92ef1a4bc24cd52af9d2ba584bd7aaea890f878a521f09c6c79b06281f3a5d4b0e99d296138d8a363cd83172ce4c12764dd9a36769d2af1a6e34a4661f71a52c27171e19a634a585a943a3a99e24b0862c49d9a371a146c699d2c2a8d0e245a6d33983615c386066a74ba50fde349785d9b26550910b56ad2a62ab09b126c18b9628f4e1dc69941c256ad26e2ab4a869787da4d2f09c2830bd2b54a58aab628d8b963c4bbe292f09a7261e9c3b4b3a52370927669c9d36c49b12a46ac68d0aab62848716a67c418bc68d0ae594a87612955b146c5cf2a3448b0eaf569d33a89e126d89142d4cf88b865a31e9c3a943a52a848851a64555aaea98aac26c49b062e58a55b346d3c3cecd135628dbc30f06143876cdd9b66142d18552c2e8d120d0a168ae26c5c9062cf0a18187158a370a14ab75e56d21f087cdd6d2c3a66da584e6d9b69613cd4a17376ace2c245e130b861ebda62aa586d3c3050e62f3a961c6c552c2f0a1c5c30f332e6c98eb2eb058d86a7582f08ead3aca8e2f08e7830bbc2871d1e317aa7523b0d4ea4661183a75a91836119f715258471c7461d1e764cd9ab96baa99846363d2ad5ae74615c261307363a9ced2d54cc230db227f698871a6c78e3628d8b96241acdbc5d613c38bac278717584b0b72c5c913b76b4c584b0e2c2a9e16e5cb3c28f0612787899ca70ab6f9629e12ce8f2a1c1a1633a63616e1c3372c5c9ba2468c2b3628e95523508542454991280101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p97 : b97.all test = true := by decide +kernel
def b98 : List Entry := [(1,536871070,25,0x102448913e7d6acc0a12b931851387e98c2709a29a4ce1385a14385971e3eb830e3cc289c2b870fab569d8ae55cac2d0b2c1c72b9572b0d72aea61cab957c25971e587073b3e68dd8c65653c2ecd9ab4f0f658ca56134d0b2c1c709976048a5ba76ea652bed617c78b3ee345617c7960e387cbb02469893726d814232958a7e32b2561766cf9ab173195a670de6859d9f36c09145c78d2c383b1971136244aad0ab478db13ee76fb26616044a53ac60d8833e2cc0a117448f76662267cd4fb569f64c2b0b2918561c5930ac24cbb26143610cf8b3028c08923ddf0f9985f1e347ce5a5c7951a1cacdab1ea468b18284c89126f4bf3a30ac26fcb8c2b08f3d2ef52be658ac2b8316764cfae3c6d70f1c369d5a9962ca784b17c53c55bcc594f09e6e58b95274a9dee9e30ac2b871e767cb96764cd8b182a9daab52d658a6561ab96298b842a91aac78b6e7cf162f8a78ab62f26561c5ec58ccf27857061cac78b6e7cf372c5ca8a26e4d89707181470698126044c10a142857af3a728182ae4ca248e1fa6511c2686593388e15830e0e6c78fb60c597512470b62c5e6cd976252c1c7339523f0ce6c19b1e2d9d529f8473b3e68dd8a6564bc2ecd9ab4f0f554ca96134d0b2c1c7058f502864a962af4caca585d9b3e6ac5ca65699c37960e767cda81431b1e34d0e16a65c42c6b50ad4b95b15e5f6fb2a617478576a62167cd577d9512c369f6544b0b2a24561a59512c22c7b2a243610cf87281828f77c32a61347ce5a6c7991a2cccdb32ec4a93b52edccb8f8f0e9d654e358473e3c70fd7edf694c331f0e3c7ebbee34a617c78f9c6459997d6d505c2c8b332e15895263d48d5030d3936a45a81424a12232e850952e6d1bdd2878b84f3b3eccb93bdd2890b84f4c91c2e16c79b062d7bac4f1709e767c9b52e542def3ab29c27979f1a3c71424e489b9b326d4aa9505c252f554cc2e15c18f2f3e5428e1f4978a75aa5e48bc34bd8a999e2f0b60c589925e7cf2f1c3e850a34cb8a94b15e767db1e2cd4b852a51d9324e489b1a2dc1c5031c1a50294093080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p98 : b98.all test = true := by decide +kernel
def b99 : List Entry := [(1,536871198,30,0x142850614480c2e8d3c3861b16284a850a5498511030cba542c0c22dc8932e853a37e30a01858996a5ca93354a9ba366a730a1406174685793280611d1e5607030876a17cc980309a6264a936c5db062d4a978a62f18500c2c4cb52e5499aa54dd1b35e2860187c9940308ef18c5e64c0184d3132549b62ed831618f0e182952854af5921b14e48a180c22adaf16fcd8f0e19f0e3ec2488186dcecd2180c219f8f7c38f99cd2c46cbbc1870c15512440c35ebca90e061b6bc5bf363e54b10d0ed429f6a5ca94a0a2488186dbe3e714491030d7af2a8901843b50af871f6a5cad7db3480c25df1f3865d0a746ca3a306a830922061aef8f9c612440c36edd2c2406116e44be1c7dc9b336f4cd20309b7c7ce157468c360cd8bb6285afd7af6e858b766a949030ab14bc68916d429c28e8c1a6264a87b742dd4af569985030a70cbc6850ee449c6254c986c505b234587d4a152b3090c0617c3831c6264c15b0c2890184c28922061b4a2450185f0e1465e1839630612030986264a94a1625cbafda84818578d0e3df0e13da9885ba1466c313255f1c28e8c1aa1523c7b7bb02818578d163df0e0bbb1883b60cc4c957c70c3628c8d163eccdb32e4c911a74e94f9f2e7d50364e1ff8aa0c2646897c7038e9dfd500d84359a3fd502187faa05f0ff54b0610ed42947c70a891cecc8b7429d18353e7c79f340b8b87fd26830951a15f1c16f8d0eab3e77f340561746850b0b568ff340861fe681bc3fd3341845b91261f1c3215f1a1cdca876c19b142d4acd70364e113ff1021878817530ffc630612a53fe311c336558976645ba14e8c1aab3c0b8b842ffa40f61ff4ca0c26bfd268308eff4c470ad54e15b950ed833628587bf3e6cbd6ad52acf00c2e14e1c29c9f8cf00d847cfc6a806c22d70a5c3c7373edc3950c5ec630329e1c60794c2ecfdac6078ac2ec58a767ca9b33940a278728144f0ff940a61767cde58c0a61325f2c604f0d9cb1809c2ec589767cdf19630613254d57b55ad409943611419f0e7664dbe347ed5afe078ac33ffb2683087fec817c3fd93418438d5c1877f03c5615c3878a7e7cdf19409e1ff8ca0c2ecf9be32c60c264d177831a1538c0c14ab567e53c02e11f3f29a01708eca7805c23c6b60cdc3856e7cbe99630612b632c604f09968718186c5da15297328103308cc93c53b28133308c7429b066e54bb832e8d98c93c53b28133308c7429b067664db42ad8bb03051f0e7c7df1c34589dca96318154b0e3032961cf1812c26cbe2ae2acf2a60d8570e0c17181e670b73eccd972666cf18c0ce132e8db22668ad8aba6302b84ab62e659136468b0cab46af1032961e33812c26c2992fa40aa586ce99c096137a6302584c972b56cf18c0ce132ccd97b3a6302b8599737c698c184c952765d1ba7c338adf1540ce174285892ef8fba36659133555b17a7a2b8abe9340ae16c1838536f8fb62e559136468b1c60618142572a56a558c1b14b0183611b2c060d843ae1c19a856264d17624cad8b568c2b1530185611b4c0615845ae1c29c896254db126667d7d3280cc257fca0330971ef8fcf9f4f2aa0330ba146f29a0330b60c5c587abfe501984be52c06612ab44ad0a3df1f1af8764662ab940999867bb166d68f0b667b70eb47896c1999b2ef8f8d7c39899625499a2c32b56a56ffe338309b7c7f85f17102e3617c393850ef8fb12a64d5ae32806c2f873e3e6999b6265895265c35ab53f4ae02b08f7c7cdda9fa53015846ab12ac7be3e6c5be1c2ad5ad1bc5a40d9585f0e562458a7c7cdb132c49957c68b1c60618146048890)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p99 : b99.all test = true := by decide +kernel
def b100 : List Entry := [(1,536872990,24,0x102b56ad20a1b13a342aa18362f1e306c323c3091b0897065d1b7428d0d2af0e0cab3db9fa54dd1b34dc98d2a9c7a70a1e42e14b862e1e3831e2f4e9d1bdfe8db184f68de238dc3959120c2b152d985611b7971e1c2863912e0e19b546e5e8f32c50b842b70eb832e1e386383865b9514fcf1fa3734c9b330e9954de174287370edcf8c7070ab832e8f1a365ed26562c964cac332c995857063c38555cb1553c254dd59f94e78b847b73f6b24ca170ded32285c270d8a952242d123074f9cf285c23f298a1708e14d831e6e7c6856e1db952f9278ae64b26661c96c57d70f0c39d9f18e8f1bab90b8ae487428f5990e851b5a2568f18dcf8d0adc3b72a5dc1c7064d132cc0a3024c08909d3a757af5e64d9cf185c215c1a7064e59a12a668d85a8528f3090d86ca521b09cc29486c251d1a244691b1191a55f9b267ff9cf1b0bf3f38d882979b4ca68d846a70a9cb87a0d8a3624d8b960c3cf4d9b5ebd7b56a8b32249d9936f8f1f265a850d6a9c5c25096b54e2e12338b88317a56ad7f51e2e136f8f9e2d5ea9d217097bd65490b84e5491e2e1a952890b84a372ef8e3f367d7063c4ed3691e2e1a95485c332470b85b06299d490b8489fa154c70b85b0628cc8933754c78b857067c7db143d54e90b85b932e58915ad5aa994170d7a133ca2585e1c24d48932abcf9e289cbdbb755331d86aa664f0d33329e1aa9985c2c4a916c509383878c93a554cb1d8687fe5536128f8e1e2754cda58685eb2a98ec271b1e28cc893246d79f4e5cb270c1c785b2aa58c365549b86dd9552de136bcfaf0e3ce595526e1bd6554bd86caa99b096fecaa9c25d7063cbcfaf0e3dc1c32366cda85c5728d0b2e8d926a5c9b52252cd77c59a9722e8dbe3e78ad6ace8f124e5ea9b1164e1838f0b65549b86bdcbf439b2aa70917448d947c78b50b2aa54c367fb2aa709b2a52caa9470d0aa9511c2d4ab336519922644baf3ebc38f1ae0e38326872814a04a81880808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p100 : b100.all test = true := by decide +kernel
def b101 : List Entry := [(1,536879134,19,0x409122458b18b299985891766ccb22468a271626144e16244cdab563164c2b0b0226491e566c5d6ad7b2693330bb367da156044b94ad5b2b8c1b0867c7dd1b2ef0a1ed3270cc2d0a3e3c599123472d566051916255a3cf6e7cbe53620e59912542cd2e0cb87ae3c38609155ab56a922a8c2e20b553850eb870a7831c19392b178a1b0b73f88d88c8a90b862e1439b872b532c531b0b70edcfb832e8d957070d063c5eae58aa9e12b56d5bcb14c5c264f5eb5a6450b867c8ca6585c2b830c56245e994e2e11e3853832727ff94c2e16c19f1c1df8b8879e36dcf856e1db952f9278ace44e2ab90b882b70e2c4b73edca9791913884bb16e853a3c6dc1c7064d1660518126044c10a142858b562bdaa59512c2a04a818f870a3e70f312a66c57aefa98af2f1c3e5cb9ddeca0d84328182578e1ee851eed4c42c39f335ebd67da506c2fb8a0d8540c15f5efa984706ad2bea0d853855e2c32f1c3c3be3c7ce58b33adceaf65528f86caa51b0866a1438f16f8f9eb2a71ac2f8f0e503140a12718992a6ad363cc8d1628ccdb32e488ce9d3a559b54a458d85b162447fa5e1b0d06c51b122dfd2f0d85b162eecf9bb54a458d85b1624ecd99172eaa532f0d0f2aa4bc2508b8322dd1b7071d12341879eb57ae5abd2e8d93307616c197872acc8bb323dd8b3e6db172858952a16a879cd8c6172648be3e6db17285aa796289612942a5b7c7d99b6264a916c5db142c48f4ba12ef739595612cecf8f22e0cba24e8f1bb2aa4bc2ecd8b356adbe3e7ad50a37a5d6955486c33a430b842865e1c7bb167d9976858a946644950a0cc9117850f1b7065c1a383940c502540a3080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p101 : b101.all test = true := by decide +kernel
def b102 : List Entry := [(1,536887326,17,0x102850b162d5bb56eca594b0a8182d409147cf66a248e1af5e6daae548ac229f9e1f2a5886b50a1dd8b3ee4495cd2c45cd9c3362c5aaf6ac6544b0a818a048a3e78e312a6599b665c9d7af5e57d21f0dbaa5652c33540c1554aa2586caa54b09c503140a126578b1f9ca92385d99367ebdf2a43e15e3cf8d6a14395cd4491c2d4a97b15ebbea62b9dbeca985409183e5cbaa6507c3b54a0d8435b5282e10aa06291a3c4ba147bb5310b0e7ccd7af33ea0f87e7d41b086adf3ea0d8432f163c3be3c7ce59b16fea9f6b0be3c7e6c7a86c41aa95c6b0d534a3e1b2a946c218f2f3e1c7b50aa46a8182d40a38258992accdb32e4cd478facc88b86d3336c8d136a5428fb162d673248e1664cd996854e4c8e2aff4cfa385d9b3e66c5c9a5307c334b886a81231a8532d0e15644cd076c19b1e6c5cb14252ed549225e1b73697cd2f08db536a44b170d49162e1dea2c5c259a942a14f2f0ebc68f3eccb93242e4cbb1b611c34295af39b18c278b1426db092385993254a85a7878a13b1b491c2cc992383c6cd9bcd488b868549222e1664c93528d4b95a5cd5325849553368e1e6a996c3ff354d84f1399b491c2cc9922c9c3272ebcf870a3f9b2aa708d166e5c997439b2a530f36548e1e72b2ac24cb3a3c51c1c744878d375178a6d42e2a942e3a3c48b352ed4a15b77e8795265e128e891e269cbaf3e1c2d95525e11a3e852a91c5cd489786bcd6a1578d0e3dd9f6a5caba3c58a3b26e891b707059a9736d5a9b55291786aa4b170b12a4c29e707090fb2aa4bc2345b936e0d19503140a5024c089122458b4e4d99b15addbad5973091b0c5ba40d080458000e35a146e4612361caf946c2353850e1958f6254b9316f8fba367bed32730be3c58e53a95adcfadc2e60d84307563d48d16f8f9e396fec9a2b0be3c7ee4f98cc4d8307563df1f3dc6991984e291a2cb176255893726cc9a182981460484b03080410)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p102 : b102.all test = true := by decide +kernel
def b103 : List Entry := [(1,570425374,24,0x40ad5ab4f9f3e9f78a63612635f9b167e9e33a636127f8d88dbf3f38d8828fab8caa8d84aa70a9c78790b862e14b878e0c78bd3a72ad48951e4306122e15a34485172aac860c245c2b46890adca8b0eb878c7c71b063c39b2b14f9f337893060e37fadb2b08f1d3eacf6cd285c2d9448b844b6b142e15c1860d0a39f8f6e1db957e78fc8bd7aace9ca185c219b870a7f4c5b2b0b73e54e74c185617871b063d1db5d6170b0b182e1d26585c270fe332c2e12b4ccc2d8561c1a1666d85b0e9336b6138dcfb72a1d7065c7870c562558f162ae489d95a613847cffb2309c27edacc2708fcaa309c22c74eab9632ab84a8e5a1568f1a25d0a18e0e3a3c68d97ab567e58ce2e11edcfe42e2356b2c53170ff9622e1367a7cf9196298b8559b13962c0b8561c182c7658ce2e11e29b9f9f96298b867bb166df1e1d96338b847b838dcf9a1a15b872f962aa785b97cb1c468a932cc08b028c09109d3a757af5e5f74963611655f9b267e5d339636117f8d88dbf3f38d882979b4ca68d846a70a9cb87a0d8a3624d8b960c787cb974ad50a51e830a222e16a54885274a6d0614445c2d4a910a4d78d0ed8b947c717063c59b4b157af337893060e57fcdb4b0972d5e6d76d5485c2da488b848b691c2e16c18a150a59f975e1d78d7e78fd0bd7a6d891c2e19d2185c2197870a7eca5b4b0af3e34e74c2896178717063d1db3ce170b0a1c2e1b26385c270fe331c2e12b65331d8468599b60ec364cd9d84e2f3ebc6876c19b1e2c51991665c992b942b6b5288e12f536a2387ea944709fcea511c25f2a94470932d5a6d54ca6e11a59a856a5ca917448a3838e8f1a363e6cdaf55338b84baf3f50b88d5aaa92c5c3fd548b84d9eaa9485c355290b86aa55170d54962e1666c8d54b02e16870a132d55338b84b925e7ebd54962e1aeec99b7c78b554ce2e12ee0e2f3e68a855e1c7d549a5e15e3eaa711a1a2c72812a06281480808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p103 : b103.all test = true := by decide +kernel
def b104 : List Entry := [(1,603979806,16,0x1224489f3e7d5aac0a11ab469caa18561e2b94ac271f9e36c09192952b4a8944e1ad74a50d843197e6cf30247181422dc9b72c5cfca5622ab42871b5985138568d1f627cfedf30ac3dbe61587b78c2b09e6e58bf6662261cf999f3ecbe6144e170c289c289851385b953cdcb17c8c289c24d81260508f7c18561321cf9cb362dd37dc44ac35ae44a1b0863da6489584b4afb85618d74a50d843370e79b962a5cfd5ad5b2b8a1b0863c5f4c932b0cf6e7db872e5989526c092d0ac0a1c22a4c8d566d58f173e62891f0cfad59812287cbcc4e29ff4c51384f992c1ee588f34a50f843ad0ac089928b0e0dbf5a3ccfe20e5ab566048a5cb1f7733f84c94d267dcc2d0a2c1a71b872c5cfab362d7065c7970f1c28609ad5ab539f33c78c1b08cfde6c6c2e0cbc18703c85c2970c1d3bcb8d853875c387bf3e6ea48ab94e30b853870a25c197830e658bc3616e7f11b11990b852e18dcfae1e39b872a4c31e2f4e9d191564499f3db9f0eb47e532c5615c1971e5a3c70d9f3e658c170a60c1d71e1d952615872a665b0ae0cb8f0e1aac7bb3e2c50518e0e3912674c9b630c891962d95867cfd32c69c23571e1cac78b1431c8932dc3b73fa378a7fda64de17c7877fa64de11e2db876e7dc193854d97ab962aa784ad5c85c53e7c89192658b866616170ae0cecc9b5c7852c383245fc984c5c2f8e1e566c52932b4609163a42d18b448f6e7c6856e1db952e4cb3024c0a302261008),(1,805306398,16,0x4891227cf9f62d5a79930ac3a3261584b3028c08923c66cd37da309c35913091b0866e54f372c5fbc8c27093605181223df0f9987be19330d6adc5c60d8431e605181222dcab72c5fb33113326839f566c5d66144e1562c7cf94c289c33e57cc2b0da95930ac2c08923d5ca61584d9f94ac454c879f3e530a1f0ca6144e1e2530ac266b94c2b09b6e4db962e7e7ca6143e16e5cf950e6ac59b74df691330d6b91306c218f699226612d2bed198635d2983610cdc39e6e58a973f56b56cae306c218f17d324ccc33db9f6e1cb9662549b028c0911566cd29322d6855a3c6dab16ab695cc5612cc0a3022ac59b324a7d6acc0a12fa6309c2583c7ad5981425f4d28f84b075a146aa16697065c7970f1c30509ad5ab52ab3bc30b8642e18b850e4e1c2e98bc36190b862e1439b872a4e9c89192660d8570e18249ba36e0cba146831e2f56ad1a7224499f3db9f0eb47e932c5615c1971e5a3c70d9f3e658c170a60c1d71e1da52615874a665b0ae0cb8f0e1aac7bb3e2c60a7224db834667e994e2e11edcfcf9fa6498b874c98170bb326c58ed329c5c23db9f1adc3e42e2d324c5c3239d32170897429d1e36dcf8d7065b87344c297a7962aa7849d3d1bc53e7c891336c2d857065c7860ae746d8c22468eff46d8c23c5c891a62d95867cfc69996c2b830d5c7872b1e2c60a7224cc891ce991987ee74cb08e1825d0a7479c1934dc3b73e6db932e54b3028c09302261008)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p104 : b104.all test = true := by decide +kernel
def b105 : List Entry := [(1,2684354590,9,0x102448b162d5ab78bcc958591626c08923d598513867d5b4c093c3c5252b1155a143b92236b2b10f3670cd8b562d4f79930ac3a3261584b076050f1c604492b36a4699563c5cf3cc289c23e7d5ab2ae5138656572b0d72ae5613667294a270e58ca561324e8e52b2561cab94ac26ccb72658bb02452ad4ad5ae94a1b0863c72544a270e5298561d3294ac271c9b32dc9962ec0a302446cd72944e1378cac95871ae52b09bc65c44ccdb95b289c26d893604989922556850eb478db13e9dc6051d1e2572a53ef298cc2d83172cc4a9e605181223d9988987333ecd371a309c35ae3091b0863da6461384b17ef2309c24d81460488f7c32661a7df0b99878d32330962ec4ab028c0911e3164cc2c4893321ce59b14dc697470c65c6c41af957470873d938d2385f1e2da4ae358635d2ae3610da5f28f86fba51b0860e7b295c6b0be3c58a97ad56b7795c3610c5cf69938d617c78b312a4d6856050e3024454991aacdab1e2cd58b55bed2673096605092c1a727d6acc0a12fb2989c2c89160f72b475a17ecaf9b0872cc091458706aa16697065c7970f1c30556ad5a95490f2e50d86aa70a1d70e14f061c958bc50d845485c3170a1cdc3952752478f183615c3863a1455c1c3418f17956ad4a91e7333185706563c63e3838f1b176eb6ca2709ba7572c554f095b55724c9170cebe64c5c239b065a30685563db873cdca9726acd8b154e8d391ce991987ee74cb08e6e1c63a3ce0e172ae851bc93c55721715c90e851e5a306856e1db952f2bee722708e762dd0a7478db8384cd16a76aad4b5572c53170856e1cf167070be29e2ad8bd8ab2e0c38f3838dcb172a289b936e0d1960518126044c10a142858b4e4d99b13a74ed92446c3b2888d84f1b15929e3611bded50d845b50a549ec3622e3e76c922361d8f246c3b5928d84693a92446c3ded50d849a91a2d3854e5c7870ce8db62c7beb2a730be3c38e4b993a771b1e3610cd8b1e3972a512470d4a247e1aa5512c2d42876a5cab62c7aca9c6b0be3c73ba9a530d7eea994c2b83073dc5952984e332ec4ab22c4c70f5235c9b522cc9a28488a818a05283080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p105 : b105.all test = true := by decide +kernel
def b106 : List Entry := [(1,536871322,20,0x102850a54ab6ac288e1adab4a238510a0c71a952fe30a2387c6144f0b52e55d0a7870f56bd2eb220c2bb5310b3e5e5d54a85e116e851e7225c1c6254cd6665dd1e7264d93354ad5ab7e4cc2785b17441950e162ad78c289e16c5d8951465e1c3d7b7614470eec622a7fce66630b60c7b963109b5330b238510614d0abc3c719977264d939d3a75ea6c2279985c99762cdf9be466126d8b9f1f3af4be5844cc2e4cbb266d6896c5d78b3e3c68c0d54cd0586a9980b0b9326ea9b10b4c1874e9de4c79987c98f330f934a6615a156891a7c7aa16e8d8c441950e154edce6c1be4710e3e5e7736548e11ce851b7832fe4fa68e13fae532385b066e7cbcecaca91c239d0a767d99736f06137065a15393bc98c0b08c6c19f0e7429e1c3c68b18233a74eb142c286627943ccc3e4aa1985a853ed4b953245913746cd786623162858f1444cc3e4aa19856852a648b226e8d9a79850cc2e8d181af0e0c1e7ad5eb57ac99f3b0d9324761664cbd87621b59f971e7cdbc1870c58b56286764c961664c89936f061cf26614c2f0e183d2edd6976e65d4270ccd324e1aa6509c2e0e182b9d53138489912bc6977c78f8fad41d18997511c2d4a912ee8f1b644eb4cb9c5e1a97c554cd2f868d532ea617070c986a44a8f99f38bc2bc79f2f42a994470d4a62aef8fb52e54c917c71d183d5b3aa65f0bb3e5dd1e36c898b343a7363d6ad5e998c54667d83b0ef330761de660cc23178d1ee44bb1655c91327e8e784c8e122d0a9c6c5d9133661b1e6468716441910a240a142a54af56e1a4c6c379d9f37c0d88c976854e59c594c6c265d1b3c4e956b9c58e0d84e2e18b87aa165c9ae3c38d53b56716994f099bd7170c1cecfbb326cd363cd0e136c5da152c1981860445302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p106 : b106.all test = true := by decide +kernel
def b107 : List Entry := [(1,536879386,24,0x40a142952a75f99910b087373aa9910b08e6c78bd3d54442c2e0e17726ccd3e58442c2e4c9b6871a972b6e74bb74beb1987ca4f330b70e5cf8f7224638386550b746dd1e54385579d1ebcafb4661f253ccc2ec59b3e3da8518d0e154c1db176c7930e442831a2cc298ab78c288e13dab0a2384b9a6144d1c3cb0a2384deac288e12f930a2384d169d3910a0cf0f56adad8a2384b868fad932384bd82e20b64d883a60c59e1e1cf061c972e95ba5f593c2c2899585e1c5c38f372e7cb56747a7654a866118e8f16707150e343d106156a95af29614c2f0e1e54391062c2bbaa92f0aa14685b912e4d998f1e95795f693c2c2898d85e1c5c38f3b367cd5a6c7a7652b066118d8f1a687130e2c3d10a0d5a956f25614c2f0e1e4c3910a341b79a51f0a60c583b50ad4bb13254994233a754953a85460cc549989c8932d8b95644c88f165bc33114787061ead7ac3b15ead69f9b2ebc39f1ef061c2952854ad6f3b311b7c7d9932e548bc1873cb18530f8c2866118f0e143d1ebda8f5e6595170ccdb02e1a66605c2e44b43864a6732c2e16a508950abc59b7c78f8fa16b3998470b9326c8b628d8f17644ed5f99bc54ccdad868d3336c616870a947225c9132bc58f99f387c2bc79f3742a4ac2a3e1998c56df1f726cc852a45f1c6c50f50b59cd88d916c51b1e2ec89872c3a756976eb5b9752ea1386a954270b50a55c9112e0e195e1cb9f644c7ba375af3ea1c5e15e3cfd95627830e17644dd1b165073a3cc8b1a4429106240a142a559d1e354aad5bd39430b86c1712e1838e373ed8f056e1cbe98aa9e16e5ca93a75715954f095bd6d50b1cdcfb72a5c9ba36e8f3838e0c9a2cc0a3022283302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p107 : b107.all test = true := by decide +kernel
def b108 : List Entry := [(1,536887578,20,0x40a142952af1da852b163ccc288e1fb5991c27078d6c7b5994470b838e4d99d66445c215a952f4e64714d2a23e16a14ab9326e64716b3288e17071c9b33acd882b52a5c3d7af4f9a98470b9326cfb50ad0e154c1db176c7910a0c68b30a62adab0a2384bf8c288e13c6ad72c288e137e30a2384f64c288e1345ab6b6288e12f6309a3879b184709bfb2b11c26a2b70fad888b842972cf0f56d6c511c25ec613470f36308e137f6562384d6b64c8e16c1b5b31052e59e1e1af061cb54ad79330a617870f220c58556bd5b5a9a530a21418f9797529885ba147afe4fa89e13fae532985b066e7cbf99289e16c5cf167070d3912e4d99ad4ab79530a617870f22146835abd6b79985b0a20c28f9b8f331883b60c7afe4fb09e13fce553185d0a767cdf99309e1746cf1a6870b350ad4bb132549982362d50b16ac512470cd6a14aed9d89612ee44b3266cc91a162d676529617225993366488d7830f1cbde3cc2984f5ead6a8cd6a14ae785896122fc7b3266cb9fbd5ad518ed42b70e573b31117e3d993365cf8d7831e1e38625db976e853a352879386caa5530ad1835a856e1ca977071d1e315aa694470b52a5ebd53288e19a5507c2d42950efcbbe3879c98227c7991342b675288e16a54bba3c45d1836c89d1a7428de8f4b2a1784202c00061ed22817189a8cc43178d1ed42b70e7dd1e7070c982e56be75288e12f5ea9a51f0b50a1da972a468548e2ace8f352e55d9922e8c1b644c59ab55e3d1a75e3ccc1e2e1b29998c2b460d72247bb167cd996a442b438559136c5ed5e998c54667d81f0cac2a3e1008b00018b7480a5c61663310c5e347b912ec5957244c9fa39e1323848b42a70db226d8b8730d8f32345910a4418902850a952ae98d8ab3a3c6f11b1192b167d9653286c265d9b3f6716531b099766c5ce994361ae7286c26ecceca636132acd8b1e3759c617085b366b2891b089762cde236232d42952f5ace2ca636132e8d9ebdc3498d86cd651236112eccbb166ce59c594c6c265d1b3cdcfa71e9c2b72a5c393356a9d9c5a653c266bd5be9c7850eecfbb326c9b62e69b1e6871a152cc0c3022283302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p108 : b108.all test = true := by decide +kernel
def b109 : List Entry := [(1,536936730,30,0x46850a34f9c6143818463e387edf5594061376eaee50a0615e342be39b9588a937e6cf8f6c52aaa50e0612b38c287030d250e0615a252951a302dbb749438186928503085d29280c254cab12bc693566d79f1ed8a0b0ed8bba34485169f3e7c7af5df2c6030be50c061edf180c26853b364ca85950b62c6030923549228603092a549630186cf688c0612225d18ec6c465b9526e891a14fcd971a2cfd7af5e942b93180c228d4a48a180c22a559ec9180c225d18ec6c46578d16e851a24549bf367ff9c6030bf3e5c7df9f5e53c50c06114ecd13166e54294f96301845ba3648d5248a180c24a93e98c06126e8dba246851f9f3e5786030c2da5180c248d3c50c061957180c26963018654c6030ca88c061222789460309974609ba24e8d9a142e7d2952180c249b9316546d2d92180c249b937e6db953e9c297af5e5786030c2ba5180c228d3c90c06194f180c329630186524603089e25180c265d1816e853a3668913952943018452f1634acab8a180c22978b7e6d78d3e9c2a72e3c3c2a56ed3099406130f8e1f9f756501847cfab3eaee894061766488d0af8e6e5622a1df8f3e6eaaa9940612b6aa9430a061befa650184fa71e1c2e89940612a608cf9e6943818694ca030d289406122174a4a0309576655891a1d58f767cd8b274efe57260611e4dd1b7c7df1c34d8a362e29b122c1a1428d5eb2890e06128f8e1fb7d6690184ddb9b7a428185b950af8e5e9621a2df9b3e5e6a468e0611b5a69448e061befa438184fab362c4d890e0611a502dbb737148503085bec480c234cb322dca8b666db9f2e4c3c7bfd4c38184d876c5df1f7c70b2e18e8d125c3c542956ed3091606130f8e1fafb6690184bd79b7a4281866de91206176644950af8e5e9621a1df973e6e6a46960611b6a69630a061befa458184fa72e1c2d89160611a604d7aeaa4381866e29120611216fb120308d76659912a1d997767cd93172efed5160612e2dd1b7c7df1c34b86362c4970f5c2830e8d3ab4eade40a1985e1c2830ba2242ab4eade40a1985e1c283110a256eddb98f198865a9dfc0f1984612fe981ec2ac4a22428e196e549af1a2e75bff2802c2c8913fea80cc2bc68b196eb7f940a6128dca93444950b1469385fdec52a77f03c66118bc68bae078ac2ac58a393ab3ca181617870a0c7449d0a349c29b7e7cb8f0f3a74ab569e60c0b0bc3861589b4f3060585e1c30d8a2b125df9f376ebc7b60305c214aaf1af8e2f0e7ebff3406615e343bf3e6db14644db17242f280c0b0be38c891a183e7479f3e7c780c2c5c2b44b628dca857c706b7262df9b3e5e680c1f0cd2c03e11b34060f86680a1f0d33403e116b44a52a342cf9f6ffa66830ab126db931a2db9f2e1c647af5e04cf2b0e58c09e1b6c4c91175c07958558b36549d3b5940c2784c3e384df9b3e16ddbb7fe54c18558932d8a372a4c5d701e561562cdbf3e5edd3ca6813c24c5d7340561562cdd39a04cac24d78b7e6cfdb6e4eb9a02b0ab166db9f2e1c7db7c7e7dbe32813c3ff194184bbe38e8c191ef8f93542dd1b348890a2d6a552b4f318a77f03cc611ef061c30eccbb3e4c59b9d3ea80c1b0cfaa02c6c2ecd9f1a2eb790286617870a4f97540617845bf36f8e1f9f54b01787faa58309b172ea9602f08b7e6cfcfaa580bc3fd52c184db7262db9f2a353852e1c657a794098d849bf367ff9e01b0bf3e5eb57a7940a27849af16fcdbe387ebe52c09e1ff2960c26c9d3ca5813c24d78b7e6cfd7ca5813c3fe52c184d935e2d79f1a54a270a9cb871e6ad4ab53ebd3d20611c244abb32f8e3b267ebd7ff4ca0c2549bf3e3cc0b375df1f9f5f4ca04f0ffa6506136547be3ef8e1334d8a260ed8b96444910a0d5a95aad69e6140b0bc3860a33235ad3cc281617870c14664570c1efcf9b265e3c79f3e05d22f0d54c05e1b6a4c8927540ba58599336345cbb5540c1784c3e382df9b3e14bd69a0507c334b00f84a94ad340a0f8668121f0e33403e126d48a51a54a059754d017845e7340961664cdcbaa680bc22df9b3e5c3d7af1ebd69702848b844942a15f1c5e349af16fcd9fb7540ba586dff8d50616644caf1a4c5e702e961664cdbf3e5edcd036961affe3341859912a4e681b4b0b3265cdaf3ebc6af161d70c1e4a5d6fea802c25dd12376f2aa00b0b2244ffaa00b0ba246d70c1ef8fbe397ea2f14faa05cbc35405858591226a4c8daa680bc21c497adfd500584bba246ebff540161fea817c2c89925e3570cfeac46cbaf0e3df1f7c7059aad4ab5b9f1ec814170851adcabe38dc39f9f3ffb268308d0efcf9b28b86132ea85ae1e8892a342a3cfaa6802c2a850b6c51b122f5f29a00b0b2244ff9a00b0b6245d70c5c287be3ef8e5f987c53e681b1f0cd00e16164489a52a36a9a01f08b9f64d00f8570c1a8892a162829bb7fcd00587f9a06f0aa1629b956c50db726d8917b7fcd00587f9a06f0b2264978d5c33f9b11736bc5ae143df1f7c703be345ad52b55e7cbb20609c2246bb32f8e3b167e7cffecaa0c2345bf3e5cc13373df1faf3ecaa02f0ff6550613634bbe3ef8e0b34b86260eb87a224885262c18702)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p109 : b109.all test = true := by decide +kernel
def b110 : List Entry := [(1,537395482,28,0x40850a956ad3ee9d71b08f7c7cbd69f66ccf957446c3c6928d84aa70a348899fdf128d846a70a65d1b169c7be3e5c3ae1c79c183556acfb27705c2b860e9c5c43f49c6170d93b82e1583076938c2e15c3878d4e1c2b63c5ed57ab3ed4fa5b44ac3c6949584cab1234d8b4e3c2877c7db175c38f71a64e617c78d303046cd9c6b409c2ac59b136b42b1698b6561c5654ac2dcb9f56245e98d8e615c3071bd3154ac2d8bbc18b871e7068c698e2336ad365629fbe8d95843ab1e2df1f36d8bae1c7b8d32730be3c6989960608952d4acd6b35b6b9386b2891b0fdc564e11c7eb2710fadb5c9c359448d87ee2b2708e3f5b6b9385f9f1e3558b125dd1e375b81b1718ae361c5a646c2ecd9f4e143f18d8e615c30717e31646c2e8dbc18b871e32d0ab022698186858a0a0d56ac6ad1a158e242e1b1c5d2c2f8fa71e3570c14f8d0e3c1e75c6170a70e1a14ed2c705c36398868eb51a7271e1e7fda382e13eb87e93382e10eb068e36305363cc8d360c58b85b3674c5c4b0c2eb4c52c22a54ac6c712c2b860e17a63125845063dc698b985d1e346c4d9b369c6ca270ab162a156d944e1562c5360c7849b6468b71a62961e31c46b4c7116325581160618142442850a14ab4eb2a511c359a972ae0c8e442831ab53ac9984708e441854ecac991c23a72214987063569c9b7068cb42a59e1e22f06182942854ad5a74db7fd9525845ffd58961363df1f95238dc364aba58579f1f64b8838d1cf06350ae8d1e2e5675ae66611c2e4c9bb5cccc2385c99361c74e7831f0e3cc8d16226285ab16a74daffd9325843ffb589612e3df1fa5238dc3652da58579f1f6538858d1cf0639126cc9e9d5b5a94470b52a5eb6b5288e16a54b8b1d39e0c7c38f1a233a6cdad62870b85a952e242d6bd69f9b3f2eca8e27089746eca973b0af3ebc38b345c7d8762ad62e91d86ca973b09a5e7cbaf16bc38f1af060e7878c5a9d1ec98e170856855b1798ec56ac99b3b09b5e2d79f1ed0ab62e1de0c1c61b1e6468b1444291062480802)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p110 : b110.all test = true := by decide +kernel
def b111 : List Entry := [(1,538968346,20,0x40a142952ad7ab5ea9f694c354ed29847d4a62169839f666cba2143834e9d325b0a224e172644f953ca615e7c58d1e1a5f95281615c187d4a62163bc5310c7429d1b3d5ab4ea9a511c239e0c706599b2e885067878e13354ad78c288e1b5e30a2785b1714d83197870f72c288e1b5cb0b238510614f0f1c665dc99364e74e9d7bc511330f992866127e4aa19856855a257871a7dd1b542c78c1554ca058550a1d3a778a1e661f1444cc3be4a19849982e20a7db17bcfb4a1987c511330bb266d6895e2cfb62e353071e3110a4c38353b739b06f91c438f979dcd95238473a146de0c9d3910a0df656238474ecaca91c239d0a36f06137064e4ef14302c231d0a7c39b067870f1a2c44c4e9d6274650cc52a9896851a1c79af14c46061ebd5af54fa87619752ea13844af1abc38fcea50ec2fc79b3e5d913a94c42cd58614c52edd78ea0b882af1a4df975e1cf8ff2a614c22fce985309b33e2988618976d9137c7c7d4a6216e8dba3068f0e9d39e0c3d5ad5eb59a891d85f8f664cd9f316ea7d43b0fd52ea615e1c79fa19d4a23848ba306e854d288e12346a471117064c50ceac445d18362d913345ed58a16289238599322f8f9936f063c30f8d1e1c7275ab55e3c7998505c364c70b85e0c381578d5e2c79fbdbccc2984fcc762b266cec2bc5af3e3de0c381db17644cd981cd8f32345910a4418902850a952b35af4fbd678c6b27089381d70f1cecf97762dd1e37c62ca785d9b324cd5aa7962d2786f5c5c3073b3eecc9b26d8b9a6c79a1c2cc08b030283302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p111 : b111.all test = true := by decide +kernel
def b112 : List Entry := [(1,541065498,28,0x102ad5850a3696382e19f3fed1c1709f5c7951a16b878c1c2981825a4e30b84342851b4b1c170ac1838530304b49c6170861b0a151e3448ac3c6932584771a38ce17479d1b3466dd9e34c59c2645b336dcfb2344d38f14c0c124e183970b0a152b56b478a1b094362762cfd579b286c3be850d84fa71fa3c50d85d9f16143ae1c7999736c4c93b7669f1a2e8e1d1c691c2f8f1f2e245f1a388e17478dd9e34c89c3c6990d8550e16278d32730ba3cccbbb166c9d3e345c6c36f47dc6b0be3c7f471a1b0f1a2e3617c7cf2a1c2d38f4e14397afa66e2f84bbb3ee8f3912ec59b624cc9a141981860488c2854e953e34710c2e8f1be34c465c18345f4c53430d9c6b409c2ac58937a6299586ce89e2b6dcf97122f42b1636385615c3171e1da62aa7867e36383615c3171e1cdc397563dd9f562459b7068c698e2324c506d15c54ece8daa961d1c552c31f45521b0867e3cf1fd15489c294687e34715c2e8f3a14684f1a62ae1326c2d9b32b4cdc4b0e99b69617e7cf0b6d2289c2ac58ae34cdcc2e8f3a146849be34c52c3c6988d192f67457159855aa5138558b15a62a8d8436fa62ae10e242b32e6d91ad31c4649b0304a942856ecd3b7c68e3585f1e3e5c48bd1cc5c68e0d8570e18e8f1b0c28d3132c0c3126c09112b0a152b568a1b155793286c3ba650d84fa71e17f78a1b0b73e5c3d95625d99166de0c5c38f13a366cf19564e112ec59b274e9f0be29fc58e2f8570c4e147271e1dd9f7478bbb166f2c594f0bb364cc9a685581114198186048a10a14285bcd8491c26edd29225e172245b936663d78f3bed264b08e9cf063e1c7879f0b3a73c187ad699cc96137a5932585e0c3c383e6c248e1b79d291785c8916673612470b9326cb95b53addbaa998bc2e448b32f8f8e7830f33364edcea91c439d1e9da553238473a3c545ba36e0cb226688a21488318254285aa56a77364cc611c88339326c98a9d279b2a27089b7f7365584dfd6623e37eb2a3b0fd654d61fb9b2ac26d7871ff5588fd95621a2c74e441950e14e0c9a78788bc1862858b56a76764c9611cf063912cc99b3c66dd4a225e1a9a511c339e0c3d52388709175f399447087cd1c45cdcbb7c34a2385f1e3e278a944708be33511c26ccc79d39e0c3d54d28f847076a15a972ac899a233a3d931c2e10b61d886dab263cec3f5931d84fd954c761166ecaa63b09ab51ffb263b09799b60ec365331d84cad1214dd954c76134bcfaf16347cc762b536b98e2708999b48ec332870b877b263b09566449a72e14dd954c76134bcfaf1abc58f0ef0f0e7830c2214883122880802)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p112 : b112.all test = true := by decide +kernel
def b113 : List Entry := [(1,805306650,26,0x40850acd99fc595938570c1d593887f15944e1e2cac9c2b860e747b8aca270ae1c3c6ab1624dd2ad5acf05123619f3f8b0d1b0f171836119ace30b8428d3eac78b133f878b1b0cfe25786c2344a70a2d38f6e7c3ae1c7999b2ec4a93a75eaf1a2c8e1747828737c68d23878d334709bfb8d11c239b1e2f578d32170f1a64b61e34c93c2e8dbe3e7938f4c38385e34c9ac2d8f370eccd97274ebdfadb58ac2ac58f4c383fdc68b613ee8f1bb7c6998d87ee34cf08e36dcfb63cd42b70e5d8932a59814234e953ab3ae80b853870bc6988ab6285dd9f7478b3b166f8c594f0bb364e953aeecf9be3468ac37e76971b0a70e3c5fdc68d613fc6999585d8b767cdfdc68be1fb8c47d3071cd8f1762558142cc4991334ecd6d32593c3a6499386fab1e2db9f2fa658a784a967478493746dc19604581430185598546b59e34cc9c3c6998d878d33ab08e767c5892ee8f150ce851ba7c338aac68559d1e141d95c6170a70e182f1a62ce12a24bc2955b85f1554e143f1a678e12a5dd9f1ce8f3b1619d0a3665913604591660518182442850a14985110b0d3d54442c25dc9b334f96110b0b9326da972b5ebc7a7f72c2385c99762cd8f3ed42954c1db174c39b1e0c5ab57ad5d8513470cb7227b5310b32e8d9f4c38f070dab0a23865d54a85e116e4499d54c41599b2f1f25050b085ca6502c21ebce7da513c2ecd8f3e987363c98386d72502c2d83172d5ab576144c6c2f871f958513c21dd1b3c1b26130b0e4d309e16c793070d279ca56308de72609c225d8b3659a856a5d8992a4eb4e9d6edd35113ccc2d4ab70e5cfb912664984e21392879987bc943309f6255c89324dd1bb76fec983309f271f5a54330b52a5e99a53308732b42ba36b448d1ea858c2ce8f2a1c8830a2250c50ace8f18a35f5cd44709723428d39d6ea7d43b0cbfaa509c2bc6896a157871e7e3b2ba85e1a9750ec352ea19846095e3579f1f54d2a9843b50a2c73a3c5dd1b3262bd6af3a55111f0f12a83e132bc5ba363df0e3ee8c1e6a143b52e44a94644d916441910a2480802)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p113 : b113.all test = true := by decide +kernel
def b114 : List Entry := [(1,2684354842,20,0x40a142952ad5bcd540b0ba147ab3c3c7199b6a54bde9cf061c993a5b0a224e172644f753ca61163c6f8a6218e8df8f30a616265a972af0e1e9759d1e665cdd6aa75d4c2d4a975c787d45e2ef9a8bc226b7754ed612eb8f0feeac465d9b169838e4428313354ad72c2c161f39602c27b96160b0bc3c719977264dde9cf061c993a3b0a222e16a542ef33cc610e3c6f8c6219e3cc298589532d8bbc387a3c7b4d8f333615a952f6a66d85b0b932ccb9b5c787aa1730f8b7d661f085de6593c3bd732d84dae3c3d50bde6c455b970e3855a6c7910a0c4e74ef0cc53a9e499816126e8db62e3c68c7870f7d54c1617c7874e9c7998bc98f33087b7e64c19849f949e661a6694cc21ccad0ab448d787063a363d50b747950e153a71e662f2a3ccc22ebf992866127e4a79986aa653308b2ab44ad0a35e1c18d8b8f4c1db1e4c3910a0c68b18233a34e9de3ca1985e1c183c39eb57ab5acec48ec2cc99b2f5ad67624761664cd971f61d8ab5a6d748ec2cc99b2ebc5af0e3c6bc1870c58a162d58a248e1af9d932584395db3b12c25d99336648d0b16ac512470d7cec992c21cae76622ecc99b32446bc1873c798530bc3860f4bb72e851a6ba879386a9575308daa6954c21da852e55c1c7478c56697511c2d4a97af52ea2384bd7aa6509c2bc6876a5cabe3879c982224c8fad41d18a97511c2d4a912ee8f1b644eb54be2a147ba97530b83864c352256a98e2f0af1e1cbd0b15298abf754ca610ed4b953245f1c7460f56a0e8c67562225dd1e36c898b343a75a8f5ed5199b611c2463b6c1e2e1a666d8c236aa666308b72242b92264db438559131ed8bda998c547799b630d54ccc6116e44957244cd1cf0991c245a15386d9136c5c3981cd8f32345910a4418902850a952af5931b13a3678ade6974c6c3c2e50d85d8b37c0d88c9cd974c6c2e8d9eb379a1c7478de23623254bd6b38b298d84cba367af70d263619fc4a50d846bb166da6531b0bb3664e59c594c6c265d1b3c9c2a71edca970f5ae7dc58e6138b862e1ea85975c78713354ed59c5a653c266ce55a64e112ec5bb326cd363cd0e136c5da152cc0c3022283302480110)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p114 : b114.all test = true := by decide +kernel
def b115 : List Entry := [(1,536871324,24,0x40a1428d1a76edcaca40e152245b50a7cbd7bd7a6caaa40e1ad8170a0c147d89621af060e39d30a2585e1c3cec59fce5481c2d42977224d992b66dd1bde30a2584f5b7d84d2c2dcb9f7878e151626f5ebd6ac7d94b0d8ca45615e2c7d8fa4561b2b48ac23d085522c4d94b296152246bc182871f39e30a2585e1c3c668d7767ccdee98512c27af5edec612c2f060e3ef0f1cbcf30a2585e1c3cecfbb16e44992accb9b2746f54ca8961976ea7d44b0d4ba8961aa5512c2842a91a54b9f1e2595122f0a9122c7383866cd1976df553270b72e7c7ceaa52c6c32b0a0d8673c1870786bf54af9784fd52aa9e1aa5614c354d29d86caa51b0867830e175e7c78e172edcafaa9e16e5cf8f522c6a10a544de972ef54fa89e1aa650ec3b54a0d8435b528661185d085ef1a94c25548d3e3c4deeeac47c58e7070c937429d1b7478d4e9d7a73c1871d1a143e8d3998c57b79984b09f326da1c2b46adf99f653c27ef5fb263c5c364d886bc183dd8b38ecf9b4224299bdbcd88fb438549d3746d9133439b066c5db1e2c509499b3583315ebd429b0a226616a54bf79306612652a60c2f0ba14c89922c7ea60c2f0ba147b960f330bb3ee8f1b3542b30918361a92a460d858932ae8d9a0d7add5665d895279b091985993367edfd5185e17428fb226e8d9a2c49e147878e5ae6a60cc36aa6d84b0b3264979f386d71ead54c91786b332e4dd1b2554d88b2e0cbcfae3c6970a1c3078ba952855958491c39caba387ece54709f6c78d739ca8e136cc9972458e30a62bd7a5614370af1e7c7792b0a613c6af4cc62b5ccac2984db624187792b0a613d2b0a2387295853093e65614c26f095853092f25614c278d169d3a75929a3610c287bc3d61b8adf364a6e136bcfaf163de1e1cf061c296eddba6534bc2bc79f166a9672b0961254294be656d8c3cef2b184f8faa9958c22dd0a6871d1e6a5cb147448d1b624ca8da56e6db9b4b091986a52fa4661ce948cc25cb3c28f0f1c18bc71f1f4a58adca91a5e15e3cf961a2c954a55f05d44b0977478953d665d4c33a74ed6650cc23050f3faccba987ed665309f1cd83363c5ebcba5f50bc22e5d2fa85e116e850f3ed8bb63c48b147070d3126e4db12a65085422488183068d14c5c552d649922e1b4f2650b8661712e0c3958f142db9f3c59c1c2f56dd47071b963e5d68f522c693726dc1a3346b56ad6ffe5e1b09bc9e4c6c2e0e3a366ad72d92361ff9a86c22cde5526361746cd2e18b852e1e383373e78be992a9e16e5cb13a75b2c554f096ad6f1793170a91a2db9f7070f372c5c9b936e0d192a1581460484b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p115 : b115.all test = true := by decide +kernel
def b116 : List Entry := [(1,536879388,22,0x102850a146f53a37a67d84b0cac2a961a66612c2844af16147ef3309610e7cc9b1cd0e15a356dd2fb29e13f5ef5fa66614c364d89e0c383c707767cddfa5f653c27dd9b1684485337a6958570c7bd33ec2786c9983b0ef330661195ccc158452f166d089df1998c264f8f0b2b0a8f852850e39a1c2a4e9ba36c899a6c18c363cd8b942542852a75ebcafa23e1956447c33b99513308c0cbc70f7429d8b0e7dd1e366ad78c289e13d7ad72c2856114ec59ff39614c278ddab5cd8c15879b182b0f3652c611639e0c146de1e397e3cafa63e10f1f27d31b0fd93e9e11c1b295f4f0871e7f26144f0bc387abf394a3e1e7294fc3ce554b8473a143dd8b0eecfba3c6cd13a56999b271e74ed5850cc2f0e0c746c56b32e8e1fb5991c27f5ce64709bd7298fc3ae54cd845b73eccd931c3f59a5470b7261cd360cd8f17a54edcb974a8795875a665308e14d830f6e1cfc7d695d4c3deb4a984f8fa66954c21db0616e0e363c5dc9b34c4999a54ebc78f2b078d879aa56308e742830f762cfcbe656d8c3cef2b184f8faa9958c22dd0a0ed0e3a3c6cd3126d4bb13254c14ab5e7579d34a50f8452f167c7b63d30f8abaf3e3db1e1cd8307291e8578ec2a90d8657d51b0ba366adf39caae136bc58e1e7db1e30d8a06626684ac2a961b7bcafab84fba3ce8d9a3128f8a74a66218d0e0f6c7a69710e6c18a31321cad0b76f3a584b0db8f3b3a522b08a5e387b70e7ce312a2ccce975533178458e7428d360c61b1ea1ce6c2585c997468c363c6db142f56c5bc1f614c27eddbc297d8c22cf9c6c78c3234ccdb13251895665c992422508522060c1a7468d3b9fe880b85b9f3dc6880b84e39306ccb70ed0a152f6ad55d32553c255814307aad1b55f24c9170bb161dd9f6870f303064a6992a9e16850a9ba36994d0170e49922e1b4f2650b8729931708e563c5360c2dc1c30d8a1eb5fe480b85b143ce4c1b6e7ccb70edca97c93c591389d8b7664de42e26e1db952e689d1a3729dcd15305c3a4ca99843e932a6611c31b0636d8b9ea7c68e2b86bf1a4cae16c183be3e78df1a38ce1e34cdcc26db1e2e7191a6060c95605191324242dab56ac49289c42746d12b0c19edac50f86c71b2b0dcd9856118183b52e14abe3eac7ab122df0e3906beb9ae2e17e7cbd7b86158863e38fc7be1cec59fff5cc5c2dcf970e15c896254cd8d326cac33e0e99142e10a1d589563c5be3ec4ab32ef871c626498a367a9d7b9938b2384e3b32f8f1fb972bcfd32a8cc22ffd323308f0ee850c7c39f1f3da64e2d85f1e38c4c95376ee64e348e138f8f1fb972dcfe3298cc21ffe323308f16d830c7c39f1f3da64e3585f1e3866e679388e139fe792385f1f7c70f5cff8cf2c2ecf9ee34cf2c270c9bb96ffd33cb09b6e7cf71a64e617c78e313254bd5c85c56614c91708993913884bb16ecf9b0e16ce44e28b90b882b70e2c4b73eccd976265895266981860518122280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p116 : b116.all test = true := by decide +kernel
def b117 : List Entry := [(1,536887580,20,0x102850a3469d7977abcaaa40e14a1439c7e787a456214ec59f7224ddb8f7add2ca40e1522459c7e787a43620cdc39f8f9ae90385f9f1e90d883672a40e10ee449b6a14b992b56bd1bcf30a2584f576544d2c2ecd9f7878e251a844990e16cb0aa696142144e2aa6961c594d2c2844a50e14cde798512c27af56b18486c2f066ec243610e1ba6122b08a762cfbc3c72f758bc9613cecfbb16e449936568de798512c27af5ab1448ac2f0676a24561162b65121b0866e1cfbc3c70cdbbdb62f2584f196e7db876a14ab3365c9cb97468dba9f553c2dcb9f2a4e8d5bd15b873e5c9dea9f554c352891f85b876e4cbdb528661187cab838a46991e84289a34b29178548933668dfa9f553c27efd4c287e1ca4330e100008a03c6f06543620c71b871edcf9752350852a26aa592f0a9126498b7429d1b7478d478f468d799f653c2ecd9f32c8d13a366f49762cf9b277a67d9630ccc247e1762dd93367ccd3746d91335e5b3198463438946951e84485a32aa90f852852b568df99f653c27efccc287e1c4a33e01000080a3c6f064c5621471d8b1eecf9b4a35089321669551f0a50a549d3746d913341db066c79b172c609459b3543314c662a1e30a1986bfde286613fe64a198499a6c78c36249cb862d42bd9666d899279a8919859932f62648c1f0b12667e98c1f09a6c5db062cf0f127860e0c1e1ec58b3433b11370b32648d9ab166866a248e1af5fece5470873ed8f16cd4491c2d8b17664c91b3430e30a62a55bc6144f0ba367af56506c419b873fe6ac2984f33365c9dec2a614c2e851f746dd1e246a95af18513c27af5a60ac429d8b3fe72c2984f1bb4d8f33365c9dec26614c2d831f6c5db1e254f96144709bc98513c3ce4c2984d93d66614c2d8317a7930a27849ba36d8b9ec18511c2c89b62ed8f12345ac37157b2550dc21f5b1437097aff58c1b87eb311a3f7f9b253709b5e7c3eb64c6e16c19b122e59e1e1ef061c312edd7b72e95d42b0fdad25612c29f9e345d7873e3e8674a8961af4cd28f85b060e5b3a544b0b62c5c939306d893af4ebd33626c183922d4b3a544b092a54296942f0eb4cca616c185363ce0e1834d89162f4294b157767db172c49d9a7260db1262cc8da55e6c9aebcf8b1f2a58abca91a3e15e3cf9a1a1c958a56f3c184b09b254e4f354ac611b5f9aa563087767c5ba14e8f1bb7f60fb184fb63ce8d923461a1c2cc49b52ec4c95422508522060c1a346d719329e1355dd9f376ad5ad6b78ac2ecf9e14ec59bd72653c2ecd9a2f6ad5acab4cac2d8b9e687053b166f8c994f0bb3668b13334eb5ab3962ca784c9aad5ec3b32ecd1f793246c38bc98d84ce49923617664d5a998361189c7a51a1c31b3cd0e136a5da162ac0c3024242b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p117 : b117.all test = true := by decide +kernel
def b118 : List Entry := [(1,536936732,23,0x4183162dbb76ef447030de88c0610c69b96bd1c438f8be73440c26edb689206136bcfaf163eddb97535511030946e5b87d1030be3c7052f1e7cd3936a45b93066b56a96ed4f7c38d393066de488c0617c38d29322ce271e18f5ed54440c3abca01875c940309a7260c9ed6c500c37de1e5a3c61c28ccdb73edcb33244c687b76e2c7b689630185f446030a268c06144c180c231f1c7460f2488c0612428d5e88c0611cdcb065e3c6b70e7c5f39a20613772e4578cc5c3c60184d372cdcf878b5a648c030926e583ae0c3adcf8eb830e6e1d68f3ea458d3c32d699a406125a38d0186b71a0c0617c3833e3e7b4cd203092e34c458d1c726dc983316b5bad3f29c60308fcaa180c2b850e3c69b9f666c3372ccc90d6e1d89926d4a1522260c993367ea58a061766cf8cd67140c23c599d45c4508d1a33e7cfa8b140c3da628187b485030921538c281843762e234dcb0e3eecd8bb67140c23cc93d61140c2444c1a3467cf9752c505030946e5ac7c5030be3c7053b367c72d1ea459926b4609d51140c35a718503086d72140c25999b66489ea88a061d54140c3ae428184b3336cc91328446c19f3e8d39efa42818522c5030b290a061612140c26170c14f8e1e486140c21877690a06134dcb12766ccb7267c5db38a0611f72e519f63cc0185b961cdcf939d654c018473a146a7cfb6f8d3726e4db72c38fa91664f189d64e30184358e1c0619f5b4b12030be34485be3e7ac9c603086d2cc45871c5a3d68c1a25a946a44ad183467cc48a061bf3162818664c5030cc90a06124b862a3428f3b362c74fa964ca0184a4ce1c061ad64c90185f1a666c91eb26500c250e2d183948b1adcb1912dcf939326b6692206125acc88184b0b1bac2881844d6cd2440c24b59910309633599926e589ea8e2d54440c3acc88184b19adaa98a7593280611cf061c3cdcfb324dcb1328460d6a33eb5bce6480c26ea992030ba1468f0e6e7cc926e59a946e4c4b522946954e3d3860e163c59b01e603864e301e0e1337aa9a007096ad540a8386050c070f15400e17860e142554d00384b1a16b8f2e1438646b7fd701f84db7265ade301e4e1b78d501f871ae03f08a34dcb1927fd701f84d8eb76f1aa03f0d9c6a813c38d502b86a818530d95407617830e1474789372c6071a26acda932ac50b13364dbadfe99c184b4eff3aa0c23bfcf11e24ac51b16c4cb52831089624c895b72edd30320e1624498a333ab80f2b08afec80dc37af7f54d061345961c5c2860e8d2bfca03f09aae03cac229b146c48b7f6406e15c3071e371acdbb766aa602f0cea6060cc395302d85e143831d1e146189534cc913233958a9dfd300387fce983091ff2a60c24db146c4862b1478dd59d4c0c838559b14d8f14a65801c256dd302e5e1ca9817c39d302f8490a359d302f84db126c4a91325978e176e77f6570611d5c079587fb2b8308efebc47851b52650915a3148b123634e9d16ddb819281c3953015873a602b0922268cad12bc58d6e55b931828b45ad4eddb819481c38d5025871ae04b08a1268c926e4da9128dcb155e3578b1cfcf3f367c7cf9f3e980d1b0a9122cf8dbdfcf00d84f5ebdc4f00d8674f034361973c090d86ab72a848931354f00d8459278506569e0286c33578d56245bc1851d1214e0c987e6cd1c7e78f8f9b362cf01e361a73c090d8493f36dc99faa7806c22d71e4244a891f52c9601b095b20506c252c80d1b0d901a361b27806c23d499424548b12706cf9f54058d86d55024361251607cb1b0bb36dc9a12254d09167ef5eaa0346c3540f8d86a8171b0d52c03612a848a932ec99b137d500d8459a3eb0e0d5c7970f1936c80d1b08d5c3d70c143aac5b971844c1b0da5c287650308e1356e981f370cf0183615c3879f726ed530345e1a60306c2a870a34e4d8b32606590386e1d20346c3a4f00d847ac1c30e5a666edd301a5e1ca99e0c23c5b73ec4cb3366898d42248dcb9a4060d867e92c0c61d32960c2686ae1e39b9f30dc98ca7a40e2b86d40a94361b20715c2b860e14634ca05709a376e6c99ba673c18478b19a672c18469b626508922dcfb72670ab63cd8a362458355bd5af4d0289616e4cf921d3268141f0ff340a611e3a050d070cb02ea61b7fcb02984da9164d49912360794330f9340a611de2988c0ca34e05121f0927e6ccb726fc79f3d366ceae050ac22ac9a05308e9cac52f1c2c789b25814c236b51e20512c266f4d028961e26814c2687373e4c93c3cf0c0c39469cebdfe534184d0f9a01c1c3fcd003847cd2c00e11b3ffae68308f523548b1239b1e6e7cd996e4db122c526cda97bf9a03309e6e7db932dac0a1984a5e9d3406158729a0330e73406612468516b76ffa603309917fe701984d9eadac0a1984a372cfcf1fadac0a1984a372ccc9373e4ce4b93fe734185893326d78b5c2979f1c3c64b01a3e1b7fe72c184daf16bcf8fadacb02984a372ccc9131a84491a75bf9601f0d2adfcb00387fae583089fea960c22dd187428a1a1e78ddbce5812c26e58121f0dbc65812c26739604b09b1e68956ce5812c249a9422dcfb72cdc9d3adfcb00f87f9710f3c6e54b14b0240e1b79cb02584da93224d12ad9cb0258493528844916e7db966e4c6959b36aa8662bd7aa8143309a5c28fae3c3a050c1b0dae2a814c26970a1cf0f3c3071b16292c060d86fcfbd54b01986a960570d52c0d617860a552c0961247149934ac50b36b8f0e6e7db936e58aa122304cb972c069586c9603708e362a99603708b972c06958570e154cb01b8458cab46dcb028361bdb4b02984f4b0286e15830e0e6648db73e4d4996c58a2122a4589a74a580d070cb036361aa581bc35cb0378450e526548b1268dca962812341c36f39604b09b522c49a2529b8ade72c06e136c4c8c6a5108922dc9b73edcb151a9c7860f46cd9a97bfca06309e6e7cb6b030a61297ad65030561ca6818c394f0318430e145a7cffe9818c2345ff3c0c611e7ab6b030a6128dcb3f3c7ce4997fe53c18478d762dd0a767cd33246cc139f3e6cf8192c5c2ecd9f18385cf01e2e1a67805c22e7819170bf367c7cf973e5c071a561a605cac34cd01584b2c3831f9e7669d93367c50e9d4cf015845594cf0611cb460f9d3a7d30325e1766cf8c1555301786ca60370debd7d334184b1f5c7961c18a8d0a1d3bfa678309e5e3968c5e7c78b1b3e99e01708b973c050d8699e0370ae18385533c03619e064bc34cf02f85d9f378d33c1849b63cd8936285858d80f185c33c078b8699e01708b5c7970a5c3074f0322e17e6cfd33c0361b299e0c23968ca67c42c68f0c666cf932e7cba5340915849372cb8f3b34dc99b3e28c8e9d3e8c0c985e1766ccb7267c5553405e1adacd02984a2e3c2a8d33405e19a064bc34cd0198699a0670d3340b617850c53340961247151a36b8f0a6e7ccb7265870b189c7a51a9c307b326ccf9b79b967e7a7d2ce0612c249b961cf0f1c18ecd1f9dfd53c18474f036c617468f2b153c078d87faa78308efe7c47958a0cfcf8f9f8cf031847bb34dcf93362cc4f9b3e98192f0bb367c60bad8cf025849698cf0612d8cf00d874c67830960c3e7d6ff19e0c27b19f1061edcfb72c4ccb528946a50e550914224281)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p118 : b118.all test = true := by decide +kernel
def b119 : List Entry := [(1,537395484,20,0x40a142f5ebd366a112166c58f62a90d84358c244e1b5656915845197e6cb9513265d8ca45611562890b86b593a43610c55f9736650890abc5af0e3cfd89621af060e39e30a2585e1c3d668db977a73c1871f552270b0a244e1faa489c270baf0ebc68e1e7ea6144b0ce7830e5fa9f48bc27efb0ba8961b2a5d2c2f061c5e1cbaf3e3d48d1c2d0852a26f54ca8961977bba944b09f1e27ba944b08b1ce0e197429d1b7478d55a35e3de9cf061c7d9485c2c2890b87e9921709c36bc5af1a3879f998512c339e0c397e67d21f09fbedb0a2586c99b4b0bc187178b36bcf8f4a347074224c85bd330aa5863dede6612c27c785de6612c21c7343856fce8f33f8838e9df5533f8473a143cfba3669b066c5db1e2c48c4d8b3543315e937b77d4330bb3668caf16dcb9f994307c2d83362e78b50bd794491330f0a2466132bc59f3539230a1f0cc8983e1999307c265d1b3429b066c5cb127861e1e3926b6b328661d665d4c2bcfbc3070bae3d2ed50994307c3c5530f84e362e48d39306d70a5e7d71e2cb83195e2c70c0e3ec58b3414491370b6a248e1aebc3bf2e7ea5124708e1f4a8923845cefaa991c239b066c5cb3a14e8f123668e30a62bd798511370af1e7c778c288e13c6af5e61444dc2bc79f1de30a2384f64c288e1c18511c24bc6144709e345a73c3d3a72889a36161134ac395889b84d3624d8b961419e1e1f61b8abd8ba26e12ebcfaf16bc3bc3c3c73c1870c4b9742948d2b0ba344a85291a561746890c14e4c1baf5e3d0b5952f8d84d393661b126c7978e0c7cb6b4aea61a16b5ca9530b83869b1e726cc3624d83162f5efdebd4299a51f0b60c48e393068dd334a3e16c18f16a655d4c3ad334b84b270c5d79f5e3838fa4dc51e7eb49a5e1766cf97a65347c3ad329b84b87a54c562950d2f0aa146bca5437098f2950dc278b2c3838657a57c5ad2ba986ca57370d06c49e181871b066c78b175e7d78e5e1c78b32363c7af7ab24362b325c48d1b0e018e850d762cde0fa4361746cc1a2472cf8c283617870c3f3678f8f8f5e4af16bc69f5c7878e0d364de9b2bca1985e1c187978e5e7c58f947c529b8a53471b0caa1a3e1587171e1c3035bbd2b78a83a24e8c1a3cbc71b5e7d78b1e343d8bd1ef495e2d78d1c3f7631073f1e69581f0876c19b123d1e3dedf2606c27e4e554ac611b3570c5e345ae1438786df2958c21efef83ec613ee8d92b7e64c17872a982f0ba14f870f16f8fba36d891e3461a1c2cd4bb13255089421488183068dab56ab289170d6f365619f59e50a1b0d959436138b46060efcb9f1b595887d6adb5cac2fcf975c1970f1cac58a367ab71ae4a612fc64a0b8677192856115c656298472916b47ad1834f56ad3ae30b853870c5ebf1ae4be12ef8fbc18f871e386ad5ab51eb98a1f087acac43f2ae62b08e562c5360c6db176870f5ccad305c2b468cafc6530f872b66170ad1a3df0e6c183be3ed8b9e6870d16335ab58b56b178a1b0ae1c28d99af3e7d9766d49916b460db67185c2b468f3f5df1f1d332b4c1b08c9f954d178703b326d50a16b863e3e3938f4a3439a0c79a1c6a5da162ac093030242b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p119 : b119.all test = true := by decide +kernel
def b120 : List Entry := [(1,538968348,24,0x102850bde30a2584f5e977a5d4c284e1a9f512c352ea2584bf78d4a612665787421578d127c7d4a6216e8dba1439d1e357ac6144b0deb1f512c36ac5122b0d8fa89615e3c58a2f36baf0efcbaf163dc89367ec4b10d337a6cd42144d8c28961c6c512c266c6144b0bb32ccb9b5e2d7871e7ef58fa8961b1f512c2ccb9b5e3cf8d263a8d99d654a1386caa55308da9438bc3654a2786ca97530af0e5d79f1ea468b1ce85210a249ba36e0c9a7831e1e394e8debd330a258471f9d5feb264b09f992387c364cda58578b5e7c7d93621a1c73c1871c89326ef47bdbccc2984f8fde6614c21c74e8f1ec998170e364c2e13284485bf1ec99b630e365336132bc5a11214daf3e347d931c3e1dec993c3277c6c9b099decae6c22578d5e2cd8fde6c47c38e7830e13a6e8db22669b066c5db1e2c5094d933583315ebd43c6143309461130bc2e85322648b2f0e7ea60c2f0ba147af3b3ee8f1b3542f5e8d51858d8432f0ee851f746cd5e61244cc3a3ec198599727ce8c1984daf0e7edfda226613ec89ba3668b127851e1e396b9a98330dee6a998c25979f386d71e8f52e89786a6972f0d53345e12ccc913cea5d1c2cc99b2ebcfae3c6970a5c197871c3058f8f1cd1b14e6c78b592b06e1b0dc47074fa65346c22e7cfa65346c22cfb63c5a560d1b0da5c29b122d54ac1b8570a34b8f2c38386062f6eddb974234aa143610d2be99585b972c51d1e5e39d12147c99ae656d8c37978e3fccadb185f9f3dccadb1865572b056114bc71fe656d8c2fcf9e39427732a83619cc2860d85e1c18d8b960dcd52a986a95b470f39552e1265979f1c51d1e7429d12346eddbbf7b2a65630d0b2994dc2f06360c50e166648bd54ca5e17429d123c4cd734cac61e6aa65c26958a36bcfaf1c2c7ca6e2973e5f329a561147cdd329a5e1e6994dc26c5cac62972b0697845f32b06e137e4ac1b84f1a587070cb7ccadb186f4ebd3a83c2830e272e18b3a24e853a3c68daf3ebc72f163c38da56e6db9b4b091986948c2f0d291856114f0f1c18bc72f0e7c7d2962b72a46978578f3f4cb883961a2c950a54e3deb74ccba98458e9d3943cc2b0f74a8661174caa198468c1554cd29866ae182978d5e2c71f1f7a69541f0db5e2c78e6e7c3b60cd8f172c525ce99552617846554ca5e11a3ea2f14daa930bc23179f5e3478e16e853a3c49c1c34c49b93665085422488183068d6ad5861714eb8c2e19d3185c2fcd9f1b38d887ce48c2e1b27185c2b460d5c3c7270e18f17d32613c3ce993184ddab6f8f9eb59565138558b15a6448b879d32b308d7831f0e7c7cf1b399278b4c93170b70e5f9d32270bb16e8f1b7070d16274ed56d32c53c25ad56793286c2b8706d32c53c2585173ce0e13726dc1a32c0a0560484b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p120 : b120.all test = true := by decide +kernel
def b121 : List Entry := [(1,541065500,26,0x1029d183068d3e34c90c2d4a172a15d8b12e0c1937562c18b6edd4d225e1bdf691c395e89b872bd13308c7c70f0aa9a44bc2a850e3ebc78be73c91c26ee5be327dac32f8c8c2b08a7c38f1f5a3c671a64be1c9f71ac2f8f2f1e7ce2916e4d991a24397af4ebc9ca1449c225d8b7664f9b0fae4b8b8674e9dae5319875d329b09c18e8d9e149c7eb955361d72991c3c6b94d84ceb9e536136a858a4e3c7270c1cb85b972cdba76e2c7d32306c219f0e5a3c6b70ed429f2e2c4c9d32309c2260f3a6466113274caa3308b5a2428d93a65513844e99553615c1970f767c58e7428d8c3d678d32270d3b7a64e3585f1e3ed429716260f3c69961135f8d32730be3c7e4e99424e112946876a5c29b38c4c95605181823060d1c994c5c2ecdb83066e656a0661199138b4c93270bb362dc1931a6588e649e2c89c4ec5bb326da1c6061a9728567cfcac7d3c2ecdbe3c7f2b311c1d668e49e2b93f4cac4f08e3ce0e3028dcf972a61499766c5d1e32653c2ecdb830652950eb47ad1834485b316ac5b77ee3cd185e199e307c373c60d8430aca6c4b830e19954d17872b1c370e994c3e1d32b86c21860a7c38e1e5e3c5b73e1cb8dc89c52eddcb21709c27168c3e2968f1b9550b5872849170dccac85cc27168c1aac7aa1c285851356bc9e72849c225d8b0eecf85665cdb12ac0a3132c0c1127460d183729dcd2d64cc2b468c7428bba367b8d311c0a55814126591360458182442850a137c6143308c50dc4c2889b87261437093e5850dc26e96143708b95850dc21c7f8c288e1f32614c24fc5311e18369c5d695d4c2365db973143310c5e3978d1e7dd1e15375a57530af3e3e95310d161cbb936c49999b3a74eb14346c219d1b1e2beb143708e1af063c3ce0c9ca726bc78f39850c1b0bc383032f1c3cfcb95b614c364ad9b85e0c38bc72f3e3c38daf54a58f86a958530cd7830e2f1cbc68f0eecf8b7479d0a36d4bb126c4c9542250852844c50a1625db7d9512c371448c2b0ae1c3079f7478552ca8961175dd9fcd4c45dd0a762cdb12666ce6a248e1664cdf0ca8961e33512c26d8933272cd8939cada587ece54b09f952347c39cada58579f1e1c6d7cea952c21dd9f16e853a3c71a9736c49b132550894214a1197425d1a36f77d54f0b72e7ca93a316ade994c49c30e6e7cb87276df5544b0ce5123c6c21bea944b08e6e1cb9fc55513c37b1a943f08e6e1cbbeaa89e16e5cf932ae0e291a647a10a51091133a74ebc60d8978d3f42a30b1b0d54963611a842a11245c197850e0cbe9cbaf3e1c30fa8bc57e6c599748bc354c5838589126557061954f31786a9f1060a5d7875e3579f1f4685161438bc2c2aa278666143b0cec283610cbc3975e7c7d4c286611965471786ca954f0d954c761b2a9c6c2197872ebcf8f7830e291a84295284d091526448e16e8dba3ce85182480801)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p121 : b121.all test = true := by decide +kernel
def b122 : List Entry := [(1,805306652,26,0x4083668c1a33f2b6b2708f767cad19eecfa50eb47951a15d8b644899b13664c1935f8d7347097ae943b52e55d9f1a15d93166eddba75ab70ba23618bc5e88d846a70a1c33e1cfc79ee34c91c25ab458f53458d874b0d1b0e97183611829f0e0c35f8f6e1da853cdcb152e7c5c5e78d09c2579e2127085e78ac9c22b9e11270f3c684e12bcf1093842f3c564e1143674f9dcf15198460d3dcf153586b73c675612ef8b1e1cac7bb3eac50b375ab56b7c65535878c9e1b0aa1c285c59e1185c215f0e6e1cf863cccd97abc69943842f1a644e18ba6508b842b70e2db9f666cb966254989605181223060d3a34f8d10270b5285cabb166f8c994f0bb364e8d3ace8f1be34645c35a7cfe34999c2385a71edcf9e4e183f1a664e1762cd9764598142ac89929d3e74ee2c64ac2e8d9e4a5430715c598872d1ea45ad1834289a75ab70be2836e2a91a2c4a70a1f81b1418b2ec34a1b0dc614361182948b1a2538f4e143be1c7c31e8b062db6e7d48b1a243f1ae99610a58bc1935e7cbadae99e584b3a3c283ffc6b9e11e5dd9f1aec5857224db12ac0a3126c091133068d183a64aa786b6994e3610cdc397d32c458295605098970658116048c10a142859cd4491c2cc99bafae6a2584bb12666bd7fa6507c27db1e6c183b62ec8996b35ebe72a89610eec59f8f9cd28f843b60c59d1e7429a9736c49b132550894214a112542852af5ab576144c6c2f871f746cf060f16b46d585d4c2f8f8e3dab0a0d8430db7ab0a1786b270c3ea6142f0ba14785b73e1d99b2ec4c939b166c9bfcb0a1984deac286612ec2889985851333093746db173cbcfaf1c2c787194f96144709bd58511c25f26144f0f3930a6137ae4c2984b931b4e2eb4aea61fb5a54c27e3eb4aea615e7c78b1b6f5a665308b6e7c3b60cd8f17726d893325a953935fee656309f958347c3ccadb18579f1e1c6d7e6a958c21dd9f16e853a3c6da972cc49b132550894214a1197425d1a36d85544f0b72ec8b1f2a4e8dba719448f1b086faa512c239b876c58b9f2b562deaa650ec354ca19846270c39b9f0e5f15544f0dec6a50fc239b872efaaa2785b973e5591626a46991e8429442444ce9d3aa60c2f0d54985e1336d4c1985499121aaa4c2f0a9123460fa8bc57e6c5ad52861784a553185e12c557061954ec178699d92f0994246a9f1060a5d7875e3579f1f46854a62a9850bc2c2aa2786a6143b0d4c28661193b0a0d8432f0e5d79f1ea46a10a54a322c4d091526448e16e8dba3ce85123080801)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p122 : b122.all test = true := by decide +kernel
def b123 : List Entry := [(1,2684354844,24,0x102850a3469d7955481c2942877224ddba59481c2a448bcd7481c39ca903843b9126da852e64ad1bcf30a2584f5eb14481c3562cdb26512c29c329163c3b3365c4cdb14485c364ca25853860fad8a2584b8f42242d94a896152246bc1839e1e38663de795486c27a3aaa24361553486c362a90d8570c36b851c5c7878e0dbcaaa5843d99379e6144b09ead7ac6121b0bc183833c3c7059bc594d2c33e31e3620cc2891f86b4e91e3610c73ac523f09e1c3dd8b366528d42252870b66dde798512c27ad4d783158f14f0f1c5234589c59481c33e31e3620cc2891f86d5691e56114736c523f09e1c3d48d522c499666db876a14b952746f54ca89619746a5544b0aea247e1aa5512c21cb95421548d1e27ba944b08b1ce0e19b3465de9cf061ca954c9c2c2879387ea8f2709c6e1cbd52b0a61facaa5c27168c5e1c68e1fdd4c298673c18726b0a185e1787067752a9e1eea614c3f7765585e0c385d7871ea468e1684295137a5cbab17baa6530a70c1cbf78d4a612a842a91a3c4f75621639c1c324dd0a746dd1e3546f4cc2a9618f4666584b0b6c247e1a66612c22cd99422528d1e1779984b0871cd0e15ab463de9cf061c9994c5c2c2878b87e98f1709c762cdd3330a61faca66c27168c5e2c68e1fbccc298673c18726b0a183e1787066f3329e1de6614c3f6f64d85e0c386d78b1e9468e0e844990b7a3c7de6613c3336c1f877aa6630ab142cdef8ccc6132844a51a3c2ef3620e39a1c2a4e9ba36c899a6c19b1e6c5cb1425266cd60cc57a85361444cc2d4a97ef260cc24ca54c185e17429913245aa60c2f0ba147b9a98330ab14e8f1b3542f54ad52461785d0a2ec49ba3654d45aac24899859932e1f4612330b12657ea8c2f0ba14c89ba3668b127879e1439163d0b752e917873aa62f0965c7950a359b6c2585d1a3649a94624cbae0c557871c3078ba952855cd8491c36fece94708b6c78d36c248e17468db3265c91638c298a956f18513c2e8d9ebd5985d41b0eb2b0a610e18779ab0a613cccd97277b0a98530ba1439d1b747891aa56bc6144f09ebd69b6142b0f34b0a611628779cb0a613c6ed363cccd97277b0998530b60c39b176c78953e58511c26f561447097c98513c3ce4c2984deb930a612e4e9e4c289e126e8db62e7b0614470b226d8f12345a73c3d3a758a1a361b1834ac34f2b1337093746cd362ed89161419e1e1f61b8abd8ba86e12ff58c1b87eb311a2cf0f2f16bc38f1cf061c291ebc7a14a9f32b0361e6a958c239d0a6c79a1c3668a30aa43619553c6c34caa8d845ba366ade72b6ae136bc58e6c79b142418b0fa19cac2586dd54ca5e1742859a95b612c2e8d1b24d4a17624e51f14a6e294d1c6c3bca68f84b5f29a3e11c3035b95bc54b9de56f0967448d1b5e2c7d0952c56f3a654b08b746cd126e59a942ec49872a3695b9b166d2c24661ab9d291984bbc287062f1c1c7d2962ab9d2c25873a522f0e74a4561ce9992c239b0614d8f1c2f5f0a654b0876c5ca161a2c954a55f05d44b097254e2eb4aea611b3a74ed6650cc23050ffb5994c2383b60cd8f17af84ca0f85b060ed8f362e48b147070d3936c49b12a65089421488183068d1ab52d5a793285c394c98b8470a6c1a7e53262e16c1872d1ea458d6e1cf167070bb9364dc1a3346b569c9185c33eb4e9de286c2e8d0a5a30f0b1b38d887d6b53b648d879aa71b08b3795538d84d2e18b851eacb8f0f1c19b872fa64aa785b972c4e9d6cb1553c25ab569de4c6c218f3838dc3b72c5c9b936e0d192ac0a3024242b02280090)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p123 : b123.all test = true := by decide +kernel
def b124 : List Entry := [(1,536936856,18,0x408d0ab5ebd5addabdf612c34be91785489326178f16ba89158739522b0b50a56f5d44b0d9cef612c260abb32ac48bcd2c445f8f3650e1f2f6edcd9a84289bd2c434f8bb173a5122b09433d5891584e4db2948dc23558917d2588c1b5c3170f3d5af56bd69f5123b0d8a245615e2c7bea247615e3c6bc1860e146e559913eccd97b72edcd421548d32848893f7edd2ca45e15224cb3225e6cd42144d291a5e1522469f175abd87664ff58a89612b5fac6c4b0957c7ce74c289617870c14665d99136b862e1e789d6ad6edf0ba8961c59512c2c4895fb8652c3f70ca5850911270c9fb3c62ca987167115e31654c3c62ca9878c711c2a24cb3224dd18285d50b746dd1e342875ebd7a74a9c91858d87b30b1b093b5a306c356554c1b095785108530848a9322578d18ecd8b1f66ca1222781b1197461d1b147ce1a9512450d8454ab34b258d84cd9424549912e8c0b746dd0a347af5eb512450d8627d21b0ae1e2c54ab57b090d85d9930bc78bb22486c2b862e1e28d9f397af5a89f486c2b878aad2a248a1b08a762ca3b32cc8b32e6cf9c272e5dbb74eaaea24361298ca90d84a973e66dd97d3246c35765091b0946e54b983f56aed8a8361285e55531b0e329e3616e7cb95324edaf3ea4c8d5c310854244789bf53e58d84fdfbd65458d84e2e185d78d5e7c7d9bf53e58d84fdbbf7aca971b0d954a3612ab861c2e4d79f1e842a91a61091526448b97738b1c1b09c5c307d1952246c32aa90d8739521b097ae5486c23c695ab8caa8d84ab32e4ef3b3f3eb48f1b08f767ce291aec9994215091135ea5d21b097767dd99764c5ba306efcb89f486c313e98d849a1233627cd1b08d5c310854244b893eb87aa16e8d8a352adde9163613f5f35d21b0979b35085137a5886bf2e7cdcd48d2c6c2366a10aa4689af8a458d8655521b0a10aa46897664ab322ccbbb3e6c98b9736934b1b08d9a842a91a245ba36f8fbe386970c5c3d70a3c383429d7af4eb76b77d82b0e2fa65616244c986e5c9d6798561ae558ac35ca50386b9522b0b32644a4a5622ab428d7e5eb2b1093630e1f1f6edd5aa84291dcac454f93b173a48c2b08c33d6891584e55d3154ac25599127d1588c1b6c51b173d3af4ebd69f58c2b0e89185616e4cbbeb185616e5cabc2860e0c5e355893eacd8fb74edd5421589532844913f7edd2ca65616244cab123ead542148e2aa65616244a9f273a7d87664ff54985611b3fad292b08d7c7ce74c185617870c0c563d58936d8a362e785ce9d6edf0798561a5930ac2a448dfb864ac3f715958449c327ecf14b2661a59c5c52c99878a711c2234cab122dd18183d913746dd1e356addbb733e99585b973ec48992766ddbde67d8c27d9972646fd333e5e13f6f1a66670b1224d79f1f7d33178578f1a66ddf33ec613eac7a932245989f7e66d22b0b3265c6c99b3247158667d22b0e73245612e310910aec999be648ac37ccf95859972634fc99b5cc915871ae62b0934244299b2b98ac23570c1f3eb98e2b0d7324561ae67cac2ccb93187eb9a52b08d4215091ae648ac35669552b095665c9d734a5611ab86210a8488f137ef699cc9616c50e5ed33992c2d8a1c22cc9979b7cc90b86f99f4b0b72e550910aeccbb277d332585d931a7d58f562459bbf73a6314da6660dc235c893261b145c31f1c36d8bbe3eb879eb76ee7dc4cfe15c3c67dc6238e8c193ec89aa16e8dba3c6870a957b488a1b09c152a74ebf4df30b1b0a1124747cc1b09c5e34fdeafc68e0d85d1876655892a71d9f363078bbf4e27ca1b0c4f963611684491a75627d51b0954215089223cfba3629913356a55abd7bec258578f7664fd5aa84291d15c5a30aa5871a554b0994a350890ba66c25858992254e5fbd574c58570956645d995624e0f767c998166efdcb227dcc27170cb9644fb984e2e186cfae1e2afcbbea7cbc22e5d342444af163cfdcfb8d1cc271d18377e5d342444aa16b879f746c532266873628d8bb63c18b019d3a74ab5e3cc1985e1c315e0b3224f37974b0b3265d5897e7cd8bb72ed3cc270ad1a25f1c7e5cfc9a9930bc2660c5a91309c3c5b51984c95236998828982b42ad1236dd7ff8a97c25ccbe3e705ba30c89ba366a55ba76ed7933066130648af1af8e1f835ffd339b09522ac4bf3e6db146c5d91316c8d16183cf5abd5b39923b0bf1ecc9973e6ed4bb72eddb9984c9c2f8e3f2e4dc915e34f8f32260c1aa660bc354c58b86aa662f08d32148d53305e18354c91786bb12accb9322bc6995e7c7d5330961aa6798c354cc178578f3f6df1f384e0d53242e1aa62c5c36d530b84793aa62c5c36d530b847950aa46b9226448b312e4d782cc89399b5d2c2cc9971afcf8f9f5e66d74b097af06c99e3b0d932a76199b389c38d931d84cbc3050e2d1814ab322ccb931b5abd1766599126da8913860a89122e1be6512c2342b9306739944b091de6509c2eccb3224ca947c71f973f5ccda586bc198f245c2b46852acc89399b5d2c2cc9977e7c789839d532585993235ea9974b097a306a989170852aeccb322ccb93aa66d2c3460d954c7615a30295665c9f37d536122a4c8dbea992c2ec9df54c961764c69f563c48b367a5cbb76eb56997509c305a852b9d5313848945e34bbe3c7cc8f135a0d1cea997c2ecf99135a65d4470b52a508977478db2275ab4cb9c5e1a97c505a856a44a8f99f38bc2bc79f285ebd4be2b7c5532f85d183254bbe3e7ab6754cbe1767cbba3c6d913166ad5a9305c9133336c1385c991306a998470b932479aa6630b93224598376ebd18306e4ca982e15a346057260499d3399bc3a6754d845917c71b142a6df1f6c5cf3226c8d161c883221480082)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p124 : b124.all test = true := by decide +kernel
def b125 : List Entry := [(1,536944920,2,0x13a74e8d5ab28662f1e50cc35e9dbf3850cc2648af16e8d9f644cd786623054a1278cc5060bc7984e1fea78cc22c4914e17f3311b34fcf970f2ad7ef181617e7cddba75e3e88982e1b5a3060b84c190a548af0e7ebff33c6610efcf9b644db176c5090ba7fe460584dff9181612f919889be3ec891a2d1ab56b56edffc546611665913352a0ab122dd1a369c2927e7cb87b52ad57affe931984395644db177c7cd8b24f8d167861e14383079ead5a356a4f2989b9fb539e0c7943cac2ac58f36f0c373e71b95273e7286626e5463e38dc99fb7fe4a1f85b9526fcf8f746150b746cd140e5cf5abd3a4c1b4e4c11764ccd6b144e112fcbab163cf9b8f1ebd34c5c56b2613170987c708937e6cfdbacf285c26e9e499e2e126acd8ba7be498b849bf367ca851f060ce307c461448f86fab362df1f38304919d33c60f8667cc1f0cc6143e1be6307c22cd9fbf31850f86658c1f0bc28ac48b36f8f9c1816dd382ac4dbca9993c2ac499224c5d731e561562cdd3ca64cac24d78b7e6cf8f0f3e7d38a88b8a7182e218f8e190adca916e4c5bf367eddb8b94e78b842b72a4c5fe7e2562cdbf3e3e8dbff3991c26db9f22dcab7261db142e7a9d3b76e7459d13c5c215b956e1c7be3c7cc912f3a0c9cab58fc39e559f84be55cc7e10eecf99235938b2acf270bb3ee4899123dd1e373a7646625933ccc391f89b872efac99985b973e7060f9f91f8b29933f0b72e1c7be3e7a7647e2cab98fc21dd9f1ee8f1b26a859a2c8890aad5ab5ebd6a8c16a14aa89227616a548bf1ecc99b3e72dcb976ea5d4270c16a14aaea224e16a5489912bc38f3f460b50a573a94470b52a44ddfa97c505a856a44aaf0e3ea7ce2f0af1e7e8bb339d5888bb3e6c5b22668a17255a95a8306b6aa0a1616a54a090acc8c1fe7142c29c38566447bf3e6c997ad1ebd7af1edc1c53245c224cb52214a935e2df9b3e3e0c1512447c35ef9941f09f2734a48f86a9a51f08b2a248cca0e2e1832db4891f0ccd923e1be6247c27c9cc9123e1c66247c24dc98326efaa61f08b12d48950b6ebd78307fae6270890a55991266d78b5e7c787291e7ae2e2a972c5c2ccd93172efa8b1708b7e6cfc19f2df9b3f52448b86a48b170e75242e13666a2c9170e35162e132dcfb3364c5896a51a912a16ddbb7060ff54e2e10a24cb3224c5ff9ae961664cdbf3e3e5df54c5e117fe732585993372efaa62f08b7e6cfdb5e2f399b4b0b326bc59b5e7c7872e4a5cbb76eca890b0b2244d70c32247d69ffd5305843d6fea502c2507977448dbe3ef8e5fa8bc51ea1715458a161a972c5c2c89926a50a85bea98bc21c497affd950587fb2a5f0b2264970c2ebc38fad5bfa940b094764ffab10f2ee891b7c7df1c1668f478f5ebccb0a16164489af16f8f1fbf5e65850b0b2244cdda996142c36a66d8170c17224cb6c222e17264898644c91bfaa985c26978b3f5f29850b0b2244df1a7c7cf150a3ed5aa3068c1b4e4c093215b9f2b6b3998470b93261b14226d9132595530585912356a7ff54c161176bf9980b0986c51f1c1e6df1f6c49f1a3c5ed5ab57e66f1417225c9132bc58f99f387c2bc79f306d9132554cb0585912357e61f14b989c53123858666c91f0b22649c983226faa61f08b0a6edff64c161fec99bc2c89925c30daf163df1c7c7df1a3d4664715bb754d8859ace6442c39cd8891b6e7cc916e55b932e1cb56ad4ab5b8aa0b882b70e7ffb1e530bf3e6e3b50adc395b73ffb26530b72acc88736f8f9c5c30a132eb879eb56a7c78f473991170916e542b7265cfc982e4899ac9c4e4c891e60dcf7c7d70f3d6ad5f99bc505c897244cb7265e67d61f0b72e7ef593625c30e2f3e3cc1bb730f8ac99b1f0e564c3e12617fb266f0b7265d70c7c70dbe3eb879e0e5950b444951a143ad5a954ad3cc62ad39e0c7983c6c29c38f2ef0a1c30eccbb3e4c59b3d5af4e8b06b352845b932b3b430b842bf369c38f3e5eb57af5e0e498c2e10b1f25131b0be38c4c8f6a148bb367ca939ca198bc794330caa183e1a7928999849b52214ff86623055e1c19060d7af9289938578b766df1c3e4e9e52a64e127cd729384dd3624dc9b334f2aa54f093566d79f16544914e14787293e5c19cb185c21675461636118f8e0916fcd9ffe73c6c2fcf8f830674f96fcd9fa9e30bc37d461784fe753c661767cde55185e1666c98b9fc5461386a68c2f0b93665e1878505be3e70609229c2a71e1cb9e356ad4ab53e730662766463e38ec99faf5ffd323f09526fcf8f30d8a0b367a9d3af5e749ad13c9c225d99762c7be3c7ca91373a7646626933ccc391f89d8b36fb499985d9b3e7060f9f91f8b2a933f0bb362c7be3e7899ab53a0c5ca768fc39e539f84de554e7e116dcf952338b8b29cf170b73ed48950b91f8b2aa73f08b6e7c98f34d8f174c1cb56af6a947af2eb289922e17c71a9128ecc892a15d8b266df1a3eb879eb54ad4f83460d53922e10a544bb32cc88b7e7cd935c3cf569f2e5d1cea449c245d9912ec99b3f160b522567171352a147949ef8fae1e7ab5fa97c505a856a44abb266ea7da2f0bb367ef595625c30e2f3e3ca545e2b2a5cbc395951784989feca97c2ec99b5c31f1c7c7d70f3c2cd174c1d3161c889221419001)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p125 : b125.all test = true := by decide +kernel
def b126 : List Entry := [(1,536953112,10,0x102ddbb69958aae2ca65614224292a518a1b1066e1c9372c5cfe25622ac4899274a9428f59e50d86b3ca1b0daad8286c261d997e78f8d1f5d3286170d5b2c2650d84c363c506bb327f14ca1b09542442cd935a650385891323e54ca070d5b5ccac1584c363c518992329588a8d9f25d993e9c7a51a143cf9cf286c23db9f6c79b956645b872e18b1348ac545b2b1596d848ac260f95ab5ebd57d2287c35cc915847b60cd8f143e946870aaa4503867d691e5611e946a50e14a99af9b691586acc9143e16c19b1e287c3e6da45616264aa10a468e69140e16d748ac33f3a522b08d7e3cfe73245610e14ce99a45612ad8a360cd8f66562225cb5992c158ac2b156eb460ac259e1419d1588f1c1a62ad7af3f1acf2b08f4a34396767c2e25622a6599766449929f3e698562acc289c3c5661585c98327061f0f3e3c7286c55b650d85b936c48b067e78b9fae5287c35cad95869372ccc9132f29588a8752646a123595887a10a24dd2a56a159a594cac266dd56c510856254fb13245b170c78b13b76e96522b0d762548d29165618c90d8832f0efcf0f2e7e94b10db74b291585f48b2b0c562557871e84291a5948ac316948a170856e54c370ed83363c5cfdba522cac2bc79f1a58cd9c6964ac266cdbaac2989f6142b0b63c58a557d82cac31578d5e1c7bc3c50e1f4215895665cc313244992b766dcd60cc4326bec18561787861c3eac7a91a8429826848a932266cdb0c1988c52a5230ac249d9333668d5bda3061584b17767c9e8c185612af0a3c3c6295291856124ec99938310910b652695863d26943610d4ca6958438ca35e942a67286c218b33245dd9f2694aa12294385a54a58aff54a45613d9d291584b9624ec9bb3e646ab1eac49b170a956ae98d8abb12a44fba367a5ce7943619cf286c35a750a1b0946e55f9e3e347c55d3286c35544ca1b0943ea4c8dc53286c25509113362ce98c0e16244a8fa53181c366b6b4a836128e8f1862548d236232367c56e54fab1ea4689176676531b09942250910b3e73ca1b08f767dd1e7665991762cd97274ab56b38b298d84cba3052bd974610896264fb12a84291746cf5f973eda932344d9c594c6c266ca112c4c9116e8c1e9f56550a1b09476646ba3ccc8bb166db9f4e3db954e14b930f1efd6794361562cdd3c9f4c6c24feaca1b0ab166e9e4fa636127f5650d8558b3670f8fa76716531b099c93286c2ec59b26848a112169d3932b689587e9512b09f94d287c35cad958579f1e546df563dd9f175dd9f6255d8b32e8c211244ddfdf27d3c27efc9cab94ac235d99cab4cac2848891eec5bb3e6c9d3bfbe4fa784fdf4e3dd9f364d0914a54287ab165ae794361fa7286c27c7d2ba2361fa9446c27e934b1b0d33ae3615e7c79917734cdc1b09c7460ddba4d2c6c395338d8478b6e7d899666c98d42248dca76d89922e8d986e7e9db62648f1a383617460db73e71b932b39430b867fd3943613e367fd38c2e13f4ce58d868bb266e764b1b0bb366468b9edcfa51a550913ca185c364e50d8568c1b4f29d31b093566c5e939e3616e7db934a34aa1223d0890b56fcdb99cae1b84e3a3035089369c7b73edc9916e553850ed8a17a77eae58aa9e12ad8a3e383eab628842b12a449ba36f8fb62e78b06b37a5dce1950ac25079fe19c47386522b0b12644cd9b9c3261584670ca4561e3164ac24ce291a6509142144d9bddf14b384ff0ce239c52ca5858932266ca122a4c89177e9dc8ff4cf8f843a10ad8314b2844fdc62327089fb9f71a3984e3628d8317644cb3a30e8f3a3648d01ad5ab52b5e3cc2985e1c30f298a0b50a560ffabca616a542bc30719917e7cd93b72edd3e35511c2d4a913225f8f7c70fd1c99513c2662eb94ca610faa98829182d42b52256dc9e32b09c2278b310d7830cbe3e709ba30a85ba3668a1e2f1e3d3ca64cac24e63ca170c9835ccb1586b98f2b0bf3e79c98226469e5122e15a3449ba70729964f0daca6613c394c98b858953260f1156249ab362e9e55cc7e1cab996c2e8f1f379278b2993170c99a14c9c2258992a472ae63f0bb3e6c9aa16687858b060c58fa573158558b1e344b528dc9912b6e9eb3222e16a5488b9306644a170b52a446cc5122e1ae66cac35cc50b85b957e78f8dae798ac23c4c1ce6445c2d4a91563d589166e7cf31e2e11edcfdaca6285c36f2a66170a91265b14167a0d73142e1562c4b3226db9f1adca930b4eddbfb2991c2dcabe3c7cc919f95731f847c79ff6530b85b951a15f8f3ee8c3a3c6d50b8b90b8a7cf31e2e11edcf8d0adcaaa164cd178330f8ab98a1f0ab163c4d3a73238abcc8942e1991287c2bc78d762cfb9126665b15cd26616c26263310c4a3749b11c3cd4a15226e64f16532c9e1b53309a38729932b0cc9963e1ca64c5c2bc68fdf2993c27c5b912677ca64f09530788c9832729962b0e53143e1cab98ac23cf3930ecf994a5488dcab98ac22729961f0c19395f30f846bb3244f3b3eac7ab122cd930b4e9ccb62ca6591c394cb0f85a852ae8c1474788aa166f29b113354664715bb6a859a83ae7323842b9126db9f3245b956e4cb872c883222480082)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p126 : b126.all test = true := by decide +kernel
def b127 : List Entry := [(1,805372184,26,0x10274e9d1ab7ef181617e7d3852e1e9ff91816137fe460584be466226f8f9682b44ad0a3460f3d3af568b06c9da1b0ad182578b1b3a768c1b08c0afcda70e5cf8f9d3e7cf30bc553e617862b72a9c29712ecd9f161e0c19f1e2d4f18361a8c2c6c2ecd9f2a5c5cb9fc9848f85f973ee4c9ba9130bc3954617849f3522661764cda9322c391132e0d4616361a7526617849a72e1c8d4f185e1767cd8b5a2428d195e9c1ca74c6c216be9926361c944c6c2518992a449bf367ff9de1b0bf3e5e0c1ad16baf3e369e4a264e127cd6a1384d984e219c34a1385c9b7260cd7ca5794c24d79f1b4ea7944f093566d79f5e3459528444a70a9cb871e7a9d3af5e749cab449c225d99762c7be3c7ca91373a2c19cb46091b3a73312d1a3028f6c78bce9d9198a0ad12b428d183e7d7d32c4d8a151ef8f9e9d15b95ca7c415b9f1ed8f1726983960d2e5d6ad3ffaa60b0872ef8f9ecaa982c25a7cfad473a91270917665d932ef8f1f1a983a62c1849b975ab5bff2a82c24cbbe3e7b2aa60b096ad16caa76b0ad18367689170ad1a14ba60eb8f262c184d6adfd95058570c2ef8f9ecaa982c25ab41febaa7c227fb2a9f0ae1815f9f2e983ae3c98b06363ea2f134716161ad5aa50b0b0942ef8f9eaa62c2c25afd4fb45e13f5e7d95625c306977c7cf260e98b061346a4715faef8b1e83ce7523844b50a5ca917665d9f764cdc5a85c55ebe5562265aa9c50b0d53e20c5d79f2a1578d5e1c78b1d3a7469d278b4c27089e0cc465d1882b44ad0a346071ee8d9e972eddbad16a9c9170855e357872ef8f1f32247d683468c1acd4a052aecfb930644d6cd4c4d4a94225dd1e375ab54a6282d42b52254a17af6f8ab13a3064bbe3e7ab5176673ab111767cbba3c6c58e644d106645894f9d3eb4b9f4edd6e14c451b957260c911a25b932ef8b1f746cf07ad1ab5b83fe55bd844a70a4df9f2e1dd1b3d4edd38b94e88b842b72a45b877c78f97930672d18146ceaccc4b468c12e8f1b9d9198a0ad0ab448d196f8cb13a3065f1f3d25d99cabc425d9f7478d932c3d50b441950e4448502850a54e9e58d8a7a91a24fce30bc549858d8468c9af1858d87830b1b0b061636130848a9327c6291a842890ee8db62c7af4e306c43178d766cfd9b284889e06c465d18746cf5eaf5de5531b0b122549ba367979f5e353854e5c3ceab39830b853870ba1988ab6295d79f5e1c68c644db176c78b0f175e5d4f96361175dd93367efcfa97486c2cc98b372ea7cb1b08bfb3486c2cc9bb166cf97bf2efa9f2f08b97f3e90f8508512ec9bb166cfdfa3c672a584acb9ea4689762ccba312f3a922f08b42248b3266eafd9be96196844bb166c8fdb2896128dcab7267d3852e1e6c5b15486c38d8a8d849d93a4361c6c9c6c24ecaa71b08b2e56adfb2b955c26d79f2a9cbaf161d091135feb271b09f9764e90d859933765538d845a122844974e1c2d7976d49913fd938d84dd93e20a5d79f5e2d7871ab860f977f6b2a2f0ae193e6ae1884287523449716e8dbe3eb879eaf5fed31362854fb226983b62ed8f161c18942a55aba6362aec4a913ee8d9ebd5941b1146e55d9b3f66ca1124781b1197461d1b3c5c9d2ad5944f162a263612a52abca26361e144c6c2c2898d84c2112c4c9f28c4aa10a45d1b3d7a7cf78d2c6c2a448d16e8d9e6e7db954e1538f2e4c3ce9f3e7be662766db973e2c3c79f3fe7cc1b0bb362cf97bf2be60f84fdf9f4ca69985489166db9f2f7e57cc1f09f6e5ca879f3fea4c1b09f16844a50e1468cbf59e50d8558b374f27d31b093fab286c2ac59b3f16ae9394361d299c6c22d089223673ca1b0d3b6c4c9117fe938d84db726dcf956c5349ca1b0d3ca74c6c24d59b17a4f88ab628848a11214bdf93c57295846d6c940e1aec4a91764ccba314f2ad32b09342444ab166e6fd5be561a6848bb266c4fd71856118bc6af167d3854e5c38fa77f4cae4f0b62972788665726361d32b93c2d8a210a1d895223c9ba36f8fb62e78b4d9a84289ad4ab58a62b2550dc294295284cbcffacc47d3072c3570c542d70f5c78706b365091131af70362e227c6c3c44f8d853971e1cf869d1a770662a6564cc2a44a50a346071f4effdc44fe13e45b170cc899697c338adfdc32961fb8c458fb126457061f3fee1f6709fe2cad9c2b862e0c3d48d421509112a858e32e8c3a3ce8d921480101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p127 : b127.all test = true := by decide +kernel
def b128 : List Entry := [(1,2684420376,30,0x102341833a74578cc4f1e61386da9e3308b356aa60f874b4c0b0e99da661664c9177850e155a3460fad5a2bca62d5e507c3ad6f29847ba30e8daa166ac50d1f0eb656a61562c7bc18706b52a50ba224288899d5a74978cc56d4f1984d567850e0bb4cc559e14382568d18493971f5a756d5e50cc2f0e352a506271e5d11214143ce9d2ad419306d393044cad1a15589371ed3cc170ad1a16678c1f0db33c6610b16d98c17085df498cc254e2f1a1db146c5d913242e2e53181610f95a605842e466227056895a146be38c891a183e0c18b1e2c7b75b679584db7265caab163c6cc5123e198d287c34e66ca1f09bca6287c24c64c8943e16e55b932e36de55cc5612733651385c99363e9e53263e126acdc5be6447c235b956e4cbab1e2c391133e7c79d0755d1170eb9162e1666c9b628d4a915a246171a2e49e5122e113064dbc8f285c2c4a93adb3cac3956795849b9306cc915a316891b06d49b793cc278729de630975a334cac630bc28b461c26369ae89e2e12fde478b849d36a5d8932b4e75d1170b52a5fbca9170b12a4d68c1a64c11566d589163e74f8326678c2f0ccf183e1ce678cc25dc98764cd99236ccf19844e93182e1996307c2dcb957850e0b83265ccda2561ca6287c2ccb937260d99be6447c395f30f849eb7cc8e16e4cb8b4a548ad123464983269ccda256137be5315849ad18648a52a3663ca270ad1a269ef94c9e126acdaf1aac48b4e5c7870b4e9dbb9278c8c27089e3264cc33f8ca6330875a3c48d18d8a3e38e8c192e464f7c64ce1336722714e8f31848f843ad0a32e655a64e16c5ca2d0ab460f1a478c994f0f7c649e18bae508b842b70ed8a17625489912e8c3e384dd1b542cd222428b4ab54ad3cc629d260f363cc6122355891ef061c30ecc93362e0c18b167c79d52e88d872a8b1b0b3364da9418a4c97175f23c91b0b1324e75cf1b0e539e36126d4a17a73ae88d84bf795436126acda9322d68c1e546cf973b96d1270f39123e1665c9ba3031c993636b45af93ca27872ade5309b5a338cac530bc30b461c26369b689e4e137be4793849d3726d893334e56d1270b9326f7ca5270b1324d68c1a54a272e3e745a9e307c353c617873a9e3309b6a51b932f52a60f878d2a330bc30dc9977850e15bea44bc395f517849f37d48e1764cda93234645a7be5527849ab369cb955e3478b0e444cf9f3a0d39d72c6c25f2a8b1b093235e75cb1b097764cdad123068baf94e30b86b653a63616a44a152739f8a5c99d73c6c2ec99936b448d833ae30b85a952339e30b8568d122cb8f9d5bc794330bc38506272e9c7870a6a55ab51e7cef1e60cc2f0e0c1a160c19d83c5c3ccef31879d276309c1ae4c910aac48f306c5d3af4ee45d32305c2174c95330cfd32a8cc22d68f0a3463a30f8e1b2a462efa64ae12b5721714e9751858b845ad1232e653a62e1746cc2d12b460f1a474c954f0efa649e193a65093844bb16e8c1b62648950af8e1334d8a362e98396444910a0d4ab5a8306b51b4e4c196a54a090acc89b2e4e0c18b1e2c7b75b6ba584db3265caaf163c6cb99b487c2cc99bce6487c2cc9978b6eb99b2709bb6c49b93664aaf1a3efaa61f0af1e2c391131e5cf979b6ba58599336344c1a9748bc2cc991a9748bc2cc99b5c5c552e58b8599b66449d4ba42e1b4c1648b871a8b1709930ccd936a51a912b7d951d8568c1a24597aeb8b8a0db3ae2e112cc8932f5eb41b4f245c36d498b8559b1625a91284e0ce7922e1b6a9c5c22da9412d48972b2e4c1cec6d2c2cc991326d78b5a246ae183e5cb6c9c533648f8599766449ccda44e1aca1238b8719891f09528ccb937261c91337d931d8568c1a6c4df54c5e1bea987c37d532586faa62f0b3364cb89bea98bc365531d8568c1294a8d1726dd73364e1375a6509170db3244e1c6d989c24da912a50cae189cb895e3578b1e1c292ad5a2d53281610fad4a0584297ad05a916a14b95292e5dbb9478a9447091e2a654c35f8aa6530876a5c89528b863a30659131e25d1b24f8e56a94c55a0b522d42972a52cf15325e13346a471568f32888f843b50a52e675225e15c3c6350ad4a172a47be2a2f0c5e2da85c2157875c307a91a644ba30c89ba3649f1c166a956ad1e7d8ba82e16a5468599e507c3accf29842c5b26505c216fb265308d38dca8728b861726b87aa168892a342ad5a83cccc05844ccdb0161aa6602c22f99980b0890a6ed417245c893664c478f5ee51d26611c2474998570dbd2a998c22dc9b2264c2e18d8a15644c7856c5c9479f1ee49b26609c226c998370dbcac998c24dc9b1264c36285d70c1aa85855c3d11214f8e5a998c56a0b922e449b3262ae932a3e12b4664715a97330897845b91262e673223e15c3c63912e4c1b32477d261f0c9d2d989c22578b5c307a51a542b628c89b62e4a6d931a3e11b2662715aa7330993849b92262e573123e16c5ca3922e4c1b3226fb26370df64c3e1a364d0a3848b726d8a171294a8d0ab862a16b87a22429f1c0ef8d16a56ad4b9f636c1385c991a26a7982f0f353cc611326ca9827089beca98c234e3b322cc1b272e7cbb916ca9417085b2a50dc35f2b2a530936a5c29528e8c3e386c6898b7d951b846cda85c55a9d4a262e126d4894b954e58b85d1b30d48b5285ca89b2a34bc37d9517868d95428e122ec9ba306d49912342be382cd2e18b87a60e889221498b061c0a3428518a1f14f4a342d5955287c256aa12294a851ed8a55955287c256aa12294a85ab2aa50f84ad542452950aacdaf1aac48f6c505b62e1dd1a2428b4a8528b1b14f52344d9a592c6c266ca122a4ca91a247ba30e8d8b246a93c914361254a3a6362aec4a911f3e73ca1b08fb36509113d8d88c8b2ee8c3a364dd12342a5429458d8accec96361323dd1b1648d52792286c24a926362b33b298d84c97746c9ba24685212284485950a54d94d2c6c236ca122a4ca91a26cd2c96361336509152644a72ebc68f7461d1b1648d52792286c24a9559554c6c256ca112c4cb12a465cf953286c28488d1366ca1124716531b0b122645b72a9c7977461d1b26e891a153ebcda8a1988a557850e0c26848a52a9cb8b422528d4e3c287854932b15b62648cfacf286c23ead542442ee5622a1cdd5c554cac256aa10ac4a918f3e94ca1b0a122342d5aa84291c554cac2c48950eeccab1eac49b164ee4f9f4f2b9333093746c587b8cc43e9e572666126e8dd5ba554cc2556851e3463a30f8e1a6c51b1714d89160d0a146487c55d2950b36548d1f08d9a844a51a14bcd952347c2366a112946859b2a468f846cd422528d0accdb72acc897261ee47ea6607c21db1730d8a3e385970c746892e1e2a14a48bc56d499135f35d21b0979b350890b7a5886873736948d2f08d9a842a91a263cd48d2c6c2350890b366a10a26948d2f0a912343bb32ccbb3226c98bb95ebcbbea50bc22dd1b261f65311797b54a17845ba3736c9543708d6a14b9528e8c3e386970c6c5892e1eb85061c80101)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p128 : b128.all test = true := by decide +kernel
def b129 : List Entry := [(1,8421526,24,0x1029d3932a8c8243c5287896851a31c1c2a6ab0f10a13229489356b54a0f095727468c7070b0a7069c89326e9c85629589362c1d5ab26648245c518b895831629c1a3968b88609918da60b8463838e44993b5642d18b449d1a16cc9918c6aa787fc634f0bb3e7558314ecd0b375ab4ac6e286c22b2c531b0ba36e851a3d5a42e18b851e1c1b4cb1630e99629e1d32c55c3ce996384e9b39a658a7874cb15b0ba3c6dc1c34584dab58a78b14ca0f0c8b9330ac2b870c56245833c2ae48ffac55c229c893cecfb93a6dc1c7068c9526c0a3024c0890972e8c9a54110f14a1e26a14a947070d661e224348d095428cda52343c235c9d2a51c1c1c49c1a7244c9b97419926644d9307366d1a9411171462e2660c9927068e6a2e2284686b4a82e128e0e392264ecda0d4a352274a859d3a96d4a43612555258d85d1b7448d1e9d41b146c48f160d6554b186caa92f0d95526e1b2aa4ec2f0f1d3672caa92f0d95527617478db8386875ab54978a73c9163616c583595525e11c0cf12b943fea9370927244f3b3ee4e9b7071c1a32345a818a05281280808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p129 : b129.all test = true := by decide +kernel
def b130 : List Entry := [(1,8421654,16,0x166cd9b16ad570144e1562c530284bf2715afe06c9c3fc7013849ab064958a17556857a546bc18f0a3f3e78e5cb96c06138568d18c0914fc9c573f81d270ff2c04e12ab42945a306d3560dd9316e853a24fcf9eff8809c347fe34830b42855d931745e95764de8d762cfffc408617851d127c7cf1c3424e9ba766ddab71c0c2786cda562848316f0e1e3e749d1a54f4818570e9030b61d206d8c2fcf9e3a0e9e8ae2b2daa4878558b1217481b5b0bd3ef0f1d0670b15ab8c0c2b84ad4ab940c2d87281d630bf3e78296ad8c0c2d84b7f8c0c617e7cf153b574c6057095ada6502d84b3c3c74e13374ecd6a996302784a9ec93c56728164f0ff9409e17c7cf090658e93ad728e9940b612a76e7f940b61767ce932ce8f1b7070d3028c0918b56ad5cb97406158570e1876dd3e29819c2ac4831757fe31830bd3e778d3183095645899c14c0a1e256ad52a75c05078558b065bfc602b0bb3ffe301585d9f1cec593147ae5cb9f998a0792330ff3406612cb832e143aaad0af4a8d18e44bf3e78ed5d31815c256f7fc690612d57fe20170857a34f3d3ef4a9d3956a7fc63061767ce322c76f7f8c0ae1ff1c474f3b3ecc1bb16c8b1526c0a123772e53c60653c24d812287ae53c60693c24d812294f2c604f093a9ff18c184ab22cc0a32264a654e2050cc251f1618f873d1af4a9f3c76e5cbbff18c184a947448f5cbdff194184b3024529ffc401e106e891e3aecfbb16ec99be19c57f87f11fa78c0ca7849d5c60655c255814644c93e2cf873e3e784d5e05c503480b869d64e181b22cc89920e169e30349e126c0914abff100b842be2cf0a1e7a35e9f7a54ed3e03c503880786ad64e182b42cd0a940e0eae3038ae12ac0a12a7ff1007841be2ce891ea7ff1007841d5ff8805c215916605093d1ae44bd2bff188f1d767dd8b764cd9c354ed55a996302784b1dc53c56b18154f0ff8c09e17a7ce8a0654f13ab729698c0ae12c7ae7f8c0ae1767cf132ae4e9b6051c1c6049c1a3066d58b56a969036561d2044ac367481b2b0bd3e75589560ca8b7c38b5dad74050d8433e2cf873b167ff81b2b0ff1c0ee1b298e0c237f8f10756245bc18fcf9d660d8952628f1c3766cdcb96c06138568d187add3e2a81ac2ac503175bfe32830be3e7b8d3283096625499c1276e5cb9f998a0751330ff2c06612ab42ad1236b2e0cf8b0e18e853f3e78ed9e20449c356c81c470ad18146d6ff8d20c2f8f9ee34ca0c258a89ad940b2384b7fc408e17c7cf56ff8d20c2f4f9ee34ca0c258a9d3952b7fc65061767cf1cbbfe502d87fcb11e3aecfb306ec596625499b356ae5aa5ff1a4185f1f2c78e393a6ee5ca9ff194185f1f2c79c9b3b4eaf1038d61b7778a712912345be3ef8b1e0b6f8a606b0ffc530613cf46b9122de9f3a0eed5e2981cc3ff14c184f051ae44bb16ecfb93a6ce1a625589332c0c3028c0911)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p130 : b130.all test = true := by decide +kernel
def b131 : List Entry := [(1,8423446,9,0x1024589162ae98aa5612b698127878a5a726d812624d89560508da726de1e7851c913a64648b16ad55715289c255c9d36c0a30224970632b8f2c1a3071c154a9d3a3a3648784ab9334746c90f0957264383365aad59169448b8455a4e218e4cad1a14eccad234c4a2708a3da1388b1cad5ae3091b0ae1c18f699624e12c32b569571448d845485c2970c1c18f699624e12c36e5cb542a995845393630f3838e4e992a4d81260518113122458ada64b1384b596045e1d2965d1b7875e143c729dc7479c9d37898513849dc6051c9d726c8f06144e1395b2996270965c1971e1c66ad560508caaa056195530ac2d0e14955289c2c4cb0284655714aa985616870a4aa944e16265814221cadc587171e1cb42ad3a3450cbb30c2715ae984e1b55309c256d271051c30eb028c08d1a772e2d3a31d1e3656a56cb14c9c2e8d9e2b56aad3a174cb1270952c4d81460446b838e0c989122b53183c4b8755955243c32ab8969d1a553850e0dd1b0ce8f0a6459913605181118c0c123442850a13a76c362d92c5b5490d84d6d1e2660c9876c5831eb169c9b3351d8ae6d6547616c5acab10d381ac5c7274cbe3878d0e5028a1222a0c281880808),(1,41975830,18,0x40a1412471288e2e14491c270d58b53a64913b08e503051cb93a65113b08e502864eaa644ec23a72818a870a3869b1e6c18b5cb1736512470b62c7940a3432f7afa48e13f3654913708d7830f5fe33491c26f87d24709fe36491c278d342c71a9d6a14adab16a5d31a45e116a04ed7243615c383362c7940c382a5f75465e1172d409542c5322c6999b660c994232a5cbcdb483c2cc983363a6cd99552c1d86aa5d630d54b05e17e6cf9e1d3acaa93b08e7879e1438742ce9db5290d85b160c7acaa9630d94e2383868b9d2dd1bb955271785d1b295538868b1ce8f38386940c502940930224489160a2715aad32c51384b2e0d5938819b5c78755c55289c25569d58386daa7746995849ab06b871e566c59cb94f8ac90f0ab160ce3a3ce8db22cc899a605060a60444b03080410),(1,2155905046,9,0x102448b162cd9b795ae938589560509b02444ed66144e1acb837c4e22c3ab271037479d123670d18562b571851384f566144e13672e5c6144e13d69851384ed66144e137c1851384e1ab559851386d56e144e1605093922e4e9c3772e5ad184e16048a392276b56605097dc4c4e12c729d6996243c2581bb26e8939226cd2e3cb830e3362cd5955289c25581422b071cb957dc65570956044a55aac0a11c6554ac2c48955838e195a756851b62cd3ef28d3c24d81222a871ab54fbc634f0936044953a6c0911c634ccc2c48935438d291a6559b560c58c15469d3adb243c2ac5833656ad5b5d245c2b46853b5ab5ac53289c2f2650d8570e560c58ac5e606c32170c5c28748eb4c55c229e0c7874e1bcb1553c323ccb14f08c7428eb838e8d9a3c1b4cb1630e99629e1d32c55c3ce996384e9b39a658a7874cb15b0ba3c6dc1c3458a93a76aab93b731a154f08c7071c9d2a289b936e0d1960518126044c10a142858b16e5b3064e754da27611ce8f66da48e16859a9d2b5b6887841b3266e74eb2f0eba3619b163df5951d85f1e1ca468b386ad5c973734450f0b52a159930671c9d34e4da91aa459928488a818a05283080808)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p131 : b131.all test = true := by decide +kernel
def b132 : List Entry := [(1,8421766,17,0x40a142a54b972ecac62481468c3d72f4cc62481870c9a5604c334ac198464cc621cd831e958c435a853a58adbb76e37f146fb09617c58f46fb08e17a55e1e3a7d983164f3612470b3266ce54b952ddba9f611c22cf953ac8996b73a7240c32ca913b0ac18385d4ad3a5b30754789983163920c0c559162671d0a7479d1b3552e54b76e97d84b08b3e58f312656dcd9a9028cb2948dc2b060d1752acd96cc1d31e2660c58d4830296625499cb8e8f383869c897275c9b326094dbb72ed32be6e13f49b885b936e4498323664d754449c2e4c899b33a89385c991258758d65611c2635a65370b912e4c191a766cea1b5929b8493c307ac9a53708e1b3b5b263b08e7878eb42c726dcb929b8a56314ac226e1bb2bec1b84f93746dd1234e4c893079a161ad4eb43855206481520c28122448952e353a56a5de1c585c375f1f3dc0b88d19d6d585c2f0f1db3c5230b84cad12b072d3a34b59b36b648b86d6c9170f16922e1344878819fbb6958a7668f8b5a3449b624da9d6264a9c0c1581860486302880210),(1,8423686,20,0x102cd9b3122c48a6138ac544e25c28d0e68703b42c18a8c993225aa89c5ada48b85a1514683342c39e1e396938860588b462d0a3449b3b6ad5a891a24630ac5495896891ad0e0768542961932644a4ac5b5c50d85a161215a151af0e9cb8ac4303445c317061c28d9e8912e4cb932aa712e1438f2d1234e860b4e9c48bc6338784a868dc6538784b4e1e20c16e5dff8c43c254f5eff8c83c25bff380f09e3a1c1bb3e6f8cb1530f19629e1766cb719629e1766da162a4c644ab11e0c3a1ab447830f53a73878938706ecf9be32c53c2ecd930c15a166854e1a32c0c3024c08909b3664e7878e50a3428b04e2a89c4e851a68709b42c48a988b32248f843b52a447507261c91726cc893b3a750a542930562a4ac4e449968709b42a44b188d2a450f843b62c4a83a30e893a366851eb17286b6526e172248bd2a74cc7a146c9520f0b42c54958c221e1a43c4e44992363068786c60e0f0f96301e13c76a60e0f0d8c1c1e1747851ab29343c361c68786c4cd0f0d8c1a1e1746891e7245c9d726c499260ec9a51f0873142ad07860e92ad41e183d6238a9491370d8962e2c491c269c9812663c63e20ecc1b3364c9116859a1538386a418903240a80804)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p132 : b132.all test = true := by decide +kernel
def b133 : List Entry := [(1,8429830,18,0x40a142a54b9725616330cd2b0b611c9030c6a14edcbb2b0a9985f0e3f2b1883a40a323b09221e1664c1cac620ed429d6c18f162b6eddb8df60bc31bec178637d827089151bec2385e953b1bec2585e1d7c58f1fb71bf8a37d8470bd2a7637d84b0bc3af8b1e3e1d983164f3612470b3266ce54b7530b2386724181985913b0a60c385b2265adce9c9030cb2ac4b060e175aa4baa58cbc22d9839c906261c1d2052a199162671d0a7479d1b352f3a520f0cb7428d33260ea5ca52c56e97d84b09f2c798932b4a58adfb4be9613e5aa55a632c5c334658f843a40c159832cc4a933971d1e7070d0b7225c9d726cc98233af5cbd654f9d84fd476216e8dba1460d0e8db4aa0f8651f14e792287c2e8d0a06543d8dac612c2636b2a3b0ba14e8c1a1c7a7508db5928f843bc3a45e186854f58762b12c57ac7d23b0d17665991367c9d0b3613884d89227618f2c670f843b3064ccaa16e8d917460d0aa1b5892386c4b16d624761dac48ac3b591a5859831629f1f666c9bc3a648bc30f8d1e685471c9d72e47b2660ec365531d84d5933076174685039a5387c21ce9868547363cd0e1648312054818a048912254a971b1e2c56a51b556f7fc4e2e14c1c73d3e74d99644db1e6468b59bd66f7fc54de1b3ff15138448b5c299131c6cd3d3ef0f1df78c55c2f4e99b56b4b8c2b0ae1c28db226d8f323458a9c181581860443302880210)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p133 : b133.all test = true := by decide +kernel
def b134 : List Entry := [(1,8487174,28,0x1122449936edd9df140c2f8f1f9c5c40eebea0a0617c78fa70698b073366ed97d8240c3f3e48184d3ec12061766859b3ef0f18bfee2f8184ff18b80617260dd27c6b6c52030923d7f17f11fbcecd3b3e6f8db1030bc30f8d6d8e224789996a45a162a2759c5030eaa0a0614c583bc3cd4a9d1d394286030a830a061bcfa830184f87356af5a7d8280c3ebe50184cbec14061766459b3e62ffd93e0613fc64e0185d18377f27f11fbaeccbb3e6c99a6c48b0ad94180c2d8b1e506140c376fdeb1c500c2e0c1a3666c7d40309f4e0c3d938a0614c1cb6d6280616c58f0ebd3be30184fed38c0613cd48ce3620764e301847250ed0b15b2f0c59d51c5fea88185e9f266de1822b44bd32d4a9d1a182948912a5dab7677c5030be3c7e7171032266ed5baf9828185f1e3e9c19132987072c60c28186f3e60c0613e1cc185030ddbf7b470c030b83068d99d1f300c27d3830e5ad4ab491830185b16242cdf171806134f0c5c614061e2e300c269e18147ab5abd69f612030fafa406132fb090185d99266cf98bff54f8184ff15380617460ddfa9fc47eebb32ecf9b166896938a0614c1cb2e14b8f0e2b664d9b51140c2d4a91166f8b45030bd2a65e18b49c569848186da89030ae14385f168a0617a54cbc3025e1e3b52ad9bb65f611030fcfa206134fb088185d9a266cfbc3c62ffb4be0613fc52e0185c983729f1aba9280c228f5fa5fc47ef3b34ecf9be2ea40c2f0c3e357538851e1664896bd3be30184fdd38c0613d38d881e938c0612c943955a2560e5a746860b66cd9b55944818558b15c2248186ef0f920613ed4295897787d10309fbdc3e30184fb42c5432c1cb428d344449bb56ad70914061bdc3e50184fb60c5a25ee1f480c27eef0f8a0613ed0a960ab06ae0c3890a377f87f11fbb7a24de2a240c2b85090d5b8c5203092e31900c219a910a39a162b7a255a51340c2e44910d3b8a4a0308ae29900c2196890ad0a9658386bb26ec5bb3e6cd197861e1e7874a0c9b36ed5b577881f7309f3ce4df0e62baf8f9e726cd393044cd68da5901386b6964096124f8d197c7c7250e7b42715d7dc589c2f8f1f17a40e2d86768562b7a47015849ab06acd8b14f8d3e3ef871e32943962a252060b3ac81c370a40a1aacb02a6e12b1aed59da590158453e3444cbe3e5928748192950a7ac73159038c61bf63f88fd50387617428d9abf63f88fd30386e17224db83464c56b12c56edd30246e15224599fec812c26c992ab2c0a9b84aa40a19f1a7c7df163c386cd8b55127140ea24e1b703e89385f1e347f98112709b2703a89386dc0fa24e17c78d1fe60449c26e04491f0a3064c5b932443dbff4809c26de9fd09c45addbd32809c3a4048986f696404e11c1897fa404e13c4cd7fa404e136f4fdbb7940b138591226f8f1aff4809c26de9f2c2de992a2674e8d5922b15be2048ac267a8122b09b26483ffa405617c7cb46ad6f88122b099ea048ac26e048a1f0a3064c907ff480ac2f8f961759d127c58d3c3028f569a058ec25adffc590617860cd6fec812c248dbe34f8fbe2c787568dfe964185e9f1c9439e9d340b1d847597863fd311b7c38f3d3ed48bd32943962a903059d7aae96408e12298396481435bff8b20c2f0c1aabfd9023848c6ff4b20c25928748182ffc5906134f0c1b3cf4fd5b11c56edd5022761542859afec811c26c991ad340b1d84b240c16dbe35fd988d9e7a7c73d32f4a8d3b36746960347c21cf586e2ab64089b878b20370b930648891c367459a0387c21ef7164076134f0c3d32f4f8d1cf0f1d685920668552052956b46960547c21cf4dd15c5a40a93878d20570b930648892c56b459a0587c21ef71a40b6134f0c3d32f4f952cf0f1d583920658352054850604)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p134 : b134.all test = true := by decide +kernel
def b135 : List Entry := [(1,8945926,17,0x40a142a54ab76c716470dd7c7cf588e21c3520c48182cd612449c226c6124708dd58491c2167595227611ce853a3669e0c7878e9638c258ae5c615491c29028c6c18f5c616491c29030c612444c3e30923846360c79a853a5ab30aa48e14814330aa48e18d630923847250e903251a15e0c3d79e9f7878ee8c248e12c72e54b93985913b08e48186350a58edfb2f938bd7d12708deea7d1c22c49fb73aca913b08e78305b50af4f9d38e853a3ce8d9a2b52a5e7d2c47e6d94a46e11af061e2a72e54b93585523708d48146360c54f5fb4f958be7d22b08eee97d2c22c51fb736ca523708d78305b60cf8f9e385ae3a3ce0e1a7225c9b7274c923176c308e2d5d611c33ac6113b08ef35611c27869a30766ceb175f1f34f0c1eb11c4386ced6c44ec239e1e7860eb42c726dcb97697d1370b9367cf3912606d8b9435512470b62c49c9b3c69c983b36746951347c21de183d61b8a8589226e124e4c091c366b912f469d6858e199b72e468f64a687841cac226e1726448e94dc4c2268f85c99121cc1e68586b53ad0e1548312064814a048912254b8d4e95a96ad65722561e32b8ac265f1f787452e1c7b8c96470f196232f8f1a2d66cdd7dc6c9c2d9848d8570e7c58f7195a4e1347eeda5629d9a3e2d68d126da9d6264a9c604981818182b02880210),(1,10518790,16,0x448912a5cb96ac60b8568d3ac0918305c56a55d1982e116632b8c1709ab8cc4293830ed895cb38dd49984cb0237158aea4c2b08b746852d126169d6c486ae1c78b4e60c2e1ad6aa9c61709a60609693ac2e1b4c0c12d2a9c5c268b2e14b8f0e9c5c40eb5ee0c185c2c0c1a25a2c60b86d5ab8c285c228db226c0c323448b4aba3305c22f8b8c1709ab8c285c3c5c60b84d0a7875e183d5ad4b936d448b844cbb6a245c224cb2266f8aa31708b34b853030493165c78727061ecd96044c4ae2ea4ac22bde29730fbc5d4e13ded388f8bf78a59c3ef14b987de2ea709e764cdfbc623fc538859a7060cad12b4eac1c34e05181acd9b362d3c3c729d6e921e188b42ad183558b07962e938622d0ab460d762c9d689c5a48b8568d0af06066859e1e386849d374e9d2b51225ac6e30ac2b870a0a31b063cd0e16e31503c3c6588784b7fc621e13cecff18a81e1e32c43c25bfe310f09e767c3bb17c078ab7188c1e189371ac90f0895835e1d189c28e0dff188784f3b3e1da16762ce1a066ed5ab58958a22e18b830e14ec5ff8e23aecf9e37c658a785d9b344ccb022c0c302451004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p135 : b135.all test = true := by decide +kernel
def b136 : List Entry := [(1,41976070,24,0x40a142a54b97a6616570cceb0b618eb2488785993067e56161f0873ab068e4819205197264ceb02617c7e5607130871dfcac0985e9f958c41c69d79854cc335854c270893ec24899863b03e20ecc1b3364cec7612443c2cc983958c41c6c7612443c2cc9835c2a663107583470cb8d4ea41815b063c58ad6bd63092386c612470b8c2a961bcf4f9db25612c2352052a4c724181a74cc2c7611d3985912b0b0b2a5612af0eac1a9028a583864ebce30895862bd1a75c6152b0bd3a54fde71844ac315e8d3ae30a9585e9d2a7c5a60e9028a4c3920c0c5aa559cc248958455db7646c23845b3069438d7c7d99b26f87240c14b30aa48e18d630923847250e903251a16dc6c2a9618de612c3646c25847251a90305615487c29428717ebec2584fb306ccd939dd68c158453e1cd83162af0ebc1878e54b93985913b08e4818632265aa559d65489d8473c187674cb227611c903052d5a7549227611c906240a1a74cb227611d3920c4c3834e99644ec2392060a58ad69d2d983eeca8ec22c72418199162671d0a746dd1e344494ebd722d93307611b3318839d6854b0e993982b152c628ec0f883ab06acd8916286d2612c537cd984b09ddac612c2349928b42c998470911b331883b42ad89161c7a75c9a713884d95307611a76a3b10bad330b1d84b3a242874ea553099d86a6133b0cba98389c225f1f220c9d2eea60ec24c5be2c39d0a746dd123c6a74d7876b55b1138dc24493c3a3473c3cd0b342a7120c481920528122448952a53a73878b1a670f0ab12ac50b4e1c19bcb1616c38dcc198570e3d96388d132c56b5aaba62b2b84abc3a6cb3c3ce0d1c604581218182b02880210),(1,276857094,16,0x112244a860b8aadae982e1972ed30a1708a374c660b84599b4cc424ed3baea260b84ef0b182e1e2e305c279c9de0cc468c9bca3305c24d81860488a7061cb18362a71a660d849d3b366d331093bc6260d84c9bc63306c24d818249c187a74cc1850f0a70e0cde9962661276ad69718561146d8186469b1e644c916b364c2715ab6a309c26958a560d812624c59b12c0c3132d4e912b5aa5ae2a54cc3c5b51984ef18d466132698186044a929d6305c3698182554e60b84d4e2e207a4e60b84aa60e5970a5c78755a966d5ae2ea4cc2b871eb5c5d4998570e3c2d89337c654b3878ca95b0ffc654e13cecf9be29c42d89334658186048b11b365818238d33ab858913366cb030471a67570b122641a50e556895a7468c0c16cd9b36ad56d944e1562c53f3e7a8c4a7c564878558b0619a166a14af193a4e1767f22711688b462d0a35d8b266849d376ad5aa5129f15941e1562c1856855b062dc62f1585d9fc4ac45622e18b830e762c98a3c6e9f19629e1274f80f14489562ffc521e15a2469de31543c3ff188784eb42c54606895bfe140f09ec8c143c3952c87856891bc6b90784e96e31303c2946b53ad0b15189c305767c383762dd933668cb030c09302251004)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p136 : b136.all test = true := by decide +kernel
def b137 : List Entry := [(1,2155905286,12,0x102244a952e5cbb73ca99858117068c986c48f599366d758330e56ba661346c5b024629e36a06617260ddc6c798182589988999b4cc425a913b72e4eb182e14c1d81230d489d5c7875cb93aa60d852875c38f3024c08985a746962b527306170d5bae2c60b878b8c1709ee32305c26989360498183246d74c170f16982e132e9848b878b4c1709912f0c3c3c753830e5acded1654cc2c09167069e1e31ee2a9984cd9b36b6613858933766d6cc270db5184e134ac52b06c0931266c58960618992366d27159b56d461384d2b146c5bc3c25e187a65a913a56b54b5c54e2b87ee2dab09dfb8c6ac264d3030c0895256ad30304becaa5b0b22468b2e14b8f0eab52cf14b8b61f78ba9c27bde32a709a32c0c3024588d9b2c0c11f71a55c2c48992ab44ad3ab070d38182d8b366cdae984e15a3449d366ad5ab573c6158570e1478dd3a7162718ce1e10c5637194e1e12d3878830589562f14a81e1e32a43c2596891a778c550f0f18981e17a34eb42c54356794303c3c54a078570a1c7b23050f0f192c1e1e32303c2f871e1bc6b90784e96e31303c2946b53ad0b154e1828706ec59be32c53c2ecd933466cda787aad69e4185c34e48d3170934e0c3fbc4836158386860af0f1a32f0eb42cd0a9c60618126044a10a142854a9765616570caf30ae15838f0d75858cc333ac2d8473ceb0661f26758c238f5ef25798c27960e1a76e5ba98591c2e850b746d9133ae8f1ab96e96154b0b9122dd1a3ce4db126e4e992c56ad69ba2ca9385c991259e1e2af0eac1cb069c30488a40c902a42880804),(1,8487298,6,0x102e5cb932a42da5612c2e8d125c28aa62c3aa42ba560ac2e8d0a6c4930e2d2b18a13a24e853d3ee8d9a7a64a8d3078ecd9b5512715bb729f44e2708e7d1289c363e8938470a7c78d1f84cc933066c9dbb739f44e2708e84fb889385d1824ac1aa1c29f1e347e12b14ac19b850a3751270c6fa24e18d1289c2b871e3f1a248d85916747950e3448542664958a07cc689385583364c5b93246dffa4a4e136f4fdbb75b49491b0e964a4e11c4bfd252709e266bfd252709b7a7c5e84e29da4a5138615b644c92b066959b15fe929384f3d3e2d30e2cf4c951276ad5b7fd92a384dbd3f6edceb25446c3a592a384b0afec951c27859afec951c26de9f2645e993b64aa9b85e9d2b56ad88e2ad64a9238615b542c533066999b25fd92a384f3d3e4c8bd3298b1db25c45470d38902a42890604b56ad4aa51368d8530bc385170c2698b0ea512e8d8330bc3831b144c38b46c6288f0a3c18ecfbc3a71d99262cc1e372e5d3449c576ecc7d1389c239f44c270d4fa24e11c31f1e387e23528d429d2b76ece7d1389c23a23ed224e17860a2d0ab070c7c78e1f88b462d0a7624495b449c32be89386544c270ae1c78fca8923616859e1e5838e141911a945a302f32a24e15a14e951ae4c91bbfe519384ebb3f76ed6ca3246c395519384714ff28c9c278a9cff28c9c275d9f1b9138a7651984e18975a1528b429c5a7467f9464e13cecf8d4c38b3b324c49ba74eeff5468e13aecfddbb3aa8d11b0e55468e12c33faa34709e1a73faa34709d767ca917664dd51a65e1766c9d3a75238ab551a88e1897560d18d429c6a74a7f5468e13cecf9522ecca62c6ea8f1131c2cd2206889221480202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p137 : b137.all test = true := by decide +kernel
def b138 : List Entry := [(1,8489218,20,0x4089123469d7a358c1f0a2068891a1569850c170b0662b5e3cc1987cc58330b522ec99f3664af86623a62330a1f0a2062aef995a6613af8fe46622669b123c1cb5dbb769d3440c962fa8661b98bec1984c167668dc6c6a50cc2b85077c58f1fbbde2f9985d9b3e4da913256d50c170b52a7475db2d4895a54c57697f152fa8661b94bec2984c0e7668dc6a5f50cc31a860f86d52c286613088503764cd877c69b127c38f1f2d1a35ca74ceb07841e34b2c61aa960ec28851b440d91a24629e34ce1e106d891ec69c44da912c392872a656895a746c6bbc2c60b86722144b258c170b22468cb42a5aef151c2e1b48890ae2ac4a851a335a35519c3e1442aa8ce1f0a214c8d13440c3926858a8e8d1a75ae32a56c2b44f14e25a24c9a44485076854b2c1c35e187879e1d38302daa56ad6d1b0a617870c5a8de614c2f0e184c3839b267af4eb37b8a9f6b09f36f0ef0d62bcecf9b7874cbc3030e4cbaa50cc232644e36a9ac3ff1b5585f1f36146bc3b3226d5526e1e36a94c3ef1b5584a897c7c28d7874cbc30f061c3d5298af54fa8761a9fc54ea7d4470917665d9336322bd1ad429d3e5625539c2e1b2a9cec2342d9a89c42560d78778ab119786061c89b553a9842ae18f8e1e4c1c71ab53a9d3bd95489985d993f167911170856854e114c1cde5546661caa8dac2f0c1c4c1c98c34d8f261c5910a440d1120c0a142851a7363c5a32450e1e148e287c3b2450f84f3322ccd93b9c5870f84e3a30e8dba3c683dcb8eb071585d60e2b0d8c1c5611a7ef3ec1c5613ee4d997468c1d6855b1e6870b0e140c92418902a40c80104),(1,8503554,6,0x1026cd8b56a224e2b11247c30ab44a2708a6648193a5624893849468923e1460c98b7264e262c443dcb8c138a13a24e851a3d7213cc244e16c5893ac144e185d305138492b067d59b1509d127428d1e16e4c98b7fe961384dd6d2c489c3a59513874b1c270ba3028d12ff4b09c2785bd3fa138a14385a585138591a244d59b15a593938418b7a7d3072cf4c9c2a744dcb972a55850ac9d82b0ba34281b624453072dfd92b185e997a7ca9e3a62ad5b11c56edd94a26e18509992070b8b1c470ba3cc8b3a30495831424d0b84cc933066c9bd3ef4c913ba5928d874b3116b25c41ca9c1a90a240a90604972e1d3a48938aa4491f0c4a91309c231a940a56a54a224e1292a248f852852a35c993498b110f6ad304e288f0a3c1870f5a88f30a1385b1628db061386278c184e128b429f5a746447851e0c38786b93262eff9544e13b5b2a94270e56544e1caa689c2f0c0c3853fcaa2709e1aecfe44e289162655184e16870a155a7466554e4e10a35d9f4c1cb3b326899b136ad5aa54e244aa760cc2f0e0c0ad8a114c1cb7f546c617665d9f2678d98a74ea4715dbb552897862446a502c4e2a691c2f0f342cf0c145a14609383623528d429d2aecfbb3244de5546361caac45aa8f10726685a224881a21480202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p138 : b138.all test = true := by decide +kernel
def b139 : List Entry := [(1,42041602,20,0x1022448d1a75ec96307c2881a2246855ab571850f86e8cc1f08b368818a60cc462ee56ba6613af8fe46622669b123c1cb56bd5287198510a344ad30b1c661b4db071985b60e330d4c1c661167cdb226881923152c71985912356ad36c2c6616d858cc3930b19849b04e2127cdaa1688198444951a145aebaa182e13b1aedad94307c288192f1850cc261f1a3e1da9d2b6aebe3fe3188e986c49f1a2cb851e1d1a35dad4bea0f85103252e923268893e340d70a3c7c38ebb2e5a2140ee52fb0a61306e552a1856114f8d3624f871e3e5a346878d3387841e58d2b61b4b851ec58c4632c711a64489b522587250e5695315da5fc5729631187668dc68d4307c28c1877c69b127c38f1f2d1a35ab4d891ea58c462aa711a2ca850e4a1ca8b5a2569d1b6ad22242a746e3258cc288916152f8a9a3b0a2240eda8e27089e2ac42d50a1d3a346e32587c28818768551122c2960e1a69e187875e1e38302daa56ad30a62c58c513cd985308c6a148957870c1b267af4ee1ac57a1cbe1f689c2243bc3aec9bb167cdbc3030e4b877b8caa6b0c4caa9cec215e0c3071d9f269839ba94c579f6942f0bb367caf15628954e70b86caa73b08d78742bc1860e260e2c74cdae50cc23224c9d4185c32ffe365309bdaa8d4c22c3f1b4e3614a1cabe3ef0e8d0af063c30725c3db2a94c24d30737136aa7530854c1c5ae18f8e0e3c6ad4ea70ef71954d617860e3b3e2d307379198af3ed26661766cf8de32c4f0c1c4c1c98c34d8f261c5911244291030c0a142851a7363c5a35eb12387c272e4dd92247c226c9521f08d3ac2588c6d6243e1387ade29143e16644fb3368c593b9c5870f84e3a30e8daa16e8f1a0f72e5e8aeb070f843b07141e1a58c4ac48b958387c21c69f7468c1d6855b1e6870b0e249060a48141a40c80104)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p139 : b139.all test = true := by decide +kernel
def b140 : List Entry := [(1,75596034,5,0x4089123469d92c60f85112440c553a689838b85a95226f250c170dda78bcd99872c59330e58b0661316d66138449f3665a912be6569984ea31688503c8cc44db123c1cb5dbb769d344481e2fa86617c58f43a78d460f8510a241f1a94330e58d46612c88922140dd8b367eef78be661766cf936a44c95b54305c2d4a9d1d76346bafa98ab52fa83e1440c91baa9507c3552fa986aa59530d54b0a6131552a23848a2248c99b06b851e3f4a9885871d765cb44281d2fa86617c38f4397952a0f85112141f2a54330e5552a611c88522240dd93367eef74bea61766cf8b2c66346b30f1a670f083cb1c4c8913aa9c4a850b32d48961c943955a2569d1b66cf16922e1b2d48955a3449b8d1a77060e2e1440c5076854b702e2bbf70f8b84f878d5b8c521f0f18e226881926a443b42c547468d3b8a4a1f0f14e2168818a5a243b42a5960e1a65e187879e1d3850643972f29c9170c4ca7509c394e48d86caa72708e385168c5a746e58ce9e17244c89372e5e44e299127363c50e2d3ab460dcb19d3c2e4899126d30e2c4e64c893b6aa71b0b62c78a1c1b54e60b86aa672f0ad1234644aa7505c35298aa9d43b0ed54ea613cd4e951b54e70b86caa73b08de36aa7c2f0c3e3ef0e9e3852b553c8a61aa7905c2b069c28b8f0c4c5870b972e9cc6d1309c232236a224e128b462d3a94a8d72648ccb63309c232644ca3509c294a9438b4ead18372c634f0b92264989374e9d4aa3511c252a44aa344cc29468c38d4eb52856aa632f0b9126489b991264edb2aa3c278e141b95519986aa632f0ad12346131698b261c1d11244291030c0a142851a34c9d77448a0f0dbe0ac4f0c1927f9588d9d7c7d2953c7128d993a6ffa245617c7ceab12acda52a8c99e389468b0e5a354ad76c48a0f0dbe12c4f0c1917fa588d9d7c7cf1c4a56a5891c561abfd891585f1f3acc8b33678e252a8c5934a343dcb972760a0f0cec241e1b2cc8ab124c5cec141e1fe99d8c22dc917224c98ae7283c2ac59b7c7ce9eb2758ec2f8f1cb972e3ac623173f99d63098b8e4c1b32f8f9e3b64cb1d85f1e3894aa51a1cb0e242921448301a40c80104)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p140 : b140.all test = true := by decide +kernel
def b141 : List Entry := [(1,2155970818,25,0x102142851a35bab3920c6c78a4e99578d312b0bc3074e251a7920c48502e25622acc8936d2283c2cc99b0e5add5ab17174a1f087b1448ac38d871585b1e2c371b122b0b42cf469c3a90614ab53158e2b0dceb160ac260f16c6c48ac3a6361584b3d1a70ea428906058d8aa50785a142d8ca50f843e33941e14a1c29566449b69141e1664cd8e8d1a6d6485171e195aa4de2ca52c2f0c1d3894a9e485120c0a1c74d9b4a461586d52c2c96130b8f0ed2948ac2b071c3a90a0c9b3295923b0dcea9612c260f0ed2948ac3a594a58473d2a70ea428906052d1a345c699c5c217bd31a70b428559912c39187274a58a35291a1e158307532a43e10f4ce907852870a5a346ef1b29c2cc89658307230e4c6ab12acd8bb97121418e8f4e8df70507859132c33ee2c3b0ac183a746ef8d16c290a16ef8c44c62a1c2dd1e38e8c3a366890a0772e5c9b55c917a546b91279c9b30766c59b55c911298b261c1de953b56c955370957a7469c485120c481430489122468d769ce4429b1e253a553e32c4cc2e8c1b348c59e442911207899889b52255d50c170b52a74396bb4e9c3c5b307c21ea512330e351c6616c78b0bc6a50cc2c8b3b1668da2144a9d2c5638cc36bcc58330983c5b1a94330e58d46612cec59a3688922140e3629982e16448b631983e10f8ce60b85187064da912aea860b85a953a3a34697591125c78556a52f8aa9530ba306cd23267911244281871d2e5d2a18561b54b0b2984c2e3c3b2a54330aa1c68da2242a5caa5650ec36bca58530983c3b2a54330e5552a611cec99a3688922140cb468d0f1a670f083f72c69c2c89136a44b0e4a1cad2a628d4a858b8550a1d4c6a0f843d33a82e1461c1968d1bdc6aa70b5225950a1c9439516b44ad3a36d5a444853c3d3a37192c6614448b0afb8a8ec2a850e9d1bde325b0a2245bde311514b070d7878d3c30f0e9c28302dab56a5d37245d9316e449e7274c1b970e5d372444a62c98707764cdd3aa34cbc24dd9b166911244291030c80202)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem p141 : b141.all test = true := by decide +kernel
def data := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59 ++ b60 ++ b61 ++ b62 ++ b63 ++ b64 ++ b65 ++ b66 ++ b67 ++ b68 ++ b69 ++ b70 ++ b71 ++ b72 ++ b73 ++ b74 ++ b75 ++ b76 ++ b77 ++ b78 ++ b79 ++ b80 ++ b81 ++ b82 ++ b83 ++ b84 ++ b85 ++ b86 ++ b87 ++ b88 ++ b89 ++ b90 ++ b91 ++ b92 ++ b93 ++ b94 ++ b95 ++ b96 ++ b97 ++ b98 ++ b99 ++ b100 ++ b101 ++ b102 ++ b103 ++ b104 ++ b105 ++ b106 ++ b107 ++ b108 ++ b109 ++ b110 ++ b111 ++ b112 ++ b113 ++ b114 ++ b115 ++ b116 ++ b117 ++ b118 ++ b119 ++ b120 ++ b121 ++ b122 ++ b123 ++ b124 ++ b125 ++ b126 ++ b127 ++ b128 ++ b129 ++ b130 ++ b131 ++ b132 ++ b133 ++ b134 ++ b135 ++ b136 ++ b137 ++ b138 ++ b139 ++ b140 ++ b141
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31) p32) p33) p34) p35) p36) p37) p38) p39) p40) p41) p42) p43) p44) p45) p46) p47) p48) p49) p50) p51) p52) p53) p54) p55) p56) p57) p58) p59) p60) p61) p62) p63) p64) p65) p66) p67) p68) p69) p70) p71) p72) p73) p74) p75) p76) p77) p78) p79) p80) p81) p82) p83) p84) p85) p86) p87) p88) p89) p90) p91) p92) p93) p94) p95) p96) p97) p98) p99) p100) p101) p102) p103) p104) p105) p106) p107) p108) p109) p110) p111) p112) p113) p114) p115) p116) p117) p118) p119) p120) p121) p122) p123) p124) p125) p126) p127) p128) p129) p130) p131) p132) p133) p134) p135) p136) p137) p138) p139) p140) p141)
end Cert26.I
namespace Cert26.I
open Q6TwoAxis.Pair26
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem tables : data.map (fun e => (e.1,e.2.1)) = (labels26) ∧
    (labels26).all (fun a => decide (a.1 < 2^32 ∧ a.2 < 2^32 ∧ a.1 &&& a.2 = 0)) := by decide +kernel
theorem get (d h : Nat) (lab : (d,h) ∈ (labels26)) :
    d < 2^32 ∧ h < 2^32 ∧ d &&& h = 0 ∧ ∃ i code, result d h i code := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true (List.all_eq_true.mp tables.2 _ lab)
  rw [←tables.1] at lab
  obtain ⟨⟨d',h',i,code⟩,mem,r⟩ := List.mem_map.mp lab
  change (d',h') = (d,h) at r
  cases r
  exact ⟨a,b,c,i,code,List.all_eq_true.mp ok _ mem⟩
end Cert26.I
open Cert26 Cert26.I
open Q6TwoAxis Q6TwoAxis.Pair26 Q6TwoAxis.Pair26.Solo
set_option maxRecDepth 30000 in
theorem validate : ValidRows labels26 := by
  intro p hp S U
  obtain ⟨d,h,dis,i,code,yes⟩ := Cert26.I.get p.1 p.2 hp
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
open Q6TwoAxis Q6TwoAxis.Pair26 Q6TwoAxis.Pair26.Solo Q6TwoAxis.Area Cert26.I
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro x inj link frame
  obtain ⟨D,mem,E,hE,eq,sideCount,db⟩ := frame
  have hx : ordered 25 x := ⟨inj,link⟩
  change ∀ i : N, D.testBit i.val = true ↔ Pair26.doubl x (E i) = 1 at db
  change count 25 x = 1 at eq
  obtain ⟨sh,col,top⟩ := Solo.shaped 25 x rfl hx (by omega) (by omega) D E hE db
  obtain ⟨l,hl,inl⟩ := Solo.menuMem _ _ _ ⟨by omega,by omega⟩ sh col top eq (by unfold takeH; rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel]; exact sideCount)
  rw [eq] at hl
  have pick : ∃ ids ts refs, Solo.certified D 1 ids ts refs ∧ ∀ h ∈ ids, (D,h) ∈ labels26 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    · refine ⟨_,_,_,Solo.work1,fun h hh => ?_⟩
      unfold labels26
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
  obtain ⟨ids,ts,refs,cert,sub⟩ := pick
  obtain ⟨H,hh,F,adj,fix,hit⟩ := Solo.resolve _ _ _ _ _ cert l hl
  have occ : ∀ i, occupancy D H i = Pair26.mass x (E (F i)) := by
    intro i
    have t := Pair26.columnTypes 25 x hx (E (F i))
    have ind := (hit i).trans (inl (F i))
    unfold Pair26.hole at ind
    rw [occupancy,fix i]
    split
    next a => have := (db _).mp a; omega
    next a =>
      have := mt (db _).mpr a
      split
      next b => have := ind.mp b; omega
      next b => have := mt ind.mpr b; omega
  let G := F.trans E
  have hG (i j) : near i j = true ↔ edge (G i) (G j) := by
    change near i j = true ↔ edge (E (F i)) (E (F j))
    rw [adj i j];exact hE _ _
  obtain ⟨r,m,s,e⟩ := Solo.reject labels26 validate 25 x rfl hx D H (sub H hh) G hG occ
  let z := x
  let p := Equiv.refl (Fin 6)
  let t := embed p G r
  have ht : Iso t := fullIso p G hG r
  have occ (i) : m.testBit i = true ↔ ∃ j, t (z j) = i := by
    have u : m.testBit i = true ↔ present (physical x G r) i := ⟨e.1 _,e.2 _⟩
    rw [u,present,decide_eq_true_eq]
    rfl
  have hit (b) : m.testBit (t b) = true ↔ ∃ j, z j = b := by simp only [occ,ht.inj.eq_iff]
  obtain ⟨a,ha,f,h⟩ := toDonor m s (isolated z hx t ht m occ)
  have donor : ∃ a ∈ Cert26.I.donors, ∃ f, Iso f ∧ ∀ b, a.testBit (f b) = true ↔ ∃ i, z i = b := by
    exact ⟨a,ha,f ∘ t,⟨fun _ => h.bd _,fun {i j} e => ht.inj (h.inj _ _ (ht.bd i) (ht.bd j) e),
      fun i j => (h.adj' _ _ (ht.bd i) (ht.bd j)).trans (ht.link i j)⟩,
      fun b => by simp only [Function.comp_apply,h.bit _ (ht.bd b),hit]⟩
  obtain ⟨u,m,mem,f,hf,hm,pins⟩ := pinMap z hx donor
  exact ⟨(u,m),mem,f,hf.bd,hf.inj,hf.link,hm,pins⟩
