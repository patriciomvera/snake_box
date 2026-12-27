import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit001247

def adjacent (p x : Nat) : Bool :=
  [1,2,4,8,16,32].contains (p ^^^ x)

def shared : List Nat := [4,8,16,44,52,56]

private def hit (b : Bool) : Nat := if b then 1 else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem column (x : Nat) (hx : x < 64) :
    hit (adjacent 0 x) + hit (adjacent 36 x) +
    hit (adjacent 40 x) + hit (adjacent 48 x) ≤
    1 + 3 * hit ([32].contains x) + hit (shared.contains x) := by
  exact (show ∀ y : Fin 64,
    hit (adjacent 0 y.val) + hit (adjacent 36 y.val) +
    hit (adjacent 40 y.val) + hit (adjacent 48 y.val) ≤
    1 + 3 * hit ([32].contains y.val) + hit (shared.contains y.val)
    from by decide) ⟨x,hx⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem incidence (h : List Nat) (range : ∀ x ∈ h, x < 64) :
    h.countP (adjacent 0) + h.countP (adjacent 36) +
    h.countP (adjacent 40) + h.countP (adjacent 48) ≤
    h.length + 3 * h.countP [32].contains + h.countP shared.contains := by
  induction h with
  | nil => simp
  | cons x xs ih =>
    have a := column x (range x (by simp))
    have b := ih (fun y hy => range y (by simp [hy]))
    unfold hit at a
    simp only [List.countP_cons, List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem cap (h s : List Nat) (nd : h.Nodup) :
    h.countP s.contains ≤ s.length := by
  rw [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (nd.sublist (List.filter_sublist))
  intro x hx
  simpa using (List.mem_filter.mp hx).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forced (h : List Nat) (nd : h.Nodup) (range : ∀ x ∈ h, x < 64)
    (eight : h.length = 8)
    (demand : ∀ p ∈ [0,36,40,48], 4 ≤ h.countP (adjacent p)) :
    32 ∈ h ∧ 5 ≤ h.countP shared.contains := by
  have a := incidence h range
  have b : h.countP [32].contains ≤ 1 := cap h [32] nd
  have c : h.countP shared.contains ≤ 6 := cap h shared nd
  have d := demand 0 (by decide)
  have e := demand 36 (by decide)
  have f := demand 40 (by decide)
  have g := demand 48 (by decide)
  refine ⟨?_, by omega⟩
  have pos : 0 < h.countP [32].contains := by omega
  rw [List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨hm, he⟩ := List.mem_filter.mp hx
  simp at he
  exact he ▸ hm

end Q7.Orbit001247
namespace Q7.Orbit001247

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

def odds := (List.range 64).filter odd6
def holes (w : List Nat) := odds.filter fun x => !w.contains x

-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (nd : w.Nodup) (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,36,40,48], w.countP (adjacent p) ≤ 2) :
    (holes w).length = 8 ∧
    (∀ p ∈ [0,36,40,48], 4 ≤ (holes w).countP (adjacent p)) ∧
    32 ∈ holes w ∧ 5 ≤ (holes w).countP shared.contains := by
  have no : odds.Nodup := List.nodup_range.sublist List.filter_sublist
  have eq : (odds.filter w.contains).length = w.countP odd6 := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [odds,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [odds,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have eight : (holes w).length = 8 := by
    have part := partition odds w (fun _ => true)
    have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by induction l <;> simp_all only [List.filter_cons, ↓reduceIte, List.filter_nil]
    simp only [List.countP_eq_length_filter, trivialFilter] at part
    have total : odds.length = 32 := by decide
    have bal := balance w bounds pairs
    unfold holes
    omega
  have demand : ∀ p ∈ [0,36,40,48], 4 ≤ (holes w).countP (adjacent p) := by
    intro p hp
    have six : odds.countP (adjacent p) = 6 := by
      simp at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    have sub := subsetCount odds w (adjacent p) no
    have d := degree p hp
    have part := partition odds w (adjacent p)
    unfold holes
    omega
  refine ⟨eight,demand,forced _ (no.sublist List.filter_sublist) ?_ eight demand⟩
  intro x hx
  exact List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1

end Q7.Orbit001247
namespace Q7.Orbit001247
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit001247
namespace Cert001247
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,Nat.testBit_two_pow,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,Nat.testBit_two_pow,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert001247
namespace Cert001247
open Q7.Orbit001247
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,36,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance
def outer (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, x ∈ odds ∧ x ≠ 32 ∧ x ∉ shared
instance (xs) : Decidable (outer xs) := by unfold outer; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  missing : ∀ s, s < 2 → f (slot 32 s) ≠ true
  share : ∀ x y, x ∈ shared → y ∈ shared → x ≠ y → present f x → present f y → False
  triple : ∀ xs, outer xs → xs.length = 3 → ∃ x ∈ xs, present f x
  pair : ∀ xs, outer xs → xs.length = 2 → ∃ x ∈ xs ++ shared, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missC (s : Nat) (h : s<2) : Valid f (neg (slot 32 s)) := negOk (m.missing s h)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem shareC (x s y t : Nat) (h : x ∈ shared ∧ y ∈ shared ∧ x ≠ y ∧ s<2 ∧ t<2) :
    Valid f (neg (slot x s) ||| neg (slot y t)) := by
  by_cases a : f (slot x s)
  · apply right; apply negOk; intro b
    apply m.share x y h.1 h.2.1 h.2.2.1
    · rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;> simp [present,a]
    · rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp [present,b]
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem outerC (xs : List Nat) (h : outer xs ∧ (xs.length=2 ∨ xs.length=3)) :
    Valid f (lits both (if xs.length=2 then xs ++ shared else xs)) := by
  suffices e : ∃ x ∈ (if xs.length=2 then xs ++ shared else xs), present f x by
    obtain ⟨x,hx,p⟩ := e
    apply anyOk hx
    exact p.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  split
  · exact m.pair xs h.1 (by omega)
  · exact m.triple xs h.1 (by omega)
end Model
end Cert001247
namespace Q7.Orbit001247
open Cert001247
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit001247
namespace Q7.Orbit001247
open Cert001247
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit001247
namespace Q7.Orbit001247
open Cert001247
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem oddBound {x : Nat} (hx : x ∈ odds) : x<64 :=
  List.mem_range.mp (List.mem_filter.mp hx).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem shOdd (x : Nat) (hx : x ∈ shared) : x ∈ odds :=
  (show shared ⊆ odds from by decide) hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem appendND {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup)
    (dif : ∀ x ∈ xs, x ∉ ys) : (xs ++ ys).Nodup := by
  refine List.nodup_append.mpr ⟨nx,ny,?_⟩
  intro x hx y hy e
  exact dif x hx (e.symm ▸ hy)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (size : (holes (walk t p)).length = 8)
    (center : 32 ∈ holes (walk t p)) (many : 5 ≤ (holes (walk t p)).countP shared.contains) :
    Model (assign p) := by
  let H := holes (walk t p)
  let S := H.filter shared.contains
  have nd : H.Nodup :=
    (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist
  have ns : S.Nodup := nd.sublist List.filter_sublist
  have ms : ∀ x ∈ S, x ∈ H ∧ x ∈ shared := by
    intro x hx
    simpa [S] using hx
  have s5 : 5 ≤ S.length := by rw [List.countP_eq_length_filter] at many;exact many
  have no32 : 32 ∉ shared := by decide
  have sn : (32::S).Nodup := List.nodup_cons.mpr ⟨fun e => no32 (ms 32 e).2,ns⟩
  have hh : ∀ x ∈ odds, x ∈ H ↔ ¬present (assign p) x := by
    intro x hx
    rw [h.present_iff (oddBound hx)]
    simp [H,holes,hx]
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro s bs a
    apply (hh 32 (by decide)).mp center
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    · exact Or.inr a
  · intro x y hx hy ne px py
    have nx : x ∉ S := fun e => (hh x (shOdd x hx)).mp (ms x e).1 px
    have ny : y ∉ S := fun e => (hh y (shOdd y hy)).mp (ms y e).1 py
    have xy : (x::y::S).Nodup :=
      List.nodup_cons.mpr ⟨by simp [ne,nx],List.nodup_cons.mpr ⟨ny,ns⟩⟩
    have sub : (x::y::S) ⊆ shared := by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|u
      · exact hx
      · exact hy
      exact (ms _ u).2
    have b := xy.length_le_of_subset sub
    simp only [List.length_cons,show shared.length=6 by decide] at b
    omega
  · intro xs g len
    apply Classical.byContradiction
    intro no
    have d := appendND g.1 sn (by
      intro x hx
      have e := g.2 x hx
      intro bad
      exact (List.mem_cons.mp bad).elim e.2.1 (fun m => e.2.2 (ms _ m).2))
    have sub : xs ++ (32::S) ⊆ H := by
      intro z hz
      rcases List.mem_append.mp hz with u|u
      · exact (hh z (g.2 z u).1).mpr (fun pz => no ⟨z,u,pz⟩)
      rcases List.mem_cons.mp u with rfl|v
      · exact center
      exact (ms _ v).1
    have b := d.length_le_of_subset sub
    rw [List.length_append,List.length_cons] at b
    change H.length = 8 at size
    omega
  · intro xs g len
    apply Classical.byContradiction
    intro no
    have dis := appendND g.1 (show shared.Nodup by decide) (fun x hx => (g.2 x hx).2.2)
    have d : (32 :: (xs ++ shared)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,dis⟩
      intro m
      exact (List.mem_append.mp m).elim (fun u => (g.2 32 u).2.1 rfl) no32
    have sub : (32 :: (xs ++ shared)) ⊆ H := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact center
      have o : z ∈ odds := (List.mem_append.mp u).elim (fun q => (g.2 _ q).1) (shOdd z)
      exact (hh z o).mpr (fun pr => no ⟨z,u,pr⟩)
    have b := d.length_le_of_subset sub
    rw [List.length_cons,List.length_append,show shared.length=6 by decide] at b
    change H.length = 8 at size
    omega
end Q7.Orbit001247
namespace Q7.Orbit001247
open Cert001247
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,36,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧
    (holes w).length = 8 ∧
    (∀ x ∈ [0,36,40,48], 4 ≤ (holes w).countP (adjacent x)) ∧
    32 ∈ holes w ∧ 5 ≤ (holes w).countP shared.contains := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit001247
open Q7.Orbit001247 Cert001247



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s63763 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 1135041811574325428) (lf 1155209) (lf 1155209)) (node (lf 126456052383911) (lf 3277151) (lf 126456052383911) (lf 126456052383911)) (lf 35738221977645) (lf 53332287234073)) (node (node (lf 97317584773257) (lf 141304224653533) (lf 97317584773257) (lf 97317584773257)) (node (lf 11142328850567662002214) (lf 3473791) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 140200551866527) (lf 70925010214945)) (node (node (lf 6789122479188201341064) (lf 141303956250817) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 168228903354419) (lf 48933703852041) (lf 16040911015)) (node (node (lf 35736342732825) (lf 3391789) (lf 35736342732825) (lf 35736342732825)) (lf 66524279119913) (lf 712789) (lf 69826572574767))) (node (node (node (lf 1188972293469110281) (lf 136905775440055) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 89464347826477860678565896) (lf 3457381) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 139100906021045) (lf 123709622395033)) (node (node (lf 10537345173) (lf 115457138711701987074490430) (lf 10537345173) (lf 10537345173)) (node (lf 1450033) (lf 13691682868) (lf 1450033) (lf 1450033)) (lf 106115691421857) (lf 8302034753247350751392)) (node (node (lf 1279072875734892573) (lf 3547567) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 93091568025198314593222676) (lf 14027432133) (lf 66527500738601)) (node (node (lf 106113677910161) (lf 3506485) (lf 106113677910161) (lf 106113677910161)) (lf 106115288703145) (lf 14832836821) (lf 1144045712428351662))) (node (node (node (lf 95118293082253) (lf 113643749955257345633878072) (lf 95118293082253) (lf 95118293082253)) (node (lf 8560118009301034107016) (lf 3441009) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356244527) (lf 139103322218653)) (node (node (lf 1252047979033067543) (lf 70927023808609) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 62125695672337) (lf 16644669560) (lf 62125695672337) (lf 62125695672337)) (lf 9445602264933595545760) (lf 7315693605)) (node (node (lf 52231030431767) (lf 3375385) (lf 52231030431767) (lf 52231030431767)) (lf 93696104730989123407757334) (lf 16040714439) (lf 136904835899561)) (node (node (lf 8265006124671624741008) (lf 3195205) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 67624193450035) (lf 6376054855) (lf 9445818464107210014928))) (node (node (node (lf 1187857) (lf 140204713140411) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 3473785) (lf 130304007577765) (lf 130304007577765)) (lf 69823216607263) (lf 1576329145188270110)) (node (node (lf 31338296188937) (lf 141304359002353) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751766697) (lf 918829993038299180) (lf 106114751766697) (lf 106114751766697)) (lf 1026937276964864197) (lf 7986815079)) (node (node (lf 8191210140627843104918) (lf 3490079) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9076653868811560468630) (lf 114912858284177) (lf 132507057823917)) (node (node (lf 12148121765) (lf 3244369) (lf 12148121765) (lf 12148121765)) (lf 138001260044443) (lf 16577650839) (lf 64328208916533)))) (node (node (node (node (lf 1220749) (lf 69827109511223) (lf 1220749) (lf 1220749)) (node (lf 57727112241161) (lf 3375457) (lf 57727112241161) (lf 57727112241161)) (lf 68723839311917) (lf 136904298930391)) (node (node (lf 6493974569610265067656) (lf 139104664527037) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 131404458762415) (lf 13691453464) (lf 131404458762415) (lf 131404458762415)) (lf 140200551768223) (lf 106390194929471084095471648)) (node (node (lf 7969822190145161576584) (lf 9482770506747171569856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12483723443) (lf 99135754527523827993837576) (lf 9076870068535266164902)) (node (node (lf 53330676293661) (lf 3522861) (lf 53330676293661) (lf 53330676293661)) (lf 66524816023577) (lf 1744981) (lf 140203907735783))) (node (node (node (lf 11342585993) (lf 140204310192311) (lf 11342585993) (lf 11342585993)) (node (lf 128104984289447) (lf 3424615) (lf 128104984289447) (lf 128104984289447)) (lf 106115557138589) (lf 1810525)) (node (node (lf 14295441557) (lf 9445881521099734106334) (lf 14295441557) (lf 14295441557)) (node (lf 62125695688749) (lf 13691732026) (lf 62125695688749) (lf 62125695688749)) (lf 106115691323553) (lf 9445746396616225063072)) (node (node (lf 121506572230805) (lf 3227913) (lf 121506572230805) (lf 121506572230805)) (lf 6936804533563976614036) (lf 14832738501) (lf 62129453998121)) (node (node (lf 106113677893785) (lf 3506487) (lf 106113677893785) (lf 106113677893785)) (lf 136901614280873) (lf 14832804037) (lf 111225898279995991999184976))) (node (node (node (lf 13758603405) (lf 141303956185273) (lf 13758603405) (lf 13758603405)) (node (lf 12483674283) (lf 3539313) (lf 12483674283) (lf 12483674283)) (lf 35738356211743) (lf 139103053652125)) (node (node (lf 118209782161559) (lf 70927023611969) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446929) (lf 14362984534) (lf 62126769446929) (lf 62126769446929)) (lf 1613893) (lf 107598678076773038304034852)) (node (node (lf 10551960982613844549654) (lf 3490073) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 105015777091751) (lf 16040714383) (lf 132506789159081)) (node (node (lf 55528357437477) (lf 3162439) (lf 55528357437477) (lf 55528357437477)) (lf 1414197357364863026) (lf 5839052823) (lf 9445818464106941382832))) (node (node (node (lf 1225023082331250696) (lf 70926889492541) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 130304812884133) (lf 3187075) (lf 130304812884133) (lf 130304812884133)) (lf 140200686117051) (lf 140202833862863)) (node (node (lf 84628054144109948558278664) (lf 141304358969569) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132504104607917) (lf 1144026467216113710) (lf 132504104607917) (lf 132504104607917)) (lf 118211393167559) (lf 7449927751)) (node (node (lf 1318945) (lf 3227941) (lf 1318945) (lf 1318945)) (lf 31339772813337) (lf 123709085556937) (lf 139104127590605)) (node (node (lf 1368103) (lf 3391829) (lf 1368103) (lf 1368103)) (lf 9224227824150619963546) (lf 66526963769431) (lf 139104933028021)))) (node (node (node (node (lf 1613973) (lf 69826975162455) (lf 1613973) (lf 1613973)) (node (lf 31339370061833) (lf 3490145) (lf 31339370061833) (lf 31339370061833)) (lf 68723570810909) (lf 136903762043033)) (node (node (lf 7674638256168252850312) (lf 9445872513900345000124) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 105015105904783) (lf 13691502622) (lf 105015105904783) (lf 105015105904783)) (lf 70922862583841) (lf 141302345490593)) (node (node (lf 12483526811) (lf 3252619) (lf 12483526811) (lf 12483526811)) (lf 29140480991253) (lf 8560262142083443769540) (lf 62129454243881)) (node (node (lf 53330676293649) (lf 3457327) (lf 53330676293649) (lf 53330676293649)) (lf 101717107974297) (lf 5973385237) (lf 140203907735727))) (node (node (node (lf 13490266249) (lf 1117028512710705334) (lf 13490266249) (lf 13490266249)) (node (lf 128105521160357) (lf 3244397) (lf 128105521160357) (lf 128105521160357)) (lf 139101174472861) (lf 68725718556701)) (node (node (lf 117110136348821) (lf 9445881518900173848766) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622097) (lf 13691846728) (lf 35737416622097) (lf 35737416622097)) (lf 106115557171361) (lf 1884388)) (node (node (lf 121508719763613) (lf 3440913) (lf 121508719763613) (lf 121508719763613)) (lf 9002857885867424645268) (lf 14832738445) (lf 132506789404841)) (node (node (lf 123708011454621) (lf 3350935) (lf 123708011454621) (lf 123708011454621)) (lf 136902151184537) (lf 14295802005) (lf 111225898279995991730552880))) (node (node (node (lf 96217938927759) (lf 9445854497302812229816) (lf 96217938927759) (lf 96217938927759)) (node (lf 1351112876781576228) (lf 3252619) (lf 1351112876781576228) (lf 1351112876781576228)) (lf 69823350956063) (lf 1135030266232406172)) (node (node (lf 117659959230615) (lf 70926889525345) (lf 117659959230615) (lf 117659959230615)) (node (lf 97318524526737) (lf 16107815024) (lf 97318524526737) (lf 97318524526737)) (lf 13758963909) (lf 15638241445)) (node (node (lf 105014166282383) (lf 3440925) (lf 105014166282383) (lf 105014166282383)) (lf 100617327796375) (lf 53331750363153) (lf 1941613)) (node (node (lf 1315106069726691365) (lf 3293511) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 103916399583387) (lf 14564384967) (lf 68727597867093))) (node (node (node (lf 88520417992845) (lf 114852675792889672658288700) (lf 88520417992845) (lf 88520417992845)) (node (lf 8707709976289488486540) (lf 3342715) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 106115691307167) (lf 122609976598687)) (node (node (lf 84628054252200188107194376) (lf 141304358772929) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132503030800529) (lf 1144026467618766900) (lf 132503030800529) (lf 132503030800529)) (lf 117661570236615) (lf 6912794663)) (node (node (lf 53328528793629) (lf 3326247) (lf 53328528793629) (lf 53328528793629)) (lf 66524816023607) (lf 123709085556881) (lf 1135039063399366860)) (node (node (lf 56628540203047) (lf 3539285) (lf 56628540203047) (lf 56628540203047)) (lf 35738222026781) (lf 66526426882073) (lf 139104664461525)))) (node (node (node (node (lf 22541666230281) (lf 140204444672231) (lf 22541666230281) (lf 22541666230281)) (node (lf 89464347826477860678582308) (lf 3195235) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557187741) (lf 136903762026697)) (node (node (lf 46731190542357) (lf 2089087) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781442908838841073806) (lf 13691617324) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 96718788228421268288241696) (lf 123709622460577)) (node (node (lf 51131384602653) (lf 3416479) (lf 51131384602653) (lf 51131384602653)) (lf 64325524299813) (lf 8560262142083443769480) (lf 66528037642341)) (node (node (lf 123705863954589) (lf 3227955) (lf 123705863954589) (lf 123705863954589)) (lf 136902151184567) (lf 7852433477) (lf 131407143362735))) (node (node (node (lf 900812294652559497) (lf 113643749955258445950943288) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8560118009301034123428) (lf 3260783) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 139100905906333) (lf 139103322218709)) (node (node (lf 30238650343447) (lf 70927023841393) (lf 30238650343447) (lf 30238650343447)) (node (lf 26941055115281) (lf 15034056800) (lf 26941055115281) (lf 26941055115281)) (lf 141300197695649) (lf 7047258181)) (node (node (lf 8117414157133615939724) (lf 3195157) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 65424633159703) (lf 14966989007) (lf 136905372803301)) (node (node (lf 123708011454609) (lf 3473729) (lf 123708011454609) (lf 123708011454609)) (lf 9150449853405433594008) (lf 6376071255) (lf 132507057856689))) (node (node (node (lf 95668115996815) (lf 2056315) (lf 95668115996815) (lf 95668115996815)) (node (lf 1351139265865949220) (lf 3375481) (lf 1351139265865949220) (lf 1351139265865949220)) (lf 69823216705567) (lf 53332690001951)) (node (node (lf 13745439023113) (lf 70926621089857) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849705) (lf 123159664394326) (lf 132503030849705) (lf 132503030849705)) (lf 125908377247941) (lf 16443547845)) (node (node (lf 122606218076303) (lf 3359007) (lf 122606218076303) (lf 122606218076303)) (lf 9076653869361651925158) (lf 1513271052884049936) (lf 68726792429613)) (node (node (lf 125905692598437) (lf 3424585) (lf 125905692598437) (lf 125905692598437)) (lf 105015911211163) (lf 16577716439) (lf 66528305913909))) (node (node (node (lf 97317584773263) (lf 139105067245789) (lf 97317584773263) (lf 97317584773263)) (node (lf 61027123585063) (lf 3473789) (lf 61027123585063) (lf 61027123585063)) (lf 105015911309471) (lf 1144037465621446814)) (node (node (lf 119307817394325) (lf 141304224686305) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497287824) (lf 1144039663368912996) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1646665) (lf 15638257863)) (node (node (lf 35736342749201) (lf 3457321) (lf 35736342749201) (lf 35736342749201)) (lf 35737953542185) (lf 132505178546321) (lf 1135037413527748780)) (node (node (lf 127005875314855) (lf 3195229) (lf 127005875314855) (lf 127005875314855)) (lf 68723570860085) (lf 66526426865737) (lf 1135043461982748884))))) (node (node (node (node (node (lf 1220745) (lf 2023543) (lf 1220745) (lf 1220745)) (node (lf 126456052433063) (lf 3293535) (lf 126456052433063) (lf 126456052433063)) (lf 35738221977629) (lf 66526963769369)) (node (node (lf 114909770817673) (lf 141304224653501) (lf 114909770817673) (lf 114909770817673)) (node (lf 1360147564766552102) (lf 13691387920) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 105015642808479) (lf 106390194929471084095537232)) (node (node (lf 7969714099905612644488) (lf 141303956119745) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 168229171806259) (lf 99135754527527676485877828) (lf 16577781959)) (node (node (lf 53328528777241) (lf 3440941) (lf 53328528777241) (lf 53328528777241)) (lf 66524279119897) (lf 22683500628) (lf 69826438291503))) (node (node (node (lf 1188989885655154697) (lf 136905775308983) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 101716168335525) (lf 3506533) (lf 101716168335525) (lf 101716168335525)) (lf 103916399599773) (lf 136904298930329)) (node (node (lf 99516339658901) (lf 141304358953151) (lf 99516339658901) (lf 99516339658901)) (node (lf 26941189365801) (lf 13825900596) (lf 26941189365801) (lf 26941189365801)) (lf 106115691389105) (lf 9445746397716005191840)) (node (node (lf 1279072875734867988) (lf 3383707) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 101716973740197) (lf 14832771277) (lf 57731139051561)) (node (node (lf 123705863954577) (lf 3359031) (lf 123705863954577) (lf 123705863954577)) (lf 106115288703129) (lf 14564368581) (lf 1974385))) (node (node (node (lf 112710479126669) (lf 141303956283625) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082665643) (lf 3457393) (lf 102816082665643) (lf 102816082665643)) (lf 35738356244511) (lf 139103053717709)) (node (node (lf 1252047979033116695) (lf 70927023808577) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 35737416572945) (lf 16913105020) (lf 35737416572945) (lf 35737416572945)) (lf 9445602264933595480224) (lf 7852564549)) (node (node (lf 1288063580436160534) (lf 3408153) (lf 1288063580436160534) (lf 1288063580436160534)) (lf 105015777091763) (lf 13893165199) (lf 128108474212521)) (node (node (lf 8265006124671490523280) (lf 3227973) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1414164371881812018) (lf 7986733143) (lf 9445818464107210014896))) (node (node (node (lf 44533509398537) (lf 16913490106) (lf 44533509398537) (lf 44533509398537)) (node (lf 103915728511117) (lf 3506553) (lf 103915728511117) (lf 103915728511117)) (lf 106115691405495) (lf 123710025162959)) (node (node (lf 48930482233353) (lf 141304359002337) (lf 48930482233353) (lf 48930482233353)) (node (lf 97318390276241) (lf 918833291573231660) (lf 97318390276241) (lf 97318390276241)) (lf 1630279) (lf 7047274567)) (node (node (lf 8191210140627843104910) (lf 3522847) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1515577) (lf 132506252353743) (lf 139104396091597)) (node (node (lf 15369347237) (lf 3162451) (lf 15369347237) (lf 15369347237)) (lf 7010609527555859234970) (lf 9076798002144061472918) (lf 13724936101521842143284)))) (node (node (node (node (lf 1351821) (lf 66528440279127) (lf 1351821) (lf 1351821)) (node (lf 26940786647049) (lf 3408225) (lf 26940786647049) (lf 26940786647049)) (lf 68723839311901) (lf 123709622509721)) (node (node (lf 7674566190327676371080) (lf 139104127525053) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105015105904807) (lf 13825671192) (lf 105015105904807) (lf 105015105904807)) (lf 9371810785588751548574) (lf 106390194929471083827036192)) (node (node (lf 7969822190145161560200) (lf 9482761497348356702400) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12483739827) (lf 99135754527527676485877768) (lf 1908841)) (node (node (lf 35736342700049) (lf 3359023) (lf 35736342700049) (lf 35736342700049)) (lf 66524279021593) (lf 6241853525) (lf 132507192058063))) (node (node (node (lf 13490069641) (lf 135805189939383) (lf 13490069641) (lf 13490069641)) (node (lf 128105521160359) (lf 3457383) (lf 128105521160359) (lf 128105521160359)) (lf 139101174472885) (lf 68725987057749)) (node (node (lf 117110136316053) (lf 9445881521099734106302) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622121) (lf 13825949754) (lf 35737416622121) (lf 35737416622121)) (lf 141300197744817) (lf 843877)) (node (node (lf 121508719730843) (lf 3326217) (lf 121508719730843) (lf 121508719730843)) (lf 9002857885867424759956) (lf 15906480325) (lf 66527500509225)) (node (node (lf 123705863938201) (lf 3359035) (lf 123705863938201) (lf 123705863938201)) (lf 136901614280857) (lf 16443482325) (lf 111225898279995991999184944))) (node (node (node (lf 13758734477) (lf 141303956054201) (lf 13758734477) (lf 13758734477)) (node (lf 1417261) (lf 3228021) (lf 1417261) (lf 1417261)) (lf 69823350956087) (lf 1135030266232471756)) (node (node (lf 118209782210711) (lf 70926889590897) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494582086001678942224) (lf 15034073184) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 55531042054213) (lf 15906709733)) (node (node (lf 105014166282395) (lf 3522841) (lf 105014166282395) (lf 105014166282395)) (lf 105015777091735) (lf 8781650092566125265038) (lf 136904835670185)) (node (node (lf 55528894308389) (lf 3211591) (lf 55528894308389) (lf 55528894308389)) (lf 103916399648939) (lf 7986667543) (lf 9445818463007429755056))) (node (node (node (lf 1225023082331373585) (lf 68727329366109) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 6936768500368374268044) (lf 3195259) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 106115691372719) (lf 123710025097375)) (node (node (lf 84628054252200188107210772) (lf 141304358969537) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132503030833297) (lf 918834391621746740) (lf 132503030833297) (lf 132503030833297)) (lf 127007486189767) (lf 7449927719)) (node (node (lf 18144022470681) (lf 3260709) (lf 18144022470681) (lf 18144022470681)) (lf 66524279136309) (lf 132505178579145) (lf 139104127590573)) (node (node (lf 30239724216359) (lf 3424597) (lf 30239724216359) (lf 30239724216359)) (lf 1548349) (lf 53332287348761) (lf 136905641205973)))) (node (node (node (node (lf 1613989) (lf 69826975031351) (lf 1613989) (lf 1613989)) (node (lf 57727649128457) (lf 3514795) (lf 57727649128457) (lf 57727649128457)) (lf 68723570745373) (lf 123709622493385)) (node (node (lf 7674638256168252833928) (lf 9445872513899808129212) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131403384971407) (lf 13825720350) (lf 131403384971407) (lf 131403384971407)) (lf 70922862567481) (lf 141302345474265)) (node (node (lf 12483543195) (lf 3285391) (lf 12483543195) (lf 12483543195)) (lf 64324987412517) (lf 7969930299079227113608) (lf 66527500755017)) (node (node (lf 88521357631641) (lf 3506479) (lf 88521357631641) (lf 88521357631641)) (lf 136901614297269) (lf 6241820741) (lf 132507191861423))) (node (node (node (lf 92919001391241) (lf 1144050110474928310) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716705222793) (lf 3260781) (lf 101716705222793) (lf 101716705222793)) (lf 103915996946589) (lf 1567320846489067604)) (node (node (lf 14295670933) (lf 9408965512754617893054) (lf 14295670933) (lf 14295670933)) (node (lf 62126769446959) (lf 13826064456) (lf 62126769446959) (lf 62126769446959)) (lf 141300197728441) (lf 1876069)) (node (node (lf 121508719730837) (lf 3457297) (lf 121508719730837) (lf 121508719730837)) (lf 1499191) (lf 15906480269) (lf 136904835915977)) (node (node (lf 106113677861009) (lf 3375425) (lf 106113677861009) (lf 106113677861009)) (lf 136901614182553) (lf 16443416725) (lf 111225898279994892218925104))) (node (node (node (lf 113810124972175) (lf 9187586568371679461560) (lf 113810124972175) (lf 113810124972175)) (node (lf 11068532865974057410596) (lf 3277175) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 34638576148511) (lf 1135028616360984732)) (node (node (lf 117659959279767) (lf 70926889525313) (lf 117659959279767) (lf 117659959279767)) (node (lf 132503030849709) (lf 16644685944) (lf 132503030849709) (lf 132503030849709)) (lf 125908377215173) (lf 16443613413)) (node (node (lf 122608365609119) (lf 3473693) (lf 122608365609119) (lf 122608365609119)) (lf 135801968418983) (lf 62127843385361) (lf 68727060930661)) (node (node (lf 1315106070263562277) (lf 3342663) (lf 1315106070263562277) (lf 1315106070263562277)) (lf 138001394393259) (lf 16577667287) (lf 68727597867061))) (node (node (node (lf 97316511015053) (lf 114852675792889672121417788) (lf 97316511015053) (lf 97316511015053)) (node (lf 8707709974640019669132) (lf 3391869) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 140200686117039) (lf 140202699579551)) (node (node (lf 88520954929301) (lf 141304224751857) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607889) (lf 1026932877441138742) (lf 132504104607889) (lf 132504104607889)) (lf 126457663258823) (lf 108203214782563847118569510)) (node (node (lf 18144022437905) (lf 3375401) (lf 18144022437905) (lf 18144022437905)) (lf 31339772715033) (lf 132505178579089) (lf 1135039063399366828)) (node (node (lf 1324114369164148775) (lf 3359063) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 68723839311931) (lf 53332287332425) (lf 139104664461493)))) (node (node (node (node (lf 40133852274697) (lf 140204444672215) (lf 40133852274697) (lf 40133852274697)) (node (lf 89464347790445215167578120) (lf 3260771) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 139101174472891) (lf 119311307448473)) (node (node (lf 46732801155093) (lf 69827243728991) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651726) (lf 13825835052) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 96718788228421268288176160) (lf 141302345441441)) (node (node (lf 51131384569877) (lf 3449251) (lf 51131384569877) (lf 51131384569877)) (lf 93091568025198314593337380) (lf 8560262142083443753096) (lf 62129454227529)) (node (node (lf 88521357598865) (lf 3326259) (lf 88521357598865) (lf 88521357598865)) (lf 101717107875993) (lf 5704818709) (lf 140203773255855))) (node (node (node (lf 10537279629) (lf 113643749955258445950812216) (lf 10537279629) (lf 10537279629)) (node (lf 8560081976655523119240) (lf 3285391) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9298023808194401697948) (lf 123709890928797)) (node (node (lf 47830836387863) (lf 70927023841377) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695672361) (lf 15302492260) (lf 62125695672361) (lf 62125695672361)) (lf 141300197630113) (lf 7047258149)) (node (node (lf 8117414155484147122316) (lf 3277077) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 93694038668630720082395158) (lf 16040730831) (lf 132506789388489)) (node (node (lf 7084274890716363292816) (lf 3506497) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9150418326558640242840) (lf 5973401671) (lf 141303419347121))) (node (node (node (lf 113260302041231) (lf 69827377979451) (lf 113260302041231) (lf 113260302041231)) (node (lf 11068532865974057410596) (lf 3408249) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 34638307647519) (lf 69825498701855)) (node (node (lf 31337759301641) (lf 70926620958785) (lf 31337759301641) (lf 31337759301641)) (node (lf 106114751783057) (lf 918839887569354780) (lf 106114751783057) (lf 106114751783057)) (lf 14295867589) (lf 9003074085041038983332)) (node (node (lf 122606218043535) (lf 3408159) (lf 122606218043535) (lf 122606218043535)) (lf 9076653869361651925142) (lf 1513271053890756624) (lf 1639378441600868452)) (node (node (lf 12148088997) (lf 3457353) (lf 12148088997) (lf 12148088997)) (lf 102816351084699) (lf 14967038103) (lf 68727329300565))) (node (node (node (lf 114910844559503) (lf 139105067180253) (lf 114910844559503) (lf 114910844559503)) (node (lf 1360121175547961382) (lf 3539325) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 140200551866551) (lf 1144036915261587614)) (node (node (lf 119309428007061) (lf 141304224686273) (lf 119309428007061) (lf 119309428007061)) (lf 8855301943827363070096) (lf 40136939708425) (lf 15638257831)) (node (node (lf 53328528793617) (lf 3506473) (lf 53328528793617) (lf 53328528793617)) (lf 35737953542169) (lf 132506252353681) (lf 1957999)) (node (node (lf 127005875364007) (lf 3244381) (lf 127005875364007) (lf 127005875364007)) (lf 33539064438813) (lf 48933972287513) (lf 1135043461982748852))))) (node (node (node (node (node (lf 1351817) (lf 69827109511271) (lf 1351817) (lf 1351817)) (node (lf 1384489) (lf 3318163) (lf 1384489) (lf 1384489)) (lf 68723839311925) (lf 66526426767385)) (node (node (lf 114910844559497) (lf 141304224522429) (lf 114910844559497) (lf 114910844559497)) (node (lf 131403519221927) (lf 13825605648) (lf 131403519221927) (lf 131403519221927)) (lf 140200551833775) (lf 106389051217826615441096736)) (node (node (lf 7969822190145161576596) (lf 141303419248833) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 102816619602099) (lf 99135164195684672269221896) (lf 16577781927)) (node (node (lf 35736342732817) (lf 3457325) (lf 35736342732817) (lf 35736342732817)) (lf 35737953443865) (lf 1761493) (lf 1648386740367253606))) (node (node (node (lf 1188989886728896521) (lf 140204310323415) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 128104447402149) (lf 3539301) (lf 128104447402149) (lf 128104447402149)) (lf 139100906021037) (lf 9150593986187843141784)) (node (node (lf 117108525703317) (lf 141304358756543) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622125) (lf 13691699254) (lf 35737416622125) (lf 35737416622125)) (lf 106115691389089) (lf 9445746397716005126304)) (node (node (lf 10478164998020239958036) (lf 3178761) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 103915996995749) (lf 15906513101) (lf 66528037642313)) (node (node (lf 123708011454623) (lf 3424567) (lf 123708011454623) (lf 123708011454623)) (lf 136902151184565) (lf 16443449557) (lf 62129856946225))) (node (node (node (lf 112711552868493) (lf 141303956283577) (lf 112711552868493) (lf 112711552868493)) (node (lf 11678351531) (lf 3482023) (lf 11678351531) (lf 11678351531)) (lf 69823350956091) (lf 121510330736797)) (node (node (lf 100615985504407) (lf 70927023743073) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446953) (lf 17047322750) (lf 62126769446953) (lf 62126769446953)) (lf 9445602264933327044768) (lf 7852564517)) (node (node (lf 1288081172622204950) (lf 3424537) (lf 1288081172622204950) (lf 1288081172622204950)) (lf 101717107957927) (lf 16040845519) (lf 136905372803273)) (node (node (lf 1351717) (lf 3293509) (lf 1351717) (lf 1351717)) (lf 1414197357364871227) (lf 6376054807) (lf 8892402629997261095088))) (node (node (node (lf 1225005489071464456) (lf 17047707834) (lf 1225005489071464456) (lf 1225005489071464456)) (node (lf 130304812916909) (lf 3539321) (lf 130304812916909) (lf 130304812916909)) (lf 106115691405487) (lf 140202833862871)) (node (node (lf 48932092846089) (lf 141304359002305) (lf 48932092846089) (lf 48932092846089)) (node (lf 132503030833321) (lf 918834391084875820) (lf 132503030833321) (lf 132503030833321)) (lf 56630687899719) (lf 7047274535)) (node (node (lf 8191210140627843072142) (lf 3178789) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35737953558581) (lf 123709085573265) (lf 139104396091565)) (node (node (lf 15369412773) (lf 3277139) (lf 15369412773) (lf 15369412773)) (lf 9224227824150620029098) (lf 1777753) (lf 139104933028069)))) (node (node (node (node (lf 1613965) (lf 66528440279095) (lf 1613965) (lf 1613965)) (node (lf 31338833158153) (lf 3440993) (lf 31338833158153) (lf 31338833158153)) (lf 33538661785629) (lf 136903762043081)) (node (node (lf 7674638247921714299016) (lf 9445872513900345131228) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 96218744414351) (lf 13691486236) (lf 96218744414351) (lf 96218744414351)) (lf 1581121) (lf 106390194929469984315408416)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (lf 33538661834789) (lf 99135754527527676485861384) (lf 66528037642343)) (node (node (lf 53328528744465) (lf 3408175) (lf 53328528744465) (lf 53328528744465)) (lf 106115288719541) (lf 5973385285) (lf 132507192058031))) (node (node (node (lf 11342651529) (lf 1144050661371723958) (lf 11342651529) (lf 11342651529)) (node (lf 101716705222821) (lf 3539303) (lf 101716705222821) (lf 101716705222821)) (lf 106115557073053) (lf 53332555767837)) (node (node (lf 12147990677) (lf 9445881521099733975230) (lf 12147990677) (lf 12147990677)) (node (lf 26941189333009) (lf 13691781184) (lf 26941189333009) (lf 26941189333009)) (lf 141300197744801) (lf 23757373540)) (node (node (lf 103914654638229) (lf 3375377) (lf 103914654638229) (lf 103914654638229)) (lf 9002839869819446395028) (lf 13758931085) (lf 136905372803303)) (node (node (lf 106113677893777) (lf 3391803) (lf 106113677893777) (lf 106113677893777)) (lf 106115288604825) (lf 14832803989) (lf 111225344864161882050265136))) (node (node (node (lf 112711552966797) (lf 9445854497302812360920) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538393350181) (lf 3309941) (lf 33538393350181) (lf 33538393350181)) (lf 35738356146207) (lf 1008927826794610844)) (node (node (lf 100066162573463) (lf 70926889590881) (lf 100066162573463) (lf 100066162573463)) (node (lf 97318524526761) (lf 15302508644) (lf 97318524526761) (lf 97318524526761)) (lf 178127595274309) (lf 16443580645)) (node (node (lf 88521357582479) (lf 3375389) (lf 88521357582479) (lf 88521357582479)) (lf 101717107859607) (lf 1712209) (lf 9150666052579047833768)) (node (node (lf 55528894341157) (lf 3227975) (lf 55528894341157) (lf 55528894341157)) (lf 103916399648923) (lf 103367511432038939215052822) (lf 2007157))) (node (node (node (lf 10035389090458612408328) (lf 114852675792889672658419804) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 8707709976289488486564) (lf 3219847) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 106115691372703) (lf 140202833862815)) (node (node (lf 84628054252196339615170568) (lf 141304358904033) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751733905) (lf 1080976072835465268) (lf 106114751733905) (lf 106114751733905)) (lf 127008023060679) (lf 7986798663)) (node (node (lf 18144022470673) (lf 3162407) (lf 18144022470673) (lf 18144022470673)) (lf 35737953558569) (lf 114912724066449) (lf 130307497500845)) (node (node (lf 56628003282983) (lf 3473749) (lf 56628003282983) (lf 56628003282983)) (lf 35738222026805) (lf 66526426882121) (lf 136905641205941)))) (node (node (node (node (lf 882795696851353736) (lf 65427854778423) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 57728185999369) (lf 3539297) (lf 57728185999369) (lf 57728185999369)) (lf 106115557187765) (lf 136904298930389)) (node (node (lf 1220629) (lf 9335178535360133824700) (lf 1220629) (lf 1220629)) (node (lf 7010555477762724118670) (lf 13691584552) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 96716463925156082222497824) (lf 123709890961569)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (lf 33538930286629) (lf 8560226109437932765320) (lf 66527500754985)) (node (node (lf 88521357631633) (lf 3522863) (lf 88521357631633) (lf 88521357631633)) (lf 106115288719529) (lf 7852499029) (lf 140203773452495))) (node (node (node (lf 110511187435657) (lf 2039929) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521225897) (lf 3162479) (lf 128105521225897) (lf 128105521225897)) (lf 139100905971885) (lf 1567320846287667228)) (node (node (lf 954862087519273109) (lf 2105473) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 62125695688721) (lf 14228750420) (lf 62125695688721) (lf 62125695688721)) (lf 106115288670369) (lf 7315726437)) (node (node (lf 6936696433977169445004) (lf 3490065) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 31339772698647) (lf 8707854109071898083468) (lf 136904835915945)) (node (node (lf 123705863905425) (lf 3408193) (lf 123705863905425) (lf 123705863905425)) (lf 7084382990303170461848) (lf 9003002018649834291348) (lf 132507192107185))) (node (node (node (lf 113811198713999) (lf 9445854497302006923448) (lf 113811198713999) (lf 113811198713999)) (node (lf 1351139265060642852) (lf 3309943) (lf 1351139265060642852) (lf 1351139265060642852)) (lf 34638576082975) (lf 1826911)) (node (node (lf 1253401) (lf 70926889394241) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 16913121404) (lf 106114751783081) (lf 106114751783081)) (lf 14295834821) (lf 15906676933)) (node (node (lf 87421577519247) (lf 3490077) (lf 87421577519247) (lf 87421577519247)) (lf 135801968418967) (lf 62128917192721) (lf 62129722662957)) (node (node (lf 99517413531813) (lf 3375433) (lf 99517413531813) (lf 99517413531813)) (lf 138001394393243) (lf 14564384919) (lf 66528306045013))) (node (node (node (lf 88520417992841) (lf 114852675792886373586534460) (lf 88520417992841) (lf 88520417992841)) (node (lf 8707709976289488437388) (lf 3416479) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 140200686117023) (lf 140202699514015)) (node (node (lf 101715631349911) (lf 141304224751841) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827497320616) (lf 1026932878112227392) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 126458200129735) (lf 16040927463)) (node (node (lf 35736342749209) (lf 3408169) (lf 35736342749209) (lf 35736342749209)) (lf 66524279136297) (lf 132506252353737) (lf 1080994217999302828)) (node (node (lf 100617059377319) (lf 3424599) (lf 100617059377319) (lf 100617059377319)) (lf 33539064504365) (lf 66526963769429) (lf 139104664330421)))) (node (node (node (node (lf 40134926016521) (lf 140204444672183) (lf 40134926016521) (lf 40134926016521)) (node (lf 89464347826474012186542088) (lf 3391845) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 103916399665325) (lf 136903762026649)) (node (node (lf 46732801187861) (lf 69826975227999) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715618958) (lf 13691633710) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 96718788228421268019740704) (lf 141302345375905)) (node (node (lf 1279055281669775380) (lf 3482023) (lf 1279055281669775380) (lf 1279055281669775380)) (lf 93091568025198314593337364) (lf 1695949) (lf 62129454227497)) (node (node (lf 106113677910169) (lf 3391797) (lf 106113677910169) (lf 106113677910169)) (lf 136901614297257) (lf 7852433429) (lf 1144046262788341966))) (node (node (node (lf 11611021453) (lf 113643491687329514818043960) (lf 11611021453) (lf 11611021453)) (node (lf 8560118005452542083208) (lf 3375473) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1564735) (lf 139103322218701)) (node (node (lf 47832447000599) (lf 70927023841345) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416605713) (lf 15436709990) (lf 35737416605713) (lf 35737416605713)) (lf 7121298999747529801888) (lf 7852630117)) (node (node (lf 8117414157133615890572) (lf 3162391) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 93696104730989123407855654) (lf 14027448463) (lf 132506789388457)) (node (node (lf 8265006124671624773784) (lf 3522881) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 9150449853405299277976) (lf 7986683991) (lf 141303419314385))) (node (node (node (lf 113261375783055) (lf 207816154382459) (lf 113261375783055) (lf 113261375783055)) (node (lf 97318390292645) (lf 3424633) (lf 97318390292645) (lf 97318390292645)) (lf 69823216672815) (lf 69825364418591)) (node (node (lf 18143619751945) (lf 70926084087873) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607919) (lf 1135019266753396764) (lf 132504104607919) (lf 132504104607919)) (lf 15369609413) (lf 1892455)) (node (node (lf 7010483411371519295630) (lf 3440927) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9076626847213796245654) (lf 123709085573321) (lf 139104396091621)) (node (node (lf 125906229469349) (lf 3490121) (lf 125906229469349) (lf 125906229469349)) (lf 138001260109995) (lf 16577650887) (lf 68727329300533))) (node (node (node (lf 97317584773261) (lf 141304224719085) (lf 97317584773261) (lf 97317584773261)) (node (lf 1360147563827028006) (lf 3383707) (lf 1360147563827028006) (lf 1360147563827028006)) (lf 105015911243935) (lf 1843297)) (node (node (lf 119307817394313) (lf 141304224555201) (lf 119307817394313) (lf 119307817394313)) (lf 1466419) (lf 44535120453641) (lf 16577847527)) (node (node (lf 53330676293663) (lf 3522857) (lf 53330676293663) (lf 53330676293663)) (lf 66524816023605) (lf 8855446076609906933904) (lf 69826572574823)) (node (node (lf 100067236446375) (lf 3277149) (lf 100067236446375) (lf 100067236446375)) (lf 68723570860077) (lf 66526426865689) (lf 1135043461982617780))))) (node (node (node (node (node (lf 1613961) (lf 69827109511255) (lf 1613961) (lf 1613961)) (node (lf 22542605918217) (lf 3342687) (lf 22542605918217) (lf 22542605918217)) (lf 35738221912093) (lf 123709622509769)) (node (node (lf 114910844690577) (lf 139104664527069) (lf 114910844690577) (lf 114910844690577)) (node (lf 105015240155279) (lf 116557896908816) (lf 105015240155279) (lf 105015240155279)) (lf 140200551833759) (lf 106390194929471084095537184)) (node (node (lf 7969822186296669536392) (lf 9482770506747171700928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12215287987) (lf 99135754491495030974873608) (lf 15503777959)) (node (node (lf 53328528777233) (lf 3506477) (lf 53328528777233) (lf 53328528777233)) (lf 66524816023593) (lf 1753300) (lf 1648386740300070958))) (node (node (node (lf 10268844169) (lf 140204310323383) (lf 10268844169) (lf 10268844169)) (node (lf 101716705222823) (lf 3359079) (lf 101716705222823) (lf 101716705222823)) (lf 106115557138605) (lf 9150593986187708924056)) (node (node (lf 12147957909) (lf 140204578824383) (lf 12147957909) (lf 12147957909)) (node (lf 26941189365777) (lf 13825916982) (lf 26941189365777) (lf 26941189365777)) (lf 141300197744825) (lf 9445746397715736690848)) (node (node (lf 121506840682651) (lf 3211529) (lf 121506840682651) (lf 121506840682651)) (lf 103916265447573) (lf 14027432077) (lf 66528037642281)) (node (node (lf 88521223381137) (lf 3473719) (lf 88521223381137) (lf 88521223381137)) (lf 101716973658265) (lf 14564368533) (lf 70926084202577))) (node (node (node (lf 11611119757) (lf 141303956185305) (lf 11611119757) (lf 11611119757)) (node (lf 12483657899) (lf 3506545) (lf 12483657899) (lf 12483657899)) (lf 35738356211759) (lf 139103053717661)) (node (node (lf 118208171548823) (lf 70927023743041) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695639569) (lf 14228766804) (lf 62125695639569) (lf 62125695639569)) (lf 9445602263833815416992) (lf 6778560549)) (node (node (lf 1288081174635479071) (lf 3473689) (lf 1288081174635479071) (lf 1288081174635479071)) (lf 101717107957911) (lf 14966972559) (lf 136905372803241)) (node (node (lf 29140078370853) (lf 3342661) (lf 29140078370853) (lf 29140078370853)) (lf 1414197357230645298) (lf 7986667591) (lf 9445818464107209818288))) (node (node (node (lf 1225023081257508872) (lf 2072701) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 130304007577741) (lf 3162491) (lf 130304007577741) (lf 130304007577741)) (lf 106115691405471) (lf 123710025162911)) (node (node (lf 84626873552489231146975240) (lf 141304358969585) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751766673) (lf 1026932876770050092) (lf 106114751766673) (lf 106114751766673)) (lf 179227241136199) (lf 7986864231)) (node (node (lf 8191210140077751713934) (lf 3195173) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 31339772813353) (lf 132505178595473) (lf 132507057627309)) (node (node (lf 1026919682631073957) (lf 3375445) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9224227824150620029082) (lf 53332287348809) (lf 139104933028053)))) (node (node (node (node (lf 1351829) (lf 66528440148023) (lf 1351829) (lf 1351829)) (node (lf 57727112224777) (lf 3473761) (lf 57727112224777) (lf 57727112224777)) (lf 68723570810925) (lf 119311441666201)) (node (node (lf 7674638256168252850316) (lf 9445872513900345131196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131403384971431) (lf 13825703964) (lf 131403384971431) (lf 131403384971431)) (lf 35738356260921) (lf 123710025113761)) (node (node (lf 10604478619) (lf 3219847) (lf 10604478619) (lf 10604478619)) (lf 33538661834773) (lf 128107668906181) (lf 62129454243913)) (node (node (lf 53330676293657) (lf 3440943) (lf 53330676293657) (lf 53330676293657)) (lf 101717107974313) (lf 7852466261) (lf 140203907735759))) (node (node (node (lf 13490135177) (lf 1144050661371592886) (lf 13490135177) (lf 13490135177)) (node (lf 128104984289445) (lf 3178861) (lf 128104984289445) (lf 128104984289445)) (lf 139101174472877) (lf 68725987057693)) (node (node (lf 14295474325) (lf 9445881521099197104318) (lf 14295474325) (lf 14295474325)) (node (lf 62125695688745) (lf 13825998912) (lf 62125695688745) (lf 62125695688745)) (lf 106115557171377) (lf 1892581)) (node (node (lf 121506840682645) (lf 3408145) (lf 121506840682645) (lf 121506840682645)) (lf 9002857884217955877012) (lf 15906611405) (lf 132506789404873)) (node (node (lf 123705863938193) (lf 3473723) (lf 123705863938193) (lf 123705863938193)) (lf 136902151184553) (lf 16443416773) (lf 111225898279995991998988336))) (node (node (node (lf 918828892453732493) (lf 9445854497302812360888) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 59927477723173) (lf 3228023) (lf 59927477723173) (lf 59927477723173)) (lf 69823350956079) (lf 1135030266232471708)) (node (node (lf 117658348617879) (lf 70926889590849) (lf 117658348617879) (lf 117658348617879)) (node (lf 106114751783085) (lf 15436726374) (lf 106114751783085) (lf 106114751783085)) (lf 117111747322053) (lf 15638241477)) (node (node (lf 105014166282391) (lf 3391773) (lf 105014166282391) (lf 105014166282391)) (lf 135802102669463) (lf 62128917192777) (lf 9150666052578913616040)) (node (node (lf 1315079681447624741) (lf 3260743) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 138001394393267) (lf 14967054551) (lf 68727597867109))) (node (node (node (lf 10035389090458612408328) (lf 114852675792889672658419772) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 8707655931444491223180) (lf 3244411) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 140200686117047) (lf 140202699579599)) (node (node (lf 84628054252200188107210760) (lf 141304358904001) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607913) (lf 1135019268364009524) (lf 132504104607913) (lf 132504104607913)) (lf 127008023109831) (lf 7986798631)) (node (node (lf 35736342749213) (lf 3309863) (lf 35736342749213) (lf 35736342749213)) (lf 35737953558553) (lf 132506252353741) (lf 139104127393965)) (node (node (lf 56628540153895) (lf 3490133) (lf 56628540153895) (lf 56628540153895)) (lf 35738222026797) (lf 48934106505241) (lf 136905641074869)))) (node (node (node (node (lf 1122313) (lf 13798732086115580952630) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 3162467) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557187757) (lf 123709622493337)) (node (node (lf 29139004497941) (lf 9445872510601273245884) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 13825802280) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 96718788228421268288241712) (lf 141302345474209)) (node (node (lf 33537319477269) (lf 3350935) (lf 33537319477269) (lf 33537319477269)) (lf 33538661720085) (lf 8560262138234951729288) (lf 57731273269289)) (node (node (lf 106113677910173) (lf 3244337) (lf 106113677910173) (lf 106113677910173)) (lf 106115288719513) (lf 6241820693) (lf 140203773452463))) (node (node (node (lf 110512261177481) (lf 113643749955258445950943320) (lf 110512261177481) (lf 110512261177481)) (node (lf 6789194545579406164104) (lf 3211631) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 139100905971869) (lf 123709890928845)) (node (node (lf 1237015) (lf 70927023841401) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 14362968150) (lf 35737416605737) (lf 35737416605737)) (lf 141300197695665) (lf 7852597349)) (node (node (lf 8117288054694580748428) (lf 3522833) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 65425170161703) (lf 14027448519) (lf 128108608430249)) (node (node (lf 123708011454617) (lf 3440961) (lf 123708011454617) (lf 123708011454617)) (lf 9150449853405433594024) (lf 1761367) (lf 132507191877809))) (node (node (node (lf 113811198828687) (lf 9445854496202495295672) (lf 113811198828687) (lf 113811198828687)) (node (lf 1351139265865973805) (lf 3342711) (lf 1351139265865973805) (lf 1351139265865973805)) (lf 69823216705583) (lf 69825498701911)) (node (node (lf 18143619768341) (lf 70926621089889) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318524493969) (lf 17047339134) (lf 97318524493969) (lf 97318524493969)) (lf 15369576645) (lf 15906676901)) (node (node (lf 122606218076311) (lf 3522845) (lf 122606218076311) (lf 122606218076311)) (lf 7010591510958326464662) (lf 1513262256791027728) (lf 68727060930605)) (node (node (lf 11611218085) (lf 3408201) (lf 11611218085) (lf 11611218085)) (lf 105015911276715) (lf 14967038151) (lf 66528306044981))) (node (node (node (lf 97316511015049) (lf 139105067245805) (lf 97316511015049) (lf 97316511015049)) (node (lf 1433647) (lf 3441021) (lf 1433647) (lf 1433647)) (lf 105015911309487) (lf 1008928926440472734)) (node (node (lf 101715631349909) (lf 141304224751809) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827497320592) (lf 1026932878649098312) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 126458200178887) (lf 16577798375)) (node (node (lf 53328528793625) (lf 3424553) (lf 53328528793625) (lf 53328528793625)) (lf 66524279136281) (lf 123709085524113) (lf 1135039063399170220)) (node (node (lf 127005338443943) (lf 3473751) (lf 127005338443943) (lf 127005338443943)) (lf 33539064504349) (lf 53332287332377) (lf 134705544077493)))) (node (node (node (node (lf 40134926082057) (lf 136905775440087) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582280) (lf 3424613) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 103916399665309) (lf 136904298930377)) (node (node (lf 1243039680132481045) (lf 69826438225983) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8781505959233624260750) (lf 13825851438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 96718788228420168508112928) (lf 9445746397716005191888)) (node (node (lf 1279072873855819796) (lf 3514795) (lf 1279072873855819796) (lf 1279072873855819796)) (lf 93091568007182266614972436) (lf 1687756) (lf 66527500738633)) (node (node (lf 123705863954585) (lf 3424565) (lf 123705863954585) (lf 123705863954585)) (lf 136901614297241) (lf 102762974726248130400518164) (lf 1144046262788341934))) (node (node (node (lf 13758505101) (lf 113643749955258445145505848) (lf 13758505101) (lf 13758505101)) (node (lf 8560118009301034123400) (lf 3408241) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356244535) (lf 123709890863261)) (node (node (lf 47832447049751) (lf 70927023808625) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446957) (lf 16107798640) (lf 62126769446957) (lf 62126769446957)) (lf 9445602264933595545776) (lf 7315693637)) (node (node (lf 1302559) (lf 3326231) (lf 1302559) (lf 1302559)) (lf 93696104703966975552176150) (lf 14966972615) (lf 136904835899593)) (node (node (lf 8265006124671624773776) (lf 3547567) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1531963) (lf 5973401623) (lf 141303419314353))) (node (node (node (lf 113261375897743) (lf 207816154374202) (lf 113261375897743) (lf 113261375897743)) (node (lf 103915728511141) (lf 3449251) (lf 103915728511141) (lf 103915728511141)) (lf 69823216672799) (lf 1576329145255452758)) (node (node (lf 31337759285257) (lf 141304359002361) (lf 31337759285257) (lf 31337759285257)) (node (lf 132503030849681) (lf 918828892587130910) (lf 132503030849681) (lf 132503030849681)) (lf 15369674949) (lf 7449944167)) (node (node (lf 8191075032088930599054) (lf 3473695) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9076653869361651826838) (lf 132505178595529) (lf 132507057823949)) (node (node (lf 15369314469) (lf 3211601) (lf 15369314469) (lf 15369314469)) (lf 138001260109979) (lf 14430036119) (lf 68727329169461))) (node (node (node (lf 114909770817677) (lf 141304224719069) (lf 114909770817677) (lf 114909770817677)) (node (lf 1360147564766560303) (lf 3441023) (lf 1360147564766560303) (lf 1360147564766560303)) (lf 140200551866543) (lf 53332555735073)) (node (node (lf 119309428072601) (lf 141303956250849) (lf 119309428072601) (lf 119309428072601)) (lf 32439284441139) (lf 44535120437257) (lf 16040911047)) (node (node (lf 18143888220177) (lf 3375405) (lf 18143888220177) (lf 18143888220177)) (lf 31339638497305) (lf 8855446076609772716176) (lf 62129856897071)) (node (node (lf 126455515512999) (lf 3244383) (lf 126455515512999) (lf 126455515512999)) (lf 68723570860061) (lf 66526963769417) (lf 1117027413064843444))))))
set_option maxRecDepth 524288 in
private def p63763 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x235c627c06b189b2104625cc231261312639d86b0988f112446e849c988b050c2038961092a310e48f89ba9883047c61fcb21128530f63b1864917bd30ee4a085fd01d530e65d68142986f1bec3584c358fee16d2619c80d107d30c630885e2985f182c616c6170b0d30ae5b5849c985316744204c2588923092613c27b0286307e4c88a4512bd2fee60f827a97572eac4c54bf38dd2164c281431797e6007c5ff801d041a082c0e28017062e1474542803f17f6147401f8a87153604fc6078bfd02d2069c0d981b5151e2abc565862d0892304c201840b15462b545998ad10a9e309646e849d182b1a344dd8a1194262842607c51d007e2a1c54d81c50a9a148c29085250ae615c400a8ad11596025405080a7151e2a8c0b8862d0396047c566894f1232282c34688b511a2237446b8ad5155e2b4c2178c0d8fca225a5fec09301160b4402f4a878a3a0714606431797e6007c5ff801d09f2081c107820d0416071400b8a83150e2ff455a83171572303c0b481a703662a34556862d0892305454c8c2118260fac201840b04ea2a8456180a70ed6138400a4c0f97fa161c28f81c5183a308454c81c703922a8455d80a7181e1abc2ea8611157a040456083a3101a2ab4224817d11b612745b5883e9847297c52e4c2185a20b9c1758a9d155a2afc22d827b02fa237460fc991177a127260ec0890a7a024a607c0a702160e8c1d58aad158211240be88db181e306e24e83199756268a18bc0170416083400f8bff003a2a0c5f98a8717fa2ad42c3851f09f2081c10781c50cc606d42b2860b0d421a9c04580930c5222d402a8a9d08b609ec4c5898f1246246c4d989e7147a26946078aa10396071c55d8a990d5e0b9c1758abd155a2afc3bf84970f620c6418b84ff0b3d303e05380150206042c27080b707561abc1a08ac1101a2af25fec333038a04fc2c280a901a62adc00a8bc10b46137c55c8103020e2aec32c81690366072c5568aa117620eac46d8ac0950f2a0c28f84f9040a0714004800d17e200f45468a99038e07245508abb0d5e2af45fe8587150e303c55c862d02e2305455681b318330e8c60bc10b0baa040260ac449080e304e090849518232d0c4a74c0f8d5e198c0da85650c161a84353810b0ca60eac604c8f9110221fc3a686da97fb0ccc09f858501a62adc05f84e5102a2f0455c81710cb205142e6895d14be27d25e0c1b517812fce00f8bff003a0ccc103820f041604fc00b850117e502ae0558c0097e717940e28bf317fa16242fc85f30b0e302428e8a85159615c40da80930116017c1688a9b181b071c0e48aa3159a029c605c4dd0029302628f8a8315822ae433181b50aca1a9c04588b511fe23a402a8abf158a2a74603c781180b09f43d88c0393162fde53e8a3c97e72fcc00485e515062fdc01e85f90be62a645608ab9038e06d45508c018756042a5ffca890a3a2a2a5fecbf70a3a2fee5638bf98152136c00a4bf78bca2ad454185850152034c55b81030bce06d455c4bf5956e17b45604a87950e00fc55a4bf38a3a00fc5424bf1809200ec5414bef835a00ac0444b01960225e25f6c4ed17d714445f4c0070a312f9e26585530e362f962868be38f662f864ec8a5f14812f7e21b87e9112d2f760d785710d512f6e33686a297b31cc439e86b097af1cb439c86b097ab0bbc11f4bd388da0d7a5e8c3ad02112f3e23282cf179b090c14b4bcb91e219943514bc9808e10cc1354bc78fee07741984bc58c220ec40844bc38a7e14dc3504bc18c2e040a5dfc933177b29144dc4bbb9736051a5dcca7d12b12ede30a86090b0d2ed630686190b0d2ece274860d0a212ec605f844902922ebe24e8bad92b22eae53e89b2975302ec0b98144974f04dc09e841902252e960c4840309320c845d1c9b5174329d44ce407b8e821fb4429407780ee01cc03d8535002a2e7e36b8772973b05140328b9b92b22e6653e892c972f1fbc481861510a12e562b886370c2a1aa25c9cb2f00cd2e460338b2f0a152e3e0d8813c971b1cdc28a8707047d2e2e31b86130b692e2630d802f0a352e1e0ed802900292e1641f8b8392f22e065228a60960f1dbc5834b7f925e2df653a898096f727cc2e64b7993062dde594822096eb297441f4b73900e20fa5b8c1f9047d2dbe1b8880f107d2db624c8b6b967629725b4c6290a9a14d25b3c83f16cb173452c8b6394fa27ca5b0c1f904792d7e0fb823a96bb10ac47d888e96b725ec4eeca1313b92d664908a1496af0b940ea827496ab1e245a9c8e10f812d463458b3700d52d3e5228932969b253c53a8a0a96971cc43c68b4985b21f125a3c49b168b26045a1ca751369223644b888d0f8210843c48864968310ac47d8896967f127459ec9771677297c4db4b398d1a2cde4998a45141d2cd60c48387093d2cce3b182eb160d2c661788b18966323e43544b1f8ec602b43248b1f002614d2597c9d9165b297c4984b2b92622ca652f8976964f01ac592c11f164724bc590ca75129d2c7e21b8897112a0cbc09d88e107be219258eca7d13552c6e48e898496331cc40ed8029162f08ec38087c4962b0474589c985162329144a94b0f942a05144908962961b2834585ca5f13b12c263e586f50f8d2c1e02581e1086a09d2582c76f04e92c0e4ed8b01948a251a57fc299053a2bf6232824695f70b8c0eb803d04e9) (ReplayFast.packedGroup 6 0x235c2f4811f19232d343434c8f8a3e13a4064851318c6004455d8107039632361c88aa08aaf0c5c552851f041e0834105801718a2155c541801917fe321c2c384d501522e2428986f90d621b3439f873b0b6a2b0455f86290c7218ec5618a8d119605b46458aad036e0e5c0854c8b8816322624f8c110241321e62884e90cc6032463185e310561ac2628c6070c26161a2abc51f0aae2ffc6288587156e135405d85130a3614fc2a0854309d61ac455e873f0e762b0455f880b0be231c40b481b9035e2ab454688d9107e296452e8923123625644db8143093e10f42268443080e2a745548a9905a23216121829a98a3147c2c284e90cc62ad4289851918c600343588abb0dee1cbc37a87330d8a07242f18abf0a962b0454c80b700aa17f454e8c5102d206e4556844d11b2050c641c84118db31944ac4c518d4e024c45a82e710822ab4532844d02ea1274622c9211379155e28f81c5036a155c2c384d5015200540858b25807a0e4454c81c71541155e0648c6c862f083c106820b002e0c5c592851f1562155c541801917fe31f4628854d0abe157429b8abf157205ec0358931126624d448d891d123e29744dc8a47188e2ab4641851718fe3114357873f156a2af45608585101a235c55b85e9107d320e0e284d700222aec36081cb03921ecc5508a9911ae23441d1842715822b0c640c7e90661311663f86af0e7e2af4560880d188931fe3588abb0e661b045608c7b91ae1eca628cc7d18f6314455c4c7d8c1e186c2c34c5182f631442c38ab709aa2e2405f86590a261be40a286b112b21cec4918abf125a15540354c518a3e16142748ab50a32318c3588abb0e5e1ccc3628abf18a22b0263dc333027e188463d858701a62adc26a80a91712040c05f85130df206dc3588aad0e7e1cec5608c21157d31ee310851f09d2198c289851918c600443588abb0dee1cbc39981cb0bc62afc5608aa1016e308455681b718f30e8c0854c2182f22eba2abcb25062e2ac428f820f041a082c0e280170ac2155c2c284d5156e02fc61085e50c362ed42d3861317fe2b0400a8ab902ee203c01e8659028a2a644ac895d0392248c48d8abb14b227d463ac83f0b9a235c2718abf0e761452610c585156e02fc26a851f0ac2144c28d84e30a7e150c27586b1157a1cec39f8815157e2b046108ab90cb217a446b8b669843161455b80bf027e0ccc0698c2117fe31c40b481b9175e2ab2638c585156e17c4030808b0d421a9c5f8803d0c5218e445a8a8d15322b0c41f816b082629940908c6f9242255a610c0a91781155e592851f062e2ac42b08333040e083c106820b027e005c2c38ab509d2155c5ff80cd017231bc0b48c710bca181c2e785d30c1a2ae45608c210a2a31d4357873b157a2afc4068baf11ae20fc5568a5b035a2464546894f18ef026462b4c758a3e15843588abb0e5e1bd43628abf0a96235c02a8841153a299422d827b12422652610c51f0ac20ccc10284d7001a143c3588abb03922a64610808d00aa31ce2a481fd0e1131c628f84e90ac2144c28c8c63001a1ac455d86f70392178c54c86630a8e2ae4610808c98df02e428f84e90ac2071463685e50c0e183455c8ac102ee31bc28a8c711532071c0e48aa115761abc39d86cd157a2afc40688d7175e20fc5568a5914c6248c48f8959134625240a1833f01d6114c17e809501322aa41978419151931c601e8c21012531be28f856109ae003455d80930392308454c4c6d89d21584289851918c60034358808b0dee31aa2abcb250a3e0c5c55884e90ac20184103820f041a082c00b80d50c1e008c289851918c624a400686b11576244437b872f0e661b040e489e1157e2b0454c855702d206cc0da8aad15722ebc61080b7011a31ae2a385e28aaf147c558856100c2022c049805518420b9c54e8557155a116c13d88d9132a31a63d98c679242292261bc51918c630da632ca7d14b1318e28986cf0a3131762138330975f112446c8baf028531162fa88d7107d2c9618b8207041e083410581c5002e147455984d1188a2a1400c8bff164a31742c2861b18c302a400a852718b531760b484d10a3a2b1c62e854d0a4e15a40358015159624bc04a80a112322a3c4a78c5698bb161c3078ac702d2144c28d84ed0d622b3c39d873f15a22b4c4068c5d155e06dc56585550bea235c0358c5f989620fa62ec44911b212744db891b14ba20e42c7883e964b0ccc09f8b250b0a186c05480d302052c96268851d158e31542a685270ad200545658095014205ec547806b0c5a2c9262ac5870c1e147456384d10a26146c27184ed0bbe1ac456781030e761b2c39f8095001202840538ad10a6a2b4c5478aa30c521f64406816d023e25344a789231232289c4978a5b0de601ac3d38838988b134428e81c50ada00fc00a809518aa2ffc6228c3b0b0a169c62dc5130a361be427b4c3b82d202e45638c3b159617dc07589411286248c48c8959129e050c2248aaf035a31665478c578c5a047a61dcac70b0e05a405c81b90c0e2abc289851b089213b40a186b112b21cfc4918c3b15a5311605c813f17fa024c0458a9b00be071c16d8aa3155e02b42248175188a2a3a62ac03f0a3a04fc54380a90142029c54d8ac7151e2a8c5fe8169036606d45578acb0892314e201862d182526a64b08341123e26a2628c5550bea)) (q (ReplayFast.packedGroup 6 0x2a3c05a8c8f02d6047c565894f0c7a246456a8a5b11961f444204c8f951e2b1c2fe86290cfa05dc46b864f023e25344a789231232262c4a189b5141603ac34381410cb609ec24e8ad7153e2abc235838d191b0b6c36ac42b11ca12fa03fc0ad025e2a8c5fe81c71535008e18b820f041a082c0e28017154a008c558801f003a2ffc541807f0bca1b542c38ab70152185c2d185a50c3a005455c8ac117e200f432c8a8d1532071c0e48aa115760e443578331157a0fac4058c8d11b62334556842b158532360b8883f14b22974491891b12b226dc0a28b35016e2ab40d981008c9b153c46b864d0d151b5603f85e515062ac428f85850ba217542e7860b0c222ad46478ab915821abc55e86d50ace2afc46b8c75099216642c9859b191a21040508a5b151a24640b886d9929e047a36ac6af157a179454186d50db22afc6468009014e03e40498aa105d6071c54c4c8d9506071400a8bf1007a2a3454c862d02e2071c5508391191a1fcc0808ac3036623346458aac8db3147c2a788d718ea16644208a5d123629043d8877b0efe152c02a8a9c8dab1abc55e851f038a132400680110d9e1b5436c8c75157e32b417982eb155a2a640be81c7191a2a82656c08d0a921f12646c39102020cb419881a703660c141f58a8d155a2aa43168443182531d62a788d718ea20fc37386ed0f622f842814c7594ba298448d891d1482276c592c7b10dd2140a03fca831562147c0e28b250ace159455f8ab918ea161c0548cb1002a00f403f8a990216071c6464c75819231d40b48171020630260508a8c964b2a0c0e28b25157206d460485870152042c1c88aa10396071c55d8a9909be31fa604c1b50a3e08140e285850cc6032464786a10d4e040c08486af002202841cf8c090ca52c9654181c5195a161c55b80a90cb232c45928015016e2fc401e8a8d153205c40e381c9028a2a8455d89590fee0e4449185b50662253431483eb024132c605481c50b5e137c55d81cb03922a8454c839102160cc40b481a7036610d45468aad15862354657c62f191532b6558858501922ad42f98c8f19522c940508a8d02e203242c28ab50be632a459280a71542071c54c80a1151a18b4004851f038a31d455f82eb0ec2024c0468275036601541f58aad153a11346094ca9899200440838103073e0e5c1c881a715822ab45508a8d0fb2236c04e8ca698eb161455a85f30192147c2a78ca9164a02540508a8d0c5a047c4a78a7514161a1434686550cb622d446e8c75158a2ab42a085dd195711bc4584b25838a0054592810699531324008810702060e7c1c881a715822a8454688d7013a1f64653c62d194b21042cf8c9d94b629d44f44c8f838a138455d81cb03922a8454c80a718ff00f400a4023862e2a9428f820f0416005c011854d0abe15842ae85390a6e2afc5418ab9003205ec5ff806b18fa24b449989351246247448f8959141e291c63a8587156e135405486590a2e051463f86cd0b7e16d4314868498eb16140648ab50bc6208c4148ac1158a17d446b85578cb61a2a011c317154a083c10680170aae2ae40118a83003205ec5ff8c7d191e161c55b84d501522e2428986f90d622af439f86cd0e762b042da8abf0bd2202c314855511ae1a34326c83f0a1f308c50640238aae2ae418b8aa5040e083c106820b038a005c01185e5176a31f45608bff02ee143c2c38ab709aa169c32c80bb002a051401e895912ba2a64491891b039229644fa8abb0d5e2af44058c748a1f2ae463e8bff02ee2ed456085e500c2147c0e2858509d22ad428784d70a2a1b34365873b157e235c64e8a99038e2a8464c8aad071a193400a833117e20fac2158a8d158618b43e8875710ea2104651ca73194329d452d464d956a2ae404a80ad151a1934316811f129e24645058a5b0d0e210432d87d1158a2b0c472842b112d326664c801517e22a3404c862d080e047c6088b3499333264056849f193f101c5464c9d8a3e00f400a8c99192a2ab4173808d04ea09bc02a8c9b882e092264cc095136a26dc48c891b129e297442085950fb2047c55080ad1519325624e849f089a0fac54e82d104e9143e2c28ab50ba6173c28f84e918fa2ffc0bb8bb5158217940e286b115761b1436081cb03922a8454c803d0a1e14540088c95157e1e2c175854b0f921f1402a88b50eca2a744208ac314b2296c52e862b1246246448d898b14e6283413e827b10da1a1c21e889f192f21644598ac4992b147c46b884114b22974491891b131629043d5877b0a96015454e827b089a11545568aa9071a109c637c3050651143e5da8ac10bca143c3978015157e025405688d7151a210461bc62d14ca31bc08f40238aae2ae418b8aa50a3e083c106820b002e008c5ff8177186e161c55b84d50cb202ec2f585130a36051427184eb12ba1ac455e891b0e7e27d45608c939016173261bc1770a3e07142c284e9156a144c28c8c63186e17dc00680110d622aec39786f50e661b140e581c9157e2b045508a9911ae210452e891b136e24e455682e7071a109c046826b0652015418282489273147c24e843d089a2a7402a82d10539008e0308557157213e418b8aa5038a005c06a8023124e243c49c8c8f0b0e2adc2c484d501522e2432c8513002a1be45f8803d0d622a3454c86cd0e7e1cec0b881c70b6a2b0455f809f0c52) (ReplayFast.packedGroup 6 0x2a625e3c585156a17dc11b823b075e2f6437b8ac1157e178c32a820c94cf14742c28ab50bee02e403081770892050c4ac89231282253452c80eb18ee02545468bf1002a1384665860d122a2b02199c06117fe05dc011851d152a071400b83330b0e2adc05d86590bd605144ac895b12ba248c48c891b1282253452c89ad1452299c1b180df19d21ac455e8bc7155a0bb4667824103d207d43858bd90e821d0c54e8abf15822ac43bf880b09ca1bca5e3c4df06c60dec67b8aa10b4e2f1c00a83eb17e204745464cfd85da333c12081e903ea2f6454e8abf19f71dfc13e4cf786c60e241bd8ac115421d043f580b300f608f41a9832c99d307e466c8ccf15820e245564a6780c205dc54a81c501d6025467486b10d66137c00a8bf1151a025c55081d3071e1fdc4b28bc7065a24341f582fd060a299c0908aa90c5e0f0c1e3845910b933a60e286af03f2336455d8ccf15821b1435d8aad122b236c42043338cfa008c28e8a95038a04fc00b8585122a1744674833306c633dc3588abd19be2ac43138741048208f417882ed05ae07a455f8aad153a153c46e870f089a1dfc3d88cf9980609ea67bc1f919b233bc11e4ce98a3a0a8467986b119d2337c5568627072a33d63a0824099e707e466c823b19df1cdc3134333802e008c48a85d10b9e16145ff81770cfa147454a81c506661ac455e8cdf1562189c1ce874104820bc416b8abf153a153c387877f19de33c61768aac99df2374226849d19db1ec4675ccdb1371337e2b084d719af1d0c28a4333866601845ff81770cfa008c28e8a95038a005c36e81f919b2333c5608627155a13e42b08025199a249454e890d196e25b40f9491597fe14742c28ab50bee05dc33e8a95038a04fc6658ab119c6337c48a8ac106c60e2455682ed199e09040f48cd699c7161428e82a119c61ac46748aad072a333c12081f517b21b3c3658a9d157e0aa454c803d15f600542168427016933a6150851d19ca08ec0fa8a9d05660a9455f8a990ace339e3b0803d1959339624682a10a3a2f6436786cb157e0afc54c803d15f6307400a812d0379338e150851d09de20ac0fc8ccf047608dc5568bd90dea2afc15f82b315322a7401e8055011a0a7429c834b0bc5245628e8a9519962ac42c28ab50bee0ccc0bb81c519be2b0466981e9199e2ab446d8915157a1c4c377883f14ba246c4db849d00fe10f42288a9d158a0b5c02a879b0539245646d851d0b0a2ad42fb85b700c205dc54a86af0dba2aec0f986c70d8a1aec4b78841122a296c52e8a6113a2246448d891d09ce253c4db89db18ee01fc2818a8d153a15345f882d719c301540464cdf8b0a2ad4411839d19b21ac455e874110a6215412087e5116a0bc41718ac3157e2a6431587570a9e1c3c34687b319bb283c66dca45148533661ce81f90e6a08f2669ccd3155a0bb41ca8ccf0482335e0fa81f90e162f6454e8abd157e153c46b8cd58efe3012669c5f702ee32dc46d8a9d03ea0b5c11d82370e162f641c78abf1542153c04d87d910822974531891b123e26dc506894919a31274345814101d5333e1768395046d333602a87990a95332e2b084e918c6146439b86b09993100c663c49f18220472662cb2114b5330e507868a99831ccc65fc73f0d6132f62fa88d70d1a16544204cb9885a09d2543c461150d32de03f844d137232d613d8cb3923a2642658ca59190729f44c54c1f871a11bc1af4c0f83660e5c0804bf9889a2a1e13d8c1f028d0c5e0d98cb8841f06cc5e2420d82ee235c641814480ff236c226849c80470c5c107820d0416071400b80230a3a2a9c03f8cb115660074542803f150e2fe42c34a878a3a04fc65a8acb007e2a1c54d8cb1156616140648ac70be632dc60784dd19662ff4566861102d2069c0d986c503962b4c5478aaf1546236c31688411916297456a891b16662834568854f0d1932d62b88cb4996f147401f8a871536071400a80a71546072c566876d158e04fc33e85f3181e2ff40b481a703662a3c557862d0806304c22684430a6a2a7c555864f05a2109413a4cb38a3a004426e8107159a0e440e58aa2996314740e2813f09a231f463080c9196632c456585690a361b2c39f873b15a62b4465a8a85196e00240508535151e18a431e816d15aa232c6458aaf197706dc65cc397021132de0e28c61019231f4268851d002a041c02583911536071c5514cb58a3a00fc0da8a8717fa2a6a630cc7d09a214746308586996319f463e84d10a3a071409f858501922b1c6588a8502f632cc65a809501422a3c316811f129e2464497806b0a9a155428d873b15a132d60818107002a0e5c02481be996731f4268851d038a1ac456684ed0396144c5518527014e0052658c51d0b0a2b1c63e84d1038a15b401f85130a362a1c00a84ed1536025405080a70d622ff45478aa30e7e1cec0b4862d023e2b4c568894f0bea1f6446b8c379232296c420407f862e008c28e8aa7040e083c106820b038a04fc00b8bff0032007c5428ab30ada00fc2688015012a32c42f28bb518a2169c5698acb0b0e2b1c0bb85d10a2a30dc365873b0a6a2b4403f8c8f016930de04a86b1159a1cbc36281cb15a22a8c46b80ad108230dc5474cb1838a134401f8015012a15b45ff851d027e144c28d86f90d6213dc365873f0e76161429a8ad315a22b1c31485fd00fe))) (q (q (ReplayFast.packedGroup 6 0x2a74552845b04f6264448e895f1862051c0a18ac10caa196405b8371156e178c5568c7d1a4a2ac2694c6dd152a005c5ec87350e6e1bec55f8ac1156208dc2a788d70bfe0a843d98a41148e246c48f89d914ba24d4281883700d6171c01084e7124a29a44e44cf19a5e14740e28cf10d622af46988d33156234a456083b3047a09040f482a11a72346e55682d505da0bbc54e8a83157e154468d4d39854234e4552820305ae0b645418abf0aa2311c69dcbbf00d534e60f483b303ea2a742268bf904f619644c58ab71246184441189b310aa34de45a849c9a5307143588abd1a6217fc3898d37155a0eb411e824105420b541778203157e34a42648c749a6f071446d8d35154a2034224883f14b22974491891b134626dc24e84990542090411d83a703d22a84186833c9a6b0e6c11e824103d207d41508cb7153934ce63e84d71a1934c63858bd90e821d0c3678abf15822ac42a788d70bfe349c48d8a0d0d1a1a2c68e86590cb62ab455b8ac5075a161455a862d0b2618ac5468c75158606a4150843111ca131a697c51d02d205ec0be81711a5b2a0c5568a8d05da34ae01d8c1c9a53153c46b85ff1a4e246c506868d0d16347432c8aad156e16140648ab50c5a2a3405081a90201349e4ec8a5d108220fc40586ed156e140c2c28599156934762ff88d70a9e1a343458659156e161455a862d0b262a3463a80a105922fc400a4cf18a3a07143578abb0d8a1b0435d8d1d154a11fc6938ac1076608f412081e903ee1c1c38282a1153a116c13d8991123a257c618817b02fa33c45414c31828e050c32a8659016e30c455b4d2788fe147468e8aa51a422ac46928aad02fa03ea692c3ad047a09040f481f705420bb41778a9d15062afc22d855111ae33e667c87b281f714746908ab10bfe1abc22488db122a342452c8a5d016e02fc491891b156e25644db858509de051c24c849d09c2195432d82a1158a090411d8825074e07dc2f18aa1153a03ec20182b1002a348e5f88a8c9a43147463e84eb0a2e146426a854d0abe158455a8abf150605ec682806b05420b241208d1f875a2ab223fc51d1a3a2a945ec87350e6e1bec37a8abf15822ac42a788d70bfe210452c8a5d1246246c4ac89b714821ecc1508237075a0e9c5568aa1089205f416484990566051c54183ed153a196c5548055053a11fc5624d1d83f233641cd823d046e2b045ec873705422afc558854f102b235c3d985ff1082308c52043338046147454a81c5002e2ffc0bb83331506006c558881506c6036c68186b1157a135c3a18d0d047a09045da81e905422b041c48aad05de0b5455f8a9d0aaa346e3bf8d1980d6345e13e8d07990624b2681c737047a09040f481f703f20a8454e8aa508b6309a40acbff02ee147409f8815154a033405c8d030d622af426b87431a1a17945da8ac1101a341c55b8659028a25644ae8923123629644fa85cd09c61b8c28a883f0abe235c55f4d078a3a34345da8ac10bca16142748ab50a2a15342af8abf11ae1c346834d038a3a205455280b9038a1abc39b84eb15761b1435d8d170b0e2adc26a86590bd6343428a8bb50abe340a68bc737017205dc28e8585156a17dc5f68ac11a122ab468882a105de2afc68ac5551a2734140354d118172090411d83a103ee2a8454e809b08b603ac687c1431a172ee44a04d0988922454636814297db13ac39b860d103e2fb429c85e2902b05dc28e81c5102a1ac455e84d70e86342455b80bb0cb217ac0a2895912ba248c48d892d14b227d46868bb51582202c68585cd155a138c1ca851504821534150806a9a1b145c29b851a9a17202c46d85cd0dc620fa684c51d0b0a13a455a85170a2a2ed42a6855f15822afc3868d0500d60a841648241072a2ab2682c9311266246c48e8a5d141e32f240ac177038a1abc0fc8cd90e6e2aec560823b047a1b1435d860305420e541c78aad1542236c0e6884115322974166891b153a26dc03f433397fe008c28e8a95038a005c1998aa5102a0d8c1b78377155a2b041768cdf84822f1e39a87410d6120565ff851d154a02e409f80cd02ee07145e386b1157a2fbc55a8585156e19642f58815028a257448d89f50b9a138c2728cdf15612fbe28e8abd0d622a9405c806102ee17dc6828aad05da342411d824104060ebc1d0805515822a84406809b0fb203ac4a189491232247c4a78a6318ee20f4546871317e22fbc5584d098bee1c2c5ec87410e862afc5608ab10a9e235c4068d07907e2974531891b123e28344a4868d0b2e03aa682c5f7017201840bb8449028625644ae8923123625044a689b3134a03ac63b8d07012a026c5468aa117e20054367823b048207a41d48341101a2b025e3cbff017205dc28e81c50d5e2aec36286bb178e2adc32c85eb028a2564491894114b203ac6828d09155a0bb412083af1582203c41e4d098cb205144ae891b134a256449189b3038a1124683823b048207a41a0833b101e0c4456083a91541341e15082f1188e2afa682cbd90e6a340e55f820d15812f1e28e86af15761aec3628bff017205dc33e81c50b0a2ad42fb8a67155a0bb45e38cef03ee1bec54e824108b60e840a18aa112b2026c491894101d533be11b823b075e33ba5e3c2ed09de14743578abb0d761b140e28bc70df61c1412085e3074214e42a38aa1011a34060e68cff807a) (ReplayFast.packedGroup 6 0x2a0a6c2c51d1b0a361e0b4816f02f22a345418bf11839361646c851d1ab62a746bf8a830592360e2a9806b165a349a5facac117ea17e46c0c585156935fe2b281b51ab1356e1598d569a0314740db83ad1352029c55080a1151a071422a82ed05c22a0c54c816d039a106c616c6af157511561d682370df6115420d49a98202042c2ea8c2c88ab0eb40db851d027e08dc19981f51aca2a0c0b68a8d0142040408585d501a50cce28e86b10e862ac455e83ad036e2f6455f870b153a080c1998a830aa60ad46ad8d3c88371474358874315622af41d681b717b22afc38589a905420bb416a82e115062a7454c85530efe01ac49689351246247c4c58a4704fe1eb43d8843d08aa1d5c45a84c11552106c56149a98a3a2af41d681b7046e07a468081f5154a203468c89a9087a117c26288f11589346605b80bf0212182c55b4d0183d2147455e8a9d04061dfc1998a830aa60ad468c4333836e30740048c0f02160324616430d8a3a0c5455c8023152a071400b8bff1a5a34041998ac11ada2ab46be8cd91ae22a9455880b90892006c0a18a8312b225744af85651246246c48e89b3134a264418682a105c60b5c178849d092a2a6454e8abf116a231c46983ef04fe2b145618aa90ef619a440c886111510c360e28cd9154a090411d83a903d207dc3808aa106762a74186827b09320acc45a87c9157d35f628e8d6d155a2edc00b8d2d0d622af46b38ab100362a0c2b28d7b05420b8c16b82f115322a7455f844d0efe355c13f88b5118e262c56289230cd226cc3538495193f06bc64f4d7b8aca34b428e824104760e741d48aa504062a8405c844900aa050c048808d12b206bc01e8923151a2a644a684071aef025c08e4d6d976e005c1d789031ad208f4382885486672ffc68080170046147454a8d2d062a2ae40e28d6d155a35dc3578abb0d8a1aec6bc8d711562006c1998a83089a0b5c54e43338542006c3028a8305e22afc46c83329af3147411d81e903ee07e43808a9d154a113405c814312ba257c48d891d134a26441a0827b10120acc5628abf11da158c3e44d77802e34b428e86b1157a359c558801b1506159467382a105ae0bc454e8abf11b2355a673cd2d0a3a08ec0f48ce7153a07d455280b9101a11244d4c9a90285339e696851d1aea0acc1528abf19ce2a626bac1e90a3a354c6a88abf116a230c6b9c7c90f1e2b126b6cbff1a02005c011851d152a34b418a8ab9038a35a46b682ed1506006c5588d718aba31446b7c4eb0a3135b65ff851d038a04fc120823b07420e540f481f70e0e1c145508aa5019a2a7405c845b028625644ae8923123625044d283410676203c1888ab701d6198c6b5c5e50bc535a628e80170d62359c558801b15060bb46b2824104760e541014d678aba314426b851a9acb15940dc8d5980aa0242680c0170046147454a8d2d1a022f1c5604d2d8a3a05a40b5817302ea34b2680c51d00462a545ec8abf0e160c5455c81c5002e34043588abd0e862ac400d8605150615946aa82351ab22ab46a48d6391b2159428e8d57153a0154048808d035e00f45468a99080e127c4da89b71232246c4a78a5d023a20fc04c8d619016357e55a8d5d8b0a2ada6acc51d150615940dc83a1072a024c0488aa1154a2fc401e805501722a3454c8a9d012e0aa43bf81f101d609f464189409aab159428e86b10e862ac43028abd17b22afc3858d55155a06e41768093012208dc01e854700aa152454c8a9d04060aa43bf8cfd1316248c51e8a591ab2356e45a88bf098a11bc5624d598f5620fc3ab8803100a2b0c56288e51955355628e88d91aaa0a8416b8a9d1aaf11343bf849d17572eac13f4d558a3a08dc6a48d5383d223646a88a9d03ea2a9405c8bae9aa311345fd4d018a3a0c5455c8023152a071400b86af0e6e1bec37a8abb15621b1400d86051506159462182371a9e2ab40dc83a1012634045504d4f8a3a310c5ec8abf0e1623644208a5d123626dc68d8d49857e0acc692ca99153a00f46704d1b9272127424f8a99089210045528cf1871e2a82621cbd9157e1c2c15082ed05ae2ab454e88d9089a0cce6158840862b008c28e8a95038a005c19980d51a5e33c41b18d250d622af46a48d33047a090455881e90542353c5608d1b05421ac41b181c5062a2a94101836508920b5c16c8aa115062afc05387ed0aa22374198806b07d624d4621849a862b07a41b181f5153a11345fc827b0cb2262c55b89230c22208c4d9885500f622d455083150935353e15086b10d662af40118a950e26353c55682ef05aa2afc101854f11ae34f26a7c1e900462a541b8837d154a074c0fa8967153a243c226892704f600844c985511a9b01ac6a5c91f1269352628e8333002e008c54a8d2f19e2349435886b3157a0d8c0e2870b17b21d043a186cd157e2b04558854f11ae2e645568d43154a0dac5508d47814e3516198832d082a0c2a6a1c51d1a860a8411b81f5153a0aa415a8a99150606cc01e8c1c9a8734f411b8ccf05aa2a0c54e806b0efe350649b8d3f98ce1ec269ec1e903ea34a666a8a9c97330d8c06a8023038a0dc41be8aa51542074c0538331065a259c1f582fd060a243c5548927088600841e182c900d62e644d54d2586c603540118a95038a005c3578abb0d8e1b1436086bb1a5208f412081e903ee07e438387050542)) (q (ReplayFast.packedGroup 6 0x6dc54289a90aa6025405480a1014e161c5638a8f1546182c3ec85f902da2f4405b80c9154e203441e8a5914b629744918919123625644a7893102860474035843d07d60a8425e431180460c3454b851f038a005c6cb8acb02ee0c445698bc7075e08f412081e905420bb416a82ef150a2a7c568801b0aaa2acc03584d1176a24b428b89230e0e262c67d8ace86230c340118a971b2e2b2c0bb81c5002e180c6d283130d5e2b3436086bb067e0e841ca8aa3154e073405c8a9b05c208ec0f481f7153e116c0a1895912ba248c48d8941134a03ac188833a867f08f412081e903f207dc15082ed05de2a9c54f8a8515a2116c46b855519f10c4e6d2830d00462a5c6cb8acb038a005c5678313047a08ec1ca82d51b4e2a9c0f88a9e86270c3428f86b109ba2b3c6d28023152e365c565860302ee071400b81e91b4e09041d0839515462a9c10180b9101a36ac5598db101d625044a48923123e25644d18a6302860cfc22f831315ae20f441d870d116a2b442b58da89b63147c04a8097002a36be0248a8e9b5b147c01f856d002a146c04980950b4e30ea6d5c51f0d621374567860302ee005c00d8713150a00fc00a80951b3e22d446088d715ae2b442b98da98f221f226d3c2a105da0b541778a85153e2b442aa877f0e1a235c6024da5861a008c54b8d971596180c0bb81c5002e1c2c5ec8cfd15a22acc46b801b0a9e2a146d086af0df62b3466786c5154e210405c8a5d14c6083448d891f0cb228344a48ac90d1a03ac6d1c5850b2e2b1a6d0c51f007e2f64568870b0d622b3c26e86cb002a02546cf8aa7199e07a40fa8d989b3f02e440680eb1b3b20fc6cdc9491426298a6ccc2ed0a3e00fc54f877f180a0aa454d8afb193609ba6cbc51f002e33dc542801b156613442b48c511b27146c67ec7370e861ac267bc03f0ae224f60dc831585da024a186c023038a04fc00b851d152a0c5455c830d06c633f45568cf717fe24f45608623178e08f412081e9054236246c38a9d03ee07d43588d9186c62a941b28aa1014e01ec0838d8f8bc2034a6c3c44d04f6262c4c88923123a25344af8143016e041c04a80a1014e2a345508b998806047249ec017038a14740118a95062a2ae41868cfd155a33dc5ff836306e20df45528aa1014e26a40b48b99047a09040f481f503f20a8454e86b1089a2fe4359827b03a626444b2891d121a257c49e81430b8a03025ccc51d002e07140118a95062a2ae41868cfd155a33dc5ff836306fa2a8405389a9036a2a0c0b4870b17b22afc46c82c917321ac455d87370d822ac46b6c55300d635a63d98d01926a284c5234b998a3a008c54a8bd9157e005c0e2831515720c3467e8aad19ee2ffc1b1837d1542029c4d481b5150605a435987430d9a2ac42a98b9899ef0d8c1c4837b06de2b045508aa5176e3364358807b19ee208c2c34cfd861a0d8c28e83151572008c54a81c5002e037c5ff81b71b1e26a45e380a9014e2b042c38aa10c160dac5e880c91549037e1b1851d002e34b406f823d1ad235b40fc8ac106ee2a9206fc0df06c6147400b8bc715820e0c1bb8aa1154a33f439b8ce91562006c5414cfd8a3a2f6455f80170d622af43a186cd1562006c54181b905da359460e8a9d00122fc401e8331151a2a641f582a9023a33f4641894c861b147418a8ab900462a540e28017061a34046c78aad18561abc55d8d870542364c6c88ac10c460ecc11e81e903ee1c1454e88551b2b22d46a84d9382d205bc0bc8a8d1506028417189a915320e9c0e68aa09b2314743578abb0d761b146b88ab1038a313c54c81cd15420e9c11e81f71b21313e41a8bf505420b8c1728a83157e154c46c8c4e9b23147454e82a1027e07a4380870717f2346432a8abf0ac60bc402c854a9b0f14740e28d011b1e2ab461586af15761aec3628d711562090411d83b3074e0e6c0f481f70e022b045fa8aa1154a2a740e684491532361c28e8d19157e158c3e287c90eca22d45618841080a2db268cc8d905663542615c51d0d6234cc5588c2b1b222b0431183b3047a34640b4816f1812042a68cc3b30c460a846c982d705b20b340fa8a83157e2a645528553089201ac4968933124624744ac89b90286125468c840703562a326c9c1e90d622a741018d51116a215442b88230fd6161a6c8cc2b054214743588d3315622af46c8816902de05e45468a8301420bc417182d713522afc54c8a9d074e2364226877f154209fc2008991177a125a6c8c51d106a2fd438982a11b062afc2b182d9153a36446a881e903e208f41cd8aa49b23147445a88c3119e2b14561878f0eba1f02615c51d0d6234cc5588abd048208ec1d9839b15822fd455282030e263614224880d1afe2afc54185630f261f143e481790ec222d454c883f057a30aa6c7c1c5036e0eb411e824113520b5417080a9014e2a642c38aa10c1607345e88abb1b1b032435782029a0314740e28bc7158234045568d8b0d5e1cdc37d8abb15621b143608d8d02d205bc0bc8a8d150602845f889a9046a30726c6c51d17b22afc5e38ac111b21c2c5fa884114ba246c52089b71b1a0a8462187b30aa62a0a6c6c51d046e0e6c5528449093a0acc1648a9d1afe2a0a6c5c51d178e2b045ec8abf0e161ac455e874315622fd46c282351b0636260b4816f181226a26c1c2a111b2356c54e82d71b06) (ReplayFast.packedGroup 6 0x6c5428dc706c6036c11e824103d20a8416b8ddb953e37662268c26979b13442b48bcc9b8f147c0e2813f007e15c46e586af159a1b1436086bb1bb22b4c66c8dc7154e017c6e0808d0116256415082e3035e248c54d8a8f12fe101c12b4dd98a3e374c6e685e50c0a375e5598dd589a2146a6e9c51f1186233c46c8ad715aa37465688dcf8ec62d526e6c1751082296452e8923123625644db8dc11b8a2a9c0fc823a9b97147c2b8803f02ea04fc3588acf09ba005404a8bcd156628d45698dc700be2a7c046808b089a0a8417182f1035e2b443bf8a9b151e09fc20389931b9304744aac91f12a9371e28f857102ea0b5c127824101262a9c1d481af1b822a8c5478be392b62c846bb4a35946a244a5e6cc510a3528d628f88b5119e236456a8ad10ed2259617887ca922718143898175027e367c553824f00be2a7c0468d5b05e22b42127c2d703ea08ea0e7c30d06222abc0118a970a3e071400b870b17b22f1c67e8ad115a62acc46c824f06c60e241be8bff1546029c4898acb02fa153c2ff81cf150a0b240358d6d125e24c449989350d82246448d891d123e2b340e9894f13b2283c52386af09ba1b344b2868b0f622b3c00a8331121a1964374804907d6278c2c18503151e166c08e41cf97fe2a8c053851f038a005c030803f0042005449289270992137426d890d121e1ac456685871392259c36e86c10b6e073c27382bf17c6140a489cbff1546029c54b8bc715a62f6456888d919fa2acc385851f038a04fc6de89a9150a05a40d582c90aa601ac6b68a8f125e1b0448c8acd03a6253c366896b0662244c1f5893b023a04842cb809e849f0c340118a97178e2b4c1888aaf17b22b4446c8cfd15661c2c28f813f002e093c35786dd159a1b143608bcd01aa35b454280211b7a2494565890d02fa153c2ff8915146a297448d8a0d14821a2c3d987a90cb60acc3c34d6d82f20b246b64dbd9b7a324a5e6c30d049e1abc56686c50df21bd437d8023152e2f1c5698311155e2f6456888d919fa2acc385851f038a005c5ff8175003618145428841007e296452d8a5d1246246448d8959129e26dc6e08aa71b8a08dc6e1838f1a822a8c21e8443089a07345558a9f179a2a6a6e2c2a105ae12742268a9e9b87147c2b8823701260e3c0d78aa31aee2a3a6e0c175017236fe22481429aef100c6bb4cd1893a127c21e8443080e0a5c55582431535093e1868023152e2f1c5698311155e2f6456888d919fa2acc385851f038a005c3588acf0d661374524824f159605f42a785ff19a22a14164806b1262341448d8ac714ba161441f880b1591334654b8bc715a633f455985ff17b22b442a780d511b21c2c28f81c5002e018401f8021002a249c05480a7121e2b1c55189671b32074415f8c74849f2f1c5698bd915a2236467e8ab30e16147c09f8cd1054236f454281790aa601ac6ad8933126a2a7c48e891f059a26e45238a9b093e093c3d94dbd807e06d42b88dbb85ae369e02f808a99a32f1c5698bd915a2236467e8ab30e16147c09f8c93150a016c0bc82c90aa601ac6ad8933126a2a7c48e891f1372291c24e87b1089210f43bd8aa703ea0a72649c03f036a15c40494a498d621b2c28f84dd19fa13cc5678bc715a62f6456888d915661c2c00b8bff02ea006c3028d5b150a2a7c01f82d7002a02546cf8aa703ea08dc1c78aa314922b2c64982bf15362bec13783eb04862aac2218d41175a1262649c54f0c0a05d446c8c7509f6334449189f31b322b1c2c28ac9017619646494d998fb2164c6a3c8410a1e1a326a0cacb17fe050c0a380b70176195432d8ac915ae161441486270bc533460ba8941136628246684a498ae2024c29a81af0c6e02d2188c023061a2a5c0e2801706220d8c40a8acb149208f412081e905420bb416a82ef150a2a7c6dd8ad094930c340118a97062220545658363038a005c3858bd9178e33f45688ad31566235c2a78d8d17fe0cfc35786fb159a08dc36082a105da1ecc5428a4902f601ac4908936867f2f645688cfd1566153c5e38ad311ae1c2c1b1851f0d622b3c26e86cb0d9a36cc6a3833f046e333c1508da7150a01ac3758d40867f07a40fa833e9a8f0d8c553836b1a8e2a8a6c6c81515962f645688cfd1566153c5e38ad311ae1c2c00b837700362a9c5428ccf03d21bec0fa86b1159e1b2c6cc481586c6005c6cb8bff036e36dc05480a70b0e2a8c3058bd101921784553836b15a6240c5e388548623008c1868a97038a005c1888bff075a205411e824103d20a8417682d505de0b845428a9f15a22a6c6c68acb1b7705ec2aa806b125a248c4c5827d04f61dfc22d8db9959e07e45534d8d875a06dc6db80a9014e161c551860b039a2f446c68acc902b0eb40e2870b17b22f1c67e8ad115a62acc18986af0df62b3411b86c50d820a8417682e1150a2a6c2a981cd1546029c6db8815159536de0db89a8862733f45598bc715a62f64568870b075a147c3588acf09ba1b2c1898acb11ae153c6d98da50dde20346d3833f154e36d60fa82369b67147c0bd8171150a2a3c01f8da9814200526d2c5ff11ae20fc52e891b141a153c28f864d0d1a19643148ac90b0a2b1c316862b151e2b5402480a1035233e6218813c867f2f64568870b153e36643bf8a85056a3012189ccfd15662f1c5698bd915a21c2c1d6851f19ee)))) (q (q (q (ReplayFast.packedGroup 6 0xeb428e8d2f02da2ae45468455814236da20dc51d075a115411b82e115320a8467e8ab117b22afc1f18a830aa62f1c560806b125e24644c082550eaa2aec3578abd0836338e6988ab888ab14745e38ac1044a1bec11484550d62338c55e43e385da35541f18bff075a06cc11b8dff801630721f1c51d05da37ec546813f021e35545e38cfd15622fd45608bd9157e34b41f186d103b6075c55d8aa115321d543eb8097081a0c8412c8dfd933e114e52f898287c70bb46678237154a0e8405c8aa1060e025c07589411286248c48c8959129e050c08e843d08b6114c1f5840d153a2aa454c824307c537ee0308bf1035a30726aac2ed0a3a2f1c56082250df61ac455e8cd317fe1154671cab91a5e34c2669c51d0df62af4115822503d22f1c67e8ab117ea2b045ec8abf0e1604fc06a8d2d1aaa2ae46fa8ab70b0a2ad43138bef19c6334a4b0c91f12c137e648c89e90b3d37de4ac80b7028537d632c880b0c9937966368144963324845324311817205cc0a1430d8c162f2a0e8c5f91081073e0dc85650121008e01181c5027e005c186851f152e0c4455781cf16322ffc0e88363047a09040f4896715a6371c5428df31bde22d46f28ab309a231845e6851b0a2e149c2ef8015021202840df4df38c2237c630e85869bdf0d8c42b88550e0a1ac43f587ed0b0e2a8c4118ded86ca2a9a6f2c179054207a428f81c51bda2b2c2a8806b125a248c4c5890f153e07dc16c86b1159e2b4426e8de49bdb0d8c0e286230f421abc3828acd10aa1b0435d88ff1ada2b423d0c2a106c6147c3588acf09ba3794568856f11fe0b643af88550f82080c40e87a09bcb05e42a9870f00d635b449a8751123e1b6c52387ed0f622a8c3bf83651bbf2a7c6edc1f5154d371e150851f027e36f416b82e305e22b2c54f8a9b15a205f422688dd17f209ec32c865b13162b2456b89230c22206c4d988550936237c2048ad492cf0d8c12082a1047a07a428f837106fa2a9c55181f903ea029c3588a9f09ba113400a827b007e14cc025804913162a1436d8a9b151e248c0bc87f3080e26cc56a88cf0935074658c8bff039e0c341888aaf00462a5c28f81c5027e005c6f28acb02fa074455984d118fa318428d85170bbe149c2b684ed002a2a146f180a115a606fc280c3b3021107461868311155e3794565817d16322ffc0e78023152e071400b81d1150a15442808ad3076608f412081e90542376c03588dd125a2b4449182d913162a7c487c44d04f5140618681d1150a0c445578de5159605f458c8bff039e008c54b81c5002e236c2ff890f0d5e37ac56686c50d761402487c51f002e1ac456784dd0e26371c568875f0db61f34280884105420af452e82411536246c1cd804b04ea26dc55383eb089212620e8c30d06222abc6f28acb02fa2c645ff81cf00462a5c0e2801700c20084493890f12ce074456983b3047a09040f482a105ae0bc46ef8a9e83a3147c01f817d152e071409f88db0bfe07443578acd0d8a1aec4208a5d123626dc6e2823b03d207dc02f8a9f011a32dc159857315a1074628f81c50d622b3c35984dd0e2607440e980150802025405480a1158e2a3c3ec811d198b33144204de596322ffc0e7830d06222abc0118a970a3e071409f80171b7a2f345428ab31bca2b4c31183b3047a09040f48ddb116a215c42a87050d621fac3f2858715aa206c45e8ad69bb70a840bc8ddb1aa22a9c54f844905b2127456889b90aa62474499806a9bcb0c3400b851f039e2f34559813f00462a5c58c8bff1b7a2a141888aaf038a37943578acd0d8a1aec6f5850111b2374c2b78ad09bd70a84158823b03ee2a7a280c179002e376c5538449093a26dc4dc891b123a297449988410a0201aa6f2c51f0d6213746f288b51186233c46c8ad715aa2b4431e87690ade1b6c3f885870c16199434f4de58a3e2f345598acf0e261ac426e813f1b7a2a140bc8dc715a215bc3af86db0f9a379415082b1057a08ec3e28a9f153637a6147804b04dd37966ed8aa70892203424e8b6b1071376e1cd823d03d207d46a88a9e9b8f1c4c0bc82c90aa635b40358751126224d436d891b123e1f3452e8a4710721b9c3d84b19839e0c341888aaf00462a5c0e2801702ea2c641b180db06de08f41208aa703d207d41508dda96330c346e38acb06222abc0ba81cf00462a5c28f81c5002e2c64542801b156613446f28ad3176a146c2a6856b15a20b2446e806b125a24cc491891d12b226e46e0849d154e11341ce8a9f1bcf07d411e4de596322a140ba81c50c06378c3578acd0d8a1aec48a8a5914ba248c48d8959126226dc6e08aa703f208ec150806b00fe155454f82d915a1378e28f84d10d622b3c6e6854d0a4e14942b580150db62b442d9870d0592344c5634dcd8a2a146c2e884f69633147c0e2803f16322acc268856d002a146c28a85a70ba2161a58cc51f007e05d40e286011b9a2b4c6f08aa71b8237744ac8095124600544d9852b09ba136c29086b1158e026c55183a91632090456888dd1b8937861ce824f047a090454f81e905420bc46efcd5111ba2b426eec1750172370468580ea9b9b18040e288db12261abc56686c50d763732489c51f007e05d43588acf09ba1c4c00a80951226367c2b98aa715a2093c6ad8a9e9b8f0c341888aaf02ea073c0118a970a3e071400b8bcd1566) (ReplayFast.packedGroup 6 0x318c28988f111fa18a431d8abb09922b145618ab50f0211843e7859f04fe320c4f342958a3a2db455f8561152a1c2c57e8dfb07c60a545468ab900161b4430188d7183a02343588abb0a8e01542a486fb0dee2a7415784a11532078455087d7063e210425c84a514b222c44918ac512b2196c230814695fb2db455f870b05420b6c1738a9d153225b455e86af0dea1bdc37c8abb0eaa09544bf89811306248c48c891b12b225d451f8a5b143e08640f58aa50666144c2f28c511572235c3d588410f0209e43e78ac5028e2b0c23788e50caa22c2199c4c909aa1b243ea8ab4852b14745b68abf0ac22a541f18ab915fa235c14a86030a3a2a5438583330d5e1bec37a86f71576350c54e80550122129414e4d438a3a37ec54684a1153200f460e808d097212c4252854704ea22c43a88ac50cb61e0423087ab028e2ee451e43338a3a37ec5468a950e161ac455e83330d9a25b454e8055011a0244004803d0962129454c829d12e21e6c5508ac5071a0cbc4028aa505fa20fc05c81ef08be0cec52c8c4994fa268a5b6c72f18910a5628e8a95052a2bf615d82af1a490a5646b851d1bf62a3454a870b052a1abc37d86f50dee2aec18f8aa116da0154046829d053200f457e4b6d953a128454c803d084e09ac1248b15154a02e422d81eb028608644ac8a7d12e52c56231830506b112863aa825512fe26044c28923123224744ac8975147e254c10c87ab18ee09e455a81430b0a02ec55b43e383720f8c0068c1c863f14746fd8a8d0fae025c4b88a99007a307404681b900aa2ae454e860311ae210452d8a6114c6246448e891f133a25e44a4831f043203ac17e81eb016e0d7455242958a3a37ec5468a950e161ac455e86cd066625b454e8055011a0244004803d153225c4550833109421054123829492e3025c2068b1504a125b60f6877f0432245e13e847f990625ca1f1c561039e31442a185128667147455e8a9503d207fc10c8d6512ea25e455c8919123a180c46b894f14c220fc63b8d6084c71c2c28e8023002e08145ec8bc719fa2afc5608ab117ea0f8c1b18333155a23641c4837106fa2ffc5528aa1014e076c69e847f046e0a844b68a830aa635b4035892d125e24c449189191236262c4c089d914ba098c3588abb0dba1d5435e86bf153220dc28182cd0b8e2a74273890f13a607cc48b897084c70a8436786cd002a0cc41f5826304a22a624b6c01717fe34f4102802300c22db4010896d14d2249269ec17d1b122ae25b6c1db014e2a945ec8abf178e2b0446c820508fe08dc15082d705c62a7454c844d16da1abc36e8abb03e61d5448782551a5f262c68dca7d12fd2db63588abd0d9a1dfc198827f07d626445de849a88ff2f6455f8bc71582236467e8ab10e1607a437d81f5157a2a743bf82b31b0e3014617854f15710cce1f183630a3a2f1c67e8ab117ea2b045ec8abf0e16008c00b847f17fe2db454185531a6233c4701833299e30a8416a82e100d62a7454c892d125e248c48c898b1302095412887550eae0fac55d8ac30d5e2af4674877f157209fc0db88fd087a1302199c51d06c62db45418d3119fa2ac45ec8abf0aa62f1c5fa8ac10e1608dc37d86b1157a1b341998ab911ae350c552836b154233a405382c10662109c54c4ce991ae01ac4988933126a246c48e891f14ba283c523868b0d1a1ec432c86e7156e20dc2c2859515690cce37d83630a3a2f1c5608db70666029c0fa8ce395420dac5524b6d8a3a33f45588bc715822f6455f870b027e0bb40d98c1d0012002c6db8101021608dc55c85d50df634bc2a788d701a6350c55e447f87c6147467e8ab1178e2b045ec8abf0e16005c1c1837700362a845528a8303b633a466780df0d622af40fa8ab90d962a742a788d71a7a0aa454c842715f50f8e28e8bc719fa2ac45fa8ac117b22afc3858023002e0f8c55688d919e22db45ff847f150605e416485531ada338c03586af12622aec48d86bd18872974420447f96da2ffc28e83e3155a0814011801700c20084492890d139211fc0b4817d02de2ae454685651b122fc411a809288ff14746788bd9157e2f1c56088d919fa2ac45fa870b1886338c35786dd0df61bd455d8237074e0e6c5508aa50fae21046a78a610a9a159448e8ab913b611fc68486bf017e139c2814ce38a3a1ac455e8d8b19c52db6011851d07c62ab46788cfd1562005c696801b1506310c5b64cf197b22afc5e38ac111b233f45588bf50e161b440ed81d715762a8454c87550fae0afc672c2551082334e650898098872f6455f8bc71582236467e8ab117ea1c2c1508d8318860b5c1718abd153a2a64357844d1576127435e89b9163609525b6ccd31a5a035428e8bd9157e2f1c5608aad11b233f45588bf50e1604fc11b8cf105660afc54e8a9900aa00f460e808d0a76159414e829919ca06f421e824315762aa468d8aa10fae0fb45b688409a3700f41c780ad08660c2c5c3832f0b5e1382678ccd31a5a14745ec8abf178e2b0446c8cfd15622fd43858e05157a1abc37a8abb1a3626cc4db89231236256452e8dc110822a943eb8cf09c0b236428e8d631572153c20dcdf518ea349c55b891b0b0a283455a85930d190f8e28e8cfd15622f6455f8023002e0f8c541855300362ffc698841b1c071b440eb8abb15321d541608e0184aa35565bf806a9a63)) (q (ReplayFast.packedGroup 6 0x31c42a388b50d4d092e030851d155a2a5438587a3058a092c57e816902fa05bc69e8ab9151a30bc2b280a117e2022c081854700aa1a846c18a9d05ea18ec320896d0b0e2af406486af076e1fe43b881e108660cbc139813507b60c2a57ec51d155a092c54a82c50f461c2c654854d0ac214ec29b85651572237457e86af0df61bdc55d874f1c060b44704ca991c0f1d5412a87b31bcb260453a8a3e99531474556824b152a0b143d1870b1bca2ae446e8c7115fa1abc37d86f50dee1be47028a9d1c063544560874f03d631f42898aa509aa161c55a80c90bea32a2702c51d00aa0b440458a99034e0a545464e03955a2a7417a844d12722eb46184afd858a31c438586b1157a1b3c368896d002a2a7405082d115f9379628e8a95058a1e8c3858c2f036a36243538d83116a31c404580550a862a744b68d51157a07ac3578aa50e9e321c2898d8b89aa161a6c4c51d0a8e19a40458ac5118e31c26c1c6a70d42212447a810b01520284329424b80c214741258d2382d205bc6918c1c8497147454a82c5049631f42b08cc115822364638808d0a8e01542a18a9d18c6144c6a886b109aa07ac37b8587154a326606485e28497147454a82c50f46092c2a685390a7a14ec29b8565157223746388c1d034e2a3464c86af0df61bdc3a78295153224e44d9892312b230c421e844d053a2a726b1cb45093d32665588a95058a1e8c358874d0d9e1b446f98015015203cc2c38ab50bc617cc3168823184a2a92125c51d152a0b143d1870b04962ae446e8c71011a01542a18a9d089a25b424e8abd13661abc37b89230e9e25646184c7180c22fc401e8afd951a2a6414ac407050b127c5a282508497147461781b5183a0244004800d007a151c4d48a990d4e212414a40e38a3a03745568263152a1c2c01180170032007c0ba8a8315622db46608abf15820b1446c80e315fa2ae430182850d5e1bec37a8abb04962a6449c82d1136626dc54e8923123611344ac8a5d0286210405d84538faa357a125c51d0d5e2aec37c8a95155a2db455f82c50ac205d412584530eaa0bd412a8ccd12fe19542e78923156e256405d8144850b14746608ac10c062db455f8aad11b22a541628a830ac205d406a870b0d622af436786d11ab62a7402a82d11532310c55b858509d22ad46318c990baa174c2e78aa1077a152c04d8285051237741af8aa49887180c05d880b0cb2379441f4afd8a3a2db455f8cc1158223642b081750e1631446218c510a3a2db455f8cc1158223642b081750e161ac455e86cf0da2318c6ad853f09d2150c54e8587156e0b442f8880b153231c441f807d035e296c00a8a8d12320254203894f0239038e28e8b6d157e2ab46608ac111b22a541628a830ac205d406a870b15fa2ae430180e30d5e1bec37a8abb1a9e26d44db89191236260450e8a5d10821f543eb86bd156a2a8412a833301662a6401e81e10029353e28e807f093a2a7421e8d4380aa0a72071c51d155a2b0446c8a95058a2a0c09f8abd01c6356c0de8a9d17e2338257ec51d16da2afc6608ac111b215840ba870b18a22bf4621c6af0df61bd437c84531576144c54c84d512722ad44db85fd0faa246c6214afd98a215840ba851d0d622af46318d6309d217c455b40dd8a3a098c54a870b004604fc00b80dd17fe2bf4541801d15622db46608abf15820b1c6a78d430a9a157455c817b11ae35660358d831265350e28e8a8316da2afc1638c7d0e16350c54c82cf153a01644b68abd0dea1be42a5851309aa00442c385db020e12d40814d4f96da31f428e8a83027e353c0b6817b151a2ae4050855d1a5e350c2748a990a26318c02380131ab1353e28e8cc115822db455f8a830e16353c2a6855d00d62ae449988d71b07341448e8ab5141e161455b8d618cb217a43454d4f8a3a33045608b6d157e31f4541870b027e350c54c8d4f0d5e1be428984d5001a004c0088587156a356468a8ab89ab314740db8db70cc61a9c47e84b30ee209d26a7cc7d0a3a04fc3588abd18c613a42c38ab7015234bc55c85550bd233a2697c1b71a5e36da6a1cc7d0a3a092c22986b10d9e1b4463184e90b0e02a400a804f0352042c697c103072e034a229ccc115822db455f870b0d5e1be455d85130eaa0ccc12a8453143d2bf628e8a9503662bf45608df30762042c0848009015202840538c1d0b0e2a3455082a105b60b9c0648a9d1a5e2a6257ec51d152a1c2c41a8afd05420b6c17982e7153a2afc54c896d157a1abc37c8abb0e9e1d5463e856104aa144c4c483331242289257ecafd106a06cc28e8dfb183a2a34006803d02e22a6455c8295039e159455f854707c52bf641a851d152a1c2c6a182a105b60bcc54e8abf12da2af4357874f0ac22bf26a1c1b30a3a2a546fd8c1d151a0024006803d00162a6414a8abf0ace02442a38055153a0a8c1f18ab913ce0e8c1cb8aa11a5f2a94206845b03d60944697827a93cf040408580b70baa161c55b85a50cb205144ac892312fe09441f5840d09430cc455043e3985e0c7e48286a6852b147454a87a30576038c35786f90e9e31f42b0851281c71e8c28e8a950e162af43a6896d0ac2356454e40dd8a3a098c54a8023002e006400f8a83156215845b68abf19822b0414a816901ba038c0b58177151a2ae45f88dfb18a2022c15082db0a8e150c54e86a70d42) (ReplayFast.packedGroup 6 0x2ad426f80149a2314742b28be3157e23fc4d287c91af61c0411d4be38a3a3522187c51d01c62ab400b8d2d01ba008c5f18a8300362ac46b38bb51a1a2ae426a8013156a17dc1874be39a5a14745f18ab91a222afc4d2830f0bca18042f58ab119962ada4d2c5670a3a002c0ef81d7011a32b43bc854911e61f22187c24104760e741d481e9154a2a842248dc1017237744ac895d1246246c4d989a5092a0c3c19d4d1191ba344454e8bad154a0e740fa823e975b37045d68c469a2311346a8849d03d226cc11f8923073a25646e08aa497c734b428e8565176e2bf40d78a8d1c1e35ec1208cd907522a945508be31b81299e28e8bff152a038c55680171a5a037409f8ac114ce2a0c00d8ab11ace2ae43018ce7157e157c68882d905422a7402c844d00fe26cc49189591316050c0a3827f017619543bd8ab709d2152a688c51d1a5a359c55c860319ce2afc2af8d1105620af454e8a990f26075c3e2823b0ec2354e0fb86b09a2334b428e8d110d6213ac28a8013047607dc6ba8a9c9a2314746b38ab911b634b426b81df0a2a08ec2748d75156e2a7432c81f519e72ec45524ce7859235c2533c51d15822ffc54a80e3155a005c69680dd0046018470a8d111572236c6a98603156200942b0892919ce24443588abb13c213ac28a851909aa004c2c38ab519e61f545528dc11bba299c4ac85970e32248c2ac8a090d19354e28e8ac11a5a38546888ab917ea354c70b8abf0ace339c3588abb0f161c7c3e28e190476386e00581d7011a2a6402a82a5153938660fb81f9153a2a9415280b9153234243b287cf1585385e46d82bf0e4a153c1598a99153a075c11d824f03ee2a9455e8dc11a4e297c4ae4d538a3a34b470a8d111572236c6388d53157e159c673808d0d622aec02a85490a861c7c54e8d7500fe382638489b710062dd648d8b749aa7236c3928d530a9e08ec0ef81d71c122aea70ac2a105e20b5c1718abf153a2a6446c844d1ab6127455e89b50d5e246455d89811af31d5412a4d118aca34b428e8ce70d6235e40eb8e1315322afc15f8d109c2714743c587c50f92382e47c877899cf147435781df19ce2af2688cd2d0a3a23646a98c710476307470781af1519038e00b8d2d01ba147401180e31506006c5588d671572344415082ef05c22afc54c855500d624bc48c898104aa1d5455d84d71a1a17945da8d711581344628e801701ba008c0718a8300362ac46b38ab91a5a385456086031c26018c7058abf0abe34442c38ab709aa196428a8ba90a8225643e48923116a28243454e0b8c06235c15a82c11c162a7454c8a8d03ae011c120823b072a07dc55286b1157a135c3868015012a367a70ac3af176a09040098d0c9c2714746b38ab901c62a0c69686031ae22afc2af8d110b0e2adc26a86590a2a2ea42a084eb12b21f1435889230ea21d844bf8e1184aa2a62688cd2d0a3a16142748ab50a2a135c00986b1047634440fc8aa49ae3235c2aa806b12662474507868b0cb22adc2c28ab51a0a1c3438c8c2d1579359e6b38d710d61038e696851d05da37ec54680e315723844120823f03be076c0eb86b115422a640fb81f9012e103454e8aa5023a116c05c894f028624644ad4e11875e0e841ca8ac115422a943018097017203ac4a08943124624644ac894f028a31dc32c8d5e9c1f075c0ed8a9912e22a82706c85710aa1f9c40d85869c17359455a8585156e380e05d8d589acb31dc316874f92ae098e5ac868c81c714741768dfb151a06e42b281cf1aca30742a48a9d007a002c54c824107422a844b882a9157e24143e440dd8a3a005c1318a9501ba0d8c0718bff0e9e2ab41c3836d06f234f45608aa5154237cc5eb8cc1014e092c55f8ab1020e007405b80c915062adc0da8ab911ba153c2f38d598cb232a60a28c878d1625644f3ca7d14111d3e28e8263152a03740718bff002e1b3c55c89e702d205ec0b8824b15062a3463e8df30e9e37ea4f3c51d002e098c54a80dd01c62ffc3678ab904220d8c01189e7150600745588c7d16da330455f8ac10aaa0e041ba806b15422a9449680a71246041c4ac80b701920514610c659156d279e28e8a950d9e2ae41b181b30f7e30741258c7d1be61d3e179874d8e9e1abc3a6424b86c6092c08547bf80c200245f8803d00162a344f38a988d9f0d8c0db8c2f1b6e092e08480a9014e161c55080c906ce2a92071c01f07162ac46608ac081bb14741318a950e16008c00b80dd155a038c5ff824b150600740bc82c315622db46608abf158223643678ab90aaa3562367c51d19822b045b68abf18fa05e42ae87bf0d9e1ac437b86f90a2613542c386630bc6321c05b8c2115491b3e63e86cf0da2318c00a84e90152161a3dfc55d0a3a2db455f8cc115822364004800d0a2613a427585870d621b342da86290c7618e45468c8b1585092e28e8aad152a01841258abf0ace32a40b4817d02de2ae45468c2f17e2307404587bf0a8e1a9a654c5671a4a14745eb8b6d15622fd4560870b1952360c55c4d258a3a0a8415b82ab1a49360e46d851d18e2114c54e80551c0a0232229c8db089a32dc03f81ed136626dc55e892312361abc4ac8a5d1576051c420883f0b86114a654c51d185e06d465482a1055635fc54e4ca98a3a2f5c560856715fa1efc35385470cd2022c56288c318e12bf628e8c1d0122))) (q (q (ReplayFast.packedGroup 6 0x147456080fb155a2f8c57e8ab911b60b143938c71183a069c5468295153232ec2a685610a7614dc5588bf508a62a746738d1103d207ec10c8aa512f22ef46234d1191b638246a74ce791b61ac455e81e318ea349c264891b141a347265dc51d01f62ab45f18afd1572236c1628c710e4e360c04685e50bfe150c65bc51915612bf661781b50aca344457e4c4380c6147456080e301ba005c00e8ab118fa34cc6b38d0d0d622ae426a84eb02f62ad428c85f50abe2afc1638d7081f714740d980fb05420b6c17982e7153a2afc54c872712da2af43578abb0eaa09544c0891912ea28fc10c81eb154a2fb455c88d70f6615342a78ab118fa35ba5f6c397185e26a465d80a915ff03242c340fb8366147409f8dfb183a2a3400480fb157205c428e813f1bf606cc60e800901f62ae401e8a9915fe2afc2b3809100aa152454e87c9054623bc3df8ac5072e196c55281eb150d2bfe28e813f1bf606cc60e800901f62ae401e8a99151a0aec39387bf07460e5c5508aa5081a09444c0891912ea08640f481eb03de2a7455e80550f322bfa07dc1b30a3a30bc2b281cf1a5e151c2c286a70d4223f432940638a3a2b0407180dd0046005c54a80fb1506018c1508c43155a05e45f68abf05b20b9454e8a99089a30ac2038401151a2a8405083a703b6313c11e8ab903d232da627c1ab135130ae6a4825097db05e4150851d11b2346c5f688d902f214746b38c2b15621abc3928abb1ada1af43aa8c4f1531310e28e8ac11a620bbc55f8997156231f46998d671a1a1ac455d8ab900261c64690499785de2afc1d68ac10aa62fd43928cf080c7147407d8a83152a2b0407180dd0046005c1658aad02f2265c55f8c431572236c67382b100c60af454e8a990f26075c120823b1a6a0e9c0fb8aa515421ac455e84491a661d8455887c317ea1c4c693891b12ba26dc0a384990cb6101456288e11585339e28e8c431572236c0bc8d1b1a6a339c552854d089234b60358d23977e127268dc1db03ae2a8454c828588020a12673c8db0a3a08ec69a81e9154a32dc2248a9d093a1e4c0fb89b50f8a1ac448c87510ec226047084c4382f21474673823b1856310c0fb82b11539339e2b181df03ae384c3584c438ac6147411d8c2b03d207dc3808a9d1b2a1f224cbc1790a3a2b044cb8bed9572339c5d7c5e90bea357a4cbc51d1582236416481791ace2ac42a98bf50e4a01ac6c28d6d12622af448d86af14ba2aec488c6bd10810b2e28e8a83027e0eb46988241047e077c0eb81e90d622a640fb87070e0207e454e8059154a0a9c22d827b13162644491891d125a257c03581470a9a19542a540fb8a3a2a5456080e301aa0374011813f002e018401089251252243448889e3132e0c3c5568bed01f638540b4817d02de34f455c8a8d073608b461780a117e230ac00a81030d5e13842c280d281f7147454a8bed15622fd41878aad00c22b045f18baf157e159c6218d111572386c46d851d152a090411d8d35074e2a9455082cb0d5e2aec38f87d701f50b2e28e8aa5157e2af41018713101a09dc3c9883f05961f1452d84010ea224644c082589a2314740da8d7f183a2a7401e82a51531310e28e830f155a2f8c6218ab911b631c460e808d034e01545468a9d052a32dc54c81e91997075c11d4c43985e06d457e4bed98fa332c6c58d0c975f14741878aad17c62b045fa8bae97c7018428e8d22975f1c9428e830f155a23645d78be3057e0acc2a68a99153a075c01e824f048208ec60e8aa5074e07dc0d3844915422af454684031a4e2cec24c4baf8a3a0c3c55688d918e230740da81a715722a342a782951532075c69a8aa5184a2ebc31680bf0b050c3e17683ad036637fc12040e381ba147400b8bff01c6006400f8a83156215841878ac106672ed46888d0c861f2ffc28e801701ba038c00f8ab11ace2ae40bb801915061584011813f0c060ccc5568d2511b631c41048a9d00aa023416f8abf175a1c9c552830f09d61e640fd8519199a1c242e788270cf1082665b820908a50cce28e8d671572180c2b08bed05e60b9c55f8a9911ae1c9c18786af09d62aec28a875509aa0ccc55a8a1d0faa30da5f6c51d1ace2ae40bb85611bf62a345f68abf18861abc275878b157614543e2872109aa1d4455a833318ee287c52f8950988714743588abd09ae1c5428a830f0a8222d43e44bed8a3a359c55c860302ee235c393830f0d5e13ac55d851509aa2ad4533c7d5198a31da187c51d1ace2ae40bb86b1157a135c621851509d22ada071cbff01ba147409f8017152a299c0718a8300362ac45da8d0d09aa135c00985870d6233640668bec81c70c3c150851d01c62ab400b8d2d00460bc416b82e3157e2a7454c844d1aea346c55c8bad11ba2a946ad8cd9157935d60ef81db15762a843aa840104aa35265a284949a37147418782e315320bc455f82a101c62ab406e8023002e35f43578cd915762a943aa8dc104aa2fbe68d8958861f14740718aad01ba005c1878bef1506006c1648ab1157e2ed4686855f1a23146426a84e90b0d2fbe696851d00c2344455c8bef157e159c4d28241073a0ea45528aa1089237044ac8923129a26cc6bb8a8d17e202342a487c9116a23cc24c840515852fbe28e82bf05662f8c54c8a9d0ac2075c01e824f156208ec552860103ee37743588bef012a) (ReplayFast.packedGroup 6 0x2a741668a9918862ae42aa806b125e24644c0825504a21d541f5840107de2aec5508aa903be36440538c6e81cb34f46f98c2105ae0b8c54e8a99089a361c57e81e904a208f44bf800f124637dc08340e386c634f41be837115422a9405381db047a07a40fc81f50d622a742268d87121e30bc4c58ab91246236c4d9849b07d60ca419883050fe62aa41f98ac281c3037c5ff806306c6037428e8023002e038454a821501c62b046f9824b02d206cc541801d156234cc68686b11576132426a84eb0b0e146440f854d0abe2154429806b157e23dc3e6892f158624643a98a1d0d91038e28e801700460374031836301be2ffc0708a9506ea0e045528aa1014e038c541801d156231f4686810709aa2bfa071c51d07022a840538375154a1b3c55c8363027e01840d98c0f049602dc0648587156e16842d1865901c605c45468bf1174d038e0d980a70a3a1efc0a28015183a25640f081e505e6248c54c8abb157e25fc6bc40e18a3a0c3c54182cb083634c41778ac1132e2afc5588d331ace2aec55c8719175e155467840df80c60d8c06e851d002e038406d80df155a0e141bd836f152a2a8455281db048208f415081e903ea376454e40df80c60d8c06e851d002e037c56080e5152a038c150823f0482077c0ed86b1154207e41b48aa481cb147400b8019003e2a0c55885610665038e28e80df1582018c06d80e106c60374011801701c62a0c00d8ab1176a343426b80131a061ac2071c51d05da37ec1208e0f1519037e03180e101ca0d8c06e851d002e0e2c1c18377152a2a8455281db01be090411e8ab905420bb417781f915062afc55e85550e1a33a2031c0dd0a3a008c00b80e300c637cc1048a8317c62ab40bc8c4f152a00741618ab11a6634343588abb09aa13ac2c38519103e2692627c51d155a082454183b3189e0a8415e824118e3075c54c4c4f876614741048a83155a05e46f98c21189e2afc16c82e5153a2a642268d87185607a4200823d03b62a82627c51d1be62ab41048a8302f20ecc61087a318622a741668a9918862ae446e8d1b047a07dc3588d391a662ac2621c51d1ace2ac42a9806b125e24644c08251080e2a340508c4e98632ab45418179184209dc6c382f703d2075c11e4c21847e09040f481df1b0e1ac4600c1f715392f8e28e801700460374071806304122a0c5f182a105962a5400e82c7055a2ac455f8a9d1202157c5fac7930f912f8e03180e30762147400b802301ba08245418df308362a5400e8ab11a66359c68686b115762ae426a801109d605ec2c381070a3217844d2c54d0a76157c384806b157e07a4498871d123625dc10c441b876214745418df3027e0b2c69882ef05c22afc54c841b15721554035892f1232260412a87570eaa2b0c55d893991ee114e3f2885688370ec46f981b712062fb45e88d8f10a9082628e8209155a106c54a893908a6269455f82df05d62a7454c844d15fa0944615897f1a7a248c1cf898b154a2ef60f5890e95fb37cc2038401151a2a8405081a71801269628e8209155a106c54a893900c237cc09f89a502d205f40b78d3d15722a341cf85651ace02845f8808b1562040c02a85490a861ca40698a9d03fa17844b687091579269628e8209155a106c54a893908a637cc4d28ab911ba31c457e8a9d1c0a0b440438a99052a2a34050810b07560e7c5508aa5080211246154afd91ba14742268d511aae12740f58abd13662a94491882112b230c40a384ef1841269628e8209155a106c54a89391be606d42b28d890d4e22d463889a5011524e628e848b858a34942b38abe88a714741048aad17c62bf455c8453157e159c24588b5119235ca245c5670a3a08245568afd157231c460e808d034e152454687c911e632bc56144538a3a08245568be315fa2ae420d8a95027e23746388c1d034e2a3414a8a99134a02342a685610a7614dc558872908a62a745de8939136e246c4bb821903d20a6414e87090486208440c848a92732374623893903f62a925decc710d622af40f18bbd123625dc10c81e90dd633b449c4bbd936e290464a87510f65269628e80550a92150c54e84539aa2355c0f481eb157a2a944108708883714741048aad1be60ecc69e841b05420bc416b82e3157e2a7454c844d1b0e35d40f4823c88370ecc28e8209155a090457e81d7134a2ae454c8abf11ba0afc68d42099be614741d8830f0366042c0848a950012004405480a7183a34342c382a105b60bcc55885e1153a2afc394885510a625b447b8abd01f71abc400406381c6037428e8023002e2b040318c43150603ec556845305422ef455c817d175e082454e82d11532106c16f8abe883714745d788db02fa1c9c6c1854d0ac22ac420d8abd0d5e381c55d441b975e106a5dec2a10a3a2b0454180fb155a30bc0da85651ace2ac45fa872b177a05bc54680a117e2040c045854700aa1a9c3508a9d116a18ec3208587156a2b0c06487d1154a21040f58a65043224844be4bbd8a3a2a0c2b281b505422ef455f82df05d62a7454c844d18560fac2038409151a2b0c0508bf10c8204f25dec2a10a3a2364638808b1c0a15242a18a9d089a34646ab849d03d2382455e44538a3a005c01180dd01c62b040318c43150603ec5568be315fa2ae446d8453157e159c6928c71011a01542a18a9d041217942ff8cb688a7)) (q (ReplayFast.packedGroup 6 0x92c5514c438a3e15c409f82d705c6017c54f8a9b0116113461581af080e2a3a61dc08d047607dc02f4c318d62077c6e5422b80c6038c5578bff059608ac610ca850032006c54b8bef99fa2aca165c38507122a5c5e38ad28457018c28f803f0e162ffc0718aaf02ea008c09f801704562a5c00f8ab309a215b45b68cc115a22b4c46c833715962eb455382cb0d622b3437d86f70df2144c3678be3087a110c1af836115560c141de4be38c0605d424e89b3136e248c48d895914ba050c48a80bb0faa2ebe5648aff8b0a2b1a165cbff0c06147c01f870b02ea04fc36586d10a6a00542d682cb158e02b4097864915462ff456a87d915361d5c48a8cd304a90cde6608ad316da2b4446c851f18a2144c37c86b10d9614d4314863f0c7a2a3c118cc8b15a908ae031851f007e1c2c5ff80e3155e05d4011801717b22f1c67e8ad115a62acc46c8605066e08c4115823514921abc37a8acd15fe2b2c5d6854f154e0e3c55187d7122a296c52e8919123626044db8a411af2127c3d98a9b07d62e363a8827495ff05d428f813f0ae20234049805f035e2a3c66889b3136a248c48c8959129e37046e18aa6866f018c5e38ad301c62abc5ec8ad111b233f45598bff02ea008c00b83371596153c0708a490d5e1bec566823705c6371454d89b9163635e219bc063178e2b4c0718aaf17b22b4446c851f007e2ffc0ba8023027e005c2b88337012606bc54782951536075c5248afd8df608da19bc51f0ae20b5c171805f1536022c14a81af151d038e5ff80630a3e008c09f801701c62a5c00c801f150a2acc01f84d10ada088c0b481ad03722a3c56583370a2a146c6e684ed0bca2ed42c38ac915a6169c2d080bb0cb20e2c00a8535028a1d444ac8923128225fc0758255132f025c256ca9b095307845514337827e147c01f856d044606e4565816909a22a5c5ff870b16da33045688ad30716235c30184a9096a1294046805f095a005436886b1159a1bec37a86f70df2144c3678997154e0eec05c81e1066e26966bc8a9a932f0d841c68309179e079a256ccc115a62db4568813f0a3e15b411181b9159606b40b48bff012a0b2c35886f90a26169c61d80b5071a2a9a254ccc115a62ffc09f851f007e15b411181b91596180c5b68ad111ae0e2c385816909a212b402f8a9f011a25b417384a9159e2a6c35786fb0dee1be456685131af21b3c1af8aa701720cda256ccc115a62ffc09f851f007e15b411181b91596180c5b68ad111ae0e2c38581ad151e05a426884ad002a1b443588acd0df61bdc37c85130d9e106c55380b9066e35e454d81e11546025c3eb8c3b041a16144c8c65915910cde4bf8981124624644ac897514b6050c10c8337107d1b3e2ea80ce895b33045698b6d15a204fc28f856d044606e456581ad02d22ffc04a82cb0d621bec37b86f90a26169c2c38c3b0baa2a9c20dc46b06bd0b2e04a8bff0c06235c3858a8f0a3e1abc3658acf0a6a367c31485ad154e047c05a894f191e24643778a5b107d088e045809301cb0b6c02f40e397fe018c011813f002e365c565817701c6088c1b180e5150a006c1998ab28447018c6cb8acb02ee147c011813f002e0b2c542805b00362acc2688333075e0e841ca8ad315462a9c30180b904460b541168a9f1b62116c0758d0b0621088e0bb8333075e2b4c3018395154e0e84551851f027e106c00581df001e075c11186b1159a2a6c4b88a8f0d9e2a7c3df8ad10ad62d2c3c6852f053a1f242568ba68f7f15543aa8e008d9f05dc22d831112b2257c491891d125a25fc4c8806b04aa09fc2a685550ea21dec3e28ad0883702e428f84d1047636c40758941128a248c48d895912620c44035845b0a9a2a7c0fb8dcc86670ccc16a82ef05c22a7c5688a9b0aaa01ac496892f124624644c5898104aa1d5456686af03be2b3c11e877f03d209f2199c51f09a2090411f81df03d21ac40fc81f7171a2a9c54f854d08b601ac683827a8597018c6cb8acb02ee147c011813f002e00fc17680e507422a8c165800f03ae2a6c4b88a8f035a2e9c29180928597018c00b813f0046365c565817701ca0e8455183af15a60e54176851f007e08ec10486b103ee017c04680890a4a06b42588275151e092e4b88a9a842b195432d88b115ad08260318aa70a3e005c35784dd040636b46d58ab281cb0bb428f803f048208fc0ef81db03ae1ac45518a9b03ee25c402f8a8f035a0222071c06317fe365c5658023002e2f645e38cfd15a22b4c55988d70036153c54280e11b1a03761768bd915a22b2c67e8ab30a9e2ffc5e38ad30c06235c3858177027e368406e86af0df61bdc37c83a1072a2b345518aa7019a1f5c05c820d0caa1964564858519de178a070cbd915a21c2c36881d701bf2b347038a9a81bb0bb45e38ad3046e1bec6d04063802e147406e806306c6037c5ff80e10542084454a823f0482077c0ed81d70d622a8454c81f903ee2a9454e8365054e2ab41878a8281c3037c5ff806306c6037428e8023002e038455680e3152a0e1c1b6837915822a945508df3014e041c06485870fde214c41083550d62079419640e38a3a0d8c5568d3d01c62b046f98c2101ca2afc16c82e5153a2a642268d8703d208f40ed800f1542041c20080b704a22fbc0a140e58a3a0d8c55680e3158203945418d3d1be6308409f87a31862) (q (ReplayFast.packedGroup 6 0x110c5d240e3827e147c6de8acb01ba2abc0be8bd915a233f4559854f178e2b4c2ff88d7007e1c2c07080e30d5e1bec5668c4f046e0e9c1cd8aa3154e1f5c623820996d62102071c54f0bfe235c28f86b1159e13746fa8c75002a160c0538d99154503765e38ad319fa2acc09f851f1b7a2b2c2ff803f17b22b4417681b30126148c06d86d103b6003c0eb8acd15462e9c54d8a8f02e2038a06dc3ad046e1bec18940d980c6147c09f801717fe036c06e820901b22a1402d801900362a5c55984d1041a2abc16482bd15a22a6c2b581d71bd63732106c51f09a205cc150820d042a08fc11d81d715360b041538ad1153e15ac3c6829d094e1f2210ac51f03ee1c1c54f8515056a15ac568420d8a3e2f3456584d10d622b3c6e681df0a4e15ac120801515a20ebc1ca809515a62a9c301870d11ae367a104c2a1002e0d8c1088a97048208fc0ef81db0d622a8c0fc8369154d036606e80db05422ffc031851f002e082455780d9152e007c16282b715662b4454d84d10ada14543b38dcd0dfe1f1206ccbff00c60824557817501ba036c150851f0046005c10681df03b6075c3588acd15462a6c15f82a508022b4454f857316961d8c3c6875115aa1f2412c87dd116a25fc4c08983130a248c48c891b123a25644da899f14f2370424c832110de2a9c21e845101b2216456b8145104e1954459420d8a3e00fc150813f0476083461d81f70ae62a7c1598ad0841b0a841068acb0476147c01f86b109ba005404a8a350ada15cc5598ad10c020acc6ee8dde841b147c01f813f0ae230ec618420980c6147c01f80dd01b60a845ff813f002e082454b801f156613442b68bcd04463734046851b0a2a2b2c0b481ad00be17945da86cf09c613b43818707151e2b4c56480bb0cb205144ac895d1246246c4a089f501d6173404b880f15462a9c1c6841a8413018c28f803f01ba036c1508bff004604fc00b8cf7159605dc10481df03b6004c00781d70d622b345518a9b042a2b441548a9f03ee08fc1d7839515a62a9c30187d70e3202e4071820d156619642b68ac909da145210ac5730446023402f878d03ee1f2425c823e81c71c7c3eb88d70eaa153c071420980c6005c28f8cf7159600fc06e80db05422ffc09f823b04820ebc1d0839515a62a8c55382090c0602e43588acd03ee30ec38287010fae017c2b6857301122acc56884b9094a1c6c10a820c81bb036c5ff806304560374610422b859608445578a971b1a2f1c0ed8ad307062a8a06ec0db17fe018c06e8aaf04562a5c00f82c5156629265b68ad084572ffc03180dd155e05d438580db0542147c00b8bd9178e33f45688ad315660afc159860511b22a6c54f81d714921abc37d86f50df22b3411b822b1596310c6478aa7077202e468487cf192b2c1c56a4c8f95962acc5ff8ad30c0a05d41c78d41154625643eb892314b22452621c43d08860a5c61bc243155508ae0eb81750a3e00fc09f857117fa06bc547822b154e37745f1c09501322eb600a832389b62b1a115c237071e370c551894f0fae30da06ec0630a3e00fc38580db05422ffc011813f002e037454b801f156613442b68b6d1982088c0468ad115a605a40d681b900be0aec5478acb1536235c301822b0da207843588acd15461bec37a87d7012e2f3c4208aab14b60fdc48c899d064108ae5658a8f0e16147c00a809504561b2c3b78acd15aa18bc3e78cc5023d08ae29a82750b5a10bc32740dd80c6147c01f870b17fe008c00b8d9717b22f1c67e8acb01ba2b445698ab302ee1b440ed800f03ae235c302854f159a2a8c54d87d70eaa038e4208a5b14ba246448d8981141a096434683eb081a18a454781ad0279036e5ff80630a3e008c09f801701c62abc11580db150a016c00c801b152e2acc268832306c60e241bd836f15a62a8c5538bb503b6145c66c84f70bba01ec35843238a3e2f34565817506461abc5668bad03b6075c5518a9b08021efc6158ad1087a1124228844d154e2b5c54f81f90f2e0b6414e4bad82ea0c8c3578acd0a3e2f345658bb10a9a15ac0358ad112662eb446e87bf123a2a9c54d89b903f2127411d844d059a2a7a5d8c51f179a2b2c268851b0a2a2ed42768ad30b0e236c2d380151227012c0248a9b052a2a3a191c51f179a2b2c26886b11b9a077c2a685270a4a378c00a806b0db62b4c04a892f0f9a1f943f6891915aa2a8c4ce84050641036e1158bff00c6038c5578175002e0c8c1b180db070a0dec1b78a9715462a9c0ed824f047a2a7c0f48dd88647018c28f803f04562ffc0718aaf02ea008c09f801712262a5c00f8ab309a215b45e6851b0a2a37345658bb50d9e13b438187070d5e2b4c2c38ac9159a236c2d386590e4200545d88be3154e10f41b0835f06460ef2489c1750a3e310c56589130d5e2b346278c6f0ae62b4446e8bad154e07e411f823b071e075c5518a9b0802358c6bc4c6f8d5e2b34627851f007e04fc0468c3b00be076c0eb81f715462a6c11f840104a230ac4c0844912322a9c4da839d093e236c5694c4f85ae0bc41718a9f15a22a6c22688dd1af22d1424e49138a3e00fc0ba86b109ba077c00a8095146a15b42b98ab315a2180446e8bad1226313a51acacf0d6205d46e68ab30c0228d46ee8c4f95a637845534c438a3e00fc0ba813f0ae230c46218093187606bc0ed81d7151e) (ReplayFast.packedGroup 6 0x310c0b4817b02da2b2c5478049014218fc5d34c4380c6005c01180d901b628d4542851f18862b446238acb06662a5c00e8ab31317134463e856b0a350cce1d682ef17aa0ccc12081e91566077c2a886b100d607dc0fc892d153e2a9c491845b131609ea623c51f002e2f340db8c2f0ade241455986a9003a14bc54b82ef0f95310e03180170046036406d8a35150a147c5f68a97003a2acc2688c7d179a146c28b8acb0a9a08ac035892d126224cc49a89231236247448f895912ee283c5238c39159e13b456486590d1616fc0a24c398e220864618c6eb0f61308604a80a9014231645634bed875a30845f68acb0aaa08ac1998ab3059630e40ef81d7186130e628f8241002a0b8426e8c3195361efc5664bed875a147c5e681b7185e2fb46db8ab317a22a9c0078553016e090403582d5125a2a7c491845b12b2050a610c3ad0a3e0024025800b1b6e2a6c120823d15961efc16a81e90aaa08ac1998acd153e2acc3578acf0e1e335251ac51f027e00fc0d982230a9a148c290856d0ae615c45598ad11596038454b8729045628d45d2cdb302e2003c5d38a8e946b04fc1658ba7002a2a3c4d58ad31be60ec408549ab8bfe0cdc5668e071536078455187d71082297448d8a0d0d1a1a2c3168659175d244e2c28ac8866f17fc35781e5159e2a8c6fa8c751592366457f422b916a235c46288d115a62b5c56a8df307623832070c1b30a3e00fc1d682ed048208fc04481df1aa6017a06dc0d900c6147c01180170e16036c54b80e1155e08ac542801d058605e455984d116da33045688ad311b2244c19b8acb0aaa34540358ac71266161448e8ac9141e358219bc51f0ad20cda489c9130a3d08ae54b870b0a3e04fc01f822b05420aac16282b719262a7c5688a9b159615cc5eb8b6d0ece2ff40be808d15a62acc0d388db0bfe2a3c4d586d1002607845668535154618a43eb8403198a04824d5c8db02fa09bc13a824305220a3414983eb1556310c24c89b3136e248c48d8959135629740a383c5107e195432d8859100622cc56b422b8a3e00fc09f822b15a215cc5eb8ad3094e2b2c0be88db139228d400a86d10d621bec37a8b51034e2a3c14a8a9b05d61d9c0f0808d0a6a2a8c02f86290806310c6094b518116024c16f805e946b2db45598bd715a604fc28f84a7159617fc46d817d0ae600fc38584dd09b61ac45668ac70df61bd43ea884114ba246c4db807f153e0b7c0498cd1034e2a3a4e4c095015202840538ac7151e2a8c3168403023e304424f44a78ae600fc64981b505be369a115c51f0f4608ac3688013001e1ac437c89c915661d342538df302d205f40b7810b15962a3c42489e38c7e2f724e4cc7d0ada144a253c13f0a3e00fc3d1822b0026003c2538acb11ba1b44566870b09f2153c3a68e071be62a6c0f08aa3121a148c49281a7151e2616201849f136a24644a7811d024202743178ac715aa1f9c2da49259be6042c081839f016e2a9c2248c39188d243628f8bfd034e2a3c201849f136a26e448c891d129e290c09087b30c521b3e3a88534894f1b4428f8571036a26a419b8bfd0e9a0eac0f3422b8a3e00fc1158ab309a23304630801515a6161404a80a1014e23645638a8f154605bc3ec840306422e8c24f422b8f46147c27c874d1be608ac0b4817d02de2b2c54780a10c7e2f7442489a8845737cc28f803f0e1604fc1158acb0a9e2374165801509ba136c2908acd0b0e2b1c2f98e0715362ff40d38a8f0c5a3094553839f08ab032408342cb812a02a40508ac7151e17cc316874f023d08ae28f803f0ae206d45fe8a9b04562b346bc8981123226d4165841b916a234c35483138c7a2b52165c51f052a127c54783eb014218fc09e422b8a3e137436580150a6a028431e8a8f15aa234c14a40e180c6036c54b80d9027e005c06e8a85003a2acc63e8b6d19822b4456982c701c216140548ac91a5e2b2c46b817b0aaa19642f48b50841b2cdc34540e196da2b441638cc115a61c2c56380e1159605ec68a40e196da2b441638c7d0a3e1344385856901c2144c37c8ace81c3147c2b481b717da2a9c0f78c5481bb147c09f803f0366088c2a685210ada15cc2b88ab30e9a2b2c6f983b10212042c05b8095001e02a40508db30b0e2b1c54780c90be618b4553811f129a253c491891912b2282c0a1868d087a116c45a8a9f05b6131206dc70b01b2018c011813f002e2f645e38cfd15a22b4c55980dd150a016c2a980db155e0b2446c817901c201ac4978933126a246448e891f130226e4523849f093a1ec41f5843d0892110c226877b154e2aac54f839b03ea0a7c1218a9b1af210045668aa30d9a029c19840db97b22b4410682a10582036c10ac1d7153508361d680e317b22b4467e8ab30aa601ac49789191302085436881d7041908565ec8ad10626036c35782e1041b269456640e382f605b45658455151d03760318cfd15662f1c5698bd915a2081438580d901aa147c011813f002e018401f8dbd00422b2c49288d70bfe153c48689c913c60374557817d01c60a8415f82b315362a7c0eb820d0d5e1b7437d8acd046e0e9c1cd8aa3154e1f5c6848841017e29842c184e7123a132c4ed8502841b075c0be8bc715a633f455985ff17b22b4446b870b0a3e1ac456784dd0d9637d400a826f0b06025405080a704862a3c5518aab0fb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c5698aa71be6208c42a80c912060c5c5658a851842220e591806a894f147c00b8223150a007455984d11219088e01f81b304450cde09f80e104822a141778bed15a10b2e06d836301b2018c28f801705962a5c06e8a85003a2acc63e8cc118c22b4c1ba8381154e2a8c053845485971c2c06d836301b2018c011801717b22f1c67e881515a22b4c5598acb0a9e235c19f86af0df62b3411b8e0705c22a6a06dc0d900c6147c011813f002e036c1658aaf00ee0cdc25384a9150a26ac54b81d711062a6c2b982bf15a126ae2548a85058a0adc56889ab1535220e2548a850542261404981a7151e04fc046805f0a3e324c565807703be076c0eb86b115462a6c0fb8403057e08fc568839b07662d2c5538ad30ea2112446d8259168a1262254c2c3057a085610a8a96894f018c1658aaf002e036403b8337130a036c28f8023027e12a456584a70a42149400a8095015202840538c21158e2a3c55189510806246c4cf83210f9a1f8436d8acc894f261428f84a7152e0b0c16282b7150a2b4454d87671105129e4c282a10a3e08ec51a8a8505920ac415e8ad1153e129c54d4a358482147c0498c3b01ee302c35849858a3e00fc0258a85057a2a6a254c2a10a3e005c5e68c9315662a1400e82c905620af454b8ad1153e2a6c11d856f0096129e3b3826f051e1f1203bc51f027e05a40be816f02f22b2c5478a85192630bc2538571009202845fe808b146a004c03b433780c60b2c55780db01b2147c011813f002e0cdc542805b130a2b2c254801317322a5c00e8ab318fa146c2b585170a9a2b4403588dd126224cc49a891b123a247c4bb89b9148e127461c843d089a2b3c54f87070dfe0a7414f825d05f52e6619b8a8503be076c0eb8acd15462a6c3df840115a230ac224844d154e2a7c1cd81f505b208fa254c063130a2b2c00b802301b2036c1658aaf066e2a1428f84a913931534293852100d600544998b11184112a603189851596005c01180d901b60b2c5578337150a147c254841b152e007455984d117623732254c337150a12a44e48015015202840538ac7151e314c55149c98a3e134429584dd15661ac42a8806b125a24cc491891d12b226e40a3849d0cb6237446a8ad715a22d5456a498580c6005c01180d901b60b2c5578337150a147c5e68c2f1566007454b8985001e077c0ed81d70d622a8c54d840118561124228844d154e2b5c54f839b03ea209c3cb81070e1203242784985866e2a1428f841b095226142a6852100d6005449780950142029c48c8a8f1546253c5cc4985883612a428f8bcd156630bc19b8a85130a2b444e480110142029c5478aa3080630ac6098a9b0c52311e3b3853493930cdc5428c2f0a3e2f34559841b130a2b442548015146a14a429584dd09b606ac3588587151e2d2c54f89c9116a374c34f8ad30bb62c4e1d9810693930a546a88a9b03d20b9411d49858a3e154c035892d1266248c48e89591372051c24e8655116a234c189869e8953147c025804915362a3c2038c2a883711242268aa7153e0e6c6f343378a3e04fc01f841b15960cdc568857316a2069c54784a9130a26ac54d8295080e22d446d88c911aa30ac5698ad715aa11246f98e0d073e2a9a4d5c51f0ae600fc175876703c602343e286b10f1a017a4c2c51f0ae600fc00a852b09b62b1c31688831536101c128892596260482441c2eb04de02343e2829300bd12a605489c901f203dc2c388b511b623245698ad71036215219bc13f08362b2c28f803f11ba2724441801509521534291856d1566311c54b8729066e069c547829513562a6c56981e11be626145514337827e106c56588dd188e2a5c39489c90a3e00fc4928ad3066e26ac5668a8f1c0e04f409b8a9b0846044a623c1df03ae2b3454d871b1c0d12a609f841b159623744e4851f007e220c00a8c47152e12a4559890d98fa146a254c13f08362b2c46e89c90a3e00fc00a854f0e52313c0d38a8f052a2a6c48684a8989f04fc20d8acb0a9e23744e4851f007e2ff44928a9b15a6381c19b8acc988f31bc612c1df0d61220e09f841b1596237428f803f0992134426e84db0a422acc3588acd0b0e2b1c2a78c6f0e3617cc54b8e0715362ff40d38a8f0c5a30943468aa7141a283c415891b123a25dc4ec8a430432140c3d881e909c61dec384441b8a3e00fc6498c2f036a129c2b88bfd15a2022c54d8c47146a004c03b8a8f08360a5203bc571007e18fc5ee813d0a6a220c03b4c47985e02a40508587151e0a5445a88c70d4e199456b4a35985e0054081852909b61a842ed85868597036c06c80630a3e04fc00b8a350542311c565898b150a00fc0d982cb012605c42918a8f01422e9a4c5c51f002e313c54b801d058e2acc4c58ad0989f0a841d68241047e077c0eb86b1153607dc4f4c2a7153d0b2e03180d901b628d41508c471596147c09f8017007e06cc070809301122a5c2a685230a4215b42b9805f04262acc56882bb04562a6c1658015174e07840f18a8f15461ac45668c4f07620e5c5698aa70bfe36943eb880f10822b2452d858512322b1c4f4862d013a132c2cf4c4f956604fc080810b1be617545698ac909e2034c6d281fb1006201c384879715ad311e28f8017179a324c5598a85003a2a5c1d68db71887003c1204a3581b60364031851f004604fc00b8a35150a) (ReplayFast.packedGroup 6 0x33b450549459b2a03b248dc91b128a03ba6ecc1830c5e1a1a6ebc1b31749372e0d98c1c9aab10bc13a4ca1830e10346aa825a943b328450e4a21948a28826e3c0f11b8b01bc596cb2d1289370e505868c9b83076c1204dbd888e12526dbc5630ade147a6d9c0130a2936c621584c69b5b015c0b24dab8082024a6d3cb3b093d369616d80511ab1368621684c69b2f14742688dcc9b2b0c845d089429b2305bc201849e96072c0c0784d8f8542023a649c027192536366ab850a9b1729144ed4d838e42360a6c4cd3101e1361e4a38d85969e0192488c9110f65299653280ef124324844a54a5d9236297441b4d838fae20f26a0cd4101dd35f60c580ee9af710d41974d75872204126b9c4711ae3015c14e47498e9200c428d4d6f94262522658c56f196135b63e788369acf1a9c29186a29ac31aa429c86a29abf072c1104d5b8a161ae42824d59811e00040484d579702276a6a9cb5b0441353e48e894701dd352604880930a8633a26a0cb01044134f601d808a9a732df44ba4d359a0201b2699c4f70a2134c624e8b3b96762512697c54701152d0e43a8b43093d349e0db8bd0933b32844ce4b43968629ca678c7b30d9233c451f4c4594ca311424f4d2597c21ec2690c041011130460928c110931347640683711071346e38a880d03de20e468ccb83043d25e652289789a2b2c844ba4977923625da688c923144e1bca684c8f10cd21a9a4bbc977043d340e48286a899e329d450e4cef8c7a1aa25d1c3211746125a49ac44906e2127248fc9350442247c4bd4ced94ea29ca60dcc1b068133a6006851299cf15a42ae851e94ff297c53f4bf78de61ec45fb8a2699ab087c379897314fa289a668c49f167a087a662c1d7048132ee597806e996f15a4658c63f0d51323e2b0856d0a3d321e2b285710a3d31be59e822098b304042d3810898ab1d843e24c538cea152a627c83f196209f261dc189199130e641f8c2b8b861a2a610c6750f36152a06cc1a101b12ff61d481d504812fb65308cdb0f612ec62318308974b0bcc2b9809294cf180c5334b99996209fa51acb19108126ae29085169323206c2f1498b904e1c224b3c7ed10ad2566377883e923316fc2dc8144921b18fc29a4045808a0b8c0464815990e050a3d0c1430b8a051a115cb6d04551b662a6806a894f2094384441b85e208fa19fcd77012e2544075833392362512115c55f0a3108962b08518815737cc05542118c5a246436c40dd96b21a2a06dc47f04f503661798567012101de1eb830a80c725840a24023802e018c06c80db06c601dc01182a104222a5c06e8aaf01c2077c0ed83330d622a8c11f81f91bd903861508363046e09045ec8bc715a22b4c15983711bbd037603180db002e03641b180770046084454b82a1027e205456580dd03be076c0eb86b115460894070898b1509089654d82a106c62f645e382250dea1bdc5688ad305820aa41b58a85153e2a9c0d980e388d60a5c25e83590796091a06ec363046e090437d833e80ef147c09f816900ee2abc0718a85007e088c29185210ae22e94565402381b60d8c06c80630046005c06e8aaf0456003c20d84a7152e0e1c1b6837915a62a9c5518df303ca041c35880c91042161c3f78852894f003c1b181df03b6075c3588aa315360df41b2840115a62a9c1288df3104225fc0838855124602dc06489591592050c0a284510cb22b5c4748aca883708ac007806301ba2abc06d836301b2008c00b86d1159a0ccc54b838706da0de45698aa7154637cc5eb8cc103c2041c0858ad115662a6c05b80c9003a35e45648a8512fe06d44918acb12b219640a24333978e076c569837d154508ae03180dd155e036c1b180d90a3e005c1158333152e0e1c1b6837915a62a9c5518df3014e041c064858709b61fbc00a85310b690cce1b1851f083609044b3823d15a607a46f98dc7150a0ccc56584a700d615342a88dd6894f24b44978923123225644a78143184202dc083433386c608f46f788b503d2090428f8bcd11fe23a45598ad115ae1e842a986af03ee2b3454f871b180d08ae03180dd155e036c1b180d90a3e008c00b822b152e0e1c1b6837915a62a9c5518df31982029c0838ab3019200742c38a8509b600fc00a422b8e162abc1b1851f027e2f645e38cfd15a22b4c55988d906fa0dc45518aa7014e08ac542855300d624b449889331246246c48e895914ba283c1998acb0bfe1a2c34686590c522b242c280c9158e040431581bf15aa012421b8337865204ec18281128667147c6178107016e03240a28587159216e426d8637059716d42e187cd106d08ae0538cfd15662f64568870b0a3e00fc6de8b87159613742a786b1159a1bec703823705c62a6a06ec0db06c603640318023027e005c1658013001e36dc56580dd06662a5c253854d04562a1400e806b156624b463e85171246041c4ac80b70bbe26440a2422b8a9a36dc565851f036615cc085810115a2179405b85d5045635645644333827e03845428bed06662b4206ec063002e036406d83630596003c6db8acb00461b445668337152e0374542801d15662db46608ad115a61efc1c084ac866f1b44566870b17b22f1c67e81d715a22b4c5598a9b0a9e235c70342cb81b60d8c06c80630a3e008c09f801705960cdc54b84a70a9a149c29080150152029c2c38aa30702)) (q (ReplayFast.packedGroup 6 0x1a32510ca210d9138561768315001609024ecce1513b130ce1b58c3295fb2bf412040fb875a305c053800f0c222f145e38ed30bc2090411e885310aa0b5410188f701f539763e28e5d0f913c8628f8ec90b0d3c7e28f85871e2a15c43058223018e3a9425b81089e3b028406381029e3722d42624f19896e128c4584ec98c1e3b2278bc03f17493c562b8803f01253c4e4828eaa9e2310a4787c0ad02793c3648087c89e1724142bd86a49e131c1c28a4dc187423702783c2d51e0b07dc11f4db585aa36d2779c2cf1de53c0e6e280ee9e03105c121826a9dff10b429282749dfb33f47684a43900a290a77dc47502c53be6482856f0d492d6e1108b5b0a193bde3a987b29deb2c8c0324ef3875e2f1c6624ef185c600f40444d2185c63482601cc0305013bbe59780689ddb07ec3844a1d943a1b22775c7cf10812526509894901dd3ba607785cb107d3b9e32b868a9dcb23cc4004b61871e2d82771c6af09ae3732770c7890d61353e05d89339a9e24ca76fcbbf093d3b7607885bf01cd3b6e1e289ad136937a65ec876716961f1435881d91bd208ea76cc305065d3b5e2ef84d10a253b563b189649da703241cd81089da3181c2b48dd49d932db47644ecf809a04f2658c8ff19613b363c682930d623b2e0f1826e9d9315ac6ea4ec780c626ea762c391014e041a50ac82300f61ac40ed8cd89243285449080f09c530e74714422d845a0052761c09500293b0637b86b09d7f10c475ec64902793aee3b38c9a94eb1f9436d49ad94ea26b275cc76f0a692f7631f8bdd1d6f173c3524eb5818e06747454d67836e04142ed8d669d67188c34f4eb18c7a1a8a64dc26f193609d2757c75f0d613ab633381a5019639e2755cbd90f953aa60a28ea79a1603ba752c667034a1a9a751c46b097d29ee4df8a7a9d4318f43b185349d3f02dc74ec8030bc53a6e31e87690a693a0e0cc8e829d3318fc0cc86a09d2f199c0cc86a29d2b1a9c72386a29d2724043e54e919052399a747c8291cc93a361f082729ce30ec44808bd710a92f2e30581b711e219947388bca9d1719cc7444cb7836232da744c47502c93a1e2b98bd713b53a1623381109d07181c2b4863f0cce1a82740c9b9093939fe5db86670bc539f63328bb70bc539ee5ec82ef047139e623681649cef24143524e758fda1b6a739c46b0539290e38985530efa22fc52187b09ce3148c3534e6f976e2152736c60d10a929ce53a8a7310e139ae375821e9ccb182c7324e69808618fc0d7813c9ccf181c732c6650bc5398e24381649cc325444cfca5f133d397e0f180149cbb23ec3bc4e5b8c461a8a18cc3410632125a72cc1d71621395e15a87810f61395623584630491394e1d88e2a9c6f0e7c71b4e5191fe384e5eb87ca9aab1dac6aa4b7b8e2e384a53eca7d16f5083632b820c9c9f0ea4726c0290481392e3f48e4988560cc2723c5230a3d19362ff864c9c8b12240b24e43804e02840814cbb8d1216e43464c618a1a16ee2dd850696232f64172824093b71d8c3e549af90c2224a4c0c8e91161247648e89b892d71abc567494f9976142a03ec51d1c8601f249dca7514be253c4ec811f0b26143244dc5f9147a275452c87b10dd21b9c2818599106d0f262e08502813f153c15f8e0680fb2ffc28e836315a60dc41be8387154e2a8c54b80a7005a076c070807d158e161426d8c61002a2acc01f85330092012c5428a8f15360614203809f15a22f6411e81f90d621fdc36d409f8aa601ac4978a75129e260408e825704a2027c3aa81d3127628ec4b5407d83b600b4053851d154e160456480c91c5e04040838ab302d217942e98c2f1596236c03e870b17b22b442a78b11159a1ac435587d509961bec1af835d087a0bf41828aab13b629144d78a0f14c20f0c1e4868b106e0fcc44d881710ba293c5288a6e93b705a449989db00d61434542802303362a4a588c51d09ba1b3400a8331007e01241f58a85151e01ac31689331622048203ec1690a3a08f412081f90d62137400a807d00922a14547855100d618b459c4e4387122b4a720c5270a4200524b2c57312c938fe16c878d1c7b1f0c29287c89c7708fc71cc005047138de41088549c6b0bc43e44e33904207e41ae4e3185d61de2717c60f005e041a5e4c1e1179138b60fc87089c57207c7124e299046215255dc51d1575389e4118e258c2221524f3c789116222a423d88628b9b17344f386869c470bc40464e2180a6356270fc7931ae127ce59b806e93cf279c4f9481582fa205270ec2b3093929fe0ba849c93eb17344508a7f13e9386e02a8d589c3322d431486a498cb07c41bb8a278de620fc6328a269c2f151c3524b6382ea02ec5b14e1594be28343464e1389ca142a6d5c1ad1b552d8e07785cd16c625024fbc8110f0619744fb4b8191b620fa4fbc5cd0de627dc5228a2a9487290c5c0883e99bb33743464d259a4a142a668c37908063342708c0c50201383e21e849c9c130adc204849e923b247452187b29c0b1ecc675849692470b5c4914e018ad6157c28f4dff807a02324d1c6b50f5d248e028808886770fb417f84971366248c4d1833b0b960cf26fbcb4504b537d61108b0101e137be2b385730a3d37b640786b7907e1adc41d4de38e42378a6f5c1cb07f237826f3c6bd106d378e3eb83811081378617f836b101e0c6c4ce883a9bbf) (ReplayFast.packedGroup 6 0x2edc48183af20431fac42b501f8eda0b840ec8f2aa03b0e0c078501b879612fa80cc7ef10ad405e42a90158b4a213a67ac3af19e939ae73587b08aeb2414174876116da15d43e5501391fe215a808c36306de376e6ed8238a01f336c3d54da79b4e03c2806c829090a22c2805c66511da1a9a092c40b024940262b7863d11f23ada7cacf9500dd401e6a58064a00b14346ab8840a00717f41c580f0a00310bc44b4f138ade3c4a7ffc8230bc53ff65db89030732208c7fdc8551ff31b344284f1385de3c4a092c63102493c4e3af8f129fef0b643e54ff58f621b9c41f476b8ed609ca23fc47f043d3fce59e84969fe3250c590811c9fdf24c41998b29161603c47f5cfeb043d3fb60788feb8de23fa62cd85089fcf0ccc6118fb49fcb0a841f5843d09853f8e10f859d0dde20f27f0c2ef1d55259e1d289669fbf17ec7a04fdd920a15bc31f81b11d6d1ebe3d986df0f5d096e12d88751fb729ec4c44fad8be63eb253bc9e514ee21d27ecc74d0db531a6634822094f329e443a4fd7876639627eace2904053f4e46e82c913e5140630885009fa3290415787b098d331a44be4fcf90361f944284f238c5a3c8a7e6c50d17c21eb27e5c62b0fa237e27e4c8cd1f9136c60d983a311f636c2580cb01043d21ce20488729f9318ac3e8886c9403139c33089cf1401229e3af81a9086219247d0889309861b344538e3c9f8f0ab40364fc58a46149c449813b10c2044a749c7391d253f0e21884c6924324843454d319a6203ba7e0c47509813efe04d80f09f7b0ecc4294a4b8fca292a7ddc1d916213ee6213826a80f7208c03d4fb783b235527dacc2901e13ece3bf81ed122e087a7d8c77f03da0abc6024d478bea351a7d7c2191a7209427d6c68d161a3d02522c37314893e862188fa09f5707b46a84fa98dda14227d3c6e904f9351e2c985991a8d3e9640d884c9f470bcc7494fa18c92225a7cfc713141e28346c58c230a061bb441f4f9d91b617d42cb859d0d1a143c48a4f9b83ba39d27ccc84f1f2f174c42b4f95965e3d027c9c59f1f23298c41e4f8f81323e147b24a6b8e6629aa7c6c6671d293e2e3b382e916113e260dc89030d513e1e4208b83970608827c2cdf912853e0e01589aa9f03348c0324c4d989a01927bfc5fd1ec9341e68380649efb352c50c4f7b976e3d7a7bcc1c91af13dde6c380f09eeb1cb47494f7393da255a7b8c451028d3d4e0e58f5293572ed439989aa9edf165c0784f6d84421b043d94f6b886210a44004f69888e09ea7b3c1c91c0d3d9604c80f09ec70e343ff4f618ada022a7afc3af12062152623c04d188d2f762b88bdc9ebb1a347adcb3700cd3d662868d571229370e6fc8dc29eaf0e1c48a4c19835230624d5c9ab1ba93d561d38c169ea71d4c6784f51848609ca7a7c8cf10813d361d5861110a13d2e402883e8aef15dc7a4c02b0a253d1e2ba8b6d0a213d1621982749e8723644204f418a1a1b8c2824eb79d6e1aa22bccb6d0af214526fac2d90f1a07dc14c4a6d83220b0c0374a6b976a1442534c385058a063c6fa4a5f858a0882528c33301e1293e5da874b0a2d292e4798856948b07bc10f4a3b818e057a51cc363182d28ce2e985dd0a2d28b630580c9021128ae2378665105222c2502cd6f13ba03b44d8c59b0a1924ae4d8892a927f26c449f499b9362266a4e2ca051389280e5028a0293a328144e846ad94761ab2514ca3b1471289651d8a32939f28ec4e74a2394a2293a4e1ca51138525a65288968925329444944a1f94a2292a4ccca511331273652889cc93e329b44f84a1394da29aa4e0ca6d138127e653689f893df29a44f749bf937e287a364c9bf0d9127b64df89ec8b3f284c2cf46f3948a1bca50dca5f1435285e52f8a1693cb297c4f246f394561bca50fca2d0de5286e51486f28d9328943644a1994461b2250bca1f0d911ab650d86ac93e3286435649ef942e1ab22cfc9ef0b3d27b64f8859e93d727b42cf49e593d6167a2c1c9e50b0537a616c8de8942b0e4c50a4ecd85a63b32632c80d18c9299e0c18a669b3316346cc4f3f82da2e72794c2cd1989226e387889a813f1c6c04f433b887e0cea4f3c82713cd088e28e822298eb1c3c63a4c9d8bfa327270ac0291c29359e3058d668c9b1c943264e7d903639f26a4c02b1a9135960c18d64867f060419f4e0382ee380a3dfc2c10f7d01fe0be807e92db0abc4b64cad8ace32b259ac8db16692f760d78bdc87c706dc1f14e0d91be3832187c033061d37761b78ddc9e170b847944f0183723c2a6dac3951b693a861678f009d1f15bc7504e43834e390a71fc0c91d1d36ae1738daa9c670e747194da58e6238fa6bbc1a11b49036602980d899ef06046bb4b15871a2c5263bc18318ed2e5e0148cf680f70ea403d4b8b874a2e5a267c4cf17152e2626a8b889e671abc26b84f70a2d32763ec83831e6632744204f3d88d60a5a79dcc170c1e3cec00885df0a250576238815c9e77183c08449f393e61a3279cc5df0a2d3cde4208d9b01e13cd648088569e671f6404d859e98870eb46218c1693b327642864f3185c207641204f2d9e5a1ea2797c2370da208fa606cad50ed210c43248c0c9a6b34d43d943cb87960c226cfc3771b3d3cb652389dd0a193cae216804d04e93ca60ea842704e93c9e47588a89e4b18a429a4bb186be2ec41ae4f239422))) (q (q (ReplayFast.packedGroup 6 0x2ce659c806aa35705fc035515b832e456a8a9c19722a546a60cf90c8a34f1fd419851a5832643728d1c76505ca09d2897c0c9225d468646d849ca33f36dc6f4502f8c7a029c30b84db205d46762ff868aa33713bc415870899d733ac24f519991da22c2348c2d90d21465e2688049002946560fb8708a3271f641be8914a323193c29a518f809609d28c6c02d2155462e053832d0662041c20a80c9061546268c48108978b2f148c4c00302093f560cb813c897708f416a84bb1fa9461e0238274a2fb1d048be88f70ba6213a8c2c0f10b2e27ca8c1c5fd00361c947da51819a1a3cca229c8f508a545fe53d8874a2fb1d041d78938a2f71f9440d88df109945e63ec836b108145d60c69174a2ef06c43295175803201b25a4c793169145ce2a287c0a2e318ec33586a0a2df0b948a3516d8cce182c350516b885a12f28b4c29b048604428b3c897112a239443251658e821b6a8b1c7431a19458605790aaa2bf178408350f3836e43ca1eac8af02220f54260515d90c222ba8adc10d02c145660c290bea2af10a41845155821a19b40b15153821a058a53ac73914e9454633484730f3623c4457514f8c7616d28a6c0c7212d24362b7890ca29710b409e51498eba23ec8a3c7cb0a761f0a8a2c76104e9450e2068250a1e7182c1d8890321e62f128a0c62d030e424a89fc1e31aa943c60d690f0a27b232c3e98840a277078c01e8d549a7334e410c5139982e37c408551378eee1b6a10dc21b04a144d63ec8914a2671e6c24290d4a26311ac1c6912f90560d7a896c19b124544ae0d08922a2531fbc2da4e7383f639ca893c17711821a1a892cecd0f8936663ec8d99194922960fd869189060a720a9c1530d22229433c51238f8e1b2c3e451218f1e1f22742ce8502c9447e1738041183931ee3928c7aa23b182c0814f0d85e63c3288dc66f0a95446623a88b0a22f2edc50a5115836a182c0844e638cda398a889c60b0bc544461e486829c5b20847164501818e1402887c8e1115544364dc849ea21723541c2818f1c1144260d08e20a20f196c0bb8686a20b0bcc87051038cd21a92880cbb7202543fe39c8e74a1fb0bcc0f1803d0ec2326a87dc5a70029302e01f8c0aa1f304d487bc273021a092287ac18f0d1934fe69f897ca1e717847fd50f1815e04f2877c10d0c9204e2876c1e50fe61b6a875c0b50b5a14d2874c4730989037606e80eaa1cf17dc4f250e587520cc2871c23b04820e741014e7583ca39d2870c1b321bf009c0494b1783ae1d9c58b44558c22115286ec39b1c21436e0568b86a1b32e2430d84d50df2144a18bc0c90c220c5a2abc8c50aad435e3998518a1ab0b5c14e50d3832a248a7d2c6111f49434621384bc81bb03744a550cf9372126a74dc4dd1d35433647e86410d49432e3b390baa193185c054810aa18f273c2c14291887a0a4424c83eb04d543163b28b08a1871dbc1218270a18323641c4849c8437260c594821a89b318dc26c8534a17f102c24f407b976e01ea85ec029142942ee26d86370a6942e626d8586a16f125c24a88b502d23ada5afc2d716bd42d65db88f50d513c3e21b8f0ea16723843e450b189aa13ac28a50af91b220fa856c97b12fa284458c8cbca157075c0238014883310640868049026942a629f85450e11429e14e829f059e091a852c639176e1a7a851c2ed03b62bf2850c0a7170d427e2b683149a9315846a44b71872a2dc284ec4eb103e2ed42f185390a31426e38386f904750cf6225880906792b360d18f1495772aec56650998bee0634075509780ae11c40b250959e0e07dc71c50938bea235c34650918bd605dc8444d119a222962847c97919b63db2846c2bb1ecd422e2f880ee9e6b187479a4d338b0a1cfc5da8d329437286c4c7827ca11302ec07750878efe07b466a50678c26240c39983a520cd421642b86f710a1420e48183b1098d42060dc8903172925de4bb8a408b6315cc179875f1d2500d63998bb5076200d408585b10b66145c3818852a0ff1d8c47d8b08a0fb02ec754507b88e61e5c14e50798fde0cc277dc66d1df52f6e4788bda9ddf3bbc285507786fe2a8a2ddc7230b7641b26fecdfd064141d60628104a0e7172459680e8a0e30bbc5ec8e3ca0df0ad454f506d8e461432835c5c3106d41a62e485c102892e3e2168b8ea09b11cc826506790ae21542d787030a2141964988b2920c7087c35d8216a0c310ac56a505f88e60a7282eca590efa07bc688505b80ca24c41998b291846416607782210b961b1441e50018c864002811cbc720453cd63f5873907623cd282bc1b71a0718dc68150558176008c7545053803641460338b911262172448d504f875e2a5a826c791053530ae61586b6a0970ae41105049987220fc4a58a6301de28442e2868aa08f17043454c3996b22c6461c4c5d8742075462e504591ae1a2a803d00712f5410e198832f071a0c2a820c06f1e0624dc2e280dca07f3c0c2e4894e96ff2dfc12b503d8086191429a4ee197ae394471e875f1dc140ee3b68534a0731f9c44b441b97b2106a81bc955023d40d60d586a9027a40ce45a903187d6127a817c7f50b69404e5eb9012879b0f340884d038ade340a816c69f034a19ea634c75318d1247e48f806ea05713643f5861d014b191405285b49d9f10b476750299042214a813c61703564096052810aa047) (ReplayFast.packedGroup 6 0x17142e4928884db109c136827504860024821521783162ffa790cc7d1c022db490b802f17d6161c2748f20a59f37bc6ac52cd90aa213c2d288008cf715bc33d4df1a52e37c473852cb90423bb280cc901252e161c30e901881cf0e140c080e69f7307847dc50b38f1e42ca370c6e1108145be5ec916ea5931ad435e89149f0b3e1407852c78052106a12dc7db03921d6412d515d91c24572962cc8709b14b0e39087d510794b063fb81e506612dc60fc8b70a57f180c1bb92aaa57b07dc61252bb832e1d9c21684c304e2119c1244f31978e3cc471c86b09e630ebc0168f30a57300b41d98c16a56f147c31f81ab0b0e321c35085db1c8535d60648d74a56b17d45c04421860e10841854e49874639228a4c2ef22913f9e3468fe714194ace1a4848904054ac61a680d0a55f02bc01d801496a71d745a952ad83f2466a955c8c1101220ea954ce0121614a9e0fb82cd04750f5e135832f04920f5c1ee88b2a54b043409d52a38d7e1eca938c93718ce24c4585870f24e14a8642088390bca3a72490c8d712413cae1748f2aa53f1c4c38f86aca437486c42b529d86fe03c25d8c82307322ec2713cbd71c4d2cae5958068a5371e3c4779122a533182c91b4eb391fe3aca7edcfdb10dd4a5e5eb89011ca5477e47791de9243180c4904f2b8ece3caa50ec7210fae1f243e288b50ea228746f150458bd2411294ac2ef0f914a4e7238136a5231e4c9464fbb9642275a10bc379042e1b9411041d98d5e1d847dd81d905ca2d24947c39b040608ea946c76105a61f12945c761169141062f59040a5131a2c5868d5aa50f0de439182c3123d4a163ae88f30f954a0e17887c4a5031e243e0527f8e4220f230fca611b161422288ccc10c3e14426fbcdf7093d49f63c79122a4f72f1c1d9824098ab0bac62a527991fe1f2253cca2114f149de3318ffea4eb2e8418e5273836a4472938c50724df1ba43d846ad8d5a160a936c72b1079473e3eb87210702473c6f1526b831e180446e89209ad7039c07880b71ad500de6478036a2b7119c8ad5269880a234c24f52678542130a60dc44b1192306a932c2e71839498e3b086daa4c30ab492fc01d043d497631186a699cf31446738c62a26707d4899525b91ce215292cc3df061129f6408865714f9495e6858144a4ab0884929c6c70a11494647387c8a49f195421e8166a49b0634342524b9052121c1af524987320d6a923d07f11f61ac436887caa48b06b475f52438712060407752418336057a70ec8d91c3907760ee832c82bb0684028815c806f33f401b85148b7b20e42de8840a47f1e245ec8708a47b378c0e58b828aff15fc28e857ca47707ac10f4b8587020aec0e38b84a47323f432086a2a46f198c9125235876206dc3118104a46700747e352318c16067c6db900aa45f0fb424a431f9b6e0c7a68ccd19107d48b638f850ca45722d47c5522983da1c5c10f5227836a321c90649918cde26428bec7e5075e45f27a5c8bf1e9521e666084d7176511a640d920311522144234887910c5489648285630d4d488e0dc86a4a4431cb440f8708a3df1e4c910514d8ce206748a64dff80361814285447785c637fa14cc1f505ae435414c808d08ee00f41234be98abe13a45da8be923dd488616e89052245486624391989e8f1ac426b8f469fff18247ff49a393461ec2310c6212431487e46c8371107d4876427921b8da6451a816c1d705c2326a770c0a90336040a33dc6af120a2f5c5db921b205a21541d2867b0b0a200431e907f096a42d233dcbb70a3a24142c386371a061a7c25a81a51dc219ea816cbb70a3a241437e8819103e1f042c3852f205a340a90dcbb717ae241442690130dfa3b0440f84b51a06161a6c4c8c30712113c6c450d78056158430690d6844b00ac1125219872e4622048c1a105ce024290bce01171148560ca8110902b23242288814a427239c3c88e3c997f00ac7688cbf1f0713b47c152119196102c1c48181188a4812907c03d004e0222906c6630c161a9a905cc7d005e145a904c6af0dee38f43bc87c29d83448c76087c8a40f198c5db81af0aca1a9a902c3891e8545de35391770d3d2d961bb880f16ca37b2901c81b1161480600880030a2547fe46b859d0b2e21042879092a3fb2ed439f8d0ca3f706bc020808e8dc31b8441d51f98bd22e028fbc74711ce206c712c3b31c4947d6077859101cd47ce2278783050147c60c580e70b2235f27fac70f0a16362c5858a6114823fd25cac8ff172947be3a28bb2a3db207c73f51eb88e622c25c2cb8504313f562148fd4a3d3172c07751e798a22faa8f2c599108146860c891a0a3c7109c0f08330a3c3029c89c4419832e10628efc789236d3e365db8f8ca3bb03145e9514b8352452a8edc90319f1476604b8edc99f318ec0d886a88c8f191c67c51d7903221328eac7e723a718e48e551d1876206dc48181050b6621428e7c5bd107147360238b8ea39702a430b85b4a393214c47b8800a38f135428b51c5831a03c28e1ca0f0d1947060358b372339075617081d515f946fe0538c16a37b076c0168b60a37724048da51b9875a06dc8644ccb85c2332a8dbc8a9116211a443151b5875e405a71cc1d705c20eb40168afc96e30e5471c8b70a12b0b5484a51b385c2075c11c51b197aa001473d44a789de129a8d7c825116146b65e3881f1ef5)) (q (ReplayFast.packedGroup 6 0xe1454b8bc7257600fc94352bb800e004c12752a99be603241af8e2f0bc607ec2794f718cb63dc2944d28506c64a1c5458027034e44e2943c37b070a2a8c5c38a96a50b02840568a8b06f62a8a935c2bf058a2a6c54b802921551d3e0c4874f0241297e3d1886715761dcc38d87dd0d8a2a8c0f080b3170e005454b801723f6297a441c1850592154c4418120971333045c4524b804e432285ac639216936f61528dbc98b7184c62d5247875a0bbc1204f6183ee0b545e383af0471287601f802b1ec10a460e58a1c850f0a1c148503f803640fa922c72325b540661d1901883b31cf40ec523d83964a1a7ebc02d1fad3db638e8f6c9f6b17f47da4f598bfe3d6258fc049163d48e630592d4a43b16fc9445219870248f2026c04d2575389e1cf8e26a413153c93551ff8bea47fa234c8eb08d12e163938b8496cb17c45b2518b8746462a58bc731162d4276399909ca10f1c44843508f8e3a423a7e9c1911fa530e62f48c38914f23944534ec9805e3b22502c5fb14093b5e2ea8ed6a00b17e4802426d83c209b25f4c763248d205632d88148e8b1d145f4429980520a6239cc7392439449e3019126978b18445e24c43805a310a04fc8dd013d0cee1b2833a9a370dd468d4c758bfe31d28eec72f2551360e1c08d82a3a31bf49044ee1804e3b827a5c70d1e9546ee3369218a303188c8e84c7b8a9e31ea348c1f50d2144c626b9180a14707ec8984f798742428a699c2bb1ef10cf61b8833c89a7134c6994035836600d2865c04b219540063b790009f9717d47e54fb18e223ec279dc02f1e7535962fb8d64867f0dec19f4e038bd6380a4b6c71112d946e605992c0a2931cf48a4430d836e0c328b6c7392509454e065924a8087010c922512d836248e223bc02908ed447e1cb91dc83ab0e840ea50d988ce454a253c795094d43360d6911ea107067c8b64a758eba29d27cdc02d23711d1e3a391ba8e831d047cd5057806644b222ac39f08a941360d890cc97b706945ed4fc585ba413277dc1a51df53ede30b90569de300bc86c4db1836e420a6c2c2e11f6d30661798db0967f00a47784a2b91e228aa48ec0a3183115f66c289b884bb0b445428049001e09740b48191027a18fc565425d83c62aec3558acf059a2a5c1698ad10e3a097400781c505a22a1402482a10afa2cfc56588dd0aaa247424f4c6f8ea62b5259fca850c7e04f40cc81ab1526016c5458e81003231bc24a457d83c62aec3558acf059a2a5c1698ad10e3a0784551825d0026003c0e282d1150a0124150840507da2b545558649027a04ec29a810d0a9a2a4c02d8e810afa2b2c2b4869d15663f1400e8ad70442231c59f4e81887a11242288aa715ae07ec3cb829e9a771dbc21e8049059a075c54f805d04e6111c227844d04922a9c56b8a93021a04ec05785870ce6032c0b3491d83220a8469d457d91ba0a842be8ad50ede4b9c54281911d02247424e52e791ba0a8402382e307b62a5c29a80870ada04f45598095015e02845638a8b0be6063c00f92df81e24b944a34e818afa2b543b788dd0542011c0c8849d137226ec4db8cdb1ade284461187b11d022a5c16681d7153e09cc3bf8e5704922b3c56b86af10c22aec44986bd11be2b4c65e85bd175d3a0615088dd12f2064496f92e5002e00747408ab2a5cb336c3d88979043e423c971c6eb25c325ac55d52df808e07140078221027a00645458193230b008c5494e81a32e02bc0508ac7151600642fb91848afb237415087a30cfa011c74087510ea62aec35784dd03c62b3c29a8f53150a15f40c8849d137225e466d87b10efe1bac54f82cd152e087c00b8019232e02845454f5385c60b4454b8fb1153d2e8e1ed82e7155e23741688a9f05c62a5c150804b0ea21dbc3b6826104ca2b5455d871d1ea647ec740854f156600ac00a92af012a02b45638aa30fb610140e58ba2a3f70de41c28aa31516029c01380149ea711042268aab152604340ca81389d0323743d98cdb137212747028169031e101409e8a8b014e2a8a1edc2e7155e23741688a9f05c62a5c150804b0992137400884d115762acc38d854f07b604f40b481a7032a2a2c5498385003e11348478e8087b710e42198ad515461f747a9415988662a8c2118aab08722b542168aaf07d6147c0258c870c7e0f6c56888d302b20a8417182d104ca2a5c54f853521760de422084c909ba1344563849715762acc3ef89b90ea61c6c0e58a2082b310b4557843915aa147c64383db15a2234c0d7863f08662a8c211804b1e2a47ec64980170006001c0158029151604dc29a8ab3152e0dec08981590eda0b143948e991576179491e92dd976e2b4a1edc1af0c7e0bac62380071e290f662a6851f009615442a98acb15a218fc8658767188e161c56384dd0022004c7ee8abb0d622abc1ec83eb0872108c2198ad515562a8c3ef83db1612394445a88ed00fa2b4c56b85f90e3e111442d8841078a26b452d43db85420b4c1728a9f152e110400e872306f2072c63790b687b304f409d827304ea05a40cc81ab05420b4c0898a9315162a7c1ed83d900461134032892d1772320c1888143121e2a9c05b81e910560d8296dc6ab09ce1422802c71f09961f5480252d9899a141296bc8050de54b562c2851d018e067c081920d22da028447c8652a5a72a0c28e8a84a5a331f40178102a513) (ReplayFast.packedGroup 6 0x382640e879703f64b2c14b85d70bbe22cc1ee8360813f161456381690a3e0b5c040808705a22a5c54d83851c121abc7c18abb1566072404f4e098a3e2b3c6cb8c91956648242a785970b363eb2490c81d01920e7c1af835b03d207d40fd8305152e2b3c551892119222b444738e2699230de40b48711058a087c668897b151e352c0d38b8980ca2a12490c8b511ba389c568410795261124553845115ae03cc569881d01fa113454f843d159605a424685b70b0e32441cf8df30b7e041c45a88dd10aa2f5c56845bf8b6e161c01185bf0bce0514559895f17122d3c2a68c8f1241324628f85b7217203cc56980fd15962a4c0b4848d151607040de83e9007e4a22083c81d15962a4c01181690a3e37cc33b8ab3020e02dc0a2896316b21a2c2a8854f150a2b44529c2df17ae484a083c39f01520d7c08381fb004e1ac481581be915b16dc85c858700461534291868b0b6a283c50487eb1b162ee455d90691ab519de1478b8881e703f4549845115ae113454f8443155610f4565802302d2147c246883511b601f40798587159219dc2f483e91516294c559828f1de213dc4564a5382d22b2c28f883500fa0fa454585e911b6008c2468a531006172c4058145159e2574357879718462aec704871f22ba16f43e78ad4915b2b2c549802302d2147c1478c7d1159294e28f883500fa236c0b4864d15a21e448ae8ad5139e2a3c0d38a850aa23d6c34549cf881618bc648812087d3008c05d925721210a3e2a68c8f0d163d6c54240f38a3e20d403e80fd1526114456b844d153e11245538443155610f4565802302d212342c28829158e03cc2e785d707d22b4401b828f156622b42a68c8f1a0a24860338a84915b13444428513005e0702147c585158e147c41a807d11b6153c802828f25c122162688f48806f147c7e487250e4e00dc0e043e98f220fa456a8861221d0fa62fa851f106a01f446d862b0fa21a1c5068c230dc22454567870b1dd903ce5658585158e17d4549845115ae112455388290a3e20d403e88db01fa113454f8443155610f40b4848d139e03cc3c88a5322ba298c56a8a110c561a1a079c48d087a2a4c2218aab089a2a7c2288ad701fa2b2c46d8449154e20a44e78585106a008c0b4851f15a238243cb86b1159e1374147854d0aaa153c0798a85156600fc0158ee3025e1b2c8c840f38a9a1e5c358886101e622b2147c585158e17d428f883500fa236c6a3868b1a0a24847cf8a0d00ce2a2c5598c23150a03240138c7d0dc23b143ec8aa281e7147c3b484dd159615542a78a85156600fc0158ee30a6a04bc3688885037a043c00a83e901e603dc147835e9c1322c44598861121504be36886cb002a04bc29a4ddf8a2a13b46e649219f3a24824e7c585158e2b2c0b4851f0e16273c0e08ddf15a21c943938141006f2acc54b84d1006d377e2fa87911bde0b7c459915d0f8a216456a87510c561f444368ddf0d0d0506392870d156613b456740fd9526114456b844d153e11245538443155610f456580230caa1964564858510522b1c9608e09028203249548ad30bea236c07e839b072203fc54b8aa30bc64ad44e7c9cf1f922b4295ac7d911b617d40118169122a29846118b4f1b1626dc95a8f2115a20b146c88065151e069c54252b589c62acc27985090d5e132c55d40fda5522b4c0648585158e147c1af835b1c5e07a40fa81fb060a2acc54b86b1159e13cc551872b09ba178c3ec80fd0dc229844bc821d043e07144c28014a5530e7c9544fc98e16147c392870d15662b3c26884ed2415273e28f8ec90f222acc45888e715a61c4c38f92e0928b1abc55d41419c124b045498acb0cb22b242c28ac708a22b5c2248aa71052050432a844d153e110c555843d004605a428f848d151607040de91f50bee251c4a1894b1636362c6768b19128a2a5c4e792b50e164b545688def05be1e4490987c511664574569875110b23f2456a52d58e161ca438e8ab31576323c95dc02b1dc54ad64bc851f007e294c56888dd058a4b94110854f038a2acc015801494a71e44458915d11ce2b5456987d11229273e5648585158e2b5c55388290a3e132426e84d115761ac455986ab20da49143cb87230a9e273c4588ad114a6239c40b92b515a525162fb851f128a132426892bb15661c2c5ec850d0a9e2b424a2c0290a3e00fc5c390ab002a2a8c54d81c503be026c200825915761af44a24e09a5822a4c565865915921614563845115ae11245538829028219542268a9f08862aac21e802302d2123404a8011001e000c00492d5151607040de91f50bee04bc05689471286252c1998aa317422c644db8e09152e093c3858bc7226a2b4a704ce090d5e1e5c55d88b30fc2072c4308321080a2b52704c51f0d622b3c96d85350ed21d7c3b68ad515a22a6c4698e08a5b7147c2a68c8f0ae62acc568870f11ba0b1497252d580062a4c2288ad708922a9c5658659159220a432a844d153e10f401181690a3e123405080f3014e03e407b8a8f037e0d7c2f18aa303d207d40fd8a9709e63c846478d9715a21c2c46e82c519a14b06549845115ae11245538acb0cb22b24414844d153e10f42468363258200440078009250a06f40df80f323f60d7c0fa8a96a583147c03e83631526114456b8449154e2b2c32c8ac9105219542268a9f087a12349548a8b0382)))) (q (q (q (ReplayFast.packedGroup 6 0x43045538ad3178e38a2097c003000a001c28f863f00922a4c01180f300ca24b45a78bb91372051c1888655154e1a7c45a849d09360d8c1bd83eb066e2a8a079c51f05920af45688c471535027e54280371526008c0b4851f091a31442b4809f151606ec31f80a500622a5c1618065125a2d3c5dc89b9028e195434f83851a6d029628f804909a2377c289812f0df21ac204fc51f1d9200bc5688287059201f4569806511b2348a01bca9302d2147c2468acb013e00dc54281c1037e0284079836300fa37cc0528587158e13cc55984d1005e38bc6608f3889e7008c27c85f30aa2019c496893117722c2c7b88143028e2b5c05b86551036178c256c4e309e6356c4a240a58a3e03cc03e8df30046161426d80a515921f9c32c8ad5028e16fc46a895f0cee2d3c07ecab30aa2019a079c023008a2b447908ab30aa2019c4968bb91ee2050c0a38ad701e603e62e28bae81e701145688f21156615440338b4f137224dc5ac851f0092160456485f301e622d446a88db15aa2b4c3b1864917ae47dc5ef8fa5152e2a8c3f2923d157503ce3468499093a18ac1f584a905860af456a8a9723462a6a022c8dd05923e0201bc09f15962a4c0118169091a03cc07e8ad1006e01142c28ac701f22acc2a785f30dae12b40d38a8b1216248434685970b2603c44a38d8b1fbe1434567871b128924864858a0d16b20ccc4de80f1093a0254935490b8a3e00fc944807c895b2a4c565809f01fa2b44246802301e600dc0228585158e03e455986d70be6153c0b48a8f037a18b43468b4d09591b5e2f9854f004603cc0b4851f0992001c00984dd15761ac438d850d13aa362c5dc8947141e050c346862d0b2e2a3c0d38a8b017203c4553807d070a336454b44ad8a3e00fc0b48027034e2a3c08f8121012a027420384ad002903e62c28ac7004603cc28f803f02d213440158c8f1bbe1c2c6608cfd00fa2b4c54b85f5058a12744dc89bb136e25e46b789611846087c1108fb5028620fc48a8339038a2a2c05b87d9154e005407c8ec51545011628f803f15962a4c0b4858721722b2432c814712c62d640a08ab3191e40f429a81bd0b423bc427b8884806f03f45688a9300462b2c04f80f302d2147c2958525006e01145638585159219640a3896316b20504559861919820a4e015851a8283179c2a7868a808b00dc28f85250a5603f45688a9300462b2c04f80f3007e05a4246814125122a3c0de862d1be6009c1438ab30a9e17cc3a7840708160112143ccc11ba905062c08ac901e6147c14386b102823e0c2f98ab2850f1d4428f876d0ed22a6c56a82bf08121274129cb4504ad05062c08ac901e6147c55d86b11f062acc2a784cb0e3614346c589b9141e127434682bf0c56011654d876f15a900de07e8ad1013e2b2c54981690a3e01f45698045158e17d401b40458a3e1494295803f0b0a2b2432c83e9028e2a2c4b180a9004e2d6400a90450dae153c3588ef1156500de569851f00fa149407e8ad11526008c565809f01e600fc0b4848d0b022b2401b8141122a298c6118961136e3dc40a38499093a387456b865507d60a8416282bf153e2a5c54d8029008a075c3b6876f050e09ac358890b052646ba0a0c51f0faa1f4455d876915a900de0a0803681fb2a4c0118acb013e03cc0b4851f0ae603f403e8ad3020e26ec4db89b512aa25846118ced1ee2050c0a38ad70b8a2b242c28ac70bea248454d896504a61d443b18ad5081218ac43a49658fb2259455142538a3e15cc370891504a62b3c17886af152e1c8455d49658a3e1f342ca859d0fa2047c56a8b1f151d24862fa851f0ae61d9c17582530fb21f445518b3315a9094e3708915159e1c2c3c487c4820f147c2b9803f093212741f582a1020e2a6c3b3827104ea00140f0808d1546017c1f68c36820f147c15b82a50812101c2008a97153e2b545478aa30ec62c7c5a587f30d6103f628f85731526008c565809f01e605a407e8a5315ae3dc45dc89b3020e2a5c0148de91536094c24d849906c6038495e92c684a7147c204840708022b545478aa311e630f2083c1690a3e294c56b8f71177226cc4b18b5912ba0ccc01180f3007e041c0038005004e00ac8fd8a8b156642443008ac9220e368c078410785be2f5c28f8573007e023408382b715361d9c89241078a3e00fc0b4849b093a0de41c2836d15462a2c55380a7034e115454790b9080e47ec0f08a9a81fb2f5c28f85731526008c079803f153e017c10b8a97055603f40838ad70cb63dc4543895f177207a40f58cb313662a9c13f849d10421dec1bc83850e122a8c54580a7004e3c8422a84f0842f00a4711410791ce2f5c28f8573055603f43578dcf0f122aec56a87c90f820bac3a88a9b039210245a3825281fb0aac5eb851f0d622b3c26e875f03da39d46a88379154503ce28f88b511aa236c46e88c915aa2b4c5688ad70ec62f5c2b9896514a61f2c5aa87c1152e2a7c15086b1159e1dec26e8a751cea09fc0e28aa3131e2ca410b409f95962a4c011851f091a10f42218449089a11445558aa7153e2b5c07e80f315a6041c5648921038206f45298ad111ba147c5298ad10b0a2b1c4908a8b0bee05a404f870b178e330454b8ab3070a0b142a792e51985027e28f8a5315a200fc2c28ac712422a2c2fb8169013e38243588acf09ba4a24648828f2575) (ReplayFast.packedGroup 6 0x2a3c0b4812f066e001c34b412f8132147c032892f169e2c7c59089b900fa0f6408e8bb7091e04bc34f469782d200dc0d18a85033e2a2c0cc8a8f0c6616145638a25168e2a5c28f82a105920af44c28ad115361d9c29a86971d552c7e04c8b1e968f02641c282c300ca2c7e497893116420ccc08f858b01e1289628f8017003600645598efd152d18ce01b819f1516068c542851f0b0e42e4319801713fb006c55986998ad2316a319c03703462a142c3868f0a3e18dc56490b903322a3c0cf8a8b02d201944978931169e2c845be8333184626e467b8aa30166027c03e8ad312ca17c42e58b1f0b6a133c34c8ab3168a18cc46c8725107d18ce2c4867d0a3e2b448658a9b080e094409082570c661b043ad8a2513f92d164679158963f1f343fa883b119e2b5204fcbb7135d00de0b4851f1526008c01b809f036a06bc5458a8f014a161c85c8ac9019e18dc05d896312ca2edc4d78aa306f647624d7c0b32251259628f807d21162b4a4b1c0a5159202ec28f90b90b0e15c401f8023128e25044a1894b12f22ee45908b190f4224640a28cf7087a110c224844d08a219542e18aa315562a9c54f8ad701660c149438b87152e1e5c56892d5058a087c0f48361103a42bc569479785be1e444768ec10e4d0296011851f0b0a2b1c04c80a5156617ec6ee8aa70b722b443cb80f112862c8467b811d024a2a8c2038ad516662a6a3cbc36300fa208c5eb88ff1cdd16e62c28ac7014a2acc2fd80990a3e16e44a8833301e201f41c2837b176e2a5c85e8aa28b73161456380a5156617ec04c851f0ae200fc1ec8cf7023e04740928aa30b2a0fac20383f115aa2a6c5558e9b0ede2bec0f08305157614d454b871b00220e1419780f10fd2252c5698b19240902962c28ac70a3e15c401f8c5109a215dc65f802b09da01f45698bcd0d623dfc36589430a6a2c841ec409f806e2a4c01181690a3e2a1404f843d089211342288aa7153e2b5c2dc8587158e1994414872715a20b24032892f1642258c3cb85910b16047c54781ab151617ec55985690149258e5428a93004605a401b809f087a113454f845115ae16e42c3866508922a9c414872715a20b240328b4f137215342a98ab3014a03244b247278f224662052ca851526008c0b480370a3e12340dd863f01e601944988c2306662a2c04f845115ae16e42c38665158e3144052869f006222d447688e9152e2b4403e8ad30e4e3ed23cbc0371526027c2288ad70b72161c3328ac7089a2a7c2248aa7150a008c0b4851f091a019c4988937169e0ccc63389b90f2e2acc62884d10ad2258c2ef84ed0d622b3c4b281bb009218fc07985350d3e1d443af88b50f5e2b424b2c51f006e15a46288a93013e11245538a8503563c840178a8f15a20cdc7628287154601f456988d91b21258e28f856909a2144471f8e9100fa2a2c05b91f08f2f019c4988b0b066620a428f892109c638fc54587970a1a166c07880e900fa02dc73e479789c61c2c3718acf0f2e3bb2490c06712622c2c4978b210a3e2e446ad8505157613242c9859b0d5e047c5678a8f0e1e0124568875f121916e654280371526008c0b4851f0b0a2b243478065125a24c45dc8b0b20d216e42a685691b6e2acc5688919129e356c36bc70f25c116e6549809f089a2a7c2218aab00b600dc28f85b91536012c12190bb1d021db435845b98dae2b445428a93004605a401b868f00ca24bc5be851f0c6e136c24685b9151e06ec20391cb04ae1d5c3aa8ad50fe22aea2dcca851526008c0b480370d1e01944988333125e2df44968bb90b0a2b2404f851f009206ac85d8a8b0ea202ec5d482570b72123c07746d7950a2a4c0118169006e1a3c032892f16fa147c26d90cb15361b5c024890d1d1e1d4456a890b8812095a36bc0370a3e432c54d8a93013e114456b88ed089a2a7c3c88a85004605a43478065125e2df431b84db091a2a3c0dd84072396095c12887510d821f043668aba8d1f147c16482bd15a22a6c2b790ca813f2a1401b8a93004605a428f809f158e161456487a112be2d3c032806705920af45688a9b0a9a432a256c0a9005a005204fca85006e2a4c0b4851f013e06ac54784ad05860b2415e82b1152e2b4454d8a9f005a467a256c5811592182c542802300ca24b44978b4f17722c844dc81470caa04bc1ec869f1b6e12b40908597023912b628f85250a4e12341f584070816100c1f88a9b15aa2a8c55581e1160e09cc05382431c8200b417c43d98a3e18a431e81bf8242102c56a412f8a3e22d424e849b00fa102c47a8ad4813f1604564809f15662a1401b8a93004605a428f848d151606ec2fd80490c7e06fc0978bb70d3601f456981c112622d3c19989b901e2025407990b7093a43041f588c3119e2b4409d8ad715aa044c3b189ae81e703cc00383368383019403382bd07b22a6a097c0370a3e12340dd863f15162a14549802302d204bc19b8065177e070219bc51f05860b2415e82b1152e2b4454d8de9153d0706011851f00ca24b45dc814706221954553869f116a127403e838506f62a5c50a8aa2837f2acc01b8a93004605a42a6868f1b6e019c568892d12622d3c1648bb9161626e40a18311218202dc5538ad3095a3ffa097c48d03762a2c04f8a85006e2a4c0118169007204bc2a68db70d3a019c568892d169e0b245dc89b90622)) (q (ReplayFast.packedGroup 6 0x2f1c72782f1010e2b446ef88dd025b2acc093c54f1ac903de014851f007e005460584c909b62aec3588ac7013217dc63b862d12a227943e687e10faa1f6c5518ad315aa0ea466c833108420cb2079c12f159600dc0b4851f01e6005c07b8ad5024e04c409681931516006c00c8ab3152e13440df8ad10aaa01ac5a789b9087649a455180ad03b6005221dd28506f600540ed8aa2837f03cc01b812d03262a2c00c8a9700362acc67e851f09a2049c098812f159603dc56a88d5002e05a470087491bbe2ed42c3807d0c8a02bc34b8535188e00543a88a9b038a37da096c12701ee2b54030812f159605a42468a8f0386102c3178a24824f03dc07980170a3e123415084a905860b2415e82b1130a0cdc54b8ad115362a7c2928e411cb209d41378243064e04b421d40f781e6005c030812f0a3e123409384a905860b2415e8985066e2a5c5688a9b1c82468c72c843901ee070a093c12f159605a428f8131024e1d8c5a28ad1148e15546a6413180c204bc56581690a3e1234298852d0a4e01240e1821100d624bc4988937169e2c8461189b9124227ec563412781e604bc565803702d2147c0938a9b0262071400981bf151e101c128898712aa352c0908b6900d506fe00981c502d2147c0c98649151614d400d801915662a5c70081df15a21efc55d4131824e2a6c0798017025e2b2c01b81690a3e04c40c986491516006c55984d1232e14d494280ad0a9a3804551806b15a210045a788dd221904c6079801700c204bc56581690a3e123454781c30262101c0df412781e6005c030812f159605a428f848d169a049c1f58439151e070c09881bf837e14d43148a25944a04825a6c0f3025e2b2c01b816903ae078454b8aa3003a00641bc8ab315163c840c98ad1151e23742aa840316973b7c035412781e6005c030812f159605a428f848d024e2a3c0e18131037e14d400a8629012a047c512c953169e18ce03582118aa215545598f2115a106fe0978acb02d2147c26d84d1158e2acc2a8806b125e24c45a78b21184626e44fd41318a9a39040358095015224bc1088ac6824f09d4079801700c204bc565803702d2147c0c986491516006c00c8ab3152e13448cb91a31a7614d49428ad10a9a237469640f380c204bc56581690a3e123431981bf1516070c0248a25158e17dc0938ad50c9203cc032892f126224dc5be8b0b18ce2d1429a84c9002613742688abb15661544836850d152e1c6c35d86b515a2095454d84392345049e28f848d00c204bc0df81c300922d2c2978131024e0a8425482bd04ea2a6a093c48d00c204bc0df81c3169604c4093851f0a5214bc5128ac7159618ac46a8a8b0bee161c0248633006e05a403289f3126224dc5a785510aaa0ccc5ac89b915662b443438b6d0caa377c0028031152e0e1488591f1093a2a6c05b843d04ea059c169805c96972894563812f159618ac46a81bf151617dc28f848d00c2070c024863302d203cc03289f3125e15442aa8b7d15662b442688c470a6a2a6c3a8890a944b147c2468061025e06fc0e18049151618cc565803702d2136c32280f30a6a01943a8892f126e2d3c5be8c6713722d1456a88d50d2e289403e849e968b1d440978acb02d2147c3b187690ede2b4455d8a9b11ba15543df86bb0f652896057812f159600dc0b488d50d2e127c12b836306f62a6c55181e1086641e234bc0af0a3e191402483eb07e604ec0868aaa837f18cc01b81690a3e064c5478a2500ca24bc4988b4f1642308c4dc89fb158e136c5a286970c52190c0df4b458a3e136c0978acb02d201f456988db168a127c56a84070c862a6c0258eb893f7289401b8193151e04bc56581690a3e16043168ac9023e04842c8859d013a0fac203840b07e22a8c54d8ad51556012c0f0876f04e627ec121807d15a62a7c46d89150dc24684227870b1f922b3c6e88ad693f7047c04e8aa30242101c54d81e107d602544fd83ab066128961618337005a2a5a4fdc11f024202742058aa30fd22b52319c12f159600dc0b4851f0a9a1484291852500ce24bc49889371642308c5ac86331516064c5478921158e18b408f81210b2202741f5840b0d1a2a8c56a88b511b6225c3f48ad292432d640978acb02d2147c2c280a915921a5c03e8ad311b617a461c868b0b8620ec35b87cd157616d43578c7d0f6f2b3c3898ab28d2f02a401b8193151e04bc56581691be616d44d787e715462b54201862f024118ce0b4854d00ce24dc5ac893116160ccc4978b7d0a3e14942908061025e2b2c24680d5038604543198ac70b0a02bc56485eb0d2e25946be8363070a0dec54b8aa303b61fbc3a0833115760fac219843715362b5415e875904ad1a5e5638585159215340978acb02d217142e4868b0d0a235446e863515a227ec70089c31566356c96c4633891a04bc06a81c30a3e1494291854d159605a42fb848f01e2165c04d90f5154622d446a88db15aa2f7c569448f8b022b2456585f70a3e1494290854d06c601f4942836f070a0dec5538a9715462f1c0ed8e751c822aec358803103f22acc2bf82391ab61edc2719220825f00dc0b4851f0346067c0cc8a8515162a3c31985850cce2b1c04c8a25025e15342b48067156624c458f85fb12420ccc03e836f01d2138c55380b71ffd04be01b81a3150a067c5458633144a161456386670332) (ReplayFast.packedGroup 6 0x51456480bb151508c616681d70a3e08c43b686b103ee0c9c24e836300fa2f1c11c4327888630dc74042318a3e012c13a826f07d6090c24d821588862aaa02ec087150a075c28f804b010206fc02e82cd04622b2c0c8855500d624dc5a7821518ce26e45e3832704ea09bc1f582430936127c555843f06c6376a193c1d70a3e1d443b687b30d620a5433092a68463017416681bf010e2a140eb851f00960204097869700d624dc5a78c67137208c43a8876d0f661ac4385829503ee198411d42318a3e012c01b827504de0fac121849b093e2aac222807d15ae2edc296405d810e2a140eb851f00962a7c02e8231025e0c9c34bc18b01ee00b4545412f8aa604bc330c03115650c9e0df8081006e147c0358931169e0ccc4dc832700fa2b4c24e8447089e2a9c56b8e63016e03140658a8b21722b244b285f1002e3b0c0754327810201ac4968c8301e62d3c4dc893718ce06fc01b8bb7064e12742278ad70a5b19b421dc8e91d290c9e5e381bf01020d8c11e802d00622a2c559836f154e0a5472b87b115ae1dec3368487103a260214ac71b0dad08c60df8087150a075c28f804b01021e8c56581910aaa01ac49689371906319c0798215178e08c41b1823d002e001c016803115162acc2bf86011fa618a429a87510eda1ecc38d8aba84632f1c0c8806b169e26e424e8447089e2a9c56b839d047a454c00b802d1592410454542158a3e01f456982150e321c349704215926e30e46828bae837f237456580370a3e22d446c88c711a62b4c56b8ad5176e19b4758412f8a3e15342a98ab318a213446c940f7806e147c0c2818b151e2a2c31f8c2f0142040c09b8e4102ae1a82079c1e9010209f413d877f088e36e2043c1d70a3e012c040803700520b8c0498f150a4a3904565827504de025446e80871246092420e842315462a3c61d836319be01f2043c2e303ae147c02580370052024c292827507d63c5456588dd1c8202546478ab304de2cfc0408a9300be05f4121828d155608dc11d844306c60c9c3858bc7092a331c5518ad3136e2a3c2ff8c23087244f456a4081806e147c15082c9130a0b1415982bf037e2a1454b8a9f153600a459f80e11246024c78a8a930a9a1494565817d04ea09bc46e83eb04860a34555823b08861c2c5e3849915a626ec4db89bd187228446118ac9197a2bfa01bc51f02d200dc0978acb01e62a1401f819b032a2a2c54780810542021c10a823115a20b1415982bf152e2a7c54d802901ee014404a808d0a9a14946478d6504ea2acc56383eb0c021614059811d15922a8c4ab833f16b217140a042318102147c0798a85007e00dc2b9823115360adc1528a97153e014410b423181e62a1428f8573042a021c04082a1006e0654547819b151600fc0978acb02d21d9c13a826f07d608c454b838505562a7c0288243011a044400b8007005614d455986290c0204844a8895716420ccc5ac89b501de1a1c24c80b7249d08c628f803f0ece09d42b98a8f151600a407b8bd90482004419390ea842b0204150851f01e62a1401f8037000a06fc5688573011a014454f82a5055608520dfc2c5057e0852098c5730ec623cc709408781020a840798a85025e2b2c28f88b511aa236c46e8ad515a63a1c5684081806e03cc5428195151e066c545812f159605a428f8081038a021c45a88d511b623744648ad515a62b4456b85730ec62f5c3e58dcf05d61ac454d812d83ca25c45514087806e03cc542819b15160204007851f007e004c94381c5032a2a3c0978acb02d208c455181e1052a2a6a040c03701e62a140ca8a8f03362a2c28f803f025e2b2c0b48087152e0e140988caf15aa04b41188aa3010218a43168ac70b0a136c05987f5002a16d40158624810304bc565803701e62a140cd8a8b032a2a3c0438a97070a04c41188aa302d232bc56a812d15a6147c01f81bf1912101c54d8b0716660204568801518164b5426d8abb14ce2b1a118c097187506fe0978acb006e03cc542819b151605a40ca8a8f010e2a5c1c28131195e2b540968ad30c0604fc28f8095198e30ec08f8407154625444ab8b21153602cc1998b59136a2c1c168858701d61a1c24e8a9f0b6e111c061c44f0186198449f8a06825b04c401b80f3150a066c5458087152e0e140ca8a8f0a3e00fc0978acb02d206fc5688231198e30ec1f5840707e22a8c54d8aab0fd22c1c3b7808104e614b400a843b016633040968ac68a5b0044294832f07ba225221dc51f007e005473a80b30d62161c5638f83025910862a78ab28463021c54b80f3150a4b54098803703362a2c1c28195151e147c01f812f159605a404a809701322a8c56384db002a005c015808115662c1c2a78a9b25ca101c88641bf826200dc0798a8503362a2c0438a97070a0654547851f007e05a42b9876311e62f5c3e5808105d62a6c2038be3198d04c60798a85025e2b2c28f88d511b623744648ad515a62b4456b8bd70ae6373c35884dd14e9021e01b80f3150a0654547819b151604bc565851f01ee02540438aa306f630ec45a88d511b6237456a8ad315a22f1c76a4087825e2b2c0798a85006e066c5458195151e03dc0b4851f01662b1c63b862d164226d4043807d15a6236c24f83eb080e2a6c57d876f0461021e0978acb01e62a1401b819b1516065454780f701662b1c2c380110052))) (q (q (ReplayFast.packedGroup 6 0xc4c547851f009600dc2798003001e028413a8bff0a4a062c221431383020c4c5ff44f38a3e012c01b813d0c7e148c2978acb04ea0644002844381262a12189c51f030a06245428c9315950c1e05680a7151e06045ff42318a3e012c02e80370462005c189830703c209d4292852b0126005454280a700322ffa183c05d0a3e0c4c19a8abb0e3a08c400b8045037e020401b8aa30396110c5478403198e322424f8095012e027431489b9136e26d45ff8ac712f2267c6118ced0b0a136c10c8ac9239e2b4c6f9810b0b6a0e7c3e687e7154e0c1c18d8ad503d60bfc3a98a9f155621bc121847d10b20f92221c313008a147c025803708860fb42028aab21de2b52221c51f06260cd455d805d039608c400b8045037e012c0408037093e26dc4da899f19da126c09e8011001e110a24dc51f0c52192456a87530fba21d2221c51f066a2aec0258275002a1dbc04a8ad508771f7419043138462005c02281bf0a3e012c02e808107d6127c4dd895506262a8c1348abb09ba1db40f18015012a047454780a102662ffc29a8019003e2a142b68ab284d301140df808107d6127c4da8ced136e308c4cf89bb12aa26e466d851f0096017438e81cb08762a3c21c8ad50ea61f743d98a1710ea0c842a684c90c52025429a8269002910ee02e871d07d601140df851f0096020467b811d02422ffc04a809d0c522b1c2c284db159200548e7826915a614d46f9854d0b6a1ecc3f38c6e86270fac24f89bb12aa147c02581e1160e10cc56a8a8f191604742cb8095175908c602281bf0a3e012c02e8081006e0c4c1f5849f137226ec4db8b4f12f225546118065150a4b549728221043e1534049808f000e00ac013805115662ffc54f854f245207ac5658acf154e0f640ac86af151e2aec67b85b90d8a2a8c1188586862701140df851f00960174040803706262b2c19a8abb0e3a10ec13a852f0ede2b546578a8f027a025405680a1015e2a8c5ff8ac7039617dc534443b808a06fc28f804b00ba02040e2800f03c2088455189791372127c934840307da2b545478aab0c924a9219ac04b0eda078c13a4313808a06fc28f804b00ba02043d18037091a0c4c5428065125e24dc5a78b2118ce26e41ec849f066a2acc2688c510ad21a8435485350cda199c3b789070b0e2b5404f840515450cd63948553123e1ecc0e28b8c862701140df851f0096017404092d5159a324c0028003000e00ac5ff82751cd22acc297876f0eda2a3c56a840b1916127c6638597137226dc04b8ac712f2308c551858514be08c604f80a5959216f4569404580ba020401b851f15260114011823100b607cc168832706262b2c78a8c93000600ac5ff8ab302ea0cd47348a8f014a2b2406785ef0176258c077433582ea008c1f58159093e2a3c4dd80a51ade2b242f7908886270174118805b064e011416892d503e62a4c011851f0096020401b817d0626110c55582430876024c002802b04d62acc1f5854f066a127a21dc04515260174118805b064e0c4c2218aab048605f416892d503e6008c28f804b0102153429292e504e226e48184327806e147c1b18379070a01f45518bff014e009c89c4313952605f4022823100b60b4402e92d503e6008c28f804b006e10ec279854d156600ac0494231808a2a4c02e80370a3e08c456588dd06262a1496a849b05a2287433084f315650c4e1188acb11ba2a4c0be8023008a147c025805d01021554032852d126e110c1938c6715561ac456782430eda078c38882730f62107421186eb1546334454742319526008c022851f00960174040803704622a140bc8065125a2ee418987a1028e14b45648655116a236474a860915a50c4e28f83130a4a00dc025804504622a140408a93004605e40328b4f13720174221832715561ac412181e304e6109420e842315aa2a8c54788d306f24562189ca930a3e00dc025804504622a140bc8081004601944978b2107b2017418983270d62137481d43d98a3e18fc1ec8a8e86270204011817900ca24b45dc80370a3e1e842968ac9116a234c1898eb68cc3147c0258443064e2aac35882430eda3b2a296c02302f201945a789b9125a2ee424e8143016e021a118c2d10ae2023a022ca930046017428f804b010200dc54f805f089a011454292d5143a2acc0f9849b09e62b2c2b8823101162b4c0138a8b02ea181424e8d51137226ec4db81ed12f235bc4b08c2304421e847da92050d8a1ab2279c02302fa153c21d4231976e08c224dc51f009600dc1c2837915162a8c01380a703c23904045443b8102127419ad2e5137108c602e8045150a07cc226851f0096020401b85710116001c002802723f62a2c0ba849d137226ec659896104fe051c3c0865508762b5a0f9c0370a3e22d446e88d911a62b2c5698ad50ae22edc6774045889a008c040803702f215f4032892d1772050c0a380b70caa021c24e80451c3a22d45658ad3176e3a52043c0370a3e0d8c03e8385151637cc8c4405d8102147c54b81d7010e2a1402e8a9300b605e40118065125a2d3c5dc8c83137211141188a9f089a243c079849d04fe1e840a18147066a1bac03e877b0f022b2455381f3159e2f1c56b8585105233644b78ac70e1200c450185d1156613cc32f4445806e22d446e88d9118e234c5658ad315ae2b545db8bc71d2a383432a86650766) (ReplayFast.packedGroup 6 0x2464834850a82af147c03e8363006e055c54b8379070a2a8c8f08bfe82af147c03e8363008a1e8c01b848d178e055c0ac8aa306f644e45ff41578a3e01f45e3812915260d8c0228a9b012a4a140078a8f047a05bc0ab41298a3e01f41b18045153602945ff838506de0dec54b8aa715462f1c0ed8129012a4a140018307151e08f40abc40703ea047454f8953196603ca094c1290a3e01f40528bff070a2a5c5e3837b15460dbc55381bf06c6011404087a3091a055c56385871046056400b802900622a14559818b00ca154c14a85fb12622e4458584e30a1a39fc2c989f3159505660ed824116c208f435881f518160bda0abc0a517fe0e1454b837b1546076c28f807d178e0dbc55381bf06c601143d1848d0b0a136c0ab8241002a08f401f81f505ed055e5648bc70102005c0148031150a2acc278818b00ca154c14a85ef126e2e4463384e50f622b3c3bd8e2c825302945ff8385152e0dec55181db0a3e01f45e3836f154e0d8c0228a9b01021e8c0658587217202cc3f78331065a0fac1aa835110a608f45da8bb70b42005c0008029159615fc542818f0a6a01943a88b7e81872df412b40a58a3e01f41b180371be6462406280c7154e161c1b680a9152e0176016810a808b017402280a506da021c1c28aa7018a2ffa052c045037e04fc28f804b00ba02040ab825d05a22a7c0528095002204a4547813315460c1c05380b30cc2331c5ff8ac708162b543b780c30a6a15342b88d651595030e663840b15aa160428f86290c7a047c565895112ae2c842fb833316b226d4075868701861272099c0950a3e30ec2018acb198e15c40c08bff01522b1c2c390830c5218f40918ad512a2255c59087df133e29ec4da831d10e2125c1e08447089e0c0c42f899b14e104a6052800f0022055c12e82d1153e017496a8045037e147c0258081006e02b405080af15462ffc563858702b22b2c0c785f70cc22a9c06582690c52192409981290a5e2b541399269049226ec23c8a1102c219543434269814a02845ff808100ba01140df825d25aa00440568aa3015e2b1c2c381591596063c00181570a3e012c5d185350a9a3d4c9738acf04d225120acc51f009615c431f8e830cce14d45598e990eda007c2fd86091576486456940a582ae097416880450a3e012c01b80a502b62a3c13c81591545056e01b851f030206245ff8acb004e15c4617808b0206056c06382f98d4218dc2c3415982ae09741688a9f008a06fc28f804b010200dc3df8159027a04d4297810d155609242208273092e078c4da8abb19da126a0acc0a504ba055c28f804b04be16e40ac8bff1596009c00a852907b502960ab825d05a22a7c02e92d5008a06fc28f804b010200dc3308aa7014a2a3c3df849f137226d44bc882919da07b456786af157609e455181cb0936088409e801704d109e602581e1086604f409a852f21ed0296040805d008a06fc0ab825d05a22a7c3308aa725aa029466383eb0806102c1f88aa315aa2aac0f0830508f20ca4197839107261f343fa87f317fe2b4c56385870d6217f4065882b10820d8453081e910510296040805d008a06fc0ab825d05a22a7c3308aa7014a127424f84410806102c5558aa305f22b52052c08100ba01140df815704ba0b4454f8661154e4b544dc89bb136e26d46598955184626b441481e903da2b3c3578abb04f209fc3bd878115ae121c413831b1546029455583f1078a0f0c42c8301116626643368a6f159632bc42e40a583c210741828329065e0d841c987cd0196029218dc03719ee02745ff8ac7004e031408185e50c3a378c569427980ba055c12e82d1153e26e441481ed159e1abc55d81e9136e267c4dd895519b64b5402281bf010210f4220844f04f22aac56b87ab104e1d4c36086bd15aa0be45518cf708060c6c5ff82fd018a0d8217cc42503c20be2414ccb312f2055c12e82d1153e017496a80450a3e012c040803704f609f410f8219087a1104227877b0efe005c0e28aab15ae2b3c1188015104e2aec85c852b0396032c3398aa302c222cc20e8e8c8cc3111c0f58bfa85f30c14194832f07221fd45ff8099158d09760ab8045037e0174102851f009602043d1848d150a0be412e8bff031600640328931169e0ccc4dc849f07d6198404a87bf151e100c20583f115462b5455581e10ede3d423dfc3eb006e147c09e81350c92043456a83f31555198600c818b0a3e03c476e8ac90b0a2b1c2fd8b470bee2acc5478e83159509765428045037e020412e8095014e02845518a8f04c30614664425d8102017402281bf150a1b5c3d18157040a123417c851f009600dc1188abb0cc2005412f81e104c209745518a8f030a100c644849f0c5226e429a8749969e1b62330c51f09a242e426d8ab3018e2b1c00e8553200a040c6f98ad28463012c26e8e5e82af01140df805d040a147c0258081006e08c41898a8f09e610cc2dc8bff014219845428191159618fc09b81570daf005c0178ab30e52154c0348931126e2ca4633821f1eda4b8c3d8415783222b2c6178037091a03dc0858103002603140638157076e161c72d8845239519861188313151e13cc2dc8bff014210e456a842315560fac02281bf0a3e012c02e8081006e4b549078027012601442a68e41153e078c2208abb0ea638122dcc18b031e2a140ac8aca89e7)) (q (ReplayFast.packedGroup 6 0x19b402f412f837e056c04380451536020428f8757088a095c551898713062c6c0ed8d4b184626e418d8841093e2a143e7830704b903ce0df815b02ae2a9c0228a9b010200dc28f80f30e1633f45e38ab315a60c0c56a875704ae262463387b30a9a04bc542803f1e2a022c16b82350452017c8a9866d05f10c0e0ad8157154e021c04080370a3e238c6778e95078215342b8866507362a145648bff242e17b481f40f382b6055c5538087008a2a6c04080370a3e2f34559829506062b4c079839b071e2ffc5518605088a2b544718cef1d2a15342b88665150a2b2490b903e888b1d5c89e8cd304ad03ce0ab8aa706062b4c0ad851f179a2acc14a81bf008a2a6c04080370782238c56a875704ae25fc4c48c8318ce1ecc3d5854d025e1dec542803f1e2a022c16b8a9f00be03cc3bf9153159e13c44c543c1852a021c04080370a3e3a5433686651526161c56490c90c6e17b45ff86a902ea15342b8903f15090c0e474881d073a21520dfc157154e231c46988d911ba2b5c56a8ad315962f1c5db839d1c19056e043804515360204000802d00520d545ff8a8503160c6c4968b4f177226e424f81bf088a2a4a0abc087008a2a6c040815700020d540ad8a8506060f0454b802d17fe10fe0c58edf06350f060ad8a850606011454d815700020d5404380810dae2ffc0c58edf1089056e0228a9b02ae00041aa8017010e020401b802903e6009c54b8bff25aa20a44dc8497093e10f42248447089610fc0c7818115262a7c56b8aab15962a3c028915482af021c0228a9b0102147c0ab8a97078207cc96a803f06aa056c1898bff0cc22a4c011844902ea20a4867466182ae0f040ad831317fe011454d851f007e0d5454b92d503e6021c04087a3006e123420e8acb031e198424f8a9f137201444148a1d003e2aca20ec03f0ae23c54045805105e9056e0228a9b0a3e0f0401f835503e6021c040803704d22c6c4dc8497093e1124223843f15262a7c555815b00a22a3c045810d25250c4e0228a9b0a3e00fc1aa81f3010e02043d18037091a025405080a7151e2a8c6638c3b02de0c4c5658a9305ea15c4028808a86ab10741aa482992f22c6c10f8d3303de4b821e0c157152e021c0228a9b01021e8c01b848d150a0bec18183c1108a2ffc41487f515261124296484583160064032482998fa30bc5598acb003a154c53647f5808a2a6c04080370fea0194034818b030a154c5ff8a8f1566028434b47f5810e011454d8081006e007400c8ab317fe1a5c04a80a1083a2a3c1898cc68d2f040c063858709362aec358871d03923bc42a68e068937147c3578f3309ee1b447208c628783147c497893116fa2ca46998abb0d5e1374567871103de497c10f82191566008c00c81c5038e2a4c5ff8aa318fa029c0818e41018e13dc2894303810200dc45a88d9037e23745698a9315962edc011844902f23a5403286551775055e1818bff02ae06fc0f98a93150a0c445cd831a82af011454d83c1083a0044004809506062ffc040851f02ae26e44dd8b4f1636362c66d895514220c6c12b8a850ea21d5c3aa8ad515761abc56784251596063c08e8a8f015e192456385350bee15342b690f508832acc2c98295164910962b88e9a82af011454d83c1083a00241818bff010e020401b849f092e05d40c584471526055c542441d8802101c55183db815a2a3a1e0c30317fe0f0c4af83c1037e07cc5498a850623112418843c186062ffc1e189b9010e011454d808107b62a140c5849d093e11241e08a9287b70c0c5ff83c31372021c0228a9b010200dc28f803f06aa127c24b8175088e055c5494355806e0d5428f43c3808a2a6c04080370a3e2d3c58d831b150a00fc134835587d6101c2048a8f1d7a2b5218dc081031601ac097855515950c0e0438045153602040948ad311b20564181831b15260f0424f83550e161c947e4871915662aec63e8f328783147c2038a8f00921efa1aac15902522b4c46c8037136e308c1aa8aa3074e042c60b85e516de2b221aac9b7184626e458d88d9008a2a6c040851f0802095c1288755038a2aec35784dd159e00546198d1d0a6217943e6858f0b6a2b1a18dc30302b204a456988d9010200dc2248935137626dc4b08c230f42050c56480b70b0a305c7e48103158e0e9c2f2917915450c0e01b851f06062a4c0b7817902fa2a3c5428bf1159615c46dd8f14860705640948ad30a3e056c547804906361efc1818a84863723640228a9b010206445658697025e07140ef8abb0e32381a181c15902522b4c46c8087008a2a6c040851f20ae2a7c223849713720c0658d826984ae09443aa81c504bb302c55d415b8a3e0614542803f02b505660948ad311b2021c0228a9b010200dc04a80090142029c5478aa3080e331c0b7818515262a14099815792462a7a094c087008a2a6c040803707662f1c6f991890216025405080a9151e161c20385010bc22a4c712816f116a331a043c0370a3e0d8c03e8087154e0d941b6836f15462a5c5ff8df300bb029c02e408782522a4c011851f00fa011454d808102ae001c0438a97005a00a40188bff150a2acc0ba837b00ca154c14a8aa3125a24dc5dc8c67088a1ecc3a887550e822aea043c15702522a4c0118081010e0e141938bff150a0324017817900ca2b24559892d12621ca42a98bb91616) (q (ReplayFast.packedGroup 6 0x26e44c38d4b01fa2a5c1c282ab05862a7c5428107056e2a6a083c037008a2b4496780511526024c002851f0ece3b343e3826f116a090c10a810681fb2614150803702b22a1419b8017006203f2114c1571596063c58d89b9130e352c0228ad10a3e08a4542884500ca01ac54b8017003615345ec8ab309a2146c6cb8bb515a601f46e9849f02522a6c12ec2e5162d08a60ab8acb031e2c6c4dc897f1906011456880370a3e00fc2b981f3152e0e1411482df05d62a7c54d81292216127c56a88b51192236c3b18ad715a62f5c3e08b550ef62b3c11ac1ed04f908a601b804515a2147c01f857303e62a5c1c281571596063c4c18c231652261c6b78093002e00ac559860101de08a43858bd70442087c56988db1eae2e047da86c50dde172c3564229808a2b4428f8573006e00fc049800503e62a5c1c281571596063c58d89b902b62a6c094910b093e2b5445a89da82b71d9c3e5903304e9055e4c38d4b12aa011456880370a3e15bc0ab8a9717b2056c0df8a85007e07ce1788158837f147c0c58065002e006c5e68ab282b70114568851f0ade00dc150898502b22a1415e83371536001c3b380f282b300a40494157808a2b4428f856f130e255401b815705420adc1618985153605645424157808a2b4428f856f130e352c4aa8037108a2a1401f815715360bac0acc7670126001c0794157930e352c4228a85070a260c5948955008a2b4428f812901022aec0e4815709a22acc00f87230441055e0228ad1130e25546a58845150a020455d851f007e0e142b78b1b1372260c61180371d1e2b54079852f025e127c0c08175151e2a4c0ab89e31d3232c4476866715a62b5c56485f1100e1ada0abc5e518a22edc5598ad30e563baa097c04515a2147c2b78037116a233c96e86a881e70114568851f0ade14d448683d9010f060454740818a3e00fc2b784dd0ebe4b1429a890d158e18a454780990245011601b848d0a3e1e8c04080451536021c09480f3152e0564097815b1596055c5ff8181031605d45478a85152618fc0f9857125aa107400b80070a6a1d4412b898313122ca46338221043e1eac0e492e282af056c5658045153604a40798a9702ae2a9c04080370a3e30bc12e8045153604a407989871306352c5948229004e0c4c0df422982b62b2c1148c2f025e011454d812901e62a5c3d1848d150a0bec0bc82350fea2a4a0dfc15b159630bc0228a9b025203cc54b8157154e021c04087a3006e123428f8027083a4b540858a930722008c55181c70441056e0978045153604a40798a9702ae2a9c0438081006e147c46e818f02fa06445ff8a93150a031401392d50626040408192d104d20e441cf85e51566260c4c48aa315a6153c6118c67107e1ec46f186e725c104be0228a9b025203cc04380810a3e056c5ff82f91596237409781bf093e2a144dc831306010be60ad8bff008a2a6c09480f3152e055c5538087010200dc28f8c2f0452127c4dc8b1b04bb094412b81c70eae2a8c56a80a71aea40bc2c34229985e00dc28f88b5118e08a474a8ad70cca42e2114cc2f006e08a211acc2f008a2a6c09480f3152e021c0408037000e1b5c114c8b5118e234c46c8e9515ae2b54569866523aa161a0adc159008a2a6c09480f3152e020428f80d502b6001c0df8acb046a2a1401c88450ad224bc5908b7d045108d60df8acb000e05640228a9b0252021c040851f03e615c424f89b913762c6c4aa822984ae0f6436741bf802e011454d812901e62a5c043808111ba04bc24f8a85137200ac96a842125c9056e0228a9b025203cc54b80870102147c0ad8acb11ba04bc24f8a8513722c6c1288269038e02545518cc707b5056e0228a9b025203cc54b80870102147c0ad854d0ae215a45428ab300322114394891f125e07140e38b211c822a8c04a80ad023a2a3a0adc159008a2a6c09480f3152e020428f815b151e18fc0df8a85108a24bc5be8d3304ae2aec3a884dd0a6906fe0228a9b025203cc54b808701021e8c01b848d0a3e07cc20e92d5093e2a4c4dc802312f22c6c1108269038e02b4551415b82b2011454d812901e62a5c04380810a3e056c54281f3093e331c4dc80950601056e28f8019108a2c7c4978ac716fa42ec3a8825682b3011454d812901e62a5c04380810a3e149c0068049007e00045478a85030a04bc565815917fe00645a38ac70b0a316c5648ab30e52154c2f7903e82b302040438045153604a428f803f150a01245478185025e2b2c29880090002149c0ab8aa7006e30bc35486a1020622d432a80b7018a127c7638a92825f23742aa8b4a8253147c2038daf06a903ce0df815b02ae2a9c0438081006e03cc565812f17fe04a40ac839b15a643740858c17152631f4564817d1566127c14a854f187226f2097c0f3159606fc0ad8087008a2a6c040851f025e063c542849f007e26e44dd8b1b1b16336c1e18a1104ae025400887510eae1d546638ad515762a3c32486af015e14d45678ac70a9a15b42fb84410d1903ce0df815b010e020401b851f01e62b5c1148bff025e2a1478a82d7153e113c3c08bab092d08a60ad8157154e00dc0ac839b135104be0df8087010210fa079c1bf02b6021c04080370a3e03cc2f28c2f18a22edc5ff8ab315a60a540978ad50c7a238c114843f150908a628f803f0ae23c5404586a505ae) (ReplayFast.packedGroup 6 0x134426e84db15662aec3588ac704260c0e15083028427055c1098a9b05f30c6c3608312842703e40228ad1006e147c13c825d151e2a5c0c08385003e2c7c03283c0837f055c28f81bf05f20c4c54d804b05f2055c0df8313153609e4547818103c2074c07c851f0a6a18a408f895312a22d3c1998307002a084c00b8ac700ca2a14943802b01e217ec559430784f22a3c0c080f9008a2b4401b80030166161c18383c1950a0bac04943138252095a183c0f9008a2b444228065152e006c5ec8ddf15650be607c80370542261417c800306070cdc22142f983a603e41838a8f0a3e261429a86290302047c4a8833305420bec54d8b0703c201145688015002e084c563864f1ca22b4c03e8f7e84270be410941bf81f2055c0228ad10a3e0c0c87f8abb0d621b041898535037e0a841838b091ca22a3c47983c2837f147c07c8157008a2b4418190ff15761b0418985350c521afc35e81d306362a6c13c8a8f037e0604205811f15aa0f044a84279815a09e20dfc157008a2b4418190ff15761b0418d8a9b0a3e03e418985350c521afc35e81d3151e048c4a98951169e0f040df83c38c9e02cc17c41bf808a2b445eb80f91ca206fc1758a84878318a428f86431d1e2b1c8738aca86270f0428f430381f2055c28f830315761b0418985350783012c4c2835595360c6e094825086271afc35e80f90a3e0c4c54780ad060e192413c8ad50eb22a6a189c62915a6074c0c08213023e2b1c4a885fd13c90c0e28f807d15a6074c07c86af03ca2b3c18182a1130a0bec183853515362a3c13a8b070302084c1f58ad5023a2b1c46789510fa217f461186e08607079428f807d01f20114568831307d604a454d804b04ea2d5c29a830305d62a5c5478a85003221140c08213163e2b1a189c51f00fa2b4c0e9804515a20c4c024803f151e2a140c08cc7023a233c4a98ad5169e43b44228bd9152d0c4e28f807d15a6074c07c804515a200dc29a8303151e06046638213119e236c2c38ad520122b2a181c51f01f214d43578acf03ca01f456981d3008a2b44056890d0c92191400a8acb15aa2b1c00b818f0c06236c3e880f11b361b820e9c0f902ae0114568851f012a074c547804906062b1c04d859d0b222a8c1838279153604a412882570ea21b0455d86af09ba2b3c4868535159619240c78ad511aa43fc569807d188a1b8213cc51f0092011456880370ece0784219813d04ea2d5c31f864905d60b4c54b8acb15aa2a1454f827911aa2a4c226852c860f147c024804515a20a8417d8a9b0ece07847a242fb854200dc17d43038a3e074c5478049012a03e40ab804515a200dc26d8645188e04f429a8a9b07d61d4412b82a105f70adc15e8a9702b22a120e9c09501f2055c0228ad10a3e026404b8ac71546161426d8ac905f22b4c03e85f104260bec56a87630a6a012c01f898515362a14094825104ae1b043ad8abb145e28c487689ef143e25a4385880b0fc6074c41e8c4b10890bee2c28ac90be2147c26d818101f2055c0228ad10816233c17d8acb21962a6c1818c8b093e095c4db875910d6308c55d86e112d50c0e0228ad10a3e432c54d8037130a1a3c15b8a85060307cc54b42fb919e102c28f862f139e32bc09085c3130a254429a8c230ebe1adc55d42138b0a2b2456985f10a3e01f40c080f90c5218dc3218acb15aa23544e78caf081617142e1812112a625445a78333184603f44b291f904262a5a17cc5851592147c26d818101f201145688bd704522b5417c852f0c6e39d456586b10bd623544e7865715ae239c94042f98a3e011456880f904522b5420585851592136c0c08037135e027c2f28bb515962acc46a862f139e04843a786571642154456b89b5150a294c01f81f3250e2a7c54b82ab093d08a63f78bd709b61d8c479864321da223435840f982ae0114568851f0a9a15ac29085731c8e1494293856f15662a14565801b0c02062c033892f12622c841998b0b045203e445a88c911aa236c56b8ad515a62f5c17c809505f62a3c67b8c7715462b1c87687e90b0a2aec3588ac91ab620642e4884f06c603ba17dc04515a200dc09e8f0f07d610e45518a9b04a207140e68a7515750be60228ad10a3e15bc56580f911b62b4c46a8ad5116a15342b98a85031615ac559801b00ce24c4199892f164218042928e4701e20dec2498aa3023a2f7c54740f98a9a0114568851f0ae62a140c5856b1566006c033893716b224c45858333125e2c842b78acb0c021a2c17c80f90b8a03c45648585158e31dc2478a8e85f30114568851f0ae62a140c5854d0ad62acc00d8067126e2d642b78acb0c021a2c346893116160ccc292852101de03a403e838506f6165c54b8aa3158e1d042c28abb159217046ad42298a9a0114568851f0ae62a140c5856b1566006c033893716b224c4199856f1596180415082c3056212a454b8a9f17b2085411480f9202203ba114c2a10a3e1494293804515a215cc54282bd153612a413a83eb0a9a062c2b58ab30036019c4988333125e2c842b78acb0c0204740788a8f06f610cc5514215808a2b4428f8573150a0b0c54b8bd905622a7c150856f1596149445a88c90f861e4456b40f98d1a1a2c2cb80f882af0114568851f130e352c0ab8acb031e08542a6856b0ae62acc542801b00cd085611489850542055c565818f1636))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c0bc8065125e2d3c59089b901f22b2c2b78c2f07b204bc5478049014240d207cc08717fe03e454b802d008a2b445ec80f71526008c0bc8065169e26e44978b7d01e6147c07e86b103be0c0c0ad8a9b0252127c24a88b5089a0c9a0adc04b05ca056a07ec08717fe00b40228ad10a3e1abc55d82f91536070412e40f981ee2a4c011817900ca24c45948b0b125e2df44968bb9008a2b440438bff1e422acc07c8abb0d560be43918a9b0442072c3638aa304f22a3c0978acb042203f40e985bb09ce17cc863412f81ee2a4c011817900ca2d3c4dc892f1642021c5ff804515a200dc28f856f185e0f6408386a915aa22d48ac40f981ee2a4c011817900ca2d3c4dc893116522c2c4978b21125a2ee4079804515a2021c5ff8f21156600dc28f86af09ba2b3c38b821f0de203f4565856f185e0f6408380f90d522b5402488b522b22a3a07ec17900460114568808717fe3c8455982110a16246417d40f9808a2b4428f856f07b214d207bc0f3010e2ffc0228ad1006e147c07c86b109ba03f4565856f185e041c56a812f01ee000429a84d9121a18a42c38a8f2462061456b88bd191503de0228ad1010e2ffc7908ab3152e0074617851f0ade13740798037091a0c04004800f0a6a03dc77a83d88603040c08580c5018e161c31b85b50fee1fac1db412f8a3e00dc0228ad101fa2b2c2b7808717fe30bc0838ad501f21ac426e8acf01e63c845598bd903be00b436d83130f9a2a3c0c28301002a0d54081810b0a6226dc06383b3025e308c5648ad30bda1b82180c02d0152029c2c385010ff903f628f80f90d6213740438bff032203f44978b4f164226e41808a9703be00b41818313151e0d5404a80a7023a100c5514355810e2ffc016804515a22f6407980370a3e43741188aa7153604a424f8dbd116a0c9e7fb8a9e862701246d443039392147a180c0fd12622ca4585808717fe084407c8acf008a2b447908ab3006e007438b821f03de1bc4553850b018a17942ff9189073e2b4a07cc04515a2021c5ff8f211566147c3578abb01f215342b78acb032203f4497893116fa2c2c59482f91536070454b801d0e46088436381d30b760bee2f98bae8383147c0eb802d139103e63578abb01e60114568808717fe3c84559851f01f22a6c02581c11596084407e893116160bec29a84c9000e136c12e8ac7152e17cc0e942fb81f22a6c0e08acb01fa2d3c4dc8931161624bc59081910a3e012c079808717fe0bec54780a10c921efc56a88d5093d0bee314808717fe08440c8851f009601145688f21156604841f5840b08062b54551864316ae2b1c54b85f30427132c0e9c01d20d907060438bff008a2b4401b851f219630bc2c38107210648c456a86290c7e2b5c54788bd037f061464540f98a3e04a417c8987163625546a589b901fa2b2c07c83d90c7e061454740f98a3e00dc0228ad1010e2ffc617810715aa03cc841812f0b0e03e424f41078c7a2cc207ec08717fe064431940f98a3e06440c28acb151e012485d40f3808a2b440438bff1e422acc01b851f0ea214bc3b1875f0ece149456a8abb15360c4c4c18c2301f203cc07e8107150a06440bc818515962a4c5478c2f210632c45648ad30e3e055e3e785bc820f0114568851f0ece2a6c09480f90ea20c4c58d89b90ebe1ac407980fd092e260c5948abb0a4a1d8c299808717fe3c845598037004e07cc86f8b51152e1eec3da87b905be07243918a9f0432111c22781e9154e2b5c41389e70e1219cc27840fd810e2ffc0228ad1006e147c03e80a51be62a4c0be817902de2b2c5428a8f172a4ada079c0f90ea20114568851f0ece2a6c1898b1b137204a42928533006e03cc24f8a85064e0c0207cc51f008a2b443b18ad50a5e04bc46a8aca81e71d440228ad10a3e1d9c54d8313163626e44c38d4b02521d8c56a852f010e2ffc032806b004608445498acb014a04bc24f4087808a2b4428f815701f2021c3a885330ece2a6c17d8312810f03e40228ad1006e06fc551821306060a844c282fb1536021c0798ab316da0f0c3e28a9705560b0c54f8a851d9a4b3a043c0f9130a0bec54d82a1010e13ca079c03701f20c0c1508985060e0f0417d8a9b037e2a8c109837b03a603c44a3894306662d3c59089b719ee03cc5478acb038203f45428a97020e0aac54f4307802e006c2214303837e2a8c1bd81d306aa2a141838ab307820c0a183c1bf154603e40ab804515a22db41ed8a9b06360c1c0e68a97157600c477143db86aa2a140c581bf1546084c1bd81d301f20114568851f009614d41e18a97108a0064497893116420ccc67b80f301e22a3c56586450bee2b1a1e1cb6d0a3e00c412e8dcc86ab06fc55180f902ae011456880370a3e00fc0f98a97060e2a6c175809306aa00ac559435586aa0f062fd85ef175d0d5601b804515a2147c01f80f903e62a5c00f8157037e2a8c1838a9b05d6024c0028275010e0fac1bd81d301e20d541998acf136e2c2445a849e810f16e40434355806e0114568851f007e03e40f98a97003e0bac0e980f1128e0ccc4bc89b72452041c54f4307838e0c6a109c37b03a603e40ab804515a200dc28f8007001a134426e84db15662aec56385fb04260c0c54281f301262a5c17581cb06a90c0e0c5801b1eed084e0068007006e0c0a0dfc0f9006e147c0df8007001a) (ReplayFast.packedGroup 6 0x6a454780fd125e2c8410881690542147c292852700b615fc03e8a9705722a6c052833504ea2aec0f081291545038e01b8aaf008a06cc5428f21005e2b4415a82c705822a7c54b8a9b075a33f4794405b806e2abc02281b3150a06dc565805b15663c8456882c70582235c54b8a9b1e622b4a02dc51f0a4e149401b8aaf008a06cc54281b715960674549802303522a3c07e8931184624bc590805b02d20a8427c857f00fa2a5c15c82ad15362a7c052833504ea1ac40078005010e2f5c37d8ad320f6230456b4045854200dc557851f008a2a1401f802721be324c04480f30a9a391c292856d15962b4455980e301f22a5c1578a9f00a22a4c083800f03c607847678abb15462a3c09488b511ae23145698ad7076243a2094c171004604a43168ac70b0a2b242f38659243a32a2094c171004604a456385851592196490e8b0f197504a604e87e10be6132c6e141078a3e1494290854d006e2abc13a83131c820fac2178a8f012a02a456a8171023a2b1c468862b12ae17cc13140f9875a075c816826f051a08da071c51f008a2a14150803f01e62b4486f856d15660a546498acb0a4215340138037155e2a6c15482bb153e2a5c82b90a1075a2a4c551802301c60c4c93d8db5095a2bf45478ad3154e2b1c567817111ae0dac3168d471f59038e1d6800f03be4af40808c170d6208fc06986f70dea038a022c04501c32a6c15c82c1152e01f45684045808a0a8401b8aaf0a3e012c07b80e10026075c0f181e10a6a2a5c55d86b1154618a415682c7153e2b447908be91f161e347ba8ab315aa22d447789050f8a2b4c3ee8ad715961bec2ff8bcf1bc62aac52d83f910b629ca07bc037155e147c3b3876d0251038628f804b008a0a8401b8aaf04ea0fac20b8427085a10bc5558aa3151e2b540708011015203dc29a8ac70b0e193c4a689570c521f7c6178bcb163a29ec56b885b10e20f1445a84591d4a2a4a070c51f009600dc55782a104ea109c551842d151e10bc56a80e1125e296c083804501f208c4094cad10d620b1c71c8a96820f01141508037155e147c00b802d005e2a5c55982c715a203f45658c2f2176394418f8905158e161c569866516121f642fc838115ae2b3c45b86e081fb08440c3806681c300dc557851f00960a8413a842f15aa10b454784271546105c55583eb193601145908ba101c22a5c1638ad101ee03e400385350c5204840918187013a2b2c85d8ac681f3012c00a823121721ac460b84b31f1503de04a80111e4a048a070c037155e147c0168f311c7236d456986b1154e1f4c118836b05fe025418e4045854200dc557851f0a421494293804515a20ad416382c1153e2a5c54d802d075a3cc40eb8f0b1e522b4c00a84ad1b6a09d47508aa30e1633f404a8ac7154e0fac2178aab15661f642fc836b05fe2b5489e899d0639011628f85270a4a391c2a682a1006e2abc790856f15662b2c022807d152e0ae4156801d15362a7c7678a8f030e019c49789311642308c052833504ea2aec00281e1010e2a8c3de8bd7098e130c5698363072e11cc2ff87d7154e4aac56b40a5806e2abc1f5842f024218bc56a40878a3e15bc56585270a4a148401b8aaf002a08c40f08abb0d622a8c3c687c3116a240456985ff1bc501f601b8aaf17b200b41d68bd5248e396495e89e9153501167908ab3006e2abc04a80a901422b1c2c38a8f030e18b408f8953169e019c00e8a9717b2310a01bc51f006e0114568808717fe3c84559807d0542261405280f3150a0cdc16182bd056212a42a685210ade085454b8a9b153e0c4c00a8acb17b2038493d84ad254e2a3c04a80a703222b4c5638acf0c5a2a8c2fa87131b3103ce2b990de814b01f40438bff005a009c54b82c3150901f60438bff008a2b4401b851f01e603dc1b1807d1be603e42c380a9014a042c56580010ade42ea07cc037010e2ffc1b1851f00fa37cc8c480c9154e0d941b68aa3152e029c95c40a581ee03e40438bff014a2a4c0be851f00fa37cc1b180f3008a2b447908ab3006e161426d80a90b6a1f9c564810b15aa19642f3800111aa22b429a40f9810e2ffc0528a9302fa19f40228ad11e422acc28f80f90b0a190c3228ac915aa2a3c32c85e711aa273a07cc037010e2ffc1b1851f00fa37cc8c4804515a22f5c2c385e10192215455388f306da193c54b80a1257103de0228ad1010e2ffc7908ab3006e147c07b8a85007e009c2b981f321be2d4454b82eb153604a407c8acb01fa2a3c08386290a521924322831315aa2b1c2c381c511aa17cc063831b04b6390c4c18abb0c22308c35781e515a62b3c55187132269041e0438bff01fa2a3c05080f9159603dc542804515a200dc28f803f0ae6437c1758a9b03e62a5c013808b16a203cc7908ab30a6a04dc26e90b909b6055455d8ac71c860be439185f30c22260c5698c230faa245207ec0f915960114568851f01ee2a142b9803f01e603f4314862d064614d207ec0f91596062407b8a85008a2b4401b808717fe147c01f857321be0bac54d812905be2a7c6448c1311b62354464844715a62b5456b8aa717ae37cc1cf8e0c81f303dc542804515a200dc0438bff0a3e00fc2b990df05be2a7c0138b5101e630bc08390bb15aa161c8419231018e18fc56b8103151e22f40538133154503de0438bff008a2b4428f80f71526)) (q (ReplayFast.packedGroup 6 0x2b4428f8bd700b61d9c1508037155e24043e5856b156615cc542801b0a9a15bc565818d00ce24bc590804b1e5609d40528a8e810f01145ff80dd15a2147c5eb805b0ece0a8401b8aaf12021f2c2b58ab30ae62a1400d854d0ade2b2c0c680671262308c00781d7152e0ab40438a9e81bb016c0228bff006e2abc28f80e119822f1c5598a970782007c16382af150a2a7c06e80e3001e078c0f086b115461bd437d837f179e2aac0978a8f02b60fdc083412f9b5606b47238ece81c70b1c542851f00b6012c1508037155e038c54780f79dfe36aa071c51f006e2abc150805b009603e456a82af153e3a8455582c7150a01145ff815b07fe04cc0aa8aa281bb03845e38a97055e2a7c1638a85008a2ffc6608ab3003e0f0428f805b00960a8401b8aaf000a000c06e8ea101f22a4c0898aab15aa04bc547816b02662a8c21383a506620ca44218ea30615038602d804517fe0a8401b8aaf0a3e038454282b5058e2a7c54b81d71de60ebc7b08017000e00c48d986b1156607d43b6901f066a1d041e08aa7151e0fac551836902fe041a070c05b054200dc55780e1153e0abc54b81d7075e3932070c51f00b6012c1508037155e038c0708a8f1b5610b40d68e470a4a3b3c007827481c3038c01b8aaf00b6038454b851f009601145ff82a102b603dc5558243082e3a847dc8271066a0714551876f15760dfc04b8ad50fba0706208815d8642398408e40f781c6056c01b8aaf00b6038454b851f009601145ff82a101ee2b5489f8b0711ee03e455d8aa3038a0dfc1fb8097023a25444cf83210f9a1f848008ac682b701145ff82a10a3e05a40c1815c81ef045402d804517fe0a8428f83ff02aa2a8c1bf809702b62aec07b89a112aa048c08e862f02d2057678a8aca82b713743b681e304621b6c2d980b481ef072c07b41558a3e016c02582a1006e2abc0f08427066a09d455d87510a4a14ac049801502d206e404a80b31596047456388d10c5e255c3ed917e81c700dc557805b01c22a5c28f804b008a2ffc1508017000a000c0158ea115662aac1e080e315760374549811301f22b543a9812f151e05ac09983ff1546109c1d2833106521f343f7830b158e11ac31884cb013212fc45a8a7682670dfc1fc8106825f10b40d68134820f025c08e8c3f01e103e62178b0481ef0fe421d40dd808a2ffc0158ab3078200dc557851f00b6012c0028ea100060a840d084711aee01442a68e470a4a15c4767827515962a3c0888427085e060c0ae816315462b5405b865506fe025c46880dc81c701145ff802b15660f0401b8aaf0a3e016c02580051d42001c00b80e1152e0a843b68d55066a1b6c73a8ad507d610b43f58aa3151e0444563837f013218c4091895106663d94076816b016e057454940e180523bca02dc2a1006e2abc54d805b15a20b0415482bb150a2a7c54b802901c62b4c5e383af01c1038e0228bff006e2abc54d805b15a20b0454282bb152e0aa454f851f007e00a48958a93172e2b2c0bb88d70c06038c3858cfd1566017c55181db1ef236d43588acf154e302c04a8d9e81c701145ff8037155e2a6c02d8ad105822a1415d8a9705522a7c28f803f005244ac5498b97159605dc1508dc115460e0c02f8ab309a215b46ef8ac900fb19641f4405f8706180c46b802302ee153c14a8e0315921614563809b0fb23cda02dca9b008a2ffc1508037155e147c02d8a9705720a8c5428a9f007e15cc6bb8a930046017c03e86b1159e13743af85b122461f2c29a8ad30f221c2c39d838b15ae2acc40283c101c62b5421286430c922b2c5638a8f02ee3dfc079cc3f18ed038e28f84dd007e15cc3af85350c5200dc55785b115a622dc41f8a6312aa28448838acb010224342098a8e80fb01145ff8a9b00b62a5c1518a9f0a3e0ae45428573006e2abc6bb8a9300be0a84357907f16121e348e88abb15aa1d4429787c903921c2c3978bd70df62acc56983c107161f3c03e8a61108222dc4668ad7159611cc45581b9052e218c1e984c280fb147c01f8037155e2c6c510825909960fac2098ac721e22a3a02fc023006e2abc45a88ef1202241447d8ad715a62b2c56a865b0716180c0bb83e91592161456387d10c56441c5068333184603c407792ab0dc2026c05b8aa7159e428c551405b854200dc557851f17b201f4542803f005215cc10b8f170342017c02d84b901c34254612824080fb2f640228bff006e2abc28f82a7153e03842a685210a4a15ac2b78ab315960f0400d818d00ce24c449b8b0b16b2038c8388da50f221ac45678ad703be1b6c7a0807d1176230456a87e515a5038e01b8aaf116a23bc48088fb0d1a1a2c56b8ad315aa18ac32b807d01c503865ec804517fe0a8401b8aaf0a3e016c45a88ef1202241447d8ad715a62b2c56a8603031a0384559801b0aa2019c498893716162d643468ee700fa18ac071d29f0a1903860228bff054200dc557851f09a200c428a8ee31b9a377c2718abb16e22b245538657017a2d9203ec68d1dce164c5d7405b97b21f2c6d28eae808b00dc557804503662a14070805b01c62acc01b8aaf008a06cc54281b715960674549802303522a3c07e892f164208440b482a10a3e012c07b80a5066a09d455d86b103ae078454b8aa3058e04a49158ad080b7038c5598037155e01140d98a85036e2b2c0ce8a930046) (ReplayFast.packedGroup 6 0x2a8c2c2897512fa2b245be8b19017a172c699883d154e2a6c3e6838d23c5090e022894704862d3c5c4425b83d62a9c0f4821501c60e2c02d8045006e2abc0788f7f01de025c56380b7154616141c68ac90176172c549846d17a60d5c413830515ae2aac3c088bf04b3115c5cc883e8487147c01f80e3008a00dc5578947129625e458c80e104422a6c36282e701f221044658ad4842f01140e2822112f625d46b78b7d01e234cc4cb421581c60e2c02d8045006e2abc28f80170046007c00c8a9315662a14268856d007e06840498f171aee0b9c5688a9f1536075456588d7042a2a9c1218abb1a6607245338217130625c45638b2918462a8c10c883f016607a4401801508da0e34260832506b1090e28f84d1008a1abc7718acf0d961b440f6877f0a6a005413e8629012a40dc4c9421781c6011401b8aaf1a661d544c189891846319c42087ab0f9e1e0456a88e515ad0856071804503d6085456786af157634cc0e48d38842b1dfc4068c4e83ab00645428037155e008c549851f003e2acc2b68d77153e068400b8f1715a200fc04984d101c608145e68c5103aa15da02dc037155e147c0b4818302fe05ac5658a85152615c45cb803f1aee2a5c54f80e300b6005c00f80931e2e2acc5688bcd18a222140eac4e30df22b3c0ff84f70efe3a942ee85df116a12ac25b835f18ca2a9a02dc17f150a00dc557851f03062b2c5cb8a9701c60e2c2b8816b152635dc54f803f02d2016c1f581d51536104c07083fb15aa25d4555842511fa2df42338abb098634cc1798ad083ab0fac0718037155e35dc54f851f007e0114173833501262aec002826b01f23aec1248ad515a2119c46584110f9e12f410a8aa280b705fc5428037155e147c0c18acb172e2a5c071838b0ae205ac5498d77153e00fc0b4804500b62a8c0ea8a9b05ce2c1c0f084271f723aec56a833504922b444658abb08ce1f3c25e821590820e345308aa712f248ea0eac037155e147c5cb8a9701020382071c7150e424b82040c037155e147c5cb8a97007e01144bd897512aa2df4128825703922aec212808115aa1d5c56840e1808a088410f81c903da4b8206ec63d11fa33bc75b8587217243ea02dc17f150a00dc557851f03062b2c5cb8a97071615c40b58a931aee00fc0b48045012e016c0498f1705ce2b4454d92d5010d016e01b8aaf0a3e2e5c54b803f008a00140158ab30e56016c568808715360b9c07c8c9b15aa1db446592191575021e0e38b7904a1016e0038005006e2abc28f8b97152e00fc02282f31d1e3aec56a8a9b0fa6071c6fe8250808b00dc557851f054201145ff805b0096021c56980dd002e00140708a8f01c60fac2138aa307060754083818302fe05ac5658a85152615c45cb8d77152e2a7c75d82af15a107560438ad3008a2ffc0aec5f10bfa2eba071c0e1151e147c01b8aaf0542016c02580dd000a03e456a8017010e2b4c0228bff066a09d455d87510ece1aac3e78ad111961c640718a9f1d422aac1ff815d150a0b1c0bf8a9700622acc1e0855300ce2e444978931126e2c846768c2318ce04744378d6d0f52026442d85c70f0e28a42c1415d806e2abc28f805b0096037400282a104ea1d9c56880e3153e3a84555808715a60cd455d871901f22b5446587cf0a4a03845478003002e01145ff8d77005600a45498ab3152e05ac1e0838b026621045518a63208635bc3fc80ef0b0a056e05d8ac881c7037415782b5152e00a454240e181ba000c002851f00b6012c1508037155e3cac2168ad104ea09ac297813d02aa06b4121906f150903760438ad30a3e016c025804517fe0a8401b8aaf01ba03e456a80e1151e3cac2168ad1066a09d455d85250a561f3c38c8dab002a2a1404a80ad015e0ad41638aa3158e2a7c54b83830bfa3a846da913d15562a9c52d83f905fe49d2070c51f006e2abc150805b0096037407c8ad5010e2b4c0228bff022a038407183eb084e2a8c3e98097023a25440ad8ac90b0a2b1c05a86310bfa005426489e482b7016c01b8aaf01c6109c5518417155601145ff80970a3e0a8402580dd01f22b540438ad30fa60e0c1f580e1023a25444cf831d05fe2a9c611833302ba17c476e80eb0416172c54b883d072a1c2c12040e381c2147c01b8aaf0542016c02580dd01f22b540438ad3066a09d41358abb0d621d443b3852b0f9e2b4400a87191196038c20883ff15462aac0ea8243152e0abc54f40e3812a038c08e40e1808a03845ff40e3810e2b4c0228bff12a2255c6118a7b10ea18c4563858501662b2455183830b7903760438ad30a3e016c025804517fe0a8401b8aaf038a003c0eb81e303c22a5c55d8aa307161f5c06e8ad1058e0abc5428a9f025e2a3c04b815b02ba0fac20883f715aa430c55540dd810e2b4c02d81e11546078c55d87d7008a2ffc0eb8a970716004c00781c50a3e012c1508037155e1d9c06e8a8f085a04bc4868271150a2b2c00c82ad031a180c54f824315560554324864515aa2b1c1fc809b01c5055609e813b032e044a071cd9501e103760438ad300b6078455181e315761f5c0228bff03ae2a5c1c581c5012e03740ae80e182fe056c54240dd80b6147c3b381e11546078c35881d7152e012c1508037155e0fac20883f704e22b54555907f048615cc54f82ad1509021e06e8005010d03760228bff01ba))) (q (q (ReplayFast.packedGroup 6 0x25451c91fe82b72b1c0258bff008a147c7908ad102b615342b68569150a2b2c0c3806b0c5a2cdc849415b8b0e012c5ff8f2115a23f2463e802f0a3e1344563805b006e2abc6ef8ed70a2633f437c8a970d621b44366918b15461f6404e838102b62b2c46b862d1082298c4aa811f024605a40c3840d25a22a1454d800905ce437a0adc02f0a3e13446ef8cfd152e00dc5578c7d0a261be435886cd0da2462c5518381159e138c76b8f2115a23f2402d81b71796188456b8aa71e96201482e405b806e2abc28f85e500b62b1c2c385f90b1e17d45598acb09a23c8401781b717963bf4768856915a2144c79d8ad7152e1c2c27186f906c60e5c45f8acf154e20143be81ef1a2220e202dc51f0b0a136c56485ed0bd22acc565802f0d31012e0ae8045006e2abc02d804b152e056c17082ed15362a1410a8aa30706025c4b8840d039a041c08e8abb002e006c4a98ab3169e33f436c8ee2842b012c54b8037155e056c1778ad105aa2a7c1768a8505c22a6c02d8045046e01944988333042a2a9c1258ab30062090a125c04500ca24c4585892f16fa24b464182950aa614345c88277159e1abc55d86c71af1090e0ed851f09a233f41218b61016639046e64237806e2abc1d081db0a3e005c00d8ab309a233f4121823d016639047848dcc82b7012c54b805b006e2abc0ad8a9f04962a8c138895305f22a1411b801700362fbc6e0423780962a5c1258aa300b6056c54f827112a60be45428947008a08540328aa7125a09e4641823685f300dc557851f172e04cc5658c77158d09e601b8aaf0742076c022851f005200c45428ab300ca24b44978931126e320c5be8b0b18ce09e411c81e904fa1dec0fc8acf0efe1e0c5688ad711de38f210ac05b06ee08540778ac7017a244a13cc0450a3e1c2c5ec8ad10aa637fc2868277159e1abc55d86c70d7e35e43d98a9b1196325213bc77f0de209f2138c045169e32cc11b801700522e2211bc037155e0e840ed80451b822bf411b8bd9159e07a467d8ad08497056c0258a9700b6011401b8aaf0a3e0e0c04b826f020e047400b802312a625444ab8a93169e336c1998c2301d6092c542801b00d62acc2a684d119fa37346ef8b71159202f4553424b96b22a7c0228037155e147c01f8b9703422b2c0498ba50a9a14942b68ad1205a2acc14a88d7197a2a6c63d87b118721d543bf86ac82b7012c54b805b008a00dc557851f02b62a8c1c1809704de041c08e80170046092c4a98a93169e085c0358a8484df147c1f5840d08222a6c56a81d70ede463a125c51f006e2abc00b80231526085c542801b156633f45e68acb09a201142a685551b9a1454568909b1bd2071412542438a3e2f3456584d1008a2b1c2c38c771bbe1d244a9415b80962a5c01b8aaf0a3e056c00b80231b822a4c67e8ab300362a1410bc03f2255056e0258a97042e00dc55783a103b6016c022815b158e026410a8377154e36d40fa8029006239ec5428ab315a201942a9892f127624c20adc217006e2abc1d081db008a147c2c2813302b62b24542837700ca2a9c49689371b6a11ac0fa8bb916b200c473d823915662b442a98b9109ca17048348acf208a2a4c37b86f515962c5479e81a521a2091a10bc037155e0e843858dc1212a00c43db421580962a5c02d8045006e2abc28f8b1f1efe01944a18a8516422e5c63b8aca82b700dc55783a103b6011428f8585159204cc542806512620ccc07780bd0b922a9c6da81f5006239ec5598ad10aa62e42099c0b309b600fc5c3404b80b6011401b8aaf0716038c10a8217153e012c4bd897d1ade352c58c80f11efe03bc0328097158e2a14551858505b62b2405d80bd0b962a4c553883f08da06841c68f1a8097085c54f821501c60e2c02d8045006e2abc110821f00960b6c16782dd150a2a6c56880650392071c4988b1f15762a8c6118ac70d5e2b3c0f786ef154e20fc1c688cb20c246e2025c0e3042a0e2c0228221038a087c10b8a9f00b600dc557851f04862b44137804b01f23a8456a8aab119604cc5518427066a09d455d85250d8a21045308a63169e35bc0328f7f01de2a145638d770b0a056c549426f95a207a40718045006e2abc54d81c9038e2aec55186af159e07bc3758aa708d60e3412e8aab048e0fec79e879d0daa2b543ab88cb04c71eac12dcde504ad090e07182150716011410f81e90442071410b8a9f00b600dc557851f04862a6c0e481c715762a8c357875f159e07bc3778aa708d60e3412e8aab048e0fec79e825b0f222b5443287f316b909761c68415162a0c148dc83570bc2161a12dc037155e11ac55582471e7a1e4456b88b710b620fc5318a5b1ade26b407783c7016e0bf41ab4243806e2abc28f804b01f21d9c7508ad504ea2aac09984271545085e10a80e30716011401b8aaf0a3e09dc10b8ad1048603841108a9b038a012c1748eba8487016c1c58215042e2b4412186b11576038c0228037155e147c4bd897d1ade352c58c8f7f01de01945638a850b0a15cc1798ac920fe172c56a87cf1079090e0718045006e2abc28f86af159e07b410f897b12e625f46a58c831632019413e8a850ef61b9c2b982f3107e22d48914217842a038c1c58045042e2aec3578fb3159d085e10a80e30716016c0228037155e1aac5678217048603c47bf80ef04b6025404b8ac7043e) (ReplayFast.packedGroup 6 0x235c82287cd0e3241aa0aec51f0a4e03f406f805d09b6012c5ff84f90afe0574091872b0e3e2a5c55d822383be12b20aec04501be2a140258bff01fa2b2c108818700d624bc5be805d0152147c00b801d1c822a5c0e281d703b604a654d91431545048e02280df150a012c5ff80fd159608440c3806b126e2d644988c23161624bc5be8b21125a2ee402e85851592016c01b8aaf1dde143427285c70b8241a4567919d15261abc460819d15762b5c36386bf0d8611d412a883d15360d8c17480a5097903f606f8a8500ba1614564851f09b6012c5ff805b008a00dc5578fb70c6e3e6c8e58ad1152e1f3407180fd0a9a15a4559801d00d23bbc49885c7184620dc41e88cb07022b548178aa281fb012c5ff8037155e01747cd8a9701c6147c26d863723961f347db8ad1036e30bc06f8a850b0a2b2402d80450d5222d44788ad7100e20dc5308b4f01fa005c01780690aa62aca07ec037155e012c5ff81b7185e017428f86370d5223f456a8f9b152e038c26d91cb01be2a142c28835008a432413c8c5b06c612dc2598aa30ff62acc19a8411003a021c54d40df80ba012c5ff8037155e147c01381b301be2b2c61786370ae23c5486484b70d51037e01b8aaf0a3e012c5ff802703663c5c568805d09b602a401f8015038a011446b81230a9a15b4559829501fa2a5c0eb81df01bd03f601b8aaf0a3e012c5ff802703663c5c568805d0152136c01f8015038a048c2b68ab3052a153446b85851592016c02280fd15360b9c118920f03c22aec55191cf02520e045308a9312f2014410c8a9f03d6056e55380c5181d03f601b8aaf0a3e3c5c5688295038a00fc0228e0701fa2aec54f86af03ca0b6c5678aa3011213941c08051230a3fd2091c037155e147c01381b31e2e2b4446b803f008a088c86f83151aee0b9c54b8a9f1536038c07e854f156631f434b40fd808a3ec470392e080bb012c5ff8037155e147c2c3812300ba057456588d715a208dc07e8a85007e375a07ec037155e01740258bff0b0e048c0ae8acb11ae2b4445a851f119a2b543b18fe1152e038c563862d02b62acc02d8551030e007407e4237806e2abc02e804b17fe161c091815d1596235c56888b50a3e233456a87631fc22a5c0718ac70c5a056c559805b002e009c5428551030e03f607e892f12622c8458589b1023d057645a8037155e147c61781b7179633bc56b88b715a901760ad8ab30b0e012c5ff805b008a00dc557851f02ba08dc56786af15761c7c1258acb185e09c454282f9002e000c0168a9724322a8c1d18d751ace2a9c482805d0dae2b4217cc037155e012c5ff815d04962b2c1388a85185e2b1c11b8acf0d5e2aec3ea815b1566132c38f81230b0e016c02282791546027417c83ad152e007490c42f98a3e00dc5578bcb15ae30bc02d9189145a176c55386a1101201743148f9284f3029c63c4271804e3c7a125c15b1566057411b8acf0d5e2aec38f8123158e012c5ff805b008a00dc557851f0c5a090c542803f004e2e9486f831515a20b9c54b854f1ece2a6a0aec04b17fe00dc557819d036e0574565423782b62acc3898587158e012c5ff805b008a00dc557851f04962b2c6178bcb046e2b5c1b1839707460eb4402883f154e2a8c54b8a610fb207bc68d897924be005c78f8a848497048c0ad8ab3158e012c5ff805b008a00dc557851f0c5a05741218a85007e009c6bb8ba5062a2a7c5688a970a9e3ec2121c551030e2ce20aecac70c5a048c0ad8ab300962ffc02d8045006e2abc28f8a9302ba008c0b88a850aa227ca11bc15b15661c4c091858700962ffc02d8045006e2abc28f9189018e03245498aa70046203402e883f14c22d3c0ae8a8502da01920aec027044501761b583751546017454b412382b62acc2c3804b17fe016c0228037155e147c2a68123185e06dc5e585710ade2b5c5428ad1117e3f240ae8abb0d5e2b3c521877d06c61ec48c48a47018e352c549802300d1057628f81230ade2b440258bff0b0e00dc5578bcb15ae22fc0db8c2f0a9a056c5598ac702ba18c456a88fd1d2a176c333918915260d8c011900482bb057456387d502b62acc265858700962ffc28f81230ade2b447e48037155e2f2c56b88bf0ae22a140db8c2f0a9a016c02289e5194a24c41b1806b231205b410ac0c71525057628f81230ade2b440258bff0b0e00dc5578bcb15ae22fc2b88a85036e30bc0ad8ab3158e016c0228095013a2a8c1d18d67021623f400b8ad50ea62f9a091c51f0a4a391c2a6815b15662b1c0258bff00b6011401b8aaf159618b40918ad10ae62a140c3806b125e24c449b8b2116162d6408f868d013a166c45a88cd11822a8c56a8ad716821fcc55d86b103a61e248388a9682472b1c565862d0a3e14942a6815b1566161c0258bff00b6011401b8aaf0f463f2446b857f004e06cc0ae817115260854121884106c6048c60b895312ae025466d89ed0f62132c11b92e08487012c5ff8ac7042a161c7e4815b1566016c0228037155e147c5308a5b19b61ec43d98237159e1abc55d84cb0eaa1d4c6fc8a9b15aa02741738b07154508de01b8aaf0efe1df454f8ad700a23ad210ac0270a3e1f643ea8aa31576029c0f28c0a824700dc557804b17fe06cc0138363182e0254053812315460fac206838115362bec54b415d8c5a424c5058b21023e)) (q (ReplayFast.packedGroup 6 0x24dc5908b7d18ce029456a88f701fa231456b8819022a03948da8a9b1a662a5a08acac70b0e31dc7298bfe81fb01140318abb052a153c0c3806b126e319c0528ad500962b4c01b8aaf0a3e1ecc3aa8a9b01ca2b1c31685f30485039647b87e7200102964688ef6807f018c3588abb00962b4c0228037155e147c480867b159600fc2a68e470a4a15cc542818700d624bc49b8b2116fa2d640728aa3010a020c5638a9b0b0a0ba40528ac90f8640e42f3878915aa2b5c45d8ee681cb011428f803f0ae62a142a68037155e012c56980630d6219ec565818700d624dc5ac8931161624bc59085251c8e2aec80c8bff00360f0463b8d5b158e16143f78ac91682039201fc037155e012c569851f00c61ac433d8acb120201147c58a9b01fa2a1401f8fa305e61d443b190e115aa2ffc31784130306249412b40fd806e2abc28f80630d62012c56989011f162a6c33d8acb157601140c3855100d624bc498893716422df45858b5901062a8c80c8bff00360f0463b8d5b158e16141148ac901cb2b542e0862f2499020e20681cd04a1018e0258ad3008a00dc557851f0d5e1374567806315a22f5c2d8875f1cea2a1455180e51566020c565856f1e263a4c54b82e905ba007438b8a9b153e071c20681ed043503960258ad300c62b445eb86af0a3e15ac26980fd1dc5020e01b8aaf0a3e012c569806315a216c4542818709ba1d7c5eb8e7515461abc56780450aa201ac4978b21010a2b1c3f580830db61c5c0ef8a96810b027462b4083806e2abc28f804b15a6018c56885b1150a15443af8bd709ba16143f58ac90db6179c002812280c71abc567851f09ba012c569804501ca005c00180630b0a1fac56481151596020c5ff802d004e00bc54b8a8515661ca42a984e50bce3bba041c51f00962b4c26e80e50006018c3f58115159616145648001000a005c3578acf008a00dc55781830bd605742da8bb515661c3c272854f0a163bbc4ea8b0b13ba2a145dc8a4112f600a454b8a45154e0e6410786db0a6a211c0418085098a10f423687a11525083e022851f0ea21da43d988d115a905762c28ac90fd61abc567851f09ba18a4291852f0c86134c36d8ad515661c2c46884e50a9e1a34586850a822b2edc31b85b480c7039400180170d5e2b3c0258ad3008a00dc557851f158e161c07e8ab30e1e0454542802700522ffc54b815d1596240c5db8ffd037215c45538e951d4a291432a8a9312f605ac05c806282bb02641e0870f008a00dc557854f030631dc6b2895312a2231446889791966362c1998ad715aa291428580f1154e09dc1b1837f08de2a7c6468aa2822b012c5698045006e2abc28f855300d224bc590811517fe04a4565862d030e17cc08f859b1f2904a61d889031acd045602283c1025103f62c38ac7002e012c5698045006e2abc017803100562ffc54b8a8502fe019458f892f06e62c845538c771ffa2b2a072c51f09ba1abc0258ad3008a03945598bb519822f346e68f3315961534292856d0b0a39d45428ac71546061c316809d164d03963578acf00962b4c0228037155e147c08a8acb12062edc07e8ac70b0e43cc5ff83c102522a1401f81b90ae23c540458ea501c904a604c801b0aa601a40bf892f1f2a2c842c9811e81fb1abc567870f0a3e13740228037155e161484087eb01fa18dc5648a85239613942a98bff07823bba08ac1150bce0bea08ac54f0d5e2b3c387804b15a6011401b8aaf02462b242c28ac70c5a04541d88df302522a1412188b5118a234456b8fcf15a904a60258ad31be600dc55783b10b0a2b1c31680450366083c07d8279182e031c0648a97154602545498aa7004605c40f78367023e345410f41158d5e2b3c387854f02462b242c28ac700962b4c08a8045006e2abc5ff818318ee35944a988b5118a23445a789791966362c56b8ad500d645f45428a970252007c52280b50a162a9c1d2842b04ee11bc25f82db153d048e3578acf00962b4c0228037155e16dc272858701fa3bbc2858a8513ae362c5908947025a2ffc0c18122825b0ec46f980a90366042a091c5b70b0e00dc5578129012a02cc091811d15462a5c176826e8253011428f823118162a6c0e2812c824716dc2c38095016641dc76e40df8d5e037a07ec6af006e2abc28f8023152601745ff801f00362a5c54280df978e077c176821721c501761d88df301520674085404b808a00dc557851f00962ffc02d805d0b0a162426d80a91592037c54280fd1596061c108806b126224dc5858c2318ce057411b8ab302462aec3578acf0e2613944058b910a06005c011801d099a08c45498a97138a2a6c0ce83ad03be4374526810b002a2a9c2d285330db62f6456888d718f620dc61987570fc5048e0258bff00ba057411b8ab3008a037c54280fd159608440c3806b126e2d64633893118461614564805b0e3e09c45688123002e01140258bff00b601742c28ac901fa2b2c06f8a85030e08440358931184624dc6338b5902ba08dc559827115a21c7c091801d152e2f6401b8aaf05de0eb44978b7d248e39646e081c5025109c638f88d7208a31ec125c5c31bcd08de0548585005e31f424d8ef10d61057602280df150a012c5ff80fd159608440c3806b126e2d644988c2300ba161456480a90a3e136c02d8e4702ba2acc790802f18fa126c56885b51576) (ReplayFast.packedGroup 6 0x194568893112020ccc4b3885515460d8c7df403f8b0e147c0258ab309a200fa025c6af15762b1c2fb851f006a2a3c0248037155e132c0258a85035a03e44c481230a9a153c568890105e607cc7c581311f462a5c54d8ad50ea21c8c0e487db0d91048e56380f9130e28444ee8037155e00d454785f70d5e2aec265804b150a06b42c3881f013a018c54b83af05da213c7b584c681f300dc5578035151e17dc3578abb0996012c54281ad0a3e012402280f901fa2a5c1d782ed00522e941208ad1038a075c4d240fd806e2abc01a8a8f035a132c2fb8723003e02746c589dd128e283c4bd806301fa2a6c173842d098e0d8c1d280f101362a8a07ec037155e00d454781ad008a34cc0e4825115a208841f582f306c6131a07cc037155e00d454781ad0d5e2aec28f8049008a15342a78ad112023e8c0f98f8b0ea22a5c54d80e58392095204ec01f20d9018e01b8aaf116a23dc346862b15a9012e3578abb0a3e00d45478049008a00dc5578551003601ac497893116fa2c2c0e9850d152e1c6c35d86b5075e4254568825505de2a6c0eb8eba807f1abc55d881f0a3e00d45478049008a00dc5578bb509da3e0c53589ab150a1534723856b000a000c018806b15a22a5c49789370e3a2df46338d33014a2a6c56a8ecf11ee03e425a8854806b011428f804b15a6018c358803f15661344660809d159600d4563858709da3e0c535920b150a15345ff818700d62c8c63b4035813a2b2c0258ad3007e2acc6608bb50a3e134403186b1006e2abc2c28ac901ca2ffc1d88035005e482c542805d0e06061c54988550046196445a85bf0ced03962c28ac9013a2b2c0258ad3006e2abc2f5818301fa039445a88eb11ee2b5c56a86570c5e1a1c5058b21023e048404a809708262a8c54d83a5022f1fbc8f140fd813a2b2c0c185eb00962b4c01f8ab319822ed428f84d100c61ac440c870315ae29ac28b86570ad6005c14788c515a1039604e8acb0306012c569803f156633045da8063157600dc55791b510aa213454b8363074a1f343f38aa315aa072c04b81c0813b012c569803f1566330428f84d100c61ac455d8045006e2abc33d89030ad22f345688511002e00c4017802b09da1c0c54b8bff150a161c737871d02fe419c1b18065154624c40e58b76807f018c3588abb00962b4c0228037155e147c01f870b178e2f5c37d86f7152e2b4404e80e51596240c5db908117162a145518553003a072c034892d12622ee4594822106fe0d9c5ff8aa7036e460488f8e95016e2a4c32a816d0289039604e85851592012c569803f17ae2b445e38a9700c61ac437b870b1576011401b8aaf0a3e153c2f3811701fa2b543f380e5153634cc0e489871306381c4ee8d4b12c22ca44628ad702322ffc00f818312e246ac6ad822120d22a8c5428363152610ac0d08fc082330ec46f9885081fb02742c28ac90bce012c569803f17ae2b442a7870b00c62aec0228037155e2344317812301fa060c0998a84822f02742c28ac90bce012c569803f17ae2b442a7870b00c62aec0228037155e22d447b80fd15aa2a14317815d024502760258ad3007e2f5c568870b00c62aec0228037155e2b1c04e88b511ee240c56a8acb0ea6153c3d98a47147e33b408b409d80962b4c08c8bff1be600dc55783b10b0e018c358803f0dee214404e8acb036e3a542ed9188813b012c569811917fe37cc01b8aaf0762018c55d8ac70996161c01f8bd715a2153c2f9809d02d205c410a9188813b18b43e6804b15a62f5c568870b00c62aec022812315aa1fa4551809d1ee60212091c8d119ba029208cc06315762b1c265858700962b4c01f8bd715a22f1c54b86b10dee1c2c0228037155e0f0404c801f022a2a8c1d281190246083c4288bb71596153c63b8fbb0a19083e0258ad3007e2f5c5688037155e22d448181271595048e0258ad30f9a1fa456a863113ca254408f411980962b4c01b8aaf02d2060c0b58acb1526240c7c6411581321f840e5837f023100fe03186b11576012c5698045006e2abc01f8ad1052a04545658903176e048c56385870996207c7298f7b1cde21345ff8a9706c60e943e683c10132007c55181cb023308844bd89751ade167c5d080f102320c82091c04b15a604545658bb7007e2b4414a8045006e2abc28f858509b618dc84089af15922a14551855302462ffc00d817f0782025c03490731ddd048e28f84db00962b4c31b8bb7135e2a8c01b8aaf21022a1448180630d6201141d881b723aa38dc7cd8e6f21922b545538a9710320d9c56b88b90dad045601f8ad1052a018c55d804b15a6011401b8aaf0a9e048c542811515aa23443178753014a291c51f8a1119da045c5638585159232ec0aec18302672ffc096c0270259045e508862f0be6132c3ed868d0b3e045c43a411582462a1401f8ad10a9e0a5427c806315761aac358804b15a600dc55788f702662b1c2c381150b0218b42f984cb1ca6254c4ab8bff1b162d640c18d650a1a140c34288c500462802099c037155e012c56988f700c61ac455d80450a3e16143f380e509e22a6c3aa8133130626245948c670f5a1ecc3bd88c515ae20648da884f0e122a5c1b181e903920862099c0631576011428f80831a662a8c0998a96824700fc568854f052a018c3588abb00962b4c0228037155e147c0c3806b125e)))) (q (q (q (ReplayFast.packedGroup 6 0x161c01a8a8f00c62b2c31f8c510ad2144c2eb86a080c72b1c01f8ad30bfa04c428f8043156613442c38045031a0194498893706662d640318ad5119a18ac346854d0aaa29246ef41318a3e010c55984d1007e2b4c2c38ac7006a2a3c0248045006e2abc00b80231526065c7418acb0bea01345ff818d00322a5c67e8ddf0a9a391c2b5806b1e222b444988aa311ae308c3ec83831a0a1b8438c92e0809b31f478e40438b0e010c00d804d17fd010e01a8a8f0a3e161c01b8aaf00862b447ee8acb0aa22b1c01f8ad30bf20114034892d1262320c5858c2302522aec3578acf0e263d0477786e90dda1bc413e8a9f05ba04c42cc8837119a2b52098c035151e00dc557851f0ec623ec7d087cd0fe62a8c41b883d11820e0c56b88a717fd04a62fc84cb245903e61c1809b1b8d018e28f8035151e19240248037155e3afc7878095203a2a8a021cac7007e2b4c2fc851f006a2a3c0248045006e2abc392855300862ffc00d8eef00d224c449b8b0b1846319c28684cb0b322aec3578acf0dd21bb43d8883d11ae232c1c18acb15aa2a8c31f81b11e1d010e2a9803f15a61c9456385f90b0e147c01a8a8f0092011401b8aaf014206a475f8ad511961f440268069008624dc5658c670c7e1ecc8a587571535013601b8aaf006a2a3c0d480a1002e007460b83ad152d010e46585530e4a01147778069126224dc6118c67106e029437692e0807f161c563851f006a2a3c0248045006e2abc01f8bff076237cc05081a90252042c75f91891596005c017802715aa031c2f08ab3150a18ac5498e710be615440bd8ad111a227ca01fc587158e147c01a8a8f0092011401b8aaf007e05a40218acb0bee05dc0c68a93150a018c788804d154622d4475890115ae2b4407c8ab30a9e04c414a8a97178e0ebc1768029042e08fc54f81e9180d04c6022837f25aa007c07e813325c103f63be8d250f621bc44bb40f9976a03e2031c03f0b0e010c565818d150a05dc5498169006a2a3c01b8aaf0a3e148c29786491aee2b5454f8051152e037c56888d100c61abc5678fb10a9e2acc5da802b050d018e01b8aaf007e161c0218acb031a2a1428f85230a5e037c568816900a22a5c01a8a8f0c922b5456385f7008a2aec3588f831566132c03140df97ae3e8a031c7230a9e02945f0809c80a32f1c1d78e14809b00fc2c3804315960634542817715262b1c2fb81690a3e00d45478049008a00dc5578f11154601445da85d50ba6173c559915b15560c24026854d0ae62b440318abb02662a5c5e383af05da3f0c9664063806e2abc28f86af00c62b3c06f8a97003e3ec407e8a9f154e120c92440df8052037a026c51f006a2a3c0248169006e2abc7888aa3013606345428177152617dc6bb8a9f009a04c455d86af09ba16c4567853515a21b2c3698063109e3ec48274131808a00dc557813105da2a5c099c01f026504c628f8035151e01240228159060e04cc54b404d806e2abc6bb8035151e147c340854f0cfe2b445eb85b105e63e8c026813115761d4454d8ad509961f841fa8a7680a32a8c01f858700862b2c0c68a85006e2abc28f80f9156601442a6854f15a22f5c2d882f31e1a04c435886fd1002213207cc02b0ada0a1a028c51f006e2abc01a8a8f007e05a42c38043159605dc549818d150a014454b801f0a3e00dc5578035151e00fc0b4858700862b2c0bb8a93031a2a140288a97158e17dc0228133157603f455383991046214436680f882670dfc26581cb0e46354c04e40fd808a00dc557851f0d5e16c45678ad10e2e018c522897b12fa2774633812281f3147c01b8aaf006a2a3c01f81690b0e010c5658177152606345428051152e0dfc563804510aa215c411881f103617642f087cd154e1ac45678ad722b607bc2d889390e2e2aac10f8ad115aa0fe442d897500c618ac5394051978e0ebc176802910ae131c06f8f6a808700d45478037155e147c31f8903176e2f7474b8a8502e62a4a01fc587158e147c01a8a8f0092011401b8aaf007e2b2c31f8903176e06c43548f1117ba32dc74a854d15462a1455985d90136006c1e08dc706c60dfc7378bc7152d00fe56380450bee00fc3858cc1178e2f5c5598a9715a2007c2a780430d5e2aec265809d13ae2c2c5be893101fa2e22021c54f003e17dc01a8a8f008a00dc557851f0d622b3c031804b150a010c028404b9f2a164c4f9403f958e17dc2c38045006e2abc28f803f0d622b3c26e804b156603e4542855100363e54035859b0b2624b44988dc713e6320c19988b500c603a456880b70ebe43fc551837f06d22a5c553907117621dec0f481f504fa2a7a07cc5f7006a2a3c0228037155e147c2d88ad10e1e153c03180f9002e010e001804315aa18ac3468a0f1b16336c091d26f0a1503e601b8aaf0a3e16c45688051152e0ebc0ef82ed048101463878037155e00d454781ad0a3e0124022801f1f622a7c16d80930112391c0288f11174e2a8c04a837f25bd018e01a8a8f006e2abc28f88b511a23032025c51f007e1ac426e804b150a00ac2b68dcc8097012c5da851f007e1ac426e8ac70bee161c0228037155e01ac49b8b5900c6259c551809b01f228cc42a8363075e371c00c8a9681f3011400b80311b8e0dfc54b404b976a00fc3588ac70bee161c0228037155e15347718beb002e00ac2ee8a850aaa) (ReplayFast.packedGroup 6 0x147c01b8aaf006a2a3c024803f0b0a136c05786451592010c3238f11174e04f456a8aa308320fac555805f150a018c565804517fe04b40138ad3255e17a43e988cd038a37840ad404580be2a1401a8a8f0a3e00fc3228049015e010c09e83eb006e2abc7888aa300b62a6c022804d002e00a40158a9715660dfc04392d50e46038c5688abb0b622b4a026c0631596017c5428035151e147c01f8645009202bc021813d07d600dc557864715aa016c54d84db008a2e949578ad10eae2344134898918ce013456980810f6615345cf903c8103017c5428043006e2abc28f92d5052a2a5c559856d00a1013628f805b1536011402f8a85006a2a3c01f8645009202bc021813d07d600dc5578ba515a209a44c48c670c8e2b543ab80631596161456485eb1e222a8c63d804d15661c2c38c856d1dc62aea031c05f150a00d4547851f007e191402480af008604f41f58037155e3c44551805b153616145648045172e42040318a9715a62ffc1c581c70be2038c04081d50441017e28f803f09b6161402f801701ba2b2c03189fd17fd037628f8035151e012401b8aaf007e02bc021864715aa016c54d80dd15a21d5c322813d07d6011426d805f002e00540e282511312319c4c38d4b174e3c44070855511a22acc03587af031a2b3c5ff86af00ba186c3fd85b481bb00d4547803f015e147c02484db00be005c00a8645008604f401b8aaf1e22016c06e8acb01c22acc2b58b6d1dc6373428a81e70dfe1c1c1779071096608fa070c035151e147c01f8645009202bc021813d07d6011402d8a9b09b6017c00b8015038a09444c18c23006e2abc7888aa30c8e2b545d385851592006c00e85e717fe2a5c02e90dd03be2b4c5538abb119a0dac6f640dd80be010c01f8037155e147c0318d0317fe314400d8ab280bf00d4547851f007e191402480af008604f41f58037155e191c56a805b1536136c022805f1596037412b87510eae243456840dd80be2b2c0318bff0a3e00d45478049007e191401b8aaf00863c4455180af0c8e2b545d38585159201144c389831a96308c034854d217603745688d031df21d7c5db8c510cda2aec5698ab315ae1f741c1871f116e16f206ec51f007e00d454780490a9a42ec01b8aaf015e010c323805b0f46154c3b98ab30da6133a031c035151e00fc0578037155e147c322804900862e9c20c8aab027a0fac3238ad500b62a6c26d80451f6e472c6178ad10f9a2f6c3ab8ad704ae22e442d8fda80bf00d4547851f007e191402480af008604f41f58037155e3c44551805b1536136c022805f17fe0844034892f16fa09440e281c7095a2a5a02fc035151e147c01f8645009202bc021813d07d600dc5578f111546191c56a805b1536161456484db008a17ac0c68065125e2df412b82510ea21b043ab81c5038e14d455d8ad1152e1534357856b17b22b3c55986db09ca1fac777871315a5010e01f8585159200d45478045006e2abc0b481a9035a06c4021405b807e16145648035151e147c32280af0092011401b8aaf1d9e2e3c8a58169035a010e0cb8acb17fe2a1454980230cb201945cd8ba8807f147c01a8a8f009200dc5578043150a06b402f8005000600fc54d82e7085a3b3c2978274807f00fc5698ac7006e2abc01a8a8f00862a140d6851f0092017c0018ebf15aa1f440148a9701c6016c5ff838b002e17f402280630c7e2b2c466884114c225e410f822101c207a40e381c9153e2a8c55d84290d5e04d45678d1b154e148c6bb811308c60972031c03f15a6010c542805f00522a5c071805b17fe0e2c0018017006e2abc01a8a8f035a147c02480451e2204f455183eb010d017e563803f15a6016c5ff85fd006e2abc01a8a8f00862a140d6851f009201145d28ad100c603e4008800f015a2a8c3ec838301ee2a6c0268ad50c92017c06e83150a6a2b2c54b875111ae071c672405f806a2a3c01b8aaf008a00fc569805b17fe2b1c2fe8043150a06b428f8049174a2b4403180f9015a2a8c00780f71536013456a84310c9204e41c187d9012a14942b6857115662b2c46b805f10822a4c52d810d17422aac8b383f50ffe0c8418e86cd038e0bfc54b8aa705da0e5412040f785ce03da07cc06300862a1401b8aaf006a2a3c0d6851f00922e945688ac7007e2b4c02d8bff0bfa011475f812f15aa2a6c3e888cb0eae01345518f110a4614a418a8015152e07141c58ce4809b0e0c026406380862a1401b8aaf006a2a3c0d6851f00922e94568803f15a64b543928a97213e2aca02dc037155e00d45478043150a06b401f8ad30b0e147c024804500b602840138ebf174a04bc48e8c1715aa2b4454d8aa306c63f24026c40f0889010e2c3851f006a2a3c0248037155e010c559806317fe31f405081a9005e040c0268ed71c8e2e9a031c1310a3e010c55984d1007e2b4c2c38ac7006a2a3c0228037155e17f403181690362065c0328acb152624c41998b291846057454b803119fa377c2a680f9154602b40ed8e4082bb2b1c01f8ad30bfa011401b8aaf0716038c801821f23ea3ed404d859d03d202dc05c88c1154620f45538ad71006307a031cac7007e2b4c2fe813100862acc2c3851f006a2a3c0248045006e2abc031800300623afc54b8ad50716038c3e8815d159606344668c4c82bb18fc7418ba680c7147c0218ab309a2)) (q (ReplayFast.packedGroup 6 0x14f4101883308e6046c7e243d987c2091a1e9c8bb0cae173212ec7932245046e45784bf07a6091a061c03b0c8d00960128bfe81032f5c2ac4025957216dc2c380250fd6137c2f58045155a046c00b91fd1562007c00d8a951506077c280808102ba1d4455f8a8d11ba153c12e82a105c61ebc54c8a3f080e030a12ecbc71c9e0904550839d04d20cfa08dc18f0bd616dc2c387eb09be046c558873f176a47f40e0853300062a0c54a85b505860e143148845126224dc1998b591afa02f42e28aa50d0e22d4464825d1099046e02285b70b0e1fac26f811b0a9e154455f8a8317ae15640408a99152a0adc1c28717046e0794129caa10802021a11bc2b717ae1b6c53a875115861024129910a8237063c2db85870fd6137c2b58a95178e077c280875102362afc2ac808114ea2a645418ac3057a019c2048b7e82370114272818f0bd6237438782370a162e441b18b0b15060f64520811a8ad7011427285eb070a1c5c11b850b157e362c4ee8bd70ab226e44bd8a99056e442c110856b158508de27285eb0e1e142c6c58947141e08da2b5c1c514e915a60f4823a8ab3078c9314533976a13c2297c2d7040608f2149c6750f36122445841c189be1cfc647829282370a843d7408189be00a40ef92af178e1fac35783e905e237bc53a90e30ca201543c9808d224600240e04025808a2ae40128ac0808b1abc55e40258b6e161c26f880b155a0e240c780250c4a2ac438991f914c6308c4aa89b7008a005c00f801b152a2a0c0ef92af0a4a2a3408e812119ee18a455080951869011650889551ade236c0c783890be216dc2c384df008a085407790910a9a154404a85c515222a0c34380530c5216d43fb87f115422b0c67b8405151a127c5f881951b1d009640585b70b0e137c1c4818f11b6009455f870d23f229845318c23169e25e44aa89b70102005c0118a910a362a0c08d8a95058a127c29281e303ca2a642008aa08a4b4abc546840719ee2a64550803d0166005208dc4df03be046a28dc555059201aa08dcc8f00a611dc9578a990a4a2a32040ca111ade236c0c783890be216dc2c384df008a085407790910a9a15542e28a9115061a1c015805301022a54162849f0442046c0e292af1519020626f81df08ee4abc54c8a8d057e046c24f402591b6063c1c484f9101617c42db858709be157c5b6852f002e148c28d85410b4216940128a950e2a00648fc8a83184631544db8a99056e442c24f8ac307d610043ae808123722a82012c7a309be08140ef86db0ea21d743b08ac3153210240128a83057a1482012c01700c24abc0128a8d125218bc4f085590e9d14be46d818f0712202c2f885b70b0e137c2c0852f152a1c548fc8a6114c6308c5a78d6f142201144db80ef0b8a1a1c2998a830a6b0b0c422453396da157c3d1818f09f2018401585790ab215044ef8c5513f22a6415b910b093e101c31a452f96da063c26f85b703be13c401885a70b4a005436d875d0ec22b0c54c84090a5e2a345f882bd0a6315f424f452f831e18bc09089cf12a2171448d452d8ca216d2295c169259d14a61618b011af9149e59081208a4b0afc203849e8a47157c5b685148a43358c12b45178bee063c498893706662d64078859721e914060ef916489ef3eb4506859b14a113ce405871516cd10967ce842489e31d0c018913089bb032c5e944db805e144a1d0c8ff0741136659d91f480931f9c02444d3836a492a268c6c30b79028e0d380a3182d133e3918b5a895b1c7c48a44ab8b2a3d62254c0c70336462224dc19d018e2f12220c1df005a11021f4c73d07d1125e3f78d44891f076c6a244599032496a222c1b3004e042a221c8ef0989110639e9246887f18343a588548877330473644258c0603c47f3894b0b2a28d2210ccc10c1a214a20ec429015a0cc220cc2ed07b1105e6a38f9f0a06355c65e441392022f5c427440fa11e283a1ffd21d01dd0fd605983f487f70bb40148afc87ef2f648d843f58856469a1f4c2f107b10f6e3bd87b08527186414943d983be3932186c60b061a199423443c79ff239ba1e1c609178e45f47af8ac3103622e456243c19b1627aa1dec37520090e865eb881f1cdd0d5e3888abd0e3a30b21aac5fb1fbe143455e871b18590cde15782bb153a2a6419ac47122d50c9e69f821e864b22dc5624323951a0c6e3178ac2862b2b1445d8ac286270ddc6f64307a3d21ada181c5f1017a0ddc5328dec860323d484242fb81762a4217cc18715190a5630e902080b715ec02d428f916a1fac46288d1158a2b0c40e842b109e214436885a706610a1e23684c084e31864660885684df0aa454c4269817a2a9212ec81d158908de46e80368463235c2fa88408453235c2fa8ca68437071c82542179b1a20f210acedd01e2180c56c42118f9e49fa107c5f51b8508263fc8ed883ab1c847ab41c1909616d20aec029255d056e325813a82b3031c721413985c60562098c433027904be38d850c821b237446988c715722b0c562860922f503e646a862b182a127a07bcb3b01d5038e305857b036a402a070c209092d03762ca86e081030ef43f8858521da02cc87f8b6d00c718942da405f80161b6a02dc1b5185e1aa2026c8dd1975012647a8856807f2f5c01f40458bd635bc50880368087283461186b6807f1f9c8eb4037831e1a2c2e280ee806b) (ReplayFast.packedGroup 6 0x25e466d823504421dec0e287ab0ea21b6a11cc4e50e2a16044a3894b1b162c645bd8509065a08e2083cc8700c20114558857109ca2b0438a8389101617c433e85b70b0e1604359810703760a3e45a883f14c2362c5bd85090473156c26689c113bd06ee1c485f10d4e1a7c0d781a30c722a345488ac30176233c6ce9242820f321c0228ab109ca1abc2db84f515821c54102880b0b0e137c3d182c511b20cb4031874d14c22a744bc8cdb046a08843bd879b038a1eac3a886db0b561fc4483869e813f2ab401285b70b0e137c5db87eb066e2a340c0809f0a6607048fe8a9525a6005c00182c300ca16d449786290c722c84561840b0241027e02285b70b0e1abc27a8ab10bde13942918a950376027c011801b15222a0c335828e813f16dc2c384df0fd614045e381df176e0cdc54686af020e215c229885311d21ddc419809f06f608e4550409f976e16dc2c387eb178e137c19b8a8d020e214c4018857157e027c1a982c9051e2a0a083c18106c60ea45508403020d148e02284e50bde16dc2c384df176e1fac19b8a8d03020e1400f87170ae2148c55f8563010223fc8098a990d3e0adc20380870c5204845508953072625e45228aa48a47007c1c28181176e0b1404f85230a9a159477792d2813f060445a88f51586322c2058629020e027c5504571803e0e1427285ef0cd20d4c4088ac48a471a7c85286291586234c64543538caa19ac5b18a90866f02bc8a742338ac6137c057863b0b6a1a7c36991728377161c3f58bd7176e23fc426901309be02042b186af066e06ec2d6863b009e2f5c2c384df0d5e077c1ce8015106608cc89041bb8b6a1a7c6b080af0cd606ea19bc39d05e24484419428f89be1fac28083370a920a3a19bcc8708ee1ddc47a90a4865b202c857426598a213c211cc0b323720cb4132835304710a3e0148c8709be1fac2808bc703be1abc11a854b21c60b8c03c90b50eed08d6643823484d3015423b423580aa152a012c02517fd08561778bd903be1abc01483e9042a08ec1ca8793040508561778bd903be1abc0148def07d208ec8918395097200e4101408980ae308203ec8c51dcd00960128ab880c70abc843403985b6386a012c0250b6e161c26f80391582018c541807d06c60e2c1c18a951542077c2c1407d808a202c2f585b70b0e137c03e8a9503be022455f8bd922920bbc56188cd046a20fc10a8a59002e006c1208ab1072a157c2918aa52536138c05e8a7d158908d68a48ac3119a0bbc5ec81df008a17ac38986e3156200c42af8dc104824a6c5508395158a1f4c55286e1017a29f452c4215831a202c2f5811b107e2ac453180311ade0904077839504d102260c68045101617ac26f85b70aaa235c3868c39107e15c449b894b14c6005c00d806b14222ac415082c10d161d0c2788a990b8a37042d390ab01d62a8404b8a8c80fb063440585eb00321c5403e8abf011223344608ac3158a1e3c08d857d1561046e27285511721022603e8abf003206342f5883f0ae229842a68551169e2ac40328b6d05720ab454c9291153901f600c818d0aaa235c163904080c700e456085b70b0e137c08d8a9503be057403e8363070610640318aa080fb16dc2c384df02362a540ef815d151a060c0148089157e036403e8a90811316dc2c384df02362a540ef815d151a060c01482ed008a00e4560880b0bd6235c386883f14c6284410a80231522014c0d09109011215342b080090d1a1894314862f0b6a1fc456142158bd620fc5318d6f212215c4548854d2211046e01c8ac10716046c55f82f31bde4424548817700f9046e022803915821c541c5880b0bd6235c41f8a611966046c011801f15222ac464791091aee0a8454e877f0469046e01c8ac10bd6011438a838b1016235c41f8a63142235bc53089790b6e161c8488a9102362a340c1821501de025c05e85c515422a946ec838d03ca0fd4561411b8342014c0308bf1066e15342a7808b00562ac201cc0450bd616dc2c384df0fd60a3c541818d00720ebc0ef85331562139400d85511722019c38786df0dca24b455f8c83120202043a382ef1cf62a6408d81f5153a0a9c13e4039950616dc2c387eb09be2a542cc836306fe2a8405981e506620fd48f18429009e194400a89af176a00e22ccc019031a1fac02285eb09be166455f890101022a6415c806512620ccc07780bd0b922a941cc82711562154438b8eee8b3300640c687eb0bd6155438882c7207e41047818ab1116a02f4138839915490a3e147856b15290a3e2db858703822ac43f580450bd6007c2d88abf0a9e16645bd836306fe0dcc5858aa1154a290405981e507ea478c1478ac315320aec3ab87ae8b6301142db858703822ac438b84e517ae0bcc6f78f0d22124a6c3c98a91158a2a7405d81ed13ed166602285b70b0e07045588717003e17ac2a78b7b1b1627744a38a0f12f642445488337151a060c0778edd017a171404b8aa502822a841cc828e866f06840298061015e2fc43238ac311a23ec454e82db08e235dc29d8539053a425c0f492b1066e087a2c1c7f70166317419883f50852013c32880150b6a00c4312406399fa1b3405983f500c515f65b6855f16a515ce029808a8ae317ac82440638ca2018a2b7c78f16a515b66f791088ad70ebc0ef8bc705da393208dc6af040620cc3c9929b0a72))) (q (q (ReplayFast.packedGroup 6 0x9c1028a2704321dec3be877f038a2b1454e92af091219d42cc81648a7f066c02985870152137c2808a99004e08143578c7d191e4b446a484530a2602dc06282f5151a150429f8aa5080e16640f7829b158915161c391f916d62cd218fcc2f0ac606dc482831f0a8a448a1a8c56323dd07760ee8351091d17360238cb88b8b10a48dc4501804e09c214acbd70fd6137c0ef802d0766140493d87bb052916fe2b18c2f0b0e137c054802d03b2088c02790270c7606ac1cd86a1020619ac069452d97ae042c52581a70ca1054e6f7805505be1e4c2a58d592246054c14e405f8d5e161c26f857509ea18743f58c8709a6017c1cf826517ae23fc419884c87c34b3c369875d01fe14b218cc0270d5e077c5ec82f1073608ec6bf82028537112c18c42278f36015c24481631166218c1f0829f044e0a6a2ddc5ed1fe916e62c380a9004e2f040da84d3190e30bc26f8d610b621a9c2d585470cd6022c069800b07363f621eac2390a7608e429e89030cd220740698efb08ea0f52291d1b9084e148a2d8cc2f005e1574673853f0d4d16b626f87f123a51666062848902c620c4100811111660f8414f405f8b0e137c054802704e22f040da84d3190e30bc3f591d5073e1ddc069866b00a61a9c045884900bd099e01682668b0711c485343d18072015429d85391b6a034c2388163097a0a6c1e881108a47137c1d187f703ca0fd489b42678fd6137c0ef82230a461404133927a8afb1fac30e85b48aeb00bc8fe44f198fa13c2229c4df0152009c138803b0446114a291c0a909be1fac30e8bc70a020ecc2da829511021dda229c027034e00ec0458c1d00aa0bd2147c1df24f509c60f18c7e84cb23b4334878f00c61a9c03c854a804b00945ff4233920a06e41798d590a92448a0e0c0570d21018e476927c808b18e4471869e804b00942db858700c6011414781c1152a408c1328ac1156217c4405871309ca08cc9698271157e24148a482ef1fc247bc3b08ac32536448c54e8a99158a1dec15388b718ca2a941ca83f703d2286a138c01b0aa62e44777817f05822a3454c80af0c764732119c0450b6e099455884e50b0e408c560880b0be206e41a9821505da08e454e8abf22122b143bf8a91117e02ec32e846113e9070602285b70b0e1abc2298ab118a207049698271158217c44058523157e3d1c8f784e3153a07b438a82328a470e2c2f88019058e148c11c8ac51e9629845a7806502e605fc2b8ca9122e22a32291c169034a01946a78a9084670e2c00c8c510a462afc4828b6d0aea08cc54c8a8d057205fc803821e8a470b1c10f8cd512f625f46a58b1900d21e9c41f427188a62ac40e092d3003231442db858709be240c3f58cc123fa09c467c896700060d8c5468aa10b6a05fc04b862918823b720e0cc51008a16dc2c384df037207041a985771a9208e45608a9d09c60bcc56285f110160e2c38a81ed157e1df445f8a2688a701142db85870bde139400f871708a64b4c2918ac110160e2c2928abf0a6747bc54e81ed055a1c5c9308cd512f61e0c6a58ac500ca05a411c45258aa60b1c7774523803e137c5db89030fd60cdc546817f1722154c55f8bd70102259c54c8aa10572071c4b844538e2e13940dc835304722a7456281ed0f0620444df8995050609f423082a122122a42147c5b70a9a15742b285630a722ac49698abf0bde139400d870f17223bbc0b48173058e0ad45488a95051e2a721a9c1b900710bee17d9224865b340403342fb8b4239da147c2d50a7a14ec2389097053a07d406842399a121684083c8f12205027e05991e3009e0052031c0250b6e161c26f8aad013e011456085f10712018c54a81df04ca2ac438981070046006c5488a8300a6068c643815d08ee35645468a9905420bc40c08407157e2364622832c820f01142db826515621c4c27281df0712202c2f8858709be041c969818b172215342a98abf17b206ec0328931184620f441f87cd119e1b6c3ae8ac283772f6415e82b115324a2c54e41078be201142db826515621394405838906a61c4c35784f503be19f42c384df0b021acc0308c87005205745468181020e16842d38015007a2a6420381bb0d4a22d441f8a611846362c4db85090a16127c26682bf138627842ad41bb8be2202c1c4835303460bec0388a911296152c5b18b190cba0cb4562878f157d041e0c083890be206ec45a883f14c635bc4aa82fb0a4a1a84314812080c72b041c485b70b0e018c00b80230032007c5488a83156219ac0d18c8718a2339c6a48bc30d4e0a8431486390c7622d45618a8d0302322a031c04515821c541c4880b0be216dc2c384df00c6314408392d303160b0c03289310666308c76e883d107e02543e688cf0b6a18e456141078aba314402287150712202c2f885b70b0e137c2bb802b0a7e34340dd8b6d0da222d455f92af107e0b145468a63184606044aa89b70a4a127a031c04515821c541c4880b0be216dc35784f51562139403192d303160b0c032894f126215341998b29184635f4914883f01762a744618a9101122b12031c045156215c42728ac10e2a0e2440585f10cfa16dc2c385810d66018464381070b42169411c806305f60a3c35242fb82d2068c17d80ee80c7011455884e50d5e16dc27a8ac10e2a0814405858709be1e8c16288d9065a018c3a68a61153a) (ReplayFast.packedGroup 6 0x3c8455885ed0e2a202c01381b305e637bc06c831f00724a6c5488ab9153a2b1401181ed11823462027c04d0b6e161c26f802501522afc388804f25a6017c56087eb0c3a15d41d88ab109ca154c00e80690a4a24dc2f38c67157216b40db8903246a0cdc561811907aa2b143be88b90f61017e0278205009a16dc2c384df004a20d402f836307020204550405f9016013c9698abf0e2201342db8587004a027c0a98ab100be2ae42aa88d70bd2317c03441538e22166202fc1b70e2200bc02f90c903de0e5c552409f9016013c9698abf0e2201342db858709be00940548017004600745488ab1033a31f489892d104f21b440628aa1002a2a940f7805f1572155446b85e9107e2e145308a99169e011c17c806a80bf31f413c8aa10b5a339c2d88ac309c622d447887d3158a20e43be92d714c1013e55f8205009a16dc2c38025015204b40278ac11572054c5488023013e0d8c1c0844500be2a8204fc04d004a16dc2c3812d158217a446b880b0152137c2808a990e2220fc04f8a611562362c2a78b7a82a7013401285b70b0e04b456081b3004e02a40a9836306ea04040628aa482a716dc012804d009e2ae42c3812d158217a455f88d7101602a426f850115321c44357883f14c2336c04f8ab109ca153c6188540813f06cc0138c7d191e09e401c8aa1153a071c4b640818fee079429185c5013e00bc3a6405f8a46186c3a6404f8b0e02a426f8501025a009c2d68c8709a62f043bb839701a616e425b9108809b1abc55e8025009a3c842db858709be02a4556804f05422ac402f8a9503be00b45ec829504822b041b1880b0e2617b404092d30b7e06ec15e8ab90a9a2a640c888db170242ac2ac8a63151a1fc45088ac30c5e32ea040c02d03be2f6411d86af04820e6c101879309be02a46f7815d063201541f0928280bf0adc1618206809f009479085b70b0e137c0548ab100be2a540168223052a2b0440587130bda020496985bf157215440c888db037e01ac0118931126e2a446118c3916de0d8c5528e59234a013a040c0251e422ac42db8587052a2b042f681df09be02a41f4850102ba0d8c18c8a99151a2ae4203818911b631145c0405f804a3c8455885b70b0e1c5c0a98ac10fd6017c969801d037e2ae48808363010106fe2f381910235020626f87eb01022a642d6910115860eac20480871541017e2c384df0fd6020454c80a90afa18747908ab10e2e009c02f84530a5a2a441b183ab0046094a0a9c0251e422ac438b84e50b6e161c40583870bda054c969801d1dde15342a88ab9185e16b456188cf1a3220fc0df81ed14c21fdc3668a9d12f22a843c9821b251a2a620a9c0251e422ac42f6838710161c5c35785b709ea089c548802304ca2ae446d8d1903d207b40a98a9c84cb37bc01280271e422ac42f6838709ca1abc2db84f50b0e02a461785ad1782099456180b7158a233c32e84f2844f00942db85870152137c2808a991bde009c1c3880b1e422ac438b86af09ea014c0cd808b259e00ec16f8a8d153a101c0f68545157230bc2d68bc104ca2b0c05b80c5158a233c14d8aa4809b1abc55e85b70b0e137c01280a9155a2afc02682bf0592081e9698501153101360268abf155a16dc2c384df004a02a454a802d0446099c2788ac115621c3446c84e50bda081c96985531dde008c548822706c60dc41be91a9154a2a8455c91a523722a3402783eb0e9e10d418d42278b6e00942788ab10aa62b042f688d90e1a202c016858701521abc41f8a4314c22b145a78cdb0cea01ac3d8816903221dfc86e8ab9153a20c42d682272351081e2db8025152a13c455885ed09ca236438681df0b0e137c054850102ba2a64546840706ae081c1b1837109a62a9455c854f1a4a1df43bf8ac5153a015489942078bda1394386880b0b6e161c0128ff5107e153c10343578b6e161c26f8a9503be057454680250152140454c840700c213c455885ed0e1a202c01680d50b021acc01180211522249c0cd89c121ba13345528371243e31d4103ca6115722c6c2d6853f04ad013655f8aad058a2ab42db858709be00940548abf06ae081c969804d15821fac30e85750afa2ac431484e5003a14942f38ab90b5a0cdc5618a8d0816220a026c35710160e1c026850f1562166627285ed0a49143e46c85b70b0e137c01280a9005e31f489886cd0b6a06fc3148ab90aaa17a47e9404d91b20e1c1ab85b70b0e137c01280a9002e00745588c7d22621b342da8629037e2ae42aa819123f2143c02641bf8152137c2da86290b5a0cdc56181bf1519081e55f8357155a16dc2c384df004a02a42808a99040e2b042ba857d00be2ac43148ab90a9e179c2298a91004605f45bd8b0d0099114e30e80270152066c77080ab021603145508363154a10040e381ef1f5d081e01285b70b0e02a426f850115322afc1ab8aad106a202c1c388d9040e114c55884e50bda16ec68c883f0a9e1bac5308ab919b616b43d5853f8eae2b0a229c5870152137c2808a99004e31f48988c8f0a7e1b342298a910b6a2a340b78629080e3222103cabf155a23641c3880b106a00942db85870152137c2808a9906ae08143578023152214fc3a68ab109ca17b441f8a611636336c2a086eb040e1ec43d582510a9a1d443ab84070802114c56e90ed154115061ab883f14c225e40cd8053106a)) (q (ReplayFast.packedGroup 6 0xa262b2866302d206040ba8a8d152219040298eb70d42356447185d50ba205942a582890f3d13f62b28663176e23d490386a70d3e2a340b486290132310431a4327804a161c28f85771562159433186af157a2a5455f8711156a009c61781b5244e0c9c35088f511c62b043a68ac50bf216643be88050b5a3d2c5528a6103de1bcc27e8d188dc70ebc40d873881f3102407c46df85ba2fd236dc5b1043d1b661c2851722e9190e20080f885171abc063828b01fe064c2f1882d114645a40b3428b818e1abc51d8165256611f414589090c86044236bc60b036e35d236ac5f31a8e2762298c4070a611b3e651886c8d9322c4454848110c51aee2b182f10346388235ac0cb0bc51ab62b281a300a6022c35386a100761aa647a86528d33157443c4697836a0b5c76982028d23135c2748031149d1a3e2fd8d6f13ba3fa407840fb8762184435780fa878f43cc00183c68d03060c31690928cff13a40188ce68ce713a42af85be8c3f17f430f89471296362c339461f8bfa03c47da859b0c3d109646d818f084919ee2748c8f0b7d0a6e38a829a8cef17e44bd897d13ba19ce58c91e50a110c6618c83e88cdb0b1473546018cc6158c3004621874a1882330c1ed24c10136274804c8ca3135c01591fc8c0324145eb8bb70c021a9a327c90117ae1fb44b385d30825193602b8eac8c933ab42a48a2a8c8b10dc6404643808e10e43b5463f88da032c0d284bd02c2105421481108c7b233442046038fa23d3a06fc2f301be2f5c48086028c6f00ec0d781f28c6b06047b246338cc62edc47f916d0c5f1a7c9038652883b079420e462183ca1fb420e461b83063d9230cc671212d183621b80ad1901181601482e308ee015487145ff8cc62edc2b285fe8c071ce43698f968c0345dc52584b522d914be0148bc703be1abc1d48e4f142a14ba2ffc90303721a9a2efc4752405175e47592028b9b0bb40148c1c8b8b2184853426d8d961b3413645bf89ae00c466b45bb8bfa25ec4be8d6f163203c4077859d016e3a7441e45b98bfa087c68c897b12fa200c6b78b190bc61b8405b859d01d916d6357860709d23d1a2d8c97b12fa35bc58c8fb48b5b1c343be8bed1e9515de30384d709d215da12ec2df04b9136e30784d709d2136a2ccc60b019238fc08189070022003c440887f0db516060cf83528afb0b7c67045798c222f5c480921a8aeb031c0c9918889770ec40d98def05e6009c25d90e08adf06dc94c45458a8a15662b188ff241915162b186630356194c759454191fe489a29fc6110fda029c1d5915f10a514ce3b082eb007a32b2296c0270d5e077c1788bd9251e0fa2291c2df00aa4b3a14ec2cf0539143e01e926481f7077c01680fa8a0300b430784d722c513d61cb8a2c89e7239488c43c792060f1a278c7f31c9113961cb80c9231112ee0048c1681f72f1c14784bb01f50f1e1d88611078e178491a44df804e13360d982ed075a305c0048c1c891f135c2ba4483804e183c26b84e9191e144a229c1b3004e0f8e1d191be87c3182c274802f0aba318a1eac16508fa04421e9c047087204f21e8c2d1241d0d5e0538f54820b18441cf80c902090d4e2418dac866f029c22a4327804e177c2a1831f82060024045431b81364a7203bce5500ed0be63748326853734643738326852b06243464025804a3572133cc2f22e109963028ff484a7078c21680472289089e5eb856e84471e4c2af8b6d2519086e0ca8164840f00ac647808c83bb19a42ae8c51008906fe64380290372385c0e7415d808e36120a9c79b23d5030e05781ad0185046e643835280bf0b9c89d404f99d61eca012c0250a3d013601584d70af100963578abd009a009402f8441152a0094026804f0542017c18f8f210b6e161c79a84df01522b045588ab90e2a17b404f92d30572007408d8a99030e078c3b080d98b9a2a3204fc1b31bde140401c808195320a8c54e405f809e0a8402685b70b0e137c01280a90d5e2afc02f8a95075a3e6c0ef802d04ce13c4797824115722b0427a8ab103d21c2c36688d70bd2202c272808125a615fc16082b515322a748558c5d1b6a2a345508aa5030e0dac3268a270caa19643bd854b00ae2a42040c02d03be0eb4150858709be02a40d9850102ba040454c82a907a22a7202fc04f0b6e161c26f802501520b1c15d8206809f1abc55e804d004a013c02f84411529017e027804d0b6e161c01280a901aa160435986af157e2a541d68f9b005a099c2788ab9158213d455888d70bd2153c405870d09ca017c04092d31dde008c548819d21ba042c55285a506d6123c55040818e1a00b40ef83ad03660c3c17681010d9a3cbc0f481dd17ee2a843bf836b153a36d4552405f8e1a2ac42a788d718ea3fd441f84cd004629844e38a9119b624ac3d880210efa1dfc0308ac5153a15fc044404f809a16dc2c380250152013c79a8f2115822ac4405871509ca17b402f836307020dd45508aa50fee079472485c515862a3404092d3003a3bbc2a68551157230bc0db83e32312195433580b71e7e2a42040c04d004a16dc2c38f3515823c8455885ed0152009c1798def09a6303c06c929b157202dc5488ac50c5e05c41e9405f809a00942db8587009e3cd45608f21156217b427287151016017c969801d1dde15342a885331571017e02680250b6e161c0278f351582) (q (ReplayFast.packedGroup 6 0x2af41328bff02ee098c14d8ac1153a240412e42658a3e37bc17991091522008c0d984bb0a462b0411bc1c71539038e01285870a3e00e40268ab11bde2a543578abd156a038c5ff8385003e17ec1318ac117ae099455c818f05362a743c982df051231543e2800d001608da14dc01f0e2e07b4914897b12e61a3c6418fa68513009428f8ab51bde0e142c3804d1562007c2fd826515722f5c3c982df0afa31543e28005000e08de54c86d3046d099655a85870cc62edc47f84fd0c5d098e2fd801f0e2e147c0e38a9d0a4605a42cc41c78e2e071a071c02701c60de41b6838715422a9419b8ac081c71c5c6f7851f011e2a4401182631572150456085f901c5098e0be81671f562a720b3c0271bde147c291857d034e00f45468a99080e18b464441278daa351c25540e38a3e06d40718523158a2a7440281ed1a31023e013819b00a648e46ac808b15720bac01d8a99151a101c3168189191100e654a8025156a161c55f808f00724b4c093836302ce2ffc1c5837f06e62b045508aa50fda18844118ffd151a108455c8ab1043715446b24167824e0d8c3578abd0a3e009455a858704362b0424781668437049c1b186af157a1c440128ab50b0e0dd41c08aa5154203240f280a70dae13c47178ab915862ac42a885f30fa20074292806903ff1bb452e8930824f1abc55e87110a3e009455a8587024e2ffc00c81ff1582086c55885fb0aa6149437882f88437147c0128ab50b0e1a6443c8ab90a9a06342fb89f30b2e371a0ffc0190e2217f41318ab903fe2ac42a9821b0a49098e2fe818d0aaa47fc6e341ff89d217f400c866318a216e437781ef03da20fc5528a9d14c22d3c03281730c9a2a42093c6af157a147c0128ab50b0e049c560848f0762059e1e3849b15622ae4548801d0aa617cc0bd804a824f1abc55e8025156a049c558801d0aa617e410d8ff4824f1abc55e87110a3e009455a85870c1e135c274802f07c2482c26d8ab90da21b342a6918b1f622a8454e87d9229a08c45488a6100462d3c0344039957e147c0128ab50b0e00e407e8bff07160dfc5608aa10bfe19443108ab91562049c54640fd804e114c550836707022a9418b8ac080731abc55e8abf0e22147c0128ab50b0e059c5ff81ff157217dc01c8ac10ca22ac400f854f1f6203f454e8ac50cde206c4758152807300943578abd156a147c2c38abf02ce2ffc38881ff157217dc01c8ab1003e153c132821b8de20a6a01cc0250d5e2af455a851f0b0e2afc0b38bff0e2207fc55c85f709ae13a4647802b0a2617542e7821b1522008c0bb86db0dde07b441f8a9d14c600e46b781ad0c362a3210dc1a100a635dc745879f0a9507fe3578abd004a2ad42c3851f0aee046c2ff8ab1153a2b0400f85fb038f07b49148d190dda19da0b3c711004e06cc229850f15422a640e3896d153a453416d8a91183a008c01d80f9810e1034546408f8d5e2af454a8abf0e22147c0128ab50b0e2ab404780f9070a0de41b6838717fe2a845528ac1014e123c0828455156205a400b855300de49c449b858d18ce49bc29240f98d5e2af4388851f004a2ad42c380f91562135c0b38bff108a00640c58931126e0ccc5948c2318ce3ed43368ac10a9a33045d941678a3e009455a858707c2123c26d8ab9158215340c88d1281f31c4400e855300d224c449b8b2918ce19b2047caad152a00942c392d3011e0e141bc836d070e2ffc5508aa51582009c19b408f8d5e2af428f8025156a4b4c5568abf152a07fc56180f917fe023c55c862b0bee063c0b38ac10ca22ac400f854f09ee43d2047c6af157a147c0128ab525a61c442c386630aee1594558801f011e2b045db82630d4e23a4562877d04362a740f689172451086e2b280550435098e0b481af151a18c4645421b8d4e356447482d1158a2a643be87570812098a047c5fb003e4b4c2b287110fa2180c9088a61151a25e466d8bf1035e48a410f8a9d0dd601543d5808f0eae05661688a9881f32b0c3578abd0a3e009455a92d30e22161c2418ab104362ae431585f30a9e3ec454e8055064e2b046f98159191603e45468a99034e0f4210dd2d3004e198c2b28c2f036a1a843298bf11c86022c06480c700aa2a945488a9d03de008c914877f122d07fe55686af157a2a5455f87110a3e009455a858705122ae41ea8bff0bee063c0b38ac10ca22ac42a7801f1f6203f454e8ac50cde206c46f879b1162403421e8aa5093a2cf452241678d5e2af454a8711004a2ad40b38ab10a9e007c2124167831e009455a85f70d5e2af454a87110a3e161c2748c8f0056318c2ea85d30b9e059c54880230db61bbc0f68b81153a298c02a89610a963dc43cd8ac482cf17dc55e8a950e22014c2a5821b1e962e048c98ac5101a2a843cd8aa503fe121c1b0816502ce0c1490a421b831e298c6118955136e31dc8608a8d087a086a1eac6af157a1c4428f8025156a161c2418ab10be6153c7d88a9d00aa0c9c5608df30fca05641ea8a91004603f4562866f1036237c3cd88a911623d3442c8861087a2a84554849d07da3b6a1eac055018e066c33892411c860f520acc18902fa2a340ac8a90864f153c2f98c750b5a351c562816902fa19bc54880c71c890a2655686af157a2a5455f87110a3e009455a85870aee2ac41938bff003e17ec27e8ac10512166636d86f10c3d) (ReplayFast.packedGroup 6 0xa455880df15822f1c2b58aad01c62ae40c780fd157e0fa46f782f10a660ea48b690e315322a845618b49080218ac3ef8751168503f60c78bc725a600a4387854f1aca2a345f880fd152206544918a9d0efe30140f481f1047a0e7455240fd978e17ec01480fd153a0b5c0e3c24f1c9e2a94550809b1bb903f6011870f0efe35443788d2481c71abc28f8025156a4b4c01c80df158215ac5568bc700962ffc2c3867b156217ec01481df0cc615945db86ad0c0a023c2978a9115322a84011809b0802369a06fc51f004a161c01c86af157a2ad4969867b1562012c5ff80df155a085455f80e31572153c07e8d6502d204965468bf10b99038e17687130bf600a428f811b0aca2a7449e910900762a44546802302d63d9430f8947196609da06fc51f004a161c01c86af157a2ad4969867b156200a40258bff03be038c55c818f01fa2afc5ec8def05e214cc11d8a9903d2037c5468bf103e615f40ca8a9d1aa22a4207ec7130a9e351c63a40e38e2617ec96980290aca023c0718a910046187c37886ed1aa220fc54e8a6300aa0b5c6b7808d0c6a03ee01d8a8c81c71594014805303462cfc0458a9900762a3406fc099080e331a047d2d302d206040ba8a8d15222fc42b9404b8072077c3578abd0a3e009455a8587005a1404558808f06c6037c969804b158237cc5e380fb0a7e08f45568aa103d20d94552882308aa07d47698fbd012a028454e81690fca2a3456184030c6204944418953157e32cc8fb91f31589012e3578abd0a3e009455a80df25a6023c1b1858700721404558802d03be17e40718abf17b2110411e8241155a0b641be8203154203241ab8ec502d230bc55c8551009601ac011893715222d640c9868d0c5a2a32071c5f90e260d8c2a980e3155a03f455c812300d6012c49b802318ce2a443d8914d02cf1dfc54e412382d2061c6048c1681fb06dc27a835719c5038e2a985f90e260dc41be8aa5154203241ab8ec502d230bc0358ab9126224dc5858c6716b21ec45f9909281bf023c1b180250b0e147c01c8501156200b40ef86af157a0fa455f870f01462b046f98bc724f608f416b81e90d2e2a7455c877f0a9e3012051c0250b0e147c01684cd155a0d8c1f48abf0a022ac43578abd156a0dc41be85f9154a2a8406480a706ae028c88a816903362a3455c8a910c5a153c0118fad0e9e132420382711531023e01285870a3e00e42808ab1005a2ad406f8abf17b21104556808f25a6038c5608df307663f5c07e81c70a7e292c54c8ab915422b0c2a881910c85038e3578abd0a3e009455a808f25a600e406f8abf08822ab42c38501156200b406e8ab90ac630bc07181d915222a6401181790a6201945468b4f035626e47698935154903762fc87130aa206446a3806b1f3e24c43468c2301b9023e01c80df157e1104556851f004a2ad42c38def063214b40478ab902ce05f454840df804a161c28f80390a022ac401681df0d5e2af455a870f01be2b046f98bc7076603ec93d853f047a2ab455081e525a6154c11b8a91004601a4498893724e22c2c633858d024508de1d98df3018e038c2ba8b1315722a3404a8c3a83cb07a425482d70d2e2a4454e8ab902fa354206fc70f0bf2037c96985531136320c0ff802303ca2a4455680c7033a45341d68bd1153a305c617827701422ae45468187082d07fe2a9870f00d23fd449886ed16e907962a985f90e1e008c54880e3157231d40c884fb082d038e0638c2f033e040c1ab809501422a841308a8c81bf17e42668aad01be2a4401180e31572153c0be812681c7037c54884cd155a198c2b28c2f036a1a847698357154a2a8422487d901c2100c2028a8d0c822b0a06fc4cd155a031c0cd867100a60d5c59f816515422a6421e87d90802038201cc0250b0e2a5401c80e306c6037c5ff838507160dfc5568ac10c9e2a8206fc0e306c61abc55e851f004a2ad406f92d300722a542c38f21156200740f28ac11be62f5c5258ac30a8a2ae42a885f30c56012c121817b151a15d454841e5952a1abc55e851f004a2ad406f92d300723c84558801d0e2e038c2c38387070217e45568aa10ade079405384f115722b0c2a887d100d207fc77740e38d5e2af428f8025156a037c9698039152a161c0718bff0032098c556823715821d143008ab1157217ec0c681ee846f147c0128587156a1abc55e8a950072037c96980e317fe098c55680190bfa09940c68ab90b6a0d4411b8ab084cb1c542fe801900ca1b6c49886ef16e9098e00c8845031624c41998b0b1652308c1318ac10e8a2ac438b85fb1fda497a131c7151f69038e3578abd0a3e009455a80df25a600e454a85871e422ac438b801d01c62ab42b78ab90aa217cc0348eef12621bc4594925e81c700743578abd156a038c56081c701fa2ae40c881ef8aa2012a07ecbd71be6198c2a285630ab23acc5258169035618a407e41c797ae2ad46f9858b0be62ae42a28559149605a40d580fd87562a3455084031911038e00e87170bf2071c54e80fd126201940c88ab9185e038a07ec7171652308c4ac925e81c7158c331816902f2402c5488ac5018e16044028aa503de346206fc039152a147c01285871bde038c556826306c603f406f8bff07162b02131c025156a161c28f8039009a2ac46f780e3155a08cc55c85f305e644245488a950d5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa84387854f1aca2a345f88c1d035a06545568a910566008c54e80a315820e2421240a380522f1c0e3409f804a2ad40408bff0a3e161c0258a9525a619ec55885fb0052023c01c856501262afc5ec83e9042a1aec31b853306c62ab45488a8d1532008c04c84071fe23d92049c51f0aca00a40498aad023606e454e850f04dd024e15982bf153a09a454c40818d5e2af428f8025156a012c54a81df00720a842c3802d0a020a3c5588ac10e26020496980931572154404f8abf17b21104120823b155a0d8c1cd8191057a06ec1018127153214dc29d85390a7a008c3b08a91051645ba04fc6af157a147c0128ab501024b4c2c3804b152a140455880931572154401c82a1005a0a3c560871303be0b2415a82c1155a2a7454c83ad229a36d4120812315222a9413680231542019c1b58d048127147c04092d300962a5401c8093157e11042b181bb1559024e3578abd0a3e009455a808125a6161c0258a950a022ac401c82a1005a0a3c56087130bf2077c16482b505822ab454e8a99075a06dc8a68db5182e0d5c5488aa5012a00240508aa122f236145468a63158605b42088dc8810300942c3851f0d5e2af455a804b152a14045588039054200b41478ac10e2617e40ef84cd01462ab40408ab901262afc5ec83e91bde14b412783a70afa148c5528aa1007605a48bc8a8d14c6255404240938566153c15f8a9d1532015401e8b3f20ae05a45488023024d020601285870a3e012c54a802d099a2ab401c82a11afe0c6454e82b3157d012e01c82a10a3e009455a804b17fe020496982c3058e0ab415c8aad157e2a7454c83510446094c55c8ab104362a32040c0250d5e2af455a804b17fe00e4150851f0b0e027c55c8093155a037455f8def0ada013494d8a9115622b1401181770e2e196c0408ac10716037a040cbd712023e8c12e87610101037e2fb8805107e298c6b78a112006165c34340dd81262ab404f8ab9004a2ad40258bff00720a8428f82bb055e2a6454e81e300be00f402a864b040e3a84558854f1aca2a34866842d00060552049c09f157200943578abd156a012c5ff80390542161c28f848d058a0adc1558385031e024c55f8a99153a005c0028001005637bc3b087930a46015412e828904ea2ac456087170c3e138c2a586710cde06f421c8908813f00e428f8565013e2ab408d8233153a0abc55f409f804a1abc55e8ab500962ffc2c3851f0aee2ac400f87170aca198c01c82a1058a0aac1c28abf153a18cc3c98523158208d40b484e30c3d012e01c82a10a3e009455a858700962ae404f92d305860b1c15682b9155a2afc54e8a991e4245341298ab115222a342f98551003a05ec3168f5c813f0a8428f802701262ab40d9850f183a2a6400680090576027c55f40938916147a025c04b25a60b0c1638aad0ade2afa025c2a1004e15940da8d7f01262a7401e82a3153100e63578abd0a3e009455a85870072077c0258bff01ba0d8c06f80e3157206340f28ab119fa13a42df867300621a442a68abf04822b04035870d071224dc5568c6705aa059c3d840e381ba00940258bff0072161c03d8aad01c62b045e38bb71ffa240c4b38aa501fb0da455040e3807200943578abd156a012c5ff80dd00f62ab406f851f0b0e19fc558801b0bf6198c1b1838306ee1c4c5508aa501c601944968c8301fa2afc17783510ac6018c1fb863f153a2b140f48a9108c209ea07ec065126e319c2a9926f1721038e01286af157a2ad40258bff01ba0ddc5528383154200e403d8aad0a3e161c33f8ab10cc6037c1b1816902fe05cc5468a91083a18fc065864906a61fcc17782e122b62b1454e8ac3157e2a64554855307fa115c42d83c5163a226a03dc0250b0e0dec1b7838915422a9403d8ac081bf03741b180250d5e2af455a804b17fe00e40ef851f0b0e4b4c33d802907d22ac455f870f01be2ae42a78d65151a2fc40718aad035a1732071c36306de0e245528ac1178e08f412781e91a51037e3578abd0a3e009455a808f06c64b4c1f48abf0052077c2b280df155a0bb42b58419023624f47978ac10d9a2a74004803b03d20e0c3bf8a8d04fa2a8404c8993066225541f5811c81bf00942c3837b06de0e245508aa5222e2b02047d2d30a3e05a40478c871572063c0c181251559023e0b492d30052023c55682ed0b9a442401d8a9102d62a3206ec0250d5e2af455a804b17fe00e428f858701be03740718ab903ca2ac434880fd158107962fb81e481fb1abc55e851f004a2ad407e858681bb037455680df004a1abc55e8ab500962ffc01c851f0b0e05a40c6817f02e62ae45468a910cc619fc55885fb003607bc5608bc70c023dec55f881b0bc21c3c2a98ac5212e3bbc3be8a9d0de230120f7c6630d5e2af438981ff157e48dc48282ef06a2158c03185d522462a74562915b0ef6201412c8aa881bb037c01286af157a2ad40258bff0072147c2c3818b01c62ae42fb80dd15821a4455881e5803607ba06ec0df004a1abc55e8ab500962ffc0c580e3157200e428f858701ba2ac407ec4e90b7e19cc2a68abf00d61c3468240e381be00943578abd156a012c5ff80390a3e161c33f8ab10bf6006c03289310666308c078809b0b3a166c55086e11f2a2b042a98bb70fda0ea48098abe81bf00943578abd156a012c5ff803903be147c2c392d30cf6) (ReplayFast.packedGroup 6 0x12c0268abf01462ae404f8aad0d5e2af406c8bff031a00642fb8065125e24c459083331652308c63b831b151a2a843108ac10e2a400c1c58fe281b3147c0128587156a00e4025804d157e028c55c809f155a22d43578abd1e422ac438b801d0be6154477780690de21ba4496893119062ca413e821f153a0d8c16e87930af2448c560853911820dd4562900d1549027e45a86af157a020446a88db1192157c5618ac1158a2ac45eb87e5013e3e945ff40a3809a2afc0258039116a1abc55e851f004a2ad42c385b50ac62ac438b80a3155a0d44300856f153a2b045ff82ad03da17e41c5829b0cc205a40bf897312fa3adc5468c831632190413e8ac30dce1f4493640a3803a1c5c33188b50586027c5ff8c2f241a1a7c0b481ab0c520194546892f12622c845858b290242047c24985911fd5027e161801d0e2e0e14422818b0bf63fba02fc663185e483434f8169035618a40328a8d125e101c293404d807200942c3805f009a2ab404f8ab911ae2344560917d1585027e01285870d5e2af428f8ab50072017c0268aad009622d4331867f07862ac456088cb117e2b0c562809f05420ad41608a9d153211cc0a9842f0bc2174c25f808f06c603745ff409f807200942c386af157a147c55a805f009a2ab41e18ac111962b0c33f8ab10bf21c3c02585530cc6027c54e80a317fe006c0348eef125a320c13b40a3805a30bc1d681b702123b4c89680b7018e2a945468a9108b607c40b68c26813f00e401285870a3e2ad402f804d155a0f0c56088bf158a232c561804b0cfe2ac42a98663116a1e6c0a98a2b0bc2174c552912d151a023c5ff801b06ee05fc58f8068811f00b4693405f809600e445a86af157a147c0128587152a0b1c02f8aad011e2ae446b88d1118a15545608ac3158a1f94337881b0232054c5ff8a9d22ea07b43bf8d16811f1abc55e8a950e22012c163851f004a161c0478a9d03da1dfc13e8993131e352c5948093156213a41f0869919ce2ffc56080170716087a049c2c70aa60074034408f952a017c55686af157a1c4402582c70072147c0128ab50b0e023c5ff801901262b047fe8699154a2ac452285531655024e00c86630e220b1c45a838b119622fc5618ac50f36054c51585dd0ba62a948968a45151a05fc2dd408f952a017c5568039116a00942c3851f0d5e0f1c0db8ac1241a232c45f85370a7614f45618ac51c7e454423982010b89017e3578abd0e22012c1638039116a147c0128ab50b0e236446388dd15822b1455c8bb70d32206c7fd8ab106c6154c00e806912622c2c594821f0de214942c68506809700e445a86af0a3e4b4c0258a9503be00a402f8abf17b208546f782f11d562ab412e875d21c62b0c4678ac080bf1abc55e851f004a2ad4969804b152a00a401c88b50b0e013455682ed0ad613345608bff11ae232c45f808f15722b0c56286630aca41340e7811b037206fc6848a8d0a922a7431485d3013228ac458811f154a10f4590809303e2263413d404d91b22b045e3810c809700e445a851f0096013455f8def04ba2a7415582a3155a43f454c404d809600e428f82c505760abc5568a99153a017c08d8ac311a22ae2025c039116a1abc55e851f00962afc6f7825d153a07b40268ab901022ab4179856d2536448c5488ac50a92196c2958a868103235446d88c915862b041138ac4809b1abc55e851f007222d40258abf1bde097454e81ed004a161c0268ab1156a489c1198bff155a007c1c2829b2452124406d404b807222d43578abd0a3e009455a85870e22012c55c88dd11ae23444628aad15822b0c56286510fca19bc40d8ab102322ffc00f8153153a07b43bf827d1326263c4aa8b2918ee087c546836306fe1074550404b8d5e2af43888039116a147c0128ab50b0e15dc9138ab117fe17ec00f804b155a046c2ff8a9d158207b43bf827d071611fa025c38511b2234c56084fd158500e628f8025156a161c01c804b152a02045ff809f01462ab406c8abf0ce645245588ac30bf6006c0718ab9031a15443158f5c81c7158c48283511fc22a743b080df854e2a6206cc0a3155a027c0128ab501022ffc0258a9503be00e415082b505822a7454c80d9157217dc0c685551aca2a34023815d085a3a84561864b04ea2aa431581550d961a3404a8003015a28341208cf51b6a2a844cf836315822a943ec82ff07f20c7206cc09f00720b0454c82b5153a028c55680250d5e2af455a808117fe147c0258a9503be0a842c386630cfe2ac42fd801b0e1e154c06e836301be019c5c8892f126224dc3748b211616319c1aa87a90b36164c3a8811f01b1037e0b4817f02e62a3419a8a9081bb154c00d85fb01ba019c4988333161603c42cd835481bb154c387801b0bf605a40bf8173151a2a442168471212e130c05b88f1120628145628ac114c63d2a051c09f004a1abc55e8ab501022ffc28f804b152a00e42c382c903162afc33981bb156215342b185fb00362ae40338931126e2c2c5ac8fdf0b2643d204fc0250d5e2af455a808117fe147c0258a9503be00e42c392d3011e19ec0148ab1013e2ae40518abf17b20fa410a8def0a660d8c5568a99054a2a743c9852300aa15f41278b4900762a943a8875d151a06f45618c770132101c316867112ae30442a58a7b087a112c2ee8c9710e5028e2fd92d30052)) (q (ReplayFast.packedGroup 6 0x12ee18b8bff01462afc2548a61141e1f5438c8ab904620d8c2558a8d0c5a12ec0b88a90897717d401286b10a3e13bc84986870a9a153c32a8ab10a9631f437a8bea8957009c05081a7182d12a628f88b511ae489c55c4493804e069c69e40a3941e028c2a6895f004a147c3588bff09de042420b85cf0cc6176c18f81b315722a44562831d1559028e012851f0d6213bc2b384170caa173c33185db17fe390c18f816903662ae409380a311b62b6a051c5f501450c7e013831e89232e4c094445f918217e42658a6114c6362c6b78a1112c249143438147028a274c2cb845f127e400c060448f9eae31b418e448b870e243c420883d03d6230c40b4459918a1e044d144178f16159c2a543ef8e5a1e2c20b43c59806268a192c49d0277116445a8325157e236446986b315821ac440d8bb70cca147c2778795132222c445480b7087a21645488ac310c2044c554813b02850c9622c88b50d660f143588bb70cca1e2439680f5064a147c901834923350f165608459116a1acc46786b10cca226433e86ab0b6e161441287890a3e22c445484ef087a21645488ab515861f5443081131552008c09d8143028e02dc32f85e31cce39944ff85e515622a244e68a230e3e02e4273868f102e3e4209dc95b177226b44d983c5245e0fac1f883ef15422a3454c80470c8202b409d44598916116456088c31589122e55f88c71589120e57888c715d91166239881f176e116445a86b30b0a0e845eb884d09060e4c400851f0ac61e2c3e088870d3d120e45a80f58742207c5db851f0ac613bc35385e301ea0332239c6b30d611166331851e88af159c17987c888ab1cc471a441f92f625f46b78b191dd1059e20f816684671fbc5eb823284c717bc4a38a6101de172c1314441919e1f3c3908b830b7910be05e8f02884b06345ff442198ce029220ec5f72389106640c88e7202a0c9220bc5671e1901261748779216a12d402444118ac62414204c731252910065b6855f0f910ff640f85850c2238ac772885287f310041528df685131f9c47b828887db066c62c426d836209b21f4c8d717da08c21f0ca6119b6029214ec46b053900de2f58036823b188c08e407b919a01ea1eac0190a510f4600e923c825f132c0974201803e08021e3c01d0a490f0e390921886db15ec3cb41338bf604ca1b4c4e921ad0d962aa8fd283ff1c640ff42278bd2089a086c01d02190d5e2aa91408233032c08c435591d6177a1a8c5f70c350cde0c8851a862717c418943358cb6449a16bc0311df904c630b82d6806700cc09842698c2a09a2195c5670af90c9e0168356827300f409c43258e5a1162024c61500910c760be8f70863300a47bc4317804a2aea183c5fb160604ba0efc5f703bd0bfe1be88d90b790be62a98c60816323fc05842e18bf6080428289f11396139a16bc63b0356358202dc8f90c72016a15dc39f20e90a6e47f8615109902c60588e310f910a3e3e9863c851706a4812428987621874842427d90321e5413bc675223109c60f58b84842b185c0db821484df185448183b1036e42142d58d6084db18ec6b042698c7223d46b04265832a3482131c5ed0d6d0986417870884bb23cc3bc425985d61f22129c2eb0eca1f12127c38911b20c1a121c42b11f612fa11bc7230bde350211ac1b1174d08ce1c9902884471fbc30a8222844f23047734223874a086e4819084842b23f431c8d60841f0b943bc41258fd20492101c49d167635aa100c5fb20d907fe3ea823083eb20ac26e41f19d0a4902097c5fb025d07be412923e83db174c384409f8aa613e42c2867d031a235c31380e9106e027c8ce41e5904a39920f1c6632225077e0c1862d1f09055e467815683b3063482041cf8bc239ba098c2ed1b9502c62bd87c0808302c431d81af008204c20e3c55d0a2106fe2d0889683771a9c2d086a482cf0c14195407780ee12fa0aec1a30cce1a9a0aac1b524b9049e344858b0d15049640d88df109d048e40d88eb236d04764818db1036e10bc21686531ac104360c88551070e1cac08641198ce239e2086c8db024d04263c7911a804b0094071c51d0069037646b820e81b705f4345407b8c561f4403d40d9818e178a051c62d0d09027e32a8e9e810b199c0658ffe810305cc077407b8d9e2102031c17f1efd017e0bf8dc51efd01364698181217d012e47591b4807306d486f4025804a147c2c38039116a013455f8085152a012c55682ef22922b0c02f8ab9119a22ec56086e31589017e28f8025010a2a540268abf00962ab48a48ac305de00e42c385630c02018c1928ac08097147c0128587009a2afc3578abd156a021454a867315622f640ef804b007222d402f8ab90be6154404088d511b623240c8853b15862b04562875d14ea47dc3e184c917fe0a8400d8f9480bf147c0128587009a2afc3578abd156a021454a86731562012c2b181bb00be2ffc0c5807b003617ec032893106662c2c61180f1013616742cd8aa1013e2b045db87ed0752404a04fc7131f5220f202fc51f009a2afc0258025010a2a542b181bb007222d42c3802d247207645488a990046017a042c04d157e012c01c88b50a3e009455a858701462ae404f8aad01b20a8415682b9153a2a643c982230ec2094c8918ab10f862a342a6801d04da061c0338aa1125e2c8404240d98a3e00942c38ab50072) (ReplayFast.packedGroup 6 0x1ec55f802900a62a4429e87d50df601e407d8aad09be06e449e8bff001600ec6678a8d154a05ac04c80b901d703ac4a1894b1bf22c6431484bb020e2b1207dc51f004a1ac40048543014e2ae407f807b157e00a418b80531522015454e88d9056611340e88c23136e12740b4816f01f6307203cc3170a3e009435880090a86029c55c80ff1562132c2fc858509c201ec55f87190052014c5488055153a151c29e87d5054201cc1768079045e2ab400a88d9012a07446528c230c5226dc350860b17fe113453f40ff8e6e082a053c0250d6201ec55f83170012147c02a8a9d00a614f42a18549037a0bb455681f303fe03fc530873717d632cc95685d3154a1c240f480a683e70bb4556800900f212fc1be8bff064e2a820dec0250d6201ec55f88d7062e1c6401480090a3e015454e80530faa06f467e8ab101fe153c2658363097e2bf45ff81c503b6075c26f8aad05660df4678875515c506f601286b100f62afc18b80090a3e015454e80530a8615249568aa5037a2ab41b8844703fe03fc611822518fa26dc5ff818f1c3906f618b807b157e1c6401480090a3e014c29e85430faa137c5ff84bf01fe1454264800d183a06b45468099045103fe46b8ab10a9e12a2053c2b31ed101ee01483170012147c02a8a9d0a8e014c29e85430a92009435887d5106a1614178873108aa1f1495688b50ea22a9403d845d1012029c55885f90e3e132c41b8a6114c629646118a21142231244db81c515fa08ec1b181e90e0a0d0405b85e3037a2ae431380ff09be2ab20dec02511f21a6c09c877881ff12341b18899116a147c2c2867d0c4e242407f8253183a00ec54681890c5a126424e8687049a196c56f40a780f6226418b80250d62147c00485490e624ab4552853d05e21f1422a802900a6150c3ea88350416089428a8ab918fa174c006801300222ffc38481f315fa4afc0f484b9077229645568909037a10dc624887d065e0bf419e407b862e0094358851f0012152439892ad154a14f417887c50ea2115445a87a30052015454e854700a6150c3ea86ab106a1614562882503de42cc47688ef03d21fe43bc8ab9155a00f409c81d702d22c4403d871f1562089428a8c7d002206f41dc843307ad01ee1b885f5108229846118cb3136e0dc42fa844709320fac135824905060efc3c28a371426217c03d8ac280432ffc0508027019249ca004c02515760094358851f09de002455f84170b9e0084558872f0449008601286b10a3e13bc0048abf082e17643c58021063e2b140538a9104322a5404682071539086605380210faa086455c85f5004a1ac40048abf1522008c38f851f09de105c32a831f158a23042db848f155a0bcc96781690366117c5ff84bf1081081e01286b10a3e13bc20b85d90caa1e2c178873108ee4b3c3848e5d153205a40f48aad054a2a1a046c7312329002610c8ab9004a1ac428f8021063e2b1405380091b1632cc58d8a910046135c5588207011a2a7423081598f0209fa046c02b09de33342e782250a2633f40068a95011a34cc0ac420780560094358851f09de0a841f48a9d199a173c674820689af153c09443e9855e0aa454a833588ee2a6210cc0250d62147c010831f158a029c27780091966198c20b854b199a2afc3bd8a9d1522118413f82a1056635640dc8aac814f0094358851f00420c7c277800919b632cc33884170a96333455f877b014e2ae40d18d5905420c5c38c82190f5622fc562421985421d545628a9d15320b9c13f844f1559082e3038224814f0c5c01286b10a3e13bc3388417157e235c010854b0dea029c38c820b0a9e2ac401582250a2a31f40068bff011606545338a8c84170094358851f09de19c420b8abf0e321f5446b80210a961dec053800919b6268c3d482a10d7e35640b4819523fe08a45464021804a1ac436e851f0012336c6c58979106a01842db854d0ace15942b08abf157217d446b8abb0faa1c6455881290996140c2738023002e274c548892b014e0cd41f4821914421ecc10582a10042307453380fa84332afc3d286c10eaa2a6401e8b3f183a1d3454a82d104322a740f48781094e2b121f4c7190faa235c1f487a905421d54266ccff183912a6558900500462a4219ac51f0aca2ae4053819b17fe0654546851f0ace2afc2a68681141a07c6611816583fe0c5a004c009014e2984012851f0d6213bc3388417157e05945ff85fd15761f540ff84bb1572159418f8ac482cb0094358851f09de00243388417157e029c53080c709522aec3ea87192541029e1b1851f0ce2029c55681a1097e2ffc06384ab03e1029e28f867106c60e245ff80270956031c92081110336031c1b18c17014e0cd423c8164866b0dc41be8aea8013002425f8335152112fe01286b107120e2c1c18319955a2a5418c8aa0866b0094358851f09de0c5c5308335158a19bc18f84170aca2afc0ff8ab8866b0c5c01180250d62147c27787d5001217f45308a0f128e12ec55f84170cc62ae40bb8f6f066912ee38c88bf108105260ba845102910c7e27787952235028e2fe8a61128e30a4076400994c200942c280a30a3e1ac45ff84ef157e009c25484bb0cc61594913860b036a152c24986a1063e022c37a87950ca603240048beb11fa305c1b181d115f22bcc57b8af5101217e4392921e83a31f5438c81d11561))) (q (q (ReplayFast.packedGroup 6 0x26428f85ff155a0da4558801f176e13bc40f86630bc602dc0738333136e251c4bc83850aca161401284e107422afc39482c5009a08840e28ac311ea1a9c8428e6f0fd21bd405a854b00ea01c400a40f98a3e17fc55680390aca198c5db807f17fe0da4558881f09de00942c29207007606bc45a88f511d203ec07c8095000602b460e808b10020a84029885315222f1c0ba80ff152a007c1c2820281f303ec28f920711ea00ec5db8585004a0da4270881f01f21cd45c3880110a503e607d80250a3e481c47f88f50ee22afc47488b5176e13bc40f86630bc602dc6c085ff155a00e41b48ab100fe2ffc2fd80f9152205d454a8385058a03fc00f8d3081f3481c47a88ff035e00ec01c85650bfe2edc40f84ef004a1614029807b0116356437a800505ea214c07c880081f7009428f920711fe23d43b881af00762edc277881f0cc6178c01c85650bfe01fc08380cd00a6022c001802901f5041e28f920710920d8c47488b5035e00ec5db84ef103e198c2f180b71b0217fc55680390aca0da4558807f17fe17ec065834d15221c240ba85490116356400b82a101de0ccc4db849d01ff11342288ae881f700ec06683b500a6022c6ac800505ea03e621990f880ff207c28f84ef0b0a184403f8ab90cc6159401c8155036a178c47a86a10192194c05084ab09264ae44248c7280ff360428f84ef103e184406c8a9100fe2afc01383691562161401284e10be6153c18b84cb0e3603ac6c58a0f01f22ab446e817d0d1a18a43168a8d095600ec05081a7027a0ecc1d58c1d002a097c0f340f99b02147c1b48ab109de207c30880d9152217cc03f8abf0a9e0c5c265871b01d6362c50789d7076211142558095151a05c4316868d1bf222d43e6908481e7009c0d9850e81d7008c28640d98ce2036203fc0270a3e13bc012878b0ace1cb491080c101d607f4064807e81d71cb440f8e2507660bc494188f307fa2ff43bc40c18ace009419582df007a029e3e2825d0f9101fe308872d004a0e7c76283fc80f7014c338854a80e7076c0148cd880c31aa435040098b0a002455a403989de198c2b28ccc80431cdc5f54009862e1f543558009004a16dc28f86b10a86014c2a38055153a2a4401c8a950e4201cc0308aad089a0aac0108a8d02de01ec4dc89bb136e32cc6b78961184601fc552882b0046050c7bf80b70182178c49f85e514ae122a03fc9b919660aac5de407b9522113403f832515710086004851f00a62a44011803b062e002428f8055153a00e454a8061155a0aac039872100a62a443ea8835004a161403c81eb154a00844dc89b712f2308c11081c5039607245508a99015a10cc03d8ab90bea3d5a03dc1af026a04f408986410411008618b80090a3e015454e8039152a018455682ab00a62a44226807300fe2ae41928175004101e6155847f121d0186039831700722a5439080090a3e014c5488055153a151c29e87d5004601e45ff85fd00c22a340b580991eca029c4a1894b16422c6463b811f1082386455c406181d62a8418b80090a3e14f402a8a9d00722a54390807300a62a44011807917fe17f441a80250b0a00ec0d680ad174e10a409a811300c2035c5528463071a01ec260887f0ff1035e22d80b91a1e03ba03dc38d02cd0186079831700722a5439080730012147c0298a91004601ec0758aa1015a00ec0d68429026a044c5d3853d00aa2a7403c8bff0bfa151c2a18549004a1ac403085b702ee035c55c904d158603e455880fb0ba61a4c8db8ac508c222dc80280a31966362c92289cd13c2156c157815881f71c8428f92371a121a9c55f8ac5116a0abc3a98781201e028a07cc20b0c0e1bec37b85e3162a0332079c31700722a5439080730012147c0298a91004601ec0d6803b01d62a840568ba70c5214f402a8a9d00f22ffc2fe87d501e63e140bb8ab880f706b401d851f09961b1c558807b00563072079c0090a3e014c0d6803b01d62a840568ba70c520c5c29e8055153a00e454a872100e62a44011807917fe17f42a385490faa413456180f309961b1c558807b0c0e3522079cca51f2622d445b8803236e2b12075c3170012147c29e8055153a00e454a872100e6014c548802300f22ffc2fe85470faa072c04d807b014e03ac015800100062ac426580f3151a2e9c3148c9d1f0a167c0bb89a114322ae41908869209a2b0a079c09b02d6077c08a8f8f15720abc3148f01157d03ae28f850f183a2a6401d82a301f1029e18b80090a3e14f402a8a9d00722a54390807300a62a44011807917fe05a40dc81ad20062ae40798a8c80f70a8417982e704422afc54c897516fa34ca03cc51f004e06cc229850f15422a640e582a30442021c4ba840d16fa2a34699803b220a2afa039c039152a12fc5ff838707022ab42298aa08073002428f853d004a1ac401480a7157201cc1b184bf03e62bf45ff800b007101ce2c280250a3e1ac40048543014e2ae407f84e100f62afc014831700a62a4402a8a9d0a9201e49568aa508b603ac55688d9056603ec0e88073184626dc24e817502de2ffc54680a1045a12aa075c317004a1ac428f80090a9201e49568aa50a86029c55c80ff1562132c2fc807b157e00a40298a910a7a1f5426f81b9127a2ffc01d80b9151a05ac04c80ea80f30c5c28f80250d6200242a180a7157203fc55884cb0bf2) (ReplayFast.packedGroup 6 0x147c55d87190faa235c2fa809f046242b48ff8d4714c2298c6c58cdb1ade284408481271562195408a8bff01e2426405b802300d62a4415a8197212e2a7208ac0a10352045496883ad018e2a5454882c700463db204fc07b020e2afc012851f15761c643ea88d70bea13bc1b181471562132c0848d8b128e283c53090930c52165c315809f17fe02840d48c17002e00040168f11027a2a5421882c707862bba04fc83501aa006c04f414786c601ec28f84ef022a2ffc1c58377152a2a9467e803103f24ab411e853b1b65046603d8107157e009428f8abb0e32235c49889371a0a2c2c6338b5906c6424c1ab8593151a0424558811517fe0e2c1bb8a95154a33f45b892ad05420f6a08acc7d005e02840d4810a8213009455d87190bea135c07581d300362a4454a8bff032e0452083c5f500f6147c00480250f1604240838931126e2c2c5ac81270d0a22d44608593158a2094337911902a62a4402c831f0abe2ac455d871f01d5041e03d851f004a2aec033806b0faa008c1508a910ce204d408388ef141a2b1461181590231042632a8109020e28346118a0f169e282c0128abb0faa051c561813500d6019c47782a1158a056455884cb003a006c7e5815d952a2ffc04a819d018e04020acc01700f6147c277822b0e5e31f45ff8019257e2a545b88aa4828f2d3c47d813580f6147c3c5806b00ce0a8420081199562007400d8a9517fe1cc40ce8c428213195403d851f0bea13bc00480251522196c562882511de477c0a980590212157c5588abb153a132c38f80eb161624c49198a950e620bbc8a3876515320a9c035410780f6147c3c58107104a23bc13b4107820e17d456288c10d1a18a42ca862d0c562a340cb8ac5106a00942c2813514c2046455280cb22b6219456188fb086213047b18890826b2d3c56188fb0862499c03541078bea11b423a8ac511821a3431485950c5a18ac5468aa50232298408388fb158504664048197118217d441d92bf06ea2ffc54a8115818e0284080410788e22a7423a846710ca2d3c561843100d6224c1538765153104061d6802d020103fe2fb831a80ff06dc1d881cf17890026004807b804a1ac203ac74b176a16148e4843e80c317dc87a403991d222a2004c0091582147c6c08369156201fc5ff85fb00722ae40308aad07de2afc2a780750e6a0ebc1fd800b0b9a05a40d081ad15222a3404c862d00f223ac7cc87cd062e132c38d83c101d501e62fd83170a9e132c38d8ac500f203aa03acd810a3e0da455880391572018455683ef157e153c03f8bff152a007c39480750ef61e643ca8317025e2b1454e8b0b118a3f4203ac51f1b02018455683ef157e0da45588a9500fe2ffc00f80391572153c03d80ff0cde0d5403a8a9102ee0c5c0978aa51b1602e41b9894723e903fe0128abb1b02147c1b48ab100fe2ffc00f80391572018455683ef157e153c0978ac501f2362c58589dd118a2a444a38a4112f6014c33881a102322a941b983511eda2a3415790d90b062a7203dc51f1b02018455683ef157e0da45588a950e5201fc5ff801f00722ae42a785fb103e07a403d853d0a7203ec18b84cb025e2b1407c89d51b1627744628a911892251c507897b034204640fe8aa50c320dcc05b821d01da1b042cb8f2d0d06227c44e834081f723ac03a815303f901ee28f8d8100c22ab41f78abf06d22ac454a807f17fe007c01c8ab909de01ec54880fb00aa0c7c07c40fb952a007c28f81fd00ea03e60bb854f0bf60c5c562812f00f32c342ab40758cde11bc2eb406180c22afc396851f0f1601fc5ff8075070a0dbc54a92ad154901d66c0851f09de018455f878b0ace01ec5488023062e039c0f4872d00fe2ffc01c8ab9031e0da455885fb103e01d454a872300f22a7402a92cb02122a9456280b91d4e0c7203ac51f0f1613bc04692ad153a035c552406180c2360403f8bff00722ae40c7851f06d22ac42c2802509c2153c46e83171aca2a3401d807501ee005c011801f15222a5402981950e6a022c60e89230a760a8454e92ad093a111c55240f78996153c2fd812f060e362c2cb91c280eb00ec1bd83851542436c54a40618a3e01d43cc80551376018454689611372362c03f8bff00722ae40c78369156213bc07b8abf0ace1cb420b810900f64b2c32a8ac515222a94225814681ef36040128abb099600ec2fd854f0e3604bc10080eb002e2a548698a9080eb26ec50889b919b6362c6c0807f17fe00e455c818f0a3e0da455885fb0dba00942db8317153a132c07b8abf0a9e237415980750e36116434580231402140a07bc51f153a26ec4b089b9196600e455c84ef0f16159c39680e700f607a4548890f063a0a849288ac480eb362c2a78071825e2aea030c9551b0201fc5ff803918ee2ae201ccd810a3e0da4558807f17fe17ec40f84ef176e17fc331856500722ab42f180b701f22a3404c818100c201c41b180f700e901c65db851f09de207c33185e300fe159407c8061019a00942c28071152a00a439a8e2919b2214c47a81db100101d65db851f09de207c33185e3019a01d41ce8a9480c32edc2c281a300c2057203acbff070a06045db851f09de207c33185e3152203341a5834d072602d40738abf058a01d2073c4ef0f16488205ac795130101d607f849d092a100c24140719b0201fc5ff80f9151a)) (q (ReplayFast.packedGroup 6 0x3d94562894712962d3c58c80fd15861d941238109162a0d843ff83dd112103f63e888b7108103ee03d80751572147c2b1890501362c2410280790dee01dc56084ef0cc61e2c2a580d5020e00942c28e7701f6015c0a98a91158a05cc07e83bb0202048c82680ad0ff21de421481e12085048e1c58107004a161454686531eca1d944a3894b169e2c64084c06505722b9c5728809258504062328415098503f637b86fb08d6428c79e84c307960d8207dc07b0a3e01d455c86630ac639dc04d820500f21bdc37d84ef0f16152c482800900b203ec23684c302c20d8409583cc81f701ec28f84ef00ea2ae4331878b0ac6152c0048059120a026c5848077040a03540128585077603e4329877922b609245e440f980f6147c03a8ab900ee2b041c586630ac6041c8268765151a05fc7b28947169e019415682b915c1026e03d80751572081403c86f70df6147c03b8ac1071613bc331878b0ac6152c48280d5020e0024012858505420b743dc84b5094612bc78c80591cee0584562809b077603e48268a8d02fe361c7b240f99582147c03a8ab90cc600942c287f90ca62b0c8ad80ad0fa222dc82181c51f0d026e1c683610ffe0c241ef915b111e194a03cc07b0a3e13bc331878b0ac6152c4828009004a1f2436f87c105d212d425184af00b209143bc92371cee41342ea85d310f60584384811103fa0d141f240778ac624143c58663176e0e843969225096a1f2203ac07b0a3e13bc04d8d811582207c0808bff021201d42e7853921522fac558807700f22afc48088550dbe0e640fe4079820e006c07c40779b0201ec04d8ac102022ffc08480750b9e147c277853917d62ac43388a91103e19bc083818d075e21544808079157d01d66c0809b158201ec0808bff0212207c083851f004a01d455f878b0e8a039c4808ab101f62b1407e8ac31176048c54a83af05de4b348a38dc103b61de40008003084e3ee403b8328824715442fb818d0c561a345078d8b04262aea07fc31709960b8207ec075157e03f407f807b01362b0440f81231b02041c28f874515621544480878b02022ffc08484ef075e0bbc0468413228e1d443b28889098e065c546831715422a7454c82a7039a328207fc07b01362b0440f8075157e048c07e8d8102022ffc083851f0e8a2ac400d85511202063454a8aa1026a2cb407f4123874a1fa420940fd9b02147c04d8ac102022ffc03a8abf020e1d14558801b0aa2063407e83a5075e048a07ecd8100f6147c04d8ac1103e04045ff8075157e041c3a28ab1003615440c684130fd203f4091ca95062e17dc265906d1b16251c07f8aa081fb026c560807b00ea2afc28f8d8102022ffc084878b255a207c277808d08262a4408387451562006c2fb818d0fd22a9454e80fd01ad03ee4808f27024603ec1d782ef082621dc8a3407582b23604083855501362b0403d810117fe04242fb818d103e19f428f84ef004a161455d81470e3a2ac454a8bb517d60ebc21f8031149e01d42f1853b1e0e22d447588f7001a00446e092ad153a2b1432582a1019a11647ea8a471e462a320accd8101362b0403d810117fe042440f81070a3e13bc0a38ab1176a2fac2f1853b0e12056416382b518022a520acc0251b0201ec55d809b1582207c0808bff016e041c2aa818d00d624c449b833318ce029456188f708760d8c1d791f500322a520a3cd8100f604045ff81070036155404d8ac1021206340128abb025e2c2c498806d058e0ad454a8127953a0ebc84a4109820e063403d80250e662f5c5e38ab1157e2a542a8801d058e01b44988b0b00e103e628f866f0ce203e454841019b02041c03d809b15820ec424d8a9102f64a5c55f8555103e009455d80f1126224dc5858b590202394c21d870b156217cc26580ea82033604083807b01362b041d8849b152205ec94b8abf0aaa22d447581270cb62b1204dc58501362ad204fc397019231f471785e30a72480204dc67d00f6147c2fa8107013605a40c3817b031a2a345488bff0ce2453406380a122b64b440808ab1152a154400e831702522a744ee82ad12f6027c08a8aa510560e5c236835b22ae042208ac37503d6418a084c397050d027e06380a125a22ac40838101152a00740948d8b14c21f54395851f0ce2456c2c288b5077a401441b8aa506c6200c236835b182e0c2400280011faa10a4821887f0c95026e18b807b0a3e13bc083809f0a9a15445588555157e1cbc0a3878b17d6174c38481e918fa2ffc2fa809b02122a541c5801902320a8420088b50b6208743638114828f00340008514823341940324115820e01ec28f84ef0e5e2fac63e8bff00320e2c3c585d30e1207a42e7854b004a100472e8291116a2a8436d8fb9055a0a3454e41098e5e0bbc01884091b82145445a88fb15421324561862b1939026e3ea807b020e1544558854d0a3e13bc2aa8abf0e5e2fac63e8bff0f161c8435c8a9505de00c420492ad1b8223bc47d8aa515422b14561809b257e3f2c52d410780124b4a06ec03103ee332a04fc107157e17d40128abb0faa1c6404f8a8d06ae18b45078d8b02122ac426584d701d6074c06e801b02ba2a42084c07b020e2afc46b80250a3e2aec3ea87190bea027c5468357141a308c41b880314162c8408c84ef18ee2ffc63e80d9152203c60118066813f04640838abf004a) (q (ReplayFast.packedGroup 6 0xb45a78067066e154455f822b15610166036807b17fe00345568179004a2aec0118079027e147c2778059156200bc1158abf059223640328b4f137224d4552882b193101663ea800d00f62ab428f84ef001217e4248871f0a9a154c2a88abf15721e2c2a5805900fe2a54016808d0e620b640fb823f10060d8c41e407f870e0b0c09d884080f3182c63e8ab915621544248406d827e003403d851f09de1b742c285b7156a0c5c556802300f22ae4331807f157e158c03a8ac10bfa0e243ea806d1562132c38f808106662c2c61191f10a12210441e80b909ce230c40b89d114a9020603d851f00fe2afc3c5800d155a24c44ae853506222a545528731255901b6303806c80ff01ec28f8585156a01e455c866300460034556831702e613bc1648065125a24c45dc833316160c44552882b00fe2ac430380210bc601c454a80b715820e1c8fa407f8aa604ba010c4ef0c0e157401040798b0a2ad4011800d155a17dc03c8abf059223742aa833706ca359428b86d90c562a341b1837b07122a545618aa11582076c30640798b0a2ad42fb807b0a3e008c0068aad062e05cc09f84ef0dba00242db878b00f2019449689311772320c5858c23063a0c445628aa50cde01fc02c8a9d0a96243c2a6855f03d22ac40f784cb05c22a5203fc07b0a3e19bc412878b0b0a2ad40068aad062e13bc806808d11c2239c54a8ac315821f6c0ea407980f6147c3c58585156a17dc0068aad09de0ac416182bd153a2a5454c808d0e624ab40eb8825154a4a9c56280b9006220542a88ab080eb002403d851f09de1e2c2b1854b00b21cb447f92cb01e901c62ae8cc117d501b63978bea80c71b0c936400d8b0a2ad403a807b1572147c277802500c62ac4303855d17d61c2c39986f70e5e1cdc5608abf152a0c5c3ea806d036e027c017920d1e763424552851307c622d447e8363096e12cc56284c9001a004c3b88ac304ea20243a9883914c228840e481cb15c501b603d8063156201d455c86070a3e13bc2ae8beb0e5e2afc0838737152a0b1c33186f70bc602dc37a854b0e662b043858bff0716006403680cd00ae3a9408088b512f2028a036c10700f6018c55880751572181c28f84ef0aba2fac39b8a9500321ccc560838b0bfa0c5c3ea86630dee178c05b872f157e1bd40658a2b15222b140b984bb1b3647d2031c317020e01ec0368a95003a01d455c851f00c62ffc2b78abf0aa606dc30584e509de2a9403880c701b247b44128ac1158a22fc1de407180c62ffc0368a9500e22c2c498807880e32a4403884cb00ea2ae428f806317fe15bc55f806d152a041c00e85530b0a04a41098ac10b1e01fc3948a990eaa07247be809280ff0b3c08e407980ea2ae428f856f157e024c083407180f6018c5ff8075157206dc30584e5154a147c2b78abf00da2a543948107058e00742a98663153a07ac22d807102522b04481807f1cb60ec437a8469158a1e041e282811172264c5618d4b225a3f1c0b68a8c80e301d455c81b70c1613945528a9d03d6147c2b78abf020e0b1c4ea89dd190625ec140821f02021dec3c0836315820c34562406d820e01ec03a8ab90a3e018c5ff856f157e154c0db860b005a0eb48d6808f00da042c56080c7014217e45488a8d02da0c5c26580f1165e03aa031c07500f62ae428f8063152a01c403bc78b082101c618b807b157e041c03882b50542154c0318a950036147c0978a9d16161e640fb89311ae62a440b9806680e3041c55f85530036009455d8069165e04ba036c07b0e4a01b440f8ac080db1c2c3928f7b1581018e03a8ab900c601dc18b802500f6147c083801b157e0b1c2a980710bf613bc265812f1b162c2c4a3893100f20e2c5608085152205cc0364079820e01ec55f85530e520b1c102801b09f2147c277821f044207a43608fcd0ef6466c3a69277010a02dc0408a9080ef009403d851f020e006c0318abf058e154c03885fb01aa01d455c866309de01dc560881f176e240c2f180b7019a069475286a30a7618a41aa8ac500f2291c55d8aa5099604bc0998373099e275c7b681c50d8a37e445c809515422b0c1d28e4a80f31ca44ee8a05025e0dcc579407192f627740384077820e01ec55f8553040a006c27c86dd0b6e20d41c5874d00ee25ec4ee80fe80ef041c2a98729058e01ec28f821f03d2129c56288bf200a0c5a031c5fb020e006c03d851f00ea2ae433184ef001200942c2878b120a158c2a5807715820e2c395807901362b0c8bb85d323be2b1407e8a6114c625e46b78063151a06c407c877916121f0415082dd0df601640fa8101804a2aec5528115153903e61748da0813701e403d851f00ea2ae403b8ac1071613bc331878b0ac6152c4828107001200948268a8d02fe3d944a3894b169e2c6404d80fb1d822c243b280f90212054c56240fb8542019204dc9051056026c02c81a503ea11b473b84c10df6222c3e0409b83f60b742358f3d06b2090c80d407980f6147c27780751572198c3c585630a96241410280d50012161403c86fb0dee026c9128ea50bc645dc34f81b1094a12c425a80cd00b2043c14b8b09068e1d9443d83e7048d026e03d80751572081403c86f70df6147c03b8ac1071613bc331878b0ac6152c4828107001200942c285d501362c2407d8169034a06c425284b10d2a01645468727052e) (ReplayFast.packedGroup 6 0x6e40d283af25a6052454a82c7017619740118b9c823f11cc01a816705b62edc45a85870a3a2b143ca8669103222c40b78abf023e09a40d482df094a2ab208fc51d1586047c4698aac82df2f5c0b742df88e600d428e8ac510320a1c0b382db0cd22edc45a858710ce077413487e70352011401f8ab102d221341b1854d0aca1c6c5e392d3152a0b2400e8093123e24c43638b0b05f105be2b1866910321a7c2d5829a82cf0b7c45a828708e600d42c3851d0d662ab40b78abf118a23445628ac304fa206414487e702922ffc32c80bb004605dc2f58ea906c6059c4278aa1178e0dfc54a416f806a147416f8aad116a11cc2c383ef25a605bc0c6817b17fe0524144827d062905be01a851d05be2ab42398587032e2a5414383ef25a62f5c14a8ab1003a1c8c2a885e7116a05bc5528b9100ce24b45dc9069029209f456288bb15860a245ff837320a10b7e45a828708e600d42c3851d11ba235446482dd05be179430e8bb517fe2afc5618ac515621e2c5eb841910320d8c170854d0a7214dc2b388b10e124b4c1a4801b154a019c05e893285c30d8c2398bd7006a1e2c28e87c90f820a843a887651532095454a8455073a4b4c5528551003610ba12ac723039208c44c1825485bf11cc01a85870a3a00fe55f8ac3007e2b1216ec0350a3a063c0c8817d03122ffc0a492d3157e2a34029856709250b6e01a851d15710b662b28e2085af158c93c42cf8656002c5af42cb8c720f4a0d7c565035d040e3a98102854f1b0c284429d89d61354399920a852f0de46af4295976a01b211ac03123b906be01d863b035e08d2058c03508e61e2c28e86b317ae02c2148c2eb21890a3e0da8565004e02a401e81e1002a168c2d482359a5e1a820e8c5630a3a19a40e841b18c7606c4350866b04690a36214800500020cc42d58f10850f00d428e8ab68503138c384426b89d633f42ae91e6837f06e40df421b8c2a086a024c51d0ac601220b3c8f70fce42142d3816723c61dd2131c62d052909762a9806884a30944360825684b71d5412d87b28487236c38f854f04ba1ecc1218a410d86308c2de425f804605d405d844d01de342c3d0425d8d7e4b2407a8a62849f17bc1ff4037942235bc46e854f006d09360f58f68848b1c6c2f7818b0036154c828424391ba03d452387b2847f062c0354231803e0ccc5858b2901de08842e49252845f007c46c82c50e3a0e14131841f1b16088436286c7240a142453185c91291047e481811e845b19645d4422b802e2f92053c6b317ae029a114c18b0be214d449883331846093a0e3c4eb038d031e0638148844b02b40ed83a90c89087e3ea81d4843317a438c83e1051d084e4138caa841f209c13b420b978e01ec2758bb50062471a060c8d70aaa0302081c2c911a634d2064c02d0191034e08180d30215082646b85e91976411431482ca840f2064474901684070b8c662420188fa32120d6c615120606b20ffc39109a507f60fd84851a8507d61778b7083e70a842b441ef833e05220efc2d903ee077a09ac56700f61e2c28e80250269079e2b382f32211077e2448e1e83a323b402281cf8f82083c3e441bf85e64b3c2a380f0837b158477841a7804e069c69541ada10a16ac2b28f8883571354275856114d506a63f3830082cf1fbc47b8167085606fa0cbc07b075e0fdc3828746816b19a405a416f90420e6480b404b9032012a0b3c8f70fd242120aec79905b60154739415983f60a720a9c1f700fd01e6277882b00f10046276802f25a2178c00886f7146505260718a90828f0b647824143976a2faa069c39f01a504fe01584eb09aa3144289413b80522f1c038413597b24a0c09c8e0b08a904ce01591dc825f13bc331878b0ac6152a007c2f117b200b403d8025076649ec20d800f03b607e41fe80d30b0e1874589412b8aba3bc2036c4eb00d904a601791dc82470724220402180f6008416b851e823f19a43ca8819236d0476014807b0ac213ac26a8cfd0a2900ce1768033075a002c57e410f8bce27745089110821302ec075410591862dca080c7191b162c2c5308a41122103fe16489a281fb189c2c2862481eb277450890470a0503c62b182fa81d7197446188070be20e240a48c6d0d6d012647f87c100921f22060c5e90181010e2f48043044d03562b3878f019b014c62940c98766042a060cb59163230aa05cc7d705fd028e2d785b30029027e3ea8f4281371e4c060408f88720b940eb8765230d020641586b480ff207c39a870880f3198c3058c9880eb13bc63e872f00db157c5f54059801a01ec556817900da2ffc01180591262019416482b105860af455f8a9d152a2a64016873100e3075c95340598046009455d800d155a05e40368bff027e2c2c6118059158201c45588079157e01d455c85f30aa2084c54a91f700ce2b144968bb9063901d628f866300e901e60128abb00f6308c02c8ac100e22ac4265806d17fe184440f8b0b0046003455681790a3e13bc164871b0aa60194286892d125e16442c585f317722c8408f8ab9151a198c0d580a10bc6041405b8dbf154901c6036807b17fe18440068aad02f2147c277802f0e8a01c484e8abf157202dc0648337154a24b42248bb90285016601180251576003403d8aad02f201b45ff851f09de1f5403c80590cc619bc55c8ac50bea075418e8a9512be))))) (q (q (q (ReplayFast.packedGroup 6 0x147401d8a95178e0a1c00382db0cae047c0eb8013002e4a9c66c8a9d154a1e0422e881311422a04659827f03e60a0a009c0350a3a00ec54a81d70b0e082c5588bc7050e001c16d8657023e004c04381411506283401482e30666090493d8363049e2ffa009c0350a3a11cc2c3803b152a082c5588287000e0b6c08f8169009a2ffc30e8012809b063c0578aad15060ebc1fd403b850e001c16d811f08e600d42c3851d0d660134556805d17fe02ac5588723003e02bc54183ef157e153c7018149034202540c18a8d018600ec3b8908d1532143c173842d000a09d204ac0350a3a11cc2c38287023e001c16d805d17fe02ac558804d155a007c0578a8307de2afc2a785eb0cae050490e8a0f141a2c6c1998d33049e03a454c836306fe025408b8aa0815f063404340ab8bd613ac26a81ab176a1ccc5f58d0d25a6153400b818d0155017601a851d009a2ab4143800705b6047c2398587025a4b4c02e8149004605ec043829d1561021e2f385510155017601a851d009a2ab4239858705122b0c09692d3076218740548287000e0b6c08f805d033a005c0028001005e0aec5588aa5092e179c39185511542072c1b380ab030e2a340438abf058e31a2043c901210a16ac07c813d15320fac15c808681570834033404d850e001c16d8473006a161c28e804d157e0b743c58bd7052a2ac42f380d7141e28345058a09169e2c845dc831d029204dc5ff80ab25a61544161806a815700d428e856700a6009c0cd80af092602ac5468aa10806048209bc3330e4600d428e8473070a14d400f8231150603bc15082ab00a602f454e88a51549035e143800705b600d428e8473009a2afc5eb82951562179c16e8657023e161c77386870a9a1544541807d015e2ffc1c2801f20fa052406b811385420bac12b40d7806a014c2398bd70f16147405392cf04a606545618dd9151902be03e847317ae00d43c5851d01521874013809b153a0aac05780e515320bac12981a7064502be155898712fe2584641831d049a0524552819b057501f62398bd7006a1e2c28e87510f8a1f0417588f315321d64561404d850e001c16d8657023e00d42c3851d0e3a0b140268ab10bce153c0648a8301ae01f4341816902fa06240c7862902922a345ff80af0076187401382bb027a042c55283eb06c6112c12d8e0515321d4c1e98ac281af00d428e865701922a0c2a785e7058a1c745078a091636362c66d8bb91a6611643d9831d15322a7435f8149007a0b44630809d002e2ffc0cd8c1c8193064419b8b3702810136143800705b6047c23980350b0e13ac26a81ab176a1ccc9058beb1a1a4b4c5ff854d002e0e140ec401381520322003c473006a161c0698bb7050e14740248abf15621c6c02692d30aa6044c2d485af000e2ab4137890304362ffc6b083630bde006c0b49050800f0a1c02692d30226004c00384c9006a14740248abf08e6161c0698ab10aa61c6c08f82c9039e01ac49889371616319c17c87b31cae00743aa8a9d152a2a645e392a6809b00d428e8049157e11cc0288aad009a0b1415f82b3152a2a6409d8a9c80a300d42b2851d08e6161c0698ab1050e2edc13789030372046c0d691db17fe1a9c0288a9d06c60e6454685ef0cd62a545528149003e05ac06b4113806a14740248abf08e6161c0698ab10e360a1c5db855302262ab4137822312062ffc550826d0bde006c546817f012e2e448398066822700d428e8049157e11cc2c380d31562154c38d8287023e0b240e7806b126224dc5858c670f661afc3a982f91586006c8ea8bfe81a713540e3404d839e0a1c2398035176e047c2c3851d03562ac40698bff0bde01cc02681a30292197482a404d88e600d428e82870b0e047c5db80d317fe01cc0d58ab10bde15940248abf04d22b0c3a9804d151a02bc31d81af00761a840148137027a19ac54a81130846095e12a8a98809b1d4c2f7871b006a1474205804d137226dc58d823104ae2a5409c8a9880e70e141bd836f152a2a840398aa481a7159428e80a9036a009c2698269035e034c1b18ac3151a19ac64586290d41073e01a851d00922afc2398bb7023e161c0b4826915861d4c0b38a8303561594558871b04662ffc05480270192134c0d780ab01a62a541b1839f151a2a8433581cf154a100c3ee81cb0d42112c3148e0509fe29e2119c1690a3a05d40c08570839f00d45db851d004e134c0d780ab073e2a345508aa508060a5c2258ff282df161c1b1838509a62ffa0b3c0350a3a012455f84730b0e05a41348ac30ea62edc08f818b17fe02a409580c915622a5438d8553016300746b4825c80930a1c3598473006a2edc08f85870a3a1e2c5eb856311fe0a5416b80490f822ac41508aad02ce02c40e7877925a62a54169801d153a05bc0328535030a2ffc0988a8c82df00d428e847317ae0a545588723125a24c46418b29049a0a5c55282331541059e3c582d7054223fc2b18bb70a3a09a43f381a9214a05a414d83630caa19ac4108cf30291047e1438473006a161c28e86b3116a059c16d811f02de2afc3c58bd70ac60b5c02487c105422ab445e8ac304d21f9c852876502d20a6c32a866b153220840a48aa5004602fc0a2895f169e2c6c0328251193e2a0a0b7c11f050e11cc01a816705b62edc2c3851d118e22e45568ac304de09a40d48bff02d2) (ReplayFast.packedGroup 6 0xdac0a48ac517fe1974011803f82ee41f201cc0350a3a11cc55f8bd900520b3c54e878b0ace115445a80071582161c0998ab10e3e0a1c2f482dd06e22dbc2238a63184625844db87a1093a05241528053066900de38283f6802706cc262400f80aa417a003c007023e11cc01a85870a3a2b143ca8819001e2a5400992d3006e2ab4161803f0e3a012416d8bb701a619a401c80b502ce2ac400e855307a2040c8468aa115862a6405987ef03c210d419781a910c20d0c1854049806a14740078a95007e1c74143801325a600dc55682c308e6001c56288190f2a047c2c38191066e15544968937211a2ee46338b591532029456188df0fce01340a48919008900fe01a851d001e2a54143801325a600dc55682c308e6001c56288190f2a161c55f8bd70092106414a82db06c62ac416e8723003a179c2a88119172207a41404037850e004c9698473006a14740038ac510321e542c388eb04ee05240118037157e2f5c02484191be20b6c1b18bff0bd619640bd907c806f0a1c01a84730a3a001c562879511d6206413b81490046004c969800f152a161c38e82c7006e2ffc137828905b62b0c2aa817b065a029201bc02308e6206401a817300ca24b45dc822d0f420b6c21e80b4802700d428e8007158a00fc0098aad11d6012a009c03f08e60a1c01a851d0026009c5ff80170b0e06ac558800f152a001c562811f058a0e1402789b7148200dc16d856500b900de1c282c50a9e00dc4bd8f6c80bb20645db80b50466383a027c0350a3a003c54a8473050e004c0138bff070a00fc162858703562ac42f78723009e08c416d8bb70aca08ca028c1c916f234ca01fc0350a3a11cc2c381ab15620a1c009802717fe17bc0078a95000e2b143ca8abf17ae0124473841907de159c16d8363155a01f43e482dd0225004e01a84730a3a001c56287950026014401f8abf11ce159c12c403f802600f401a851d001e2a54239858703562ac43918287000e2b1408f803f11d6237c4748aad15860b6c16287530bce153c3d98a47148228f4508804f190601145ff8149015218740cd82bb183a2a94168824d1539014601a851d001e2a54239858703562ac43918007158a047c1438bd7157e00fc475884911be23a44238aad15860b6c16287530bce153c3d98a47148228440228149009e2ffc054819b0215013e2f38723070a063c118403f802600f401a851d08e6161c0d58ab1001e2a5408f828700962ab4162803f0b46169c30e8615002a2ffc16d81c5070a007c0c7854f243a08da025c0350a3a11cc2c381ab1562001c5628287023e09f4028812d02920b6c5ff854f1c0500fe00980350a3a003c54a84730b0e06ac5588723000e2b1440c8795050e047c162803f05b6179c2a7804b0fce21441b1804d0292008c2078044809b14741498675153a22a44588861090e2aa41858aa503d60cec55080b303c235ea025c03508e61e5428e8ac3014a291c5088045029219d436440458cb2036a01fc0350b0e14743348565035e05bc022869f0d4e2a34561862902d2322a009c0350a3a003c54a84730b0e06ac5588723000e2b1440c8795023e2a640098bd7157e42343aa8d330a9a153c4c482db14f623a45db866900720144022869f10b22ab4561862910e5004e01a851d153211cc2c381ab1562003c54a8007158a1e5414386b300262afc02488e708320fbc2b3809b05b60d8c556807d0f822a742f382dd05561de412a886717fe187401f4013806a14740078a9508e6161c0d58ab10e46001c56288190f2a047c846854d0a9e0b6c4748bb70cd200e405a8e6f00a22134022815510c611ec3f783b4801f11cc01a851d000e2b1440c8287023e161c1058bc71562012c556800f0e36004c5418029009a405c1d983a9073a2ffc5508aa50bde02f419f8a8d17e2013c54c805d039a381c2a782db176e06ba027c1d722c2028c2d1884c809b00a438d8bc7006a147446f88e915860b6c3a985e70a9e01341b183b307520e745ff8aa1154a063c7018405017a0524027833f00a60afc5468265153101363a98029006a1474239803b014a28fc5be804d12162a62026c029040500ee15082bf18e22bf2009c0350a3a11cc2c3820b1562003c38d8007158a2f1c0258aad10320a1c16485530026081c80b82db11be0cdc5618421126d004e1b183b3048a2ffa007c0350a3a11cc2c38007158a2f1c0258aad04162ac43ca8287023e2afc02488e708320b6c1b183b305ba2ffc00792d30aa2006c0338b2d049d003e2b38454800f0a1c23980350b0e147400382db00762a541058bc71562179c00985510a9e2a0c55f83ef0052013455682cf0292003c54e8bff00e6097a009c287000e0b6c01a851d0b0e00ec54a820b1562179c08f8013157e065c55682dd1dce283c5048b4f17720c740a4804d25a6021c035801700360a8415e8bff1532075c93d404d806a11cc3c5851d05e2014c2b38477014d004e143800705b600d428e84730b0e00ec54a820b1562179c5e3811f0e36004c54c875500ba381c0e286c70456013202ec2bf0552049c556404d806a14740098a990b0e00ec54a820b15621c6c143800705b6047c02682a11c0e096c0e683eb154202cc3f790e4809b00d428e847319b22a944098bc724f6090411d8bff06c60ebc0f481f7017a2ab454e818f0566306a009c473006a)) (q (ReplayFast.packedGroup 6 0x11cc01a85870a3a2b0455f85e9000a203c552800b06c6004c54a8039046a0e6c9698ab117fe109438f855120a5004e0058363006a14740038ac1050e00144038ac5101e2a942e385cb0b86200c2398abf0f1617a433e85870e42004c01b8a830266159c558805d155a236c02480630292121c33a80d511621be402588e11586055c5308a63184625e46b789b70099017601a81e7072e05245ff803f804600fa009c00b006a14740038ac1050e00144078aa5157e0b7402e8aad1506079c1cb814902ee2ffa005c0350a3a001c5608287000a201c562880f154a171c2e585c310062afc0058a95002605a416e805d155a2a0c179846f0885004e01a851d000e2b0439084730f160a1c2f48587006e2a0c0998567156201cc37c80cd0292008c01f814517fe257c4ae8d8b1846142436181d5155a0bcc23788ef002501ce01a84730f1614740398aad11de115a039c0350ace1474560872108e61e2c2f4867d11b60e1c02490a900c6052424388b111660d641af804b11c2218c18280c515422ffc00f83c280c7008c0a2895f12ba362c61184d10a11012628e81e90e0e07ec0668a9d02920aac5fc4037806a14740038ac10e4211cc3c582870bd2161c043814900e6121c33a8ab1116213ac094872f11de2ffc3848aad071607a41ea400b806a14740038ac1050e00144078aa50b862afc2398587040a08d45ec81f903ea00e45588e3b155a4b4c2a882a105ba236c8e04005806a11cc28e8abf0f160a1c0038ac10bd2161c359804925a6001454a823517b22ac4031816905ba05ec0c68187155a05245ff8a8d05de07d41d68e39015200b401b828b154a090472e8dc10b420714005853d0a722a8409e90d90fae0fac6f08aa880c715442398bd9006a147403180170046006c0a48bff014601ac01b80a706c60eb40218aad158a0ac40ef8a9c814f0a840a38241153a075c06f40378a3a236c4608aad158a0eb401b40a3806a1474239893716b2089c562809b11b6347c01b409b926e2d644988c2316161c7c2f48837233a1b0c1e440378f16147445a88db155a00dc13b40638aa21c7c01a84730f1617a428e8b9100ce17042e4892d126224dc5dc8b0b18462d640a28c61044e46740a486c3158a22d446d883d0cea2ab41b180372231001602492d3006a11cc28e8abf0f160a1c0038ac10bd2161c02e808702920014552837500c62ac409491dd17fe005c05e830301de22d44a38401012b2d3c07d40638e4217a42a8801d00ce24c45858c2300c63182043c0350a3a001c5608721050e17a42398587004600fc5ff81291562154403ecb9100ce2e6c8344005806a14740038ac10e4211cc3c582870bd2161c0398ab102521cbc8ee855f17fe005c002838b00fa2ab45c08c4b0a6901f601a84730f161474359807d14c22d3c03282a1055a397454e805702b101f601a851d1b0608445508ac3071a0fd2039c5e90a3a154400e8b9100ce170449b8b590d16089c45a88db158a083c556405d806a14740038ac10e4211cc55f878b050e17a42c3816905ba05ec0c68187155a05245ff8a8d015204a4558855100ba2a94062839718b24624000828d0b422a848a5838115320ae4027405d806a161c054851d000e2b04390828706ea013c15c82ad15322a7421680470c8e2b0c15087cf08e200d402b851d040212f42618aa9074622d46f58aa0809f0074034893116162ca463086c70441012601a851d157e001c560828708e6161c0998ab100720124552804f05ba2ab40f382f3029205dc0b88bff034e2a32027c71f0bd200d428e804f0292014c0f38aad11b62dbc53089791966017400f8bff0336148c9678a9d0542093202ec03500a614741818bff0336148c9678a9d05420452027c3750bd200d428e80230cb202fc01f814517fe25746118d8323f208445508aad18322b0a024c039006a147455f8567000e2b0414384730b0e012455681e705e605740a48a9d0046196401f8bff015206cc0798027181e43840d3839702162a6405b800b151a16941518171028a257c58d825101060fac250403f8cb217a41c5803e809300e401a851d000e2b0455f84730b0e04cc558871f0ace1e2c14385e90cfa0b7446d8387170229845318c2312f22c6c6c58d6f136e012437b86f90df6013415082ab153a01540fe8ccd114a19e2026c0350a3a001c560838708e6161c0998ab10ace127424f843d07d6013c54c803d05d6013456182910eca238413a8ac5000a113c1958a9c809b00d428e800715820e1c202840b07e62a845468aa9009a069c1828bff06c202dc077404f806a14740038ac1070e1c7c0e48285044201345504049806a159c239878b0a3a01243e487c105420bac3a880e51531012601a851d000e2b041c3848d08e6161c0998ab10e3e159c3c5804b00922a8402682211a321b1c0e481e90a122a6427182530e12209c484404d8b0e005c011801f02922ffc062839107d9012601a856708e61e2c28e81cb0091012e24685670f16147415082ab056e2a7454c81fd04a62422024c49f050a101454c8253158500e601a851d157e159c239878b152a2f6422a802905e20b3c94188b5153a1d4401c8aa503f207d471d823b155a0d8c1c781c503ae0b7455083f9153100e623980350a3a2afc3c58567152a11545ec8287000e2b042f48039155a0c640f388ef061e) (ReplayFast.packedGroup 6 0x14740038ac10e320a1c239858700262ffc0198037116a235c45f88cb05b62b1456186690f2a18e41098aa501a202f41bb800f153a00e45418565244500e6334801b056a3c0c0b481730472052429e8e88801f00d428e8473001e046c54a92d3058e013a01bc03308e60a1c01a851d00262ffc27c8005000e2b0438c87a3006e2a543a6838b003e00e435b8a61169e25e46c5908f0126356c04e82a1055e2a0c27186c7153a08743cc815d00aa07a483d826080731c6401a851d08e6171c40783c70a162a94541810102ba0abc54e4037806611cc14380350a3a004c5ff8005000e2b0438c80371006203c4038aa5158a11bc0fc839506be0d643ca800f019e2a7433a8039116613cc5418863079e0bb40d084bc806f08140198473050e00d428e801317fe1234002800715821c6401b8ac5001e2a7401c8a8305da00a418c8dfb0fae0e0c5468837012e29845318b1b1ade012401181490342143c54c82a90105012610b85c901d900e600d82b500d224c449b8b0b18ce4a8c630400f8f2a07dc16a8d73001e0524969802302e601f201bc03308e60a1c01a851d00262ffc01b8a9d0f3207dc16a8d730292008c701865d05b6046c969817317522e6c0334037840a00cc2398287006a14740098bff091a001c56080050b0e1e0401b82b505522a0c54c80290632143c1c181690372010c16d40378e3200d428e87b11482308c41b883f1ada1b143eb83631586381c55083f503c22a62019c473050e00d428e801317fe12340038ac1000a161c2a6854f0aa60b6c54181b9023608e454e8ac50f02201c45f8033152a0c642e682ed02722fc416c8a99151a052415481cd02d625c2019c7190716007c15786b714c225e466d82210d821eaa009c005006a14740038ac10e320a1c2c3803305b608540db8f9b15862a544658753002615342a9823915062b1426980270236143c40383a3072e2a7454c8aa104e22a92009c01325a60b1c05840338e3200d428e847311ae153c00992d300662a6471c8a9501260f1c49885c7161600e2019c71911ae153c00992d30eaa0b0401b8c7b0b8e291c4ee8032802700d428e8473004e06cc00940398a9e00d428e8473006e2a6471c8a95058e024c0e989370d7e319c63d40378a9e235c38c8755058231ec7038a410d8a2972019c0350a3a11cc28585030d8e00cc969801d152a38e454c82c11c0d00ce0118149033a005c01a851d08e6004e28780331532423454a4005850e001416d800708e600d42c3851d15822afc2b18013152a1c8401c92d300920524335804b037603c447c8aad15860e1c161803702ae29845a7853500ca2ffc00e81291561012e01a851d000e2b0439082870b0e05a40d2819f155a2ffc1c382c30a6a17c44988c230462055c0828ab1158607745624049850e00e496980350a3a004c54a856308e61e2c0038ac1009605a40248bff0be20132024c04b00724b4c01a851d00262a542b184730b0e06dc0948aad00922ac2026c023071602ec83e80ef0caa19744a38941158a2d3c5dc88ed00ca1e8415082ad087a3b043938a9c80970a1c011803925a600d428e8013152a158c0038ac10b0e012c5ff85f1071605cc83e86550cba06ec4768ac480970a1c011803925a600d428e80071582004c54a87210ac611cc2c3861702522ac42f68049155a241411c8215026235845628ac3151a18a440388b71ada05b45308a63169e25544b0806502423f943d04049850e00d428e8007158217b40118721070e0b0c01b8065125a24c45dc8b0b165241a492a4039806a14740038ac100262a54390828708e6161c09981bf15622ab42f6838700722ffc054861700b606d40138bc11586148c0d78157119e1f3c54e8a8d14c20aac2058cb3049a0384552844d018a052201cc0350a3a004c54a8007158211cc2c381bf155a0e1c0998ab10ac60a1c00f80390176052433581a305b206ec15082eb11f22a640918ac2807300d428e84730b0e04cc5588013152a007c0038ac1037e2ab41c382870bda158c01c8ac50cd223b40dd8169034603bc0a4894104be2ee454e87a1087a0db201cc3870e4200d428e80eb020a052453081a305b225e415082eb0442072454c4013806a158c239878b050e14740038ac100ee2ab40098a8308aa04d435d88ed036a0524562810917fd004e14380350a3a001c560847304d62ac42f6871f00ee2ab45ec85630f161acc2c38013154a0dc401b803917fe006c05e83031afa22d44a380950f9100e628e8077155a0dc43c58617005a074456288c3020a112c61189b7093a0ac415e8a9d00e22a6201bc0350b0e14740b48179031606140a48bff04ce2a32009c0350a3a11cc03b8aad17b2001c56082870b0e00dc01c801302f2062c0a48bff005a46a201cc0350a3a11cc1c4837d17fe46f45504013806a147423981f917b20a1c0038ac1006e38ec1728a99054201dc556878b0d66161c0098bff0c2e00b40e8823d158a07140ed88c3050a2a82009c47303f22f6401b8e3b054200d428e826b156217b438f8077155a1e2c00d801300ca24c41998b0b184635f441e85c9054d00de01a851d08e609ac55885ed0e3e01dc556878b06c60e6c1c78bff1542006c0c587d7002620f45308a63169e35bc0328d7d056202ec54e81c10291004e40185c3100e41f4562800ba3760522002c007050e))) (q (q (ReplayFast.packedGroup 6 0xac455f8063153900f6006805d00f6147c556844b088e2b1454e81f7094d0086006805d00e201ec08380590a3e13bc40f807717fe2ab400f804b154a0dbc2f18039007a02dc5e3807d00aa1c042a592030a9a2b1401088c711922afc0978ab880430034038805d155a041c24e89bb1ade01848f88ab9003600845584055801a01ec08380590a3e13bc40f807717fe2ab400f804b154a0dbc2f180b7094e039c3848ac5157e01544638ab1093a006c26c407d801a0174038807b020e016428f84ef103e01dc5ff8aad003e012c552836f0bc600e405b8bc7116a01f424e8709137601546b78ab1003647c203ec00d116a01c402e807b155a0dbc08380590a3e007c277870103ee152c2a6869d157201844dd849d088e2a72030cd6f142242642cb806080ef1844027400980e21624004858680e71cdc307851880e30c5c01a80050a3a3602006c0e300190096012877080d700943fc4069804a1382006c00d00b9019e0f68bea80cb33040a140638f1a023202ec005062d016e2778c6a80af02848c640558dea14ec5f540538f32054a024c57f009101466b88148809f03640a4404d810a0522025c081029101260448148808b0d4c0a44043a3da0522020d153029100fe70f8148807b053c0a4403b8296052201cc14d029100de0a88148806711f40a4402f890e0522015c0cb029100a623c8148804f057c0a4402382c6052200fc6710291005e0b08148802b12040a4401383260522007c0570291001e0cc8148800b0a1c01a851d08e6001c0028ac10026003c55688d9002e2ffc1c4801505b6007c54a826b004e2ac40a48245004605d412f8a8306062a742b28aa50f32015414c401f850e00d428e801717fe004c0078aad000e2b04002801f25a60064114401f806a1474009800f155a00141628287002a0b6c0038ac108e6005c5ff838911b21c642c38565027e2ac4117801f03020f0c0288a8d1542010454c4027806a1474239826b1562091454185650346014c16c8029011604e41508bf115322a343aa84070302148200ac0350a3a004c0078aad000e2b042398287002e2ffc1c4800511b2063c0138a83002a2ac42a78243045e380c15082b3152a052454e80530f3222940fb90d5154a122440780431589005601a851d050e00140038ac10026003c5568473002e2ffc0138a83031e0e2438c858709d6135408e856100562a5428990b10b421bd401f85a70292005406681051589005616280350a3a29845318c2312f22c6c4aa89b71a662a6401e8015038a07841108aa1004633dc9348149151a2b0c0ca83d2804f15541648032802f00d428e8013001e2ab40038ac1000a0a1c23985870152005c16d8027156213ac26a81bd24164b4c67e8191066e2a5449b83870181009e46c854f004e4b4c0c883370192170c04d40278a9e23640138169033605240118659008a48745874027804e153c01a851d006e00bc15082bf099900de46c8719006a14745078a61008a2dbc05c8149154a2a841c88e10805f153c46c8719006a14746c58cdb18f6029435f86bd0eaa2b0c2818a990b8e20dc53180f5021e062431483d31519005e23980350b0e02a428e800715820014009800f155a236438c812b185e2ac400b8a95005a00bc5308b4f1636336c01b8a8309a606d42b281af074e04e45468aa115320afc0414037806a14742a982c900d61ecc0b481850ea61d545468ac305962a62017c0350a3a005c54a802d08e6161c0958ab1000e2b040028013001e2ab446c8719050e2dbc05c8aa515420e440ff90c9007646a496981690292154c0358023125a3bbc5dc9068802f00d428e84730b0e04ac558800715820014009800f155a236438c8287070e005c5308b6f017220fc5528aa10b8e07fc1e392d2802f1e8c2398035025608143a6851d156202a45a78b1b012634cc5418a9909a6009c0da8565051e00f45e083b701160d341a785490a861c22009c0350a3a001c560828708e6161c2f885ed0bd22ffc558812b05b5003e01a851d000e2b04002828708e6161c0078ab1002615347788bff002e2a0c08e802b027e2a5416d802f14c22c6c6998a990a1e068401f8148805f00d428e80071582001414384730b0e004c2a6800f1562005c541813f05b6235c01590b10dea1bec37b8ef117fe047454a838b09d61c64189883f239e2a944038aa1158a0e34066846f019e0d7a00bc473050e00d428e800f1562161c009854d1de22ffc26a84eb000a001c56087190aaa0b6c309826b2402144c54a801700020e2c16381b1151a05fc82d401388e600d42c3851d001e2ac426a84eb000a001c5608719050e004c5ff80a918fa04ac0de920b005e0b6c9698cfd11ae2a5484682c7153200dc0358931126e308c5ac8208806f00d42c380a90a3a001c5608005050e05a40c3810b04f22a341b18aa1008e08643238ac2802700d428e800f15620014239801325a600dc15a82c705822a7454a8a9919fa037201bc0350a3a003c558801325a611cc2c384d509d600140038ac10e320a1c01982db0aba184c13592010a262a5400b8001071601a40d88931151a0ccc5948c2302fe4162019c71911ae06340358931126e308c6338b590f66092c8224013800a00d428e800715821c6414384730b0e04742b0802b152a04fc16d88d71c0642340a48a9900a60242007c005006a) (ReplayFast.packedGroup 6 0x2ae401680c701424472000c00d00e2017403d8aad020e016400080031006001c1b1800900622b02003c0031006000402e807b00e2041c02c8007154a07e4015801317fe0e6c193912f005e0d72009c00d0006200c030807100ba01ec55680010a3e041c02c801f000e2a940158045153a005c562844f00722afc463849d136e308c4dd8d6f00262b048c18ab104d6059455c4013801a01ec28f84ef020e016400f804b155a01345da801a800f0034001880300c2017403d851f09de01c45568107000e004c5ff801515822f1c073807f007a2afc29d805500ca182400dcab100fa2ae200ac0031006018402e807b0a3e13bc0838809004202045628ab10aa648fc55f4013801a001c001880300c2000402e807b0a3e13bc0388aad020e0164063807703c62b0455c8809158a008c91f91a1157e07c44db4007801a000c401806100ba01ec28f84ef00e22ab408380590df600f40038bff018e013c03b860f03c617945608ab1157246844db831718461f542564007801a01c402e807b03ee2a7437d803d03d2000c401806100022ab408380071582004c010849d156226ec4db8317003635bc611871f1f69001e401810700b201ec28f801f09de001c05b85e3176a2ac413d801b1a0d001e006807b0a3e13bc556810704f6264c6b78d4b23e208fc00d854d00ca2ac2001c00100ba01ec28f8071000600540038ac1178e014c54e8009004a2a9401e8027016e175402a81e9068232d44d34027801a017403d800715822f1c0128aa5007a000400a800900e2041c02c851f09de01dc5ff8003003e2ab402185e315722ed4558801b0aa201f4041806f157e22d446488d50f162b1456188a910c202141d48124804b0034000801500ba001c560800900e201ec08380590a3e13bc03b8bff003e2ab4026804b00722ae45da8abf00fa2ac2004c00d00ba01c403d810700b2147c277807717fe014c5e3801f155a00241b1836f154a07e40158e3300720d7c9568e3b0052152417b82490612009c0eb8111008e0894219802504e5001e0068015000201c402e807b155a041c02c8013000e0d8c018c38906e22ffc55280c7064e07e41ae835f005f00a41844013801a01c402e810700b201ec28f801f155a22d446188db11b2233c5628ab9157e2b0c3ca88a90ac63adc5ec887b16a9001e0068013002a000c000807100ba041c02c807b0a3e007c5568031154a00ac0228a9d002e2b142278006802f00ac0fc801f0f2a0104017838f06c222cc92c8016806300340098015000600045568031158a001c011c00d00ba01ec28f879500e2041c02c801f155a10f4223803d11662a7437d800f053e014416683d9004500c62258006802b0034001805d00f62ab440f882510562b045628aa50026230c2258371000f00c424e4003801a0004038805d020e016403d851f003e2ab42c482a105920ac40308abf153a174c2f0881f104a20ac37b870500da003c6fa803f004e2b045628aa51c7601a421e80330026230c1b8830b0222091c0188057011e075c24c83b900d60fac056832e8003003402e807b0a3e01c4556810700b200242c480151582004c0038803104a20ac3828ac5154a112c1b886f7118600c424e849905420b2415883eb157e2a740078df5007e04bc019803b048e075c11d8001000600b48d1815b038500c64db8c230d6e0c5a003c061000d004e03d851f00e217e42fa8ab104d62ae2003c00d00ba00545608071020e016403d851f003e13bc5568037154a012c01c8abf006233f455880130aa62ffc07e83890036001c02f8a8c8063003402e807b155a0054560851f006e2a9401c8abf11b213bc08381f9255a129c3bd853b0f322b1454e844f00922ac4135803100e62ae45ff8555218226e466d80ff062d0126006805d00f6147c01b8aa500722afc083801515822ab4009855317fe006c03790c080732f643c592ac8027003402e807b0a3e13bc038810700b2007c02585e503f22ab400981ef073644bc5468ab9005218b446d855115520fc43a74037801a017400a8ac100f6147c2778071155a041c02c800906e200dc5ff801303de013c5468ab90bca183c46d8ab10aa2098c5ac89bd093a112c223803d158a2a745ec8048806f003402e8015158201c4083805900f6147c00f84ef155a17f404080211562154400d855315722afc003878b025e018c5468039006e016c54e80990d3636244588ac4804302042a6805d00f6147c277810704d61cdc0108ab9007a26e42aa8cb3157e1e2c0318067153a07a413d4081801a0174556810701022ac401089b9169e08fa040c05d00e2041c00d8491062d0086006805d00f62ab41b8851f020e09ac39b8ab9007a468200ac00d00e20174083805900f6147c00f84ef155a002440f8bc700ee2ffc03080810e0207e4552836f007a00845da860915622ae40e185510036020c45a88c911aa2b1456188b1002a08940378085955248bc550406f93722d3c03740838a2e01ba03ec8dd00f90206006807100ba01ec28f8053153a207c030810700b213bc03b8bff178e2ab40048589094e039c3848ac5157e14ec22788c700ca008455885d50c122ae40e1807d06c60dbc71d8aa505ee38cc1af81d7008e00a401d8cd90612000c112843302b501f600d80f7062d014e277805280c3003402e807b0a3e13bc55681070592)) (q (ReplayFast.packedGroup 3 0x241c3851d020e016400f80c7058601ec277807903de078c0f28aa50006200c37e8ac51562230c2fc801d200a34642a681eb0a96003c54e400780f614745ff8059000d0016038831708e600d40028009070a0c5c28e81070586062c00c8535023224c40f483331846002c55c85f7083a087c2cb8ac106ca039c55f400b80120e1428e8107003214d4498833323e202dc61183170586062c08c805909de010c56085fd0e421f5442092c3013e230c4018339157e2b14552878b00150026006851d155900060718000800f13bc40f80768007183c0084001801a01c402e810700b22ab40008169031606140c88bff151a) (q (ReplayFast.packedGroup 1 0x161c0388005006a147403d84ef062e2ffc004810700b2001c063801f15820e1c39087d500062ae408688db15624a8403a8a61157e2d3c19b40038e42) (ReplayFast.packedGroup 0 0x401a80030a3a2a52001c0710b12))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok63763 : (runProg 6 (evenMask 217) (s63763,get4 s63763 0) p63763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut.1 cut.2.2.1 cut.2.2.2
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1816 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1832 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1834 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1855 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1896 := (m.upC 36 0 [37, 4] (by decide))
  have Z1900 := (m.upC 36 0 [38, 4] (by decide))
  have Z1908 := (m.upC 36 1 [37, 38] (by decide))
  have Z1923 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3899 := (m.shareC 4 0 16 0 (by decide))
  have Z3907 := (m.shareC 4 0 52 0 (by decide))
  have Z3911 := (m.shareC 4 0 56 0 (by decide))
  have Z4242 := (m.outerC [2, 7, 37] (by decide))
  have Z4243 := (m.outerC [2, 7, 38] (by decide))
  have Z4244 := (m.outerC [2, 7, 41] (by decide))
  have Z4263 := (m.outerC [2, 11, 37] (by decide))
  have Z4264 := (m.outerC [2, 11, 38] (by decide))
  have Z4283 := (m.outerC [2, 13, 37] (by decide))
  have Z4284 := (m.outerC [2, 13, 38] (by decide))
  have Z4302 := (m.outerC [2, 14, 37] (by decide))
  have Z4303 := (m.outerC [2, 14, 38] (by decide))
  have Z4320 := (m.outerC [2, 19, 37] (by decide))
  have Z4321 := (m.outerC [2, 19, 38] (by decide))
  have Z4337 := (m.outerC [2, 21, 37] (by decide))
  have Z4338 := (m.outerC [2, 21, 38] (by decide))
  have Z4353 := (m.outerC [2, 22, 37] (by decide))
  have Z4354 := (m.outerC [2, 22, 38] (by decide))
  have Z4368 := (m.outerC [2, 25, 37] (by decide))
  have Z4369 := (m.outerC [2, 25, 38] (by decide))
  have Z4382 := (m.outerC [2, 26, 37] (by decide))
  have Z4383 := (m.outerC [2, 26, 38] (by decide))
  have Z4395 := (m.outerC [2, 28, 37] (by decide))
  have Z4396 := (m.outerC [2, 28, 38] (by decide))
  have Z4407 := (m.outerC [2, 31, 37] (by decide))
  have Z4408 := (m.outerC [2, 31, 38] (by decide))
  have Z4418 := (m.outerC [2, 35, 37] (by decide))
  have Z4419 := (m.outerC [2, 35, 38] (by decide))
  have Z4430 := (m.outerC [2, 37, 41] (by decide))
  have Z4431 := (m.outerC [2, 37, 42] (by decide))
  have Z4432 := (m.outerC [2, 37, 47] (by decide))
  have Z4433 := (m.outerC [2, 37, 49] (by decide))
  have Z4434 := (m.outerC [2, 37, 50] (by decide))
  have Z4435 := (m.outerC [2, 37, 55] (by decide))
  have Z4436 := (m.outerC [2, 37, 59] (by decide))
  have Z4437 := (m.outerC [2, 37, 61] (by decide))
  have Z4438 := (m.outerC [2, 37, 62] (by decide))
  have Z4439 := (m.outerC [2, 38, 41] (by decide))
  have Z4440 := (m.outerC [2, 38, 42] (by decide))
  have Z4441 := (m.outerC [2, 38, 47] (by decide))
  have Z4442 := (m.outerC [2, 38, 49] (by decide))
  have Z4443 := (m.outerC [2, 38, 50] (by decide))
  have Z4444 := (m.outerC [2, 38, 55] (by decide))
  have Z4445 := (m.outerC [2, 38, 59] (by decide))
  have Z4446 := (m.outerC [2, 38, 61] (by decide))
  have Z4447 := (m.outerC [2, 38, 62] (by decide))
  have Z4456 := (m.outerC [2, 42, 47] (by decide))
  have Z5038 := (m.outerC [13, 31, 37] (by decide))
  have Z5068 := (m.outerC [13, 37, 61] (by decide))
  have Z5139 := (m.outerC [14, 21, 37] (by decide))
  have Z5444 := (m.outerC [21, 22, 37] (by decide))
  have Z5459 := (m.outerC [21, 25, 37] (by decide))
  have Z5473 := (m.outerC [21, 26, 37] (by decide))
  have Z5524 := (m.outerC [21, 37, 49] (by decide))
  have Z5649 := (m.outerC [22, 37, 62] (by decide))
  have Z5698 := (m.outerC [25, 26, 37] (by decide))
  have Z5751 := (m.outerC [25, 37, 55] (by decide))
  have Z5753 := (m.outerC [25, 37, 61] (by decide))
  have Z5754 := (m.outerC [25, 37, 62] (by decide))
  have Z5840 := (m.outerC [26, 37, 49] (by decide))
  have Z5984 := (m.outerC [31, 37, 49] (by decide))
  have Z6039 := (m.outerC [35, 37, 49] (by decide))
  have Z6124 := (m.outerC [37, 49, 62] (by decide))
  intro h5 h9 h45 h67 h73 h81 h109 h117 h121
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u69 := (R u5 Z194 5)
  have u37 := Z1890
  have u101 := Z1891
  have u38 := (R u37 (R u5 Z1896 5) 37)
  have u39 := (R u37 (R u5 Z1900 5) 37)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u17 := (R u5 Z3899 5)
  have u53 := (R u5 Z3907 5)
  have u57 := (R u5 Z3911 5)
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u6 := (R u37 (R u5 (R u1 Z201 1) 5) 37)
  have u7 := (R u37 (R u5 (R u1 Z207 1) 5) 37)
  have u13 := (R u37 (R u5 (R u1 Z212 1) 5) 37)
  have u21 := (R u37 (R u5 (R u1 Z213 1) 5) 37)
  have good : Claims4 f s63763 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z2997 u121 121),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R (R Z986 u67 67) u81 81),Z3754,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,Z1530,Z2241⟩,⟨⟨Z396,Z3198,Z396,Z396⟩,⟨(R Z1173 u7 7),Z3884,(R Z1173 u7 7),(R Z1173 u7 7)⟩,Z1614,Z2455⟩,⟨⟨Z612,Z3308,Z612,Z612⟩,(R (R (R Z1278 u9 9) u17 17) u57 57),Z1855,(R u113 Z2614 113)⟩,⟨⟨Z789,Z3528,Z789,Z789⟩,Z1428,(R u41 Z2085 41),Z2796⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3034,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1015,Z3780,Z1015,Z1015⟩,Z1552,Z2267⟩,⟨⟨(R u66 Z496 66),Z3236,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1201,(R (R (R Z4368 u3 3) u38 38) u67 67),Z1201,Z1201⟩,Z1654,Z2483⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z3339,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,Z1333,(R u101 Z1951 101),Z2643⟩,⟨⟨Z811,Z3569,Z811,Z811⟩,Z1450,(R u105 Z2144 105),(R Z2839 u117 117)⟩⟩,⟨⟨⟨Z287,Z3078,Z287,Z287⟩,⟨Z1041,Z3828,Z1041,Z1041⟩,Z1574,Z2371⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3270,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1217,(R (R (R Z4436 u3 3) u38 38) u67 67),Z1217,Z1217⟩,Z1674,(R u49 Z2529 49)⟩,⟨⟨Z743,Z3432,Z743,Z743⟩,Z1385,(R u101 Z2015 101),Z2669⟩,⟨⟨Z828,Z3633,Z828,Z828⟩,Z1479,(R u41 Z2181 41),Z2887⟩⟩,⟨⟨⟨Z353,Z3135,Z353,Z353⟩,⟨Z1134,Z3862,Z1134,Z1134⟩,Z1592,(R (R Z2408 u39 39) u45 45)⟩,⟨⟨Z582,Z3292,Z582,Z582⟩,⟨Z1238,(R Z5444 u38 38),Z1238,Z1238⟩,(R Z1778 u97 97),(R u49 Z2577 49)⟩,⟨⟨Z773,Z3465,Z773,Z773⟩,Z1412,Z2063,Z2773⟩,⟨⟨(R u66 Z926 66),Z3691,(R u66 Z926 66),(R u66 Z926 66)⟩,Z1512,(R u105 Z2212 105),Z2966⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3006,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z999,Z3758,Z999,Z999⟩,Z1534,Z2255⟩,⟨⟨Z400,Z3202,Z400,Z400⟩,⟨Z1183,(R (R (R Z4263 u3 3) u38 38) u67 67),Z1183,Z1183⟩,Z1618,Z2459⟩,⟨⟨Z616,Z3313,Z616,Z616⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),Z1861,Z2626⟩,⟨⟨Z793,Z3534,Z793,Z793⟩,Z1432,Z2117,Z2818⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3044,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1022,Z3787,Z1022,Z1022⟩,Z1557,Z2329⟩,⟨⟨(R u66 Z500 66),Z3258,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨Z1205,(R (R (R Z4395 u3 3) u38 38) u67 67),Z1205,Z1205⟩,Z1659,Z2487⟩,⟨⟨Z704,Z3353,Z704,Z704⟩,Z1354,(R u101 Z1955 101),Z2647⟩,⟨⟨Z815,Z3578,Z815,Z815⟩,Z1454,(R u105 Z2148 105),Z2861⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3096,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z3832,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1578,Z2375⟩,⟨⟨Z548,Z3274,Z548,Z548⟩,⟨Z1221,(R (R (R Z4440 u3 3) u39 39) u67 67),Z1221,Z1221⟩,Z1731,Z2548⟩,⟨⟨(R Z749 u7 7),Z3437,(R Z749 u7 7),(R Z749 u7 7)⟩,Z1391,(R u101 Z2019 101),Z2673⟩,⟨⟨Z896,Z3642,Z896,Z896⟩,(R (R Z1492 u13 13) u21 21),(R u41 Z2185 41),Z2891⟩⟩,⟨⟨⟨(R (R Z376 u6 6) u7 7),Z3173,(R (R Z376 u6 6) u7 7),(R (R Z376 u6 6) u7 7)⟩,⟨Z1139,Z3866,Z1139,Z1139⟩,Z1602,Z2416⟩,⟨⟨Z587,Z3296,Z587,Z587⟩,⟨Z1242,(R Z5649 u38 38),Z1242,Z1242⟩,Z1815,(R u49 Z2587 49)⟩,⟨⟨Z777,Z3491,Z777,Z777⟩,Z1416,Z2067,Z2777⟩,⟨⟨Z936,Z3708,Z936,Z936⟩,Z1516,Z2229,Z2985⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3016,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1006,Z3762,Z1006,Z1006⟩,Z1538,Z2259⟩,⟨⟨Z404,Z3207,Z404,Z404⟩,⟨Z1188,(R (R (R Z4302 u3 3) u38 38) u67 67),Z1188,Z1188⟩,Z1635,Z2471⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z3322,(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1315,Z1884,Z2635⟩,⟨⟨Z797,Z3540,Z797,Z797⟩,Z1442,(R u41 Z2121 41),Z2822⟩⟩,⟨⟨⟨(R u66 Z183 66),(R Z3049 u121 121),(R u66 Z183 66),(R u66 Z183 66)⟩,⟨Z1030,Z3813,Z1030,Z1030⟩,Z1561,Z2348⟩,⟨⟨Z504,Z3262,Z504,Z504⟩,⟨Z1209,(R (R (R Z4418 u3 3) u38 38) u67 67),Z1209,Z1209⟩,Z1663,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,⟨⟨Z713,Z3394,Z713,Z713⟩,Z1359,(R u101 Z1959 101),Z2661⟩,⟨⟨Z819,Z3613,Z819,Z819⟩,Z1458,(R u105 Z2152 105),Z2865⟩⟩,⟨⟨⟨Z334,Z3101,Z334,Z334⟩,⟨(R (R Z1116 u6 6) u21 21),Z3854,(R (R Z1116 u6 6) u21 21),(R (R Z1116 u6 6) u21 21)⟩,Z1582,(R Z2379 u109 109)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3278,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1230,(R (R (R Z4444 u3 3) u39 39) u67 67),Z1230,Z1230⟩,(R u66 Z1770 66),(R u113 Z2552 113)⟩,⟨⟨Z758,Z3454,Z758,Z758⟩,Z1400,Z2048,Z2734⟩,⟨⟨(R (R Z906 u2 2) u17 17),Z3649,(R (R Z906 u2 2) u17 17),(R (R Z906 u2 2) u17 17)⟩,Z1500,(R u105 Z2198 105),Z2958⟩⟩,⟨⟨⟨Z381,Z3181,Z381,Z381⟩,⟨Z1145,Z3872,Z1145,Z1145⟩,Z1606,Z2426⟩,⟨⟨Z591,Z3300,Z591,Z591⟩,⟨Z1246,(R Z5754 u38 38),Z1246,Z1246⟩,(R (R Z1832 u67 67) u97 97),(R u49 Z2591 49)⟩,⟨⟨Z781,Z3506,Z781,Z781⟩,Z1420,Z2071,(R Z2781 u117 117)⟩,⟨⟨Z954,Z3715,Z954,Z954⟩,Z1522,Z2233,Z2989⟩⟩⟩,⟨⟨⟨⟨Z158,Z3030,Z158,Z158⟩,⟨Z1011,Z3767,Z1011,Z1011⟩,Z1548,Z2263⟩,⟨⟨Z472,Z3211,Z472,Z472⟩,⟨Z1197,(R (R (R Z4337 u3 3) u38 38) u67 67),Z1197,Z1197⟩,Z1648,Z2479⟩,⟨⟨Z687,Z3331,Z687,Z687⟩,Z1325,Z1888,Z2639⟩,⟨⟨Z807,Z3557,Z807,Z807⟩,Z1446,(R u41 Z2125 41),Z2832⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3074,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1037,Z3822,Z1037,Z1037⟩,Z1565,Z2367⟩,⟨⟨Z518,Z3266,Z518,Z518⟩,⟨Z1213,(R (R (R Z4432 u3 3) u38 38) u67 67),Z1213,Z1213⟩,Z1670,(R u49 Z2525 49)⟩,⟨⟨Z721,Z3413,Z721,Z721⟩,Z1380,(R u101 Z2005 101),Z2665⟩,⟨⟨Z823,Z3617,Z823,Z823⟩,Z1462,(R u41 Z2171 41),Z2879⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3105,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1120 u6 6) u21 21),Z3858,(R (R Z1120 u6 6) u21 21),(R (R Z1120 u6 6) u21 21)⟩,Z1588,Z2389⟩,⟨⟨Z567,Z3282,Z567,Z567⟩,⟨Z1234,(R (R Z4456 u3 3) u67 67),Z1234,Z1234⟩,Z1774,(R u113 Z2556 113)⟩,⟨⟨Z765,Z3460,Z765,Z765⟩,Z1408,(R (R Z2053 u38 38) u39 39),Z2752⟩,⟨⟨Z922,Z3654,Z922,Z922⟩,Z1506,(R u105 Z2208 105),Z2962⟩⟩,⟨⟨⟨Z387,Z3190,Z387,Z387⟩,⟨Z1166,Z3877,Z1166,Z1166⟩,Z1610,(R Z2431 u109 109)⟩,⟨⟨Z604,Z3304,Z604,Z604⟩,⟨Z1252,(R Z6124 u38 38),Z1252,Z1252⟩,Z1837,(R u113 Z2604 113)⟩,⟨⟨Z785,Z3512,Z785,Z785⟩,Z1424,Z2075,(R Z2785 u117 117)⟩,⟨⟨Z971,Z3743,Z971,Z971⟩,Z1526,Z2237,(R Z2993 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z2999,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R (R Z988 u67 67) u81 81),Z3755,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,Z1531,Z2242⟩,⟨⟨Z397,Z3199,Z397,Z397⟩,⟨(R (R Z1174 u7 7) u21 21),(R (R (R Z4242 u3 3) u38 38) u67 67),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,Z1615,Z2456⟩,⟨⟨Z613,Z3309,Z613,Z613⟩,(R (R (R Z1280 u9 9) u17 17) u57 57),Z1858,(R u113 Z2615 113)⟩,⟨⟨Z790,Z3530,Z790,Z790⟩,Z1429,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57),Z2805⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3035,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1017,Z3782,Z1017,Z1017⟩,Z1553,Z2268⟩,⟨⟨Z497,Z3244,Z497,Z497⟩,⟨Z1202,(R (R (R Z4369 u3 3) u39 39) u67 67),Z1202,Z1202⟩,Z1656,Z2484⟩,⟨⟨(R (R Z696 u6 6) u13 13),Z3341,(R (R Z696 u6 6) u13 13),(R (R Z696 u6 6) u13 13)⟩,Z1335,(R u101 Z1952 101),Z2644⟩,⟨⟨Z812,Z3572,Z812,Z812⟩,Z1451,(R u105 Z2145 105),Z2840⟩⟩,⟨⟨⟨Z288,Z3089,Z288,Z288⟩,⟨Z1070,Z3829,Z1070,Z1070⟩,Z1575,Z2372⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3271,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1218,(R (R (R Z4437 u3 3) u38 38) u67 67),Z1218,Z1218⟩,Z1675,(R u49 Z2530 49)⟩,⟨⟨(R (R Z745 u7 7) u13 13),Z3433,(R (R Z745 u7 7) u13 13),(R (R Z745 u7 7) u13 13)⟩,Z1387,(R u101 Z2016 101),Z2670⟩,⟨⟨Z829,Z3635,Z829,Z829⟩,(R (R Z1487 u13 13) u21 21),(R u41 Z2182 41),Z2888⟩⟩,⟨⟨⟨Z372,(R (R (R Z3156 u109 109) u117 117) u121 121),Z372,Z372⟩,⟨Z1135,Z3863,Z1135,Z1135⟩,Z1599,Z2413⟩,⟨⟨Z583,Z3293,Z583,Z583⟩,⟨Z1239,(R Z5459 u38 38),Z1239,Z1239⟩,Z1784,(R u49 Z2578 49)⟩,⟨⟨Z774,Z3467,Z774,Z774⟩,Z1413,Z2064,Z2774⟩,⟨⟨(R u66 Z928 66),Z3697,(R u66 Z928 66),(R u66 Z928 66)⟩,Z1513,Z2221,(R Z2971 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3007,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1001,Z3759,Z1001,Z1001⟩,Z1535,Z2256⟩,⟨⟨Z401,Z3204,Z401,Z401⟩,⟨Z1185,(R (R (R Z4264 u3 3) u39 39) u67 67),Z1185,Z1185⟩,Z1621,Z2460⟩,⟨⟨Z617,Z3316,Z617,Z617⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z1862,Z2628⟩,⟨⟨Z794,Z3536,Z794,Z794⟩,Z1433,(R u41 Z2118 41),Z2819⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3045,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1024,Z3789,Z1024,Z1024⟩,Z1558,Z2341⟩,⟨⟨Z501,Z3259,Z501,Z501⟩,⟨Z1206,(R (R (R Z4396 u3 3) u39 39) u67 67),Z1206,Z1206⟩,Z1660,(R u49 Z2490 49)⟩,⟨⟨Z707,Z3359,Z707,Z707⟩,Z1356,(R u101 Z1956 101),Z2648⟩,⟨⟨Z816,Z3589,Z816,Z816⟩,Z1455,(R u105 Z2149 105),Z2862⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3097,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1095,Z3845,Z1095,Z1095⟩,Z1579,(R Z2376 u109 109)⟩,⟨⟨Z557,Z3275,Z557,Z557⟩,⟨Z1224,(R (R (R Z4441 u3 3) u39 39) u67 67),Z1224,Z1224⟩,Z1745,(R u113 Z2549 113)⟩,⟨⟨Z753,Z3439,Z753,Z753⟩,Z1392,Z2028,Z2674⟩,⟨⟨Z898,Z3644,Z898,Z898⟩,Z1497,(R u41 Z2186 41),Z2892⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),Z3175,(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,⟨Z1142,Z3867,Z1142,Z1142⟩,Z1603,Z2417⟩,⟨⟨Z588,Z3297,Z588,Z588⟩,⟨Z1243,(R Z5698 u38 38),Z1243,Z1243⟩,Z1816,(R u49 Z2588 49)⟩,⟨⟨Z778,Z3493,Z778,Z778⟩,Z1417,Z2068,Z2778⟩,⟨⟨Z941,Z3710,Z941,Z941⟩,Z1519,Z2230,Z2986⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3018,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1008,Z3763,Z1008,Z1008⟩,Z1539,Z2260⟩,⟨⟨Z405,Z3208,Z405,Z405⟩,⟨Z1190,(R (R (R Z4303 u3 3) u39 39) u67 67),Z1190,Z1190⟩,Z1638,Z2473⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z3324,(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1316,Z1885,Z2636⟩,⟨⟨Z804,Z3542,Z804,Z804⟩,Z1443,(R u41 Z2122 41),Z2823⟩⟩,⟨⟨⟨Z184,(R Z3051 u121 121),Z184,Z184⟩,⟨Z1032,Z3814,Z1032,Z1032⟩,Z1562,(R (R Z2350 u38 38) u45 45)⟩,⟨⟨(R u66 Z505 66),Z3263,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨Z1210,(R (R (R Z4419 u3 3) u39 39) u67 67),Z1210,Z1210⟩,Z1664,Z2522⟩,⟨⟨Z716,Z3395,Z716,Z716⟩,Z1360,(R u101 Z1960 101),Z2662⟩,⟨⟨Z820,Z3614,Z820,Z820⟩,Z1459,(R u105 Z2153 105),Z2866⟩⟩,⟨⟨⟨Z335,Z3102,Z335,Z335⟩,⟨(R Z1117 u21 21),Z3855,(R Z1117 u21 21),(R Z1117 u21 21)⟩,Z1584,(R Z2380 u109 109)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3279,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1231,(R (R (R Z4445 u3 3) u39 39) u67 67),Z1231,Z1231⟩,Z1771,(R u113 Z2553 113)⟩,⟨⟨Z760,Z3455,Z760,Z760⟩,Z1401,Z2049,Z2745⟩,⟨⟨(R (R Z907 u2 2) u17 17),Z3651,(R (R Z907 u2 2) u17 17),(R (R Z907 u2 2) u17 17)⟩,Z1501,(R u105 Z2199 105),Z2959⟩⟩,⟨⟨⟨Z382,Z3182,Z382,Z382⟩,⟨Z1146,Z3874,Z1146,Z1146⟩,Z1607,Z2427⟩,⟨⟨Z592,Z3301,Z592,Z592⟩,⟨Z1247,(R Z5840 u38 38),Z1247,Z1247⟩,(R (R Z1833 u67 67) u97 97),Z2600⟩,⟨⟨Z782,Z3508,Z782,Z782⟩,Z1421,Z2072,(R Z2782 u117 117)⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z3716,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,Z1523,Z2234,Z2990⟩⟩⟩,⟨⟨⟨⟨Z159,Z3031,Z159,Z159⟩,⟨Z1012,Z3771,Z1012,Z1012⟩,Z1549,Z2264⟩,⟨⟨Z475,Z3223,Z475,Z475⟩,⟨Z1198,(R (R (R Z4338 u3 3) u39 39) u67 67),Z1198,Z1198⟩,Z1649,Z2480⟩,⟨⟨Z690,Z3333,Z690,Z690⟩,Z1329,Z1889,Z2640⟩,⟨⟨Z808,Z3561,Z808,Z808⟩,Z1447,(R u41 Z2126 41),Z2833⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3075,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1038,Z3823,Z1038,Z1038⟩,Z1568,Z2368⟩,⟨⟨Z519,Z3267,Z519,Z519⟩,⟨Z1214,(R (R (R Z4433 u3 3) u38 38) u67 67),Z1214,Z1214⟩,Z1671,(R u49 Z2526 49)⟩,⟨⟨Z722,Z3417,Z722,Z722⟩,Z1381,(R u101 Z2006 101),Z2666⟩,⟨⟨Z824,Z3618,Z824,Z824⟩,Z1463,(R u41 Z2172 41),Z2881⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3109,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1121 u6 6),Z3859,(R Z1121 u6 6),(R Z1121 u6 6)⟩,Z1589,Z2392⟩,⟨⟨Z573,Z3283,Z573,Z573⟩,⟨Z1235,(R Z5038 u38 38),Z1235,Z1235⟩,(R u66 Z1775 66),Z2574⟩,⟨⟨Z768,Z3462,Z768,Z768⟩,Z1409,(R (R Z2054 u38 38) u39 39),(R (R Z2755 u38 38) u53 53)⟩,⟨⟨(R u66 Z923 66),Z3656,(R u66 Z923 66),(R u66 Z923 66)⟩,Z1509,(R u105 Z2209 105),Z2963⟩⟩,⟨⟨⟨Z389,Z3192,Z389,Z389⟩,⟨(R (R Z1169 u7 7) u21 21),Z3879,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,Z1611,(R Z2434 u109 109)⟩,⟨⟨Z607,Z3305,Z607,Z607⟩,Z1253,Z1841,(R u113 Z2605 113)⟩,⟨⟨Z786,Z3514,Z786,Z786⟩,Z1425,Z2076,Z2787⟩,⟨⟨Z980,Z3745,Z980,Z980⟩,Z1527,Z2238,(R Z2994 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3004,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z989,Z3756,Z989,Z989⟩,Z1532,Z2243⟩,⟨⟨Z398,Z3200,Z398,Z398⟩,⟨Z1181,(R (R (R Z4243 u3 3) u39 39) u67 67),Z1181,Z1181⟩,Z1616,Z2457⟩,⟨⟨Z614,Z3310,Z614,Z614⟩,Z1281,Z1859,(R u113 Z2616 113)⟩,⟨⟨Z791,Z3531,Z791,Z791⟩,Z1430,(R u105 Z2101 105),(R (R Z2808 u39 39) u53 53)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3042,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1019,Z3783,Z1019,Z1019⟩,Z1554,Z2274⟩,⟨⟨Z498,Z3247,Z498,Z498⟩,⟨Z1203,(R (R (R Z4382 u3 3) u38 38) u67 67),Z1203,Z1203⟩,Z1657,Z2485⟩,⟨⟨(R Z697 u6 6),Z3351,(R Z697 u6 6),(R Z697 u6 6)⟩,Z1338,(R u101 Z1953 101),Z2645⟩,⟨⟨Z813,Z3575,Z813,Z813⟩,Z1452,(R u105 Z2146 105),Z2844⟩⟩,⟨⟨⟨Z289,Z3091,Z289,Z289⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z3830,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,Z1576,Z2373⟩,⟨⟨Z544,Z3272,Z544,Z544⟩,⟨Z1219,(R (R (R Z4438 u3 3) u38 38) u67 67),Z1219,Z1219⟩,Z1676,(R u49 Z2531 49)⟩,⟨⟨(R (R Z746 u7 7) u13 13),Z3434,(R (R Z746 u7 7) u13 13),(R (R Z746 u7 7) u13 13)⟩,Z1388,(R u101 Z2017 101),Z2671⟩,⟨⟨Z883,Z3639,Z883,Z883⟩,(R (R Z1490 u13 13) u21 21),(R u41 Z2183 41),Z2889⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u7 7),(R (R (R Z3157 u109 109) u117 117) u121 121),(R (R Z374 u6 6) u7 7),(R (R Z374 u6 6) u7 7)⟩,⟨Z1136,Z3864,Z1136,Z1136⟩,Z1600,Z2414⟩,⟨⟨Z585,Z3294,Z585,Z585⟩,⟨Z1240,(R Z5473 u38 38),Z1240,Z1240⟩,Z1792,(R u49 Z2579 49)⟩,⟨⟨Z775,Z3488,Z775,Z775⟩,Z1414,Z2065,Z2775⟩,⟨⟨(R u66 Z929 66),Z3703,(R u66 Z929 66),(R u66 Z929 66)⟩,Z1514,Z2223,Z2983⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3008,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1003,Z3760,Z1003,Z1003⟩,Z1536,Z2257⟩,⟨⟨Z402,Z3205,Z402,Z402⟩,⟨Z1186,(R (R (R Z4283 u3 3) u38 38) u67 67),Z1186,Z1186⟩,Z1625,Z2461⟩,⟨⟨Z647,Z3318,Z647,Z647⟩,Z1312,Z1863,Z2633⟩,⟨⟨Z795,Z3538,Z795,Z795⟩,Z1440,(R u41 Z2119 41),Z2820⟩⟩,⟨⟨⟨(R u66 Z181 66),(R Z3047 u121 121),(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1026,Z3792,Z1026,Z1026⟩,Z1559,Z2342⟩,⟨⟨(R u66 Z502 66),Z3260,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1207,(R (R (R Z4407 u3 3) u38 38) u67 67),Z1207,Z1207⟩,Z1661,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u53 53) u57 57)⟩,⟨⟨Z709,Z3392,Z709,Z709⟩,Z1357,(R u101 Z1957 101),Z2659⟩,⟨⟨Z817,Z3591,Z817,Z817⟩,Z1456,(R u105 Z2150 105),Z2863⟩⟩,⟨⟨⟨Z293,Z3099,Z293,Z293⟩,⟨Z1106,Z3848,Z1106,Z1106⟩,Z1580,(R Z2377 u109 109)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3276,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1228,(R (R (R Z4442 u3 3) u39 39) u67 67),Z1228,Z1228⟩,(R (R (R Z1756 u2 2) u33 33) u38 38),(R u113 Z2550 113)⟩,⟨⟨Z755,Z3451,Z755,Z755⟩,Z1394,Z2030,Z2679⟩,⟨⟨Z901,Z3645,Z901,Z901⟩,Z1498,Z2195,Z2946⟩⟩,⟨⟨⟨(R Z378 u7 7),Z3179,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨Z1143,Z3868,Z1143,Z1143⟩,Z1604,Z2418⟩,⟨⟨Z589,Z3298,Z589,Z589⟩,⟨Z1244,(R Z5751 u38 38),Z1244,Z1244⟩,Z1818,(R u49 Z2589 49)⟩,⟨⟨Z779,Z3498,Z779,Z779⟩,Z1418,Z2069,Z2779⟩,⟨⟨Z943,Z3712,Z943,Z943⟩,Z1520,Z2231,Z2987⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3019,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1009,Z3764,Z1009,Z1009⟩,Z1546,Z2261⟩,⟨⟨Z459,Z3209,Z459,Z459⟩,⟨Z1195,(R (R (R Z4320 u3 3) u38 38) u67 67),Z1195,Z1195⟩,Z1646,Z2474⟩,⟨⟨Z671,Z3326,Z671,Z671⟩,Z1318,Z1886,Z2637⟩,⟨⟨Z805,Z3543,Z805,Z805⟩,Z1444,(R u41 Z2123 41),Z2830⟩⟩,⟨⟨⟨Z185,Z3052,Z185,Z185⟩,⟨Z1033,Z3818,Z1033,Z1033⟩,Z1563,(R (R Z2354 u38 38) u45 45)⟩,⟨⟨(R Z508 u73 73),Z3264,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1211,(R (R (R Z4430 u3 3) u38 38) u67 67),Z1211,Z1211⟩,Z1668,(R u49 Z2523 49)⟩,⟨⟨Z718,Z3397,Z718,Z718⟩,Z1368,Z1976,Z2663⟩,⟨⟨Z821,Z3615,Z821,Z821⟩,Z1460,Z2169,Z2870⟩⟩,⟨⟨⟨Z336,Z3103,Z336,Z336⟩,⟨(R (R Z1118 u6 6) u21 21),Z3856,(R (R Z1118 u6 6) u21 21),(R (R Z1118 u6 6) u21 21)⟩,Z1586,Z2382⟩,⟨⟨Z565,Z3280,Z565,Z565⟩,⟨Z1232,(R (R (R Z4446 u3 3) u39 39) u67 67),Z1232,Z1232⟩,(R u66 Z1772 66),(R u113 Z2554 113)⟩,⟨⟨Z761,Z3456,Z761,Z761⟩,Z1402,Z2050,Z2747⟩,⟨⟨Z920,Z3652,Z920,Z920⟩,Z1502,(R u105 Z2200 105),Z2960⟩⟩,⟨⟨⟨Z384,Z3184,Z384,Z384⟩,⟨Z1147,Z3875,Z1147,Z1147⟩,Z1608,Z2428⟩,⟨⟨Z597,Z3302,Z597,Z597⟩,⟨Z1249,(R Z5984 u38 38),Z1249,Z1249⟩,(R (R Z1834 u67 67) u97 97),(R u113 Z2602 113)⟩,⟨⟨Z783,Z3509,Z783,Z783⟩,Z1422,Z2073,(R Z2783 u117 117)⟩,⟨⟨Z967,Z3719,Z967,Z967⟩,Z1524,Z2235,Z2991⟩⟩⟩,⟨⟨⟨⟨Z160,Z3032,Z160,Z160⟩,⟨Z1013,Z3776,Z1013,Z1013⟩,Z1550,Z2265⟩,⟨⟨Z478,Z3228,Z478,Z478⟩,⟨Z1199,(R (R (R Z4353 u3 3) u38 38) u67 67),Z1199,Z1199⟩,Z1650,Z2481⟩,⟨⟨(R (R Z692 u6 6) u13 13),Z3335,(R (R Z692 u6 6) u13 13),(R (R Z692 u6 6) u13 13)⟩,Z1330,(R u101 Z1908 101),Z2641⟩,⟨⟨Z809,Z3564,Z809,Z809⟩,Z1448,(R u41 Z2127 41),(R Z2834 u117 117)⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3076,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1039,Z3826,Z1039,Z1039⟩,Z1572,Z2369⟩,⟨⟨Z522,Z3268,Z522,Z522⟩,⟨Z1215,(R (R (R Z4434 u3 3) u38 38) u67 67),Z1215,Z1215⟩,Z1672,(R u49 Z2527 49)⟩,⟨⟨Z723,Z3422,Z723,Z723⟩,Z1382,(R u101 Z2007 101),Z2667⟩,⟨⟨Z826,Z3619,Z826,Z826⟩,Z1465,(R u41 Z2173 41),Z2883⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z3126 u45 45) u53 53) u57 57),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1122,Z3860,Z1122,Z1122⟩,Z1590,Z2401⟩,⟨⟨Z576,Z3284,Z576,Z576⟩,⟨Z1236,(R Z5068 u38 38),Z1236,Z1236⟩,(R u66 Z1776 66),Z2575⟩,⟨⟨Z771,Z3463,Z771,Z771⟩,Z1410,Z2061,Z2771⟩,⟨⟨Z924,Z3658,Z924,Z924⟩,Z1510,(R u105 Z2210 105),Z2964⟩⟩,⟨⟨⟨Z393,Z3195,Z393,Z393⟩,⟨(R (R Z1171 u7 7) u21 21),Z3881,(R (R Z1171 u7 7) u21 21),(R (R Z1171 u7 7) u21 21)⟩,Z1612,Z2435⟩,⟨⟨Z609,Z3306,Z609,Z609⟩,Z1254,Z1844,(R u113 Z2612 113)⟩,⟨⟨Z787,Z3515,Z787,Z787⟩,Z1426,Z2081,Z2792⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z3746,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,Z1528,Z2239,(R Z2995 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3005,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z992,Z3757,Z992,Z992⟩,Z1533,Z2254⟩,⟨⟨Z399,Z3201,Z399,Z399⟩,⟨Z1182,(R (R Z4244 u3 3) u67 67),Z1182,Z1182⟩,Z1617,Z2458⟩,⟨⟨Z615,Z3312,Z615,Z615⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),Z1860,(R u113 Z2617 113)⟩,⟨⟨Z792,Z3533,Z792,Z792⟩,Z1431,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),(R (R Z2813 u39 39) u53 53)⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3043,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨Z1020,Z3784,Z1020,Z1020⟩,Z1556,Z2275⟩,⟨⟨(R u66 Z499 66),Z3252,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨Z1204,(R (R (R Z4383 u3 3) u39 39) u67 67),Z1204,Z1204⟩,Z1658,Z2486⟩,⟨⟨Z701,Z3352,Z701,Z701⟩,Z1345,(R u101 Z1954 101),Z2646⟩,⟨⟨Z814,Z3577,Z814,Z814⟩,Z1453,(R u105 Z2147 105),Z2848⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3095,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z3831,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1577,Z2374⟩,⟨⟨Z545,Z3273,Z545,Z545⟩,⟨Z1220,(R (R (R Z4439 u3 3) u39 39) u67 67),Z1220,Z1220⟩,Z1677,(R u49 Z2532 49)⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z3436,(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,Z1389,(R u101 Z2018 101),Z2672⟩,⟨⟨Z894,Z3641,Z894,Z894⟩,(R (R Z1491 u13 13) u21 21),(R u41 Z2184 41),Z2890⟩⟩,⟨⟨⟨(R (R Z375 u6 6) u7 7),Z3158,(R (R Z375 u6 6) u7 7),(R (R Z375 u6 6) u7 7)⟩,⟨Z1137,Z3865,Z1137,Z1137⟩,Z1601,Z2415⟩,⟨⟨Z586,Z3295,Z586,Z586⟩,⟨Z1241,(R Z5524 u38 38),Z1241,Z1241⟩,(R (R (R Z1810 u3 3) u33 33) u39 39),(R u49 Z2586 49)⟩,⟨⟨Z776,Z3489,Z776,Z776⟩,Z1415,Z2066,Z2776⟩,⟨⟨(R Z931 u81 81),Z3707,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1515,Z2228,Z2984⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3009,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1005,Z3761,Z1005,Z1005⟩,Z1537,Z2258⟩,⟨⟨Z403,Z3206,Z403,Z403⟩,⟨Z1187,(R (R (R Z4284 u3 3) u39 39) u67 67),Z1187,Z1187⟩,Z1626,Z2470⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z3320,(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,Z1313,Z1877,Z2634⟩,⟨⟨Z796,Z3539,Z796,Z796⟩,Z1441,(R u41 Z2120 41),Z2821⟩⟩,⟨⟨⟨(R u66 Z182 66),(R Z3048 u121 121),(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1028,Z3810,Z1028,Z1028⟩,Z1560,Z2345⟩,⟨⟨(R u66 Z503 66),Z3261,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1208,(R (R (R Z4408 u3 3) u39 39) u67 67),Z1208,Z1208⟩,Z1662,(R u113 Z2506 113)⟩,⟨⟨Z710,Z3393,Z710,Z710⟩,Z1358,(R u101 Z1958 101),Z2660⟩,⟨⟨Z818,Z3594,Z818,Z818⟩,Z1457,(R u105 Z2151 105),Z2864⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3100,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1113,Z3853,Z1113,Z1113⟩,Z1581,(R Z2378 u109 109)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3277,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1229,(R (R (R Z4443 u3 3) u39 39) u67 67),Z1229,Z1229⟩,Z1768,(R u113 Z2551 113)⟩,⟨⟨Z756,Z3452,Z756,Z756⟩,Z1396,Z2047,Z2680⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z3647,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,Z1499,(R u105 Z2197 105),Z2957⟩⟩,⟨⟨⟨(R Z379 u6 6),Z3180,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1144,Z3869,Z1144,Z1144⟩,Z1605,Z2425⟩,⟨⟨Z590,Z3299,Z590,Z590⟩,⟨Z1245,(R Z5753 u38 38),Z1245,Z1245⟩,Z1827,(R u49 Z2590 49)⟩,⟨⟨Z780,Z3505,Z780,Z780⟩,Z1419,Z2070,Z2780⟩,⟨⟨Z945,Z3713,Z945,Z945⟩,Z1521,Z2232,Z2988⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3025 u57 57),Z141,Z141⟩,⟨Z1010,Z3765,Z1010,Z1010⟩,Z1547,Z2262⟩,⟨⟨Z471,Z3210,Z471,Z471⟩,⟨Z1196,(R (R (R Z4321 u3 3) u39 39) u67 67),Z1196,Z1196⟩,Z1647,Z2477⟩,⟨⟨Z683,Z3328,Z683,Z683⟩,Z1324,Z1887,Z2638⟩,⟨⟨Z806,Z3547,Z806,Z806⟩,Z1445,(R u41 Z2124 41),Z2831⟩⟩,⟨⟨⟨Z186,Z3073,Z186,Z186⟩,⟨Z1036,Z3820,Z1036,Z1036⟩,Z1564,Z2366⟩,⟨⟨Z512,Z3265,Z512,Z512⟩,⟨Z1212,(R (R (R Z4431 u3 3) u38 38) u67 67),Z1212,Z1212⟩,Z1669,(R u49 Z2524 49)⟩,⟨⟨Z719,Z3399,Z719,Z719⟩,Z1378,(R u101 Z2004 101),Z2664⟩,⟨⟨Z822,Z3616,Z822,Z822⟩,Z1461,Z2170,Z2876⟩⟩,⟨⟨⟨Z346,Z3104,Z346,Z346⟩,⟨(R (R Z1119 u6 6) u21 21),Z3857,(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,Z1587,Z2388⟩,⟨⟨Z566,Z3281,Z566,Z566⟩,⟨Z1233,(R (R (R Z4447 u3 3) u39 39) u67 67),Z1233,Z1233⟩,(R u66 Z1773 66),(R u113 Z2555 113)⟩,⟨⟨Z763,Z3458,Z763,Z763⟩,Z1407,(R (R Z2052 u38 38) u39 39),Z2749⟩,⟨⟨(R u66 Z921 66),Z3653,(R u66 Z921 66),(R u66 Z921 66)⟩,Z1503,(R u105 Z2207 105),Z2961⟩⟩,⟨⟨⟨Z385,Z3189,Z385,Z385⟩,⟨Z1148,Z3876,Z1148,Z1148⟩,Z1609,(R Z2430 u109 109)⟩,⟨⟨Z603,Z3303,Z603,Z603⟩,⟨Z1251,(R Z6039 u38 38),Z1251,Z1251⟩,(R (R Z1836 u67 67) u97 97),(R u113 Z2603 113)⟩,⟨⟨Z784,Z3510,Z784,Z784⟩,Z1423,Z2074,(R Z2784 u117 117)⟩,⟨⟨Z969,Z3721,Z969,Z969⟩,Z1525,Z2236,Z2992⟩⟩⟩,⟨⟨⟨⟨Z161,Z3033,Z161,Z161⟩,⟨Z1014,Z3778,Z1014,Z1014⟩,Z1551,Z2266⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3231,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1200,(R (R (R Z4354 u3 3) u39 39) u67 67),Z1200,Z1200⟩,Z1651,Z2482⟩,⟨⟨(R (R Z693 u6 6) u13 13),Z3337,(R (R Z693 u6 6) u13 13),(R (R Z693 u6 6) u13 13)⟩,Z1331,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2642⟩,⟨⟨Z810,Z3566,Z810,Z810⟩,Z1449,Z2143,(R Z2835 u117 117)⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3077,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1040,Z3827,Z1040,Z1040⟩,Z1573,Z2370⟩,⟨⟨Z531,Z3269,Z531,Z531⟩,⟨Z1216,(R (R (R Z4435 u3 3) u38 38) u67 67),Z1216,Z1216⟩,Z1673,(R u49 Z2528 49)⟩,⟨⟨Z724,Z3430,Z724,Z724⟩,Z1384,(R u101 Z2014 101),Z2668⟩,⟨⟨Z827,Z3620,Z827,Z827⟩,Z1466,(R u41 Z2174 41),Z2884⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R Z3131 u45 45) u53 53) u57 57),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1132,Z3861,Z1132,Z1132⟩,Z1591,(R (R Z2403 u39 39) u45 45)⟩,⟨⟨Z579,Z3291,Z579,Z579⟩,⟨Z1237,(R Z5139 u38 38),Z1237,Z1237⟩,(R u66 Z1777 66),(R u49 Z2576 49)⟩,⟨⟨Z772,Z3464,Z772,Z772⟩,Z1411,Z2062,Z2772⟩,⟨⟨(R u66 Z925 66),Z3690,(R u66 Z925 66),(R u66 Z925 66)⟩,Z1511,(R u105 Z2211 105),Z2965⟩⟩,⟨⟨⟨Z394,Z3196,Z394,Z394⟩,⟨(R (R Z1172 u7 7) u21 21),Z3883,(R (R Z1172 u7 7) u21 21),(R (R Z1172 u7 7) u21 21)⟩,Z1613,Z2450⟩,⟨⟨Z610,Z3307,Z610,Z610⟩,Z1255,Z1850,(R u113 Z2613 113)⟩,⟨⟨Z788,Z3527,Z788,Z788⟩,Z1427,Z2082,Z2794⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z3753,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,Z1529,Z2240,(R Z2996 u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p63763 ok63763)
