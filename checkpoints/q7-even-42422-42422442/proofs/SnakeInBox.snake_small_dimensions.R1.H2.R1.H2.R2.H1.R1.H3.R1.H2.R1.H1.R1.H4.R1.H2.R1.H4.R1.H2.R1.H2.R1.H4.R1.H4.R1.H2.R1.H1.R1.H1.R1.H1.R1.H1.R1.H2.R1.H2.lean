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
private def s56915 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 9445854497302006923448) (lf 1171593) (lf 1171593)) (node (lf 89464347826477860678565896) (lf 13691387920) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356244511) (lf 139103053717661)) (node (node (lf 114910844559497) (lf 70926620958785) (lf 114910844559497) (lf 114910844559497)) (lf 26941189365801) (lf 117111747322053) (lf 15906709733)) (node (node (lf 1286173) (lf 3522847) (lf 1286173) (lf 1286173)) (lf 101716973625493) (lf 14966972559) (lf 136904835670185)) (node (node (lf 123705863954585) (lf 3424597) (lf 123705863954585) (lf 123705863954585)) (lf 136902151184537) (lf 6376054807) (lf 2007157))) (node (node (node (lf 1188972293469110281) (lf 9445872513900345131228) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12483657899) (lf 13691699254) (lf 12483657899) (lf 12483657899)) (lf 106115691405471) (lf 140202833862815)) (node (node (lf 117110136348821) (lf 141304224686273) (lf 117110136348821) (lf 117110136348821)) (lf 35737416572945) (lf 15503794375) (lf 7986864231)) (node (node (lf 8117414157133615939724) (lf 3457325) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 101717107957927) (lf 132505178595473) (lf 139104127590573)) (node (node (lf 1351717) (lf 3408225) (lf 1351717) (lf 1351717)) (lf 138001528610995) (lf 1777753) (lf 136905641205941))) (node (node (node (lf 112710479126669) (lf 141304358953183) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577741) (lf 16913105020) (lf 130304007577741) (lf 130304007577741)) (lf 140200551833759) (lf 106389051217826615441096736)) (node (node (lf 14429659287) (lf 3514795) (lf 14429659287) (lf 14429659287)) (lf 132503030833321) (lf 99135754527527676485877768) (lf 9076870068535266164902)) (node (node (lf 8191075032088930599054) (lf 3506487) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 66524816023607) (lf 1761493) (lf 132507192058031)) (node (node (lf 30239724216359) (lf 3539303) (lf 30239724216359) (lf 30239724216359)) (lf 35738221977645) (lf 66526426767385) (lf 69826975162423))) (node (node (node (lf 113811198828687) (lf 70927023841377) (lf 113811198828687) (lf 113811198828687)) (lf 11142328850567662002214) (lf 141300197744817) (lf 843877)) (node (node (lf 84628054252200188107210772) (lf 3408153) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12215287987) (lf 14832771277) (lf 62129453998121)) (node (node (lf 35736342732825) (lf 3293509) (lf 35736342732825) (lf 35736342732825)) (lf 101717107974297) (lf 16443449557) (lf 70926083956785)) (node (node (lf 1035927981531660455) (lf 3375481) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 103916399599773) (lf 9150593986187708924056) (lf 1144050661371592886)))) (node (node (node (node (lf 1237135) (lf 140204713140411) (lf 1237135) (lf 1237135)) (node (lf 128104984289447) (lf 13691486236) (lf 128104984289447) (lf 128104984289447)) (lf 69823350956087) (lf 69825498701911)) (node (node (lf 7674638247921714299016) (lf 141304359002337) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 116561924391109) (lf 16443613413)) (node (node (lf 1279072875734892573) (lf 3309861) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 134702322458773) (lf 62128917192777) (lf 68727060930661)) (node (node (lf 88521223381137) (lf 3359063) (lf 88521223381137) (lf 88521223381137)) (lf 9150418326558640242840) (lf 103367511432038939215052822) (lf 66528306045013))) (node (node (node (lf 10268844169) (lf 9335178535360133824700) (lf 10268844169) (lf 10268844169)) (node (lf 1351112876781576228) (lf 13691781184) (lf 1351112876781576228) (lf 1351112876781576228)) (lf 140200686117047) (lf 140202699514015)) (node (node (lf 116560313417877) (lf 141303956119745) (lf 116560313417877) (lf 116560313417877)) (lf 97318524526761) (lf 15503909063) (lf 7986798631)) (node (node (lf 52231030431767) (lf 3408175) (lf 52231030431767) (lf 52231030431767)) (lf 7010591510958326464662) (lf 132506252353741) (lf 1080994217999302828)) (node (node (lf 55528894341157) (lf 3514795) (lf 55528894341157) (lf 55528894341157)) (lf 102816351084699) (lf 66526426882121) (lf 139104664330421))) (node (node (node (lf 112160656195725) (lf 141304358756543) (lf 112160656195725) (lf 112160656195725)) (node (lf 8707709976289488486564) (lf 15034073184) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9371810785588751483038) (lf 106390194929469984315408416)) (node (node (lf 118209782210711) (lf 3211529) (lf 118209782210711) (lf 118209782210711)) (lf 106114751733905) (lf 128107668906181) (lf 62129454243881)) (node (node (lf 1318945) (lf 3350935) (lf 1318945) (lf 1318945)) (lf 35737953542185) (lf 5973385285) (lf 140203773452495)) (node (node (lf 1324114369164148775) (lf 3309935) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 68723839311917) (lf 136903762043081) (lf 140204444672231))) (node (node (node (lf 44532435656713) (lf 70927023808577) (lf 44532435656713) (lf 44532435656713)) (lf 131403519221927) (lf 141300197695665) (lf 1876069)) (node (node (lf 101715631349911) (lf 3522841) (lf 101715631349911) (lf 101715631349911)) (lf 29140480991253) (lf 15906480325) (lf 132506789404841)) (node (node (lf 53330676293661) (lf 3260743) (lf 53330676293661) (lf 53330676293661)) (lf 136902151184567) (lf 14832803989) (lf 111225898279995991998988336)) (node (node (lf 57727112241161) (lf 3473785) (lf 57727112241161) (lf 57727112241161)) (lf 139101174472885) (lf 68725987057693) (lf 113643749955258445950943288)))) (node (node (node (node (lf 1630359) (lf 68727732084845) (lf 1630359) (lf 1630359)) (node (lf 6789194545579406164104) (lf 13691584552) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 34638576148511) (lf 1576329145255452758)) (node (node (lf 1220629) (lf 141304358969537) (lf 1220629) (lf 1220629)) (lf 62126769446959) (lf 1630279) (lf 16443547813)) (node (node (lf 121506572230805) (lf 3408169) (lf 121506572230805) (lf 121506572230805)) (lf 9002857884217955877012) (lf 1513262256791027728) (lf 1639378441600868452)) (node (node (lf 123705863938193) (lf 3195229) (lf 123705863938193) (lf 123705863938193)) (lf 1414197357364871227) (lf 14564384919) (lf 68727329300533))) (node (node (node (lf 13490135177) (lf 69827243729007) (lf 13490135177) (lf 13490135177)) (node (lf 11068532865974057410596) (lf 1687756) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 105015911309487) (lf 1144037465621381278)) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783081) (lf 48933166964745) (lf 16577798375)) (node (node (lf 10551960982613844549654) (lf 3522863) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 9076653868811560468630) (lf 123709085524113) (lf 69826572574823)) (node (node (lf 125905692598437) (lf 3391845) (lf 125905692598437) (lf 125905692598437)) (lf 9224227824150620029098) (lf 66526963769429) (lf 2023543))) (node (node (node (lf 11745239183) (lf 140203773386943) (lf 11745239183) (lf 11745239183)) (node (lf 8707709976289488437388) (lf 16644685944) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 96718788228421268288241712) (lf 141302345441441)) (node (node (lf 13745439023113) (lf 3408145) (lf 13745439023113) (lf 13745439023113)) (lf 7084346957107568115856) (lf 7969930299079227113608) (lf 66528037642341)) (node (node (lf 53328528793629) (lf 3473729) (lf 53328528793629) (lf 53328528793629)) (lf 66524279119913) (lf 7852499029) (lf 1144046262788341966)) (node (node (lf 127005338443943) (lf 3441009) (lf 127005338443943) (lf 127005338443943)) (lf 68723570810909) (lf 136904298930389) (lf 136905775440055))) (node (node (node (lf 1225023081257508872) (lf 70926889590897) (lf 1225023081257508872) (lf 1225023081257508872)) (lf 105015105904783) (lf 9445602264933595545776) (lf 7047258149)) (node (node (lf 7969822190145161576596) (lf 3473693) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93091568025198314593222676) (lf 8707854109071898083468) (lf 136905372803301)) (node (node (lf 53330676293649) (lf 3424585) (lf 53330676293649) (lf 53330676293649)) (lf 106115288703145) (lf 9003002018649834291348) (lf 141303419347121)) (node (node (lf 31339370061833) (lf 3219847) (lf 31339370061833) (lf 31339370061833)) (lf 103915996946589) (lf 123709890928845) (lf 113643749955257345633878072)))) (node (node (node (node (lf 22541666230281) (lf 68727329235005) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034123400) (lf 13691633710) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 69823216672799) (lf 140202833862871)) (node (node (lf 46732801187861) (lf 141304224751857) (lf 46732801187861) (lf 46732801187861)) (lf 62125695672361) (lf 127007486189767) (lf 7449944167)) (node (node (lf 121506572181645) (lf 3522857) (lf 121506572181645) (lf 121506572181645)) (lf 65424633159703) (lf 132505178595529) (lf 139104396091597)) (node (node (lf 123708011454617) (lf 3293535) (lf 123708011454617) (lf 123708011454617)) (lf 103916399648923) (lf 16577650887) (lf 139104933028069))) (node (node (node (lf 110512261177481) (lf 115457138711704186634616894) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125901) (lf 15302492260) (lf 130303739125901) (lf 130303739125901)) (lf 140200551866543) (lf 70925010329633)) (node (node (lf 10671562903) (lf 3350935) (lf 10671562903) (lf 10671562903)) (lf 132504104607919) (lf 99135754527527676485877828) (lf 16040911015)) (node (node (lf 122606352326799) (lf 3424565) (lf 122606352326799) (lf 122606352326799)) (lf 31339772813337) (lf 8855446076609906933904) (lf 1648386740367253606)) (node (node (lf 125355869667493) (lf 3359079) (lf 125355869667493) (lf 125355869667493)) (lf 35738222026797) (lf 66526426865689) (lf 66528440279127))) (node (node (node (lf 113811198713999) (lf 9408965512754617893054) (lf 113811198713999) (lf 113811198713999)) (node (lf 61027123585063) (lf 1144026467216113710) (lf 61027123585063) (lf 61027123585063)) (lf 96718788228420168508112928) (lf 9445746397716005191840)) (node (node (lf 31338296188937) (lf 3522833) (lf 31338296188937) (lf 31338296188937)) (lf 1466419) (lf 8560262142083443753096) (lf 66527500738601)) (node (node (lf 35736342749201) (lf 3178821) (lf 35736342749201) (lf 35736342749201)) (lf 66524816023577) (lf 7852433429) (lf 1144045712428351662)) (node (node (lf 12282355879) (lf 3539313) (lf 12282355879) (lf 12282355879)) (lf 106115557187741) (lf 136903762026649) (lf 140204310192311))) (node (node (node (lf 10035389090458612408328) (lf 70926889525313) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 8781505959783715651726) (lf 9445602263833815416992) (lf 7852564549)) (node (node (lf 102815008792731) (lf 3408159) (lf 102815008792731) (lf 102815008792731)) (lf 134702322573461) (lf 14027448463) (lf 136904835899561)) (node (node (lf 106113677910173) (lf 3178833) (lf 106113677910173) (lf 106113677910173)) (lf 136901614280873) (lf 7986683991) (lf 8892402629997261095088)) (node (node (lf 89464347826477860678582308) (lf 3359103) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7084401006900703232156) (lf 123709890863261) (lf 9445854497302812360920))))) (node (node (node (node (node (lf 1237129) (lf 9445854496202495295672) (lf 1237129) (lf 1237129)) (node (lf 101716168335525) (lf 13825605648) (lf 101716168335525) (lf 101716168335525)) (lf 69823350956091) (lf 139103053652125)) (node (node (lf 114910844690577) (lf 70926084087873) (lf 114910844690577) (lf 114910844690577)) (lf 35737416622125) (lf 125907840344261) (lf 16443580645)) (node (node (lf 51131384569877) (lf 3244321) (lf 51131384569877) (lf 51131384569877)) (lf 134702591025317) (lf 16040714383) (lf 9150666052579047833768)) (node (node (lf 106113677910161) (lf 3473749) (lf 106113677910161) (lf 106113677910161)) (lf 136901614182553) (lf 7986667591) (lf 68727597867109))) (node (node (node (lf 1188989885655154697) (lf 9445872513900345131196) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12483674283) (lf 13825916982) (lf 12483674283) (lf 12483674283)) (lf 140200686117051) (lf 140202699579599)) (node (node (lf 98966516727957) (lf 141304224555201) (lf 98966516727957) (lf 98966516727957)) (lf 62126769446953) (lf 127008023109831) (lf 7449927751)) (node (node (lf 8117414155484147122316) (lf 3506477) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105015777091735) (lf 123709085556937) (lf 130307497500845)) (node (node (lf 29140078370853) (lf 3440993) (lf 29140078370853) (lf 29140078370853)) (lf 105015911211163) (lf 53332287348809) (lf 136905641074869))) (node (node (node (lf 112711552868493) (lf 141304358953151) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 17047322750) (lf 103915460010125) (lf 103915460010125)) (lf 140200551768223) (lf 106390194929471084095537184)) (node (node (lf 118209782161559) (lf 3547567) (lf 118209782161559) (lf 118209782161559)) (lf 106114751766673) (lf 99135754527527676485861384) (lf 1908841)) (node (node (lf 8191210140627843104918) (lf 3359035) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 31339772715033) (lf 1753300) (lf 140203907735759)) (node (node (lf 56628003282983) (lf 3195245) (lf 56628003282983) (lf 56628003282983)) (lf 35738221977629) (lf 123709622509769) (lf 69826975031351))) (node (node (node (lf 927837191354318991) (lf 70927023841345) (lf 927837191354318991) (lf 927837191354318991)) (lf 1360147564766552102) (lf 141300197744801) (lf 23757373540)) (node (node (lf 84628054252196339615170568) (lf 3424537) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12483723443) (lf 15906513101) (lf 66527500509225)) (node (node (lf 53328528777241) (lf 3162439) (lf 53328528777241) (lf 53328528777241)) (lf 136901614297269) (lf 14564368533) (lf 111225898279995991999184976)) (node (node (lf 1384489) (lf 3408249) (lf 1384489) (lf 1384489)) (lf 139100906021021) (lf 1810525) (lf 1144050110474928310)))) (node (node (node (node (lf 1368207) (lf 16913490106) (lf 1368207) (lf 1368207)) (node (lf 101716705222821) (lf 13825703964) (lf 101716705222821) (lf 101716705222821)) (lf 35738356146207) (lf 53332690001951)) (node (node (lf 7674638256168252850316) (lf 141304359002305) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189333009) (lf 125358017413317) (lf 15906676933)) (node (node (lf 88521223397525) (lf 3162407) (lf 88521223397525) (lf 88521223397525)) (lf 9002857885867424759972) (lf 53331750363153) (lf 62129722662957)) (node (node (lf 106113677893785) (lf 3424599) (lf 106113677893785) (lf 106113677893785)) (lf 9150449853405433495704) (lf 14967054551) (lf 66528306044981))) (node (node (node (lf 11342585993) (lf 9445872510601273245884) (lf 11342585993) (lf 11342585993)) (node (lf 1351139265060642852) (lf 13825998912) (lf 1351139265060642852) (lf 1351139265060642852)) (lf 106115691307167) (lf 1144037465621446862)) (node (node (lf 1237015) (lf 141303419248833) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 1035945575865450695) (lf 6912794663)) (node (node (lf 1288063580436160534) (lf 3440943) (lf 1288063580436160534) (lf 1288063580436160534)) (lf 9076653869361651925158) (lf 123709085556881) (lf 1135039063399170220)) (node (node (lf 1315106069726691365) (lf 3539297) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 138001260109979) (lf 48934106505241) (lf 134705544077493))) (node (node (node (lf 112161729937549) (lf 140204578889967) (lf 112161729937549) (lf 112161729937549)) (node (lf 8707655931444491223180) (lf 15302508644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1581121) (lf 141302345490593)) (node (node (lf 14429905047) (lf 3227913) (lf 14429905047) (lf 14429905047)) (lf 132504104607913) (lf 128107668971721) (lf 66527500755017)) (node (node (lf 18144022470681) (lf 3375425) (lf 18144022470681) (lf 18144022470681)) (lf 35737953542169) (lf 7852466261) (lf 140203773452463)) (node (node (lf 1324114369164197927) (lf 3342703) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 68723839311901) (lf 119311441666201) (lf 140204444672215))) (node (node (node (lf 44533509398537) (lf 70927023743073) (lf 44533509398537) (lf 44533509398537)) (lf 105015240155279) (lf 141300197695649) (lf 7315726437)) (node (node (lf 119309428072601) (lf 3375389) (lf 119309428072601) (lf 119309428072601)) (lf 93089501971846011145191444) (lf 13758931085) (lf 136904835915977)) (node (node (lf 35736342700049) (lf 3342663) (lf 35736342700049) (lf 35736342700049)) (lf 101717107875993) (lf 16443416773) (lf 111225898279995991730552880)) (node (node (lf 26940786647049) (lf 3506553) (lf 26940786647049) (lf 26940786647049)) (lf 106115557073053) (lf 68725718556701) (lf 113643749955258445950812216)))) (node (node (node (node (lf 1630375) (lf 68727732084829) (lf 1630375) (lf 1630375)) (node (lf 8560118009301034123428) (lf 13825802280) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 34638576082975) (lf 1576329145255452702)) (node (node (lf 29139004497941) (lf 141304358904033) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688721) (lf 56630687899719) (lf 15369543845)) (node (node (lf 103914386186381) (lf 3424553) (lf 103914386186381) (lf 103914386186381)) (lf 9002857885867424645268) (lf 1513271052884049936) (lf 139104396091621)) (node (node (lf 123708011454621) (lf 3244381) (lf 123708011454621) (lf 123708011454621)) (lf 1414197357230645298) (lf 14967038151) (lf 68727329169461))) (node (node (node (lf 13490266249) (lf 69826975096895) (lf 13490266249) (lf 13490266249)) (node (lf 95119232770189) (lf 14228750420) (lf 95119232770189) (lf 95119232770189)) (lf 105015911309471) (lf 1144036915261587614)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (lf 97318524493969) (lf 44535120437257) (lf 15638257863)) (node (node (lf 1288081174635470870) (lf 3162419) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 1515577) (lf 132505178546321) (lf 62129856897071)) (node (node (lf 125906229469349) (lf 3424613) (lf 125906229469349) (lf 125906229469349)) (lf 9224227824150620029082) (lf 53332287332377) (lf 69827109511271))) (node (node (node (lf 13892722831) (lf 9445881521099734106334) (lf 13892722831) (lf 13892722831)) (node (lf 1433647) (lf 16913121404) (lf 1433647) (lf 1433647)) (lf 96718788228421268288241696) (lf 141302345375905)) (node (node (lf 31337759301641) (lf 3440913) (lf 31337759301641) (lf 31337759301641)) (lf 8855301943827497320616) (lf 8560226109437932765320) (lf 62129454227529)) (node (node (lf 18144022437905) (lf 3506497) (lf 18144022437905) (lf 18144022437905)) (lf 66524279119897) (lf 6241820693) (lf 1144046262788341934)) (node (node (lf 12282306727) (lf 3457393) (lf 12282306727) (lf 12282306727)) (lf 68723570745373) (lf 123709622493337) (lf 136905775308983))) (node (node (node (lf 1225023082331250696) (lf 70926889590881) (lf 1225023082331250696) (lf 1225023082331250696)) (lf 7010555477762724118670) (lf 9445602264933595545760) (lf 7852630117)) (node (node (lf 7969822186296669536392) (lf 3490077) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996995733) (lf 14027448519) (lf 132506789388489)) (node (node (lf 87046201075363972785569808) (lf 3457353) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 106115288703129) (lf 1761367) (lf 141303419314353)) (node (node (lf 57728186064937) (lf 3391869) (lf 57728186064937) (lf 57728186064937)) (lf 139100905971885) (lf 139103322218709) (lf 141303956299961)))) (node (node (node (node (lf 40133852274697) (lf 114852675792889672658419772) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118009301034107016) (lf 13825851438) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823216607263) (lf 123710025162911)) (node (node (lf 99516339658901) (lf 141304224751841) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605713) (lf 13893181639) (lf 7986815079)) (node (node (lf 121508719730837) (lf 3375405) (lf 121508719730837) (lf 121508719730837)) (lf 93696104730989123407855638) (lf 114912858284177) (lf 139104396091565)) (node (node (lf 123708011454609) (lf 3318163) (lf 123708011454609) (lf 123708011454609)) (lf 103916399583387) (lf 14430036119) (lf 139104933028053))) (node (node (node (lf 110512261243017) (lf 115457138711701987074490430) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915728511141) (lf 15436709990) (lf 103915728511141) (lf 103915728511141)) (lf 140200551866527) (lf 70925010313297)) (node (node (lf 100615985504407) (lf 3416479) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849681) (lf 99135164195684672269221896) (lf 16577781959)) (node (node (lf 105014032031887) (lf 3359031) (lf 105014032031887) (lf 105014032031887)) (lf 66524279136309) (lf 8855446076609772716176) (lf 1648386740300070958)) (node (node (lf 125356406538405) (lf 3424615) (lf 125356406538405) (lf 125356406538405)) (lf 35738222026781) (lf 66526963769417) (lf 66528440279095))) (node (node (node (lf 11745353871) (lf 2105473) (lf 11745353871) (lf 11745353871)) (node (lf 1360121175547961382) (lf 918834391621746740) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 106115691421873) (lf 9445746397716005126304)) (node (node (lf 48930482233353) (lf 3162391) (lf 48930482233353) (lf 48930482233353)) (lf 32439284441139) (lf 1695949) (lf 57731139051561)) (node (node (lf 53328528793617) (lf 3195205) (lf 53328528793617) (lf 53328528793617)) (lf 66524279021593) (lf 102762974726248130400518164) (lf 1974385)) (node (node (lf 127005875364007) (lf 3277173) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472891) (lf 136904298930377) (lf 135805189939383))) (node (node (node (lf 97317584773263) (lf 70926889394241) (lf 97317584773263) (lf 97317584773263)) (lf 8781505959783715618958) (lf 1613893) (lf 7852564517)) (node (node (lf 10604478619) (lf 3440927) (lf 10604478619) (lf 10604478619)) (lf 103916265447589) (lf 14966972615) (lf 128108474212521)) (node (node (lf 123705863954589) (lf 3244369) (lf 123705863954589) (lf 123705863954589)) (lf 136901614280857) (lf 5973401623) (lf 9445818464107209818288)) (node (node (lf 89464347790445215167578120) (lf 3383707) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1564735) (lf 139103322218653) (lf 9445854497302812360888))))) (node (node (node (node (node (lf 1368201) (lf 2056315) (lf 1368201) (lf 1368201)) (node (lf 128104447402149) (lf 13691453464) (lf 128104447402149) (lf 128104447402149)) (lf 35738356211759) (lf 1135028616360984732)) (node (node (lf 6493974569610265067656) (lf 141304359002361) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189365777) (lf 125908377215173) (lf 15638241477)) (node (node (lf 1279055281669775380) (lf 3178789) (lf 1279055281669775380) (lf 1279055281669775380)) (lf 134702591025301) (lf 8781650092566125265038) (lf 9150666052578913616040)) (node (node (lf 123705863954577) (lf 3490133) (lf 123705863954577) (lf 123705863954577)) (lf 9150449853405433594024) (lf 5839052823) (lf 68727597867093))) (node (node (node (lf 1188989886728896521) (lf 9445872513900345000124) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1417261) (lf 13691732026) (lf 1417261) (lf 1417261)) (lf 106115691372719) (lf 122609976598687)) (node (node (lf 116558702772373) (lf 141303956250849) (lf 116558702772373) (lf 116558702772373)) (lf 62125695639569) (lf 14430101703) (lf 7449927719)) (node (node (lf 8117414157133615890572) (lf 3522861) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 135802102669479) (lf 132505178579145) (lf 139104127393965)) (node (node (lf 55528357437477) (lf 3473761) (lf 55528357437477) (lf 55528357437477)) (lf 138001528610987) (lf 66526963769431) (lf 139104664461525))) (node (node (node (lf 112711552966797) (lf 141304358887647) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 14228766804) (lf 130303739076749) (lf 130303739076749)) (lf 9371810785588751548590) (lf 106390194929471084095471648)) (node (node (lf 12282224791) (lf 3383707) (lf 12282224791) (lf 12282224791)) (lf 132504104607917) (lf 128106595147973) (lf 66528037642343)) (node (node (lf 8191210140627843072142) (lf 3391803) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 66524279136297) (lf 1744981) (lf 140203907735727)) (node (node (lf 56628540153895) (lf 3244399) (lf 56628540153895) (lf 56628540153895)) (lf 68723839311925) (lf 136904298930391) (lf 65427854778423))) (node (node (node (lf 1187857) (lf 70927023808625) (lf 1187857) (lf 1187857)) (lf 97318524510351) (lf 141300197728441) (lf 1892581)) (node (node (lf 84628054252200188107210760) (lf 3473689) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12483739827) (lf 14027432077) (lf 136905372803303)) (node (node (lf 35736342732817) (lf 3211591) (lf 35736342732817) (lf 35736342732817)) (lf 106115288719529) (lf 14832804037) (lf 111225898279995991999184944)) (node (node (lf 22542605918217) (lf 3424633) (lf 22542605918217) (lf 22542605918217)) (lf 106115557138605) (lf 68725987057749) (lf 2039929)))) (node (node (node (node (lf 1630351) (lf 17047707834) (lf 1630351) (lf 1630351)) (node (lf 128104984289445) (lf 13691502622) (lf 128104984289445) (lf 128104984289445)) (lf 69823350956079) (lf 69825498701855)) (node (node (lf 7674638256168252850312) (lf 141304358969585) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 125358554284229) (lf 15906676901)) (node (node (lf 86322065875085) (lf 3326247) (lf 86322065875085) (lf 86322065875085)) (lf 9002857885867424759956) (lf 62127843385361) (lf 68727060930605)) (node (node (lf 123705863938201) (lf 3473751) (lf 123705863938201) (lf 123705863938201)) (lf 67624059232307) (lf 14564384967) (lf 66528305913909))) (node (node (node (lf 13490069641) (lf 2089087) (lf 13490069641) (lf 13490069641)) (node (lf 1351139265865973805) (lf 13691846728) (lf 1351139265865973805) (lf 1351139265865973805)) (lf 140200686117039) (lf 1008928926440472734)) (node (node (lf 30238650343447) (lf 9482770506747171700960) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526737) (lf 1646665) (lf 108203214782563847118569510)) (node (node (lf 1288081172622204950) (lf 3457327) (lf 1288081172622204950) (lf 1288081172622204950)) (lf 9076626847213796245654) (lf 132505178579089) (lf 1135037413527748780)) (node (node (lf 1315106070263562277) (lf 3162467) (lf 1315106070263562277) (lf 1315106070263562277)) (lf 138001260044443) (lf 66526426882073) (lf 1117027413064843444))) (node (node (node (lf 112161730035853) (lf 140204578824415) (lf 112161730035853) (lf 112161730035853)) (node (lf 8707709976289488486540) (lf 15436726374) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 35738356162593) (lf 141302345474257)) (node (node (lf 963870386419859607) (lf 3293449) (lf 963870386419859607) (lf 963870386419859607)) (lf 132503030800529) (lf 128107668906121) (lf 66527500754985)) (node (node (lf 18144022470673) (lf 3408193) (lf 18144022470673) (lf 18144022470673)) (lf 66524816023605) (lf 5973385237) (lf 131407143362735)) (node (node (lf 100617059377319) (lf 3375473) (lf 100617059377319) (lf 100617059377319)) (lf 33538661785629) (lf 136903762043033) (lf 140204444672183))) (node (node (node (lf 44533509529617) (lf 70927023743041) (lf 44533509529617) (lf 44533509529617)) (lf 131404458762415) (lf 141300197630113) (lf 7852597349)) (node (node (lf 6789122479188201341064) (lf 3391773) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93091568025198314593337380) (lf 14832738445) (lf 136904835915945)) (node (node (lf 53328528744465) (lf 3375433) (lf 53328528744465) (lf 53328528744465)) (lf 136901614297257) (lf 14295802005) (lf 111225898279994892218925104)) (node (node (lf 31338833158153) (lf 3539321) (lf 31338833158153) (lf 31338833158153)) (lf 139101174472877) (lf 1567320846489067604) (lf 113643491687329514818043960)))) (node (node (node (node (lf 891803995751956616) (lf 68727732019261) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 8560081976655523119240) (lf 13691617324) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 34638307647519) (lf 1576329145188270110)) (node (node (lf 46731190542357) (lf 141304358904001) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605737) (lf 179227241136199) (lf 9003074085041038983332)) (node (node (lf 121506572230797) (lf 3457321) (lf 121506572230797) (lf 121506572230797)) (lf 1499191) (lf 1513271053890756624) (lf 132507057823949)) (node (node (lf 106113677861009) (lf 3162463) (lf 106113677861009) (lf 106113677861009)) (lf 1414197357364863026) (lf 16577716439) (lf 64328208916533))) (node (node (node (lf 92919001391241) (lf 115457138711704186634747998) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739125925) (lf 14362968150) (lf 130303739125925) (lf 130303739125925)) (lf 140200551866551) (lf 1843297)) (node (node (lf 1252030385236410391) (lf 3252619) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 132503030849705) (lf 48933703852041) (lf 15638257831)) (node (node (lf 122606352326807) (lf 3375413) (lf 122606352326807) (lf 122606352326807)) (lf 35737953558581) (lf 132506252353681) (lf 69826572574767)) (node (node (lf 125906229502117) (lf 3457381) (lf 125906229502117) (lf 125906229502117)) (lf 1548349) (lf 66526426865737) (lf 69827109511255))) (node (node (node (lf 96217938927759) (lf 9445881521099197104318) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994343) (lf 17047339134) (lf 34637904994343) (lf 34637904994343)) (lf 96718788228421268288176160) (lf 9445746397716005191888)) (node (node (lf 48929945346057) (lf 3457297) (lf 48929945346057) (lf 48929945346057)) (lf 8855234388183685070992) (lf 8560262138234951729288) (lf 62129454227497)) (node (node (lf 35736342749209) (lf 3522881) (lf 35736342749209) (lf 35736342749209)) (lf 35737953443865) (lf 7852433477) (lf 1080995317645164718)) (node (node (lf 127005875314855) (lf 3482023) (lf 127005875314855) (lf 127005875314855)) (lf 106115557187765) (lf 136903762026697) (lf 140204310323415))) (node (node (node (lf 1225023082331373585) (lf 70926889590849) (lf 1225023082331373585) (lf 1225023082331373585)) (lf 8781505959783715651750) (lf 9445602264933595480224) (lf 7315693637)) (node (node (lf 7969822190145161576584) (lf 3522845) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99517816152213) (lf 14966989007) (lf 132506789388457)) (node (node (lf 88521357631641) (lf 3490121) (lf 88521357631641) (lf 88521357631641)) (lf 136902151184565) (lf 6376071255) (lf 9445818464107210014928)) (node (node (lf 57727649128457) (lf 3416479) (lf 57727649128457) (lf 57727649128457)) (lf 139100905971869) (lf 123709890928797) (lf 141303956185273)))) (node (node (node (node (lf 40134926016521) (lf 114852675792886373586534460) (lf 40134926016521) (lf 40134926016521)) (node (lf 102816082665643) (lf 13691682868) (lf 102816082665643) (lf 102816082665643)) (lf 106115691405495) (lf 140202833862863)) (node (node (lf 117108525703317) (lf 141304224751809) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 127008023060679) (lf 7047274567)) (node (node (lf 8117288054694580748428) (lf 3391789) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 93696104703966975552176150) (lf 132506252353743) (lf 132507057627309)) (node (node (lf 8265006124671624773784) (lf 3342687) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 105015911276715) (lf 16577650839) (lf 139104933028021))) (node (node (node (lf 900812294652559497) (lf 141304358985967) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 97318390243469) (lf 16107798640) (lf 97318390243469) (lf 97318390243469)) (lf 105015642808479) (lf 53332287299617)) (node (node (lf 118208171548823) (lf 3449251) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 99135754491495030974873608) (lf 16577781927)) (node (node (lf 122608365592731) (lf 3424567) (lf 122608365592731) (lf 122608365592731)) (lf 35737953558569) (lf 712789) (lf 140203907735783)) (node (node (lf 125356406571173) (lf 3457383) (lf 125356406571173) (lf 125356406571173)) (lf 68723570860085) (lf 53332287234073) (lf 66528440148023))) (node (node (node (lf 13892837519) (lf 70927023841401) (lf 13892837519) (lf 13892837519)) (node (lf 1360147563827028006) (lf 1026933978160726088) (lf 1360147563827028006) (lf 1360147563827028006)) (lf 106115691389089) (lf 9445746397715736690848)) (node (node (lf 84626873552489231146975240) (lf 3326231) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 168228903354419) (lf 1687756) (lf 66528037642313)) (node (node (lf 53330676293663) (lf 3227973) (lf 53330676293663) (lf 53330676293663)) (lf 106115288719541) (lf 14832836821) (lf 62129856946257)) (node (node (lf 15503581351) (lf 3252619) (lf 15503581351) (lf 15503581351)) (lf 103916399665325) (lf 136904298930329) (lf 1144050661371723990))) (node (node (node (lf 97317584773261) (lf 70926621089889) (lf 97317584773261) (lf 97317584773261)) (lf 8781505959233624260750) (lf 55531042054213) (lf 6778560549)) (node (node (lf 12483526811) (lf 3473695) (lf 12483526811) (lf 12483526811)) (lf 103916265447573) (lf 16040714439) (lf 136905372803273)) (node (node (lf 88521357598865) (lf 3162451) (lf 88521357598865) (lf 88521357598865)) (lf 106115288604825) (lf 6376054855) (lf 9445818464106941382832)) (node (node (lf 89464347826474012186542088) (lf 3441023) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356244535) (lf 139103053717709) (lf 9445854497302812229816))))) (node (node (node (node (node (lf 1630345) (lf 69827377979451) (lf 1630345) (lf 1630345)) (node (lf 101716705222823) (lf 13825671192) (lf 101716705222823) (lf 101716705222823)) (lf 35738356211743) (lf 1826911)) (node (node (lf 7674566190327676371080) (lf 141304359002353) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688749) (lf 125908377247941) (lf 15638241445)) (node (node (lf 1279072873855819796) (lf 3195173) (lf 1279072873855819796) (lf 1279072873855819796)) (lf 103915996881045) (lf 1712209) (lf 1941613)) (node (node (lf 123708011454623) (lf 3539285) (lf 123708011454623) (lf 123708011454623)) (lf 9150449853405433594008) (lf 7986667543) (lf 68727597867061))) (node (node (node (lf 1188989886728962057) (lf 9445872513899808129212) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 59927477723173) (lf 13825949754) (lf 59927477723173) (lf 59927477723173)) (lf 106115691372703) (lf 140202699579551)) (node (node (lf 116560313385109) (lf 141303956250817) (lf 116560313385109) (lf 116560313385109)) (lf 62126769446929) (lf 15503843527) (lf 7986798663)) (node (node (lf 1302559) (lf 3359023) (lf 1302559) (lf 1302559)) (lf 135802102669463) (lf 114912724066449) (lf 1135039063399366828)) (node (node (lf 55528894308389) (lf 3490145) (lf 55528894308389) (lf 55528894308389)) (lf 138001528610971) (lf 53332287348761) (lf 139104664461493))) (node (node (node (lf 94568470151309) (lf 141304358887615) (lf 94568470151309) (lf 94568470151309)) (node (lf 6936768500368374268044) (lf 14362984534) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 9371810785588751548574) (lf 106390194929471083827036192)) (node (node (lf 14429708439) (lf 3178761) (lf 14429708439) (lf 14429708439)) (lf 132503030833297) (lf 128107668906183) (lf 62129454243913)) (node (node (lf 8191210140077751713934) (lf 3522875) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 66524279136281) (lf 6241853525) (lf 132507191861423)) (node (node (lf 56628540203047) (lf 3285391) (lf 56628540203047) (lf 56628540203047)) (lf 35738221912093) (lf 123709622509721) (lf 13798732086115580952630))) (node (node (node (lf 26940249612297) (lf 70927023808609) (lf 26940249612297) (lf 26940249612297)) (lf 105015240155303) (lf 106115288670369) (lf 1884388)) (node (node (lf 84628054252200188107194376) (lf 3490073) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 33538661834789) (lf 14832738501) (lf 132506789404873)) (node (node (lf 53328528777233) (lf 3227975) (lf 53328528777233) (lf 53328528777233)) (lf 106115288719513) (lf 16443482325) (lf 111225344864161882050265136)) (node (node (lf 31338833174537) (lf 3449251) (lf 31338833174537) (lf 31338833174537)) (lf 106115557138589) (lf 53332555767837) (lf 113643749955258445950943320)))) (node (node (node (node (lf 1368215) (lf 2072701) (lf 1368215) (lf 1368215)) (node (lf 128105521225897) (lf 13825720350) (lf 128105521225897) (lf 128105521225897)) (lf 69823350956063) (lf 69825364418591)) (node (node (lf 7674638256168252833928) (lf 141304358969569) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 125358554316997) (lf 16443547845)) (node (node (lf 103914386186389) (lf 3375401) (lf 103914386186389) (lf 103914386186389)) (lf 9002839869819446395028) (lf 62128917192721) (lf 68726792429613)) (node (node (lf 106113677893777) (lf 3490135) (lf 106113677893777) (lf 106113677893777)) (lf 1414164371881812018) (lf 16577667287) (lf 68727329300565))) (node (node (node (lf 11342651529) (lf 70927023726687) (lf 11342651529) (lf 11342651529)) (node (lf 1351139265865949220) (lf 13826064456) (lf 1351139265865949220) (lf 1351139265865949220)) (lf 140200686117023) (lf 1144037465621446814)) (node (node (lf 47830836387863) (lf 9482770506747171700928) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849709) (lf 44535120453641) (lf 16040927463)) (node (node (lf 1288081174635479071) (lf 3506479) (lf 1288081174635479071) (lf 1288081174635479071)) (lf 9076653869361651826838) (lf 132506252353737) (lf 1957999)) (node (node (lf 99517413531813) (lf 3309923) (lf 99517413531813) (lf 99517413531813)) (lf 7010609527555859234970) (lf 53332287332425) (lf 1135041811574325428))) (node (node (node (lf 10671497359) (lf 140204310388927) (lf 10671497359) (lf 10671497359)) (node (lf 8707709974640019669132) (lf 16107815024) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 96716463925156082222497824) (lf 141302345474209)) (node (node (lf 1253401) (lf 3375377) (lf 1253401) (lf 1253401)) (lf 132504104607889) (lf 8560262142083443769540) (lf 57731273269289)) (node (node (lf 35736342749213) (lf 3440961) (lf 35736342749213) (lf 35736342749213)) (lf 31339638497305) (lf 6241820741) (lf 140203773255855)) (node (node (lf 11745435815) (lf 3408241) (lf 11745435815) (lf 11745435815)) (lf 68723570810925) (lf 123709622493385) (lf 136905775440087))) (node (node (node (lf 1225005489071464456) (lf 70927023611969) (lf 1225005489071464456) (lf 1225005489071464456)) (lf 131403519221903) (lf 7121298999747529801888) (lf 7047258181)) (node (node (lf 7969714099905612644488) (lf 3440925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93091568007182266614972436) (lf 15906480269) (lf 128108608430249)) (node (node (lf 53330676293657) (lf 3408201) (lf 53330676293657) (lf 53330676293657)) (lf 136901614297241) (lf 16443416725) (lf 141303419363505)) (node (node (lf 57727112224777) (lf 3187075) (lf 57727112224777) (lf 57727112224777)) (lf 139101174472861) (lf 1567320846489067548) (lf 113643749955258445145505848)))) (node (node (node (node (lf 1122313) (lf 68727329366109) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 13825835052) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823216672815) (lf 123710025162959)) (node (node (lf 46732801155093) (lf 141304358772929) (lf 46732801155093) (lf 46732801155093)) (lf 26941055115281) (lf 118211393167559) (lf 1892455)) (node (node (lf 121506840682645) (lf 3506473) (lf 121506840682645) (lf 121506840682645)) (lf 65425170161703) (lf 123709085573321) (lf 132507057823917)) (node (node (lf 123705863905425) (lf 3244383) (lf 123705863905425) (lf 123705863905425)) (lf 103916399648939) (lf 14967038103) (lf 13724936101521842143284))) (node (node (node (lf 110511187435657) (lf 115457138711704186634747966) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460059277) (lf 15034056800) (lf 103915460059277) (lf 103915460059277)) (lf 105015911243935) (lf 53332689952801)) (node (node (lf 1252047979033067543) (lf 3318163) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 106114751783057) (lf 57729796874249) (lf 16577847527)) (node (node (lf 105014166282383) (lf 3391797) (lf 105014166282383) (lf 105014166282383)) (lf 31339772813353) (lf 8855446076609906966728) (lf 69826438291503)) (node (node (lf 98967590600869) (lf 3506533) (lf 98967590600869) (lf 98967590600869)) (lf 35738222026805) (lf 48933972287513) (lf 69827109511223))) (node (node (node (lf 113810124972175) (lf 9445881518900173848766) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026184060967) (lf 927837190413991952) (lf 61026184060967) (lf 61026184060967)) (lf 96718788228421268019740704) (lf 8302034753247350751392)) (node (node (lf 31337759285257) (lf 3490065) (lf 31337759285257) (lf 31337759285257)) (lf 8855301943827363070096) (lf 8560262142083443769480) (lf 66527500738633)) (node (node (lf 53328528793625) (lf 3547567) (lf 53328528793625) (lf 53328528793625)) (lf 66524816023593) (lf 5704818709) (lf 1144046262788145326)) (node (node (lf 15503532199) (lf 3506545) (lf 15503532199) (lf 15503532199)) (lf 106115557187757) (lf 119311307448473) (lf 140204310323383))) (node (node (node (lf 10035389090458612408328) (lf 70926889525345) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 8781442908838841073806) (lf 9445602264933327044768) (lf 7315693605)) (node (node (lf 7969822190145161560200) (lf 3359007) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 134702322573477) (lf 16040730831) (lf 136904835899593)) (node (node (lf 88521357631633) (lf 3539273) (lf 88521357631633) (lf 88521357631633)) (lf 101716973658265) (lf 5973401671) (lf 9445818464107210014896)) (node (node (lf 89462576903014139050622984) (lf 3506557) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 139100905906333) (lf 139103322218701) (lf 141303956054201)))) (node (node (node (node (lf 40134926082057) (lf 139105067245789) (lf 40134926082057) (lf 40134926082057)) (node (lf 11678351531) (lf 13825900596) (lf 11678351531) (lf 11678351531)) (lf 106115691405487) (lf 123710025097375)) (node (node (lf 117110136316053) (lf 141304224686305) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672337) (lf 14430052551) (lf 7047274535)) (node (node (lf 8117414157133615939732) (lf 3440941) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 93696104730989123407757334) (lf 123709085573265) (lf 139104127590605)) (node (node (lf 8265006124671624773776) (lf 3375457) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911276699) (lf 9076798002144061472918) (lf 136905641205973))) (node (node (node (lf 95118293082253) (lf 141304358953199) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 16644669560) (lf 103915728511117) (lf 103915728511117)) (lf 140200551833775) (lf 106390194929471084095537232)) (node (node (lf 12282175639) (lf 3482023) (lf 12282175639) (lf 12282175639)) (lf 97318390276241) (lf 99135754527523827993837576) (lf 15503777959)) (node (node (lf 7010483411371519295630) (lf 3473719) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35737953558553) (lf 22683500628) (lf 132507192058063)) (node (node (lf 1368103) (lf 3506535) (lf 1368103) (lf 1368103)) (lf 33539064438813) (lf 66526963769369) (lf 69826975162455))) (node (node (node (lf 13892968591) (lf 70927023841393) (lf 13892968591) (lf 13892968591)) (node (lf 1360147564766560303) (lf 1117018065738858596) (lf 1360147564766560303) (lf 1360147564766560303)) (lf 141300197744825) (lf 9445746396616225063072)) (node (node (lf 84628054144109948558278664) (lf 3375385) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 102816619602099) (lf 14027432133) (lf 66528037642281)) (node (node (lf 18143888220177) (lf 3260741) (lf 18143888220177) (lf 18143888220177)) (lf 101717107974313) (lf 14564368581) (lf 62129722499121)) (node (node (lf 15503646887) (lf 3277175) (lf 15503646887) (lf 15503646887)) (lf 139100906021045) (lf 9150593986187843141784) (lf 1144050661371723958))) (node (node (node (lf 114909770817677) (lf 70926621089857) (lf 114909770817677) (lf 114909770817677)) (lf 1450033) (lf 178127595274309) (lf 107598678076773038304034852)) (node (node (lf 12483543195) (lf 3490079) (lf 12483543195) (lf 12483543195)) (lf 134702859493557) (lf 16040845519) (lf 136905372803241)) (node (node (lf 106113677910169) (lf 3391829) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184553) (lf 7986733143) (lf 9445818463007429755056)) (node (node (lf 89464347826477860678582280) (lf 3539327) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356244527) (lf 121510330736797) (lf 9187586568371679461560))))))
set_option maxRecDepth 524288 in
private def p56915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2745a683e714720dcc3d5831296f71374029803f16f6282404681510a0e14840968a3d11ee23144cf864710b621f443b8a3f14820e041f684789727150451a860b0166101c0ae8b92970328042a180c11736285402681a5169a026c51c80ef01da19942e68373147628fc51487bb17012e7656084569737150c0608a4509ba014c01f8b7b141202340a885e70a0e148451e8b8714522ca451f887d0c9226844d188bb117a23b44f28107173315643f84b87880e2e1a55ec4dd1402014c28f808d0ede150c51a85d301662e5c50a804d034a02745a685f5147203dc5b186570cbe19941b98a3f0c0e216c51d8a290f7a2b1c2498abc972f00fc16182ad141228a450c814f080e2e5612d812b172324b44ea88fc8edf129406086170b8e0054282859f0cba1ae4134876f107e1d4a5c6cb8d0a8228d40598b91029206540cb8a29146e101c3058b9382562c5447d885b110621ec44088bd147a290451f893d167a1e6c2ec831f0f621fe25c8c0b309ba014c5bc80870a3e28dc3058b7b142a069451c86651476124c3e28589131622f447d8b0b0266286420382b714512e3626e80530342150c52284a5018200545c68149031206540cb8a09145228dc2f3840716e22db450a83b507760f2c5128a4116f60944123871b043a28f450c8883163b2c7412d4b8f961e249a5bdc2c716f628f25c6c4dd00a60c540f18b79010e141c290851f147a28dc5bd8a15034a28e43328a3b03c20adc514840702ba220c22b894f12a2254c45e88bf118225c44e989a717171dac32486a31713153c25c4b7b855a0b0c50c8b7b14512e1e44184570c92254c5c2c9a9134d2e0e3cc882a9703101c0ae888108ae2dfe56087ee96fb279c4f24b7b882a096c0ae8883163b24b458e845696f3021427c808e96ef2c3c49d4b7586e62dce07b859101d92dc62038b6f878e2db6084844f15572aac4764b5f8e061a525abc1510c1604b42c48b5591f6279c4c54b21832e2c825a7c01f16c200740f281ed03d6049c00b85a1169e2d5426d8a0316ae150c52280c10b6a16bc5288a490a56065c04380ef01ea2ca4028837b1456286c50f80a9080e17e412d865f124e216c44d88c514a6252c5acc3c508a12d5e5aa84db0a8215145238b5f0b4617c45244b5589ba28045ac80530a8229142d78b56969f16845a784db09da280c0218041142e068c50f8b550a86291406085b50b5e2944524837b16a7065c07a4b4f8b4213745008b4f0a86291425280c10b6a16bc51f8a370c2e065c28f865d0b3e1fcc07a4b4f89ba280402985a10a8228d45a585750b4628dc0cb851f011a2d8c5a68b53141201342f982c70586290451e8a2910f22d3a5b1c09f16c52dae39a8b6984ba1dac5b3c92716cb27ec4e64b6386f603da5b0ca0509b6281a5afc5a1148a15045ac84db1406291c2d185a914922944295819715d62d7632b8b5b911e18ca5acc4dd140228d402985a316af28dc0cb851f010d2d5604f85410b422d4426d84eb148e15c42d487a314a12d4e2a08b5109b6280c50f80430346285a5a8c5a109ba01245048a35169615d42d18a37032e147c32f885b115228a45a7c14f16292d365008a1d007e068c50a4a45948a136c5194b4b947e16a451a4a6794ce24525a4c49d0066135a5a3c97113ce27425a2c3f50f3a20aa5a1c1910a56197a5a0c17b0c42196259fc6e90dea199a59ec6e50de2199a59dc5250906134a59cc2cb04312cde213832e966b0df407a4b338dde134c26b8b318abe123a597c41f055609d610e8274965b225c30c865896571eac0d9831287c7049408e83e301fd2ca62e68b27870203d2592c4fb09e6195a591c0b9005e2c862e980ee963f235458ec9d512a12c6e4fd88f6963317442e28542962f17242ea8542892f125c2e484ce962b02cc20381311627115c588c8f7161f27ec4a54b0d815e054c0964b0b816610540994b09823a04941ec80fe960f1f243758800960b08cc1104b0382d20f0c580c45305e2253457fc9f5126d2bf637c8afb8f421ffa57cc4a90026199c37c8af78ffe1a4410b4af589be123a579c1d3065d2bc60378aef91ee27ec4674aed8f4622a42e887fc95d714ac2f885d10cbd2ba6547807095cf01c454784c095cb064c0924ae38be2173c2b84ae18a5a120425086e7005a134a56fc08f0002022a56ec91515b727544f44ad980a2022256bc8d115ab27d448e4ad38942134a568c9890b112b3e48f8acd95120802565c9e50fdd2b263da87ee958f0d04562c7bd0fdd2b0e2298ac19542279255fc7ef157b16244f089fb13112aee25f8ab9922e25d64d4897494ff29fc41d49ab918626aa55bc2c1035e094255ac73d110f221c3ba4ab393aa2352558c6e90e822abe15a8778955b2474555c9f512992aa61f48aa7914220aa552c20108ae2a8e4898aa193ce253a54fc03309a52a762e584d09537192454cc8d513aa269254bc2cf14e12a560b4835708b12a4e44f865e952301dc25e8a8f92e22a364f388d29517234c544c9e712252a1e0838a8591a22a0e4fa88ec950327ec4a14a7f933e29f64fd89f894f722fc4904a79820a24844ea88f094ef191c2618a75934629ce4f3897094e30fa4450871910561384537c77f0d5e1dea536c3f304a129ae392825094d325cc533c9d511c9299613b8a6384f6107c1104a61857e093411180510029) (q (ReplayFast.packedGroup 6 0x56443f8b1497bf137424d8543148a2f6406085cb0a0e146428b84f5147a28dc2cf815b0f6201d446988d5117a22fc4f2895107aa28a45948a3f0b622f7643e87ee97b7137424d80530a36021c0468bd90a82175c51a84d1016612145cb8a39034a28525ecc4dd0936150c2e58a9d17af135c342848e97ab21f45e9c075178e1fba5e2c40710fe115c4a788bd13ca1fa42a587ee978301d4543c5e7150d0c162f3810684cb136c03f81e503de07b40f58017145e0c14501801916c209940a48bc50a82175c2408a4701662f4c5e08a4897a702cc0a484db0a4606642688a2b0942101c526812b0f8a2f4647f8bcf863e2f364608940978b052426d8543148a03042e58bc514922f2c283852500ea293c46888d5117622fc476895107aa28ac0c58a0b0bce041c048809901e60dcc50f4bcb8b96127c26d8a9d09ae120c3338a4b0dce1bac33d8a4f14a2143c2d8887d00ea2f263f88bc796fa234a5e2c5cb093e03040a484db0a46066454e84d71456120c20386670d621b9c375859f149e2944303887f17872c4c097426589b6280c18a81e3024e09942a085d70902291c0598bbd1492056c5e0c60b025a23dc46288cf00ea141c28784d109b2293c2508bbf8de6199a5dec4810bae150426d85230be2134432f8657002218cc07a80ef112e223c04f838484cb136c50181270a86291406085cb01ea03bc13285070a4a148c5278a4902b601d446988d5117a22fc4f2895107aa28ac594837314a2287c2d8887d16e31e343f843d5880e220c22b42658b96127c06084db03422a7426b848309d613a43338a4b0d6a069c0d28015143e285c03182fd049e0994128430589b60684293830516c202b45b88149170e0f54524819b03222edc5158a0b0086101c50b812b078e2eee47f844f177323044a943d589b61504523848116e2052405685270b4e2ea43058a2b025a063c47b88fb1416231445e88df127a262c07080910126287c5dc831f063a162420882d90922289c26883d50ac20c425dcc541148e1ec43e287bd149a29441ba87a3162e1bac3ff4bb7890217c42e784f109a213643408bb38942199a5c3c14916c202b426d8a45170e29242d98bb31456063c50580950bce03840838bb5950623825d9cb6109b629242d98149015a049c2258407033a04ac47b88c511be252c0708457012e216c441887b1102287c5278a5314a22e9638c8b8d8c062d125c3c543093e29140a480ad0a4e136c0cd85c3032228ac26b84d11416101c24180950256199c47b86eb118a294446f85b901c12dc6056852709b62dc450d8051010e02340218041056e285c5058a2b078e052c203844f162204aa5b8c0ad09b6105412d892b125a22f445f893d11fa0c7c09581330296055c303857f1416292452385f90b86195a182c52709b62d3c1828195032e28ac52484071752150c060849f0b962a745d284d7090600545abc6b50ccd2d3e29384db008613ac2768a170346069450f8a4b153a150c2eb809f0f5615c254ec49f15390c1629384db170e2e3404385a11492003426b84d10902120c52286670b621bac528407f83ca07bc0f681eb03c6068400b84ad003e00745b08b4f00fe136c5018bb30086010427284ef09d613b450b8a0b0346069450f8a4b16ae29141828149032a065c5158a490bce2dc25abc665149a150404f87ab148e15c405984930f8a174c5ab8a48860b19945268543148a03041828a4902a2179c5b88a2b16520dcc52880ed0f76024408388ed1176278c3f787ed10fa21cc3c08a4f1552294a182c5430182291433285c701ea197c077837b06e60c145158695080e0f1c0a7870316da227c2f58a529767136c0d08b87029206240ca8197141628ac5248407175229142f38b6d16e20ed41e583bb142e294c5138725049e094410e82c71436293c2848883175d2e1e26d8b8d14922e1c2a08a470c162ea45158bb11436105412d8b9116152ea626d8541148e182c059840702ba2c54099885b110621ec44088f7149e294c52888c50e321e6c2fe882b12960ed42274b8789b62e34524854301822e1c5158b2914a22ec450d84151752141c2968a4f10fa2eba5d8c051056e02125d7c25b124e23144e6876d0ed619dc3998bad94962eae3328a4c9753021c047805105860b3c50d8a17149e096c0d2887d124e292c462866513c229345d3c7bb0fdd2e1e522854309b62e345248127080e05745d28087010a141c270852d149e220c5c384570bce17944a58a0b14a623141f189270136096c50f8a1b03460ab450b4ba582ba030400680511436096c493892d118a22fc4a588fd08ae04bc43788810c0e295452887cb0b9a167a5c6c4db062a14ac043808f0012014450d841504b6249c49688c5117e23ac4a588fd171a2e8e2e38ba18ba6150a5c6c4db03c603bc07a8b8d14560b0c1b98a170346287a5c6c0910a56136c5c68a0b029e041c09785e30c0e195a5c6c44b09b617e404d8b43143e0e1442d889b08a22af61e28a5280ff13745008053171a2af40a4818900fe06540cb8a09009a28a451b84071726150c52284a50bce2db41e58a41173e23144a5845710b621bc4418881148628f451f8b3d0e861c6c3ba4b9f89ba23dc493812f04b6181c3068a190a0a2e063a78a42957b28045c681a1157a28dc5c08541146a02cc3058b9314522dec50a804d034a) (ReplayFast.packedGroup 6 0x135c3338a4b002a1ac40d380510b3e287c50d86070c62310c515835d17bb10a41974b1380fe07940f781ed03d6005c5108bdd16c230ac516801d14022c4c5af8ba3146d2d7e2d084dd017e014c61d8a3b13fe150c51a85630bb2182c51f87b916be305c51e8c451452310c50c81d90e8e30f2622c19506ce03b261ec4dd00a6220462187ef1432278415d88c504f630e647b8b6f87f604ba5afc0bf029205740768367145127fe26e80bf00a630ec51d84a50b16173400a8a3f03b2286461b8a3d0a421414397874304ba290c49888670c1a1ecc20d883b118627fa589c4dd017e28040298c3b0cce30ac0f181a116de150c5898a370a3e2c840cb8c390ada15bc07a8087011a0dbc02682c704822d7a589c0bf1402308c5148b6f146a1374029860b02ba310c50c81d9002a13cc05f8a01184628a45b78a350c1605746218a1903b213740298c2b145a30e45048c3d147a0aec3a3808904ee09ec026823907f61dec097885b16252ee65dc84569887102c620c25b172204ba61ec15d0b46182c26e8c3b1476124c2848c3d1432076400a84fd187d308e0ca8c22987f05444418647133e269c46288c111ee254c097845907f610041e3827d144a087450a4c3d8e660974495892d117a22fc4dd88fd0d5a161c0964c3b894e077c00a4b6f89ba28040298b6f146e147c0cb876f01192dbe05f84dd1402014c252801503be28ec0ec8a19185628b461b8a3d0a4202fc26e8a0100a6129400a8541148a068461c8a090bce054450481df0cce076450c84dd00a62dbc02682c7011a0654514840b16da0ed41dd83cb078628945208a1d05be1e9c1b0830a96df13740298087011206541638a29142a102c5b74c39831203bc043809b169930de284873304ba249c46289cd0ed6220c43e8a29147e30ce0ca8b28985702fc26e849b17e230ac2a18c31140230cc283851909f228f400a81d903be286451d873304ba145c4938a37118a056c61ac8cf00e930ce5f884dd093602fc5ef84d1147215b40d380f306c22872618c49b00a6146c617cb57002930ae5f884dd093602fc2a08a4517b2141c28c851b0a2e13d451e8a01146e167c0ad80750f621f4c4698a3f117a16c443e8aca97bb01fc51084dd03ca07bc0f681eb002e006400f8a01145a146c24d8c2b09a2134c2d08b1717fa28fc51b8157185e28d4057860b025a23dc46289e1186219943798a3b147a1ee45ee4c318cce28e4373867b185a28f2617cbfd146e055c58b8a3f0b42137424d851b00a61504065858b148a005428281d903be1cbc50c866704ba1bcc4938a3d0ea6231443e88eb129627845f58c290fe22824514878d0f0a063c2148a1d14820f9c1ae888b08e530ae26e849b1402146c0298c2b0a8628d42af8485015e135c3338a390dd61b9c357867b034a28fc51e8505142a16b43038c2d146e187452188650fe2278446288f7025a05240a58087007e2822616c15710fa2fe65fc812c9857137424d8a010a36014c0d08541019629145eb848f002a2c5c5fe858b0d1e076451f8a370a0a28640ab872f04ba249c49488c5117623ac4a589cd128a30a45148beb1412063c043808d169a00fc16783e706ba285451e830b10fa0b6416f8765144a089c209838e98532204613c40b08ad30960cc8c2386ce03d2610c871183f1e143f84c1d87d2306e4458470983306540764c178a1221f4604cc090c8d3056284887d182a1fbc35086a70ed62d1c25c4c1593ca27a445e88bf13a225cc3b586a30971304e2f48bfe982310a442b4c0f8ab630364f189f512fd302e306864698131fbc603cb7d1345301640e87f113e6300e4fa89e298031ee42c44bff87961164555810897fb170c2e7854297f70ab413cc21d04f12fe63f88bf797c223da4aac8c312a92fd62d287ee8f3b1e741894bf390fa1db25f8c5cb0bae150a5f7c15917c52fb64768beb812a0c125f4c9ed082a096c5edc8c3126109a63b682659186276203fc26509ba01fc18a81e503de07b40f581e3024e005c516849b17b62d8405680191402014c28d826902922f9c2a080cd146a00545ab85a1162e173c2af8a3f146e134c3de860b0d6a04b433388f70de6231451e89e117b92d5e26b8bdf16ad2f9e26e849b062a150c5eb85a10b22170c2c585c9002a28dc2828a3f0d7228ec0f087bb0e8e1d3c51e8a4310fa10643f78b9f17c327ec4f04bd797ae1342134c4dd0a36014c5b080ad09360c540f18127010e02345cb8a15034a28e43328bdf04d22c5c2a180cd147e12142e7801509a628dc0f086f302ae0adc51e8be3145109a62c8858b002a141413481e097bf134434284d697b713745ed814917be28045f08541146a02cc5f385070a2e01d451b88cf0c16231447b812c97cf150451a80b30bae137424d81a109a2135c242856d0ad6199c51c86e70dd6069c0d28a3d147e287450a8be314520dcc5f2c3e506252f8e203887f162604aa5f0c14909ba150c5228bd90182172c28385190a2e01d451e8a3711a2235445d88bf11da25441ea8a29031628242f3810701220264079837314392f7e26e851b032a065c5ec8a29172628da5edc4dd17b628045ef8541146a02cc5f085070a2e28dc0ad860b00ea2bbc0964be18a8228d42eb84dd0936134426b84850ada199c51c80ef01ee1b9c35786eb034e002451e8505147e287430383731452))) (q (q (ReplayFast.packedGroup 6 0x2ff426c4cb9859a1dfa64dc159054e326a65bc155015a101c0954c8f8786323a65acb1108a532ce3c6854f19631fc4657cc070c9132b63f88c710ed932ae0cc8ba099531d143be4ca7815a1eec07087ef194b239c4d489ea99471364650c6ef0df6199a64fc2c9011d32761e181049937143403a8c998eda325e46b89a913ad325662388ea992721fc1488c7c990f147c0cb8c8699230a446424ba181da03dc2c88ba0991f024c0824c8d97a204aa645c5a10b3d322628f819b190f01640464c858816320e3998c8188ae2e3e5c7825e98ff02b45f14c7d88162c7263dc07518f3230446b4c778e66236463ac2650ed5258e4f7896298e72c7c03a4c7196fa2742637c25d18db311c4674c6b882a2e52634c50f18ba01d2633c12b18cb2c6c46f4c63880e3154630cbf70255317e26a84f309b1317646988d5117a22fc4f289a51855316e37686f90ccd31663038c2c98ab22043f84b1387ae2542263c05901110f5e4ea89d285e70db40ea86ed042d07be3998b6883db0b241b2821083d701643a6850483cb2f7c26b86ef0ccd01fe093801703d607b40f2807f1626136c51184c716c202fc0f78a4907ae280c00e8a2f17e2148c17985430902134426c84a10cce1bdc34186f314a22b8c5278091013e027450f8a0b029a3094515887f18030f0c5eac459155604125e5c87f07861fbc08288499506278a179cbf1017e136c0d0849f153a2f7c5ab84eb09d2199c52580150fb6069c0d28063143e285c1b080f3065e0cb413582f304a10f5e05f84db024e14ac0cb83d70a86174c2f88b211846195c32f809f013a28ac3038633143e282c4208849034e053c5258c431802286a1ebc1970a5602fc26d81a10a82171c61180ef01ea0dbc1b08a1f0152069c0d180410bf22d0c5258a17010e023c32b872300a20b1c30c84f1115e1a3c1fb824f024220a41d6822283df01fc58984db1446131c5b080bf03ca07bc0f681eb0342005c1eb8a03003a056c5178bf11796150c52384810c162f54528836f01e6027c2b78a1f034e068c5258a170dee1c8c34a4bd589b6169462a84d109b212843338a4d0de61ee4527850f17a9315626d85070a4a01d452788d510fa22fc4d2864697972fc426d8541093e29145e5850709be149403a84d5149e234c46a88bd117e27944d28c2b14a230e637586f70ccd30ae2d8887d0c922d3e2a887f087af02fc26d8b4f0b422fc41eb8543148e158c2ec860b188a2944515815d1102314450d81d918a612ac33286bb149619ec0d387f1143e27841b088c518720cba1ebcb4f0b4202fc26d81a10a82162c2c7858d0b9a29145288c2b1456065462283d702a2282c020809b143e069c0d18a4b142e1c8c161875587d609421ebc4db18a6286c1eb8a550c1a31021ebc4db08520f5c00581d903be1d54527852d059e02325a7c0bf09b6308c515815d169e31542a18a470c16310c50d805103b2005425586651496069c50f809f06c203ca62ac4db017e308c515815d0a8229146158a5106de1f4c07980f50122062450585e7020e23ac46288f7124e3154621812f14360fec0ec832e98ab181c306859f14aa004c19783fb087e096c50d4c2b82ba02fc26d888118a2286c02881d9002a12a42cc866718020fec21f845714aa252c30688c5183f23dc0974c0183b202fc26d81a1065e0cc41b082e3143e068c50b80430e460ab410e824a969f136c05f8c231456057431a8527169e30ac2a1848109a21364250800d0cce021c37b8681031229442788a0b1102178c2fe881997fe294a263c07f1626136c51181e503de07b40f581a1002e006400f8a03145e149c60085a1162e2ff45288a4902ae307c2a18a47090215742b080af0c1604b447b88fd118a22fc4a5899f13c224b440c8a2b18aa131c50d8c4104ba29543978c59149e2b8444a82cf0cce1bcc3be44c78a4e01440ec82b7002a022425084c709de1a543334c5589b630042d08b1714a22ff45248157183e150c2ae8561148e182c057812d11ee23144a5899f13c2206451588fd117e24b42b184810a4e00442698c551436097462c8a4f15c22efa62ccc2d0e6619ec5d64c578cca292a62ac00f0012136c0d082b7084a022413980430442285c0d18a1f06ba0b7c187481989b6220422b840108b2190c3f8840f144e0ed440c867b14aa294c525871f101220a260fc4db17fa292458b8a510b42150424f80cb0b16163c5228c1f14aa18346208a1b18a701440ec80149883106c6204c1f8a4e136c1eb81d903be286c3338c51090628ac26984290eaa1bcc5274755949a286c3ad887d0eaa1ccc12e892710ae231444589e1183e294a1ebc4db034200540288a1b18a228ac214832f06620d741718a1f034e068c5258a1700861c8c16183d704a13146614840b12a2313e12d8c4d917e24b2600c52709b630045248c4d0a86291c2408bb70be202bc26884d9008212845058667149a052c37b868314a22b8c2d687b90122038446f88e7118a230447b89eb025a1fbc303885b0ca931362a0849f019629145ef8b5709ae199c52580150dd61ac4373867b00a229442cf8a4f143616e430c8a5510ca106c3f88c4b84b631264f08c4793f6249a600c52709b618d40ab8c2b0a86291c24080af0c16169c26884d9025a124425088fb0cce293445e86f7131630045284c2b824e127c0658bdf16ae) (ReplayFast.packedGroup 6 0x136c1ed8a2900fe28440d080170d862cfc62d8ca1147a28fc516887f17f22d845e2833306820d3466f82111442287413f80bf1a1628dc0ae85bb0a1234345008c9b00ea19dc46988d511ae28e40d688bd117e2304332890512e226944eb8a3b1162191c324876b12fa182c3518b890a7d34365b080bf002e019402980211876232433388b30cd2241c0d64d0b89b632845168b3f147a1b0c5d18d0701ea03cc5008149013e14342a18075094a185c2cf88d7002a1ac4460805f1476275c50c8d098e661daa5e2cbf916c2136c03f8a1118b628fc1ed8a29167e28f443f8ca1145a068400b8d09140200840298d07118e232451b88b1116605742dd897d120e334c5e28a2106d602fc1088c3b056628ec6488a18978b136c5088c5b147e2cfc51e887f194228b42dd8cd302ba342450080530d862f1433284a71472005433d80ab18c52f165088ca1145a316c51f85bb02ba2cfc51e86c30cce28ec3348cf30f7606ac29f829d1789342626d8c5b147e2cfc51e887f194228b43618159054e116c64d850d0cee01d451c88d511ae199445f88c1147625444eb8c9108b2115c3b58a19044e0fec397805f142a0aa413d4d0789b6014c28f8197011a021c10782bf0ede2e84676c04d013a150a5fcc4db00fe284462d8a3f07b628a459f8a3d10fe328451686c3002e05541ac801b0b822804669805317f228dc6828a35015e182c6798c2d147619ec6764d0586b2055426d8541094a291400a80ab01962884660855918c533ce30587b9182d2fe602984db1422316c51f8359167e28f443f8ca1145a170466981550342147c5fc8a3b192228641598211011a02240c88a09009a08946794bf98d86136c33284a70d5e28e400a85050cf602ac3038bf89a072fdc0964cf39422316c51f8ca1145a17041ac8155167e28f443f86c30cce28ec33481ab120a22c44be8cf3143a0d7c5108cb70f7634064808cff8fde33f646189ec99e70d6443f8c8f012623b45e588bb0f72278c5b8853e87b701fc26d8a110342005c1ed8cfb147e33cc1998217043606fc0e781d303ae09fc16482cb1432288451d8a01147a0d1c20a86c50e662d8412d8cdb124e28dc462887d0a1e27343b54cfb86fe085c10d81bf001e073c0e9827f05920b2c50c8a21140228f420a825b124e24b446288bf119e23f467a8b61199a2cd40a4819900ea33e62878a3699eb02b40a9812a99e70f6c03f84db1422068400b8cf319ea2d841be82170436003c1658a3d10fa28dc0cc8cf7974603d267accf307b601fc26d8a110342005c6758a3710fa055c51e82cb191933ce1ed807f09b628440d0801719e62d841be8217043606fc00981cf03ae09fc16482cb143228ec5008a3d0d8a1ccc5b485070a1e143451b8a2d17462d5a679c3db00fe136c50881a1002e33ac51b81570b7e323413f82c90596280451e8cf18a1e01d446a88bf134a191c3058a350a82291462e8cef8d8a1b446724ced8cca28e2646c21b042a0d940df81cf03ae288450c8a3b015a10543dd8c8c99d7136c00b8ce11402006c674ca2d0936339e5fe851709ad0f6e03f84db1422068400b8b3f18b6328451e8a3f145a0f6c2098b6119b628dc43e807f14222cfc51e8ca1145a005c62d8a3f0342104c5b08cdb146e142419986c319be084413f82c90562280450c815b00ea235c46089d70eda1dac33b873319cb28e43328a3a99bf284462d8a3f03a6075c22d8a210cce2336010833b0cd223340d688b71211336e199819919562e8c59a80bf018228842a1833b103f027c50e445b967e28f46508a2d0a1a1b0c0df81cf03ae286451d829303dd104e00b801b068e280451081d303d90f6e26d807f142232845168c5b147e2cfc51e81a1002e336c1be8cdf10b621f44388865146e29045218199195618746708a010a1a338c13f82b1057a286450a83db0826199435786b11472215c42981a90852108c22d8a1d05ca027c1858543103e171c59644138cce28ec34086830e66097c49388c5119e01d40a68a0907de17ec41543db87f6104c23983db1449338e0cc837d042211e400783e907de03d42e980a899c3014c1648cce99bf0df426d8ca1145a316c51f8b3f147a1b0c0d08cdd1402143466f8a370b76056c669821104fe01d446988d518ba22f445f8a4513ca26942a087ef0c8e15fc51a4cdf86fa32845168c5b147e2cfc51e86c3034206646558cdf042209fc15882bd143228546708a3b0cca28e433d867703521db450e89d1013e22f452289e50b6a1fc2670c73316d21dac0e386a913a2288445e80bf13ca30942d087ee99bf003c66985a101e9337626d8ca1145a316c51f80530592333c1088a370b76334a66dc4db00fe28446508a2d18b628fc59f8a3d002e2d8400d8a0100a60b246678a3710fa2d8426d80530592333c51b815718b628fc6508a2d0b822cfc51e86c30342049c66981ed042228841b880ad143a335c51d8665094e28e400a867b19b303343f8854113d62914460809711ce038266bc1570b82329c3dd8097182e29143058cd58a8228d2669cc5b147e2cfc51e86c3037e073c0e981d71432288451d8733082a1eec1318cd198921fba667c19b0a3e0232666c5cd199717642a14cc9870603d2663c40b04b5331642487f0998722fc46a8074998305540568cb718ca038265fc719156932f646088f29977)) (q (ReplayFast.packedGroup 6 0x33c68984dd0342049c1088c7f053a285c02180850112141c2958a49033a34b427186af0d66094413d801507e20c8c1c34d2d942e1b0c5098b3f149e316c5288155194228bc2e08d23143621fc0d08667149a19a434081ab04a2092c48283b5043a22c4513897d080233cc1f883f708a614fc50f8a53129a025c659878d0bca25fe45d897f0ab531fe0aa8d2b143e0d7c63f8a229a5701440aa887f09ba34a41fd840104f609cc513872f043a285c1e08459129a254445d88bf11da274c647876b1416141c02080889a53115c4a5894f118a22f447b89e5025604bc3f885810f1a349e5238d258a822912691c87f08160a446488457149a253c33288bd1496279433d87f09a27316c5288b3f149e21fc36181bf0016073c1048a1b08160a446498baf02920564283808d14050f6e03f80271426068400b83db1a260ccc10b821b037e003c0e781d303ae09fc16482cb1436288c3338a03149e105465d825b124e24b446288bf119e23f403a8cf50292056c68f8b609a270f6c03f80271426068400b8ce31406344c5b0837d042e086c0df800f039e074c0eb827f0596286c5118667149e105412d8927118a233c65d80750292056c68fc0f51746292265dc4dd0a0e143c2868a49145e120c65d4d13804e005c0d0807f14260f6c6718a03003628bc61a8217042a0dfc1b8836505620af45288a1f1446286c50b8415015a06a467a8a4b11f6199445e8a4d127a071c3dd831e986b054c26e8013039e074c0eb8a1b1446199c20a8483167633d454f8a4f11ee141c14988c51869338e26e82c917f2086c10a8a1b06fe0df41b281bf0016075c5288b611446293405684150f760c7c49e88bd11f604ac0a488cd811a139404243db80fe009c50981a1002e316c5288ce300ca0b241ed83330422074c0eb8a230cce0d1c4664ce3804e01fc5098ca1145e068409380171406006c5b0837d19c6084413f82b11436018c689814902b605345248a0b1a3b2e8c65580f5013a345606085429a2732845178b3f149e143403a88cf118a23dc4938d1314461054095825b0156071c00a86b31499344e59f8a4f194202fc00a86b3149a12ac399859904be0fec5794ce386fa32845178b3f149e143462d8a510d8606840df81cf03a6082450d8a23052610545d7885b10fa21c45248a5319c632aa1edc02700fe284c6508a2f18b6294459f8a4f09ba0684093801705920f6c0f6821114460df41b88b61143e17042588611171305240a5815714162924020852b15bd184605686c309ba038446f88e7118a230447b89eb02560fec20a84110832286c5138a5500a209ec3578667149a1a0434187bb194e1fb442d887d10e21e345248a53148a17c44048820896313740488097012629145058041031e17fc58443db804e01fc5098ca1145e316c5288b3f149e1b0c00b81bf001e073c0e981d71436288c52684150f761ccc13189271256231445e89e1127a26ec18f86ad016602b42588a4716c21fbc0ca887d166a171c524402780fe068400b84db14220f6c5148b891a260ccc10b821b037e003c0e781d303ae09fc50c8a210cce28ec663833f06820cd4334892712562d8451f8a1d035a231445e8ccd15fa241448388cf137603cc07a87b1116222cc04f8149132a23242a18c430042009c2b980750a1612dc25786110e6e1ab2689cb8909b60f6c514807f1422068400b8d1316c2347c50081591a2a28fc1c18ccd042e086c0df81cf03ae09fc50c86670816331c63e892710b62314401894b0f321e842278a41078a287268ac15909b6068468a8217042a0ddc1b5827f143a28842038d21147a0b0415a8a15143206a41e08a39089e19944a58d1d14753486203815909b621fc5f18457015602cc4a88a35117e150425288d5002a01d427c850d17b228b268ac15909b606fc0058013039e345450c8a37051e324c6218c7d147a181c434851d0a0a1d0c5214d1f9a262d845c484db07b628a403f8a110342005c0328bf90042286446388c9116222cc4d689071386347c51f8383199a085c10d81bf001e09fc16680f5147a05240cb8c7d110628da68fc1a114222fe450c840b0e22085c10a837706d609fc16682bf143a288451e8a1510fe06a41e084510cc6252c68ec1c7118a249c6634711881606fc0eb86670cd206b40d582830782331c49388c51236252c116845110ea21fc3884d139712136c1ed8a2900fe28440d0801702aa344c51f8d191402006c516849b162e135c2838519147a0a9c03a88cf118a23dc65b8a2106da346e0e982169a3305545fc8a190816345c10b821506da0de413f82bf1442287450a8bbb996e0f045dd4d17881606fc0e981d7144228ec65b80ad11f623f445e88bf127a24b418f86a104c5344e26d83db145205545c4807f1422068400b8bd11402006c516849b19ce28dc44085bf1a2628f428c84d709a6157c24786651476345410a827f056a28646288c290d3e1aa45bf4d15837e073c50c828f18a1344e2df888102aa136c153850f00ea233c46a88c5117e23dc4a889a5196e30a43238a211432182c0e9805f146a3446065801497a3055426d805317f228642058d0f147a0b3410a81bf03a6075c5108a3b196e02b43dd8bd09a1f102c26d887f0522324c6488457037e28ec4a584a7118a343600a88f719bf02ac0954bf985662f160e782149713) (ReplayFast.packedGroup 6 0xdc41b28a1d1442335c0568a3b0cca129c51c80150f1633621cbc397044136663d187fe9b2f142443e8d4e96db0f0c5b64d958e3a13c26c9c38301e536463698d4e9b1f249c12d4d8d8d9207e4352876a936726944d94d8b955611626c4c5f91685361e5f88d858a4e13426c1c5af0bce36066ac81069aff2a643234d7d95821fc26bdc6c510fa329a6bcc6b5042135de212832e835b143c38581ac9aeb08a445b812a9ae726c433f4d719236357a6b7c7470ef935b644e8d6b8f32200a6b4c3c1080e358a6b3c7d10d812e860c68ba09ac7358c1144b1f963e115a6a3c3c11a8d359633987f0998b1e246628bea9ac72ab422748b7916e23da6b0ccb716220f52565c8bd1595357e385822a9abb200c400879b0f96150a6aac0af1aa9356e5f585e71ab323d46abc9ab0c913556305812d1aa7191c6a8c8f70e0b27ec4cf47038e0a19943814d4f8e1608ac3b68d4d923a27d44e74d4b955a11626a4c3c71a8f116455682289a8b02bc0964d038b7e02bc3dc860b1a061fba6a1c94f0b721e24388c8bd0e2126ce30585a50c8d035606a89b2920b241412d4d41974622ac32e4d3f8a36134269ec4291116181c42b4d3b93c224ee4fd893a977f1b9c5df4d3991ee27ec4874d37883a0b7c1954d1f81260f3453cca790451326e0e1873303f231ce12e8baf988e243a497c96b0392242645c890c920f242c4f788c6920b249c45bc9fb12351c464f287f087b7300c48e43af8a9e19220d6c22b03572b5c03a40d593ce247a03fc21d075d009e0938017034201fc0138a1307b628ac06a83330356085c10d81bf001e073c0e981d704fe286c51186671386102c6638341066a19a45b0892714a2287c0d688c5199a1e84483894b01ea03cc40188b30292026c42d88c908aa282c01083cb00ca294c44d819e83570354199802707b628ac03f8a130342005c3618b3f18b632845278a51145e21fc1a0834d1446074c108827f0356280c0ac850d193601d433b88d311ae292c0d688bd11821994482890912e227944eb8a4d116222dc3b5897d12c21a843518d2f0fce12e42aa847e8357068406a833300fe009c509801707b628ac62d8a510682288c0e9821104fe0d645b080bf069a2cfc527887f194228bc36180650566008450d88c71192102c45888b31216241c0d68661149a07243598baf002a142403d8d1e81ab009c1ed8a2b00fe284c0d0801703561c44501815901aa2d844978a4f1a6a286c205828f18e629441c18ccd042e06fc0eb8c7d198e199c42d8927100623143cc87a11296294c50f83c5089d34d615a8bc498e705640d0828f18e60b0450b8c7b037e085c1bb836b143e288c0d481c7175931ee26e8c7d18a2310c42d88751492181c5298ba30a5217dc32a4c7389ba08540df81d718fa3144333885b14921c54294877e925f280c0ac81a1054e31cc5288383042e06fc0e781d71436199c6638cbb18f624ba639ca03054e05640d0812710fe30d410b821506ee0dac50f8a2318e62fbc50b80ab01660aa45238a1b00c6324400a8d338952293261ac1bf039e324c50d40d5804e1c4450181ab00fe284c26e81a1024e005c00d8a2f186a085406a8a4f0a4a0ad40318bb30cce128400a8a9f09ae34c624085910a852ece2928b3b0e2a120c24f869509b215842a140d580fe009c50981a1002e06ac3888a03003628bc61a821504fe085c1ed8a2b02b203545288b1706da288c65b88f7118a233c03a850719762ecc26b40d580fe009c50981a1002e06ac3888a03003628bc61a821504fe085c1ed8a2b02b2035443f8a1b0552285c6398a1f06be288c0568bee98e706a41e08a4b08b232ec63947118356009c1ed8a2b00fe284c0d0801717f2286c3888a511a5a2eec5b08383199a085c10d800f03ae0b3407a8a4d149e05240cb8c8511062922696cbf91436137413f82830522085450b8a4f0016344e021852d01112eee0aa8bf91436102c68982bf142e270c10b836d06f2288c5dd8a1e938706fc0e989c29a47230447f4d13843608541b681bf1387288c6638b91196d1c4601383db1456005c0d0807f142606ac5fc8a1b081601946898b610042231c46488b1116626b448389c30e22085c10a837706d609fc15f82cd143e288c50b8a4f078206a443f84510cc6252c39981c7118a249c1314d13804e005c0d0807f142606ac5fc8a1b07b6137409380cf01aa293c166852d042a002c0eb808d011213bc020877f0ef20674113c8930eb1035601383db14560554205887f0522324422b8a4d1296253c33288c5117a292c47b89e50cf619c409580d50fe106ae01383db145601fc50981a10d862cfc62d8ca1149e2944517887f0356280c0ac82a70a1a326c03a87070cee235452588bf0cca2544526845908ae32141da82270802286c50b8a270552087412441ab804e01fc5098ca1145e316c52883db1456137400b80651a5a2d8401088c7119222c4459897d120e34bc0d5814902ba053c5248a0b0a562e8c020808f010e083c00480f48357284c6898c5b14a22cfc527887f0d8613740d08d2314360144159821106ee0dac50f8a23080e34a414e8a170356010c3308085149a03a435980149a5f16a42da853e9a5b284c6508a2f18b6294459f8a4f0d8628ac0aa85c11a46286c1598a2b0d86284c59f8a4f18b629440aa8ca1145e17046918a1b00a2)))) (q (q (q (ReplayFast.packedGroup 6 0x28d45a5809f013a1ef450e8a090f1605343f68bc700e933ee64686870cce129c26d8a39041a08146508a2d18b628fc59f8a3d0d86014c6838195010a005451b80bf018221f42dd8509144228d46a7860b0f7a285460b803f19d305445044c8d89b632845168c5b147e2cfc51e837d191a2804674829304fe28640e7821099d333a4675ca3702b616ec6784ce986fa06645d18cab01ea02ac05f800f018228841088cdd8a860ac415e809f013a286450a8a1d141210541e6814d1ae922de45b8228991b136c62d8a3f167e28f41be8d0719ba2f9e43e8a368827136c00b8b6117ce09fc2098c8d1422006400f81f11b4e28045168053199e126c28d8a3709a6135c046808902ae11ec2af85a1162e063c522848f014a28fc504804d17d602542f3868f11da23bc45d88bd11c22604070855b015a1e345108a1d06ba2f92646c41317ce09fc5b084db002e32341998ce90432074c0eb8a210cce0ce466bc1b3143932365b084db082633ac51b815717ce09fc00b8c8d19f628041228cd7147a28fc1bf8219039e075c50c8667050e366e0d88a1499f7104c5f3827f16c2136c0938017003628b424d8cfb0cce075c599821909f213dc1b280150d82365e2ce80cc99f7126c26d81b10d26285454f829f0a3228f266bc4db04fe055c6468da509b609fc0ab8c8d048a28f402985bf0dba335c3338a39094e075c10c801506e202ac6698a1c99af1b7443e815709b619940d881b31476285450e8d03050e335c51a8a19144212940658c52991b323467d8a3e88272f9c13f8b6109b6049c00b86c30826284400c801f03e228045168053199e126c28d8bbf187228dc0468a3d147e21f40c7828d141228646cb86670d6a1abc0f5801504f6165c21280cc9b2f16fc0ab866517be28ec6818a350a8216445228c53012a366a209c6c317ce2d8426d8017167e316c6508a3d147e28b400d85c11402014c6708a3708261a1c10286671472129c3578015015629940d78a1d06a6334a532c27f142a0a1c5328a1899a721f40ab878b0fe230b44f5860b118228d4473854101c2306e04b8a4488272d8426d841319a52f9e5b084db004e005c5f38c1b1b4e28446758d97146e0ccc06c8da304322ce416482bd147a280450a801b035a28b451c86930366317c50e8b1706a628fa6d3c4db002e006400f8a01145a126c28d8b3189a62cc426b4d9798362f9c5b084db004e005c6758a3702ae365c51f837f1b46086459c82c9057a28f45008a15003606b45168a39162e1a4c62f4da3837e073c0e98a1914422e5620a80ad1729365e5b084db183633ac51b815717ce005c2df8d971402006c516849b19e228f428c8da299e321f46784d9789b6091451e8d971b4b28b424d851b1b47135c54f8b318d262cc2122c2c900a6136c290808d0112063c02681b1048a199c39f87789b2f0b240298b610b7e055c26d81270dba33643338a39094e075c10c801506e20d940558a1d019a1e2c2ce8c2d0d8218343a48a4299b3142436e887d0cca06cc51d8a1d19e6305451a8cb31a49306e5f38b6109b6306c66c84db0d0e28e43618027002e2cfc62d8ca1147a28fc51683530036287450081af19c228546cb8a3698372f9c34386670d5e1ad425384db14721b0c5b08127002e368c50881bb0372006400f83e5140228b402982c30a362efc61c8015199e141451e8a3f015628dc30385970b7e30b4066862f0f0610a41ae8c1b1481368e34386670d6a129c26d8a390d86009c00b8b3f18b6328451e8a3f145a006c2e08a0100a6338400a8a370156055c43e85091a9e28540d78a1d0f161fc461689e513d6182c45e88c1146a268c47385410c9203842a98a4497cf2d8426d801717ce104c6748a110032007c1ad8a01145a28fc6d0c49b0a362c5c26b4ce9866633ec10b8a3f03a60d1c510441388263366508801f06b628b461c8a3e8827316c6508a3f082628b25f3cb6109b6005c66c8be702a6055c5008a3719c2284400f8ce897cf136c01380171b42284400c801f140228b4029849b0a36134c26b8b170abe28fc2a1848f0b22162c33280150a0a28ec0df872f0d9a07e45f3890f14422314629892704ba28626d0c4db004e005c67d8ceb147e28dc64682c905620b2c15e8a01143228f450a850f10fa06b403a8a3911ae19944608a3b1a13275c3628d0899b32d8426d8027002e334c5088019003e280451680530936146c5df8c39147a28fc66c814902ae023451b82b705862ff450c8a1509a22f7c5eb85651472150432b865f1abe28d4303861d10b6246c52188c508361ed439a8d9f93f220ea66cc4db187228fc5df8a3d0a36126c0298a110d862d840938cd9146e16fc62c8a1d1b3a199c51c86b50d5e005428280ab0c0e165c616812d019a1e043c188f7148223141f488df01c202441ae83129b3b21f4508866517be28ec64d8d03143228d42a08591002a314c0df8be71441316626d8c39147e16fc5df8a3d0a36126c02986c31b3a199c51c86b50d5e1e2c00a8505015631626cec87d0b7e19945ef8a3b1936340c50c8a350a8216445228c53012e366e6538a2099b3146c24d805309b6066c5fe8ccf186213445ef8bd7058602ac2b28a39142a195c6af86071246348c0964cd38d862d8426d8127002e2cfc62d8ca1147a28fc516801b0b8228040298ce1146e055c43e8cdd19a6) (ReplayFast.packedGroup 6 0x28f428384f305320a3450a8a19007e28240a88d8106e60e041b38a1d147e28842dd887d16a2279445e89a30c8e192430585e719a936060a88da5173628d42d1860b0c8e267c46288f7025a02ac0598d7598a628825cdc5410182291407685af0bce02446c049ff89b6005c0138413040a091450889ff14020074516849b17e2317c67384d7146e141c28c815b147a01d446788d111a6235446288bb117a22fc47b88ed13ca26945cd8333070228fc67886df185635d25cdcb9b0a86291406080f501e6062c048830514112e6e2a0856d146a03cc30580ab025927fe26d8017004e104c10282451422014c0ca8905147a27fc15b8a191b5a28b43708b9b06660d9c66d8a209737136c00b8053082606544828a3d004e08141228a111b5a28b437089ff0586285415b8a19173628dc6d285091b4e353c0f38a3916d219943998a3a9b5b126c5f88dab8a36135a6d3c5090dc2326c6a78ce49b4b216c43e886b10ee28fc5218a4119db33346ae4b9b8586065402984db0a3e32ac043876f19d927fe26d801700a6104c0ca8905147a009c10282451422333c5bc808d146e141c28d84f709e628b437089ff06660dcc1c08367143a28fc51085bb10fa2d444f289e9117a22fc4e889151b1a07e451d81bf03821b0400a8a19018209ec21687e096a31fc43f7878d0f7a33524ffc6e1032a009c00b8b5103ce27fc05f80c11442150c19b8345143a28fc5afcccd16c527fe07a80ed199a158c51f8543068a27fc5104b518dc206545a88015015602fc0608a210a8628d43058b5f11ee23ec46288bd121e24f40fc81c5038228ec50c86c104f61ec41fd841f085a0c6c51287e105b633346d34b5f961604cc50c83fb04f52d4637081bf001e07e407a80ed122a16845af8ccd0ac622fc5108a3f148a27a45cd887d0fe201343c6809b1439091626d837d16a209fc10d8219039e075c50c8667036228541438285147a09145004b5186fa136c5438a0116a228dc0ad8da5147a0b2c59c821b03ae3374333892703621a340d988c5142a2874467891b04520f3c03a8a410a0e36a6450877e9b4b2d4451b815b06fa143c03a88cf11a2235c46288bb1182249c48e89d719ba086410b82b1057a286450a81ad045228e41da8665036628ec50e8733079a097412f8a090d3e0fec0c5876b10b611ca66ec1bf039e074c50c8a21082a096a5a8c37d03322e8c6558b35015602fc00780c11442337410c4a8786fa136c029819519c20b244828a37011a086451e851b037e003c0e781d7145a2cd40768a1914761b1c2b1820d986e150a102c41309b6009c00b8205142236945a88333041a280400e8a2d17e22efc61c8a3d147e0d141a88a21143a02fc61280f501e628dc0a4818b0122027c287807514122a1c522420d8666136c5088053032a241451e820d199a03d405f80c11442150c19b8da796c628726d2c4db040a284420980171b4a280400e82a5145a2efc51e4da584fe136c5088053032a333c0428905011a28dc51e85070a3613dc14c828d145a1c0c50a8a19199a0e0401f80f5141202ac00780c102a209dc13d8a35046e0fec2d1860b08f204cc42d8d5299d726ac3234b5189b6081450886c30826009c00b8b51140200745168bbf187228f451f8ceb146e056c6788c691aeb169466accd5148933ae5f8849b09b6066428b8bd909a22f7c2b2856d1472195c32f80ef0c0e187442d88a3015602fc5218a41144210643db878302662fdc3f44b5189b628443618053032a241451e820d199a0e0407a80bf14422d4415b8a1919b7070420a81f916f72ebc12d4b5189b60654666838101ee03d40608543013a28242b4856f146a02fc51080ab187228b40298ccf010a023451b804d16a2141c305815116f604b40e288f714762314358899f0ffa216c3234905859e1484046420d832a014c26d8a110eb61c0c24d8bf10a3630c45ef808d017e28e415b82c31442286450a81c1082a24146af42058826136c013801706fa2cfc62d8a3d147e083466d8a3710fa33ac13f820514020a7c149845b142a286410881af0362017c50e86670676129c51080bf0029081613f84db18b628fc59f8a3d06fa014c0ca808d09ee13cc6ba8205002a299405f81af14420cec50e4d7584fe316c51f8b3f147a08440e781d303ae28645108667050e0cec3408683142a28741f2830b08de33ee124839d05c933ae26d8b3f147a32845168c5b147e336c51b85090b7621f41be86c319d628040ad807511aa235c45f88c1134a275c32386490eda183430585e30e0e290c51a8541018229142f385e5141229040c5888b07de03b4415809b0d061eb2675c4db0d862cfc51e8c5b147e336c51b887d194228b42848bcd06fa014c0ca82c9011a13cc10880150d0e02fc51c8a211a9e0cec646ca15035e28725e6c1bf039e075c50c81ef1475083626d8c5b147e2cfc51e8413004e005c6468687040a083433384a70d5e33ac67d8a0100ce0a7c1498a15143206bc02f827b165e287400a83fb084a10b451280ab0256288452182db11fe1edc5e6831a99f7136c6508a2d18b628fc59f8a3d0d86014c6838195010a00545328a37017e030401f85bb144228d4504860b0f7a054460b4ceb89b632343438a39194228b462d8a3f167e28f41be86c319f628042868ceb147e06645d18cab01ea02fc0608a210a86)) (q (ReplayFast.packedGroup 6 0x2ac51d84a700292e5e284805309b602fc61d801501ea28ec25284fd0312326c51a8a091432168c3058c3e96db333402984db032e147c04680870ede150c5b18a1d069208343fa836f0cbe28842f185f5080e2db4504420d81ea03dc05580bf013a288402682ad172e070450c411989b628443618053037e004c08c8a3d167a148451f835703f2243c4628927198e286415d81d9190e02345108a370292101c5cf4119801e014c25684db0eb61c0c666820d029205740a780f501de28dc50487f50a3e197c08c8086841b12b43ad8703199a136c35a8a3b001e28443618053041a0ccc3fa836f190a078451b81970a3e321c3b780ef0cbe334e2b48542841b004c00781bf01e603d40cb8a37190a0cf41a48a21143a314c04f820d1431321644181bf190a07e450c891303b222f4510894f07a92f8e361805300ca08cc06784db040a28a400b81e31a0e2cfc62d8021146e28f451f88c902ba220c28485bb1166256c3498bd1052228640e78015017e03045108a350682182c3de8c1697a32f3419180148d27136c24884a7094a199c2a18a350cd21514305847f0c8e29d425c4323815602fc510834117c508ce26d82051452005c5b082331402006400d8a11145a334c24d8ca1064609fc1538215147a1464598432389b6328424d8ce7146e334c0aa832309a6135c5988b170abe085c51f8543091e0ccc44085910cca005451d805f1432102c63e8c290d4a2e3a193cc4d04bd0c8e0aa84db0a0e13e403a8015119e02ac46288f7196e04b4510860b019628d2119cb6109b608145148127002e014c119832304fe0c9c516849b0a36134c67384d7011a022458b855f033a28fc247803f06b21a4c50a8bd1052a2842193c32304fe08cc0298b6109b608145148127002e007c5088cd3043208546878327147a14840468089033a00fc50a828314321d1c3bc827b04ee1a345828667037a10c421c84a70d820de43f0859d00290c9e13f82150432136c14e8291142a28640d88667094e1d3400a86c1064e365a669c1cf03a62864510833f1a2d0c8e119805309b608145148b6102aa009c00b8323147a148466c8a111b460b346698215011a02246828a2d09362cc2682c33309b62d8451481551b46085402981271a1e28dc0ce803f142a341451f836d06f228846b48a1c9b170f046b14d058b7a0ccc26d81551b46220468c8d05146a340c3058a3b162a1994510835f0379346636b86cb19c9336626d82051452055400b801f06aa28b424d84d319ce135c51b8b170abe28fc2a188810b16164428280150e8e06fc63e8a1899a7368c47fc2cd04310c8e02984db040a28a40aa801711fe28b400f832314220ccc6d18d190416343c51b85bd1ac228841b6835f147e287436e8cd91a0a28e451a80af19a5346626d8bd11a3228fa687c51f0666014c0aa84db011a022410a8191141201340d881af0cce28742538c8f002a23ac05588c518c223dc2e08cb7147e0db451048ff80a6055426d849b0a36134c67384d7146e2c5c2af8a3f0a860d642c88d0f1ac20054195ca1903b22882191c05309b608145148155004e005c00f8a111b46086410b82bf0566285450c840b0656358c19183c1146e287444185090366364451c432b89b608145148155004e034c1a5812b143a23dc0d988c51ae228e2191c40b09b628543ad8d0f1ac628fc1e083c7079228745048a410366226c2fd8729168908ce02984db040a28a45b08155024e005c3618413147a08cc13f82a3053a0a445088a151432316c65081cf147e28b41ac887f0b8223fc108832b141200fc5bc8089032213dc2798a3704f60054682832301990cae1ac815509b60cac51a80af18c228741af8a21196e33565fb8ac698c3323c04988ef01c2316645e88e291ff136c62d8a3f039e1b0c34381af0cce28e450e84a70d5e1e2c00a827b0fe202ac1fd8c6088272cfc5df8a11003e28b2119c6c300a6136c1028a2916c20554013801704660ccc62c8a37082635845168a210936328428d8c39147e343c6ce8a190cce28e40ec8c530d5e07ac055832311fd31665b082330666014c26d82051452055401380170a3e3164516849b194230e45fe838b147e30c45ef8b571a1e02ac19186671472286435781eb11ff09ec30382ad025a285447f8d5f1182248a62cc51f04660ccc02984db040a28a40aa8017003e284462d8da3041e28fc046887f0b820644504832b146a02bc5f18a2106be27fe50e8c8f0786362a195c4db0a8212945228015012a032c6608a2084671b0c02984db040a28a40aa8027024e005c1198a37082628b424d8ca10a3630e45088a3f06aa31646878d9d0b7e358450e8a190cce288435a86af0d6207ac682862f087e09ec13e832b055a0b7c110441389b6081451488830d86055400b801f0b7a14245088c5b1b4628fc6828d55146908ce361805309b608145148155002e147c1198a11003e0d54516849b18722ff45ef8bd716ae005451f86670a8202ac43f86af146a14142d686070c3a04b452188f70f6a091646289e10fdd08ce28f805302aa136c62d8da3147e0d646878a1905660234044821103221a1c026866704661abc13b420589b6009c00b8413040a091450889ff03e207d466a8a01003a0a945168a3d09362fc46c0c51909ad335613f84db00a606546d68ccf120a2de40468a2d146e) (ReplayFast.packedGroup 6 0x5c1068239146e2dbc51e869316292dbe26d851d16de0ccc1c1837706d628fc50e8a21080e1c6c4a588c511ee0cac097812b1432181c05987470a0a129451a471b88ae113c42d886910ea0ed41e083c3076e290c5208a1514122894404871b0bf6209a5b7cb3f09b6086416082b5142a286419588c5123608a41e083c7143a282404d8ba0962b2e8c0ac84db0a1a01d446788d111ae231445d88c1065624744eb8a19102612bc62d8a3f064621fc00a80f301ea342c3b584a7094a02440c68a1d14762d2c504834d0d422f2a409c4db06660e0c1b58a3f1a422882257c219042e0aa450a8d5f045228e41e08cd68473136c50081590a1601d446788d5118a22fc4a8832b143212bc51e82390d271b1c3698ce4895f136c59f82b50e8e09ec10c83fb06660e0c22b8881147d0cae49388f709b6102c663812b04be1a9461f423989b628040ac850b00ea235c46089d711aa22fc4d289510c6a12b43ad88830ed614ec397832b147e316c1c182170472115c1ea83fb081e288452180bf0f9a2bca195c88309b616ec5e88647094a182c51a423991a222ec48e88cf118a23dc26d8239144202fc61d8667036206cc50a8a1d078208a211cc4db080e0cd40978a1d0c0e06cc28284a70ccd083626d81191402007450882051452056411981bf001e004c0e781d303ae337450c8a211476249c495892d0816310c46288bd117e181c46789bb11fa01d409585070a1612dc25780b30a0a28dc51a872f1746167c3d886ac823308cc26d82051452005c0298119041a09fc1958a1105120a8c14a8a19147a28543a385210ef2022438b82390cce077413b432b84fe014c26d8813146e0574195821906660e0c1bb836b147e28745108d190b7622045a8840713c2231447b812f0256182c0558a35094a0052195c4db102628dc13f81bf039e074c0eb8a191442199c20582830522285451e81b10e2e148410d877f0ef20ccc1c1837710b61cbc51f8a1d04c634642dd8c4916a1083608c80530466136c1028a29004e005c3498a11041a28f4290895b065628dc5d18197010e023416382bb0ede013450c8543146a02742fa8b210cae197c05f860710b622945108b0b147e2d2c66a432b80a6232426d895b041a28f4290815d06562dbc05f80c11442150c51a8b93172e182c0e08a3b162a286439f885b05761df25b7c15d00a6232426d895b002a129c25286671476150c51a85a316de28fc666879f172e28841b780f51006062442d88991412304c5204b97838a2e4a5b7c60b02ba136c4408b6f162a2882464c4db067a232405f8a208657136c0df800f065623245b6c8c5121e07e24adc6cf0db63392195c013037e05744938b9f198e101c19548c989b60ccc1ab833d069228fc5108a1d199a30ec0798667013e1e842a187d30ffd083602984db0dc2232451b8ba3032e147c043808d0ede150c106833312b62db405580bf1442101c5cb814f141217d401f8657142a181c09988f7118a243c48d81f91abe07146724b97817e288420380ab064628fc5b1812b143a23dc462890f129607e422781c1078228641568a1496db005407785691649256e0df800f03f203bc4888091013a027c45d8a09143a23b40a78c9c91931b8402984db02ba220c28488b3119228fc6668b969193057437084db06ae0c8c2dd8015094e129451d8cf3146922ce441815d09b622cc50c81dd03b228ec510833d190922ce00781bf09b631f45b4833d0e66288461d8a3a8d27046402980650466033c26d82051452009c00b81e30042231c46488b1116625f44d6895b16da1a4c51e8521059a022410c8215011a03a40c48015009a129c680c1b10ccd1a4e5b684db102628dc02988830a121a4c51f838304320afc1598a151432102c5f18cd98d8e1b4c3314be39a9e198c3998b678ed62d9c12f46938a12220c0ae84db1a3234bc3498bd096db136c4098a3702ba014c0df800f0026073c0eb8a191476310c303860d0c16290c51a8b6d147a14843a1850496db1b1c61b481380a6136c5d181970a3e021c04682bf05661dbc0268a190a8628d404e85f5081603dc59086570cbe0e0c1b580ab0c0e216c51f8b4b144204cc68c8cd48233014c11984db040a28a401380170d862f8c508811904fe0a24151829503e2286451e8a150e8e321c59e8521146e28fc046808902ba16ec440818914122db413d827707f6087411b8239144a0eec229894b129a253c46288bb117a250c47689e50722042462a88051026178c61ec781105229025b6c6c309b6004c35a81d90a0a28ec51086070f76101c680812e8233136c50886c302322db451e8b3d147e0d5c66c8a3702ba16ec4408b6f1442101c22b894b129e231445e88f71226279409581f906321fba5b7c88102ba0d5c02984db017e30ec00a8a3b094a13f451a860b0f721fbc61e89e10386231450c88f705762dbc13d4cd98a42014c26d8ba3032e0234043876f058e1dcc2a1804d0bea197a5b6c11909b6284402984ad0eb61c0c6668b6d029205740a78a371412147c04680870ede150c2fa820d0fea197a5b6cccd0d86014c26d8b6d146e220c2848b97972e0ccc1b78cd8972f014c26d8b97067a0d245108a1d017e005407984a51a0b027c2a14b978a12220c02984db172e3366510840707aa252c4a78951118a22f445f88f71226274c0958d8d187f))) (q (q (ReplayFast.packedGroup 6 0x29245d181970a56021c27680430082197c50b8a0b10b6053c6a48333067a03d4106c0bf1445072e00b80270232035c509801f16c20074501820d0dc212b40ae8509110608e400a84911026286c5e881cb118a23dc45c83fb080e103c5118a5513960cbc35d87d90955272e44185090dc20dbc1b08a51143e16ec4868459129e254445e88bf122625c44e98d8d09721db4526867518ad243626e83c30782282c50b804103120ab404248b988ae04ac097894f12a2160445e88bf148e244c4e984a91b1a29320e5c88302ba243c4a589cd03f2363422b83d50ed6072c207890d0e7622e44e54bd186660d5c1a48a51143e333407a80f30312024404f8a0b1b062912409c017004e046406b8a13003e2d8400e8a03041a14244418239002a0574370840b14f223144a589cd08ae1dac0f388131722331a106c4dd001e08345248ba3032e14ac07a8087066613b402180410cbe285c505885b029e3522106c1bf0dc205741068a1b03b2288c19e83d513872a8c0fc420d910605740df86e1040a31f4399833d149a077c51140d7823213740138017041a2d840aa801b140624bc4e18a1b05662f44524852b1796022450b80411416347c1e38a1f0452246c49088c5117e23dc4788cb7020a288c06b835f1a92086443f8bd998b629425e8c2b3125e16f4284888317a2086410886c318b61a1c5288a4b06b234ac6a78a1f035e285a5e8c5bd056624bc0aa83331ac2288c1b68a510dba31fa4e1c92f02aa13742058a79118a246c4a589c3149214ac5cf8bcb142e22cc6af822b04520f1c10b8a4b0e0e282c34280410bf213c25e5c043057e02225cfc4dd0666115c227885b10f221fc5298a510bee2c641bc8b4315f3287c1e18a0a938705544978a79118a267c4a5840b0b7a142444189c308ae191c1ac833f0c1618345288a23148e29543e580cb002a163457c4a7991ee249c53c48b39abe22ca4e1c8830b7a05541998d6114460db41af8a51143e1b74694492f839e270c50d420d8232009c00b820d140605642868075119e234446a88c5117622fc47b892711da254438d892f14922e8c53c8a1b16de2e4c07a80f3031a02445058105078e0f0c50b8a1f05522e5e0d7821097270ccc1c1836b14a2288c43f840708ad2dbe05580bf02562c562038a2294f3102c53c812b01560052497c1590a1a01d446788c5124e1c6c46a88bf134a254446988bd12e2234445d891d11ee12b44418239002a12444978a79143622dc3618c5b0d66294425585bb0a8212e4324854f148929e6205881304bd24be199836b07aa288a45bc219042e0aa450b81ad116708a41e08a4b108706cc50f481388161ccc095812f149a16042548a468e3706fc0e78511998e286a106c0cf03c612b408c8027002e019401088c7116225f44d6820d19b2140c524815d0a12220c280823918b6005452886b31a5e199c52684ab0d0e1504522851114360acc108833306ee30546598a1e8a23102c6488be30666285c15f82108a0713745d181970a56021c04684ed008601041598657142e282c50d8607029e0f1c20588b7025d1406441815d0a02286c159821906660e0c1bb836b14a2287c5118d2f080e34a2280c8830a1205742058be3142e0afc10a8219035e0ccc1c18a1f14a234bc694423982ba02ac05f80c11446291c203860b0b4608ce6a9812a841b13740df800f039e075c50d8a4d0e661b1c1028a491746065c295808d040e03d2102c50911062da208cc01709b608145148233023228b424d8bf1064628f410682a3054e28445008ca11b59083626d8017023228b424d823317e20c8c51e82051452009c1068a110472014c02f84f91402286426b8bd902b2102c61c8541147e28d41ab887f08ae252c46288f7095f04ac2c0812e86472efc6c0423989b608145148017004e08cc08c8a2d041a284424d8bf10472005405f8a21067a101c0558323140205645f7812b147e23dc61c88c509ae233c28380748647136c08c8a2d0936005c0138205145208cc5f8820d142208e400a80cf00ca146c6d6802317be1b0c61c88cb147228fc45a832310fe25ec0a4815d029e021c2888a091a9e0cae01f8a148473126c26d8b570a0e146428b8a3d146e22cc36486d519c908365f8849b09b632846d684d71402141c27c851902b201d451e88cf11a2231445d8927123a3374409832b095e286208cc23309b608145148127002e0464500801d1422083413f82a7051e0a6c51e8a19142a2cfc02f81cf1a6a1d1c13b827b0362086410e82350cce0dac2238777094e210c360420d89b60464500801d1422081451481590466009c00b820d001a002c004850100be140c50c840b047228f459f892f146e29e4199838306ee0dac51f8a1d14421c6c4a5894f12a2231445e88bf11ee249c4f288d5025e04ac663825f00ea16043528319096a28d451d85410cca291468c87ed0f1228e253ccba3167e086407980f5058202440c68a1514120f1c53c492f881605642858075119e231447b8927025e331c12f860d0c161a945218a3514761a4e3ea86c08473102c50881590a1a01d446788d3118a22f447b892712e204bc0958cc704be16043528735146a28ec52185410faa199452286c10b3e28e423e86c318b616845d184b9147e28dc24a8cf1068224ba106c4db0232280400e8a11040a28a40ac8233004e) (ReplayFast.packedGroup 6 0x1c646ae877f06de0dec1638a23143e35a450b4a7982320be450981cb01ae293c26e8027002e14a45878bbf145e007c00e8b6114062e8c0cb8a7919092c3e08c84dd01ae293c29482f91426005c5c98a2f003e00745b08a03121a2e8c0cb8a7990b6021c38dc4ed0cbd07a608c82f91426072c06b8a4f09ba009c00b888103d22d844868bbf0e3507a6440811905f2284c0e580d7149e13740138017003e00645178a030a4a31fc04482bb1436102c6148c51129606fc0f488c518263432486c11905f2284c0e580d7149e1374013801713961c6e517801d140614b463f8089010e0b1c0c48a7885f3046406b8a4f089613740938017167e0be45b0871b1492243452886bb145e006c50182cd0a5a0234044804103391c6e17c8b610232035c5278b3f0396137401380170a522e4c517801b14060b3438d808910b624be277877e921b046417c8b61125e035c5278b3f03961374013801711021c6c501801b145e14944098503094200546988a9e8a0722042df8b3f09ba199c5268bb3167606c40d98491093e304c50b8a1f148e1a6c1e080af0c16162422c8b0f13110be608c80d7149e2cfc0e58027002e0be44868a491746140c5018b1514a20e0c4528219042e200440182c119a92c565d1811909ba14a459f8b1510b621a443a8a5514a617dc38c86550eea2ad430c884d0cce150c3d28820962b046417c801709ba2cfc4e58a2f004e12d410c82c1056a285c50d8d490816282c6b18ba10782026c50f44b582320ddc1b58a1f1446101c22b8951117e235403a84b7096a34a2486cb3f121a216c440886f10f6294452a8a53070633b2486c2f909ba2cfc4e58a2f0e36280c285890d00ea286c46a82b5117e08644a8836b162a115a38dc4dd059a14b463f808885f32cfc0df81cf03ae1c6c50d8667124e102c63d8c7d118a294442d894b199a0e0c401844f0f321e8452983c5143d072e08c80d7149e137409380170666072c509835506ae0cf41a48b6114a2288c50f8ccd167a02fc4e580f501e628bc04f801d0a86280c3e9819710021ffc44687a105f218c4333832d0d7e167a0e5c3330232035c52784dd002e2cfc0e58b61125e0d6410c8a51059a280c00d8a2f0d77149458b881283972cfc19981cb14922e8c6598219042e0b0435d8a51114a200c4008cd58d22199c0de87cf0f46150a35dc33306820d345118a1f017e06cc00a80f30cce0bd435d832c99672cfc19981d303ae288c3338341066a294450f88a5176f1e8440141cb89ba2cfc4e58a2f0666072c10c82cd056a280c50d890d10b62204437887b14a229546768a52939714945f88812921b102c285823900ea005446788c511ee249c097825f198e182c3528d33148d072e19981bf039e074c0eb8a1b1446199c6218341066a182c3068a51143e291c52a8ccd0f962bf206bc11909ba005c06b8a2f121a292429181cb0292053c0ac8a0b1406131602080868397046406b8a2f002e13744868a4917fa148c4098c3914a221fc4e58a1306ae2d5c01384c516c2006450181cb118a23dc65b8a2318fe2edc2a1849f1a2131fe63f84dc839713744098c3914a20d5c3618b57121e252c4f081f908ae101c5118cb3002a072c2684cb3893e12845238a4d0b5a2dbe35487ee898b13745fe8523102630e452883570d862d5c262894b129e231445e88f7122627945b781f9002a127c2508a47149a1aa43f78c938af615d409644c597fa13742918b571026116422b8407144602fc00a849f098a12842a186670be21a0c2b8809f013a2be2642c4dd032e021c63fc043008229e650b8d491415243608c89cb1426035c5178027024e005c31a815d1106243450180190a1e01d45b088cf11a6235446b8bf1118a22f445f88c111ee244c4a889d716de30fc53c8d8d07aa286c5268a2303b2128400a4c3f88960ccc1a480f501e6287c04d819e921b220c0ae84dd0a4e24345b083551ac2288c53c8a1b03b230fc3618c3914a216fc60980150156032c2a18a470902340c30584d1149a30b4096855d0cca23dc52588c50ce61e0c48d822b18af294c50b8725008613c261fc4dd10262c5c52886df1826005426981cb8196072a609c49f0942291c6818a4c94f3220c0ae840b18fa29e422b490d89ba149c441815d17e2204c3618c3914a20d5c6098a1b16ae315c1ea845908ae30fc511890d07f6100405f8a1f06520b7c5134c5782ba252c4a788c5117a23dc4f28b6f002a127c2508a47149a2fd63dc8bf4987f220c0ae83d508b2288c4868361143d2d5e0098b56982705746148c9314f3252c0df88c514f1272e08c80d7145e137400b8ca1139629245f7c52317272ff440949cb8232035c5178ca109ba009c00b815d1106272c5b0892f1726280c2878075119e234446a88c5117622fc47b8a79123a254465b8a1b116e288c199835f08b2115c50f83b5078a10041e083c314a6289c50b8a0b0e4a0aa410e804504992e4e00b80270232035c51789cb16c2220c0ae8ca103c613740328527004a2f2c40988c7142e2c5c4588a5112160d646b08d491416010404482b3143632440e48c929397057465084dd17e2204c28384df0a4e1354501801300ea233c46888d5118a22ec45f8a79123a254450d88b9972622da409c4d709b2127c0e5c4810a85035e08c84dd004e005c06b8a13003e00745b08a030396)) (q (ReplayFast.packedGroup 6 0x5c4598a1313662d8400f8a2f177e2ff42688bdf149e1204525887f148a350c22b4b0f99fa1fc24d9c8b31426102c26e852b0d862e8c0f3819713662efc63d8bbb145d26ce0cb8ba30fca13742958a4f0e0621fc6c3845709ce252c32b88c50c0e307a459c40b0d862cfc6508a4f145e21fc53c84571922252c4a78a4d118a22f433288f713ca292c095812f0fe216043c48d2680ff034c08c81291492035c0048127002e0ccc4598b61174603d407981e7031a0244501806301f6282c03f890d94a2316c61c890c80ff0d5c1a0834d1426288c50f8b3f1942293c517850d00ea234445d88ed020a0ed41e383bb142e289c21882df00fd22ce1aa835917b2284a0f3cba316a5034e08c81291492035c00584dd004e049c00b80d31406018c5f78a2f003a006c5098b6103ce0ccc1c18a51096a2c5443f8a4e83cf137410c8217056a0aa45278a171166247445d88d100ea141c2868b93145d034e08c81291492035c004800b001a1374013801700a214ac50d8b93145e034c4d98a13003e2d845d1819701ea03bc0f38a51161e0dec42d8bd195d6197c2fc80a883cf2e8c20584dd03ce1b8c5278c7b177707045118361143e29e4694885b10ea197c5cfc5f714a529e62da85a91a4d26ce20584dd0a5626cc5288b19172e2d845dd8a7910b62e7c52782cd04321dfc1bc87150e3a06f25cfc85b16321374295886d10f2295452985f71aba19545cf86071767254c691812e94f31374295845714f2252c50588c50bf2064447b86571753181c0974b9787062d4a4d9c40b09ba14ac0f38a4f059a08544d9808f0322065c5058b6114f2216c43a877f0e32294a53cc4571a92253450b88bb035e23b46478a1e936713742778c7f116f216c3bf41e7881621fc22b8c911296293446288f7124e04ac097825f0b021cbc39a8a470d8206ae3ea8a5481a7046400b84dd025229242958b93145e035c004833301a6284c1ab801f14a22d8458c8b5281a70ccc08c81291492035c004800b002e086403d82cd149e034c528835919ee2d82094c0d70012003408c8027002e04a452881ab0d86316c59e8c391426293c517801f1106142400e8b61140633340288bd11436102c64d8457149a252c35888c511ee04ac09785810c0e167c52341ab823204a452880d7001a137400b81e7140606ac5098019003a2d845178ccd1026140626f84d48357005c09380270232035c0058009025229440f380630356280c26e8501149e1aec15a8a2f0432006c1c18b608a03143c280807516c223446b088bb144624741b688b68357280c31a83331366284c10c82b5149e143c0d588b693670d545b08ccd187d079e08c812914a2035c005800d09ba009c00b80511436102c0f389b3149e14b435d8a2f14f2284c00f8b61199a2c3c42d886f10f6295452987191aba1dfc1bd82c7143e362c50b4b0f881631f422b81c30382252c5268a23118a1f4449386c10e5e097a53cc4dd0d7628bc166821907060db41bc8b611446287c2de8ba9183633024d9c40b1106324422b8a4d1296231447b8927025604bc12f85810c1a1cbc5238a550f961b020f3c11901ae014450d812914a2002c00b833303ce284c10c80d3059a293a0f3c1190252294406b8009001a079c1aa8c4316c2181c305860d199a291c281ca5503971f2c2cf40d38666046406b80511436102c004800b004e005c10c821700f60afc50b88b31236231447b812b01a62d8466680f48253035c0048119024e220409486c30396019403185031172293c59f8bbf121b284c00e8a2e9173143c6348075148a23542a088bf1366291a281c88106660d5c1a08a1314462cfc6508a4f145e143c2dd807511aa22fc4d286470c1618345238a550fb210fc57941cb82521b0c06b81191406014450d850306b2072a281c40b110230a4628894b129e231445e88f7124e2794095812f04be16043528a47149a15043328a45149616c417cc7890fe1072e08c80d71406014450d840b0d8622040058027002e0ccc1ab834d1426008450f8b3f1942231c5278a2f116214244d68be3142e0afc5cb41299102035c005800d023213740138127002e072c032806305f222e45b080190b7e006c5098a2f0252293c292850309a613a455841299ac2143c511807511a2234c46a88bb117a22fc48e88e312a2269445b84570c8e0d7c094860b143e038452380971a4922e600b80270232035c00581cb024e019403182f91102003426e88b9149e272c517801d14260ad425a821891730be4440850f00ea234c46a88d7117a22fc460891312a2275c1ea84571446103c52a850114261b7c6c6876b149a1cbc3eb86c08a03143c03a88d5117e254446888bb123a22e217cc33306ae0d345098a1f0432085c0d981af056a292c50b81e9835a293a0e5c0d70016003408c8a0300a2286c0f4835903962d820f4c40b185231444a588c511ee249c095812f04be1604306872f0d4a291c52a86931499072e06781191406035c004800b004e005c1998357069a284c0108a1f0432085c46381b300f60b344588a4b01ea293c4be89ad0da22fc42808a2e81af046426e801701ae293c0e5814902ba053c0ac8a491416280c29484c48397046406b8a4f09ba009c00b81cb05f2284c53c8a4903d2294459e86bb145e007c00e8b6114062434666852d10b621bc43d8a5514a6) (ReplayFast.packedGroup 6 0x22845294a61832a13741648a61149214ac0f38c3f80120232530cb3f149e0b240ca86c309ba21f42848c3f09c213942718085001a002c0048211166a03b434385631496150c6a78b9b142e282c1f5846f024209341d18a60987f2cfc52786c309ba023456f800b0086084450b868715a7353c5254203823201fc515837d15a6284a068c11909ba005c1018a1301a229446288b610032007c5018a2f162e30fa628c11901a229441018a1300fe28ac26e8017199a0e045f18a03003a28bc5f788131492141c26f807509aa233c46a849f0022231445f8543148e03cc47b89a50ade182c401812d10b615ec3234be389ba065445980f5143602ac05f8a23038231aa068c1190406284c03f8a2b09ba009c00b8be316c2006400f8a03145e2fbc2938a490b7e314452782cf18fe063c5058c7b0efe216c450889514a629542f4860d0c86267c4d088c5117623dc476812d01a2041a63dc52709de13a463d808898ff149c56f808d09d631ee00684d298a313745f78a490b7e149c1ad86df10fa304c26984eb090612045258a450f121fc44f188bb11da24745f58d5f1416285c0c78c1b85862b7a5f1c1190406284c03f8a2b09ba049c00b8be3183629240cc8bef174628bc07a801d0182280c2a1852b0be2307e32b865f112e18ca60dcbe30232080c509807f1456137400b8c1b149e272c517801d14060654167852d116602340478a1b001213bc02080f501da1de43bf8a0b0122158c3978895148a29542f3841b020e325412f4c1b97c604641018a1300fe28ac26e8027002e306c501801d117228bc1a2835117e2204c5118a1f09be02fc26a80f3093e341260dc87d14261b7c26e81951166286c60d8c9b149a199460f8a2f18872fc461fc5271025307e525819509ba14246a78a1700860b0c042808f0012138c07a80ed0ac6150c5cd8a0b01360fac0dd82509837065443e834506a2288c50f80bf184631145f88563013628bc2a18a0b0a122e6a5f1c1190406284c03f8a2b09ba009c00b8ad3145e272c5f78a4f17b22922569c11900fe28ac1b38a23066613740138017003a1b8c5694bd986ce288c19984dd0dbe22e4569ca03032a22cc66d8a1a9167014415b8bb109ca0232101c11900fe28ac26e8027002e080c50188b314a20dfc5ec8b610036210c5178b39162e2fbc5278ad314912f661bf8ccd1726293c5698a49033232ac4548b35100603042b7854297270dfc1658b39114e086c0eb88030d22199a569c37f1776286c1018a030a1e01d446788d1118a22ec493891d15a6086410b82bd142e06b41158a4b0e1a1a44529889d10052b4e0df81d304b6105451148b38232005c013807f1456080c50184dd172622cc5b0801b108628bc5f78a491172293c59c84dd17de292445c8a4f0a4a204c2df837106ca287c51180ad15a6286c5e88cf5025a0fec20c86070c16295452388950e8a163c42b4bd1815a13745f78a490b7e23dc47d88c5117a237c4c580e1012e29142a08481148e134c30587bd0922162245cc87d11722f0e36286d117592b4e05684dd082a33d447b88fd118a22fc46788df125a01d4070825b0a0e025c0e38813148a29342af8ad29167080c50184dd06fa2eec50d88b3149206645f78ba3145e2cd405580bf001e288c59c8415149e04ac2868cc311f92eee1588b95839e0862459c37d0406280c26e8b950432086c0df81d303ae288c33384150362096c50b89271166231452788cf139601d42858a2e972b0b2c15e8a4f1166285a5c9c119002e009c03f8a2b0406280c26e80d705620b2c15e8a1b149e285c4598a4917de28bc4868b5380362d82486c333033232ac5d18b35017e030451185430676027c50f48b38a1e21f40d680751496235c33288c11a122932101c4dd05920eb45b0884304320854199837f04062942421c1bf039e074c50d8b951445080e16484dd024e0dc41b28203143e288c25884b51492066c295808f0086010450b8d1f141512d605685bf01c2237c46288f7025a04ac30683fb082a295450d805104f61d143a58a4f1af629321d6c2c906fa065410c81298016233206bc3330432086c0e981d71446199c19d884280ff046426e8027024e005c22580d7001a002c004807f029205540ae814f02b22d845248a0b14062e8c0f380ef008217e45a1809b013a0144295808f0cae287c2a18a450c32165409487f5041e1dcc38188af05a62f7c1fb872503761eb40908829049e0eb407f412994aa286c42d81e706662e8c26e8bef145e04a45288b97114a284c52787570dc2326c25a412988160ccc3c68a790252284c37187f113c223144938cc704be070c39784b58d822932094ca7906660dac1668a23149e1edc36e87350fda034e624825e80ff046406988b31406243408c88b3140601fc06981291492035c004800d09ba005c25a8a13003200745b08a2f17462efc29184d117be293c240866710fe150c358859f0c0e186452a8b15881e2f0a25ac1191166280c03f80d30d86035c004800b167e32845278a2f10fe143400d8a7900ea2d8446988d5096a22f445f89e512a21fbc22b87b107f6101c4d9c32f144522ce06981190252292406b800909ba005c29588b314a22c6462d8c39142628bc00f8b6103ce065c3fa837b17a203ba459c11901ae014450d840b09ba04a4524852b00fe034c3618009001a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c0118a5118b630e45098a2f003e00745b08a03199a0e0445980f5143602fc0608a230a86070420a8b6304b6287c493833716d9008e22e86c301a2052408c807f1456137401380170fca008c5b0815701b603640a9814b1492280c505852b008217e45c3808715be293c00682c90e062ff42688bdf0cbe292c42d892080471f9422e86c301a2052408c807f145613740138127002e18f45248ba30046280c0a68069141617e468e837d06e60d9c1018a2f177e148c5de8a4f0cbe150c42d846908ca2a7427584e90d0a292c0dd8d4f04a2285a011c11914922e8c067845d01a2052403f8a2b09ba049c00b80650a56210c38d8703095a008c46588b5120605cc0808a6117460dcc1b38bbd0a8602a406080ee8e3714ac455871b170d210e1648c3f166918f63f286c302921374093815b02a2280c50588b30082286c5c38a4f10fa2dc4509870310862fc42938c9b010e2b7c52680090586199407a8a1714962ea431e8d4e96e313740208b87149e1b0c650837d059228bc45c80850a12285c0058d4f04221a1c525445d81a2052408c807f1456005c5b88b6108ba2944666838101ea03dc0608543013a15bc505880302a222a45244b7181a2052408c807f1456137400b815702a6052c5248a0314162fbc2958041145e2b7c00f82c914251176068811900fe28ac26e801708ba284c5b88a0302b600745248bef145d2dc608c801700fe28ac068845d1426052426e8127188628bc1018b7114922e8c29581e70012030404384ed183d2dc608c801709ba01fc51580d1029205445058041170e293c42188b31436009c093820316e22e8645c8a16970f0b3c296808e96e31b8c43e85091936353c5d648b980820b0c1f5808f08de13842718121049a0e8c07f4843868a0d445118a1f017e026c622445d829213741be83ad140605340ad8a0b14922e845d1809d1a2a2cd2068c11901a222e45b0845d14a2316c61c8a130993007c517445d91722d8406886c3023201fc51584dd004e005c4218a2f177e32845278a1300320d6c501852708ba29240cd8bfd1166286c64d8a4d0d66134427384810cbe291442d85b917c5117626e852716c23284509835b177e293c36185bf10fa304c5f18c1b08ba286c028808909d6010c2688a170992291c057860b1a0604b452688f70cca23146b88a4a899313742a08591170e314c511445d977e293c6508a1316c20d6c2df887d183613742938be3031e282c3618c130c6a117464d8a4d0cca1ad435786b114962dc450b80430112002464284c9192229142a0855d148e13c4057860b0e4a30b43c18a52992316fc6624c8589ba149c09384d10902150c5c3859f144631ae5ee863098371b0c15b82c31436285c64d8a4d0d5e1ac45b84be38d8613744598a1b1936293435786b117c62dc664d8a4d0cca292c6af870b1236247446288bb11ee24444e789e303f21d943f881c104b21cd43c18a23025e295469e8a5288bb13742938b611942284c1ad8bbf149e1b0c22e8a4903362ff44598a1b1936293435984d109ce13ac32f846915bd117626e852716c23284509835b177e293c36181270c6a16fc43e8ba908d611745b88541148e18b4057860b1a0604b452688f70d5e1ac4462885713c22b2452a4b71831e282c5b085bf09ba29145c38beb144623b41ae88bb143e278c5b84ba989ba22cc50d8c9b149a19945258ba9117624746af8be3942e2f660218c1a975324444f181f90fe207043c58a2306ba287a490c4dd0a4e13ac2408adf148a0b0c3c48a170fe20f6c6af484391722d8406886c3023201fc51584dd004e005c00d801f14f2280c5098b3f0592210c527890d04221a1c52589211492066c29588b3011e286c2768043142e357c385891b123a231445d88f7139e2f6423b865b07f62ea25ecc85b112e1d9439a8a5492431a1c33386b1149629e4421890d167e293c16486c3024e21f42848d4f142e06bc50f835309621e2c30887f11446278c4f588bb118224dc47382ef01c20b64055832c921b2cfc52782c9024e0ccc1b88365143e288c25886109173034408c807f1456005c45c8a5118b630e46668381142628bc5f1801d140522e606886c3023201fc51584dd004e049c00b8921140624345178bbf19422fc45278a1317b222e4524819914c303d405f80c1177a150a45cc50f117201d41a2835111a6235446b8a23143e22f445f88c1017e27944d289d701e6298404f85b114892f665098bf109ba049c199837306ce2f6450f8a23149206642918bbd0a86291454e878d09ce197c32b8b2d10b6181c52a87b708321fa4628cbf7025d243608c892114060344361807f1456005c00e8a790406284c59f8a4f0a1a01d446788d311aa235c46288bd117e230447b89e5134a275c5308a49033232ac5d1890d166a02ac060812d0a86291c303857f0ad2196442d87ee94c31f9443e86490c8e1dac3b685e30c1618343838a4714aa15040608a450bce15442f28a0b0fce294c0c586a111160fbc0768a4d1056026c33287ac92430344361811900fe28ac26e8027002e06544598a1b124232845f88a1317c60ccc1b38cdb1445248608c807f145606543f280d109ba009c00b8a2f04062984509870317c60b3c2968ba3011a2b7c5248009008601040768a17141602442b18a450bce041c47888bf124208a41da83d308f2) (q (ReplayFast.packedGroup 6 0x289c0fa8a230676104416d823914922e8c0cc8cab166a024405582ef02562c6c49a423990fa1fc44f089e313ca231445d88bd11ee24dc4d1812f05de192430585531a4d07d605f8d7682e7046401180d714060a4c50d81cf053e285c035806701a209fc26e801717760854199837d06fe0dc41b281b116c2294450f8a230cce292c00d878b015a1b445178bef094229242df887d185a35543068a4714aa1d2c34940d781a2008c08c84dd002e035c0b98a1303ea293c5df8a2f003e2d840ca88b3170e286c0218281142d07d608c80170046034406b81731426137414682391436149c4598a2f032a007c5b0417389ba049c59f8a4f03ea29240b9814902ae05444598b611416286c1be8287174107d613f83ad09b905ce62d8a51194228bc53c8b3f149e09fc26e812710fa14240b98b611aaa291c2a08a451ab6282c020818f1166021450d831518b629446508a2f14f22cfc52781270016002448682110d0e06bc3338a1f0d620d4c258861114460cb4579841d05c505ce284827f09ba06541be88b314360a1c50b804311720214505800917362cd407685630a85035e068802304fe046426e801702e62d8410180d7142607d40f8801f145e2fbc2938c7b18fe204c524818f162e282c5288239149e1dfc42d8c1309a62cec2408a4b1922291211cc27f09ba0a641468a171436010c56c40d784fe05cc5b0820309ba035c528837f0432086c5dd81d7096a286c3338a4f03620c52101cb8909b906ae0208ade81af05cc5b0827f09ba08e4527852d01ae29240cd88ab125e2b7a06bc0d709ba049c10184b50356086225ac52d0016075c04484ef08bb1de43bf88950eb108e613f84dd047229241d6c52b033622cc56f8a1b00860c561438a16847309fc06b8ce302e62d84093820314360a1c50b81b1035e199c50f81d70962086425a83651445080e06b8127039e2eec0d5c37106ca287c51184b1096905ce26e83ad032a284c4598a1b05020a3450b8a4f01b3010c5c340d18046046426e8017145603645b080d114060a9c00c801b051e0a6c5278a13145e286c50b8b3f0a4a18f2068c119145603640d5802304fe137400b8203142605cc5288c5b1a5a0344524852b0472293c452877f09de1c5438e8089037a002c1bc821881a328ac1018a1318b603445b0827f09ba049c31a819d00820c54527852d0112002c028821914360ccc1bc836d08160a0c50f8a23142e32dc38e88f70efe231442d88991296294c1f0c3c508a50c561018a1318b634b413f84dd053a0a4411c8883142e286c2838527035e073c5178a1f043216f41a5836d144632dc66088f7012e2314522899f0a82191c3058a4682e7046400b80231456080c50980d101b22d840d5827f09ba009c093835902e61b0c59f8ca1149e28bc14e829110fe08e453c8a171436138427284e30a5629240ce8315049a094410e8687035e03fc5138a4b143e048c20083b70f1602445804315876a0fc41f083f7143e289c529878708022b0c62a4173823228ac06c8b6106b2005c0118203142603440d5827f09ba34b40b98a4917de14ac0c88a2f141629e411c8a4f062a285c14183c71436014404484ef0ef21dfc558874510b6199c52a81b3081e287c2298aab191d0c560c88a0b09ba14ac38e81b1035e2f2c3bc877f0cce287c00680090d6e19443258c610b3e02bc52342398406284c26e829d0522285c50d8051179505ce00b8023023228ac1018a131a5a03645b083590fca034403281ab04fe13740938635110216fc0ce804102e6293c29680890016014410c8a1b08160a0c50b871d036206bc3bc86671496287c1c3872f0e7a1a5c3c5831514aa183409788f711fa231445f899f13c224b432387f104c612dc0e48907004905ce5b085bf145622041018a131a5a0d643f2827f09ba0a741488c35142e286c10c81b1035e01443338a4b143e0e1c5e586d10f16141c62a89e5117a268c323860b148e032c254801481b306ac011827f0232005c06c8a5102e6280c15382a1051e293c5098a1b167e0e0c5ca41738406284c62d8172840709fc22e84dc82e709fc696838302e506ae0118119002e052403380d11405036601181190356036450182a70542293c59f8a1281b306ac011827f0232137400b82031492220429f8119002e008c06881891416080c5248065019e09fc0f18b3f194200845278a2f118e0a4428488b1143608e44be8051039e005435986670d0e084419980d88357008c08c84dd002e06ac524820314060a9c150828f0536293c5098a1b142e14a431ecd350e3a2ac46804203832e03420d5c02304fe046426e80170406280c15382a1051e0a6c5278a131436285c4e580d7039e34d45178219036206bc53c836b0cce292c50f8a230e821b5c3c5840718aa318c4f080b3118a291c47b84a9025e1b0430681aa8407008c13f811909ba005c101853f9426117614482a3052a286c5278a1700a2344a101c119002e008c06881891416019444080cf04fe078c69680d70042231c458897d01b205ce10c81cf03ae286c333828301b706c450b40d986ee0dac50f8a230786101c229894b129a231445d88f711da04bc082860b013214fa068c27f09ba0344272852d010a293c02882911435034613f84dd011a023c028804314360a0c50b402382321374013801700fe28ac068814908ba) (ReplayFast.packedGroup 6 0x27a445f897313ca22f44d18c170c9203842be85e3012212e423d86750ae21a0c51c40d389b6009c6508a2d18b628fc3618023141a005c0698a01003609145b040d390fe017426d80d116c2034c06b8a370a3e090e0c2808c81af21fc0688b610b82017426d850902de035c0bb8a091ab629142a08a3504861ef43dc8a21096a28ea121c16f0a1217041ac887f0fde305c4f289eb0b0222f4460894f1346239c22c86490206038206bc4db10fe14245e680d116c205bc06985c106b2017418a808d143213dc279827b002a110c0638a43146a1ed43048c16804f008c26d8a0d002e035c0138a2d0936339c51b824310b621f44358877147e290c520837f162e3572121c4db0486280424d8ce7146e143c2088b6102da01d446a88bf134a234c45e89e5119e2314493805d0eba005406380c50a8628d451086930b4e28fc323837f162e182462f8a430ad61e5e44888028d2716fc323857f068e33bc3f7441182fe02e45f88b34804f136c00b8023141a035c1218a01003614345b0817f01720df459a8bbb199a2e8c50c8a3f146e346443e80268487136c0c18ce1059228dc121885b10fa21ac51f8a4306fe10bc23b424389b6338451b8a8716c20b2402e8183011a146c51685bd09e6141c0428411002a086410a80c506660dfc1b884b1144228fc50e8a191a322d444f288bd13a21db43b587350e66290c51d842f0cca28e40de870904862904445847481af008c26d8a0d00ba005c51480d714021a4c516849b19ce28dc0b888830a1e01d446788d311aa231445e88bf124e238c4a889a50eba005405580c70172031451a8b611442169c38d80e10c8e192422b8459012218242f183fb080a0ff41da8103148628645128a090e9e03e413d81230552012a3aec1bf039e075c5e68a1914761a6412e469389b6035c5008a290046283402e8017003614345b080b9048a28fc666838301e603d40488149030205d403a8a371412234444188bb082223b400a8217020a129c1e1861199ae199a122c0b90a1a017426d87e510fe346420880150922129c27d84a50cce28ec2a18a35169619a43dc8545048a05240c08075146e234c46a88d7117a22fc460897113ca26944eb84b90fde1f9c324876d08fe0d3440b879712be271c4ed424590fe017426d8027028a2864221843d1486288439883ad158d035e26d8a290046283400b80d716c2091451f871b1b4228b43498611029205dc0c28a09146e220c28485bd1ab629142a08a35082208641bc836d143a28840588c608823075c2088bcc8c23136c6d08a2d0d260174046851f146e220c3088a19039e12c45fc469389b60afc50a871b0d2605240bb8185141228dc1e388830a1216f422c8d491ab625344a981a1148a22ec460854111da24744d38a35191e04241168647143a17a438386770c120de43d18a411472290c44286950abe200a38dc05d09b60ccc1a5833f143a288406281d31876085c0d986668d27136c1598a19057e1a4c51b88830c211a4e02e84db0c3e147c58c80870cae01342fa81150a86031c0a0461189b614240b7861114420cfc202845712962314493825b04be06fc0e3872f0e6a28ec52184a70c971f24360461180ba136c0628027187610463638a3a848b2d8426d8a2900ba1f941ac887f048a14fc50c8411145a126c28d8ce709a62cc426b808d146e08542af814902ee074c5228a0914422fac2028bb911e514fe26d8a2900ba073c5fc8219034212c40a481771412352450a81b1035e199c1c384b5818a30ea258c085011a13dc13d8277086e2c12208c5c109b63464122887f06b2017418a814902ee06140b98a09146e14245e68215002a06842538d491b36199a18ac5c109b6346443f835900ba0234283851f004e28dc0b78172848b21fc1ac805d09b60acc50c80d3145a126c28d84d309ae16842af8543091e162c2c886650a0a005451d872f037e074c362825d1442249c3dd824481a7136c15f8a150566286443f835900ba34642e08315146e187c28f8185010e013420884b1018e03140088a35144214142028ac70e5e034a258c141028a03e41fd8a25077211444a5894d118a22ec493891d04be1d74116441190fe017426d8027018e03140088a3514421414563872f075b27a41eb876a862b170426d8d19057e28541598a1910fe0d6402e850902de2f340b98027002a05dc25384a5141228ec51a83c70f720bbe5bf845882e7031c0628a35144204662028b9d158d035e03281e30046136c5068017019e36b40be8021145a231c45889ad19b2034442d888310fe28dc51f861f0a3e2c6432e40d182fa02e402e84db01a2023428384f3179a0052068c17d0172017426d82b3057e286401385070a12021c51b804d0c3e2e8c0a0810d01dd009e02e84db179a005425384fb1476051439983fb16cd008e00b811909ba008c06b8a03004e284c152801d0032293c5178b6100cf2efc4e540278046046406b8a0300ce034413f84dd002e009c5278b3f02e60df41b8836516c2287c511801b145e149411c833306fe33d45e88a508473105420c8a1b14aa2254654417384fe086410d8bbb03ae286c333828501b5009e011811901ae280c035806701a209fc0138017053e0a4c50b8a1b039e05cc3618c5b194229445178a7900362d841be82110d0e06bc3338a4b143e1abc358878b165e))) (q (q (ReplayFast.packedGroup 6 0x4340f0826716f104560b48c008227136c51480271422008c506805d002e0d5c08a8a2d09360c840898a0100322d8405c8bf1002a0c8c5ab8a3d0a0e145c43f8a3702e231a403a8a4511a623542a088bd117e28d44f289a50b4a09163f781738afe191a089c4db14220c8424d8a2906ae146c1028b61022605240c28a37110216fc0b9824486431b643668ce4848b126c02e8015037e30c41028b6109b628445148113030a28dc2df888102ee28240a4851b06ae1f941228543146a158c2af856109a61ad43338a3b0d0e1ee43f789e313ca22ec45e88ed129e323c22c8a1d05f30ed4189831106420e2a122c5bf1102017426d85410c4a29142828beb0bce1cbc47588ed118a22ec493894d1342278c12e84570c861fbc50c88331701044e1028b610a36126c26d8113018e150c51a85ad048a0be451e8bbf06460e462af84d285f30d5c36f887f02e5091626d816f02c228dc504861f17fa17d432b417389b6031c51a80c514422b1c4f288bd129e01740b984571432102452186290e9e1412089c05d0a36021c046849b06ae136c61885a117fa28dc4408245147a2efc16384d3009a157c24785430cca189451d86cd0225091626d8c3117fa28dc440849b00ba00540df85a10a36021c04683570eb61b7c12286070c4a18a42a18a351486157c3da84d30fde1ad44f08a3b118a1cc449389f904ba20ec50c84091ae9091602e84db02820514089850504ce03f435c843b0ea5081605c8bf11861045626d8a29004e28441ab8023141a017400b801f003a256c5b08a01017205f408c8a370b76220408a8a3d0a42023404382bb058e286402681130c4a13ec3148a35002a290c0df840d0f6a334412d4113828205141fd8112823305f405c805d0c3e147c5d1808d0cae03bc3b78cd2822b136c514887f02fa02e4508895b06ae01742dd8119011a021427a84f30282051400a83fb037e044c07e84370876286452187350409044e01f8115022603e450a8a25077211444a5894d129e231445d88bd128624744f28391045a1fc440288110e0e30f208cc5bb09b628a443f817d017228444ad835700ba04640b48a09048a005425384fb094a13cc51d8141028a28d404387b901f20fec01f87ef144a28544f283b9117a253c228424589b628a4508835712b604640b48a090b7621fc3ad817d01721f9402e81bf048a150c51a809d01da03bc2ae82f914320b4c102803f0e66049451d83f118760e1217cc01310fe017426d8c5304ce0774510813f028a28ec3dd8ac701f2181c31489e1144a290c46283fd0e62367a122c1bf0b7605f405c805d09b615043128a45028a0fec1338a19186e096c51d89270cca231451c89e105f1046643f817d0172017426d8119146a12943128015048a05140df843312960fec50c88c51b1d04662dd887f02fa02e402e84db0232005425384fb147609143dc8b7e823316ec43f81bf0866286408c820514421ccc0ef8a3a8867004c2dd8c5304ce0774510814514761eec3038c1681a7017426d84a50c4a00542828145037e099c3978b691431009e01184db141a017400b8027147a2cfc06981111402116c516801b08662d8451f8ccd1725116e1658b3f00ba136c24d85190646134c598855f043608542a1848f001e1894345877f08d6117c0a2443389b6005c0118a0d00ba009c51e80d3022228041658b3f1a32006c5b0817f01720df459a8b39177603b410d85a1037e074c0eb8a190ac628843338a3b0a8629143dd81b30c4a28740a2833b0f1a0fec62587ec8223060c48240d389b6009c51e8b3f0046283402e80171452034c516849b0a320c8c67384d316622fc458b8a370abe34d45b08a3f02de22042a18a190e36164431280150a0a06fc0e9872f04ba28844938405118a252c22b40d389b628a40138a3d167e008c506805d002e034c51f8111140214841668433011a022442d81770efa1dfc026873f0e2e199a088c4db004e28f40118a0d00ba005c00d8b61017233341c1811101e603d451b8091029205d428580751412234445d88ed020e04142f383c3103e2912219cb3f00ba136c29082cd011a02240a4817702fa28240268b610e3627fc18ac379035e086a069c4db1452009c51e8b3f0046283402e801701a6280400d8b610172044451b88810629044626d861f0a3a2e8c0c0865d0cae03bc0a0889f0ad2044430243158172136c68c805d02e2142c2dd807511a6235445e88bf13ca25444d286470c92181c12281751412179c5228541146a2b1c2bf8a210fde074c1b58c3b069a184410b4245817205040a283fb08ae0ccc1a0834d01da288450e8433013603f2069c4db1a321f945148b3f00ba1484166808d011205240bb818502fa28240268a3716c216ec440871b0a7e28640b980d11442101408c8457146a25342a088bb17da2912068c1d31876340410a40278046136c506805d002e009c62d8ca1147e28b40698a2901a2280400d8b6102fe02e41be8b3501da2e8c2b18a370a8621f4252845b0029034626d8ca1145a316c51f86c300ba060c67082c9010a023451b850709e616ec43e8bcd002a034405580c7018a2d842a18a350bbe28841a387bd0fde279445e89d10eda1dac38380d702c6282401f8a150e161c3451c8a410cca1a0c30083ef147620ac398888b1485035e36185bb10fa1fbc4f588c111ce) (ReplayFast.packedGroup 6 0x12c2089c4d709b20034089475d840219fc488871b93ea26c236fc4e709da134400680868d77101c1a084568d27226c2fd865e8c23235c10088c1122d16f605c817501dd13f64fa89f289e7148c28b84dc896b279c4fe44b18d5a1dac5b289b888b707fc356890f13f626e221dca8f00f1104e29184118bf2197a123c24703ed0cae41d8a7d12950c8628d852709b9091e18f893b121d08d628f852b09b908162688bd7022713ac043410d95460802069c4dd17de29244418881149e1aec52840d181da158c07a40278046005c26d8a0d00ba009c13f80d11402034c514810d017200440078b610032006c5088a2d1942116c10a8a3d16620a4c27b8a19021f10ac13d410d89b6005c0118a0d004e034450080d3145201740868a2d093600540878b610032284422d81cf147a0a4c50c410f8936136c0698a2917e210441918a11054a28f2086c4db002e008c506802701a228040698a2904fe017400e801b14222d840bf837d166a03b42b18543094a189400a8141028a073c0eb84211432199c11180fd050a04340878a150362091a069c27f00ba136c15382a1051e0a6c51e8a111432285459f81cf0e8e34d413b827b043206c411a843d0886199c3bb84a70d8200543f980c70fc10346013827f0046136c506805d002e03440c18111199e02340428a3d0a0e146c27a84f7145a034c05580c7017203140078b611442299400f803f142228240898a3f18b604661bf8218822728dc5b08163145a28d42d585430fca34643de887d068e177c3f78c1713ca27a44f5857d117a22fc46089a312e6239c32484b901c2178c2f4847b0122024c52085710f522872069c183028205142158421143203f4143832a81a3009c13f802309b6283402e801714520344516849b0a360814046808916c205240bb81851412013451b80d30156031c062800f026a28d451085050b4e0cfc6308a1d0226284414482a314321d1c51e4113994206bc10a40d389b6008c5068017004e09fc02e80d1145a146c0468185146e02240bb804d141205241028b61093628a40328c31002a034c14482a3143228f40ee8bbf0e8e199c06bc7170ef1034e26d8a2d162e28fc44085a10936009c50880251942073c4658a9f143222d42af829112f629142898d5a81a3136c514802704fe008c50680170232284406b8a3f18b6034405580c70172003c51a8b61043208542d5871b06f22874069814902ee318450440d384fe017426d808d0962148450c82911479034662d827f00ba136c069808d011205240bb818502fa28240268a3716c20c5406885bd0e3628745108c8f18c223ac05888c5146a249c2528625002a14140df81cf0e5e2864202826281af136c5148119142212b4013827f0046283402e80170fca346408980ab018e02e40628011001e150c51a8b4b16c228843de835906420234044814902ee061409a8a09009a28dc2ef850518c222043978a1d158e06bc4f28215117a104c4e88a3d0a12035c3b1432186b2136c68c827f00ba13dc290851f147a28dc148816f1432305c13d86090886290a08cc02704fe008c26d8a0d00ba005c151801f147a2d84290817d0119044e26d8d190fca28a413f805d01a60234044814902ee06140be8a09009a28dc5b085bb11020d640898a3d167e03445108119043208540d7838682332cfc0df81cf03ae28643338a3b080a1c5c3dd87790fde1cbc4f68bdb04c5044e1ac88810b76136c68c827f00ba0a442848a191ab6073c52280150a82129c27e8a35147609ec3dc8443182e182452140d389b613cc2908015147a073c1488a18804f008c26d8a0d00ba005c0138a110226034c500801d003228b45b0849b02fe02e45f88119002a0c8c51f81bf16ae28f4190850709ea145c0a28a37085610bc43e84b481a7044c26d80271422008c50680170306034c51f843b023302e46668b2681a7008c26d8a0d0226060c03280271422017400b832101a628b424d851b040a02340438b61056e0b0c1ad8a19009a046405580c7018a150c51a8a210b5a07043de8611124e24ac46288bd121e278449e81f90fda0c740d08b4d0f020b6405083e70621184602e84db04b6097420b872f148614fe31485048233136c0c1805d0a36023415b8a190936044451e8c31002a16845fe81bf146e21f408c86250c5228d452187b50e6a1fbc1c5cc4904b904660a28505085e1ae43a940d389b6009c5088321002e008c506805d0226044451e8183003e2d8405c8119146e21f4284838b01a613d42798145002a10ac21781bf096b28645b58a4281a7136c02e8111147a046451b85090172060c032808d010e0adc16180d31432285402685431b4e02745a6837301d90e2e05c805d09b60ccc1a280ed01ea28842b184270a8618940a2411389b6009c5088023141a017400b8a29022628fc1c58a01003a00645168b61093630e458b80b91192339c26b8323146e141c27a8a3d02e2220c03a88d111aa22ec45f88ed12a2116422b83fb028a05d450483c3143a0dec0798091013e041c2f38a448717136c0898a3f1452009c5088023141a005c1c5843b96c2007c5168c391b410e2e02e84db017205f4666811901ea03bc51b833306f60dbc0488a1d0716282408a8883147a1484219c08d010e0b1c026438b817205f4077805d013a150c25286250b3e00540a081450d7a)) (q (ReplayFast.packedGroup 6 0x190a6b4c6f3099d3596270865c9ac72c644004d518b8e35426b0c0410bf206440924d5d8a1619026a9c5c31aa318642cf4d498e7a1dea6a1c8ef1273279c49c49f7997a27da69ec5cb093e167a69dc367017a162c2ca80f5000a2cda699c6b70ccd2dde18f8b7708a134c61008d2f8cfa130a476cb3f11da08640d881d70ccd34b614987350ed534ae212841d044534a6028827a9a4f0e0466d4d2188120cd42294d1d8f9e12a42cf4c3f914a2cf43bf49778e4225da568c6cf187d27ee4fd8ad09a33150c2e58d178062135a68ac6091afd344e44687450eed34461bc802b043534361f48312983f138426e4c178b76305a4e6c4430289251e32285750c91250e261891d8aee12f2476cb3f0582086a0f2c0330a46127c0f2443b911e215a0cfcd51025d04de21d84c080ff136c03f835914a101fe26d833316c229441a0834d06ae288c50f8a13017e00bc0e9891d0a862914686821704221b0c6508b3f04fe28bc52785b500fe29242e381e701e603d45018091013605240c0850d141601d450788d111a6008c4fa89e711da25c4083854f098501fe26d81d3005e343410b8b3f149e21fc48e8a45194228bc2da821104fe1b0c05f8509026e285c15f8a0302e201d446988d513ce27544b889a50c92153c2f384c3141601fc60f8a0e826f136c0e9802f1a1a085c59f8a4f194228bc284863510fe084413f86c3123a29142a180bf0896251c3328683149a27344fd8943026e0b7c68883b9144d04de05f830f065a0ca404d858f0b3203d400a813700f6067a688c2d905be289c1c783fb08062bcc687c7d914a927362da89cd12da27843b586a30d4212e44ecc5550fcd251e0e984db1496199c38587db0eda2bcc19689d907f60b6416f8957144e251c1dc838e9a1b24742a181d3005e02fc26d81a1036606bc5258667142e1f6c579832d07f60b6416f82f5144e03cc1dc838f17462fc44a18a49145e27ec44086d71236343c1148a4f04fe2cfc10c491d83a600bc05f84db0a82027c0688a4701e605242d0855f0ba62fc42b0855d149228bc4408d0d034206cc0d78a4b142e1b5c6878a4f167e33bc10c8a0304fe142c03a88d111a623544fa89e713aa24744b889a50456191c33a857d0971343e284829d1a9d343605f802f01e62fc40a481d309b6085c108830f06261b0c59f82d905be0ed45138d0d00f6005435984aa9a1b136c5248a2f149e142413f802f0a72280c03a88cf11ae27ec4d4894313ae0e3c3b6840107fe1c1c5078a1b09e2307c15480469a171eac34a4cb98a5a32e2684c2b50e82341e3bb84e30ef93416166877c9a0706bc1094d018fa207541964cf783ae33ba678c4a109a933be01a88fe99cb12a46724ced8b962d22673ca8f098533963ed81df0d81336e3e78cda99c71f4c4004cdd8fa6336e2e6880099b315142a14cd5886a202a669c2cd0111263e4c7858894ff182453f864699a3017424d8b04998b0b340464c1f82ea307a661c1cf00b609ea4d3ca9900f126264d489a70c8d1c162c486470e0a262256dc31f0d5a2b6c49f423382ba08ca5aac58916aa04c2659c29108ad12d62c4883b096a262a655c1cf00be09ea654c48f09a5325605c8c858856318e02d8144973702bc00d858909822e6c4c44be1838e0d1c4dcc6ad0fde2f844dc4c4b863e34ec3f74c4987ca11e2621c9e71346192261fc49309812b660c78ad8987b22043f74adb93aa26f24e9c9d315b61fba3b1c7bf0ec5231646284c0986f0f2422a44c5809e131261ac7590ef130c614a83c908b130b615f8314983f026c07648bf917e274c3b64c1b8eda2c4c2284bed85662fb2609c5250a321372601c66b0ed12fb602a808497c72ab41184bdb921a03925e8c8b903fd2f361008bbd94ce039a5dcc5210a5a13725d4c04f010d091e0d2824691c71e441e888e2848f070414082469743013c4664aa18f7a241e3f7866d0fd50bb636c878b06a21fc216dc2db06761ef417689070fd5238e55080e2917b22f447180e4973b058c2f48642973727ec4b64b89832a2de24bbc3ed04a1230e4618976936b27544da4b7f81ce2dc603c8a8d951a238a5b6c6470b0203825b2cc7b0efd2d8e05c80ec96a306fc00a4b4d9aa204c25a5c9a10c912d1e202844e965f147429484dc964f1cbc2824b058c3e1412580c06102892b6601f808e958f066c561c2c901192aae1f5847895430bc457f88e0950f053c1e1845894d312fc532ca6901cd29860048003011925ce4ea897293ff23944fccab300dd27ce6b2876c93db27b407288c311d1279645e89e50fcd276e0628b36925b24b407249cb82d603924d8c9a911cd10462948410935b0fac23a497d8cba138432c495f8cbe13d432c495b834e08024aac29300ed252e260866f097524f656d8972926f22e4100493595720802497c8bf11ca03923b8c77109e124b65338200924f253c22b492190da103c19584568dbf1b7c32f48f7808623da48acad51221244e0e78276921b2a844714907980624da481ca7d13c123de02882ad01111c6e3b6867f0e36273a479c00901dd23ae0d183c105e123264f6895508b1231e25e88c5968e1daa460c03f010922ee56e81fe9173275448a48b59506273a458c36f108702fc07a47e1917a1f82419c8c513721ab240bc8970c3a1972408c7310ed51f8648981fe8edf22ac32f47638e62) (ReplayFast.packedGroup 6 0x13721cec9710985082615e81b1043504ee527813b041228bc52483b114060e745228b61145e006c524816d0b6e2976525807108fa339a1d8c20907621b0c52e86d30a6e0dfc52f43b1948a16bc16488cd041204ec5b081290012013c1d88537042a0dc41bf80a7037a010c64f84e1161229de5288a0f141621f40ab8d5a87632914333854309522d8462d86b10bc2167c30385af14962944507847d10fa055c0118a76841304ec3328b61145e08241d886c714990ec65178a4917060d941bf83b114a12e0e3328a4d148a28bc52485b31706294462d8bbb115a280c50d816d00361ccc09b80790d5631ba5c1ca45145e29242d9887d0762074c41e827f056207bc50186ab02da295e00d8ae6907b08443438218876329145118a03068e0ec2104ca2f149220f452b837f0411295e16488cd0276013c5b0883d06660d941b8837f148a16bc3328a4d14a2291443e8a0f1446287c0ab8097194d20f616488cd0cca38ec29b43b1803605b462e807087471c7c1f7860317050e763698a4a81ab035433f4307850e353a17ac347194d04ee09d84dc843f285c14f8a02828729343308a4a82770e8c1be854316e604ec0608bbb165203d42c7858b0b1a235c1ce866503ae1b0410c8217002a1d5c15e8063085e06f410f814301360c1c17a80fd08e620f41d8439d949e199c10488ad0739235e0e98de9166e018a456c27f14ae036e06d821a841328bc36e8a50827704ec10482bd056209fc361837d0a862dcc1d18c5b018203d42c7858d002a018c4ed839d0cca280c50b8a4f14962924528870b10fa353c3b681a913ae287c4d4809b11ae282c0b38074873b292452782719c7e293450d81c7144504ee527837d0a86030407a858d18b61b0c5b983a3073a19940eb8211002a068409d8a17037a0c1c23c885b14060a7c569413b835e02a41f5804508f211bc1388063027610bc0908603115909c6138842d049a1c94456439d86fa150c06080f50b1a316c3618b731c76199c00a86870d061a040df81cf073a285c52b8a491c7f2934528887d03df07bc50d4a57853e0a1c52b439d873a02a471ec3eb18870114128439d87ca11bc124830b073a088a1d1c37d0a6e0e8c527453785920864094853718850e8e2a184dd06fa2dcc36182c9119a0e8c71d88b30016199410881a1037a0c1c23c885b142e286c1438ad29c77199c005868704210e8e16488cd0086327c27184e11c7602a41f5812108de09341d18271044538ee0d783e504a1297636e86d114b938e60d48d4e9bcf0b2c59f8b391156086c3be877f0d72379a4dac9b50cfd310e1648ac3001608624b8cc4312e138de5d38c070c7d2e9e19d8ba69af335e410d4e3589ba38bc2a14ac5868a2b12719c0bf18a51176345845c9c6314ac2e380f501de0dcc0548041168611a40474e2f8b9637b2716c8ab1ba538ae65082189c53229c3be4e27915614d432d4b658a5a2efc5b241d18562074410c41e58b86079216ac2ab05a938960e98b38951b2a340384b7196e20392711c3eb09c60942710c675098535d63d98d749c3f22ac294865a9c3b0fac15e812504a206bc0534e1b8e121db270cc107150a01ba184c61b018e321216ac37f18b62e52127c54309ba22a41278595183d093e45485f90cbe138c2728b09014e0dd41f3847910021ff4239812118b60c2407f83a3083e093c16a4e1790b6196a460c2bf118138565478072979f31c43b248e7979e239a709c9a911ce0392708c0e50b0e1fba707c6090c8d38360ef87d1065d382e44687e29c13085c703c00f01e532a639e8666925f19942508ca891ab24bc46a4e0581ce15ec06e4cf18cce123c6784e038a56186c027865709da021a700c61b1b8518f659f863c9bff06c469a4de3893e378c69e4dfd8082030407780f506ee02a26fdccbf0ccd015602a81449bf3030c1b580f49bef170c2918de49bdb2efc6f64df5808a04926f9c8a5082137c658884549bdf06cc0544ded8a4a37926f5c1d301960db46f582190b1a01ec6f44deb8fa60db410c8217065a1ffc15f869105ee06f2671c36d19c537a60e9801491db0b044764de78d1a199a6f2c49f09ad378e5ef8de18d62199a6efc3ef0c0604926eec7990d2925164fa89449bb717dc39284f0968717e45a18dd98b16196a6ebc0bd02fe36b24bec19901e2165c4be4dd58c36061c0648d8a9ba72cfc3bf4dd1825a31940724dcf8c36061c32e4dcd8bee1c642784dcb8bf237260bd865a9b8f1ec42cf4dc58e3e13c26cdc17b1b35370e2fc817b0cad370630d817b0cb131ae3e9859f166e31aa60fc65d183e19626dfc2ab04a136f6453877e9b771f2c3cc87f89b7309b41094db78fb23542681c2bd1a0535961c088a7167a2002596c5c70332225c30c8d65165936d60c5809b01e136ce2fb85290cbd36c627184e50f5e0fbc4138121074e20326d7c199070222a440080f10ffa11cc04d868307de1eba6d6c6271b45369e44b85c30827064c2094da58c4e060c6d1c42f028936860c1852b0c362b7c0a281410082367e21080fc9b3b13ac0924d9b8b86148c2fc861b0cad365e0c281449b232c6430d859e9b1f186458c859e92071fbc48188389b1b2cfc16582129b17109c0a24d879156196a6c1c1b504a1360630d81449aff06d438b8b3d1af71e8434a4d758d961434398886513a7274c3b54d71980e)))) (q (q (q (ReplayFast.packedGroup 6 0x34746c78d910c0e2954507840f025e23f447d8ab312e6316403884c301ce280c36980950a56293c50588a51685340605580c7019603945078a2311be2c6c65b44498a562c643e784a91a3a363c00a8d910c0e29540288a0f0eae103c09788a511f62d0c62c8a0b05ef025407342df8f9e28ac254833306aa0d2c19f8a13143e288c0eb8c5b019634046728e0d0ffe363c6c882df05ee36e42244a6583da28ac33383bf06b239ba1dfc4a9002e008c00d801f141e280c50980c7009e0e3e0eb801483db16dc525847d0cce39740f68a510f9e22a458c838f0d8629742618a0312de066c2958d891506197c50585e3012a041a1c7c8a90b6e11f4732880114260ccc1ba86db143e130c04b8a6483db39742db8a4b08fa199c36b8a5d098639bc501896f06660d6c1a983471cda066c29589451426287c51186b50d6200ac0658af3065a07b46578c9f07f60b640d78a2700820e3c50b83bf14153976011801b003e283c5018a13018e3972737ca4b0dae16dc23e8a5d0986280c4b9852b11ca27a407387f1012a216c5a18a0a9cdb292c36b85b706660d6c1a38a131446075c06587db1aee33944ed8af3141e10a4011875714ba07540158a029cd7149c01684c49cd30104733c52d059e2b7a732c37f11522002731c0451b2939660208e589cc314ac5a14e5f914614a416587191ba539761648da095332a640384e5b8b9a0dec0784e598a5a0b3456f4e57898624f462a4b4b92fe2d2a137c8d900e104e601781810a52018c15a8d350c7a08641bb81bc80f7075c06084a9005e00543e785cd18b60e0c68e82190d8203d4137813900f6018a72ac35718a92dd60c58b748a0314046f24e5389ce138454e471b8e121c6a728c0a901dd393e08f811d07ee012a726c37b0b9a1ff2725c02b0182065c1bb80f49c931ecc3f74e4781822e5a326c8230c9a20a2722c383100500ee650803b09a9336e4db89cf0eda1d7442d833319b5390e298802d09a11c0601987009c83000400282769c7714bc5df84ce9c67170c298802d093e1342718c03f07e20942713c87f0fe11a76261869d097537666ec865e9ae72efc29984d283ab0ccc1ac83471456288c0ea8b38979b2c5c2674ab7866607fa4fac04f1b5927c61aa82a302de2f324f7cb1709a9279e62c80e68e032c5c38084d493bb22043f349d59132200a4e3c195076127061f88ab6937f228423c49bd854626ee0e281fe935f163c2cc84d4935310a430c899b8fb2215a4a4c9b112ea038c2ab84c291bb252446e4961933625824ccc99b133125a64e3896892bb27744ae48cb93ba232a4b3c9dd12cd26464f88990932b27bc4ca490b93de242a46dc9ef11b524ce4f7893292af255c4d7498792ae261a4c7c9a9131d156e4d4855a8d5b2754356498b93ce262a4c2c9e7130926064f38980936f27d46b946ad937a1ab24d7c9c10d5926364df86ac931726ec356467f936e19fa331c9af0cc516264c68588930b262c2c4455b930a156a4c3c9870ab5260e4c1855a930326042ad4de38062378a6e6c1991c6136860278da098d70da46354be18f762f825cdc5ab173532460b18c9099e716a46794b9585522e5260ac6c7182925c62dc897092fb171c4be4c178dba305a6c7c7cb1b1d33b63778cec8227149c0894d5b82c6356a630c16118c12e4e62d8b929aab055c6aa41ad853e06b2614c15d1851326e1468c9a87ab05741ea4a9591022a52599c66516652d0e0c88b4299ef1ba467b48eb869223aa63dc02d18f52e5e01a8b969a8306646a04c7f805a31fa0fac36703e9330619f8cc0964706045914db7805238ca6dac19b1c4d34f62948dcc9a070dc46814d37818234f2684c3731b69030e0618db695b30b0c56c4c9582fe3252668c51719a134061b68d0099c31ba46844b57800a2d5a033c03100cd044602b811099130adc6444b3b8de62cea647c161191d2a760188a9c995f0d7469b4beb82c62faa5fcc02b17f130360158ce095fb0de457e4aed86ea2bb2571c48115c507a62a18caf04e20ec4524866703ae339c59c8219042e2d8413f82c9057a06845018a1702da07a452549718f1a0d4c4b88c0d0fe1339e06088ac995f32841d849a7885604fa456c5cb01e9166e4d3864884e30ec426e86fb177619942418a490a86166c24f8b3b09a61354293858f162e235c52788ad149a294433286c504e1166e2c8859b09a9329e65280e6986b199c59f8a5f83ae0862428c8a710050ec626e8a4507620b2c59f8851145e292433381d716720854199837d06e206f45b080d9195d21461d88b3f059619944288a5106fe229c5dd821b1a0e11dc3ac8691109e1fea428c665076228bc5248a5f0fca17846538a4514be2d842d78715167e0b2c428833306ca0dc461a8cb9195f16bc5018a1f02da006c04b8a8d951a039a61ac66510b622544508b83149a29142d78a031446287c529816d174e17946574b838e2a199429688b3186921463328b3f0a860b2c104883d1776086c50b81290026074c00781a103662e0c68384770eb2213c428859e94bf199459f854305960df40608209107a2eec5b9821b1652285c09481d3034206cc0548a5114be329e3658a4c94bf29142d78b8308f20fbc5268a450b5e297c4398a529707216c4508a4d14bf286c5018a23143e294c1428ba7079e0f6c11449718f1a025c2ad43b18276) (ReplayFast.packedGroup 6 0x17944418a0b14a6293c02087190a5a13c26f5c6670b5e39c45018a4b08fa0efc73c84c312de25b4539897315062c6c4d189d111ca2fac5058deb14260d540738553012e192450f885b10f6220c5298ba5149d37ae33387cf0952075c62d802b0d821cbc73e81771bd6283c65b8a229cfb00ac0208e59149e220c3b58e7b84fe0a440428051143539e61df84a90d861b4c36d8a4f1426075c01582cd04320ccc1b683791a02288c50f8015012e013c6608a0e9ce31f3c2548e71077e0074503807b142539c65258a5d00e21b0c36986db119e293c5098c4703ae1b0439787410e7a286c52a840d051e097a349c44514a207b45258a45145e11f426e85430cce1a4c5018e6d1ce239de5038e75818200a46194e71948a150c3e78a2f0b5e18d41df84c312de29cc4b98a83134623945f58a0b0082063c2f78a131cde039c06f897f06660d0c1a785e31446287c1f381210156077c4ed8e0d083a03fa737c18f008202442a980971bbe192450f8a5310b60dd41f3887708f20b3c5274e6d94961b4c36d8a4f14260b3c1bf8db1805630d2349ca450b5e292c2a186670d26281c03d8a130db639ba349ca450cce150c3e785af149612a41df8a5d00e21b0c36986db119e23445278a1316362a0c45381d706fe0b2c5f586c10ff6282c39e8a550d2611c423c83fb02f2283c306812e8d270fbc1f387ae888b28bc52281ed0b5e292c23e84dd0cce150c25487e50dae11140a48693145605a403f816f02e2057462a8a0b1cae281c5018a0f13d2010400b80c1009e3134042801504fe06fc0ef81dd1b5f288c50d8991880a096a349c4450292292c51786d7148a07b42d7863508fa1374333854309521a4c50380c10762284c6158a03005222cc50d8cdb1322130c0118a0f009e36b400a88cd14aa06fc13f82cf16d6293a4c8c96f12e626444f487f099b7216c43e8cda985716bc525847d02b6283c00e84c314e6234c039827f054a0a2c5278a1b03ba1d044cbc05b021d0ec601783b08d2705241df8a6502da055c2618a03141e25cc02780c713d236b43f8886714a911165258a2f0dae1f9452281ed0b5e11f429e84dd0cce150c25486970d2628ac03f888118aa395c4f489eb002e008c1df8ab312e62e145078a070972191c32480b9092a181c2f389671416265c0ba8615105a30ac501804f002a05040a281df03ba03e42224c2b802e12a400e807514260a3c0eb8a1b12cb016c00a4693949628bc36b8a4503da16bc31a847d09ba150c3338693140e03047368965140606544e38a131856130c0118a0f009e23346d6827f059e0b0c52a8a4f142e219c6a4c1a51a9d30ae0ca896f14e625cc4d189e913221fc4615885b19b721cc4338a4f14a62954167852d0e3235224c8c33306a22dcc50f8091013625fc2f38a0a92cb28bc5228a5d004600745078a1302fe0ec2349ca4b145e1b5c52281ed0b5e18d423e84dd0a86199c1df8a5d0986280c4b78973150623944f48beb141601040c785ef14260d6c07387f1012221cc6ef8a528bdf00ac1d841ed94962914517847d091a13743338543095229240f68a071746030434981490bde29443e7807b1b22284c50786db0046203c5158159029e280c50580290a56079c2fc8df3168601041bd8a4f0fea13c450f82a30e0e069c66d480f8cce150c3e780c1095236445078d8f02922e8c1c08b29115200a43fe8a03029a282c6d785f91a1236c432f45ef94921a4c0a48a450a7a13742a181ed140e03045d18a4b08fa199c25486970fca1b5c2da8e71145601fc73989e913c625cc26184b9002e008c24a80ef141e2594048861b1c0626444bf859f183e280c2f187d502ca195c2f78529101e22ba738c6930292291426e854303da281c0608ba30cce2cb452a8db31ce2005c6e68b35140600745094e718b6a292c36b80c108fa130c539897311a627a43f8833301ea00a45018abd00e536ce42d886510ba293c6d98a52957b030419980f5000a00bc509828b068a286c51187db03e91a4e522853d09ba150c0f68a0701822e8c525847d0cce12a434b8e7114a21f3c03d8d1d1b1e3644509860714aa283c36d80231cea28ac207812f11fa23ec47c8ab312e624e454180710986280c2a68547032e00a429581e7020e0ccc1bd8a0b143e1a4c0d38abd05e139d650380c103322ca46b28029149e280c15280711522233c24a8b1b12d604bc09688dd083202da738ca4509ba150c0f68a0701822e8c525847d0cce12a43f286d70b6a39b47388a2b00fe39cc4f48ab312e6130c0118a0f0302186c701859f14061af403a8015051e016c50d4e738fe21fb443487b11aa22952738ca4509ba39b42da8a4b0dae150c0608ba30332373459a8a03142639be00e8a5c9cdb16d452586d7002e00a452e8a0283db292c33384a903da39b452887cf163239844548a2b02aa283c0638d909cc3052460f861b141e054c0a58a031cc2282a736c3bf0b6e11f436b84c312de29cc4b988d313d239b4515816b02c20d645018a0b0fe214ac42d8b429cdb052453287f110b636e4501852b1686282c04a814b12fe283c2f1861b0cb536e60a4815302be01cc5078a0b0c36031c64285f91c3e286c1498a4e94cb0ccc1ad83471426288c0eb87db13b6283c0a98a030592080a0f6c667077e16dc525847d095207b45158a6514a21f3c58c82df1a02)) (q (ReplayFast.packedGroup 6 0x15642a8854b0f020dd41f4889d0ff639343fe86eb18b61b9450385c5145e284c52783bf1492130c615896f14e625cc52e8a83134623945018beb0c92039c505886b0686063c52a8a23085211ca031c4dd0cce150c2548a4b03da018c515819f1492170c29181e516ae284c484814914ee281c06080670062394c68c8015149e195c32f86c30546186c30c885b141e29540ac840f1406014450d873516cd29de2e1816b02aa280c507802d131124265228543033e29240f28a130a46170c2548909140e030403380311a32293c0f486b11bc60a8c528807f1aa2181c30d887f14aa299658a8a0e9213079450985c309520d544848a03005a37dc0f48ded0d86294452785b910fe0a8c3f889e911720f5c73e899d8046283c4c4c1851c0524260f28a1306aa12a4150801900ea233c4698b1b16fa1eb452885b90db21fb468087f10f62354c4348a548f5b170c25487cf03d2000c6a98d911a3a29545078607062f103c097419f948a150c254819f029207440b8815d140e280c50780310b96149c0278204833f12a40cf8a0700ce00c42e58a4f03d214044418a5100fe1b0c35885b118aa34dc4f586071311067e25485b3062e280c293802d03d2294403f88811ab6282c020819f14261b6462a89eb13622e14324855301ce008c5078693809e05dc043419f910200b425481d70dde2d242c8858f002a1b0402780510e5e283c50d840b033e183452a873d149e0a445c78c28833f067c32343178b6614f425486970d26294403f88810e36005c0118019141e284c06381d70dde0054280805b0b1e286c360828f0e5e01d446788d311b2311c5be89ab04ba097c3f58647062e103430a81c91212267238dc5b300e22a3446c85531aad1a4e2d984a9162e07a400b8003006601c468e8a1311b2181c1aa89ab0c82154c546406383da291426e8a4b0cce150c25480631492170c0f28a130e36281c34981491cc2216c45488a3115629445298a4f0b721b6453287090fe227a41eb876d054a0a345018a1b005a22ca38dc54303ca284c29185c30182019c0cc80311ca6339c68c8a9d149e373432f83730d8611ec501885b1146287c1528a53034e1c6a349c1e51426148c2e18a4b0cce12a43498a03005a066c7198df703d237b436f847b09d61b0c5288a4f10b6228c56f85b906b6294c16187f10e12285c4f181a5136d1a4e0f28a130b86006403888cf11a62c6c5be844514a216e436c835b151a1fc404a885b0826282a222c5230b8612a43e786eb03d222a400188011b9e34741b48a0f0c0e288c056812c80c707b452284dd1496199c2a184a900c605240e88a070182019c01885cb1ca6339c52781e90a022cd4077833306e6294436186b11426024450f81bb0f5a02a42d8887d1a6e069c176860713d227ac4f18b8515fe18fc178854f0bca0ed44da8a530e0e1c2c4158a1708d2310a0e8c14902da055c0b18a03141e39ac505406383da291426e8a4b0cce150c2548063140e030403380310b96293c0f4850114a21b0c3588ca10b6221f469b8a130c0e191c4d189a116fa2a0c17687f1143e0ccc68480f314160244182406383da291426e8a4b0cce150c25485b300c6280c293802d03a2284c0f48a510db2336c6ad8a0b0082063c56c8b8715be285c527827f1a9107a658b86eb0a01074601685270b66075c37782c9169231fc63d8219162e063c0c1846b14ee32e45274063948a16cc0f684dd1496150c3338693088a29440318a1306b6006403888d318ba2df452787f1177e1494439886714a632fc52a4063948a1374333854303da11145288a4b0d26019425481d700661bbc28085910b1e005436081e900c601c403a802304fe283c10c817900b60ccc5058a1b19220a4c4338a4f0e7a2952031c8d115062fac505817900c61d040e88a4f066631720f4ca4509ba150c33384a903da1bbc01985010b1616442228a5114961a4c2d9863503d20ccc1b88a1f012e2a340118a0f190a286c5b58a4f052631a25b5c1ed148a1374019863503d20dc433386ef0a8612a40eb85010b1e1b042d980cf0a4a0b2c39e8a9f042a295427584e709d206f44338e1d1697356c50544458dd61112349c5b309521b0c337844514a21b643688a13149e075c01982cb0a4a2ce454f837109d2287c6e9809710b622845a585e514a511162d9863509521f3c58b8501002e000c002803300e2167c6358a1311a623643038a2318b226ac32083430aa6039a0f6c4dd1496199c2a184a9145e07b42228a510f9e1a4c0a48c2b145605a40b7817102ba282c5038a03141e01040608ccd00f600a4027859f1426005446680870c4e1b6c0df81dd04fe14b452a8a1b149e21bc5b54c2b829218d45178a4509ba150c3338c2b140639b42f78e77029216bc525847d0cce0efc0ab81630986283c5058a73018e013c02089d11b5a29547338a4f10d636bc3b5872f0e6a286c0ee82b7021d36be0208e67149e09fc56f84e109c636ba73ec2010cee1db26d7ca13051a0a6450d8a1708560fac128812508de0c040dd4c2b949605b4503807b14261b6c6154693948a13743338543088a29443e78a2f03da16bc525847d091a12a43498a2b1ce2280c6f58a070182333403d80290b3e284c30386db1cfa269462689730986008c507804f02fa005446688b1037e077413f8dae9cfb190432385e30bce) (ReplayFast.packedGroup 6 0x1bc55989828a27292c33389f714de1c1c38e8a17034a0a5c3ae42058db611f445587cf16321b943fc8d2710021e04503833306ea16dc1df8b6b143d0756525847d1156199c0eb8e5f0dd20b2c6708a530efe341c50d878f09de1c7435b873d142e29540e48a510dae16d442e81d51406066c73341d591560b2c3bf8707050a07544f487f10666379c1098017034201bc63c867e83ab2acc4da806f0342005c10a41c996323992012ca4b148a199c2a184a900c6141c31880250f02152c2ac87890cda1e3c33d8a5114a61f3c58b86eb03d21fe444e8b491a32005c44c8a2b1426281c4f88a4e804b18c45258a450cce150c25480630a0e0094527850f140600b40f48a510b6221f436880d3145601fc3f889e916fa22e44a781c903aa284c1518205140e03042e58c2e840b16c46488a0b0082021c0bb8a0f004634045a881fe83ab12a40eb86ef1692164400a41c9809e01445078a1b052230a2069ca4b148a199c2a184a900c6143c501802d03d22944368887d0b62141c0698a130392281c06085cb153a06544568205184613ac56f88b30666013c511827f14361fc450781c117d1072652586d110fa16c41ad8c910fe2282c4f4818f00822b6453d8adf142e09fc0cfc1a51abd034e254802d03d229440eb8ced0dde0b245038c7f0432063c1998c91141500962568a4b0cce12a4283875b177e019c50385b3033e28ac0ea8a030a2600b44bc897b03d237b426980d31216232c528807f0b22163c274802514261b646158e5515822a5a012ca030d2e078c0eb8ab1004a1b0400a8a1b0e5e1cf40278a55141e1034306812f11fa23ec6268c5916fa098c07287eb063207220eac067140e075442d898114a201fc5b28bbf0952075c54f8b4909d2163c55886c10fee286a4c0cbbf09521f3c58b8b5716921b045098355185507560338a0709520754528807f110226045b2ca130db200641508e55163b2f1c0374981977e2a7c67084e914361dd43fbc28f0e5e1cf45c78a5483ab2efc25487cf162e20045ab8b4906661b046408a12833f019c50385b3177e199c25481d5140600b416784d316ca31fc23d88a1033d07560338a070b662efc525866709521fdc528881d10b6228444a8a5314aa17940ea8a130db20d6c00c87f113ee27a44f58ab3136201bc073828b0aae286c4c087410ef107560198a9f059630d40ea847b06ca0dc45118a1f0f6e025c60787ea903b019c5038bbf1496199c254881d14261b641ad801913ee341c3bf87410e0e1c7450d8a17051606941158ab595ae01ba4fbca4b04fe0b140378a1711a60694566481d953e0b2c2748dd28fef019c5038bbf09521f3c58b81e9114e2004267801706660dd42748a1f1212025c13f879593fe039a318ca4b148a199c2a184a900c6141c51785090a1611f42d78a4f14061e543fb8a07018200a440e8a2b0c62294403f86d711021fc44f489eb16fa348c4a789f7142630ac4c08a970d6a00540278051141e286c1448c28952f33943bc8a2304fe0aec22b8405143527de01481d70dd233dc166801506ee08540278051037a283c50d871d08161de4097873d0c1a29524c0c7070e3a310c4da47af837a0852318ca4500c628bc2858a030a0e199c2a18a4b0a12293c3ca87f7140e00a406085af08fa18d46668d1d0c0e1ebc42d8899111a294c31885e502fa190c07789a3012226023d7ca450cce150c0318507149628bc2848a4f0a16280c3ca87f7140e01ec50986e5199a1f3c40e8a2b0ff22004199837b0f5e1c6455a8c7b0ee9207601480c10cce292c3ca8195059e30cc5c380d914a213bc0208a1719b629bc50588a10bce294c38783d3021227dc40e47958f021e243ca878f14a2287c52987cf0dca1c6444c8a970ff62ad465c877514560ccc52a8a1310de30aa3fbca450cce150c51783bf019e018c2858a030a12293c2d78635149612a428381ed14561fdc52885e100fe1b5c44087f1192234044f58b7d141626c45c2894f0082039c2a986430c0e167c3ea87db14aa288c3068409141e115c0bb827f15bd1fde0f68a2b0cce0efc2d78a4b08fa18d425487cf0dca39e4634885b0fee284c1aa8c2b0d8233940df81dd1446286c202828916391fde44684a903ae00ac1668c3506661fdc6808d1d002a013c3184c698cce1b945258b6714260d546348c818e7a31ee615886f14a931a63ba8d070e0e1c7413f875d1887069450b4c2b8e5e1d0439e8a1b14aa0a245c7c40d19012dae04b81a701ce239445c89b504021c1c13f8a6e96cf1b940eb8cb900560b3461a871d042a0de40de41ed8b5e292c23e8667059e07b44848a510dae336c53788a114a617944b88a1f14ba284c1ad8c9114162c560c78e6894bb0b3c1b88db092131b946de41ed89de1c64733819f94a6063c2f28a0b012a2fac4c388f480c7291403185590a961e0426e86670a8612a452587890f2a1e3c5288a1f14a61f3c0cf8a2b03da292458c889b1c9a1fe43fe8a070dd60ccc1b18e61145e288c1df8cc11a02364450741ed83da05240b4816f1416281c04d80c11cb507b633387cf095207b45178b170dd607a43fc87ff002e00c4016885b0666281c38d8a0283db18d433387cf1ce237ac5018a07005203046668e4d06f603d468e888502fa18c20cfca450cce150c0318a4b0f1229443e7878f14a61e5450f866d0aaa))) (q (q (ReplayFast.packedGroup 6 0xa40338989145e283c36b85b5004612fc49e8e72891b034c51586311406009452480210292150c031850714ee05842468a0b0bf22d0c020877115bd03560a48543163222946f98e6105a2281a069ca450a86292c0128a490c62280c39c866700c6141c069820514a2293c3c486d101a91ce623d847d1c6628ba318c025149200842a180630a0e18c4515816b02b205945038a0f14162e8c70046318042018c034806d004a29240a48a4b148a150c28380d314a21e240f48a4f0da2143451781e5142619fc0f68a070062394c54e8ce71bb211ec1b988a3143e294c0d387090eb907b60a9815f141e366c50541e9829222ac6ec85f91416057c0a68a07141e186c6a040d3804a292401085431632203c4548e61140d009601081490a86018c28380251406034c515816902de05745058a07141e01040148ba881a7291403185430042009450181491496199c0f48a510f1207b451781d1005a034c5038e2f149d07b60a485070a12293c73382cf03da01045038a0b005205440468445809e283a0f4c4a90a0e01ec5278509145e00b40f4407b9cce0b3c2778908804b143c0b6850b149e281c51780311c5d00865258a450cce150c25480630a0e00945248021149e01ec2e181e516ae284c36a8445140600b47198df703d2262423d86b114a2283c3c4802301aa28ac03f887f0a96281c0608de31aa200543038a5503aa103c5d9454b90fe16e43f88d0116fa00544a781d4888b29142a181e514261b542e184a9054a1114515854b14a201fc3c4887f0ab6281c0608d190d62378c6a8861b14aa283c011840f163e01ba2a5c4a903d21eb400b8af0888b29142a181e514260a9436a84a9088a29443c4867f0a9618c442d847b0ab61aee54e8a068cff170c199835b140e0304018819901e918c652287890a86079450982a50daa170c2a5885b1146294c384855b140e03040188d19033203d46f183730c36287c50781a700461d722adc0190b722f24037454b83ca284c2e18dcf141e008c03788d318b22a2410081a7143e104c5058449140e0304018819906e603d2224c5b905ed11162a184a90dd607a468c8017140e01bc577844480f7008452780251492292c522854300c6141c2468a2f0a1a11f43698a0300f629443c485b501aa28ac43f807f0fe227ac5be89b1129e07542248a13054611641da8513141606440208d61010e024400b802901ce281a289c3c70796285c52980431bb5112643f86670952075c0158bcb002a285c06380cb053a283c35d8a2283ab013c0288a0f14360a4461340d59496066c0ea8a1317b2285c3858299034a03521dfc04315bd0756525866703ae00ac1648c9f1166010c50d8a170e160a1c09c80d581aa357a09cc1a1035208441b88a1e80f7018c0108a4f0a1a280c52586d3148a11f40128a490a86199c2838b1900f6284c09c8a2b03aa0ccc1aa8a070182065c01480f483ab29142a1807b14260a8c58c81d505bf17e45a1819110b6223c32b8a550c0e186c53241d5948a282c1688a070b6e0752168c0c1032e00a42a580f483ab1f3c25483bf1a0202546c78d9101ce29545078c5910da103c49341399632292c454819b1b9e307c32f8a0f0c0e18642fb84ed14aa294c56f878f0e120adc1618a1b142e106c0d2812f1a4619fa03dcb190f9e12a40eb802b00f6316c73286c1140e28ac2db83bf05be34042244021804a29245258a450cce150c25480630a0e075451580210b8607945df806710262d5c5098a07002e00b41aa8a03054201bc46788d31636311c5be87ad0a26294436087890db216e43d887ec8043291403185070a7a150c0128a4903aa28ac3ad8a4b0cce1a5c2468a2f08fa04e4032851512f225ec4b188cb092a008450986db0c62294403f87890b6a0b4442d87f113d225cc25f801700460efc5078a0717462622168c5b509522d0c50582d1140e2e8c0608197005239cc32f80ef13d6178c048855a8c6329142a187cf16321b94452880116860ccc505854b140e16dc168454b8182065c014837b1ca10b461df809514d100860328a4b08fa199c25481e303ae1ba401582cd186a0ccc1688a510f121b5c2da854b13d225cc25f83bf00410b464528b668273292c23e81d514561d6c29e86670d2e280c09c8a130db60074150806f119e234c6238a8914e62df428982d114a201fc3c485b504021fc43f684bf034a216c43487b1092a285c52a89670e3a186442b89c514de0fec39c82af04be286a168c4a90f9e1b9445286c10eea1df40ee871d05a1144e39787410e7a286c1f0ca55081a097a09cca0303aa28ac52586670952075c374851314a201fc3c486d70b6a152c4f489eb16fa2acc4d8894f0c62216c449889f14aa294c3fb8a07174603040178015027237e407a8a2306ee10241f08a1e8fef0efc073806f012a0a6c5058a170cdb17e4731463199c2286c147806f00460efc5078a070302186c5d18c1e8a971fc43f688690f62295439e86c08a271ba40eb84a90f9e2c64452807b0d82338c6708a070e5e288c50d83bf080a0a3c273c25f18da01ba0eac667095222ac1028a0303aa28bc2e18bbf103a38ec52884e709d21f3c400865f08ce2422102c8ab03360b3c73384ef14dd07563338a4b03aa284c1028a510b6a1e2436d847d11560074289833306b6281c5d1819912fa197c55e80910bc6) (ReplayFast.packedGroup 6 0x283c509804f059a374c044885b00822d2a38dc1630e36010450547118b5e1c443d64757949205d4501862714a201fc1ad8a2b0eae284a3d6c6cb01ce2394474897319fa1a7426085550d4e1fb23abc17514060b3c5248a450b5e12b429680210e2a374c2f7885b031e2d2a388c5af0aa6155c04a869d141629cc02089a30c9222043ab4627948a16bc296862714261c4400b8023003e283c50380b902fa013c66680ef01ea021c1bd804101511c4601087150a5a1bc43fb8a2b148a16bc3138a130cca29343888a0700521eb40a488b782d20574262ca0b098a283a3d6c021148a14f452386f10e2a14b43fb8a2b0cca29342d7862714261c445038ccd11d6030401488ad0f5a153c45b864891d7216c43d886f14a636ec52a48b780521b3c4d289a1117225cc54184c1020e1aac505818900822b7c07a827f156d1eb601086f1148a16bc3328a4d0d3a25bc5398aff13461eb42f185510bce17945058a530f3222645a2882b143e0fdc4758a168f5b14f4523897f0c921e0442d886f0f5a1fe2456c09101e603bc1bd8189143e026450547118a5a1fdc51586cf0b5e1c4434e84c10a9e155c355835502de039c47288e9117226ac0ff864904fe22da3fbc2cf1b791c464b78a7312e62a0c4d188e517d6282c020871b0e22039c1aa87579456063c733471b829205bc7338a2a8e23025c50f85530c9239bc42d8a2b10f62e34529462780421bc42968715148a199401582cd19721de442d888d0eb2073c028883d01120e0c0208b4b16c105d60108715148a14f43328a49149a291c0ba8a510c4e28bc24f8067177e120c59d8525153e2d8400b8a1302da1d5c366835b012a025c38d88131416287c42d887314560f9c4848a528c4f2924522817514a216c40108665149a12b436587110a9e15543138023003a006c5078a13140e1ce45158171110201fc3fb4627948a1c442aa85570a9e00843328a4d149205d452886cb0b621c5429e8a470eae281c06088ad1426242c0a4815b02ce05c45078a0b1456258c50d8c950c0e162c69d86271a12288c52a8a1f10ce38da4b1c1c3051601cc46788d3188e29cc493c25d0d461302485c665149a1b2c0388ae711a2234c3538a8316fa041c4ee87e70fda282c515885b10e60d445298a1f07d224263d388cb8c0620aa456c4ad149222b40a48171076228aa456c0210cca293436584ad149229142d8807115ce234446986a715062df408389dd141628ac0c583b08eaf29140ba8a510b6200840b68a8d066601fc1ad8353068e28ac5098a1f144606cc3ab4711804219945268a4902ea294436584ad148a16c438a8631140e1c4400b8023003a283c5098b3f0e7228ac0b8888100fe211c324855118aa27a4559807505360a3c50b8dff1435211e36589a5134625cc5be84b90d4e1fba409c8810b62154c2ac87f78c92301c62a473982fe0ec2388c0210cca29345248a450a7a16c43188a070d9612b4523869d0a2a29cc4b9814902b6059c0b888d313d2283c5058a2b00e60ec413f8a13052e0a2c50b8a1b07d6011464a842b04a234ec23a81b51446216c5d38a1e82eb291429e8a4700421bc40ba8a2f093e120c2928bcc82eb008437887150e7211ec38880170046007400d8a0f1426281c05c8383199a03cc07a817501521d760d98d7a8e23291439c85570a9e16bc01086f10e2a199429e8a4d148e1d7450380c1199a1fdc50986cf0e2201c4573881311a223642488a831356041c32486411416181c301859f14a61f2c4308a548e2300843328a450a7a333452380c1149a05240ad816702e21c445078a0b1456026c6b28a1f0b2a1f4c6428a231436071419b828b103b01cc54581fe902701c457388d111b2124454189ab020e19243208a0b10b6181c2cf87cb14aa21bc4308a2b14a61e64407c3ef10551fde66680c1070600bc07a8b93029228ac03888d91356192442d886f10021eb63e58a548ebb291439c85570a9e16bc01086f10a7a291c0b68a8d00e20ccc46c89ab0c92216c3ae878f8ff61dc62c788028ebb0ccc01086910f42287c1a5834f067228ac5098a230eaf074c6c64739948a16bc01086650a7a29345238631140e0304666873901221d5c00b8023003a283c5098383172623b407a8a2b142e05240ba829b1782282a3abc0210cca291429e8a4d0b5e18c45038ccd148e030437887150d3a1454539814902b605c44698a0f145601cc4538d6504fe1ddc3e58595190a1d6239cc631140e33343888515002e0074079838314251c460a4817101e20e04515463182da006c28ac071091b2a3c34e402180421372136c6eb1799083e3c2871081b31c741628a6e81ab066c454865e81a71fc4031cadd0401009616781d70dd200ac52e8b39042a06f406c871d08d629ba010c6670a8612a40318507149600840a48025149218c450180d3145603543ad826d140e2e8c060802901ea03bc4c48333141e008c0a78a0b0bf2010404d865715be021c50f85950c3209fc005805114aa286c3ab840f0e6a097c360892b0d86083c544895b142509b60a484a914ee05840aa8a0b141e2d0c020861b018e013c56f8dc3028a021c2e2858f000a00ac38186c1108e09b43ab40d581a628ac522853d0a86292c0128a490c62280c39c80210cce12a434b8063149e14544bc8963092a0354528807f0f1212345038ba30182)) (q (ReplayFast.packedGroup 6 0x12ce0108a45074628bc241853d148e127c5248099149e143c3328a4d18722c5c38085011426005c001800500621b24152807116c2234c46c85b3151226ac1d88a230fa631ac2cf8a2b0c0e220c32343b1868626ea1d1ca49148a008429e8a470132293c2878665149a12b42d786c7096628ac1d18a5110fa12dc0a4816d02b6281c50780c10762284c00e8963054a286c039805b11b236b4318c2650ab7204452a44b7949229140108099149e199452684b314560e8c528887d095a143c2ad8a07096e008c00e8a0f0e72284a25bc5af096e14522adc5af003618c425bc0710a9e2a6a259c6c70b5e143c0b88883054e01d446988d914e626ac1328b8a874700843328a450a7a29245238099149e0e8c5038ccd0182293436384ad0a1e12dc259814902b60ec45948a0f142600041528dad00e62954281c8d90e6221ac63a44b7802e008c594817f141d12ce36385af0a1e14f4523851500e22b9c2a788d9092226ac324864110d6181c28143a3948a16bc28780210cca293400d816d0c6201c42a788d111b22a0c4d58beb0c92282c42d888310ee28ac1d18a5282eb0fbc465409980421994522853d149a291c52481750a0e0264517849f00ce2efc2418b3b099e2a7c5b08017005a168458b8a1303a2280c52886cd06b625ec50584b314560a84440806f0ab6234c2ac89e689670d6c0108665149a1b34259827f057201bc50d88d303861f82259c35b0042199452686cd0e2a29143bf885b1142294c3c2855b0fe20a5c4f58a1713620fac02280e704a2025c0da8a1e813305d428380210cca29145248a4d0a16280c2598029116e02640118a0f02fa013c046808704fe0b3c15d82c7059a01045158a1b142e284c50581c3078e179c08488f1150631344a6825b152a10145288a23199a22c204cca45005222dc01087150cca293425b8a2b0f26294403f888111d6282c2f38967020e042404c83b5078e287c50b82c70086360a4b3c6cb0b5e23c4477897316fa2772475c0290312010472c8087011e284c027805104fe283c50d81c318f91e4e25b8a2b148a14f401488b7148e03042d780210e2a199452686f1199a22b447587931416179c08388f111ea22e462689ab0c8625c450986cf12fa09fc15d896714360ccc0e180f5198e05f4507497d805203043bc877f130222340468a5502fa183450749718de20b341c1821b1bde03ca3c9cccd005206240208e59116203d4043808f1426288c199804f00a209fc0e28a0f0c4f31f450d44b7948a14f401488b7148e03042d780210cca29341678195186625e458a812917b222cc5288a131416285c50d86cb0bce0a040e184b703fe0ccc1a280f516e6288c2c78091065e041c1fd8c4f11e112de48b890f197a25d4623810704ba155c35184be896729240ba850b140629142d7850700421c545b08793002e12cc25b8023003e283c509804f167e0b3465c8627011a022442d8a5102ee13ac50585e717d602544b888f5130e287c3c081b30d291e4e5248a450a7a05d42858a03004219945b0871b0b5e12b42838715149a291c3c98a510bc21b2c4be8a2b00fe34044bd8a0b0082260c50989a115be05dc50789f101ce26d4003800d011127c636585af11ca23a44b98cfd13bb315461e8555138b1a9c25f49b5910214f452385530ab231544f58b851a46190c65b86070c1a288c687859e93431d5c4b385571779260e59f802b059a32e43bc8089130300340288759108a25fe41f859e92fb291438d802112f2284c1ad8b15141625ee5f58bb505ed25e616787150cca2cfc0158cb90ef222543ac8b8308d62eea3c9ca450e3616bc01087150cca293437887f71456189c50986cf06aa1e4c07388e511c223a445c8a8313562fac505804112ce1dfc56f885b113222340bb8a5314aa283c2f2860d0c85259e13f82bb03fe249e0e18a1a8f271fdc51583550e3616bc2a98557012a282c02087570efe2b7c446817714aa283c306840f025e2c6c42d899f0c851d5e367827f0576286c0e181ff122e243c4ba8c47097e1c46351825c8c4f008438a86f10fee28ac522866500560b3465c877910b622644468a5314aa1d640e7805117f220f404481a103660ccc1b68041143e288c50580970f2610245814175948a14f4523802102ea280c3138a2f093e00b459d462782ea280c2968a45004219945248a4d0c4e29443658711140e00a445b87570046283c0be804f010e0234020804304fe0b3c1668a0b142e28ac50983c706ae22044098bd4916f14b40a48927116e28aa493c1490a5a0b3c733808d0082013c5058151141d1d5e3888a07004219945268a4902ea280c3138a510d9629142d7875712f2284c4938a2b06ae22044b34927805216bc296819517b2399c4598a170082286c1408a0b0386179c08388f1189a25cc4934979948a05d45018711140e00a40108665149a29243138a510d9616bc2568715167e271c65c8a2b10b601fc4b3c9091217153c2aa8cb092131b2c2d788471cae15443244757948a14f40ba8a030e22281c0148a47018229243138a510b5e12b429680210e2a199452680910aa6155c34e896d14e6311c4d1864910b6220451582cf032a31144e38bd90ef622cc5118a13142e1cbc50d81c505020972388ca4902ea280c3138a51148a16bc29680210e2a199452687570e361c4400b8023003e) (ReplayFast.packedGroup 6 0x11746b949b583663442134c2690401261e1c1821693070e0c476498186fa0b2c4bd463f8b9a19943788847114e359415c863f0ee925f62e68cc884d309a448c497b84360014109497794ce07fa4b8c17d009e05124b3c189035524560c48e58921706c410a49098052065404648eb851601da465c1b3043522b60db8694908f1bc46de46bb87de11e204cc099146118fe3e587588c0706cc3d385ef8e261a522a5c3830ffd12ce3cc89d481b709fc14d80da874719244d1811598b22df408a869b02750be61058dd284e31f4c57e420f836225da09dcb9901cd045607385590fd50266522853d148e29240108099149e045409d85070a1228bc24181d10d7504ee08a814914922914010853d148e0264527813b14a221f43328a4d0d8a16c41d1820f140e03040148271145605a40ae807f1416283c020804f010e0214293827f145e30542a785550fe227a44f583d7170a1dac31f86a50e62181c71f89cd14a909c61d1820f140e00a408a81491492008404c8a4f0276294443e8665149a1b142cc8a1b096e284c1be8270841f04540a48a49148a008429e8a470132293c09d8a5110fa199452686c5074607440b781571456283c2f780c7009e284c6d684b70ea2286c45982b70856001413d411594922914010853d148e0264527813b14a221f43328a4d0d8a16c41d1820f0a0e1424517849f090600b42698bdf153a1bec34386830d0216442c58b6114260d6c2598a2b0546152c0118a0f009e005430181771416029404a811517aa0be450f4603810e02340a2804304ce0b4a2a5c2a306b621f42d8853d148e25ec505804109e2180c52987850fe2152c4f481bf17a112ce50980210cca12cc0118a0f009e060c0a280151166109c0f044b3948a00843328b61149a25ec5058041031e12cc5d88a1b0e661eb60e183af98e607fa107c3a3148a14f45238021041e281c1d78a2f0906149c54e43af841e281c5248a4500420264527813b14a221f43328a4d0d8a16c41d183af142612dc50d8599145601fc1518305182916660148195116512de39981c3051a2da21d7c4ad148a0e8c1078a07005229240108099149e04ec528887d0cca293436285b1138e28ac03f8305121230544238023053a19245078a170bce05f402788c114150c162d8890a841f292452280210a7a291c04c8a4f0276294443e8665149a1b142d883a31ab6282c0208305145e127c2418527005a134c37d8681142613c41ad85e30c061924529820f13450c161d18a451492008404c8a4f0276294443e85b10cca356c5058041149a1b142568305142600ac1d78a2b00fe204c3d68023141e013c0bb88cd17da09fc50d81ef0e661aa43b58c7118790ebe0c785ee860b16c41ad801f11961eb209dc3a3148a008429e8a470132293c3328a49149a259c51785090d8e04ec0a48305018200a466680f5116230cc199837b0706288c5158a1f1426071444182a303de014446682ad142e0f040d181f9122a08a2182c13b029200843328a4d148a14f45238099149e0e8c4b38a2f0d8e29242d7850916c205bc0ab81631456283c50585ef018e013c5098dad003e12cc52a873110d61dac4eb89d112ea2a2426083b10d56288c0f787d306d207644ed413b804219945268a450a7a291c04c8a4f0746259c51786c71492142409d80c1005233346198a2b11060c140118a0f02fa013c07a88b1119a0ccc1bd8383144609fc50f8a13038a07bc1568a170782068c4e18458860b14f452380c1005230cc5158883199a22b436385af0a120ebc48c88f5060a282c0c480f511620ccc1c18a23137a284a09dc0210cca2934522853d148e026452783a312ce28bc3638a490b5e14245b084b7003e005c0118a13141e316c09d80c7009e28ac44187391ab6282c020817717da286c0f781bf038e005451185930b320db4475832d065e05041cf82e292cf127c241802d187227ba25bca45149200843328b610b660e8c04c8a4f149a12dc5158883075e23a446580e706660d2c19f8a1f144623ac1aa8a1291d700ac62d81b31a35232e2a985570f27192453a869c8e730a4414e8a1b142e172e0d88bf8896f00843328a4d148a026452786c7095a29245b085b3074604ec50987391ab6172c5058041031e12cc5d884b68e732914010853d16c216cc523885b10d621dc52a8a530f961c7c3cc8175141602944bd8333069e1fec50f86871a19172e522853d000a000c0108665149a1b1c5b085b3148e356c50584b3075e24641d88a230fa60da46bb84b79436070c0f743af918626ac1d7869c8967063c020802104fe0a6456f8a1709c2138c1f5812504a206d4053413b8746008404c8a4f0056316c09d82c906fe2eec10d8209031e286c0d081b3142e282c1438d1f143d0e8e52280210a7a291c04c8a4f0cca29345248a030a1e0e8c517849f090612cc0a4816d02b6059c0b88a07141e282c51580c10b9600c46738d0906ce135459a8b290666287c51186c3142629443c681c5054a16c443e87f11c7e27a402d83d71b5a156a259c021148a19945268a03074628bc5248099149e143c25984b700e201d400b827f043e0a94280c2931426286c37d81b1178912de528887d0d8a16c4287853d148e234c46c8c5d16fa26ac132833300fe192451585510fce1ec43dd86a10f66288c3b58a5501960a942148af31425)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170c241852317be38ec2678017149e1b0c37b807104e3294446985b910fe09ae62c8b7d0275093e00d85b70a2a155c54641ed804207a4515809900fe0d2c19f83551632287c5118271142507a604c81ed0332171c1278507004219945268a4509ba030452e8811165a29a45178a0314aa284c286801d0d9e293c38a88ab138635040f4863f1b9e3764505860714a2283c2f185f70b6a1ecc6d98a530f0a1f9c4f489eb156632f4691806f021204bc13f83b507f611d20f6ca07049e141c0108665149a026452284dd03da066c4e68a6713e2293c51786c70b6e1084507826b1436014415b88b315be080c00284ed1bb2216c454889714a21d4417a827704f634ac511426b8042026426e81ed139a293c127850703362f6450b85eb14260a643328a4d14ce28bc72e86c703861ccc12e892b151207fc1d8833306b60d3c511826b14a110860cd861b018e36840278141028a10842308b4301f917ae5228021013213740f68a67145e16dc3328a4d139a293c36389f10336093c283802b0592327c0948a611b4213b441e8a0f1bb20dfc1b2820310b6294417a8a2283db137404c8a0313ce280c52280210cca293426e824f0a0e02642f58a2f093e170c0f2848303da133c5098e3b0d861bdc5278a51054a16e433f806f11a631645448b7d01ce07fc2ac86a90fd917ae5018a45004213741278507013214342db8a4f0e2a22ac4e181e9141602544b18a1311de041c08285e30bd60ed4529882b0d061a3c3bf84f1058a011a477c0210e2a026447888ef1566316403780e704fe0d6c61f8a5092c70b2c6e9424f849e1372135ca1f163222a4135426786ea2eda127c0990042093c5338a2f10222d8472e82669023030453b4267804219945268a450132093c5338a2f139a293c363819b0a562f6450b88110aae153c2a4826714260a645328a0b12c6052c507861b018e013c4e3c1451b3e05024b1c0210cca29343638099020e23c447788b912e60f5c62c83b10982039c51186a306660d6c1a7876b14a2287c42d8b1904d71e843e987fc84cf066c2958bd9142e00ac64f89f7116613b44788a1b1bb20f5c399828710b61daa127ca45102215240108665149a0264501824f1746066459680c114ba29545348a2f1426007436789631436099c50789c7029a282c4e18a4f0e620a9403988d311b22a24539826509821dac355826a938f00843328a4d013229141278a5d145e06645d180c114d2284c3678a03003a2cb452a88110aae153c2a4807115ce234446988d90d561a8c5418a8904ca041c50589c3149e0a943b5826b83fe216c432885f0666307c52889ef14a5099e30d8c94849f280c04c8b6113ce2914408854f14062d844e385570a9202644ea8a0b0326099c6cd85c303ca07b41278a13151a19fc5284267813200843328a451022153c2ab8a0316c2275450581930bf2271c5278549149a28bc36382670e4601141f5826b024a284c0538963036a36fc50d49d582be041c35dca8500e109ae2fc804503263872133ca2f0d8e280c50b821f00e6233c46888d311b2311c5418c5914e6099426084910d561a8c12e876b0ece286c42d870d14a627540838a8d01be1aec505833301560ac40c983ef08e600f4133826b002927560a481531cc2283c2c8858b19091aee0838a8d14160ccc0c986ba902302644088a07018227545018a77805237324eac021013220445038a5d145e2e8c0cc80c114d2284c00e89d494bb120c2918a9c93ab20445038099174606640608a691426275452e82a5149d29a60178b3494bb02644088a07165a29540108665149a29144ea8a4f0e621b1c0cc8ba300e6234c46c8a7304ca1a743b585b510b6217c5288c1f14a60e044f7c7990b2a1ff24eac811140e00843328a45149a026438a85290c7e07a452885b50a29204604c89d51022280c295819b17b1204604c89e7013200844f78a2f093e170c0f28483142638ec52782a5102127be0108665148a293404c85b713ba145453988d31b71275652280210cca293404c89d5149e27bc295819b14ce28bc3638e5d0b6e277452e89730bc615444f48dd910b622a444b8a5114aa1ecc3f34a67890638ca52ec9ef13e2291401089d5149e285c3328a4d01321b1c2db89dd12de25cc4ba8a8311ca245c4fb8a1305320ec45118a5d14ca282c0a58a0f009e3752532c19b0a562d0c020885b15be12dc15b8a1a94bb02644f889f7142614ac08380e714160d6c5a188a914a127de0cd852b00560b2464f8ac70082013c5058a0f0406041a4f8c099148a024404a80971416287c1f38d6093df275452780991406087c40889e79cba006451781e5142520460108665148a293404c807311a62364539826510222774517849f0b860794241852303da284c26786f714a216e41ad8a8c93bb16dc34e4811948a00843328a4d0132153404a869d141628bc2fc819303ca148c6d38dd91426295442d86c91021275652280210cca293404c87150a5222ac4e189cd1406011c0f489c70bc6151c6ec84f1030e120c5078a2f004614524e6c8ab0a52066c6ec84ed1ccd271e52280991386282c04a88ab0a52008438a81e9020e23c4559807100ea006413f8dd31425270e45585290bf2064c6ec47698eda1a643b449bd86fa1bec10449bb83621a523c9c5af0f2511761678665177e14cc046800d00a2) (q (ReplayFast.packedGroup 6 0x287c05485b50d962e9c6e189e90a0e14a41eb8a4f054e1dac6ba86a514aa07bc2218c6281b7280c06d8a13146207a451582a1028200843328a4d0132297451786cf03aa01fc1a4833d03da287c511806f0f421f4c46c8e4d04ca216c44788a514aa293c398850d0ed507560108665149a02640a08a4514ba28bc36781e914560a842e381d50a9a15242a385b514a207b403782df11a206345418107141507b60108665013205042e381e9145629340ac816503da283c50585070a5213846e08073149e216c447863111b10b7e0108665149a1b3c04c806f11a2234c5418a89020e07fc50586ab1be62a440f2c50d149d07560108665149a02640a08a4514ba28bc36781e914560a842e381d503da01bc0f288d111a606345418a8914e6282c0ff86ab097e153c2ab810683cb00843328a4d0d9e291404c806f11a2234c5418a8914e62df40ff86ab0d52130425f850d0a9e155c2aa8a4f020e1fb45058df314a1036e5018a31013205042e381e914560084060802f05be0794199807f01ea03cc37c81490302063405480db141e06cc0378217119e06fc0e78c470a210b7e01080990282291452e8a2f005e03040f48a2b0a9a151c2da8a51070625f437c8149031a036c70c8a0a83cb02640a085c703d228ac0ea81e503db05640b28a0f1c02282a0f2c1e91456050401781d503da02642e381e5030206345078a0b00de233c5598b1b12a2093c22b812f089e216c303865507962e7a138c7150582374a127c0c107f6101c2078a2314aa0dac3ec8af283db0a3c14d82a71436285c31e8a4e83cb008404c8141148a2974517802f018219942e381e9145629346fc80f501de25f4511837714a2287c05486cb0f761e342fc87ed0cae27ac303861b1a46283c203812e83ab008404c8141148a297451780c10cca07a45158a4d0a0e14a452782a70d8e01cc46988d914e62df413284c30982155424886a31ce61dac528886d1b1e29520a0ca07146207a451580210cca293404c81ed03ca280c2958a67145e050400b8023003e09c45078a130c36031c0c2804f028a0bd4127808d07f6293c528827f056621fc6418a1a82832914010809903ca280c5338a2f0b6e14ac0f6866503d228ac52681d514261b3c16f814902c205541388a0b141e000400185f91686010430d8141028a216c56f80f907f609fc5138327149e0ee450d81c30e66097c262cbaf03fd0ee613f83fb055a10f450b8a2307720ec45518450864f199452687150eae11ec27842df804219945268a45013207945018a67145e075450986cf0b6e07b40f48a2b05be29441938a4f054621fc2768a0b098a039c47288e9117233f4289cb6f03fd131604885591ac21fc41da88c8864f0b7c52880210cca2934522809903ca280c5338a2f03aa284c36785b70a5607b44d0832710b6131450581ab832206aa193ca4500421994526809903ca280c5338a2f0b6e07b40ea8a130d9e268438a82df14a214ac0f48a2b16861dfc5058685012a112428988e11506041216fc1d514262914010809903ca280c5338a2f0a5607b433281e91456293458c8327149e0a8c27682df141513b636785b7012a0bdc47288e1117225cc54181ff020e1aac2a784be864f00843328a4d0d9e29142db80990a561c544d088a50de21dfa0eaca45004202640f28a0314ce28bc2db852b03da19940f48a2b149a00ac13882f5149e1b1c1278a5110fe1314505819100822b7c043827f0566013c0ea8a1b141e2544399840b064d131604a844911c223a45418cfd169e041a127c0210cca293404c81e51406299c51781e9145607b417a8a4f0d8e14ac015827116321be4127889b111e262439c885b14a629545078731081e115c4a88c4d07ae097c3b28a1b0e1a23dc50b42f5948a00ac2db80990a5600843328a4d0e2a0b3459f8cb90ef230fc42d889f11261d645288a5300a22fe43658785011206cc3f88041143e27ac5058cbd191d09c60a4816102aa1312127ca4503ca280c01580991632262450780210df2299c51785b70a5607a45158b4319c6282c5118095198107960f68021148a07a4515809902d6093c28382f5145e127c2e181e509062f7c5098e3b099e005c1508a4f0d861bdc138806e85eb07a4515816b03da00843328a45149a006c2db82f514261b3c150806f0843234c62c8a8914e6039c2f581fe85eb0084127850d149e1c5452285b70036141c0f48a2b02d607b43328a4d0132108417a867f14a21b2c27682f5148a0084127850d149e2cfc38a85b70036141c0f48a2b02d607b433280991ba61dd413f82b500de1d64469861918b2195417b85f9141519fe0108b3f0cca293404c88a5187e338c3ba827f056a288c397806f143618fe0e38c6e85eb07b40f48a2b02d6093c2838a450b6e143452780210cca006c38a842105ea2cfc52680990b8a19445288dd30eea1b2c13f82b50e5e01bc50d88cf11a6311c62c8a7304ba039c2f5c6ab0a2b155c25f42f580422cfc38a80990cca0bd45288b19114a30fc60f8775056a18643ac42f58042199452680990d960bd4276c85b11261fbc3d98a54884305ac4f489eb156626c403782f701ce0a6c5058097142e287c02289c085eb008438a81e9145602646ec8dd30bc617e42fb827f1416294c43a8bfe849f07a4515816b03da00843328a45149a02641278a2f093e) (ReplayFast.packedGroup 6 0x132e52784e30a0e1a142b0855f149214e443b8b170996294434a8bc315a52d3e2718507140e006434285610abe15042948525145e177c59e869514961b6c53b4b459cc61c545a283710ead2d265238a49140e280c2d085071692293c29c8b1714a221f46aa4b498a0e291c50380af0d0a16842a08525167e28bc2ef801b06fe03945dd88ed11ca286c50b8ab3050a01da594c465140e280c342855d0ac6168452389ef165213942778239149e087c5a58a491692143c50780af00462dc25a5c5a1148e1a142e78b19145e294400d850d0dba2dc42c281369693281c342855f0b42291c2a08a490a1e2d0c52885df178621f465084d3094229343dc8bd2968716845238b1706fe28bc00d8b7101561614058813714461b1c59ac427168508e650386850abe16845238541167e258c1658b2d0ef2216c4558895114e134c3978a490c56295452884910026004425087b50c122ce43ac8365190a288c50780ad047212d2594c6850aba158c4f78a1708ca280c2af8b09023a377c09280f914a60ed41f38221143e2ca459a84f10e0e2d1452787270d0232ec03a8ad795ae08b25a2cb3f05961c5433381bd03ae085259ac5a10d0a141c59a85cf162e14945248a51149e21cc3c3870d178632b2594c27f050a286c0e7805b165111965038a030d0a15842d08a470a82005c0198a2f08ca064c0bc85df1492283c62d837f0c16142c05780e511be23a458d89ab0c8e216c3fd87b113f6124c52687d10f92288c52a841919e911963428033145e000c00b8a07140615742b185a1148e15044f7846509ca13bc5968a4f043e14345b88585015e02c409b8a0f14461b743638365084e29445a1ce0d14992cb64b188ab114e177a232c6850aba158c4f78a17006628bc0028001002e280c2af85a1148e2c2408e8ddf024a03e452983e7144e088450f8b2d166a13c416d8a4f0e4e14343328a4d09261b1c09b42db943e0ed450b8685006600142ae85a1148e150438a81bd149636340d4879106fe0d942328a510bbe288c32d82db0c42217452a4b35945e1a142b085a10a82141c59a8a4f0a721c3458c8a510dba1e1c4388cac966b14a459f82cb0bbe0dfc45384771a0e1fec215842f0d6e1d62596c27f050a286c594c42b04e52c7e04f8b03817e03ca479c1970a5600a4020809d11e6021a57fc0410bfe13c2579c72510552bc659e8c3f1a0e1c546544add8f3620aa47fcb3f11fd269e295804f1b6a08144558e67059e188427788cd14c21dec0028759134e10ac07e8475073609ca56cc02b15852af62ae85630082063c5d48b08956f14b41678b3d114e1fdc68387fb0e2a34ca554c89f10552a8e1da8458952f1ea42b845eb967a17aa547c7150d292a2e2408a66950b0fd441543998fc6109c09f847306520e6407e476f8a521dba53bc61100f1299e2928bbf000d299624085d7006202740c589f101de1a0c0088a5d8bae00c426a4a478d0a1504523400789b2001c26749f7890e1e7c2ec89f18bfe02742b849ef87d637d24f3c3810bb2275604e818b139b03c400180f693871e8c4e0c7d10ffd26ee38c8aa89343089c3bc499d8ba614a42f88541031a027420886571646224c31949898ba6063404e80f690ab1c7455843d9885e188442a847307b20fbc4054967963222a41bf89218f3e200a477c723057a06c471e48438dde128426e848109a9204639189ba8fb3085c10c82bd03791d5e1658c348e732004347c5610ff51a1601085428cff074c1af82168c7b06c437c8bf88c630dac421462791a601ca30ccbbf0a5e1dfa2fcc02f043117ae45288028b2700ac59f81b10112002c10a451187ae1d92276c7d9087e215a246c61911261972227c5931c750ee62e38381115219742ca8140864f123403c42f598f201ba16fc4c3127a1fc2168c5b906b6039a127c1b112f507a61f6882a813314a404c41d58fa6167a0a0c80101b71a0c3fe409985961c5471640219462008400b80db013205042e3899c804328c40a0809901b6065c2e381e9145600843328a4d0a56030452e802901ea28bc4c48333141e075450986cf049e0b440a78a0b0bf2010432b80870c32014452a8a1b081e070c262825a85a307a451580db028202640cb852b148a0754509824f004219945268a5d145e1b3c01485c7018203bc04880f506660b4452885b505be282c0548361144607143dd81ff122e246465e8cfd020e15443f642df804202640a08a4514ba28bc1688a510b6a07a451580db032e14ac0ea8a13049e171c0148989141e030407a83330cca29342fc804112ce195c19386070c32293c52a87310f662482168c1e91456036c0a08099032e14ac0ea8a13049e171c0148989141e030407a83330042199452682d106de01046c48a23010e216c0e280510c4d093e13f829515be010c50b41d5813205042e380db148a00a44c48a0f032e030407a83330042297451786650a5607a45158a4d1c8e37e47258dfd049e29445118a1f15be16d436587bb0f1a09fc15987ed143627a40e38c4e81b70b7c50981d50666036c00b80990282171c01180c1141e060407a42df81b6280c0a08099004200745178a5d09b907560ea8a3083db1dac35087ee83ab036c00b8a03013205042e381e9145600843328a4d148a008c0608a5d141e28bc30d8181183e03d46fc897d01de216c1bb8a2314a2))) (q (q (ReplayFast.packedGroup 6 0xdf4017875692ab291c5178a4b0dae23ac5038937002e007450982cb06fa30d249bc6d700e22b9c469858314e62df426186790fd923ae00d88bd80e22b9c4698585117911ae3328685148e15145178a4b14a2229c59e82451426007436d846500e22b9c50388cf0b0a15f41c08b1b025a200c507856f02fe02e40784245914e0b2c1bf8d070d6e2002076c0ed09b905ce0b98906847318244d58642846f29cc4b989a313d209120c5c57d0c8d03b62d08a470d0a28ac501818b199a2fc42e98a51145e292428580ed14260074371807115ce234c249858314e62df452687ed0986199433c8a4a81db2fc451786850ba629242858ccd14a2158c2d08a4706fa00bc076817f141e182c0118071119e236458d89ab025a191c2c280b310fa2b9c5118a4f0d8638920c5c18b1416280c2d08a470d0a281c11c8a13003208dc51785cf162e2924528846b149e0a94287887d169d11ae3428b1714a22d942e78a49003215842b185a1148e14945df846b0cc623ac03788d111a62a0c62c8a8916fa039407382010162161c04981a114461fbc50f835d0c7604241da831291d709fc14b877f0e3a285a331ca4710b6228444a8a5314aa17a45c186091ae111ae34285610aba16845238a8d00e2024c46c8a1f099a21cc4dd8a52846f284c50385a1148e1a142a2846503ca1a142a28a470b42281c50984650a1629242838019115608dc0c38a0f015e039447288df15662c6c0378b0d04fe0a5c145860f142e286c52a871d0e8a1dea11bc6850a8a291c2d08a07142611942858a4911562c6452886e30a0e00642b0855d0ac6387c303805b00de233c4698b1b18b22a245be8b0d01ca039c1008a0f0162161c04981a10c42288c3f78a1f14aa0d7442e831307d2294a02dca130d0a15742af854104fe0a5c1458a1714361c74278877b0e8a18cc215805b08ea11dc1f28237071207641394465803201c44698c5914e603942c28ae709761b6c367847f12c2198a11cca070316282c50185a1148e1a1423280330b9e2c5c6508a4914a2050c527850f10fa2f0c26688d911d223ac03a41438d0a3284019855f0a4a0b2c11c8a9f0026128410c814308d61c546e94465940e062c5058a030d0a15842b185a1148e1504517801b08ca293c2868a8d00e2024c4698a1f18b2132c072821f015e2d2c5078b430bbd11965038a2f00361a142b085a10a822cfc16584651492177c285837f114e2a344bd87fb1a0e024c35b8a1f0366050a475ca030d0a15842b185a1148e087c14984cb1436287c5ca809306ca03840588a22899b26ac67e824484731a1465080330abe149454f823909421c540a144cb86e206bc5f244658d0a2c645288a07145e006c2d08a470a8214a459f82cb013222ac72f8b2d0efa199c5258a530e3a1cf46708a1714aa286c3da885d050a2c74483423186fe0b2c4538d0708ee1fec42786b70fc610943ac418b9406168452382310316064c0bc8a071492283c057860b08ca284c00c80e511ca23a445c89ab09962c5c52884cd149e143c382c87d0c8d13363428b1714a22d942b0855d0abe14945df8e63142e0a5c10081a1034a2a3c52544cb940e291c05785a10032039447489ab11ca2acc524860b0d0a150451785df0a16191c475885b1436132c52782a51669132e5238b3d0572341c3a2874114aa29343df86cf09262e6a232c23102f2283c0c9818b14061a142ae855f0a8211945a484cb149e2cfc1658b450efe2cb42358a9f00260862265ca471492182c50380af0d0a157c2d0850f09962c5c6508a51153e21f424884a10e0a1ee452644cb9492143c5238a07015e1a142d08541145e177c00d8c5b06fe03945dd88e514362acc4aa423194061a142b0855d0ac6168452389ef142e08c42eb85d30bb228bc5248a510a1603b4509801d052e1b8c26584ef00f204dc56988d90afa33aa265c6850aba158c4f78a170b42377c0928a5307ce21cc5c18a1f13d2068c49b40ed948e0df401780ed017202fc0078a0f1446182c3de8c17149e2cfc59c42318d0a15742b189ef142e280c2d08a47140e2ca45098019052e08c45278b4b14922cd42878b17169e21f452842f585ea245a118c4cb14061a142ae856313de285c5948a13052e281c00c85610b42291c11884ef099a173c58c88ab1c3e28bc52881750dc6294c5b38b8310ba29543108a0f015e27fc0724b83948e1fc43f787830f722eb25b3c29700322c72266ca03142e284c14b8a0700321a142b0855f0b4229242668b35162e2efc52884d315a612845b9869502852cd65248a070032168452386850a8228bc2ef850b16e202ac2c280af016204dc5078a230d9e0da459a44cd9406285c5098297140e006434285610ac6157c2d08a47007a2c5c2668a5115a62d945b383e716e60c4c34a835d1496288c0d2806315412dce5098b65148e06840dc82010cca24645268cfd0f721fba5b5c31306220d741724b6794262d9450b86850ac2157c2d08a1f036e068c34a82011496246467e82ec96cb1b3436c8bac969f01e45b888d90b0233aa569c85b10e62ad60ba8a5284631a142ae856313de285c14b855f024a13c41da83e70e0e287c0d18ab50461132e50186850aba158c4f78a171652284c14b8a070032141c2728ddf024a294c1f38a1f036e068c5a78a4f0e1a132c2e78b19145e2944370887104d1) (ReplayFast.packedGroup 6 0xccc0eb8465035a00cc71541ad94a22f0c34285610ac6168451781ad0ba6281c1a9801b143e01c426588d111a6087c50b81f595aa29cc6978d5e835b294434281d70ac2158c19985411492177c017821904221ac435981a1035a285c2658a1f0676288c05f81f511ad11963428a470ac2158c2d083331632333458b8c5b1492281c517897b0da6006c57381a100e215f40d688d9142e26ac2658647143e216c19c84650ff511ae3328a4b140611ac16584770d0a15841998967142511de16282cb04fe280c34285610aba284c50b81a500ea234456a822b04521c1c38783b5154e294a235c665149611dc23549bd8db6130a235c6850ac20ccc509846b12cf210c503835b0686294451188a7167a1f443fd48438d0a175c2e98a2f0a162922235c4dd0d0a15842d08333148e07c403a88d316fa11ac528835b06a22d945038a1f0bae174c5388a2f1492294c00e8ae70f0621cc2c187e688d72cf423541f386660d6c1a887e7140e287c42d817f189107c652381f103e60a5c1458071142e286c46788d30e3a07743a08b1b14e6265c5078795098228bc5df85250ef11e562c2857d025911de3ca8665066611dc28384dd0d0a2cfc2a0875712c225ec00b8033034201bc59688d10e0e1c7456a822b142d1e5619984770a0e13743428b3f0ac219942a0846b0eae258401985df165a22ac38e8ce1142e0a1450d447786661e5426e8685167e15842d086650666291c2a0875712c2005c0198a0700e228bc4678ae7163616142be812d141e11ac52885df068e22ac0c38a23084e11da3cac6850ac2137459f86650eae00cc51786d714a211ae45387fb0d6e341a076c0ed09b911963e88a2285cf234c54481f783fe19c40fb40ed81da11941738a2a88c310b413d431d8066210a173c6850902299c5238a03149e11ac3338a4d05ce141c287800716ae29243618c3919421a0c2f88a5114262b8c3dc8091063a15dc2bd89bb140e00c40cc8bdf0cbe0044006889701ea309452a875108d2117c511873104f6071456d841714350c761528a470f720c74503803103322f7c32f84910022216c44b8c250fde295451189e10e620714419431d80321e52173ca030d0a12045338a4f08d629343338a4708c215ec2ba85791376281c53280311416259c03a88cf11a2234c58d893b15062a240968a0f02fe02e453480f501de284c1b9836701221b2450f8a23020a07140fc82e7063926ee3428481148e169c2d68a4914a2148c280c6f7000d118650186850902299c527846b149a199c523846114a22f0c3dc8501140e00c44b3807511a62df43f7885b10fa29242f885231639259e501821f054a26f4509450194061a142408a67149e11ac5268a4708c229443dc8bc30cce033c23188d316fa1fbc3f6885b10fa21c43c08a4914a617c457184130e3e20ac1f480a288c7280c0388075002e006413f8501043d1186342848114ce293c2358a4d0cce150437b879f000e138427185230ae21a5404881a108c2281c0188a5d0702213c0098011001a200c50980f511221b2464d846d08c61d4413d8a1a88c31a143cf86f70a822a3400b8019004613545098a0f00260044006837f107a200c236889108c218ac0a2446b8d0a120452386650942292c380846b0a0e001c268826d0d86328400b803114a2284c50382a500de234c62c8a8916fa039410085870cf61fb2380c68509421204523870114a216942d68a49140e148c49bc03109a11c0634284a10902291c1368c390a46297452485a7140d11ae34284a10902291c2358a5117861c045038031108613445098523054a292403a887d099a2362380c66514961a1438080170032210c50947019786291c3428071151a234c0488c5916fa03942c389070fda21f43c08ae3149111ae34284a10902291c380826d1872284c2918a5d09aa0a945248a07002e2dc45a7886b0162216c52a8a2306d22c1a232c0ed08d628ac50184650ccd042e428810a83d317f40f4484f8702199c0178c5b0a96200c44887e30c62074c236883c89cb22840ba43b398b6259a085c79f090e150438a86f1114e1a543fc880304ce0dfc1b481b70fc60b841628d13108e341c27084e51096213c2b880a307d611d4126810b0766088a232ca4d145e24dc3428487148e119453c85ab0b4629445038a4913ee1e7c1c088eb0be222a4505880300e215c434088d10122027c5418a1f020a0ed41e8882b14a51196523849308ca281c4758ae70d9e1b1c3658a13149e29440178b9291d7007401189ba90a31e7c378838110a1119652386850a8a23ac23286c30d8e1b2c5098a4f14a20dfc453892088d703b45158a0308d624de5698936963b066432f4ad3948e1a1451785ab0a1a168c5038a4f14922b360cc8a8f8be21dba49bc507148e1a14517850d0a16293c52485f1115619543b78607030e06645078a07015e008c6e8446b940611ac52385770cca1a145178a4b14f216ac2d18a51140e29242f881990ede293c36989551426007415280711522234c33e8acc88d719942358a47145e292c36b893711d627fe00e8023140e26ee5098a0f02fe02e4534446b88d619945238a2f1496294452786d311d6281c4aa8a13003a0a9403888d3151229cc69849558702199452581d7005e316c10c821704fe0af40d08075142e234456a8d5e88d719944aa846a92c3)) (q (ReplayFast.packedGroup 6 0x273203cc0ed145601e43338a0302160e5c0a18685090a141c5098463000e1bcc37b8683149e294446b8a310a1e0d445038a49143e027c571446388ca1a120a1c6850cce12142838a030df6001c4218967028628c21cbc079021604dc5018a2f142614342858a4f149207cc359827f0ae907ce4218b1908c504de5018667145e28c4286850b149e0264524410b80f2199c09b8a0302160e5c5268a130d0a121419984dd14ce293c15286c900ea236413281f30d0a1bdc3cf880310b622442ad413780f2280c0858397066604da0dac7ab013e06d209bca13145e00743428667148e1374243813714f216ac2d1807114a2281c52488d10f3e27dc2f888a91506282c2b888030122027c3408105143e0ed41e88add14a50e5e342839708cb175c58b846391ae2d821cbc5a1026d06d60da8be4826f291c5268a2f1426124c367801d15cd042e03c8a03026e042a194c7870fcd042e342866706661374243810b0df600cc533800704122eec26a84e30026085c41e81a10d2206cc13f8a4d149e285c50d8a1f0e6601d446788d111b2311c56a826504ba08ac114869f0e1a0f343b58a531416216c0ba410b82161a143338a470a8229345178a4f09261b1c2328ae714f216ac5288a070f3e213a085c68509ba199c19986f50596042c04c897b0366291c5268a2f1492294450f84930d9616ec1a989ff15cd06b60d98b2b09961a541f4872a826f1a1403c8667026e1bec58b85d70b9e0ccc26e803316c208245dd81ad0cce29345278a4914a2087c50d84630d8a21f463b41ad8df62cec0098b38826f01e45018333026e1a142b185a1148e29345178a4f09261b1c57380170046006c5078a0702fe2d8a09bc4dd0cce0ccc37a82cb0e2a02644bd81b103660ccc34282cb12f6068426e8561142e287c09b8a1b050a01d44688ad504520f3c1e68a5309ca282a09bc2cb0d0a0ccc2a081cf17760004001802f16c2177c19c88a7144610942388273072e0ca203cc665149601e40d6813704fe15dc52782cb142611ac359c5071406291c3428a310a16007452485f10ede2b34455806f0caa061c5b088cf0c0e283c58d8d448aef280c286846a826f04dc23585758a0e280c3428541146214342858a4f149217c43b78acd115619540c38b610c662bc446b4137826e11ae0f88a2e826f141c50186850a8228c4286850b149e292459f85f10ede22ac32a81871a0e1cf43194079835a280c09b81f100f10b163e88aec80f30ccc2358a2f1426007436d827f148e01e446788d111a6236458d8ad5151229cc1328aa70cfa19d411581fb142e06fc16282ab149e2a3450d87670af615d453c825903821cd40988a511446295450787c913b511ae517827f05960ac415e8a4f1436285c369870b00ea234446988d915aa29cc132822b0ece1db433e873510b6295416a8a5114f2130c232c8eb16a50b5662d87c9100104de0d6813703e31a1418e8333142607c40f9ca5111ae0d141a88a071446287c0188b1e83e31a1418e8a1309ba12042508333187229745b0834f0686287c4e18a22826f280c0d681f1148e293c51786d3026e284c152801d0d6601d42bb857b0aea29e42d585a3119e234c46c8a9114a2281c5248b1b1512099433e86751152066409681fb0ece307c50781bf0e5e18844cb8a550e6a286a09bc6d3148e06b450181d703e6119450b813714f216ac5288955140d04de03a88cf1636075c1998a4708d6294416a8a07005e23ac10c8211026e1ac40d78795143e283c19d847793b6288a235c075119e2c6c0eb8333148e316c4aa82191a062d8400b8a1f026e0ce43ca8a2308ee283a232c07511a629cc4688ad50da6291c6af867d0272005c53884c283e706b45018293043e286c0f98a5114f2075c1998a4705aa281c01788eb043201c457386af119e16142be8997163604b450742d583ae0ccc523801b06a60d1c0388ae7143e288c46785850afa340c58d812d0d62276c50741f383ae0ccc62d895505aa340c5b08003143e0ce42328a2283e313741998a47145e11ac50986db003a01c446788d111a62c6c56a8a7316fa07c4553867d0cea19e41158a170e3a2b4c5288a7915ce160c3ca81f3141d2b4e4538b3d10021adc3bb4aa7803a1b6c4de8a718aee2a420f8c4dd148e0a2c0f88a1b0af615d40ee8741025a265c507446b8cca291c26e8333167e075c3ab8961048a005c5b08a5100e216ac36b8347119e234c5738a23163629cc5be85830f2a130c507867913b61f9c35b885b1a0d06b63328a4b08d6280c4b381ad08d61a142b0856314062a9c2eb8b1704fe0ccc5b08a71057a235e46b8a12954f06b42358a03066609fc34285610ac6168453882bd05562a365238a13149e28bc50d86d5003a01d409b88cf11a623642c2857d16362a245398265025a26f4507867d0cea07ec3b381bf03821cd45118a550fae276a538ca4f142e1c2c03a88d115aa08ac11681a103520ed41898a1e835b1994525846b140606b44b3c685149e14342878a2f0b9e29220d6c46b140606b434285a11426293c3598a2f0bae2c5c50388d786b62942359c2a500ea236413288d316fa29cc54488d115aa233c58d86d50666291c00e8137137a160c3ca867d0cea19e45078d5f03f61d9c50b81bf0e5e07cc4cb8a511436070451184778fa2276a232c4251c1906b62358a4f1406) (ReplayFast.packedGroup 6 0x199c5258a2f142639b45278a17003e14240d2870b1a9e08ac4358923123e2954691897515121f24260820103f61e541998343037e11dc50741758cce137403d8a470b4e292c5178a131cda007c0f28a0b149e14240f781f3141e013c10f817483e7291c2d38d550c1602bc42d8877025a11e452988fb07d2316450f834f01c907be5098a4b148e0ccc1b48375144606ec50f80b1034e024c07288e511c222e45418201020a0a641da83d1142e294c0218a6a82eb142400f8a470b4e05d451183430162039447288e9117225cc4d5806d098219f42be82010c8e0a6442d8877142e11e41f68a5280f714b403d41e59426007c5258a470b4e2c540208a4f15be142427181ef03e6013c0f2821f800623320f9c6850bfe291c2d38a0f161235542b7885b10ee2ad20f7ca131496291c199836906ea288c0dd8a1f0162069c07288e51172080414c8755142d0796284801f148e169c0ba8a23068602c407288e511d222e44b989ab00da130433e857d0402191c14c885b1556285a0bac4271c1900965d58024821714b44bc4025804a0366164868509ba00ac5b0819506fa233400480d0804b1a1433380250072328426e84a10a4e1204269409985920262012ca490cce03640c184dd004a042c164837f18b604de0158a5e81b3292434280d909ba199c164802b119a013c012810b8cce291c2d38a2f14a2293c66d8a0f0a123552012c52d004903663338c5b09ba0dfc085802b0a6d026663f84dc80f329445e18a4e80b701e402d8a2a80d3148c003403b890a00ea02dc05b149a280c34286670292291c26e80991426036452485f1026e2d842e98a8f149e0a9436481f31416053450780b9043e29443dc81750a4600c45ab86570cbe2f7c0688c250c42216c234845f092200341998a230ea2295413d81c50e6207bc034845a82eb293c36482a5148e28bc0f28174843f02e42e985410f3e0e0445487fd01ea307c00080050c420e620f9ca4f0d920a94523868514ca279c51781e514a205d600e849314f2050a09bc6850be2284c2438a4d029215040a9815f0032283c505813702ea173c29189bb0826001c42d88a9112e1b0c3408a5111ae1f7427881f5008a285a0bac685090e284c09b80190be229345238541145e124c36785ab0286141c0f288ab151e398c38a8e1f0ac22c6450b862102ea29443ee8a5514a621740f981f5948e1ee43f789e911720ec410081ff1446068c0df8a1f027b0d744ed41378d0a17c41528297149e285c2948e6281b31a1452384dd029205b40b380d916c2282c51785ff013a007428585a309261b3c4f784c1142e29cc14b862681331a145018149027a292404c8b6106fa00bc06889890172282c0a68a0e8133137402d8a03027a29240f886670132293c0af8137141623bc10f41f1994200cc5f74137949a280c5238137145e124c363801b0b56050e70a84c0827b1a140a4816d02b62d84507837d005e02e4068405b827a280c02d868509ba120425086650292292c50980d91492173c29185f11c761c04267865f04da134452786c310b6228c528801700620a945298b6102be282c0f88685170627a445c8a7b0402067c0d38a170462287a06cc1490d0a05b40ad816716c2283c50585d7006202e404e80ee80b71a1426e813d0cca280c0a48a47149628bc50986db003a050c52485f100b62d842e98a8f03ca293c152807311a2234c46c8ad5151229cc132819f142e01b433e867504021db4199885b13aa197c60f8a0b09c6053450780b90c4203c452a856f10be07a4529406d8db624744de405b94261a1402d88d7069e0d0c50f82c51445016e0af8a0b02a6283c5238a2f0b56033c34285f1142600743328a4b0db6052402d850700da07944558e1f151e03643108b19142e295452881a50f6a0804488891915aa33f411586730fd9016e34285f1142600743328a4b0db6016c52782a503ea01cc4f788d301422a244ad8a1e80b71a142f88a130cca292c29488ab1c3e2a3c06c8b19142e016c0d2861100e5050e34284dd003a1b6c0a48a470b46142c0b6816716c2282c2ff809d13de285c14b81a500e623444698ad514e63884115413d94060b6c501814303ca1994501813d0666050c34284dd0292292c5178a4f0da60914528839705aa2d821cbca791496280c0a4868502da057c00d83531492282c0fa8a1f0be208c605089ee827b280c16d813d140608c40f2c1e5145d04f6501813d05b71a1418e85cf0bae2d840b68a48827b1a1426e82310cca280c0a48a4b145e293c369824514a204f4503837d05ab00bc06880b9141e056c0a68a491312282a09eca470b521b4c0a4868502da054c0af801b1492283c50585f103ea0af44f7804507d6158c0508121143e03e43c58a27027a11d442d889711461fc452a8a5313c6201c38483bd09fa206a09ec42b027a088c32b84e3049907d63698a17043e01cc46881f511a5091634284dd03ae19940a4837f18b60914503802f16be1f62122c68518b60dfc3328a4b140605240b6815f1492282c58c88a90be2200c16a856f0f461e6c52a89ef143e294c42f8a17043e38e2118ca03028719940a4896116c205b40a9815f0d0a13743328961059629245078a0b1cbe22ac29485f10822294c6e980d90abe158c2778b45023a2b9407c83e705b6289a085c5410462158412240ed8332)))) (q (q (q (ReplayFast.packedGroup 6 0x5243328a4b0db606ec5b080290b3222dc50d8a4f051a14240f48a5102ea336c0fa89e914f607c40cf8023142e283c1618ba083eb00a4523868515420bb45118a1f017e027c62241f191720f5c73e41e982921a144f38381141603440a880b9141d06ee5098a4b0db60524523868502c6007c38d8a0b149e010428481e9012202840dd8a1f034e07c41a78201122e26c44ba80e30b0a13020f8c04104fe0a6456f8e23142d07a634285ff1bbe27bc5298a1710ee0a646a440d989ba00940a482c901b200ac10182d4810b176442840798dee2c5c00340258d0a13740428527005a009434b8667090e291c0f48a49033601ec2e78e4303e211744598bd914a201e42488a13149e286c50b87b90e660a1c0e1898b125609720f4c68509ba0214293802d004a1a5c3338487148e02640ca818f03062d845058a0f0b4e008c30580af025a23ec62c80df01ca024c1998a1f03d208c4231850083d30b2465088ca81331a1426e8527005a1a5c3338a4708ba22cc5ec8a4f1436285c39982870132284c36481c304ba24ac494893116fa2b5413283970eca1c1c3868a530f4a07a444e8a5102ea2fd204ccca10131023e05780e4810b1a1426e8025148e28bc2498085033614ac2f8807b14a229e4365808f1426042c381817503ea005c011801f141e2d8402785d30172242432f846901a105d65098a51058a0d6c001817516c107d6342819b09ba14ac5ec8a17011e284c012810b149e0a64523807b14a21ee434b866703ea2d842cc8a1b048b1ccc0e1845a83eb066c2958bd9142e284c14c8a470d0a01ec52887b90be2121c34b8541048a02ac05880af1446283c213804f0252051438f862114a61f7443881f4848b039446f88e913f633f43038e170fdd04a650b8a130532294434b86850a8204a442d88970fba07d2094ca1714260a64342865f0cb61584310869514aa21945b9410b948e1a1426e807b14a21ee42f8852b03361a5c3338541162a0b3c4d388ab151e1c5470f8a0f0ef6174c30386330e5e2d843a280af143616240e186ac811f0094523868509ba01ec52887b90a56066c34b866705920364015810b158e04a44598a4f009e20f450d8a0f06660d943998023015e039451188e5038e1ab2042c025148e124c26e86970cce29242d1808f14261b3c122819503062d84507801f0462182c0578085025a293c47e850912e61302122c0251492023c50986cf148e168c249868509ba1a5c3338245149e14241cc84c1002e008c00f88b3141e2d8450d80b901a2070c14683811c7d0e66523896f14e62b544d18397096e191c50d86070c1622cc507800319090e5e342885b10ee294c38f87a503d31a142fe81e91056285c1da83e90532287c16dc1a30451091626e80250d2e199c29682cf0e2a211c53082c5048a005c01182d5888a2332162c6850666235c5b0802901a109160128a47059e137429686970cce1c544238a510f722f6450b8b151416284c52486630ef61cbc1228a1b03860a0422d42458d0a0b3c26e852d14c2009434b86670e2a211c52485410b321d145b0862b190a08c2047ca470b46009424984dd0d2e199c06c802b0216293c3638509011e060c50780230c1602bc260812d163625b2047c10b149e1b1c1648a47119a04a4027883d141e0ccc1bf8cf314a100960128bab0d0a199c04785cf0a62079626e802d09420792102c8030d621ff2047c137011d04e623488cc826f1a1426e807b0cce14ac102819b17b217c45258a2f142e01e45278a510532069453c819f123e2a245be813716c200a42e981750cbe216c4518b8314a504de0f188d7003e0802047c08f01b2284a047c68509ba01ec333852b040a066c5ec8a471496284c5178a17149e2944164802b03ae2b642d5870b0272298404788b3009e010450d8a0f14160a1c01180af1a3e08ac50f892306e226c4691813701ca04ac358834707f626ca03dc19b11522baa012c025175601ea09ec7e113a1021629682cf0e2a211a03dca490cce137409e8b610d0a08340ca80291496284c517807b010a05d4528420d8052175c250852703cb120426841758d0a0ccc1a2820d01a1021603d8a5119b62d9452385a50b32286c0ca80290d0a05d4527828d0a1213344928901033e285c02182c3010a002402780d1141e0d9c3058b0b144505d652385a503c901ee2cc8a1b032a00a452386850bb20e0403d8b5f116203d45278a1f144602ac05c86d5051a069c19b81c1141e07e43058d39025904f63428a490a8204f40c1862d02ea08c652385a711ae283c011821f8c1607ee0578dd082eb1a1426e866702ea1284293848104d905d609e818309ba05d433341f3885a1d2c13d4175948e169c3428a2f1426283c00f860b015e04b447d8c5901ca0ccc1a78343143e288c3d187d1156e293c2848d5510b621ac3fd8a550d5e304209ec68509ba199c0ba8ae10942149c016848117b209b426884d3157a1b0c35a86b1148e169c5258a5111ae336c5098a4f142e282c14c81a50e16347c1158a1f123e2a245be82011542008c511813d141d05d626e866702ea291c2d38a4b145e294446b8cdb14261b6c00f81f30a12293c0f2c2cf03c907ce2d384cd046e23a4260858501c907962968b151cce282c277866314dd05d626e866700f605d413f82c303c907be1b48427018a38320f2ca470b4e) (ReplayFast.packedGroup 6 0x364c5ecc18901512e360eb8b8c95ef074c57b4bd3859a374a06ec0dd01ce02ac6454bd18e2a32e25e6c3c510f6114a5e4c2c315990036241800680130024006859e978b2c5c0168c390642135a57ac4d715ea13525e1c02918312f0630e87e2977b03040178bbb839e276a5dbc37d057a11ba5d9c2b1107925960ee8964975b173468e4bab859e24225d4c28b174300740ff44f397fa13cc5ef47018f7a312a0e6c1cd0e0116264b98588900322344004b9f839e0144015801495ef316c1b68af69737185c5ccc74700be13f25cac7bf0c1227ea5c9cc6502592e360278396971719f425f464182da19025c3c357158d2e0e0d2820096e721fc6594039994200e426945798fd215e43f84b678e7a2cfc360453b85da069c03145398a76136c29c4b658d922d8e15283b08cb3228c2fd865896a7185c59a40f1870206642ee80f093b712944ed4261880a071c1304325894a014c30b8015064a167a45dc8bb0fdd2d3636b84c296971d043e745c18d9617025a4c1c30d9e07fa1eac2a3067a0f52326c1dd0e821b020e8c02b03a1186e30d80c70b3d0e8632683a105c92d165e8893e9687065c11a8af08397188c0e549678f320dfc4b34b3b819637a259cc8651c91045e08b8472966b22ac28e865c8f9f1b943e786c082ff1d1c59a40bd8c4a05fc05e4b3783ba265a2e0c01b0b821302497c0530a3600b428286af125d2cd615c88ab07492cb63fc86890ee92ca622089b283ab17140ea49fd98061daa4c5c87f06821fba41ac835131627f258fc7fb163b1a243954b15994200cc10b4b13805a36aa585c8650ed50b5e13e827b043a0b5a584c88d0e8a341a583c4db0a362f5a578c6170b8e1972576c3a51bc21df2575c6171632064428f865c95b70d6471349558cba255432a4ad98f96215a569c87d0ab2154c3f88c0702152b360c8803f01151a6e34d87ea958f169461e4abd85762ade3a382768a9b03942a680dc956b103439b826083db1b1c260897314e627a44e881ec955f229457544978dfa125a525ca4b09b628e2556c42d10ad2aae05880e4954f161c0724a918aaa1fc2547c39f05c92a3605d8b3694f322a4538c5f50326197a535c7c90ff129960ef87d7017e0d9c5ee4a638af21fa252fc5d30ae1189e000862693ff0dfc39c49ef82fe03424f1c1870c42368a4edc05f0029275605c805d0029270e2dd864692cb02e44b249bb962611624d9c89310ad259e37c8967113a26b62c787fa8aeb0fa42ba49a7833203042e38a6892f3226c6b549678df20dfc6b6495b8f321f2c44287f88f1b1e3419d87f08f2f0dfc3cb407782da01da4aac1930c0901de00c8076923b1c4c6d448ef83b235da475c747155d235e0d98d0a849f0b0412748cb8caa13fc3ba48b78f3e3912459c2c10e5521463798bfd1085213e21e8d80908f1be40d8837f057a25ea421c48300d1208e58b8c5e883f17ec20f481b883a10a440647e1818a37a220fc3ef0326209c23a841f085a20323ecc3dd05c91dee0b281e88edf1bc46ee47678bea15c205ec0bd00c11d5638988a10e571dfc27b87768e3702340c4804c8e031d3c21f83988dbf10941ae87db065d1ace0be8bec8d2f220c3b6466383b610f413d462d84522ab454a462794c639021d2c77b0d021df206cc0d9049211d441183a504451846161803f16f1166636e8bf28aef023404382c3009915d63d3882a8ab72b541144537859e38a2280c6230a0913f62528504885f10bc42b4243809e090a07ac1970b8e03d2272c155015e04c2265c0410d2512c62af84d6892302fc61d4477967a1df2238c0eb0b3d11ae43d835502de30c2232c61d0cb5118e58c85ea88bf1874094445d82de1922222cc751231104e38988990ee910463068b4d07db21ac60543bd80a20aec0444399856609ea1cbc4a9018e005216ac1b104a10b161b281d3107909ce45185fb0cb508c632784f084070b3c4558a6e83eb17c424384f083d30f2c22c41e5809e061404341d180a20acc04441759632226c32f413990fe1fba09bc4fb09fe1b02094c5f316321952030c06108560512089cc4d04b9042e2d8887d0c9103661f783ed009902662d38157011d01ee58b88910f9a1bdc1b48800804b00940a48a470d0a150426e80990b420364524852b0be201ec32b865f14a2225c53c85ad0c6628bc5b0804f017200b409c81e681b3168452385a30b4a28bc528802d1872044a04cc0d914261a1426e80250292291c04c852b00f629440ba8b65021600b424085cf1166299c0f28e430dbe286c5278a4d0922216c0e187330f7226e2085c0d914261a1426e809900f629445b28025029205d42f8852b148e28bc09b8665149a124c3dc810b149e1c0c0948b610b32174c50d865f03861ccc42d89b8837727a43f74129829214ac5ec8a1714260a64342807b14a2291c3328a4d0f72124c2438b650be2007c1228a1b056e080c56f8a0f09de04a204cc68509ba00940a48a49037628bc04c81d1149a08345b041bb9492036450984dd004a291c0dd8667149a124c36781f516c200a42cc88b703d2286c5278a5103861ccc14685090f7221f425841f58d9e291c2498a4902921a142a0816302ae007c38d8a0b141e293c0278509098225bc56a8397096e286c15b88b30856000c0028145027e09cc13d862b01f221144d682208377036450984dd004a)) (q (ReplayFast.packedGroup 6 0x17642b84d838c3a3602605c893181536062f988890ca90bd617a81fe9afb1434152814285630ac42304d7b90ca34b26bbcb350aba361a232c8170aba225c23249b98e6e26e26bac3cb02112a4e1e18a9282731ee409c4b7182d62dc26b8c23500b214126b6cbb90a6d35ae4358e0e848b0a341224d658926142c5734d638e8e0e926adc3c1159d344e24985a70d8e13044b988e5134a344a6acc74f0886215a688cb3d1a21355e28782a700e935561508c8293f327e422c45ef8f4a17ba4bbc2a112ee272a6a9c2a30ec9354628c8bbf09a5352e1e38d4b04591ab64f487330d5935362d9816f11a6236462c89ab01ce154c22e48c78f0215c2006cbbf0019204e409826a8a93231c2a488c49a93170c0168dec84271bfc166821299b71e6c66d4d45869208026a1c9e90fcd34ee3658ae68b7715442dd4c37853630da69cc15b138520063e4880098e31bd46384b0f8592063c23c49bf859e26fa135c5bf01ce09ac4748551161d34de38a86f30d2934ce4538b3d0ff534c61f4830a8dfb1a1c341830e801b304c00645d58902304c2ea86fd099d036e06d8d629a5f063430242df868a0b7a695c0ad063d111622281fe95430d1c5504aa7954e241a4f6c5ad01620d1c4f68aa09a3700d468d4a7f8b0629fa693c89b040934862b584ce9a370acc10c49218bb2248268cc53519c5344e4418cba9a231f3444687fa9a1f21f42d887f0982b1e0c60a4d0d808206240924d0b83e2239216ac043057e1c8c16a4d078a461342138c52904e1340e295871d058e22945374d0187e2049267bc6d3098533d6339857899e7148c60740398906149c01c49b78be214ac671470f8e1e26da118c231197133b66be845097b72f6c22c4ceb8a0e197a673c5e30ae12a163d48a84992b2cfc6fd42eb992a0baa671c1971746197a66ec37b1005048e2fa80a1024500ee2eb803a99b7226c4014cd38bb22cf45354ccb8b4e26c45c28cba9993268c5be890694d71e6c5354cbf911e1f8a65dc16f0c8e16040724b4d8b6a11f45a6413d8e6223143b586ab02791fde59e87f6864f0c9c2a7859a996f21dc70d4cb390c2383a1e6c3cd035208a2658cb190be215c2656c3271506153c0834ca9832a03da652c765193f35341164acf83462b3c1144c9b87a20bc464acd4302092a4e0498105176a039a4dec01d137917de2fb8a9299231e0c2bc4c8b994a1a6a1edc3db0459320e0b5801900dd32062038cf498ff216c5ea4c0182ca300263dc09518f531f604a8355054201bc63dc8d111a62a0c62c81070a8e039a36ec87f0dba1fba3bdc8750ef526ce3a289b298ef168c2848646974b22645d24c758056334a18bc60d062d31ce0b48d59021105d62f98174968f0a0c5a34c7186fa0b2c10d41ad86e206b22c9c2c10b2530163c18c04892b1b6c24a4a77834e29da497c4a1125d18e636a8e7c827716e409d45bb8b76395a2bdc57b0c7114ee1a8853a98930dbc6244be5806a2f92569c5b115a50c960658324848b1b2412241f18daa07c2266c5a5099908de2d28236929316dc4a442df8b6a0b7a58fc6f1163d267626d899c87b305ec1ec4b398dfe31ca3c7c6f90f1d2ca63628b388dbf18845944627800a189a2ccc5090b31076e0ed86de833f0a640cf4079890a01e21dcc199077123ce2e988f2896f1b2425b4c618b66356a60fc34b18c12e6e2d38d548eab1bd43aa4b978de2307a184c18706112dd628e8b9a8cb3064c32c4971817225c20d5c52b03552af602c8abc892f146424b4a8d86ce2a32308c18f0c211dbe389876e8ebb1be43ae46b3806a1aca139c19304e5080e29a82028c6300bc318420f857a083a4d4c8971351026e04d8b748bbb17745cb40218a8200824fcc9f912a11d2e0ed874b04f9301636b870f180912563308495097d0b7e36b847d0f120b7a53ac1cf18e118e62c0858514e913662d3898f136218e4072432f977e2fc4609803109ae136424d84dd090238d2171c7d7088202ec197833106c20b8a20bc7c3082e0c7a617cc2f1996359234dc69b0fe122ce59f88b28cd719ac3398c5487d71bd460c417982f211e41f583e703790f7e2d88c3c85c30b841ef82e48eab0b2c3aa426b8c9209ac4d148878e26221a639c38311321e6c4014c7185520852637c6750ed931b602e80f9028d12f646c826511a629cc36384bc8fd31fc43f485a11b8d127e24f84f293c701744f14983805e260a3c7c2cb114e0dfc4bd86910f1d31ae165837d10792c7658e8802988b0d9c6224c69805e074c1b58218969712a40ee8b4a98c718946d68c5f8b3e051421387de98bb0d3c0734c4f806613ca625c5cd005e2bde3e98af698932cf466e4c45967a229c66e4c438b16000427e4c3b8e8622541d24c338b8e2d4a195cd210f8210241954c2f967a229c69347058b4a1c12615c2cb0ef930a63a38c24984f22644154c258e2e308e1578778969f169c5a74a758c8e29d44a54a7786921b6c1508a76983f1c4c44c877e98330b343bc4c158db21fb2608c9e912e612fa607cc390bb6133a5f1cbe308b1249649282650ed1302e3a183a4980f1d1c06bc2c701ad300e452877c83ab185c0ea4bad81822eb225ec4bd0d461daa5fac6e30fd92fce24f8bc497df01f45374a638f161b641a88a6305d92f661b780bf005222c45ec80f296ef02cc5bb4be9857e06f25f2c5cd12fa) (ReplayFast.packedGroup 6 0x1d0c2468655110e34ba4facb19165e185c452865c938b150c25284db162e00cc6098bd693371b2c2dc80e7152223a43538cfe873b22041ce4963858225ea44ac7430c4622544cd49058f66219c3f3478583860a2c0ff469b807e2b7a2acc1c3051222ea227c18313e9086e13f88ba812f150c04b8d24822b0b2c1b8897a81b32fe465c82271831025e2a180d90c320f7c59f85430a7a2d842dc844f0d0a136c252821b02da025c0138a2906b2220465385070a1628b40198b311a6a2864147806f022a234a04bc4db167e0b2c3aa8027148221cc2f28785012e0ccc1a98cd712f5025e0b685b907461a6c283850b13d628b44d8803301ce2cc404b897b06e2287210dc4a509b62d842dc821b004e2804514802b059a2ee4029835902de22040468b3b144222cc47088e9150633f45f5869b141215640bb8cc1141922ce6d580e5141202b40bb8a0c8437136c2dc8b3f05961d545008a4100562ee402988730f0a04441628ac3043630ec5068a2102921a6c521860d0832314230cc9050d09113e2dc86190d0a136c2528a3716ea113c627802714522864516835902d60a3c03788d318b229cc5be80e70ab2155c4e248138e2e22ca227c51d16ea136c59f85b905961d5422788ab1816258c1d2868d0e2e1cbc4bd836506e228645208a2d148628545108a1d038e2174365828507162e9a30cc68509b628dc500851d0c2e129426d8b3f0cca00ac1668053181602340448b3b032201343ef81b10e2e22cc10a8651001e167a06cc0d91a4914063a1850089e700b427940d981b20f7e34284db147d036629e8b6101b2186434284db0d1624141ad8027145205bc44083df14020a8456543df89b60f7c6e78a2d177e1b341ad88130a0e05bc2528053005a2c4c2c8858b002a2e640df8b5314310f7e366835b1026141c440816f09b616e435586a71b460f7c14489eb143226c45c28b9901ce181c6e04b538512368a30cc53d16c21a1426d868b120a0d6c30c8019146e28a45ba816b1467247450c4619894a1b341ad84db004e28dc5148a010c2e2dd428e80531432141414481c30e5e0eba06cc53d16c216e406c868509b61a2c1ad86cd120a18640b68019123a286451985070a3201c451688d315ce31645be86a71b66039a519c74705721b341ad84db173230ec1d286071486216c6e1491d83860bd2482c4db14791a2e26d8a108c33129426d86350b7219940138a1114021b341678bb900a630ec52187b310ce1fbc4f589b11b5628240c7890514c200b42f08619141a055c3068dc28c33189462f453d8cca1a1426d8a3a81b31a1426d8a11147a28dc1ad86cd16ea2cbc30b80271432070c06c8a0105160bd41d7814902a61cdc5a98a0d148616444f140d989b6286445582cf0336014c6da83a515be1cbc1d78281142a1c5c5e4872b0c0a1a1c34180d88a5f28cc29e8a3484370ccc1a98cd70435113e45585c30a5e186448e868b089e25522dfc8810b7d0c160a883049bbf05743234ddd8e0e1d72653cca70aa20e8a653c5b306b20e8c34d8553194d373e0b788810d96373a6d1c3551102368a6edc5b110fa0d1422241418f9622440a0405583060152135c87d04d5038e2db84bf0aae038a0f4c87902c207a24ffc89113fd37660af8ae69bab1b84151876a93f305944fc4dd38d021a0c4104dcf86b22a426d1c6cd1b45271636589c50fd91086150801d0d9e0d54641816b0b6e10826e6c2a50a1a00740394dc786b2204a6e1c5b30f661fbc4f589b1170a0b446e0c5530c852dfe2d9801b16fd36fe04b8cc09b7b0f0467649e58d4e2792565c6cd0b7200640378da311a61aa45654d3382e22dfe28583268e23007c36781c31692245c4878515188e1c422ddc6cf1a650e761ce83050b75166e2cd855316fd36ee31187cb11222ab2699c1c3169222ec3538d32994b1c341e48ca483931f2c0e44d6f857235ba6d1cda303fd36e61aa8d4d00ed0e762d78305073927e61e389f898231edc45d48e791ce039228ac5b7136225d428a80e684d72b4c1354a918b72304447288e912e62a42608c5b901ce04ec2ab8c10902722040b78812888b1b342224d338b6a245c48c8975152333f454884be88cf185c28e84669753070c5d449a98e9e26a2233c8ab167a2c64233865c8b1f1d1c15a83a484cf229c59e87a104ce163c6994db38ab21fb2405c6170f96223c3a787f915b2214c3cc880a9b6321cc3f84689859e1fdc59e88a70d1136be0b082f69b5b185c58c88a5172e195457586049b57058c17b4b1f8c4a01823b8c6171632147c6d54689963e1a243b8446792aa12cc2338b969b5722a40cd865c9b53224456c4da580ae369217ac6cd05160bd21d1c5b90745369e1f486049b47245c48c89b119fa04ea6d0c6c50e620eb45944d638576358a62ec35708b530ce0c08b00898f0aec2634b1d8b9a2cf44538b1c933710a44cd4b2d833230ca3c9c87b0f250aae59e87cb0e86223459640f1855609ea06dc8a90702173406d859d01e12c0621e8b00901f025c62e444591761a8422247eb8f4a1c4c450880e8b7f16fc3f54d9f8e8e14645df8c249b03187428b8bfd1b012ab63a78aac958f1cd422249bb93761db2560c50915a1073602c81cc952b0d5c5638ac11529366e27f83a482ff14740bf432990e60ca2407c601101d202e21c880a9b23182c4fd4d878f3e))) (q (q (ReplayFast.packedGroup 6 0xd6c506830510ca290c3a78a19051a1eb2182c35b0a8a1a1401384db0d8a12dc50c874f148604f4594829913d628544d88bc91412052c22440c38a8a1a1426d80bd146e009c2fd86c5054a01cc4698a8916fa030c5b085b906b62d8c3c28b29144228644d48a428187151434280270bf60a9403988d904ca234c54484a509b61b142738a2d0b6a35f430c86a314421dac0618865148502f62a28685004e129426d85fb0d8a16c405e85070a12143c5168a0108ce00b40298b6117be0d6c2c8858b002a13f40df872f060a02340c78a0917d62ed46d5430584fe0adc1d78a18817b17ec43e85450d0a009c26d86c5096e28641d18a01017a2d84630835b1412063c13581570912283205ec5fb10fa16c425284db0d8a151405e8db7032a119c0148a0d14422ec451681c5068a1eec6ed87ef053227a450a8973007e130c1828a08874721f42d884db0d8a0a941d18073140a234c46c80bd16fa09944d58a0d0ed6056c35084710c910e8e1ad887d0d8a00640b68ad30745012e0c9804a8c3307141a28ba08bf7025c2a286188a2725cc4ba89e9122e144a2c9c02911ed0eb615186c510fe0eb4362887f06ae2dbc19245518d8a1eec4c5441f8c2e12940608bbd0b8e2d0c4bf8752873f1d3c6b843718d4a1aa44e9432590fe0d5c222430b8c2e031c19242e58056108a15ec5b916c10926610870d05322f3a053c8651b41012e45183ef0bf6012c348868d1055012e45183ef05ca0dc40538e4f15ca012c15e872108ea107c4138249074e088a172c8a307de11e423982bd00962b9409080a70f4e0c2c1728825073e2032273c031093d0c964f180610ea507862528053018200a400a832519120782263c5c712bd0e8e2d883a301ce15446454423839e2eca1f2c4a5018e017463142e586e206cc3d384731a6210a421182e484130df402680a9036208241f28bb70d061a0467d830a891b0a345634489818e2c7a238c5510fcd119e01484a517e22c1a210c75309f9025e2a280970d09104e4da8be4880714b40218592849f1bd412743bf8a5a0b1c1df432f80a20aec04643278f420dec23142ab8bca1e4a142c6f10825099e1b787e28417148426d80590e36131a06bc7b31371025e26d85450a86129404b86f1050a14840298bc50a0212245168a43004e099c51480d708e20b340158b3b04162d846d689b5011a288452085b7146e28740a48335081222cc4868bcc81af136c1338a290a8a14f404b8543094a0a145e28a2d0de21a2c3718b6106aa0aac06b8a3716ea27d450c81490e21035e04b86f1050a136c1338a290a8a14f42a1868b05561b8c5b083550a421294029850114862f14516816f0e2228646b187471732226406b862514822854506846b16220c5a155c52109b60a541448a15180e2862133c5450a7a136c01380970a8612941428bc5145a1484378878f0d12099c16787f71ada1a2c1998a1d172e1c5c3a386cf1482285450c83cf05022b3a142c0970a8a14f42a184db1402009c1428a29064e28dc5978b75163227d41558a190292290c147840d0e6e139a193c4db050a28a42a280271402025c2a18171064e28444e28489145a082c2d7850b148201c42f2887b15350c9e26d8a01050a28a40b885450a7a009c04b8543054201bc46788d311b22acc58d8c59135625441938b610b6610841aa8c7d0a9a28b40738a090156304c58b85530556290c437831708ae190c50683fb0806181c6368a24864f151429e84db004e28041428a2902e20a8403788d31512025c2a1832f145a16bc28586cf15ce0c9c355885b1742312419e8a20850b151429e84db004e280404b86f10a861e3c2338267114e1a2c51b8a1d050a2d842d9816d101e2394559806f00e20a2c2838d6f14310a1626d8267143a0cbc6228381145a288458e850b0d9e071419b827f1039025e2a2853d0a86129426d875b0cca025c06082850a42014c2388029135a00545d585010d1628dc0df8a3f1452290c36685b1004e0d5c44087b311761fbc13f89eb011a348c0a4817d062e2832142c5450eb6025c197853d0a86136c51f8a01145a009c2da828514521e345088bbd091a286451b828f110234ca3c6c4db050a28a41978a2d0b6a151429e80270a860a841ab8755146e2cbc5ba8a19123a16ec0a4885b15e11d560b8850b07390a162a2853d09b60cbc51686cb0b6a009c2a18b2d146e142c4828a110dea00bc5de898105961d541be82c511da28640d98a411442285450e8873050a1e345e38072920b136c5968a370a161b2c2da8a9111a629cc5be869d09821554353890517ea290c1a2889514412a4626d807300e20a2c0ad8a19017a28324d6c05301821294014801516ea0c940f046e380a6150c06084a50052005429084db0cca173437886e3031226b40f08747077a035c02649ad8b9a0dbc3e98afb17b10c9601480c10b8e0c9407a46e38052023445882bb03c10e761ab86e30739099e1ba82668fbf18946c5476f86260c441b082e488e3148425280530a0200ac16680891676023426d8665031211c402689830fbd11c6290802b059a014c044808d0dea129426d80c10312013406b88ed09fe11c2105c6f511321e64389876f0e56082c4d684b2891b00bc2a180c10dea129433286170b8e167c24687df03a60dac6fc821701e606346f7448d8b8e185c59784db1126) (ReplayFast.packedGroup 6 0x139c05e8a2d0a1a2802052c5fb0a8a1a1426d808b14520a8c36484a5004e01240528a371632185c0ea8a21038a0cf40ff8917123226c463c826500e628042798053017a08d45168b6109fa16dc3978daf0ed6282442d8aea814b17ec2a2868509b6022c51482a30d9212940138049110612dc50c80a516c20d540b785b31b7228045f98a2d027a290c3e586230e9e036c52088851ab22b642768a0d07f6288405684571292254a06dc5b302de1794155845d0aae268c62c80dc814b151434284db0bf6022c5148883096e286415186c9094a009c0248ccd0182072c52187310ed6275c63c807314022fcc6db8a2d144216bc19e813c81171514342802709b617ec024808b0d16259c5208141014a141c0548a371632185c4548954814b0dfc4238a15014a1c3406d87688283151434284db0092022c34589671482316c2fd887710be28dc0e48a4281b7211c50a8c5b13ae273c63c8ad500e608b450083cf059226d450e40a5853e0a1c50082e51431022e2a28685004e136c2fd80490116141c0528b61015228dc58c861703aa22a43b8895514421974500865906860524152806f18f62822054c5090a1e28b45f98a00814b141c73a83b919f22802045c5fb0d921514342802709b601240458a371632185c0ea88a90ee2288450081c5054a01cc4698a89076207fc5b08333066e03041dc80db033228742638d090151022e2a28685004e136c2fd804902822d8405285b318c212dc1858a09143228b404581e117e628040b6859a814b1b2426d885b10d621dc5218a410f96188c3cc8aad14320a340e18733075e0ccc1a1834f057a288450e86870d0210a41f48313014a15d2185c5af0d921514342802709b6318425b8a091432022c0f0813d1b76290a0f0c33306860784510429982da2dfa045c05f09b609fc1528299140228540c7803f0c22022c001800509ee2c7c13d8a0d07f6109421681571442290c056841082831b2401384db199a0e0473a81411402290c15285031521045e43c886d1486256c52040a98c0a045c05484728613074c1b6883c860b30e442142bd8f9622143fd426183620afc4bd4249840e0052107c0c7089d078606581e08413363c5cf875283ab129406581d4823706440d8804c817b185c25280c1017a167a054c7990cb225e405486870d020e8469841178236369c05440958056014c2528049012e151433280c10b9a2ef45f2897d022e072c57e80830129045e62d8412814b045c05241e18fa623ba061c30f0fb20c4a05ec0c100522d0c3f980f4812b165421040498a8a14f42a283df0a8a012404a84db0d0902562fd80970cca13742528027017a28dc30b80c3012a28446278a2d0412141c2868a0100a600ac27e8b3b0e5e107c5108b61068215440f089e913d631344d882611b5e286450482b303220232104c4dd094a02f451b80951422313c51680c30c2e009c2fd887f0d8a038c50c8bbd00be2d841ac81e10412029c500839f148507861ac887f04fe0a9c14e8a01142a00ac11a8acd048628241f28a0c81c70a443998b690d56152204ac0bd146e030c26e8617004e12942fd887f0d8a0d5c1518513012a141c0f08b61041e280402984f309fa28b42dd8a190e9e290c3d98b29117627ac35581c5136214540718a2102920554055884f1419083e1ab816b159507860618617094a17ec36280c109ce171c2cf8a2d0f6214342dd88bb140228640df802913b5030e2da85b9145a139c50240bd89ba12942fd85b1017a284406185070a12143c5168a01194200cc5ef8053166216442c580151bd22fe427e81bf14422864397855105220e2a061c0bd1422137401384a50bf621fc3628dc7140a03040178bbd14320a4439980c316d228040df8053002902f62d884dd004e12942fd85450546025428385090a1e28b45008467005a014c5b08bdf02de368c2c88b50812b0a8c1d686a50649012e2038d2a809317ec2a2868509b612940138a29017a078460689a7189e28045b08a2d057a143412488711482012c504804902be02541078071142a234414f8cac849314342a28685004e136c3628209052628641848a0d02a601c457388d30d4e29cc5be89d913b9082628686c500e612f40a188d30aaa27920f0c0bd0a8a1a1426d8a29004e17ec3628665146e16c443e81e116c2082450082c900a600ac1628a210f760d1c3f789eb136236ac504818f011a141c190826b0bc2055c182420990fa16c4362850f02da01c413588d311b20ccc1a3835314e626ac5108a1d0c92074c0d9854f162a1a7451641e18d0a009c26d80c106fa00bc5de8a190e66030c50082c900a606545e18909058a2de441e82090a0e06fc01f8b69050e2852061c50f05261dac64b8072817b151434284db1452009c25285fb0d8a025c332868b017a28dc30b80c30a0e0e8c500819b00a6078427984fd16c228b415e872f06160d6c506824910ca1d84521874f08931eb450c424986b61b141f28a0904e62f24520824914290f9604a814b13350e8e2a2868509b628a406185070d1602f451b8617004e17ec152850d145a2ff4273849f16c200041ad84fd074624745658a1910ca2e021d1c4db0cca05240a9830587ca2832061c5450d0a136c34580bd146e185c01384a50bf61b1404b86650186280411a819b00a6078427984fd16c228b415e872f0616)) (q (ReplayFast.packedGroup 6 0x57418b474b887e1d2a300c601150917de29485f6848313bc120478d89ea000c68e4787869a21fc2bc47858a1a250a0cac1950702273234ec48109421a723b7c91919fa298a3b3c1e516b51d8601484908ea700ac5c6472998b6261a350cca10d411c861be883d001e1a2a350cb33135e1a8238dc5d916711c462fa818d12bd1c3645285d10ff10cae304832a8dff1d0c44683a48c9700a42ec809d031203bc2de800f0c9618ba37ec2cd005e0e0c37f85d919de31a422e800f0ade364a37bcd9b0cb91a2633381d7005e2cfc1c189830d110e3e253838e8dc70b2c1bf88a712f61a3439546b190b61c02354c3830bf7316c2fd46a78ba602744c485f5031a03bc4af80bf114a0e12105c2bb041510763c38db0871318041f788a1059e063c4df847507121074213881b01fe20942b7811e8d47077c6b346a189ee1b0234ecc3914b91a6e1c085d9040902a601580a88d1706540684689837a085a217c629085d1a1e05c89ee8cff182c69c43678052065405f836701a119662e888a9070206644e6856912bd14562e981990a29193e02e81870c3e362a322c5d111520e040cc82050ace257a31fc5f512bd18de2f9889b12bd00ee24d803a8c4f126c2428a5c8c330ab464345fb805619940eb85fa82370acc5fc81d102360232302c177118117ee10b8be90431175e1518d44896312c454f446f964203dc05f8384861b00ac0298491061910862d4890687cf18440dc80e2861b030c1bb809f0592065421089cd009a15842ae83e7061a11bc547811e8b97062c4a545bb87e60fd4026424184821ca22dcc23d0371166e16385950efa05dc446862e8b2b0b1c34d457591321cb22adc1df0fa204da2acc35910fe2a9a2abc517166515562e887a306f6027c19282050ca6193c2b8848b0dd6345a2a8c6db0b5624b2192c37b0649153e3a68b368a931584690454786c627022a2c16b11062d3a1bac7a30ba20dd229ec5cf0cad14c64338e0e86eb0dd445482048a2b228c2f9895e8a27017458244e780a6185c273437388162dca07ac02901820dcc07a4503818203d227cc7891a1d13ce3ea80cb03be2f72227c725089d13b62db8cf6872b20c41ca44e78e7e13f2263c5950d8112f63ea8b66894b185c5d6412181fe048224fc5c50c2e3472244c741184511ce30b8517000e134435880030b3d084606084a90a822fc40188a9d19e213e435a80148187027c1bb81af057e030c10885611c0d11c6298819714c22c82233c87519210f762e785170bea064c59284d08497092c12883dd044511161bc86ff0889117637f88031c161ffa227c1af00860afc5364445835e258a221c2cd048510b61598051122510861648b88883f18846e54413813e175c1b98ca8882302843b341b5836a1dba1d4c0a10bea064401f8d0084fb2c5c006413f827e0cc413e83a901f90fa624385cf0df601a21f2c09f14bd004e0d984870df600cc46b801304290f7e24386f50e2a235a1d1c1b30df20e8a1d6c5d1032e0eb21e7c5f51681030e01582bf0186074c10843b98936121428b8c0e875b027c1bd89cc87431be41d043ab8e661f1441943a386f200bc04f85d91c110e86242803310450e7e1b1809f0bb200a458143718bc6361a170c7ab013e17641bd83710ffa1a1c37e87cd05c21e721c5c49b090a1bdc52e437186f624821b0c375013e17640ca89cc864b027c2ec89cc8643126c2428517126d0c4604f85d306ee065c4e6430f805623fa185c51d11950b9632e855d0cb50af604f8b22855710c4110429f86ae1b342ac4299893612140198d50835b04543d5849b090a1bec01981ad0ac61352045c6cd011508d628e849b090a173c6b440ed813e174c1b980ec8027004c2718a9e8413110c66141e19772014c5d5411583661bd408a41c98062027c5f88361160506d618883ab023d016e1b981b4804b112c012805a8283263c072863715a1037615c80dc827b160c25f41178ab62342071c3e701420c4a05ec6cd068a02f206ec7470c4d036e33f8afd197e200a05ec1c50f7622ea054c2c90589029615b8d28812f073c68d40958c8a151c323404980923362045c371088901262a2853d0092025c2a286650bf61a1426d84a5011628a4052868b012a141c0548a371632313c30b81d5017a28b45108b610a1a16dc50080530a0a08242ce80c715fa04f204ac5fb0a8a1a1426d808b14520294345804918b6036c2528027012a2d8406e8a371632313c0ea8117145a2884363833f01c628644058a430e621dac4eb8c79129201cc0558b9f1401037604a8b610092151434280a50d16316c26d808b1452129401385fb110616cc06e8a0117e6014c0158a2d16761b1c51080e314320acc5dd89b5018e04f650e8dbf141903762fd85450d0a136c0458a29110602545b080a50d16012462d80db004e01cc14c8d4d145a0cfc58b803315ee288204ac5fb0a8a1a1426d808b14520294345804918b6036c0138c4b012a2ef45108a01143201cc399863e81b70a9c148829d140228642e58a14814b151434284db011628a425280270bf6012436482a3014a141c0548a370c2e075451081c5067a07fc48b890f123222e44d88c79188e29f41328951017a2d846418a0109e6014c51684fd0b6e1cbc6d7825d14122864575874f1136290c52087c10812216c3b28451102a20da05ecb1909b6) (ReplayFast.packedGroup 6 0x56c2d78b61141a28c42c886250b3b2eb451f458d946216340608a2d0012052469280491472198451d84a7093e185c51f859f0b6a1ec43ea86bd0d6e290c2ce8a0d02a605640a68b61145228245968a691a1228f45088a1d10ca007415285348b3b34942da804914721b5c3c486611476129c23e805d072e144c00b85070a3a130c51e897310ca350a2c6cd25009228e40608a2d08fa00240a48661147616842c6859d146e171c2e28a05147e05ac0a9801b0f121b5c5148a0d09ba278c02e80c9148628841a387b70fda27a44b984c30a0e1434289873f147916762d0816d16c2173451f84dd0b2334940248a39018228b436b878902e228a40ad8a0d02da2d84285847d0012052458f805d019228646eb8a2114861edc43387e713d225cc1eb89bd1af628444b08a3c81830304500859117fa2fc451b816d140916460608a010a8234940248a390cc228ec24e848f14620844502815302da283451b8cd10d6e186a060c0c11a4a012451c86611476162c26e80c78a8224ba060c0c10a3628c2060c5411a4a012451c8661147612740168bd6801300240608a050b2e150469280491472198451d84dd018e24bc4864009818228142cb85910b3a05246928049147228b42db84dd0012000c06580c7144228340aa815302ae28a45008a37166a3034644851f0ee219746678a3d1422286440b8a3f10b609fc369801f068607046088a42921b28340a98a00920b290c4348a3e91ff290c4368a3c91df19a433343918722135a405c89110151ff60cd85f30ff923b615286d50402246467e850f10fa33d413447fb8dd234122cac18f0b290d8e1b187fa91af11ec25f48cb922e24644d88cfd1c2122ce1bc830e908717c42948029108522b63d18b3d0bb23372171c1df05c51c3e3c1870e91470ddc61a4843832e346459088430ee6298244ec7a3167a151a44bc7a30a8d224e100891919fa2b122c9c52d0b25043614a810d186121ce2d588e513d203942c384208c03227c300484f8f460de423145518aa208042c28aba861f075c187484d805614b455884ef0779018e43a87830db2018c2bc406989022ff403443f387e62bca425c4a1090233ca04bcc5b012d211e164802b043121163ac809f06221c0c421c5f109b6065c4db80290a5603bc32b800f002202e4319884510821b0241fc0a11ac1172601585c8899700b429384ca906f05b45b0483189421204016852709a5209e1578b08904714b4020817715bd207644282048d3b1994018869d09422fc461c8af4863b2ff418e42278a521c5426d8226888700ac2214533859e013c0c1802d0a660232219c51d0052014c219819719891bce37986268d4f00c45f88322886714740148053032e1a9c219468f8f92223434787928a6f148429b481b8a420b3c61d48158a3a22ac37b480f977e00b46b9855f16251bde3748c2a87d72efc28c877c84e322ac28e82cf03360e9437b84ff0aba36d2118c52d0dd2075c01582cd042a06f438e804304620efa113c27107d603a41138bd2901b1c643cd88990ff21adc3ba47f597e22a2a3acc0310942120468342c5805e0b2c162469183a623fa11ec715090e1e7c37886950a5230fc11e81f4847f213411f83a484e300bc37a871509b6267429481f5008e06c416082711a6a2682328cbf10019175625085d48a4b1ba4250852509610be645284630a520be206cc52d0e2a0fac5e986f5090e00ac26d85f101b2224c34885710eb2194419742eb87860baa3ecc84b107e208234dc79b113a1a6a3a8c4810fb11a062ec84870f3e136c2f8852b032e338c32b888f0c6602e40f280d109de010c3fa88ac827f1d443ee8633087a04fa31fc52b090e173c34088428327064c31f480b8f9210ba3e0cc39162e1f02400c49b005a34fa158c1cf00be0ac23fec61d1112196a3eccc39162e1f62350c0330d411fde1b687f9178204a23f9c52b032e010c15f8ade8ddf1bbc2508033063a2bd23cbc78b15b5194e4f483d7196d17763cf848718b620442ec83830ffe24844fb802f0cca223c3f180bf03a622c42ee87290ca6011c34681f481d30acc0744721805614ac02081911b121a4c5ae454b85921c82236c37d005e19943cf8c5b0bb224843cb854b0fc60b1423686308fbf05b46b240e9805e073c0288b9f107a03a446647d98a4e001a37dc6fb00660852390c02f0e410ac63a782b08fa71bec24d851b09611e365f8831c8ddb12843778527096117e658b831c8b9314ac47b44d58dda075c1c185f8884b129c37585c904da1e3426a40f1884a03c2340c6830d022b8c57f80a28f9717f46e247c189362c4a3ddc5a719751bf600c89768df314246894557803a29da24cc5410df911c624c8556806f00dc238467f8a1619fa276c47d09d908463328210835b136c0d646e3853627e209cc6c5027114ee00e8d7c8a6b1b6429d44f98df21b8a258c0330961030e36884f8806b00d406145318b4a14c2273c53509cd0b8644282e080970cfc02547b38d9e2ea23aac01d0ea9032606487de8b7f0d642df45b38b6636aa3d6c61f18651e9e0b88d568e2316b455043d9912e0f62336c5d30e2118de294866c8a0700a42814413806e104a2edc5d10c6d0c162ed830480ab10ac02a47a18a42358a3ccc51d18151e4e37288008907120c69b46038dea180a259c6f109651e3e2e88cda862f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28f469280491472198451d87cf0e7e28c2040c03f147a15046928049091e125c518403f8a8234940248a390cc228ec247803f145a020451b80838b86127423984dc810300fc51685411a4a012451c86611476123c040850f00422804063858b100102062a08d25009228e43308a3b0106288401f8a2d0012123c26e8211084a281451f80270da20202041c5411a4a012451c8661147600fc516849d0012123c51884250422077c51f8a050da2009c135835b0d422842040c34704d500fe0048d25009228e43308a3b08fa1b4c0108027007e28a40408a370b5e1424261896d12e629cc62389a513d2234c0388a010242286404180f5147e1e2443e80c302161f9c19985e70bca1ec45048a41031e0fbc04a8a430e92222c42b84f308f22c3c1fd8a2104fe28440e0825a812b34940248a390cc228ec0108009004e020451b85090da611f42d784c314e6234c0388a01007e28a44b989a50242286404180f5147e042c2f38a09031e27a43c4887d0fce014c1f687b7141a032451040839a4a012451c86d3010228dc284847d0042009c2d784c312e6269400486070c46020c04a412180a607743a682b703e6265c52183ed141903d66928049147200840048027010228dc28486d308fa16bc2618a7311a601c4500803f145225bc5418e75140a2fac504818f00a603d414682871422285401588c081eb34940248a390cc228ec0108009004e020451b85090da611f42d784c314e6234c0388a01007e28a473a8a0513a225b458d80f50242290c1078da9141a0fec214812b015a2882090c86b0e6a27f207ac72f0e921dac041c86b148502060108d25009228e43308a3b004e185c040808314e613b45a6859d16c1020e04080210c2e00fc5148d25009228e43308a3b004e129c369800911a627440388a0100a61dc428f8c0d03d6141451f8a1114321cbc3a4828d1616290a040c0210c2e00fc5148d25009228e43308a3b004e129c36985070a1a28040298771181a07ac2828a3f1422286439787490f1216d41468a4310ca14d450e80f5140a0d6c3f880d313d219dc288403f9a4a012451c86611476008425386d30eb6002401f85070a12143451b8a010c2e014c0f584fd14321cbc3a48291148623fc206825f125624c46268b7d04ca25443b284570ce60ccc2818a050b6e2b6c19f8a3f03aa288201fc0211a4a012451c86611476009c369847d007e130c2768b4d0b5e2d8451f84a5146d00fe0108d25009228e43308a3b004e129c369800912da25cc5398c4712a2269446989d100e22804029821d14861d2431185050a3e28dc2d788830c92178c2f385e51412290413b825305221db4383870b142a0fdc01f83b7144a088c1ff824d04b6020404181bf072e04821dbcd25009228e43308a3b0faa0024404885310b222141fd8435147e115c1a08a2084ef34940248a390cc228ec0108009004e29cc46980711402129c10e8a430e92014c31185050a3e28dc441858d12e6269404a896d163615cc50c873b03ba27244cc861504ee09fc151827b14220fec66f8b9e84ef34940248a390cc228ec01081dd0012009c53988d300e22804253821d14861d2402986230a0a147c51b888313a225cc4a886d30eda1c1c3858a15055a09ec1fd8439076e289210ecd25009228e43308a3b004200240138a7311a601c4500805313a225cc4a886d3105a21b42c6872f0e6a28640ee84470eda1c1c3858a15055a09ec13b821d144a0fec1dbc2ad1a4a012451c86611476129c004845708aa0edc1dd8a1d141238c40d78a11067a0d545108db716c1111e69280491472198451d81dd00a6112c253827f05460a7413d82771422285410e875300562cec223458d9a4a012451c866114760084004802714e6234c0388a0100a627444b68b1b094e27f46ea827f0522284450c81d70ea61d345cf827b141a02ac246c3fb02550026518858d140234940248a390cc228ec2468a0d001228f42738a370183055c0ae809b96c207845144009891a283469280491472009c2c68a01018228b423e800902921b4c2c8858b0c2e188c51b8a430b5e055c284815d02a221ac2618b61145228244b98029013629a473a89e9143a28441768a3e8b2303045168d25009228e4369848d141a198451d80270b1a280402984a708fa00242c885050a0e147c51b85af02ae05740a884c316c228a45048973175a00a404d89e9147e0e3c50e887d05da28422c8c0c1145a34940248a390da612345068661147616345008053094e11f4004872f0e921ae427b874d0d6e290c00a8a190b3e00a4015841b140a28440aa815702960a345148a371412097c5e482730b8a24a450a8a41147e0694387448d9a4a012451c8661147616345008053094e03045168009029218943a9814514220fec36d848d147e1e2424f8a3d0b221cbc3a486b90e9a290c00a8a1910ca00a41468a0504be0d6c4958b7d0fd1164669280491472198451d858d14021d4c060848d094e014c312849f0e0628f451f8a11004e28b42828ce50a0e147c5108be705bd127e39f85210a091236692804914720304516866114761634500875314221b6c3128053001205245d6849f140a28dc00f816f145201546d280c91432290c51081c1068614dc51e886b0a12123229bc6e50e7e14da2c6c0c1145a34940248a390cc228ec2c68a3702da) (ReplayFast.packedGroup 6 0x287451f855516c1087625385730a860c8c51e84a306ae0d5451f821d16c10c8e2b985430b9e145c253873f0d4e0c8c6688b6100020e546aa8505119e181c58d8b0c894715cc2a185cf0a2e2d5c1508081094e1b542528a3f10fe12a45b0803113aa0e540ac84a2895305ac2d68d5511a631645be8558894b15cc2a185cf0a2e0a8404084a70dd608742a48b6102d6355408588cf11a62c6c5448201034e28742a38a210382320450c83950e9a144a18bc49d0ae6150c24e88ef094e0c5c5b088370b4e12945148a11147e02046aa82a106aa042c46981bf18b202640728395015602c402e8015144200f43e886eb0d821cfc51e850f0a890c5e18b84a5945228440408357054205c444086d9094701bc4698a8909172df4100867b0af10c5e47784a71452284451f8081199a0a840b8806f11a62364544826509161a9c0188a3d062e143c4418a21067a18e2245c2a102e201bc46c89ab0cd228b424586db0b46142c2ab8ae7143a15f43d1809f19ce357224fc5bd072912760048a34892f229c6b7441d8b4a1b44329841c892b21f42878172891f17f454b447d830a0e5223cc29d10fe0f04464879688e722040b785ab138619242bf85e3118e16fa1cbcc5b072d0f3e1e7839488971f244488738888f1b846a942ab855609ea21fc43704f110ee15181e881ab174445480d4886b311c12f44338c3a1f5c21f89b2884b06041ca441981761eb21ffc17d0729035610285670a3e03521f6c79b1a4d0f8e3eb86de876f2fb41ca439d8c420e521b1c7a306c50e5e3e489fe872b283426d8a0e86bb14742824269869221e4134432d86fe211a18cc36d0fa236642fd4317894e30e458b84d709ee1a8a17bc7ab07c90bb6422809f10850b9e3d183e485bf21a456442d18a322efc1c8428782a6006c07242778a82213c2ee868884e71b444b98a7313d227444f941918a5606ac0c880411cb22bfc15f81e507c61c9a135c5e10a82177a12dc7510f821372126c5ad06b204e2111c52b032e195a10ec0310a2e30e41c842118052014c25380b70a4214dc39f86e5064a02340438433058e192c026418b92ea2e140c584b8841f14746bb400b8c1e21a43da85ad06b2002c5fb890681a71f340698cd5087505ce2d2817283e7169466485308397072c51d41db8a421d0c0eac0570a7d072e26d8a4c831f14a4452865e82e726ac67e817282771e2c3c3413186661fb2097c73f0ded04ae39f881482430d140e081f682170b9c03740f590c62d62069c88f10a5032e205840f14b1032601184c2818f102c6638b910261030e3bc85750ef902b614484c5198d025620a80ad18ce0392041c341069a296a01fc6d110ca1fc2005c155081e04c2004cd25009228e43308a3b007e28f40418a11001228c437484a70e7e02dc0eb84c6801300fc51e85411a4a012451c86611476123c0048a2d018628c2004ca01001628fc69285b5009228e436b8661147600fc51e808314221ba404087890012008406384a903ae1cfc283850b097a1b0451b8a430f622dd42898a19141a106c04a806f119e234c58d8c4716fa04bc12f882f0fcd025613f828f15da22ac51440838102002c51f803f147a00242a08d25009228e43308a3b091e12a426e80c3145a020c04a80b714020a2c50c80c70a0e2e62063cae9169902de029849e812b002c51f85411a4a01242478a390cc228ec01f8a3d09ba030c51685b501061b640408789001215cc30386170c46165c3128a37148628344338095145202dc3f882ed068a0d6c50e8a2116c2076c0f08a190516280205bc8670b6a11f44f489eb12e626c45c28d23092a190c097812d12d6154c20c88dd05a202da04ace5517ee0c5a041c5411a4a01242478a390cc228ec01f8a3d09ba030c516873f0952002c51f86d901021e240048083146e16c404a8a291caa22041ab839d0eaa2df42838a01129e014c22b850109fa290c312840f1419030e39f84a90dce14642678c4309a5025669280491472198451d84dd0952078c01f8a3d095a030c51087db03be0254506862500ba0e5c546849f0079030e0418a371a4a012451c86611476137401f8a3d0e7e02040058a3f068a030c42d886714861f543118857155a0fec50c81c116f607da061c3450b62012451c86d90f120b7c3f880d30a0e142c4f581a5140226c450a81e10b2a28142d98a08812b34940058a3f010628dc2d880491472198451d84dd0db202043c4803f147a00243ed88950196077c52188670c1a14d450e81db195e0d7450c8a25065a106c16c812f11fa23ec47c8c4d16fa251412f83950fcd020e2a08d25009228e43308a3b09ba00fc51e873f0952002c51f86d901021e24004848f0ae6139c28e8b750106185c2898a01143228b4506806f08fa16d446788d3188e31645398a8916fa12544b489df012a28a46a08a0506b60bdc2a6813b0fda07dc504831904e61f1c42e8a40812b0d5c66387f10fda070443487c68017002c040c02709b9002e518800b1a4a012451c86611476025435c86bf037e00fc51e86e500122d2c0eb800f1432284468e81cb0c0e13d43128a43141a310413f82890efa229c514400b9a4a012451c86611476025435c86bf010228b423e803f147a00242d0858b1462002c0eb84fd093e28442838a0115d226f204acd25009228e43308a3b012a128c5184095807e)) (q (ReplayFast.packedGroup 6 0x181c08f8dd11102026a06ac053015e035208fc053025a374447d8b6116fa00a42488ac51441031e25380b70c0e148439f8537167a1f244468a290ab61b04326877d02ba28840df8a1904fe02cc06340c380da28f4290873f094e02dc50880270c3e18741ca8a43018614dc59e88a51452156c3be840f14420b1c15d87c301660cf450a82471431030e253806d147a02dc30e8a430c3e0e543038a110db628fc2d4811f1452066c061411f80a6103c1ab82df13d6348c09984e501ab02cc5b087611441030e51f84a7016e187c1ca86070a42284401385730a8619a40f082cf040622ac5b080af06b637440a58a090b2a17d40c981b90e5a158c2b083ef104a0e245b58475074e047a036ca11004e15cc2a1805300da2d842d580c3146e147c0ef8a29033603c42328a4303de035451f835b0f6a241c4f489eb14f626c40cf80e5142a0b0c5e48a611412052c1ca861f138d03560cd851f163203541ba8a7902ea0ccc50e8a091482069c04988e283df217c4328a410bb628fa0efc51f0ae6150c0ef887f10da21e451f8a4314822c646c141df86aa0a8c28f85ab0db6129c0ef88b914f625cc1eb8201033e19dc33e81a7142a111c25f8a1d0e5e15f42c283a90a2628241ca81611ba1077e28f805311ca25444f481df01ca115c05580af07f60e5430f8d9683bf129c0a4816102aa28241ca85f50c3e144c32b87490ba2290c16f8a3e818728440368b610b56009c28480c314520a8c0b7888306aa042e2bd8d0b01c9030e2848a1100da2d842d5875b0db612b40138053021628840ef81f7072a060c0f780c3018a28fc3818d8b06b621f409b81f10f6227a421041f7815e055c3058b9b025a21f4435887711fa23ec51f8a43148229ec62c83690852067c0728a15069e0b0c60e8a1c8217009c0588343021628fc0fb885b10d6290c3a487c9085e0e5404c81570c162e4a0fbc3430162009c5cd8395018607c449f8195143207041d784170e5e202c52141958e9a077421580a482170d0c013887d17362b141ca89e903e2030e13f828d0a9e2862036c6db004e15cc2a180530052124451080c3147e16a41a2810b146e142443e8ac513d227ac45c897303e2348c03684c105460a341ca857d0b0a28a450c81330e9a07741fd80a48217147c0cb808d04fe042c42d887f0cda15dc514410b8f7a0d1444988bb034a070450a86191431030e01480530922288436d80270ae6150c06185070a1228dc1d68645032e05d450e8a291482069c1a482a30bae21e41e288b9159e254450a84510c32101450c40c38ae6150c01386db018600a402984911442129c4a1867d0cea19e40858a370b4606541ca80b912ca05f403680d1143224641c0828d04ca1a5c5144195999a02cc30581f7145206541b089e70d36024450e8a0914820cdc0a88c9a83ef101c4418232821700a4029851f075a19140cb808d02ea2874514827f04d22902061c02900a61244510896d12e625d458d8951122e01b41ca80c3146e0eb43228a1d1452069c2eb40c38166182c1ea8a29025a279c674406d8052129c05c89d512ca05f406881bf14320ccc14681f6807f19a459e80c2807b23bc24e8a0100da15cc2a18027142208745b0810b146e081451f86d90b5a0d6c078803d0292054c0af83951412187c2fa820f147a0a9414588d314e62a245be82010cf619f42bc803f0f0a21c45218a2d1b022902145c2a500e63734283853d145900f646a803c81e302ac05880af1442193c1ca403d9422129c038806f0a0e09fc1528297051628f450a8a190e7e22ac1f5805f03ba144c01e801501e20332102c5730a862c641ba88a9143a064c1a78a0902be024c70288e511c22acc541807100de041c283827f054a178c32a8a3d09fe11da085c21d16c2169c0b6810b145a1b6c285807115ce233c469857d0b0a2c6c62c8b0d01ca0e541ad8343147e07bc510410b82da169c2b98543021628fc3758b17062e234c46c8c5904ca26ac1028a3d0daa0a942878d6b196e290c520888514d5081637584a70e7e146445386a30a920814510833315550c5e038806f0a0e143c1458a3d092e2862085c16d06b6042c18b89e913d62acc4d8807100de0264287827f05160e5451e8a190e7e2cda085c4a710b621f44338a3d14861cfc373851905a20fac6b7800504fe2864360810b0fae0704510431786b61b640b685a7119615e4483867b0f061ed410088ed1482290c13f8a3d11421d241f5421d8ae6150c10e8a37062e28f436a82a50a1e01cc46988d914e62df41328cb714821a6c51f85a510fa2b14531876d1442287433a81c90f0a28b218bc4a70ae6150c39f86a7145a1b6c2d1850b062e234c46c8a7316fa26ac4a184c10cf2160c1918a3f185e1a6c4f387c914822824521816719650c8e3f687e7068a219c5108a6514850c5e038807302b609fc1458395166e286210ec4a70ae6150c0768645033214542e98a1d147e29041a8821d147a1cfc35388ab0a3a144c516866d12be11941ca85a91412178c521814d07a21ed408488491829087636c8351034e0a94438876f040101b624e88ef062e129c5148a11010228dc150821d145a01b451e873f0a3a144c1ca815900de233c58d84af0816103c2038a19148610cc510406d8db60a8404085730a8619a42868dcd11a629cc544806d0cfa08042eb835706aa) (ReplayFast.packedGroup 6 0x28fa01fc60b161900f60058a29006e28040048a350102075c2538669005e27544b0837d072a28f401e803f146e182c2878071119e236458d89ab095e04b438283fb015602cc51f8e0d144100fe004852f005e0df40eb84a713aa0e5401e8199131203b428a85d308e2282450e8a4101ee28b41e880910a1a1aec082403d801214bc0ad814d146e2624504400b806e28040eb84a7001605ac0ac8b61072a00bc4ea400b801628fc62d80090a5e020401b8a0100da129c01f8b61007a288435184f70962020c516403d816e002429784a7146a0cfc05889cb11ca2acc0388507007a12c451640b7801228d42d385ab146e28b404dc03308e100fe004806d03ae129c51a802f09aa2754248827f072a28840378407007d020e004852f146a020403684a70b56020c19f834b144228743e886a30f460d8c397873f0e9a1d242a3885b147a286452185d1054e1b4c286840d146e29fc0a14083801228d42d58081007a01c445e88d30cde316453984bb0b0a272a01ec009146a16ac253850d0a1628f451b873f0d46144c2828a21072a181c0598dd08017002451a8081006e280403684a7007a00bc0198b61145a05ac2d683590dae002c1ca88bd0a0e14342858a3d146e1cfc289400b8dae0d640048a350b5a05ac04084a7015e002c6e88a430c0e15f43a485050a0e2b9a036c009146a017c02e8a19072a0a3c205815900de00fe57784ae807b1f94253803d10fe22044828a3d146e1d2430e835c807b00241c78037140228d404084a7007e2d8405c8491072a28840ac84070f7a0d0425788fd11f62acc5be8071084200f201fc0ab001228d40b585ad06b203944f688df11d2288458d8cfd018a241c1ca857f161900de0048a350102075c253805300560e3c01b839513aa03145b08a21007e28fc2d687bd010628a4036827f059a0acc51e8a190da221fc4c5840513da27a40b78c4d146e097c28f861f164d020e01f8a3f001200ac029838f006e0e540628a2103ae129c4ea8b61146a02046068111030606545618a37147a2864283851b10fa1b44516871113da27a40b189731412250c308867d060e2852036ca3f018a28840048a35010201b44f6887f120a076c51e406d829205bc530851f146d00fe004852f0056014c1c78037072a031451081d7094e27545b080ab146a19a462d825b065a28b451485ab007e085410c8379143a06f460f8605141100fe01589d516c20cb4514833f010209fc16682b3057e28f450c8a15080a00fc6af81a10352085c1bc8a1c807f248c48d89b1188e039412f816f0e5e28dc28f8512806f0024297802b00a60e3c05581d7146a049c01b8c5b007e01b451b860b025a23f453d809b019a0db417986910bf608640d081af147a09fc041409b98b600ac0eb838309aa1ca4677827f057e068451e80839abe2852036cc5b16320c6403680cc807f002429781d718b60cb4514803f02aa28dc5b0806d86221aa201bc0090a5e00ac029838f146a28fc01b8149007e28dc606851f08e228a45308a2d02aa09fc16682b3057e1b5c2d48b61147a286450a8311092221fc2058a1d01061e2c6de403f801214bc015866902ae05740a88b611452282418682c906fa18440de8d78806f28fc09380090056014c1c780ab03ae129c51a8037146e182c0968901135600fc51e80b70e7e148459f87fb0c5e210409b403f801228d443e870518ee00f62838b33145900de0048053094e28d4606851f145200dc05b850503d628f439787491432032c148825f172212ba01bc0090a5e00ac2388a2d181a28a451f8053071e02ac51a86070c3a04b4521890511f61ed40058b7d16c2108418884910105009e477803d00a6129c24e85730a86009c508803f145a1f04016851b101e28fc1c88a3d0d6a1abc00a85050156181c036839501362d845f88491100228842b68345018204b447e88b914f6067c50a80c3146e00dc30c827f02422862061c6d910fa169408f40c1900215ac2b2856d147a28fc28d802d1422014c334814914c2021c4e6827f0b7209040608a3710fa16940ae85351452104c50e40c18292187432f846914520e14457814f0b7620a40da8a08813702ac28d802d142219a42d6835b1ba205240ab814b02aa298451b8a09145209fc2e783dd14e215ac42d84690a6a0f9c50e406d894e146c0298505005a005436c802719a207544ea8135018a28dc5218b6114c2288443e85a50f6a0d6c13f89ed117605bc0e08a29032a286201fca11004e15cc2a184a700a61b6c0368a3d016e1cfc2908607018628dc2d180c1072a076c52180d5013628fc29b8b3d1452156c4378a210f86102419e80c716c202c407288df18b224ec53e894f06360c7c41c845708a6070413f838d143200fc21f8a24818f05f4108409b894e076c52185a3016e181c290873f0db6014c3da8867013604cc5b0817d018d04ce3da842113c229f44f589b113d225cc45c86db13da03945108585097e19f410081fd04fe198c50c825704aa20ea06ac5730a8604cc51f809b01a904ce0a48537042228a40b78b6081ab052425381db1486168c29086db004e1ed4433842113d222e40638b6102de058c5148a09032a165450c8a1505022e0a063c0530052275404681bf0435030651b84a7016e15cc093862f018e28fc04d80c101a9026e1ab835b0135035606a84a7016e))) (q (q (ReplayFast.packedGroup 6 0x86450f839506da013c51188cd016205dc60f8a0a801700f426d809b142e009c527805d14261a142b1855f0aba16840128a2b148e23bc334831d163228bc528807f0da621fc0668a0300560afc021852b0b92064412184f115be286c1ca80fb0e4a05241488023015e294c0058bda819b05ac00d850d1179026e01e84db004e293c02e8a13004a28ac34288ef053a026c0668a030f4e030c524850d063a28ba066c03d09b6009c527805d14261a142b1855f0aba00945158669005603340b781611492064450540cd807a136c47786850dda28bc015802514560a7438585630abe157433480cd0a12292458c819114a201fc505887f1a95033601e84db11de1a143768a2f0da60094515829d0e1616845238669019a292444180cb0cfa353a066c4db00560a7434285630abe157458c819114a201fc505887f078e26ea065c8830316275c3b640c382d601d204dc03d09b600945158027149e0a74385805d14261a142b085630b4223444698ad516fa357c11681a10ce219ec0d483b515b6287c189837914a1009e01e84db00ba284c2d080cf004a28ac52380210d0a23bc2928b3f145e026c50b80c30a0e14a42968a490bbe280c0b7801b053601c446988d914e626ac4a5857d0b0a191c5b8886f0666009a061c03d09b6026c50b805d142623bc59f86850a4a075c2d080cf004a28ac33480c3140600ac18782cd109a08541998a1b037a0de41af826b1446110c1ca8023018f055404a40c389b61a142928a2f019e05ac00d829b00de233c4688ab3188e2b544a880c30e0e1c6411683c914a5030e26d86850a4a00845588a1b01861014205840d14460e5452a873d0fae1dd436f888d0bbd030e14d84db04be1cbc3ba885b08ae30dc03f889914a5026e01e84db11de1a1402e8a130a4a28bc59f855f0aba033c0128a2b05821c740608a0302d6006c04d8a1b051e01bc4678c4701861de4397873d07c1030e01e84db004a28ac342855d0abe0304501816b11de01745098525145e006c0678b3f05821c7404d8a1b051e01bc4698a730b42291c01085070a52252c2ef8585088a2dc41a58a1e8137136c34285250b42291c0108ab119c2141c294885b00e229242ef88d9161226ac7078a5480bb00f426d86850abe15740128a2b00ba293c04d82a1052a280c50b80c18a5a030204dc03d09b60174527802514560d5434285610ac6157c2ae85a1148e026c58b8cb1145e292436d816f016e234c48f894f1aaa280c29680c1142e0694235822b0452294c38383b5184d026e01e84db00ba293c0128a2b06aa16840678a470d0a294436c809b145e09ac00f80c315122df405b820108ce05840d281a714a6282c50b8a1f0e4a1802061c03d09b6017452780cf14a2026c1358529145e007c0128a2b06aa1a142b0855f0aba291c469891f1aaa280c0608a17034a08ac03182290e0e294c1da8aa88183010c6ca40b7803e31645398a8901ca08042c28b8a81371b6401e84db00ba293c0128a2b06aa1684523868511de2b845fe8a03149205ac6aa80191102234c465848a80bb00f426d86850abe15742d080251456291c47786d505460174528809b09422ff4524816f016e005c0118019072a280c265804f1062149c50586b5002a031451187bd152a0f1c1e58c56816f00f426d8025145621fc15186d506aa291c25488cb140608040ff802d0a4e19ec33b81a515b6285c4f48b7d11ee0f5c4a78a1b0eca096422b409b807a136c0128a2b00ba294443f82a30eb61a142b1855f0b42033c5238669145e09ac00f85350952287c501852b010605845058aff1ac20ea41fa87268107007c43f82a30daa0d5443988cb12e6080433d867d15b612fc4f585851c25017601e84db004a28ac15183550d0a15842b1855f0b42291c58b8cb1145e292400f803f8a12220c0b7810a807b002426e4037878e282a013c68f14a9002e34283b507960f145058123143d002601388ef001228d40eb8081006e28040058a29007a2d8405b803f029205b40a9815f146e0e54504812b147a017404d8a2d0a1a1b4c039814311b2160c041405d80ba09fc1498a190e9a043a041c12b147a1b4c05b8009146a02040eb8265118633f43c286750cf2020c00180c51442030c38880c118b628fa061c0090a5e17d430f885b03de064c32d8a430ba213dc1ec8131147d03060048a350eda1c4413f8119147d020e30f8009018214ba01fc0b71402002451a808103ae19a40418003006628b40618a370a1601c446788d111a6236458d8ad518b229cc4d5803f12960e542be85850c82191c07280df10b60ccc0638a3d167e3634165872b034205e43838a090206024c1178c8c818f00242978a351ad61c145218397147d030e05b8009146a14bc040812b147a1434369807115ce233c46c857d163609945868395030e187c060c9e3190a290c50c81ef1a59020e05b8a01001228d42978081094e020c51b812b08e228f4516850d0da601c457388bd119e15f458d8b0d072a01743f08a2106720d1c50e8375147d020e05b8a01001228d4040808306660dfc1b28a3f144227b4058885b10fa039451e88e5025e2acc2838070810718d405b8a01001228d42978081094e19a43ab8a3d0a1e01c446788d311b22c6c62c89ab1ad6290c3a4803f072a01743f08629071e288428280ab0a72039465083470896) (ReplayFast.packedGroup 6 0xac5098001029205bc1df8a49142e17c40c785f7034a0a54528806314a5000601e84db006e00040028017148e009c527868511de2b8451785ab001601740128a2b01060e54057803f01ca286c46f8741057609ec58d848c810700f426d80370002001400b8027149e14b452388ef0106286c3a082bb04f6390433184371446088438e848914de2cf442d89ed14a1020e01e84db004e293c34288ef15c228bc01b802b14261b6c00b8a470b56002c02e802514560a2405b891f0112025450b81a5045619d404140958a5a136c34282c70e3a030453788230bc617f442d88191415022601e84db004a28ac01b802b14260a241298017004e293c34288ef15c228bc005805d148e11ec27584e9010606840d281a7142e287c163824a81071b6c2d58550806f00f426d8a47004e293c34288ef15c228bc2d5852d001601740128a2b006e13ac1de8a1b007e0e54027869318ea02240438a0b142609fc16381490db602dc50b891f078e0694114403f80460554057840b01ca31942574037807a136c5238027149e1a144778ae1145e16ac296800b00ba00fc52880371a0617c44528aaf010619540a481851426181c1ca801f03f500de01e84db11de009c527803f14a22cf400586850a5a20345298ae1145e017406780251456292401b816f10f6285c0418a130db6007c0d2810c81072cf433481d7059a22cc3d7403f807a136c5238027149e1a144778ae1145e16ac005805d019e00945158669007e284c0eb8b3f061e0b3410a8083149200dc4408a17037a0c04181848f0ae2294c2f183c91809020e26d884d1436291c3428ae1145e16ac296844304620e541af802302aa0254511403f807a136c0138a4f0d0a23bc5708a2f0a5a002c02e80251456291c00f803f0be2030450b81a5052a018c529889f0e3234f45f785f6807f00f426d8027149e1a144778ae1145e007c36b8a470b56002c02e80cf004a28ac524816f1102232c01b8a17034a0a5410040378a5a0b1c38e8043077e2bfc044804f0339009e005803d09b61a144778027140600dc5178481094200b46c24037807a136c0138a0311de002c02e80251456291c34286d30b5600fc528887f01c229242f8852b006e05240aa81610cae0e545058621008206ac52a869304fe0b7c00b802b13d2284c53d8535033e287c1d48a16806f00f426d80e114920094515803f14a221fc52385ab0da6009c50188ef001601740418a13019203d408187f108ce04ec16f867b14a6287c52a844f1112285c6c4829d006e2f8a081c8ef007a002c02e84db004e280c369803f14a203845248a47004a28ac2d580831426032407a868513d22df453d894f01f6285c14e8479045a287c1da83c7107e282a07dc4db005614ac15f85c90486286c1b9839481eb00f426d802b0a560094515887f148e19cc384870b0ebe15e45298a1716fa0afc227894f0356090c50f8a0b150e0e52064c03d09b6009c5018a47004a28ac2d5803f14a2020c509802b01c22924295887f0da623bc005805d020627a44b980f50cea1c2c0648a17072a013c5e540f581ea03ea081c03d09b60094515887f0da6291c3f8846702761b7433c8a53143e160c22784b9142e0a7413940fb93d227ac1eb89b10eda039413f802301ef090c1ca40f5815e161c1ca8907048627a413f88be81c300f426d8025145600fc528887f148e16ac3698027140623bc005805d02de14240418a1301aa03842c38581182d038626d8a4710fe14245cd8395009e00ac0b784cd11d216ac34280e1012203d413f829d119a285c0bb80431796282c27184e109be307c2b88a1f035e094417f8d7881eb14240b785ab0b32032c4eb89d108f62e145be847281ab19d4335818b13d500fe01e84db148e16ac477800b00ba009451580d514260a8c00f80f5007e292207ac03d09b61a1407a8a1f0f460354509801f004a28ac1518a470b561b4c0138a0311de002c02e85f101f608040d28a170752282c0b080b7129e03da07dc03d09b61a142f887a3004e280c477800b00ba0094515891111722b544a8819f142e0ea450580f78876294c44d83f281eb00f426d80d51426007c0128a2b05461b4c0138a0311de002c02e8a47034e080448b8911117232f456a8951191e067c5058a1701ee29240d58d89055a223c44d8a1b14aa294c20680f481ef2e144d888830a121eea06fc1c11321035601e84db148e16ac0138a0311de002c02e8025145600843428c5b00560c6451180b10136287c60f8a0b0bfe1c84524888302de14245cd8395009e05dc46088cd142e09fc0d48d46813700f426d802b11de316c0eb802514561a143d18c2d06f21ffc50b8219042e1f2414e82b30342295450d8d5f081a1cd421a891a804f23bc01e800b00ba136c0128a2b148e009c51786d30b56033202ec4db004a28ac342807f06aa0d2c19f8a13143e288c62d8896804f00f426d802514560a9c0058a470d0a23bc33486ef0902128450983550daa355400c88d311b212a4544826514a20804425826d0cee29242838696801700f426d80251456291c34288ef0b4201745098027149e026c50b800b1492220c0b780d514061e9c28788d91356191c2be80df145e17e4528807f02e5037e3698a5681ab136c0128a2b1492220c0eb85a1019e291c010868500561bb415f8a2f0bbe142462d83151736)) (q (ReplayFast.packedGroup 6 0xdec3ce839f0342288c19e8aa4808b136c5238a5100fe1ed44814019807a136c0008a07004a28ac010868511de2e8c02e8019008a280c47982ed15f1011601e84db004a28ac0008a0711de2e8c00c8063142e291c3428759145e017452885a90dae002c02281490302063403783951416233c46888d307860f2c58d8a8314e6287c5298795006e235c247401980d600f426d80251456017403f8a51001600045038a4711de006450b8067029206040cb8395140601bc4678ab316362544257845907f6102c200887f1436289c527874103ba0abc13a4067807a136c0358019142e0004503868511de2e8c3ac8a2f00ba294436b8025145601fc523806714a6119c43a8b7d129e11640228a03005214ac4798043141607940a78394808b00f426d80251456017403f8a51148e0004503868511de2e8c3ac8a2f0dae019c529846716fa253c4f48ab310ea16a42f8800b00e61dec5278a0b133a02740228a13024a14d41f88a1e80cf00f426d8a470002281c34288ef17461d64517805d14a216a436b8025145601fc00580210bee293c43f80671406143403982730982234c2c18b7d0db9019e2f884db005226dc111852b0086222403340738a1a01ca035c03d09b6291c0008a070d0a23bc5d18759145e017452885a90dae0094515807f0be2002c491891f18f22df416f846714aa294c44489b7012a280a031c4db0d0a17c41da83c707820f245058a1f14a602740c68d9d091d017601e84db0002281c0128a2b0d0a018c50b805d078e0f045058a1f031a0c92031c089007a136c0008a0717461a142f8800b004201ac501808300c602560378073029233aa044c03d09b60004503868511de2e8c3ac8a2f0db61b4c5098277149d018e01e84db0d0a00840008a0711de2e8c0358a030eb228bc2f8800b0112293c4c1818f14260524031408991b209944698a8914e600f426d8001140e1a144778ba30eb228bc2f8800b004a28ac523850d0f0a11ec33e867505ce1db450f88790bae294c509838307d9020e01e84db0002281c34288ef17461d64517800b10b6229444d8a4f14a61b4c2868709193201ca035c5f109b600a44db82230a56010c3b3406783ca18ca031c4db004a28ac5238181032e0e54501806f119e2c6c6498795095e14ec205840f149e286c52a8b3d104d017601e84db0002281c34288ef17461d64517800b004a28ac50b80191246247c63c8a8900ba019c50986db04020cf41a48a23143e0e7c031832480cf23bc01e84db0002281c5d1800b0d0a19a40eb802f04ee1ca452781bd16be026c031c14900de280a02ec03d09b6000450388ef0342069450981d7005e1ca200cc2290cee08b2005c03d09b60004503802514561a1400b8023072a02e40058a03009e05f406888cd066609fc00c805d01de024404f809d143e282c0b483c3149214ac0f28043142e0f340d4891f12720bc43c5879114a205d4529405d8032005c01e84db00460e540058a03009e0004503817d119a09fc05c868501a20ccc477820d145e00945158a47174615742b18ccd149229440b486d71102282c02081250d260ed4283852d149e017450b83f107ee287c20e8a5280bb1c2c64f876c8033005c01e84db00460e540058a03009e0004503817d119a09fc05c868501a20ccc477820d145e00945158a47003203bc59085a1199a2924528805d149e14b41df82cd010e285c5098041034a282c1e3862c80bb220436b850901aa1db406589d10cf22df42bc4019802e00f426d8023072a002c501804f0002281c0be88cd04fe02e434280d1066600945158091013e027401b8a1f141623c41e18a7b17aa0f3442d8a17136e0b1c5248883149d002e01e84db0002281c01183950172005c0128a2b148e1a14477800b142600741508a2f00ce2fc4240869d094213445278759004e294403f8507149201d424a88d8801700f426d8001140e00945158a470d0a23bc3c68a2f00322e8c6668a4914a201fc0b888810a1605cc46c87a700ea002c5274019807a136c4778001140e1a143c68a2f00460e5405c8017004a28ac013805d0032293c153850d00e9017601e84db11de000450386850f1a28bc01183950172005c0128a2b148e23444698a8316fa00dc0798d9316460ccc1b58a511492288c36b85a90f7a30f201bc6850122027c04e8a1f193a282a013c68502920594077809d1415006601e84db11de000450386850f1a28bc0118395004a28ac00580750a0e142c52485f1133a0af4591818104ee282c50f80910cbe01fc1e18c7e801723bc59f803d00460e5426d8001140e00945158a4704fe0a6c147806b09aa31a450b8a1b14a201fc511871d0e8233843de8ab10412216c2948a5503e62922000c03d09b623bc334800b0002280c01380190036284c3778a2e804f00f426d802514560004501816b004e293c47780371aaa01bc0388a1305360a3c2838a1710aa286a01bc03d09b600045018027149e23bc005805d004a28ac523868511a2234c5418c5914e600dc52885d5145e16ac4e58585015e02c44a583951446142c44e8a49143e17c40c78c8f02f6282a01bcb7d18b200f426d80011406009c52788ef001601740128a2b148e16b44e580af0b0e02c41ca8907144621a44408a5514921cf41f14001807a136c0138a4f11de002c02e80251456291c3428037002e) (ReplayFast.packedGroup 6 0x124c0178081013a26240c6838302c6061e51f85070b5234ea0c2c1590a16168c54c8066830700bc0008a4b0092291419980f3017e288419a8341143a0e8c51f417b8002292c0248a45076a0f0c0bd8a1c830300045258049148a174c42d817d147e316c45b41798dc628540bc83fb0816103c2008a1914862894154874f04f105e665a84ae82c700045258049148a02dc26e803b145a174c31889cd14420e0c1bb8407147e2874257817d0b521b2c5fb8ba6829b00045258049148a174c26e80530a3e00a40cb808d010e09fc0a68a11062218c415f82b3143a28840268a1514321f1419a81c7080a0274336849f0782216c5bb414d89ba014c28f8029032e023413f80011496012452285d3029a02442b4809f013a257c32b8a1d1412216c06983490786053c5ea414d89ba014c28f8029032e023413f85d31642273405580bf002202e41998a2117be101c3e281c5145a0c7c3678b44823f00045258049148a05940ac8179141103b626e851d0002292c0248a450de628b451a866503961b3c0768a3f0f3e1bc404288a508c60c9c0b18a290cda0ccc50e8743054228241e18acf0eea1c5c50a40ed8002292c26e8049148a1bcc51686cf0a3a174c3dc85a9023e28a445580ed02fe03d45388a1d143228241a881c3029a0bd208fc0011496012452285d305420d5c0be80bd0fde0a7c51089e91432047c559815900dd05f63f28001149601245228875120a360c5204069994201a20bdc377165505e604e80b682ef1bd4475868d1a6905d6293802d04b62c5c61c8de50a85025620d809482e71ee43668c5c82c717642f582670e19057e6a48bbf10a2150c418866681b3028c06c4009962e002454584dc8013136c24d85190012133c2428a4a82a3007c2d581371572051e024866908fe12fa0a2c7b90d5a04e209ec5430cce1e7c386846306da1f8a09dc2cd111a02245e884dc8113148437f400b81120ffc07780cf0016032a09bc35503fd03d606980f5041d04d60b68d6a803300641ca4133883e0e52098c687072904be41183948257132c1ca41278a660e52092cd8b0729048e104839480ab01541ca412196020e5208fc41907290476636839482331f841ca41118d260e52030c0610729043e4cb8394821707941ca410382220e5207fc127033903e60bb839481eb061c1ca40ef88820e52070c42707290316062839481ab051c1ca40d38c3e0e52067c6290729032e0a28394817302e41ca40c9887a0e5205dc1830729013e0278394816f2c8c1ca409b8c3a034a04ac7b50c1e2d52044c0bb0729020e61e8bc71aa901ae30585a506b6055c0fd405980b21182033c60b1bbd015e0b685a3008b142c01ecd1500e100d628e8c028033187c6e4400b80ae0e52000c8ef0cd200f426d8685148e00945158001140e002c00c827f0042284c3c6802f09aa28bc52886d70b5200d403f8045149e0a9c14e82911406285c50d80430fe6014447b86b3149223342838395029208dc0b9894b12021e52022c03d09b6009451588ef003209fc0008a070042284c26a807f0cd2294401a86850f1a28bc36b802f03ae002c52388a3167e287c10a8c690f1606f451185790e3a1ef44f489e1156629f40228a4900ce141c2968a0302e201c2033ca470ef21224397873d1436295420286091075011638e84db0042284c3f98529140612241478a1a806b136c440887f10d221d45248a4f14aa294c2948c948043136c150829505460a245018a17149e164c50d4019807a136c0008a07004a28ac34288ef00322924010885b1102220c43d886f14a2293c5298cd314a9008601e800b09b60084501802514560064524817100de23644d588d314e600045038a4711de00d434e8a2f0b46142c2e54035807a002c26d8021140600945158019149205c403788d90002281c523868514a201fc0b984950a16293c3fa8a2e804300f426d80191492002c0008a07004a28ac523868511de083451785a3006a019c0358045141605a40108a5100fe11644a8894f12e62df462a89070cf204f2010c03d09b600645248025145623bc0008a0700ce01ac0228a0b02d200d45238685041a28bc2d18083149e142463985e914a600844a8895307ae31bc0c540218d0a1e6c2ec845908aa0ccc40e80208107136c34285d914920094515816900ce14b459e880d14a617a40848bff15060ccc4a6879300421152035c03d09b623bc3428001140e083451786db0da61b5c5098a4f14a20b3426a406789b6009451586851102220c43d8a51149e294c2ec852d167a2032022c8ef007a136c0128a2b0002281c00c86850bfe027468681890082047402280351492291c033839502ba37c4257406791de00f426d80251456000450380190d0a17fc04e8d0d0312010408e8045006a291c524820d145e168c01480b90b7a1a4c0688ccd0a0e14b41998a51149e306c3398cec808b008402280f9144e0b8c1fe8a22808b0e5407f840b080e0e6c50d8a2300a21d2a010c3fb004229543158066806b00f426d8001140e1a141da8035141602742ff8d0c806b0ed401e84db148e006452488ef0d0a0004503820d145e168c0058025145600840b483c307760f1c1e58a1f144e285c52980350f5217f43928a1310522bcc36d88051012216c52a862b0c1201141fd8067881e01764b88394808b136c342809f008a)))) (q (q (q (ReplayFast.packedGroup 6 0xeac50c403b80162d840008a4b0092349451a84dd0cca072c5228b190a3e066c454881714f203c432e8a431412181c06987bf130a052c47d812c801f002c5b08001149601246928a350102137433281cb0a122b444b68b1b001e161c2bf87c50f7e2884521803b02ae04b201dc053017603140678124801f00045258665009234940e58a3501021424568896d09ba014c249800b16c2003c510803101760314070802f024a001406784ff014a290c50c886b096d00c60578d90805f13740298001149619940248d2503961b1c51a84930176031409280cf09f6290c00a8731037e20ca007c001149619940248d25039628d4040850915a225d448b897311ca25b4363849300162d8426e80b1068607141d88b9513f6091404c883304fe290c3038a1900aa1cbc00780588017000452580491a4a28d404084dd0cca072c522800b006228b4249802f140200a40f0854b06ce28f45088a210f8a00ec51f8659070228dc34581310b461424055860b0b122b4201dc001149619940248d25039628d40058a45005e28041b38a210f8a152c50884dd03c228f4364802900a600c45168493010216a41a2824514320adc6448909146e141c43e8ad1127a2b12017c001149601246928a350cca072c0188a2d0926002c0408a45010a28fc3dc85a90d9600ec01e8a3d174600bc51b8a110a1635940b38071028628244b982970fd627a450a8a410652016c50e40858002292c0248d25146a19940e58031145a124c00584dd148a11b40428659142228f451b86cf0b4614ea01ec031145a002c0008a4b0092349451a80810cca072c52287b90b521b2c01d8a3d005e28440768a371aca059c038815b141225cc05c8d090fd627a450e8329148100be0008a4b0cca012469281cb006228b43658a350b52002c26e8a45005e0b2c08a82c506fa1bd46358c71143a28842118131037e1a3419d8a1901661cac20a86b0807700045258665009234940e58031145a1b2c51a85a90926002c040850d0a76050c5088293005e0df42118a188063000452580491a4a28d404084dd0cca072c5228bf100761bcc242838b0062126c08f8a11147a20042688a3f146e21f450085070b4a0a9404580bd06a228840e48a1c801713740008a4b0092291401e8a01001628b45f884851001002e0008a4b0cca012469281cb010228d4514803d1402053451b8a450926168c0058a1102f202dc51f83830932025c51e8a190d8e01ca05bca290002292c33280491a4a072c0408a35007a28040a68a37001628440bc85a3092600a426e80530f721b2c0328a1900e628f429086f5059a023463483ff1442182c0598341157d01ce284873305222312032c001149619940248d2503961b2c51a87b90b46124c04084dd039e0acc41e8333187a27a44b984c10a0e14240bb8a3c801700045258665009234940e58081146a28a401e8a01029a28dc2d184930052137402986cf00ca28fc3dc8357187a002c4f489eb143225cc69184c10a0e142451e820b065e1d1c0a483ff095e0fec2008bfb144901960008a4b0cca012469281cb0d9e020451a8a29007a28040a68a370b46124c26e8073001628640328ad112de25b44ba8a83122e02dc51087c5038a20cc0ff872f05460a5451e8a150a421bc461240b7999a00f45008029145200045258049148a02fc1cf88b106de03cc50e81490312024464e8a0880cb00045258665009234940e58081146a28a401e8a01029a28dc01484dd0a0e142451e86f100c9002e51480810002292c33281cb05122d245d7800a80e700f45008a290002292c0248a45067a0d24510839f1439002e0008a4b0cca072c0e1803d140228a426e80df156a331c510800b14850196614820a807b28a40008a4b0092349451a808109ba19940e58a4500da019405c803d14220a8405b8a3701da034c2128a3d01961b241fd811f145a124c039853b156616a44a88a3f0bb60c945208a1d10f20d245ac411f8ba60c8205bc2a10002292c0248d25146a020426e8665039629140b8806f11a629cc5be8071145a0e2c3138a3f0d861ee45c340718a16168c568403d8002292c0248d25146a020426e86650396291401d8a2d00e228dc28585a302e235940bc86c70d9600f451e8a3f14860e0c3cf8ccd1a221172038c001149601246928a350cca072c52284dd007628b4249802f017202042e980d3084a047c05b80d10ad20e0c0c3865680cb28a40008a4b0092349451a808109ba19940e58a4502b2058c032803b145a124c0bc8a370302141c28e8071147a233c36382a71636324c0a141798002292c0248a451102220c43d8a3f147a1c6c52040659452056404084dd00da01940008a4b0092349451a86650396291450882a100de233c4698b1b14e6324c25783fb0816103c20084071432290c5128a210e9e076416b86f301da28b451b850b15a1058e51481590102137403680650002292c0248d25146a29140b18a11054201bc4678b1b095e0fec205840f0802101c50c8a43144a28843a781d905ae1bcc0768a2d030a28da0b1c159010213740368001149601246928a35148a00bc01d8a2d030a28dc2e98163141205ec0bc81830122027c0828a1d11e20d3419a8ab3147e2884037827f061105ee0008a4b009229140bd83c3103d058e0008a4b0092349451a86650396291426e803b145a) (ReplayFast.packedGroup 6 0x20426e86650396291401d800f147a1bc40048a2d006a28dc0188a110d9e1f7c5008521008a28640e1804b04fe0b1c1678a1514520d5409b83af11721cbc4a8828508d62902025c031142200045258665009234940e580451432070c01d800f147a13740408a3500162d8452286f1001228b401a8a370d9e1f7c5008521092602245cb8a4314821efc304873710c220cc4ab898d106a267c498898f100e2e7412e8263015602bc5128a0905020fec08e8a1509fe166a022c03b001e28f426e8001149619940248d250396020451a800b16c229143788009145a00d451b803114221b3c3ef8a010a42017c3a380451442076415d8abd184a0aaa022c001149619940248d250396291401d800f147a1bc40048a2d00622844367800b16c228d40588343038a011415c82bb14521bf4500404580162d840188a11068600045258665009234940e581c5146a1f140588081007629140078a3d0de200245168035146e011418f83fb09ba1d1c02f86cf092609ec002804b1aca039450088df01122e54521404b82da05bc0ab8a01020628a2022c7c5068602c4249893f128225cc4d88140806300d451b8001149601246928a350cca072c522803b001e28f43788009145a124c0058b610102137427c8a2902de011450c805f039e0ad43a38ab71956012c510833f01621f1407288df172a00c40918a4280970db4218824f0441011626e803b001e28f40008a4b09f228a401a8a370092349451a8665039629143788009145a124c0058b610102011442d888d14861efc3048737081a015c25a8a0101620b340158309144101160058b61006a28dc26e803b001e28f40008a4b09f228a40b78049148a1bc40048a2d0f3e349451a808100960ccc1a5833f10062874510855f0366180c0e98d11042629045218a0110f60112025c4dd0076003c51e8001149613e45148813142a0a0c0058b61006a28dc0b786f1009229143cf8d25146a020433281cb00961ce43d8805914423444521873710de2e3a02cc0b1038e1014473404b89ba00ec0078a3d0002292c27c8a290506002c5b08035146e05bc0248d25146a19940e58a450de20024516849301020de41b68a1d14420f0405887c5168e2f6c26c8952806b0004525803b001e28f43788049148a1e7c0058b611a4a28d426e86651632147423188a5066600d450883b3027a213c1b6858f145228745108a19007e02c41e78c1f141100d60008a4b0076003c51e80590e2e285437884dd009609fc14080350e8e2862025c001149600ec0078a3d00b21c5c50a87070092291426e86f1163222940258a410f3e118c199851d001228b40058b6100b628640bf87a1145228041e48ad71aa9016e0008a4b0cca01240e586cf0102137452281c316920ebc488873715aa290c116861d07a619542fa8a0880b300ec0078a3d0002292c0248a450f3e118c19986f10e1a1ec445284dd0a3a349451a866503960024516849301021dd4395872f0e861d1c13f813d143228440e186cf08b5012e2f98713061500ee0058b610002292c0248d25146a137452285a70b5628dc1dc8a2c801f002c5b08001149601246928a3501021374522800f145200ec500825b145a01cc03885070a1228dc02c8a1106aa012c44d85db0252052423e860703f5012e0008a4b0cca012469281cb010228d40058b61001e28a4522803b1402096c516807300e2142402c8a11009628841aa8507146e016c36384dd00a6290403b8ca5142a112403dc2ad159a28240b083cb17b602ac057847d01a6048203bc001149619940248d250396020451a800b16c2003c5148a450076280412d8a2d00e601c428480591422012c5108a3709ba1cbc398809b1485012e1aa86c7092602c43e281c50762116c0a88917121e1cc44ac898f12762654025861280b3003c514807300e2141c0008a4b0092291401d8a0104b628b42848a3700b62c643328d2503961b1c3cf800b16c2020426e802b18b6016403b8a1900f629046528a15057e098418480f70666031c510407b91361fdc3c740778056137402980010236292a039c03b1402003c514800114960a44151829d1432284431e8a1480e3003c514803b140200045258049148a096c516803d146e137428f805b1a4a28d433281cb09261b1c04084c112ea245c0058b61118a1a9409b8a1118b6016202dc4dd0002292c0248a4510b621b443c8a4308be290202cc4dd00a60004525866503961cbc39987311432290c0e78bf9085a0e6421c81b1044100f60008a4b0092349451a86650396124c3638081098225cc4d2800b16c2137437c816f110635ac0398355067e290c50c8a11039a288201dc00f1452000452580491a4a28d4040866503960a9c01d8a2d09261b1c286814280770a9c040800b16c205ac03788d91356234c62c8001149601246928a3509ba29141dc83a1146e2844441850f06aa1eea007c00b16c2000452580491a4a28d404084dd0cca072c522800f145a2c5c242849b077230e412d83a1146e133c5008a110a0e0a9403b88d311b22a244d58b65026a288403d8a42801f002c5b08001149601246928a35010219940e58a4509261b1c0078a010a1a14ec5738a1102da0ecc51b400f8002292c33280491a4a072c3638a350926020401d8a370a12003c2608a1112da00ac62d837f01520cb42118a21037e)) (q (ReplayFast.packedGroup 6 0x54c0304033800a2804017850f146e003c5168009147e13740008a4b00922914438886514823604521402f805a28440028a01054a00640078a2d00162d840008a4b0092349451a8009147e16b404084dd0cca072c522808b014e21c443e8a431482360451b402d803213740078a2d093600045258049148a12140028a01001228fc0058b611a4a28d40408665039600cc6508299189e134c51e8a370a0e1b1443e816d099a09ba00cc00f145a002451f800b16c213740008a4b009229141ac835b06a628a450881ad1439003e0028a0100162d840008a4b0092349451a8009147e16b404086650396291424986cb001e284400c833306b20d4c5148a1d022a1eac0d980e3147a28242868dd88033003c5088001149619940248d250396002451f86cb146a124c0028a0100162d842d6808109ba006451e850d019a050c2608a29052625cc50c89e905622ca45214019801e28440008a4b0cca012469281cb010228d40058b61001228fc2d6800514021b2c3ef8a3709ba291428e86f5003228a407a82cb02a607ec3078799148500660028a0100162d840008a4b0092349451a8009147e16b433281cb0f72020426e816b00321fbc4f48ab300de0a6c1478a151852286200cc009147e13740008a4b120a21d43a188871481003e0008a4b0cca012469281cb010228d40058b61001228fc2d6800514021b2c3ef8a3709261ee426e8a4506b614ec51e851d001e23944f487ef10b600b4514890500da272c43a817d0e86187405580af016229042ae8a21110e374c00c80ef101203f406a402d801e23940008a4b0092349451a86650396124c0048a3f0d96002c5b085ad000a280429d8a3d06b602043ef8a3709ba291407a80f1050d003e0008a4b0092349451a86650396124c0048a3f0d96002c5b085ad000a280429d8a3d06b602043ef8a3709ba2acc45c8d550f6628a40bf8a18800b002c5b08001149601246928a35001228fc2d6866503961ee40408005147a1b140078a1106b600bc51b887d0fde27a44b9802d158228b2016c0810002292c0248d25146a002451f800b16c2003c508802f146e01ac0028a3d10fa16b433281cb0f72137424d802d007628a414f8035143228840628c528077137428d802d001228fc0058b61001e28441ad8001149601246928a350cca072c3dc8005147a1b142d6802f146e21f43f789e91172020403580530176023413f82b703fe070c50c402f89ba00045258049148a00ec0178a2d090a2ff4400403b89ba147c0028a3d001228fc0008a4b0092291443f887110ca28a452087fd148500be0408009147e002c5b0800f14220d6c0008a4b0092349451a866503961ee40028a3d0926091450c84dd0a3e1b142d68a45005e28a40788c8903362afc00184650c0e01543078a42805f002451f8001149619940248d250396001451e86c5146a124c040800b16c216b40078a1106b61ee43f789e912e612fc23d83d71172091450c84ad0e06137428f8053148a0a8c01a81ff0402288435281a1088e1c1c34a87ab0f4a287452081a300f62852007c009147e00045258665009234940e58005147a1b1426e805300162d8451a85ad148a1f4c5168493001e2864399802f146e3034514824d06b221fc01f829113d22f8423e80d3189a288412f80c507f6032a017c001149619940248d250396001451e800f14321ccc51a8a4509ba1f4c51684930056002451f86c500162d842d687b90102142443e803d09822e6c5f08a2912da00bc510400f8002292c0248d25146a19940e58a4509ba1f4c51684930056002451f8005147a1b140058b610b5a1ee404082b3039e20f4199800f0a0e147c2608a3712e621f40dd400f85660004525802b039e20f41998049148a13743e98a2d000a28f4029800b16c2349451a8009147e16b40408665039602340a4800f1452093403289eb146e26c404780f6801f05240058b610002292c0248d25146a002451f85ad0102137460680bb043e28da002c4dd0002292c290800f14320014508802b02ed00160008a4b09ba003c50c87a110b60aec3a38053001228fc0058b610092349451a8081148a00ec5148271146e01ac0878005020500ee0008a4b0092349451a86650396002451f87b90d9a002c5b085ad06b61fbc4f58d23010200d451081d9006209ec0aa83fb095d00d63dc86cd0b5a0d6c3f789eb136227a445c80b1038a0ec4380844d01c900c60ec80c904f5003e0048a3f0002292c33281cb001e28443668030801f003c26e852100a6002c5b08001149601246928a35001228fc2d6866503961ee404086f518ea00ac0468149006a28a41ac803f00b203e4510804d03a6242a01ac4dd00a6003c290802b011a05240008a4b0092349451a8665039629143e98a2d0926002c5b08009147e16b440d8103148602bc04a403180162d840008a4b0092349451a8009147e16b433281cb0f72020426e835b038600c451b806b006a28a440d8127148628b4433849301ad00d6440829e8063003c0058b610002292c0248d25146a002451f85ad0cca072c3dc808109ba291413887991452241414f400f89ba14840058b610002292c0248d25146a002451f85ad0cca072c3dc8081148a0b341678a1114521b341ad81c3015a0a7c42d89051102033c51b847d05c900260058b610002292c0248d25146a) (ReplayFast.packedGroup 6 0x24540c48d0d149e0ed43628e7b05dd0066001804109b600945158015149222040028a130056291c00c8a1b056607440288507119a2e6c07c40198006010426d80011496009451580151492220452385a5000a284c01587e500fe19940248d25039600fc0278111025614b42558a2f149e046424986cb0e662f8451140158006136c0028a1300560004525802514561f9403f8a4700922914034852b145e16a400a8b610032282c020811103a200fc50d4019802a000c26d8005142600045258049148a19940808019149e0f7c06c40198002292c33280490396000c26d8a45000a284c0348a2f0d96291c2d48007004a28ac3f2807f0f7221fc09c8b7d129e03ec50b83c7053a0bba00ac001149619940248d250396000c26d8a45000a284c0348a2f0d96291c2d484930956009451587e500fe174c0cb822701d218c45278a1b1446071c0a240078056000c26d80011496009451580491a4a29143328007149201a429584ab002a282c0b0814f16c202e402780f70492079a00ac0030a56136c0008a4b004a28ac0248a4511e60104088815516c1001e0a4802b0006136c0008a4b004a28ac0248d25148a19940b7815d02d22d8405c804f14160344466812b040e12ac00a40058006136c0128a2b000a280c0038a49003a010400c81691415007600184db000a280c00e8b610052001c52481e30fca00045258025145601245228487005a05240ae81690172013c50580d1010e233404e85ff0256127c271852d1a1a1584381869504760bec0db402d8006136c0008a4b004a28ac00e8b610042199402481cb0d9a291c3dc8007149216943f2807f187a2df44a78881000a280c522848705de115c1fd802d0a0e1f2c52983c90796285c505872315fd00b62d28c3d13d62e144408c0900ce181c02e401d8006136c0008a4b004a28ac33281cb0d9a291c3dc8007149216943f2807f187a2df44a789eb197a22040028a0302de006400e85070a4e1324665401d8006136c0008a4b004a28ac0b78049148a121c3e58a5308d6285c3918aff09e2282c2f18d748033000c26d80011496009451580071492220452385a5000a280c33281cb0d9a1f9403f87b90082010c5058a17052a0f1c17740078006136c0028a030002292c332804903961b340128a2b0fca01fc5238a45090e14ac0038b610b5a003c00c8a0b003a0f2c1e38a53142e010c3e5401d8fca000452586650092072c366800309b60014501800716c200945158a470b5a01fc00780191416058429587b9148a00740fa8043142e0a54177885b10fe21a45278a5502be28bc00f8493005a0e943978745124e05ca016c0030a56136c0008a4b004a28ac5238049148a01f415d82e5143600fc1ce401d8fca0004525866503961b3400184db000a280c0038b61004a28ac52385ad00fe003c00c8a0b02c21ee4391871f142e294c14a887505dd0066001852b09b60004525802514561f9403f8a4700922914243866503962bfc1d481ab0e0e1c7c38a8a1704fe294c52783c907b604e2007cb61000614ac26d8001149600945158049148a121c31f8a1f145e007c0058a0b15fe06ac391827f1ab6285a005c1611525001e0008a4b0092291400185f103c6136c01284870ba6065c01482f7000e15bc23740078006136c0008a4b004a28ac0248a4511e6282c24385f105ee287c1e1852b19c6216c2e982230052065c01081e300fe3494332857101222f540a780b90216013c07b839d000e079c02184ef123e0e140db8a1715121a540d1877303f20b4c0df813e800f000c26d80011496012452288f3141600a40128a2b004214ac05c810b1642010c04f8a17143e0f1c16d40058002292c332804903961b3400184db004a28ac3f2807f148e1ee452282a1000a28bc00e84930b52050c283850b149217c400389e9156622e44b98d5500de2e840a38b61029205640e289590ba6195c46d865f0c0e02d442d8abe800f00045258049148a000c26d8005145e007433281cb0d9a291c249802514560a842d481430a1629242f8853b149e1c5428387e500fe1ee43f78bf505be216c43a878114aa294c4158821076a20144048a27000e2d846aa816b119e234c5408c5914e62a241c980e7028e0ec410082e912b224cc16e40078be21c540fa84870ba60f944f88655047e0fe2002c00309b60004525802514560a84332804903961b343f2807f148e1ee45228487000a293c43f80091492148c2f88bfd000e1a0c5718091001609345b083e513e2287c6008a0a8017000c26d8001149600945158049148a121c4f489eb156632f46aa8b61006e27c40b28a0a8013169461e8bc70f4d00160008a4b0cca072c366800309b6009451587e500fe291c3dc8651001a21445b085a101062922001c001149619940248d250396291426e8a3500162d840048a3f0f7216b40028a01001e28b400c802d14221b340018a291aaa234c5be824d187a28f411a8a36800700b4508801909ba003c516849b000a28040048a3f00162d8404080011496199402481cb148a000c51e823505a228dc0b68a331b3e0372001c001149619940248d250396002451f802d14221b3400c84dd001e28b424d80051402002c5b08a350b5a1ee404082a5005e141c2878a3717fa03c45ef800300661fbc45d89e913d61aac0e18ab3131e286403786070292))) (q (q (ReplayFast.packedGroup 6 0x445098c5b1022285c14e801706660d2c50f80a10eba2cac38383b5124a08b200bc00309b600045258025145600145288665009234940e58a47000e29240068b61002a28bc0088a1318b629143cf84871022285c14e86c70956004c0078a0b11062e6c2d380cd0df2280c00b804f008203e408c83b71446286c39981c716d100560008a4b0092291400184db000a29440038a490026003c50585ff004a28ac0068b6102de291c2d388830f3e121c0ba8b17140615c43d380910142234c46c8a1f18b226ac1a58b6c8027141c2848079145d003e00184db000e29240008a4b004a28ac0068b6102de291c2d38883009229140028a510f3e121c3328d2503962e6c0078a0304b6013c2558a2f0d8e00445098c5b005a00ac08c88111446285c058833f053a307c4dd8ddd143d00461aa801f0df1003e00184db000e29240008a4b004a28ac0068b6102de291c2d38883000a29440248a45090e19940e582a70f4e234446c8ab3150609944d58951191e1da44a38e0f143e1c1c2f185e914aa1d745298a13110a2b741aa8aa2801b000c26d80011496009451580071492220c0028a51148e0124522848713ee282c0b4800d1406143c3d388d111b22a0c4d5803706e2251a006c00309b6000452580251456001c5248049148a001452889f7141605a44418a47090e199469281cb04b628bc2d186c70a120034509802d003a31cc50d85e30e660a446c3876b116a00da006c00309b6001c524800114960124522800514a2096c51785090cca34940e586c7148e168c24984ab13ee282c0128a2b1106121c15184b7143636dc51181c5067a1d8c52a800907860f2c50f82e114a500260b48bd518e602441b840078006136c0028a51148e00045258049148a121c69283050be228bc00485ab16c20b9c2ee80070006136c0008a4b00922914692800514a2291c1828a2f001216ac5b085dd142627dc505879f090e32c40128a2b1b9a05944688a83006d00260008a4b0cca072c00184db000a29441828a2f0d8e291c2498025145600245b0800d1426003c501850d02d6295a007c00309b600145288c5b0002292c0248a450f3e121c65885f116323494332802b0e42028c0d9837901b500360048b610002292c33280490396000c26d800514a20c1451786c7148e124c522879f090e32c40488b190c6a009451583550a760a8c00f8a03001e1044505816101ce23944708c5912e62a0c4a78147020e07a44ae89930bd900260008a4b0cca012469281cb0006136c0028a51060a28bc3638a47092629142f8848705ce1774509853b000f280c0148680800b000c26d8001149600945158a470cca01240e58a450fca1ee403f80051426001c501800d149e1b1443f82a7001229240348a2f092616a428680cd027207b45b089e9002e008c2e980b91566009c03a400d8006136c0068a17000a284c0008a4b004a28ac3f2807f148e19940248d2503961ee452284870dea0f7c4088a1f0f02158453384ab145e16a436587ed13d632f40088a49044e18dc5b08c8f141500460008a4b0cca01240e5800309b6291424380051426003450b86f5102215845338a2f0d96009451587e500fe291c3dc87810b521fb44f58b8513d225cc24981b10bde294c43a856f000e280c0b8850b0cfe19246b285c10bd2005c5b0849f1415003600184db000e280c0028a130002292c0128a2b0fca01fc52386650092072c3dc8a450536003451785a90d96004452783df143e0f040098a49110205c417740138006136c0008a4b004a28ac0248a45000a284c0088a4f07be287c1e087150cca34940e5800d145e1b2c52385a90956001c501829b044a1f9403f87b9044e14a40fa8b61008e05ac00d82ef00de216c43488d314aa316409980af050d00460008a4b0cca01240e5800309b6003451786cb148e16a424980251456001c501829b0fca01fc3dc8a450a1a033443f800903da2d8452480170046174c03180b9004e0bba006c00309b6001c501800514260004525802514561f9403f8a470cca01240e587b9148a0fa4524800d149e1b14004400d8006136c0038a030002292c0128a2b000a284c0248a4507d229240b8888105361f9403f83df001a287c2b08d470342120a003c00309b6001450980011496009451587e500fe012452284871a4a19940158007002a0064505802f14360acc0e78051003a233441e8b6101fe00cc50b80350072004c37d8011143e0e1c0d08093019200c468f82eb053a0b6452783310e8a1f7201ac00309b600045258049148a349401287e5000a284c00a802f1436121c00e80190056014415988cd01fe00cc50b81cf107a282c0168a2b1492220452385a5000e01fc33281cb0f7212ac51781190d960e1c17783df053a293a019c2b30056073c41e8051090e136c3328bcb05aa06c453a852709c21a0c255826b023215c417e8386805f000c26d800514260064505802d0002292c0128a2b002a29244408a470b4a001c3f2807f0cca072c3dc802f05220a0c5278403142d00be17784590d321a7c0898950805b000c26d80011496009451583b5078e0b5450b401d8056136c33282b3039e0144074883d119a12ac07585271945006600184db0002292c0128a2b002a29244408a470b4a0014509800700561f9403f86650092072c3dc8a450bfe010400c8b61013a) (ReplayFast.packedGroup 5 0x292c0248a45090e001c52787150012141c0028a5104fa28bc2858a0315fe282c0088025145605a43cf86f10d2a068414a822915aa248c4a68cbd020a042404885e30c76361c22c800d16c1002e00184db0002292c0248a45090e001c52787150012141c0028a5104fa28bc2858a0315fe282c0088025145605a43788a470cca072c1ef8cb900560b3460c813b143e216c184872f14aa0cac51140098006136c0008a4b009200145288007149e09f45178a470b4619940e58493148a1e7c37884870e2a1a540d080251456003c0048b6102de002c5cd80131416004463985e30bd200545298a171132005c50983df1972287c501829b1a8d005e367801f052a24d426040138002292c0248a450006136c0028a510f3e001c52786f1090e1c5434a81a104fa28bc0128a2b0cca072c2ff8015142e004c50f83df174a284c52986cf003e043200ac00309b6291c0008a4b0cca01240e5800514a2001c527827d145e124c522879f0de2121c38a8695004a28ac0d880c11426280c367801f0542050a009c00114960124522800309b60014528879f000e293c37884870e2a1a540d080251456351c13f829b025e280a005c00916c2003c00184db0002292c024800514a2001c527827d145e291c2d18a450f3e1bc424387150d2a06840128a2b10b621bc43d8a5514a617f456e8821076a2024009800b14160fdc50b81b71972280c14d81170185004e0008a4b0092291400184db004a28ac43d8a530bfa216c0038a4f0e2a00145288add076a21bc52a800916c2003c5238665039609f451784930f3e1bc4243869503420f7c6bf82fb1426285c39c8d11003e0a5411487b11446248c05884d88017040400184db0002292c024800514a2001c527827d145e29143cf86f1090e1c5434a80251456287c1fc800b0362007c50940098002292c0248a450006136c0028a510f3e001c52786f1090e1c5434a8025145633344fb8a0b0022002442d886f10f622b43fc880314aa294c1c185fd15ba06dc3ec823b0eed004600184db000e293c0028a510002292c0128a2b0092291424383c3078e287c6bf8a168013000c26d800114960124522800514a227dc505800f000e293c13e8a2f148e168c0128a2b090e31cc00485e90042294c38d8a12801f000c26d8001149601240028a51000e293c13e8a2f148e168c378802514562914199800d16c233344fb89210966282c42d8a530bd20f2c639400d8006136c0038a4f0002292c0128a2b009229141aa834b14260f7c50f40078002292c0248a450006136c0028a510f3e00945158a47090e19940e580071492220c0068b610026003c5058015145e)) (q (ReplayFast.packedGroup 2 0x136c243800514a21e7c0038a4f0de21c5434a80091492118c65882f9047a0c040db40098006136c0008a4b009200145288007149e09f451787150de200945158a47148a121c2d180090a0e142c5018aff141605a4008800b142e030416385e30efe042442d888d11ea08e452a400b8006136c0058a130002) (ReplayFast.packedGroup 0 0x2292c0248a450006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok56915 : (runProg 6 (evenMask 217) (s56915,get4 s56915 0) p56915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1816 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1820 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1829 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1831 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1846 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1855 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1871 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3899 := (m.shareC 4 0 16 0 (by decide))
  have Z3907 := (m.shareC 4 0 52 0 (by decide))
  have Z3911 := (m.shareC 4 0 56 0 (by decide))
  have Z3989 := (m.outerC [1, 7, 37] (by decide))
  have Z3990 := (m.outerC [1, 7, 38] (by decide))
  have Z4010 := (m.outerC [1, 11, 37] (by decide))
  have Z4011 := (m.outerC [1, 11, 38] (by decide))
  have Z4030 := (m.outerC [1, 13, 37] (by decide))
  have Z4031 := (m.outerC [1, 13, 38] (by decide))
  have Z4049 := (m.outerC [1, 14, 37] (by decide))
  have Z4050 := (m.outerC [1, 14, 38] (by decide))
  have Z4067 := (m.outerC [1, 19, 37] (by decide))
  have Z4068 := (m.outerC [1, 19, 38] (by decide))
  have Z4084 := (m.outerC [1, 21, 37] (by decide))
  have Z4085 := (m.outerC [1, 21, 38] (by decide))
  have Z4100 := (m.outerC [1, 22, 37] (by decide))
  have Z4101 := (m.outerC [1, 22, 38] (by decide))
  have Z4115 := (m.outerC [1, 25, 37] (by decide))
  have Z4116 := (m.outerC [1, 25, 38] (by decide))
  have Z4129 := (m.outerC [1, 26, 37] (by decide))
  have Z4130 := (m.outerC [1, 26, 38] (by decide))
  have Z4142 := (m.outerC [1, 28, 37] (by decide))
  have Z4143 := (m.outerC [1, 28, 38] (by decide))
  have Z4154 := (m.outerC [1, 31, 37] (by decide))
  have Z4155 := (m.outerC [1, 31, 38] (by decide))
  have Z4165 := (m.outerC [1, 35, 37] (by decide))
  have Z4166 := (m.outerC [1, 35, 38] (by decide))
  have Z4176 := (m.outerC [1, 37, 38] (by decide))
  have Z4177 := (m.outerC [1, 37, 41] (by decide))
  have Z4178 := (m.outerC [1, 37, 42] (by decide))
  have Z4179 := (m.outerC [1, 37, 47] (by decide))
  have Z4180 := (m.outerC [1, 37, 49] (by decide))
  have Z4181 := (m.outerC [1, 37, 50] (by decide))
  have Z4182 := (m.outerC [1, 37, 55] (by decide))
  have Z4183 := (m.outerC [1, 37, 59] (by decide))
  have Z4184 := (m.outerC [1, 37, 61] (by decide))
  have Z4185 := (m.outerC [1, 37, 62] (by decide))
  have Z4186 := (m.outerC [1, 38, 41] (by decide))
  have Z4187 := (m.outerC [1, 38, 42] (by decide))
  have Z4188 := (m.outerC [1, 38, 47] (by decide))
  have Z4189 := (m.outerC [1, 38, 49] (by decide))
  have Z4190 := (m.outerC [1, 38, 50] (by decide))
  have Z4191 := (m.outerC [1, 38, 55] (by decide))
  have Z4192 := (m.outerC [1, 38, 59] (by decide))
  have Z4193 := (m.outerC [1, 38, 61] (by decide))
  have Z4194 := (m.outerC [1, 38, 62] (by decide))
  have Z4585 := (m.outerC [7, 22, 38] (by decide))
  have Z5649 := (m.outerC [22, 37, 62] (by decide))
  have Z5698 := (m.outerC [25, 26, 37] (by decide))
  have Z6048 := (m.outerC [35, 38, 49] (by decide))
  have Z6158 := (m.outerC [38, 49, 59] (by decide))
  intro h5 h9 h45 h67 h73 h81 h109 h117 h121
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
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
  have u6 := (R u37 (R u5 (R u1 Z201 1) 5) 37)
  have u7 := (R u37 (R u5 (R u1 Z207 1) 5) 37)
  have u13 := (R u37 (R u5 (R u1 Z212 1) 5) 37)
  have u21 := (R u37 (R u5 (R u1 Z213 1) 5) 37)
  have good : Claims4 f s56915 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3103,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1015,(R (R (R Z3989 u2 2) u38 38) u66 66),Z1015,Z1015⟩,Z1575,Z2374⟩,⟨⟨Z398,Z3283,Z398,Z398⟩,Z1202,Z1768,(R u113 Z2549 113)⟩,⟨⟨Z671,Z3467,Z671,Z671⟩,Z1347,(R u101 Z2018 101),Z2674⟩,⟨⟨Z810,Z3710,Z810,Z810⟩,Z1458,(R u41 Z2183 41),Z2946⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3205,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z4129 u2 2) u38 38) u66 66),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1601,Z2418⟩,⟨⟨Z504,Z3305,Z504,Z504⟩,Z1218,(R u67 Z1820 67),(R u49 Z2586 49)⟩,⟨⟨Z721,Z3531,Z721,Z721⟩,Z1388,Z2066,Z2778⟩,⟨⟨Z883,Z3759,Z883,Z883⟩,Z1505,Z2223,Z2987⟩⟩,⟨⟨⟨Z288,Z3243,Z288,Z288⟩,⟨Z1137,(R (R (R Z4184 u2 2) u38 38) u66 66),Z1137,Z1137⟩,Z1617,Z2457⟩,⟨⟨(R u67 Z547 67),Z3337,(R u67 Z547 67),(R u67 Z547 67)⟩,Z1240,Z1862,Z2626⟩,⟨⟨Z772,Z3578,Z772,Z772⟩,Z1420,(R u105 Z2101 105),Z2820⟩,⟨⟨Z941,Z3792,Z941,Z941⟩,Z1530,Z2243,Z3017⟩⟩,⟨⟨⟨Z346,Z3267,Z346,Z346⟩,(R Z1173 u7 7),Z1660,(R u49 Z2490 49)⟩,⟨⟨Z588,Z3433,Z588,Z588⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u101 Z1952 101),Z2647⟩,⟨⟨Z789,Z3639,Z789,Z789⟩,Z1442,(R u105 Z2146 105),Z2860⟩,⟨⟨(R Z984 u81 81),Z3858,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1553,Z2275,(R Z3048 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3135,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1022,(R (R (R Z4030 u2 2) u38 38) u66 66),Z1022,Z1022⟩,Z1579,Z2388⟩,⟨⟨Z402,Z3293,Z402,Z402⟩,Z1206,(R (R Z1779 u66 66) u97 97),(R u113 Z2553 113)⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z3495,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,Z1353,Z2047,Z2745⟩,⟨⟨Z814,Z3716,Z814,Z814⟩,Z1463,Z2195,Z2960⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3209,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R (R Z1116 u6 6) u21 21),(R (R (R Z4154 u2 2) u38 38) u66 66),(R (R Z1116 u6 6) u21 21),(R (R Z1116 u6 6) u21 21)⟩,Z1605,Z2428⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3309,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1228,(R u67 Z1830 67),(R u49 Z2590 49)⟩,⟨⟨Z743,Z3538,Z743,Z743⟩,Z1407,Z2070,(R Z2783 u117 117)⟩,⟨⟨Z901,Z3763,Z901,Z901⟩,Z1509,Z2231,Z2991⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3247,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1143,(R (R (R Z4188 u2 2) u39 39) u66 66),Z1143,Z1143⟩,Z1622,Z2461⟩,⟨⟨Z557,Z3352,Z557,Z557⟩,Z1244,Z1877,Z2635⟩,⟨⟨Z777,Z3613,Z777,Z777⟩,Z1424,(R u41 Z2119 41),Z2830⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z3824,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,Z1534,Z2257,Z3030⟩⟩,⟨⟨⟨Z371,Z3271,Z371,Z371⟩,Z1181,Z1669,Z2522⟩,⟨⟨Z597,Z3439,Z597,Z597⟩,Z1315,(R u101 Z1956 101),Z2661⟩,⟨⟨Z793,Z3647,Z793,Z793⟩,Z1446,(R u105 Z2150 105),Z2864⟩,⟨⟨Z999,Z3862,Z999,Z999⟩,Z1558,Z2345,Z3074⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3163,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1036,(R (R (R Z4067 u2 2) u38 38) u66 66),Z1036,Z1036⟩,Z1584,(R (R Z2403 u39 39) u45 45)⟩,⟨⟨Z459,Z3297,Z459,Z459⟩,Z1210,Z1784,(R u113 Z2557 113)⟩,⟨⟨Z704,Z3509,Z704,Z704⟩,Z1358,(R (R Z2052 u38 38) u39 39),(R (R Z2755 u38 38) u53 53)⟩,⟨⟨Z818,Z3743,Z818,Z818⟩,(R (R Z1490 u13 13) u21 21),(R u105 Z2200 105),Z2964⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3222,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R Z1121 u6 6),(R (R (R (R Z4176 u2 2) u38 38) u39 39) u66 66),(R Z1121 u6 6),(R Z1121 u6 6)⟩,Z1609,(R Z2432 u109 109)⟩,⟨⟨Z522,Z3318,Z522,Z522⟩,Z1232,Z1846,(R u113 Z2603 113)⟩,⟨⟨(R Z749 u7 7),Z3543,(R Z749 u7 7),(R Z749 u7 7)⟩,Z1412,Z2074,Z2792⟩,⟨⟨Z922,Z3776,Z922,Z922⟩,Z1514,Z2235,Z2999⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3257,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1147,(R (R (R Z4192 u2 2) u39 39) u66 66),Z1147,Z1147⟩,Z1647,Z2480⟩,⟨⟨Z567,Z3393,Z567,Z567⟩,Z1248,Z1885,Z2639⟩,⟨⟨Z781,Z3617,Z781,Z781⟩,Z1428,(R u41 Z2123 41),(R Z2834 u117 117)⟩,⟨⟨Z969,Z3828,Z969,Z969⟩,Z1538,Z2261,Z3034⟩⟩,⟨⟨⟨(R (R Z375 u6 6) u7 7),Z3275,(R (R Z375 u6 6) u7 7),(R (R Z375 u6 6) u7 7)⟩,Z1188,Z1673,(R u49 Z2526 49)⟩,⟨⟨Z614,Z3455,Z614,Z614⟩,Z1333,Z1976,Z2665⟩,⟨⟨Z797,Z3654,Z797,Z797⟩,Z1450,Z2169,Z2881⟩,⟨⟨Z1006,Z3868,Z1006,Z1006⟩,Z1562,Z2366,Z3078⟩⟩⟩,⟨⟨⟨⟨Z158,Z3177,Z158,Z158⟩,⟨Z1040,(R (R (R Z4100 u2 2) u38 38) u66 66),Z1040,Z1040⟩,Z1591,Z2414⟩,⟨⟨Z478,Z3301,Z478,Z478⟩,Z1214,Z1816,(R u49 Z2576 49)⟩,⟨⟨Z715,Z3515,Z715,Z715⟩,Z1380,Z2062,Z2774⟩,⟨⟨Z822,Z3755,Z822,Z822⟩,Z1498,(R u105 Z2210 105),Z2983⟩⟩,⟨⟨⟨Z186,Z3234,Z186,Z186⟩,⟨Z1131,(R (R (R Z4180 u2 2) u38 38) u66 66),Z1131,Z1131⟩,Z1613,Z2445⟩,⟨⟨(R u67 Z543 67),Z3328,(R u67 Z543 67),(R u67 Z543 67)⟩,Z1236,Z1858,(R u113 Z2614 113)⟩,⟨⟨Z759,Z3566,Z759,Z759⟩,Z1416,Z2081,(R (R Z2808 u39 39) u53 53)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z3784,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,Z1521,Z2239,Z3007⟩⟩,⟨⟨⟨Z336,Z3263,Z336,Z336⟩,⟨Z1166,(R Z5649 u38 38),Z1166,Z1166⟩,Z1651,Z2484⟩,⟨⟨Z582,Z3399,Z582,Z582⟩,Z1254,Z1889,Z2643⟩,⟨⟨Z785,Z3632,Z785,Z785⟩,Z1432,(R u41 Z2127 41),(R Z2839 u117 117)⟩,⟨⟨(R u67 Z979 67),Z3832,(R u67 Z979 67),(R u67 Z979 67)⟩,Z1548,Z2265,Z3044⟩⟩,⟨⟨⟨(R Z379 u6 6),Z3279,(R Z379 u6 6),(R Z379 u6 6)⟩,Z1198,Z1677,(R u49 Z2530 49)⟩,⟨⟨Z647,Z3462,Z647,Z647⟩,Z1343,(R u101 Z2007 101),Z2669⟩,⟨⟨Z806,Z3689,Z806,Z806⟩,Z1454,(R u41 Z2173 41),Z2889⟩,⟨⟨Z1011,Z3880,Z1011,Z1011⟩,Z1566,Z2370,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3104,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1017,(R (R (R Z3990 u2 2) u39 39) u66 66),Z1017,Z1017⟩,Z1576,Z2375⟩,⟨⟨Z399,Z3284,Z399,Z399⟩,Z1203,Z1769,(R u113 Z2550 113)⟩,⟨⟨Z690,Z3471,Z690,Z690⟩,Z1348,(R u101 Z2019 101),Z2679⟩,⟨⟨Z811,Z3712,Z811,Z811⟩,Z1459,(R u41 Z2184 41),Z2957⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3206,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z4130 u2 2) u39 39) u66 66),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1602,Z2425⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3306,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1219,Z1827,(R u49 Z2587 49)⟩,⟨⟨Z722,Z3533,Z722,Z722⟩,Z1392,Z2067,Z2779⟩,⟨⟨Z894,Z3760,Z894,Z894⟩,Z1506,Z2228,Z2988⟩⟩,⟨⟨⟨Z289,Z3244,Z289,Z289⟩,⟨Z1138,(R (R (R Z4185 u2 2) u38 38) u66 66),Z1138,Z1138⟩,Z1618,Z2458⟩,⟨⟨Z548,Z3339,Z548,Z548⟩,Z1241,Z1863,Z2628⟩,⟨⟨Z773,Z3589,Z773,Z773⟩,Z1421,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z2821⟩,⟨⟨Z943,Z3811,Z943,Z943⟩,Z1531,Z2254,Z3018⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3268,(R Z350 u69 69),(R Z350 u69 69)⟩,(R (R Z1174 u7 7) u21 21),Z1661,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u53 53) u57 57)⟩,⟨⟨Z589,Z3434,Z589,Z589⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u101 Z1953 101),Z2648⟩,⟨⟨Z790,Z3642,Z790,Z790⟩,Z1443,(R u105 Z2147 105),Z2861⟩,⟨⟨Z989,Z3859,Z989,Z989⟩,Z1555,Z2329,(R Z3051 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R (R Z3156 u109 109) u117 117) u121 121),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1026,(R (R (R Z4031 u2 2) u39 39) u66 66),Z1026,Z1026⟩,Z1580,Z2389⟩,⟨⟨Z403,Z3294,Z403,Z403⟩,Z1207,(R (R Z1780 u66 66) u97 97),(R u113 Z2554 113)⟩,⟨⟨Z698,Z3498,Z698,Z698⟩,Z1355,Z2048,Z2747⟩,⟨⟨Z815,Z3719,Z815,Z815⟩,Z1464,(R u105 Z2197 105),Z2961⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3210,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R (R Z1118 u6 6) u21 21),(R (R (R Z4155 u2 2) u39 39) u66 66),(R (R Z1118 u6 6) u21 21),(R (R Z1118 u6 6) u21 21)⟩,Z1606,(R Z2429 u109 109)⟩,⟨⟨Z512,Z3310,Z512,Z512⟩,Z1229,(R Z1831 u97 97),(R u49 Z2591 49)⟩,⟨⟨(R (R Z745 u7 7) u13 13),Z3539,(R (R Z745 u7 7) u13 13),(R (R Z745 u7 7) u13 13)⟩,Z1408,Z2071,(R Z2784 u117 117)⟩,⟨⟨(R (R Z906 u2 2) u17 17),Z3764,(R (R Z906 u2 2) u17 17),(R (R Z906 u2 2) u17 17)⟩,Z1511,Z2232,Z2992⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3248,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1144,(R (R (R Z4189 u2 2) u39 39) u66 66),Z1144,Z1144⟩,Z1625,Z2471⟩,⟨⟨(R u67 Z558 67),Z3353,(R u67 Z558 67),(R u67 Z558 67)⟩,Z1245,Z1880,Z2636⟩,⟨⟨Z778,Z3614,Z778,Z778⟩,Z1425,(R u41 Z2120 41),Z2831⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z3825,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,Z1535,Z2258,Z3031⟩⟩,⟨⟨⟨Z372,Z3272,Z372,Z372⟩,Z1182,Z1670,(R u49 Z2523 49)⟩,⟨⟨Z610,Z3451,Z610,Z610⟩,Z1328,(R u101 Z1957 101),Z2662⟩,⟨⟨Z794,Z3651,Z794,Z794⟩,Z1447,(R u105 Z2151 105),Z2865⟩,⟨⟨Z1001,Z3863,Z1001,Z1001⟩,Z1559,Z2348,Z3075⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3164,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1037,(R (R (R Z4068 u2 2) u39 39) u66 66),Z1037,Z1037⟩,Z1586,(R (R Z2406 u39 39) u45 45)⟩,⟨⟨Z471,Z3298,Z471,Z471⟩,Z1211,Z1792,(R u113 Z2558 113)⟩,⟨⟨Z705,Z3510,Z705,Z705⟩,Z1359,(R (R Z2053 u38 38) u39 39),Z2771⟩,⟨⟨Z819,Z3745,Z819,Z819⟩,(R (R Z1491 u13 13) u21 21),(R u105 Z2207 105),Z2965⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3230,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1127,(R (R (R Z4177 u2 2) u38 38) u66 66),Z1127,Z1127⟩,Z1610,(R Z2434 u109 109)⟩,⟨⟨Z531,Z3320,Z531,Z531⟩,Z1233,Z1850,(R u113 Z2604 113)⟩,⟨⟨(R (R Z750 u7 7) u13 13),Z3553,(R (R Z750 u7 7) u13 13),(R (R Z750 u7 7) u13 13)⟩,Z1413,Z2075,Z2794⟩,⟨⟨Z924,Z3778,Z924,Z924⟩,Z1515,Z2236,Z3004⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3258,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1148,(R (R (R Z4193 u2 2) u39 39) u66 66),Z1148,Z1148⟩,Z1648,Z2481⟩,⟨⟨Z573,Z3394,Z573,Z573⟩,Z1249,Z1886,Z2640⟩,⟨⟨Z782,Z3618,Z782,Z782⟩,Z1429,(R u41 Z2124 41),(R Z2835 u117 117)⟩,⟨⟨(R u67 Z970 67),Z3829,(R u67 Z970 67),(R u67 Z970 67)⟩,Z1539,Z2262,Z3035⟩⟩,⟨⟨⟨(R (R Z376 u6 6) u7 7),Z3276,(R (R Z376 u6 6) u7 7),(R (R Z376 u6 6) u7 7)⟩,Z1195,Z1674,(R u49 Z2527 49)⟩,⟨⟨Z615,Z3456,Z615,Z615⟩,Z1339,(R u101 Z2004 101),Z2666⟩,⟨⟨Z803,Z3656,Z803,Z803⟩,Z1451,Z2170,Z2884⟩,⟨⟨Z1007,Z3874,Z1007,Z1007⟩,Z1563,Z2367,Z3085⟩⟩⟩,⟨⟨⟨⟨Z159,Z3180,Z159,Z159⟩,⟨Z1041,(R (R (R Z4101 u2 2) u39 39) u66 66),Z1041,Z1041⟩,Z1592,Z2415⟩,⟨⟨Z497,Z3302,Z497,Z497⟩,Z1215,(R u67 Z1817 67),(R u49 Z2577 49)⟩,⟨⟨Z716,Z3527,Z716,Z716⟩,Z1383,Z2063,Z2775⟩,⟨⟨Z823,Z3756,Z823,Z823⟩,Z1500,(R u105 Z2211 105),Z2984⟩⟩,⟨⟨⟨Z187,Z3236,Z187,Z187⟩,⟨Z1132,(R (R (R Z4181 u2 2) u38 38) u66 66),Z1132,Z1132⟩,Z1614,Z2449⟩,⟨⟨Z544,Z3331,Z544,Z544⟩,Z1237,Z1859,(R u113 Z2615 113)⟩,⟨⟨Z764,Z3572,Z764,Z764⟩,Z1417,Z2082,(R (R Z2813 u39 39) u53 53)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z3787,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,Z1522,Z2240,Z3008⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3264,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R (R Z1169 u7 7) u21 21),(R Z5698 u38 38),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,Z1653,Z2485⟩,⟨⟨Z583,Z3422,Z583,Z583⟩,Z1255,(R u101 Z1908 101),Z2644⟩,⟨⟨Z786,Z3633,Z786,Z786⟩,Z1433,Z2143,Z2840⟩,⟨⟨Z980,Z3847,Z980,Z980⟩,Z1549,Z2266,Z3045⟩⟩,⟨⟨⟨Z387,Z3280,Z387,Z387⟩,Z1199,Z1731,(R u49 Z2531 49)⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z3463,(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,Z1344,(R u101 Z2014 101),Z2670⟩,⟨⟨Z807,Z3691,Z807,Z807⟩,Z1455,(R u41 Z2174 41),Z2890⟩,⟨⟨Z1012,Z3881,Z1012,Z1012⟩,Z1572,Z2371,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3105,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1019,(R (R (R Z4010 u2 2) u38 38) u66 66),Z1019,Z1019⟩,Z1577,(R Z2380 u109 109)⟩,⟨⟨Z400,Z3291,Z400,Z400⟩,Z1204,Z1771,(R u113 Z2551 113)⟩,⟨⟨(R (R Z692 u6 6) u13 13),Z3488,(R (R Z692 u6 6) u13 13),(R (R Z692 u6 6) u13 13)⟩,Z1349,Z2028,Z2680⟩,⟨⟨Z812,Z3713,Z812,Z812⟩,Z1461,(R u41 Z2185 41),Z2958⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3207,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1095,(R (R (R Z4142 u2 2) u38 38) u66 66),Z1095,Z1095⟩,Z1603,Z2426⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3307,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z1220,(R u67 Z1828 67),(R u49 Z2588 49)⟩,⟨⟨Z723,Z3534,Z723,Z723⟩,Z1395,Z2068,Z2780⟩,⟨⟨Z896,Z3761,Z896,Z896⟩,Z1507,Z2229,Z2989⟩⟩,⟨⟨⟨Z293,Z3245,Z293,Z293⟩,⟨Z1140,(R (R (R Z4186 u2 2) u39 39) u66 66),Z1140,Z1140⟩,Z1620,Z2459⟩,⟨⟨(R u67 Z555 67),Z3341,(R u67 Z555 67),(R u67 Z555 67)⟩,Z1242,Z1866,Z2633⟩,⟨⟨Z775,Z3591,Z775,Z775⟩,Z1422,Z2117,Z2822⟩,⟨⟨Z945,Z3821,Z945,Z945⟩,Z1532,Z2255,Z3019⟩⟩,⟨⟨⟨Z353,Z3269,Z353,Z353⟩,Z1177,Z1664,(R u113 Z2506 113)⟩,⟨⟨Z590,Z3436,Z590,Z590⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u101 Z1954 101),Z2659⟩,⟨⟨Z791,Z3644,Z791,Z791⟩,Z1444,(R u105 Z2148 105),Z2862⟩,⟨⟨Z992,Z3860,Z992,Z992⟩,Z1556,Z2341,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R (R Z3157 u109 109) u117 117) u121 121),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1028,(R (R (R Z4049 u2 2) u38 38) u66 66),Z1028,Z1028⟩,Z1581,Z2392⟩,⟨⟨Z404,Z3295,Z404,Z404⟩,Z1208,(R (R Z1781 u66 66) u97 97),(R u113 Z2555 113)⟩,⟨⟨Z702,Z3506,Z702,Z702⟩,Z1356,Z2049,Z2749⟩,⟨⟨Z816,Z3721,Z816,Z816⟩,Z1473,(R u105 Z2198 105),Z2962⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3211,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R (R Z1119 u6 6) u21 21),(R (R (R Z4165 u2 2) u38 38) u66 66),(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,Z1607,(R Z2430 u109 109)⟩,⟨⟨Z518,Z3311,Z518,Z518⟩,Z1230,Z1837,Z2600⟩,⟨⟨(R (R Z746 u7 7) u13 13),Z3540,(R (R Z746 u7 7) u13 13),(R (R Z746 u7 7) u13 13)⟩,Z1410,Z2072,(R Z2785 u117 117)⟩,⟨⟨(R (R Z907 u2 2) u17 17),Z3765,(R (R Z907 u2 2) u17 17),(R (R Z907 u2 2) u17 17)⟩,Z1512,Z2233,(R Z2996 u121 121)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3251,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1145,(R (R (R Z4190 u2 2) u39 39) u66 66),Z1145,Z1145⟩,Z1633,Z2475⟩,⟨⟨(R Z561 u73 73),Z3357,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1246,Z1883,Z2637⟩,⟨⟨Z779,Z3615,Z779,Z779⟩,Z1426,(R u41 Z2121 41),Z2832⟩,⟨⟨Z967,Z3826,Z967,Z967⟩,Z1536,Z2259,Z3032⟩⟩,⟨⟨⟨Z373,Z3273,Z373,Z373⟩,Z1183,Z1671,(R u49 Z2524 49)⟩,⟨⟨Z612,Z3452,Z612,Z612⟩,Z1329,(R u101 Z1959 101),Z2663⟩,⟨⟨Z795,Z3652,Z795,Z795⟩,Z1448,(R u105 Z2152 105),Z2866⟩,⟨⟨Z1003,Z3864,Z1003,Z1003⟩,Z1560,(R (R Z2350 u38 38) u45 45),Z3076⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3167,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1038,(R (R (R Z4084 u2 2) u38 38) u66 66),Z1038,Z1038⟩,Z1589,(R (R Z2408 u39 39) u45 45)⟩,⟨⟨Z472,Z3299,Z472,Z472⟩,Z1212,(R (R (R Z1810 u3 3) u33 33) u39 39),Z2574⟩,⟨⟨Z706,Z3512,Z706,Z706⟩,Z1360,(R (R Z2054 u38 38) u39 39),Z2772⟩,⟨⟨Z820,Z3750,Z820,Z820⟩,(R (R Z1492 u13 13) u21 21),(R u105 Z2208 105),Z2966⟩⟩,⟨⟨⟨Z184,Z3232,Z184,Z184⟩,⟨Z1128,(R (R (R Z4178 u2 2) u38 38) u66 66),Z1128,Z1128⟩,Z1611,Z2435⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3322,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,Z1234,Z1855,(R u113 Z2605 113)⟩,⟨⟨Z757,Z3563,Z757,Z757⟩,Z1414,Z2076,Z2796⟩,⟨⟨Z927,Z3780,Z927,Z927⟩,Z1519,Z2237,Z3005⟩⟩,⟨⟨⟨Z334,Z3261,Z334,Z334⟩,⟨Z1153,(R (R (R Z4194 u2 2) u39 39) u66 66),Z1153,Z1153⟩,Z1649,Z2482⟩,⟨⟨Z574,Z3395,Z574,Z574⟩,Z1250,Z1887,Z2641⟩,⟨⟨Z783,Z3619,Z783,Z783⟩,Z1430,(R u41 Z2125 41),(R Z2836 u117 117)⟩,⟨⟨Z971,Z3830,Z971,Z971⟩,Z1546,Z2263,Z3042⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),Z3277,(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,Z1196,Z1675,(R u49 Z2528 49)⟩,⟨⟨Z616,Z3458,Z616,Z616⟩,Z1341,(R u101 Z2005 101),Z2667⟩,⟨⟨Z804,Z3658,Z804,Z804⟩,Z1452,(R u41 Z2171 41),Z2887⟩,⟨⟨Z1008,Z3875,Z1008,Z1008⟩,Z1564,Z2368,Z3096⟩⟩⟩,⟨⟨⟨⟨Z160,Z3184,Z160,Z160⟩,⟨Z1070,(R (R (R Z4115 u2 2) u38 38) u66 66),Z1070,Z1070⟩,Z1599,Z2416⟩,⟨⟨Z498,Z3303,Z498,Z498⟩,Z1216,Z1818,(R u49 Z2578 49)⟩,⟨⟨Z719,Z3528,Z719,Z719⟩,Z1384,Z2064,Z2776⟩,⟨⟨Z826,Z3757,Z826,Z826⟩,Z1503,(R u105 Z2212 105),Z2985⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3239,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1133,(R (R (R Z4182 u2 2) u38 38) u66 66),Z1133,Z1133⟩,Z1615,Z2453⟩,⟨⟨Z545,Z3333,Z545,Z545⟩,Z1238,Z1860,(R u113 Z2616 113)⟩,⟨⟨Z766,Z3575,Z766,Z766⟩,Z1418,(R u41 Z2085 41),Z2818⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z3789,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,Z1526,Z2241,Z3009⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3265,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R (R Z1171 u7 7) u21 21),(R Z6048 u39 39),(R (R Z1171 u7 7) u21 21),(R (R Z1171 u7 7) u21 21)⟩,Z1657,Z2486⟩,⟨⟨Z586,Z3430,Z586,Z586⟩,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2645⟩,⟨⟨Z787,Z3635,Z787,Z787⟩,Z1440,(R u105 Z2144 105),Z2843⟩,⟨⟨(R u67 Z981 67),Z3854,(R u67 Z981 67),(R u67 Z981 67)⟩,Z1550,Z2268,(R Z3046 u121 121)⟩⟩,⟨⟨⟨Z393,Z3281,Z393,Z393⟩,Z1200,Z1745,(R u49 Z2532 49)⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z3464,(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1345,(R u101 Z2015 101),Z2671⟩,⟨⟨Z808,Z3697,Z808,Z808⟩,Z1456,(R u41 Z2181 41),Z2891⟩,⟨⟨Z1013,Z3883,Z1013,Z1013⟩,Z1573,Z2372,Z3101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3109,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1020,(R (R (R Z4011 u2 2) u39 39) u66 66),Z1020,Z1020⟩,Z1578,Z2382⟩,⟨⟨Z401,Z3292,Z401,Z401⟩,Z1205,Z1774,(R u113 Z2552 113)⟩,⟨⟨(R (R Z693 u6 6) u13 13),Z3489,(R (R Z693 u6 6) u13 13),(R (R Z693 u6 6) u13 13)⟩,Z1350,Z2030,Z2734⟩,⟨⟨Z813,Z3715,Z813,Z813⟩,Z1462,(R u41 Z2186 41),Z2959⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3208,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1113,(R (R (R Z4143 u2 2) u39 39) u66 66),Z1113,Z1113⟩,Z1604,Z2427⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3308,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1221,(R u67 Z1829 67),(R u49 Z2589 49)⟩,⟨⟨Z724,Z3536,Z724,Z724⟩,Z1396,Z2069,(R Z2782 u117 117)⟩,⟨⟨Z898,Z3762,Z898,Z898⟩,Z1508,Z2230,Z2990⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3246,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1142,(R (R (R Z4187 u2 2) u39 39) u66 66),Z1142,Z1142⟩,Z1621,Z2460⟩,⟨⟨(R u67 Z556 67),Z3351,(R u67 Z556 67),(R u67 Z556 67)⟩,Z1243,Z1871,Z2634⟩,⟨⟨Z776,Z3596,Z776,Z776⟩,Z1423,(R u41 Z2118 41),Z2823⟩,⟨⟨Z954,Z3823,Z954,Z954⟩,Z1533,Z2256,(R Z3025 u57 57)⟩⟩,⟨⟨⟨Z370,Z3270,Z370,Z370⟩,Z1179,Z1668,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,⟨⟨Z591,Z3437,Z591,Z591⟩,Z1312,(R u101 Z1955 101),Z2660⟩,⟨⟨Z792,Z3645,Z792,Z792⟩,Z1445,(R u105 Z2149 105),Z2863⟩,⟨⟨Z997,Z3861,Z997,Z997⟩,Z1557,Z2342,Z3073⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3158,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1033,(R (R (R Z4050 u2 2) u39 39) u66 66),Z1033,Z1033⟩,Z1582,Z2401⟩,⟨⟨Z405,Z3296,Z405,Z405⟩,Z1209,(R (R Z1782 u66 66) u97 97),(R u113 Z2556 113)⟩,⟨⟨Z703,Z3508,Z703,Z703⟩,Z1357,Z2050,Z2752⟩,⟨⟨Z817,Z3722,Z817,Z817⟩,(R (R Z1487 u13 13) u21 21),(R u105 Z2199 105),Z2963⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3219,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R (R Z1120 u6 6) u21 21),(R (R (R Z4166 u2 2) u39 39) u66 66),(R (R Z1120 u6 6) u21 21),(R (R Z1120 u6 6) u21 21)⟩,Z1608,(R Z2431 u109 109)⟩,⟨⟨Z519,Z3312,Z519,Z519⟩,Z1231,Z1844,(R u113 Z2602 113)⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z3542,(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,Z1411,Z2073,Z2787⟩,⟨⟨Z920,Z3773,Z920,Z920⟩,Z1513,Z2234,(R Z2997 u121 121)⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3255,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1146,(R (R (R Z4191 u2 2) u39 39) u66 66),Z1146,Z1146⟩,Z1646,Z2477⟩,⟨⟨Z565,Z3392,Z565,Z565⟩,Z1247,Z1884,Z2638⟩,⟨⟨Z780,Z3616,Z780,Z780⟩,Z1427,(R u41 Z2122 41),Z2833⟩,⟨⟨(R u67 Z968 67),Z3827,(R u67 Z968 67),(R u67 Z968 67)⟩,Z1537,Z2260,Z3033⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u7 7),Z3274,(R (R Z374 u6 6) u7 7),(R (R Z374 u6 6) u7 7)⟩,Z1184,Z1672,(R u49 Z2525 49)⟩,⟨⟨Z613,Z3454,Z613,Z613⟩,Z1331,(R u101 Z1960 101),Z2664⟩,⟨⟨Z796,Z3653,Z796,Z796⟩,Z1449,(R u105 Z2153 105),Z2875⟩,⟨⟨Z1005,Z3866,Z1005,Z1005⟩,Z1561,(R (R Z2353 u38 38) u45 45),Z3077⟩⟩⟩,⟨⟨⟨⟨Z141,Z3175,Z141,Z141⟩,⟨Z1039,(R (R (R Z4085 u2 2) u39 39) u66 66),Z1039,Z1039⟩,Z1590,Z2413⟩,⟨⟨Z475,Z3300,Z475,Z475⟩,Z1213,Z1815,Z2575⟩,⟨⟨Z710,Z3514,Z710,Z710⟩,Z1378,Z2061,Z2773⟩,⟨⟨Z821,Z3753,Z821,Z821⟩,Z1497,(R u105 Z2209 105),(R Z2971 u57 57)⟩⟩,⟨⟨⟨Z185,Z3233,Z185,Z185⟩,⟨Z1129,(R (R (R Z4179 u2 2) u38 38) u66 66),Z1129,Z1129⟩,Z1612,Z2444⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3326,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1235,Z1856,(R u113 Z2612 113)⟩,⟨⟨Z758,Z3564,Z758,Z758⟩,Z1415,Z2077,Z2805⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z3782,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1520,Z2238,Z3006⟩⟩,⟨⟨⟨Z335,Z3262,Z335,Z335⟩,⟨Z1155,(R Z4585 u39 39),Z1155,Z1155⟩,Z1650,Z2483⟩,⟨⟨Z579,Z3397,Z579,Z579⟩,Z1253,Z1888,Z2642⟩,⟨⟨Z784,Z3620,Z784,Z784⟩,Z1431,(R u41 Z2126 41),(R Z2837 u117 117)⟩,⟨⟨(R u67 Z972 67),Z3831,(R u67 Z972 67),(R u67 Z972 67)⟩,Z1547,Z2264,Z3043⟩⟩,⟨⟨⟨(R Z378 u7 7),Z3278,(R Z378 u7 7),(R Z378 u7 7)⟩,Z1197,Z1676,(R u49 Z2529 49)⟩,⟨⟨Z617,Z3460,Z617,Z617⟩,Z1342,(R u101 Z2006 101),Z2668⟩,⟨⟨Z805,Z3660,Z805,Z805⟩,Z1453,(R u41 Z2172 41),Z2888⟩,⟨⟨Z1010,Z3878,Z1010,Z1010⟩,Z1565,Z2369,Z3097⟩⟩⟩,⟨⟨⟨⟨Z161,Z3190,Z161,Z161⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z4116 u2 2) u39 39) u66 66),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,Z1600,Z2417⟩,⟨⟨Z501,Z3304,Z501,Z501⟩,Z1217,(R u67 Z1819 67),(R u49 Z2579 49)⟩,⟨⟨Z720,Z3530,Z720,Z720⟩,Z1385,Z2065,Z2777⟩,⟨⟨Z827,Z3758,Z827,Z827⟩,Z1504,Z2221,Z2986⟩⟩,⟨⟨⟨Z287,Z3242,Z287,Z287⟩,⟨Z1135,(R (R (R Z4183 u2 2) u38 38) u66 66),Z1135,Z1135⟩,Z1616,Z2456⟩,⟨⟨(R u67 Z546 67),Z3335,(R u67 Z546 67),(R u67 Z546 67)⟩,Z1239,Z1861,(R u113 Z2617 113)⟩,⟨⟨Z771,Z3577,Z771,Z771⟩,Z1419,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57),Z2819⟩,⟨⟨Z936,Z3791,Z936,Z936⟩,Z1527,Z2242,Z3016⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3266,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R (R Z1172 u7 7) u21 21),(R Z6158 u39 39),(R (R Z1172 u7 7) u21 21),(R (R Z1172 u7 7) u21 21)⟩,Z1658,Z2487⟩,⟨⟨Z587,Z3432,Z587,Z587⟩,Z1281,(R u101 Z1951 101),Z2646⟩,⟨⟨Z788,Z3637,Z788,Z788⟩,Z1441,(R u105 Z2145 105),Z2856⟩,⟨⟨(R u67 Z982 67),Z3855,(R u67 Z982 67),(R u67 Z982 67)⟩,Z1552,Z2274,(R Z3047 u121 121)⟩⟩,⟨⟨⟨Z394,Z3282,Z394,Z394⟩,Z1201,(R (R (R Z1756 u2 2) u33 33) u38 38),Z2548⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z3465,(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1346,(R u101 Z2017 101),Z2672⟩,⟨⟨Z809,Z3708,Z809,Z809⟩,Z1457,(R u41 Z2182 41),Z2892⟩,⟨⟨Z1014,Z3886,Z1014,Z1014⟩,Z1574,Z2373,Z3102⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p56915 ok56915)
