import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s39833 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17346904641) (lf 3589) (lf 3589)) (lf 8732817937) (lf 33738290867) (lf 13042487833)) (node (node (lf 27015844487) (lf 218397) (lf 27015844487) (lf 27015844487)) (lf 7663276581) (lf 25954186927) (lf 6345578553394901072)) (node (node (lf 23798817423) (lf 211297) (lf 23798817423) (lf 23798817423)) (lf 15179472425) (lf 27701382790) (lf 34154340014)) (node (node (lf 5047131659050690568) (lf 53563432) (lf 5047131659050690568) (lf 5047131659050690568)) (lf 5586648824694721558) (lf 32405562001) (lf 9024343486091480))) (node (node (node (lf 39129733) (lf 34560406241) (lf 39129733) (lf 39129733)) (lf 30249665183) (lf 8740173357) (lf 33479307929)) (node (node (lf 72205) (lf 210223) (lf 72205) (lf 72205)) (lf 8175442375035016) (lf 98881) (lf 9022690991124640)) (node (node (lf 7121152517) (lf 219505) (lf 7121152517) (lf 7121152517)) (lf 23802501777) (lf 8177644761352328) (lf 8495820645179568)) (node (node (lf 48838811) (lf 54096954) (lf 48838811) (lf 48838811)) (lf 7664855577) (lf 22317589) (lf 13378874294450236))) (node (node (node (lf 18624007) (lf 216325) (lf 18624007) (lf 18624007)) (lf 84517) (lf 25953662645) (lf 34016180893)) (node (node (lf 14039749040772) (lf 213313) (lf 14039749040772) (lf 14039749040772)) (lf 23801973389) (lf 34544644785) (lf 16270021193)) (node (node (lf 14589506955908) (lf 213919) (lf 14589506955908) (lf 14589506955908)) (lf 32392958609) (lf 54894279) (lf 33484548789)) (node (node (lf 7753502637241484) (lf 56204374) (lf 7753502637241484) (lf 7753502637241484)) (lf 16257413657) (lf 24948295) (lf 26268053322814))) (node (node (node (lf 5507387911) (lf 218385) (lf 5507387911) (lf 5507387911)) (lf 85543) (lf 34006723229) (lf 34284617431)) (node (node (lf 27824824975) (lf 213321) (lf 27824824975) (lf 27824824975)) (lf 25681548967) (lf 55939781) (lf 17074703667368)) (node (node (lf 24603603607) (lf 14179603864592) (lf 24603603607) (lf 24603603607)) (lf 5552519983500118036) (lf 23104801776144) (lf 33350855862)) (node (lf 7824008820894862) (lf 33468803753) (lf 64859799) (lf 131713)))) (node (node (node (node (lf 3412485) (lf 17343758913) (lf 3412485) (lf 3412485)) (lf 13027783185) (lf 25684698795) (lf 33479307991)) (node (node (lf 20573393541) (lf 208167) (lf 20573393541) (lf 20573393541)) (lf 5335924437551695880) (lf 25954184863) (lf 6345578553393848352)) (node (node (lf 7329364009621640) (lf 218465) (lf 7329364009621640) (lf 7329364009621640)) (lf 8737020457) (lf 10890808901) (lf 17343750705)) (node (node (lf 24872563349) (lf 54089772) (lf 24872563349) (lf 24872563349)) (lf 33200369319) (lf 44629) (lf 9024343482937528))) (node (node (node (lf 43326085) (lf 34560393921) (lf 43326085) (lf 43326085)) (lf 25946307217) (lf 16793237045) (lf 16802691669)) (node (node (lf 6047406597) (lf 219439) (lf 6047406597) (lf 6047406597)) (lf 48848043) (lf 5769115597764849712) (lf 121577)) (node (node (lf 9716666119236100) (lf 203659) (lf 9716666119236100) (lf 9716666119236100)) (lf 32392961705) (lf 105676) (lf 125557)) (node (node (lf 5118202441940609036) (lf 53579848) (lf 5118202441940609036) (lf 5118202441940609036)) (lf 16257413687) (lf 56994501) (lf 34560400093))) (node (node (node (lf 39654023) (lf 220421) (lf 39654023) (lf 39654023)) (lf 7125355013) (lf 25416264365) (lf 34015124125)) (node (node (lf 73231) (lf 220481) (lf 73231) (lf 73231)) (lf 8315629705185420) (lf 9020487664496816) (lf 24755147166248)) (node (node (lf 77335) (lf 221565) (lf 77335) (lf 77335)) (lf 8457467243092112) (lf 58564295) (lf 64334517)) (node (node (lf 8463857167) (lf 63020144) (lf 8463857167) (lf 8463857167)) (lf 24878344857) (lf 22842903) (lf 34560929471))) (node (node (node (lf 9808646663) (lf 208151) (lf 9808646663) (lf 9808646663)) (lf 7394315783) (lf 8740697647) (lf 34284617375)) (node (node (lf 27829018247) (lf 198993) (lf 27829018247) (lf 27829018247)) (lf 6697148857535630) (lf 28642216581) (lf 34020383437)) (node (node (lf 28904862359) (lf 22588444696) (lf 28904862359) (lf 28904862359)) (lf 32931932821) (lf 32405562063) (lf 17345866297)) (node (lf 4437326353) (lf 33470902937) (lf 16265818711) (lf 17347443265)))) (node (node (node (node (lf 5511685) (lf 34560932545) (lf 5511685) (lf 5511685)) (lf 21650815633) (lf 33737762475) (lf 33477209753)) (node (node (lf 27017941637) (lf 216361) (lf 27017941637) (lf 27017941637)) (lf 31319216807) (lf 34276212383) (lf 34553051857)) (node (node (lf 7330465535301768) (lf 201065) (lf 7330465535301768) (lf 7330465535301768)) (lf 15183667757) (lf 5911824443228325896) (lf 25305976971312)) (node (node (lf 7612490269928596) (lf 16520368939054) (lf 7612490269928596) (lf 7612490269928596)) (lf 6697699689188502) (lf 24425045) (lf 66188986))) (node (node (node (lf 6907426824589445) (lf 34557248193) (lf 6907426824589445) (lf 6907426824589445)) (lf 30241272465) (lf 16794286645) (lf 23931046115924)) (node (node (lf 23260897933) (lf 214325) (lf 23260897933) (lf 23260897933)) (lf 8199096845) (lf 5769115597495361568) (lf 125677)) (node (node (lf 24333593221) (lf 215971) (lf 24333593221) (lf 24333593221)) (lf 25950509737) (lf 54893197) (lf 16807930421)) (node (node (lf 5119330266396239884) (lf 55679060) (lf 5119330266396239884) (lf 5119330266396239884)) (lf 8739121705) (lf 58043029) (lf 9024618898766012))) (node (node (node (lf 43851399) (lf 216327) (lf 43851399) (lf 43851399)) (lf 24337795717) (lf 25953659565) (lf 17347025934492)) (node (node (lf 6316367367) (lf 202053) (lf 6316367367) (lf 6316367367)) (lf 8468586023) (lf 9020487395008672) (lf 63296169)) (node (node (lf 7388540423) (lf 215423) (lf 7388540423) (lf 7388540423)) (lf 47802547) (lf 58564239) (lf 17077431863)) (node (lf 12767215127) (lf 33470902967) (lf 56995527) (lf 34291445487))) (node (node (node (lf 5509485061) (lf 217369) (lf 5509485061) (lf 5509485061)) (lf 24606232199) (lf 17062723127) (lf 34284084895)) (node (node (lf 14179607584390) (lf 218453) (lf 14179607584390) (lf 14179607584390)) (lf 8386960790473870) (lf 101959) (lf 62233261)) (node (node (lf 28904861319) (lf 53557276) (lf 28904861319) (lf 28904861319)) (lf 8597930391455892) (lf 32401365705) (lf 6777925770117435448)) (node (lf 8732818969) (lf 8738943295645848) (lf 16263720473) (lf 17347437153)))) (node (node (node (node (lf 18098693) (lf 34560926433) (lf 18098693) (lf 18098693)) (lf 25946308249) (lf 8809175004832922) (lf 33477208777)) (node (node (lf 27022140041) (lf 212269) (lf 27022140041) (lf 27022140041)) (lf 8175442375036068) (lf 25683648159) (lf 34553049761)) (node (node (lf 11416121877) (lf 213361) (lf 11416121877) (lf 11416121877)) (lf 15179469329) (lf 5912387943877871624) (lf 34557254321)) (node (node (lf 79387) (lf 16520370511924) (lf 79387) (lf 79387)) (lf 8668436843023510) (lf 24422981) (lf 26130613856316))) (node (node (node (lf 6036999) (lf 212229) (lf 6036999) (lf 6036999)) (lf 7892384431026320) (lf 8201198109) (lf 34016180949)) (node (node (lf 27555863173) (lf 210235) (lf 27555863173) (lf 27555863173)) (lf 20623908690444) (lf 34544647841) (lf 125605)) (node (node (lf 28629609093) (lf 199555) (lf 28629609093) (lf 28629609093)) (lf 32397157037) (lf 62241485) (lf 34022484693)) (node (node (lf 29704403605) (lf 65116280) (lf 29704403605) (lf 29704403605)) (lf 16255314473) (lf 24949335) (lf 17076895295))) (node (node (node (lf 52252295) (lf 211217) (lf 52252295) (lf 52252295)) (lf 47536805) (lf 34007775917) (lf 17071128095)) (node (node (lf 21378702983) (lf 202055) (lf 21378702983) (lf 21378702983)) (lf 20759736765454) (lf 43508599300) (lf 33483510473)) (node (node (lf 11685080583) (lf 54069252) (lf 11685080583) (lf 11685080583)) (lf 15717386773) (lf 15192072777) (lf 33485074103)) (node (lf 6696047194221710) (lf 25952610985) (lf 64863959) (lf 9024756340341950))) (node (node (node (lf 9804456457) (lf 203035) (lf 9804456457) (lf 9804456457)) (lf 24471752326) (lf 8470158879) (lf 17484870425758)) (node (node (lf 4902734445166467080) (lf 203101) (lf 4902734445166467080) (lf 4902734445166467080)) (lf 6589012497) (lf 27835862663) (lf 34288819887)) (node (node (lf 78361) (lf 54082590) (lf 78361) (lf 78361)) (lf 8470160935) (lf 32401365649) (lf 6777925769845846072)) (node (lf 13036175903) (lf 21585984250906) (lf 16263719497) (lf 17346916961))))) (node (node (node (node (node (lf 69253) (lf 17345864289) (lf 69253) (lf 69253)) (lf 13027785233) (lf 25416259227) (lf 16265818649)) (node (node (lf 22722974343) (lf 220445) (lf 22722974343) (lf 22722974343)) (lf 14105727525) (lf 25954186911) (lf 6344487631432228896)) (node (node (lf 23798817417) (lf 213345) (lf 23798817417) (lf 23798817417)) (lf 8737021457) (lf 28775124614) (lf 32275012782)) (node (node (lf 5047131659991002120) (lf 54087720) (lf 5047131659991002120) (lf 5047131659991002120)) (lf 5588619561984085014) (lf 8459670569720008) (lf 9024343486091448))) (node (node (node (lf 43324037) (lf 34560406209) (lf 43324037) (lf 43324037)) (lf 21650289297) (lf 16794286651) (lf 8741146622267544)) (node (node (lf 3896777221) (lf 213295) (lf 3896777221) (lf 3896777221)) (lf 25144679083) (lf 17331158561) (lf 9022690991120544)) (node (node (lf 11416119813) (lf 221553) (lf 11416119813) (lf 11416119813)) (lf 32392961709) (lf 8177645701663880) (lf 9023792654426288)) (node (node (lf 48839835) (lf 53575744) (lf 48839835) (lf 48839835)) (lf 16255315509) (lf 30714389) (lf 34023004893))) (node (node (node (lf 18632199) (lf 218023) (lf 18632199) (lf 18632199)) (lf 7125357093) (lf 25953662637) (lf 34015128269)) (node (node (lf 14041896524420) (lf 215361) (lf 14041896524420) (lf 14041896524420)) (lf 31856089741) (lf 34544644769) (lf 16270021161)) (node (node (lf 14592729231509) (lf 215421) (lf 14592729231509) (lf 14592729231509)) (lf 32397157009) (lf 58565327) (lf 66448085)) (node (node (lf 7753502233798796) (lf 16521451069526) (lf 7753502233798796) (lf 7753502233798796)) (lf 16255308313) (lf 31243863) (lf 13449243307588670))) (node (node (node (lf 9802355207) (lf 220433) (lf 9802355207) (lf 9802355207)) (lf 7394316839) (lf 34006719133) (lf 30257557151)) (node (node (lf 27829019279) (lf 214345) (lf 27829019279) (lf 27829019279)) (lf 23533014671) (lf 28641168005) (lf 66446061)) (node (node (lf 28898570903) (lf 53551120) (lf 28898570903) (lf 28898570903)) (lf 5552520258781464596) (lf 30253883081) (lf 34156162230)) (node (lf 7824008685366414) (lf 33468803737) (lf 8670640305179798) (lf 17347443321)))) (node (node (node (node (lf 5509637) (lf 34560932601) (lf 5509637) (lf 5509637)) (lf 13036175897) (lf 33738815155) (lf 30255984281)) (node (node (lf 22720877189) (lf 211241) (lf 22720877189) (lf 22720877189)) (lf 5335924987307509768) (lf 34276212407) (lf 6345578553125412896)) (node (node (lf 7330463521249416) (lf 220075) (lf 7330463521249416) (lf 7330463521249416)) (lf 6588486161) (lf 14114132551) (lf 25305976983632)) (node (node (lf 29173826201) (lf 16520368414764) (lf 29173826201) (lf 29173826201)) (lf 33200369303) (lf 110293) (lf 9024343214502072))) (node (node (node (lf 43330181) (lf 34559353569) (lf 43330181) (lf 43330181)) (lf 30241274513) (lf 8202770973) (lf 13043542557)) (node (node (lf 21110266501) (lf 220463) (lf 21110266501) (lf 21110266501)) (lf 8200149541) (lf 5769115597764849696) (lf 125673)) (node (node (lf 21112367749) (lf 211321) (lf 21112367749) (lf 21112367749)) (lf 25950510737) (lf 54893253) (lf 16808995413)) (node (node (lf 5119328341847451660) (lf 54104136) (lf 5119328341847451660) (lf 5119328341847451660)) (lf 7664849433) (lf 64336597) (lf 34560400061))) (node (node (node (lf 43848327) (lf 222127) (lf 43848327) (lf 43848327)) (lf 24338846373) (lf 25416264349) (lf 15422880585884)) (node (node (lf 4165213703) (lf 222127) (lf 4165213703) (lf 4165213703)) (lf 8316454742348940) (lf 9020487664496800) (lf 24754071572520)) (node (node (lf 4167314951) (lf 210303) (lf 4167314951) (lf 4167314951)) (lf 91699) (lf 62758599) (lf 17350658468020)) (node (node (lf 12758824463) (lf 65117304) (lf 12758824463) (lf 12758824463)) (lf 33468804789) (lf 31239703) (lf 34560925407))) (node (node (node (lf 3359904261) (lf 211225) (lf 3359904261) (lf 3359904261)) (lf 20210785996294) (lf 17062723131) (lf 34284089039)) (node (node (lf 27829026447) (lf 212309) (lf 27829026447) (lf 27829026447)) (lf 8385998717799566) (lf 53840517) (lf 32408705709)) (node (node (lf 24603602567) (lf 53555224) (lf 24603602567) (lf 24603602567)) (lf 8597930794902692) (lf 30253883025) (lf 16271069753)) (node (lf 8732818973) (lf 33468797593) (lf 13042495001) (lf 17347441265)))) (node (node (node (node (lf 9705989) (lf 34560930545) (lf 9705989) (lf 9705989)) (lf 25946308253) (lf 33737762459) (lf 30255983305)) (node (node (lf 27022135941) (lf 219433) (lf 27022135941) (lf 27022135941)) (lf 24876765861) (lf 34275686071) (lf 30257029793)) (node (node (lf 76309) (lf 207209) (lf 76309) (lf 76309)) (lf 15179471377) (lf 5912387393181747208) (lf 12956660215619632)) (node (node (lf 7612489329617032) (lf 14180687047732) (lf 7612489329617032) (lf 7612489329617032)) (lf 8668436978558102) (lf 23374405) (lf 66713274))) (node (node (node (lf 3936775) (lf 9059872261923008) (lf 3936775) (lf 3936775)) (lf 30249665177) (lf 8740166173) (lf 23927287228444)) (node (node (lf 27555865229) (lf 210231) (lf 27555865229) (lf 27555865229)) (lf 10559441249519628) (lf 25954185905) (lf 121541)) (node (node (lf 28628560517) (lf 217465) (lf 28628560517) (lf 28628560517)) (lf 23801975441) (lf 58038981) (lf 25580319861332)) (node (node (lf 21650290325) (lf 56203350) (lf 21650290325) (lf 21650290325)) (lf 8739121689) (lf 64334485) (lf 8918858818762940))) (node (node (node (lf 52240007) (lf 218375) (lf 52240007) (lf 52240007)) (lf 47534757) (lf 25953659549) (lf 114271)) (node (node (lf 18558289452550) (lf 204101) (lf 18558289452550) (lf 18558289452550)) (lf 6589009423) (lf 100933) (lf 65393353)) (node (node (lf 11683507719) (lf 219519) (lf 11683507719) (lf 11683507719)) (lf 48851123) (lf 62758543) (lf 16271584823)) (node (lf 5155429569598860302) (lf 24878338713) (lf 64860887) (lf 34291441343))) (node (node (node (lf 9804452357) (lf 218393) (lf 9804452357) (lf 9804452357)) (lf 24607805063) (lf 8740691487) (lf 17484870429902)) (node (node (lf 74257) (lf 221525) (lf 74257) (lf 74257)) (lf 90673) (lf 11696115207) (lf 34019318445)) (node (node (lf 14730437144727) (lf 54081564) (lf 14730437144727) (lf 14730437144727)) (lf 8597930794895508) (lf 28105347729) (lf 6777925770117427256)) (node (lf 13027786265) (lf 8738943295639704) (lf 13042494025) (lf 17347437121)))) (node (node (node (node (lf 18106885) (lf 34560926401) (lf 18106885) (lf 18106885)) (lf 30241275545) (lf 8809037429298330) (lf 29181186713)) (node (node (lf 27022144137) (lf 215341) (lf 27022144137) (lf 27022144137)) (lf 8174891678910600) (lf 34275684015) (lf 34553045665)) (node (node (lf 7120103941) (lf 215409) (lf 7120103941) (lf 7120103941)) (lf 15183667729) (lf 8177645701663940) (lf 34557239985)) (node (node (lf 7926987291) (lf 53570614) (lf 7926987291) (lf 7926987291)) (lf 94777) (lf 30718549) (lf 13378874294450236))) (node (node (node (lf 10231303) (lf 213919) (lf 10231303) (lf 10231303)) (lf 7894515137984664) (lf 16793233965) (lf 30257031837)) (node (node (lf 27560057477) (lf 212283) (lf 27560057477) (lf 27560057477)) (lf 20623907899404) (lf 25953657505) (lf 101029)) (node (node (lf 28635904661) (lf 201607) (lf 28635904661) (lf 28635904661)) (lf 32392960657) (lf 58038925) (lf 34022484661)) (node (node (lf 29703350925) (lf 66164860) (lf 29703350925) (lf 29703350925)) (lf 16255314457) (lf 23375431) (lf 26268053335134))) (node (node (node (lf 6977933276680327) (lf 213265) (lf 6977933276680327) (lf 6977933276680327)) (lf 45435525) (lf 34007775901) (lf 17070599711)) (node (node (lf 23526186631) (lf 204103) (lf 23526186631) (lf 23526186631)) (lf 20761616080398) (lf 28642218693) (lf 33483510441)) (node (node (lf 11691376151) (lf 53545990) (lf 11691376151) (lf 11691376151)) (lf 5550549658663143444) (lf 13040390673) (lf 34290380471)) (node (lf 7821947101064334) (lf 25952610969) (lf 58568343) (lf 9024756338244798))) (node (node (node (lf 9808650761) (lf 212253) (lf 9808650761) (lf 9808650761)) (lf 24473325190) (lf 17062194719) (lf 17484733848734)) (node (node (lf 4902734447180520460) (lf 203103) (lf 4902734447180520460) (lf 4902734447180520460)) (lf 15179472429) (lf 28909604487) (lf 32409231023)) (node (node (lf 5046004109876406280) (lf 14180415465512) (lf 5046004109876406280) (lf 5046004109876406280)) (lf 15988452915) (lf 32405562057) (lf 34559356601)) (node (lf 4436800017) (lf 25685227187) (lf 11967697433) (lf 17346916929))))) (node (node (node (node (node (lf 68740) (lf 17345864257) (lf 68740) (lf 68740)) (lf 13036175901) (lf 33738290859) (lf 16263713305)) (node (node (lf 27017941639) (lf 210207) (lf 27017941639) (lf 27017941639)) (lf 5334235587691431944) (lf 34276212411) (lf 6345578553394901024)) (node (node (lf 28097987217) (lf 215393) (lf 28097987217) (lf 28097987217)) (lf 15183667759) (lf 28776697478) (lf 34154060974)) (node (node (lf 5047131659991001096) (lf 32256352296) (lf 5047131659991001096) (lf 5047131659991001096)) (lf 25684176551) (lf 8459670569717904) (lf 9024343486083256))) (node (node (node (lf 51712645) (lf 34560402145) (lf 51712645) (lf 51712645)) (lf 25946307225) (lf 8202775085) (lf 8741146621743256)) (node (node (lf 6044260869) (lf 215343) (lf 6044260869) (lf 6044260869)) (lf 45701291) (lf 17331157561) (lf 9022690990071968)) (node (node (lf 11422415381) (lf 205173) (lf 11422415381) (lf 11422415381)) (lf 25950510761) (lf 8177645701662856) (lf 9023792653377712)) (node (node (lf 80413) (lf 15420862021696) (lf 80413) (lf 80413)) (lf 8739122729) (lf 6128983214411515924) (lf 34022996669))) (node (node (node (lf 4722237929827078151) (lf 218373) (lf 4722237929827078151) (lf 4722237929827078151)) (lf 6050564613) (lf 25953662621) (lf 29718059677)) (node (node (lf 14041899671693) (lf 217409) (lf 14041899671693) (lf 14041899671693)) (lf 6626779844921484) (lf 34544640673) (lf 15194165801)) (node (node (lf 14592728181380) (lf 217469) (lf 14592728181380) (lf 14592728181380)) (lf 6767586187497616) (lf 62759631) (lf 66448053)) (node (node (lf 7753502637238412) (lf 58825824) (lf 7753502637238412) (lf 7753502637238412)) (lf 25952612021) (lf 24948247) (lf 34560929519))) (node (node (node (lf 5509485063) (lf 202005) (lf 5509485063) (lf 5509485063)) (lf 6319001095) (lf 8879681321916572) (lf 34284617423)) (node (node (lf 23529856647) (lf 216393) (lf 23529856647) (lf 23529856647)) (lf 32128196267) (lf 52791941) (lf 63298253)) (node (node (lf 24602029703) (lf 54075408) (lf 24602029703) (lf 24602029703)) (lf 25415740069) (lf 32401366729) (lf 127609)) (node (lf 82465) (lf 25952604825) (lf 111193) (lf 17347443313)))) (node (node (node (node (lf 9703941) (lf 34560932593) (lf 9703941) (lf 9703941)) (lf 13036175889) (lf 33738815147) (lf 33477209801)) (node (node (lf 27015844485) (lf 213289) (lf 27015844485) (lf 27015844485)) (lf 5335924988247821320) (lf 25954180767) (lf 34553052881)) (node (node (lf 7330465535302796) (lf 221537) (lf 7330465535302796) (lf 7330465535302796)) (lf 15179471401) (lf 14114132549) (lf 25305976983600)) (node (node (lf 6484940155332744) (lf 53566510) (lf 6484940155332744) (lf 6484940155332744)) (lf 33199842983) (lf 109780) (lf 34291971771))) (node (node (node (lf 51718789) (lf 34559353537) (lf 51718789) (lf 51718789)) (lf 30249665181) (lf 8740170285) (lf 16802691613)) (node (node (lf 23257750149) (lf 211253) (lf 23257750149) (lf 23257750149)) (lf 6588484109) (lf 5769115597764845600) (lf 119493)) (node (node (lf 24334643861) (lf 213369) (lf 24334643861) (lf 24334643861)) (lf 32397157039) (lf 58041037) (lf 16808995381)) (node (node (lf 5119330266396242964) (lf 16520375754824) (lf 5119330266396242964) (lf 5119330266396242964)) (lf 16255315497) (lf 56994453) (lf 9024618900871388))) (node (node (node (lf 52236935) (lf 210183) (lf 52236935) (lf 52236935)) (lf 23264053893) (lf 34006726317) (lf 17347430951068)) (node (node (lf 6312697351) (lf 198981) (lf 6312697351) (lf 6312697351)) (lf 8316454338906252) (lf 9020487664492704) (lf 65397481)) (node (node (lf 7390114327) (lf 211867) (lf 7390114327) (lf 7390114327)) (lf 7933291059) (lf 54365839) (lf 126583)) (node (node (lf 12767215131) (lf 66165884) (lf 12767215131) (lf 12767215131)) (lf 25952612009) (lf 6165082517614136342) (lf 34560925375))) (node (node (node (lf 5507387909) (lf 213273) (lf 5507387909) (lf 5507387909)) (lf 24607806119) (lf 8740695599) (lf 29987020447)) (node (node (lf 14179603914374) (lf 214357) (lf 14179603914374) (lf 14179603914374)) (lf 8386960926004366) (lf 55937669) (lf 66443981)) (node (node (lf 28898569863) (lf 54079512) (lf 28898569863) (lf 28898569863)) (lf 8597930794902676) (lf 32401366673) (lf 17345860153)) (node (lf 13027786269) (lf 6768137019150488) (lf 16263720521) (lf 17347441249)))) (node (node (node (node (lf 18094597) (lf 34560930529) (lf 18094597) (lf 18094597)) (lf 30241275549) (lf 33737758363) (lf 33479307989)) (node (node (lf 22722978441) (lf 220457) (lf 22722978441) (lf 22722978441)) (lf 24876765833) (lf 25684696735) (lf 34553051809)) (node (node (lf 3898878469) (lf 205711) (lf 3898878469) (lf 3898878469)) (lf 8737018385) (lf 5912387942937561096) (lf 12956660215619632)) (node (node (lf 7612490269928584) (lf 53569588) (lf 7612490269928584) (lf 7612490269928584)) (lf 8668024526163094) (lf 30716501) (lf 16807934525))) (node (node (node (lf 10228231) (lf 9059872261914816) (lf 10228231) (lf 10228231)) (lf 30249665169) (lf 16794286637) (lf 23931045324828)) (node (node (lf 27560059533) (lf 214327) (lf 27560059533) (lf 27560059533)) (lf 20623908690468) (lf 34544647865) (lf 121509)) (node (node (lf 28635902613) (lf 219513) (lf 28635902613) (lf 28635902613)) (lf 32392960681) (lf 62233285) (lf 25580319057972)) (node (node (lf 29703353997) (lf 58824800) (lf 29703353997) (lf 29703353997)) (lf 16257413685) (lf 8600134121523348) (lf 9024618093459644))) (node (node (node (lf 43855495) (lf 197903) (lf 43855495) (lf 43855495)) (lf 44386949) (lf 34007775925) (lf 17071128151)) (node (node (lf 18560440606735) (lf 206149) (lf 18560440606735) (lf 18560440606735)) (lf 8468057615) (lf 11427678725) (lf 65393321)) (node (node (lf 11691373079) (lf 221567) (lf 11691373079) (lf 11691373079)) (lf 48852147) (lf 8389164252630158) (lf 34290921175)) (node (lf 25677872783) (lf 33468804777) (lf 56995479) (lf 34290392767))) (node (node (node (lf 9808646661) (lf 220441) (lf 9808646661) (lf 9808646661)) (lf 24473325735) (lf 17062723119) (lf 15423149546654)) (node (node (lf 4901607445747996680) (lf 210263) (lf 4901607445747996680) (lf 4901607445747996680)) (lf 6589012521) (lf 43777560070) (lf 17349582624940)) (node (node (lf 14730435571334) (lf 16520364220444) (lf 14730435571334) (lf 14730435571334)) (lf 8470687255) (lf 32405562061) (lf 6777679273082794040)) (node (lf 8732818961) (lf 21586252953138) (lf 16265818709) (lf 17347428929)))) (node (node (node (node (lf 4686138626356023301) (lf 34560918209) (lf 4686138626356023301) (lf 4686138626356023301)) (lf 25946308241) (lf 96829) (lf 33477208729)) (node (node (lf 7048439728771718) (lf 216365) (lf 7048439728771718) (lf 7048439728771718)) (lf 8175441434724488) (lf 34275683999) (lf 9022690991124688)) (node (node (lf 11415071237) (lf 216433) (lf 11415071237) (lf 11415071237)) (lf 23802501801) (lf 7614145052117128) (lf 9023792654438608)) (node (node (lf 37857277979) (lf 54094902) (lf 37857277979) (lf 37857277979)) (lf 8739122741) (lf 24422933) (lf 26130613844028))) (node (node (node (lf 18619911) (lf 214277) (lf 18619911) (lf 18619911)) (lf 7894515137984656) (lf 16793233949) (lf 34016180941)) (node (node (lf 27560065677) (lf 209815) (lf 27560065677) (lf 27560065677)) (lf 10559441249519628) (lf 34544646817) (lf 16799288625316)) (node (node (lf 28635900549) (lf 211325) (lf 28635900549) (lf 28635900549)) (lf 25950507665) (lf 62233229) (lf 65399509)) (node (node (lf 7751578088450188) (lf 66689150) (lf 7751578088450188) (lf 7751578088450188)) (lf 8739115545) (lf 31240791) (lf 26268053335102))) (node (node (node (lf 70153) (lf 215313) (lf 70153) (lf 70153)) (lf 47532677) (lf 25414687389) (lf 24068753239070)) (node (node (lf 27821153927) (lf 209223) (lf 27821153927) (lf 27821153927)) (lf 25682075279) (lf 53842629) (lf 32407655081)) (node (node (lf 9787172571328006) (lf 54070278) (lf 9787172571328006) (lf 9787172571328006)) (lf 5552520258781471780) (lf 15187874321) (lf 34156441302)) (node (lf 7824008820896918) (lf 33470902965) (lf 64859847) (lf 9024755801373886))) (node (node (node (lf 20573393543) (lf 215325) (lf 20573393543) (lf 20573393543)) (lf 86569) (lf 17062190623) (lf 115297)) (node (node (lf 4902734447180520456) (lf 205151) (lf 4902734447180520456) (lf 4902734447180520456)) (lf 8737021481) (lf 28911177351) (lf 34288279215)) (node (node (lf 5047130009783248904) (lf 14180683901992) (lf 5047130009783248904) (lf 5047130009783248904)) (lf 15988452887) (lf 30253879953) (lf 34559349433)) (node (lf 8732817945) (lf 25416263339) (lf 16263719449) (lf 17346912865))))) (node (node (node (node (node (lf 68101) (lf 17345856065) (lf 68101) (lf 68101)) (lf 8732815889) (lf 33738290843) (lf 30255984329)) (node (node (lf 27022135943) (lf 213279) (lf 27022135943) (lf 27022135943)) (lf 5335924988247821348) (lf 25954184879) (lf 6345578553394896928)) (node (node (lf 6203464102779016) (lf 217441) (lf 6203464102779016) (lf 6203464102779016)) (lf 15179472401) (lf 102985) (lf 123505)) (node (node (lf 24872563351) (lf 53565484) (lf 24872563351) (lf 24872563351)) (lf 24878337687) (lf 8459670569193616) (lf 8777846451450040))) (node (node (node (lf 39131781) (lf 34560402113) (lf 39131781) (lf 39131781)) (lf 30241274521) (lf 8202775069) (lf 113245)) (node (node (lf 6047408653) (lf 216367) (lf 6047408653) (lf 6047408653)) (lf 48847019) (lf 5766898775895334944) (lf 9022690721636512)) (node (node (lf 11422411269) (lf 207221) (lf 11422411269) (lf 11422411269)) (lf 23802499729) (lf 106189) (lf 9023792384942256)) (node (node (lf 12489861645) (lf 54100032) (lf 12489861645) (lf 12489861645)) (lf 8739122713) (lf 58045141) (lf 34560404189))) (node (node (node (lf 37556871) (lf 220075) (lf 37556871) (lf 37556871)) (lf 7124306437) (lf 34007775931) (lf 34015128221)) (node (node (lf 14041899670148) (lf 219457) (lf 14041899670148) (lf 14041899670148)) (lf 8316454742348964) (lf 6803665794982048) (lf 16267907625)) (node (node (lf 14592729229956) (lf 219517) (lf 14592729229956) (lf 14592729229956)) (lf 8457467243092136) (lf 54894223) (lf 34021419701)) (node (node (lf 81439) (lf 16522793246816) (lf 81439) (lf 81439)) (lf 24878344873) (lf 31239751) (lf 34560929503))) (node (node (node (lf 9804452359) (lf 205077) (lf 9804452359) (lf 9804452359)) (lf 7392742919) (lf 97855) (lf 30257553055)) (node (node (lf 27824823943) (lf 218441) (lf 27824823943) (lf 27824823943)) (lf 32128196263) (lf 55941829) (lf 63298221)) (node (node (lf 28896996999) (lf 16520361074704) (lf 28896996999) (lf 28896996999)) (lf 24877812373) (lf 28105872017) (lf 17345866345)) (node (lf 4437326361) (lf 33470902953) (lf 13042495049) (lf 17347443297)))) (node (node (node (node (lf 18092549) (lf 34560932577) (lf 18092549) (lf 18092549)) (lf 21650815641) (lf 25145726619) (lf 29181711001)) (node (node (lf 22722974341) (lf 214313) (lf 22722974341) (lf 22722974341)) (lf 5335924988247820296) (lf 34276212399) (lf 34553052833)) (node (node (lf 7330465535302792) (lf 199017) (lf 7330465535302792) (lf 7330465535302792)) (lf 8737020433) (lf 5912387943877872708) (lf 25303961346096)) (node (node (lf 7610840062175368) (lf 54090798) (lf 7610840062175368) (lf 7610840062175368)) (lf 33201942167) (lf 109141) (lf 66713851))) (node (node (node (lf 51726981) (lf 34559345345) (lf 51726981) (lf 51726981)) (lf 25946305169) (lf 8740170269) (lf 16801638941)) (node (node (lf 27552717445) (lf 212277) (lf 27552717445) (lf 27552717445)) (lf 8200149517) (lf 5769115597763797024) (lf 119461)) (node (node (lf 28629611157) (lf 214393) (lf 28629611157) (lf 28629611157)) (lf 32392961681) (lf 62235341) (lf 16271059509)) (node (node (lf 5119330266396242956) (lf 105676) (lf 5119330266396242956) (lf 5119330266396242956)) (lf 16255315481) (lf 64338645) (lf 9024618900871356))) (node (node (node (lf 39657095) (lf 211867) (lf 39657095) (lf 39657095)) (lf 45437605) (lf 34006726301) (lf 17347430946972)) (node (node (lf 6316368399) (lf 200005) (lf 6316368399) (lf 6316368399)) (lf 8316454742345868) (lf 9020487663444128) (lf 63296201)) (node (node (lf 11685081623) (lf 213375) (lf 11685081623) (lf 11685081623)) (lf 25146780339) (lf 62766799) (lf 17077431895)) (node (node (lf 12758822415) (lf 66690174) (lf 12758822415) (lf 12758822415)) (lf 25952611993) (lf 58569431) (lf 34560917183))) (node (node (node (lf 9802355205) (lf 214297) (lf 9802355205) (lf 9802355205)) (lf 23532490375) (lf 8740695583) (lf 34284088991)) (node (node (lf 14179607584911) (lf 217429) (lf 14179607584911) (lf 14179607584911)) (lf 8386960926002318) (lf 14595962014340) (lf 66443949)) (node (node (lf 28904865431) (lf 14177459518492) (lf 28904865431) (lf 28904865431)) (lf 8597655513548948) (lf 30253882057) (lf 6777925770117435480)) (node (lf 4437324305) (lf 8738943295645864) (lf 11968221721) (lf 17347441217)))) (node (node (node (node (lf 9710085) (lf 34560930497) (lf 9710085) (lf 9710085)) (lf 21650813585) (lf 8809175004832938) (lf 30255983257)) (node (node (lf 27017945737) (lf 211245) (lf 27017945737) (lf 27017945737)) (lf 6486041818646664) (lf 34275686063) (lf 30255981217)) (node (node (lf 7121154581) (lf 211313) (lf 7121154581) (lf 7121154581)) (lf 15183667753) (lf 5912387943877872648) (lf 34557255345)) (node (node (lf 7612490269927560) (lf 54093876) (lf 7612490269927560) (lf 7612490269927560)) (lf 8668436978551958) (lf 23374357) (lf 26130613856348))) (node (node (node (lf 18616839) (lf 209815) (lf 18616839) (lf 18616839)) (lf 6766484524183696) (lf 16794286621) (lf 30257031885)) (node (node (lf 23260895877) (lf 219447) (lf 23260895877) (lf 23260895877)) (lf 20622297286668) (lf 34544647857) (lf 125637)) (node (node (lf 24334641797) (lf 221561) (lf 24334641797) (lf 24334641797)) (lf 25950509713) (lf 53840525) (lf 66450165)) (node (node (lf 25409436309) (lf 63019120) (lf 25409436309) (lf 25409436309)) (lf 7664325145) (lf 110167) (lf 130687))) (node (node (node (lf 52244103) (lf 208143) (lf 52244103) (lf 52244103)) (lf 24338844293) (lf 25953655453) (lf 13044067871)) (node (node (lf 18560440606214) (lf 197959) (lf 18560440606214) (lf 18560440606214)) (lf 20761616080422) (lf 43508600901) (lf 61182633)) (node (node (lf 7390113287) (lf 53544964) (lf 7390113287) (lf 7390113287)) (lf 92725) (lf 107089) (lf 34290921143)) (node (lf 29980705439) (lf 33468804761) (lf 58568391) (lf 9024756340350174))) (node (node (node (lf 5509489161) (lf 197915) (lf 5509489161) (lf 5509489161)) (lf 23398010502) (lf 17062723103) (lf 17484870429854)) (node (node (lf 4902733345654839304) (lf 214359) (lf 4902733345654839304) (lf 4902733345654839304)) (lf 8737021485) (lf 28911178439) (lf 34288819919)) (node (node (lf 14730437144198) (lf 53558302) (lf 14730437144198) (lf 14730437144198)) (lf 7664848407) (lf 30253882001) (lf 6777925770114281528)) (node (lf 13027786257) (lf 11052161512006682) (lf 13042493977) (lf 17346916977)))) (node (node (node (node (lf 37032581) (lf 34560406257) (lf 37032581) (lf 37032581)) (lf 30241275537) (lf 8740173365) (lf 33479307977)) (node (node (lf 7048439728771716) (lf 219437) (lf 7048439728771716) (lf 7048439728771716)) (lf 8175442375036040) (lf 34275679903) (lf 7931769028452512)) (node (node (lf 11422413333) (lf 218023) (lf 11422413333) (lf 11422413333)) (lf 25950510765) (lf 8177095005538440) (lf 9023792654438576)) (node (node (lf 25140476571) (lf 53572666) (lf 25140476571) (lf 25140476571)) (lf 7664855593) (lf 30714437) (lf 26130208831548))) (node (node (node (lf 10235399) (lf 215971) (lf 10235399) (lf 10235399)) (lf 7894515137458320) (lf 16793229853) (lf 30257027741)) (node (node (lf 11840725785220) (lf 211265) (lf 11840725785220) (lf 11840725785220)) (lf 31855040141) (lf 25952608929) (lf 119401)) (node (node (lf 12390483700356) (lf 212349) (lf 12390483700356) (lf 12390483700356)) (lf 32397157033) (lf 8318658068973708) (lf 65399477)) (node (node (lf 7753502637241492) (lf 55680084) (lf 7753502637241492) (lf 7753502637241492)) (lf 16257413673) (lf 23375383) (lf 13449243307588670))) (node (node (node (lf 3359904263) (lf 216337) (lf 3359904263) (lf 3359904263)) (lf 12392635386500) (lf 34006723245) (lf 30257557199)) (node (node (lf 23529857679) (lf 211273) (lf 23529857679) (lf 23529857679)) (lf 32128197295) (lf 27567426181) (lf 33481396905)) (node (node (lf 21380804231) (lf 16520358453254) (lf 21380804231) (lf 21380804231)) (lf 5552520258781471764) (lf 15192072721) (lf 34156441270)) (node (lf 7824008820896910) (lf 24877814425) (lf 56462999) (lf 8989227831901374))) (node (node (node (lf 22720877191) (lf 217373) (lf 22720877191) (lf 22720877191)) (lf 14107824679) (lf 25954186935) (lf 17339562577)) (node (node (lf 4902734447180519432) (lf 207763) (lf 4902734447180519432) (lf 4902734447180519432)) (lf 6589010449) (lf 28776698055) (lf 34154340046)) (node (node (lf 5047131659991002132) (lf 14182026084392) (lf 5047131659991002132) (lf 5047131659991002132)) (lf 15986347543) (lf 32401363601) (lf 34559341241)) (node (lf 13027785241) (lf 25416263323) (lf 16265818697) (lf 17346912833))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45f57bf2b38ae629457bb2b58aee29457b729b82115ecc31a2d683295ebc91a17757ab3738e415e9ceee2e18d115e8cce237e8aa95e7c43a5cc579b10f821d5e5d02e3c557935358d495e3c8fe1a9578b05994815e1ce423939036382577f05a95df1a18af20884cf35778cf15dec16a5de4a6b2b98a7a29a977e08557832b994820878a6e5dfc0a628f577b19b9481558c1b61959562298821d5ddc64a137853d5dcd69a3bc55331f595315dbca56290576b3aa8bc55d9c21605984755d8ce7e3c5575f05982115d6c16a29f575731f8a7d5d4c16a19982155d3d69a514574b57985b55d1c68214f574341f90dd5cfcace29155235a295215ced04e393573750d8d115ccc6862b6821d5cbc58e5cac8121aa5727137852d5c8cd7628f571f29d8b695bec006057845e5be571b3758a7d5c5c7d60c957133aa8f115c3c212088865e078570b31f95115c1ce722da57030b48325512d44a3bc56ff243872d5bec212088865607856f751b856d5bcd6d615b56ef37d8e495bad0465b9ce6e3c556e3538895d5b7c85a15956db3298aa9442d10a480d29a48056d744c96d34a092315b3d41e2584567258941e15956c741f96c55b2d062352511316c9142445506f41b91115b1d25e3bc56c356891315afcb3234556bb49891355a7c6525a756b740c8e095acd0764758b495abc16608556ab0878a6208356a713885395a8c64e5a7c4de14d569b425926d5a5cc823da569306e867a5a3c46a2b5821d5a2cc2230e8b195a1c7d60ca56833308d3959fca3e2928ba2282567b2198571440d08e44056771a08e4d59cc64e136853559bc15e1188aee08854cb532895559ace5e2cc95ab3bc95aa3455667136852d598c256018565f22d8389596ceee595d0e64859269594c15e2bb846a593c67a088564b430921649056432b58462590516b4989169591cad611a9643071821d58fd14243554c725794c616d563b42390c158dc6e61b7963322086a946bd27246b562f3bc962b5519235589c5b2588d14242c561f53690d5586ca422a08a49421d0ba42f907e421925e48395ed585d00e3bc561336a8541583d5f2462560b36b8a3d581d52a16c560337e85dd57fc1c608555fb38a95f748395f348f923957bcbea4018d1657acb363bc55e7421914d578cfc234e51434a69141577c9161cb52ab42592a9573c45e57355db11794ed575d00e239895d574c466573c79e0ca55cb3fb8e563bc55c7117831956bd5ae34455c30858aa639055bf3bc8b4a56ed25a4a091d556dc15a01855b33138d0556bceee56ad54648255a749f95a34a09259567c886154559b3038c262c65597190959315185d9563d096464558b4018e29561cc1e30d8b19560ce2a55fd096491557755d8a3955ec8a21b955773568a4555cca0a28e516f1c1908e45b556f2fa90063978ef155ac8de404895d559d3e2436540727d9405558c1b6195820d557cc1630b8b19556cb463bc54c75319141555cd16554d18e553d216484554b39b8f69551d26249754df45394de25755430838a8e088553f2579167531916554ec7b654dc32e2ea8319539c46253955331188329548c26a548552f275806154ad142549d29a48b55231f1832d547cd3e40a8cf54ebd3ae448551b4719517498923539dc8c239d8f69544c4562bb8d4d543ccd2350550b2b889ba28f550719f853d540c9121cb54ff1f2832953ed03a3308d4153dc0220be54f33a484a61b954ef30887d20ca54eb0af8106539cc2e0c754e342f94df48f9189536d29a44254d730a8c122c654d33068c322c654a702281ea5299099533c9ee3068a35532d10a531d29a45f54c30de838a222834552fc40a21789561b1918252ed28245754b736a94b339f8f0d52bcf0e35c853952ac4e21cb54a74a690b1528ce824178c2a3c2549f2bb8c6e30a8d4d526c45a0e25497040811a002549331b8c262da548f30d8122292548b128811601854871df80da1475483088808e086547f3bb947b448947748f926551cc61e07f857a51bd0b651ad28244c546707f803a42d94634a09071517d1ea2e6545b44d94574fa851d514c752513cea63bb544b503925d511ceee2e69256510d29a47a543f22a904e3d7543b44991cf48591cd4f4d3d23e15437425921950cc66a125859d50bd01a38e542b48f90bd43dd0f64a09205509c652390542317b93a6256941f44c941b4a09181505c8aa4138f69504c22a0c2540f4989185502c10e28f54073078a39500c1fa34593ff42f923e48353fb102877e25853bb37486764ee53db4128d4d017cdd209b8c924f6805e29f53f7143806a14753f347193ef49890b94fad26244753e742d93e34a090f54f7c8223c953db2308f6a3d986e20e1901a2098f254f0d3c234551734a691714f5cf824f4d2024f3d29a4a5513b42191394f2d13a48f90fd4f1cd0a4f0d0de49892094efd26247153bb05d84ae22f859d4edcde616753b347293af48f90e14eac8be05a859d4e9c84215a53a3199849a056859d) (ReplayFast.packedGroup 6 0x147512342f912207f802614759eb3ad99e9695c95e5f08f81684c7d24168d9a3c454fb305846640e8cc268494f9694c44a0968321337ccde6925a4f337843a692c9220f05a473038ade31f8cc634f5a4328c802a07f5a3f33094d62f14f7f3bb92563df57c72388fde3a897c62575a3b147802e0c255fb2ac8fe257e8d0568dcda268cc67e14c5a2f24483c168ad0623515a2712c859d688c4b23738d9a687ce7e35e5a1b3678a35685c0220c25a132968d49683d3d63425a0b5038955681d4d63c45a0336699ff3068f1167acc1667a59fb42e92624718a2167dc16631f84560e259f33c68f5d67bcab634159eb3308bc5679c93a0f059e3043812600250fb43e91634989161677c4b601859db440928d675cc1e27d8bc561dc79e0b18b9e2ec83220ca987654059d33108d41459c9120b083b91c1c706459895166bc49e66b48ff24388fe15459cf06d85dd3cdd41a3cd59cb4158d9a39352973779295517d29a51759c74098df238f59c31f0984615059bf22a86e566eca5a29459b7337893e0f04d0f04482560c74b733438b7234559570b3825a65583260778ba202d572718e972566cca322dd8a2566bcda219a854166acaba07f59a70438ade27d957565ac0de2ae814616ed3f207f43ab16e8a4e08083a94bdc5b654a8e1944cc73666087821d4876a1df99864bd8b1a09989d20018a4e4cb930604784a265d9132282935630d8a3944cc11e293932e12889d20998062057817644c8a4e66992c944cca4e4cb8266274811e128806205d817229d815e05082662748006293996a44c928242d8a4e4ae92ca4b98e9203184022da81fe30b8ab64e2596b53c931220e8571287ca3201b8a1d4bdca4e4bd89d6001998e0989992047806205d95360f2815e665999e0b4832665a8bca305999a66899a64ae8ab6403814205c8b1629380c607f90be48f937e4b9920e3158d15669ca4e179863618785423689315668ca4e4d5599f2939339666ca4e4e2599729392c9664ca4e4c1598f293932d4bdc4ba12a92f5662c0c607f90be48f920e42e92624718b162f28c1628c937e5af9389661ca4e4b657cf5f38a2d660ca4e4e5597f2cc8a3165ece9235e59772988a5601856772bc967565cce3e2978e494f9d3e60d8596f04a974565acc1e0488325500c606066841a03194014fcd3f228c43ab0ea81dd453d23e45385ad659ceb23c459633ac8c223c4595f2c78b1947ad05a3c14b9b2e691ea34253d332a93d234458930019891656c1c261459571079915654c4160c1594f13781ca17752a34ff81fd480d2164848d1147bcb9a34491eb48091e9007ca2e0078a1d3e1cb9a3e192a247b594b0719851651c2be650c91a07283c164fc09a2aa593b498920a34554432e6944243559370c0803228a593300b80360c093b228a592f146943a28b54774038eed48ed23a51d8eed389ce2628b575f06c975d64ac2c20c65927233895d648ce0a390591f184991b21a8961645c25a0c659135838951640c64e640590f2b88aca29454232109421642c15a0855907106862a3449552257590306f820d63fd49608458fb14793ae0c2584703f984563dcada2bc8a51457d62a38546bb1a687463a986ba4578ee563cc106047800963bcf4263ad7d648158e706681f9638c0a200258df0ff8c5a342529722c859d427d09e4a58f7d636c30a4fbc1fe437d3ee43758bb62e8309635ca6a393546300e946248158d313080b5633cd1643dd0f60d8510b44283a5632d20634558c71288541630c8da25358bf2b48aea294561f58783a5443d0da443830601983a562ed3b228c58b706e821d62cc1d60f058af2798a2962ad15e1b158a72e18ee5628d40e258589f11a989b19e821d625c65606f9851624ca4e26f967d623c83a263588b1b1988752e90d941dc3d6217896141cd07641c8039620c09e024821d61fc3420ed566f044966d61ed23e472587702580420025823608830961cc37a0e088ba0a2586f50a81e9425d09643a586b0b59501619c40e0c158631e48321617d21643957cb2ba97c9616cd4e2a18d41615c60e06781f9614c21a00f821d613c03a51890d9612d47647258470458009610d0e20c1583f2e38eed60ed1324a090d960dd18625758330558211606c16a606582f51a911960ad64a07e58272828a35608c95e503d40e437581f3d0941a25855a3048810a002515f568915d506d41a49f52574f39255606c1b61908215605d366563ca4e4e05517545911d49bd26e5638961604ca26389d51a389580f058820d602d47a146580748f9121600c51a006850d5ffc7ae5fdc2ca0ca507f41f97f55fed03a3328d49549d5264a557f744785195fcd06235357b72918a4a02997b55fbd3ce44b57eb07d801207e57e7237875225757e34108c8235357df3248f65423d0c2147908e44956d35b4927d5f6d0b65f5d28249f509b426808954fd53e1c157d32b78ac629452a349892a1429c08a42390a55f3d3f207f57cb31f8d4d5f1cf865f0d3ce)) (q (ReplayFast.packedGroup 6 0x6e693126ef935a66784d24c7525f401925d171cdaa660900635f84aa057964e297867a5aa819214b84c217193124ba935b4c785f65818e294bacdaa660900635f815e12a9902599925f4d580064ae937e2fc999e4b692f203382961d783e60c19b7e385452329492ea1f2925e2c6953600285220b3977653b832a2f28ba62e895fa4e493e64b0935957ec4e26ba950207752c317992c2150849e4c453e74e588133609355148c812148864a1798d7e1f28b1a54d92ea497800a36a82ce0ca8bca2e98ba202d81de61a93594e3d2424738a314d6d38a4e4938e096937e4ac93564b2935a4b948134e4925e4ba8b0a204535b26a840665a48131f28b1a00282ce0ca8ba22f28daa35f95364b39aea02d8d5a3578d5635484de20493124b0938a4d6825a4e3d37e663999e4e58e1e4019387397874658b535b4e288124c492c205f828e29f8c4e32688aa268898e1b590221aa89064d592e64b292f24e7840632c95f94b0c62617d92c1204c8120a3933322b932305e859d204c8a2263858e1b5881215452eb1f2925e19e8b064ba8a512c1c67a14f93162c19bb6002531763896a94bad6aa4b3c00a0288d5e14b52bf12588a2167525f1f2937e2c48006497987666292be4e1938e4d692ce54d80c6089825601582624ba85424cc840631585e619286624c89316066887205393e607e598b1f29bc61f28256015854214e864a1988a522c69bb2660999a2c6800613d93126c49bbe401998a36099a161dc7ca19e85420159bc5497c0061f2937e2c498766f085e6198925e4af93864e3935a4b3931654d80c6089825609892ea4cc8406315887205393e607f525f6f0852261d8b0a1f28a524979bc754d8b19497c05a01382620958daa6608b1a6f1999a35f8d524979bcb3138a7d6f1c7ca0b49b122e9978f1cb978e1ca5bc34e498762c28a5235f87ca2c68daa54d99820958056013805a3548a7e3138c9a4a5931266687ca2c695360988256401925e6ef998a6c45bbf00192b9662cb1a668999618992e6101814e662525f401937e2fa9996667998e1d18e5e3bc925e498920a34584064b958774e487ca2c6987654d804e593999a2c1587719e8d7e00187ca4df8b1a54d82560158262013852e083964e2c18daa6608bea6ef81e213d82c661d9b122e98006078916713d916624487260d087fe2635bbf136937e401998e6679bbb1d1915f397915e3bc53a35538d15221d26248d8e15171c67a4e8859222185c61545bb719e989a028853d64ed93a4715bb31f2953601580063088daa6c4854214e864a13d50a329490a22c65baf02185196eac4ce1cf85196e9c4ce1d685196e5ca522c69b962bb8c165be82c66a189820ca578735997856e8caee305832a0c787b60a381665448982088496726089663ee5b9f0908361428cc1e6bd408b48f853642880896e6c8ae4e855df05795dd6e5caee05782216e4d0626a25b8f2299b8b09b83896e1d0622c08d45635caf236798d5022c4c20225b830c19b7f61792416dec0820c05b770208a2d6dcc78a26358c71ec98c5599c64a5995b6f59281fd6dad05e30f9a5d669cc0e66950df0f781960c190de07b53ef4fb8305162c88615185896d9c8b62665b6324883bd6d7d0622ba8d45447d43a07c90ba498911e471851e00d8a3150ec02600a851e50e8a31685da1607f5b5b33182da65045bb00c802216e512348f91216d5d3ee6c85b53199815a083580f199980d58ad62a386587305898716d3d23e4288089532d4ca0e953c72f58cae4f1830545bd16e439508348f90816d2ccaa3445b4742080396d0d0263b15b3f14e80aa0c95b3b44f9b3758e81fd6ccc06607d5b2f00189ca59f5b2b07f94e22585b273698a416c8c30a2df82f56c7caee33181b234f8a760845a6b3319a696c6cbbe0b38a3a26f80096c5c15e059800a0b3831e0ca87be0a357df3c697dd6c4c2d21e983296c3cc0e6c2cade6b25af73679af56c1c17a0e25b0333190566975aff41597c96bec4a60a35af72b89ac95b8c8ee5b85af31e482620c9521b3ac94b5425d21a42583096bbc78e1cb59671ea99656bac4e202d50bf462918e48f921642f90e607e80726195ae723a9a556b8cda2194969e35a8e4d6b7d0e20c25adb31e96816b5c4aa35e5ad30a180616b3c2260185acb2928a4626f89f60025ac722d8c920e25ac32c082196afc2960c15abb39b8d7945dd28245d551331f95126adcb9e3515ab3146808628b5aaf0b184323375aab3108d396a9c19607e54333739431567c592567859d6a8ce7e58d5a9f33184420b79a2d6a6c91e3ed5a9701d85196a4c1fa6a3c0720c15a8b3688e4d676c35e6768f396a1ccc61108d496a0cab628b5a7f4648f3a4a4d1964a45a7b31e8dd229f5a773a68bc569ccc7a69bcdda29f5a4710a9a4549fd28249f8f3969acc7e10a8d3d33cceb22f1950233c5a5f35299ba35052134849a5e3dd5a674168e4d698ceaa39b8f0161fccc61109a460f0890661f5a5f48592a5696d11a) (ReplayFast.packedGroup 6 0x2ec95e23b953d74f58d11707c166706caf21a19481705cb1231496b22d291c24a38a322888f2e27a8ffa704d1ae4878d91703c7ce4178f11702c40e052861e636571b05e9719701c1666fc5c032bb95116ffcd164ff81ed6fecc221f1832157dcd1257d8e156fdc8ee6955bf32bc86825205bef28c984a5855beb4f38f79632d6b26325be7315814646590c607b5be306498d167bcbe65ac920667b5bdf31581464659bdb43181fd6f5c77e585553b11295395dbd76e6b25bd31ef95356f3cff63bc5bc70a3831d6f0c0fe0b384621ef83296efc2ce54c5bb73d78d223d95ba336b81362905b9b19d99c96e1d42a07f5b832be949628e5b670438dbd6d1c08e02585d56cec3de07e5ab72bd9a1969ec682368904a3935a533038afa52589f628e5a3f05888ba16759eb4028ef141ed07a44d8579675dab6353597f3678afe28f58fb106862a07f57135348a35140c23a5ac927242d90da07f85020c2529b1de862e10598f949dd4d2290527347891d9498d7420c24dbf5348dbe290525340f8f1548fc45e475522b308934e4e787d25c452170b183b547fcbe6385924255391ce65f8d15479cc160b48329477c9163308eb63ee517b61791ce0c08b4228c50af45e90ad434d17a43451ab47f91a9469d22a46951b748a91b5468d25246850cb49490c946cd25246c519f49d919d43bd27243b50ab49c90a9465d1964774b4b4858b49422d21642251e348f9b45424d262424507b4989079426d29a4264b4b4788b49477d1e62d251db4778b49424d1da2d2403b4248039422d08a00e507b41e8039486c796486599b1199ba133cc7a233c50df0a590dd4f1c29e4f154032ad9401443c29644356fb29396f9471cbfa47159973aa9a3d5edcae65ed55d70fc95d5570cada570556b0fc95694fed00e4fe548718a9485544c4565444a6b0408a6954cc12a54c578304097814e9c5ee4e954eb10d94e94afc6624af598b11a9b85599c79a599458b18f8589651caea69e59230b399d5343c44634358e31ed9a51625c2d267a587710c9945613c43a625579f070979d591c656591550b3679509501c10a50156a303f96a15a4c0fe5a45653045965152dc7c252d54a31ee94a1524c9b6524548f271948d56ec0062728a0a29051c7397877647195ba3bc56bb0b392cd59ad53630792ce0168bbe28e5607613830957ec91a0ec52cf30783294a8d2a234546eb36b937e002977626e938a2c692ce27d950a28f8a422b98bca2e98c1e53495fa4b693964e492c240192b24ce92ca4c7823a03584121ba8e214b3cbaa2ef8a414a0d05a3c551d71488a51420c03a4209265173d5a63cc452314885ce368800a19f91d64e587ce416977615099722678e0a35c8faa3c151d74df85ce14893564e292ce4b68be63728da219f92b226a823a03996061cd879a1ec933a0a2932e397962e59d8e4e4b28a62104830a436928247591c63158c524b99ac64e6562f3f09036413939e4e68ea23148f2e589d5a63b956074ac800a4398b065dd85424c493164c784824b285f210490c14f0cdca2bc956264852cf4df8da20028b1a19f87ca4398b065dd953615093124c5822612092b24c792ca26a85f2037924705291cb00e907a5ae856d471ce5e08f8b49173ca52148867e36898c60018dca27584aa14d854235e87ca1e687ce3a584f64138e4e38f99761739b660a145231488a51455d93a28c50e7198849e15045231489391430c14a221db3a15b481328c9006171c886471452317185224df8b1a002938a4b68bee20492ce35f93e61f392b24b29776035823a104931e4b086ee38892421ba921666790c21388eb2615986a4bc46ef3f08fe23fe939e47293991bad242491921646590e6455830a0be86ee1ba85ad4b3d37e4d5938a2fb92ce1f393964ac92ca40180d626a938f4e38e154b3d37e4d5938a2fb92b24b280d626a8a32471926248d8e163878fc23f885e6183939e267891e4c751cb3aa8e6e3c14b0714b8d5e14f48134d5938a19e96aa171852200281b24b688121cd87b21f3828a2c181665308a5a5934b074df8be64ac92f24e592e608a80e60f9900631593c20c2481319e96aa4b38b05171ca52148939217180066669356472879a1ec87ce660900636092ba4df999e663881266551cb12a80064728d7e150853a4b692ca4ae85e619284c203384124c7954b066935b58981f9472c00647292b9497c8b63249549472c4aa2c6800666591ca150853a192866213084f64c4925e3f090063fe99823ac8f064bace6e4e6525f4d6819a4c751cb03184aa36a8d526609006472925e4c486264b6931e104819a60a8e29497c66205d959d472d006031937e2f9864a599999e204998e472931218992da38a84121d782a26e051cb05d92bd204c0c62f98e5e1d18ef2499923e4728a3259a84124b645c7057867a00184aa66685c615085361e687ce13d9982640881249745c7057964e12a9976297867a5aa819235f8daa6609006171879a1ec82864979902))) (q (q (ReplayFast.packedGroup 6 0x4b9848271f43830028b1a4e292b21419d324d59d2e0e0937e26a8be62c682ce4b2934e03784d64e59d3a462920e3458d122cd8c5632992e674d87361df876a1d49306663999e0418652138995574dc5e66fb895e36388ce4c183c219492f2575931d135d37e2f98dca3838b1a3088d9a1358d163138c5631492e64e68f7339b903e3d68f6a3c0889e3aa8f250e0d37e1419d364e58b1a0029d324d589aa2f992ca4d380de74e918a48392663458d123138b363158c524b9939a0e087361df876a4c1998e0418da212985410e0cca62c6800a74c93560b38dca3bc8ee635f8d8e4c1810672a8962257883a2338f720f0939e4068e4e29883823d89d3f3c6834572ac00a181861e4c79caa4c45d3b2c682ce579987a28c8a2236389e24c181066ba80b666784c2137931e1819c7174dcd9a4df8b1a308800a74c93562f982ce3728e0e4b2934e1358d163138c5631492e64e68e6e40f8e4e39d8f163da8a561f588c616ac4be35e44d7037937e2c48b1a3088eca26a8be6000920e553942a601987a4638a3228889ea46e91ae41b90ae4878d9218a98fa07e802605192e606b87361d88322096998d06bc95e14285aa06b88de1355d2f4ac937e2c6800a74c935626a938a2f982ce3729d2e4e58c221f48d9a41683223c582263949d166325d3327d810a5425d2f4df8bea28389aa475930636380ea28c93be61e920a4998d162cd8c563148ef21dc9d2b6639cb337292e64e6904e72c4507372937e0028b1a4b68bee08e850617997127049396749935627d89ba5428ae2367940a02e92fe0c290e243a942a50d8d163138a7e05081fe4b25d27039937e26a823a4b2934e62e87827028d8e4c4866a4c15713179937e08e8bee19c867e4c497124e593060388786122830a43890ea50d8d162cc92ca05291e15c4cdca0028b1a366905a5c4937e2fb80e6749920e7458d15749d42a425d2ca05281fd141d37e4b6823a2fb8dca0028b1a4259c124e59d224d589f626e950a2b88d9e50280ba4bf830a43890ea50a94365a68d163138b322cd8a7e3bc814247892ca4c1850607f52ff1e087864bf5d234df8bee3b58c5631480e64df89aa08e92ca4d392e64e698ba1e08d8e70293064c4817a12788c61675c130028b1a36697123b2937e08e8bee38380022c489aa03992fa3458c4e3158c524df823a37292ca4d392e64e68e6e40f8f6a39d88c666393121d99c094bed20e482987a5d08a32288830a4d389ea1de9c11425d37e4b6823a2fb8dca0028b1a4258a6e2989a664e59d1e4d589f65428d9e5028a3602e80920258e4e3908ba6413903638292fa0c290ea50d8d163149399747cdca69993963b58c5631492e64e6904e72b9d1b3558e4d699cd9a69950974df92da08e8bee372800a2c690964d589f626e950a2b88d9e02e809202599e229f8e4228d8e4e31394d22e990363459396382920a5d0830a4bec7361e1875e5bf92f9425d37e4b6823a372800a2c689aa03990964e58ed63158c524b9939a6b1904e72c82893b5c9aa08e8bee3458ed663250972fb8dca366905a65c909673b9d173158c52497d2e6497939973bcbee34598ca4828e525d082fa0c292f20a6873673b9339425c2da3378e0a24699422678ca61cd90963445d130b18cdd743c12e0845d0b3c09d073aa8e09733c12a1a08c221f59cce1508bc235c9cf9740c4a63a29cff3718d7973ec7d63c3525339b92516ccdb3207f5cf71499a8973cc49e4a55cef3ac8f05556d55a0c25ceb4448519739c9ba2b99405738c0fa117956156acbea56a5cdf1149c3949dc9f626e949636992755a9c0fe36a84a65a95cdb12796a172bc8b672b5a2705a9a25735cb3e28a5cd31a08da203e82ce73182160c580a265b5ccf36686821f585426be8325732d85e0c25cc736880fe1a096763908216730c0a606d8e0a3e58f8a2f153c31a18dca36880fe59d8e4240d8e0a4f089865dd5cbf27d949654255ab2cc8b3e56a5cbb3aa8f0172dc6866995cb322a8e8a72bcc923da5cab127969d729c43247557134d589f626e8ae25c45ca31299a1d727c8b63da5c9b3c19c972e98f15724ceaa2ec99423825c8f3039ab5722c6861148219721c2327199c35720c0fe60651972d2928e3cb510746591060d85a5b41c9a5971fc1464785c7b11a905e3535c7771982fd71cc8da16b5917111991571bcf7a4aad2aa43a5c6b3639bd551ed47a1474cff5a6919633f8ef1719d6b24365c632fe9c35717c16a5205bc70b3846203e832a0b3846203e87c66f15c5b31f9719588c5b658881e9703d4d670354c723a94c5707c4527075c5703a938d714c0e20c25c4f2388f7962ec0e61e098b93b5c0e63b55c4b3c08f0a35f873662e4ed7483920a61e974228c8ed60c25c4761e8a3147ad20e482987a5d08a320c28d7e362873647a93916c7c43e6c75c4306c84220845c3f0b380fa57657af07297ad475c1064755c3b03f91d570dc2320c25c3358885b570bd00a4e45c2b3619c274018e15708ce9a) (ReplayFast.packedGroup 6 0x1489d1e4c18a627048c523b58d1663293963948d9a41691ea73b9c9265c41af4e292b206b937e00292fa4b680fa2c69cbe4d58be626a8d062bc934e2d299ee4e598ce085821217986821978676111842e4c1931e4c492e64bc877e122824605495d646080ea41c58cf4df8142059816a4b99312315824621998cd67bd37e2c492fa4b68d062d2934e00280fa2c682ce72f93562f989aa0798dca0008d9a2278d164839206579987a5f597de179865e4c781a61a08a2242bc0ea4c141a727889ea02d91ba13090ae16c85ae23981a55f7caf2393821640f81664e692e65abc86e3ce54232c68c22089824e0c987c666352fb4df8b1a0029cbe4d580e608e8bee26a8d062bc8dca4d392fa3f0900e4008fea4e5939a4e78d9a39b8eaa59d8e4e3c19306179865e19d87364c793120c2848a43891e244e81524e9856a4b9934220e97dd4becd064d3937e08e8bee2c6800a72f935626a8af239d98ba3b58d8e31593064b980fe1a096ad39dd34e4df8bee2c6800a72f9356383939639d889e3454e7708e80022c489aa03992f9227cd9a4df8af23728c4e3158c524b9939a39b903e3da96763938e7622788c64c1865e66393424c4931e12388d25084d072bc8dca0029c1e1a193c269993064e583964b683824b9439703e845e08743834df82463158bea37280e21e1830a43a94363458fc23938d9e4d589aa67b41af4e281ae0e083962d2cfc22c6934e40390023fa93964e6939e3088d9a69843974ac937e2c6800a0e09d324d589aa4e28be606b8fc24b280de3b493963fc8fda4e6939e4259c6a705843211292f24b98c560518b4a35f8a3247093be4f890ba482835607b83963414b4b0518c5637299723938df22d2931e394819e6f95c172c691d64c18d8e28c9d124ef92f242e921e4c78df2247899a176888e22c854d487c19e17f81f9425d37e091824e74a4ed32508fc230887d236696ea48a8fce4e6438306b938a4ac92da425935670c921e0a2d37e4b690964d580e626a823a2fb8fc237292ca71a83824e58ff23f6939a4e78ed231592e672c842622d9cae0a29d1a2968a623d89d3e0e14ed34df99ee0c28ed23b69bdf71191d967bd0e2436987a5ac8ece28c43833f08dca4df8d9a69999727458d9a4df80e626a823a3f08dca0e0939a4978e6e0518b490e0ceca039937e26a823a2fb8fc22c680023f3939e3aa8df20e0931e47696b267b9c1617f942a4369bde07e82fa4b9839e10992f1425d37e08e8bee3f08dca0028b1a27d89ba5428ae2367940a28d80ba393930653485e64e5900e1e1830a438942a4259c4b4c486724d35c3311f921f4df8b124b680e626a8a0e08e8bee3f08e0e0028b1a00092ca4d3900e4008fea4e5939a4e78d9a39b8eaa7128f062e88baa1cd830a438942a601987a28c8a2227a91ae4878d9213e862a63e813e00980b613085096b7d3961e193053b4c7363f08b1a3948ed24e58d9a726447f4df92da03989aa08e8fc237292ca71a847e3158c524b9939a72b9c123558a62393447f4df92da03989aa08e8bee3f0847e4e58ff270c8d7e3688a324c1987a1e19add70cd37e4b6823a26a80e671a8dca70c8e4d71ac5e619c867e4c49306122924570cd39a4df92da03989aa08e8dca2989c124b981462d28e523a29c861dd998d704d39a0d29ac672c828911fd37e03989aa08e8fc23728d9a11f939a4978e6e0518b4a69985e619c867e07f93124c190b61229bcb51a856d2d2ca562968d7a3da848220e850347890fe0d8447f3668eca4df80e626a823a2fb8fc22c680023f3939e3aa83825ac8b4a70590da4a385020c28f3e1cd883a268814a19c93110e0ce523988f061ee998d06bcdca0028b1a4e292b20e0847e74c935629b844a1078dca4df8b1a0029d324d58a6e26a8be638392ca4d392f203781ae3138b36314939a3dc939674e920e4998d1232c939e40699564c78df26f299721949c6a4c15bcb35f8da26f59305655c60606788e641bdc3207e4f733088d9a3dc41af4df8b1203789aa2f9800a2c68002345920e553942a601987a74e918e28c8a224e58d7e27a8c2246e91ae41b90ae4878d9218a98fa07e802200998ca06b8e521cd874a3c38eb26674a6f4df89aa2f992ca4b980de31582460518d16632920e4818e5250a987a47893e207f8a3212083621798d7e35e883a1558a6e167931111fcdca4e292b24b68506704847e4e597124d589ba2b8937e08e8bee4b2934e03587820c29c0a43a931250d817a6f28d155c4d37e70493962fb8dca7499d2158bcc5239598c9141d37e4b697122fb8dca0028b1a4b285064d589f626e950a2b88d9e5028a3602480966998e4e4c18ba64e5904e26189721e1939a1cb8e5658b999d141d37e4b680d608e8bee3728b1a14193963b58c4e3158c524b9939a72c842641388b672b998e0a292f23d88d561dd8e4e0c28a6243a838650d83463448f1a32c939d141cdca366905a6998a5674589aa035823a2fb8d166329cee4838e521098d7a)) (q (ReplayFast.packedGroup 6 0x137969e14f80b612987362eb8bba663838239794bd00ecaae0a284d62d2937e0028b1a0b3934e72f935626a8be600e85e61a0865e19d93064c793121228ece22793961df8d8e147912a6018cfe2cd911d227d37e0028b1a72f93562f984d64d38b4a00e85e61a09306197931e19d93123b3848a26a8dca3088d9a2278fa644e91e215a815221a92e64e68c923dc4fa74a291da3948ed64e6903e7428e393b5c86a3ce4ecf12280fa4df8b1a0b38b3a008942215b939644e877e447403b1358b4a4df800a03e8b1a0b3934e72f935626a8be6372803a4e58ece4c1877e3638ed64b98c560918e764e68fa64c785fa41b8d5e4479806147848a12393124ea998d447d18a483895e5758d0a23392f2329842e06c83c141bce4e390901a3824fa700281b660682164c4814212286124724ed711197893b3c0fa4df8dca3689a8a3908cba4b98c560918e764e68a6e40691da3828e5e5a784a66634e7739581ca341d0924a14cbb1119c0500ec4d62d2937e00280fa2c682ce4d39cbe4d589aa3728c223669422227803a3938e424c190267308e0a5f78216606928a050931212291e1234d2b24df938a06b8aae0a284d64d38b1a0029cbe4d58be637292da08e80e62348fc240390023fa93964e6939e3668e6e3aa8e4e59d8f06179865e19d93061cd931e4c4830a12290e244e856a4e9883a67c9341234d37e2c6800a4ac938a06b828a72f93564b680e608e8aae135934e2f988d2179868219786764c1931e4c4877a122830a4389742601913a461851e142856a2578d8e13084c621688ce4e5999e66382e23ac87961cb48d34df8b1a00292b24e281ae0a29cbe4d592da039823a2ab84d64d389aa2f98dca234939631287820c290e243690ea61e97d650d969a072939a29b93063639bd628a94762cd89e23a68d0a3298bc602782da02497666204a6f03f8da259d8e424068e0a06d969e085848205091e1234d37e2c6800a72f9356039823a135934e26a8be63728d9a2278e4e40f939a00e93061de830a43697425f596b24618f3a398991e20e998e689931100ece42393902638281b603f84de14d82165f78482050929200e44d74df8b1a0029cbe4d589aa2f99c1e1a193c24b99306315824603a847e4b680fa1179ce25df9c1a4c7931205085ea12291c911fd37e0918dca69993961e1830a72190e23948e5e395998e4e694164138a763938d5e4a593121228152478428b2ab8dca4df800a2c692ca2ad935627d89ba5428d9e5029d3228d80ba023809202593064b68bca5348b9e2e9823a4e587860c290e2436974244e97d6461828a4d3862a403895e07288ce4e683820e39312191931e23a88d24e793424068f1a3ec438f052848a15b43832338e4e390901a4e78e0a23b88d623885d24bc934266783c620787310a2d37e372828a3938fc241381ca4e6428b179867271a931200a81df00d856d072cc523958f2d06bd2b24df938a00281ae02380a6542935607281b607781b22bc89aa2f981923728b1a4bc931e4d388e60a28b4a63383826fc94824c185e603a85b6454954e4738d1628c889e36393950e0caf21119cd24b9930631585fa34585b6579920d0a2c1ae4df800a07281b24bc92b24e2808e029950a4d581b6077934e4c788e62bc8be60648dca2c692da08e80e60a28fc240390023fa93964e6939e3668e6e3aa8e4e3c185e61cd85b658f83090a2d2b24df92da08e938a00281ae02380a6542935607281de4d38af226a8be60278dca2c68e766338eca62e8c4a3639cc64c141df2bc937e26a8be6372800a1a193c269993064e580ea3638a324ef987a482937e3728af21a19a664e5800a4f0930670792e631582460e08d1647692da3fc8e52397845e4e6998e7068a7650541cb4ac937e2c4800a06b80a6023950a4d589aa4e28be6027819237280024b280de0a2934e11f92da2d28a6e13593963418ece072939e58b939a4068ed665c85e607e90ba43193be50d8a2228c8d1227a8d8e46c930647d865232e838e0774ed70378d7e368930618a877e44741cb06485224bc81ca4c7860623a906d3b3c1923b38f6e37c931e181995607e90ba43193be50d8a2234489ea32e91b647e4ecf4e78e0a14881ca4bc4d072ce80226ff44d74df92ca2f98dca2c68c2236684d610781de4bc85224e78eaa40999c63c48bc619487361eb8ca64c1999e2379905148ccb223b93d511fd34e4b280de4df8be63728b1a08e97123f0900e4008fea4e5939a4e78d9a39b8eaa3c187360c290e250a81fa1798606671931d0a2d37e4ac800a06b80a6023950a4d592ca03789aa4e28be60648b1a0a2847e3f08ed24e58ff23f6939a425939e71a85064b981466f981ee3b393f1141cdca11288b63249cae3d8899a3558fa665c447f00281ae029808e5429356372938a4ac9d2e1128a6d0a2c00a06b80a6023950a4d5938a4ac85060a2847d141d2b24df800a06b80a6023950a4d589aa4b280de4b6823a71a938a2f9809e3728b1a1418a6e) (ReplayFast.packedGroup 6 0x67551db1f28dae43951d71278d79472c6863678afe08780a606d978665f51b712999c1424d0924a18f4146ccdc235e403b00e935d457c1ca14751071f5853942bc7d666b50970ca8326112828d3dcc7ca19f84d533cd96613d46ef3088d9a699905a684865a7418e391bacc225a141cb5609129069cdda39b904672b403b00e93920028b1a4e292b207292da1ba934e1bb939633c80ba069935627d8c1e739976e4b28dae0369305069c0ba4df8bea4048b122c682ce0008ab236080de03a8e164b29306490923648b954e4739546450801e3dc83ca10283f24b992f205981b264096aa4c785e60694f734df8bea4048d1657b8c561cd876a4b999166634cf34df86ee4e590120028b1a33c935673992ca1068f7133ccbea2ac8e751bbd0124df800a2c682ce3088cf24d58ab22f986ee02e80de03a92ca4c187d636a832a42583ca42b46ef4df8b1a0028cf24d589aa2f98ab230890120b3938e35f8d8a4c181061f5832a0c983ca1bb92ca42590af1118e224b9924231593a11bbc3ca2ac937e26a90122f9938e36293060418b1a0b38636388924257c963a473918a07f81fa288814606489e24b99aea107825a66792f2663873a55a46eb4df800a2c681ca4b682ce4ac803a4e4938a1ba92ca03e9ce657693564e58ab22f9900648f90ae39d46eb1ba83ca4df81ca4b692b200e9392002938a2af84064b986ee4e58bea40191064d5911f0378e75441cb1a0b389f60428c1e4b3976e638873635f915e6634e7726a8d824e346ef4df938a00e93922af86ea0f2800a2c681ca4b682ce4ac8cf253b935647580ba2f989aa33f93051bad37e0028b1a07292da0b392b200e93924e286ea03e95da4e59ce64d58ab21bb923e42b46ef2ac8e751bac1ca4b692b200e93924e292ca2af86ee4e58f7202e80de03693564c187ca1ba4f734018abe4df800a2c682ce39d935627d810a307976e35f8dae3859306490923618c963a4fa81fe07e802606498d214446ef4b281ca4b6800a2c692b233c935603786ed33ccc2227d89ba0429b251bbd37e07292da1f4938a00e93924b28abe4ac800a2c68a0e2f989aa33f93060419ca636a97764bc86ee4b0931e388964a61541cb00e93920028b1a4e281ca0f2841210583e60ff92ca4d392f24b982da06c8cde059939e3f88cf22b998fd33cd37e4e28bee00e939200292b24d58ab226a80e64e39c3a3629305072d2b24df823a00e93920028b1a4e281ca4d38cf24b28f7233c92ca404937e08e8bee0028b1a49d93562ac80e647f8d7e36293064258e22490985e0c287361d9874e66396a66675097002860a188931e736931133cd0124df823a2fb8abe0358636388924258e985e55381fe0c28d16050814a1cd87821d9877a3138c524c4939666393064e68de212788be167859a39f86d63d9863a208c82215441cb4ac937e08e803a4e4800a2c6938a07292ca33c8f734e58f7203980e24d5930627d89ba2b98dae5024f73401937e2fb800a2c68f722ab8ab24d589f626e949628f8d7e36b93061e1830a43895f23e9ce1a180861a4c7981a4c44f73401937e2fb800a2c68e764d589f626e8ae65258a3e35f8dae3858f724c14cf307292ca00e93920028b1a4e292b249d93562ac80e607292ca4ac937e08e938a2fb803a4e48b1a26a8cf24c18d8a4e38a323fe93be61e939a48d90e23768e1e0c285e618687364c486ee05a88b2357859d33cd2b24df89aa28381ca4b2823a4e28bee00e93920028b1a03f9cde19e87ce36a92e613586ee4398c561209312345815251841cb4ac937e08e938a2fb803a4e48abe0358cf24e581ca4c19c2a3dcc7863dbdcca49041cb4df938a00e93924ac8abe0358cf24e58e764d589ba2c6800a27d900608e8bee36b810e50286ea29887360c290e243695f25f58e2207285e6189939a73c931139dd00636091fd33cd2b2035937e4e2803a4e48abe08e8bee0028b1a39d935627d89ba36994d25db9b6628d809202593062978cf218c999e1d5830a438942a57c8ecf07f8e223f08ffa051925d39dc0d62af937e08e8bee26a8cfe4c187ce36a85061bb85e61988e224c492420529b3533fcd8a18c8b4b28c88d35468e1d141c00a1f38daa135848212793121899245135c542025853100ec03a0f2800a4e284d64b28af214192da03e88d24d3840a0fc92e65d792f1234caf270786860e592e606c83da4bc450710583fe4d39c1e4b944d74df92b200e83ca372800a2c6938a10483ee101841a4b692f24b9934e74c93562ad8be626a80de729930613593963638a3247097d6227939a42588b6324904e71a8f6226685062418f25227cff207244d74df8b1a0029d324d580de26a82ce4d38c22366905a48a87d268483223db8bb2089994271a8e0a65c4383395886e441428b4eb851906bc4220d083c500ed2b24df8b1a002938a06b828a72f935626a8be62ab8dca135934e23482ce03e8b4a00e80ea00680164c186823688cba73392e64e58c5639d939a41b81b6)))) (q (q (q (ReplayFast.packedGroup 6 0x135447f20d83ca4b292b24df92da08e800a00e847e4d38a564c1877a18a9786694800a00e999a372937e4b692ca4ac883629593065e1847e4d3862a1de83ca08e800a00e89aa2fd9c5243890da5d0942a601913a61e91860e39312346939664582da2ea8bb60b892f211b999e5f98c7e5784d1b53599ca36690561918e3a3828cc23aa8d3a3c08c4e39496b1295c47e4d3937e4ac83ca4b2800a00e99a64c893562fd8d2a4e48aba29598fe4df823a5358d2e4388d1934bd42a57c81fe38881463f08fe64b9939e31f9681295d37e00e800a669935634a93922ae8bf64ac89aa0f2823a2958a5e34b8d365db8daa659999e1d3830a70290e24c495f21278e2235e8ffe4ba4d2b4df803a00299a64d58bf64ac89aa0f2823a3728aea14193961e0830a43890ea5d0913a5a691865608fc234c8d2a412903225789624e6939e23388e239588626679c2266382e21389aed560c03a2ba8dca4ac93f24c4814a15c883a216886a663939a3a29905141d37e3688aea53599ca415865238e9966382999e3308eaa1d38d3a3c0830a3138e52719447f4df92b20f292ca08e800a00e845a4b985064c19786560847e4e497de4d589f630389ba28d8a6635f8d5635493962fe878671490e260195f21478e1a1238fc23fb998e4e688aa641cc7a3da447f4b292b25e1800a00e999a00e906237292e64df823a26a847e71a8c4e3178e4e4e68d5635699463da88b205f55834df92b25e1803a179861618c93124e48de24188e4e3678d564d5847e3138c5e518d39a508c8b23da45074ac81464df823a002803a669935626a8bf61418e764e48aba65a81fe35f93e642e94d6417987e5d09246667830a1d0998d39dcaea51845074df803a00299a64d58bf64ac89aa08e85e650894624e486261838aba14193124c793964f98e7628c8fc23f58fee61e939e4e690e224788b20c287362644a675358da628d48374b2937e4b69582299840e4ac823a002803a20d93061de97866419a534e497de4d589f630389ba28d8d7e36993962fe900a689dc5267bdb7e38659074df92da4b292b25608a6620d93065e1877a103823a002803a4e893962fe9c52438974250a980661e91866419916666d35627d8c0e26e9ab5645ca0e26a8d8e04f8a2a521851a278802613081ea06480b5641c2da2ea8bb60b892f2352999e3f097e54e8d4d66c090564bc99d66978c7a3298cc24e6939e3f49bf520dd37e4ac840e08e800a00e99a64d58bf620d93922ae93a263fd3964028e754e8d4d636a97663f08e22490985e346c30a1d9874e663921a66748371038d1a4df803a00299a64d58bf64ac823a37293a24e587820c290e25d0913a46198fe3f0904a40c8962257939a3c7939e20e884621b886223a88e221a88ee4d092e6663931e66793124bc833e1a7854620d58ff4ac803a4fc99d64c48c7e0528572634c8664b953a336893a1346d37e00e800a66993562fd92b226a823a2ab8aea5db93925358daa5d98fc23468e22490985e473830a0be8a221d38292278999e633ceb22f157675359a5e6598ca63318cc266792f24e7874e2378fe66954a674b69766299930561fd4d641787a23ac98573c4956b3558f09299d2b24df823a002803a4d3978629993925f7935627d8c0e26e8a3655d8d7e369808e024939661f8bfa1e192f20f7830a43895f23868fc23fb956a67557df26a8bf65e2caba33f4a674ac9786002803a41891ea67592e63138a6611f935627d9c8d11fc3f64df823a26a8bf671a847d5e1d2b200e937e2ab8aea2b793924d589aa2fd8cfd5d9d2b24df92da08e800a00e99a64d58bf65d9546319f94615d9d2b24df803a00299a64d589aa4d397625db97864e48aba5d9578700e8dca71a9b915dbd35600e8aae2ba93925d9d3e62d25763535905e1f38daa697975f2ec8f11560d2ca4b695824c8862a4c153234df803a00299a64d58bf64ac89aa179823a4b2840e18786364c49392378849e2ba8da26729a8a13593963f0904a1cd939a0c28e5643697d65ac8f32317883a4c892e5560d2da560930617992b200e937e4b2934e18586324c493923788aea41891ea67299d639392e64e58c4e36783f62fe847e26a9355560d2b24df92da08e800a00e99a64d58bf656057133178361560d2b24df803a00299a64d589aa17992ca4d3958250894624e48aba14193e64e5938e3f08fd65a1da5e330939d508d37e4ac803a00299a64d589aa1798aea50893921419395560d37e4ac803a00299a64d585e63048b9e4e5942251893922ae8e763f08fee351956b31e9399518cdca6e454234df92b200e800a66993561798aae2ba8a624e4862639d93123fb9cf24e6540737785994fccdca19a9a894f5ccc60ed53ab58e81f94e9cb4228a53a353590566729a5e4bece3a1948cc238252c35d09546556527719f9a892becafa74352471ee976148fc2ce03e999948ac9ba2b7940547fc10653f51fb26e9a5147dd0622ba846a6758a7670651eb4188aea31f845a) (ReplayFast.packedGroup 6 0x1cd90824d391d22bb9bc65ff87c654497e2667998e3f088de123851e4fa918625488624e65077190937e002838203e803a30582ce0ca87360c782264ac90824d38d2a4e48a5247e93562bb9bbe6c59bc24e593e6520998e2fc900a1998e5e4c48ef2124895b21698a9190d37e4ac90824d391d234a9392294803a0e0800a47e93562bb92da2fd895a4c18d8a1de90763048baa2e7939640295820f883fa4bc92e606c8c7e0f088ce19083b64c4833e122851e4fa918625488424d04643378816a520864261c8a7e0cf8d76154859a20e88ba254998e4618e5e5b155833628bf608e9a25465d5f2386507729490760f883fa46550771de8d8a2fd823a71490e257c8e1a3f08fe65a1495b4df8a5200e838200291fa4d58bf64ac823a420934e47489aa2bb895a0508a76059816a67592e64c48fc20fe886641d93961e098a20c250772948aee6758fc24df984608e94d66c78d3e4bc8bb252d998e1d9849241d9072460495b4df83826118a5200e800a47e93562fd92b208e90824d391d234a93922bb948208486661938192029809e06c93124bc83e2256939640287820c29742461895e239931d256d2f20f88daa6658a524c792f24e797662398fe641085b64e6914221a917e25651f75838e19474cd2a4e4803a0e08a522bb800a1798622520816a4c450834df8d2a4e492b2294803a0e0800a47e935626a8aee48f977a4b6931208e8bf646b91d24c198465d8867a4c5964e4e593e62c1814229d87361ec99d66638fc239784924208ef1474d37e2fd823a26a8a522bb8d8a12291d24e58786696851e05498064b992665448fc24149681474c48a4df823a2948aee5359c7a61f8c7e66792e61d5815269651af294861a17d930661195624c74d2b294803a0e0800a47e93564ac8d2a02e80e603a92da4c18c166c59bf134ad37e4ac803a0e08a522bb8dca4e8939600291f64d391fa4d589aa34a92da30582ce03e831e0ca82261cd96b246b814205a9b164c493061228d8e69651af4df8b124ac803a0e08a5200291f64d38d2a4b696b203e8c160b3832a1cd91fa4d58aee37293a24e58bf238389aa079800233e9bf256093064498d8e4738ac328c8a2a2b091d246b89e95acc00a0e080fa00e8c162948aee179948205a9b164c486124c14d2b294937e00e838200291fa4d58aee37293a24e58bf247d934e4d7878234a83fa4b98166701951252093063f085e6363958244a969a5a0cef2395939934ad37e4ac803a0e08a522bb8dca4e8939600291f64d3878208e91fa4d58bf234a830a438974260191865608a76059816a67593123f098d225855834ac803a0e08a522bb8dca4e8939600291fa4d594826fc86764c19312363848a14753a3535905636699ca1bb922b38e865e3824d2b4df8a5200e838200291fa4d58bf64ac823a47d934e37289aa2bb85e667294824e5814205a87824c4830a18485ee4389306478984636884825a7931d2c8ceb624d8fb91bbccc240c8d4911fcc161f4905e1bb8d490e0c03a11f8c160028a524b282ce48a935634a93060e083ca1198436113934e4e88b224e453a300e8a522ba862a4ac80de4df89aa4bc92e609181464e893961df8bf2560939a31e904a34e8ca6330939e3f79bf54e8d2b2051937e091803a2948aea372862a4158d9a67293a243f95e24e68c7a39b8d3a2ec8f01578c86e5c453a34ac942a44e81ea0e3819e4c491eb191931d0e0d37e4ac8a5234a930600e800a48a935603789aa0b383824e491ea2c8934d3d6c25a6fe4b232ae8d8a18c92b2037937e26a8a5200e8cfe3878b2a2c88bf249092324e591ce51a97d6289838e27893126658de24e78fe63cb939a31e8e6e4108f5a3da889a3c951eb2ae91ea4e58bf233f51eb30587d24179a5e1bbcbb261543832948c162ba86ee4d383820fa8402465d2f269a92e50e0d37e294935e18a89aa4e6919647a92e64e582460518c5e2fc83814d7caea31e904a67551eb2ba90564e88d9a35287365d751972ba8c7e6bf97ca34f93963f090323298cc61df939e6fd92f11bbca522ba8dca4df89aa53e91ea41886ee67593963138c7a2fc8d2f4b9939e4e682463f18e564654d2b4ac8a524df803a002922a4d580de26a8d2a0f2846610d844e4d38d2e4e48aba18d81064bc92e6091814665581fe4c790b643184de41c957e1208e1e35f91064f94d2f4df92b200e8d2a119934e11384360f2800a0418a5248a935603789aa0b38c163688d2e4e58bf24ac803a4df92f24b98246051935e412939a560cc5e0e0535f3689caa00e8aea6b895824c7913e067932358e81e934bc7d641583263c58e7e0a34d2b4df800a04192b2294803a48a935603789aa0b38c161ba831e47f832a6c493961cd87be667998e0a38e5e31f934e34b93922ba8d2a34f83ea33192f134bd37e4d58bf22ae93e64028a326128ef134ac03a2948c7e2ba97ca34f90323298da272a97c64e7447f11f92b24b280d64b6447f11f935d295cbfa1e1830920dc49e)) (q (ReplayFast.packedGroup 6 0x4c7842648792f1518d35637280da2bd8b562d38bca5ac85e618585fe4c4931e69893963639a6a4b68c2e4e28ab656b8fc23fc946156bd44e0078b822e395ad69acaf65ac93962d58b4e2d48bca2c582f23118aea418971a39192e637c822a4e7830a3a790ea5a68eee3f19461698caf62d58b4e2d48bca5ac94d630e905a3669a66671938a4b68d7a2ab939e12c8caa4cb82360c290ea50d8d123f39461694d80661e851e00d8a29685c0d644890e2685598f50e99166f6590703581fe4fb90ba2e497424ef830a00c8a215f3c0d6634802200a830a43890ea61e94366638a215e9c6161474d972bd96b24b2800a2f28d9630d8c2e30e93964e293562ad80de221939240193e65e9488704187ca3688f7266b977612093124c7814a17c88855e9ce16490954e4738d122e0801d513d3be61e920a49997a5365caf65ac92da2d58b522f280d65f38c265348dae4e58d964e4938a401919e488c14a051931241d92e5467cabe63499a61899a5235e4d972bd96b2534939636b99e228384fa0028b4e2d48bca2c78e0e2b8867e50280b254185361e687b21208d6a4c9932e49d8a7e43890ea08d8fc205091e25a689ae4679222365944e4ce57cf5ac92da0358bca641939269894d64e593e64d58aba69a97ce4c45a6b2bd8b562d38b5a2f28496378932e34b90e257c8e163f08fee51857cf05286265f35a632bd96b264193924b680d60028b562d38b522f28b163118b0a36a87ce4d5938a2ae9a26050814a29f9a533789311689d9a61358d7a1798dda6348ffa4e659a7120849e4c48626221598f2e08d11641caf62c5990639d8c45641c67e36892da00287ce135849e641814a4c4590739d99054c9cd2e0c182aa4c95907035867e2bd8da20028b562f28b1631187ce41699061358482372849e129998e08a830a667d0e244e932e666d31221c8575663d6b24b984264bc829e0c190e244e93124cb925e21d8575645d4365a697a5125c7b21259579641c7ce19f905a65c899e3c18faa3b1890e38258ff4018d114c8d32244958ef1b986e21e286a9634c1fe4fb90c62e297355f3d3ee2e497cd62ed8ee2dc58ab0b2832561cc1663228a7d5d6cde25d657f739c8f695fcc27e2da5747368974557ecaee06c998a4189c1a1a18cd229e96aa6208e460258e0a57e891a0d0899a20185d15f8d84662657df2bc8d9a3729cb55f2d04a3da51230369121091cd9a09157872308f695dbcec624483b226587221ff83415d9c2762da57632ba97f116ecd8e036878630285ba50e98d95d7cae236796a55c4c9b630d810a097844a5a0831e35580ae5bfcc360428a415accaf62c593815a9ca4a0268a355a1c9ce39e8c3a5a0cc8a0978b69584c8ae6c155831f48c3a544c25e11294eb0c880920cb53332318f694bdc40e1e08c0a16e830a62e90e200a9b8548fd6b639051bb30b8aea31b8b16113825e5f28d3e53a903233d50d330b844e097832d0aed1ba43482b947ec092228890e5bf89921778f8a3ae51d75498f75222c88a22d8f21474d4d641787ce420ce7a3c550773788662127933134bc2361dd830934acde24754d1b3c48b563c14af700e8b192b0c4e21e38539256c7ce584489b1e997f5190d05e4914507418867237383833678af6393403b00e8009091d0563c5403b4df85064e4838200e86421188a524b692b247e93562bb846a4d383ca25682464c1877a5608fc24028fe63ff93964e7939a5359ad9091c95a141939200e83822948aee190843e4bc846a4d398460919312378816a199849e5d4981a167859206480a215485362268d7e4e68ffe4bd4247256937e4ac838200e86421188a524b691fa4d58bf603989aa11592e6091846a4d383ca219815215c913e617908a70d84921cd874e1e0998e66796a64e5495b141939200e83822948aee190846a4d3862e188860a4c19312720931d141d37e0e0803a19084622c48a524b691fa4d58bf64ac80e626a84564b982462bb846a4d383ca079800233e8e0e372895a14193061de9c5243890da44e987a2b08d8e4e58d1a4c488660548571141d37e4b982462948aee1a09a8a141904a40c93964e68c5e34b495b4df86420f2838200e84622c48a524b692b211a934e2bb8dca17999ca4e5878247e935603984564b99c6243693e2438987a3838bf626a81e60008cfa25693122b0816a363930629bd846368849e08580a214d495b179824618481524c195e229b93991a3c6866b046430e092b200e937e0028a5247e8aee4d58d2a4e4864202e801a00580e603a92da4c18c160b3923e6ef9b166f0832a4d393964f9948266387362fc900a1998e5e4c4895a3bc46434df8d2a4e492b2294803a0e0800a47e935626a8aee420934e474864230582ce03e831e0ca9b1e08987364bc90764c18d8a544939640296824c4848a6968142520821206d868d5a0ca5205a981a08481924bdd31e23992f5544ca5200e838200291fa4d58d2a4e492b241d9306362864230580fa6c792f20b3832a) (ReplayFast.packedGroup 6 0x2c80ae4c1902e2da8d7a0ca80da18c8ec6089826a120897207f87224cb946642d869626b94ba1ad86c2469887a4928e653b3caf626d800a5ac8bd62f8938a3ea9395298caf600289b65d792b24e492ca2838b1e2c58a622ab8abe5a98d7e36b938a4c18da63548d5631b80da18c939629f8b6a05082263b392da0429712119826a28e92e63538d3e4cb80ae0298fc240e848e0ca8cf61479a5a25a912644a89ae0ec91025a691a20cc8ef247c83563968c613b3c2262bd92ca18c80da3b3830a48d90e2601851e123932e09d817e3868fc23fb9ae24e6508f24785dd3b3d7424234a632bd800a26d975e4e48a624b697124b981463b393964679306036863236181fe44890ba43f93ea147848200b848e4cb87b609a8e921b98b6a20e8c4e0d8519f2bd96b23b3939600297124b9814604289b65d793921f28dae47696a65bf8ade02c80ae4e2853a0ca900612084a610c932e4bc8cae344920e44e99993b3d6b22bd800a5c492e6051810a26d975e4e48b163698e7a1f496a65bf99063c58ade02b93063f0938a0ca80da18c843207f92f24318cae5cd4a632bd800a26d975e4e480d63b39396298943a4c14a632bd8ece4e5800a26d975e4e48dae5a98ade4e2922240180d65ac98d246785e62984ecf2bd80d600289b65d793923698e7a5a98a5a2978ade2da938a089830a43890ea50a95f250d97ce4c186323b35a173f08ffa49757cf4e28af639e8da600296b22c599e21f39b663c580b202b80a63f0902e2c18d12339898a25b8cae0f092f150ec6323619a1644890ba438908f4fa9a393eacade2ddcda65a94833365934e4b28af65ac92b24d588322ab8aba2ad93920d993964e28bda69092da2bd83664e58dca4b280de2738b163ea938a4c18c6e418976234e8a7e116844233d814205f92e64bc867208a8e460c28df2438931e50a85fe06781e90d9d2820d948332bd92b24d580de00296b22c588322dd8bde2f692da4e5968639e92824b999064e481464c1863236281fe42e93ea4ef851e00d8a2520cd2b25ac80de20c92da42393965f3939236095ae4e28466689930618c9439689caf600287ca04191fe54480aa4b98b0605185e651857cf2bd92b2423939620c92da0378dca68993063639a424e297ce6c0d312698c14a6985ae33219421689c886002508f2bd88324b692b2037800a2c5968639e92824b9939205199064c186323628cfe07f803642359071f4810636a9cfa3c5902e3b1889a138898a2c148334ac80de5ac88324e59a264e493e664193126b8930618c85b96b8d0766b892e63f0822a3db8e156b8caf65ac95ae4e28c6e37890764b9822a0c290e243a987a57c969a0078e162e38fee3ba939a394942156bd00656b5a270378af62c58dca3ea930636385ba18585fe17993124c797ce4e28c6e41897622ba844234e8e4637c8cf55f3d6b22bd95ae3f08ff24e68c8622c8e863da4fab2bd8dca2738da219f8e764e28a6235e8482129849e4cb931234b90e244e814a4c48dca66685764b988764e6904e72b4a632bd800a5ac8e523a48e8635c932e4e684d634b8ff21e690ea4ce969a3a98ee520cc2f22bd92b203796b20d9939220c9ae24c148332bd96b20bc83664e48e7a03789ce0028daa1f391d23c5938a3f09a265f3814a17988364c4459736a91d10d9ce7a2738b163728d9a4168d7a3c08f1649187ce1e884be3b186a219c99c669999722968a623e88faa2da827e22b899a165836620c85514a0ce7a36687d24a05a43119917331b9761213ce1e490963a4739a410cdc84e1a683361ad87f2456d1724565aef0979611641c14a18999056b8ccfe18c802a6415a63036861651652134848d11365cd9629452ab64590e9487c2a60c14d974ac934e2bd92ca2f28d964c1921e3098c3653492da4e592aa4e48632361938a2af8e1e5929a154aacaf648794d24e58c262d58b4e2d48ae23678dca29f938a4aa8fc23fc8e4e4e6867272b817d4aacbca2bd96b24b28d964c1921e30d92da53493962b88d9e3728b562d48d7a309938a4aa8b4e29f80da69886725c684b239392e64cb904e40d8d2e4e6939e6b0d0ea3169a6b32a94363425a6312081425ac931205f84be15b88a644f912e61793ce0c1829e0aa8b8a2e592f24ce8f7610989121e2939e40d89954aac0da5ac85e61858e4e4c48fc240d84b24e7932e3a78caa3dd92aa34b521f4b28d964c180da2f2921e4e486324d58aba362943b50e94636db8e1d487caf65ac92ca36593060368b562d38bca3729356518921e4e58d8e6988c2e4e28ab656b943a3f08ff2516939a5089311698caf64b28d964d59306518921e4e58d8e3728b1627f80da0028b4e2d48bca4b6813e3118aea29f8142516931219c9a6a5c6931e4b9822a0c290e250a980607a851a064819e13084c602d92f20b59339516c48a516856d610cb8e2e59a52610521f37280da2bd8b4e2d68bca5ac94d630e938a4b68ab6641802205281460c293124b990e219c9a62584942a))) (q (q (ReplayFast.packedGroup 6 0x29480fe5ac83b22f5867a55896aa4c5931e06481b22c192f21cd87ce1e687b232b829e4e5933a4c988f258743b319e8af60028a5261192da11787ca027d6aa02797b10e3c29e0bf435719e800a5e08a51077d516387417b0d5934e4ac92ca07793062bd8a523e3938a31b89ce0f296b22c5817a4b68c2e45c939218c83b20e393562b788323538d3e3698fc240e8ca64e58e1a4e78e9e475438f2bd8a523e3938a5ac817a4b683ca30b91724e483b218c8c6e0028aba387924248c922e473946a4f3838e4c49aee4b983d24bc8f0a48893964e78bda3a78fd60078b823dd43b32bd8c2e35f8d8636293964d58ade0ec417b2bd96b22948f8e4e28c6e273800a0f283f64b9919e47491724e494566989312378817a29f8ade4d58bde33f54572bd8a5227387861db93964cb8e7a5d951d32bd800a294919e31b8b5a25a96126c0519f2bd89ce35f919e4d58c2650e519f3638d8a4e593925359afd3e3c3ca10483ee10192da4bc92e62bd800a560939629497124d58d8e322825e58482be2c5931269887361dc875a5ec932e4ce808e02588a6244986a221c3c22658f8e3ae41df4b2888607792d9221d19e4e28af600283ca1f2810630b90d253f92e60af83d24bc41df2bd92b229492ca467938a39d9392273800a0fd80d64b990764c4888647481de213cdae50e41df4b2862605280d65ac884e4d58e1e2f781dd474c9ce35f91d24f9943b2b796a5221d2ca189814a2bd8bca30994d621393564f98885467caf600283ca10483ee4b6919e4bc524b3349b61488d03a54352132709ba13c2c2be30b8b1639e87d24178f0a0ca9a5e0238096334976d467c7ca04182be5ec5123030924248d963a4fa9a9607c50ff4758e1933fcaba36286320368e1e33f923600d9455221ce1e077d24248c91ce51a81de28c47fb5f58f310d9c46653a43570d5934e1cd8af62c592ca1fe8aae0d989c222190fe20c8d9e3698d564e493962af938a2948af64c1896e524877209a932d43fd19e2bd496f43f9305221caf62708aae4b28b1636b8832309938a2af9392294800a678888520cd6a660943671fe92ca2bd884e294935625b93062ae8ab64e4938a0d99a4220c50ff1e192d925bd3564c18ab625a9389213d2ca29493562ae8ab64e48e764e247fb4b287fa21392b22bd89c244887360028a524c1896e4e587861dc92da4cb810a3a4826a0c98b6a3b3c0ae296957525bcaf62708a52002975e4e486320368da639e96a63c58f0e2b78fc240b8e9a4e290fe3b392da5c492e60518fa9213d2ca1fe92b24488af61cd96b200293564c180de2138bde2f692da4e5928254493924b986323628146518484f2bd873625b884e4e587861dc92da47e932d213caf629483664e48632362884d47ece9209a90c1467cc365349ade4b651232bd8b562d687364ac930625b90c24cb876e1dc92da30e9395430c4b255e496f03693121858a611fed2ca1fe8af61cd96b22c5800a29489ce4308dae67896a62908ade02c853a35c92b24e2896e4b6919e6418bd24e5496f2bd87364308dae678800a29489ce29080b214e84a65a98d722c192b24cb8a5a2da822602980ae2b796b22c58ece1dd80d64e597ce3c5920a40b896e262974233982fa0f0829e4bc50c32bd800a1cd96b243092b24d5939244893962f68d8247e92da04195124b98146037800a669884e179860e14b84de4c751fb43092b24e493561cd91224e587761d7932e2bd84a65ac93963608bda0028b164ce84e221385e6189860e14b93124c7808e47e51232bd800a5ac8b1639e8daa6418f163c391d24b68fc240b8e9a4e28bde43fd6b24e78caa48450c32bd8a520028736368867e0d984d612993964cb87461dd92da04195061389339399c4a653c849635e88aa37a47fb2bd87fa36b94d230d8b562d6873600299e24b693961dd932e12994f21b7853a22084e21aa488736b950a02c95051fed2ca2bd8b562d48bca1cd800a29487fa4ac93564e480de2218e662138d7e4f984d635e94d61988dda4e293124e6814a3fe8fab07f964a388484f037884d399c48212790c24c448872bd8a520028b562d68b521cd862618393124c78de2127849635e97264cb8daa04193961dd92d91fecaf6294800a1cd8b16368867e39d84d6120849e12992b24d5932e037931222190c24b68c4617c8742416931e4ce84de5dd890e023809226485d21c887fa1534d97185838d318c67e3689971298c48a43049af09a832525acaf630b94d620cd2da1e193951b0c4c214543570d58a510ecc7d241784663c58b5e353435736588324d38af600289b65d78a0e5ac8b1e2c592b24b293922988ece4b6810a5c492e605186c22f4938a31b8ade11996a628e8d4e34f8d7e36b8d5602b80a640e9306524832a33d80da18c822609a896a4cb83b21238332696851e26b9126468910247c83520d5887a31846c32bd800a5c492e6051810a26d975e4e48a0e2c78b164e58da639e87d25a996fe6418f163c38aae2968a5e) (ReplayFast.packedGroup 5 0x33d814237c945a17a931d169d6b22bd83564ac80024ae8a520e993962f6846a2bb977a4c4867a0ec984646797e2520931603995624e4819206c81662c1931e46b92f21cd879a169933a43888f25d24ceb03e8c2e3538d3e40e8cf60af81b25ec89825aa4b77122851e5169126008985e71445a70c19b220a7822a4b743a711a905e52743575ac83564ac938a4c180024ae8a522dd93962f483a62b99496168845e114843a4b6896e4b992f2038822a32b830a43890ea57c9436169939236190063e945a74ac80024ae94961a198d63f0904e6379399168caf64ac80024ae94962948ae64c1977a47293124e4861a1228d864018e1a48d92324fa946a15b8012054851e4b9971225b43a75ac83564e28b764e58bd22bd92b229489ce4c18b164d580ea363907e117845210e92da311896e4b992f233a8a6a08a8cae0a793920c28dca43890d643a9806536969a4978e9a2e38ea63a7984264c933a4e7851624590363ee8df24c785a616883a5497d6b22f48af63bb8eea3fc8e524e68c8650597f141fc3564c18b764e58d8e4ac80ea5ac938a2f48af600092ba294907e03e925e4e48a6a1cd875a5ec82ca4ce525f00092ba738931e03e8af21a19c1a5df988205093125ec85ea1cd945941fc3564c18b764e58d8e4ac80ea5ac938a2f48af600092ba29492da25b8a6a4e48af27078dca706977a4b9814229d931208a848a0c290e244e999a15d932e21f8e9250593992ddc3562bd92b200092ba29489ce4c1938a5f7939241f845e4b6925e4d58ae65348b7541fd2b200092ba294907e4d594965348da65ed507f0d58af64ac80024ae8a525f793924c1938a03a8ab2362925e4b680fa7388c3a548931e5ff932e180933a38784c61cf907e48d525f3628ab24ac80ea5ac8bce2bd8e7a294927a3f08ffa4e68c863768f6a6b8925e22a93124cb861a054876e516527b4e38e1600c924261791ce0be92232e4801d475d2aa4874f8f4f392793c2ccaa3a78f7529acab256b43575ac8af62c5867a4ac938a0ec80022f592ba03f8a522738f0a36b8a6a2b9835661c8832502843a4b98b4e2d580b202992f208a8a7e35e8b065d4829e0508482129873666782fd3c2d2b200092ba294919e4e496b20ec8bd64d580e63c2845210e92e64bc822a0a782fa438913a57c8f8e4e591d32ac93e6709519f2bc93c13e3d2b200092ba29480fe19e87ce36a895a43997765f7848212993124c793924cb887217d85693c2d2b200092ba)) (q (ReplayFast.packedGroup 4 0xaf97b202d879e13a519f2bd8a520d583ca4bc83da46792e523cd2b24d596b20ec8a524c180ea4e2800a0d583ca0ff92e670781664e48ab236291ae47288f24e58786488dc2a490985e47392220c051cb36292b203a85e619b91ca28c802a00d93125bc8e1d472c5e623448f30d583ca4ac96b22bd938a0ff92e6294816646b93560ec93060029c1e4e48d8a2ac83e64bc80ea2c5948229788f24ce87560aa91ca0c093b200748f31e888f1472cab229496b22e4830243895f26858e1546bcaf62948c8a08982360e288a64cb519f0598c8a09794c145cd47a3bb43b3294800a0d583ca19e83b261196aa06c938a0f992f141fcc3a4a0496b2c58da65348831027c0fa02748f306c89120b583c2267902e33945a70a783050d5caf60d5846a4ac80024ae8a522738aee31b977a4c485a64d58c265a9975e3538d7e36b8d524e48fc24c18a7e46b8e1a12281425bc45a70d592b200092ba11a8af62948aee5de93120e9939631b89ce169930603a8d8e23c939246b8fa625a875a25b933a03e82ca5744fa7122945a147814244a8a7e55f8dda3868cf73fb939923cd2b200092ba11a8af62948aee5de931231b8b16707868657e906245c8dca6d79c1a391896a) (ReplayFast.packedGroup 3 0x4c183b20e993960d583ca00288f225b89ce4b68aee5de8c6e0398d8e46785e61a193923e99311467caf64ac8a520ec83a64e58cea4c18d8e0d583ca00288f24b680e625b8aee5de8c6e520988205081664b983ce4bc81b257e96aa4e48096467931e4c48602516519f5eb99423348dfd33acaf60d583ca0028a520ec88f24b68aee611989e59381b205992f20f392e523ccc6e2bb8b1633a45a361791ce0c08b9228a43b35ac83b223c93562f393890ecc3b22bd8a520d583ca2b989b64e2896a168939523cc3b22bd8a5200283560f28b1627f938a23c92da03e9ce246781b2))))) (ReplayFast.packedGroup 2 0x33ac1d624683c125bd5e616c48f32fa900634545a722d88b206343b32f583e616943574ac83560f28af62c5800a29483b22bb8c6e0e9977a4e588f24b689ce33a896e4c1919e03893560408c2620c975e558931e4c48d7e4e486023e9519f2bd92b22948cea))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(7,5912387943877872645),(14,28912491652),(23,1197013571745514811365509),(34,526686290974797815298685145095),(39,1968277681585118323335),(94,27686668352),(105,17419501666973),(107,2051017883276986098318),(114,10458569797312560),(119,20424878497840),(145,8777708608008376),(162,5065709010605591560),(174,11511206803680774),(205,545189695278399896084),(213,27699520132),(217,4060852776599890055),(224,9023792383103664),(227,2584132502281137173012),(229,3753797588986698887),(233,8776399174599313),(234,14113174798991),(236,5047450452866380296),(287,4493516515236462745),(293,8598273987531412),(309,8175442375035015),(320,222764025781895357107539973),(321,16591645672109),(328,1182882868270276558879),(345,605063511827250137808908),(354,6803457888831628),(357,17141404631721),(360,1037750292570135328154986504),(361,8915690865367684),(362,2254762351308349460612),(366,572145530932938305446405),(369,22625917390928),(371,25924455426108),(400,8776881824432821),(419,4349399808877075596),(430,310057487665260811257670180),(432,5338144903298041864),(442,4493161503966702728),(443,4602166544521076896),(449,310042849704513708018912278),(510,28673234495548),(516,572450462383778809808904),(520,33735662763),(524,4186955012510421700),(525,8175442376086151),(531,4060853603526595207),(545,307607351467631435248989711502),(546,33739340445),(550,3897560453246947463),(551,26130210144853),(564,22623901753392),(572,3248810681704734040096),(575,25954184875),(598,8774195175835784),(601,4602343360534246065),(602,8775573870056132),(603,29212232403982),(619,3898617018020342920),(647,5912387943877871623),(661,2584726906032412174344),(664,738736040195379171333),(665,8776398502464708),(666,293094636740495231655362565),(667,2226585860132651210887),(688,4185791655243223175),(701,55680132),(702,4060322739112975500),(705,12668050427016),(712,4620674418398293679),(722,1044117639341693493256),(732,6345578553125150752),(733,251872656105446707984338949),(742,310043145430007742905991190),(792,9023792646292137),(814,4348694471767302791),(823,4601249544292609166),(826,4006492920516525718),(828,1211226626206882670661254),(829,17344990868081),(831,2038728280364032517),(833,6867573553300277268),(835,7610633903743621),(838,9024343482935992),(842,8600957274380969),(843,2584727012410162155525),(869,20621893575173),(879,8774747891520136),(905,605507027446656281370632),(921,302638751536331925407468442260),(925,16591646720681),(947,3988796009476853895),(948,2300968686039779836513),(949,13378874288144941),(962,13449243308376663),(973,11302996341209148),(982,4493162328601473686),(987,6650413127334897672),(988,4349646100694643335),(991,605636461957130162830392),(993,605636407068409248381974),(995,196477),(1002,1182630065801584187400),(1051,2337862914847746384046),(1052,7514399192344694789),(1053,14113442189981),(1054,321675189434248948879365),(1055,17143552115353),(1056,9024341599693496),(1057,1290324117132756058664992),(1058,7730571974458478597),(1059,4602058787002338446),(1060,605617924225169506727956),(1061,1021989998436883453513860),(1062,7442412104758857735),(1063,14539958842342462),(1064,8494029904097928),(1065,7730642480910569479),(1066,199439),(1067,8777493308060296),(1071,397591901944707552313319100423),(1072,8598274392283796),(1074,203541),(1076,7931145705829000),(1079,416307130154229498384391),(1081,8176061925118600),(1083,199451),(1085,6362323763550496780),(1086,158493),(1087,2310319548561144880),(1088,219933),(1089,4493759639100404360),(1090,6362394269734153230),(1091,1965373041297589255549447),(1092,20416139381774),(1095,605580976552882242593285),(1096,1743513905996241618343943),(1100,17069979763257),(1102,217901),(1104,211759),(1107,29214111718950),(1109,309977032263077481730293768),(1110,161589),(1111,605507027163528674166792),(1112,215861),(1113,79972512784743336330563575221660806),(1114,215863),(1115,5066202005209107478),(1116,310057506400270169133041672),(1117,213819),(1118,1037750292534353165338029064),(1125,29222987157552),(1128,203589),(1129,205637),(1130,207685),(1132,2291800238870290845860),(1133,8776875908354705),(1134,1140169425408850207781511),(1137,1182775028445374081561),(1139,219977),(1140,3398675742133724693065),(1141,81279681074813468200791628320775),(1142,7085344912913032),(1143,4620674418800951991),(1144,7658514380420550661),(1145,4060816973620130440),(1146,16589089233454),(1147,310043145429866935758635030),(1149,22076161577008),(1150,7507558857530009),(1151,3897912296967842951),(1152,7732687238623961120),(1156,7614488649487001),(1157,4006772125601444494),(1158,8775780961970857),(1159,2584132502281135591431),(1160,20141310070934833005730314489999396869),(1162,1211272905901513775866513),(1166,6651824980547907640),(1167,1215875278334693236891822),(1169,9024341599683253),(1170,4601601388013499534),(1172,8918789695582392),(1173,196473),(1176,7587161849827960840),(1179,6795936312535834656),(1180,280906061057376106308440069),(1181,9023792378643113),(1183,28673234483260),(1188,221053),(1189,8914932665239692),(1190,273709257601769086856210440),(1192,309943929508495936385718280),(1199,8316799010820748),(1200,1018521120929941057527886344),(1203,3880180404227222664),(1210,33484545148),(1213,293051913648063029035929605),(1214,317496468924484972005230731945),(1215,7261197370159641),(1224,5351967408485046280),(1228,4620604463851330205),(1238,738736110357964921864),(1239,8918237787822752),(1249,3405734389076307766837),(1251,1182630912981750548488),(1256,1178096346224758275784849),(1257,3027142627609068186120),(1258,7730995013169191944),(1259,152345),(1261,4564868562106534028),(1262,4566136368403915397),(1263,215881),(1265,605359237284445338481160),(1266,154397),(1267,211839),(1268,605636407173962367269920),(1269,4060815321129888910),(1270,4566137748039245984),(1271,34157192875),(1272,213789),(1273,17070131569257),(1274,215849),(1275,213149250945457119538976776),(1276,9023788619750057),(1277,5335924988247820295),(1278,2953662211372099850781),(1279,181009),(1280,605359237320802375049735),(1281,8914588664416396),(1282,4186672642835698311),(1283,164633),(1284,2584131409915930742789),(1285,4566244402815664821),(1286,195393),(1287,164653),(1288,4620604463851340461),(1289,4349860170331938473),(1290,217873),(1291,4602589859456078032),(1292,8492377273881228),(1293,221025),(1294,4187271808894208135),(1295,4566455715881910965),(1296,5066204208535735318),(1297,310057506400483479630934038),(1298,5787133851824336952),(1299,796078770121166159062528032),(1300,3470297993334291726903),(1302,960241190097170468869),(1303,7444104811787357206),(1306,213805),(1307,154385),(1308,378389920261652691032072),(1309,3470171786992817308216),(1310,6795091267515861000),(1311,5354788287865204792),(1312,7330465535301767),(1313,2732301528775636558341),(1314,3537202112700422277),(1315,8177439543210629),(1316,8600477314159252),(1317,52765321),(1318,4060993514626164876),(1319,4620462417601970321),(1320,8777843896320693),(1321,169476639402599206513283079),(1322,4438239733019389063),(1323,2301059356852643777672),(1324,8777844836626613),(1325,17144223984297),(1326,213813),(1327,310033700173566712082348564),(1329,1182881740167046774798),(1330,309929512908924833442311182),(1331,4493762805844775620),(1332,65385161),(1333,65389273),(1335,5462870823102603296),(1336,164625),(1337,4060744470139839112),(1338,7612490269927559),(1339,4493163153234144392),(1340,7507215260144276),(1341,2584130565009021603845),(1342,8987505675567769),(1344,4438345286134873750),(1345,4349646102709226632),(1346,16588961320072),(1349,189225),(1350,189257),(1351,622565819765644460178358430),(1353,196465),(1354,189231),(1355,7224086173388933),(1356,4493516578710957201),(1357,7577305897838728),(1358,3879898722689427592),(1359,310042849704372900868931606),(1360,7295281163212936),(1361,215929),(1362,738736110357964918791),(1363,220001),(1364,181057),(1365,5787132199331471392),(1366,466143058811101598992331452936),(1367,59093657),(1369,146201),(1370,9024343483199672),(1371,3470171611070956073013),(1372,1996110773774296617094),(1373,14871377054856),(1375,221041),(1376,8775571843920519),(1377,56988313),(1378,6633563739797102640),(1379,56203862),(1380,4294124750164023950),(1381,4294124750029267598),(1382,59093705),(1383,4258200750078118028),(1384,52769417),(1385,195449),(1386,605580814739955005026336),(1388,6348850699998109728),(1389,3536920294126325893),(1390,4186955012240642181),(1391,310057487953669036908245012),(1392,2227092235953155414152),(1393,3483263371045839496),(1394,3470243950759386327608),(1395,3897913258100204168),(1396,4060852776465673352),(1397,2953662211371562982943),(1398,4493163152293831304),(1399,4348696121435295877),(1400,2621692453423137695756),(1401,217903),(1402,3470297993334963087928),(1403,910775607419480597409591328),(1404,217969),(1405,1182630913602108825632),(1407,3754290173148731528),(1408,4600967865309154446),(1409,213092582331489901412880389),(1410,7332188635878024),(1411,189249),(1413,3470171716624073130552),(1414,8177645567445128),(1416,572715413280248043528),(1417,6867997762664837176),(1418,25924452274224),(1419,310076423410218965878718484),(1420,13288273963699),(1421,4402316488985626772),(1422,219921),(1423,155417),(1424,4060534947812024968),(1425,7930734601642632),(1426,189201),(1428,7930597161116293),(1429,193305),(1430,5066557911713493048),(1431,4565396669133564044),(1432,3536603154410967173),(1433,6803183009876104),(1434,1986779067538437640325),(1435,7930594875220613),(1436,4185791242926367368),(1437,4620181701089645201),(1438,10559784846899724),(1439,4186672986835718278),(1440,4403127725499431577),(1441,17139791903385),(1442,65385113),(1443,4060536116175248520),(1444,7930734600069767),(1445,4620604463852648605),(1446,221049),(1447,4349644863744053383),(1448,8174822958899847),(1449,8177645701662855),(1450,7224912419036296),(1451,13378874288144925),(1452,54069334),(1453,9058977157848238),(1454,3880180404227215495),(1455,3248936218924930861600),(1456,193325),(1457,7588573702772535352),(1458,4349401809274634912),(1459,5426842025815203872),(1460,195441),(1461,189229),(1462,8388202043350111),(1463,605063439664102983614476),(1464,2520290881960117551135),(1465,9024618763497656),(1466,8918788483416760),(1467,4620181422991040687),(1469,18766871414796),(1470,1922161136822301036677),(1471,4186848564696134279),(1472,3898687387032955016),(1473,4566418878880909460),(1474,9022690181855889),(1475,1140012500361719953035398),(1477,4493196687398480008),(1478,4349224923861965469),(1479,4403127725499426957),(1480,8177095005522568),(1481,3320818502055563399),(1482,25683388075),(1483,2180163178006006815396),(1484,4348766490179476616),(1485,7768716035642925088),(1486,4566138505561998000),(1487,4186954530532434568),(1488,215833),(1489,8492100783514248),(1490,29214111718926),(1491,3977583455361304396343),(1492,3754219597440818312),(1493,4259328853174991500),(1494,7754883076807313),(1496,4349401671834895008),(1498,4602447813339352214),(1500,7768717687867355192),(1501,4186143705929158791),(1502,3754220972371157639),(1504,4186567086757192327),(1505,4620604463851334301),(1506,2038728281974645256),(1507,4438345286138547350),(1508,9024340661739680),(1509,4602449327315583672),(1510,4060570130034531464),(1511,8493684550869640),(1512,4601004220865134222),(1513,2731993593776725565960),(1514,8495820102000813),(1516,7506937153662088),(1518,59089553),(1519,54891153),(1520,196417),(1521,1173551302705476821024),(1522,4566244402816989372),(1524,59089609),(1525,213885),(1526,195345),(1527,17143550018193),(1529,2953789156585925263391),(1530,4902734447180520453),(1531,196397),(1533,4620604807448734396),(1534,4601602975016518304),(1535,4493197650411458695),(1536,5335924988247821317),(1537,217897),(1538,6795091267515862024),(1539,3122448117249940616),(1540,605507027164699865145352),(1541,109654),(1542,3754219735416639623),(1543,605617924223585600167968),(1544,309901178709886328325285896),(1546,6650131102600272904),(1547,154409),(1548,3752635197963178117),(1549,7570555448711995424),(1550,154393),(1551,3470297993334291729976),(1553,44376713),(1554,193353),(1555,7331635783344773),(1556,7330465535302789),(1557,17625670856888),(1558,9022690721636000),(1559,219929),(1560,3897561277880675476),(1561,2584131728224009331208),(1563,7657810417698740232),(1564,4258906640709925521),(1565,7824216992592519),(1566,217929),(1567,17141405156023),(1568,7330465536877191),(1569,158489),(1570,5066131499025451028),(1571,6803665256005693),(1572,8177095543165061),(1573,8987505673727641),(1574,3753797108889885832),(1576,5066554055625564192),(1577,3470297994159865245240),(1578,3897596598750875783),(1579,3027142627746506608647),(1580,4006492714358095510),(1581,3754290171135463559),(1582,605617924401366516660256),(1583,63292113),(1584,2952652102614655196704),(1585,4186143499904946309),(1586,310033700660872262009765908),(1587,4493411031780519574),(1588,81249931780946380027165258553352),(1589,2365531938108161200263),(1590,213149250945457119270541320),(1591,3248937204707034675737),(1592,7613111564841622),(1593,2510200037989232676871),(1594,195425),(1595,4402316764400404628),(1596,44380809),(1597,63283857),(1598,2510507409901959256072),(1599,3248810681705003261984),(1600,3158476914537339016),(1602,3753199247428227205),(1603,63283913),(1604,6651821124729466928),(1605,1042699637322550510702587936),(1606,2953789297323547843104),(1607,2953789297323547054624),(1608,8670640167268999),(1609,5771336542935080992),(1610,3321099082334021768),(1611,251872877917616197482073096),(1613,406721823283677398039961014277),(1614,5931247387407327264),(1615,4295252097331958407),(1616,4005999100343168135),(1617,8918237785196684),(1618,3754290173152666245),(1619,4294123994113982087),(1620,2584294667673789541384),(1621,1443442099062841864),(1622,3754290171139138181),(1623,109653),(1624,4620462898901249689),(1625,4620462899043593897),(1626,273709174321310811137778181),(1627,4349645482219877009),(1629,7367643309871237),(1630,8319483371416228),(1631,8493272914797192),(1632,65116792),(1633,53817368),(1634,8494925409780369),(1635,10909174126426061725867730636337295134725),(1636,53825576),(1637,8989156287810710),(1640,53841992),(1642,2510795392818067281928),(1643,16586135392904),(1644,5912387875158394888),(1645,4601248307342027918),(1646,58041038),(1647,4566241097291221140),(1648,4493760465077618833),(1649,4602449121698209967),(1650,8777501778485424),(1651,4294123994113188487),(1652,4620462418813862041),(1653,9022690721374368),(1654,1182846661620799910924),(1655,6908045299880069),(1656,52777609),(1657,4601495147702463630),(1658,3470171717243487945272),(1659,19327382507568),(1660,4620675452148742331),(1661,7930596486883473),(1662,4921032525206816776),(1663,4620463863263761080),(1664,4620463864471720632),(1665,9024343482942136),(1666,5066554055895052320),(1667,1182882868684210076704),(1668,8777846044590745),(1670,8494305050463428),(1671,8777157636614820),(1672,17143547652781),(1674,4349401809811505824),(1675,4005999650098982030),(1676,4349646102709226660),(1677,8492721272868004),(1679,4257778537476471441),(1680,4349401396554334873),(1681,7931285974892189),(1682,4601495834897230990),(1683,4601249544156029582),(1684,1028078885760910336805048325),(1685,1182882761134194057248),(1687,9022690990070944),(1688,3663029038490117),(1689,8777501774021296),(1690,3977583665987037736480),(1691,8916792394483852),(1692,8917135991867532),(1693,7825802919488631),(1694,4566138504622461585),(1695,22076164716604),(1696,3027142944474575413768),(1697,4619617374465786527),(1698,9023792378634409),(1699,2584131409915391250439),(1700,347281282952907588088730226695),(1702,4620675245181338287),(1703,7931284359560846),(1704,4492388481533036692),(1705,2510200036958306308103),(1706,4620462418813886617),(1707,8986815515931278),(1708,406760508910031272519326240775),(1709,8494924599495876),(1710,8918789024483492),(1711,2584131409916199178247),(1712,1328167865540422554894365),(1713,4564868903552231564),(1714,4186955081229636232),(1715,6907425749797397),(1716,1002952723660297726922885),(1717,8601235776164485),(1718,2365785830191808749773),(1720,2365749485490949948077),(1721,1182882761133386653216),(1722,3573301278731210887),(1724,3897561276940357765),(1725,8494305991037576),(1726,7470722661296772),(1730,4187271810237436552),(1731,8178265117528712),(1732,3898687316436267656),(1734,1996128788104075357832),(1736,5047096475618912264),(1738,309863399741994574142511112),(1739,8177095677382789),(1740,4902734447180519431),(1742,2510200036888781528072),(1743,1097584592992493517213831),(1744,9059527991602358),(1745,8385998717784711),(1746,3248937275074973311008),(1747,7658584886872641543),(1748,3122448115638538373),(1749,210731399306227860921128968),(1750,4060817591021682311),(1753,8774747891520135),(1754,4493516996006478496),(1756,3483476886897909920),(1757,3027142627265458475015),(1758,2584131939330241335303),(1760,7931354156730513),(1762,3969794793780091013),(1763,3969970715640535173),(1765,1064491531285175841656965),(1766,4494080910584535697),(1767,2621097097838388844549),(1769,2732301528089382621191),(1770,2731993559143050121223),(1771,2731994122299161972743),(1772,2300499535075297529989),(1773,4566455715207946940),(1774,605580977116039027387957),(1778,28662476064780),(1779,3470243950965544747576),(1780,3879475685993293960),(1781,3470171716624073130537),(1783,280962766403303050109265928),(1784,6976831884119567),(1786,28398357113918),(1787,150071707566051000093608538120),(1792,9022690047638161),(1794,213149334100378035876532229),(1795,8777844838990505),(1802,12956179177447465),(1803,16520357147201),(1805,2584132431912392471048),(1807,8775709281821319),(1808,3752600013590564999),(1810,16589089177644),(1811,13449243307573815),(1812,2584131410534808692741),(1813,605507027446656280842757),(1814,4349400845722409629),(1815,3754219804140053127),(1816,2584726907063205376520),(1817,5066133702352078868),(1819,19327386184766),(1820,10630154531397158),(1821,280906061057377482312002580),(1822,4493516859911537297),(1825,280906061057377482313052680),(1826,4348801674148912268),(1829,4620463933598314168),(1830,9024343214501560),(1831,4620604463851340445),(1832,8777157636614825),(1835,4620604463847408285),(1837,4494080911524070033),(1838,4620675177269801175),(1845,3027377377947414727688),(1850,960241190234616241160),(1852,8914932665242252),(1853,4620181697863176869),(1854,4494257383142412953),(1855,8918446098188452),(1856,8918238722353833)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s39833,get4 s39833 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s39833 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3108d495f4d59a5f4957553fc4da53f5def13781b661180b552bcdaa1ea94ad77accbe779cdf607499e5778c83a777c6466c95ddb0b88bc5775ce9e3f79445774d09a4355b3b0659b39773c7ce40b899d772c7820fe83050b5c2d613887216ebcac62a58a35667c4a61b7406f01b9bad3b8c4a639f86dd3adc67a5aa413336b813228f4b7b3b88b7a3bc442b3ad893a66787323ec83c610a8b0f20983412c2cb0e2938b09771c9060f0450f1dc861a121850d770c4b235e5dbf4148c823505dbb32f9d990c8c7d21198c420c85d0f27e9d0d07dc62607d5db727e81ba32f80b61c48bc576ccdf669c56cb62f96c9602d80a3bb5daf1a19d614aac0fe4aa5dab11897ba75a576b33597694acca4e4ac5cab39b87ce72a5da70b89ae9768c4ca1808519533cda627294cd767ccd637b90267565d9b4188ad23525b5f37d9d91302ccda10c9b5d03cc0f23028a2d765c6666425a93617963a6a4404b2b289ee534804a7525d93196906269c5d8f3669056762cf023588e396adc9ca6ad58cf30498cd761c3ca2675d83035986575fcaba0318a2d75ecf0675dcd626cd5d7336b810e14e573f3f7878223a9821523d4965cf438f0f9838d06cd90e52341af06c81ae0f0526f3fb886e1e083fa49b99e975bcace55d5d6b32f8c163525d6756181222905d6363d8e45222c4522228999757ccbe53584562b58d4967ac78267a5c3b3529c3a34e5d5b3aa8fb9755d4d2369961904fc456058821904ec13e0018139754cbd251d4b2f0c18b2e0bd5d4f10382f62cb9865752cdb25335d472478fb9750cb420c2450f51f850d72cc8a672c5d3f28d804b0128a4574ecb3e3bc5b871079b85739c41a7395d3722884ae1b942c30b0950174cd05e74bcc761168d4d597cc8e5975d2b3298bc5749ce72748cc72747c266746cc2e2da49c72718a416a5c08e6a55d170989535692c7ca11993b168dcfae3ee890a3c84d1b1f38d19126c6621268531541d5060119a35334c4423349a4907dc14e07d5d131099b85743c1d202d5d0b0af81ce02d5d073a386e573bd5360b4847a305832555ec41e55e5ce7403895d738cbfe344560f5838961737cfde3b94cef1948ced480ccaa480549b31f81725265cdb1878961734cb5a53c5ccf397876a5855ccb0538361731cc9a29f5cc309886de1b9832622082d21aa5cbf2978a5172edcba0ca54ef53b9cbb010832172cc4260e24cf314e864a2628cf172acdaa7239046729cba63c155bb58695b9724c9ca048806168ec8aa68e51ff11982ce30591fd5b9d0425b95c8f36a87ce5ba5c8339b9c7f3aa90163c05c6b57c8e21711ce5e1d18ef15e5c7ce5e549af30d89ad03bc41203b5c3b1168ca103bc0ee07e573b3719739509cdf6509597b1299979640c652640483719a883570cca9e38e5c2731d8cce34f5c2319a9b35707cd9e5669bf1706ccc63058d3d705caa602d5c131049c073148d156ffcdaa6ff5bf71f29bf56ffc49e1f386621355bfb17685460d05bf704197256fcc9ba50e559318f95916f9c1824a55bdb53496196f1ca4e05e49034148c8224056bb04296b9408cf6a3d990223c9578713985dd3d8ce8a5e1490322d845a3d8899a240891e3c95bc323086e56efcdaa35e5ba336b96196e4cbc20c95b8b22486a95edc4665ed480f3ed8342203899543bd0ee0ce5b870cf83b96dfc4024b75abb3669ab96dbccca2478dfa40e8fb56d8cc762da5b5f0b18ce95d5caea5d55b47371904e6cdce4e2a28e3d6c9cdce1675b1f40e899d5edcc161f4905e5ed94ed6c5cc5610188f16c1cfee3968ef16c0c4b605692956bfcdea35e5aef377859d6b7c21e111818d564c90256459031378b0553fcdfa24d94fd3e7c43a64045d73a08b69153c54e1754cef24c85dd0ebc3ae3478f9e33b5a976d1854f17789021535a733918d52392481b163899a3d7881a1545a5b37b8e49562cd825625a3b3a28f69689c21e08486760635a1f1a788921b55a173358aa9679c9fa2aa58b762d8a515e6c1b25e659a71188c160ca42e70b980b5667ccd2679599b2d48a45554d55234459730c58bc564cd0021de8416647592b10e9959641ccb20f98d09627cf0235c952d61accca35158435358245609cd9a59357f31a184b60568dce567552f057952d5f8d14216b57cf1058d155edcbc261557af5b58e215dfc4ba5dbce8a35e57672d88a7d5d7d4620bf573721685695c4ce8a1b9570314d85421ea84f55bccdc640f8e39593c4ba687561f1179613044822157ecc225c055af216896155ec7a664a5563462952344e8569544cfc2264550f06d865e08554ab1e994a953fc64e17754df53785ad536c49e16754c33089cb9519c79a1388b05518d73643a54572759a714f0d0523208d45375cdd64a053b330b82660cb468f11a868d4c9d00a1e0895d4c5cc6e2738a7d4b7c86e25852ab06d864e08552832748c6e29f527b5359042353525f2309b89472d01a39251af126816e018519f17785e218f854d3e9cc725358d39) (ReplayFast.packedGroup 6 0x51289517c6c1127c65f47003800945cc0e22f89171611c4aa611952d43dc152316822a43d98dd7d0caae353438732388c20e1412f04b8a397cfc9b630d8b697cecaf20578a7d6b5cd9e2708d79374cdd22738e863689ad600250fb43e86b5274d282274804e7c85f370148d795f2cc725f25f334048b717cbc9c220c438709d8385484cc364845f2b21985657c9cbd6617954e1058d122e2830572dcffa4a85ae33669cb55a2c1125a24e734118e726b85f235358c6e2da568b1f4968a099845e0cb411f12a811d6e5c1126e55f1f2ad92a15bec1125be5f1b09884ba54b4f9f0578f9d522c27a274815e522588b62283097c5c11615050fb43e83517c4c9d637884b66778d7a2d982854edc8b24ed5f0f2bc9611598c17259853db31e93d97c2c1724a05f071a09f0304582217bfcaee5155efb19381e1677c17627599dd7bdc17637884b616755732b795717b8cff66df45d7535827a1754dd72ba8dd5047c2660478061538d4e207a4a4b0468a497b6cbce2ac8d1126fc9be0468a397a0d8ea3425e7304493b149ecc7249e5e4f08e9c5243693e2038886612283622cc9605630c5ee63055733099571791c7ca19f8541399c7b23994a6f19a8a6d442c3e64425e433689e816fbc77279350af63c90ad556cbfa5564bff2ff9bed42fc0be42f405f05c805d612cc16612515b3979159658c7ae6585db704a9e456d5c0d66d5442b0b78429143cd861435a9302f9a91730c2e276d5c0b1ed9cc1298c0da2984a6b2f48a69645cbd2645544f2f4944d148c3f2148562f3fc962d694c0ea6945b1b0359c09635c102635517b2fd9179291cbaa6c644af12b8a45300c0e63004db30019e410e3ccae0e3404b36c804975ecd9a75e54ef30894ed46eca4e46e59570fa9955437c0be43753c70f993c55f1c7525f15c773679c75726cdaa7265e5323b9e516cec0be6ce5a970259a95562cab25624cef1368ced56ec9ca56e496b2708969375c1763755ae33799ae111fc46611f566b048966977ac27a7b85dbf3689ed9765cd9a79c5b5b1109b59752cad277a5cf31169dbd728c11676554ab0b294a9706caca75242c31e782c16d4c4367065abb3719ab9692c11e6925a4336a9ca157ec7ae57e53c311693c1492c44249251db30b9a41226c10622646631989cf104dc1364764afb1188af954ec1166d451df40e91dd54cc25a54e4c4331095311c3c0aa1c3403b2c580397b4c4de7b4584b2c58a4e0b184360c79d6a70682564128ca1428cbf23bc984a2874a47228858e167854601398ed06cd5866438d9e291800a06c812274f8b1a27b90a1291d586643810a2918a4a27c8a5226d90a17bcd8f661442f71de83fa0bd5c67611852d472cdee4725c233689c21578dc660c24f431029002317886e463918244097d65788b463d05eef3689e6d7bad7ba4c55ee70ff94117b8ce9212e86e5442ccb264182964424dbb301875e36e58630b498617b7cbea51d59f340699f166fc7b666f5edb19f9b454b0cd164b092096a3c0be483920a50a97426a381ed1c2c70a24f84f51c3c70e0ba5ed709c8156018542f371942d36ecfda3a88ee52bfcdba2bf9e6d7b4c63a14d5c772b289ee2728a3d456c23e1dd9c75212c49221286b645687ed66ac0de66a49f727d97d1334c1ce3345ecf3f98f755a5cdde41096954bdc6360358aba36092f5300c23630083097b2c10642b5c9b19f905a1f384d635c9c997b1c67e1f28b057b0c1061f2953575ddd763c55ebf04184e21e9853d7a6de9a4384cdf3368cde2f183c22448ebd7aec76e0c25eb739b94c17acc10e5f454af3ac94ad7abceb21e8978d658cd9a6585e4f1238d8e51e9e4d5f0c95e5f08f797aac10a56195757a4c7761049e91495ceee4958f757a9cdee40d9a717a8cc1676e5aab4159aa97a7cbe234b5e9b60194857a4c0d67a45e9705296057a4cc0634b96563b9437b29e8a720de58ff2f498fd7a3cdf679e5b5708d87661039b557a2c2367a1c7661039b217a0cdce66b849e19a942679fc7a613d853579ac49279a5e7b373864639058d32f598d14f4c8d64f45e7708d87666229b2179ccdc640f8e4d79bc6823905e6b216857978fd7ba4159e3d0e3cbd60a794420e35e67499987a28a5e6337b9a71797cdaa1f58541796cdf65eac6765ea5e5708d87420aa83014d8d37e2939361633ccbe6335e533fa83f22575e4f3638ee9007cbce0075e431eb82ca03e97fe7908325249c9261a95e4b461991d791cc221ba9716790c4460a346c721782421b154af13894ad78fcdca78ec6826a25e3721890022555e335ef813178bc66e04f49bb26e8831202c80a3c85e2b17a84861425d1302f84122f5921d241c9067445e27534810236997be2915e232188ffe25855c703e95c5787d44e28b5df74159df554fc8da181953d786ccca3b15e170b38106743c4de7435e131f286622635e0f19b9541782c64a2c15e073738d79780c6860e55dff17f80f577eceb252c40f703d851977dd8be10d9df3)) (q (ReplayFast.packedGroup 6 0x46592c64dd930e21a9cd9465c4aa4038b6e2c689da7b593764c392e23168ed51c3cb6e2c689da03280be1c392c678c930143ccaca3678a3d1c3c0be03280ba40384161e08b6e2c689da2a68a824b1930272884aa7f7870e7b58b5a01881424c392e24db862221990cb5b385711c3ca823678a9602f92c65ea8b6e2c689da02e961a2d68a9a2a4900e105800612a8c322bf86820189ed63719ef269c8536050847641a870e1c283c60cc93764c392e221a8c5a6764e832fb841642e90c65d094360d2c30a2ce97cd0ceddd22cb41df4e08a520778a0a4ae8b1a2c789d61cd800246592da4d3938a39e967e0a9877a2f584161d9874e4d5930603384aa56b8dda3788dca4e48ab2404939a4cb933a4c4886a09e948a77a8e821888e224b286961a7924248c9342232985e58e91761fc834a0be9b3a0ce825243290f1077c1de4e055af12a9bbd077d2ba28281de29495ae2c65acf3729f39542d50a2d589b956bcb1e27580024e592da4d3938a39e967e1058bd64d580ce279921e43890ea5d0913a61e95f250d91866b38a2e28889b246a922656b8fc240490024e48d924e68dca3219aba3da9f3a12084b620e92ca4c4862a15a55af35f8bd6105939627597ce3139e1e4c18d8a4e49826372932e7ce8d7a4b284b618a95ae4c45e1f35f89d613e84aa3648d7a3888de218893116b3cbd610580ce48797424618e7a2758aae2ad8ab24b293920578d9a3728a7e35e8c8612d84aa4c1939a64c9311498cb424985a8f482974202f9a8e0c2934b0509acd077c00a2948eca077919744c934d077c1de4ae8a524d289d64e092da4c1934e4e28be20a980ca105900e0c190e243a987a50d969a4d58d8e27991967548a2e4e48b862ad8dca34292ca3139f394d2c1de4ae8a522c68eca4e092da4d3938a2f88416403934a4e493e64d580ce2798ab2787534b40384160a98be212a89d63728da235e8e522d79f3a4b280be61990ea50d969a3b98b864d58ab634441df4ae8a0a2948b1a2718a522c693824b693062f8934e4e292fe40381de26e93923619197032862e10599ee48749bb36789b9077cb5a2d5950a0779392401900a4d241df2f292da4e493060328d864659fe21208d5e6248aae2b992ca18c81de147519703282a62f294964b2863246590e274498664d25fe3275952e01892ca0509fe210384124d25fe318c80ca0a993ee2af9389271c9d612a8dae2715fdf36b812656e5fdb5688a39604d8122c98e257f5cade36995a26cb5ad32758c122c58aea6098d9a4158246372956a38e8e4e35c8eaa2ee8bb23829d3e34e865e04e8a7631f9ad129ccc162758b160579f1a2bb9efe04484623a599a654d966a2ed80563708d3e29c8d797f4c1725d55fcf30394966bd544b36b94497d2c3fa7d25fcb120806179cc46279c5f831d8851d379cde64cc54935248ade5669f81096c44609695352ffcb362ff54ef0b1842e72e443310c82c653b5ac709581726b1516712a98f27914f9f044845e19e8f9e4598b0559acae659a4c333688c3158dc8b226444a312896353a0ce821b75073124814a41c5fa711781120cb5e473689e45048d5860489d6628e8d5e65d5a3336d9a3167fcda667f577308e80e626a95e1268d05a1a189a14b0cc060c292c243a8b365dc59c767184f5306ce7e2758da63069fa57f1cda63068f0d7eec00a2759fb97f0c8a609b86e57e9d64e3c38a5e7e94fb319e9a05200ceb236a905a541867e31899661368e0a2ea8b9e24587263ec899220086a55d7cdca3678d79005cd1248297420c180165d75d074168d9a3c14e8f3a39415518cbd65189b2166ec27a66e5507368950566ec8aa741567f39e89ce66e49c7049967e2718b5a65d49bb64389b97efc12659f5fbb36988717edd90e049989130cc6826814a4b30c8a49542cdca54280466b55a0712a9f1555ad56a6815bdf03a8bf26f75fb311a867a2685faf1138ca17eac0d6189814a63641cb07285197e8d2423159fa15dbc4a65db5fa72ee8a357e8d54e23c5f9f0fd8146581412b04a864e14f5f9b00d99b1420cc3a4205f9730c8da63c55f933ab90263c15f8f4018bea3bc5f8b55398fd04bd58604b55df1178112577549b229949921cd4962b9967d140c8721405f872e5830143dc3fe43d59bb534896a66e94d236989c566ec04266e8b697e0cd5674f57a712197a5621d8860c05f7f376977d536c16a19994d97decefe2da5f770459ed5536cde253653af4eb9b21343c2c63435f73036862a50a980663e802614253f32ba93f14eed3ba22e8c997dbce62622549f118949d5c1cc865c15f6b22e83897d9c8be3da5f635358f017d7c3fa5045f5b2b981317d5c48a48d92324fa946a147801215e5f532b9896904bc9b62b9812d5c3c1121118d0e0b1970d7d3c9d612a9ab9555d002314955625845030548501793c152793582737289d660943730578af27c18dca275984629f83720a15f4b05496056c3cc1631f844e0958d3e2ed831d512c1266c34953) (ReplayFast.packedGroup 6 0x74490e257c987a50a841202f8bd6171936e1c393721c693522b296ce4de9ea6179865a0a284ca4c6471b2798ab603c470f00192b602f8b6e2c689da39e905a0d3930e185828a01d84ca07e931a2ab865a76c45c72af8632387438f2f580064ad838e1cd870e4c084aa19e81163ec8c322568d7e36b936e4dc93524018ab227980ce1718a2d1c3c7362f580064ad82a62db8b1a03287861db93724ca8e7a292827a12e86e666e9d364d488a64dd930e27992e231683fe1c6936e362870d1c6c68663d9ea6741937a3a687191c3cab23fe861a389438f00192b62db8b1a276882a4dc8e4a4c084aa19e81167dd92e21c38d7e3ec98c61e6932a4cd822e3a994424d489e6360838e4db979e4bb544319e8b6e2c689da5ef813264a89e20e392ed1c3ce4a4c0867a20a93722f5870e4db98f676f9ea64dd937a3fc965d1c3c67a20a93722f580064ad82a62db8b1a27690061c393525ef8dae04c992a3ec89e24bb879a32b93363a99445392c82a4dc8bd600192b60a98b6e2c689da0328e4a3638d864d4936e5ef811a65f86865e789e27a992ee4de8cae0ec8e9e5104e4b20a93722f58e4a4db868663d98337a9937a5b3cfda597ce9e32a9255392c0064ad80ca20a93722db8b1a401870e4d497be0468e4a1798656386931a48d93ea7684e4b00192b6032992a4bb83b2438980657c9da2386931a18681c6642930d20ac82a00192b62db8b1a2929352033965e35f8d8a4db868663d905a6d19ea6392992a4dd937a2a992ee3f39ef24f18452787565f00192b62db8b1a29293520338e7a2f589da1c3936e1a198f6416834e3668e4a64a930e37d92ee4c683e617a84ca0a2470f00192b603389e62f582a62ac8a2e61e93be4389236487830238583ca0ff82263fe92e21c39375475c656652519b40b9a99125c4aa3a4827a12586e666e88a60628c9e0188b6a0498c4543bd65a48750ab31698b93d5cdee50b4b9b2f591d5235c1c260c48cb63d992920ad3021fcc7ce12a8daa19e9f151facd9a5348aca74f8a9669c471b3f38caa2e6428b0a2921d1c3c156597408b02292d50d3cd9a781408b022936906acfb60f185e220a8f21022dd521c38b6e2c689da02280ba0339d564d4408b4d18b6e2c68e7a276800e02287361d9874e1de932a4cd930209e84ba69086e61b78daa7f9883a1a5869e4d4933e1c692c62ad84162f581aa4db9aba7e493764de90026d288d648191761fa41ab27984160a98bd62c4901218d8e22490923261791ce553963a45d82fa28881aa07f9b3a1fc89b20d390ee466471b36a8e7a2769a060459f76199853a232871a3d5408b1058bd62db8b1a39e89da48790ea5d09436461808a4d48da65349d562929fe601180424b193022da8c4e06a8abe4db9e066ae930e64c937506ac4162f597ce7cc90024db9aba4dd408b2f58416487974246190e244e98062db8b1a39e89da0228ab22ad936e4b18d9a7819e324c3930218499325b3937614784826ae408b2798bd6105921e5d0918643a943643895f261e913a0a98eca2c4800e2888a2e26c8d7e46691aa42a92265b3930236484aa4048e227b685e618d860a32b92c606a811602256cf35f8b6e2c68e7a2768d8a4db9e065b3930e40086124dd9aba12084ba15a885a4ca5e0712d9e057facf223ef5fe75349fdd7f8c64e13d8539292c9da36997be2924f573d58f057decd9a7e450174058eae3c15e33276811612a9ed636a8e7a0018c321a098f66ae970232781c637d821669c804e7de470f1c39d5300192b573fc61e4325917258886631a54e353889611c3cb6e1c38c464d199164dc5b4f3a19cfd645d36a1e08be20a984164039352033921e43890ea5d095f246199164db8d822ac8e15645d69a50d900e2db8b1a2769b4e4c08d8e75499163bc8b863a78ab63948d0a4de92c63138dee2da827209e92e24ca8c5a21793764fe8dc640685e67585b4f279900e2db8b1a27684aa3689b4e4b18ab63448d162e18c4e3b98e5235e8b6a37182724dd9e1f31692e16d3cda212a89da04598f61a09ed614d92e21309b4e0649ca2085930e013886625885ee4c694263588dc6465cc9e2da470f4d193721c3936928fc62a0a298651c3c7822f88416403870e48790e25d0942a57c91864659e1e78c84162db8b1a27684aa36b9fde0498b5a28f80622ab8ace05092c607f86364db5e1f2db8b1a2768aca36790f274f80460498b5635e930237396cd465cbe210587821c3921e43895f24038a9a2a091967879e334c0936e361862e3865e1f2f884161e0921e5d0918643895f2403812678792c64db8abe18d8e21787c4aa1058b6e2c689da7289ed64c3936e4b886222198961465ca822a58be210587821c3921e5d0918643895e64038d9e46593025b38dce5ea9e7a39092c61799cdb4c69bbf13299db06685b15b3c4162db8b1a276930e184993225893762168dc65df9329465cbe210587821c3921e5d0918643697d64038b6e2c684aa7f781262d59ad63718dce))) (q (q (ReplayFast.packedGroup 6 0x3282a612593722f887863a78fd651f9da1125cb6e2c6846a559937a3d2931a00192b6535905e292927a35293524dd8cce2798fca4bb8e1a068909a48b427b3838d2200192b60a98b6e2c689da09e92c602f840e18d84964c084aa1c393522f789e62ae88d235f8d824dc94d639e95ae41192e23648f163c396e63f0902a3b18dea388919a490853258e863a07e819a4c64497348827a4b1863600192b62db8b1a276877a125935256688c235f8d8658693720108e7a2da90463138c724b893763ff886e69f9b7d230c63600192b602f82a62db8b1a23093722f8900a67b9865230d59a18d89da39e9d5641180424b88b6a31c93763ff91f66df44972f7838b2ae97a109ec0064ad82a62db8b1a276838a4c084aa1c39f7628193524b88bde033857e09e93724029dca43a957e3608e1909ec9da12a9f764b883fa0458e0e5358e7a12595ae3298cca3338d1a4de92ee09e8fe623b932a1d99a5515fc622182930e15f93190e2cb6e2c6838a1accd8a361935229293710e2c62e00192b6032877a0a98b6e2c698c64dc8be24028e1a490923661793ea55183060c09dca768851e67a8eee0f283e208986b24b8931a3a68e9e4bb932a31d81560e2937a333893e230889637e9fe9631c62e00192b6032877a2db8b1a27694d639e8a4a41193524b88bde0fe921e43895f23868fe63ff98bb4de9376332901d348c0064ad8b6e2c68aae2b18ad62b493524b1936e2f789e634893464fb9302165937236080f261ac8d24ef862648d930e3858fc23fb93763a18c7237794214fbcd8a18c88d1348c0064ad80ce2798bde2ab82a62db8b1a27686365e8930212a88d235f8d824dc94d639e95ae41192e23648f163c3902a3488ec62da919a0108539364c63610387361f093ee42f932a0539e2236448d32349d7d5e8c636103877a3629a924908e1d5b6d06211a86866148aa669c54a70ac94a5597cdf60758ced593d03279855bb566811a36795b9407cc724078d39529c1960f494a5423ccb623e8f8540ec64a4234f4b11a91d5202ca8e2a2903a2479b6e350899a1768f4a20255675fe8b4e510d03a61a522709e9d36062806147bc2fe5598361411c2726d8452b2b489da09c8c762da8d3a3589c310bacb1a39e8d9a53590563c08246276834e2b482ea3c28b6231d818a3668b1a27684aa1ea80623b1852a6964f0b2da8d3a6168272333846d0bac7aa1a09a5a3b141ab0ba84f23b1893e06a4e2f38b8aa91e6d09a51781925b644972768e7a56b879a2a98495346cb6a0188c720568de91e6d7ba7288dea4108fa51c3d59a7f7449704597ba2768e7a56b8daa12a80061258aaa5c08666080927a37a44975ee849515fc1c672844970718aa9022c08a4b5438f19f8da212a80060458c320e385361e68df613d438f19f8da212a800604598f630c853669c879a26191d613d408b0228b6e2c689da4da838e15f87361c393721e187764c084964ca470f1cd838e4b184122f580064ad82a62db8b1a39e870e4db905a7418d9a7e58f163a693522d38b5a2798ab61289f7a4de8caa47b8fce4dd9dbe3718e8e4c0876e4ca44a31cd93361d587424c084a24ca470f2db8b1a39e873610480064ad80be2f582a62768e0e2af870e35f8f0a4ca876e1d093024cd84aa56b9fe64d489e6466853212685e61928dea4c69046405819a346937a07e8e9a32a945e42c519b13084da4c6860e0668f47429915216c4f0b39e89da09e84ba66e9d3637a964d1c3cabe2db8b1a39e80064ad80be2f589da1c3930256b9fe64d4871a4ef92363858e1e3fe8626364d3762e6cdde4c3470f2af873610480064ad876e18c85c64ca924209e84ba1b99d3658e88a64c39b3205392e115fd36a0e392c610480064ad80be2f582a62db8b1a2769d1243890d643a942a61e95f24f394361c393022e68d7e3649372392937a15f936e76f867e37b90364dd9ea638f8ff22ab8aca3588b723118c4e3168b6a09c92e115fcd7e12a8b6e2c689da2af8d8240198fe4d48e2232b81267f785e618386264bb8b5a2d5931a4c389220188d7a37e81d615f85d9364cd7e4c0936a00192b62db8b1a2c4800e3b29fe628193522798ab628889b246a92263648e0e2c28f0a4de902e3468e9a5178cae4bb8f464c6860e6394f4707597a13c2cfe26d24b9b00192b674490e261e80be2f58b6e1c693527f993725b3937a20a936e19f8aca7a9482b10480be2af90062e6471b2799a811c3c38e4b180064ad9d1243593ce43895e6601942a10480be2db8b1a1c3871a4db882a4dc8d8e4d48aca392937a7a985e61969cd9392cfda3c2482b00192b62768e7a416834e4c3861620a93527e587ea1e8865a4cd931a13399d920ac61613e80064ad8a0e2ad813a07f81fa050814e01d92e214282727f2471b35f95f250a841200192b602f8b6e2c689da2af86323618d8a07e9b3a38893724d4819a4bb8fe23fe8e7a5349d564c6937a4dd80460108dfa3388d7a2da8f46466470f0e392c600192b6) (ReplayFast.packedGroup 6 0x12a811e08b82ea05093724d4900a2798d822f68e1a4909232473946a75f92c63c29f7647d930d492c0064ad8b6e2c689da022826649292c649e937239e8c3a1e68d1a4d48c4e36289e62ae88d23878bce48c936a5f58d2241193764b88ffe5ab527b00192b649292c6361877e4028e1a490923647393ea01b927a4d48bda75f527b4028d861df80064ad8e1a48d95462de8e5249292c603093ea14680764fd8482490963a2db8b1a276808a0999586724814244881ea2af84024da90464b8524b00192b62db8b1a276808a09981123c2930e49293721e685da4d4936a36289e603490122ac8bce389524b00192b6361877e4028e1a48d92324fa946a4fd84820189ed605091f759e92e146cc1c653f519b5578ad211990625b291972a79a71203cad26d7471f1f48b1a30e8e7a2768266001905e0c88466411956a267880e1c78ec5426cc8e727508f2299de93d1d2c63c2c11206a4e333668e7a27684aa63c87d656b9e5e38c90813becad25578b1a276826600198f2790811e06290d231d844e1e98d3e0c78cce0bb45df366832e494844632743af63d81c61978df62aa985269c83ae17745db0018b1a276879a2818c3a39e97ba79c85da1eb849636690563b18f0138bdef23588dc60c59195364cff63bb94464968ca65f58d3e3138ed52d7c11200184aa36886821e9853659084f51c1c8e21c140532c6826604494e61189e725ee955e27680066168d923528b5e2a88cce08482ee01487a646c480f5598a8a5598a8e4178cca3ab82ee4928922203458777a88a21614d9355795a22b197d22a48d49351d51a28b4d232768e86748492f24b8f21201c0d264b45db2c689da099811206a94e61189e725ee955e0018e7a74987ae37a82ee33381c235282123be9f3508bd8f208b43bf2a196660bb891a0ef898e17688060d0458727687b63a484ba66e9afd08bce7a27684aa047822e56b85867974d1b39e8c3a2da479b5689d550bad5867f7422f09989da39e8c3a36a95ae1f58b6a4208f5237a420312a9e5d06ac4b656d408b2db8b1a001808a4b592b60a98d2208b936e06a90626d796da4c692c606680be08093722f882ea1c3930276f867e49d93767a99a72373937a2a7930e3a78fc617c879a2d39a2a110908e4bb479b4189d2e7668d3a4b883ca313814e21f8f3a5f681e91c3c19a13285fe3d142eb00192b627889e64d4959a6ad420300192b6066906227694d61658e7a366834e09192464c0930e1cd932a13285fe4449e2906ac0064ad82a62db8b1a276934606a930212a870e0ba8da24d493722f780ce1e082024b1840e61990ea5d0969a46182721e68b567818d7a4c38dc64dd8ff6646479b2db8b1a1e687eb3f78ff662e479b2db8b1a276895e25888ce14a87ea3b9452b3a68e9e4de90323328dee3ee427318786064c39e8e4c6420300192b62db870e4d480ce2798bde2818da212a82a62c689da04586827dd964e14d92e24de84c27728fde3a790d64f3879a3de8df623a931906ad34600192b60a98b6e2c6877a03282024b1840e18a82725669ab62a481aa4dc8be261990ea5d0969a461852a2588fc23fd8d3a31c937514acd9e5668b6e2c689da14a937a3a79cde1face524119e064b888664c3452b5669ab62a48d9e40c901e14a937621b92e106ad59a6ad8a9a2a48b1a2768d9e6eb862a13e800639e834e41587ea09e9d8e3e990464c38d4a1a2913a4dd846e06a918a6478fd23ab937909cc62a103820200192b6032877a13e82a62db8b1a276935204e8bde61990e25d0942a601913a461827a4dc8d8e28f851e01d848207a814201882722d98b622d692e23c28a4b7b888c3412937509ec9da5358e7a0d390464c392e2219814e15c42032db827a4dc95ba2db8b1a0018a062308fde3fd937a4dd8c7208048c34d48d8e00192b62798b6e2818be2032877a0a98b1a2308b4e080937a3a79dd643b8ca632d83ca4bb8d460708e2e614420340c8cca37b964e0808d45230cbe2032877a0a984964de8e9e77590ee32983ca0fe8d3e31d92e1125d0323328dee5938d4a080c2022aa427b00192b6032877a0a98b6e2c689da5358e7a2928d9a0d3905609190464d48f024c392e22f789e63a6861221983fa48790e2435974244e945e461856a329894e1218d4a4ca843e1e592ee237933508bcd2200192b60a98b6e2c6827a4d1822e4c085961c393724d48be236089e612592c62ae986a75f449711a8f4a19e95664c6992a4de92ee3a78fd6423422f09e934634880064ad82a62db8b1a03284964b186b24d4959a2308d7e3619d3e4dc89e22a4905e39e92463529d2e3c5932a0f284424b887361e8822e4bb93366c881961339dd1230c63203282a623093721e18d1a3f58fee62e4d1b2f88e1a490923661795460c18eee0f28e9e5599379230c0ca4178e7a3699d2e7e592464b887361e8932a0fd933608b93ae6ea46b32f789e618ecaba4fb44972db8b1a1ac8f4a4c6860200192b61328b6e2c6846a559937a)) (q (ReplayFast.packedGroup 6 0x1e6c9ca1e64a3b0448c1e27289ee5ef8a3938bc45e04487b67454e2b30589ee5688ac655d4d9309887c654d4c6b0989bd122ec8ba1b94c6724c98b12efc3ea6a94a9b0448bbe2a6831e0138211301c23e7ae48ff23f97292dfce1e5929b39014c0522c593650d7d7ba11a95650d6c35e4d283592dec4b622b8a0705b9b25276ce86371904e42649173018ee51c7c3e66af463f37d8aca3679e79177cdc65df45db32c909d161c4220f0451304697be08544973328ac6566901d0efc16e19843af37e9d450bad7ba11a94410acc4ba66e427b5ee8f4908bc66e6c0418b5838e29022c86e60740530148a5101ac11a272997d014cb6e001808a2c68266276818a01485e64ad806a41f81b2459919a4dc93524c0936a36380d22f6822e4b185fe185871a4c6930e46f8df64f38e4a4de90367a9891e2a18a8e3ed8fba5648ec23c8879e58d422f11798f63c291d64c385ea4c6406b00192b601485e60628b6e2c689da02282664db806a4c087ca69284aa63c822e0ba85424da93724d48d7e4018bd22ac89e6385924248b91ce4f39d7e39292c64de845e3c29f760c6930e17d931a47581c637e83bd01ac0522db8b1a276808a09986321868f45014c18a2db8b1a022826600192b6014907e06c91664dc93524c08d8e27980d22f6806a4b1827a4da871a2ad91c246f93be47397d64f390ba4498e4a6e9937a4cd90361e789160ac88061448772120932a3a499be4239dea4dd92e20bbc83a3168ff23ce42b313280764c681fa1969d8509ec0064ad806a4b1808a0628052459930206c935203489e62db8b1a5578ad21199062203919a5b29d2e4c6867233392e2132930e4bb814e529406b062808a2db8b1a014907e4dc81b24d48bda00192b62798112117868663d979e46691d67a992ee4da931a4de82b232b88fa3f68e9e3e1405300192b60628b6e2c689da02282664db80524c087ca692811e08b82ea4da81424dc93524018bd256289e63608ab248c922e2348e2651a91424f392c6019806a392845e19e8f0a16c937a4c3931a247988e15c40534db80064ad818a2db8b1a276808a014937239e8c3a1e6968a4d492c627980d23628aba38793ee48c8b7e2f3946a1c3936a4c68d221c790464dd863e4b8930e053887e15c405313e818a2db8b1a276808a0998eca01487361dc932a3a484ba161908e37095a25619fa648940534db8d863b280064ad818a2db8b1a0228266014936a4018bd2386924248d91ce4fa954601b93f63bb84823a993361e7827a4b18abe75f91224d48142724427b13e89da0998f0a7e9930e30d848637085864ca40534db8d863b284fa00192b60628b6e2c6808a348846601493764b18fee0308e1a48d93ea5519ba62de9336396879e4ca93b25688dc216140532c682662768f0a5a281120018d225ee9e725398dea1e782ee014898264a418b2db8b1a276808a09991f64d1818a179827a4c084aa63c8da238c83ae15093724b18efa1ef861e09c936a4ca930e2ab841a40391ae78192e23948e8621790aa4dd427b06293462db8b1a276808a099861218a8f45062c0064ad808a47d81b24d489e64d18b6e2c689da0998b12003827a4c098f20478e3205093722f683ae4b18efa031936a2ad841a4039b324a890ba431942a4ef954650d918a2889ce226c8b8632b91a246a92ee47c924e12587361d499ae0629335125c9623b98f2a31a885e39a43af1a08e2d09ec0064ad808a47d81b24d493462db8b1a276826603483ae4b184964dc8e7a346834e4c385da4da98421cd8279176cd9a2ad8bce10685da3f0900242093761f19aba323932a12092e2216814e51c45db1068c4e2dc92a2481814e5f592e23b58c8e4dd427b2768e7a0d3930e06c935200192b6034984209e87c61eb91364ca93364fa848614ac4ce142449700192b60eb92c602291f606c935203493461df8d8e2f684964da8ab6106900e5138719125c08a47d81b24d48bda36393461df80064ad83ae4b180d22798b6e2c689da2c4800e33e955e34893763fd8496499925a551987a5f5918628a9b7e26c92e2468904647c8e523198f2d125c77e5148eee4cd8b963a7852a1c3937a24d93190ebc08a47d81b24d480064ad80d24d18b6e2818b1a27682660448f0a4c383ae125937230e8d1a17685de1cd87c64ca8486216850a60b8569125cb6e47d800602281b228183ae2c682662768f0a4c398f64d492b603489e64d18b12003877e3638bda125936a40396ce4de8dee146980a44998062e58b86473954e429918a28a819226c8aaa4688ce247c92ee0fc991e6458d090ebc0064ad84c213283ae4c6449702291f606c93522f68b6e2c682662768f0a4c398f604480064ad89e64d18a065578d2211894e612593760a4937a3a78d9138bc00663c84aa368853615087a613d8df6276826663d9f762d781c638b9e6d062d57a06251f72db8b1a276808a099936e4d191f618886363d1cf464c351f700192b64db8b6e2c689da02282664929302) (ReplayFast.packedGroup 6 0x4dc931a5fe8fc24cd8bf2132937a3a8850d016c0524c093622c693463d4935201692c603d936a1068ab62a6936e319937236691823f08fea400937a7ad9375460c0522c693623d4935203d936a1068ab631993723088a9a4db862a0348a5205392e24c892ee0b18cda10791814c8cbbe5b8942a4de918a6499d9d053cab61068be6315940234592a24c69436050814e464930e25884b6778518318a9cba1f187ae4ca933613387ee45dd54a4c647ef07583b60f08332233892a257933e460883e1a691761fb48070348d0e42e81fa01e80762014d0f03493be4fa9ab1319cbe6034900e36395aa4288a322cd993903dc0d24d88a5232f8d0e4dc80f635f8d8a4db90562b491aa77d996237192ee4cd8e3a0ab8df64c69956285870d03dca524d88d0e4dc8cbe18a80f64db90562b48d9a46a9df637192ee38e819637d91124c640f732f862a0348aba387924248d963a4fa8bbe76880f64bb931a13382c610d8c664cd4d0f32f862a0348bf236381ca4db8ad23438fc23f79d6a4de83ca10d844e37b964e4bb92e206591124c68b2219193364c39ba60539321444c4ca4449dfd343cad23638bf218a80d2644931a37d8d0e42a843611392ee4b88196364930e1919a724129376022cc5e02250ab2b48c1632f8d3e75a8c4e6564d93219814e5384d0f2b48c1632f862a0f283ea1bb92ee4de82c6319933613388d73a89809072cd8e18a80d24028aba07288d1016c0524c093463d493524d88b1a2948112016936a23593723088d0e2a6936e36698f644890a6427937a4ca930e3fa885a121861255889612a6c0d2362862e4048a99235c0524d88f524d48be60448a524038d924db98f642a83f22358d0a644931a407924e492842e111815a4bb92e24c38cb2184937a022901a4dd591336380d217e84ca1469116645914201e85b1235cd8e2f981120348b362cc8c5658592e24998446055980661e954228a85e601b43f30f2840a0fc92e223592ed42acd8e2f980d2483920a601987a55197a27339bd64dd932a2cf84ba28a806e17986124c3815a22f9b25343c40a0fc92e234392ed364cd8e40380d218b8a9b2ac9812072c086072405b04480524c093463d493524d88b1a2948cbe3058ad676a84622a68fc234f805a4dc90aa070902a4108d924db92ee4de93764ca8d8a18b88ee2189912386405b3138fc24d493464c08bf2363805a4db995b412937639597a2421d5a63cb405b4c093523638eca3f080d24d18e0e18b8dc2386805a48d93364fa9ba53d4c0524d88b1a29489ca06c89ee38a8a3a1e69d663d4936e4da92c64dc8d7e2ab862e401841a030908607e8076072443f2b4868210f9959070cad610f81c20848d4a34f81564108ca168dcac653357b7118864e6c484f536fc9ca27b812636f516f45b83054e9cbf661791ce4e9830933cc7d2308800633c43235ed80420c859db0ff8c5623c59bf27b81265f459bb27b8aca508590b2fe99ba43890ea61e990966ecbfa0c2955a2d09e65652ca2a2cf99e964bc9ee5ef9421646c2960f78b2d645cbf2449912a473990b5a698ff74e8a292d7cb5e30c449b13684ae12658e73aa9d05539ccbe2b494e5631cdfa2c856e35b88bbd58dc7ba58d569739b88c65a5406b27b806962ec9ca0469d55539d06236694d65398d4962ccdf61949a71625d05a3668e7e4918ba674151df6a78aa6477588f09b9bc1501c8c66bb492f32f8eaa40a8dfa3c09d5a3eb8e6e24b416f05b88c6501586b01c82f95f6cff23bc57a33959bcd566c6866b88d9a4169599570cbf603395c15e7c1561159f055dfcc82675572b0fe9c355abccbe53590567658d3a7578ca15a2d4d64178daa3c5567b12e9fc158dc4ba39f9fc1583c3fe70d560b22586a957fc2a22cb55c3483920a61e974228895bb0208b2d56dc116001866672881c65c0547f32f94d62b5947d566dd7a3589c9553fceb274154e770e925225f9d95529c11636a84aa00187c2670921a7f8547f417846a352545f0709a4d511c6722de544340d8dee50b9a3512bcd5235584ad508c9ca04996094fbcbfa449912a617969a0c283062d1829269d8ee94eccb460c053af30389ee6ad534b449912a617969a556527b30389ca27b9b81493c65e76c408b39580893d4cc1e27289ee7f6405b30582d2625831e419805a0158f523d38d79492c65e57f52270f2896147dcc22366905a75d51f33739b3539ac7d239a51d7355942139ac45e63d86860448e6a58751bf1199ea146bc07a28851ab46691a32b4905675a519b2b48cbe1138ca26aa51233668eaa37b902676250ab4159da9429cc2239f82621f19b923c3509f373867605695c1426c11200184aa1a08da279f8c31407c65e0719ef13edc6aa1b84f4b12e82623a24f470569e0d33cc4aa63c8cf13cad8f230789ca6e84f233079ba13c2c79e4794efb33a84ee0b0432341783213a2ce8a66f4e6b013953533ccdaa0808cf26ec43231f48c2255a8bc20c84e33117867a1f295360139541)))) (q (q (q (ReplayFast.packedGroup 6 0x12a98f23ca93520f4934605b87360c593721d4825a4cd85e6150852e36884da4db860a4c643170f4816e1cd93460148b1a294805a3ca935263c84aa4d880063088daa79790a614e932a130873a0c593364da95fa65984da2f9841e0958fc24c692c64b88c56500425b1cd98f212a80524d887521da93364ca82d231a9af20f28c164da825a4b180c62ad84d24db8da2150853a19484c245d425b63c8c6a0f280524d88c32096936e4b88ab27e895890f4c0522c68a520168f2a4d498f212a93624598cf21f28e324db93724b18d822ae8bf20f485e61838626150931a4c384ae599932a4cd9bba4018fd64da937a32f8c16119880a5fe43d30318aba2348e1e021807a490922e473963a4508a1e07c81fa16c89a6050931a0188c0a09592ee0f492e105bc0522c68a520168f2a4d498f212a9362001934605b937230887d636a9e5e14e90a617984c24ca83164da8be610792c61068ab6134936e42b92524c393762169555134cab610680c62f990123889242473954e58e8d1607e8b3246b441f1798c3253b864e4db92ee4c690122ac81a216c952a38843171798daa1f58c224d896e65ed937646a92c62188e624db8aba3ff8f325b48e2105bd3460148b1a294805a3ca935263c84aa4d88eca2fc84fe4b18a3a35f8d824db84d2179861e181827215085364c3931a2ab8a822b48a8a2a18a8e1e987be3739c224da93364ca8fc2106816e4bb8522237937a4069376227941a78d416f0b1816e0c5841e2f18ebe3e49bfa0f1416f0b1800648583c21c2892a170906a05b8341134c0522c68a520168f2a4d48a3a360936e35f84fe4b180c663c84aa4d88e2a4da841a4038ab605392e213492ee2ef995650a931a46286525f985421e99335134c2560b18cda55e841e4cd8c6a4ca87ee4c6819a134935938ac0522c68a520168f2a4d48a3a360936e35f84fe4b180c663c93620018cbe2b4984a79092ee4c383ea0658e2a3058d924b8844e31a8d3e4ca8c4e3208e5e216981e4dd4a3b0148b1a294805a3ca935213f92c6031936223e936e3688e2e4da8ad209c8a3938bc0c6106900e2ad95aa4558b364284a3b01680524d88b1a2948f2a4d484fe4b180c623e936e3688bf263c80062b4984a79092ee4c383ea0658a3a38acff63f78d034dd8b5f3d5937928ed0aa364844e4b848fb2fc86364028aba38685db4e392362cf96c513fc0522c68a520168f2a4d498f24d884fe4da85da35f8d824db8c3263d909a50987a61ef83f2407924a37193364ca842e11181424dd92ee4b888de3d09e35176c05a13f936a40380524d88b1a2948f2a4d48bf263c84aa176879a4db8da230c98f6426942659c87be37193364ca937671195a6227479b4038bf215f86222ac8a8e4c38e1654e92420f291ce56a8a1d176c05a13f936a40380522c68a523ca935263c9362143936e36898f642694260fc901e37184464dd808a4b8450f4038bf22ac8e1a490923647395462878b3e58544ff01493622c68a523ca93522fc98f23058ad676a8b5e1188fc24db8c6a6c48d8215f8e1a4ca93864cd405b01493622c68a524c0805a1cd850e4d185da4d480d21e693720c884324da92ee2f988fa4b18ab60fb819638a81fa34090b236284fe4508a3938ac5e618c91f64db4d032ad80d207e90b242e90c645093be55f8a2e171808628ed36e16c91f6196931923ec11238b95da4ca82d21cf93351e6c0524c085da4d493622c68a52001875a1dc8bf236393364ca82d212e826238b8e8a4b19376395879a4da8ab63fc8c52227928e4a1954e5518d163408ede0f283ee3298e9a3be92ed1e6cc161199861176c0522c68a5230789ca27b95a21e69d664dc8d5e35587727029329143c05a1cd80524c093622c68a521d8877e1d2932a4dc93360988e7e308879a3ac986257e93526158f0e0f280ba0448fc235f8d9a4b1936e18a8aba385981203dd24201e93a9016c0524c093622c68a5201680f64b180c2143935228e936a2f98ab6475937230887d210c92ee0fb819638a8d7e36296ea4db937647d9a12179865a3a68eaa07e931a4de90b223e8fce1764e2b1f48e2a538936e17991f5475c0f64b1850e4d48a3a4da8ab601493622f980c22c68a523638e2a4db94e217985fe185931a4c38df63028dce2de92ee4b88c960fb8c564558fc23fc8e3e4759375455cbe656a9155538cab620183ee4bb8c0a3c2d31a39ac19a4444e2b2ad85c618c8f5128ec0f64b1850e4d480524d88b1a29491be0c8936e4dc8d8a2ae86322fc9181143c0524d88b1a2948c1e27281b227b95a238a879a759936e4da937235f8d5e35585c670292364ca954655b40f701493622c68a520448a3a1178e2e4d48f464ca930e12180f64da8be61438f0a4dc8e6a4db93233628ab2460ce1e3d4cd0e48d4f0b36393f6446912a51a957e15b958a050936e1a19541143ca5218685ea4db901e4c640f729481121178f464c380522c68e2e4ca8a3a4d4936230591be0c8827a2b59daa3c2936e) (ReplayFast.packedGroup 6 0x4739b760be404b0149302096934601692d64d88b1a29480060e2936e07593720128d9a539905a4d4936a2fd896e2a092c61048ab66a491526ef931a1968df60f48e3e6d18a862a38dce4dd854e3f384f22c893792a0ca5263d86867a9973a4de8fce4dd496f01692d601493622c693020e2936e29481d64dc804a4d48bf60969346539936a4168d9a06892c604e84122ad9a924549bbe4c6865a37d8e3e6d18d6635a93766a39c050f4c65a5bb41a301692d601493622c68a5201293522fd94e64da905a63d8686566924e765992a7a987a24c693764bb937a4cd8c5206888f644241d70e2936e096934601692d601493622948bfa0758fc20f49352363896e4da8fda3fc937a4dd8dee3719dae4b1841228fcab6201496f2038ad24c696da39a92c50f4c0522c68a5227b93ae2b28d9e4da9d3e3f68ba62e794424de41d70e2936e096934601692d601493622c68a52075935236385de0f287064b184124da8cbe76e880e2b48ba24c683d2444470701692d629498f61a196da64a936a0f992ed075c05a4b580524d88bfa0e2936e09693460328b1a29489ee01a93ae2b28d9e71d92c64da9d3e01180421048ba62e794420f4937a1c181d64c685b2454914661797d65838b2e301889e4b882a24ca937622d93361e29711075cbfa1968df65ce8aaa4dd81d6314889e4bb928e55399051c1c0ca01f84ca2cb931a436865a5f5973a22793750e2c25a4d1805a4b580524d88b1a294838a4b187064dc896e28f93522fd8d8a2ae918128fc0522c68a5268d94d2369936a28ecffa3f88a1f4dd9c824de496f29480522c6936201692d609693460e292c61c1937225b93522fd8d8a2ae8f52386496f01692d601493622c68a5268d94ce4da8aae2fb894710485c11c1c0ca36185623f090063f5936a4de8cbe1c1912644a985e55f991a38792ee2ab8aba6a18c0e4d447073619da26e9931a6319335158cd862fe80ca386924248d985e4fa95461468ef201f93b10e2c25a4d1805a4b580524d88b1a294838a4dc947e62e936a4d48bee4c8438b096934601692d603280524d88b1a2948bfa361838a4d483f23f090063fb8fd64da93764de8cbe11a827a2b593c2352931a4b88baa132945e1c2841f0f392ed0fccd86386924248d91ce4fa954601b98fd0e2cd8601692d601493622fe825a4d180ca2c68a5249e97be4da9006386924248d985e4fa871e76892ee6139319096c05a4b580ca01493622c68a521de825a179862e18a861217e936e4b1930e4c6806a63d84b6373815a1678df640781c6493935220e97aa0f28fc235f8d9a4dc990a278808201e8aaa3298cda33592ee4de88ee532425b01692d61de80524d88b1a294825a4dc841e4b1840e0e2936e0128d9a4d48bf61c1936a2ad9a9242f91260fc8fc23fa90024de937637b9d9e3358eaa3718e6e2338fae3c1894e3c6883a4cf8f6a20f8c964ca84ba1e5826e3ed43f3103877a0328e820fc896207f8076066883a050850a4c684821589dde4c34707366840e1de80ca32f90562b494d634e91224de87063f493763718c8238e92e22a58df65ca83d24c690e2132896d1c1cad2448937a1de87064c684ca202c8ea53747072b491224de9056366877a37d9e7a38e9d8e4c38dc63a68eb24dd933621a82a213387050e2c41e4b1825a4dc805a4b5877a014936220293522fd8389202c05a4b5840e01493622c68a5268d94ce4da8aae2fb9012170ce226a49241107c25a4dc805a4b580524d88b1a29498ba4d48bf6107936e63d8d9a170936a202892b3fa9002340480b105877a1fb931a13294de23388ea76793791c2c0ca1c247ef3668df61979e7a765930e4dd8c523b5941a64c45c31de80ca41594d6757924e44892e24c6937a5ca84ca23a914e438441f2fd877a0328d8a2a6936a32f8ad6535841e11592e25ca90e260195f2768851a386931a1338fc23f993366319379107cd8a3528d3e3f090423138e1a4dd924248d923247393ea5f5806e7358f2d096c05a4b5877a01493622c68a522fe825a4d48d8e107936e17092c61038e2e177936a3f08fde32f937a37b87ee4cd8b223c247ef1de80ca0a884ce28f45c3014936201692d60969352107936e363877a0328a5263d85c21778fc2493931a132870b146912661795ba4e945df36380ca642934a01b45c3014936201692d60969352107936e363877a0328a520f2901e4c684ca644851a25184ff5f89115107cd8e2fe877a032900a386924248d91ce4fa954601b9949096c05a4b580524d88bfa1de80ca2c68a5227289ee09692c6103816e4db93ae2b28d9e4da9d3e2e783d2107931a13285b2454914661797d6301889e4ca85de4dd441f37d8aaa07592ee64690da5d097d6461889e794937650b93790fcc77a3a080ed0f4c1920668aaa37d931905bc77a032816d0c5c07e2cb425b01692d61de80ca01493622c68a5201a927a5ef811a4db936a0fc816f4028d864d28e1a146924201f985e2cb405b0148b1a294805a)) (q (ReplayFast.packedGroup 6 0x4da93764de84f24b1860e189931a4c3891e19888b2266814211090de4bb415b01a85e601284aa01692d605687360ef937236a853268185424b1804218d860e4d1931a13693366a8850d0efc15a1cd806a179804a01692d601493622c68a521e087761d793464ca93360d292c664b84f268193524da8d7e3558ab2385967a49092e255399d90d2c5e618386264c6849a4c3415b01a85e601284aa01692d601493622c68a520d2937236a8dbe4d480ce2fd815a4d187f272a87ce25692c64dd8532010803e18386264c6930e136858a4cd9aa24cf82a24ca869a214823e39898861af415b01692d601493622948b1a012834a4dc8dbe4d48bf60338daa01a85e612a863618892c64c3811615f99c20568aae5ee932a550936a08f83ca0c290ea50d8d163148c564dd94064b8434b01a804a12a805a4b580524d88b1a2948bfa0d29346144936a153935227289ee508992e0498aae4b18626104930e6a38d166768c524b883be4dd454f2fe80ce3608ab2385938e48d8b3e5519f8d144c34a4d1805a4b580524d88bfa01a804a2c68a5266f93520338d8213c92c62ae85da38544f3045964611a931a3d185f64c3434b01a804a01493622c68a5218d92c664b857e4d497ba360879a4da406b012805a4b580522c6806a0d284f24dc8daa153934672a85124dd8ffa4da454f1cd87661d38fe63ff932a4cd937a4dd8e7e40544f30d28fc201a8736012805a4b580522c68a521e087761d790063fb8fd63b693464ca93364da93764de99be22a91de4d49fb24bb92c62ae8b7d0d2c06a012805a4b580524d88b1a294834a4d184f24dc8daa36f87f272a93524b193762fd8aba388924255385127049369144d87e41794d64cd9246143c7424ca44f301a805a4b580524d88bfa1d7933613c92c602f850e4da8abe1048e22490985e553963a23c82970a581f9143c05a4b5806a1d7933613c92c601493622fe834a4d1804a2c68a5232f99be4d48d822ae8e1a2df88d248b92ee021807a45084420b78cea16c931913cc34a4d1806a1cd804a12a805a4b580524d88b1a294867a64b81163ec9c664d4966635f84c2033931a386922e45085b2064807a5a398122ac93690d2c06a1cd804a12a805a4b580524d88b1a29487661d387824ca93364dc8e7e3ac8daa36f8f0e4d48bca53580ce4da84161348ab24b18e220459672490922e14e931a617954e45084c234585b20a5cb3a61a406b01280522c6806a4d1834a0a5937236a9caa4dd8ffa3f2936a4de8eaa70342970d28fc201a9346012805a4b580524d88b1a2948bfa4018fee3f5936a4dd937a66f93520338d820a592c62ae82eb38788d2490808245e429729480522c68cbe012805a4b5936219e811611a8ad608b82ea5a3954264a97fa4f0930e3138aa605092ee2e992e20a58fba08c83ce47b890a215933d0d2c06a4d1804a01692d601493622c68a520d2937236f87f21f39caa4d492c64dd80ce2fd8aba388924248c985e6a497d664683ca10492ee4da8cda41794d65a28d423948c4e3cb434b012805a4b580524d88b1a2948bfa09e935227b942264b99be2ab92c6251936909ecbfa0338d82386924248d985e47395463bc8b3e2d19b7a28a406b01280522c6806a3f0900a3f98ffe40493724de93764da8daa3aa8e6e7d8406b012805a4b580524d88b1a294806a4dc8dbe4d480ce2fd825a4da81c24b1840e2ae85c1096cbf61058ab23889242617954e0d241c3012811601692d629480522c68dbe4d480ce36a84aa4d88cbe5358ad607094a656d92ee4ca930e0f8829621698a22cb406b012805a4b580524d88b1a2948bfa01a92c602f840e055935227b94222ab85c1068d242388415736088f901ac05a4b580524d88bfa0128b1a294992e4d480ce360850e386936a490923661795465ca99ea55697a24b88e5e0f293760558c824979329012c05a4b580522c693020969346012827a4db81a201a87361e1876e4dc83d36259329068c5e60148b1a2948fc2068937236694e66cd936a3738a824c386164b141a33f085e6294805206892c617f86164c6930e37d880e3738b7a69c936a38f8c962a38ff235595924dd88b240841a329498f65b69ea64da8fda4de406b09e936e01285e64c0825a4d18a5201a93720688d9a41692c66cd86160e2cdce4c3406b09e936e01285e60149302096934601692d60329362294806a4b185fe185931a4c3880e18f8b7a4da93524b884122ad8d8e315915501ac05a4b580524d88bfa09e936e01285e64c0825a4d180ca2c68a5201a98f61c188ca4d496da7a992ee363936a4de871e32c90ea50d969a57a8d0909ec04a17980524c0825a4d1805a4b580ca4d88a5218c861a18092c64c3931a08b815a09e81c64dd936a1448c523fe8bee4d48d8a2ac8e164e392322cf97d63cb404b0149302096934601692d603293622c6804a1cd87861db87564dc932a4cd8e7e58d989661f8eb27f192e24db936a4d482320ff8bee2ac8d8a075ce1e490985e) (ReplayFast.packedGroup 6 0x4ae89d60728dca37598be7ce93167c281420ef838e0708bda4d393064b293124b98ff6034862a219939a15c8d2244f92da61782a677243bf66080490e3c04a0728dca62f93160509f0a31b89d67ce8dd6293934e4c192ca4c492e61df862a219840243242531008d91072c04a29381ca4e5804a2939c2e4d341cb094804a29381c24e58bda001804a29392ba4d393924c192ca44c81c9094c04a31b8b1e29389d60578aee7ba94563589d1e4e581c20948d8e3609309094c1c22f680060128a4e4ae800e4d393924c192da4e6913218b80d20a98e1a490923661791ce551830277298ae6c1825226c91a643341c36688049053c0060128a4e2828b1a2759492010957101cc782642406b37c9a71012c00601292b5016cb26289405345595aa2ff404b0148b1a294804a01a936e3688072179805a3f09b363588dc64dd814e4d183164da8ff23f393724de87ce639414f01a936e2948072179804a368805a3f09b36373930e053861e4b1405b01c805a4b580524d88a522c6804a01a936e66e93522fd8da207093460e39dbe4b193760ef936a1048ab63148d1648197d610f889e3cb87364dc8e620f4443f48297422fd80ce75095c10efc5e6418880e6cd931a37385f24c341c329480522c6804a01a936e66e935201692d64d883be1cd81c230c92c50efc07201692d601493622948b1a012806a4db99ba4d48bf603383be4da841610f937631484a24b18ab65f3920a49895c1128cda212a8116427930e17b8ed64c6928e59c985e57f933510fca52014936201692d6012806a4db8b1a66e93520338bf601c83be4da85e63688dc66cd903e40693724de843e4b1860609c8ab64c68a8a2a385224bb8cee4cd82a22388ea271b9d4d10fc072012806a4db8da2294811663d909e509930e17b93190efc5e63688ad259382724de92c6045909e10f979e4c392ee4b883e223b972a2199a0901cca520148b1a012806a4db99ba4d48da212a805a4b5936201c873630c92c6070934619f9dbe150937601083be3f083166cd936a3588ff212894fe4dc43bf0128a5201a936e0148b1a4d8805a4b599ba4d480721cd8c324b181c24d19dbe4dd8bf603383be4da8ab61048c52345920e481942a61e97d607e8f2e01e8b3e28843bf01c8736012806a4db8a520148b1a4d8805a4b599ba4d48c324b181c24d195061309dbe4dd867e36894e6418880e4dc9b364c68e563588dce066930e16c83be1fe9145070c7362fd8da21d9874e1e0932a4cd937239f8eb26109f923c1936a4de8fc240f8ab614893764bb8c52500965e4c6407301a936e01280522c68a5201c934619f9dbe4dd81c23f083164da8ff23f393724de87ce3aa9d790c5d4e62b4964e4dc8fc64de41c30128a5201a936e01c934676f93760e392c601692d601493622c699ba4d48bf6070936a2ad84123149a92345928e5708b3e3cb41c30128a5201a936e01c934676f93760e392c619f805a4b580522c699ba4d480ce4d88cbe53990622038ad24dc92764c69a7270e8e563588dce0668aa62ea930e07083be3cc928a4a395e6617831616c43bf21f88764b8932a1ec96790d2c19a6a481fa45490ba16c97420c541c30f283de68a92ee31383c23cb88ce5d2928901cc05a4b580524d88a522c6804a01a936e66e93522fd80ce36880723f0814e4b1840e0569372070936a3fa90022ad937a4dd90be37b9d9e3358eaa37188ce3eb9c222538f1a4c388424cf41c3368815a4dc840e3f08cbe2b494d6448996634e937a4cd8c4e3f482a24dd9d4e3718c824369c224b893e24c382322199cc9056cfc23fd8fde40393764de936a3718dee2b48e39053cfc2012806a4db8da212a8a52001811663d868278e924e37197024dd8ff64dc407301692d601493622948b1a012806a4db99ba4d48bf60338da201c937205692c610381c24da814e2ad92e23a090be07e8962066834a4c6937637d8652371903e38f41c31038da24158ad25359122659937a4cd88e20a8895e5039d4d056c0724dc804a01a936e368805a4b580524d88a5204598f642781c230c86824c3936a1f09d96105932a4dd885a39883bd01cc05a4b580524d88a522c6804a01a936e66e93522fd80ce368815a4b1840e13c9376371850e4da8ab63a081fa01e807275390e243a987a50d96be288450f2b4904a5098e3a4c68dee06694c64de44f30228e564b8834a126c9625068f310d2c4aa20e886a4c3866a281415b01692d601493622948b1a012806a4db99ba4d48bf60338da212a811663d909e1a085364c384c2056936a105834a4dd886a39583bf314981d0d2cda237191ca509937a2029319056c43e5e792ee4b883e25ca8866628406b012805a4b580524d88a5201a815a1269346143937240183be4da87361dd875e13c932a4cd834a4b1450f294804a01a815a12693460148b1a36a87f272a92c64dd860e3fe8fca4c6936a4de94d624b449b18d90124b1936a2b5857d0efce123f085e62fe900a4018fee3f59346))) (q (q (ReplayFast.packedGroup 6 0x4c1878604792ca18c85623f08fd63fb939e6b69399047c04a293804251293063618ade2c5937e27580060579efe21c939a3548fee3958a7e3bc8c4e421404f0138089046c4aa36898f235e811a10d811e3a58c7a4129a8a4be8d39047c00609887be73b854214e865213d411b2c5935e31a8e95022c04a29392da4e481b24d5404f3838042001804a29392ba4e293964b68c164d5944a5688ade4c197d26c38a463618bba2eb92e601392ca0308632022934e53e95d24e7933a3f59ba603bd516386408b18c80060128a4e4ae80c20108b164df939636191324028402386808a49092364e6963a4fa9456146814201d81e9013c04a29380426c392e62c5937e0018c164e5815e29c84627bf9f1a59b82121cd9b96697939a179934e1f78fc2419808a01383d64bc404f06f893a38184ee0ee8fbe2c38731010c0425638049010c042001804a2938a0a2c692ba275804e4c189c607083be03b8e7a16587f256b938a4b28dda3788dca29e8bce2ad939a4c493920478ffa18992da3888412490954e58e8b726d29b3a07e8c5a4e792f206692e624884264c7864a77340ef0128b1a293804e4c1800628289c607083be4ae89e612a804227593962f680ee4e2811a4b28ab6048939237291663688dd265e92da35e939a4cb82a61048e523fc87760c190ea50d969a6299ce1048d3e635191d1046c1c2012800629392ba4e58bda0ef89d60579846522811e0898b624cb92da1dd82a60c090e257c91d26b3939103bc0060128a4e2828b1a013930627181c24ae93962f689e612a8042692965239d92da4b293922ae93e623480f217986264ef931248d81764ed8cf6385404f010804a2c6800629392ba275804e4e4812207080d2046939639e97de609834e143907e4b2932e4c4938a4b68ab61db84861858bce1049d126a490e2449942a142807603b411b001804a29392ba013939204881c203480422c68bda363811a4e2814e4b2871a47097d605c87361dc932e42382b277a92e60bb939905cc0060128a4e4ae804e4e4812207080d2046938a3638bda05392ca1c68ab60108172201944e17986163fc93124e681cb05d84b64ed4173001804a29392ba013939204881c2034811a4e28d8e2f6814e4b2871a47391260108b1a0f284064b9817232294466e393125e9932d053c0060128a4e4ae811a4e2804e4e481220708d8e2f680d237280422c689d65779f3a4b68c8a32182a61e192e64e683fe3fc830643b90ea2e19436637411b0128a4e00192ba013939204881c23638bda0348dca0108b1a4768dd662f81ca4b693124a09f0a4b282a61e1861605092e60fd83060a290e201d986d013c042001804a2938a0a2c692ba013939659f81c227980d2362811a4e28bce2ac8a2e4ef92363878e161868ffa4c48e724e6411b0128a4e2c68006282804e4e5967e0708e7a01092ba2758c6e0e99d1e4b286b24b6404f001804a29392ba361814e4e281de4d5804e04692da4b2878620a41df2f48d8627980d22ac8a2e5469c29053c0060128a4e4ae814e07089e62f681de18e92c9077c14e0708bda001804a29392ba0348b1a31b8d8601089d605781ca11a9efe3788d624e693127478fee18692da386878648d93ea5519ba67688eee6c1933a4c78e9e4cb890e195939e1e29b1d046c0060128a4e2828b1a2b9811a62489be3578b5a54b41cb012815e7ba4123001804a2938a0a5428b19013c0060128a4e2828b1a27582660484043001804a2938a0a2c681ca59f8042077938201289d60998d1a29d811e3138c3a5c1968639e81c213c804a29389d64c1938a4b9939a2f3840a21b90023ce928e4a4954e4648d162ac9392609834e4cb93121d8991d010c04a2938b1a0018a0a072967e4e0850e01289d639e9f22010804e0898c2a4118c6e1759d1e07084f20bd8daa56b9f1237680060128a4e4ae83be4b992da4e4932e4c4939a2f783fa1d98622788940e48742f7001804a29392ba0f493064b992da4e4932e0a9877a0fe86b20bd862e4b297427bf91867889399143ce7a0128dca62f89d10f4c0ce03492d1072c04a2c681ca0018a4e0778a0a27582660489382099804a29389d60f484aa63c811e61199de59881424e5804a29384f24e291324b292e64c4900e106886673f43d30128a4e4e58266001804a29392ba07084f22f6938a4c1913236381aa4b28ab618a841a20141ab001804a29392ba275811206a9f1a54b93124cb8482184885a15a982e4fd4223057811210b8af21978221072c04a2c6814e072958e0128a4e4e581c213c804a31b800629389d644c83d23728dd662f9f3a37493124c59f0a4b2939a18781424b9886a15c941e7b844f301284a3293934d0f4cbda001804a29392ba279939236083d24b286362ae88d10f4c4aa01289d6293815e5229f760479eea7bf932e4b992da378939a4c48e5a188926d0efc0060128a4e4ae89d603380c64b692ca057811d072c04a2c6814e072958d0e3ce862da41cb0128c6e0018a4e) (ReplayFast.packedGroup 6 0x16423f0108c12001804a29392ba2758dca6098d9a4159fd24cb99624b9885e4ce840208f8ca62ec8cc63308f024bc939e39b819623782ae4e68fd2532423f0128a4e0109056658933a2758dca7f492e6609932e2178d9a62f8e4e1798b164df9aaa77d8c4e31e92f24e688de398894e5068f3d076ca0e0128a4e0108b164df807e30480064ae92da2fd82664e48aba076930636a823e4d386361039a924908e223ff8fe609bd39a720939d08fcdaa0128a4e0108b164df8c1261f905e7039c8e4ce92463a68eaa2ec939a4cb939e697823e3f283ca110830a4bc90d623d9be9076cd8a07642670128a4e0108b164df92da01f81e630489d6372982636698be4159fd239381764cb92e6179934e21783f65ca90e25d0913a46182664c193f265986524c4933a630931d099c04a293932e13e813a7c49312121856905dc04a39d8175081cbc672e8d1e55a407f001804a29392ba01f80ba06692ca08181e20349355078d992012419b0108c120128da66c2407f001804a293819a4b2934e7ee81e24e49356081804a0579efe29380422c5937e00192ba4e693063ff8d8a18b8e1a490923661791ce4fa851a01b807e133933a09992da04484621eb91e5099cbf628a8b420c042070108c1200184aa36a811608187d608097b614e41e30128aee0108a4e37281e211893a1081c04a2bb815e0108c122c58a4e001984604594a60a18c7e1158d3e7c082123319ef9078c04a2bb80423048b162758a4e37298263669e3e4159ad27f48e4e4e882861f682063ac989d066c0423048b16001804a29392ba61f8322417937e4b292da0579fba5f78aee7bf846a70093926a19a5e3298bb233098561ee93564e6933a4b992f24e7932e2fd8e6221e83ce3f288f63cc97d6443417741780420c88c120128a4e3728d9a62f9ad26998e3a25f865a1bb8e09055c04a057984630c86820c49f0d046c04a05d866101dc1e22e98b9e3e7404f0138a0e0108b16001804a29392ba275937e4e5938a2fc811a4b680ce055934e066939237298be7f48e764189306363878609992ca04e8076179861617f8e4e4c4931e12b828667740770128a4e2758dca7f492e600192ba03380422c5937e39d93061e1811e43895e650a83f636398be1c285de6ef80764c781ea7648df2050939e6518fc64e642670128a4e39d93064188dca0108b164df80064ae89d60579efe7ce868e1a19d624e68c4e0648e560778fc64e78df24c797f2094c4ca4c485ea73a41df4218ef1066c0060128a4e4ae80ce0108b164df8bf2360819a1e187764c1932e59492ca05c931218980f60fd82524b9417305c804903dcaba23480f6387419b36080060128a4e4ae80ce0108b164df8bf206692ca2ae81da4c181de4b990764c486260ba41df0128a4e00192ba0108b164df8bf236081da4c18aba03383f604790e250a987a57c9d7e3858e1e01e8fee18981ee4e693120508661076caba033863a18c808201b917a449419b360804a29380422c5937e2fc80064ae815e7bf96524e693063958fee0fc8ef2179861a49693125f59ef620e8f31055c0060128a4e4ae80ce0108b164df93962fc89d644c819a4b281564e48dca7f492e607790e2436942a44e97d6076930612a8da235e8e52099939a3fd8c5e3cb4267368804a29389d63729fd24b998be651904a5db814205d9a8a4cb9312179885e15c41db10380ce2938d8e18a81da1c2939a01d994605081e9066c04a44c800629392ba03380422c5937e4e58bf2275815e7bf939a3958ff606693923729fd27ce92e631381de3cb97d6436419b0128a4e0579efe4e68ff62bb80064ae80ce0108b164df8d8209e819a179862e4b993061159f01094c26e52641df44c9729046c04e0128a4e0108b164df80064ae93962fc938a30581de4e482664b280c604694fa11991664e7935e5d896ca4c1939a3138bb63638e563f18f2e72e92861cd96c5046c04a29380422c592ca2758dca7f492e662f8c164e5934e44c82520469305094cc162938b164df80064ae862a076939a31e99464129b5234e81764bc8cc24c481964e78fde09441db3958c5e076426701298be0018a4e0108b164df92ba4e5815e7bf846259b95de4e69f06197934e3fd93064c7913264441df0108c160128a4e2c5937e00192ba4e58bf236081de4b280c62ae82664d394fa119939e3f58e164e392362cf95463bc8ede1cd8ea272e82d24ce42670018a4e4ae80c644c8155077c04a29380422c5937e05781127c68aee7bf966e6c3932e4e685e64b98e5e3fb887a38696d23cc41db18a8ff621b8f367b841c337c81da13b8429066cbfa5ca96565e8411f0fd9c61013c11e01380422c5804a29389d64df93964e2939237298be7f493564b9944a3039fce6bd82324c192ca02e804600f83f65d7994629f8a56394939a31390da5f58f2e3cf8fc23fd887e712838105cc17637892bd053cffe0fe92dd047c04e0108b16001804a29392ba4df93964e28bfa4d5944a3038ade)) (q (ReplayFast.packedGroup 4 0x3728d9a2bc9f3a5c38c9a39b9d9640f9c7e48a405b2de9f11013c04e016873601080060128a4e05d92da0c89fd64d38a0201b933a1ce874a4cb807e07841770128a4e0108c1205d81e236a819a4d387661d3932e4869339066c042304804a293987e417933a49187424cb41770128a4e010877a1d5934e61f933901fcdaa63c90a501bc0423048eb20b48205016c04e001804a29392ba01f805a02e80c60669355016c04e01f80423048b16001804a29392ba275937e01693567f58da65128ade6b292da078803e515939a01b939218c81764d3840e3ff81c24b98c7e6918a7e4bc8de264693125d09e49070cffe21b814e3179a7d05dc0423048da60128ade74f8bae2788a4e2c5937e00192ba61f905e6a19b6a4ce92f20f282a213381960ce406f0128a4e2b78da60108c126b2803e515939a74f8bae2ee80465129fd601f81e600189d637298264159fd23938176680975e7638a7e4cb9a5e4b985e64d387da3948c4e21783ca11b981e0708fd24e7405b0128a4e0108b164df807e30480064ae89d607683224d3823e4e48aba18d805a4c184aa36a98f21f5966242996e64b9932e4e6887a1008e623ff8c5e607405b3628e1e490923647393ea343806e) (ReplayFast.packedGroup 0 0x7f010804a2939826200406f2c589d62938006)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(5,309943947955240559853186053),(7,3027142944406796274693),(14,56466564),(16,109701),(18,104581),(19,59050592),(20,158749377099190765113715998728),(22,583799728352668792320495749),(23,2337917132315458615941),(26,9024755122397359),(27,603185218424481995083290757),(28,310057376930261280256700936),(29,18496108388843239551808623361313153551493),(31,4494077950137553541),(34,17880354840),(59,20426894135344),(60,3027449434990085419537),(61,534588231094933637042183),(70,17411977073285),(71,2584726907062801670664),(72,307508152771819171757166988296),(74,4185826427298984593),(75,7508385777398417),(76,7332188635878033),(77,13838564283033),(78,13766483845257),(79,4060570131916726926),(83,2953734831915554322969),(85,16584116871813),(86,4349647067455746625),(91,572450118981553198477831),(92,13287197856389),(98,605507027164148764008480),(104,29429145575472),(106,1413847163505803030569),(107,4005894303004566151),(108,63279769),(114,8915759581452933),(117,140139097317164811552537186311),(119,1182847685825561407544),(120,44108328),(125,2510795638902516621838),(128,8773026000998533),(136,4348694884352598661),(139,17411977060997),(148,974395790932491080568839),(150,310019533434793720310411784),(155,4493762875503475836),(156,2227019333937924432401),(165,177808028999193867923931942621191),(176,8668642998304409),(181,3429222240865304199),(185,1012415939469413929521287),(197,583766764364234549914305149),(210,109144619153141761782633992199),(211,8777708600384133),(214,687596964459409914908916250),(215,8987505407656593),(220,2226658938554517889669),(222,8352805193856148),(225,8916307721663628),(226,32408705068),(227,8916793470322836),(235,4620674968152015535),(263,14039988320793),(268,4493163156456944261),(271,3257384372656855331335),(287,8776399443821209),(293,8989431165198025),(294,1182847506393092612128),(296,53837888),(308,1043991432516895515143),(319,20418018696742),(320,222763961380561630566289413),(328,2310318102090383903),(330,2731128867670056767495),(339,605580976869540647416327),(344,605580976445331958149639),(353,4005892447310258830),(368,310019450333774090286146055),(369,12955628213654033),(375,310057201469420148526952967),(399,16589229743789),(408,17411977073292),(419,8494921497779340),(433,2842890548417970321925),(450,251858645947543467579159047),(451,1262664381607710727),(455,2584294667051958800391),(506,1064528551405115064775233),(507,80958129751264196760649777132360217),(508,17137098105477),(513,251872877917123065575121415),(515,16591647244975),(518,317525520959403379320046307488),(525,8495401333510791),(530,293331911562622707181573),(540,4186602549372068486),(546,4620530584228280977),(550,7612422760247943),(558,4401999622265977492),(560,17693311080572),(565,158763964553873151237126638600),(575,25954182827),(576,4565961822544420509),(577,7824218603207318),(581,3470297994300125114393),(585,17549150218419),(586,2227019333937941234241),(596,310057487953526715782819888),(602,17139792714953),(616,4494077950674682001),(619,3844151610026830984),(622,8494305857084105),(630,17418430022301),(637,15490791837831),(647,4493762875502951548),(654,2300806592257511973473),(655,251915453002445187220251143),(658,396763340611863886319591635473),(664,1442843828506599941),(666,572450462383709146333189),(667,4348800301369989255),(672,4349646859825119841),(678,1043991432516897624583),(702,7930316908207244),(703,8495820637033105),(706,16522794078352),(727,4566138227462609022),(734,8492720200170117),(742,34019317804),(751,2510200636192143446023),(768,2584294139289332101637),(769,2584132431707442786824),(774,4493163983378934405),(780,16586134332037),(784,8776393255365777),(793,293018903325926562734555143),(820,4601602354515356807),(823,600649224450104119309184142),(828,8775709286019717),(832,4349647136597539964),(838,8776055574835860),(876,2300518218941633733255),(878,6777890585471905305),(889,4620604461699914397),(907,572367325511412275487239),(914,26267917533783),(921,591091311594398291810669204),(928,1290388391836963898929672),(930,8914933333963412),(931,4566138503952695989),(941,3699753913361439880),(952,8773577373995668),(968,3880392683526894216),(978,17411979162245),(984,9024617015503517),(1001,4620604805972863696),(1004,8176061924057733),(1038,4602058786866547854),(1052,3847372986333872263173),(1056,9024341598892185),(1065,4493762802206707845),(1066,40116146576780848078013832557478838840),(1067,17143541617305),(1074,1181764671537597923340),(1084,8493685634861192),(1085,310076201995245163140887045),(1086,145336040617502920191518732),(1096,4602449119009415375),(1109,158749377099317042307252895752),(1110,572256482917038218555926),(1113,16587342295685),(1115,285722634539355371643087880),(1116,158749443276920312197607862789),(1125,9023790633819824),(1126,610476709233487428709335705),(1127,4294230510780894350),(1128,4494080153327845529),(1132,8986264422142609),(1134,2226893408928106099335),(1135,8494924466848409),(1147,222858473471840720875169804),(1148,9023791841501357),(1149,2300968686108507463833),(1151,7931284355887751),(1152,3959136921912791048224),(1156,14664278299289),(1161,5770281011773468720),(1170,4348802638637504648),(1171,9023788620275345),(1173,1182883714760019849272),(1194,7330398023784583),(1196,53807108),(1200,158749377099190763941047576584),(1213,2183723078945874437),(1221,8319002338237068),(1225,2953662774322321702937),(1234,1403725620440245064446472),(1240,108628),(1262,583762097337912500250026629),(1264,8917137871700637),(1265,1182342260321182036488),(1268,310085840473068732042999328),(1270,4566137747500276384),(1275,188521460095704698950605495874056),(1276,9023790901451433),(1289,4349789523488366249),(1291,8989433319248080),(1297,16587343346309),(1303,4601250510794468497),(1304,309943947937226161343703048),(1305,6803183144079495),(1311,8776399443559057),(1315,8177645567446161),(1319,4620462417601966737),(1322,8668436840657543),(1323,4493199852525916295),(1328,4620675177269800601),(1334,14112771101329),(1335,1181764741906342628384),(1337,2300969038504540346561),(1347,4348800435586404487),(1348,6803665794982017),(1352,29213843282468),(1356,7577927192752776),(1359,310042849596250774340381713),(1364,5787132199599906848),(1365,302690337643277990389375008),(1368,22067017701924),(1369,4601602768858088096),(1378,12956179177443888),(1380,8387168560831118),(1382,2300968686179108352145),(1393,3483263371045839495),(1399,8493547110343301),(1400,280906061057377482312001544),(1410,13012456269469),(1412,3753198355149559941),(1415,3753797588986697861),(1419,591413588873897153937428),(1427,8988606530166448),(1432,3699859122479763589),(1434,1986725024342909198981),(1445,17419506899613),(1451,603185227629734293733990545),(1454,7578477352006279),(1458,8494925408731808),(1459,2292093079594774072),(1465,8918788485787832),(1468,8918789697163472),(1470,3754220970356056709),(1485,10559785518783012),(1486,8918238725505712),(1487,307639377355910267760027656),(1493,4349789042046483084),(1495,8601575750994084),(1497,4258906640709921420),(1498,4602447400886176918),(1500,548644650503033992524293),(1503,4620603155359547549),(1505,4294124475286101127),(1509,4602449327315583657),(1510,4060570130034528391),(1514,8495820101999249),(1515,20701772030000),(1520,1182883605559124189216),(1521,2292092388096368672),(1522,4566244402816985788),(1523,3248936219200211419673),(1524,30251781256),(1526,3470243950965547118648),(1545,17143550012037),(1548,153009890316108370541137237159480),(1552,17143962124984),(1553,14110214398597),(1570,280886912814082275051579400),(1571,4566240478408817285),(1573,8777498951512245),(1580,9023788620275369),(1581,3754184618019197063),(1587,4493516515103567510),(1588,158691268222298183223270971400),(1589,4620179566617502343),(1600,8492101589602439),(1602,310057376930261279048741384),(1604,605580471620580778201607),(1612,5769012244070552089),(1621,2819222849462792),(1624,9024342807375513),(1628,2272956295806707905174),(1630,8319483371416233),(1638,4186849046135671432),(1639,8597655513551508),(1641,4060816969590973064),(1642,2510795392818067281925),(1649,1206504422558456359243398),(1654,3248810681703793179161),(1657,4295252578519555207),(1660,4602590066017138875),(1663,9024343478473400),(1665,8175442375025285),(1669,4602060303134198926),(1671,4402105382887316132),(1673,1140012464332785495642244),(1676,4494077950133882020),(1678,9024617015509685),(1680,17142876564137),(1684,2007966573751778001572357),(1692,17624595013808),(1699,223983364359121395733262275715591),(1700,2026708321015829448892935),(1701,4294229547231023751),(1710,17419511105700),(1713,4564868903552234117),(1717,8601579914891940),(1719,503878130139539366722474116),(1720,8777501774021265),(1733,3248810681703793179153),(1734,416307293164800851321349),(1737,8492376602790028),(1741,9023792384941744),(1745,8918238725243568),(1747,8918238726817956),(1749,411584926576584247482373),(1750,7931284357463687),(1752,4403444592080403092),(1761,4005894371725882006),(1762,13012456269485),(1775,10628985224700423),(1777,27552450624),(1782,8776879404583048),(1783,150071707519880096713799903237),(1785,1196643771044810953138308),(1787,293118359090714330150473733),(1788,8178265251746439),(1789,3482948088640909959),(1791,17137099166343),(1797,4312738037564510343),(1798,8777498955190980),(1799,16591646724743),(1800,9023792378370729),(1801,2079157326963103841949),(1806,1211254170433383731140801),(1818,29222987145264),(1824,8989434391408855),(1827,17419504550569),(1830,8777498951504519),(1833,4620463725825339064),(1834,17419504288425),(1836,3969970715506321548),(1837,155016181065592591423535061000),(1838,7612490269928581),(1839,62235342),(1840,1064528587397213068791943),(1841,1192217112182522544994444),(1844,7649671273081513),(1848,3248937063969544245792),(1849,2953662211372370386961),(1852,8917137873797789),(1857,8777846453797560),(1858,3735958425950294151),(1859,3880390893191630983),(1862,4403444866958307988),(1866,8670227849620575),(1867,4619617374197351069),(1868,4493516584630977181),(1871,8177645701663877),(1874,8494924466839175),(1877,17138985568392),(1879,4620462417870928529),(1881,8176613566001797),(1883,7614076332614280),(1884,7084725899970695),(1888,2584131728224009331205),(1893,17419511111856),(1896,2732157412969892024327),(1897,3880074783596548231),(1898,9022690048160401),(1899,9023792654418577),(1901,1177856104619770587456132),(1902,4349401396823294624),(1903,17418428449449),(1904,8601235776170669),(1905,4005999924976888974),(1910,4439367836252073607),(1913,4349295774048018055),(1915,6978554304209543),(1916,4620462418810716313),(1918,4493762875497737909),(1920,4348801673612041351),(1922,6803251729353864),(1924,3483476885552578713),(1925,7578888463266439),(1926,8706031774965430),(1928,2953734831915555643424),(1929,17138179449479),(1930,2731128797233131310088),(1931,4060571300147831438),(1933,2953734268966408317472),(1934,9023792378630801),(1937,8492719258284680),(1939,213172945932793485227995653),(1941,2584132502215234686981),(1942,4349647136589961873),(1946,5406610185616889861),(1947,4349860170331935377),(1949,280882236636517183718166533),(1952,6867996110169878560),(1953,2584113713619340894728),(1954,2584113713619340103685),(1956,605581067610858205749765),(1957,109103402236805482084403777541),(1958,2593950948222814921221),(1959,2584726977225790066693),(1961,8988604248195760),(1962,14320680907399),(1963,4493163156328238230),(1964,15488912020103),(1967,8175373655552647),(1968,3879897898458359943),(1969,8492719258808968),(1970,8777493308060295),(1971,13449173378841665),(1972,4185509630510698631),(1974,3248936782494569370144),(1975,3470171786992816521784),(1976,2953735113390531033617),(1977,2584294667051690364933),(1979,8495820638868113),(1981,14112771889797),(1990,14111826322053),(1991,309943929508249645781096456),(1992,4494185706175170708),(1993,2027077563234997296443912),(1994,605063439487973755730444),(1995,4186955013182037193),(1998,4349788698449093253),(1999,4403268462989095572),(2000,9022690721611857),(2001,68613),(2002,109103444839723190916236709893),(2003,8918789688480389),(2004,8775573601358481),(2005,3405299893961468695045),(2006,7226635519611537),(2007,2584131728224546983941),(2009,4620604463851334317),(2010,3969547953419659404),(2011,154955677810488748794722920456),(2012,2007901865749892877001221),(2014,8989158844756151),(2015,8917616623184517),(2016,2731993910986771023880),(2017,2584690985952826632200),(2018,3959010328542820737056),(2019,3470171717243490314808),(2022,3027142592081090056197),(2023,213092582331384348297924613),(2025,3897913326819156613),(2026,273633542363553486303404549),(2027,4547560123621524121),(2029,8495404159423109),(2030,8775092429726342),(2031,2143576569259896409221)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3689fb64d58ab627584aa3728d7a39484122fb80064ae843e3458b3a3158c522cc830a4b9939a4389076076942a61e93124cb8a2201e81ee07e855e1569889017c04e0128a4e3689fb64d58ab61048bee00192ba3f08ff23f68c624e6939e04681da37c93124cb931e1dd85f20d2405b00f804a29392da0108b164d8804e00192ba08182de4d593922ac805a4d39012017939636a80821cd8766681932e17986660768e224c4939a48c8c525f58ed5020cdaa0139012105804a29382064d58ab261184aa2fb80422c580064ae825a10f85e61888d166709312314828653688c64e6405f4048782153405b013804a29382064d58ab212a80422c5936200192ba1fc939647490064909232153954e5f587361dd99da2278fb24cb92e64e68d56623403f0108b164d8804e0128a4e4b68bee00192ba078805a4d384161de805e4b2862a00f93924048abe170403f18a804e10580422c593622fb804a293803e4e598264cb8c0643890da44e97d6011939a4008c5202040470128a4e609932e2758e6e6ae834e12097364c4403f0128dca18a877a01384160108b164d88bee0018a4e4ae89d6403819a4d58ae23679b2e011803e5d78a7e3948c4e03d811e4e681da324932e4b98c06217974246193f9047d00e18a889e607928a21a95e64c49bbe47a40f73138e520128dca2938e4e3d3939a607883a21a80737bd9311017c77a01384160108b164d880060128a4e4ae805e4e4862e2a6816e4d59fba4e5405f1de804e10580422c593622fb80060128a4e4ae89d63729f3a2bc8c4e01793966098d9a4cb8c0643890da60197d601c9d96393939a3f080833988f2d01cc65e19d931e4c484ca78a405f0128dca2759f3a3138a4e05d93561de804e1058bee33e80422c580064ae900e3198d8e177807217986120208a124c4915a7bd93ba4cb405b07880422c59362013804a29392da2fb80064ae805e4b28412016939218c8abe03d935604793960998da6534932e1db9a924908e223f88ffa09b411f401878615840f718c8d8a03d405b012800629392ba4b681e201792ca0108b164d8804e2758dca01693961e181a601893562b88d9e6cb804600f8d7a29f81be070865a4c79bbe454914661797d6047889e4b98c924e641c3394804a372804e2fb8cfa0108b160018a4e4ae8e4e5ce8e4240d939a3a58c9a4e78e0a22788a64a3928661795461c78dba4bc933a24684266dc41bf0138cfa0108b160128a4e179861602181c24c440631e184123638ab64b08b3a455405b0128dca29392da00192ba08f8d9a4ce82a201693565348ae274f9a66278865a1c3931d016c04a29392da01384120108b164d88bee609932e30190e2579980650a823e4ce873e00192ba13389d62838ab604e805a6cc850a6ef814212084864c780624c4865a2de8285016cd9a012982629385e6185805a4c441a73f0804a372804e10480422c593622fb800629392ba1e18ff23f6939a4e7808606693562b88d9e38e81da37c932e4c78c0658f9bbd066cd8e28f40870128a4e17986160729311017c0422c593620138bee001804a293805e4e4808606693967ee93562ac8d8a4e38e162cc8b3e490923255397d63458f2e0ff939a06992e5066c04a05780422c593620138cfa0018a4e4ae89d61e1856215385e618693564c48ae6378822e0669cc5021c0422c593620138bee001804a29392ba3f090063fe93964e69fba3768e6e08b935672b93122ac8d8a4b9861a0ff8232075405f0108b164d8804e2fb80060128a4e4ae89d637297de05d9f3a2bc93964d58c4e36387860ba81be64291564d285de0218082284851645683064cb90da43a93e25f5969a2278ef24e68e522d1822e01793124b9855a155836106fc04a2bc8686013800629392ba0f283e60ff98524bc92e606481be51182524c742eb1e1804a29381764d58d8e2bc868637280422c5936201380064ae8fc23fc8fda76b8e4e4e6939e355822e72b8df24c492e64c783fe13285ea1c242df368804a27584aa3728d7a0108b166118c321b483710b4d002314876610f97cd01bc042308804a057804e33e806d045c862555407763c84aa59980420b4804a27596621f28a4e001845e573807604542b33aa902e61542a71178042012879e0a9966a37042af1dc956d0a9c0421e782d272e8ba62c5804a275800605781127c69536015978e13b86562439612263872629786a635e888e3a5428b4098e0909ec7ce19f99c668c407f1f3807d099c04201287ba306423f1e880423ac905a08f99fe04e423f1e880423ac804e33e804a0018dca609905a08f9d066158d722ea9eae13b865a2439a66264899e65d836e11c419b066804908fd05a01297de366982637280422c580063ac87a224482de74199fe5408f121c98d7204e84ee2e786a61968906699828665d420701289d6293800636b8ae67ef41170458eb5076c04a2759f7d070cb7a326419b22b9ef505dc04a2758a4e0018d9e21c404f0128a4e0139389) (ReplayFast.packedGroup 6 0x2bd8a4e4ab404341880063719b464f085a63578d56206818d00fd00e245400701380422c580060128a4e4ae89d600f80ba01584aa4df805a4b280c602f92da02296622af93564b98dae7ef8c56297997635e82624cb805e4d38636404885e388924248c954e5f59b163ce92ea4e5405f012800629392ba01692ca013805612a89d600f80ba02f92da59892e610180c64d5808a2af80422c5937e0198cf204d93964c49b164ff81f5016c04a29380422c5937e01584aa00f80ba01380064ae89d608193560338be64b6966205592e64e48c562ac80760138056081804a293935600192ba00f80ce4b681564e48ab27c6932e0108b164df8be6016405700f804e0108b16001804a29392ba275937e07880d203280c24b6808a4b2815e7c693564cb9fba2b988724e58d7e40182ae49995f238685e618b961e4d3404721793f900fc04e0108b16001804a29392ba275936200f804612a98f259892e631580564e4805e4b28abe10180724d3901218d84d23889356490923236b9fbe55397d62978d1623c8d7a2ca93963cb92e901cc04a293803e275804663c84aa59892e6013805e4b2840601593922af80422c593623158cf24e590062fa88f201c920e4e695f20468079017c04a29380564e4804e0108b164d8803e275804663c84aa59892e631582064d58be62ac805e01dd34e404840a345920e57c8e2238585e608093e5017c04e0128a4e015939201182064d58ab20108b164d88be600f9f1a4cb805b33c80764e593e64ce90066ee405701380422c593620128a4e00f89d601198f212a96624b98c560bc80064ae8e0e37291660558da2022934e4b28d7a2f98ab6106805e5008e52345931e482943619491625519192080853615091324e584da1ef8ee64ce932e092885e1af86f6255404700f80422c5936201380060128a4e4ae89d607880464e480564b286322af805a4d3901210684d23889356490923657c95a2553963a551918a2ef92f20b1807e4e58da64299d664cb8bae1d88962257885e20f88ce4b99b864d0407f1df8d8657b405b0138abe18c80422c59362001804a29392ba016939630887d20ac84324e792f23f881960fb982a388405b013804a2938d8670a923648c95465f582ae227932e3d29399015c04a29380064ae80464e481e200f80422c5936201389d67c6932e015934e404862e1d88a9a4d59fba21c939635f962a0ab40570108b164d8804e0128a4e00180564e58c221f49fba7e982b210c9356095939e4bc8be62ac8d8a4b98fe232c83da57d40570128a4e7c6932e01380064ae8eca4018bea36187720a982ae4ce92666ee98062ab9da25be984e4c74047078803e0bc80422c5936201380060128a4e4ae89d6383808a2f980564b28ab6016934e106862a01f93963089826366932e1d881164e69aba494804612087ae44d933a4fa852901fc77e3638e2d017c04e010804a293900e4008fea4e5939a4e78c223669c81016c0422c59362013804a293805e016939630887d24168d9a68482b210c92523c58e9a4e792f24e68e5232c8f763148f8e3cb405b01782f2383808a0138ab60108b164d88be60128a4e0018d8e01687361dc875a4cb933a12e82623a2939a3148e56227928e4a1954e5518d163b783ca10183ee3a692e64bc82c2229891213b865a263405b363804e2ad80422c593622f980060128a4e4ae806e4e68086016880501bcc5239581dd017c2f2383808a01380420128a4e0178ed24e5405f01380422c593622f980060128a4e4ae8ff24e68086016819a1dc8f4a4cb405b29383ca1019ac64b9405701380422c5936200f82f2383808a2f9804a372800629392ba27595de0449f1a7ce806e4d3932e31391324e58e5e4038d8e6449bd606a931e49a95460158256088910255391864b992f2102885e342835a0e6895500fc0422c5936201380060128a4e4ae92da2fb803e01692ca104805e4e48abe01c939a01f934e40486361348e224d5924236b9a9207687664cb407f0128a4e0108b164d8804e2fb841201c939a01f9caa4e540730138abe0108b164d8804a2938c523fe8d16483920657c97d63888f3a179862620e807101fc04e2af84122fb80060128a4e4ae900601f87764cb81724c486263889242617954e58e8296345407f01390062af841212a8bee001804a29392ba275854e4d5812636b9fbe65d9a8e08999da0c292e6438907657c807b4c48626388405f013804a29392da00192ba01692ca104803e0108b164d88bee3689fb64d58ab6017934e01e93967d398264e682d24cb407b0138ab61048bee001804a29392ba40387823a0843e3458b3a3158c522cc830a4b9939a438987a288807a07e85e618793122319ef5017c04e0128a4e3689fb64d58ab6372841212a80422c593622fb80064ae805e4e59f4e609807e09e939a4cb933a4e78c521d08fce10f8d15017c04e0128a4e3689fb64d58ab61048bee01780821dd932e076939a314889e63a8d15020c04e0128a4e)) (q (ReplayFast.packedGroup 6 0x4c3814a49c407f29392c62ad8be626a80da0018d8e01f91c251a97d6365889e4c3937619c8dce41388b26d18d5e35592960318f6a06083763a2932a0938e5e6f7408b32881820a088be0228599046c7ba62540f724384e646740cf3369a2d019cb1e2c680f60468066032ca4e04d92d5019cb1e2c680f604680fe2b6868206e821e08580ca0f289fa7698da2293806678996ae76591b64b5936a4cd93464d493764ca874e314811d019cb1e2c680f604680fe2b6868206e821e08580ca05083ca27e805a7698da2293800601992d64da93364de93464dc875e2388ea23f780ce3de93524a793ce65f97225f5917e35b8d665a884d6227895e4c687e24dd85ee0349a3e4c3411f3989771046cada27e81ba01680fe1a08216769821e2938006111811a06390ae3af411b2b680fe1a081ba085821e36889fa29380060b3844606397aa66b8a9e65c40f73688b1e2c689fa29392c604692d608e80d604d80f619f9b4672693764dc8e5605593526789eb204794664da89a64cd8412314875e57841572938b1e2c6811a4b5813603d9c9a4dc867e3689b464dd8e564b180d608e89aa055936a62f90620c5927635a8dce01e930e4ca814a1248876422928e3cc41572ad841258b41372c78b1a27e8a4e2fd8bee4d49eb24da40f7293811a4b592c64d1840e035823a3688b1e2c6800604d937203d89de4d489aa0559376057936a53598be7529056659912209c931a4cd937a23a874e3f49821057c40e2ad900231498ca5f38e62481932a5f59a423b58389055cda240f8e6e3719aba6cd8526729925104dca4e04692d64b1934610380d608e8da22c78b1a27e87820c2974246181564dd8dc604d93526439eb250982724da931a575973e4bb937a0738059055c40e1e0830a43697d63688a4e0568b1e2c68e562278f324da886a62f9d4a4c382724c6866a5cf964e4de41372c780062938a0e27789aa04692d608e92c64d1840e03587820c290ea5a694364368da20568eca2c689fa3719d024ca8e5e41c8ee64c38e9a127866a70884d641287e24da8c4a0b88ab674a9ce1046ca4e4b18da22c78b1a0b3810606c935203781564d1811a04d93722f28be61f586ea4da9252466415729392c606c935203789aa0418da22c78b1a19f9b4672687ca46f9e464dd9372439936a12084a6227930e4ca928a052824e478413729392c606c93520378b1e2c69e164c681060b38da2181811a4dc8c221f59eca1ba92524c383ca4669376052936a4008c527c7411b2938b1a785931a18181b24d4810636889fa3b2815a046936a1068ab665592ee74284c21389336049c8da1d494dd047d9e243c411b0418b1a0b38da227e800632f8c162f1811a3af84e21e99b1214e83261139af9046cc1632f98be293903237b86ee34e942e7eb411353598be32f905635240f72c689fa53499e26439575034c282325818e22f8f6616393de1b840cf3af823a27e8a4e368800628389aa03989de312960612084d614d87e202a9d022f1906a46540cb2938da200184520638dce708898643940534038051030d362010c042020c082293936d021cdde35e40430208a4e0109371018c8ea2574043012805e0208a4e01092d64c0823a03887860219346105900e29590e2436974244e97d6461889e4dd80c24b1862a0188d9673993524c3990e367863e4c688ea2d740c31058a5643a969a50d87862fa89fa29398f606e805a4de80ca4d4810275b8b9e77980c24c640cb4038bea33e89fa2938a0e3638c4a3bc9ede2cd8e9a3a88d0a4cd8ca67764087038823a2fa8a4e02192c61048a5643890da44e987a5f58d96227930e4dd86726d18d9e4d48ab601f40871e1823a2fa89fa29398f606e8686016937a3f6808635f8d8e6d193524dd810265f8c523958f2e2698d05021ca4e4de8fda1a18bea33e806e4dd8dc64139b463578d56367935226a80c6471932a50f941622a8f263259c8a222837602140c73138c563da88b64b840c317e973d02fc16252040430208a4e4b5805e012808227e8a4e08e8bfa01080d64c0936a7528ad24c685fe02f93461038a565cf90e24de95e6016819207385b623992ed02fcad27528cbe1e180d62fe823a29380be4d48d9e303850676e96a64c383ca269848a7a540bf4188ad20798a4e00189aa3639a624c38dce19c964e393937a357959e060845a4f09a2a4dd8c4e02f40432fe804a08e805e02089fa29393024da92c6038878632f9d4a2b481ba015931a01693524de89aa36380424d185fa3f788ea5cf83ca0f883fa4bb92e20b683b60cf933e0309376412977d030ce562118951010cad2293846a662868e1a18c4e010937602fce563f195bd022c6e22088f5d021c8161b840830018af501fc9aa3638a3101ec67e1ec84d501dd6a259d96b679b40733739c21019cad232f89fa2938da200180fe1a081ba593821e0859da6115818e3af849e3739c2214d8d3202a8bc5017c006002405b37b9a15015c1025f4404f0599755012c006) (ReplayFast.packedGroup 6 0x32f80424db8d8601789fa18c8cfe69880624c38ac630389f602380926798bc63a681ca07893ee43890ea14795f25a6848e38695ca3ba932a3f08fd64dd8e52228937a3778fa23d741cb29383ca0f781ca4bb407f01080062c78af6293936e075805e01f81324b1806203689aa2fc978904cd5a227d40c33348cea380407f27e81ba0b380fa02d807e59184e901bc05e0108b1e001806e0338bea07b80c22bd8a4e27e936e07d92c606e80fe19e9da64cd82020188dae07197be4b5989a04c9722114843a26984d64b892ee1ec8c560a6915a4ca42034018bea26a8ab23608e164e39bba49080e64ca954e4b5953223c8c564b841f701080062c78af6293936e4018bea0178abe447806236b99e207d92d608e80d608087367ea830a4c390e212795f27b48e221839319080c1da439931a4c3860e0528fa907dd9e236b8a4e2fa8cfa2c780060b387ca5618f224b390960c989a6359844a06f8226325898a58b9a3a4dd41ef2c780062bd8a4e4d140cf4e58a4e4dc40c32fa83ca0108b1e0018af629389fa4db900603081ba03f867a769820e62693362ab97be01889aa360938e6ee80e64ca92d654c80ce7b040c329383ca33e92c60fb84124bb92d60b68cda33a81ca0308c1e2c241db1379e09072c9fa0b681ce33740d3397877657840cf1f28006063828e12790e62289e123558d525cb86d5030c1ce6ab81c101bccfa2c780062bd8a4e00289fa07680c207580ce07280624b593464dc823a0388bfa1e181e24018d864b0806e43890ea2ab8abe4dd95f25a692c638682ae7e381ba5259d6e179861a180932a3948b9e08782164c3931a679845237784b237e80d1033c0060028a4e0f292d64d193720388bfa1e184120f9900636192c64bb81ba0b68cda033994251793364c6937a131860223541e308e878671441db0018b1e2bd800a27e8a4e01081d607681ca018958656895762ab8a866488e9a4db937270a8d864018bea4909236553954623c8b363b741db001800a0b389fa29383ca076806256195a207196ba55d8a862a3992202d871213a8ebe66d92c60fb92ed076c1ca075ca4e4c041cb2f989aa293804203a936e4dc8d862ac8811071c00600280fa27e958675b41c338099e506fc4a61ef84d5010c0062c780422bd41ab3668af2372867660697aa0a28e4d069c00646d9db5066caf205a8a6d065cda220d4193233883a54441772bc8676717417306d865e087411b39f87c661041170fd8146636406b40d8069044cd9a5bc40672b68a4e0719ade49240430108b1e01240430018042002405b1f08ee1014cdc669e40432938066014805a01880424c040632939351016cb1e2c689fa38381b278980c1010c0522b680662c78b1a2938e0e010936a04580c24b58d9a53996ae53590560448bf64d1867604d9d5e0f2930e79392e1010c0ea2c78b1a01481ba27e8ada01680662938be64de804201892d608e817204693463fa877a1fb9c524c6974217e88ea60d411b08e8d9a0148ada2c78b1a29386866b8959a0469b4637387364ca93764c3848e21d9f6d05cc1ba2b68a4e0f284160f993464bb9ae2566811a0b68cda77183b603383c237387364ca933e0cc9336233930e1a68849010cbe603a8e0e2c780424dc80fa7808d8e3f693461df816e0f2844610b92e24bb8c5632c88ee683416f08782121798676050945a4c3411706e82ce27e80fa02d9d4a01f84e9022c462087406306e8b1a0b389fa03e80b62b68a4e0018c223668062111808a13a8df654397aa063408b30887ae3ac94b236c407f03e82ce3059cc2669406303e821e5ff865e13a40530198b1e2c689fa2938e0e001807e4c092c64d180da18a805203092d6366840e1de80624da98be7528cbe5359056448931a34e937a31388ea0459352706957635d8d6e359809209199ca633868a4cd87da131808a5378c823f49375045c23a2838bf604e830a5dc90e239495e63c085b616b8bc26f84063293807e4d180664c080524b5877a4b1840e08e8b1e2c68e0e030862a03689fa2fb830a438974244e9186365930e0459352534990e18f91224c6937a3fa8061045cdce50a8b1e38380c236693024b1934618a80062838ab6277813a7dc97ea05584c2064932a02d81162ea82e22f093761f6903e3c440530198a4e4c092c601f934618a80da2c78b1a00181b22779352014936a62f9d4a32f8c164c6815e4688d4a4dc8fc22fc877e36390a9057c3ca10d844e4bb92e206788e60519621014c62a0368a4e1068be62ad8a624c38dce01493723088d9a04d81564ca81164dd903e39b99626cd94c24cd86464de88e24c68fea13194dd055ce7e77041371cd874a1d8811f4cd9dfa4ca40531df8d8e014407f0198b1e2c68a4e38393024b180da01f80c24b58d9a539905a046936a4ca8bee1048c06438913a365930e031c67247c407f29392c60368b1e2c681b246f93524da89aa2f9807e4dc8c22366905a04687d24ca96ea47d8f16093848e4dd86723948c52))) (q (q (ReplayFast.packedGroup 6 0x4c392d60328abe1048c5207d40b70018b1e2bd8a4e017806e010806227e9e264b194d2369808203680b64b5823a047936a4178ac632f92462999c3a34e8d4a4ca89a635d9cf25b98c4e0f2848e4b8818225f85024a5930d047c06e0018b1e2bd8a4e010806236994d2047823a01789fa78992c602086322af8bee1049c5243895f228e8e21047c7361d5876e04740b70179e264b186325348da600182ce04c87d2568936a0ca90962908abe0f2844a4918d763598a62060898a25e859e4c34043017808201b80422c780062bd8a4e27e80b606e81a607b81c20758daa03f8126032807e76992d64cd823a039874e073936a53597ba32f8aaa08081ca2f082da0c294b64bb97424ca88de461894e257885e3f09d5e4b841cf4048259070c1a607b805e0018b1e2bd80b606e89fa293808201b8042362862e073936a53597ba0708cbe0788aaa4b5933608e8bf61de81ca71490e260195f26008e1a1318fe64c68dfa4de41cb0f283e20fe8d3e35292ee07292e1073cd8a26a8be640480c1069c0b60018b1e2bd8a4e26a805e020806e51f9c3e4da92d62f9823a03981a60758daa72a9bfe19e93764c391b63148ffa4ca88763989091069cab22938d8a28c938e4ef8fc23f892364de8e1e3aa8cd6180815f0eb931902dc0062c78af629389aa2838002017808201b80424b18aba03780b607b863608c81d636a815e4b580ca08e840e069936a53581e24cd874e0c290e257c8e223ff8fe628741a710386362ae8b12404825a388874e490985e473954e58e82fa2888d1207e89ea0e782b9057ca4e4b1805e27e82ce30881a6785976a4c68e0205799562c292ee33681ce679423318d8aba27e8a4e362978a3878bca2f98bf648b936a4b593ce32f81e20b38bc64cd99963a6937a3f99c4d02dc0de2c780062838af629389de26a805e020806e01080b60759caa6ff82064dd930e37a92d60528626690823a4ca8876124907902dc0de01780822ae80062c78af627e8a4e26a806e362978a18c8e1e2f98bf648d92324da92d64fa946a61f905e32f82ce1198d964cd99d2665930e02d932a123873e147422f13887aa2c142233699bf1082c49e19984d5081c7ce36a80060b38c2263c81a642581be2629245080d99677b8e01078c9fa0b898cd070ccbe27e82ce0708bc5069c2ce07840871278085049c0fe06e89fa01b80422c780060b38c227859db61ba81a65da94b6082812507dcffa052862603592a1069cdaa06941e363c86e9072d02a0b693d60f08e020da85be52041c71b79b8a1b941c30b380fa76a8ef666941272ec81c102dc47e1f4846641794d639f8f5a12c92462288ca235489966ed86d62058f2501bcb1e0128b1e001805e01b80ce020900a2bd8a4e27e80b64da8cbe0499eb201889aa3608bf207192d608e87824bd80e64b197ba06e80fe76999e64cd81ca386924248d922e617954645083023bb82921bf86fa74385ae4c641cb06e8782293900a179860a5e6821e4c692ee0f28dfa237830a4de90d63a89be9071cd8232f805e27e8a4e40282ce30598f27858bc64c68e9a1828e1a48d95463bb87360ca99a60f2844e4b1996a4b841270018b1e2bd8a4e01b80ce02d936a01789fa020900a075877e361862e386924248d985e4fa9546049806204c80564b592c608e8bfa1039c51049cd860108b1e0018a0e2fc80ea2778dc25728ef21479376394820502dc05e0018b1e2bd89fa293808240281ca07581e20188dae67881264b58782105807e0718aae2af95765c892c62ea96a206e931a76980b64cd84c207d41c7105878208e8bea293900a388924257c985e553918a0bf830a34499da4c982920358ca64b888ce0e892c64bb81ba161407f188860a4c3807e4c6412767880062bd89fa293900a0b39e1607195864c692c655d860a1068a8e76980b64cd84c204941f723694dd078cbea27e8a4e40289aa3608ab2447938e38592c602e80e648b81ba4b5914276982ce785933602d931a130860a71c41cb2fa80062c78af6293805e020900a1df8d8618b8e1a490923661795466f59ede2d18b3e3a680c201880d24b5841671440d327e958656899222a19575030cab271540830108b1e020407f1279ed101bc05e0108b1e001806e03381ee01f8af629389fa4db936a7ac91fe5a480624b580ca4b189aa3608aba039911e28c8fee4ef937648d8e1e1798626183930e4c686623778902060407f07b80ce01b805e0108b1e0018af629381d627e936e4da8d8632f807e4b5823a0388bfa1e181ca4b197ba11a81ba01599e6370806227789aa03092ee07d81e243890ea601969a572937641493c267592e23139c860348e524ca82021478207120848a2e68d79080c8aa179861a180899a4c3931a1728dde12c858d07dc7862fe80e236181f60f392e278b93c24c39376122947a57240c332f82da03041f711a85e61868602520930e4c681626d6841e4b841cb0018b1e2bd81d60338a4e07b806e4da807e4b587862fe80e2) (ReplayFast.packedGroup 6 0x5148b964cd811e4b5823b0389951047c0ca01795a209a95861e498a9023c2064018d8601098162f4811e4b580e21e196ce4de808e386924248d985e4fa95461478eee00b9f85023c0ca0178a5227c8e9218c861a18081f64c3931a52581ba5ef84b22288dfa24795765658b5a63b401f4018d8601098162f480ca0178ab270a924248d91ce551801e2e38eee1cd877e1e1875a08c92d64cd808e09a82ca57181f507ecb9600541331e48131078c7b647e41cb229818d047c7b604741b32508006061c35605e41377aa805d04cc0ca3a4805e568826a7cf95863b389ad047c0ca0178a5227c89c23a495a209a95865bf832e2da8d5e1128e8a327406b033820604c87360328e92017806a0618d9e64381b227096a60478b4e04d8a4e372975e29f84821b2814207382324b693124038416184856615b886a210912e4e693424f399f2392939d04dc0ca0478d9e6438a5207081ce07d81e24c38d9609c900e106848a052912e15993ce219886a39292e24dd937a371901a04d418704c820601a873613e80ca01780d263d818629389ce37298720738bd208080ea36382324b996ce093939e4c4867612c816a0949b2616487e622480fa6068551061c132081806a034823a08c40d3010981608081fa07d406b01780421ed878a3b0806a07289420019bc603289c2367805e64396a62d38b5a0478a5227c90f203481f606185fe4c6406b1cd81ce0018202363806a63d86860578a4e0d5415f2f49832294406b1ed820213e813a1ed81ce1e289420019bc63638bd21cd84fa29481f64b596ce1048ab64de85ba40d806a17f8a8605741cb07081ca29442573718135072cd9e1a198d62619781034c65a034406b37b805e010806a7a984ea2598a922a88ce20b94133033820613e80ca017800607298f604c8d9e06c89c25a981c204792da2d38a520d592fe4c48dca61c8232122861229f92e640384160509f2904cc20601081ca6058bd2032805e63d8e9204c82321df823a29389ce37298724d592e603a8d8e5b3939e093931212c816a29f8b62071825319d84b26c98592224855206d8df224d9785093c612054945908ec77e08180426058bd201798f6294935203a8d8e5b3937a08e85e619786764c6930e122945a147815260192e2462823e57592ed08ec0ca0178a5201098161df82062f4935236396ce4de8dee03a81ba40398f63a49a72406937608e8c464b5824e4b89ee621b8c5a49f90d9093c77e2f48d8e5b3937a03a900e09d823e4bb83b24f190e243a8c4e61e969a2da9476269824b2e38a2908fcdee06e8422338993e05b423b03e821e0f2844610b92e24bb886e3168cae7a08f3908cc4a24d1413301098162f480ca01798f600186860d581322939ea64b593524de878636396cd081d38a2939369072c0ca3a4805e01081ca179981607d8206367990e06c89c25a9811e2d68b4e06181e2403877e10682322938dca5d78a7e4c48482050856e159912e20e886a4f3939a392823a3da418707d80da01098162f48006250817a29381864c392d6122814a15b878644f985e0ec9ee64bb9cb24b8420707d8042605820607881ee080420707d81ca001894219c817a29393524c38d8e2ad808e69841cb0328e9201780420728d9e64389c25a98b5a2d3981607d8206078900e1df862a106811e08c8a4e372975e4c48e4e120814a15b856644b886a4f3939a392823b406939d08cc62a0328e9200181864c3848a052856620e886621a88421b986da4b893764cf8d6a0e188263d9411f3a4811d081c0ca3a4800625090c205e8a4e7a9930e4de848a185814a15b97ee39241cb07381ca080d9a24d441cb07d81ca07ec1ee07841f74b28a4e4b141ef1df900e36380ea2f48ab618a841a66341e30019bc64d141cb3638bd20328e92001894205e8a4e4b18ab602396ce698937a4c39036072408f0328e9201780421e1875a4b5933609a808e43092e24c38406075c61629841cf0109815072cdce12c8125070c0ca017949627089f265f41a721f90f504dcc8e3d84133117988209a95c504acdc63a3409722982761b9408f229808e1a786d9023c2ca11298e20c68b4e02380960df83462448886540412722886d616388fe264411f37384b26b540d337d9a95032c0422c640b72f891723bb802e49a985e6c840430108b164d8406b1968069024c8ee3df40831189df101bc67a519406319599cd012c4de04a40436578b1e012806e2c7800601780820108af629389fa0189e2653492c602d81ee18d80d24b5823a103809203581d67ac99e252b80ca4da93362af90121d38f6e388409302d81ee0018b1e2bd8a4e017806e010806227e9e264b1808203492d610386365348da604d811e4da89f632f81e20248bc64cd99963a6937a3f988e25f040d329389fa78992c618d94d20b38132034976a4da8e9a3ac937a2af90124cd88e238895263de40b70018b1e2bd8a4e017806e010806227e9e264b1808202d81d67ac9caa6ff82064da9376)) (q (ReplayFast.packedGroup 6 0x4dd8dce3138c760f2930e4b8886a08a815247b409b294802262f812608c804260580ea0178d8e1df8bda09592d609b81f606e823e0ac82ba4de964e37b8cca19d8aaa4c3809a093816e11592e10aec77e3f78e9e02d42b31df8a5262f85e6184964e4c3937a0ae8fde3a783164b8423f1df8a52010981601783fa0f892e24bb82ba08f930e4de86121228fde3a7917109bc2564b580426058bda04982321df8d8e0328a5200898be03a8e92103862a698930e373825a02d8fc23fd87ea4dd8b4e7d9425b18a8b962e39d8269490e1095c12608c877e3638a5200898be03a805e09581f606e846203e816d095c0ca049823200898be2948c2e1fa877e36380426058e9218a9a624c38dce03082564b8825a292862a1df825a2589ee220e826e4dd425b2f68d8e4629186694954660f425730b826a3a48c7611382de3538d3e1e4903232981a74cd97c64de40c30f284020fa80334b89c264bb40230498232010981603a80ca01782060078bce008812a362862e4048ab238580c23899242269803600c8b82553929a0d181c504ad36e2939391008c04260582062f3801e049823203a80ca3a48d9a04a877a00881f663d81a629389ce3729a2235e98724c484824b986122199ee660e8569069c02207d812608c812a1de820610580426058bce00780ea03281a6096930e12282b24dd903e095822a0938a1a7d242b3184877a1059002647886a558425b29498f6366804260582ba19d82c24b89d963f090267b993766b09379069c0ca29498f61de8206105801e0109816069930e184848a0d2937640f81120958dee21981524de8fea15941a72948d9a01098160ae82c24b88fc2409822a5188caa4de40230498232081812a10580426058bce00780ea0328ab6008836643890ea50a987a50d98fa00a81462888b823448fc240081a6095d2e2095937504ac01e36680ca0178e92010812a07d82b2071d2da29392d504ac04260582062f3801e04982320328ab618a841a298812a069ca4e2739a224c4412b3668e924b5930e09a8c3a1f1908212c81c63c38fc24099a1e3a6937a4f4933d049c04260580ca0178e9206c8a4e04a936e36281a609692d607880ce30a87ba528905e1908e9a3548d5e09e80964dd92e20b881f60d797ba11a81264de8d4a4c38fca329861a43f42e336286322ae83f605182af387826359299a9078cbde3628a4e03a878633f81f60d7937a3f58e9e3bb9256499926a2e28b8261e985e64d41a736281b2293804260580ea03282060078bce2ac81a64b581e207d82624c3848a1868e1e2d2923200a9bc9098c7ba3a484b204980963f0902e4b88e164de83fe4809241078cd8a03a85c610486325e2924200a963a66a41a706c8a4e032805e30e82ae07882e24b1930e0f28632298412b0328e9204a81a603387ba61041a703281b204a81ca293805e09692d6363878606941cb41898be1a1919609841a741880ca62f81b22038a4e00392c6698930e12c8672373959e69c81822a78c761169a2904ac1b2293804260580ca017800e081801e2f38d9a41f905a49192d62d48b4e688812a4c393760d981f61a198f60728a827a984524de81a64b843672ad8412075436303a980661e9f9a147435b3739b990d3cb962e399350d2c77a40099327c9918d008c41a2f38ab603a877a6c8986600880322e499fa63e434709a87c60a98d1a0f295b10d0ca4e53489b90cfcd9a6108dca1b38d790cec81e0d043232738c2621343173bb9656504431361c816609d84560de99f671088960d142ff5ee816a37893150bec26a74641bf12989ce06f42f709a9f3d06fcdae043997a06f85350bcc9ce3688dca65e42ef30a84620b842eb03f866607184e214b42e727c89c22b18a650b8c26a1f194e90b7c4b222e42cf36a82cd0b6dc8e22a9cd10b4c7c2041826a30e9b3d0b3c9c20439bd90b1c9f22708da65bf41271ee8e9212c866e43081262d68d5249142c319d91f10aec4b219d8dce68f41a732a81a50acc26a03e8c3a1f183263c38f160b29b410abc7ba09a8c3a11794e90a9c26a30e94e9072c7ba1a18ada26881ca52042a309a8c2e1ef846253a429b041826a30b87be6cf429727c9eb10a3c9f2270810e43c428b35492bd0a1c91e580428301e8e9227c89c236b810e3998b5a290427b31c9a3909bcc723da42672b489f22708c26686426311a998a2d396c9096c26a30b87b60d942531ec84a60328e92017826a63c86de53c946658c423b12980ca273805e36b9d7265e81bf02c8a5e502413324f994d047cda206f408f63d81ba780407b1298da201e406b03282761298e9201798f21ef8ac253c960a667401f0338206010806a6058bd20078a4e4e481b236190064d3862e1df8e1a4909236617954651d94522e5933a023813208e92d9023c04260581b24d3877e3618bd2401862e386923655194762e3820203a8ab2048401f08180426058bd201a936e36190060078202023934618b877e386924248d985e5519476) (ReplayFast.packedGroup 6 0x57c8e1a3f0900a3fb823209e9375013c2766d8402300580ca0178202270804e008801e00d810e36b805a293823a1ef92d9016ca524b58c3658640232708e9236994d25a980222938a5a0bd92d9008ca5200892d5013c9c23a4804e293811d013ca524b589f204297d1008c10a7554017032805e008801601a80361298daa1f084d6179804e08c805a29389ce0bc9a424e48a7a3768a5e378939a4c48ffe02581f603f96a22b0853a4c7933a13080a21d388da08483ca53740971038aba0528262388405b073804e08c805e00880360058daa12987c213585e601a8bde039809607d80fe5a88ac214e931a4cd84c21d382aa23685ae454914a617916a0c0870208986960164097073804e08c80ca017802200d801636a84a61f084d6179806a2f780e63a4840e025936e2ae81120818c2a52d8f163a68fc240a8e224de924248b91ce58e93ce07f9ece046c02a2e08a21044caba1038bde03990123889242617954e58e9eda02dc1fe2e294f5025c40e2f780e6017984206582064c38ab6052802e07f874e42d90c64cd946a50d9f7a15c937a2529b49013c0ca017802200d801636a84a61f084d617981ce01a8bde0398e92165867a01380b606c809608181f62ae8a4e4b884124dd81463169cb501ac01600880ca01780361298daa0b481c500dd9924c040170738022032805e0338bda00d80e60058a4e273930612982f201a80fe06c93924d38d821e0900a01e82065ee83124b99f5e43890ea57c969a3869452188860a4ce93124c7878e5c9407b1e08d821058a6901ac0ca005802229393060bc8036033800e07d817a4bd9391005c03603981ce0338bda0089302005806a4db8d8201e82321e0900a0448e1a490923661791ce551834e3bb411301a936e402878201780fe12985e6188860a01f930e4c68d5268f97264b8878e7d793365d390e901ec0ca07380ce2f6803603980224c0801601a936e360805e03f84a62948e925a4867a1ec820651980964cd92e21d783fe29a406b01780fe29481ba129807a63d8682368969e08c821e14d8ac21e083ca130931a4cd88da3a982aa45b401703280224c084a600d80ce0178e9200381f6005936e36092f62ae82321ec809606092e20fd81460ab87b212985e618984d60a2930d005c1f600881ce4c08a5200d80e60338bda017807a36882321e0840e056801608198be09c806a1e393360aa83065d0918625788e2236937a4c68652593406b032805e065930e05290ca20e886653c82764b8402f103814a6c681fe00b96f5005ca5200881ce4c08da2033805e01e823205681f600d840e1e080e62f68ab67c9918e4a98e4a4de8dee00598d22588142052883a50c930d005c40e129805e1798606135931a1e381324cd92ee0aa8cae005403703280ce0088a0e0178e92044823201a8036293930612982f24b6939209a87be0a882ea53c82064c4883a04691d100dc11208c8022032805e3a493024b584a609a87be0a880360ba94f2081883a403936e4c38d822ac8e16046c62248c946a15c802615a406b03280ce3a4806a081811a29389ce047cc6e0be92d9046c11208c8022032805e3a48a524c092d6129826a1ef810630b829a53c94ea0c98d7e3568da220e83ca0b280aa0be852e34985e607d936e4cd87ea2ae8752062406b073811208c80ca0338bda0088a0e01a8a4e4c182f207d93920378ab618d841a36081220468e1d01ac1ce04482324038bda4b5806a07d812a0378ab618d841a3608e1e389811b4908b827e2406b03280224c08da21298a5233e82320178e9209a87be041811e01a94f26678ac214e85e61aa80aa02887f61ff831a0f2847a0f18ca633881a5044c11200893024b587b2032805e3a4826a041825253c999e22089761aa82ca0c640b702d811329381b102dc022017930201e8129013c7c20b640371a0811d008c0ea01080ca3a498160498232008804e04a8d8a02680ce00d8a4e2738c6e7c882fa09d92da4b9877a09382e24c482fe07d403700880ca01098160498232013812a02680ce30a862e36280ea0178a5200d81f65ee82ee4b58bde1de803202d8b764c340b70328c2a29497ba00c80b64b89412438974257c9186386814e3f0937631c88be37797f502dc27631d84560589f6900cc3ca0fe83e200c40370328042605812608c804e04a809a033862e36280ea0178aba387924248d91ce58e93ea66c803600a851e66a87361de83ca0a992d5026c62e36280ea1df8bda4028e1a490923647393ea551851e3bb8036092404f00880ca3a4809a273804e033833e7c8404f04982320268a4e0328e92273802231b82fa4b6877a62f8dca4c580ea36380b607d804e05a92e6093931102dcd8e04982320268a4e0328e92273802231b82fa4b6877a01098162f78dca03a840e18a9a6209680b64c48fc23fd9f664e6409b032802262f812608c80426058e92294809a0338c2a415811a36698424b58f021cd87962f793363b182aa37b8cca0448e3a34e8d4a)))) (q (q (q (ReplayFast.packedGroup 6 0x6c8232003800a5a1828a088896a4b981f64e28aae217840205190126ca40830138a4e06c823201881022db8b1a362809a044939644a957e3878e1a2ae8ab23f092ca5278205013c0620408b6e2c6800e002848e294804e080958604281260b189f255d8d7e0338aae2b187724579006081404f29480620408d8a01393460268112033912a55f8e1e3868aae2ae8ab23f08fe607d820602081573329379013cd8a003800a29480620408b6e2c6848e05580ce1dc8bda1478cfe44a81f655f804e5628205055cd8a003800a123958205b92e20818bce2ac8b4a387802a490923658e93ea147873e4cd818a07d840666a414f2508185040cb6e2c6800e002848e1798632180861a18b823207d81b203e818a11781ba29395424cd821e4c6930e058873e2a18a8a4b8987656482424bb83364cf40632db8b1a123814e07880620b680ce1dc851e44a957e38690064028fd63fb820608c81b2293937a1259375018c1e2053800e002848e1798632180862e08c82da03381f606c87720408ace06e815629389f255d821e08192d64c68bca0f282ba34b937a4388dfa24798061b08061078c14e2db8b1a123821a08082da033809a1dc823214781b244a8a4e55f92d656281e2081421b0538b6e2c6862e08c81b208082da0338a4e1dc8bda4b5823607882062ac9221053cb6e2c6800e002814e08694d236989c25a98aae0a78a4e0a2822207d817a0a193890a7c21a36994d2003800a2db8b1a27096a62ab814e29492d627c948e0b982361db81f608184122f598da0c281d605190e24c392e257c8e223f08ffa40493764d18dde22c8c8e5fd42870b4901271a90e1086c14e2db8b1a1238202362821a29392da06c82361db8bde08c851e4a6912644a8206617957e5358c6e6c88e1e38683ca3f09f41086c202362814e1238a524b582361db8bde147912644a985e55f9b220c08e1e38683ca0a78aae2ac8fc24bb936a3339791053c00e002863218b814e5348da608c81f606c89f25238355053c62e186860218c85e62db8b1a003800a08c81f608081b229381ba4b5931a4c382361db8bde0a1936a5358ad6417846a04f9c7a053821a35292e231393760508cce21e92ee0a783ce47b42872f7876e08d800e00281ba2938d8a12386ae2ac82e24cd9e56438980657c851638584c23f882864de42e306e8a4e1e8890e13980621748dfa2a285464de86a63f88caa1c894620f298810b7cc8669b42db36180cd0b4c1e600396b205e9e8a4b642bf03a9bed08fcb1608f41ab29381a90aecbd25b342b33608a6908acdb608a421336a821102fc10e02f403f1e0803d0abcb167cb426330b82610aacaea716414f30a814d088cc3e08842a72c08359014cb0201442a32b6924d0a6cad2593428b2939f510a0cd9a494427b29389b909dcaea4f6426f2f785a109acdaa44141970658215069c7ca2c180aa069426331d844e616425b403841a2f4860654f88da7398b8a5544197114818e01c898606542574158c2a3c0425337b902669c424b36380cd08ec7d67af823a14f423f1a081061f58db630e996e7af823b00780aa2d9971508ac7d64159081089d196352421319f87ce41684d635a9b3507ecc2e09790d231d844e0c7985a0b290561f7413727c8ace04d4067197806501ac42201a41c739697d906fd23a385406f03f806d069c45e5ec418b03e845e0b2879e5ec416f30a905e1f4846653a8b62616405b30b8466016404f30b846600381ba5ee80fa0e5804e084818e74b8982048415706e81025a3414f31c9042616413327c9211049c9f227096fd048c25e111832d044c48e044408b5ee80fe06e800e1f5846202290d20848666063411f1058766300411318b9f8102fd99a50240b708783ca7a740a3038878614740972f58b8607e408b06e97ba022406b19d80bd016d05231c9859015cfea148404f19b977a62d40270af92ed008ce9e4de401f36d8f166d08f0d005c0ca017801608089c20078da653496a600880360b39cbe69040230328016080801e36989c201794d25a997be07d990e04a8aae008800e18c80262938ade297817a08181561058a624c44027032801601082020078da6270805e53496a65ef81f6643812a18c80220358aae6058a520b982062f58412298930e0558dde4dd8ffa3889242617954e58e80b6344401f032801608089c2008805e033801e00d8dae65e804e29382f20c881be08e8dda37881b24e4820617987364e6931208c900621a841625890ca4628026548404f032805e007803600580420808dae129810e2b0981600880ce2f889c2294933627c82960a0828e0aa875e502820608c812a2ab97be401807e38881f649080d66179865007c042605802203280ce2f8801608089c20178e92038801e1e18c2601380562939c1e6fc81b24e492e635f8232402862e67b9f5d015c0ca3a4801601082022708c2601380221e180e26058be20178a524b889f20998ac6015812a28d81f63618d5218c83f650490e2) (ReplayFast.packedGroup 6 0x280de18d800229392ba00680124d589ce36b83220818abe1068e225b795f24c4918a34a9e223a1939900bc07e002802e4c080e24b580ea020df464d48136294407f293800e5ac99820008a4e4ae8b6e2c6807e003802e0029306273877203a82da0808ae630d812e0ab80a63559682040814e4d392e6402885e38695f27d5918a4c493fa05a8afa4e2407f002802e01eca4e4c180e24b6402f00b9372002805e7d18a5200480ba01080ca4d9813602482024d18d820428bda4028e1a48d9232551946a5149e6a4cd930e13887a61998b05017c0ca01792d629480e6020935100bc00229392ba01080ca273802e018818627f818a07380ca0008a4e4ae800e033820208c8d822f6931e182809d00bc00a00b804f293820203992d900bca4e03392da032800229392ba0c88206401800a02e89ce7d680a62b9975200680121dd802608c84164c486225b74027293800e053400b0138036032802600b8c3a1f5807a36a8b16003800a01f811242082323f0806e29480b62ae8ab207d808a4da40b7073800e0028106388924248c91ce553963a51a80b607d80f24da90d24b8840205199a903ccbce1068d1204699a902dc10608281224c392e2124815215b406f1f590823f08e7a2c5800e29389ce06c968634a938a4b993122ac885e1248e225b5856900bc07a0098daa01f81ce02d8a524b582362f7806e08c876605880f2055936a07d802e1039b567a1930e05197424b891865a59e224dd41631d98e7a2c58aae2ac936a53580326c897424619e224dd96e641087aa3c09e1a3e941571d980f24da94d62b580326c890e25d095f24618e227888fc23f993760558fa503cd0127c981a101bc1ce2f7800e0029bfe16587ce4c382061248ab201b81f6052841215b946e66a406f12480fe01b867a5dd93362c1931a79584c2438913a57995f215a85ae0648e2102dc1ce39e8daa2c5800e0028a4e2738d2a4b6814e4d393122f78766124885a15a913e61782d27d7811e07d92e64e28c8a058407b009807a30e87d6003800a0418daa2c58e7a044820208c8132270921220c8a5206180b202b8aae5a18d2a07d826a0ca92e64c484820f28087051885e51c407b009807e36a8b16003800a39e81ce08094d227082ce20c8a524b6814e4d38aae2b78ae634a87664e281f64c48bd600b402701e8086283800e002807e1ab81ce0338bda360809e0098232402876a386923655194523bb93363a68e9e0b284e21e9872a1cb89264de4027003800a04187ca02481da07d931a2ae8b4a387802a490963a07f81f20f2819e00997b1027c1062c58a4e053934e27f900a1da8e1a48d95465148eee4ce8e9a0b284e21e994aa6ba8b060ea97b101ec086003800a01f81ce0338d8206d8a524b582361dd80f207d80fe02781ba08c900a01e8e1a059936a490930e2b5985e19980b503ccd822f68aba387924261791ce0c08b9203c41b736081ce01f800e29389ce4b6814e4d3900a01e92f6059938a07d931231b8aee5d6408706d8b16003800a01f80ce080813236b89c25618a52053934e061943a20c900a1da81f64e28aae1068e2249095f258e918a07f9e22052939a4c48e8602141b7003800a01f81ce033820236b81b629492d627c829602f82062ab8ace4018e2207d9242104985e7a741b7073800e002807e29383224b6814e4d3938a08d877640284166c890e25d095f24618e222588abe20e885a07d94da4c4406319e8061058d4d605841b339e89ce36a8d2a30e87d63c390825a1810640a8ec60b284e25ff8c4209a8d3605f8d6a4c541a737f8ce63b189320f185e20ce82d5062c64e06241671d98236386924248c826e51a802a79a416303f8aee05984565c29c42547409319e8091044c7ca0418e7a36a8c3a420979673e8ec6519898a226407f013800e1798042017807e2938036605814e4d38162188860a03f93124c7849e05a84de06d981a14d972608381122bb8daa1cd83ca080938a0ac9395062c10613781b677b8b060c396a9061cdae5618ae65a9416f0439b6602c8b05058c23218d81f5044cdae043853503bce5234a407f032805e0138a52073807e00d810604c809a08080ce04281f6183862618d931a4c380ee4d1410b032805e04185e606e80924d18622182876a4c3931a59082060ac83ca102980e4b840ef1279bf5024c106069407f0178a52013807e00d92d607d860e18986364c6930e4d184de074849e6ff8092033937a2f887763f58e9e03b820236b810e7b440ef3608aba06f409337e903901fc0ca0178a5201380364b580fe02680ce01f8082080407f1dd8be201780fe17986ae360809e4d1862201f900a182807a4c38d5e4c682065c98ad61f8979a46c92ee4de8cb63a78091027c7762f8805e5a4806e08193364018ea65969e55026cdaa01f93461f39bfe076930e17d9319020cdae27c8ace02f40631f2845e027404f0738b6e2c68062040804e29381b208c8762020820202693960b6900a03b8111026ca4e)) (q (ReplayFast.packedGroup 6 0x2f880027d1800e76f828e19f93764d48e5a00e92c6012936a418829a01c937a4c38e9e3f18492052887615d96c23b9404b3968ff21049e922ad809500ec67e03f81ba2b681965cc400b000800a4db40030038a4e00e8a4e00380025ac403f1068ab62f3862a03790022188962462918e50a987a55398fa0468d11009cff639688625898f31006d00e396886217381c5000c00e2c49362006800229392ba00f8736009814e4d387621ce876a4c1933a03382ca36690825a18c3a37289ce04199ae08f9ebe5c5817e38d9765011c10619f946500fc6ae0038b124d889ce0068a4e0098dca00f8046664848e01281f605e8202037862a01b8e7a366968635e92e612f82420518402217805e0818ab663e90b642e942a52e93ea46286b6142896225386f23f0933a1eb908101bca4e003817a07d862a2c4936208080de053848e37289ce4e5824a0349486698938a44998064c4955e2ba9316440963a46282aa05092e609084022179ee20d481ea253939a0e4827610d92f1017cdca2738e7a366805e35e404b00680260008a4e4ae86ae0038b124d8803e011999237289ce2bc98720129396053823208092e636380ea2f6824e4c4816a4c582de29f938a4e68c4e4038e5a077404b37289ce39e8d9a01285a9017caea67285824c5404b03e81a9011c00e2c493620098dca273801a0008a4e4ae8da2041804639e8c3a5a19eca1f5823e08e801e05f90820b28e365d99715011c01a0008a4e4ae81060038b124d88026368803e27f8dca27393960538232012804607d8206106900e017969e6d38d7a4c7939a3948606018c862126405f120849e4c4804f216861e0528565012cda2372800229392ba2bc9e3a1a0819a32e9e6e0628fc27af906e4c492e6382931e4ce939a124824240c88da39694be08140470418da23728a4e46e8aea4c5817e127866a4fc969e48f403f561827900bc85a184856a60b80a100ac14a0174027293800a4e4401b6058a4e2c689ce003800a1ab812a37292da08d801a01e93061db802639e8342366820235e84be00b81f605e82d243890ea50a987a50d802a020938900ac40e18a8bde2938ab663e811600a92e62888c8a2e08d123f09002379939900bcbde3668dca0008a4e4ae8af205d816a19d82a60f28a7e39382067148c4e3f0902643a9a6a4e74027293800e4b6801a4c1848e01e8b1a6608026080824a00b81f605e9e9a0b4402f1db848e002812a37289ce0038a4e2bc9872053934e4b983fa217824e79d9312396816a0b79399009cbe20008a4e4ae800e4c1876e08d800a04a8dca2c689ce1ab804a367827a2b89c1e07d8b4e2d5820635e841212f9c525c69742461817a4b9862a011401b293800e00092ba4b68236002812a3728b1a27386ae368801a39e80760d08d7a34a81f6080807e2f782062ad817a01b9311006c00a04a8da229392da08d8dca2c689ce660801a1dd804e080802608c802e07d9e8643890da43a913a5f5969a00f938a31b8aea4c5814201793121278d2a4fc971a6d38e523f092e64e6885e3cc405f124885a187857900fc40e2f88a4e4038ab60259b1a00f80ee4c4402f1ab800a04a8a4e00380024ae92da00699821dd802608c82023728b1a2738af2066987209f805e0818c460478062436939a52e93124b98e5a12486c5006c00a04a8da20008a4e4ae8b1a2738dca09e8b5635e84822b88b4e29f814234a9c1e081998208d87760098232403841600681f64c4885a1878565006c232002812a368800229392ba2c689ce372827a2d58d7a1208ae22d38a7e05080be02b80b2029810e70786ae1a096aa2bf967661c974611d87e2006906a3e68f963e287320f186960cc802e4b940837c882aa09f407f41598422ba9cf501dc0fe36a8e7a2738a4e37286822bc9e3a39098724098e0a09f99024aa8efe5c7406f1d99b19018c9ce321838d017caf23729eee78e8da227380fe2938c6e01d903235c8b6a3828d3205c404b26d8ae609e8dca2d38b566b58a7e05a84bd00bc85e43e401b406906e3ae8ce624c87320f181ae20785d1004c7464cd400b010801a00280124b180da037802e4c0995e4d89f4629482ce4d44013006800a012801202080ea4c04013012801a7d1802e002801202e8daa1f580ca0268092082823242080824c38fc2294808a4da8ab25eb9e69012c01a00292d60389302002805e006ca4e003803a002804a03782020028a4e01280da4c1802e002800229392ba2c6804a07980d666187d636a8c3a02e8e0e26d8a4250e80a602c80ae0818e7a5a1811208c816e5ec901234a9cfa11e86920698eae4ce873a006404b293807e4b28b1a00b800a0128a4e4c1828a03a8201012c00229392ba2c6802e36a80621f5804a0a28232080931e182806d01fca4e4b28b1a00b800a0a2804d00bc042002807e00b92c603780da03592d64c093527d1995e4d88132294407f293800e00e8b1a293802e002998201f80da4b2407f293800e4c1817a4b2876a402801b) (ReplayFast.packedGroup 6 0x4c00e0009f46007801200880464dc876a4d1402300380024dc87724c0401300380020049371007c00e00092d61dd9371006c0024d4400f010802a006801e00880022c68c3a0028d9a1ab9f460038e7a41f802e4158ad208a8026091825609881f61eb8ec637b8cca38e8d3a3528dce31383ca4c093464b8930e21781466e793ca365402f0009369007c01a00a80020088b1a30e800a3669f460b1907e073801e4d493464c080ea123802e07d862a1068ab600f81d64dd930e40f8dc60a09b361eb86464cd931a23684c613f850900bc0022b6892a000802e2b69f4606e80fa1238032142803a19d97aa094821e37d937a0f2931a32a9ae500ec0027d180fa123800e019930e4c6885a5cd84c644e933646292265ff403300b8ada446980651a918a017973640f930e4dd86762189226087402f2b685fa184931a796930d007c002002802a0068b1a41f8e7a30e8d9a7d181061f59eca08f908200781f63f097fe0f29346013930d008c002294401b002802a1ab80027d1800e0328a52073801a00b93724d1936a2b4826655793522f680224c0848e092802607d80c218a9a62521930e44a9806373969a46287ea00e8ef22589376394883a5f240272b480fa06e846207e9a25008c0027d180ca29481ce09993522f6802a5578ad2368802205681f60308272013803a009930d00bc0027d180ca29481ce4dc936a2b482665578466418805a4d4956608993762f6937a179867e3968e9e0af9301006c002073800a00b80323688d9e015800200c8d9e3688d7e29481ce2b693724d493024d18bd203a848e0ae801a4de937637b901a69c85e619d851e4c3911a51a973500cc0027d180ca29481ce00a812600c80522b6805707d93724d4930207b9345014c03200a80027d180ca294812607393724d493024d18bd2092801a0ae8d0100cc02a0009f460328a5204981ce041803207d93724d493464038ab6106804e4c3866a1279ebe5a785364cd931a1308ea6096404f124804d00ece5a018403300a80027d181060328a5204981ce00381ba2b686820859ebe087844610b818e01c97aa3f08dee4dc93524d193364bb937a2f488de3a982b632c80563e18a160ae402f0009f46294800a00a808e07d802e35f8d5e3688d5236780020739f464dc93524c082ba698937a4c3903637b867269c8a862a3803256483ae03d8ec100cc6722ad8bd20328002003931a56785fe06083622769266071937500bc02e00a80027d180ca294812602381f607393724d493020929a620ae930e4de9036031402f00a80027d180ca29486ae07381063dc9ec619f9dbe1f2848235a849e13880aa1379b3615286a25ec8fc240d897225e8f1e20b93724dd930e4cd933e2f48e5a21d86b900ac00a00092d60009f4600b8d9a0328a5201286ae0738e7a08d803a08c935203980524da90562b494d6610825600c9b22438913a01a80361f6848e1c4871601792c604e802a4c38dce38e8a96705406b000807262c930e4c6849217b9735014c0e62f782360328e7a0009f46105811e43890d643a974244e93ce50d91860148036123806a4b1862a00f8ab60d981164dd930e4b88dde40f8c8e4cc406b2b6805e3f0902640f937a4dd8caa3e0993263788ee4c392e201a92ed017c2a20b0931a4c385fa5cd405300080524b18ab600a930e01c8fc24099b4a4de40530009f462b680fe1a0805e08b9d9637d93364dd931a2369e3500ec2360009f4636680ca294804a073821241680364d4848e0388bde031930e00e936a2b4880e53581ca4c69d324b185fe4b89a627e78a1a045403b00080c64c38bde038848e08d803a0d992c500ecada1a1803a0a882c25ce937a4c6930e4dd8caa17a8fce21d856a44f912e61793ce0c08b963dd404b5348aca27096a500ecada1a19ea500bc04200092d64dc82360008b1a7d18a52002936600e9346012936a099935203980524c0848e092802e4c3806e4b19e9a7a1406f2b48be27d181ba19d813e0a692e24de9f5e3a78fde59640532b48be208d8002368815a00892c61039e8609c90e25d0913a461802a258930e21880272308071008c0521a093760a68022009404b000803a4d18be208d8a52403841601293020389c5243890d643a974260193ce5a69186392937a37b806e4b180d218a8d9e2b2896250b88624dd406f0008a5237b848e2b681c24d4824a071851e4dd85e64069a71012c0027d1828e4d4811e43890d644e93ce392937a37b805e4b1804a00a93764c3901a01c405f36880027d1868203f81ba2b697aa085930e0508492216857500ecbe208d80027d18a5200e930212380e2017936a2b4880e09990624c6935209281ca4b185fe698851e4c3912637386726178e467a79e560c08a9e2a983ca0f793360a49a2e4bb405f0008a5200e93020388be208d800e01792c61049b2243890d643a913a4f3969a3658e4a4c3937a373867240d9b3635f8d5e07193762769be5017c0022948ada07086864d4824a057403b))) (q (ReplayFast.packedGroup 2 0x39e801e30e907e4208f0e4098ec600082321d88035000c01e0009f460b280ca0048e7a366800e1cd8c3a41f984200b8a52012801a7b2823e041889a13881f65c583ca09a80de2ad825e12092e24c380864d1401f00480027d18a52003801e08492d61db8035007c00e00092d61d98231) (ReplayFast.packedGroup 1 0x200192ae00080064ac400300280020059329002c016293932e000c042002800e1cd80ca0048d9a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut.1 cut.2.2.1 cut.2.2.2
  have zu := m.upC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z61:=zl 1 0 [3,5,9,17,33] (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z153:=zu 3 0 [1,7,19] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z155:=zu 3 0 [1,11,19] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z473:=zu 9 0 [11,1,25] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z517:=zu 10 0 [11,14,2] (by decide)
  have Z518:=zu 10 0 [11,14,26] (by decide)
  have Z519:=zu 10 0 [11,14,42] (by decide)
  have Z520:=zu 10 0 [11,2,26] (by decide)
  have Z521:=zu 10 0 [11,2,42] (by decide)
  have Z522:=zu 10 0 [11,26,42] (by decide)
  have Z529:=zu 10 0 [14,2,26] (by decide)
  have Z530:=zu 10 0 [14,2,42] (by decide)
  have Z531:=zu 10 0 [14,26,42] (by decide)
  have Z538:=zl 10 0 [8,14,2,26,42] (by decide)
  have Z543:=zu 10 1 [11,14,2] (by decide)
  have Z544:=zu 10 1 [11,14,26] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z546:=zu 10 1 [11,2,26] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z555:=zu 10 1 [14,2,26] (by decide)
  have Z556:=zu 10 1 [14,2,42] (by decide)
  have Z557:=zu 10 1 [14,26,42] (by decide)
  have Z558:=zu 10 1 [2,26,42] (by decide)
  have Z561:=zl 10 1 [11,8,14,26,42] (by decide)
  have Z562:=zl 10 1 [11,8,2,26,42] (by decide)
  have Z564:=zl 10 1 [8,14,2,26,42] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z621:=zu 12 0 [13,14,28] (by decide)
  have Z640:=zl 12 0 [13,14,8,4,44] (by decide)
  have Z647:=zu 12 1 [13,14,28] (by decide)
  have Z669:=zl 12 1 [13,8,4,28,44] (by decide)
  have Z670:=zl 12 1 [14,8,4,28,44] (by decide)
  have Z671:=m.sepC 13 (by decide)
  have Z689:=zu 13 0 [9,5,45] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z706:=zu 13 1 [12,5,45] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z738:=zu 14 0 [12,6,30] (by decide)
  have Z739:=zu 14 0 [12,6,46] (by decide)
  have Z740:=zu 14 0 [12,30,46] (by decide)
  have Z742:=zu 14 0 [10,6,46] (by decide)
  intro h5 h9 h45 h53 h73 h81 h109 h115 h117 h121
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u37 := (m.pinC 36 0 (by decide))
  have u101 := (m.pinC 36 1 (by decide))
  have u38 := (R u53 (R u37 (zu 36 0 [37,52] (by decide)) 37) 53)
  have u39 := (R u53 (R u37 (zu 36 0 [38,52] (by decide)) 37) 53)
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u50 := (R u53 (R u49 (zu 48 0 [49,52] (by decide)) 49) 53)
  have u51 := (R u53 (R u49 (zu 48 0 [50,52] (by decide)) 49) 53)
  have u54 := (R u53 (R u49 (R u37 (zu 52 0 [53,48,36] (by decide)) 37) 49) 53)
  have u55 := (R u53 (R u49 (R u37 (zu 52 0 [54,48,36] (by decide)) 37) 49) 53)
  have u61 := (R u53 (R u49 (R u37 (zu 52 0 [48,60,36] (by decide)) 37) 49) 53)
  have u21 := (R u53 (R u49 (R u37 (zu 52 0 [48,36,20] (by decide)) 37) 49) 53)
  have u33 := (m.missC 0 (by decide))
  have u97 := (m.missC 1 (by decide))
  have u69 := (R u53 (m.shareC 4 1 52 0 (by decide)) 53)
  have u17 := (R u53 (m.shareC 16 0 52 0 (by decide)) 53)
  have u57 := (R u53 (m.shareC 52 0 56 0 (by decide)) 53)
  have u114 := (R (R (R (R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have bk1 := C4Bank424224421x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk41 := C4Bank424224421x41 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u41 (@R f) m.upC
  have bk65 := C4Bank424224421x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk101 := C4Bank424224421x101 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u101 (@R f) m.upC
  have bk105 := C4Bank424224421x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have bk113 := C4Bank424224421x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s39833 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zu 63 0 [61,47,31] (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,(zu 15 0 [13,7,31] (by decide)),(zu 28 1 [29,24,60] (by decide)),(zu 43 0 [47,35,11] (by decide))⟩,⟨⟨Z174,(zb 13 4 (by decide)),Z174,Z174⟩,(zu 19 0 [17,23,27] (by decide)),(zu 30 1 [31,28,22] (by decide)),(zl 47 0 [46,45,43,39,63] (by decide))⟩,⟨⟨Z387,(zb 47 0 (by decide)),Z387,Z387⟩,(zu 23 0 [22,19,55] (by decide)),(R (R (zl 34 1 [35,32,38,50,2] (by decide)) u97 97) u115 115),(R (R (zl 54 1 [55,52,50,62,22] (by decide)) u115 115) u117 117)⟩,⟨⟨Z589,(R (R (R (m.outerC [19,37,50] (by decide)) u38 38) u51 51) u115 115),Z589,Z589⟩,(zl 26 0 [27,24,30,18,10] (by decide)),(zu 39 1 [47,55,7] (by decide)),(zl 59 1 [58,57,63,51,43] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1,(zu 63 1 [61,59,47] (by decide)),bk65.1.2.1.1,bk65.1.2.1.1⟩,(zu 15 1 [14,31,47] (by decide)),(zu 29 0 [28,31,21] (by decide)),(zu 43 1 [47,59,11] (by decide))⟩,⟨⟨Z247,(zb 22 0 (by decide)),Z247,Z247⟩,(zl 19 1 [17,23,27,3,51] (by decide)),(m.sepC 31 (by decide)),(zl 47 1 [46,45,43,63,15] (by decide))⟩,⟨⟨Z476,(zb 55 4 (by decide)),Z476,Z476⟩,(zu 23 1 [22,21,7] (by decide)),(zl 35 1 [34,33,43,51,3] (by decide)),(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (m.outerC [28,38,50] (by decide)) u39 39) u51 51) u115 115),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,(zu 27 0 [26,25,11] (by decide)),bk41.1.1.2.1,(R (zl 61 0 [63,57,53,45,29] (by decide)) u54 54)⟩⟩,⟨⟨⟨bk1.2.1.2.2.1,(zb 1 3 (by decide)),bk1.2.1.2.2.1,bk1.2.1.2.2.1⟩,(m.sepC 17 (by decide)),(zu 29 1 [28,31,25] (by decide)),(zu 45 1 [47,61,13] (by decide))⟩,⟨⟨(R Z295 u69 69),(zb 31 1 (by decide)),(R Z295 u69 69),(R Z295 u69 69)⟩,(zu 21 1 [23,17,5] (by decide)),(zu 31 1 [27,23,63] (by decide)),(zu 51 0 [55,59,35] (by decide))⟩,⟨⟨(R Z507 u73 73),(m.conC 7 (by decide)),(R Z507 u73 73),(R Z507 u73 73)⟩,(zu 23 1 [19,7,55] (by decide)),bk101.2.2.1.2.2,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z721,(R (R (R (m.outerC [38,42,50] (by decide)) u39 39) u51 51) u115 115),Z721,Z721⟩,(zu 27 0 [31,11,59] (by decide)),bk41.2.1.1.2.2,(R (R (zl 62 0 [63,60,54,46,30] (by decide)) u55 55) u61 61)⟩⟩,⟨⟨⟨Z147,(zb 7 4 (by decide)),Z147,Z147⟩,(m.sepC 18 (by decide)),(zu 29 1 [25,13,61] (by decide)),(zu 46 1 [47,42,62] (by decide))⟩,⟨⟨Z335,(zb 35 1 (by decide)),Z335,Z335⟩,(zu 22 1 [20,18,30] (by decide)),(R u114 (zu 33 1 [35,41,49] (by decide)) 114),(R (zl 51 1 [50,55,59,35,19] (by decide)) u115 115)⟩,⟨⟨Z544,(R (m.outerC [7,22,38] (by decide)) u39 39),Z544,Z544⟩,(zl 25 0 [24,27,17,9,57] (by decide)),(R (R (zl 39 0 [38,37,47,55,7] (by decide)) u38 38) u39 39),(R (R (zl 58 1 [59,56,50,42,26] (by decide)) u115 115) u121 121)⟩,⟨(zl 14 1 [15,10,6,30,46] (by decide)),(zu 27 1 [25,19,59] (by decide)),bk105.2.2.1.2.1,(m.sepC 63 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2,(zu 63 0 [55,47,31] (by decide)),bk1.1.1.2.2.2,bk1.1.1.2.2.2⟩,(zu 15 0 [11,7,47] (by decide)),(zu 28 1 [30,24,20] (by decide)),(zu 43 1 [42,47,59] (by decide))⟩,⟨⟨Z178,(zb 18 5 (by decide)),Z178,Z178⟩,(zl 19 0 [18,17,23,3,51] (by decide)),(zu 30 1 [31,26,14] (by decide)),(zl 47 0 [46,43,39,63,15] (by decide))⟩,⟨⟨Z401,(zb 47 4 (by decide)),Z401,Z401⟩,(zu 23 0 [21,19,31] (by decide)),(zu 35 0 [34,33,39] (by decide)),(zu 55 0 [63,39,23] (by decide))⟩,⟨⟨Z603,(R (R (R (m.outerC [21,38,50] (by decide)) u39 39) u51 51) u115 115),Z603,Z603⟩,(zu 26 1 [27,18,58] (by decide)),bk41.1.1.1.1,(zl 59 1 [58,63,51,43,27] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2,(zu 63 1 [61,47,31] (by decide)),bk65.1.2.1.2,bk65.1.2.1.2⟩,(zu 15 1 [13,7,31] (by decide)),(zu 29 0 [28,25,61] (by decide)),(zu 45 0 [47,41,61] (by decide))⟩,⟨⟨Z264,(zb 22 4 (by decide)),Z264,Z264⟩,(R (R (R (zl 20 1 [22,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(zl 31 0 [30,29,27,23,63] (by decide)),(R u114 bk113.1.1.2.2.2 114)⟩,⟨⟨(R Z484 u9 9),(m.conC 2 (by decide)),(R Z484 u9 9),(R Z484 u9 9)⟩,(zu 23 1 [22,19,55] (by decide)),(R (R (R u101 (R (R (zl 36 1 [37,38,32,44,52,4] (by decide)) u69 69) u97 97) 101) u109 109) u117 117),(m.sepC 57 (by decide))⟩,⟨⟨Z692,(R (R (R (m.outerC [35,37,50] (by decide)) u38 38) u51 51) u115 115),Z692,Z692⟩,(zu 27 0 [26,31,59] (by decide)),bk105.1.1.2.2.1,(zu 61 1 [63,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.2,(zb 1 5 (by decide)),bk65.2.2.1.2.2,bk65.2.2.1.2.2⟩,(zu 17 0 [21,25,1] (by decide)),(zu 29 1 [28,25,21] (by decide)),(zu 45 1 [37,61,13] (by decide))⟩,⟨⟨Z300,(zb 31 5 (by decide)),Z300,Z300⟩,(zl 21 1 [20,23,17,5,53] (by decide)),(zl 31 1 [30,29,27,23,63] (by decide)),(R (R (zl 51 0 [50,49,55,59,19] (by decide)) u50 50) u51 51)⟩,⟨⟨Z512,(zb 61 5 (by decide)),Z512,Z512⟩,(zl 23 1 [22,21,31,7,55] (by decide)),bk101.2.1.1.2,(R u114 (zu 57 1 [49,41,25] (by decide)) 114)⟩,⟨⟨Z738,(R (R (R (m.outerC [38,50,55] (by decide)) u39 39) u51 51) u115 115),Z738,Z738⟩,(zu 27 1 [26,25,11] (by decide)),bk41.1.2.2.2.2,(zu 62 1 [63,58,30] (by decide))⟩⟩,⟨⟨⟨Z151,(zb 10 5 (by decide)),Z151,Z151⟩,(zu 18 0 [22,26,2] (by decide)),(zu 30 0 [31,28,22] (by decide)),(zu 46 1 [47,62,14] (by decide))⟩,⟨⟨Z345,(zb 39 0 (by decide)),Z345,Z345⟩,(zl 22 1 [23,20,18,30,6] (by decide)),(zu 33 1 [37,41,1] (by decide)),(zu 53 1 [55,61,37] (by decide))⟩,⟨⟨Z548,(R (R (m.outerC [11,19,50] (by decide)) u51 51) u115 115),Z548,Z548⟩,(zu 25 1 [27,9,57] (by decide)),(zu 39 1 [38,47,55] (by decide)),(zu 59 0 [57,63,27] (by decide))⟩,⟨(zu 15 0 [14,13,7] (by decide)),(zu 27 1 [31,11,59] (by decide)),(zu 43 0 [42,47,59] (by decide)),(zu 63 0 [62,61,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.1,(zu 63 1 [62,61,31] (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,(zu 15 1 [14,13,7] (by decide)),(zu 28 1 [24,20,60] (by decide)),(zu 43 1 [42,59,11] (by decide))⟩,⟨⟨Z182,(zb 19 3 (by decide)),Z182,Z182⟩,(zu 19 1 [18,23,51] (by decide)),(zu 30 1 [31,14,62] (by decide)),(zu 47 1 [45,39,63] (by decide))⟩,⟨⟨Z405,(zb 51 1 (by decide)),Z405,Z405⟩,(zu 23 0 [21,31,55] (by decide)),(zl 35 0 [34,33,39,43,3] (by decide)),(R (R (zl 55 0 [54,53,63,39,23] (by decide)) u54 54) u55 55)⟩,⟨⟨Z614,(R (m.outerC [22,38,55] (by decide)) u39 39),Z614,Z614⟩,(zl 26 1 [27,24,30,18,10] (by decide)),bk41.1.1.2.2.2,(R (R (R (zl 60 1 [61,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z87,(zu 63 1 [55,47,31] (by decide)),Z87,Z87⟩,(zu 15 1 [11,7,47] (by decide)),(zu 29 0 [31,25,61] (by decide)),(R (R (zl 45 0 [44,47,41,37,61] (by decide)) u38 38) u45 45)⟩,⟨⟨Z287,(zb 25 2 (by decide)),Z287,Z287⟩,(zu 21 0 [17,29,5] (by decide)),(zl 31 0 [29,27,23,15,63] (by decide)),(R u114 bk113.1.2.2.2.1 114)⟩,⟨⟨Z499,(m.conC 8 (by decide)),Z499,Z499⟩,(zu 23 1 [21,19,31] (by decide)),bk101.1.2.2.1,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨Z697,(R (R (R (m.outerC [37,41,50] (by decide)) u38 38) u51 51) u115 115),Z697,Z697⟩,(zu 27 0 [25,31,19] (by decide)),bk105.1.2.2.2.2,(zl 61 1 [60,63,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.1,(zb 2 3 (by decide)),bk65.2.2.1.1,bk65.2.2.1.1⟩,(zu 17 1 [19,25,1] (by decide)),(zu 29 1 [31,25,21] (by decide)),(R (zl 45 1 [44,41,37,61,13] (by decide)) u109 109)⟩,⟨⟨Z317,(zb 33 2 (by decide)),Z317,Z317⟩,(zu 22 0 [23,18,30] (by decide)),(zl 31 1 [29,27,23,15,63] (by decide)),(R u114 (zu 51 1 [49,55,19] (by decide)) 114)⟩,⟨⟨Z520,(zb 62 2 (by decide)),Z520,Z520⟩,(R (R (R (zl 24 1 [25,26,16,8,56] (by decide)) u73 73) u81 81) u121 121),bk101.2.2.1.1,(zu 58 0 [59,62,26] (by decide))⟩,⟨(zu 14 0 [10,30,46] (by decide)),(zu 27 1 [26,31,59] (by decide)),bk105.2.2.2.1,(zu 62 1 [60,58,54] (by decide))⟩⟩,⟨⟨⟨Z155,(zb 11 3 (by decide)),Z155,Z155⟩,(zu 18 1 [19,26,2] (by decide)),(zu 30 0 [31,26,62] (by decide)),(zu 46 1 [38,62,14] (by decide))⟩,⟨⟨(R Z352 u69 69),(zb 41 4 (by decide)),(R Z352 u69 69),(R Z352 u69 69)⟩,(zl 22 1 [20,18,30,6,54] (by decide)),(m.sepC 34 (by decide)),(R u114 (zu 53 1 [49,37,21] (by decide)) 114)⟩,⟨⟨Z558,(R (R (R (m.outerC [13,37,50] (by decide)) u38 38) u51 51) u115 115),Z558,Z558⟩,(zl 25 1 [24,29,17,9,57] (by decide)),(zu 39 1 [37,35,55] (by decide)),(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨(zu 15 0 [14,11,31] (by decide)),(zl 27 1 [26,25,31,11,59] (by decide)),(zu 43 0 [42,59,11] (by decide)),(zu 63 0 [62,55,47] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.2.1,(zu 63 1 [62,55,47] (by decide)),bk1.1.2.2.2.1,bk1.1.2.2.2.1⟩,(zu 15 1 [14,11,31] (by decide)),(zl 28 1 [29,30,24,12,60] (by decide)),(zu 43 1 [41,35,59] (by decide))⟩,⟨⟨Z186,(zb 21 1 (by decide)),Z186,Z186⟩,(zl 19 1 [18,17,23,27,51] (by decide)),(zu 30 1 [26,22,14] (by decide)),(zu 47 1 [43,63,15] (by decide))⟩,⟨⟨Z472,(zb 55 1 (by decide)),Z472,Z472⟩,(zu 23 0 [19,7,55] (by decide)),(zl 35 0 [33,39,43,51,3] (by decide)),(zu 55 1 [53,63,23] (by decide))⟩,⟨⟨Z618,(R (m.outerC [25,38,55] (by decide)) u39 39),Z618,Z618⟩,(zl 26 1 [24,30,18,10,58] (by decide)),bk41.1.2.1.2.2,(R (R (zl 61 0 [60,63,57,53,29] (by decide)) u54 54) u61 61)⟩⟩,⟨⟨⟨bk1.2.2.1.1,(zb 1 1 (by decide)),bk1.2.2.1.1,bk1.2.2.1.1⟩,(zl 15 1 [14,13,11,7,47] (by decide)),(zu 29 0 [25,21,13] (by decide)),(zu 45 1 [47,41,61] (by decide))⟩,⟨⟨Z291,(zb 28 0 (by decide)),Z291,Z291⟩,(R (R (zl 21 0 [20,23,29,5,53] (by decide)) u21 21) u54 54),(zu 31 1 [30,15,63] (by decide)),(R u114 bk113.1.2.2.2.2 114)⟩,⟨⟨Z503,(m.conC 0 (by decide)),Z503,Z503⟩,(zu 23 1 [21,31,55] (by decide)),bk101.1.2.2.2.1,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨Z710,(R (R (R (m.outerC [37,50,59] (by decide)) u38 38) u51 51) u115 115),Z710,Z710⟩,(zu 27 0 [25,19,59] (by decide)),bk41.2.2.1.2.1,(zu 62 0 [58,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.2.1,(zb 7 0 (by decide)),bk65.2.1.2.2.1,bk65.2.1.2.2.1⟩,(R u114 (zu 17 1 [21,25,49] (by decide)) 114),(zu 29 1 [31,21,61] (by decide)),(zu 46 0 [47,62,14] (by decide))⟩,⟨⟨Z331,(zb 34 2 (by decide)),Z331,Z331⟩,(R (R (zl 22 0 [23,20,18,6,54] (by decide)) u21 21) u55 55),(R (R (R (zl 33 0 [32,37,41,49,1] (by decide)) u33 33) u38 38) u50 50),(zu 51 1 [55,59,35] (by decide))⟩,⟨⟨Z530,(R (R (R (m.outerC [1,38,50] (by decide)) u39 39) u51 51) u115 115),Z530,Z530⟩,(zu 25 0 [17,9,57] (by decide)),(zu 39 0 [35,47,55] (by decide)),(zu 58 1 [59,42,26] (by decide))⟩,⟨(zl 14 1 [15,12,10,6,30] (by decide)),(zu 27 1 [25,31,19] (by decide)),bk105.2.2.1.1,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨Z159,(zb 12 2 (by decide)),Z159,Z159⟩,(R (R (zl 18 1 [19,16,26,2,50] (by decide)) u81 81) u115 115),(zu 30 0 [26,22,14] (by decide)),(R (zl 46 1 [47,44,38,62,14] (by decide)) u109 109)⟩,⟨⟨Z376,(zb 45 2 (by decide)),Z376,Z376⟩,(zu 23 0 [22,21,7] (by decide)),(zu 34 1 [35,38,2] (by decide)),(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z565,(R (R (R (m.outerC [14,38,50] (by decide)) u39 39) u51 51) u115 115),Z565,Z565⟩,(zu 26 0 [24,30,18] (by decide)),(zu 39 1 [37,55,7] (by decide)),(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨(zu 15 0 [14,31,47] (by decide)),(R (R (zl 28 0 [29,24,20,12,60] (by decide)) u21 21) u61 61),(zu 43 0 [41,35,59] (by decide)),(zu 63 0 [61,59,47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1,(zu 63 0 [59,55,47] (by decide)),bk65.1.1.1.1,bk65.1.1.1.1⟩,(zu 15 0 [13,7,47] (by decide)),(zu 28 1 [29,20,12] (by decide)),(zu 43 0 [47,59,11] (by decide))⟩,⟨⟨Z175,(zb 13 5 (by decide)),Z175,Z175⟩,(zu 19 0 [17,23,51] (by decide)),(zu 30 1 [31,28,14] (by decide)),(zl 47 0 [46,45,43,39,15] (by decide))⟩,⟨⟨Z396,(zb 47 1 (by decide)),Z396,Z396⟩,(zu 23 0 [22,31,7] (by decide)),(R (R (zl 34 1 [35,32,42,50,2] (by decide)) u97 97) u115 115),(R (R (zl 54 1 [55,52,50,38,22] (by decide)) u115 115) u117 117)⟩,⟨⟨Z590,(R (R (R (m.outerC [19,38,50] (by decide)) u39 39) u51 51) u115 115),Z590,Z590⟩,(zl 26 0 [27,30,18,10,58] (by decide)),(zl 39 1 [38,37,35,47,55] (by decide)),(zl 59 1 [58,57,63,51,27] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1,(zu 63 1 [61,59,31] (by decide)),bk65.1.1.2.1,bk65.1.1.2.1⟩,(zu 15 1 [13,11,7] (by decide)),(zu 29 0 [28,31,61] (by decide)),(zl 43 1 [42,47,35,59,11] (by decide))⟩,⟨⟨Z258,(zb 22 1 (by decide)),Z258,Z258⟩,(zu 20 1 [21,22,28] (by decide)),(zu 31 0 [30,15,63] (by decide)),(zl 47 1 [46,45,39,63,15] (by decide))⟩,⟨⟨Z477,(zb 55 5 (by decide)),Z477,Z477⟩,(zu 23 1 [22,21,55] (by decide)),(zl 35 1 [34,39,43,51,3] (by decide)),(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R (m.outerC [31,37,50] (by decide)) u38 38) u51 51) u115 115),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,(zu 27 0 [26,25,59] (by decide)),bk41.1.2.2.2.1,(zu 61 1 [60,53,45] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.2.2,(m.conC 9 (by decide)),bk1.2.1.2.2.2,bk1.2.1.2.2.2⟩,(zu 17 0 [19,21,25] (by decide)),(zu 29 1 [28,31,21] (by decide)),(zu 45 1 [41,37,61] (by decide))⟩,⟨⟨(R Z296 u69 69),(zb 31 2 (by decide)),(R Z296 u69 69),(R Z296 u69 69)⟩,(zu 21 1 [23,5,53] (by decide)),(zu 31 1 [27,15,63] (by decide)),(zu 51 0 [55,59,19] (by decide))⟩,⟨⟨(R Z508 u73 73),(zb 61 2 (by decide)),(R Z508 u73 73),(R Z508 u73 73)⟩,(zu 23 1 [31,7,55] (by decide)),bk101.2.2.2.1,(R u114 (zu 57 1 [61,49,41] (by decide)) 114)⟩,⟨⟨Z722,(R (m.outerC [38,42,55] (by decide)) u39 39),Z722,Z722⟩,(zu 27 0 [19,11,59] (by decide)),bk41.2.1.2.1,(R (zl 62 0 [63,58,54,46,30] (by decide)) u55 55)⟩⟩,⟨⟨⟨Z148,(zb 7 5 (by decide)),Z148,Z148⟩,(zu 18 0 [19,22,26] (by decide)),(zu 29 1 [21,13,61] (by decide)),(zu 46 1 [47,42,14] (by decide))⟩,⟨⟨Z336,(zb 35 2 (by decide)),Z336,Z336⟩,(zu 22 1 [20,18,6] (by decide)),(zu 33 1 [35,41,1] (by decide)),(R u114 (zu 53 1 [55,49,61] (by decide)) 114)⟩,⟨⟨Z545,(R (R (R (m.outerC [7,37,50] (by decide)) u38 38) u51 51) u115 115),Z545,Z545⟩,(zl 25 0 [27,29,17,9,57] (by decide)),(zu 39 1 [38,35,47] (by decide)),(R (R (zl 58 1 [56,62,50,42,26] (by decide)) u115 115) u121 121)⟩,⟨(zl 14 1 [12,10,6,30,46] (by decide)),(zu 27 1 [25,11,59] (by decide)),(zl 42 1 [43,46,34,58,10] (by decide)),(zu 63 0 [62,61,59] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1,(zu 63 1 [62,61,59] (by decide)),bk1.1.2.1.1,bk1.1.2.1.1⟩,(zu 15 0 [11,31,47] (by decide)),(zu 28 1 [30,24,60] (by decide)),(zu 43 1 [42,47,11] (by decide))⟩,⟨⟨Z179,(zb 19 0 (by decide)),Z179,Z179⟩,(zl 19 0 [18,17,27,3,51] (by decide)),(zu 30 1 [31,26,62] (by decide)),(zl 47 0 [45,43,39,63,15] (by decide))⟩,⟨⟨Z402,(m.conC 10 (by decide)),Z402,Z402⟩,(zu 23 0 [21,19,7] (by decide)),(zu 35 0 [34,39,51] (by decide)),(R (R (zl 55 0 [54,53,51,63,39] (by decide)) u54 54) u55 55)⟩,⟨⟨Z610,(R (m.outerC [21,38,55] (by decide)) u39 39),Z610,Z610⟩,(zu 26 1 [27,10,58] (by decide)),bk105.1.1.1.1,(zl 59 1 [57,63,51,43,27] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.2,(zu 63 1 [59,55,47] (by decide)),bk65.1.2.2.2.2,bk65.1.2.2.2.2⟩,(zu 15 1 [13,7,47] (by decide)),(zu 29 0 [28,21,13] (by decide)),(zu 45 0 [47,41,13] (by decide))⟩,⟨⟨Z284,(zb 22 5 (by decide)),Z284,Z284⟩,(zu 21 0 [23,17,29] (by decide)),(zl 31 0 [30,29,27,15,63] (by decide)),(R u114 bk113.1.2.1.1 114)⟩,⟨⟨Z496,(zb 59 0 (by decide)),Z496,Z496⟩,(zu 23 1 [22,31,7] (by decide)),bk101.1.1.2.2.2,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨Z693,(R (R (R (m.outerC [35,38,50] (by decide)) u39 39) u51 51) u115 115),Z693,Z693⟩,(zu 27 0 [26,19,11] (by decide)),bk105.1.2.1.1,(zu 61 1 [63,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.2.1,(m.conC 11 (by decide)),bk65.2.2.2.1,bk65.2.2.2.1⟩,(zu 17 1 [19,21,25] (by decide)),(zu 29 1 [28,25,13] (by decide)),(R (zl 45 1 [44,47,41,37,13] (by decide)) u109 109)⟩,⟨⟨Z305,(m.conC 11 (by decide)),Z305,Z305⟩,(zl 21 1 [20,23,29,5,53] (by decide)),(zl 31 1 [30,29,27,15,63] (by decide)),(R (R (zl 51 0 [50,49,55,35,19] (by decide)) u50 50) u51 51)⟩,⟨⟨Z517,(zb 62 0 (by decide)),Z517,Z517⟩,(m.sepC 24 (by decide)),bk101.2.1.2.1,(R (zl 57 1 [56,59,61,41,25] (by decide)) u121 121)⟩,⟨⟨Z739,(R (R (R (m.outerC [38,50,59] (by decide)) u39 39) u51 51) u115 115),Z739,Z739⟩,(zu 27 1 [26,25,59] (by decide)),bk41.2.1.2.2.1,(zu 62 1 [63,54,46] (by decide))⟩⟩,⟨⟨⟨Z152,(zb 11 0 (by decide)),Z152,Z152⟩,(R (R (zl 18 0 [16,22,26,2,50] (by decide)) u17 17) u51 51),(zu 30 0 [31,28,62] (by decide)),(zu 46 1 [42,38,62] (by decide))⟩,⟨⟨Z346,(zb 41 1 (by decide)),Z346,Z346⟩,(zl 22 1 [23,20,18,6,54] (by decide)),(R u114 (zu 33 1 [37,49,1] (by decide)) 114),(zu 53 1 [55,37,21] (by decide))⟩,⟨⟨Z555,(R (R (R (m.outerC [11,37,50] (by decide)) u38 38) u51 51) u115 115),Z555,Z555⟩,(zl 25 1 [24,27,29,17,57] (by decide)),(zu 39 1 [38,47,7] (by decide)),(zu 59 0 [57,51,27] (by decide))⟩,⟨(zu 15 0 [14,13,31] (by decide)),(zu 27 1 [19,11,59] (by decide)),(zu 43 0 [42,47,11] (by decide)),(zu 63 0 [62,59,55] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1,(zu 63 1 [62,59,55] (by decide)),bk1.1.2.1.2.1,bk1.1.2.1.2.1⟩,(zu 15 1 [14,13,31] (by decide)),(zu 28 1 [24,12,60] (by decide)),(zu 43 1 [41,47,35] (by decide))⟩,⟨⟨Z183,(zb 19 4 (by decide)),Z183,Z183⟩,(zu 19 1 [17,23,27] (by decide)),(zu 30 1 [28,26,62] (by decide)),(zu 47 1 [45,39,15] (by decide))⟩,⟨⟨Z459,(zb 51 4 (by decide)),Z459,Z459⟩,(zu 23 0 [21,7,55] (by decide)),(zl 35 0 [34,33,39,51,3] (by decide)),(R (zl 55 0 [54,51,63,39,23] (by decide)) u55 55)⟩,⟨⟨Z615,(R (m.outerC [25,26,38] (by decide)) u39 39),Z615,Z615⟩,(zl 26 1 [27,24,30,10,58] (by decide)),bk41.1.1.2.2.1,(R (R (R (zl 60 1 [62,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨bk1.2.2.2.2.2,(zl 63 1 [62,61,59,55,31] (by decide)),bk1.2.2.2.2.2,bk1.2.2.2.2.2⟩,(zu 15 1 [11,31,47] (by decide)),(zu 29 0 [31,21,13] (by decide)),(R (R (zl 45 0 [44,47,41,37,13] (by decide)) u38 38) u45 45)⟩,⟨⟨Z288,(zb 26 0 (by decide)),Z288,Z288⟩,(R (zl 21 0 [20,23,17,29,5] (by decide)) u21 21),(zu 31 1 [30,27,23] (by decide)),(R u114 bk113.1.2.2.1 114)⟩,⟨⟨Z500,(zb 59 3 (by decide)),Z500,Z500⟩,(zu 23 1 [21,19,7] (by decide)),bk101.1.1.1.2,(R (R (zl 57 0 [56,59,61,49,41] (by decide)) u50 50) u57 57)⟩,⟨⟨Z698,(R (R (R (m.outerC [37,42,50] (by decide)) u38 38) u51 51) u115 115),Z698,Z698⟩,(zu 27 0 [25,31,11] (by decide)),bk105.2.1.1.1,(zl 61 1 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.1,(zb 2 4 (by decide)),bk65.2.2.1.2.1,bk65.2.2.1.2.1⟩,(R u114 (zu 17 1 [19,25,49] (by decide)) 114),(zu 29 1 [31,25,13] (by decide)),(m.sepC 46 (by decide))⟩,⟨⟨(R (R Z322 u5 5) u39 39),(zb 33 3 (by decide)),(R (R Z322 u5 5) u39 39),(R (R Z322 u5 5) u39 39)⟩,(zu 22 0 [23,18,6] (by decide)),(m.sepC 33 (by decide)),(R u114 (zu 51 1 [49,59,35] (by decide)) 114)⟩,⟨⟨Z521,(zb 62 4 (by decide)),Z521,Z521⟩,(R (R (R (zl 24 1 [25,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),bk101.2.2.1.2.1,(zu 58 0 [59,42,26] (by decide))⟩,⟨(zl 14 0 [15,10,6,30,46] (by decide)),(zu 27 1 [26,19,11] (by decide)),bk105.2.2.2.2.2,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨Z156,(zb 11 4 (by decide)),Z156,Z156⟩,(zu 18 1 [22,26,2] (by decide)),(zu 30 0 [31,22,14] (by decide)),(R (zl 46 1 [47,44,42,38,62] (by decide)) u109 109)⟩,⟨⟨Z353,(zb 41 5 (by decide)),Z353,Z353⟩,(m.sepC 23 (by decide)),(zu 34 0 [35,42,2] (by decide)),(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨(R Z561 u73 73),(R (R (R (m.outerC [13,38,50] (by decide)) u39 39) u51 51) u115 115),(R Z561 u73 73),(R Z561 u73 73)⟩,(zl 25 1 [27,29,17,9,57] (by decide)),(zu 39 1 [37,35,7] (by decide)),(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨(zu 15 0 [14,11,47] (by decide)),(zl 27 1 [26,31,19,11,59] (by decide)),(zu 43 0 [41,47,35] (by decide)),(zu 63 0 [62,55,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.1.2.2,(zu 63 1 [62,55,31] (by decide)),bk1.1.1.1.2.2,bk1.1.1.1.2.2⟩,(zu 15 1 [14,11,47] (by decide)),(zl 28 1 [29,24,20,12,60] (by decide)),(zu 43 1 [41,35,11] (by decide))⟩,⟨⟨Z187,(zb 21 2 (by decide)),Z187,Z187⟩,(zl 19 1 [18,17,23,3,51] (by decide)),(zu 30 1 [26,22,62] (by decide)),(zu 47 1 [39,63,15] (by decide))⟩,⟨⟨Z473,(zb 55 2 (by decide)),Z473,Z473⟩,(zu 23 0 [31,7,55] (by decide)),(zl 35 1 [34,33,39,43,51] (by decide)),(zu 55 1 [63,39,23] (by decide))⟩,⟨⟨Z621,(R (R (R (m.outerC [26,37,50] (by decide)) u38 38) u51 51) u115 115),Z621,Z621⟩,(m.sepC 27 (by decide)),bk41.1.2.2.1.1,(R (zl 61 0 [60,63,57,45,29] (by decide)) u61 61)⟩⟩,⟨⟨⟨bk1.2.2.1.2.1,(m.conC 7 (by decide)),bk1.2.2.1.2.1,bk1.2.2.1.2.1⟩,(zl 15 1 [14,13,11,31,47] (by decide)),(zu 29 0 [25,21,61] (by decide)),(zu 45 1 [47,41,13] (by decide))⟩,⟨⟨Z292,(zb 28 1 (by decide)),Z292,Z292⟩,(R (R (zl 21 0 [20,17,29,5,53] (by decide)) u21 21) u54 54),(zu 31 1 [29,23,15] (by decide)),(R u114 bk113.1.1.1.2 114)⟩,⟨⟨Z504,(m.conC 1 (by decide)),Z504,Z504⟩,(zu 23 1 [21,7,55] (by decide)),bk101.1.2.2.2.2,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨Z715,(R (R (R (m.outerC [37,50,61] (by decide)) u38 38) u51 51) u115 115),Z715,Z715⟩,(zu 27 0 [25,11,59] (by decide)),bk41.2.2.1.1,(R (R (zl 62 0 [63,60,58,54,46] (by decide)) u55 55) u61 61)⟩⟩,⟨⟨⟨Z139,(zb 7 1 (by decide)),Z139,Z139⟩,(R u114 (zu 17 1 [21,1,49] (by decide)) 114),(zu 29 1 [31,13,61] (by decide)),(zu 46 0 [42,62,14] (by decide))⟩,⟨⟨Z332,(zb 34 3 (by decide)),Z332,Z332⟩,(R (R (zl 22 0 [23,20,30,6,54] (by decide)) u21 21) u55 55),(zu 33 1 [35,37,41] (by decide)),(zu 51 1 [55,59,19] (by decide))⟩,⟨⟨Z531,(R (R (R (m.outerC [2,37,50] (by decide)) u38 38) u51 51) u115 115),Z531,Z531⟩,(zl 25 0 [24,27,29,17,9] (by decide)),(zu 39 0 [35,47,7] (by decide)),(zu 58 1 [62,42,26] (by decide))⟩,⟨(zl 14 1 [15,12,10,6,46] (by decide)),(zu 27 1 [25,31,11] (by decide)),bk105.2.1.2.2.1,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z160,(zb 13 1 (by decide)),Z160,Z160⟩,(R (R (zl 18 1 [16,22,26,2,50] (by decide)) u81 81) u115 115),(zu 30 0 [26,14,62] (by decide)),(R (zl 46 1 [44,42,38,62,14] (by decide)) u109 109)⟩,⟨⟨Z377,(zb 46 2 (by decide)),Z377,Z377⟩,(zu 23 0 [22,21,55] (by decide)),(zu 34 1 [35,42,2] (by decide)),(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z586,(R (m.outerC [19,25,38] (by decide)) u39 39),Z586,Z586⟩,(zu 26 0 [24,30,58] (by decide)),(zu 39 1 [35,47,55] (by decide)),(zu 59 1 [58,63,27] (by decide))⟩,⟨(zu 15 0 [13,11,7] (by decide)),(zu 28 1 [29,30,24] (by decide)),(zu 43 0 [41,35,11] (by decide)),(zu 63 0 [61,59,31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(zu 63 0 [59,55,31] (by decide)),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,(zu 15 0 [13,31,47] (by decide)),(zu 28 1 [29,20,60] (by decide)),(zu 43 0 [35,59,11] (by decide))⟩,⟨⟨Z176,(zb 14 0 (by decide)),Z176,Z176⟩,(zl 19 0 [18,17,23,27,3] (by decide)),(zu 30 1 [31,28,62] (by decide)),(zl 47 0 [46,45,43,63,15] (by decide))⟩,⟨⟨Z399,(zb 47 2 (by decide)),Z399,Z399⟩,(zu 23 0 [22,31,55] (by decide)),(R (R (zl 34 1 [32,38,42,50,2] (by decide)) u97 97) u115 115),(R (R (zl 54 1 [52,50,62,38,22] (by decide)) u115 115) u117 117)⟩,⟨⟨Z591,(R (R (m.outerC [19,50,55] (by decide)) u51 51) u115 115),Z591,Z591⟩,(zu 26 1 [27,30,18] (by decide)),(zl 39 1 [38,35,47,55,7] (by decide)),(zl 59 1 [58,57,63,43,27] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1,(zu 63 1 [61,55,47] (by decide)),bk65.1.1.2.2.1,bk65.1.1.2.2.1⟩,(zu 15 1 [13,11,31] (by decide)),(zu 29 0 [28,25,21] (by decide)),(zl 43 1 [41,47,35,59,11] (by decide))⟩,⟨⟨Z259,(zb 22 2 (by decide)),Z259,Z259⟩,(R (R (R (zl 20 1 [21,22,16,4,52] (by decide)) u69 69) u81 81) u117 117),(zu 31 0 [29,27,63] (by decide)),(zl 47 1 [46,43,39,63,15] (by decide))⟩,⟨⟨Z478,(zb 57 3 (by decide)),Z478,Z478⟩,(zu 23 1 [22,19,31] (by decide)),(zl 35 1 [33,39,43,51,3] (by decide)),(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨⟨Z671,(R (m.outerC [31,38,47] (by decide)) u39 39),Z671,Z671⟩,(zu 27 0 [26,31,19] (by decide)),(zl 41 0 [43,45,33,57,9] (by decide)),(zu 61 1 [60,45,29] (by decide))⟩⟩,⟨⟨⟨Z113,(zb 1 4 (by decide)),Z113,Z113⟩,(zu 17 0 [19,21,1] (by decide)),(zu 29 1 [28,31,13] (by decide)),(zu 45 1 [41,37,13] (by decide))⟩,⟨⟨(R Z297 u69 69),(zb 31 3 (by decide)),(R Z297 u69 69),(R Z297 u69 69)⟩,(zl 21 1 [20,23,17,29,5] (by decide)),(zu 31 1 [23,15,63] (by decide)),(zu 51 0 [55,35,19] (by decide))⟩,⟨⟨(R Z509 u73 73),(zb 61 3 (by decide)),(R Z509 u73 73),(R Z509 u73 73)⟩,(zl 23 1 [22,21,19,31,7] (by decide)),bk101.2.2.2.2.1,(R u114 (zu 57 1 [61,49,25] (by decide)) 114)⟩,⟨⟨Z723,(R (R (R (m.outerC [38,47,50] (by decide)) u39 39) u51 51) u115 115),Z723,Z723⟩,(zu 27 1 [26,25,31] (by decide)),bk41.2.1.1.2.1,(zu 62 1 [63,58,54] (by decide))⟩⟩,⟨⟨⟨Z149,(zb 9 2 (by decide)),Z149,Z149⟩,(zu 18 0 [19,22,2] (by decide)),(zl 29 1 [28,31,21,13,61] (by decide)),(zu 46 1 [47,38,62] (by decide))⟩,⟨⟨Z343,(zb 35 3 (by decide)),Z343,Z343⟩,(zu 22 1 [20,30,54] (by decide)),(R u114 (zu 33 1 [35,49,1] (by decide)) 114),(R u114 (zu 53 1 [55,49,37] (by decide)) 114)⟩,⟨⟨Z546,(R (R (R (m.outerC [7,38,50] (by decide)) u39 39) u51 51) u115 115),Z546,Z546⟩,(zu 25 1 [27,29,17] (by decide)),(zu 39 1 [38,35,55] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.sepC 15 (by decide)),(zu 27 1 [31,19,11] (by decide)),(m.sepC 43 (by decide)),(zu 63 0 [62,61,55] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1,(zu 63 1 [62,61,55] (by decide)),bk1.1.1.2.1,bk1.1.1.2.1⟩,(zu 15 0 [7,31,47] (by decide)),(zu 28 1 [30,20,60] (by decide)),(zu 43 1 [42,35,59] (by decide))⟩,⟨⟨Z180,(zb 19 1 (by decide)),Z180,Z180⟩,(zl 19 0 [18,23,27,3,51] (by decide)),(zu 30 1 [31,22,14] (by decide)),(zu 47 1 [46,39,63] (by decide))⟩,⟨⟨Z403,(zb 47 5 (by decide)),Z403,Z403⟩,(zu 23 0 [21,19,55] (by decide)),(zu 35 0 [33,39,51] (by decide)),(R (R (zl 55 0 [54,53,51,63,23] (by decide)) u54 54) u55 55)⟩,⟨⟨Z612,(R (R (R (m.outerC [22,37,50] (by decide)) u38 38) u51 51) u115 115),Z612,Z612⟩,(zu 26 1 [24,18,58] (by decide)),(R (R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u109 109) u121 121),(zu 60 1 [61,62,28] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1,(zu 63 1 [59,55,31] (by decide)),bk65.2.1.1.1,bk65.2.1.1.1⟩,(zu 15 1 [13,31,47] (by decide)),(zu 29 0 [31,25,21] (by decide)),(zu 45 0 [47,61,13] (by decide))⟩,⟨⟨Z285,(zb 25 0 (by decide)),Z285,Z285⟩,(zu 21 0 [23,17,5] (by decide)),(zl 31 0 [30,29,23,15,63] (by decide)),(R u114 bk113.1.1.2.2.1 114)⟩,⟨⟨Z497,(zb 59 1 (by decide)),Z497,Z497⟩,(zu 23 1 [22,31,55] (by decide)),bk101.1.2.1.1,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨Z694,(R (m.outerC [35,38,55] (by decide)) u39 39),Z694,Z694⟩,(zu 27 0 [26,19,59] (by decide)),bk105.1.2.1.2,(zl 61 1 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.2.2.1,(zb 2 0 (by decide)),bk65.2.2.2.2.1,bk65.2.2.2.2.1⟩,(zu 17 1 [19,21,1] (by decide)),(zu 29 1 [28,21,61] (by decide)),(R (zl 45 1 [44,47,41,61,13] (by decide)) u109 109)⟩,⟨⟨Z306,(zb 33 0 (by decide)),Z306,Z306⟩,(zl 21 1 [20,17,29,5,53] (by decide)),(zl 31 1 [30,29,23,15,63] (by decide)),(R u114 (zu 51 1 [49,55,59] (by decide)) 114)⟩,⟨⟨Z518,(m.conC 6 (by decide)),Z518,Z518⟩,(zu 24 0 [25,26,28] (by decide)),bk101.2.1.2.2.1,(m.sepC 58 (by decide))⟩,⟨⟨Z740,(R (R (R (m.outerC [38,50,61] (by decide)) u39 39) u51 51) u115 115),Z740,Z740⟩,(zu 27 1 [26,31,19] (by decide)),(zl 42 0 [43,46,34,58,10] (by decide)),(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨Z153,(zb 11 1 (by decide)),Z153,Z153⟩,(zu 18 1 [19,22,26] (by decide)),(zu 30 0 [31,26,22] (by decide)),(zu 46 1 [42,38,14] (by decide))⟩,⟨⟨(R Z349 u69 69),(zb 41 2 (by decide)),(R Z349 u69 69),(R Z349 u69 69)⟩,(zl 22 1 [23,20,30,6,54] (by decide)),(R u114 (zu 33 1 [41,49,1] (by decide)) 114),(R u114 (zu 53 1 [49,61,37] (by decide)) 114)⟩,⟨⟨Z556,(R (R (R (m.outerC [11,38,50] (by decide)) u39 39) u51 51) u115 115),Z556,Z556⟩,(zl 25 1 [24,27,29,9,57] (by decide)),(zu 39 1 [38,55,7] (by decide)),(zu 59 0 [63,51,27] (by decide))⟩,⟨(zu 15 0 [14,13,47] (by decide)),(zl 27 1 [26,25,31,19,11] (by decide)),(zu 43 0 [42,35,59] (by decide)),(zu 63 0 [62,59,47] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2,(zu 63 1 [62,59,47] (by decide)),bk1.1.2.1.2.2,bk1.1.2.1.2.2⟩,(zu 15 1 [14,13,47] (by decide)),(zu 28 1 [20,12,60] (by decide)),(zu 43 1 [41,47,59] (by decide))⟩,⟨⟨Z184,(zb 19 5 (by decide)),Z184,Z184⟩,(zu 19 1 [23,27,3] (by decide)),(zu 30 1 [28,22,14] (by decide)),(zu 47 1 [45,63,15] (by decide))⟩,⟨⟨Z470,(m.conC 3 (by decide)),Z470,Z470⟩,(zu 23 0 [19,31,7] (by decide)),(zl 35 0 [34,33,43,51,3] (by decide)),(R (zl 55 0 [53,51,63,39,23] (by decide)) u54 54)⟩,⟨⟨Z616,(R (R (R (m.outerC [25,37,50] (by decide)) u38 38) u51 51) u115 115),Z616,Z616⟩,(zl 26 1 [27,24,18,10,58] (by decide)),bk41.1.2.1.1,(zu 61 0 [57,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.2.2.1.2,(zl 63 1 [62,61,59,47,31] (by decide)),bk1.2.2.2.1.2,bk1.2.2.2.1.2⟩,(zu 15 1 [7,31,47] (by decide)),(zu 29 0 [31,21,61] (by decide)),(R (R (zl 45 0 [44,41,37,61,13] (by decide)) u38 38) u45 45)⟩,⟨⟨Z289,(zb 26 2 (by decide)),Z289,Z289⟩,(R (R (zl 21 0 [20,23,17,29,53] (by decide)) u21 21) u54 54),(zu 31 1 [30,27,63] (by decide)),(R u114 bk113.1.2.1.2 114)⟩,⟨⟨Z501,(zb 59 4 (by decide)),Z501,Z501⟩,(zu 23 1 [21,19,55] (by decide)),bk101.1.1.2.1,(R (R (zl 57 0 [56,61,49,41,25] (by decide)) u50 50) u57 57)⟩,⟨⟨Z706,(R (R (R (m.outerC [37,47,50] (by decide)) u38 38) u51 51) u115 115),Z706,Z706⟩,(zu 27 0 [25,31,59] (by decide)),(zl 41 1 [43,45,33,57,9] (by decide)),(zl 61 1 [63,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2,(zb 6 0 (by decide)),bk65.2.1.1.2,bk65.2.1.1.2⟩,(R u114 (zu 17 1 [19,1,49] (by decide)) 114),(zu 29 1 [31,25,61] (by decide)),(zu 46 0 [47,42,62] (by decide))⟩,⟨⟨(R (R Z324 u5 5) u39 39),(zb 33 4 (by decide)),(R (R Z324 u5 5) u39 39),(R (R Z324 u5 5) u39 39)⟩,(zu 22 0 [18,30,6] (by decide)),(zu 33 0 [35,41,1] (by decide)),(R u114 (zu 51 1 [49,59,19] (by decide)) 114)⟩,⟨⟨Z522,(zb 62 5 (by decide)),Z522,Z522⟩,(R (R (R (zl 24 1 [26,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zl 38 1 [39,34,46,54,6] (by decide)),(zu 58 1 [59,62,42] (by decide))⟩,⟨(zu 14 1 [15,6,30] (by decide)),(zu 27 1 [26,19,59] (by decide)),bk105.2.2.1.2.2,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨Z157,(zb 11 5 (by decide)),Z157,Z157⟩,(R (R (zl 18 1 [19,16,22,26,50] (by decide)) u81 81) u115 115),(zu 30 0 [31,22,62] (by decide)),(R (zl 46 1 [47,44,42,38,14] (by decide)) u109 109)⟩,⟨⟨Z374,(zb 42 0 (by decide)),Z374,Z374⟩,(zu 23 0 [22,21,19] (by decide)),(R (R (R (zl 34 0 [32,38,42,50,2] (by decide)) u33 33) u39 39) u51 51),(R (zl 53 1 [52,55,61,37,21] (by decide)) u117 117)⟩,⟨⟨(R Z562 u73 73),(R (m.outerC [13,38,55] (by decide)) u39 39),(R Z562 u73 73),(R Z562 u73 73)⟩,(zu 26 0 [27,30,10] (by decide)),(zu 39 1 [37,47,55] (by decide)),(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨(zu 15 0 [14,7,31] (by decide)),(R (R (zl 28 0 [29,30,24,20,60] (by decide)) u21 21) u61 61),(zu 43 0 [41,47,59] (by decide)),(zu 63 0 [62,47,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨Z61,(zu 63 1 [62,47,31] (by decide)),Z61,Z61⟩,(zu 15 1 [14,7,31] (by decide)),(m.sepC 29 (by decide)),(zu 43 1 [41,59,11] (by decide))⟩,⟨⟨Z192,(zb 21 3 (by decide)),Z192,Z192⟩,(zl 19 1 [18,17,27,3,51] (by decide)),(zu 30 1 [26,14,62] (by decide)),(zl 47 1 [46,45,43,39,63] (by decide))⟩,⟨⟨Z474,(zb 55 3 (by decide)),Z474,Z474⟩,(zu 23 1 [22,21,19] (by decide)),(zl 35 1 [34,33,39,43,3] (by decide)),(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u45 45),(R (R (R (m.outerC [26,38,50] (by decide)) u39 39) u51 51) u115 115),(R (R (R Z640 u5 5) u9 9) u45 45),(R (R (R Z640 u5 5) u9 9) u45 45)⟩,(zu 27 0 [26,25,31] (by decide)),bk41.1.2.2.1.2,(R (R (zl 61 0 [60,63,53,45,29] (by decide)) u54 54) u61 61)⟩⟩,⟨⟨⟨bk1.2.2.1.2.2,(zb 1 2 (by decide)),bk1.2.2.1.2.2,bk1.2.2.1.2.2⟩,(zl 15 1 [14,13,7,31,47] (by decide)),(zu 29 0 [25,13,61] (by decide)),(zu 45 1 [47,37,61] (by decide))⟩,⟨⟨Z293,(m.conC 5 (by decide)),Z293,Z293⟩,(R (zl 21 0 [23,17,29,5,53] (by decide)) u54 54),(zu 31 1 [29,15,63] (by decide)),(R u114 (zl 49 1 [51,53,57,33,17] (by decide)) 114)⟩,⟨⟨Z505,(zb 61 0 (by decide)),Z505,Z505⟩,(zu 23 1 [19,31,7] (by decide)),bk101.2.1.1.1,(R u114 (zu 57 1 [59,49,41] (by decide)) 114)⟩,⟨⟨Z719,(R (R (R (m.outerC [37,50,62] (by decide)) u38 38) u51 51) u115 115),Z719,Z719⟩,(zu 27 0 [31,19,11] (by decide)),bk41.2.2.1.2.2,(R (R (zl 62 0 [63,60,58,54,30] (by decide)) u55 55) u61 61)⟩⟩,⟨⟨⟨Z141,(zb 7 2 (by decide)),Z141,Z141⟩,(R u114 (zu 17 1 [25,1,49] (by decide)) 114),(zu 29 1 [25,21,13] (by decide)),(R (R (zl 46 0 [44,42,38,62,14] (by decide)) u39 39) u45 45)⟩,⟨⟨Z333,(zb 34 5 (by decide)),Z333,Z333⟩,(zu 22 1 [23,30,6] (by decide)),(R u114 (zu 33 1 [35,37,49] (by decide)) 114),(zu 51 1 [55,35,19] (by decide))⟩,⟨⟨(R Z538 u9 9),(R (R (R (m.outerC [2,38,50] (by decide)) u39 39) u51 51) u115 115),(R Z538 u9 9),(R Z538 u9 9)⟩,(zl 25 0 [24,27,29,17,57] (by decide)),(zu 39 0 [35,55,7] (by decide)),(R (R (zl 58 1 [59,56,62,50,42] (by decide)) u115 115) u121 121)⟩,⟨(zl 14 1 [15,12,10,30,46] (by decide)),(zu 27 1 [25,31,59] (by decide)),bk105.2.1.2.1,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z172,(zb 13 2 (by decide)),Z172,Z172⟩,(m.sepC 19 (by decide)),(zu 30 0 [22,14,62] (by decide)),(m.sepC 47 (by decide))⟩,⟨⟨Z378,(zb 46 3 (by decide)),Z378,Z378⟩,(zu 23 0 [22,19,31] (by decide)),(zu 34 1 [38,42,2] (by decide)),(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z587,(R (m.outerC [19,26,38] (by decide)) u39 39),Z587,Z587⟩,(zu 26 0 [30,10,58] (by decide)),(zu 39 1 [35,47,7] (by decide)),(zu 59 1 [63,51,27] (by decide))⟩,⟨(zu 15 0 [13,11,31] (by decide)),(zu 28 1 [29,24,20] (by decide)),(zu 43 0 [41,59,11] (by decide)),(zu 63 0 [61,55,47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,(zu 63 0 [59,47,31] (by decide)),Z35,Z35⟩,(zu 15 0 [11,7,31] (by decide)),(zu 28 1 [29,12,60] (by decide)),(zu 43 1 [42,47,35] (by decide))⟩,⟨⟨Z177,(zb 14 1 (by decide)),Z177,Z177⟩,(zl 19 0 [18,17,23,27,51] (by decide)),(zu 30 1 [31,26,22] (by decide)),(zl 47 0 [46,45,39,63,15] (by decide))⟩,⟨⟨Z400,(zb 47 3 (by decide)),Z400,Z400⟩,(zu 23 0 [22,7,55] (by decide)),(m.sepC 35 (by decide)),(m.sepC 55 (by decide))⟩,⟨⟨Z597,(R (R (R (m.outerC [21,37,50] (by decide)) u38 38) u51 51) u115 115),Z597,Z597⟩,(zu 26 1 [27,18,10] (by decide)),(zl 39 1 [37,35,47,55,7] (by decide)),(zl 59 1 [58,57,51,43,27] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1,(zu 63 1 [61,55,31] (by decide)),bk65.1.2.2.2.1,bk65.1.2.2.2.1⟩,(zu 15 1 [13,11,47] (by decide)),(zu 29 0 [28,25,13] (by decide)),(m.sepC 45 (by decide))⟩,⟨⟨Z261,(zb 22 3 (by decide)),Z261,Z261⟩,(R (R (R (zl 20 1 [21,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(zl 31 0 [30,29,27,23,15] (by decide)),(zl 47 1 [45,43,39,63,15] (by decide))⟩,⟨⟨Z479,(zb 57 4 (by decide)),Z479,Z479⟩,(zu 23 1 [22,19,7] (by decide)),bk101.1.1.1.1,(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨⟨Z689,(R (R (R (m.outerC [31,38,50] (by decide)) u39 39) u51 51) u115 115),Z689,Z689⟩,(zu 27 0 [26,31,11] (by decide)),bk105.1.1.2.2.2,(zu 61 1 [63,57,45] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.2.2.2,(m.conC 10 (by decide)),bk65.2.2.2.2.2,bk65.2.2.2.2.2⟩,(zu 17 0 [19,25,1] (by decide)),(zu 29 1 [28,31,61] (by decide)),(zu 45 1 [41,61,13] (by decide))⟩,⟨⟨(R Z298 u69 69),(zb 31 4 (by decide)),(R Z298 u69 69),(R Z298 u69 69)⟩,(zl 21 1 [20,23,17,29,53] (by decide)),(zl 31 1 [30,29,27,23,15] (by decide)),(zu 51 0 [59,35,19] (by decide))⟩,⟨⟨(R Z510 u73 73),(zb 61 4 (by decide)),(R Z510 u73 73),(R Z510 u73 73)⟩,(zl 23 1 [22,21,19,31,55] (by decide)),bk101.2.2.2.2.2,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z724,(R (m.outerC [38,47,55] (by decide)) u39 39),Z724,Z724⟩,(zu 27 1 [26,25,19] (by decide)),bk41.2.1.1.1,(zu 62 1 [63,58,46] (by decide))⟩⟩,⟨⟨⟨Z150,(zb 9 3 (by decide)),Z150,Z150⟩,(zu 18 0 [19,26,2] (by decide)),(m.sepC 30 (by decide)),(zu 46 1 [47,38,14] (by decide))⟩,⟨⟨Z344,(zb 35 4 (by decide)),Z344,Z344⟩,(zu 22 1 [18,30,54] (by decide)),(R u114 (zu 33 1 [37,41,49] (by decide)) 114),(R u114 (zu 53 1 [55,49,21] (by decide)) 114)⟩,⟨⟨Z547,(R (m.outerC [7,38,55] (by decide)) u39 39),Z547,Z547⟩,(zu 25 1 [27,17,9] (by decide)),(zu 39 1 [38,35,7] (by decide)),(zu 59 0 [57,63,51] (by decide))⟩,⟨(zu 15 0 [14,13,11] (by decide)),(zu 27 1 [31,19,59] (by decide)),(zu 43 0 [42,47,35] (by decide)),(zu 63 0 [62,61,47] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1,(zu 63 1 [62,61,47] (by decide)),bk1.1.1.2.2.1,bk1.1.1.2.2.1⟩,(zu 15 1 [14,13,11] (by decide)),(zu 28 1 [24,20,12] (by decide)),(zu 43 1 [42,35,11] (by decide))⟩,⟨⟨Z181,(zb 19 2 (by decide)),Z181,Z181⟩,(zl 19 0 [17,23,27,3,51] (by decide)),(zu 30 1 [31,22,62] (by decide)),(zu 47 1 [46,63,15] (by decide))⟩,⟨⟨Z404,(zb 51 0 (by decide)),Z404,Z404⟩,(zu 23 0 [21,31,7] (by decide)),(zl 35 0 [34,33,39,43,51] (by decide)),(R (R (zl 55 0 [54,53,51,39,23] (by decide)) u54 54) u55 55)⟩,⟨⟨Z613,(R (R (R (m.outerC [22,38,50] (by decide)) u39 39) u51 51) u115 115),Z613,Z613⟩,(zu 26 1 [30,10,58] (by decide)),(m.sepC 41 (by decide)),(R (R (R (zl 60 1 [61,62,56,52,44] (by decide)) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨bk65.1.1.1.2,(zu 63 1 [59,47,31] (by decide)),bk65.1.1.1.2,bk65.1.1.1.2⟩,(zu 15 1 [11,7,31] (by decide)),(zu 29 0 [31,25,13] (by decide)),(zu 45 0 [41,61,13] (by decide))⟩,⟨⟨Z286,(zb 25 1 (by decide)),Z286,Z286⟩,(zu 21 0 [23,29,5] (by decide)),(zl 31 0 [30,27,23,15,63] (by decide)),(R u114 bk113.1.1.2.1 114)⟩,⟨⟨Z498,(zb 59 2 (by decide)),Z498,Z498⟩,(zu 23 1 [22,7,55] (by decide)),bk101.1.2.1.2,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z695,(R (R (R (R (m.outerC [37,38,50] (by decide)) u38 38) u39 39) u51 51) u115 115),Z695,Z695⟩,(zu 27 0 [26,11,59] (by decide)),bk105.1.2.2.2.1,(zl 61 1 [60,63,57,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.2.2,(m.conC 6 (by decide)),bk65.2.1.2.2.2,bk65.2.1.2.2.2⟩,(R u114 (zu 17 1 [19,21,49] (by decide)) 114),(zu 29 1 [28,13,61] (by decide)),(R (zl 45 1 [44,47,37,61,13] (by decide)) u109 109)⟩,⟨⟨Z308,(zb 33 1 (by decide)),Z308,Z308⟩,(zl 21 1 [23,17,29,5,53] (by decide)),(zl 31 1 [30,27,23,15,63] (by decide)),(R u114 (zu 51 1 [49,55,35] (by decide)) 114)⟩,⟨⟨Z519,(zb 62 1 (by decide)),Z519,Z519⟩,(zu 24 1 [25,26,28] (by decide)),bk101.2.1.2.2.2,(zu 58 0 [59,62,42] (by decide))⟩,⟨⟨Z742,(R (R (R (m.outerC [38,50,62] (by decide)) u39 39) u51 51) u115 115),Z742,Z742⟩,(zu 27 1 [26,31,11] (by decide)),bk105.2.2.2.2.1,(zu 62 1 [63,46,30] (by decide))⟩⟩,⟨⟨⟨Z154,(zb 11 2 (by decide)),Z154,Z154⟩,(zu 18 1 [19,22,2] (by decide)),(zu 30 0 [31,26,14] (by decide)),(zu 46 1 [42,62,14] (by decide))⟩,⟨⟨(R Z350 u69 69),(zb 41 3 (by decide)),(R Z350 u69 69),(R Z350 u69 69)⟩,(zl 22 1 [23,18,30,6,54] (by decide)),(R (zl 33 1 [32,35,37,41,1] (by decide)) u97 97),(R u114 (zu 53 1 [49,61,21] (by decide)) 114)⟩,⟨⟨Z557,(R (m.outerC [13,14,38] (by decide)) u39 39),Z557,Z557⟩,(zl 25 1 [24,27,17,9,57] (by decide)),(zu 39 1 [37,35,47] (by decide)),(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨(zu 15 0 [14,11,7] (by decide)),(zl 27 1 [26,25,31,19,59] (by decide)),(zu 43 0 [42,35,11] (by decide)),(zu 63 0 [62,59,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2,(zu 63 1 [62,59,31] (by decide)),bk1.1.2.2.1.2,bk1.1.2.2.1.2⟩,(zu 15 1 [14,11,7] (by decide)),(zl 28 1 [29,30,24,20,60] (by decide)),(zu 43 1 [41,47,11] (by decide))⟩,⟨⟨Z185,(zb 21 0 (by decide)),Z185,Z185⟩,(zl 19 1 [18,17,23,27,3] (by decide)),(zu 30 1 [28,22,62] (by decide)),(zu 47 1 [43,39,15] (by decide))⟩,⟨⟨Z471,(zb 55 0 (by decide)),Z471,Z471⟩,(zu 23 0 [19,31,55] (by decide)),(zl 35 0 [34,39,43,51,3] (by decide)),(zu 55 1 [54,63,23] (by decide))⟩,⟨⟨Z617,(R (R (R (m.outerC [25,38,50] (by decide)) u39 39) u51 51) u115 115),Z617,Z617⟩,(zl 26 1 [27,30,18,10,58] (by decide)),bk41.1.2.1.2.1,(R (R (zl 61 0 [60,63,57,53,45] (by decide)) u54 54) u61 61)⟩⟩,⟨⟨⟨bk1.2.2.2.2.1,(m.conC 5 (by decide)),bk1.2.2.2.2.1,bk1.2.2.2.2.1⟩,(zl 15 1 [14,13,11,7,31] (by decide)),(zu 29 0 [31,13,61] (by decide)),(zu 45 1 [47,41,37] (by decide))⟩,⟨⟨Z290,(zb 26 4 (by decide)),Z290,Z290⟩,(R (R (zl 21 0 [20,23,17,5,53] (by decide)) u21 21) u54 54),(zu 31 1 [30,23,63] (by decide)),(R u114 bk113.2.1.1.1 114)⟩,⟨⟨Z502,(zb 59 5 (by decide)),Z502,Z502⟩,(zu 23 1 [21,31,7] (by decide)),bk101.1.1.2.2.1,(R u114 (zu 57 1 [59,61,49] (by decide)) 114)⟩,⟨⟨Z709,(R (R (R (m.outerC [37,50,55] (by decide)) u38 38) u51 51) u115 115),Z709,Z709⟩,(zu 27 0 [25,19,11] (by decide)),(m.sepC 42 (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1,(zb 6 5 (by decide)),bk65.2.1.2.1,bk65.2.1.2.1⟩,(zu 17 1 [21,25,1] (by decide)),(zu 29 1 [31,21,13] (by decide)),(zu 46 0 [47,42,14] (by decide))⟩,⟨⟨(R (R Z326 u5 5) u39 39),(zb 34 0 (by decide)),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,(R (R (zl 22 0 [23,20,18,30,54] (by decide)) u21 21) u55 55),(R (R (R (zl 33 0 [32,35,37,41,49] (by decide)) u33 33) u38 38) u50 50),(R u114 (zu 51 1 [49,35,19] (by decide)) 114)⟩,⟨⟨Z529,(R (R (R (m.outerC [1,37,50] (by decide)) u38 38) u51 51) u115 115),Z529,Z529⟩,(m.sepC 25 (by decide)),(m.sepC 39 (by decide)),(zu 58 1 [59,62,26] (by decide))⟩,⟨(zu 14 1 [15,30,46] (by decide)),(zu 27 1 [26,11,59] (by decide)),bk105.2.1.2.2.2,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨Z158,(zb 12 0 (by decide)),Z158,Z158⟩,(R (R (zl 18 1 [19,16,22,2,50] (by decide)) u81 81) u115 115),(zu 30 0 [31,14,62] (by decide)),(R (zl 46 1 [47,44,42,62,14] (by decide)) u109 109)⟩,⟨⟨Z375,(zb 42 2 (by decide)),Z375,Z375⟩,(zu 23 0 [22,21,31] (by decide)),(zu 34 1 [35,38,42] (by decide)),(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨(R Z564 u73 73),(R (R (R (m.outerC [14,37,50] (by decide)) u38 38) u51 51) u115 115),(R Z564 u73 73),(R Z564 u73 73)⟩,(zu 26 0 [27,18,10] (by decide)),(zu 39 1 [37,47,7] (by decide)),(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨(zu 15 0 [14,7,47] (by decide)),(R (zl 28 0 [29,30,24,12,60] (by decide)) u61 61),(zu 43 0 [41,47,11] (by decide)),(zu 63 0 [61,59,55] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2,(zu 63 1 [61,59,55] (by decide)),bk65.1.1.2.2.2,bk65.1.1.2.2.2⟩,(zu 15 1 [14,7,47] (by decide)),(zu 29 0 [28,31,25] (by decide)),(zu 43 1 [47,35,59] (by decide))⟩,⟨⟨Z193,(zb 21 4 (by decide)),Z193,Z193⟩,(zl 19 1 [18,23,27,3,51] (by decide)),(zu 30 1 [22,14,62] (by decide)),(zl 47 1 [46,45,43,39,15] (by decide))⟩,⟨⟨Z475,(m.conC 9 (by decide)),Z475,Z475⟩,(zu 23 1 [22,21,31] (by decide)),(zl 35 1 [34,33,39,51,3] (by decide)),(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨⟨Z647,(R (R (R (m.outerC [28,37,50] (by decide)) u38 38) u51 51) u115 115),Z647,Z647⟩,(zu 27 0 [26,25,19] (by decide)),bk41.1.1.1.2.2,(R (R (zl 61 0 [60,57,53,45,29] (by decide)) u54 54) u61 61)⟩⟩,⟨⟨⟨bk1.2.1.2.1,(m.conC 8 (by decide)),bk1.2.1.2.1,bk1.2.1.2.1⟩,(zl 15 1 [13,11,7,31,47] (by decide)),(zu 29 0 [21,13,61] (by decide)),(zu 45 1 [47,37,13] (by decide))⟩,⟨⟨(R Z294 u69 69),(zb 31 0 (by decide)),(R Z294 u69 69),(R Z294 u69 69)⟩,(zu 21 1 [20,5,53] (by decide)),(zu 31 1 [27,23,15] (by decide)),(m.sepC 51 (by decide))⟩,⟨⟨(R Z506 u73 73),(zb 61 1 (by decide)),(R Z506 u73 73),(R Z506 u73 73)⟩,(zu 23 1 [19,31,55] (by decide)),(zl 37 1 [39,33,45,53,5] (by decide)),(R u114 (zu 57 1 [59,49,25] (by decide)) 114)⟩,⟨⟨Z720,(R (R (R (m.outerC [38,41,50] (by decide)) u39 39) u51 51) u115 115),Z720,Z720⟩,(zu 27 0 [31,19,59] (by decide)),bk41.2.1.2.2.2,(R (zl 62 0 [63,60,58,46,30] (by decide)) u61 61)⟩⟩,⟨⟨⟨Z146,(zb 7 3 (by decide)),Z146,Z146⟩,(R (zl 17 1 [16,19,21,25,1] (by decide)) u81 81),(zu 29 1 [25,21,61] (by decide)),(zu 46 1 [47,42,38] (by decide))⟩,⟨⟨Z334,(zb 35 0 (by decide)),Z334,Z334⟩,(zu 22 1 [23,30,54] (by decide)),(zu 33 1 [35,37,1] (by decide)),(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨Z543,(R (m.outerC [2,38,55] (by decide)) u39 39),Z543,Z543⟩,(zl 25 0 [24,27,29,9,57] (by decide)),(zu 39 0 [47,55,7] (by decide)),(R (R (zl 58 1 [59,56,62,50,26] (by decide)) u115 115) u121 121)⟩,⟨(zl 14 1 [15,12,6,30,46] (by decide)),(zu 27 1 [25,19,11] (by decide)),bk105.2.1.1.2,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z173,(zb 13 3 (by decide)),Z173,Z173⟩,(zu 19 0 [18,27,51] (by decide)),(zu 30 1 [31,28,26] (by decide)),(zu 47 0 [45,39,63] (by decide))⟩,⟨⟨Z379,(m.conC 4 (by decide)),Z379,Z379⟩,(zu 23 0 [22,19,7] (by decide)),(R (R (zl 34 1 [35,32,38,42,50] (by decide)) u97 97) u115 115),(R (R (zl 54 1 [55,52,50,62,38] (by decide)) u115 115) u117 117)⟩,⟨⟨Z588,(R (m.outerC [19,31,38] (by decide)) u39 39),Z588,Z588⟩,(zu 26 0 [18,10,58] (by decide)),(zu 39 1 [35,55,7] (by decide)),(zu 59 1 [63,43,27] (by decide))⟩,⟨(zu 15 0 [13,11,47] (by decide)),(zu 28 1 [29,24,12] (by decide)),(zu 43 0 [47,35,59] (by decide)),(zu 63 0 [61,55,31] (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
