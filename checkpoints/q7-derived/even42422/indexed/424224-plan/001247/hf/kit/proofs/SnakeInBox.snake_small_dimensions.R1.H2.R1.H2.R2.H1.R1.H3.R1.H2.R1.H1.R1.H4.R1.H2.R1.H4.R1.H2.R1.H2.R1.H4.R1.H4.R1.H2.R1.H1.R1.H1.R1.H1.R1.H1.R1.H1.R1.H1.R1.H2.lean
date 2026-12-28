import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36777 : Store4 := (node (node (node (node (node (node (lf 69253) (lf 214313) (lf 69253) (lf 69253)) (lf 14107828777) (lf 34275684015) (lf 62245573)) (node (node (lf 23260897933) (lf 219505) (lf 23260897933) (lf 23260897933)) (lf 8737020457) (lf 8177095005538440) (lf 32409243311)) (node (node (lf 28898569863) (lf 30657829934) (lf 28898569863) (lf 28898569863)) (lf 6697699689188502) (lf 15187874321) (lf 13238136266076216)) (node (lf 8732818961) (lf 8740173357) (lf 8741146621743256) (lf 17345864289))) (node (node (node (lf 39654023) (lf 220469) (lf 39654023) (lf 39654023)) (lf 87595) (lf 25952608929) (lf 16270021193)) (node (node (lf 23526186631) (lf 219517) (lf 23526186631) (lf 23526186631)) (lf 32392961705) (lf 5984586550283110412) (lf 6633810031209926704)) (node (node (lf 7612489329617032) (lf 30925750336) (lf 7612489329617032) (lf 7612489329617032)) (lf 8739121705) (lf 32401363601) (lf 17346910781)) (node (lf 25946308253) (lf 16793229853) (lf 34015124125) (lf 34560406209))) (node (node (node (lf 9808646661) (lf 197959) (lf 9808646661) (lf 9808646661)) (lf 8316454742348964) (lf 28641168005) (lf 31332864681)) (node (node (lf 23798817421) (lf 60402822) (lf 23798817421) (lf 23798817421)) (lf 8457467243092112) (lf 21274127) (lf 34022484693)) (node (node (lf 25409436301) (lf 30926281806) (lf 25409436301) (lf 25409436301)) (lf 33470902967) (lf 8600134121523348) (lf 13449243305491518)) (node (lf 30249665177) (lf 34006723245) (lf 29987020447) (lf 218373))) (node (node (node (lf 22722978441) (lf 199005) (lf 22722978441) (lf 22722978441)) (lf 32123999911) (lf 31058660999) (lf 32408705709)) (node (node (lf 28635904661) (lf 30657297438) (lf 28635904661) (lf 28635904661)) (lf 32932983477) (lf 8389164252630158) (lf 33485082327)) (node (node (lf 25677872791) (lf 33882745980) (lf 25677872791) (lf 25677872791)) (lf 21586252953130) (lf 23655631335960) (lf 17347443321)) (node (lf 15692245060228) (lf 17062194719) (lf 34553051809) (lf 217369)))) (node (node (node (node (lf 5509637) (lf 197931) (lf 5509637) (lf 5509637)) (lf 5335924987307509768) (lf 8950050334530718) (lf 60132005)) (node (node (lf 27560065677) (lf 213369) (lf 27560065677) (lf 27560065677)) (lf 15183667757) (lf 40525) (lf 34288291535)) (node (node (lf 78361) (lf 30657833012) (lf 78361) (lf 78361)) (lf 8668436978551958) (lf 28105872017) (lf 34559341241)) (node (lf 8732817945) (lf 16793237045) (lf 16802691613) (lf 34560932601))) (node (node (node (lf 43851399) (lf 217399) (lf 43851399) (lf 43851399)) (lf 45701291) (lf 6803665794982048) (lf 24755147166248)) (node (node (lf 27824823943) (lf 213375) (lf 27824823943) (lf 27824823943)) (lf 25950509737) (lf 54893197) (lf 6633810030940430384)) (node (node (lf 7926987291) (lf 15832912533576) (lf 7926987291) (lf 7926987291)) (lf 16255314473) (lf 8459670569193616) (lf 26130613844028)) (node (lf 30241275545) (lf 25416264365) (lf 114271) (lf 34559353569))) (node (node (node (lf 9808654857) (lf 214345) (lf 9808654857) (lf 9808654857)) (lf 8316454742345868) (lf 15696547383940) (lf 8742248285573288)) (node (node (lf 7329364009621640) (lf 30657814544) (lf 7329364009621640) (lf 7329364009621640)) (lf 47802547) (lf 29146703) (lf 33484548789)) (node (node (lf 7753502637241492) (lf 32272132208) (lf 7753502637241492) (lf 7753502637241492)) (lf 25952610985) (lf 58568391) (lf 34560929503)) (node (lf 84517) (lf 8740697655) (lf 17484870429854) (lf 208143))) (node (node (node (lf 7048439728771718) (lf 215393) (lf 7048439728771718) (lf 7048439728771718)) (lf 8386960790473870) (lf 102985) (lf 34019318445)) (node (node (lf 14592729229956) (lf 30926257182) (lf 14592729229956) (lf 14592729229956)) (lf 8597930794902676) (lf 10892382737) (lf 34290388663)) (node (node (lf 7824008820896918) (lf 33883270268) (lf 7824008820896918) (lf 7824008820896918)) (lf 25684698779) (lf 33477209801) (lf 17347441265)) (node (lf 24607806119) (lf 34276212411) (lf 7931769028452512) (lf 212253)))) (node (node (node (node (lf 9705989) (lf 220461) (lf 9705989) (lf 9705989)) (lf 31321313959) (lf 17331157537) (lf 61198023)) (node (node (lf 14041899670148) (lf 219513) (lf 14041899670148) (lf 14041899670148)) (lf 15179469329) (lf 21273157) (lf 17487022116046)) (node (node (lf 5047131659050690568) (lf 30925745206) (lf 5047131659050690568) (lf 5047131659050690568)) (lf 7664855577) (lf 30253882057) (lf 8777846451450040)) (node (lf 13036175901) (lf 8740170269) (lf 34016180949) (lf 34560930545))) (node (node (node (lf 52252295) (lf 209815) (lf 52252295) (lf 52252295)) (lf 5408123594653062180) (lf 9020487663444128) (lf 33481412297)) (node (node (lf 74257) (lf 30657284100) (lf 74257) (lf 74257)) (lf 32397157037) (lf 62241485) (lf 34557239985)) (node (node (lf 48839835) (lf 30926278728) (lf 48839835) (lf 48839835)) (lf 16257413657) (lf 56994501) (lf 9024618900871356)) (node (lf 21650289297) (lf 34006726301) (lf 17070595615) (lf 9059872259817664))) (node (node (node (lf 22722974343) (lf 212301) (lf 22722974343) (lf 22722974343)) (lf 14914706987) (lf 28911178439) (lf 16806894125)) (node (node (lf 7330465535301768) (lf 30657294360) (lf 7330465535301768) (lf 7330465535301768)) (lf 21173666605604) (lf 54894279) (lf 32943483573)) (node (node (lf 4437323279) (lf 32272656496) (lf 4437323279) (lf 4437323279)) (lf 33468803753) (lf 56462999) (lf 34291445487)) (node (lf 24338846373) (lf 8740695583) (lf 13044071001) (lf 216337))) (node (node (node (lf 6044260869) (lf 221537) (lf 6044260869) (lf 6044260869)) (lf 6589012497) (lf 5912387943877872708) (lf 17349177612460)) (node (node (lf 37326699543) (lf 30926262312) (lf 37326699543) (lf 37326699543)) (lf 93751) (lf 13040392777) (lf 17488097946806)) (node (lf 82465) (lf 25145726619) (lf 33479307989) (lf 17347437121)) (node (lf 31052354215) (lf 25954180767) (lf 9022690721636512) (lf 215327)))) (node (node (node (node (lf 18106885) (lf 212277) (lf 18106885) (lf 18106885)) (lf 8174891678910600) (lf 5769115597764845600) (lf 64868007)) (node (node (lf 10615529999) (lf 212349) (lf 10615529999) (lf 10615529999)) (lf 23802501777) (lf 20220429) (lf 17486885526702)) (node (node (lf 29173826201) (lf 30925747258) (lf 29173826201) (lf 29173826201)) (lf 16257413687) (lf 30253882001) (lf 66188986)) (node (lf 13036175889) (lf 16794286621) (lf 34016180893) (lf 34560926401))) (node (node (node (lf 5507387909) (lf 217409) (lf 5507387909) (lf 5507387909)) (lf 23801973389) (lf 28642218693) (lf 32407669449)) (node (node (lf 4902734447180520460) (lf 30655188044) (lf 4902734447180520460) (lf 4902734447180520460)) (lf 32392958609) (lf 106063) (lf 9023792654426288)) (node (node (lf 29703354005) (lf 30926280780) (lf 29703354005) (lf 29703354005)) (lf 24878344857) (lf 58043029) (lf 9024618093459644)) (node (lf 30241274513) (lf 25953655453) (lf 34284617423) (lf 214277))) (node (node (node (lf 27015844485) (lf 210255) (lf 27015844485) (lf 27015844485)) (lf 5444222897855679502) (lf 28909604487) (lf 32408718029)) (node (node (lf 7121152517) (lf 30657296412) (lf 7121152517) (lf 7121152517)) (lf 10840917302069268) (lf 58564295) (lf 17350251358388)) (node (node (lf 12767215119) (lf 30660471904) (lf 12767215119) (lf 12767215119)) (lf 33470902937) (lf 16265818697) (lf 9024756340350174)) (node (lf 30783396517) (lf 17062723103) (lf 6345578553394896928) (lf 208151))) (node (node (node (lf 10346570253) (lf 213361) (lf 10346570253) (lf 10346570253)) (lf 15179472425) (lf 5912387943877872648) (lf 15195741743)) (node (node (lf 24602029703) (lf 30657828908) (lf 24602029703) (lf 24602029703)) (lf 21310568418326) (lf 13040392721) (lf 25855734894648)) (node (lf 13027786269) (lf 6697975103968410) (lf 33477208729) (lf 17346916929)) (node (lf 31050256007) (lf 25684696735) (lf 64344805) (lf 197927))))) (node (node (node (node (node (lf 68740) (lf 216361) (lf 68740) (lf 68740)) (lf 5334235587691431944) (lf 34275683999) (lf 62245541)) (node (node (lf 27555865229) (lf 221553) (lf 27555865229) (lf 27555865229)) (lf 6588486161) (lf 8177644761352328) (lf 34288819919)) (node (node (lf 28904865431) (lf 30926265390) (lf 28904865431) (lf 28904865431)) (lf 8668436978558118) (lf 15192072721) (lf 34559356633)) (node (lf 13027786257) (lf 8740173341) (lf 113245) (lf 17345864257))) (node (node (node (lf 43848327) (lf 210231) (lf 43848327) (lf 43848327)) (lf 7931189803) (lf 34544644785) (lf 16270021161)) (node (node (lf 27821153927) (lf 221565) (lf 27821153927) (lf 27821153927)) (lf 25950510737) (lf 54893253) (lf 6633282059200667696)) (node (node (lf 7612490269928584) (lf 30657839168) (lf 7612490269928584) (lf 7612490269928584)) (lf 8739121689) (lf 32405562001) (lf 16805837373)) (node (lf 30241275549) (lf 25953662645) (lf 15422880585884) (lf 34560402145))) (node (node (node (lf 5509489161) (lf 209223) (lf 5509489161) (lf 5509489161)) (lf 8315629705185420) (lf 30791801541) (lf 33483510473)) (node (node (lf 23798817417) (lf 14726406877200) (lf 23798817417) (lf 23798817417)) (lf 8457467243090064) (lf 24944199) (lf 34022484661)) (node (node (lf 29711745693) (lf 59878612) (lf 29711745693) (lf 29711745693)) (lf 24878338713) (lf 58569431) (lf 13449243305491518)) (node (lf 30249665169) (lf 34006723229) (lf 34284088991) (lf 220075))) (node (node (node (lf 27017945737) (lf 203101) (lf 27017945737) (lf 27017945737)) (lf 6697148857535630) (lf 31060758151) (lf 34019330765)) (node (node (lf 12390483700356) (lf 30925732894) (lf 12390483700356) (lf 12390483700356)) (lf 24877812373) (lf 107089) (lf 33485082295)) (node (node (lf 29972840079) (lf 34151181438) (lf 29972840079) (lf 29972840079)) (lf 25685227163) (lf 30255984329) (lf 17347443313)) (node (lf 85543) (lf 25954186935) (lf 34553049761) (lf 218393)))) (node (node (node (node (lf 9703941) (lf 212269) (lf 9703941) (lf 9703941)) (lf 5335924988247821320) (lf 98881) (lf 8601235784829092)) (node (node (lf 11840725785220) (lf 214393) (lf 11840725785220) (lf 11840725785220)) (lf 15179471377) (lf 106189) (lf 34288291503)) (node (node (lf 5046004109876406280) (lf 30926268468) (lf 5046004109876406280) (lf 5046004109876406280)) (lf 94777) (lf 32405562063) (lf 9024343486091480)) (node (lf 13027785241) (lf 8202770973) (lf 16801634845) (lf 34560932593))) (node (node (node (lf 52240007) (lf 219447) (lf 52240007) (lf 52240007)) (lf 48847019) (lf 9020487664496816) (lf 33483510503)) (node (node (lf 27829018247) (lf 215423) (lf 27829018247) (lf 27829018247)) (lf 23801975441) (lf 58038981) (lf 32409232049)) (node (node (lf 37864618011) (lf 30657318984) (lf 37864618011) (lf 37864618011)) (lf 16255314457) (lf 110293) (lf 13378874292353084)) (node (lf 25946308241) (lf 25416264349) (lf 17071128143) (lf 34559353537))) (node (node (node (lf 20573393543) (lf 216393) (lf 20573393543) (lf 20573393543)) (lf 8468059687) (lf 15696548432516) (lf 8742248285049000)) (node (node (lf 7330463521249416) (lf 30926250000) (lf 7330463521249416) (lf 7330463521249416)) (lf 48851123) (lf 24944143) (lf 34021427925)) (node (node (lf 7753502637241484) (lf 33345874040) (lf 7753502637241484) (lf 7753502637241484)) (lf 25952610969) (lf 64863959) (lf 34560925407)) (node (lf 6050564613) (lf 8740697647) (lf 17484870425758) (lf 211217))) (node (node (node (lf 7048439728771716) (lf 217441) (lf 7048439728771716) (lf 7048439728771716)) (lf 90673) (lf 14116229703) (lf 17349582637260)) (node (node (lf 77335) (lf 30657302568) (lf 77335) (lf 77335)) (lf 8597655513548948) (lf 15192072783) (lf 34290380471)) (node (node (lf 7824008820896910) (lf 34151705726) (lf 7824008820896910) (lf 7824008820896910)) (lf 33738815155) (lf 29181711001) (lf 17347441249)) (node (lf 23532490375) (lf 25954184879) (lf 9022690991124640) (lf 215325)))) (node (node (node (node (lf 18094597) (lf 210223) (lf 18094597) (lf 18094597)) (lf 24876765861) (lf 5766898775895334944) (lf 61197991)) (node (node (lf 73231) (lf 221561) (lf 73231) (lf 73231)) (lf 15183667729) (lf 24420941) (lf 17487022116014)) (node (node (lf 5047131659991002120) (lf 30657834038) (lf 5047131659991002120) (lf 5047131659991002120)) (lf 16255315509) (lf 32401365705) (lf 9024343482937528)) (node (lf 8732815889) (lf 16794286645) (lf 30257031837) (lf 34560930529))) (node (node (node (lf 6977933276680327) (lf 211265) (lf 6977933276680327) (lf 6977933276680327)) (lf 5408122769615898636) (lf 9020487395008672) (lf 33481412265)) (node (node (lf 4901607445747996680) (lf 30925719556) (lf 4901607445747996680) (lf 4901607445747996680)) (lf 32392960657) (lf 58038925) (lf 9023792654438608)) (node (node (lf 5118202441940609036) (lf 30657321036) (lf 5118202441940609036) (lf 5118202441940609036)) (lf 16255308313) (lf 64336597) (lf 9024618900863164)) (node (lf 25946307225) (lf 25953659565) (lf 30257557199) (lf 209815))) (node (node (node (lf 27017941639) (lf 215373) (lf 27017941639) (lf 27017941639)) (lf 14910508559) (lf 31058662087) (lf 15195216429)) (node (node (lf 76309) (lf 30925729816) (lf 76309) (lf 76309)) (lf 21173666605588) (lf 58565327) (lf 17350658476244)) (node (node (lf 8464383503) (lf 33346398328) (lf 8464383503) (lf 8464383503)) (lf 33468803737) (lf 64859799) (lf 34291445471)) (node (lf 23264053893) (lf 17062723127) (lf 6345578553394901072) (lf 218385))) (node (node (node (lf 10339228165) (lf 199017) (lf 10339228165) (lf 10339228165)) (lf 15179472429) (lf 5911824443228325896) (lf 122479)) (node (node (lf 21380804231) (lf 30657304620) (lf 21380804231) (lf 21380804231)) (lf 8470154775) (lf 15187876425) (lf 17487959272630)) (node (lf 4437326361) (lf 33737762475) (lf 30255983257) (lf 17347428929)) (node (lf 31048683143) (lf 34276212399) (lf 118501) (lf 217375)))) (node (node (node (node (lf 4686138626356023301) (lf 214325) (lf 4686138626356023301) (lf 4686138626356023301)) (lf 8175441434724488) (lf 5769115597763797024) (lf 60657319)) (node (node (lf 10615537167) (lf 213919) (lf 10615537167) (lf 10615537167)) (lf 32392961709) (lf 28621389) (lf 123505)) (node (node (lf 6484940155332744) (lf 30657836090) (lf 6484940155332744) (lf 6484940155332744)) (lf 7664849433) (lf 32401365649) (lf 66713274)) (node (lf 5191528872934914072) (lf 8201198109) (lf 34015128269) (lf 34560918209))) (node (node (node (lf 9802355205) (lf 219457) (lf 9802355205) (lf 9802355205)) (lf 31856089765) (lf 30789702341) (lf 32407669417)) (node (node (lf 4902734447180520456) (lf 59877510) (lf 4902734447180520456) (lf 4902734447180520456)) (lf 32397157009) (lf 21274183) (lf 9023792653377712)) (node (node (lf 21650287245) (lf 30657322062) (lf 21650287245) (lf 21650287245)) (lf 33468804789) (lf 64334533) (lf 26268053331038)) (node (lf 30249665181) (lf 34007775917) (lf 30257553055) (lf 215971))) (node (node (node (lf 22722974341) (lf 218447) (lf 22722974341) (lf 22722974341)) (lf 23802500775) (lf 31057088135) (lf 32408717997)) (node (node (lf 24334643861) (lf 30925731868) (lf 24334643861) (lf 24334643861)) (lf 32930883237) (lf 62766799) (lf 34290921191)) (node (node (lf 5155429569598862358) (lf 30928907360) (lf 5155429569598862358) (lf 5155429569598862358)) (lf 33468797593) (lf 13042487833) (lf 9024756340350142)) (node (lf 12392635386500) (lf 8471207455) (lf 6345578553393848352) (lf 211225))) (node (node (node (lf 6047406597) (lf 215409) (lf 6047406597) (lf 6047406597)) (lf 8737021457) (lf 5912387943877871624) (lf 17074789935)) (node (node (lf 28896996999) (lf 30926264364) (lf 28896996999) (lf 28896996999)) (lf 10911423485725718) (lf 15187876369) (lf 25855734886456)) (node (lf 4437324305) (lf 8809175004832922) (lf 33479307977) (lf 17346912865)) (node (lf 31052353159) (lf 34275686063) (lf 61196997) (lf 208167))))) (node (node (node (node (node (lf 68101) (lf 219433) (lf 68101) (lf 68101)) (lf 5335924988247821348) (lf 34275679903) (lf 64342725)) (node (node (lf 27560059533) (lf 203659) (lf 27560059533) (lf 27560059533)) (lf 15179471401) (lf 8177645701663880) (lf 34288819887)) (node (node (lf 28904861319) (lf 30657308724) (lf 28904861319) (lf 28904861319)) (lf 8668436978558102) (lf 30253883081) (lf 34559356601)) (node (lf 13036175903) (lf 16794286651) (lf 16802691661) (lf 17345856065))) (node (node (node (lf 52236935) (lf 213303) (lf 52236935) (lf 52236935)) (lf 40012109867) (lf 34544644769) (lf 15194165801)) (node (node (lf 27829019279) (lf 210303) (lf 27829019279) (lf 27829019279)) (lf 32397157039) (lf 58041037) (lf 6633810031209914416)) (node (node (lf 7612490269927560) (lf 30926274624) (lf 7612490269927560) (lf 7612490269927560)) (lf 16257413685) (lf 8459670569719952) (lf 26130613852252)) (node (lf 21650813585) (lf 25953662637) (lf 17347430946972) (lf 34560402113))) (node (node (node (lf 9804456457) (lf 211273) (lf 9804456457) (lf 9804456457)) (lf 8316454742348940) (lf 14595962014340) (lf 33483510441)) (node (node (lf 28097987217) (lf 30657290256) (lf 28097987217) (lf 28097987217)) (lf 8457467242565776) (lf 29138503) (lf 33484557013)) (node (node (lf 29711743637) (lf 30660470880) (lf 29711743637) (lf 29711743637)) (lf 33468804777) (lf 64860887) (lf 26267914648638)) (node (lf 6766484524183696) (lf 34006719133) (lf 17484870429902) (lf 222127))) (node (node (node (lf 27022140041) (lf 211297) (lf 27022140041) (lf 27022140041)) (lf 8385998717799566) (lf 15834256347335) (lf 34019330733)) (node (node (lf 14589506955908) (lf 17070925869086) (lf 14589506955908) (lf 14589506955908)) (lf 6627330676574356) (lf 13040393801) (lf 33485074103)) (node (node (lf 6696047194221710) (lf 32272657520) (lf 6696047194221710) (lf 6696047194221710)) (lf 25416263339) (lf 33479307991) (lf 17347443297)) (node (lf 7394316839) (lf 25954186927) (lf 34553045665) (lf 220441)))) (node (node (node (node (lf 18092549) (lf 215341) (lf 18092549) (lf 18092549)) (lf 5335924988247820296) (lf 17331158589) (lf 62771943)) (node (node (lf 14039749040772) (lf 215971) (lf 14039749040772) (lf 14039749040772)) (lf 8737018385) (lf 105676) (lf 32138698415)) (node (node (lf 5047130009783248904) (lf 14731785568310) (lf 5047130009783248904) (lf 5047130009783248904)) (lf 8739122741) (lf 30253883025) (lf 9024343486091448)) (node (lf 8732817937) (lf 16793237037) (lf 23931045320732) (lf 34560932577))) (node (node (node (lf 43855495) (lf 220471) (lf 43855495) (lf 43855495)) (lf 48848043) (lf 9020487664496800) (lf 32407670473)) (node (node (lf 14179607584911) (lf 217471) (lf 14179607584911) (lf 14179607584911)) (lf 32392960681) (lf 62233285) (lf 34557254321)) (node (node (lf 25140476571) (lf 30925754440) (lf 25140476571) (lf 25140476571)) (lf 8739115545) (lf 109780) (lf 13378874292353084)) (node (lf 30241275537) (lf 34006726325) (lf 13044063775) (lf 34559345345))) (node (node (node (lf 22720877191) (lf 218441) (lf 22720877191) (lf 22720877191)) (lf 14910510631) (lf 101959) (lf 121453)) (node (node (lf 7330465535302796) (lf 15695460997144) (lf 7330465535302796) (lf 7330465535302796)) (lf 48852147) (lf 29138447) (lf 34021427893)) (node (node (lf 7753502233798796) (lf 33882744956) (lf 7753502233798796) (lf 7753502233798796)) (lf 33470902965) (lf 58568343) (lf 34560925375)) (node (lf 7124306437) (lf 17062723131) (lf 17484733848734) (lf 213265))) (node (node (node (lf 72205) (lf 218465) (lf 72205) (lf 72205)) (lf 6589012521) (lf 14116229701) (lf 16524543891628)) (node (node (lf 7390114327) (lf 30925738024) (lf 7390114327) (lf 7390114327)) (lf 8597930391455892) (lf 13040393745) (lf 33212444343)) (node (lf 7824008820894862) (lf 25684694683) (lf 33477209753) (lf 17347441217)) (node (lf 31050257063) (lf 25954184863) (lf 9022690991120544) (lf 218397)))) (node (node (node (node (lf 9710085) (lf 216367) (lf 9710085) (lf 9710085)) (lf 6486041818646664) (lf 5769115597764849712) (lf 64872167)) (node (node (lf 6316368399) (lf 199555) (lf 6316368399) (lf 6316368399)) (lf 23802501801) (lf 28615245) (lf 16524812852398)) (node (node (lf 5047131659991001096) (lf 30926269494) (lf 5047131659991001096) (lf 5047131659991001096)) (lf 8739122729) (lf 28105347729) (lf 9024343214502072)) (node (lf 13027783185) (lf 8740166173) (lf 34016180941) (lf 34560930497))) (node (node (node (lf 70153) (lf 213313) (lf 70153) (lf 70153)) (lf 5408123594653059084) (lf 100933) (lf 31333388969)) (node (node (lf 4902733345654839304) (lf 30657808388) (lf 4902733345654839304) (lf 4902733345654839304)) (lf 25950507665) (lf 62233229) (lf 9023792654438576)) (node (node (lf 5119330266396239884) (lf 30925756492) (lf 5119330266396239884) (lf 5119330266396239884)) (lf 25952612021) (lf 56994453) (lf 9024618898766012)) (node (lf 30241274521) (lf 25953659549) (lf 34284617431) (lf 212229))) (node (node (node (lf 27022135943) (lf 216397) (lf 27022135943) (lf 27022135943)) (lf 5444222897855681574) (lf 27835862663) (lf 16805829165)) (node (node (lf 3898878469) (lf 30657818648) (lf 3898878469) (lf 3898878469)) (lf 21173128939540) (lf 62759631) (lf 17350658476212)) (node (node (lf 8463857175) (lf 33883269244) (lf 8463857175) (lf 8463857175)) (lf 25952604825) (lf 8670640305179798) (lf 34291445439)) (node (lf 30781297317) (lf 8740691487) (lf 6344487631432228896) (lf 220433))) (node (node (node (lf 6047408653) (lf 202089) (lf 6047408653) (lf 6047408653)) (lf 8737021481) (lf 5912387393181747208) (lf 17075330639)) (node (node (lf 24603603607) (lf 30925740076) (lf 24603603607) (lf 24603603607)) (lf 21311373995558) (lf 10891858449) (lf 127609)) (node (lf 4437326353) (lf 33737762459) (lf 33477208777) (lf 17346916977)) (node (lf 24607805063) (lf 34276212383) (lf 117988) (lf 218399)))) (node (node (node (node (lf 51712645) (lf 217397) (lf 51712645) (lf 51712645)) (lf 8175442375036040) (lf 5769115597495361568) (lf 8671741968485542)) (node (node (lf 18564739775503) (lf 215421) (lf 18564739775503) (lf 18564739775503)) (lf 25950510761) (lf 24418829) (lf 15195230769)) (node (node (lf 7610840062175368) (lf 30926271546) (lf 7610840062175368) (lf 7610840062175368)) (lf 16255315497) (lf 32405562057) (lf 129661)) (node (lf 21650815641) (lf 16793233965) (lf 29718059677) (lf 34560406257))) (node (node (node (lf 5509485061) (lf 220481) (lf 5509485061) (lf 5509485061)) (lf 31855037069) (lf 27567426181) (lf 33481411273)) (node (node (lf 4902734447180519432) (lf 60401798) (lf 4902734447180519432) (lf 4902734447180519432)) (lf 6767586187497616) (lf 24945231) (lf 9023792384942256)) (node (node (lf 25409436309) (lf 30925757518) (lf 25409436309) (lf 25409436309)) (lf 25952612009) (lf 55937685) (lf 26268053331006)) (node (lf 25946305169) (lf 34007775901) (lf 34284617375) (lf 216325))) (node (node (node (lf 27017941637) (lf 221519) (lf 27017941637) (lf 27017941637)) (lf 32124526247) (lf 31060762311) (lf 34020383437)) (node (node (lf 28629611157) (lf 30657820700) (lf 28629611157) (lf 28629611157)) (lf 32930883221) (lf 58564239) (lf 34290921175)) (node (node (lf 5155429569598862350) (lf 32272133232) (lf 5155429569598862350) (lf 5155429569598862350)) (lf 8738943295645864) (lf 16265818649) (lf 9024755801373886)) (node (lf 15691170269828) (lf 8470158879) (lf 6345578553125412896) (lf 213273))) (node (node (node (lf 10342373893) (lf 216433) (lf 10342373893) (lf 10342373893)) (lf 15183667759) (lf 8177645701663940) (lf 34288819943)) (node (node (lf 28904862359) (lf 30657305646) (lf 28904862359) (lf 28904862359)) (lf 33201943223) (lf 15192072777) (lf 25854790905912)) (node (lf 8732818969) (lf 96829) (lf 33479307929) (lf 17346912833)) (node (lf 15829952975015) (lf 34275686047) (lf 61196965) (lf 211241))))) (node (node (node (node (node (lf 3412485) (lf 220457) (lf 3412485) (lf 3412485)) (lf 5335924437551695880) (lf 8950050334534830) (lf 64342693)) (node (node (lf 27560057477) (lf 211321) (lf 27560057477) (lf 27560057477)) (lf 8737020433) (lf 8177645701662856) (lf 32409231023)) (node (node (lf 14730437144727) (lf 30925744180) (lf 14730437144727) (lf 14730437144727)) (lf 8668024526163094) (lf 32401366729) (lf 34559355577)) (node (lf 4436800017) (lf 8202775085) (lf 13043538461) (lf 17343758913))) (node (node (node (lf 39657095) (lf 214327) (lf 39657095) (lf 39657095)) (lf 25144679083) (lf 34544640673) (lf 16267907625)) (node (node (lf 23529856647) (lf 211867) (lf 23529856647) (lf 23529856647)) (lf 32392961681) (lf 62235341) (lf 6633810031208865840)) (node (node (lf 79387) (lf 15695473580104) (lf 79387) (lf 79387)) (lf 7664325145) (lf 8459670569717904) (lf 26130613852220)) (node (lf 25946308249) (lf 25953662621) (lf 17347025934492) (lf 34560393921))) (node (node (node (lf 9808650761) (lf 213321) (lf 9808650761) (lf 9808650761)) (lf 8316454338906252) (lf 15695473642116) (lf 33481396905)) (node (node (lf 6203464102779016) (lf 30925725712) (lf 6203464102779016) (lf 6203464102779016)) (lf 25146780339) (lf 20745743) (lf 33484556981)) (node (node (lf 7751578088450188) (lf 30928906336) (lf 7751578088450188) (lf 7751578088450188)) (lf 33468804761) (lf 56995479) (lf 34560929519)) (node (lf 7894515137984656) (lf 97855) (lf 15423149546654) (lf 211867))) (node (node (node (lf 27022144137) (lf 213345) (lf 27022144137) (lf 27022144137)) (lf 8386960926002318) (lf 15834256346758) (lf 31869737645)) (node (node (lf 14592728181380) (lf 30657821726) (lf 14592728181380) (lf 14592728181380)) (lf 8597930794902692) (lf 15187877449) (lf 34290388695)) (node (node (lf 7821947101064334) (lf 33346399352) (lf 7821947101064334) (lf 7821947101064334)) (lf 25684698795) (lf 30255984281) (lf 17347443265)) (node (lf 39474191399) (lf 25954186911) (lf 9022690991124688) (lf 197915)))) (node (node (node (node (lf 5511685) (lf 216365) (lf 5511685) (lf 5511685)) (lf 24876765863) (lf 17331157553) (lf 64869095)) (node (node (lf 14041896524420) (lf 217465) (lf 14041896524420) (lf 14041896524420)) (lf 15183667753) (lf 105037) (lf 34288279215)) (node (node (lf 5047131659991002132) (lf 30657309750) (lf 5047131659991002132) (lf 5047131659991002132)) (lf 7664855593) (lf 32401366673) (lf 9024343486083256)) (node (lf 13027785233) (lf 8740170285) (lf 30257031885) (lf 34560932545))) (node (node (node (lf 52244103) (lf 217403) (lf 52244103) (lf 52244103)) (lf 5406433919755634700) (lf 9020487664492704) (lf 32407670441)) (node (node (lf 14179607584390) (lf 219519) (lf 14179607584390) (lf 14179607584390)) (lf 25950509713) (lf 53840525) (lf 34557252273)) (node (node (lf 48838811) (lf 30657843272) (lf 48838811) (lf 48838811)) (lf 16257413673) (lf 58045141) (lf 9024618900871388)) (node (lf 30249665183) (lf 34006726317) (lf 17071128095) (lf 34557248193))) (node (node (node (lf 27015844487) (lf 221513) (lf 27015844487) (lf 27015844487)) (lf 8468059663) (lf 85498951) (lf 16806894157)) (node (node (lf 7330465535302792) (lf 15832899950616) (lf 7330465535302792) (lf 7330465535302792)) (lf 92725) (lf 6020685853485730830) (lf 34021419701)) (node (node (lf 7753502637238412) (lf 34151180414) (lf 7753502637238412) (lf 7753502637238412)) (lf 24877814425) (lf 64859847) (lf 34560917183)) (node (lf 7125355013) (lf 8740695599) (lf 115297) (lf 215313))) (node (node (node (lf 3896777221) (lf 220075) (lf 3896777221) (lf 3896777221)) (lf 8737021485) (lf 14116229641) (lf 17349582624940)) (node (node (lf 37320405015) (lf 30657826856) (lf 37320405015) (lf 37320405015)) (lf 8597930794895508) (lf 15187877393) (lf 17488097954998)) (node (lf 7824008685366414) (lf 33738815131) (lf 30255983305) (lf 17347437153)) (node (lf 24606232199) (lf 34276212407) (lf 9022690990071968) (lf 210207)))) (node (node (node (node (lf 18098693) (lf 211253) (lf 18098693) (lf 18098693)) (lf 8175442375036068) (lf 5769115597764849696) (lf 62770887)) (node (node (lf 10611335695) (lf 211325) (lf 10611335695) (lf 10611335695)) (lf 25950510765) (lf 21273101) (lf 17487022103726)) (node (node (lf 24872563351) (lf 30657311802) (lf 24872563351) (lf 24872563351)) (lf 8739122713) (lf 32405562061) (lf 34291971771)) (node (lf 13036175897) (lf 16794286637) (lf 30257027741) (lf 34560926433))) (node (node (node (lf 3359904261) (lf 215361) (lf 3359904261) (lf 3359904261)) (lf 31855040141) (lf 10353936901) (lf 33483510501)) (node (node (lf 4902734445166467080) (lf 30926243844) (lf 4902734445166467080) (lf 4902734445166467080)) (lf 32397157033) (lf 8318658068973708) (lf 8495820645179568)) (node (node (lf 21650290325) (lf 30657845324) (lf 21650290325) (lf 21650290325)) (lf 24878344873) (lf 58043077) (lf 8918858818762940)) (node (lf 25946307217) (lf 34007775925) (lf 30257557151) (lf 213919))) (node (node (node (lf 22720877189) (lf 218445) (lf 22720877189) (lf 22720877189)) (lf 5444222897855681550) (lf 31060759239) (lf 34020383461)) (node (node (lf 7120103941) (lf 30926254104) (lf 7120103941) (lf 7120103941)) (lf 21173665810452) (lf 54894223) (lf 17075373451444)) (node (node (lf 12758822415) (lf 34151704702) (lf 12758822415) (lf 12758822415)) (lf 33470902953) (lf 111193) (lf 34290392767)) (node (lf 30783394469) (lf 17062723119) (lf 6345578553394901024) (lf 197911))) (node (node (node (lf 10342375949) (lf 211313) (lf 10342375949) (lf 10342375949)) (lf 6589010449) (lf 5912387942937561096) (lf 17075330607)) (node (node (lf 28898570903) (lf 17070929539116) (lf 28898570903) (lf 28898570903)) (lf 21311373995542) (lf 15192072781) (lf 25855734894680)) (node (lf 8732818973) (lf 33737758363) (lf 29181186713) (lf 17346916961)) (node (lf 31052357287) (lf 25684700847) (lf 62247653) (lf 208161)))) (node (node (node (node (lf 37556871) (lf 219445) (lf 37556871) (lf 37556871)) (lf 8175442375035016) (lf 25953657505) (lf 119401)) (node (node (lf 21378702983) (lf 217469) (lf 21378702983) (lf 21378702983)) (lf 23802499729) (lf 28613133) (lf 6633810031209926736)) (node (node (lf 7612490269928596) (lf 30657314880) (lf 7612490269928596) (lf 7612490269928596)) (lf 16255315481) (lf 30253879953) (lf 17346910813)) (node (lf 21650815633) (lf 16793233949) (lf 34015128221) (lf 34560406241))) (node (node (node (lf 9804452357) (lf 222127) (lf 9804452357) (lf 9804452357)) (lf 6626779844921484) (lf 30791799493) (lf 33481411241)) (node (node (lf 23798817423) (lf 59878534) (lf 23798817423) (lf 23798817423)) (lf 8456436047761552) (lf 29139535) (lf 34022484709)) (node (node (lf 29704403605) (lf 30657846350) (lf 29704403605) (lf 29704403605)) (lf 25952611993) (lf 64334485) (lf 26268053322814)) (node (lf 30241272465) (lf 25414687389) (lf 34284089039) (lf 218023))) (node (node (node (lf 27022135941) (lf 199001) (lf 27022135941) (lf 27022135941)) (lf 32124526223) (lf 28911177351) (lf 34020383405)) (node (node (lf 28635902613) (lf 30926256156) (lf 28635902613) (lf 28635902613)) (lf 25415740053) (lf 62758543) (lf 34290921143)) (node (node (lf 5155429569598860302) (lf 33345875064) (lf 5155429569598860302) (lf 5155429569598860302)) (lf 8738943295645848) (lf 16263713305) (lf 131713)) (node (lf 15692244011652) (lf 17062194735) (lf 34553051857) (lf 214297))) (node (node (node (lf 10346568197) (lf 218023) (lf 10346568197) (lf 10346568197)) (lf 15179472401) (lf 7614145052117128) (lf 32409243343)) (node (node (lf 24603602567) (lf 30925741102) (lf 24603602567) (lf 24603602567)) (lf 33200369319) (lf 13040390673) (lf 13238136266076216)) (node (lf 13027786265) (lf 8740173365) (lf 8741146622267544) (lf 17346904641)) (node (lf 86569) (lf 25683648159) (lf 64346853) (lf 213289))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e556832ca8be14f8d3e220a567f05c800e05d567b1e8863220d56773e9841a3e1900959cc1e60ce823959bcd5259ad56a44c56673e6966344d9131597d11e37c565b2888a0a246504f413911a45556574538df1594d31e05e564f2cb8be117dc5f61014e873a1964b4c39065591ca1228a891917dc5f6590d0463fe563f2868a32246563b23f9472257819158dc23629a824558cc7e2133562f32d8d6d58ac6a20e8843d589c35a06756233ca8e29587cdb630e561b44790fa353561707c957d584c60e4f2960f1f18595582c1064e75607042960315d8a3606855f704295f557eca2a25a895a57e819557fca2a4e7819e25795fb015890157dc55e4e7545b0508546516895206755f32a28eb957bc53a0f58439510c6b651055eb2518905579cdba2aa55e325a8d79577cd8e38a55db06d838d575c10a25b55d32cb896d573c10a1558195572cdce30e55c73728e21570c57210e542f336942d56fcf763ef553b284890950ed53a50e55bb3d28d7956dd3762ed55b33af8bb556bc576287819d56ac4821b3c6ce16655a70f58429501c9022428c1250155a32598a81567ccc225b559b1ad8241565c55a10c55933398c39563cb2e50a558b3608a81561d3e220e5583309842955fc7d6184557b3d0957735f8e2955ccdc630e556f3e88835325cb522704c933258be63245017405956b44d90f151acf5e2f7514f44390474539045316cc5a51a46071f1858e1814ff74098ff93d9cf663fd55671e38859558d0364469019554c5425544feb3e18fe9557cf2e34c555b0678952063555714f95530f58431553cf8a449554b2b39401551cb3239c5543051856a54fc386286819d54ecada54dcaf229655331ad8245121cb6a2f3410f04384854dcccba4dc4fdb3e18fd954bc57235e552b53e8d51549c77a0a755233f190de448551f31a8c822fa551b0e1856a06855173e990de4404fe33f89513446904d543caae2aa54633e9946220c550b3e18fa5541c5de17595031d18599420d12a42054ff0d9823553ed11643d54f74098f9553cc906268890d53bcc6631f8be953acf0a38054e731f843d538cd4e537d0fa41c54db43590fb43f90f9535c68a0f88c6610d414b0528d1a27054d351e890a31a8be9533d0d62ed54cb3188c7a2fa54c71dc8491530ce2e39b54bf05083ea019502b3df9029409d14e40954bb1f7861152dc8c20fd80654fec37a4fe54b33c287aa20d54af0e0867e09154ab1db8f1e21554a70de8235527c9fa3c0949e2ed54a32d78bb5527cdfe526d116434549744d9111524cf1e1db8e71523cac62b78a5941ecf8a41e548b36185dd521cf0235454832b58aee296547f35491073e2910551cd47223f547b23f8bf624254771d985dd51cc90a2fd889551bd1163e7546b31c8be9519c7a23c38835518cf8641d545f32e8b4250b533b22c9339516c142151818d515cace2b98a59436d0de436545335f8e71445d11a445544f06389ae06853e74f99045512c696511c24a2a382354f1c37e4f154430df824550ec1be50e543f45390ed50ec6a609254372f48f262e652f34bc900550cd09244690f550bc7863618e7150ac37228c8be1509c3462de8bd5508cc5e31d8be9507cc5631b8be9506ca2621d8901505c56e10e54131f68611503c6aa091540b31a890224294072988895500cf362da8bd54ffcda20eb85dd1d8c29e0a3876209853fb2b686b209153f707980a24f1cae608e4fa33e890fe41c42530ba812e094816a4f182b93f7d14e3f753f32b88aca29653ef2b48aea29653eb2288ad223e53e745390651d3c28e0a7874e09853e341a93df44d90314f6cc7e4f5cd8e38853d33888c0e10d53cf25188954f2c3de18450b305d899e3e5914e42c53c73f7914e3e553c33648f5a2b88e1d4efca322c78ae22f853bb21b80e623d931e05a4983059898205e53b70dd829d02cc09e02c80054eccb1e2b78a814ebcbb64cd81754eacaee02e890d4e9ca3621c88b6316809e24053a31978072106539f068803e066539b4d18839308d00611bd0fe44742c30e8809a0f9814210c842a3068c2219b869e13284ce019846e08382c2063539744d90154e4c17a4e3c0363e6938b44d8f694e1c3e210e53834d091154dfc76e3d28e654ded00a426d0de42653773e290e14dcccfa4dbcf16359536b43f8fa14d9cab227288f54d8cc5e340935f1508d6d118c4de1188832405935b44d90694d5ce723978d661d68cfa38d53531db8f4a39c534f06a82294d2c41a20d93474009343446906d4cfc0aa240533b2b588fd4cdcfa243f90d54cccbae25e8bb94cbc32219788394cad06e20e53273d18be14c8c17623a931f424931b4468f9d4c5cf9e4c4d11a4004fd344d8fd13a0ce82432d0ca4c3d14e452501f3df901d4c2cfbe44690d1057c34a0575307434930344690914bfcd7a3068d714bec78212452f742592f343f8fc14bbc4ca4bac4ce1f284554b9c97224652e3354897e35044631c0844611852df13e92db33c8d4d) (ReplayFast.packedGroup 6 0x55959730fc806565bca322b3824608e8696074810650a8846068596b04a8171659c1b209a59632b59715657cf5e639595b3278d51655cc3e10c59533d58d752f6cf5e2918bd9653d30a2ea50ab28d8c5a42a43db14e83da10e54d32b194d15cad72a089594b03b8179424d94605b90033e7911a4009092106803223d59470088026650c41a4de88f561dd87605e578f2db82025e357d300b801e5f4418f155818d4bdd2f623c4f7b3de803564fc3f6371861164ecf22379593710d9933016824164bccfa2fa592b2f988b65e459273e88839648cc7a24146ef1bb8e6d636ca322db813e2f4896606444c32db98d9043d422330936235b8bea0ea843255484c20438005647cb6a635591b07e868609159172b18a2221e57173169715644c1120a7590f3d4964d5efc3ae07457172898879438d0e25c58229535c68a5ef45b70f780650f8cd8e2fa94d616d83e160fc55a60f590b508854255497ee35e8c062fa487b243890a21e88b200159073078be9640c77a2d0829d50acb2e50a98ff2a18bd9531ccc253158fb0da964d63dd00643558f3363950563bc77e0a658eb05d892e05958e75088d790f4c67a0f48601638cb6e0d78bdd451d07e45158df2ca8cba25b58af0d198ad636cb2e0d18bd1635cbde53d8bd5634cf5635e58cf3759855632cffe10658c737598513efc17a3e7911a3ef9002085802a10658c33b998915f8c5525f858731ac8f565078e25500cace0e08f362da987250058bf0d981b608f58bb2e198b71fa82d962cc7ce09758af2b18a222cb8b6e2f458ab41c8835629d3f22db8aa9628cb6a4fc8aa9627d6c239f589b1e998973b6989320d964a39f588f508856e10b588b036939d621c7660ec8491620c3b232d941e61fcd8e305587b31c88f961dc01e08a58732528bdd61bcb962aa586b4fc8e25619d41e44dcad2389513344d913239458532b39851618c1062cb83720a7585f38b8e61616c9fe2ea58572b198532da8aa902fc0aa02f8005613ca363e950374469035612cfda45058472b588b22aa575f5d785e9610cafa2f5583f508980210e83aa0e98bea0f9800560ec4fe33b8d4d60dc7d61f1845960cc142133582f1ac97c560ac7a6186882d609cdc22318aa9608d6c605e581f4d68e51606cf525078d795ceccca5ce58173c38332604cd5224f8179057c19605781a15b2ca5a2b588fa242887a5b2580f3c88d0a35a580b18a8835601c76e17754f72528919527cab2527527b2e1880a0b6527749e927512cd67e53d84b1569c52a5695803508855a10f57ff2808179534c0aa28888b253457fb3c98eb949ecbe649e57f701d8a0203797d35f48179594d65223c57f33688c1554bca3654b57ef1508d025facd6a2538d755f9c46e23d57e30e8842d0f8cdc60f8860d3dfc3e65f74e5b39689423df913d5f7c0c257057db038816d5f2c8c65f257d72a189c15f4d31e23d57cf44d90a225057cb37683f630e57c737097b54eec9ea01d93b95f0d35a20c57bf3728e255eecdca5edcada38957b33d58e193e1cf8641557af20d8fa259f57ab05488aa5c757a715c819d5e8c33a5db579f0f5814e133579b4cd8179238c8f200688e15e5c3d605584cd5e4c896240578f1f8814e0b6578b45385e95e1c44611757831f991f950cd43223c577f1cb88315dec8aa24641eb07a82355ddcd3235b5773140872e20e562b15596295dbc1b608d576b2898a0e24644631c084614d1c79e0f284ea101934620952f310692f208a40af02680ad5d9cb0e2ee57632878a3624645f70f284da17d575f59084053e2cf8a410575b4328e7d5d5d03237d5753028974f02d80055d2d662433574701480052ebc3162c48bad5d0ced64ab573f0de944d5cec776124514b34192ad3e3cf8e4528e7d5cdc22a5cac17a4c6d31a3ef55fb5ca822942ad5fa35e4f7f3df90a95ccc5ee4118fb55cbca1628b89195cad2f623d5727051819d5c8c76e219571f2dd89c13dbd3de3ee4f6b3db8f6a00d571b0138042067538f11b88f1425d0fe42553434d082293f1d38e2604f873e18fc608857173e28fc95c4c30e46d570f07f93c95c2c1fe504570722588f95c0c32608956ff4378fc5593ca2e59356fb14d91fd5bdcbe22698bd55bccee233a8d4d5bbc4fe04a81754e2c0364e28fb95bacdee11bc46e42556e7401841902bc0ae00156e341b88355afcee21ec8e873a188353e9c10a5af4f7743d91023dd8f864008fa610680222604ff73fd84b1233c8ce23e534320d93423ef56df39696db4d688395b5d2f208556d33268e615b3c0ba5b2c0a6001549737c903352590314d6d35a44c56c72508f9a44d90a15b0d30e44356bf050853206556bb5ab84195adc04e08e56b30b88239449d0763f6826941ed12641e883950cd432353418f040818d5abd03244d8ffd5aad54e37c56a73088415401d0fe40156a30c091cd102c41600584095a7c68e5a6c1f209156971e992c55a4c92a353543f50f91495a3c7264a6568b3d78be15a1d30e)) (q (ReplayFast.packedGroup 6 0x2155b7b10d843a6ddc5520f05b7315b99a96dbcf5615b86ae5fa8c2a6dace262998e196d9c3de19b8435539c6ae539569b1a196996d8cf5a5775b5f3168a3a35e5b5b43e8d456d5c0a210e5b534fc9b4f3d48e295a4c0ae50883aa065805210c4d435a48d416d2c3961065b472f993f23d48c6e6069b3e359854e34c5b4337588023ae5b3f2da8f2e2f74a932a499c96cecc9e3ba90a16cbcace1ac8f5a6cb8bdd6cdcf3e39c5a0706d9a056ccd8d66cbca966c65b2b28b8b2a3d198fd6c9c3aa6b247771dd8e71657ca2e6575b233728aa96c7d3f23d686823729b1b3899b172fc8e1d657c56e32c995d6c4ccb215698e5582c3725825b0f15b98e5577c69a5775b0b07d809665b540f028940d6c1ca326c0c38657d59c321d99c1685cf5e28b838663f89666855aff3d78a2e2cb837663f5afb1aa8c826665af70ea8c15408d1464085af30ec99bd51fd47e1065aef4fb8c7a1a695796bac6b610d5ae71ad983d6b8c24609083660745adf1aa856e6b25adb1e0848d6b5cf0e14997996b4c6166b255332b6953151fd47e40359232b688b221d80a664846e71b984596b3c8b221d8a2a320933d6b2c43e011842d5c8c37a1a58f4a5c85ac70d89609680c3626804e832d787b23a047974c088f5118c796118501b025837a0674f733dc90196adc3b6305541b22c80a650658d331b98d1438d0e22ed4aa331e8aa66ad8aa16b0c3ae3668cae3055abf03c8ca660850af4da90fa42b5abb1ad8e2142dcd7e42d58030ea98016adcc0a3885ab310998e56abcdca4f05aab21d8a2a4ce5a97025837a516477b1de9a956a9ce8e2aa577715d8cb22f99422026952e35b8f3234c977621295ed6a8c8b202c94196a7cdba3855a9b15d98d16a5cb4239c530722c8876289930561fc3ae61f5a931de8e716a3ce1a2a28e296a2c8b602c8a416a1cc624c15a834508e4969fd4fa37c58cb3da98c969eccc215892fd69dc3863d68be15dbc3625db5a733809a6f3088419581c5760f98c5e0269a2a50584320f09606330884a4bf5a6b07285dd699cb425675a6351584c1697c0b268b5a43685857625a9a41696c10a4e759eb07d837e025824607d837e02586a667a5a572cb959d694cf5e0e18576685896a4bf5a134fc9a11693c4ea52c5a4b0f08431691cc560f9952e026857266a8cc210c86a20f05a1b0db9a1968ac5761a49a29690cc566345a3f01e82294d5cf464d55a3b01f866257e4f7f1a78f7d68dca263169371636c35a6365a3304f833e0645a2f4fb8c6257a53fb07d80964fe5a2b02699a958cc3f2340814f0539631689c2026295a230f98065687c4ee59f4e833a08bb5686c106685ca3615d939d684c6ae3d68e25683c326038850e5cd559f044959d680c106680542b28c9429682ccba6395a072b686a608f5a0328d85724e759ff23d846e53a59fb44387a667dd30e39e42c74c38e7505fc3e607d88c602880663708ada53b86b6609843a30e824612f82c605f8159512c36651259f32118e7157ad5ea21e59ef255894a4ce59eb0748239679c6a62b68e1d678c09a07d837e677c69e09159db03f83963da4bbf3988bbe39b59d754780ce24159d31599819673d36a05e4a3f28f80b223f50eb02a90e9132c03e01184c9672ca3a31688f9671c1da08859c32b18a3e02c88b223f59bf040877e12459bb3c18e0163fd8fe2f84a433168a42240598b21085dd605c33214681794c1d3ee23e50ff19790fd4bccc224e8512b3dc8f81446c13e62e510b196851e0cb92f143fd3a230894e943ad3ee3238905437d30623950bb0b8824542dcf3a38a50af1499815418cdd63ae4fef4188fed3e4d0623e44fb34188fb1429d10a43a4ff344a8ff13f3d12a3f34faf44a8fad404d12a404507f41f90a5267d0de2674943437894100dd0de00d4f7b43f8f793dcd11a3dc499f42d899d429d0ba267494342b89413e0d0a625040373e080353dccf7200d410f150810d65bc38265b43e319d83e10b0c5560b0549f310949d64ac00264a58a336e98a14d1c62a4d154b30c294b1519c30a519532f3c2932d4e8c51a4e8540b2f9940950ac37250a4f7f3178f7d510c0c251055ff02795fd585c67e58553f70d493f5637c5526624bdb0e18bd9631ca2e63757e31a497e1611c1f661158bf1a598bd5fbc1fa63157ab28297a9555cc5e5fb541b31c94194cec0a64ce460719a8605550c09a55553db02695414f0c6a24f653b31a693c14eac8724ec488322093a966dc1f666c538b4e2822966ccad6091579b5e68bb92a8ca8e2a8890566bd52208a59ab2fa9422669c3e610e59a33d58e29667d7e637e577732c8be628d945a5dd509f04a84b13e2cf8a427599b15483aa10f59936648d3d55ac42a2fe8439514cb4251446cb1b28595428c942354956a42859970f785b65048159664d10242688f5663c77204484915d1d746556598b0e8876612459872c1896d660ca8a65fc612583d60e183597b4368bb9560d58210f5977246996229655673af86fa) (ReplayFast.packedGroup 6 0x62d42d30d082d10b5c3420b55e272a98de1788c53a0f9867a4e187d630793ca01384cd413d04e17a5e1f0558065755c1e6054806507ac33a07a41fb07e9d55786cf0a20d5e172ac8bb5537d4de20e5e133b68df5783ca6a4ff5e0b27488e62638175781cc7e77d8f422a28e19780cb2a3319d471db9d4577fc38207d8ace5035dfb0c9817955dcf3e55d5df731f86ae55e5df336e8f1238553af04b8b5a4eb596b0c19969588c6ae5885def36e93c177acaee70c40870ca8085779c3762d34087021817556eccae56e440337b840237d5de35d28e514d7cd0e4d757f30eb97f1756c5427565ddf50888765da88b24cf5b271569b25776d3ee5da80be51c5dd72c98b762f45dd31569d61773cc725239da9772cb6e2b38bd1771cee676d5dc300f82d976fdcfe16a5dbb26f806576dcb562ed5db331f9db176bc6aa76b5db30ea86ae1549ac976bc0a25695dab21d9c55769c99a05d5da31ab9ac9767d3ee53c59b702999b5766c7c61f78e35765c0a27355d9339c8e6e3c78e35763c6ea0985d8b3669be1761cc8253c5d831d4859975fd3de16a42d309682d175ec31a73142d709682d575dc08e05e56af5ab85a975cceea3544bbb2c28bb924bd0d23e7832a24b817975bcb262a05d6b2c48bb1574ca2e5745d6732b8f4a758cd7a26a8d69757cb563b58bb5756c3d655a466b1f5866a755cdda1845d5320081f264f52eb4ba84c935ccd722fb8d7562cd8b20b65d4f3c48e2e3995d4b157810251354873109485751cd9a39c5d434e5845d74fcace08e595315d995174ecb7e2705d3722f89c15c9d726246562704f962574cc37e2b3824574bc10668c5d2b298890952dc1f252d5d2724d8d51748c2322aa5d1f3bf865a0cb9771746d3f26d35d170cb8bb9744cd9a3055d0f29c896d742cf0256dcaba087d5b60875d073288d49740ccae3ce8d6573fcf6e08a5cfb32b8d7907ac68607a54a33b794a173dd76273b5cf326188e573bc142153819573ac6864f2516b5918909458d1622959169739c3e6738492f24b893a2ee5ce323182020195cdf0ea8491736c9923535a9f2b69a9d735c67a0f7956956dd5b63f2518321d9bc124cc92e24c88f545ed1822959179734cf061988835733c5763d792fd72fc0ae72f5ccb2c7888625b5cc71cc88396abd3f26ab5cc304f835a0645cbf050853e0655cbb4fc8f3e2f85cb725d88ed72ccb1e2888ade2f849b326c89b630e445713384d214b845572bcb224fc8bcd72acdd23ae538719e9385729cf3233e97ea35d8a1e2465ca357a891a2aa89a62425c9f2848919726c7a617a517745d8a5645f5c8f2c78a322959c8d668caf26685c972958c7a4fb88cd71bc09671b46cb2ce86c9724ce2a3078e1d723c0962b98be22f48f362e681e604f96362119559722c3863d693bd721ca3615d8cb26345c830258aee22d8a2a21c88fd71fccba3d292fd71ec7e634584cd44bd30e44b5c7700b88f571cc6821f681fe64f5a4328d9a415ddca365dd5c6f5569c6b013963530dd3ee1ab843a30d8c322418a763885c6715a86ae53b9c6300180ae669560728d9605717c67a0f79709716d3f26435c572889bc1675c87e6755c53069823d59dd67605b5c4f5988e4d712c3826ec48cf6f088cd711c05e2529479536d4da2ed5c4336881be51dc3b251d5c3f0eb93fe7008c161db8cdd70ec56e50897e970dd4ee36d8e2570cc1be0905c2f3d5941e3718e194edcb264ed5c2b0188435709cb166ce5b934368bb16e0d49a37d4eaf02f9b8109bd9a209b4ea3106803223a47772cd87751bdd4ee6e4426f36288862958cb231b8f563058e1638a95de1ab86820ed8de6164856260398d25fa894a2548ea23ab8a820718772217848a09b86f611659a33628c6e1ac99a1708c382707cb1e5a25c1b06e9911705c6aa0289b71651d006425841a00c88ed400d9464008179704c02e2395c0f1418419702d11e37e5c071be85dd700c6920e894756ffc5de176866a1665bfb07c82416fdc37e28c809604181ba5add6b60645bf30418b3a25b5bef3348e7164bd41e60697ea32c992d6facd8239c55c350895c1442c02e00c91096d3d41e6d35be721c9bcd6f8c78639c5bdf0708a815a2ca2e5a25bdb2f3835e2e65b976e58d4d6f5c3966f4d67605e5bcf2898c5a6f05bcb21c8aee02981ba0d99bba08e8bf20179bc72bb80a6241527f49d8a5649f8be64a05bc3243804a23e5bbf2218d8a2bc9bbb2ce81ba2a059131dc991163dd8f61065bb71ac8af206e83666ecc23e010824968ecdc638859cf1e28e715f4c3261988abe5f4822a68e8fc200999cd538d4e220e410f156810e6c49baf5578d6d593cae628b8b1e295836a06e964e2f493f63cb8b996eacae60da9ba706e82496e8c36a06e829d6e7c1ba4fd5b9b3b887a662441e34218fb20785b9750f8e756e4d3f23d686ae6e3cd8a38a5b8b33385520ea998d6e1c1ae19582296e0cc6a22d891a21c89056bdccce6bd5b7f13881791b2c76a0a744c713186ca))) (q (q (ReplayFast.packedGroup 6 0x66bd9ae37d5f6302b81ae005807e16a925640f9646547890a4369edb2ab8bb5742d49a2ed497b29688c63738be602b81ae5348b6a495807e58f8a5a191960640f96fe54383120be91b274b91c11feca5a19181ae49d8b521fe897a2f988c637391c20be8b5a3e194d2495807e5438fba4f7960716986fa1c8986246c550f085822a075950d25ec7fa296864602b81ae49d8bea6b391c649682fa2d6807e3e195b6169903e5bf821608a81da2ab8abe488897a4a955b71be872261891b525ec3de37593d11fecb52296864602b813e08087fa3e1832e7398bea6b39276261897a496951b06b807e2ad822a3f08fba42593de2398fe300c85a93e1d28a2f9928d1fed63e0d681920b382da04187fa097482f1c98efe20b474f45981ae2469f5a02b856a3e1874e7b6955a0b883863f8891a02b856a55683860b89eda2968bea23183e671980664a5928a075865656d4fe315a80ae24692765dd9cd62f991c64a8922247f928e18881da0f58b5a275956a1ab9d0a4a9474f3e181421d38be647f4f8715a80ae45981ae3f88052015813e1d38be6735956a18586ae3e184323048966527d6467b54f87547896747192224a9925a07687ba17b8abe01f8f851d3c05215a80ae1d38616195843a53b92951d3c13e45981ae08481ce52781ae24691c202b928a4a18bea581963e0e1874e534951a719929246c925625992960b98abe01f98fe310822a3af9f5f5488ded527c13e470856a02b891a49d82fe2d695b60768bea5819c664a5921e4a4949e4e1951e49555b749d891a4708bea5818b5a71992924a589d67424fe315a80ae24692767b6955a0b883862968fe22fa9606470928a23183e671992922d6806656d92953f8cbe6735928e47192222d6813618881da1ee8fe20af55b73c089d6075865656d5f5b4758be6476474f0e18b2e041874d7d5cb662465f5321d88cd0f4c7d60f45f4f19e86017d2c04e0158aa90b4c7ce0b45f4708293c945ad3ee02794ca45a5f431c98efa20e53cf24293ce24154a702594a57ccc37a7cc5f3f07d80a27cec3d67875f371aa85522145f33025855e5135f2f14e95697cacada6095f2715d90197c8c4ee7c7c08e105565b523965a51e5f1b11b8df97c5cf22389487b532809e21e5f130f5814202b80657c3cd1a30e53d353b868a4f45f0b2d99f07343815674d5f0352585a57bfcc5a5da8d657becd0a79956030498ce62669d3649d55e33d7857657896017bdc0a62425ef302c94715c1c13e73848a72f9891622997057bbcdd620186117bac55e0ee5ee70d282cd07fc1fe0f786015e4cbe622997917b8cafa55d5edf0eb85d5691cc02225590b53b809a2458f5260697ea64b990a32c9a4634c5a0b5d88f166825edb0d5856a5565ed754780ca2405ed333e942230e4a530d382d9293ca522458a4d727d746727819d7b3c7ce0b65ecb0ec8c1569fda7e3545ec73d38b322f55e9f2d99e9d7b0c6b20e08afa08f5e1f22f9e1d61bc0a27a956a72b383525cb9b3d17fc8be0518b6601985fe2aa546b5cb9469573d6a637f4fe33f885ed30bcd027a6442727684ee04c808508ccb2e772415f10980c22458d3234b8be630b8c2a5d883c204295ce05781a2013813e0df823261b8a59604d36a43e98114b6c4f24b64a9b22f83e633f80662a689c1459d1664585ebf2db82022aa51672f991657aecbbe7adc6d61665eb30df963e79b5eaf2df95e57aad2e649d5e0735f86ae7815ea708285b57a8ca564765e9f3d78a162f75e9b3158dc230e5e970fc814d7a4c9d202388f1022c08a2af88f17a3c14628480b22708c1a64a4bff3858bfe3595b232b29b217a2d2662f992697a1cf0618c8dfd7a0ce1a2ff9d6179fc0ae16d5c1f54780aa10d5bdb2f98f5e50793f279f9bda389869a7078a5636c8b2a71f884272e5c1f4fc89163d78a5a2c79c1e2f388420d7992e2e65bdb4fc89163d78c2a36d8dc23598a5a2589bda7075e7f4fc941e3d78e166d38c2a6418dc22109c1e296553b02c953979eccea3b48d4d220d76a2205e7713484ce1138589697cf2234297e9661cd4e354899232699862e948af22b9a5d79cc916284947179bcb662b38bdd35acbe630797ea3388d69641cd726418d7579acb664fc83722868bdd66ec66266e5de72f79de62f35e6736e8eb9798d3ee31e94f1797c3720408199035c9f20399815034c0d600080d15edcc8a3c88dba1ad97b541fc9da2d6907d796cf524ef53eb32193e9629cdc26295e572d98aa9794c7e63ae5e4f06d833a08f403b23e803a2425e1b0cc9e19792c766158886503bcb0e03b9799791ccfa1f45e431b4859978fcb260dd8be1549cb3e549560f583993d78ec3f637481f219f94b978dcae62a05e334c5840578bce223d08db14bac03e4ba40f327a80f205e5e2b15483a25605b6b3d583a52eec9f22ee47d33ac8eba1f48e310e9c6ae6da40b70e985521aa80b656055135448f9d572c34e58d48bb22e95c962dd42215b972e3d78cfe35d4b7b0d78b7a) (ReplayFast.packedGroup 6 0x1fe815e19481ce2468a5a0e68be667091a67d9809607d8ace0df8082313823a06981d216a960a4f8d03a13596e521ec65249d891a296839a21e8be64699aaa7d980823138ab22729b46447911242593de23d8bab00b85a921ec65249d839a4688bea4f894fa2ea8b5a470834a21e54fb24694fa7d98ab26d154fb2968bea231809665896465b2929230f8f0237c4bab49d8a5a07d8096246912244490da4f785aa16881a606c86fa46c8362041823a0a78aae5208b067d989ca2ea53e349d891a2fa82e221e91c20c282f256c91b26a59a1a47e92922758c463c08df253e92d921ec91a29688c6025813e738955a0f18c2613593e27d9808231384064018ab270241cf057891a29691661fe839a06b864e16a903e41096fe55381ce68f887a22c809e591916a1bb8dfa30f99162408f8621d895e0bf83164709a3246c487b45987fa06b815e0e6864e16a903e5bf807a07382220759a3e0b89042553902e4c3903a42592762468a5a7d99b461bb887a3e1832e0bf95b256d8bea4709ac6690813e62e8a864a4929e0b68b5633a878e3a255b72f99c8647192a204f98ba48292ae261898a56d5ac729692762468bea4709826690813e62e8b524a4929e33a95b73b78e7521ed16605787fa19381ae0e685aa410954e073891a7d99b461bb903e5bf9a3e0b8903a401807a296963e2b2887a56d9ac56d1cc4e37e55b758f8a5a2468be64a88cb26859b3e6d195b24ab9e121bb41cf45987fa06b815e0e6864e16a903641b9042553903a4018212073807a2468a5a2ab9cb63e1963e21e9f727d98abe1bb9ac62f992a232c9a166d1981a56c82e20d684d615395b647191fe1ea88256b1cbea2249ac64a45f7302799c25c5929172dca5a2ad8aba1bb9f666c0c8b245a487b2468a5a58f9cb61bb887a6c0841a7dbcc4a7d9d25a2f992556c0d63e142851e6c05cb758f8c4637c841a3c1850a6c0d5b26c099096b1cdc22f9941e3d48e1636c9b2a32e98c606092fd4bdc07a2ad89ca4bd9a3d583d3de483520b2738c4a23851cb07c8dc60fd960d36bc68e07c80965a79cb609048db0b8818d1d3c5560f0415f1fe874e2469f5a02b8a5a58181f67aa86ee482815e56c46ef4a98be64a5415f45987fa24680ae29681f67aa91ca1bb9ac605788da2fa92920f9942210c48db29681f602b891a2f992a25d8942232c94d6554843210f8d6e34c80625d18e8e3a59d21057d1661fe891a02b8a5a07d9eaa47286ee6b1864a0e485a240e9042553815e2f99aaa7d983aa49697625359a026428ebe46d8df237d81b203d88da2378f79057c0ae2fa83c24a48cc25d8942266a936235b8cfa05746ef1be86fe1c987221c7990a0429f6e12284920ea8dae48b929a46c83622d086ee0a55f6f3338cd24a65ac73c1864a29680ae6b1839200a85a6410954e37c8df630f8c422ab843201883e657a92596b1cd362969f666b18bea30f8c4223192564f8d6465b251cb02b8a5a07d9eaa24691661fe84d615c853e155990a0e7871e4729f664a5929247e864a3c187aa4f885a17d9cbe66aa92a249692a63109ac57aacada54c959a72dc3620745ac71928f0652585a1472ca5a07d80ae49d891a1fe91ca40e90fa72d8be66aa92a2471925a6b1834a47f89ce54c92de3c192a572dca5a02b8bea47097070f997056b1c1f602b8be66aa91c6496834a31095324a9590b47a8be647951cb45991ca19291ef168802a16951cb459990a47286161ad85a20e791ed472c236090834a2b691c9642d16606981d216b83620e7953247b56074688be6469520f1c881b216c520b02b856a0de9a961aa974608d842a55a81d20f081061dc9ac67cd894e53d848a0a586da11647fb4828be6483474f08481ce459874e7aa9f5a1fe95b14f4c3de4f4559372d88f51feca5a1fe864606b990a2fa929e23195927d98f865349606495903e410807e5bf954e08a822278482fa075929662991c17d9c64606b92760cb8ee62d59f664959f6b01f89ca4385f673b9832e2968bea231864606b916a7d992960059e1273fd03216a55932968bea23195923e18ab62ae925645a9295564caae49d8bea0f98a5a231864602b94d258198da495902e4708abe4c387b22d892963a294ee3709591642ca5a1fe864602b81ae49d8be66b392ae496807e73f8aae2ad8abe3e192a658f95b66369f6a16991c640b90361ec8b624c3906e2098e8a1358cea64292a173fc64649d9cfe3e1832e2728ee608a930a76d5cff191963e56d9f6a73f85a556cd23e2f99241535ccb225ec57263947fb49d8a5a25e8bea6b387fa19181ae496807e5358f860cb89ca2ad9f6208a92a23f2942232c937656c952d535ca5a2fa9ace496864602b963e56d85a640f96fe7da821608a8aae2af98da4a991c653b8f2607694d64885f6b0c482fa46d9d2e4715f630cb8ab63c390e125ec7fa296864606b92762f988c60f98dce7b4897a3e1832e4a48f0e2759f627d992562ad90e17d9c0ae591916a547890a4a58aae)) (q (ReplayFast.packedGroup 6 0x727c32a6e1584f343984d6c8d01e40cc39e40c584f32d975f14d8d6d4d7ccb64d7562f038850e260549f2f99f514d0ccae3ce8d79468c57235b50331c784693ecd4ca2bd88f9057c15e0014f7b3418d7110fd4ee1ad843d3a3c56658b46bf2d99b2117cce8e37745e35489b85057c15e29688be05189164599e8a1fe85e245a85f202b9ea66139ac658181ae18886be2f983e67399c66495806647095b201f81d60be87a2236d73208546bf18881ae02b925a21b807e1af976258f92a23e18ab63de85aa21e903e03f80fa5bf990a46d88da08a4f7b2fa862206b94ee0e4839e550990a47f9db256c879e3c384fa0cb93411afcbea53b80ae1af887a0e4839e550990a47f9db215595b206584321e781020f191b617a872241293de169487b16a803640f46bf03680fe065855664245f30578a5a22f85e245a87fa2459e8a05191667d6839a52791a2496886e020975e17c960606b85aa40e903e4018f7a5bf80da03f80fa642903246d45f37d6975e459815e29688be178916a1fe91a249680822459e8a21b8bea527839a0518972084809607d93fa2b6806656c8dae0f19ac60fe887a4a88c4a17c86be3e1487b02581462458d0e5079cee153887917ccc4a068851e104889e3fe9006421904641c8fb217c9466077575f459815e29688be178916a1fe91a249680822459e8a21b949e0e68146271976258f89a64a88f86312975e581809607d93fa2b6806656c8aaa36b83c636e9ac610492ae3fe87a641185e9468d49e0e68a5a22f916a2459e8a0518be6495886e02091a2271976258f89a64a88f8631296e6581975f06b8ab616a8f8a23d56e707d9f29527ca5a193864258193fa56c51a3020886e0e68a5a468809658181ae16a903a40f90063de96fe03680fe03e990a46c903340c939e79782e23e194072ad9a3d468c08221b839a46885aa40e90065018f79468c1a606b81b258191b207d8ada468540702080da03f8196642903313585661068c4a4a845e31fe815e29688be051891645986ee17890327d686525018be65b99255501c39a296925a02796467bc8aae2a3948201996060f181ae01e85aa40e903e40196fe1019a3e13582e27275033459815e17886ee1fe8a5a22f814624580ae7a99ac618990322f9925a591951e7bc965a7b594062ab8a862a394823e18c025508066581975e47f83c64a88f0237d9122444910e5bf93de411997217a9b861e387ba0b882da4715033225949e49545e31bb87fa29688be05185e240c9f5a02b9ea66b1d21e2f9922140cca5a0e686523138082259960602581f601983c61048ffe40393de55385aa37e9cb62a6cab23e14967194839a25945e32459e8a21b86ee1fe8a5a05186266b18f8658f85e27d6839a31380821af8096581896706b8abe16a90326d146bf0e69cb616a903a4018f7a10680da1358195178dac63e1963e1bb87fa18985e22459e8a21b88d229688be05180ae4f695b272d9ce258186be01f8abe25992a22798c425f99e85259c14629688be58f9ce258180ae15c8a9a66a9d5a589896647f52a34a48be64a85ce302b81f60df9d32019841e0675cb706981ae58181f6702c37e74f5ac71bb87fa1898a5a0518ab2702908e42290964f790464478df637e9b463c28f0230f9f5a56c9ac672d85a9702c6ee2ac89167a289e21fe862621b8a5a051996e7028df637e9b463c28eee30f9f5a56c80ae15a9ce22f992925d88a99738cbea4a892aa5d895b972dc1a606b960607d86aa5295c0b1fe86ee2459e8a21b8626278996e2ac8a5a22f814625c911244393de411997223d88e630f8c4e2279f5a42180ae3ec9ac616a81ae5819f3e07d80660f183e617a85f247f87ba0775ac702b86ee1fe862617883920e79542642855610c83c60f985ea2fa92a247f879e5d88cb656c901a5d75973004801616a596f2ac8c423c08dee23d996344480120059d7d613c0ae07d9ea95d7c572639819e10f884a1af56e759196e5068c51e27981a210656e722f89167a38a867bc537b0b89b8521ec19e35b836232d8121073c56679741a34de88e9057c1ce057891a29691661fe839a581887a02581f64fe8ada56c8dae19081a22fa921e23188ae7d9808253e91fa13a96430f2879e5d755b759085e953ec14265c41a345987fa05781ce296960621e93fa56c86422b681f6025839a2f981a216a920e06991b6468c36208e41a3057916624681ce29696066aa9f66020887a2b68dae2f992221fe93fa56c8642025839a40e9036401906e06882e20d8834a46d91c61c887a22099346147850247f92a26139909068c15e459891a0738a5a5819aaa7d9808221e8ada36b8be648887fa4fe95b219081f6025839a08e81d204181a2106840631283ca4a89cf647f41a3135851e06897624a8487b45987fa05786ee19481ce49d891a29683fe0e6887a3e194fa4688bea02581f62b3996e0df88c66369d3208e95b21ae97ee52f91c2069929e47e85aa3b687b233d99f640b54fb58f9166) (ReplayFast.packedGroup 6 0x21b89426a0514b7a280e624695b260a8be609c98ea1bb941e4d092aa6c897c23af8ece4525b232f9851a14384f67d6990a4d791fd5f0cbe650793424aa87265f08c9a32d8e4e47a9b2244f57c35078d6e6068d063438f864ab91fe2c287ae5f08e5163acbe60398a5a19298ea7d6942272d91fe13d9cfa64b91c61ea812a73d883573ecebe3b6914b4528d7573dd07241b936a40d99720595cb72969f0a7cf8f865819c7f3c28f6d63ac64a2f98a5a146992e47198ea47f9f0a7c18f862d48b7e3c292ae691c7b262458eb14680720e6864a2f987aa04a98ea3e68f9e4da93de4c4907247b93a220d872630f8ebe73e92a964bcb820549f0674d91fe3398d064ab964b3b687ae20d964a39e427356c8a5a22f82e20c9831a0c0833258191b609c91c560ade8a039891a29688be2fa889660a9296192992e30f8c5a30794224959f5a27a8076259839a14696066f483020cc91c23e18ace7af592f60a92962fa8cfe0398a5a22f97ca35d9ac63af992e7d683e64cf8c3a4958a9627a80767c19d3647e812605484f605b91c24da830241c967964bc64a296839a01c851a64b8f867c2964247e592f14680720e6864a0398a5a0cc89f23db9bd25818c4e4ce925560acbea33f8a5a22f941e7a697ca35d80520f983f26b18ebe3d48f2274d9f5a47e861a1e78f864a78b52146833262457b3029948251e4f6f195832a3db54633d594624fa56a72d98f5e5078aca35d9de633f9d662fa54c724492762968f863d7838279b54636918d794bccd063cc8d71408cace7a745fb4cd967d165c4f665a87aa51842733e181f62b38b825a9815277282ce7c29ebe0b68272096823e17e880d006c00605791661fe801a56c902216545b320e907241b936a40d85b2004801e26050232f9918a4088ebe4bf8cba4a68efe3bc8ece3e186ee64b929d408cbe6245927640892f24bf86ee3d4941e3c8928a35b929e0cc89da2d58ce63408e7647e915a13d81324da967d4bccbe6408864a1fb8d6e30f94224bc50233268cc232e990a4a680e21c7850e40c902239347ef1928be62968ce63408cfa47e929e13d87ae39e91564c3903641991ee20d9e1a1c982e23e19b2a4a6459729689161fe8db22fa8cb246385963e1981a77392a67d9864a01d87ee5318f463cb92aa4ab872647b902e410930e5538df27848c3e3138abe35b9f5a5818ce634c83d60288e7a55a87a61a19221531c64a35e98e630f92f37d68df20e692f11fbcbea32c981a4a9864a3af8ef235e98e64aa8c3e2fd9f5a6ca98c60e6851a0b880da6f445972fa8cb21658ebe3c28d7a50786ed165c3322fa8cb229689161fe94c61bb941e35b8d7a33992763ce8f224aa92ae34c87262d58e76455930e40d906660a92220828dca0fa91ee185860e18487ee16554c70cc8a5a24592761928f6e581941a7d980762ac8df644791224da90964369183785898626588e600981693dbc06e73d44cb2ad9f69006c006057801a1328db324592762fa918e27489da7d99dce3e144cb2f9918a245927627489da7d98f86316948e3d78d7a2569c55006d16600187fa057801a3d784ca69e92fe2969bda256896263f82e20e085a32f9990a581918a4a5839e06b806e1959dbe3db8abe7d944cb0068f5e45980061fe8a5a2fa9afe32c995e46d9b5e6348d7a7d681b27d985a21bb8c3e0e6896616a960641094020e0954e4ab9b2a37c8ec24aa401b45980061fe815e00684ca2fa8cb263485a32fa86ee195865218996067d69d9648844cb24592763e18a5a2fa918e32c98d21bb84ca30f8d7a35b8ebe3cc8ce64ab8b5639d915e45590da44585a237d832a2ac96065069f65168de162ed9f662ab9181132cbea63486ee49d84ca35e8d6e3af8f323398df24ab910e2d582c5132d27631694227d99f5a01d8ab26d1839a447911242593de2ea9365006dc7e3e1801a459815e00189161fe8be636c97b229688c649d918a4a6832a0c7960646c81f67059f5a0ef839a01c94c658c990a1ce8506168903a4da9006407816e101845e04981320f1844201991fa34084c95ecca5a2f9918a72d832a7d69c16581401b2f99c7e36c800629691661fe801a1859cb67d6942270599aa6b2960601a80aa0e481ae5ec9f65738d41e3d5982d006d16605780061fe8be671f8db20069ce174fcf3279150e32ae90e1738dc7e2f9916600187fa057918a4a69ce2705960606b806e739990a69e8ebe3d586ee73dcaba6e1952237d5ce7038839e21e5ce3057918a45989161fe92767d683be0e68072531887a06c91b258c990a141873a26085a2663d3de3e65633330998d531c0da03780e246c94c6642401b2968be6245927621a8032006802600b918a3db9f665ec96067059f5a72d85aa40e936a260816a13b812e47e96324705cb718586521bb941e3d58dc238657b32968be62ad9dbe185864e18886567d6921e1bb942237697b13dbca5a231933a6f39a865818aae1bb86566e18f6e16a428f25a89620a35a5f1529a5d)))) (q (q (q (ReplayFast.packedGroup 6 0x2e098ba2aa82da1f68ddd114cd7e6a7423302a965900dc0e654280362488179006c01a001815e45987fa29685962fa845256c82321918642192861a5819f5a1bb922209ccada0288dca4f44233165918e08c95b213582727d69422150855a47f91ea038839e1c791ee40e90364da901e41b9032117882620e8c9a1eb849e3af8d664ab967e3418db22464273165918e08c95b213580721bc86ee44f853508cd5b229682e20c9831a09c83320c0960646d891a3e18232471513f0e68bea2968f9a3e793de4c485aa10681ae3139606496941a22c80a6520947114dd18e135913e03980e27a2990a2458db214d927659f813247f513f46380722968982059817a49d8db264b9e8a47180d604a8f867c291fd1bcd5b2190918e01c839a2fa8a5a135941e1bc913e46291b65149e8a24680e621e81ae5818ada51880d63e18f520da9e6d518c6420e684d63e68f9e4f7931247b84061c9871e4aa990a3ce8d7e14d8e2a47f868e0f29ac5514c64246380722fa84d62458db249d929647b903a4da962e59f990a04c96f94a5ccb21be87264aa8f3a514518b06c80de21e513f56c8a5a0b883260c682720cc960646d891a3e18ada64346f356c864246380720e6802600b85aa40e936a1bc817a60582e20c682723e191b671689191bccdb22489e89114c15e459800600687fa165918e29684d615b854a1589f5a47f845247a839a01c89421bc913e082960606b9ce616a886a40e903e40196fe106840630f83c646286ee372868265f518b01c89664969bc25238aae7278f8544fc15e463916601c867e44f8f5646246f31fe839a1649ac60f284063ff8ffa4f7904647b85ea1be870e1cd878e1ee923246d86f209691c544fc15e463916601c8a5a19f913e462c6ee4628aae520913a496518b0018a5a07d815e463916601c839a6b880a64968c4e44e841a2ac8ffe3e193de0e09c5216a513f50797b9250c616194864e18786ee5819222168d41e3d597b9165ca5a1358be646285962459276168941e25095b215b85623d59bda7d6990a60b8f860e6807203896060ca898206b864e294dd7e3e649435078596245927629688c62f989424528a5240e902e4da930e44f92564fb9a2e01080466099e9a30b8b523398cfa47e929e1eb8e89294d1ee1c78a52642889215696ca7d696060e681ae16a514b2968646190960605f9f5944fc07627484d644f45a32f9918a165891649d84d64a585a2495889227480761fb95b2192894229491ee40e936a44fd62e59f990a04c853647e4a531c887261c791b24a69a66642494329682e20c9831a0cc830258191b23e1823247047ef01d89d2135856e15285627d691fa642839a1948c4e04c80e259d45a32f992964628a5a2318c5a5b2960606b806e195894248797ca1fb95b2158990a739886a6f085a2523832a3e1494329688c631696ca581865601b81ae2f984d62508d0247e87ee56c856e7d6839a0f296ae10147ef2f98cfa4a78eda1fb494329688c631696ca581865601b81ae2f9894221a895a7399efe6428ebe158855a14d8f6e56c9f5a47e8f860c9839a3d1968e4d149432319bc224088a72a2804630e45972f98a5a7a2891a22580e633f859658181ae01b8a525f29ac618889424a5913e49588a664a8a8600f9d3544fc06e06b886e2599ce67d6855a642494329688c62f99a867a692560f9886e7d6839a21e45972468cfe29688c62f984d64ce925625097ca6b185964a59e9a3708ada5b983e60fc98722d48b662df9f5a47e95b23e1929e187879e0cc98c1165ca5a2468cfe2f989425f29ac601d9e8a27a81f603988c6135862616594c63e195b27c28b662b391fa74d8aaa1e781260548dce05b91c24a7936a0c08eda62a459701d9e8a27a80e62468a5a2318be61358ab244e9f5a15b85420f980a215695b247e9d5664283323c291c21c7859544ec39a3139a6e6d1494301d9e8a21b89ea039891a29684d630f94225078d5e7d692960e686526f4841a0b8900a79b909a44e8f85006c006057916600687fa2508f834628be64634943296891a7a280e645289422f98cfe225913e58194c6705933a27c9f5a495807221b8f8230f941e4a586522ac92f35f99b453e0cbe629697ca35d8d6e6b18ebe3d58f4a326861e4a5929a3138b0a37c91163e0513f2948d763af8f563d792963db8f85294cc5a508941e4959f5a2599295250d14a2469e8a2fa92f24ab89421bb8a523b58ec253192aa5819d66316942249689667d64a532469e8a2948c3e31694224969f5a27a886e01d86522598df2581911e531909644ecab223d4a532fa92f24ab80e629695ba4aa913a35b8d7a33989b626f8f5e3e189f23db8b0a58181f6294915e45490da5988e521cf871246d92320d99ece47183062d78bb1294ce7639e8b5e1e38a52471513b3268cb630191ea0e7873a393913e44e901e40d846a47b85061859aca7d649432468bea4bc92ae0398a5a50796a6634946256e8f86326925a4aa89f22c28eca) (ReplayFast.packedGroup 6 0x2c6cdba37092ad250d07241b936a40d97c205e49232ab8f820c992a2149806e296951e22c80aa4f3947a57a965a2f989c629289a67a28f860398f0e2ae817a1bb8f9e4da95be41c950e20d8dba1e992ad0efc81a2ab8a5a0ef8a9e3768dca2fa86ee1c3881f2ae9f6608c8f85206c326149806e06b822a76f8fc2008936a05e898227d87ef49d86df2459e890efca5a08283be1bb870e7d9951e1b7470f149806e2808c425f446df22c80aa72843bf0f78a5a0828326149806e06b94ee1a28e261848ebe1e3883641c906e4da90365f085aa05e839228082577079f65077c00629687fa077960619183be56c41df0018a5a1fe81f607786ee2b686de56c864218682567d69ac622f94ee09c8dca0f78bea26c8aa91b7c00629681de1bb8ada07d86161fe9ae201180a27d6861e6b18dca65f41df0018a5a07d86161fe864a194862656c9f5a6b180a20f799826b8401b00187fa29681de56c801a0ef96061b786ee19486267d69ac615b94221bc46df5079ce22508bea44f9f590efc61619386221959f5a6b186ee0828dca0f79611006d1660578f8200689222899f6601d8a2e3e1891649d89c61fe83be58181ae2ad832a53f45a376f96ae3f043bf4598006248891649d81de56c8a5a0068a2e3e18a267d9815e3e089c61fe81f60ef91ee40e902e410936a4c3954e45186de1bb941e73886b23d585a22b68bea3899ac655e9ae22a58dba4aa803e01192ae3b28b5639d8e5239f8ce633d8b121e387c247f91b611582d647146df01d8ab237e9b4630f9f5a0289c166b786aa7568be60ea91fe642813213897d90efd166248891649d81de56c8a5a0068a2e3e18a267d9815e3e0894a253895227187fa1be881a1bb83be2f986de0b8831e0c191b6471829609692321c3871264292aa158973a3039d910efc01a2488a267d991660018a2e3e187fa296891649d81de56c881a1bb8ab21be815e3e08076253895270591d60ef87ee44e849214199091b7cab21be80762fa881e642873a1c387364aa923246d8f4a39a836638b82964ab825a1b78ed6471885e13593ad207c07615884920ea9f5a6d18c4e44791124da90964f79c765a3481b5079ce21ac8f562b68bea38a957a30392aa1ce873e64291b60aec56258c41df459815e3e0801a2488a267d980760018a5a28b8f862459276253895224789c61fe833259d960609581de2ac86ee0ae9f5a0e6851a112990a2068be623185960ef91fa04c967e3e68f9e4f7931247b84061be83c61248d567a6481b507833224592762fa845216c87224a591b5114cebe3b98efe4ab84524aa444b1c7962e66391ed0aec1f60cc9276028918e05f97b64f4990a4ab8032143871e3b985b1095c642192861a7d686ee6b1914a09c8be9077d676581833201d8d365ee8fe640e905243591ee1be87221bf87261c7990a5be8f963e790264c0931260585aa00b88f62398986263898a6168bb62c68f0a207881a43090c63fc90123eb8fce429844a0958c5212b82ba10183ce07785ed605c3920e684921569f595f0c02200785a95bed1ee1c7990a0cc968e00796f95eed676581833201d936a42596ae5ee90d240d85aa007802e5a957bb0cc80764da962e64290965be80262399e0a261851a2ed9f5a3c2918e1bb56fb0cc981605a9f5a265918e2ed8f0a1bb56af425936a01d802200c96a705a898e239568f47b85aa1be83920088492135898159dc33201d81ae1918ab653fc22a5469dbe3f0898e531c0224da8169518c1ae2ad8229463c0a26b9513f15b8f561ab9aca3039a8d268c56e1aa9569248c01a271916600187fa0579e8a244927626889ae26989aa2858a0e248913e24492763e08a5a3e180e607d9f6621b918e01d9f5a5089f3e0289ea60199ac60f98bea47f93d21bb941a56c9ade1aa83aa5149ce6642545306981b253f91b5506c33213d879e05e8fa278653d32b69ae6566990a0699ce5463df6629681f603980724bc86ee5b98ada4638aaa56c8dca36e833214698166b192ae4da87a63b998a94bcc86e2ac8c4e4bc518f01c839a07d80e65b98ada1ac925a21b887a46281a646d836608f513f459815e00187fa00689c67a2891249d89aa2858a0e24889ae2688a5a44f95b24639f5a250865273886ed463d1660019e8a24492761fe801a26889ae05789c626a8a162838922296913e56c81f6185856e50880a270586f26b88be66b18ada18992a544fc6421869f5a61b9ac5248c91249d913e29686165818646193862219595b27d69ac61bb856e508892144fcd365818f8644f95b23e0832a7d9891221b8ab601f81ae49d8d36546822a76f889e3f08fca0e7839a4209096553990a7d690e623d85625088c5237d8ebe3bb9d6232f8cb64a6513f5819f660cb81ae244807e21b951a2ad889e08a9dbe4208fc23f2839a439909655388f63148f0a37d4db339f90ca2ec4c2f3b98e7d248cf5637297ca7a08be9168c67e16846f302883de1a18439165c8c60fc8c2d14dc86e23d449f)) (q (ReplayFast.packedGroup 6 0x30f8a061bb9f6637e846e65b445b02884d614984fe56c86aa76b958247f41730b4960600180a229681f6077801a4a8815e3e09166410954e11686ee05c852656c86aa77f9ae23e18aae3c08df505cd042553903a43e936a0288a5a05c927624689de20788da7d988b216d48db2968c4237e8df279e8ab23c192ae3e1940256c481f0288a5a07d88c60f98066049967e0b886827d98c4237e8df22ab8f0650395b11a0c0a216dd48254795e905cd02e4c3903a4da80a229681f624588be7cf9e8a27d80e605c8be60f991fa019868204989ba05b984601d9f6505cc9167a280e629688be40b904640e936a02881f62fa85a205c816e0b880767d99482596940e3e1833256c45a32969f3e47f88be02881f6049812a16d80664719ac60f18b8217a878e1e782da0d395b1116d03641b903a4da82d258180060288a5a07d81de00692a20578f824598ada1ad95325669ae20b881d256c836a0ce85263e18a063c3967e20d812611688be16d80666b183e61e891c5116d27605f812e47143bf29681f60e6852201c85aa40e9006101841a0f18c3e3118c4a1bb9f662b688b202995ea51c806626b89190b4c1de0018a5a00692a20578f8245987fa06b806e0ef95b21168bea23182d216886ee370881e7d6839a1488fe616a9e8a40e903e40b89164da90065bf930e49d841a54389de2608c4a2d48ff20379f6604b899a46c91c235598ae39d8ede3e1481f2fa8a5a37081ae0f986ae53b881e76f8aae78b8e25207c3920e7842e1549909168c2d22968bea231806e06b87123e185a247088da4309f5a2078fba4f797c23ed91fa4048ebe3b4929e2da8d1679450c301b81ae0e6852231190a75ae85a9236cdda3739ac64a781da1f088d9404c3e629688c62078fca5538df637c90c230f9f0e246481f2078a593edca5a2fa88c613f812a0598f963e7930e56f8682207c22a54390c27d547133c08f6d168ca5a2fa88c60d7978e47e84fe20785a25f085aa7d6839200c839e0f98fb66429ebe1548c1e1a0843245680aa4da97fe7d942d32968bea231806e06b82e20ca830e0bd8f8646c91c22db978e08091fa62986ee20791ee16a80323ed9ec64a687120b4922d3edcaae5239f662808c42667481f2968bea231820262986ee40b90424c3954e1a09ebe2ab948e37e8c427d946833768dce6b1929e1ef8cee3b48e79168c39a16a903a401840610683ca3119ac671c86ed116c06e06b8a5a4a88be616892ae20782e20ca830e0bd8f8646d91c65e3820247f8d2613f845a7d6839a16a903a401840610683c60f28c466b186ee1a08dca504445b2f98a5a5e391fe13f806e06b845a49d891a27781326e2990a038839e294ca5205b445b2f98a5a5e391fe33b82022db806e06b891605497aa74d9e8a7b39f6627180e6116886e739887a642839276c85521dc86ee1208ed22af8c423269991207cbe616892ae01b81ae29692a23ed891622f9e8a3f99f5a20786ee76c990a0e7851600d481f3b499ae2af881d3f9c06e06b839a148803716a803640f4fb72f985a24ab806e06b92a249d891a34889de33a8fb608a8fe664290127d6839a1488ff216a812e04c903a47191fe401852e10183c605350134309db21bb4fe701b81ae038839e14585aa66389813edc06e06b8fc23ed8fba4da930e4f797c216a816a260839a265812e04c84d67d68e8a47191fe1e3979d168cbe601b81ae4a88fe649d891a42989de16889964048ff21bb9f5a430822a76f94c63f050c32968abe2ae9f665348f853f9c06e29689167a289f603990c23f9832a0bd8f8647182022064fe72968b7e22f817a3e795be08a950e3f98dba3e18aba1bb50c313584fe14891fe7d687e634797953f9ca5a2df88be085950e0758dd66b181da471881b0548b79168cbe601b81ae29692a225c92e62778fe640486ee429881a3fc8f867d694d27d98abe1688229429ca5a0b8832a0bd8f864718b6e3cd978e1fa98d634a95f1404cbe62968dba3ca90120ca830e0bd8f8646d91c64fc8b2e509501301b81ae3fc9f5a1ab94ee3899db22ab990a0e79dbd3fcc39a14885aa663967d3f9c9de01b81ae296812604b898e47182022de98ba2e18f860b8951a7d988b220686ee4fb95e5206cf0243843bf3e0806e06b8a5a4a885260c9881a2ab83be7d6839a16a903a40f902e40d936a40196fe00d930e41b841a0859e8a7d08c3e3118c4a07589161bb9f6649d88b2277967e265812e26689222c68aaa3558be63f34d574708b864a749233b88e750efcf824a8881a2ab8326149806e06b8a5a0ef9ac62489f662808ab62af8f861bb94ee2509f423558f9a3e793de56f91ee08586fa1c8871e076990a3f98be62318dc27af91c13f9cbea4aa91b63038faf3328f3e5514d5701b832625081ae296967e05e80e65f09e8a40f902e24596fe4c39276085899626681d63eb87a63558fcf4aa92ae3039df1355cd562964faf29688363a28ebe2c68e163038d572f988c6628929d303cbea35f92a9) (ReplayFast.packedGroup 5 0x108823656c82a27d9948202982390a8c5225818a02312841a6f4900a3fe909a542904623d88ea05b8aae263823e49d889e1ac867e24590861bb9ac67a28fee4bc83360a882a617b4237148960608d80a67d98a02312841a6f4900a3ff900e0cc909a54293de55388f623a816e47b898e208889e37c908242f8ac1108c41e14882e20d9836a56c8f8608d8a060299f6e6f4441f46c8be646d42371488a5a07d82367d98a0231284225ac9bd108dc52229681f622c948208e82e208d91b24f3836a30f8f862819bd108dc2e25208a5a22c852207d8be6236947a46d8f86271833a3c39bd225091c620d8c3e31187b27288b1a1bb417345980061fe83be06c802e00780120698a5a0b4960607d81de00692a20578f82028817247b86fa08d95b21c9871e642845a7d988b2520951e16882420ea841d116c5262808422566823a1bb82e23108f062928179108ca5a2ab8ada2b386ee3e18c4267f423706c81a61aa823651483662f991b10efc00629682d258181f6077801a4a8815e3e091661fe83be7d680a205c91ee65c97c216a86fa0e480320e7990a11685b656c87221c9881e1ad86ee3c1841e30f951e1088df27d9911e280936a425816e23a81262268065107d2a21ad86ee3c18f8211680a229681f61078be623183e601981261689f662808c4205b8a4b51b8df1168d4824f3441f1a19ac61ad86ee3e092a211680a229681f62fa91b64aa8cca107843214a91fe1689f6622c94822428682236806626b8a49168cf062808c4237c911e443936a43e904605b92de1689275236c8b2596441f2fa8f060f180620f5841e47f84921e7811217a9e8a41689f6553941a37c8f86310965a7d9481f459800616d95b20578f8200692a20b496061fe81de0ef9f5a05c85aa0e4839e642845a5f080a229681f6569881e2b694ee54c959a10d82e207483e60f7833a0da91fe6b191c63e1812a73d9465207c0060578f8200692a207782d258191661fe83be7d6817265c97c216a839200c839e642845a16d95b202895a620791ee1c986fe1be8a5a07d86ee3c18df637c8aae30f8c42091824210d9f6607480620f983de72893ce241827e48c92aa3778c0230294c1207c0a229681f6447910e411881e10d83c60f983de47f9ac61e785e9207d0964da8c3e5479f6628088f605e8aae42e45b745980061fe81de0578f8200692a20b496060ef9f5a05c85aa0e7990a00c83920288a5a07d86aa77f85526b89aca3e1843e2ab9482))) (q (q (ReplayFast.packedGroup 4 0x6cb55472b99bf554dca2e6944aa32a38aa1546cace6784b1b2958b1953fc382552534331b9341081c2067bb54c70d7978d530ca167c254730dd9ec5514ca32582544b07c9ce94faca0e4fa47cf1a49e290b5c7ce0b548bb34488b9510c36e75254273229b69504cc7e61f53d32b99c214dbca4673352e702896994a5c5765c8522f0339af946cc1b6512514b2be944144fc3ea58550e32959275243cc9e2c297cd0cdc3d60cd48a352096ce08e48832bc81be56640bb20d93e617a403b520976a316890e001888202e803a29688a265d490f520976a029890a24388aa246887265d50c728b9bd9430dce254d987142ec65a0c48215404c0ae10a4ff35089dd13fbc0ae5704fbb31d91a13edd63e7324e270c5934d108caba18f842102dd4ee1ab85523898bea02d800602899a5389c6ae6669db25d34593164875a16649433c5985d208c696601481f3bb8bb916dccae4db445b1ad8f3a3608e29108ced637d43bf4458df50cdc52a10c42d324789190a9c8b221d80aa54789050a8c8b221d90e908dc15209682dd077c0765ff41731e98e7d057cd4e2629209006c01a45980061fe815e3e092a229681de0b4960607d83be0698012007802e00a81b205c9f5a) (ReplayFast.packedGroup 3 0x5e3cab267f541b18c94195d3c9fa7d8573b27d981117fc20a17f40ef0c780ed24bc9f224b53af27693ad5c8c57672956fb0cc9ad55aec0026c24e830c28e815accada67a56af1459abd5a6c06e5f4568f020994559dc06e68350ab02790a9593c9d25ab546301f946136bc00236b5633245979130dcc6230d56170e09c8d09bcbe609b5613245964d42bca0642b560318c9899243c9ee243445b3228459355ca563555487295960135acc2a35a40d701c80d541fc12e41f52eb01192e919ac9fa52143ef0fb8669582c63272655f321f9c95579c36670647773348775552c382)) (ReplayFast.packedGroup 1 0x5e7d6ce65d4fe71938fe54bcc0824bc513b1949139068cc4a068579722d9e8d5e4d7526b9509301d9091))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(6,55666820),(13,186439518448371513902239749),(14,63279769),(33,2510507408733730251278),(34,3027449434990085419537),(43,44376713),(44,52765321),(45,17137099166361),(46,1181764741907282414624),(47,52777609),(52,13766483845257),(53,4903334578806333957),(59,605359164982005951898120),(60,2510146874473474695688),(67,153044613206613797641821936243336),(82,4169151307780284049),(83,4294229547229462151),(87,233654064794477867293989083828741),(92,13449243301282359),(95,4493727621194265223),(99,3122448117249940616),(104,273581532021650753822410760),(115,4349400841417204366),(119,2510795392818067281925),(120,43903368215),(122,3302592033627383944),(126,4168903777134136473),(127,3429222240865304199),(129,8986814314269855),(135,309943947955240559853186068),(140,8072710120362631),(141,2051324270575843880071),(148,227656573171541487730825224),(149,3825538044389297736),(155,2300969179310881866372),(156,4493657249363079815),(163,8352805193856148),(168,4493657252324266631),(169,4132911885297472135),(174,8493547115595933),(176,1121335316842320918553223),(177,28398357109854),(180,105549),(181,7824218603207310),(205,4185509630510698631),(233,4620463863263232681),(239,28948111339576),(244,6803183414104726),(246,4187481331753374344),(248,4494218000024808584),(251,4168903983157829270),(256,13238136261861929),(258,5335924988247821317),(263,55654428),(264,13238067544747545),(265,4903334713829372433),(271,8773026003890824),(274,373667482003282459889669),(276,603142772700556051060408897),(277,4294230510780894350),(278,4566420321989907097),(280,1182539466801390307360),(283,193353),(289,4620673524776939216),(295,307566257637718285644002569358),(300,266342042349261684631411717),(304,4060854291663240861),(305,619883192135565818558499982),(306,309943947792864682663225349),(333,3027142627266008453125),(356,34006723763),(357,8777501104758407),(360,2143937068336582824068),(364,158647642816262169726543733253),(365,4602589859455027920),(376,3479394099985075408901),(380,9059459271609526),(381,293304223220663269207048),(382,6361900726448561157),(383,1064528587397213068791943),(385,8668643539643046),(410,6633563740333969968),(416,3880322315051152007),(431,4493516515103567510),(434,1968277998588065556620),(435,25683388075),(439,55680588),(441,33735662763),(443,65120376),(444,8175373655552647),(445,8776675665216169),(451,2183723078945874437),(452,2183724726602703365),(467,4113628233211388548),(472,4565394401122396300),(477,4620604460760400557),(478,4620604463847408285),(485,7587727005259696136),(499,8140877150376584),(500,4620675383698242753),(507,55614540),(510,55666740),(518,4601602354515356807),(519,3248883020773209686033),(520,4566241096884105876),(523,2953734268966408317472),(542,628199972070965121029),(544,4493091961064205448),(552,13834129845396),(553,2199350027756624220807),(555,8776811759899281),(558,8987988862017190),(563,2143973238765799445188),(566,8072712000180359),(568,5912387943877872645),(579,7516410003305302028),(584,13449172706966593),(587,1984576264924146413347336),(588,5912387943475190280),(592,4602590066017138875),(601,4262332668850693),(606,9023792378630801),(608,4902699262808430600),(615,7732053711886519310),(616,4349540547578901128),(620,8671329515314854),(655,7931354156730513),(656,8493272914797192),(658,18777628790840),(659,16522794078352),(660,193693073366058463913318408),(676,4349401877995950788),(678,15421648712265),(680,4493657251782930056),(710,33485074046),(734,8987502710697102),(746,10841535777359877),(747,3248937204707034675737),(750,3248937204706226487313),(751,4566455715207946940),(758,8494925409780369),(767,1211226879289659453976784),(771,17144093452412),(776,193321),(779,13449170555273790),(781,2300788471342349505160),(790,63296201),(804,17074703667368),(805,8388202043350111),(848,6633810031208864304),(853,15698027674654),(858,4620569486311645356),(860,9023792652591280),(875,2300518218941633733255),(876,1182882868684207979552),(905,2584294667051690364933),(918,605617780109430601316364),(928,1182883326286666695199),(929,605636262951637265440800),(931,4349859895051377297),(936,406760508836118089881805393925),(939,4168940545011700359),(985,209703),(986,7514399192344694789),(987,2310106991145787909),(988,5424728965244784645),(989,892679110646703673751900165),(990,4620674625494425264),(991,4349610091685945991),(992,55648272),(993,58828896),(994,168757),(995,28398357101630),(996,209679),(1000,164625),(1001,3754219735416639623),(1003,2338007311306917501597),(1004,8776398502464708),(1005,4259470759970546316),(1006,4349860169929282193),(1007,66017002041754882911417798758405),(1009,191331843791449937429925893),(1011,2300807084908938853500),(1012,213789),(1014,219933),(1015,211743),(1016,10841535777351685),(1017,1043630016443340562949),(1018,219935),(1019,16586134342801),(1020,9023792378370729),(1021,5354150905308269582),(1024,128958913493567009574462164997),(1025,217897),(1028,6486041818646673),(1029,189229),(1030,3753797588986698887),(1031,217901),(1032,4349401327026389145),(1033,211759),(1034,217903),(1036,2768959456728229091333),(1037,215861),(1041,211767),(1043,26327895797286),(1048,4620674418398297271),(1054,6795936312535834656),(1055,7768082714927316497),(1056,199495),(1060,251872877917123065571187717),(1061,217929),(1062,219977),(1063,266342042349261684635083269),(1064,310019635234829234078769164),(1065,960241366225195640840),(1066,4620179566617502343),(1067,3921972408545689477640),(1068,266408322059974804597120008),(1069,4566420324141609144),(1070,2583716550777935243272),(1072,8777846048522905),(1073,8777501107395265),(1074,196449),(1078,220001),(1079,6362184405965375496),(1080,56466510),(1082,8774747891520135),(1086,217969),(1087,572367325616412409471493),(1089,221041),(1090,273709257601911474283089925),(1093,215929),(1094,2355839766677815894663),(1097,5785863011247073292),(1098,261563174012450556599078917),(1099,196477),(1100,28673234483260),(1101,4620463863263761080),(1102,1117615855636010242053),(1103,8668643000660615),(1105,221053),(1106,8776393255365777),(1107,193335),(1112,59836420),(1113,55642116),(1114,17138179449479),(1117,116870),(1118,117894),(1120,58592646459367237372875918891867705349),(1122,628199972072174391301),(1123,8777493308060295),(1128,4349860170331935377),(1132,7577927192752776),(1138,2300787766485335487111),(1147,21173666605573),(1154,3027304756783336673797),(1155,5550725580519913989),(1163,8071059772625561),(1181,55680078),(1182,4601248307342027918),(1183,105550),(1189,8918233483915921),(1192,63023216),(1206,3396510735563400961577),(1207,3396510735563400970799),(1208,6633810030940429872),(1209,7612422760247943),(1210,4294229547231023751),(1211,4294229547231038606),(1212,1117778233165827035653),(1213,128980669436206073084073224197),(1214,4565958796604950668),(1215,9023792384680112),(1216,215881),(1217,2300969285757619769991),(1218,181017),(1219,211839),(1220,215849),(1221,152337),(1222,144145),(1223,168721),(1224,251835034368034866154707976),(1225,4566137748039245984),(1226,7570555448443559968),(1227,2953662211372099850781),(1228,6345578553125412384),(1229,181009),(1230,7578960679481991),(1231,4186672642835698311),(1232,8918789694791856),(1233,600601984681922019336),(1234,309976736573612243859554312),(1235,2584131409915930742789),(1236,4566244402815664821),(1237,612870949239060164852687029),(1238,195393),(1239,2227020072878889327273),(1240,8495682528829097),(1241,3027449436159122638856),(1242,217873),(1243,8495682533294737),(1244,4602589858649448653),(1245,221025),(1246,2585448751842820624389),(1247,4566455715877716661),(1248,193345),(1249,4187481331619418760),(1250,213092582331489901412880389),(1251,6795093470842489864),(1252,193749695430679195779338245),(1253,213805),(1254,5354784431777275936),(1255,7330465535301767),(1256,2732301528775636558341),(1257,4349612295553622663),(1258,8600477314159252),(1259,605359164944826568024584),(1260,8777843896320693),(1261,4060747224021543052),(1262,960818673119203171333),(1263,4620462417601970321),(1264,8777844433971881),(1265,4060744470139839112),(1266,4438239733019389063),(1267,2143937209830399873156),(1268,8494924197888665),(1269,4494256558106046645),(1270,7930734600069767),(1271,213813),(1272,5572683927642195976),(1273,164663),(1274,8777498955190980),(1275,65385161),(1276,65389273),(1277,4060745570860738695),(1278,8775709281821319),(1279,4132804473931518612),(1280,8987505675567769),(1281,1323158599315313402324997),(1282,2134353126854565892228),(1283,3897912296967842951),(1284,8777157233961641),(1285,4349646102709226632),(1286,572302454957452812359688),(1287,65397481),(1288,63296169),(1289,8777846043804329),(1290,9022690047638161),(1291,620167079313986159352567965),(1292,310019653681432569763618824),(1293,622565819765644460178358430),(1294,8775570234094216),(1295,196465),(1296,7296451142296200),(1297,7577305897838728),(1298,8668436840657543),(1299,7295281163212936),(1300,7930594876269191),(1301,59093657),(1302,3699754325678297223),(1303,4620604808115874461),(1304,2584294139289332101637),(1305,2953518096183488962591),(1306,8494925408731808),(1307,193297),(1308,8917137873797789),(1309,4403583745124555412),(1310,8072092585397384),(1311,310019635234405368446863368),(1312,56988313),(1313,7825733243952655),(1314,4566416675554281620),(1315,59093705),(1316,4602590065341858485),(1317,21251529953336),(1318,193377),(1319,2143955224367289965257),(1320,3248918768095252725791),(1321,3483263371045839495),(1322,4602586554465086128),(1323,4060852776465673352),(1324,2953662211371562982943),(1325,4168621816949575815),(1326,4602340263054888086),(1327,3573301691048857735),(1328,8494924466839175),(1329,7931284357463687),(1330,65393353),(1331,7642615246076551200),(1332,7931285974897287),(1333,4620181216832082577),(1334,6651823328055042080),(1335,6651821124459978784),(1336,310019653681150062246256672),(1337,4493655736595073160),(1338,6777678308455776824),(1339,65393321),(1340,8177645567445128),(1341,58041038),(1342,4168304607443095687),(1343,8987506349277849),(1344,13288273963699),(1345,4402316488985626772),(1346,219921),(1347,678162212607636490122700808),(1348,159505),(1349,189201),(1350,4060816765580812935),(1351,61182633),(1352,193305),(1353,4565150378528942220),(1354,6795939617525768240),(1355,4620181701089645201),(1356,4493161503966702728),(1357,4349613120185246343),(1358,8177645567446161),(1359,4060536116175248520),(1360,8174822958899847),(1361,4060748044493464199),(1362,4493657940863058585),(1363,221049),(1364,4349644863744053383),(1365,9023791706758825),(1366,7224912419036296),(1367,4638196305494383790),(1368,158509),(1369,6803249705549373),(1370,8069889258769544),(1371,4922438867818143776),(1372,4493975083393052326),(1373,4566419705262616760),(1374,4566419705260245688),(1375,4438345286137236630),(1376,8140258002946184),(1377,5570957213891059744),(1378,4566418878880909460),(1379,9022690181855889),(1380,5912387943743653896),(1381,4349644726305638536),(1382,4493196687398480008),(1383,4349224923861965469),(1384,4403127725499426957),(1385,3320818502055563399),(1386,2180163178006006815396),(1387,4348766490179476616),(1388,55672896),(1389,20418020797990),(1390,4566138230281437872),(1391,215833),(1392,8492100783514248),(1393,4494186187616776375),(1394,3843870132097330312),(1395,605580814421298489084936),(1396,4349789042046483084),(1397,4259152931314555537),(1398,2069500480225720740496),(1399,4620462900788691637),(1400,1140234205256262271181448),(1401,3970676056783141529),(1402,4186955080825932936),(1403,4186143705929158791),(1404,4493693399844625609),(1405,3754220972371157639),(1406,251872877917545826586208264),(1407,4186567086757192327),(1408,2292092388096368672),(1409,55652376),(1410,10915898978496038),(1411,7514295018053450245),(1412,2226893408928106099335),(1413,2079103037268931453575),(1414,6795939617794203696),(1415,4602448915002657958),(1416,4602449327315583657),(1417,4060570130034528391),(1418,4493760464674955912),(1419,2510182621587609751557),(1420,2143991112014368149636),(1421,7506937153662088),(1422,523259017857143454746349700),(1423,59089553),(1424,600529927157410187272),(1425,54891153),(1426,1173551865655428406816),(1427,3921521167319005405701),(1428,251872877917615645572470792),(1429,21388968906808),(1430,15767011953800),(1431,29154269777976),(1432,213885),(1433,195345),(1434,195441),(1435,6867997211563696176),(1436,3896715202742259847),(1437,416307293164800851321349),(1438,2953789156585925263391),(1439,4902734447180520453),(1440,4620603155493788320),(1441,196369),(1442,4349401671834895008),(1443,2007966573751778001572357),(1444,1140206227767274890401927),(1445,8952527290924599),(1446,572367018843873103585797),(1447,4493197650411458695),(1448,8036764027732497),(1449,406702404839021054533749184520),(1450,29635306115128),(1451,534477406657416930533896),(1452,1177948393508341215989380),(1453,1021952509380669587132551),(1454,2079139277172182950535),(1455,600784769260250845954079),(1456,196473),(1457,4921737038223673356),(1458,4186813862301240473),(1459,52769417),(1460,9024618900846701),(1461,5352248884537600008),(1462,6867993906573762592),(1463,605617780108397524312096),(1464,7570555448711995424),(1465,8776812702020231),(1466,22625919488088),(1467,2510795639039956099592),(1468,3396492721164891488816),(1469,9022690721636000),(1470,534523740078238725314568),(1471,219929),(1472,2584131728224009331208),(1473,4168902330659704967),(1474,4438345286134873735),(1475,4438239733019393671),(1476,8106995056128529),(1477,8494305991037576),(1478,7330465536877191),(1479,4295357650462916238),(1480,8988607475712657),(1481,3754184618019197063),(1482,213149250945457119538976776),(1483,63292113),(1484,19318509170198),(1485,213149250945457119270541320),(1486,2008188386131820746383880),(1487,3735783190477215880),(1488,8952664478249569),(1489,3699155641596973188),(1490,195425),(1491,534523775578238164936712),(1492,44380809),(1493,21251529945144),(1494,24275188497470),(1495,4349860170331938477),(1496,63283857),(1497,3248936218924258967581),(1498,63283913),(1499,3321028506625319560),(1500,2953789297323547054624),(1501,2226965220234763772551),(1502,27433209479),(1503,2953789297324353149472),(1504,8987711428197934),(1505,2768094554149809833996),(1506,25915578936870),(1507,572367325335490820075528),(1508,17143541617305),(1509,2134605610321805910663),(1510,309943929508495936385718280),(1511,16589902156441),(1512,3321028644601932936),(1513,4348800025284123784),(1514,8389370275249799),(1515,309863399778023371161476101),(1516,8071541889249927),(1519,4132767981332671108),(1521,4620462901056860313),(1522,8389854536494727),(1525,4295076656659139726),(1527,4349645482219877009),(1528,8176061522465446),(1529,6795093470842488840),(1530,9023792653376176),(1531,8987505673727641),(1532,4259576587962378921),(1533,273709174321310811137778181),(1534,4602449465562217662),(1536,8495195175080584),(1538,2953787186054929863200),(1539,4602449121698209967),(1542,8777501778485424),(1543,22076164716604),(1544,261563174012451382844725256),(1545,4493728103584836743),(1548,4294123994113188487),(1549,25954184875),(1550,3396511228766306983441),(1551,16586135392904),(1552,4620462418813862041),(1553,8670640167268999),(1554,195357),(1555,4349648579841580717),(1556,4602342466242818710),(1557,4602342466243628182),(1560,7930596486883473),(1561,4620463864471720632),(1562,9024343482942136),(1564,8777846044590745),(1565,347281282952907588088730226693),(1566,4349542133370555588),(1568,8777500831345325),(1569,4259468556644735628),(1570,7330465535299085),(1571,8492721272868004),(1572,1182882761134194057248),(1573,1173551302706282389536),(1575,25924455939134),(1576,8989156287810710),(1580,2051071011540999941262),(1581,8495338125886121),(1583,7613111564841622),(1585,8918237785196684),(1586,251778208775648232380305413),(1587,4601602905355153046),(1589,9022690990070944),(1590,2079157397119243194503),(1591,8316799010820748),(1592,4619617374465786527),(1593,9023792378634409),(1595,3969547953016219788),(1596,2300751737688182573204),(1597,6362745703288293384),(1598,4620180943027911321),(1599,9022690721374368),(1600,4564868903552231564),(1601,9024205374464176),(1602,55662636),(1603,4494080153461538973),(1604,3970393754484947604),(1605,8178265117528712),(1606,3898687316436267656),(1607,4620673524239801504),(1608,4493657252324258439),(1609,4922438867549708320),(1612,3897595499239248007),(1613,1097584592992493517213831),(1614,4638478331704618166),(1615,4493725900258225287),(1616,251872877917545828737894408),(1618,2510201058404745880072),(1619,5065465337259008032),(1620,4494081048963023505),(1621,6204085402407017),(1622,3396511158397562821168),(1623,8495200686408361),(1624,25914772820485),(1625,2621097097838388844549),(1626,2510507408734537130508),(1628,21173128925701),(1630,7732687238355525664),(1631,4438345286138547350),(1633,61258850426908589385990957691708677680),(1634,2253986183028872921748),(1635,158481),(1636,310019653754053664451102728),(1637,156176519123906706531141443195015),(1638,4187410963008672392),(1639,1117904615636531703816),(1640,8777500835807897),(1642,4349504745671823495),(1643,1182774463014394669064),(1644,3880180404227222664),(1645,7578477352006279),(1646,6777678927870591513),(1647,4257778537476471441),(1648,4133228544646259335),(1649,2584131411496747149320),(1650,8494924599495876),(1651,4620604463851330205),(1652,4494080910584535697),(1653,4132911747320861337),(1654,3847535643688858292229),(1655,3897490084502776968),(1657,4620463864874363545),(1659,7790548486533767),(1660,2337916957216623129265),(1661,28398357109822),(1662,13273321445032503),(1664,4348694471767302791),(1665,4493162328601473686),(1666,4602589855011132049),(1668,8777844838990505),(1669,4349401326757945991),(1670,8493547111391879),(1671,2510200002392543730693),(1672,4168304195125448839),(1673,4494256075185929863),(1674,4349505364818207367),(1676,3752600013590564999),(1677,8989433317399241),(1678,4494186189630304439),(1679,2584131410534808692741),(1680,2300969248921015624327),(1681,1182882761133386645535),(1682,1097695201646184249233540),(1683,2953662211371562717727),(1685,4349400845722409629),(1686,3754219804140053127),(1687,4602449121154269871),(1688,4060818625840102041),(1690,1154216169885311169540228),(1691,6795091267515861000),(1692,605580814421298489083912),(1693,4493516859911537297),(1694,4620181354271048365),(1695,1182775346206787792944),(1697,8776810819325124),(1698,8495334901752455),(1699,9024343214501560),(1700,4620604463851340445),(1701,7226082665505415),(1702,4494080911524070033),(1704,4349542064248398471),(1705,2375008709441295846550),(1706,4132876013181149831),(1707,4493657940856498857),(1708,4620181697863176869),(1709,1154438325032059789201540),(1710,4494257383142412953),(1712,4566138230278285993),(1713,55667766),(1714,8175442375035015),(1715,4132876013185344135),(1716,8174891678371385),(1718,4565958796201511052),(1719,4349646100694643335),(1720,1021989998436883453513860),(1722,4493759639100404360),(1723,8918788076831413),(1724,4259467731339131537),(1725,4403691774964488873),(1727,8494924466324125),(1728,17140059284103),(1729,7930597162164871),(1731,9023792378643113),(1732,4620181216832084649),(1733,4620463863401656504),(1734,9024343482151096),(1735,8776675665740471),(1737,4349648576611439239),(1738,8918237787822752),(1740,1211226572480420723126432),(1741,4566420530835863740),(1742,302803905365864600466120716),(1743,4602166544521076896),(1744,4620674418398293679),(1745,13237650792411177),(1746,2731993593983422173189),(1747,8777708608008376),(1748,8777708609847992),(1749,4185826496018461319),(1750,7660102774241140784),(1751,9023792383103664),(1752,4493763770201506485),(1753,4185791655243223175),(1755,2300969285894790283945),(1756,4349505365220855943),(1757,4114085837281774212),(1758,1097695436115389605023876),(1759,2510200002667421636616),(1760,24275186921528),(1761,2584727012410162155525),(1762,8071334650532509),(1763,4620462900788701880),(1764,7732687238625009696),(1765,1182883432735287320624),(1766,1173407187517400965152),(1767,4060745570861789831),(1768,4060994889015702156),(1769,3898617015202820744),(1770,7931145705829000),(1771,622528142507540027656462510),(1772,7612490269927559),(1773,8775571843920519),(1774,4403127725499431577),(1775,8776674052487833),(1776,8177645701662855),(1777,4186848564696134279),(1778,2115996489957101613703),(1779,8494304647809159),(1780,251834877173442669734795272),(1781,128939457112874880420113551365),(1783,4403268670219971229),(1784,4620604463851334301),(1785,8494305722602119),(1786,4620604807448734396),(1787,4620604461699922093),(1788,4258906640709925521),(1790,3897596598750875783),(1791,4402316764400404628),(1792,8598273987531412),(1793,8597655509870653),(1794,4060814838884016776),(1795,2731993593776725565960),(1796,3026854114932890537989),(1797,8495127662506631),(1799,7084725899970695),(1801,302803905365442180629412364),(1802,4186354811355074695),(1803,4494186808099565751),(1804,3898617018020342920),(1805,4620675175520759977),(1806,9023792646292137),(1807,154951040862242964104229932061332),(1808,4132804817528904345),(1809,2116140992449220513927),(1810,4060852776599890055),(1811,28673234491452),(1813,4187271808894208135),(1815,8668642999090823),(1816,4187480712202756740),(1817,8776808797643396),(1818,3843551822673154183),(1819,1968277681585118323335),(1820,8776808801320583),(1822,4601812496397716622),(1823,2183159577626026501),(1824,4168834441455936135),(1825,8777500833710737),(1826,8776399174599313),(1828,9024343214239928),(1834,4620674419608091831),(1835,4620604805972863696),(1836,9022689779225248),(1838,8918787544948896),(1839,7330398023784583),(1840,4060568959923064967),(1841,2953789297323547836445),(1842,4259470759971363468),(1844,2953662774322321702937),(1845,4132100441815453831),(1846,3396510735565414506032),(1847,4259468212375474828),(1849,628199972689441722373),(1851,4348800435586404487),(1852,3026980497679691581448),(1855,25914772834324),(1856,4566420324947708624),(1857,3396511158398368112685),(1858,6795938516130897952),(1859,4258906640709921420),(1860,4565962308417841828),(1861,3248936219200211419673),(1862,17143962124984),(1863,5769012244070552089),(1864,2272956295806707905174),(1865,3396510735565146069552),(1866,4186849046135671432),(1867,3754218633757528199),(1868,4060816969590973064),(1869,4295252578519555207),(1870,4602060303134198926),(1871,4602555019082710209),(1872,7514118545365026828),(1873,4620603913156002485),(1875,4602590410012981435),(1876,2356453594885772882567),(1877,3735958425950294151),(1878,4349539929909694599),(1879,3248919049570229460512),(1880,9023792384941744),(1881,4566138230281175728),(1882,3248937204707032580125),(1883,4403444592080403092),(1884,3396456974465089183792),(1885,2510200917668466270732),(1886,2953789297323547834897),(1888,13012456269485),(1889,4132911335003476616),(1890,4620603913155996317),(1891,33735654555),(1892,4566244057063717050),(1894,33739341495),(1895,8776879404583048),(1896,4493761289711339655),(1897,2510759612444108136968),(1898,4187413166335300231),(1900,8776671359750791),(1901,3248937275074971475488),(1902,4312738037564510343),(1903,812667412809674663944),(1904,4005892516298166919),(1905,3248918204525750026784),(1907,8495200686412423),(1909,2079157326963103841949),(1910,2300968580350310175364),(1911,4349542064248410759),(1912,24275187972156),(1913,1211254170433383731140801),(1914,3844151610026830984),(1915,4602448294375680681),(1916,4602590410016141527),(1917,8918788080763561),(1918,2510200636191338141704),(1919,7931284355887751),(1920,4620603431578862261),(1921,8918788080501417),(1923,4132946929944455849),(1924,13238067542393400),(1925,3248937063969544245792),(1927,3880390892788977799),(1928,2199330674010136842375),(1929,17488097930391),(1932,4919904421973346312),(1933,4403444866958307988),(1934,8987915033850503),(1935,4619617374197351069),(1936,25683388059),(1938,4620178739703405216),(1939,3897596462119596694),(1941,4439473389370707094),(1942,4494080153058885777),(1943,4060570131916726926),(1944,8776673246152840),(1945,4620675176461872830),(1946,4620462417870928529),(1948,1996074709448892158084),(1949,581410090954703298419564686),(1950,3396493003261564984880),(1951,3573301278732000391),(1954,55679052),(1956,3027142627196751335953),(1957,4295567721736519303),(1958,4494081048830643366),(1959,4349401396823294624),(1960,30926524456),(1961,3880074783596548231),(1963,4602447400886176918),(1964,9022690048160401),(1965,33738812595),(1966,1197013482271932817697971),(1967,4439473389368327815),(1968,8776396476591252),(1970,4403832721832503981),(1972,4602343567901938342),(1974,6348712093217759264),(1975,4403583126245823124),(1976,4566419705262600345),(1977,4004801387641250446),(1978,4114085629914325636),(1981,4186954599251915399),(1982,2365785690554637319343),(1984,2310107473129794068),(1985,4349295774048018055),(1988,6978554304209543),(1989,4602449465966702776),(1990,22624975499320),(1991,2731994192667906165777),(1992,2731994192667771948049),(1993,4348801673612041351),(1995,4132100510400728200),(1996,3735782984318785671),(1997,3483476885552578713),(1998,3880390893191630983),(1999,7578888463266439),(2000,2953734831915555643424),(2001,4439119754776367751),(2002,8670640305151623),(2003,3483476542626286742),(2006,55660584),(2007,19327384604760),(2009,55677000)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s36777,get4 s36777 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s36777 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3048c0a69a5fdb2af886e27a88f563fc3b20ae50633328c152dfcd062df8f324184b33040939d066c19a63f8b3207281221e08482779c5da1b98e61446c356446552f15b86926b251a3550952e55791a174eccb63fc4bc72858b6622f891650880022f9809a15c81463de819e0659ea60dc812237783aa32d8ff210c8bc60168aa96d7cd0674e55d302796592a4c1065744a3b3d78ac628e9b5e56e8c022a49de57f5d68639d5fd31cb8e4d7f3cb5633a8e757cacf0a7ca5fcb3759ac56e0db824cc5f03310864a7c05fc736e8f2a6c65fc33c88d317efdd9a2155fbb3e89f415fbdac63b697ed7ebcabe7eb5fb76b197ef5fb92ad4e3cabe31089ce4e399b97ecc51a3bc873260797fd731cefa0c49cc5736d3367365faf7c6808903ac0ea5f05fab312851e3535fa742588e57e8d2d23658a81059c31a0594d733428d71023c522280808e05b535b4d68e4d059c72a03a81654c2d30a2ee400300091757e7cb0a32a8e497e6cb663af92aa7798ec626a92ae2c687d17e5cf967e4d04617b5f8f135850e6068cb66425aaf2f99242198864618b9ea260d87fa6ab9ac57e2c6766b15f872c29eee5d29d15791d2ae79192a93f3cbe63b88efa3f3566f2f78bd23af8f3e2c1966e4aa4faf1e28fad7e0cf565078d8e5778a8a71d5d733279d717dfc3762195ea32f995b21969ea17d5cbee7d55f7b4fc8f5a53b8e297ddc7561664a1b2d993f22868f5a0e18bdd7dcc76e2d35f6f2cc9d897dac73244cd1323e65f6332d9d617d5cb4639c50631f79061408c3824084bff5078dba3418f222ff55675598df1761cad676148233668821652c31a65257670c8976560dcbe64a946cf60d86cd7d4cb3e2a05a933658cae3d29a917cacaba37d5f173268b066085f0b507995178bcb5e3e356df1cb96dd3c6cb72282948e3c6595b2c29f0a78b566b2c2995a59a9eed59bdeee327966d7c3d2d27b192d57c2d74a7bb54df5378d515f4cd8a2958be61be87321ca92d247d8b225f45eff1978df17becca669f5ef33f29376782492f2ae892e37d5eef3278e497b5c9b635c5a932cf9a917b3cd8a2bc8a81656c9ee3bd99597b1cb723c65eab26f8d713decf2e3de4f1b2c88f1a2f35e8f2dd83897a1c6763795e833cf9cad79bc3265ca59535d89951794cf0231185225ce5e4f3c086661488dfe24bd11624b5e4734185b578bcef62ee5e2b1dc87e2786cf2a2175e0b0c59765774d41e6b541670598839772c52624b4a0f2838c5a24056db2f98c9a3318cce4b491f61cb8e4e14496d976bcbe64b35d972f9924a19891ad75fc46e6d1549f316949d6f8c9de6f85c1b3d49c19643c36a6435b8f01c9b8d661c07a197851a0c99a3e6618fc15c5cac602c971575ec386157886575dc5d6172876e3695d4b1d983a2172585f360985d578ca320e195e173ec6421065cdb27597ce2ec910273657af04b87a25eb4b872e18f227be54470d881b65115cf744090da5429ceb2ed899659f5ce336985dd5dfc50e5df41ef07b9e4d737cd9254153e34f885a9733cdb67c55c973669c9544dd4ca44d5cb74dd9bda2395ca70db8865728c5d6173876a0725c9f2619e152b4d4ca2b48e21726ccb231c8c15725c76e174421f2ed90d256f8226004821d723c32a76f5c773d5941e38653533679351716c76e17345fb3b789d60ca813213f85fa76d549f5da949d714c9922ed5c3f2658bb5321c8725da8aea32188f96c5db1661a5c370da8b4d5f3d0da54297ce2ec5c230378269706d41e37098696fdc516038839e4e45be313f813205d5bdb2618bb5168c98a35340cf033951e1685b8f0e5962e4c5d3164e85b6b1e780b96cbcd9e2085b130309b116c8cf2670d5b1314f84396c2caf26e35afb291987d6b9caea5328e296b5cdbe3c88e196afc38272c40c752080c56a7d6fe3895a532ca8f4e6945a830e5850a1065a5328c9a51699cd1630e5a530e198fd526d49a4cc5a2f04183620a75a0f661911d67fc10a15599eb3339cdd121ca2212159e3330855a3228a2e3d48d79675ca2e6c459a728c8cc21598f524bf560f5838ffd562cb3656259971df829d661d36a401898200893a1660c78239c59770cb84c965bc0de0c68981651c3124d3569b274969964bca223ec592b2c78a3261f50f30e590f643c93124e5841a003846963ecbe628a95f1031c87228a80c563bd09a23a58eb2b38a460df9b3d634c00a00150df2ed802e43758c351598f962ecd9e6f858af2cf87860a640c703188fd62ac8722bb8a81629cafe2a0589b316887e305587f0df94562f848cf2f9887e233429b070829961bcaee675585f3cf8e29616c1c263b582f0dc8191128c83635284a2119582b3c98de5605cdaa2a058134fc8b1e2a058070de82494c9cb2a4c957ff3bc9d79059cfa2059545f3ce945d5f6cb2272e4e5b3278efa39657d33cf8cca39c57cf26581755f0c50675d517b53b86ae10b517745d8be645e57bb275998519ec67a665445329584515edc69270f56931569691) (ReplayFast.packedGroup 6 0x2958be6000801a47682f24a99c364908f820cc851a31b891649a80d64da907235c949a7d9976a4fba01a2ff92227fd92ad526ca562f991da0bc92a631b80020069c364908f821468332245926a035936a41c8d724a596063e7931256f917622f807223480d22ad970268f81d600a84060f18066787815226b89be47f91c636b87aa4aa92f33bf88354a5c002295801a3638be62b686a61148e2220d8b1a37287a64884d732958be649080020068d8e47686167a8862a23cd1a66b18ada57142f32958be645d8d723e092f249d891a6a8925a0208c4e2ac89ca0bc92421978f0a53a978e447912200c900642590da10688f214089866429e160b89a590bccbe62958d723e091764bc891a6a8925a2ac8c4e02092765d89a1a46d82f2581866638995226d142f3000801a2f99f264a5813e4aa91c63bb8b120bc949a37b52f32958d723e097622f9917624588be051926a6d792ae3b592f2490865e44f9f66316803a54e96062a19f2a7c19d3644391fe339930e1eb8e794bcca562f98d723e0976245d88be0519b5e4ab8ed6245926a7c9960601e86662ae8df644896fe389841e0db95ae02c925a44fc9e24bc4d732958be65d0927624689da44f9f66316979e5da96061998aba35c92421468f0a7ca9d677f9912135cc32a2ae866632c89da01c80020068be635c8df63af8eee35e92aa1358562366990a1de80e246d98ff06a973535cc32a2ae89da2f9911e448936a436842675791fe4ab854a35c513f295974249d8be644f92425e8cf0a0cc9bd944fca565d0891a49d8be65e8866618e91a644f9ac55e8cab231389da01c80020069b46447936a40190964d99e920098032263841a05a85060c7990a63f841d44fc002295801a1a58ab231397422468cb249d89da01c8be645d97a26f68ebe3bb8ed64aa92ae1db8d9a2508dd61f7877a48c913e52a885a46d91fe135834e0379652471825326187b60945bdb2ac8c4e2768dee447912242590da6f69e915e8c002295801a1a581f62f982e20c1831e471841e07b87da5e88a86770574301c8a562f9891649a80e627c97427d98c5a5da803a58186662ae832a791892e37d851a759a015791cbe63bb8ed67915d672f9891649a89f244791224da90da05e881e1359d664aa57432958be6245926a3138ab221b92f223d863a19790966b1a0164478b7e5d08ded806c002295801a3638dca19d8ad1805ca5656c60132958f857b8d4ee1ad9ee1803c56a73558331519831802c3d66c44f733dc9031801c79e18b8835800c0860ca9c3d602cd4a50f8e7957ed0722d3c7a6602428b27e832e57e41d32d3828a07488597fed36a65b5f730f7868a55a5ebb3d686b20e09b31716d4ca76a5b334fc9b3136ecdba3c48e196b8c3aa1559ac9446c6ae53b800207d8ada5d495326b89e9e21395dd34ac20244643eb37287de79986120fa8d291afc8be08286bd55dcb6622f81f67fe8aa954cc1f654c50630ea9061428c69a5778bfa63c4d7f32790a1074c00235f947255d81d22fe8bee7ae9c590a2c28a7dc81d17ffcee220d4b4701b97991b9cb460749ada1e086e56b6c11a6b681d109ed2fa09d827a12452fb04692fa07455335d49531671c6366715d831759d821775ffb07d80967ac8e0a74c5ff73b99ff31e988351b5c6d638d5fef026963e3e949a722f94825b3984626994797fad09643e85a22385fe7436950a7f8c33273a5fdf5918fa5647c3aa0cd45f317c8aa93cdcf36647540f07d94825035fc35b388d9666c56a00086aa6665f8331088e17cdc0766f8599b0de99997cbc3d67cb468322c8681666d74655a449f22f8202054849d1b9c5ce1b98e6d56ac6aa000812207483aa66687667cd8bf22fb95aa1735cf7275852273d8d4d7adc002001809622f948279c5e9f0eb869e6b24e8f31b8a3632c8be61598fa63a39fc235e569328d810a5a4410f31d8cb22f9810d6c9cc766c95cb73e78faa4c09cb5696ca361599a593fdc142153819d12fcff610244bb12f84ba0195de73639d9b1a99d19740c23a09186a60745a1f0c380de5cd530731b93054f5c1326874d733cc8d7136bcc6e7404d0f7669eb5287c786176480f05181f622f809601994c217f83f91b6c37e06746c70518a5a07d88be025806628789160008be62b68c6e1b183621b683fa3439cee3a381211b6cada1a38dca4f58dad17fc09607d8ace17f9d311b1c096067969e15383f90b3cd8e7b2425b0b682ce20386da09686c6046848d748cb4e04681ca1e09de61235c371a69f81115c7d60fa8455646c5de176867216657bf28788be0519b5e02685720659ea606789160008be60d897be048979237757bf287809a15c8146065819e31d88be245800207d83620488e8e60f89b674845b70288a5a07d8c7622f80022f98b662b38aaa16d8dde0f786866468436090836a5ef45b72b38b665cb89163cb8d066cf8bce16d9c35776ca5a22f89160009dd969ac4de02e4c0b1569ac928ecac628e9e9e672883e2108376)) (q (ReplayFast.packedGroup 6 0x54485e90efca5645d819a4a88c76000801a0eb952e805817211498362f988f224588be53085b649a823247f9606039925a22284f601b83262af89ea6b0817a4aa8f9e3bc83bd114cc760008a560068d8e1a89b5107bcf822f1891a32c91a1066ca564a881725cb9176000801a2f991da0668c6e3639c364fc8f5238aa01638586161a986762a58b1a58192222f7807a1e981ee0dc835a46d91c606a81da5cc90b907bcf524fc8a565cb80020068d8e31b8e162a58bce2a98a9e38a86a670d8f827e381ee2468cb24c1895660682ce35980d212e857907bca565cb8f524fc80020068d8e31b8e162a58bde0b88bce2f98e2a19d92222c68aa62a786a61859c36476891653091fe0fe8bfe1148ece4fa92aa3048c027db93427488579066ca562f991da05c92a245d92a606692762468cb2773925a0208c4e07b8f82685a01619789265818abe6d1911e44890965bf99461078a9221a9591249c65e295972e000801a2f98ace07d98ea0df80964ab9a5a3fd823a6368eda64291fe06d91c61408cf61ea91b62d882ee3a141ef2958be647692a64a8817245d819a2469dce4968c4e020927627481ee58186662af9fae6d1898e447912242490965bf84ee14688f647f95b200b94c608a82f647141ef2958be647692a64a8817245d819a2469dce4968c4e02092765cb8ace07ba016146880e24992ae3b69a0e7bf49271978ace295972e2f98f2e2da9b3e2f3836a2c18b2a46d9fb24aa480f2958be60c0831a130d1c6130841d07bc1722b38be629592a245d819a2469dce496800249d89d24a991da5cb801a6bf8f5e0e0869650091b663893265a29e4a4ab80de47192aa2c1990a0ba8ec25f0874244c419b2f98a564a991da4a881725cb9176000801a24588be530926a07b8f82051880e5749b5e581925a4ab807a1998c4e2af886e6d1911e448911242596fe59888f624c892624a8a3a4aa8cae3d18d9a7db91b606a934e6518f6a0b8a0160e485760664a3b3b08e4907bca562f991764a8817253091fe245926a2d988be4a991da5cb84ee28ea01619781ee58183261829f66236803e6d789c24ab8ce659241ef2958be647692a628ea01619791764a8817253091fe13b891649a80e601c8b6622f803a2b381f64968aaa31389ea07b817a3e79312445840a37c83ca5fb41ef2b38a565cb80020068be60b883020c69b3e471841e377867207b4a3b2958be6245926a45d88be47681724a8800200690225818b021828a3a7d9460b199807231386092c0c66601c8be630f8c72496860b2af9d7e7f644532458002006888a0349882019857a7aa417329592a245d80020068be605c8c760eb952e805a0121828d8e1a89a8e6c99aca3af8f3a3c88d5a64284d615085724aa92ae50491fe3e0872e1eb84520cc883249d90662d58cf60b1460b2958be68049176000801a31d83ae54ba0164a98f0a18292762468cb2777925a2ac88f237d911e448936a42590da2e18f825d8857202695425358fba7a7843234c8e962c0805a0189aa52e1c9ca2ac8f0a0cc807646048f3000801a0eb8be619886324699ac65d49b65182ca562f99176000801a31d83ae54ba01624588be1828f825d897be15c809a051960610c9b666d786620f192224ab9f2a1b1d14e582460b2958be649a9176000801a31d83ae54ba0163c2860a00e80be5819552198806e47f84f624b460b2958be649a89f20399176000801a31d83ae54ba0160cc8f0a496888a2ac80766b092aa2078b0a434979a44584d66b48df5114c0022459dda22242f32959f6505cca564a89176000801a2f991da4a382f24a98c6e3639c36490860a5d89b0249680821b192762468cb205c96060cb84523af8efe3b98d7a4aa92ae15385665178dba47f990a46d86760e5872a4d19221114ca562f9800200682f24a99c36490832e45d9b02496976231b88f22e184524888bfe47f854e35b980e33992ae2d587a63a14bff0f29b69114ca562f980020069c364908d8e31b820a19d9ad611492ae2d598912e1c32e31b80020068be6135850235e990a3c883b266f92ae46d8b5606a84c905cca56246800249d8c6e2f9801a70d924223c8ada07d86a602582463a382e2642850205c46c76c08a565d88be64768c6e000801a70d924223c89161b188be051926a22296066d7832e4ab8ee6620990a1408b8648887a602e98920f28b527c191fd2e1ca562f980020069c364908d8e31b820a37286761148e1a20d8f3a41a92aa5989f9d182ca562f991da0bc92a631b80020069c3649088f245d8f8201c851a0cc8bfe49d891a276930649681725818ab61828efe4aa945e46d80de63f460b2768a562f980020069c36490833245d9fe64eb90764718836080878e11492221e9879e4ab8b8647f44531e38a562f980020069c364908d8e31b8dca19d9ad618292ae163879a48c41730008a560068d8e2f98ada1a984524a58e224198b1a372930e2d5817248848f30008a560068d8e2f9861618a865a23c4bff) (ReplayFast.packedGroup 6 0x21b81ca0dd9f6e5bd92aa2c18d7d08fc10e2958be6245926a27d91da01c852207b8b6660d8c4608f9606199860a69f8df27d98c9e4478ac64aa973a51c971108fc10e2958be64769836311891649a80e627d807214881ee34d9176000801a2b381f67f0869662f838208f849e496888a32491b606991c621b82ea4e481de0e48faa4418d5275c8c9a74492a909ecb6622f8ace07d9eb217f85f1074c002295801a1a993f22d989165529ec262f83820748bd507bc10e34d91762958be680491da09e927624689d609f92a60a19b024968082312858a58181ee2ad89260fe92ae0faa0160cb865a269c93226289925a394cd24cc9d650c8d4e26194d90facbe62959b024968ab6000801a36392761a68d2a3ca9fc64719a8e2a38a862d682fe2fe83ea2ed98f248890d206995be67149270438002295801a135850a147990a06695b1162c10e2f98a5645d9b024968c4a000801a36389d607d8ada1a980964fe82465dba0160b8834a46d851e3c391c60fe8b5a2c692ae6798f124aa8b121cc9de22ec42870008a560068be680491da09e827e4a98d8e24692760438d3645d8f8214880720a196060ca81ee1de9f6622c93ee21d94ca8069bc257a9222253803e010804618d82ce305990a0e480e22608f963e7930e4c484060f291fe7f38b1a4ab8ad23858aaa1a68e9e3a5858a133477b0ca807214889d63128ab615e9cf507bc002295801a3638be60438ebe3c38ef63b795b24aa92ae1a68cc61db8dba1de8bfa07b457b262899a59480264c842872958be63e080720438522000801a363a01234d9176648925a2938c4a0a18ebe3b78b1a67942870008a5600686a62b6917607d8d8e2f9810e0fe8b1a4ab99e63889fc63c48bfa2fd8bee80592aa0a191b665b8b127da42871a99a0606d85de0a1828225b43fb2758cea2d59b9509fca5624692760438c463c0827e581807a1998aba37c911e448936a43e96fe4368e2610783fa3e0810615e815e7d9887628a97b915ec00200684d6142990a3339af10fec9d6148a00109fca5624692762f9810e45d827e3e09aaa496815e13c851e47f9a9656c427f0438f023118a5649d89d6246917614880720579f6622c887667b8ad65b3933a57a894e2fc827e805865e7bf83323dd911e353936a769427f2b5917607d810e3c089d60008a560068be61a598be66d91b60b8834e03789824718faa2d691064dd8bb279e8b124ab94924aa415f3c08c462758ab237b911e42590fa057427b2958be6476a0120439176000801a245926a09e960601e83fa4a98d8e15e8f826c0925a21b84b642389263af8f0e3bd8ede80592aa2c6869a1db8e1a2fe8bee5229d4606981ca09f99da219855e64249270438be629591766c0925a12d930243d9096435908e5988ab631289ee000801a14d9e0a4aa841e249a0161479d2674549271e1869a3d0836e21984d61578d52329990915ec07a0438a562f9926a27b800200685220ca80e605e8f9a3e7936a598930241c84b67d993ee532a01a488863615e8ebe3f395de805457b2f98a56806922253293ee000801a363810e14d92aa6bb9df28059ff24ab45372c29eed12dc07a27b8c4a2ad85350fec07a0438a562f9891649a89ee45d88be000801a3118f021998aba16d8df27939f6644791223e080b2591900643e96fe0519e723898a8e2a1841e0199d360f18ce610495ce34f83920e584d632699be642427b043a0122958be6245926a27b917622f91da000801a07d857a4a98ada1a99eae4ab8ede09e80964fe9446091a01646d82e20d28b0e4718b5e1ec8db109ec002295801a2f9a012476857a4a986a62b6917607d810e245926a27b88be3e0852201c80e624996ce80699b6798947a09082e221a8c1230089ae06981b605e80664e48f9a0fe8396243990a4aa827a12d9ad9249ca562f98f8201c810e148a01215e92a645d81f622f8ada7ab92ae3b7891649a89ee34d925a2938c4a59a92aa249a0160cc90ae03590d63ea91067ea8d5260e8ce624d91fe24acbb20558c95249c00200686a6363876e62f8f427d5957915ec10e2958be6245926a27b8c463c085b67d99eb63e0807215ea0167bf90ae44745b7020845115ec002295801a1a5810e3c08c4645d81f62f9891649a89ee01c84527d989a62b599b662f82e20d391b679491c62c390d64478bb237c8b5e18e9fca4ab44532ac886e0efd7e637b41ef0729489066c10a333988505cc02e08a410f45d8a56000801a2f992a205c972e0668c760eb845207b8a5645d819a4a88c76000801a0eb952e805817211498362f988f25cb83be49d891a32c9dde4968076274810e58183262af857a156990a58b96763e781aa445841e37d8ebe3bc9f6e4aa457b000801a0eb8c762f99aca6398d6e19b8ebe3cb8ce64888df667e92ad043cbe629592a205c819a11491760ef891a777925a01d800249d8c7600683ae54ba01660d88f25cb8ace5d4869e2039b66756810e10d922247f990a0f1879e58b84bb))) (q (q (ReplayFast.packedGroup 6 0x18f92ae6b18dd61f79f45095c1d20008a5600686922f998360eb810e45d8f02095927624683ea581806e2ae832a07b857a7d9951e02f9b667cb922247f863e6f8946e37d457b2818f02310857a24c41ef000801a1a483ae13585166b281ee64243eb2958256246800249d810e60d8f02074801a1a491762f997521a091b27cb925a46d91fe2ac8076310831e13f8cf224c42570438a0629598363c081d2000801a1a48be60eb9176245926a03983ea581806e2ae832a17c9aca135892e05e8b4618f8faa24d9ac644183de19a825517cc10e29598363c08be60748c3e320845249643eb2958be6245926a039810e28198363c081d245d800200697527cf91b247f91b613f8b0e0bb9f66503922e761834e642886a4718ca65b199690bbcab201d80ed0a1d176074809a22f81467a9810e3c08002295801a0eb869215a90126b283c63208bf20bc8ab20a19606728863e1668dfe1d1910e177904607285ea0db878e214428715a8a56000801a0eb8692404805a02688be0519ea6245837a52991b256a944d08fcace5d481f667741ef2fc9b8a0729475074c10e45d8a56000801a2f981ee47681d249d891a08f8f8228c99c2249925a2738c4a0a192a64fc85f280582ee581865a0fa85fe3af8efa1fc8b2a4aa45ff2958be628c93f20fa85fe46d89961fc8f263cf92ae4aa8cea1cc94e11fcca562f987f24718bce2d48b6a13092ad265cbe62c18b2a4aa9cc61cc981d1fcc35a2db8bdd17fd3f228c8a562f98b2e50a83722f48f262d48b6e4ab91c6130ccea5af43eb2958be60c482fa13042ef29581f60df9a065ac4287295823e3e081d22468be607b810e0a18f063ba95b269492a90a1ca562f991da04381d224681ee45d823e3e099c24968c4a49d89ce02089260a19606199827a37c803269b42872958be6476810e074891a07b917608f8f82670925a3128926000801a2b381f602596ba7029d32636a01606d861619c91c67bf91b648887a244582ee5b8423f29581d2246800249d8be647681ee0439176006852201c89de0fa92a636393f2716925a31285f2805823e3b88efa3f38ebe2c692aa2fb9b1a6798b2a7db86165818e7246d83261e080de6f5990908fc1ee0748be629583ea4a985f280591da043891a45d93f2716925a31292762778072148823e581832619681763dd92ae4b68d4e2da8f2647f8ce67999b4220292225eb91c508fd3f20008a560068be607d86a60a181762c692ae3c99b1505dc9de33a96f244090ee542930e08f817517cd3f22958002006869a6c79eba3d690a26cc837607243eb29581d22468be607b810e000801a0fa8ebe3c18eea56c858b78092a90faca5607492762f991da043849e197866656c83ea469449f31189de01c852237c911e4da900643e841a3538022266816d0fac10e2958be64768c4600081d249d89de148891a07b91760068ace07d9fc262f940249691b64ab82db0378cea79e910243b950a4c3808e08fc99639d41d32958be647681ee043917624588be2d9926a0748f8258f95d24968082312886e279823e3af9eb2581827a4a993f21af8a1a79a8bde488a0166ab91b60b8835a3b881aa4718b1a07687a25cc950d09ec6662af999d08fc10e2958be6245926a45d81ee22f81d23e095d249689e64768c4a02081462d9963e74d8ce608f93f21af8a1a55d922280596061479faa59b91020dc835a5bf91b647181aa07690b908fc10e2958be6245926a45d81ee22f81d23e095d249689e621b91da31280820518b6658f9d3660d827a58186662af97e637c41d32958be6245926a07b8b6645d88be476810e000801a148807227d80e6074a01608f8ebe3c18ee23be92a62c68c0e4fc86be6c599e67af8aaa488861658191c607583261e89f9605e423f074a0162958be6245926a039810e27d91da01c852245d88be07b823e4a986be488862a0b696060c9817a4da907220d87a21e991c62c69a250b6cbe629586be488862a148891649a88be07d9fc2628925a4ab8c4a1e9828620d973a41c42870008a5600682e20c6827f681841d08fc1d28058a562f9891649a80e604389f6476807214881ee2d99176000801a311865e7bf9a7e4478c9a3298c9e4da900643e973a64292aa05b840a35382e20c983021e08d9a04984a652191a647191fe2ef81f60b687f249e8e35074c1ee2d9891604391760008a560068be608f8ebe09f92a64fc86be1a69f9a51c90a26c581ca2a981d109fc23e3af810e2958be6245926a27d91da14881ee2d9917622f8ed24ab827e581860a7d98ac62368a0a00f804274d8bde63898ce3398d1e0b891c648891fe1ee83ca427427f0008a560068be6043823e3ba92aa1db8d9a3b492ae3af891649a80e627d91da01c852245d88be07b8ace07d9fc21a598be0e094fe614881a496885a46d8b06471886e3aa82ea5b4982108fca562f9891649a80e604389f6476852207b9176000801a08f93f21af869a3d695de4289b1630f8c7a2fb8aa649681d2) (ReplayFast.packedGroup 6 0x222cbe604391960ca866601c81d236895ba51d92d247d8eee14180e2203cdf624b911e49c936a245898249f47f301c839670346e70438be6465926201c8c4e2ac89fe1b98747492865e5e3803243f46e70748da20438be61a08eee3b592d24b58cae1db84b252a894229c87de1669c951a0cbe6043919627f8ab231380720748dee114911e44892724da9096436891623d88e249f802626389866f6816e2e9832a0c785062c191ae46f95e647d466b074917602c887e22a8a4117fcb3e76245f35a3911d168c37a5c681be52944b332b93510fac76a07085dd03bc9f203b42a316385d10a1c78239c8a7217742771d985ce12086ce215427332d83b2626425b4f0982a38a41ef5ba9f81074ca5a043c0022f98a56006917604381d20eb81ee53b8d8e1a89a8e6b28ebe096809a550856a6d9843680583c647f92221e782724a3951a3c996064ab862e33b904e39e42732958be653b800200683ae55091fe0269b66488879e1a884360f19aca1358d8e6a38ebe09c96060cb828509cca562f994ee000801a0eb954247f8d8e1a89a8e6b284d66c09ae20269b66488879e49689fa09c891649d8cf23af95322b69aba0d28b1a4718b5639e83fa04d8e8245788d626742732f991ea3af8d36000801a49a888a32994123378f1209c92ad096d17607481ee53b8002295801a0eb86a26b284d63639a8e3af810e2f98f8209693f27de8f263cf93c280592ae4aa8a9e3728232488925a1e98a0209d891649d8cea39e915a4da90fa3528c9a3289412642894614a880e7cd91fd09dcbe64aa84d634d8002006926a2228c9e5048cde14a91fe09cccee602425b2958be63e0917607481ee53b800200683ae1a89aca1358d8e6a38ebe043a012281825a49d891a0a8925a01d8276805833209c96062ad9fe6450915e7f392ae36e92aa0fa852a64284ab3289fd10faca0634d80020068be647f85826f88cce72d886a50442738048a563e082768058332000825a49d810e281917607481ee53b801a0eb86a26b284d63638be65d482722b69aba10d92222c683c60f587a633a91fe04c84b109dcbe629581d245d81ee096891a0a8925a00092768048f8253b801a0eb86a26b28d8e6a3810e4468f2a14e96064ab91fe2ad85f9096c10e2958f828048a062f9917607481ee53b800200683ae1a89aca1358d8e6a38ebe24588be49a80e60fa9f664fb80be43aa01a2a88ad27079dee21a8c024889f3a2a58b1a0f1805247f8cee1ef8e7a45691524da902a43e890e65a84aa35292aa47184423299e066429d821b98782096827612343eb2958f822f9891649a80e6043a012281917607481ee53b800200683ae1a89aca1358d8e6a38ebe34d88d201d886e293888a5048c9a0faa0160cc81de6088faa2c38b0a441937610792aa35287864188ce6177858206d81565819d362ad8b522ed43eb7819db2337428718b80b907bc1d2043917629580020068be660d81ee3e0809a0a192762469ace49689ce31083ea546960601f8abe11ba0163c186624e399ba262911e44890fa5bf8d4e65184d6514841d11bc3ae000869215a83865d190110fac10e29598362f981ee3e0917607482862469ace4968c420009276273809a00683ae8048a9a3c08dee447912242590fa4369f8226289863539e1613582e25569746050901247f86924b7a0150a1d1760748a5607b8f820268be660d810e000801a245926a0a1928e54693da2369606805925a01f8c422af886e27982a723d846e66e42872f98a5645d81d207b8f8202688be0519ea64889836000801a0eb810e34d8f020a19f667ad96465479e7258195422ab8a8e2a1863e47f80662708df60f18d26443904617a879e1eea01634a91c50a1c10e2958be6245926a27b98363c0917607481ee3e0809a22f81467a99222000801a2ac8c4237b84520a1912201fa01643691a65d9869e511841d07bca562f99836074810e45d800200681ee8058f0614982a64a383ea49d891a27794d24968076310870e4698ace5d481f61a7824209181b60b8835246d8176471996e4ab8faa4da910641c92de59e91fe6b1880237594490faca562f982a64a3810e07ba01614998363c181d245d8002006891622f926a08c89f6039925a01d8c421c391a62b3975207d869e7cf824647f82e20d481de5ce91c63ea9072441967a60e9fb50a9c10e07ba0161498a5660d8f06074917628183320fa9276246857a7d982a65478aae23c858b7598df515ecab201d85790fac1ee8058332043852629598363c18be60749176245926a0959f6654788f20fa960601b892d0fad51e0008a5600683ae2f997521a79f3e47f9c1e6d983c66da9221095ca0601d8c4211441ef2958be660d81d20439176000801a095928e77f96060fa927624694d207b925a0228ebe3ba8589022cabe31089de37b911e42590fa16880890faca562f981d245d82564a39dfe581806e000801a1a49836043891622f926a08c925a3108abe7f690964478dee37e8ed2)) (q (ReplayFast.packedGroup 6 0x3278ca64da973a4b491f665282e22c8878239b83b246f85da6464cb7146865e0748da20438be65cb912a6f4817a0e58f9e47d911632d8df23af8ef24b48b22660512b0b8831a0c091be77591d1446c10e2f9927221b81d224692ce31380ea02091762a491ae182827a46589e642792c943fc1c22c98372040999542ece4260450030209001428d516077509f3d7972e15d9ed62a5506b32d99d1418c1aa44a48233318821413c0e227f886e32a8b0a6084fcf1d08469208cf422084fb324593ee5274e4331b9d1a32c85c630546cb041836e07086c938fc6e20974e1f277830e2608f9a3ea8fd24418d4e3518e4238f8e1d3ddc8862b78c827154eab548934d0a3dbf204181c20dc828e6189a321d58261387c1aa0c39c21380cf4e7804dff06f9e35377c88631d8cb25fc4dd703983260774dcb2b8837e35c4db336f8e1d366c86e03989ea6084a172858be631b8f527468f7a7a18e15363c09a1559d820f7842935fc5327974d7b22a887e2828fb135cc1be1a99bb1356c3864e74d1f31f8d1d34fddf61db9e0d349c6a202881be2bc9935347c87e02a9d9d337c1c22bc86a60d89bb132bc67606f8af20259bf92f7cc6e2f74c733ce85fd304c8aa21f8c7a6f147cb1f587ca16642771a68da20ec855e51d827629a8bee5774c0f1599f61300c3b21598cb666f4bf31a99b092f7c1be0258af21a982423888e2a07c99392f6c69a06f8af20de9bb12f1c8aa45a4bbf06f8b6f2bc9bb1161c48e124844e1614b4b0c997392d1c1be2b9869e0df9bb12cbc0a206f8ae61a799352c6c09a570423322a82312c0c79e17dc39617d4ad70e49c05283c8aa21f80aa2834acf2fb98dd2a9c8be36888aa21f8c8202a97b629a89052a8cb227514a9f1d99d792a6ca1622a887e2b798792a5c3862f68a5e51a4a9306f8ae61a59c49290c6920eb81d2368917606f975217593fe7359501267c3ae074888645d951e70797f2018894e4cf499731d9e9d250d7620519f2522fc3ae31d952d1a0c1d207083ae36891765d4869e6d993fe7dd9edd03ac10e2f980ea4b342735b381be52086726fe40eb1b980ea07491760438be64b28c463c0868224588864a089d609c88be492851e1979efe69f849e4479116326919643e906e02c96464b79bf248191be3e9932e1ca91f522fc10e2f989164a089d63c08c4645d88be46b807a1998aba1278e02465911e44880b243e96fe4b68e2648191be0db945909cc10e2f989164a081d222192ca0ff8da23249262057850a09c91f51a0c6e63c08c4645d810e2f9891a49c89ee16d926222a8682492851e1979efe69f911e44889364da90fa43680d6353919633980b20519646270947a2d48aae2e94683074917624688aa21f810e2f992721b98f023118da21a091ae01e86662ae9e4e3809196448911202c96465bf966251e8902389853629a8a5e2fe8bee46f92d21da836e7648e6e176c5da1ba8291249c69671048f302c9fdd22fc6961d146831a58681208cb36751480f5ec91751d1c1d236891765b381be62a94827119de91a0c1d245d891a22a887e36896ce06f94826f1824a2a08bfa0d988222d242733339ec903ac10e2f992ce1b980ea18581d245d86822038c5a5da803a21f9bc209c88be32c8aae2f9810e074924a46b874601e9bf27ca91be236da9e44848bf074827221f8c5a45d976a6f0803a246866a1d1cbe6043924a465851a1d1480f03a86e61a0861607488da5d888be245888632c9bf22f9810e49292624a091be3c28c4e2ac89ca0c894ea447912242590da20348bf03a861622f86e5236cbe6043924a498919622f8f0a0cc89166f6928122fcbe6043926244f92711a0c6161a58be604381d245d91ae01e8aba1a09262316976a21f9bc209c8a5e47d84b24b48eee37d912244496fe5988e267e791be49c9a1a46585061d146832ae807a07491762f9810e44f9b4649c912216896fe4b48e263bb91be686868117fccae17f488b5489945168cb3612c40eb0438be64b386e603a81d245d97622f9810e1689262316803a21f9bc219a91ae2ab891a01e866632c9bf246f8e263f2954e37d9f2a3af924a15d90a9168c1d245d97620438be63138ab2168924a3c2865e53a913e447912249c909643689162218cb26fc927e46f89ca0c8880f72788e1168cab2020857616891ae199913e6d192724489a1a5bf8e2646f46e72f9810e4ad40eb1b984d6074917603a8c5a5da803a21f9bc209c87470438be646591ae47d8072199832a03887464928f0a7ca892e44792724da891658b927d1d1cbe604391960ca81d22978aae12c92d23bb880d03ac6e60438be6465926201c8c4e2ac89fe1d18be6043919627f84d60748da2158868215291f63bb8ed6481839603892d24b58cae6a4876e25091be48e831e03a87161119d423e646e707491761b98c5a5da803a21f9bc22ab8a6a22242733688271222c10e2f9919646b8072199888a4928f0a1469f2a24b911e44892724da90da245927e2769fe1) (ReplayFast.packedGroup 6 0x38092d23878cea26292d623a8dbe00c922a18d9bd1168cbe6043849a46b83b24b2827624592820ae81d21de8f0e3bd924a153c8224b4449b2f9810e0ec92ca1488c4a09d89164a081d222182ba020917636881be2bc8d726ef9ece604958a0b891be2c186e64b480de3bd9cda07743b30438be609d89164a089d207488860ae8082368988247d85060ec924a12691ae0c9962e3e7936a56f907215390ba1b9454f1968be604381d209d88860ae988247d80822ad8e2674791be51792d1126cbe604381d2221988247d8c6e245928245d81be7798af235c9bbe7b38bf21b9958a0b891be2c18ebe4b4872a5f3914239443b32f9810e074888662091f6038850632c8da231b8c160e489164a0800a1a699a2168826e74691ae4b48aae1b9832a2608f9e3ea93124dd83b24b59dd2697922a48186360f284050ecceca76d42770ae808207491760438be6246927209d924a0ec849a1b98ae258f8dca46b865a15392ca312851e2798a1629891be2c9837243f9cba47d92d2329872e43c8d51298c1d206a97d20c480fa2494a173b88efa7c34927537883a24d9125153cbe604381d245d8dca46b865a58f8ae23689b4e285906a19d84d615391f648a92060e59641126c3b22f9810e49c8276492886e074891a0ae808245d89e211991ae1968ab612692ca312851e0a2c28a00a9941126c65a0cb81d20438be65d88c6e12684b247d839603f938a06a91be31c92d214ccefe2c28caa5b744b30438be63008c0e46f8ebe7bc9945126cbe613a8502481984e47d44672f981be2bc86a635c809632b834a090922a47481d618a87a217b904641984664b2851e51944673688be62f743b32f9810e49c8276492886e074891a0ae80820ff88d245d8da2465851a03989ea0ec86e62b88466084865a0c980d205e8f9e4da95be4c0931241c849a4b28c4a6f49f1e23a802a0f1889a08581d601989ae055815226e920647487aa20d8ebe3be9cae4b4449b2f9972e6d38f5231b86763858de63418b723599f162f344670ae81d20ec86e62b8810e2f9927246589ea0398276492851a21b891a25c8dea020917646b9de635c92ca0b8836a31281de46f8f9e5fd93022b088ea42f908222743b30438be649c919627a80e609d924a146886e24682ba02083fe23491760cc80d63e7936a56f93024c490720ec91ae034865a2ad970212d973623981d64b2802a22684060f1806626b815605489be48191d236b87aa4bc92d10eccbe6043827649280d63ea91063e689ea039851a21b82ba0748da206f86a611992ca3128f0e2438d524b48ca647d83b21e085dd119c2ba1a981d22bc81be2f9810e09d924a0358f9a598833214680823688c6e42d8bf24b48ebe2c2904e39491f61be83b2177427721b82ba02081d245d8da20438be61a684b24658bda46b84661b98ae23d69d1a58f82764b29a7678f91f62798b0646f839603f8ca641844672f9810e07491760ae84b24658bda46b886e02089e22ad85324b28c4a12d908e4259302426939643590f6402892647d839603f8ca6142841a119840e351863612683c6339922a48187d660c49271a68da22f983b209d83ea3af9e0a46f45332f9810e07491762f691ae1a68da23d585765d88c6e6a6827656e8c9a30191f64b483ea0e580fe2c2906246f44b30ae869a21b80820749176368810e2f980e627a84b21b98ae22a48f5a7469b6246b92ca2fb8bfa1488aa20fa92d246f8c9e0c38b1660844b327a80e621b82ba02081d245d810e2f9853246b832a12c92ca14884b64c781dd12ccbe604381d245d80820ae886e27a853246b832a1a68da23d58c6e38a8a62297988212c91f64b4850641345332f98af26ed99a22498d7246f92ca47d82e22c396ad0aec0820749176368810e2f992ce03a8c4e14c89162218b1e4a08dfe46b86662af9b46447912240196fe0ae924a65191be176919651490fe1359b4a47d45db313851a5a642bb0438be64b381d2368853222180ea2c78dfe46b86662af9b46443930e44896fe4479006313808245d8e024b482ba465963e0e186ca57d91be47d81aa4d3839608882e6106841207591d2135850a13683c604f8b7a4b292064bb92d62a58ce63b08b5239d42bb0438be64b381d2368853222180ea2c78dfe46b86662af9b464479096401936a245928231380822749e921fc827a26391f6009816a0ec808e0c392ca0ae91bd14cc10e2f992ce31380ea02081d245d891a49c886e446924a19785da465963e0518b024b2851e2798f0609e8df269f91ae4478ca606f8ae60df809640191f66ec819e102867214c922a0f292052c0d1762468be604385da46581464b3911a492865e31380ea0208b0246b8abe6d1911e44890065bf994646f8c0247d85026d24b03074963e45d810e2f981be2b9837e0259bb24f1819e3fd86720758566481922a2c091f5176c10e2f992ce446924a1979272074891a31380ea0208da2146860a03989ea46b81be2b98cb64b28f0637c9a7e4478c9a)))) (q (q (q (ReplayFast.packedGroup 6 0x4fb8c7a2f99aee57792d23af853503ac27601e81d245d810e2f980ea4b38ade19982ba2459dce2889daa4a092ca30f8bee73283be37c849e4479196401810a6a091f50efcbe63c18eea4928e024b442bb2f9810e0748da221f80ea2b7828e46f82764b3866601e9176246927222a8a0a2a680fa57488fa4b2919630f8bee27d85220c3817a3e78faa445910637c9d723af8f064b48aa2492428f0709d6d09dc0ba07491760438be60a382760eb926246b80aa61b8c821a79c290a3c0ba0438be6096891a49891ae1a9874509dc0ba0749176368810e2f9926247891ae02980ea06f965a4ea9779096c1d245d810e2f9926230491ad066c32628080e24288d4902ec19a2f9810e074917636891e20eb827676b8c7e1a88d266b291ae135828e465809a550856a15c9b6610d920649292ca48a83c61e780ba1b98ae209640bb18b832e3c380b90a3cbe604381d245d819a47883ae09d9dae31f8d2646b807e1a89aca1358da20a389162218dde4a094124b28c9a3318cce4b491f603882ba1b98ae21bd8e2a4928ebe0c9872e58b966639342bb2748be62ad832a3bd979a2608b123e691be59881c239386fa4ff428f2f9810e074917606691e20eb827676b8c7e34991ae01f86a26b284d6368891a49c897221b80e627a828e1b98ae21bd9d1a6178e2a49292ca4b48ebe0c98dd63278f9a60896622c58e4e46f86fa07093fd0a3c9ea45d8be64788c7e0eb86a26b284d634991ae2ad832a05e8f9a3e7930223988f622790824398c5224392d20a3924a5be8b0e46f81c21e193fd0a3c6a234f42772f9810e06691e2074917609d809a0ae888637792ca31083be46b807e2af849a1b9963e0a3846e46f924a76583123aa99b9126cabe24592822738c423c08dee447912242590fa43688e226289863539e1613582e20bf955a04f91d10efc10e2f982ba2459282074819a4788dde4b289ce310917609d809a0eb8da206f869e2d1999a36386e649291f62ac8f021448dee7fa911d0aec2762f9810e06691e20749176246927221b82ba1b9963e2d193da46b924a765807e2af849a4b28c422798f060ef449b2f993da492809a0eb8c7615c9b663de843248a92d60f186c678442bb0438be649c891a45d819a478827602683ae2ac89e20ae91ae01f84964b28c7622f85725509b664929d9610c920648a8f0a0cb84b20f1879e69a91f5125c9e23108f0211442bb2788ab209d8be6066810e47883ae074917636881be1a78d8e47d82ba4928f0a12592ca3108ca6144952a37b449715c89950aec56a29042772f9819a04391e20eb81d2368919601d82762458dde4a092ca2748c420ae91ae2af870e49286920fa91be0c380de11986e638092d23ba8dee447936a425816a26388e1119cf0237b911e448936a4369c3e05a42bb2f9810e074819a478827637792ca2459282221919636882ba492845e1b98b1e37f445f149833215e42bb2f9819a04391e21a781d209d8dde4b289164a091960eb91763688a9229083ea1b984d646f831e15e42772f9810e465807606691e2074891a49c897221b80e627a827646b8abe0ae924a76583261c392ca0bb86e65cb83b205e97363e781aa44591be37d8ebe3bc85fe4b443b331d8be614384f647d935e48142ef0c98abe27a8f0a7ca892e447912213d936a42596fe436816a23997022ed889e0ab813b4218f9204e42bb2f9810e465927209d91ae2af886e06691e20eb81d245d8da2002869222f83ea4b291be0468c420c397f613585166b28ace47d427727a80e621b8be6066810e47883ae074917636881be1a780a24ff9ede09d924a0ae86e62b98b2e0908c3e2fd8c7607c8dfe4b285922c185266ce92d10aecbe6043827649289ea01d819a47891763c2845230f86827a791be13582ed09dcbe6043819a47881d245d8a9222f86e64b28f02095419b0748da20438be60ae827624588864a083b2465846646b819a1b98ae258f8b1e6049c8a0708e4249291be4b2865a5f4831231289ce147845e4b48f3e3319bea3979cae16f875a38d8ea66c5445f2f98efa5b694de3ed8ca204291f5066cbe604382ba0ec919611991ae09d89164a080822728ab6066924a196832e11792ca312851e3c389a5117c32e196810e2f989164a081d22218da25d88cb231b98826fc8c1647d91be0e480f61ca85023898fc23f295be401901e4dd906e101845e7719d1e20984964b592d24818d0a36b419b2f9810e0ae83b2465846646b8ab609d89164a081d272186ca4b291be0c5819a1538c4a0208ef62c489324cc898a4359096482419b2f984d6142819a47d446707491760438be63728bda1b9846649243b3074827622182ba368810e2f983b24b28c4a148849a46b85a21b98b1e60481c246f830e03781de3e7936a4c49072208924a19697d21fc9cc620e91f64b48ebe33387826fa48232f9810e12691ae07482762218da20ae85a21b9981207091be0c383b24b2852203781de3e7930231289164a089d202093b2) (ReplayFast.packedGroup 6 0x16d886a256899617687f23e19916010814e4a7889647e8cf6229964a56c48a7176891643880722959afe3d7841e69e80de06a990a0e58fc5225c0ba03a8a5626580723408486359990a3af8f5e3d180e256c929a2608fa25dc47f302e80ea265866601c8aba27687f2109898247e80e212199091fccf9e3ea91164dd8df67578eee4a79a364a645db29583260ca830e56c8f866bf841d16dc00a0b6891643880ea295803a581976a00188c602e9bce2408aae2b18a8a0118f8630e832a2768cfa340929e47e9d5e4cd84250b6ca5603a80ba002891a22582d9121cd025d7414f373985504eca5602e813a581826a3e09f5a19985b624590e20539f6617692a21278ebe3ba8f023b4929a3e1929e2ca948e12145db002891629580ea438814e7d9866601b800602e976a31688a63e1948e6f3895a25585da26589a61fc841a64280222608f9e4458df23af899d269c9164388a5603a80ba402900e542954e2608df20388ebe642899f2f39a7a2da95b23b6929d265c4d613b8d6e34091f9229c0ea2458a56438814e7d9976a19980ba2ae832a27683be37e95b2447912240190da1fc9d5e642929e3cc9a79176ca560b883265a295b1053c66601b8a5600280ea00180ba2af89d217695b209e9fae6d18032009898e44790924da9006135852213b816a104929247e82f60f18d0205391c11bbc52265045b7295800a02e889603a891a5818f8201b9e8a1829f6606d82da3e192a2129caba79343af5cb9a550b6ccfe00280062318a565da8c5a58c88a623e41b703a948e00280062318a5602e891a2258b662829bc223f8c1e0108aa904ec0ea00280062318a5602e81f63e0826a06d92a2475813a7d9948202993ce3078c26611806626e90e20b695b21978f0612742db00280ea0018a5602980ba23194824f38c1e61181f6309806626e90e23e086960eb99b63e1834e3c0815a12783ee18e9ac504eca563e0852201c80ba28082da56c865e3c19efe127911e49d936a401909643e89164e89f1e353926600880325ce808e23a8302129813a22742db2958f822808522002800607d80ba16d8916438815e3e1945650098be4a7841e3b482d916dc69629580ea3e08a021488072002800607d88c602e926624680e621b84963e194562d9838262f8aaa6ec8dce37681a64a79ac63b4863a37c9a7e632911e3268ca6327839243e990a4a692fa60e852e47e426b29586ed06dca5600280ba03a803a224800607d88c67d9807606d95b2475851a09a891643897a23e1972e16d9b8e6429a56107996e3e791167bf8eda258d29e373985116dca560c683021079a62470426b146865e03a803a2959f66002800607d88c602e9266246913e33f8f86515972e2d994c22708aaa47e81523738dda470929e6b183023b68bfd06dc03a2959f66002800602e869647585b624581b6438841e03789623e194560e094023d7972e5a29b2a6ec9e4a4a798e22c1929a069990a47087423b082ea09a984a3944963274869600280ea0018a5602e8ab20c79bda3bb8ed64a6929e78e9ac618e900213584ee5e094a916dc03a2959f6602e926624689ea4088f8616d913e3b5863a4a78b7e6b1479b293896d06dc76a06d83661e6896225a829d1e6c36606d876a1a5879a15883ba1779d763698f4a2d0885a3438e691e6c36606d876a1a5879a21983ba3d29ce11e6c7661a581b60d9811264088521228da61b385d1175c3a21e685d525cc1be1a783a21558d8e10a8a6664c48e336781c228745cf1b48261172c5ce29f85c922fcf0669f48b32bc86a670c482323a898e05b446f13a846d1e6c5ce1df81c91e4c6a232285791d1ca5a02a93ee22c8c8e4f345ff32285fd1b1c0da03f9f3247c468332f9be917fce2a64e8e21171c76a72945a31da9f7d164c1f60d99a0515ec3a2302454f15c962512cc56a5cf449b0c482fa46e9d2e473446f14092023e991f10efc07a1468326661801e00a931626043af02981f61a5838266c42cf5ea91cd0aec1be2bb869660142772918d6503acbea02ec0ba2f9810e074917603a926209d82ba76b42772f9810e074917603a80ba4988c820eb80aa6d9922a21f97f209d863e0b38dde3dd899e4b286e61a48f02492832e5b642cf2f9810e074917603a80ba4988c820eb80aa6d9922a09d863e21f891a49c88aa08c8aa628394f24cf86e649292ca2ab96463c09f2a465911601b9dc90aecd1e1a8899e24640eb09d80ba0749176368810e2f99262478887e01e80ea31e93ee6f089c65da96464b2919614882ba2458a22253894a4a086e60b38c162a0832a47d85c60389ae605e8ebe3e5936a4c390727f392d63ca8f124929d1e4b442bb2f9810e47881d203a93ee21f917631e9bc25da92ca591919614889c609d807a368891a49c9e6235e89ae26a80e601180421b9832a05e8f9a4da966241c82ba4928f0e196883614d878e4b483be19d922a2ff87924819e7648e43bf1e393ee6b98e223c492d6379879a180858e48e42bb)) (q (ReplayFast.packedGroup 6 0x47e94c249d423f03a972e04e94222958f8201b800a00183e602e8692505856e6238f5e5f880aa4bf827e0e48d7616891e6045889232691fa33f841e03884e224690e20c389826318f9a4a693963f3415b03a8a5602e84223e18f82002800604e83e6231869e5d481f60339dfe08f9456019925648f82e20da8352049807610791c205680de479816a143872a4da90722588eda1ec8831108ca5603a80ba3e0800a001813a0f988c610892a23c08a06117960601b8aba0ca84664958c6a02f93ce2a28a8e30e806626f90e2120923e1988526162448303a813a02e8a563e084224a8845e581806e2ae832a119925602f800a00183e62318c6a4f38a8e0198a8a30e89be2818f021a4843a5f883da13591e6038817a3e7867a4459ac618f8df5119ca063c08a561258c427a28dee245911e43890964d98026119445f29580ea3e084224a88a063c080ba04e800a00188c65d480ce49580762ac84963109e8a37b891644790e24259366117802656c846646c831e107442329580ea3e0813a02e800a508842227189fe276925649d80be58c442329580ea3e08482581832a2ae806e02e800a00188c604e83e6164929e5088422175923e1989e1244896fe436822a757801e00b927624582da49982ee49545d704e80ea5088a563e0800a00183e602e86925f8941615b91e609f80e26df91f9108caba2958f9e3ea91164dd8422757921e49d8cfe5f2448329580ba03a800a00188c604e83e6164929e5088f821a7975207d803a705857a10e8066495923e47984d6150812601d8ab227f833203891fa59f941a3ea921e4dd97ca7578cfe49d419b328819911fc6a22b29b2270683e631988c63708c3a0e884366b2804214a87f234b417f0f98c662318dc230e975207d9dba05f41cb0e89595046c76615483a21a485d60dd81ca7529c023698f4e21586ce120847e3348119175c76615483a21a488522198f4e36985d61b3848211f896a335415b0f988c601983a256984363079e5605644cf1f284cd176ccfe74d45933739ed113bcfc22619fa509fcd024ba413b03a800a00188c629580ba04e8dc27d68f8213b92a2148827e53293ee4f3804601080a630e982658189b643889de1768f8625585920c9923d176ca5603a92a200294ca370800623180ba4fb93ce0118c3a010982626d90e22778b52029960614880720ca85da48f865a3c388a64a78d563a597ae7e29135229db9a6249ac61e3867664f45db29580ea002800653280ba23193ee4f380a6581832a2e792a2370804630e804260989b643889de2d4869a2b491363618ebe3a5929a4a78b9634b9fce1f8915a457936a436817a22580e2107990a1da834214b885109fc0ea295800a0019f5a3e084ee4a8852201c813a37088c602e9f663128a0209f8f862b29ebe47085da58182f616481d60829ac618d86de00889951b7c0723ef459329580ba00280ea00188c63708aca7af91c21fc98a260990e24a78b5204b8cea59f8f964c389223a295b21e387c21a68591176ca5602e800a03a80062318dc22b29ebe47081f61a996e661488a61fc8b524a7841e4388cea03782ea05e8f964c38e8a1e387c2164d93e6b1427f29580ea3e084ee4a89f66280800a0019f5a312852204e8dc2231827e58180d22ad832a400861618d865a6b195b208283f655f9c72019812605693ba1b7427f2808c4a148807203a800a00188c629580ba07d8ada1a996e62d4827e17690e2164923e3c383fa4a78d5604b967e3e78faa4c091067ea898a23a80320099bd218a9ac664f88024b791f9164c0ea002800607d827e5b98b523708a5602e859210780de05e8faa4dd88964a68d863d099e5225cef675a45db29589167ab92664a780e63b7817a5ce8faa43591067498bb109fca560b8831e09f44ef29580ea3e0800a0019f5a04e8dc223180ba507859647e84ee3e185da4fb803a0b688964f39606245923e01180424389e9a60984263398cfa2d48f964a7930e3b98e7513bca5616591fa13b941e37088c62b28f527068e16185869a19d86a6361923e6b196064a683262ff8ece4a798a233e805a7a645db2959f6603a800a0019f5a3e080ba04e859647e84ee01c88c627f85da58180d22ad832a26789a624690e24f58f9e56f931268f8e2600b802a1079cb6101945e0f1929a7a68eca33e929d269c0ba29580ea002800616591fa13b8072231891633f92667a680e60f1973605e802a78c499f0028006165941e29588c618d865a6b195b208283f65f29c720198cfe05645db02e8a5604e80ea002800616591fa5078f827d68dc22b686a65b9987217697c67338b5256c90e23af929e0cc93d633d9fd5265c41a00796d5255c69a3d691350a5c2620a548a70da9a05225c69a3d598651fccaca2d99825176c8c633f9e9a011805a3708ada1a996e6430824216d9c1a2e095d916dca562b69a06740413b03a800a00188c629580ba04e8c3e09a9f5a3e08c463139292495976a00e960619982da24590e2) (ReplayFast.packedGroup 6 0x3e39089053c0ea0028006231811a45a82f229593fa5818ab61a680ba082993e71c82da1e391c24a782fe2d7814e4a889fa3b7975a528414f29580ba00280ea0019c72470869a0b6929e2d7811a4fe96060bf820a64f878e231916a0bc8ab6370941e15d99523d59c763398cfe1718d863a290e2107929a45789ca2c48eca65e413f295811a03a800a00188c602e815a7d9964602c85ba24681e256c813e581814e3e185a206d948e6368c3e4a891c21478f060be9efe445906e734967a1ec921e4a7820a633414f01e865e04680ea00280062318a5602e8aba7ca832e44891165bf906e389822610781d60419a3253e91c269391f904fc65e00280ea04685ba438891a02c9646295800623180ba07d803a5b294fa4a88c3e3078c2647e851e3c18cf261180667bf8b5204f910e44591c24c3906e52c8e763e1814e4a741e300280ea04685ba438891a02c9646295800623180ba081861258191fa19981e23e183860fb85a25238f364a88c3e307963a7d2929e33c8b523b48e765b08df1078c66601e8aba0788c464a8857642a9a1a3af841e2368df5078caba199807a37e911e44890fa5bf8e261079a1a4a889d63c092d9056ca56046800a00180ba0208c4e05696061998abe6d1911e448900642596fe07e95b2651841e0918f8658f842247e84ea5a3841a105802a00c83ca68f822256482fa078889d108c142108841a0e58d7e642442313585027979909091c6662af9b4644896fe44790963138082295913e0cb926668f891600b936643841fb1998abe6d1910e411911e4018c4e0208a56046800a03a800602e81fa3e1963e0e1824647e83ee4a884f210680320e5827a64289e657d92650fbd63e1769a1624642470e18a5615181420fc94c65c69c7a47083ee4a7921e1f081da17b41fb1998abe6d1910e4c391225bf911e4258c4e0208a56046800a00180ba44f8e26499841e2459a1a43892a24d98f027f3802e4a79a3e34a82fe470415b3138a5604680ea002800623180ba02581f653e91fa05695b219784ea07e8f86108867248783ca1e795b610241fb1978c4e0208a563c28ab244f8dee499911e245900642590e210680324d9415b295809623181f653e91fa313847e1a591b20de928a0918ab22a1815a47081fa487863a0f287ba5e29b4507eca560fd9e3a07e929e1e38ed62d7989e37b46132318a5615181420fc8fa653e92ee2a38c1a4f3423f04680ea1a4823d162c612162860d12fc3ca12f42071a58205176c1462d985d9175cee63a045bb245800a00188c629580b25e58a8679c45a304680ea00280062318a5602e80b252393cd162c58e20444835b986a607d8dc20fd993e18385ba16399e63a7881111fc09607d869674c44670b89889117cc227bf41b7046971606d442307d9d310b6cdce08283f652e42c715795f65c9423f002856a31a9c61081c37a66d42033d08e71066c3a21559011056c13e62c9ee504ec0ea507811a00285721a89c61046c00a03a800629580ba04e8f8204686a21d182f205689fe2808f8670692a1056c0ea002800604e83e60468c662318dc230e8ce6295817e58180ba1d182f21a88f820568f8611f9c1a684986a4a895b23af8f3e14991e60669299056c0ea295815a56c82024a88f0e3e08526002800604e811a05f96060ca80ba1d182f22ad80760f98c662318dc230e86a208f90e27f993ae41d915e4709fce4a78d1608191fa801921d08fca5603a8f82149800a001813a0f9811a31988c63708c3a339817e58180ba1d182f224588ba34692664a791fa37587ae67d8f95080c0ea295815a56c800a001813a046817e5818f820ca80ba1d182f22ad80760f98c662318dc230e87921648cfe43891e64a7962e4cd9dc5056ca5605692a203a813a0468c6600280060f997e2295817e5818f820ca80ba1d182f22ad88c63708c3a33980761a891e6038851605e8faa441937608090e20b19db6352929e3288f2a08f42c73af8ef608fce1a3619299080ca5624588ba499929e3298ede352415b04680ea04e86a23709c76361800a00183e631988c630e8cfe4388592295817e5818f820ca8ce602e87460bc8076175929e4a68f962d58eca0b1411b09a8a563e0813a02e84223e1821a495811a27489ea1fb411b02e8a5604e826a1088f8608692563e0800a056960608f92a21c395b20468202479421b002800653481b5080ca5603a823e4a88f8214580e204e8692056960601b80ba00280060f98abe310820205e8f9e56f930244588f637b8dfa00b8ed218f821a4a7921e0758dce52e4203295815a5818abe08f92a23e0851604e869201b80ba1088f8600280060b8830e0bd841e470876a531820247e82da438808a3af8ed221687ea4a742db310891620692664a7886e3298ed233b999108fca5603a815a58180ba1088f863e0800a001813a0f988c6164929e08f923e117925653482d9117c326198806e2958abe784911e448936a42596fe08a801e00b816a05e88e613d898e))) (q (q (ReplayFast.packedGroup 5 0x23180ba03382f2046951a3e183e61a78fee4a889fa05f826a31080ae07d806605190e23c08ab20669f1247e91e637b8cf21399619014ca5604680ea002800623180ba04f826a370916a0bc808205395b2056960619680523e1963e2b29ebe47082fa07e92a2312851e052891a43882224a798a2081820a47e921e1ea8cf204d84bd088cb6213042072b28dc23c98b6a34597fa3ac8bce1fd8b2a38c414b14788c629581462d986be0529d3648791fa3448bfe3b8929d07eca5602e800a03a800623180523e1813e09a8dc22b29ebe470811a58f814e56c916a0bc8082056960619685da7068596246867647e99a648787aa47981da17d405329580ea00280ba001811a04f826a231916a0bc808205395b205696062ad80524a88c4a44281e327e851e3128ab619680820a2405303a8a5605395b200280ba001811a04f826a231916a0bc808205696060cb865a370976250781e23af8ee63bf929e4a68cfa36193727a68e1624680525f541e3295859647e84ea5078bfe4878676082993e5f2878e3398cfe33e90e24a781b72d58e85056c8c6295809607d86a616d8ada53e82420b8834a47e848247084ea48787aa18a83ca17a8bfe4148ebe40197c630f8415053c0ea04f826a295811a002800602e869a0538f8658f83860fb8aca2868f5a4a89a7624690e23cd8a9e635958e2c18b2a4a791e62d4841e4a68cea1d08ec63288e7644b8e55053ca5603a811a002800604f826a4fe9606231916a0bc80ba053921e18d815a47e83ca06d92a231284f21028ffa41185ea1ef87ba4a78d2a47041b729580ea046800a00193fa581869a231916a0bc8dc202e941e6549c765c88cfe361929e24690e24a69a422d58eca06d415b29580ea046800a001813e09a93fa58180ba053921e18d88c645a82f22ad869a020854605085960fc9c7a4a8929e3128ede05681e224690e253d89522538b560fe9fce06d850a457990a5bf87661228e26214844e10787e20a541e329580ba00280ea00183f204685460509c7a4a7813e09a85964a88ede4fe9606231916a0bc891634692667a5983212d91c21e39e2e422415b29580ba00280ea00183f204685460509c7a4a7813e09a85964a88ede231916a0bc8c4a4fe9606053921e18d815a24690e22d581b60fe95f614291e506dc2e20db84ca06a841d056ca5602e800a03a80060fc811a151814271e929e04f826a16592a23b793fa58188c645a82f2245814a34692662d4983212d878e) (ReplayFast.packedGroup 4 0x21592c61f79225014ca5603a813a4a880ce581800a001811a0149f5a02b97060f988c602e91c204f923e0be814a053826a370916a1a88c6658a8c3a0bc9c624798ce6135853e47e87aa0568d2e05f929a3be872e328935a20d417f3618db9056ca5624588ba499929e2798ca63b89809053c14a29580ea0339606002800604680527d680ae5c180ba470813e48f82fa04e92a20f988c63c1814e7d985ba0868c6a4f390e23e18aae2759f2a2d69d09053c07e2af8c4237d911e44890965bf822608a81d600b8066564814649d414b29580ba04f923e03a80ce581800a001811a0149f5a02b97060f988c6185866218b826a4878dc2319820a64f94be0f897ca1628e9a6a3413f29580ea02e800a001811a0149f5a02b9706470813a4a880ce58183e615a87ce1a49c6608f843a479826a0bc8c3e3078c1a2af813e48781da18f8dfa443904617b878e1ee983247e413f0f988c6295820a79f957e4f282da05191fa1e3929e4388cf213989ce2d88e8a50f9e7904ec0ea295800a00180527d683e60468fee19b8692185813a09a88c616480ce58180ae5c180ba470921e4a7923e07687c217b905a5539f2a7848f862af821a7d940cf03a8a5600280060149f5a)) (q (ReplayFast.packedGroup 3 0x4b0811b3678b2237f40cf01480ba4778c4e27a80ea00282d245f88c20398cfe03391f20ee8396141811a491865e44f9bd24ac83025cb91ce049c1525c7411b01480ba4a181be45f8a924ac84523bb9b2e4b040cf03a82d233f8c4e27a80ba014917e23080e64a180ce491851a197913e4ac972e0468672489813a2708126055816e4808f9e0f293127c8413b2d48b762dc91ce4b183021e89895046cae6197851a06f9bb20b8836a6f4817a46e83923e7936a44590727bf97fe3af92c23678cbe0a140cf31380ba014917e4a186962a485621d992b2114913e3af8ed618e80af) (ReplayFast.packedGroup 2 0x2e91de4a191924af917e033925e2bb827200e92264ae863a14889f6311813a4918f0637c911e43e90ae5ce8d4e4ac830233982cd04ecc4606f86962a49bb24ac82e23c09e5259740cf02e805245f9286477891e00288d227a8c4e22380ce4ae852212592b22a492461978f0669f8c9e))))) (ReplayFast.packedGroup 0 0xcf0b48052))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,133),(20,56453637),(34,1182775344209753813521),(35,4903897250654329868),(43,1211032610323840909769782),(46,60123653),(49,7508385777398417),(51,2290662792778139045893),(58,60385797),(59,1182342118895424643592),(67,60141061),(70,8917136660589209),(73,4295357650462916231),(87,1118067061813741113861),(89,605063439487972812266504),(92,2584131868962437992453),(93,310085794481991161854566920),(102,6486385953688721),(109,310085766685774263609221152),(114,4349645276599110792),(116,60139525),(120,1043991009960831234565),(123,605580977116038354471941),(128,4566420530834539196),(135,309943947955240559853186053),(140,8072710926455431),(148,193801854014407298362120200),(149,1182775345447247815173),(150,8776673212248069),(156,7508108479115911),(157,4620181839072576145),(158,1117904333679840473608),(159,2227000789639665619591),(163,4403444592080415389),(166,3970674886937228428),(168,4402140773552581268),(169,293094636578083207351906824),(174,3844152228502119048),(177,3753797383767789703),(187,76813130454343173168954574379016),(188,56463432),(235,8494923121777309),(236,1140206336981902295327249),(239,572367163170166472450565),(250,4403020795171129501),(254,2310319203753958960),(276,605580814739611006013445),(277,4294230235500321927),(279,10458570871046697),(281,7330463519359501),(283,552282682331051465917096489),(289,4349789526575636141),(293,2183724729836507141),(294,552282682331051465917088281),(295,1182775344207470273029),(296,31359244313393619946977465850063838265356),(297,572450462383017648464392),(298,13378874293649965),(300,3735782709440878728),(301,3027305073305238909445),(302,18768753356326),(307,4294229753524472974),(315,2593482011947517118472),(332,1154671614933212355104),(333,13378874293666381),(339,2226893230530999160967),(350,4349645483832332935),(353,581400646185708624670695564),(369,4618489270963878545),(370,7507215260148900),(371,25682590875),(373,2291705569255391775),(380,1781292982574035031314949),(382,600784534862924848833029),(383,1178124106588852766993577),(386,2182456438329451013),(410,8495198269415941),(416,2365749661757349394605),(433,552282672891788740403665413),(434,7508384699202193),(437,34157199027),(438,4060570129229225096),(439,128939457112802505686362888197),(441,30794629125),(443,140139097317165516891398087176),(478,605506901028722023080453),(484,8777494382858887),(486,1135548714669354949615756),(515,15764730252441),(520,406702480396884780450220087304),(546,3478798815799460237317),(549,3248882739299039068189),(556,8775570232257672),(559,1118067450560764997680),(563,2143955224367961578697),(568,8916307727173789),(572,7226632426562183),(585,41610126066747955628518688312010764),(586,223401639262018501750334765965344),(587,605580687933480825528840),(588,158730062685055887193254412296),(592,8493684549296775),(604,1967844948510819815559),(643,4349541927077892743),(645,557170405592324924921668161),(654,13378805576292444),(676,7931146920080007),(678,4349542752518509191),(693,8597655505631781),(710,8492100783514247),(716,3753199249445429895),(721,4060746396836635271),(722,1028192453699493392529236488),(723,2953789367692157800992),(731,4493092166014675079),(737,852635224155434749515801093),(751,4493092168835084935),(753,17138985542279),(758,4493092787308536455),(767,1181764530731390620192),(801,8777498686231238),(811,4493092100113769095),(823,4493091959453590151),(839,4493657115153748615),(841,2300806484363245073031),(854,4060571300547336327),(862,4493657940594365063),(870,510865520057759549362181),(876,4620675177265590455),(882,4493516374163137159),(911,24069879963),(918,591339711543583424411660),(931,1178096219454773731332231),(966,8989431165198025),(988,133862245597815040638895263749),(989,4133228407207318151),(1003,4566420529896315549),(1004,8777500836076233),(1043,302690235968885524808339461),(1050,4494080429548198545),(1063,4349542752518505105),(1079,158691301353083767391436148741),(1087,7931145307372177),(1098,557170405592324924904849937),(1103,2183160404952240645),(1117,134),(1118,8774195175836836),(1218,2594077790089537404945),(1225,4566137747500276384),(1236,4566138503952695989),(1251,1118066428082328449544),(1269,2510201128705979326981),(1272,1634412321940763060232),(1303,8918789688486557),(1319,4349542134177176265),(1369,1777393228649253882853944),(1400,4349648304557335176),(1406,3913020059525054485024),(1411,5352567196915612165),(1444,4349541372750275207),(1503,2953789297324352356369),(1523,1037863712466391569327464968),(1526,8918787543113888),(1540,4494185706175170708),(1541,1192327864986584646510740),(1547,4060568822484637832),(1558,3970674404827149452),(1559,4566419704723385016),(1563,8071885486641817),(1567,9022690719511185),(1574,4404008918575321764),(1577,600781533956724311412781204),(1579,8916307721663628),(1582,4620603911946201757),(1584,9023790901443225),(1588,68613),(1595,7731841642639427592),(1598,4493657115020595857),(1603,4494080153461537433),(1607,4187409724580630663),(1610,9022689779200657),(1611,8776398099811524),(1617,2584131728224546983941),(1622,1182847403042763194385),(1627,2510182621793365528581),(1629,309943947792865304359741445),(1638,4132523340531573384),(1641,4494080566986365585),(1653,4620181219113786025),(1656,8777500296829609),(1658,4132522997878968972),(1663,8071333979443857),(1671,213149250945351566154272773),(1675,3970393408738240657),(1686,8493544427823751),(1689,4602342949426650790),(1711,4619617166963344025),(1720,4187410343055925895),(1721,9024343209513656),(1726,9023790905373329),(1730,4620462900787900569),(1732,4185826427298984593),(1736,4602448433022857385),(1737,8495195175080583),(1760,1182774782155174998048),(1782,1182774781259798560785),(1784,4903897663780430344),(1789,273595652697182890684059653),(1812,3248936712125018054176),(1814,4493657940996493959),(1821,8777846453797560),(1827,458882216251164319556104),(1830,4404008434314610852),(1841,2953734831915554322969),(1843,4602449121161097400),(1847,2300463507312030861460),(1850,436413154833489197178923524613),(1854,2731993910986771023880),(1870,9023791438846633),(1874,3483265298955850388),(1884,3396456974464546019888),(1888,4401999692061558932),(1894,8777708607990425),(1899,33346137208),(1908,8989158844756151),(1922,3248936218924258966041),(1926,4602445816977776800),(1930,1206503555752347356446365),(1947,213149334100483589261236232),(1952,8918787545475792),(1955,2079283215540750987408),(1969,4602588756985618639),(1976,8918788083110553),(1979,13378874293663821),(1982,605580977115488191537197),(1983,13238136266064425),(1984,1182775343796366371348),(1986,17143558668945),(1994,13237651998273561),(1995,4132100510400712839),(1997,2510795605644303933957),(2004,4566242681735428756),(2012,4493655049400291463),(2017,605617870357895169999385),(2020,28389480099350),(2024,1088260414038689207887996),(2025,7659221098648078344),(2026,3396510735975716258345),(2027,1117904333680112841233),(2030,2520236346183381180448),(2031,4620530583961956016),(2035,13449243306279503),(2038,1550054110609364576636933),(2041,1037863712394333977575432709),(2043,4060464510084129415),(2046,3921358543432146227205),(2047,2953770860713380700192),(2050,4185826427295572615),(2051,4132100440869638279)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc0812a4ae8f06149826a497827277a9226075863259e87a20a2d3e617b426b1498f060c080520028a5a06f800602e80761258c425ce92b241c8ae659e824207c922504ac05202e800a03a82d25d480060f988c275591ce0c08a5a06f869e039942233f803a60f99aa30e925e47c84d6150807627a80f24808f963ea87aa04a8fde4dd826a4ac972e2b98242075804e32582bd09ac3023c2941a78592262d782cd054c00a247976a50240af03980ea00282d200188c203383e6247805202e86924af828a4ae89f602b8cda47c8ca6145815209a829646a806e05e8f9e3ea930244182b64978c6a50283da28289aa48092b230e8f0224b8d4a18f8cee48982cf37492c50adc06e3109fd90a5c05202e800a03a800602b91f214589f61a480e60b488c20f98a5a06f8a9275592b24738f02095925e31a94826f183da10e824a21a8a7629b9202213883e39c996a4b0890e3e6426b27d80e601480ba01a80aa028817a49791aa3e7886e3108abe1e5415303a800a0b4800623080ce0f98052296891e02e82e20a582b646a832a0bd830e4ac91ce46e815209a42b72a49d564ac830647342970b8805200282d22968006033891e02e806a00f80aa028925e46a84960bd830e4ac91ce46e826b2dd826902bc69203a83e601480ba0e8876615497e21f39c1e30f806a028925e46a8abe7f690964478dee37e8ebe3b4863e02b428b1a480e603a800a00183e601482d2296891e02e942233f9c16623856e62d9b725f892ea46a83924ac806a02a91f248089f20ca888e4978afe138886e41393924b081aa08891b90a1c76e3d2885509ac1c21da93b609a8552047426b1a481c21da93b60b5885204787da1669d49093c0be2829409088c1c20884247146865e6f4423f2b88d921a981be08d9c922f28bc22a0888e3189ef505fc8c233f817d08dc6a62ef42233679f51086c67668e420700f9c6905fd72e049414b2c5873239640d33648ae208640cf01480ea00282d26348a5a04e80ce36488c202e91de46480e605292ba14889f605f91aa08192b22b8821a491865a0c9817a4da90720348c6228288fa2428a6e01180420888ebe3cf8f2620e88364b092c61c2878e0829cc61ec923626c91ba08d91cd088ce162f38dc636d8b524899b9a4b140d302e8052464814a4ae89f604e91de14880e600280ea0b498d2033817e46a8a5a36482064ac8ae208692460c9817a4da90723e7931219688c2247925e034888e312828e1b7841646e81d60f19cc601992c226b89ba7a0421b1a68f5a724420727d852203a80e60148a5a36480ba0ca817a3e68f9e4da96624c0907212d925e2ba8c6207e92461968f0e20d85364b0820a3888e1619d8f12081420b3718db6081d69648941fb364869a6b98ebe3d085364b0417f46492ba27d85222968d9223081be1a98af26ec82e205e8f9a3ea936a59891064dd90727248ebe05f92b20da8f3e46e92c22c59eed05fcebe2bc81be1a99bb20b891924ae89f61488d9224785364b08f123d092c6491817e09c8b4e489417f2e792ba464925e2238a4e3129faa2a0983a3398b0624a9201052c0ea02e805246491de00282d26348a5a04e80ce36488c22478cfe507814a46a817e491851a196832607e92b22b8972e3d49d1a3858d6619d8db632692264b187a608199ca5ea8a6e47396f62f381da0e28b5217b98924158ece3fa92c20ad878632f824e0478299081c05202e91aa46492460c9800a0b48a5a247925e2238d9a0a38b065bd9e8e2f341fb01480ba04e80ce464817e49191de05280ea50782d233f80e66348a5a23089f20358f963e7930e4c481fa2ba976a242804600f8c3a2708dc636d8b5248992c61e98c2d07ec05202e91aa4648326477865a14680ea63488c249780d22ad9e6e5cd81d600a84060f18c3a0198dc6054922607691cd05fc05202e91de05291aa03a941e039800a0b48a5a3648f561a69c7638a9ae67468dc62ab8a5e29a925e4ac9226737886e0ca86360e483ba4e285621d981aa758885617491ba11e859a1b48299052c0ea50780526348a5a36480ba06f86a62bc9bb238a9d1a7338e220b88ebe3d592b24b18dc649180d6489851a4da95f904ec05202e91de01c9191033c0ce01482d229680ba47791924af91aa199860a497813a4ae8522311814a4ac8ade0568df2055911e2d29245056ca5a3b48eea4b18f1a4b0415727d8df269f911e327973a4b082e2053cf4e2c896f5052cc46129413b02e8052477919203a860a49786660b498d229688c233f8c5a5da813a491851a0c9813e4ac8ade5ea890a473803e2708b522dc92c63b69a4504fcf0a24b413b03a800a0b480ba01491de464860a497976a3168cfe19998d229688c2247813a158811e0ee813e4ac8ade3d799ca3598a7629b8a7a3388be21db998904fc4d6039805229680ba27c8aba0ca892e3bb97364b081a606a8d9e1db91ba1778842549413b35d8d6e3af8f5e3d28f3232692b24b092c62ae832a2c28bba5d28a39) (ReplayFast.packedGroup 6 0x868e2228289ae3af83a24898db608292b2047806647c92c60cc81ce0758ca601b862e6089e6e2e89891046c0ea00282d200188c20148a5a02e891e051811a4af8d922f1925e279813e47783e602686a2319817e019819a062843a10d92b207591f207384d614f83923c380fe329832e2ad807e4809f8611892c248d875a089862e489821a1638a6a17442270898fc256f901e43e906e128413f02e805203a800a0b4800604692be2f1925e21b8146296851e08f92b207881ce04f94b622c81e648981d6473862a0a2c7a20a2946508fc0ba01480ea00282d2001811a4af8bc64978c4a14789e6247888e2968d92230963e2b8823e0a381ce46e865a0c480fa06a82fa3b88efa4b19ec64b042fb2968ae224986fa1cc87064b092363cf8b225f69d4e2f3835a4b18b5269191cd046c00a03a82d20018146230805229680ba2478f0604691de0268182497886e2798c420a981ce25c94b647c92261448ca618c9a7d0a9cc4201f8abe0a9411b3c180520028a5a02e891e147865e3118df244790fa0be888e497886e27980821259d7209e92b24b0811a07342fb3c1851e311865e37c911e43e8d42339900610283c6443930e44890da00280ea0b4800605188c201480ba59180b22708b520b692b227b9a7e24d8ba62ec8aba0c281ce75591cd0b6cb520498b7247392c61ec8e7d083c09a05194b6083427700280064f680b209d42d70fa9eea17142cf1db8d9e0ee8cda3988e7238b8a726ff429751082930ee83e90a1c07a199841909dc0ea591800a0018146230805229680ba54f83862b78a3e157819229d8a6e0ee81222f888460fa420f25c869e06f856a0de84b26ec81222998a5e1da85d22149e420a4411f01480ea00282d22968d9231986a200183e601388c202e891e06f813e755943a2bc8d260e39aba72483a236d8f620478cda2cf878662b85d27638e6d062c0ea002800623083e6755869e05180522968c66364943a2bc9aba7188c2a36d818a061cb9227041830029646502417f03a83e600280ba230823e014814658f809a2f180662238c66364962a2b8821a0a3820e0489cc104fc00a001809602880cd03cc14658f86d9013c00a00182d201480ba013813e25080f205f924503cc0ea014800a0b4800601380f202e91dd05fc0ea014800a00182d2296804e0518cfe2309762270813e247817e060826a02e925e4ac92be197913d060caf208d941e1a99cce0d28b9105fc1be025814633f88c22708dca4f1837e2dc81f2016971a0649e261598c3a0488d5e2c9987d04fc13e05f81ce03a800a00180520b48a5a230804e5d8826a03c8cfe02e91de49792b20cb92467c2818104fc17e07380ea002800601482d229688c2013976209a80f202e91de49792b204f81834af866644f413f03a800a00180520b48a5a230804e5d8826a02e925e05f92b227881ce2ad80f2477807a0518cfe2708b52364941e7c2813e491865a06191ba07082760ee91f214085324b08f3a1e18b3e2388d76399859a1ba98ae060829109dc5660a18d760cf8f222e441876518b0e653417f07380ea014800a0b4800601380f25d8814629680ba247817e06182e247382fa0b9924646e85764db8f5e09d41cf01480ba46a418724780ba03a805200282d2001804e06180ea00282d2001817e0148a5a230804e5d8826a03c814602e8912477925e47392be01e886e1998abe3138dfa447912240190965bf88ee089822a4d3889e076802a46e908610684120738f660f384da47c42871598b3109dc1c22c981ce1da83ba338829223885ce21741872968d92061426b02c9a8a3169d29061d41e5d88cfe3d481861598d75061c14633f88c25d889c2507813e2968ae205f8f520838e1609d8d7630c8ce201981865f6413f0fd8dc626c40f30518cfe230976227083e650885723fb89b235d86a219b8e92378404f01380ea033942200280060f9805229680ba464924602b97e204f404f033826a03a800a0b48cfe00183e6230942230e805229680ba013919246a925e02b832601d86a2364820a1e48dc636d9d1a47c92264b192b2143862e3b9956e03c426b03a800a0b48006230815302f8151013c0ce01480ea00282d2296800602e891e5d4804e02b9191013c3e62309d561a799aa33f942230e8d922bc823e36d88827248b920138d62270413f36486a25098f5615b8db67248d6a0a18a5e29a876e4df86d6174412b3648c661a883e65d48af208d843a2139c9102bc0ea00282d200188c2033891e01480ba02b92464af812a46a806e198826a0a592ba1c38526497813e5028a0a4ac4297198832601b80e603a82d223083e6244805202e942233f81520728c3a49791f227a886e2af850e03c82ee5ca8f9e4ac911605f9e1247392c60768dd2489426b198806e03980ea0b488c2244805202e803e02a925e21b870e2af82ee4ae92b233f817e5cb91ce2708b522dc92c63b687b26279e1104ac0ea00282d200188c20f9805229680ba1a7975275591ce)) (q (ReplayFast.packedGroup 6 0xe6818646b824e6ed922a46f861e0b1c0fa06c8879061cc4a0e6886e0438be606b864e21e90a616a80da03e84d640e91be425836e12d939e58f86e5055c00a001818600280060fd815649192ba2fa800a244927e001891e2308a5a0b1925e09280be019820246a91924ac82f61c492bd0bdc3e61ab83890b1c3e60f391920b182f60e4839e47c855245e92be0ad833e46a42b731082b61958abe7c642c729681ae06c91aa46e80a21aa80b66ea82c50bdc3ce46480e6279886e244927e296887a3da86163e682f646a80b64af849618992b24898ae60e092e502dc0a20f9800a00194ee02d42f7230865618892be48994ee71c83ea4738d1a0bd96ee48043cf002891249f9c664f682c74af84964ac4157002800605581870fd9211055cbea00280060fd82c6039891249f88c206180064918a5a4ae91de0e68522103925e056815630f8c466f192be21a9bb646291b9055c5220e68156429415b185861e194922647292bd055c91249f948202985220e689f629680e606981b246e9bb60f396724af86164739bd20c192b20568155103c00a244927e296800624788d221b8c4a223840e06981b246e9bb64af849644e92b22ab814e2c99815103c39a0018f6a6328ffe185861e194840e48992be0f181f20be42c700280060b183f729580190b1c186244927e247924629692ba47791920de839a025822209386c64ac922627b861e104925e2f196464af83f60b18c463c084d67be91f1104c86e125887a4af81a61ac8b6d061cbea002891249f80062308186039801a29592124ae91de46a8fe60e6864e14881ae0ca90a621e92b23118c4a21a92be4978a0a6a14187002891249f80060068a5649192124ae919247791aa051839a19381ae16a903a410900655385364978bc659192be31182861048df213584f20f1815a061920114dc00648481ae193839a16a903a425886e31284b621e90a64ac80da135963e35645332c9836a5bd44db1a38db1130c0a20df84bf05197625e944b31bc99063cb8de1048c36e0489d3a2129b25129cf522b88e15128c0962bc81ba0d8823a59c805a5878b91120c6b61bc848210e448b15c80a21ad8c8a2bc97de1bc848317f805a29f959911fc6b63d49b0911ec0a2508800a051976215c819e718822e11842972fa83e602894221ad918e0a544632309a21113c56e1ab8f566b28c06758441f1ad94ee04743f752080960fd819d0b4d762025800a0b48146001891e10744232b981ba2c9836a5bd8a823d48f4636a441f0df80f2064856604881ba6ea8b264f19afa07c8f521ae441722a8a12203440b0b894610fdd71a01588a229e88fd0fcd72e3d78ae678f43ef07c997d0fac3f655c43e333f9f090f3c3666e943cb06b806e0ca9bf50e2dc1e6dd8c35061c8c23469c7a7a58185092c0a6092433f1aa80a256040b702d82950c3d4ca6f142fb371997d0b5c6b22bc9c910b3c09a80342bb0de96350a5c3c210d427707995c9093c0960de81f219f9635092d51e1aa8bea0f99b7908fcae23d686b20e09bb229c96f5053cae60e0814d089c39a1bb420f06b839a148820d088cae60e0800a051963e025901a0b181920489e3e211817d083c64e6324203002824d04fc72604f41cf0e6864207341fb0e681cf01c9bd1066c8aa61b418b22a887e6f1417f06e8362092411f0268be60f9811d052c39e03f8ca63dc40af03f851232980ae354412b0e680cd047c4361d38439046d63e026814600286b60df80f26ea8192155812103bc32e1919461033c51e73e40b32b88d822c897da2a0837207140af4059031019c09a0b4951e59188aa013dd2a4cf400702e805201392ba013805203a800a296800602e891e01980b203391920f980e602b89f63648c6604a80d25f881ce4ac8cda47c806e0ca8516329817a3e6966207e925e4138d9a4b08b061db820102cc066013805203a800a0b48a5a00180ba24780b24af9c663648bc61a68bda03491de49781ce4ac89e62ad84b6423909659890d603b8ebe3bd8ede72492c24b18a5e29a876e0b39d4e39985d21579fbe16640ef1a68d9214d9e0a4b091ba3d082d502cc06603a800a0b48006230805229680ba24780b202693da08381824ac81ce497807e12540b301980520028a5a00180ba4778c4602c925e21b89e6020827a12581ce2a492b102cc05202e91de311800a0b4800605180660138a5a247964602c82760ae92b20738f0201e86662ae8df244891125bf9662389853646e92c21da836e5108b3e367819e33699f20a5406701380ea00282d200188c20148a5a02e891e491811a03391920f980e602b89f61498d921a88c66019888e497886e01d814a4ac811e3c3833207381de2ad8faa65680ee5be91064b091ba2c1893635281c2088878633985de30e83a2381942d052cd922b8828e61791ba05292c104fcb16396406703a805202e924604680ce46480ae31986a200282d22968d9214989f603980060f988c224790ea02f8aea5029ae6707886a) (ReplayFast.packedGroup 6 0x46f8bea055919603989ea146823e46b81921b98ae614c8ebe06892ca5cb8f5244a9dae31381cd068c9ea19080820e6886e2448c4a068822604a889e403908255390be37c8ac1064c0b614689ea039800a2fa886e0e6808219082c646f80060068332035913e0738f9a76b8c4a4f792ca47b86fa1c9871e4b491f62cf8cca3ce9be9055c00a244927e02c8bea21b81860e6808202d86420b191be001801a205814605586e658f837208491ae02582d22b9853206492ca3af81022798c4a02b91f5084c86e0e6808202d86420b191be0028bea05586e60dc80060068b2658f81ae08f896616a80fe24e893e76b904247d9cba451906a4b492ca3be8e49055c00a2fa886e0e6808202d86420b191be001801a44f9dae04891ae02581ba0d88af25a7967208e922a47481d60c287a217b904a41193de41991ee20b871e4b491f62cf81021d8412306b832e2ad9dbd02cc86e061839a02080b619082c6002800600688d2244927e2478be622391ba02c9192039887a08f81a646a81224ac8ae61088b260da85324ae8a826ec8ebe3128e0e04a845e4af412314689ea039886e0e6808219082c646e800a001801a0cc80d644f81ce3e692be31293de4ae91ee1be87261c792c247c8b3e3ce868102ccbe621b81860e6808202d86420b191ba00288d2247888e001801a205891249f814602c91aa02594b606e81224ac8ae62c985326ea8a8238386b9048c91249f81462f9886e0e6808202d86420b191ba2308b9e44f92be2bc81224ae8cfe5d8941e12889c1048c9e202580b619080820e68c4a1478f0e42980ae51f81a606c91f232791ba04092c20d896722cf876102cc00a234891e2238642020839a001801a21b821206b823e25985aa03e893a24f92be40f904246e96fe45180ee4ac963e2c980b22b883722f892c23af8e4902dc00a00183f6001814e048800a244927e001801a088818602d81562f99262066806646b806e465415702d8222061800a001801a0489246497824a01991aa01b919102dc222061800a001801a048806a01d807e02d8be60bd91ae055919502dc12201f807608881860028006006891249f924646a8bea70591921aa80b64ae93da093811e4af92b24898c3e3c086260aed96237c4223048891249f808201e80720888be649891ae1059195088c12201c807a020800a001801a01a891249f891e49191aa4978bea464803a52088aa2f1964605682224ae890a4af99724ac8c3e3c09495061d1de2f991e1055c6aa15a833d048c00a00183f60018122053c14e2f99215053c0064844123053891249f81562f981d20bd81864789422283844e4989dae21b812246580e60ae83920e79ade47d91ae74e8ebe3d78f6e4ad42bb15b81d22f982ba46b80a21aa86f2268922a016862658d918a0d991bd0aec1ae1958879048c56e002891249f891e051809a5d884be0488195061c1d22f9891249f839a061926200e866a316976a21f8a9a46b91966f092b606b864e2ab9c8d061c39a0748be621b818646580e608f91ae6689dae194918a44f91be0fc86e5061c86e0e681d22f9891249f9762427894215d92b646b8ab606b864e08f846676f4157053891249f92462fa88c233f81864779c1650883e662d815246a8c3a4ac925e06b8ab621b82ba464832a0db9dbe739822a0e491f23f281564dd92be2078f6e4b08ebe32f8ff10dbc65618892be37192250aeccfe23083e630e856e02683e25c893863784187002891249f8bea2308006006839a061925e00e8c5a5da91aa09a81ae1939192039823e21a9bc22ab8ade0adddbe0ca92b1061c39a002891249f8bea001801a24788d221b888e0619192039823e46a815a46291ba6ed84224af913e4ac423f0e681ae1938879061c91249f83e225092be25991a9055c56e3229da1053c0060558be604392160558be604392ca0bd81d2244927e061814e498819a08c8d1e01991ae4ad9dae1c49195053c186074810e2f9891249f886e27982ba46580e60ad91ae02886aa7cb920613f823e76b8c4212586e60539baa4b49c2646f423f0438be676c823e0e791f50adc9e621b81d20438be60ad9dae76c86f647d83ca4ad42bb21b8186074810e2f9891249f809a0b393da15a922a4ad849676b86ae76c94e655a91f60e4805a03f82ba46b81ae18888790cfd56a01682b90bdc10e2f99249061c1d20438be6244927e061820e49891e222a839a14882f646b825a06280a676b8c3e596865210692b64038f025aa42f7148839a074810e244927e06b864e3f990a60ca8c461b98d7a76b420f0438be6244927e49891e246588aa0e684162f1809e591947a46b9dae2ab81ae1958c4673f8df9061c1d20438be6244927e21b89e606180e6478839a312852208391ae08f9dae194849610686e6403814e4419d724b4423f03981d20438be6244927e08f9bb64ad91be06c831e4e44187074810e2f9891249f891e0bd9dae12591e246581861b9822246b42f721b81d20438be64789196))) (q (q (ReplayFast.packedGroup 6 0x244927e02f8be6074806649891ae08c8d1e4ad9c7e76b40670748be600e8036498806646540bf00e803602d800a244927e2478bea46a88c206b864602c80e60c9806e49780be502815227189ae4ae846214981d605e931a08540b3296803a00d925e019919100ec03602d891249f886e00e80b22f981d203580a246580e627a807603e9dae19281024ad8ae6049811a4b2972e0ec817a3e693de47b87261c892d246f8f4614c41270c0831a4749b9e46f41032f983323c28ab25e38df630f911e4da817a14384f647d991e48140fb00e80b22f9919627a80e600d80d602881d221b80b653b86b603e92b611f9ee26ea92ca4b4813e46f40fb03580b20748af200d94ee00e8be6465807602880b60cc80fa4b29792116848247d92d2135904d03ec03a02c8be646580b60cc80d600d94ee07486b66c28d8a2bc9aba03980a221b85260778f9a3f4890e03e92d246f8f1206e8de607c9599035c0b22f980b646b864602d803a02c8be646591ae0c981ae01d886e00d891249f9ce647d80d64b29d3a3af810276b8abe66b41033af83263d48f3a4ad92d22ad930a03b40d702c8be600e919601d886e46b81ae73991f602d832627a80e607485261c381de5cd9dae3e6936a2ad8d8a4f790724ad91ee7d087224b48fae46f40b300d80b6244927e2fa88c20f980b2191861a19291aa02892264af8dc652d94ee26f8c3902cc036244927e2fa83e6230803a02d80b20e48016008839e46491f227a80d646a80a275591ce0c080fe4af81024ac811a4ae8cfe508855a5cb84b230e411b14981de3108f0629241033c2849611492ba30f959503fd4ee6ba40d7244927e02c839e47c839200d8bea0f988c202d80d64ae8cfe508855a30e843200f80fe4ac972e6418d6e2708ebe3d18c9a0b692c2454872671340ff02c839200d891249f80d64ae94222fa83e60e791f2156842e2308cfe30e80b600e91920c98022005886e03b82ee56f92be41b820a382882e3fc8cbe4b040d702d803a02c91920c989ea008802a0058bea2968036149870e07797364af8f9a4da8aae2ad94ee4f790724ac91ee7d086fa1bf92c248d8f3e3608b223859d4e0829ffe4b140b3002891249f8a5a234891e223803a21b800602c80d603f91924ae92b201d84220b191b903fc91249f8bea23080360f980d60289d5602c8a5a00e886e02d89e646492b247380e601d85262b983020b1817a46e936a0da853241c92e63af883603cc7a248940d700e886e46491aa039806e06b887902cc036002891249f8bea0f988c200e80b600189e202c80a275580d646492ba47380e601d833250882964af8f0a2ac8df64479122443936a436904605e816a78584d60ab82b21bc85ee48940d7244927e2fa88c200d83e602c80a275589e2296803a21b80b63c3919247380e601d8332095852621e817a4af81a64da86b62bc824241c81f2519922502cc03a02c807601f918502cc0b602bc12246a403b02b839e0e480b2035803a00d809a02d891249f91ae47d855603c843e04092b676b864a3c28ab25d591ed02bc0b207480d600e8036026886e02d891249f891e46b80fe185861a192922a76b81f20f79f7253b848a362811a2bc969e0909b1213585566c292ca4ad9aba0d281a648191f63af89e636f91d205280ae4b588de33b85d503fc03a244927e02c80d646b81d200d80b624780fe46f920e40d90423f5954e03e92b604684c258f8ae676b92ca2858c4237c40fb1c880fa2c3832265940ff244927e00d809a05180b60d884be06392ca47d80fe1448ca61c7903255891ed035c03a00d809a244927e05180b606b864601f80b203583920e791f6155810247b903e5bf80ee4ad963e589819e47482e2085822a0768abe48a9f7276b41031be87261c892d246f8cca0408491035c07e19181ae21b81220b1887a4ad91be036963e60b40b32fa803b00d809a002891249f814602d80062f988c20f98462075803a46a847a52d841e75592ba48992be473861a1e88f06310965617b403b00d83e62f9809a244927e051886e02d81ae191807e00e92b202c83920e791f2155843231794ee4ae92be27982a502cd63e21e82c6036982e46e403b01f864621b89e22ad80ee0488fc20e4839e42591f223d8556655403702d800a244927e00180b200681860e68642055803a4988bea46588aa0398072146803646b825a062880e76b8c3e2718a0a09183324ad403b05580b606186420e680b2244927e2f988c2464925e0398072146803646a803a52080a64ae89f603592b2282890a30f8c1a07e81265a840d727d851a01c80e62f986420e6891249f83320358f0e0738f9e4da8c3e311931241c890a4af840620d89aa0f1820a30e403706b832600d415702c891249f816205592622fa866a08392c9055c0b606186420e6800a001801a02c891249f8be6230925e45a96464af826a4ae8f063119efe447911240193de65c80cd02cc0b6002891249f800621b801a061839a02086420b180b2) (ReplayFast.packedGroup 6 0x49783e649f86ae0479b7a464804202882fa46a922606b86220ba92b24fc8b1e3d6814e6c88e2a4b092c629f8ec633a83524559036169873e1ce91ba47c8376644435339e8e761f08b52473835e2f542eb06b800a001859e0068a560c0891649f8ab60ca9462097ddbe5938fc105ac0c253b800a001859e0068a560c0891649f91762f98d8a2219af647d839e05a9262097924a144871e0b186b60b49bbe6c286e646f81b203d85ae40e902e407930e40c82cf0738ca24b58f124b442c70e78006167800a0068a560c088863628be6245927e45d91ae19181221b993f22c7981207182b24658326112425f0028006167801a2958302245927e2f9816a49889ce22180c253b8d8a6bd91f60e7917634d86f60a086ae1b991ae06b8ab60b191962938516038832a5cd825e188920648a85fa4b58f2a36f83a50b1cbe602682ce15a922a10e86225d182e276f416b2f9859e002801a29580060c0888603094ee3629af647d839e245927e45d80fa05481924fb894a46586e62a0851603881a605a89820ca833246b8282492416b3e58f9a4c393de07385ae4b5871e5889249030c006167800a0068a560c082c60308bea4af8c420cd91aa05a92463c1864a37c834a44492b24f78b1e47b86fa1c7872247c91ba0449ba105ad176167800a0068a56310833646a80a20f980060c0891649f89ce1aa826e6de919230783ee48986260d292b26ea838246e963603781d607991ce04b82ea05a8f963e68f9e41193de44585ee55991ed0d2cc420028006167801a2958302245927e2ac8f0237b911e44490964f7936600b8fe1030c00a001859e0068a560c0891649f89ce2f99dae31080c24928f061928df2447911243e93de4b791ee48186fa1c7872247d91be044852a67a40c345d8be6167800a0068a56310833646b80a20018302245927e27380c21aa91967cb920613f8cf204c833e1b994566ea838246f96364b980de07581e648a816e47486263e587ba7e4433f3108ab23c0961a37b43370028006167801a2958302245927e06b86562af8dfa447911242593de3f895910c0d26e2f992710b1c59e002801a295917624582c62fa925e4af827a0b7826a46a948e46487124ac42c7002891649f859e0068a5645d8be676b888649880aa5478f761b98f020c0924a192830e46b82ae46585260cc82c647d83aa6bd833636592064b49fba6f8430f2ae81a20cb85e10c0c59e002801a45d8f761b98f0202a88862f9891649f8a560c091ae0ab9bca48b86aa46591be47d95ee06c831e1cd839e4819be20c2d98e16b4303167800a0068a5645d86562ae8f6e37d9196448856a5bf937a57f42f728c837e04285564e742ef2bc86b602881e6566963629e8a720d4879909bc56a09b42df31a88b602a8eae4f342db2ad8f0e0cb89310b4cd8a22194ee6bd8af21ad8e226c29bbe0288be63c98de607c83de5a7914a03f8bca0458c0673242c71c7992658b41ff3488b8a37987fe0b784d238f81fd050c53e05042b30268a3204183725639a3250d42831aa80a22f98d8a53b8af26c296226ae8de6735884e4b9425f1ab9db253b8d8a22189162f983d614e9f2e4ba917a3488c063ca96221f988622158a5e25b8282045422f1d2825d050c0a20f581427c4956a08b95590abcc8252082a728a9bc10a2c0aa43a806255a427f32088aa284804d09ed4823ab426f1aa837a71b426b22d8c6a28a804d096d3ee3ab425731983e61ad9b55092c68e07c8af20e08f5a52b82062f584da0118b9a34887da0b2845618086e2134423f18a8bfd08cc9da7f940930248279089c9da5f3422315c9a09060ca5612240cb0328181082cbe608242133b783f9083c9163a341671438165080cf067c041fb0c193ad013c0aa01341df152827d073cede7f340c30309999068c6627ca419f29588cd066c9165854197000826d064caf6716418f2919069062cc56733415721d9c99054c91663e414f2b8985d052c916527413f2be990d049cb3e62e410328b932503ecbe657c40e75838129035cb3a57940372f98a5a001803606981ae06c818649b919246e91aa2459c825518b3a0d89a2e025927e49792b21be8c4a03592be19493663e291ed035caf26ed9bb259c924618591ce147812a0c28f0e4e640bf3838a8100dc59e2f98a5a0018036061926e464839a720925e31280b64919a96056920213c90a502dc64214790a502cc59e2f9803a05693e1019c87222d830d00ec37a1ac9c6d00dcbe646480362f9803a46a891a2f9818608f92be0e6864e0368c4625990a649784d613c8a2a0278196050920100ec0362468be6296803a06191aa49f925e0e6864e31285aa429903a147909649195927228ab64ac403b22d916900dcbe6001891649b4007634800a00183f6001814e244927e00d803a01980b22f981d2066926102cc0b200d8066028803a02d800a244927e2478bea23083e6755925e473820250281524ac89ae4ae846252d852607592261868289019c03a00d80b6)) (q (ReplayFast.packedGroup 6 0x1d819e65c904240d906e066419f4978be6498419b295891649f917600d801601a827a52088725478bea76a9bc61b9889a3c0819249285260cc812a7d091be4b48d966ee419329586aa09d95ee474920633c907d05ac11e2f991ad051d1922f9919504ac31a1c885b1030c59e03080cf001800a0068a560c040c303380c200d859e002801a295818604386523119972410954e37c8ebe3c0992a1b992b1043ddae4af40cf030803616780b62f980cb002811e006807a295818502dc0b6061807a46b40c300d80c203298d22468146001806a033846207d8301033c00602d8301032c0ce2fa800645c919a24688c201f80ca49340cf0018be60749176467891a01f827e49440c304380ce03091760028036167801a295826e49792be4918c421928f060ae410f030859e043811f00283f646a410f03080ce00d807e0bc925d033c0c216780c745d800a006826a2fa40c345d80360048be604381d222180c209b82ae4b3926249282021be871e67f91f5030c10e2f98036030926201f91ad030c1d20438be6245917600d951e28a8f7606786e62ab92ce46b8f02195975665c40b70438be900ed20213991f100dc59e001800a00691762958302245927e03081860e680c600e8bea03391aa019925e31289ce00d8522047924602d812a048c02e007900a426950a208411f0e68a561679bb605680b346e81b24294037167800a0068a56030818600e917603180060c08bea03391aa019925e312839a464803600b80b204740cf00e8bea031859e002801a29580c2061839a0018302245927e45d81ae048919200d80ce21a924602180b6312925d048c64e16a902e4c3903a401936a2958522429840630f8c4a0f1925e22d88724fb9c564ac81ce10992c64808db669940cf167800a0068a5603081860e681ae19385aa40b930e40f96fe00e8bea03180060c0891649f91764648036722886a4ac81ce4b180864978c4a51890a60c582fe13c850a46e91ce480812247c408753293ee0a9403b031859e002801a29580c2061839a0018302245927e45d8be60219bbe46f81b200e919614880ce492864203ed96e663920d033c59e002801a29581862f9917600183020e69bbe46f81b200e91961488af2362891649f8d361ac80ce4988c4a429861e48a81f203e92d608486e62c78f5a0e0824a61082062e687da218885a0b2822e15f40fb3ca84d9033c0de245927e2778d8a2f98a560649ae61b98f2a0c792d605e9686073403b2f98a56054926231280b6492824e00e922a135861e4294087001859e002801a29583022218d8a2f981860e6891649f917646b81ae19385aa40e902e40d936a4c3906e033919614889de4298c3e312926203e81924fb894a25386e62a08c160ca808610981ce07183b604b92064b591d2048924a7d092d23c499cd048c80a1dc834214b9e19033c39a19381ae16a902e4c3903e5bf8be60028006167801a2958302245927e054926231290a602d84d613c850a492920647d9c8a1b9946207382e20c582fe4b591be78a91d1031c59e002801a29580c2061839a0018302245927e0318bea4af865231180ce46a80e6497834a4ac9456048852212790a63af8f063ba81a606c92464b091ba0e096822549525048c59e002801a29580c206180c64af86522fa80ce46a80e6497834a4ac8c460e680060c091764648036066802e047c0b649140e70018a560c0891649f917622d887272080a6520919223f849e2888f024ac40cf31186520e68006167800a0068a560c0917606b8336429925e14884f2142919248088f247c40c70e6800a001859e0068a560c0891649f91762f99dae2218652311811e46b80c6498834a1b98b1e51580ce465819a551924a03991bd033cc461948be60e68a56148849e4298eea0699fa1031cbe629580c63af8f063c0924a6af86e5031cc46194839a245927e295849e37c91964478a2a0319006015841a03384d64069249047cc46194839a001859e002801a295830245d81ae0cd90a6498852213c850a465920623c91f5030c00a001859e0068a560c0891649f917603094ee05a8bea0f982fa49181224ac93f204780a21ad825610780fe6ea84d6464839246e81b21c8830a65b411f001859e002801a29583022c7891649f917646a81ae19180be464832611291f207685a61be872604792c1076c59e002801a29580060c0891649f844a47c85262c7903a40d936a41b996e7d091ba4b0878a047cd823cf9bed02fca5646a86462c78916167809a04782b228c849a1a281c646e92261c885a640f96fe08581da473835a73093be25780bd048c16a167800a0068a5603094ee2fa82fa49180060c0891649f9176096925e27383e634d8f0e04891aa028825610780fe13591920f0847211d833214a82ee48091ce33c81326f88b5a07e8faa42c910623592dd048c00a001859e0068a560c0891649f89ce06b86462ad80ee5d381223f0898600c9fa50bec59e002801a29580060c0891645d825a) (ReplayFast.packedGroup 6 0x3859e00280722f9829600d407345d8a5a0028bea4b28d8a1ad8af201c85fd015c00a0049176003859e0438056192865218980b22f980360618c5e70583e602d921902cc1862fa917602892ca492922a0f789a1015c10e245927e004917600380562f9803629680ae49780da04a92b228b93d206192460e68c4e02080b2051851a27493a204890a502cc39a0049176025954611b80b104ac0da24591762f98012296800e00d80ae497927e2ac812a06140db002891645d8be60048a5a003803602b925e49f859e0f98c5e70580da49192b228b961205091ba051872201d89d20c680de47b844a40e91f24da8cc2121817a13d9201050c0a215c82f669240db004891645d9c1629680ae497927e2ac92463c28df64479122444936a42590da4f78b8647b81461c89a0246e4057245927e004800e2968bea2219dae4b28cb2013819e01591e20e68c4e020812a2ab8ab24ad8b1e28b93d2732924a036814205189d24e8824640382e25538be23af9efd050c39a6fc810a46f91f606c8502429412b0208c4e0e69b46447911242593de2ea9591015c91645d80122fa800e4b2804e232819e32c8a5a002812a492814201592b5050c00e4b2891649f91762ac8f0a37d911e44891124da909643693de2e191ee465871e5a491f504ac91645d80a231d927e65789a209b86aa09d95ee1b983c60f7814660091d248189ca48a91f604b87ba0c184e212e967d015cb1e28b805661f8fba050955d047cb363608f3a6fa8e5e385875e36d8e35045c3323bf872616c40cb32e8d8203241073d4992903bc09606e836204196b5032cf3a38580c730a8d6502fc37a69040b702886861bc843615683c102bd4826f9407307c8c6e6c29bbe2bc8cb222180a260081821bc959a0458d62743406b32c88863628c6e6ad809608340570288c7632c89165848a2e73281160ea855a67595526eb404f5208149004c91645d800e16780122f98a5a013927e00d818604780ca0e6864e06b85aa40e936a01a819e259810e507807205182ea27492b23d493f22c78a2e4318be249182e211293d647c8056480407316791760048be6047804e061800e00d80ca0e6864e06b806a067896604385aa40d906e40f8fda5bf8a5a01c924602b92b23d493f26699e5a56391f20b8835a46e871e140821647380f620982aa099407316791760048be6047804e061800e00d80ca0e6864e06b806a067896604385aa40f96fe4319a4210292b101aca5a2f988723168a264e99bc20518aae52382b5018c8b632140573308485013c59e05a80122459176296800e00d8016067800a49f8be606b807e01392461918062043805605182ea0c992b211299e247c405731783e62968be628d80562ab8ab602f92b1018cbe60139246191891645d8a5a0038036005819e01f81ae317927e0f98abe0c392b228b805601c8145015c64615c809a12684320e49dbd013c91645d8a5a0038036005819e01f81ae317927e0f98be6006810e1958abe01381460ba89d24ac8a2e3d79a7a55591f2480839e03881321388a51013c56e0269a1a578843246e92b20e4831676f40372f992b9006cc5e6db401731788b6289804d004c00a003859e2968bea22192ca46b8cb206b801602d81860e6864e16a903e5bf801206789660438d8a31b8c160ed801a05182ea01592b5006c00e4b29c86063924a03b86e5004c186193839a06b9176167800a004814a77381462ab9c8e1b940172fa800e4b28cb246b891645d8a5a00288861678c76018810e36280163ec9af6305814606791f600d806e0b186e649282ea3d5862270e801a48a406306b89162968bea49f800e4b28656018819e01f8abe01a81460ba92b6657924a01cc3260979b8501ac1ae245800e4b28cb2221917628d96925dd9bf247d924a46f839e0c49dbd018c65606b91762968bea00392ca32c814a2899dce2ab8a661b981560e485aa410954e37d81a23af9b0e492405760483ae07140373d49d1a28b9ab1006c56e3d586ae77483de7dc8d32010803e1f584c60f4401702694ee36288862458cb215c8a3625e8d6e6fc8f2234c81c67569cbe38495a1004c87228a814a32c8a5e299989a25b810a0ed400f16780ce002859e0fd891645d801a00d801601a8d361678a5a003816201b807601c818649f816a06794ee1ad8af221c80662419c562fa8056018805e3629bbe0a09b0a0a296366bd9aba46f924a3af84d60e3858204a81fe1868dbe48a400f2459176296801a00d8012005800e01a859e002814649f80c605a8af2021819e020818653b826e1ad841e492817e8028bea46f92060b49ae26c2872213e86e647d85ae40e902e407930e0b38469031ca5a01e807e061819e05480c5030cd823d082d5021c872021401b16780ce24591760308036003806a167800a006927e295810e051806e01d8072277818605a819e09e948221c951e2fa9daa6f186e622680620668616192956a49284d614e827606492064748faa65a419b2958036)))) (q (q (q (ReplayFast.packedGroup 6 0x245927e01e808633a92c6020819e312865a264897e3af8f2651f92b200a9975020c91649f807a021899225f8ce600391760148a5a03a80ba22d887202091aa196813a04394ca32193ee4ae890633a8046050d61e4b1413b003805202e917604e92b20cb8f0a0688aba742413b29688725239bce71592ba30f88bd020c07a003805203a91760028102019810d01ec3fe00391760148a5a03a80ba020807a04e925e72091a9021c916002927e00391760148a5a03a80ba02191aa040810e36480662bc82361a9819e0b89c923af814200d941e746813e0628e224ac92264b1820a18a81b5050cd922bc86a67248ebe08d82e206f8c4a27392e2440950a050862a48981f232b993e0519be205d920220092c5050d47e2b594e1040c91649f800e0148a5a03a80ba19780224ae8f063119a7e03989ce0674023197800e24591760148a5a06f927e03a80ba02b819e313810237c911e4da9006425841a00880324d995924ac8aae05081462748821040c00e014891645d8a5a02b819e313927e02e8ebe3c28ef24ac92c25158b1e6be98c232e8d9e040814646e8e720b889d20378782091839647c4087003805229680ea02e865a0218ebe06592b2066810e3c18eda3bc80364b192c232e9a3605481260678c3e46e8abe2228df9066c00e24591760148a5a02e865a02181964ac8b1e3af927e03a8d9203393f206780ca4ae8efa31289ce4b08d4643d9312106839603691f1032ca2e50780ca12992c236d8ece4b1419700391760148a5a03a80ba3c38f0a3b98efe00d810e4b192c2018941e4dc945e06789c628d91ba2ad814606a9a1d021c65a245927e00391760148a5a03a80ba0218036023925e21c93a60189bce051810e2ab948e37d92b2064c232448408f196891649f800e0148a5a03a80ba03c92b2272832e2ad80c64029076448915e20d81a21e3810e364941e082808e101818e39d821e4b185e63c8922619d8e19063cb522d592c633e8f223ae408f0038916014927e0319122068810e5078ab60cb89ca196802a00c808e13b84c905fc41a00a84ca26192f503cc65a003805229680ea02e80f2063900a448841a37c839604391f23648cc205f418f19680f2245927e00380525bf909a063810e2af959200c9a71063c65a03c8a2e00380522968b1e03a8d92507808e3d493f21298be208282e24d240f328b800e0148a5a2c780ea02e8c3e313810e3648f524fc84a62f88bce36d820a0b88b5262492c5031d0da42696fe19689ca0cb8ab668f8bb600b9cf1023c00e0148a5a364865a03a80ba00a839647c8cc203192b20cb9405021c65a245927e003805229680ea02e80860678c4a0b689ce4b892b251f9a7e44090ee43e802200c810e426950a4c3907223a8d924fc8986263892202392c60518f264ef9c920b8835a19d883603c91cd021c91649f800e45d805229680ea22d887202192e23528c462719a860434087003891645d8052296887203a88b649f80ba440950a0218c3e311807204381463649a864fb996e2529bde46e408743d91164c49102542800e45d8052296887203a88b6196841a37c802204380866a181462719df9060c6a2047417f50780c5050cb1e28b8096050416b3648f560b541631d582a1055c15630a83ba15897e9056cd9270b41573649cde29a8e29054cb1e28b8cba3679355052c69e66a41430df9afa4f1805a357971904fcd92507821904acd92766412336486a274640c728b8f5203184a5047c3e62c641170268a364d8896a73b41073678af21a98f3a72440fb32e8b364d440a71a580a503bd48e71540db1e09bed033c8b621c992d030c6a253b8e1902fc3ba52240b715a809a10e405b2c789160df992a0258a3208e8bd2016805e0798b9a3a58e9230e409f22d88725238a2202788fd02cc1be1a5837a093826e71b9bb21578a660ee9505029c0d60a4407322d88720278a2a240400f00387fa29592162f9921101ac08622b8a59019cbe6029806622d948253293cd015cdd2717404f5238ead004c09a153400f16780ce167800a0fd801245d859e01c818601386420038be60569245003c04e01c818619080560048a5a2bc800e2fa92ca0659249013c91645d927e01c81860e68a5a0158012003804e2f98036019925e020806a49180b2051851a02d92b204f80fa46e40b7245917649f8072061804e2f9806a49180b2051851a0158012296806649780820038036507839a2bc8332045844a4b091f232e811d02cc04e2f9806a4919176015800e00d941e01c81860e680122968af20258a3604180ee11b80ca4ac91ba4b083221c8920e3bf958501ac91645d927e01c81860138be60158012296806649780820038036507839a2bc86b26ed80c261c8f5643180be06291ba4b08c2a4ac81464b181b20c797ea2c48eca16a84d6089903d013c91645d800a49f8072061839a01580122968af2003859e2fa9bbe4b291be013819601a81b2067924a05185aa020851a7fe903901cc0560049176) (ReplayFast.packedGroup 6 0x2e81be09e80a21a78256067843a560810e30f83a23c191f200992b25158b466ec824205182e207c80e200ad22618c8119009c91649f89ce0cf8ab226281ed007c00e014802206180ea02e9176135801e028869e05295824ae83a214491f1007c4d600380ea45d805200881860f98a5a02e91aa00792ba149851213e814647c920209a809a0b09fee0e8810a3e9842a124894625286a217085be629401f135800e0148022061891649f917629680ea02e8c5e005819e01f80260438abe198802a37d911e448936a42596fe01181460c9822a00b801e00c404731783e60268116072920213791f100cc9d25a9402b3af8eda5fa8cfa4b140270608792051850e47c4023245927e00391760148a5a03a80ba01e8022135851e146850213a803605191f248093a60428a363309a5a73b819e12192fe0b8809630f8c563af91aa043865a2af8df2447912242596fe05c9591008c07a245800a49f800e45d805229680ea02e8022364802a46a80662bc82361a9819e0b89c923af802604a8dca3c992ba05192c63128175009c022003891645d80522968d9203a80ba00a91aa2bc86a672482360b8800a019819e009881649f92b200c92ba31282124b18db63c48e224b08c2632891f2011862a48981f232b860e64f858e201838e0988b3a0449859011c00e02e8052008891645d8a5a36480ea00a91aa2bc86a6724800a49f82360b880324ae80660678c4a08492c63c492c22728ebe06f802601e8046018898a020883a41c90064258ea1020c6fa39185de2ec839263d406335394e24408e466e440470b88b5a26491ce538833a1cc91b900cc18a0328b564b1402b008807a245927e003805203a80ba1968046067803200d802a01892b243590d20cb81962728ab642595be023822a2629c1100cc00e0148046067865a01e891649f80ba312808600c92b20cb817e031900900cc0860038052011819e3128d36020865a2458a5a0088d920098c9a01e83fe205927e02e8b1e4fc809247c80e6106839200c80ce29e895e03691ba1df90fe0a6829e161834609840db273831203694e21be87326cd92c1036c9ce2628cea23a92c64258f2641c80da73192c1033c00e24580522968b1e49f80ba0a391ba65b80ce05140e700380ba014809247c89162968b1e0218046067927e2738c4a0208026326807a402900e42691067ea899a26280ee23a814621a80cf28c95d5024c00e0148a5a2c78086011819e312865a0088d920098c9a01e80ba32883964b0841a3cf8e7204990061be91ba41c831220e40870038052011819e312865a29680223648026326807a03a80ba3af81963be92b24b08b1e4fc8e7204980da72491ba47c85be06a80f60e5981221a98c9020c00e0148046067865a2458a5a0088d9201e927e02e8f9e3ea93024c491064dd80624ae8c4a273841a5bc80320e592c607888ea47c92b22628b1e3c98d4e0368efa4b040630038052011819e196802201e891649f80ba00a92b20cb81962728ab6714808d011c65a003891645d80522968022364807a49f80ea02e88b621c80ce01a94ca4fb80626a192b2051890608692ba252832e06580464898a8208f81c248091ba65b8f964da930e41c81ce20d92c60829a65008c026326800e01480ba45d810e197802246a805a4978092021954e3ea8fca024800e24591760148a5a21c865e01e927e03a80ba651808246e8c3e3118b3a01c80360518a260c9962e56791f1024c00e24591760148a5a21c865e49f80ea02e8139020c00e24580522968872197807a49f80ba65183be03c91b9016c91649f8c4e2af808237e8976447809240180320a14023016800e014810e197807a245927e29680ea02e80224ae8f0631180e637c819e44789ce43e9fa9016c00e014810e197807a0ff891649f917629680ea02e898a04091aa06f80224ae8f06311849e0398df2051819e324911e057968e4ac8aae0164103245927e262865e0098c9a01e800e45d805229680ea02e80824978872040813b2ab8aba6f392b24ae809e3c1849e0514103003891645d8052296887249f899a25f80ba021911e448936a5bf994646e80ee03cc14628a9bf103bc32659f408729688720688dfa4ac8c3e03b408331380f1009c07a245927e003805202e808626280820678026043865e0408c4e46a80f32af85f26d140270038052020819e245927e01e8086264898a25f917629680ea02e8d9200991aa2bc82361a982e27248ebe03292ba33a8cf204e92c6480862a7549225032cd927248ebe507813e0628e2248992c6082862a62440270038052020819e245927e01e8086264898a25f80ea02e865a009803600a92b20cb81962ad90de132402b00380522968d9201e80ea02e93f203280f1009c65a00389160148a5a3648082067927e01e8086262897e02e8c4a00a813a0658efa4ac92c22c780da47c8396106900a3ff909a4e588ea21a802611a872a4fc828e46e413b3128d5251f910200c98ed00ac00e01480ba)) (q (ReplayFast.packedGroup 6 0x6180360f986926239b7203e83920e8804207792c247c9202038813205b8f9a3e793964458df618f922600992361c69785009c7c61639f4d008c00e01480ba00791aa01b8012491891649f917629680ea3af80224ae89de3c08eea3b492b24b092c62c78d9e1dd876e47c8e7239980e23268e2e48d80260678abe310802a06183e61a4802e18f92261f78dd252a885a5c2853a0b883764739202594825246e402f3108abe2779fae37e898a6d6911d00ac66601640273af800e24591760148a5a02e801e46a80224ae8eea4b08d9e3c092b22c78012491876e39c895a1dd91f2038927e277806e03a804e5239c5672c818630f82e21999bd5008cebe00380ba0148012491917629680ea03e92c23b08eee4b192b233e9c3a0618666016925e21c948e6f3401f00380ba0148012491917629680ea2a492b20078f023bb803603e92c1007c91649f800e45d805229680ea02e801e497827a02b827206192ba489863a127401f003805202e8012491891645d8a5a2a492b21a581be002927e01d8ab207e91ce0d382766ec80a229981860299bda0c791b9004c91649f800e45d805229680ea02e8022061801e00980363178016067802a00b810e01192b205492c2004814601d803215e91f21cb804a46a81be028961251593f646e824247381f204b922618c8165012cabe198832641e8df500cc00e014891645d80ea2968022061802600d801606780ba007802a00b810e01192b2004814601d927e27486161a791aa2af832637d911e448936a5bf9875004ca5a31781524b08a2e0f9809a04781163df8012072861648091aa47391f22af87aa1cb8031011c00e014802e04380ea00980360078022061891649f80ba45d804a4b08046051811e3df822219b91aa4b192260cb8b56580404700380ba014804a4b0804647c802e043891645d80ea2968022061802600d80160678ab249f89ca00a801e0cc807608c81fa58b91224738faa37d937618c9d5e78592264b18b5233e8f162019ca9012c00e02e805201191f200b810e245917603a8a5a00881860098036005819e2ac927e272802a007872e012811e051833201d823207e80e241d9122473979a20e81a22c4863246a91ba48981be02881e9012c6161a78df646a91160cb9329011c00e014802e043891645d80ea2968022061802600d80160678ab200a8c5e00783e649f81ca15e809a18581460648df500cc82a4e08df500bc02a0038052245917603a8a5a00881860098036005819e317801e49f80ba364818204887921a881464ac91f2274833201d962e3ea936a4dd907200b92c25df878e082818e7b68e2100bc6a236481063ce91aa030820a012402b00380ea0148022061802600d8c5e29680ba00b810e364802900bcf0a3bc92b205492c100acebe00380ea014802600d80220618a5a02e812203092b236d8ee64b140270038052008818629680ea02e80260438d9200a8ebe3b88046030402b00380522459176296802206180ea009810e096819e02e927e007802a46a807e1a88d9200c81460c9805e00b91f258b8fa2012402f017800e01480ba245917603a8a5a49f8022061801e009810e00a91aa00c81460c9825a06789ce00b83a214a920233c9f3604c8f963ea936a409930e441907212b8082352883211092c232686fa1cc848e04491b9017c00e0148032051891645d8a5a008818603a8026043825a06780ba49f801e00a91aa01f86a253b8d921e3820a3888aae29a93f24ac823207e914245791ce02092c212a91f20e8970e7604033003805202e891645d80ea296927e00881860078026043802a46a86a2364802e026855614f91f24808032017804a1e3820a1ea879e473970e489405f245927e00380ba014802e008818614f920233c855647c917629680ea009810e096819e273801e41c906643e930e352808232892c1012c83620c862e1ca870248991ba48d81c205840330cb849a28c92b100ac6a253b8d920f980a203f8af208d88b20e89aba38a82e2075805e07991f236d820a3af806247392c62d88e7a457930e3fa90660af883204b872a0518cde46e4027007800e0148022061917629680ba3c1804a0678c4200992b200c91aa06f80a21a794562d19baa6ec824205191ba0b881f2037802900cc00e0148f06012819e007891649f807e00c404b007800e01480220618916002927e45d8a5a03a80ba09e804e09a82de46a92b20518aae021402f007800e01480220618916002927e45d8a5a03a80ba00b91aa012925e013826a0b7825a4ac81462ab810e3c3808708c9122068404b003805202e802e46a801e03a891645d802206183e649f807e273803204394ee1a8843a10b804a02683a205191f20c9962e3e58faa4c3910601880824b08efa741408300386a224594ee0148a5a364927e03a80ba05392b207392c636d8f1203040633398cea050404736d92c500cc9ce2af8f064e38c4266e898a586402f007800e03a891645d805200881860f98a5a) (ReplayFast.packedGroup 5 0x380ba0148012491891649f917629680ea03492b20068f2a3d08f564b192c24ae8b5627581ce45790da0078146148851606191f20f994ee5f8401f1b28bda46e91aa0c58895006c00e02e805200492461a691762968d9200580ea0029c9229a801a00a801e4b0401b2968d921a69c9229a84d60f9801a53b80c270092ba10e8c2a4ba8039007c00e01480ba002891645d80ea0049246005801e4b18a5a03492b23b2927e2d58d921a69c922ab82d646a818600b92ba14881ce051915e1b290da2eb91b9007ca5a364869a7248a6a03484d62458db60079c76386818600a92ba30684f21f492027a58b8d005c00e02e80520049246245800a49f917629680ea005810e36480d21a692b2008818600b92ba00992c636d8f2a0b59c923869ae646a8a6a306819e00a92c21f48ef62e3877a1fa9c720518eb6737835638c83ba1d4885900ac69a36487761db80bd009c00e01480ba03a891645d8a5a0049246005810e03492b2002927e008802e4ae89d6061869a3648b5600a91aa0738026457925e43688b621c806a6b993ee6a181463d0894a0ca92c22a0889607091b900bc69a3648f56056941e0559c7500ac00e014802206180ba03a891645d8a5a0049246005810e03492b2002927e05a80664ae819e009cc4a0844023003805202e80ea24591762968012491801604380d24ac869a364927e0f9801a09694ee4ae819e5f880b627391f205180e201d801e4b181ce456936a05e82e20ca823646a401f36d8f2a030401700380ba01480124918916002927e45d8a5a03a801605186ca02c91ba46a801e06183e668a869215a80b609a809a4ae8c3e3078c1a06787ce2af807e47c802218f9226717860678891ce48d92021ed84461c58cf204d86c212b902a4174023003805202e800a45d8a5a004924602c91aa1b291ba37e91225bf934e38982e64ac91ce28c9625007c00e01480ba00291762968012491801605180b246a86ca46e80ea01e866600a925e4e9809e01c92ba4ac8c3e2ae8f027d78e25005c91649f800e45d805229680ea02e801e46a8022009925e21c8016061866612780366f38aae5238df64ac911e44889da0ca936a4369ce9005c00e01480ba009925e008801e46a806e0049246245800a49f917629680ea1a4801601382de31a80aa4ae92b22ab83da0ca81fa4809be247385fa3e792c64458df618f80564894027008800e01480ba00791aa01b8012491891649f917629680ea2748abe00a808a))) (q (q (ReplayFast.packedGroup 4 0x3c0060c0800b002891645d800e02e80ea0148a5a49f80124918016006810e00992c236780fa1db92ba00881461b280b200791ba46a92b20c58aba2758f0200a8f1e4b181ce4329db500acb361dd8e7200e91f2253896a72f850a0614027005800e02e8052004924603a802600d802a051802e4ac8a2e3d79a7a47c85061388186555920100bc00e014802a05180ea009803638e801a043801613580ba0049246245927e45d8a5a3bb89da00c802e44890da00f91aa0ca9db62ed92c62d48f3233e9d3e30797e900fc00e014801a0438eee00a814603a802600d801602e8012491891649f917629680ae705819e0619bda141831e47c80d646e40332ac8aba49780ae46a402f37b8df61008c3e185818615e9b7247c81de138920100ac00e03a80520098036006810e02e80124918916002927e45d8a5a1b280b268a953646e91aa06192b20c58b122ae86663bb9b81009c00e014801a043801602e80124918916002927e45d8a5a03a8eea00881461b280b200791ba46a92b20c58b122ae933243490ce445966237b8d3a3924023135852214584fe06191f248083e61a487ce1d983a25f8803e1728c1a133401f6c1838600e91f2516850a0268185006c016) (ReplayFast.packedGroup 1 0x18a560038be60008009001c002001400f000800d001c006459400f0019161002d16e001c006002800e2959e89)) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z153:=zu 3 0 [1,7,19] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z155:=zu 3 0 [1,11,19] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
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
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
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
  have Z393:=zu 7 1 [5,15,23] (by decide)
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
  have Z473:=zu 9 0 [11,1,25] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z518:=zu 10 0 [11,14,26] (by decide)
  have Z534:=zl 10 0 [11,8,14,2,42] (by decide)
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
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z621:=zu 12 0 [13,14,28] (by decide)
  have Z643:=zl 12 0 [13,8,4,28,44] (by decide)
  have Z647:=zu 12 1 [13,14,28] (by decide)
  have Z669:=zl 12 1 [13,8,4,28,44] (by decide)
  have Z670:=zl 12 1 [14,8,4,28,44] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z704:=zu 13 1 [12,9,45] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z736:=zu 14 0 [12,10,30] (by decide)
  have Z742:=zu 14 0 [10,6,46] (by decide)
  have Z744:=zu 14 0 [6,30,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z759:=zu 14 1 [15,6,46] (by decide)
  have Z771:=zl 14 1 [15,12,10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  intro h3 h5 h9 h45 h53 h57 h69 h73 h81 h109 h117 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u37 := (m.pinC 36 0 (by decide))
  have u101 := (m.pinC 36 1 (by decide))
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u42 := (R u57 (R u41 (zu 40 0 [41,56] (by decide)) 41) 57)
  have u43 := (R u57 (R u41 (zu 40 0 [42,56] (by decide)) 41) 57)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u50 := (R u57 (R u49 (zu 48 0 [49,56] (by decide)) 49) 57)
  have u51 := (R u57 (R u49 (zu 48 0 [50,56] (by decide)) 49) 57)
  have u58 := (R u57 (R u49 (R u41 (zu 56 0 [57,48,40] (by decide)) 41) 49) 57)
  have u59 := (R u57 (R u49 (R u41 (zu 56 0 [58,48,40] (by decide)) 41) 49) 57)
  have u61 := (R u57 (R u49 (R u41 (zu 56 0 [60,48,40] (by decide)) 41) 49) 57)
  have u25 := (R u57 (R u49 (R u41 (zu 56 0 [48,40,24] (by decide)) 41) 49) 57)
  have u33 := (m.missC 0 (by decide))
  have u97 := (m.missC 1 (by decide))
  have u17 := (R u57 (m.shareC 16 0 56 0 (by decide)) 57)
  have bk1 := C4Bank424224421x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk37 := C4Bank424224421x37 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u37 (@R f) m.upC
  have bk65 := C4Bank424224421x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk101 := C4Bank424224421x101 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u101 (@R f) m.upC
  have bk105 := C4Bank424224421x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have bk113 := C4Bank424224421x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s36777 := ⟨⟨⟨⟨⟨⟨bk65.1.1.1.1,(zb 19 2 (by decide)),bk65.1.1.1.1,bk65.1.1.1.1⟩,(zu 19 0 [23,27,51] (by decide)),(zu 30 1 [26,22,62] (by decide)),bk113.1.2.2.1⟩,⟨⟨Z287,(zb 55 4 (by decide)),Z287,Z287⟩,(zu 23 0 [21,19,31] (by decide)),(zl 35 1 [34,33,39,51,3] (by decide)),(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨Z556,(R (R (m.outerC [22,42,49] (by decide)) u43 43) u50 50),Z556,Z556⟩,(zl 26 1 [27,24,30,18,10] (by decide)),(zu 39 0 [35,55,7] (by decide)),(R (zl 59 0 [57,63,51,43,27] (by decide)) u58 58)⟩,⟨(zu 15 0 [14,7,31] (by decide)),(zu 29 0 [28,31,21] (by decide)),(zl 43 1 [41,47,35,59,11] (by decide)),(zu 63 0 [59,55,47] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.2,(zb 25 5 (by decide)),bk65.2.2.1.2.2,bk65.2.2.1.2.2⟩,(m.sepC 20 (by decide)),(zu 31 1 [27,23,15] (by decide)),(zu 51 0 [55,59,35] (by decide))⟩,⟨⟨Z332,(zb 61 4 (by decide)),Z332,Z332⟩,(zu 23 1 [22,19,55] (by decide)),(zl 37 0 [39,33,45,53,5] (by decide)),(zl 55 0 [54,53,51,63,23] (by decide))⟩,⟨⟨Z615,(R (R (m.outerC [31,41,50] (by decide)) u42 42) u51 51),Z615,Z615⟩,(zu 27 0 [25,31,19] (by decide)),(zu 39 1 [35,55,7] (by decide)),(zu 61 0 [63,53,29] (by decide))⟩,⟨(zu 15 1 [14,13,31] (by decide)),(zu 29 0 [21,13,61] (by decide)),(zu 45 1 [37,61,13] (by decide)),(zu 63 1 [61,59,31] (by decide))⟩⟩,⟨⟨⟨Z157,(zb 34 0 (by decide)),Z157,Z157⟩,(zl 21 1 [20,23,17,29,53] (by decide)),(zu 33 1 [35,41,1] (by decide)),(zu 51 1 [49,35,19] (by decide))⟩,⟨⟨Z393,(R (R (R (m.outerC [2,42,50] (by decide)) u3 3) u43 43) u51 51),Z393,Z393⟩,(zl 23 1 [22,21,31,7,55] (by decide)),bk37.2.2.2.2.2,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨Z711,(R (R (m.outerC [38,42,50] (by decide)) u43 43) u51 51),Z711,Z711⟩,(zu 27 1 [26,31,59] (by decide)),(zl 41 1 [43,45,33,57,9] (by decide)),(R (zl 62 0 [63,60,54,46,30] (by decide)) u61 61)⟩,⟨(zu 15 1 [11,31,47] (by decide)),(zu 29 1 [25,21,61] (by decide)),(zu 46 1 [42,38,14] (by decide)),(zb 1 4 (by decide))⟩⟩,⟨⟨⟨Z184,(zb 45 0 (by decide)),Z184,Z184⟩,(zu 22 1 [20,18,54] (by decide)),(zu 34 1 [38,50,2] (by decide)),(zu 53 1 [55,37,21] (by decide))⟩,⟨⟨Z504,(R (R (m.outerC [14,41,49] (by decide)) u42 42) u50 50),Z504,Z504⟩,(zu 25 1 [27,29,57] (by decide)),(zl 38 1 [39,34,46,54,6] (by decide)),(zu 58 1 [59,50,42] (by decide))⟩,⟨⟨Z756,(R (R (m.outerC [42,49,61] (by decide)) u43 43) u50 50),Z756,Z756⟩,(R (R (zl 28 0 [29,30,24,20,60] (by decide)) u25 25) u61 61),(R (R (zl 43 0 [42,41,47,59,11] (by decide)) u42 42) u43 43),(zu 63 0 [62,61,59] (by decide))⟩,⟨(R (zl 17 1 [16,21,25,1,49] (by decide)) u81 81),(zu 30 0 [26,14,62] (by decide)),(zu 47 1 [45,63,15] (by decide)),(zb 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1,(zb 20 0 (by decide)),bk1.1.2.1.1,bk1.1.2.1.1⟩,(zl 19 0 [18,17,27,3,51] (by decide)),(zl 30 1 [31,28,22,14,62] (by decide)),bk113.1.1.1.2⟩,⟨⟨Z293,(zb 59 1 (by decide)),Z293,Z293⟩,(zu 23 0 [21,31,55] (by decide)),bk37.1.1.1.1,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z565,(R (R (m.outerC [25,42,49] (by decide)) u43 43) u50 50),Z565,Z565⟩,(zl 26 1 [27,30,18,10,58] (by decide)),(zu 39 1 [38,35,7] (by decide)),(zu 59 1 [63,43,27] (by decide))⟩,⟨(zu 15 0 [13,11,31] (by decide)),(zu 29 0 [28,25,61] (by decide)),(zu 45 0 [47,61,13] (by decide)),(zu 63 1 [62,61,59] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.1,(zb 26 3 (by decide)),bk65.2.2.1.1,bk65.2.2.1.1⟩,(R (R (R (zl 20 1 [21,22,16,4,52] (by decide)) u69 69) u81 81) u117 117),(zl 31 1 [30,29,27,23,15] (by decide)),(R (R (zl 51 0 [50,49,55,59,19] (by decide)) u50 50) u51 51)⟩,⟨⟨Z344,(zb 62 1 (by decide)),Z344,Z344⟩,(zu 23 1 [21,19,31] (by decide)),bk101.1.2.2.1,(zl 55 0 [53,51,63,39,23] (by decide))⟩,⟨⟨Z621,(R (m.outerC [35,37,50] (by decide)) u51 51),Z621,Z621⟩,(zu 27 0 [25,19,59] (by decide)),(zl 39 1 [37,35,47,55,7] (by decide)),(R (R (zl 61 0 [60,63,57,45,29] (by decide)) u58 58) u61 61)⟩,⟨(zu 15 1 [14,11,47] (by decide)),(zu 29 1 [28,25,21] (by decide)),(m.sepC 46 (by decide)),(zu 63 1 [59,55,47] (by decide))⟩⟩,⟨⟨⟨Z161,(zb 35 2 (by decide)),Z161,Z161⟩,(zl 21 1 [23,17,29,5,53] (by decide)),(R (zl 33 1 [32,35,41,49,1] (by decide)) u97 97),(zl 51 1 [50,55,59,35,19] (by decide))⟩,⟨⟨Z401,(R (R (m.outerC [7,42,49] (by decide)) u43 43) u50 50),Z401,Z401⟩,(R (R (R (zl 24 1 [25,26,16,8,56] (by decide)) u73 73) u81 81) u121 121),bk37.2.1.2.2.2,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z720,(R (R (m.outerC [41,49,55] (by decide)) u42 42) u50 50),Z720,Z720⟩,(zu 27 1 [25,31,19] (by decide)),bk105.2.1.2.2.2,(zu 62 1 [63,58,46] (by decide))⟩,⟨(m.sepC 17 (by decide)),(zu 30 0 [31,28,26] (by decide)),(R (zl 46 1 [47,44,42,62,14] (by decide)) u109 109),(zb 6 5 (by decide))⟩⟩,⟨⟨⟨Z192,(zb 47 2 (by decide)),Z192,Z192⟩,(zl 22 1 [20,18,30,6,54] (by decide)),(m.sepC 35 (by decide)),(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨(R Z510 u73 73),(R (R (m.outerC [14,42,50] (by decide)) u43 43) u51 51),(R Z510 u73 73),(R Z510 u73 73)⟩,(zl 25 1 [24,27,29,9,57] (by decide)),(zu 39 0 [38,35,7] (by decide)),(zu 58 1 [62,50,26] (by decide))⟩,⟨⟨Z773,(R (R (m.outerC [42,50,61] (by decide)) u43 43) u51 51),Z773,Z773⟩,(zu 28 1 [30,24,12] (by decide)),(zu 43 1 [42,35,59] (by decide)),(zu 63 0 [62,59,55] (by decide))⟩,⟨(zu 18 1 [19,22,26] (by decide)),(zu 30 1 [31,28,62] (by decide)),(zl 47 1 [46,45,43,39,15] (by decide)),(zb 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1,(zb 21 5 (by decide)),bk1.1.2.1.2.1,bk1.1.2.1.2.1⟩,(zu 19 1 [18,27,51] (by decide)),(zu 31 0 [29,15,63] (by decide)),bk113.2.2.2.1⟩,⟨⟨(R Z298 u69 69),(zb 59 4 (by decide)),(R Z298 u69 69),(R Z298 u69 69)⟩,(zu 23 0 [19,7,55] (by decide)),bk37.1.1.2.2.2,(R (zl 54 1 [55,52,50,62,38] (by decide)) u117 117)⟩,⟨⟨Z589,(R (R (m.outerC [26,41,50] (by decide)) u42 42) u51 51),Z589,Z589⟩,(zu 27 0 [26,25,11] (by decide)),(zu 39 1 [37,35,47] (by decide)),(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨(zu 15 0 [13,31,47] (by decide)),(zu 29 0 [31,25,13] (by decide)),(zu 45 1 [47,41,61] (by decide)),(zu 63 1 [62,59,55] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.2.1,(m.conC 5 (by decide)),bk65.2.1.2.2.1,bk65.2.1.2.2.1⟩,(zl 21 0 [20,23,17,29,53] (by decide)),(zl 31 1 [30,27,23,15,63] (by decide)),(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨Z353,(R (R (m.outerC [1,41,49] (by decide)) u42 42) u50 50),Z353,Z353⟩,(zu 23 1 [21,31,55] (by decide)),bk101.1.2.2.2.1,(zu 55 1 [63,39,23] (by decide))⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (m.outerC [35,42,50] (by decide)) u43 43) u51 51),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,(zu 27 0 [31,11,59] (by decide)),bk105.1.1.2.2.1,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨(zu 15 1 [13,11,7] (by decide)),(zu 29 1 [28,13,61] (by decide)),(zu 46 0 [38,62,14] (by decide)),(zl 63 1 [62,61,55,47,31] (by decide))⟩⟩,⟨⟨⟨Z175,(zb 37 1 (by decide)),Z175,Z175⟩,(zu 22 0 [20,30,54] (by decide)),(zu 34 1 [35,38,42] (by decide)),(zu 53 0 [55,61,21] (by decide))⟩,⟨⟨Z405,(R (R (m.outerC [11,41,49] (by decide)) u42 42) u50 50),Z405,Z405⟩,(R (R (zl 25 0 [24,27,29,17,57] (by decide)) u25 25) u58 58),bk101.2.2.1.2.2,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z729,(R (R (m.outerC [41,50,55] (by decide)) u42 42) u51 51),Z729,Z729⟩,(zu 27 1 [25,19,59] (by decide)),bk105.2.1.1.2,(zu 62 1 [60,58,54] (by decide))⟩,⟨(zu 17 1 [19,21,25] (by decide)),(zu 30 0 [31,26,14] (by decide)),(zu 47 0 [46,45,43] (by decide)),(zb 7 3 (by decide))⟩⟩,⟨⟨⟨Z259,(zb 47 5 (by decide)),Z259,Z259⟩,(zu 23 0 [22,21,7] (by decide)),(zl 35 0 [34,33,39,43,51] (by decide)),(R (zl 53 1 [52,49,61,37,21] (by decide)) u117 117)⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (m.outerC [19,42,50] (by decide)) u43 43) u51 51),(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,(m.sepC 26 (by decide)),(zu 39 0 [37,35,47] (by decide)),(R (zl 58 1 [59,56,62,42,26] (by decide)) u121 121)⟩,⟨(m.sepC 15 (by decide)),(zu 28 1 [24,20,12] (by decide)),(zu 43 1 [41,47,59] (by decide)),(zu 63 0 [62,55,31] (by decide))⟩,⟨(zu 18 1 [19,26,50] (by decide)),(zu 30 1 [31,22,14] (by decide)),(zl 47 1 [45,43,39,63,15] (by decide)),(zb 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.1.2.2,(zb 25 1 (by decide)),bk1.1.1.1.2.2,bk1.1.1.1.2.2⟩,(zl 19 1 [18,17,23,3,51] (by decide)),(zl 31 0 [30,29,23,15,63] (by decide)),bk113.2.2.1.1⟩,⟨⟨Z310,(zb 61 1 (by decide)),Z310,Z310⟩,(zu 23 1 [22,21,7] (by decide)),bk37.1.1.2.2.1,(R (zl 54 1 [52,50,62,38,22] (by decide)) u117 117)⟩,⟨⟨Z610,(R (R (m.outerC [28,41,50] (by decide)) u42 42) u51 51),Z610,Z610⟩,(zu 27 0 [26,31,59] (by decide)),(zu 39 1 [37,47,7] (by decide)),(R (R (R (zl 60 1 [61,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨(zu 15 0 [7,31,47] (by decide)),(zu 29 0 [31,13,61] (by decide)),(zu 45 1 [47,61,13] (by decide)),(zu 63 1 [62,55,31] (by decide))⟩⟩,⟨⟨⟨Z153,(zb 31 3 (by decide)),Z153,Z153⟩,(zu 21 1 [23,17,5] (by decide)),(zu 33 1 [35,37,41] (by decide)),(zu 51 1 [49,55,35] (by decide))⟩,⟨⟨Z377,(R (R (m.outerC [2,37,49] (by decide)) u3 3) u50 50),Z377,Z377⟩,(zu 23 1 [19,7,55] (by decide)),(m.sepC 38 (by decide)),(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨⟨Z704,(R (R (m.outerC [37,42,50] (by decide)) u43 43) u51 51),Z704,Z704⟩,(zu 27 1 [26,25,11] (by decide)),bk105.1.2.2.2.2,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨(zu 15 1 [13,7,47] (by decide)),(zu 29 1 [31,21,13] (by decide)),(zu 46 1 [47,38,62] (by decide)),(zb 1 2 (by decide))⟩⟩,⟨⟨⟨Z180,(zb 38 0 (by decide)),Z180,Z180⟩,(zl 22 0 [23,18,30,6,54] (by decide)),(zu 34 1 [35,42,2] (by decide)),(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨Z476,(R (R (m.outerC [13,41,49] (by decide)) u42 42) u50 50),Z476,Z476⟩,(R (zl 25 0 [27,29,17,9,57] (by decide)) u58 58),bk101.2.1.1.2,(R (zl 57 1 [56,61,49,41,25] (by decide)) u121 121)⟩,⟨⟨Z744,(R (R (m.outerC [42,47,49] (by decide)) u43 43) u50 50),Z744,Z744⟩,(zu 27 1 [31,11,59] (by decide)),(zu 43 0 [47,35,59] (by decide)),(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨(zu 17 1 [21,25,49] (by decide)),(zu 30 0 [31,14,62] (by decide)),(zl 47 0 [46,45,39,63,15] (by decide)),(zb 10 5 (by decide))⟩⟩,⟨⟨⟨Z263,(zb 55 1 (by decide)),Z263,Z263⟩,(zu 23 0 [22,19,55] (by decide)),(zl 35 0 [34,39,43,51,3] (by decide)),(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨Z546,(R (R (m.outerC [21,42,49] (by decide)) u43 43) u50 50),Z546,Z546⟩,(R (R (zl 26 0 [27,24,18,10,58] (by decide)) u25 25) u59 59),(zu 39 0 [37,47,7] (by decide)),(R (R (zl 59 0 [58,57,63,51,27] (by decide)) u58 58) u59 59)⟩,⟨(zu 15 0 [14,13,47] (by decide)),(zl 28 1 [29,30,24,20,12] (by decide)),(zu 43 1 [41,59,11] (by decide)),(zu 63 0 [61,59,31] (by decide))⟩,⟨(zu 18 1 [22,2,50] (by decide)),(zu 30 1 [28,22,14] (by decide)),bk113.1.2.1.1,(zb 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(zb 19 3 (by decide)),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,(zl 19 0 [18,17,23,27,3] (by decide)),(zu 30 1 [26,14,62] (by decide)),bk113.1.2.1.2⟩,⟨⟨Z288,(zb 55 5 (by decide)),Z288,Z288⟩,(zu 23 0 [21,19,7] (by decide)),(zl 35 1 [34,33,43,51,3] (by decide)),(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨Z557,(R (R (m.outerC [22,42,50] (by decide)) u43 43) u51 51),Z557,Z557⟩,(zl 26 1 [27,24,30,18,58] (by decide)),(zu 39 0 [47,55,7] (by decide)),(zu 59 1 [58,63,43] (by decide))⟩,⟨(zu 15 0 [14,7,47] (by decide)),(zu 29 0 [28,31,13] (by decide)),(m.sepC 45 (by decide)),(zu 63 0 [59,55,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.2.1,(zb 26 0 (by decide)),bk65.2.2.2.1,bk65.2.2.2.1⟩,(zu 20 0 [21,22,28] (by decide)),(zu 31 1 [27,23,63] (by decide)),(zu 51 0 [55,59,19] (by decide))⟩,⟨⟨Z333,(zb 61 5 (by decide)),Z333,Z333⟩,(zu 23 1 [22,31,7] (by decide)),bk101.1.1.2.2.2,(zl 55 0 [54,53,51,39,23] (by decide))⟩,⟨⟨Z616,(R (R (m.outerC [31,42,49] (by decide)) u43 43) u50 50),Z616,Z616⟩,(zu 27 0 [25,31,11] (by decide)),(zu 39 1 [47,55,7] (by decide)),(zu 61 0 [53,45,29] (by decide))⟩,⟨(zu 15 1 [14,13,47] (by decide)),(zu 29 1 [28,31,25] (by decide)),(R (zl 45 1 [44,47,41,37,13] (by decide)) u109 109),(zu 63 1 [61,55,47] (by decide))⟩⟩,⟨⟨⟨Z158,(zb 34 5 (by decide)),Z158,Z158⟩,(zl 21 1 [20,23,17,5,53] (by decide)),(zu 33 1 [37,41,49] (by decide)),(zu 51 1 [55,59,35] (by decide))⟩,⟨⟨Z396,(R (m.outerC [7,11,42] (by decide)) u43 43),Z396,Z396⟩,(zl 23 1 [22,19,31,7,55] (by decide)),bk37.2.1.1.2,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨Z713,(R (R (R (m.outerC [41,42,49] (by decide)) u42 42) u43 43) u50 50),Z713,Z713⟩,(zu 27 1 [26,19,11] (by decide)),bk105.2.2.2.2.1,(R (zl 62 0 [63,58,54,46,30] (by decide)) u59 59)⟩,⟨(zu 15 1 [7,31,47] (by decide)),(zu 29 1 [25,13,61] (by decide)),(zu 46 1 [42,62,14] (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z185,(zb 45 2 (by decide)),Z185,Z185⟩,(zl 22 1 [23,20,18,30,6] (by decide)),(zu 34 1 [42,50,2] (by decide)),(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨(R Z506 u73 73),(R (R (m.outerC [14,41,50] (by decide)) u42 42) u51 51),(R Z506 u73 73),(R Z506 u73 73)⟩,(zu 25 1 [27,17,9] (by decide)),(m.sepC 39 (by decide)),(zu 58 1 [59,50,26] (by decide))⟩,⟨⟨Z759,(R (R (m.outerC [42,49,62] (by decide)) u43 43) u50 50),Z759,Z759⟩,(zu 28 1 [29,30,12] (by decide)),(zu 43 1 [42,47,35] (by decide)),(zu 63 0 [62,61,55] (by decide))⟩,⟨(m.sepC 18 (by decide)),(zu 30 1 [31,28,26] (by decide)),(zu 47 1 [43,63,15] (by decide)),(zb 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1,(zb 21 1 (by decide)),bk1.1.1.2.1,bk1.1.1.2.1⟩,(zl 19 0 [18,23,27,3,51] (by decide)),(m.sepC 31 (by decide)),(zl 49 1 [51,53,57,33,17] (by decide))⟩,⟨⟨(R Z294 u69 69),(zb 59 2 (by decide)),(R Z294 u69 69),(R Z294 u69 69)⟩,(zu 23 0 [21,7,55] (by decide)),bk101.1.1.1.1,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z586,(R (R (m.outerC [25,42,50] (by decide)) u43 43) u51 51),Z586,Z586⟩,(m.sepC 27 (by decide)),(zu 39 1 [38,47,55] (by decide)),(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨(zu 15 0 [13,11,47] (by decide)),(zu 29 0 [28,21,13] (by decide)),(zu 45 0 [37,61,13] (by decide)),(zu 63 1 [62,61,55] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.1,(zb 26 4 (by decide)),bk65.2.2.1.2.1,bk65.2.2.1.2.1⟩,(R (R (R (zl 20 1 [21,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(zl 31 1 [30,29,27,23,63] (by decide)),(zu 51 1 [50,55,59] (by decide))⟩,⟨⟨Z345,(zb 62 2 (by decide)),Z345,Z345⟩,(zu 23 1 [21,19,7] (by decide)),bk101.1.1.1.2,(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (m.outerC [35,41,49] (by decide)) u42 42) u50 50),(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,(zu 27 0 [25,11,59] (by decide)),bk105.1.1.1.1,(R (zl 61 0 [60,63,53,45,29] (by decide)) u61 61)⟩,⟨(zu 15 1 [14,7,31] (by decide)),(zu 29 1 [28,25,13] (by decide)),(zu 46 0 [47,38,62] (by decide)),(zu 63 1 [59,55,31] (by decide))⟩⟩,⟨⟨⟨Z172,(zb 35 3 (by decide)),Z172,Z172⟩,(zu 22 0 [20,18,30] (by decide)),(R (zl 33 1 [32,37,41,49,1] (by decide)) u97 97),(zl 51 1 [49,55,59,35,19] (by decide))⟩,⟨⟨Z402,(R (R (m.outerC [7,42,50] (by decide)) u43 43) u51 51),Z402,Z402⟩,(R (R (R (zl 24 1 [25,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),bk37.2.2.1.1,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨Z721,(R (R (m.outerC [41,49,59] (by decide)) u42 42) u50 50),Z721,Z721⟩,(zu 27 1 [25,31,11] (by decide)),bk105.2.2.1.1,(zu 62 1 [63,54,46] (by decide))⟩,⟨(zu 17 0 [19,21,1] (by decide)),(zu 30 0 [31,28,22] (by decide)),(R (zl 46 1 [47,44,38,62,14] (by decide)) u109 109),(zb 7 0 (by decide))⟩⟩,⟨⟨⟨Z193,(zb 47 3 (by decide)),Z193,Z193⟩,(m.sepC 23 (by decide)),(zu 35 0 [34,43,51] (by decide)),(R (zl 53 1 [52,55,49,61,37] (by decide)) u117 117)⟩,⟨⟨Z512,(R (R (m.outerC [19,41,49] (by decide)) u42 42) u50 50),Z512,Z512⟩,(zl 25 1 [24,27,17,9,57] (by decide)),(zu 39 0 [38,47,55] (by decide)),(zu 58 1 [62,42,26] (by decide))⟩,⟨⟨Z774,(R (R (m.outerC [42,50,62] (by decide)) u43 43) u51 51),Z774,Z774⟩,(zu 28 1 [30,24,60] (by decide)),(zu 43 1 [42,35,11] (by decide)),(zu 63 0 [62,59,47] (by decide))⟩,⟨(zu 18 1 [19,22,2] (by decide)),(zu 30 1 [31,26,22] (by decide)),(zl 47 1 [46,45,43,63,15] (by decide)),(zb 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2,(zb 22 0 (by decide)),bk1.1.2.1.2.2,bk1.1.2.1.2.2⟩,(zu 19 1 [17,23,27] (by decide)),(zl 31 0 [30,29,27,23,15] (by decide)),bk113.2.2.1.2.2⟩,⟨⟨Z300,(zb 59 5 (by decide)),Z300,Z300⟩,(zu 23 0 [31,7,55] (by decide)),bk37.1.2.1.1,(R (zl 54 1 [55,52,50,62,22] (by decide)) u117 117)⟩,⟨⟨Z590,(R (R (m.outerC [26,42,49] (by decide)) u43 43) u50 50),Z590,Z590⟩,(zu 27 0 [26,25,59] (by decide)),(zu 39 1 [37,35,55] (by decide)),(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨(zu 15 0 [11,7,31] (by decide)),(zu 29 0 [31,25,61] (by decide)),(zu 45 1 [47,41,13] (by decide)),(zu 63 1 [62,59,47] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 31 0 (by decide)),Z139,Z139⟩,(zl 21 0 [20,23,17,5,53] (by decide)),(zl 31 1 [29,27,23,15,63] (by decide)),(zu 51 1 [50,59,19] (by decide))⟩,⟨⟨Z374,(R (R (m.outerC [1,41,50] (by decide)) u42 42) u51 51),Z374,Z374⟩,(zu 23 1 [21,7,55] (by decide)),bk101.1.2.2.2.2,(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨⟨Z692,(R (R (m.outerC [37,41,49] (by decide)) u42 42) u50 50),Z692,Z692⟩,(zu 27 0 [19,11,59] (by decide)),bk105.1.2.1.1,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨(zu 15 1 [13,11,31] (by decide)),(zu 29 1 [31,25,21] (by decide)),(zu 46 1 [47,42,38] (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 37 2 (by decide)),Z176,Z176⟩,(zu 22 0 [18,6,54] (by decide)),(zu 34 1 [35,38,50] (by decide)),(zu 53 0 [55,37,21] (by decide))⟩,⟨⟨Z459,(R (R (m.outerC [11,41,50] (by decide)) u42 42) u51 51),Z459,Z459⟩,(R (R (zl 25 0 [24,27,29,9,57] (by decide)) u25 25) u58 58),bk101.2.2.2.1,(R (zl 57 1 [56,59,61,49,41] (by decide)) u121 121)⟩,⟨⟨Z732,(R (R (m.outerC [41,50,59] (by decide)) u42 42) u51 51),Z732,Z732⟩,(zu 27 1 [25,11,59] (by decide)),bk105.2.2.1.2.1,(zu 62 1 [60,58,46] (by decide))⟩,⟨(zu 17 1 [19,21,1] (by decide)),(zu 30 0 [31,26,62] (by decide)),(zl 47 0 [46,45,43,39,63] (by decide)),(zb 7 4 (by decide))⟩⟩,⟨⟨⟨Z260,(zb 51 0 (by decide)),Z260,Z260⟩,(zu 23 0 [22,21,55] (by decide)),(zl 35 0 [34,33,39,43,3] (by decide)),(m.sepC 54 (by decide))⟩,⟨⟨Z543,(R (R (m.outerC [21,41,49] (by decide)) u42 42) u50 50),Z543,Z543⟩,(zu 26 0 [30,18,10] (by decide)),(zu 39 0 [37,35,55] (by decide)),(R (zl 58 1 [56,62,50,42,26] (by decide)) u121 121)⟩,⟨(zu 15 0 [14,13,11] (by decide)),(zu 28 1 [24,20,60] (by decide)),(zu 43 1 [41,47,11] (by decide)),(zu 63 0 [62,47,31] (by decide))⟩,⟨(zu 18 1 [19,2,50] (by decide)),(zu 30 1 [31,22,62] (by decide)),bk113.1.1.1.1,(zb 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z61,(zb 25 2 (by decide)),Z61,Z61⟩,(zl 19 1 [18,17,27,3,51] (by decide)),(zl 31 0 [30,27,23,15,63] (by decide)),bk113.2.1.1.2⟩,⟨⟨Z320,(m.conC 7 (by decide)),Z320,Z320⟩,(zu 23 1 [22,21,55] (by decide)),bk37.1.2.2.2.1,(m.sepC 55 (by decide))⟩,⟨⟨Z612,(R (R (m.outerC [28,42,49] (by decide)) u43 43) u50 50),Z612,Z612⟩,(zu 27 0 [26,19,11] (by decide)),(zu 39 1 [37,55,7] (by decide)),(R (R (R (zl 60 1 [62,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨(zl 15 0 [14,13,11,31,47] (by decide)),(zu 29 0 [25,21,13] (by decide)),(zu 45 1 [41,37,61] (by decide)),(zu 63 1 [62,47,31] (by decide))⟩⟩,⟨⟨⟨Z154,(zb 31 4 (by decide)),Z154,Z154⟩,(zu 21 1 [23,17,53] (by decide)),(zu 33 1 [35,37,49] (by decide)),(zu 51 1 [49,55,19] (by decide))⟩,⟨⟨Z378,(R (R (R (m.outerC [2,41,49] (by decide)) u3 3) u42 42) u50 50),Z378,Z378⟩,(zu 23 1 [31,7,55] (by decide)),bk37.2.2.1.2.2,(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨⟨Z708,(R (R (m.outerC [38,41,49] (by decide)) u42 42) u50 50),Z708,Z708⟩,(zu 27 1 [26,25,59] (by decide)),bk105.1.1.1.2,(R (R (zl 62 0 [63,60,58,54,46] (by decide)) u59 59) u61 61)⟩,⟨(zu 15 1 [13,31,47] (by decide)),(zu 29 1 [31,21,61] (by decide)),(zu 46 1 [47,38,14] (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z181,(zb 38 4 (by decide)),Z181,Z181⟩,(zu 22 1 [23,20,18] (by decide)),(zu 34 1 [35,50,2] (by decide)),(zu 53 1 [55,49,21] (by decide))⟩,⟨⟨Z497,(R (R (m.outerC [13,41,50] (by decide)) u42 42) u51 51),Z497,Z497⟩,(zu 25 1 [24,17,57] (by decide)),bk101.2.1.2.2.2,(zu 58 1 [59,62,50] (by decide))⟩,⟨⟨Z747,(R (R (m.outerC [42,47,50] (by decide)) u43 43) u51 51),Z747,Z747⟩,(zu 27 1 [19,11,59] (by decide)),(zu 43 0 [47,35,11] (by decide)),(zl 62 1 [63,60,58,54,30] (by decide))⟩,⟨(R (zl 17 1 [16,19,21,25,1] (by decide)) u81 81),(zu 30 0 [28,22,14] (by decide)),(zl 47 0 [46,43,39,63,15] (by decide)),(zb 11 0 (by decide))⟩⟩,⟨⟨⟨Z264,(zb 55 2 (by decide)),Z264,Z264⟩,(zu 23 0 [22,31,7] (by decide)),(zl 35 0 [33,39,43,51,3] (by decide)),(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z547,(R (R (m.outerC [21,42,50] (by decide)) u43 43) u51 51),Z547,Z547⟩,(R (zl 26 0 [27,30,18,10,58] (by decide)) u59 59),(zu 39 0 [37,55,7] (by decide)),(R (R (zl 59 0 [58,57,63,43,27] (by decide)) u58 58) u59 59)⟩,⟨(zu 15 0 [14,11,7] (by decide)),(zl 28 1 [29,30,24,12,60] (by decide)),(zu 43 1 [47,35,59] (by decide)),(zu 63 0 [61,55,47] (by decide))⟩,⟨(zu 18 1 [26,2,50] (by decide)),(zu 30 1 [28,22,62] (by decide)),bk113.1.1.2.2.1,(zb 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,(zb 19 4 (by decide)),Z35,Z35⟩,(zl 19 0 [18,17,23,27,51] (by decide)),(zu 30 1 [22,14,62] (by decide)),bk113.2.1.1.1⟩,⟨⟨Z289,(m.conC 2 (by decide)),Z289,Z289⟩,(zu 23 0 [21,19,55] (by decide)),(zl 35 1 [34,39,43,51,3] (by decide)),(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z558,(R (R (m.outerC [25,41,49] (by decide)) u42 42) u50 50),Z558,Z558⟩,(zl 26 1 [27,24,30,10,58] (by decide)),(zu 39 1 [38,35,47] (by decide)),(zu 59 1 [58,63,27] (by decide))⟩,⟨(zu 15 0 [14,31,47] (by decide)),(zu 29 0 [28,31,61] (by decide)),(zu 45 0 [47,37,61] (by decide)),(zu 63 0 [59,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.2.2.1,(zb 26 1 (by decide)),bk65.2.2.2.2.1,bk65.2.2.2.2.1⟩,(R (R (R (zl 20 0 [21,16,28,4,52] (by decide)) u5 5) u17 17) u53 53),(zu 31 1 [27,15,63] (by decide)),(zu 51 0 [55,35,19] (by decide))⟩,⟨⟨Z336,(zb 62 0 (by decide)),Z336,Z336⟩,(zu 23 1 [22,31,55] (by decide)),bk101.1.2.1.1,(zl 55 0 [54,53,63,39,23] (by decide))⟩,⟨⟨Z617,(R (R (m.outerC [31,42,50] (by decide)) u43 43) u51 51),Z617,Z617⟩,(zu 27 0 [25,31,59] (by decide)),(zl 39 1 [38,37,47,55,7] (by decide)),(R (R (zl 61 0 [60,63,57,53,45] (by decide)) u58 58) u61 61)⟩,⟨(zu 15 1 [14,11,7] (by decide)),(zu 29 1 [28,31,21] (by decide)),(R (zl 45 1 [44,47,37,61,13] (by decide)) u109 109),(zu 63 1 [61,55,31] (by decide))⟩⟩,⟨⟨⟨Z159,(zb 35 0 (by decide)),Z159,Z159⟩,(zl 21 1 [20,23,29,5,53] (by decide)),(R (zl 33 1 [32,35,37,41,1] (by decide)) u97 97),(zu 51 1 [55,59,19] (by decide))⟩,⟨⟨Z399,(R (R (m.outerC [7,41,49] (by decide)) u42 42) u50 50),Z399,Z399⟩,(zl 23 1 [21,19,31,7,55] (by decide)),bk37.2.1.2.1,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z716,(R (R (m.outerC [41,47,49] (by decide)) u42 42) u50 50),Z716,Z716⟩,(zu 27 1 [26,19,59] (by decide)),bk105.2.2.2.2.2,(R (R (zl 62 0 [60,58,54,46,30] (by decide)) u59 59) u61 61)⟩,⟨(zl 15 1 [14,13,11,7,31] (by decide)),(zu 29 1 [21,13,61] (by decide)),(R (zl 46 1 [47,44,42,38,62] (by decide)) u109 109),(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z186,(zb 47 0 (by decide)),Z186,Z186⟩,(zl 22 1 [23,20,18,6,54] (by decide)),(R (zl 34 1 [35,32,38,42,50] (by decide)) u97 97),(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨(R Z507 u73 73),(R (m.outerC [14,41,59] (by decide)) u42 42),(R Z507 u73 73),(R Z507 u73 73)⟩,(zl 25 1 [24,27,29,17,9] (by decide)),(zu 39 0 [38,35,47] (by decide)),(zu 58 1 [59,42,26] (by decide))⟩,⟨⟨Z771,(R (R (m.outerC [42,50,55] (by decide)) u43 43) u51 51),Z771,Z771⟩,(zu 28 1 [29,24,20] (by decide)),(zu 43 1 [42,47,59] (by decide)),(zu 63 0 [62,61,47] (by decide))⟩,⟨(zu 18 0 [19,22,26] (by decide)),(zu 30 1 [31,28,22] (by decide)),(zu 47 1 [39,63,15] (by decide)),(zb 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1,(zb 21 2 (by decide)),bk1.1.1.2.2.1,bk1.1.1.2.2.1⟩,(zl 19 0 [17,23,27,3,51] (by decide)),(zu 31 0 [30,29,63] (by decide)),bk113.2.2.2.2.1⟩,⟨⟨(R Z295 u69 69),(m.conC 8 (by decide)),(R Z295 u69 69),(R Z295 u69 69)⟩,(zu 23 0 [19,31,7] (by decide)),(R (R (R u101 (R (R (zl 36 1 [37,38,32,44,52,4] (by decide)) u69 69) u97 97) 101) u109 109) u117 117),(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨Z587,(R (m.outerC [26,31,42] (by decide)) u43 43),Z587,Z587⟩,(zu 27 0 [26,25,31] (by decide)),(zu 39 1 [38,47,7] (by decide)),(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨(zu 15 0 [13,7,31] (by decide)),(zu 29 0 [28,21,61] (by decide)),(R (R (zl 45 0 [44,41,37,61,13] (by decide)) u42 42) u45 45),(zu 63 1 [62,61,47] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2,(zb 26 5 (by decide)),bk65.2.1.1.2,bk65.2.1.1.2⟩,(R (R (R (zl 20 1 [22,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(zl 31 1 [30,29,27,15,63] (by decide)),(zu 51 1 [50,55,35] (by decide))⟩,⟨⟨(R Z350 u69 69),(zb 62 3 (by decide)),(R Z350 u69 69),(R Z350 u69 69)⟩,(zu 23 1 [21,19,55] (by decide)),bk101.1.1.2.1,(zu 55 1 [53,63,23] (by decide))⟩,⟨⟨Z647,(R (R (m.outerC [35,41,50] (by decide)) u42 42) u51 51),Z647,Z647⟩,(zu 27 0 [31,19,11] (by decide)),(R (R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u109 109) u121 121),(R (zl 61 0 [63,57,53,45,29] (by decide)) u58 58)⟩,⟨(zu 15 1 [14,7,47] (by decide)),(zu 29 1 [28,25,61] (by decide)),(zu 46 0 [47,38,14] (by decide)),(zu 63 1 [59,47,31] (by decide))⟩⟩,⟨⟨⟨Z173,(zb 35 4 (by decide)),Z173,Z173⟩,(zu 22 0 [20,18,54] (by decide)),(m.sepC 34 (by decide)),(m.sepC 53 (by decide))⟩,⟨⟨Z403,(R (m.outerC [11,37,49] (by decide)) u50 50),Z403,Z403⟩,(R (R (R (zl 24 1 [26,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),bk37.2.2.1.2.1,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨Z722,(R (R (m.outerC [41,49,61] (by decide)) u42 42) u50 50),Z722,Z722⟩,(zu 27 1 [25,31,59] (by decide)),bk105.2.1.2.2.1,(zu 62 1 [63,54,30] (by decide))⟩,⟨(zu 17 0 [19,25,1] (by decide)),(zu 30 0 [31,28,62] (by decide)),(R (zl 46 1 [44,42,38,62,14] (by decide)) u109 109),(zb 7 1 (by decide))⟩⟩,⟨⟨⟨Z247,(zb 47 4 (by decide)),Z247,Z247⟩,(zu 23 0 [22,21,19] (by decide)),(zu 35 0 [33,43,51] (by decide)),(R (zl 53 1 [52,55,49,37,21] (by decide)) u117 117)⟩,⟨⟨Z518,(R (R (m.outerC [19,41,50] (by decide)) u42 42) u51 51),Z518,Z518⟩,(zl 25 1 [24,29,17,9,57] (by decide)),(zu 39 0 [38,47,7] (by decide)),(zu 58 1 [50,42,26] (by decide))⟩,⟨(zl 14 1 [15,10,6,30,46] (by decide)),(zu 28 1 [30,20,12] (by decide)),(zu 43 1 [42,59,11] (by decide)),(zu 63 0 [62,59,31] (by decide))⟩,⟨(zu 18 1 [19,22,50] (by decide)),(zu 30 1 [31,26,14] (by decide)),(zl 47 1 [46,45,39,63,15] (by decide)),(zb 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2,(zb 22 3 (by decide)),bk1.1.2.2.1.2,bk1.1.2.2.1.2⟩,(zl 19 1 [18,17,23,27,3] (by decide)),(zl 31 0 [30,29,27,23,63] (by decide)),bk113.2.1.2.2.2⟩,⟨⟨Z308,(m.conC 0 (by decide)),Z308,Z308⟩,(zu 23 1 [22,21,19] (by decide)),bk37.1.2.1.2,(R (zl 54 1 [55,52,50,38,22] (by decide)) u117 117)⟩,⟨⟨Z591,(R (R (m.outerC [26,42,50] (by decide)) u43 43) u51 51),Z591,Z591⟩,(zu 27 0 [26,31,19] (by decide)),(zu 39 1 [37,35,7] (by decide)),(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨(zu 15 0 [11,7,47] (by decide)),(zu 29 0 [31,21,13] (by decide)),(zu 45 1 [47,37,61] (by decide)),(zu 63 1 [62,59,31] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 31 1 (by decide)),Z141,Z141⟩,(zl 21 0 [23,17,29,5,53] (by decide)),(m.sepC 33 (by decide)),(zu 51 1 [50,35,19] (by decide))⟩,⟨⟨Z375,(R (R (m.outerC [1,42,49] (by decide)) u43 43) u50 50),Z375,Z375⟩,(zu 23 1 [19,31,7] (by decide)),bk101.2.1.1.1,(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨⟨Z697,(R (R (m.outerC [37,41,50] (by decide)) u42 42) u51 51),Z697,Z697⟩,(zu 27 1 [26,25,31] (by decide)),bk105.1.2.1.2,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨(zu 15 1 [13,11,47] (by decide)),(zu 29 1 [31,25,13] (by decide)),(zu 46 1 [47,42,62] (by decide)),(zb 1 1 (by decide))⟩⟩,⟨⟨⟨Z177,(zb 37 3 (by decide)),Z177,Z177⟩,(zl 22 0 [23,20,18,30,54] (by decide)),(zu 34 1 [35,38,2] (by decide)),(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨Z470,(R (R (m.outerC [11,42,49] (by decide)) u43 43) u50 50),Z470,Z470⟩,(R (R (zl 25 0 [24,27,17,9,57] (by decide)) u25 25) u58 58),bk101.2.2.2.2.1,(R (zl 57 1 [56,59,61,49,25] (by decide)) u121 121)⟩,⟨⟨Z736,(R (R (m.outerC [41,50,61] (by decide)) u42 42) u51 51),Z736,Z736⟩,(zu 27 1 [31,19,11] (by decide)),(zl 42 1 [43,46,34,58,10] (by decide)),(zu 62 1 [60,58,30] (by decide))⟩,⟨(zu 17 1 [19,21,49] (by decide)),(zu 30 0 [31,22,14] (by decide)),(zl 47 0 [46,45,43,39,15] (by decide)),(zb 7 5 (by decide))⟩⟩,⟨⟨⟨Z261,(zb 51 2 (by decide)),Z261,Z261⟩,(zu 23 0 [22,19,31] (by decide)),(zl 35 0 [34,33,39,51,3] (by decide)),(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨Z544,(R (R (m.outerC [21,41,50] (by decide)) u42 42) u51 51),Z544,Z544⟩,(R (R (zl 26 0 [27,24,30,18,58] (by decide)) u25 25) u59 59),(zu 39 0 [37,35,7] (by decide)),(m.sepC 59 (by decide))⟩,⟨(zu 15 0 [14,13,7] (by decide)),(zu 28 1 [24,12,60] (by decide)),(zu 43 1 [41,35,59] (by decide)),(zu 63 0 [61,59,55] (by decide))⟩,⟨(zu 18 1 [22,26,2] (by decide)),(zu 30 1 [31,14,62] (by decide)),(R (R (R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113) u117 117) u121 121),(zb 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1,(zb 25 3 (by decide)),bk65.1.1.2.2.1,bk65.1.1.2.2.1⟩,(zl 19 1 [18,23,27,3,51] (by decide)),(zl 31 0 [29,27,23,15,63] (by decide)),(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨(R (R Z326 u3 3) u5 5),(zb 61 2 (by decide)),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(zu 23 1 [22,19,31] (by decide)),bk37.1.2.2.2.2,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨Z613,(R (R (m.outerC [28,42,50] (by decide)) u43 43) u51 51),Z613,Z613⟩,(zu 27 0 [26,19,59] (by decide)),(zu 39 1 [35,47,55] (by decide)),(m.sepC 61 (by decide))⟩,⟨(zu 15 1 [14,13,11] (by decide)),(zu 29 0 [25,21,61] (by decide)),(zu 45 1 [41,37,13] (by decide)),(zu 63 1 [61,59,55] (by decide))⟩⟩,⟨⟨⟨Z155,(zb 31 5 (by decide)),Z155,Z155⟩,(zu 21 1 [17,5,53] (by decide)),(zu 33 1 [35,37,1] (by decide)),(zu 51 1 [49,59,35] (by decide))⟩,⟨⟨Z379,(R (R (R (m.outerC [2,41,50] (by decide)) u3 3) u42 42) u51 51),Z379,Z379⟩,(zl 23 1 [22,21,19,31,7] (by decide)),bk37.2.2.2.1,(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨⟨Z709,(R (R (m.outerC [38,41,50] (by decide)) u42 42) u51 51),Z709,Z709⟩,(zu 27 1 [26,31,19] (by decide)),bk105.1.1.2.1,(R (R (zl 62 0 [63,60,58,54,30] (by decide)) u59 59) u61 61)⟩,⟨(zu 15 1 [11,7,31] (by decide)),(zu 29 1 [31,13,61] (by decide)),(zu 46 1 [47,62,14] (by decide)),(zb 1 3 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 38 5 (by decide)),Z182,Z182⟩,(zu 22 1 [23,18,54] (by decide)),(zu 34 1 [38,42,50] (by decide)),(zu 53 1 [55,61,37] (by decide))⟩,⟨⟨Z498,(R (R (m.outerC [13,42,49] (by decide)) u43 43) u50 50),Z498,Z498⟩,(zu 25 1 [24,9,57] (by decide)),bk101.2.2.1.1,(zu 58 1 [59,62,42] (by decide))⟩,⟨⟨Z748,(R (R (m.outerC [42,49,55] (by decide)) u43 43) u50 50),Z748,Z748⟩,(zl 27 1 [26,25,31,19,59] (by decide)),(zu 43 0 [47,59,11] (by decide)),(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨(R (zl 17 1 [16,19,21,1,49] (by decide)) u81 81),(zu 30 0 [26,22,14] (by decide)),(zl 47 0 [45,43,39,63,15] (by decide)),(zb 11 1 (by decide))⟩⟩,⟨⟨⟨Z265,(zb 55 3 (by decide)),Z265,Z265⟩,(zu 23 0 [22,31,55] (by decide)),(zl 35 1 [34,33,39,43,51] (by decide)),(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨Z548,(R (R (m.outerC [22,41,49] (by decide)) u42 42) u50 50),Z548,Z548⟩,(zu 26 1 [27,30,58] (by decide)),(zu 39 0 [35,47,55] (by decide)),(R (R (zl 59 0 [58,57,51,43,27] (by decide)) u58 58) u59 59)⟩,⟨(zu 15 0 [14,11,31] (by decide)),(m.sepC 29 (by decide)),(zu 43 1 [47,59,11] (by decide)),(zu 63 0 [61,55,31] (by decide))⟩,⟨(R (zl 18 1 [19,16,22,26,50] (by decide)) u81 81),(zu 30 1 [28,14,62] (by decide)),bk113.1.1.2.1,(zb 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2,(zb 19 5 (by decide)),bk1.1.1.2.2.2,bk1.1.1.2.2.2⟩,(zl 19 0 [18,17,23,3,51] (by decide)),(zl 30 1 [31,28,26,22,62] (by decide)),bk113.1.2.2.2.2⟩,⟨⟨Z292,(zb 59 0 (by decide)),Z292,Z292⟩,(zu 23 0 [21,31,7] (by decide)),(zl 35 1 [33,39,43,51,3] (by decide)),(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨(R Z561 u73 73),(R (R (m.outerC [25,41,50] (by decide)) u42 42) u51 51),(R Z561 u73 73),(R Z561 u73 73)⟩,(zl 26 1 [27,24,18,10,58] (by decide)),(zu 39 1 [38,35,55] (by decide)),(zu 59 1 [57,63,27] (by decide))⟩,⟨(zu 15 0 [13,11,7] (by decide)),(zu 29 0 [28,25,21] (by decide)),(zu 45 0 [47,37,13] (by decide)),(zu 63 0 [55,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.2.2,(zb 26 2 (by decide)),bk65.2.1.2.2.2,bk65.2.1.2.2.2⟩,(zu 20 1 [21,22,28] (by decide)),(zu 31 1 [23,15,63] (by decide)),(zu 51 0 [59,35,19] (by decide))⟩,⟨⟨Z343,(m.conC 6 (by decide)),Z343,Z343⟩,(zu 23 1 [22,7,55] (by decide)),bk101.1.2.1.2,(zl 55 0 [54,51,63,39,23] (by decide))⟩,⟨⟨Z618,(R (m.outerC [35,37,49] (by decide)) u50 50),Z618,Z618⟩,(zu 27 0 [25,19,11] (by decide)),(zl 39 1 [38,35,47,55,7] (by decide)),(R (R (zl 61 0 [60,63,57,53,29] (by decide)) u58 58) u61 61)⟩,⟨(zu 15 1 [14,11,31] (by decide)),(zu 29 1 [28,31,13] (by decide)),(R (zl 45 1 [44,41,37,61,13] (by decide)) u109 109),(zu 63 1 [61,47,31] (by decide))⟩⟩,⟨⟨⟨Z160,(zb 35 1 (by decide)),Z160,Z160⟩,(zl 21 1 [20,17,29,5,53] (by decide)),(R (zl 33 1 [32,35,37,49,1] (by decide)) u97 97),(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨Z400,(R (R (m.outerC [7,41,50] (by decide)) u42 42) u51 51),Z400,Z400⟩,(zu 24 1 [25,26,28] (by decide)),bk37.2.1.2.2.1,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨Z719,(R (R (m.outerC [41,47,50] (by decide)) u42 42) u51 51),Z719,Z719⟩,(zu 27 1 [26,11,59] (by decide)),bk105.2.2.1.2.2,(zu 62 1 [63,58,54] (by decide))⟩,⟨(zl 15 1 [14,13,7,31,47] (by decide)),(m.sepC 30 (by decide)),(R (zl 46 1 [47,44,42,38,14] (by decide)) u109 109),(m.conC 6 (by decide))⟩⟩,⟨⟨⟨Z187,(zb 47 1 (by decide)),Z187,Z187⟩,(zl 22 1 [23,18,30,6,54] (by decide)),(R (zl 34 1 [32,38,42,50,2] (by decide)) u97 97),(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨(R Z509 u73 73),(R (R (m.outerC [14,42,49] (by decide)) u43 43) u50 50),(R Z509 u73 73),(R Z509 u73 73)⟩,(zl 25 1 [24,27,29,17,57] (by decide)),(zu 39 0 [38,35,55] (by decide)),(zu 58 1 [62,50,42] (by decide))⟩,⟨⟨Z772,(R (R (m.outerC [42,50,59] (by decide)) u43 43) u51 51),Z772,Z772⟩,(zu 28 1 [30,24,20] (by decide)),(zu 43 1 [42,47,11] (by decide)),(zu 63 0 [62,61,31] (by decide))⟩,⟨(R (R (R (zl 18 0 [16,22,26,2,50] (by decide)) u3 3) u17 17) u51 51),(zu 30 1 [31,28,14] (by decide)),(zl 47 1 [46,45,43,39,63] (by decide)),(zb 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.1,(zb 21 3 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,(zu 19 1 [18,23,27] (by decide)),(zu 31 0 [29,23,63] (by decide)),bk113.2.2.2.2.2⟩,⟨⟨(R Z296 u69 69),(zb 59 3 (by decide)),(R Z296 u69 69),(R Z296 u69 69)⟩,(zu 23 0 [19,31,55] (by decide)),(m.sepC 37 (by decide)),(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z588,(R (R (m.outerC [26,41,49] (by decide)) u42 42) u50 50),Z588,Z588⟩,(zu 27 0 [26,25,19] (by decide)),(zu 39 1 [38,55,7] (by decide)),(zl 59 1 [58,57,63,43,27] (by decide))⟩,⟨(zu 15 0 [13,7,47] (by decide)),(zu 29 0 [31,25,21] (by decide)),(zu 45 1 [47,41,37] (by decide)),(zu 63 1 [62,61,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1,(zb 28 3 (by decide)),bk65.2.1.2.1,bk65.2.1.2.1⟩,(zl 21 0 [20,23,17,29,5] (by decide)),(zl 31 1 [30,29,23,15,63] (by decide)),(zu 51 1 [50,55,19] (by decide))⟩,⟨⟨(R Z352 u69 69),(zb 62 4 (by decide)),(R Z352 u69 69),(R Z352 u69 69)⟩,(zu 23 1 [21,31,7] (by decide)),bk101.1.1.2.2.1,(zu 55 1 [51,63,23] (by decide))⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (m.outerC [35,42,49] (by decide)) u43 43) u50 50),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,(zu 27 0 [31,19,59] (by decide)),bk105.1.1.2.2.2,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨(zu 15 1 [14,31,47] (by decide)),(zu 29 1 [28,21,61] (by decide)),(zu 46 0 [47,62,14] (by decide)),(zu 63 1 [55,47,31] (by decide))⟩⟩,⟨⟨⟨Z174,(zb 35 5 (by decide)),Z174,Z174⟩,(zu 22 0 [20,30,6] (by decide)),(R (R (R (R (zl 34 0 [32,38,42,50,2] (by decide)) u3 3) u33 33) u43 43) u51 51),(zu 53 0 [55,61,37] (by decide))⟩,⟨⟨Z404,(R (m.outerC [11,37,50] (by decide)) u51 51),Z404,Z404⟩,(m.sepC 25 (by decide)),(zl 38 0 [39,34,46,54,6] (by decide)),(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z723,(R (R (m.outerC [41,49,62] (by decide)) u42 42) u50 50),Z723,Z723⟩,(zu 27 1 [25,19,11] (by decide)),bk105.2.1.2.1,(zu 62 1 [63,46,30] (by decide))⟩,⟨(zu 17 0 [21,25,1] (by decide)),(zu 30 0 [31,26,22] (by decide)),(m.sepC 47 (by decide)),(zb 7 2 (by decide))⟩⟩,⟨⟨⟨Z258,(m.conC 10 (by decide)),Z258,Z258⟩,(zu 23 0 [22,21,31] (by decide)),(zu 35 0 [43,51,3] (by decide)),(R (zl 53 1 [52,55,61,37,21] (by decide)) u117 117)⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (m.outerC [19,42,49] (by decide)) u43 43) u50 50),(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,(zl 25 1 [27,29,17,9,57] (by decide)),(zu 39 0 [38,55,7] (by decide)),(R (zl 58 1 [59,56,62,50,26] (by decide)) u121 121)⟩,⟨(zl 14 1 [12,10,6,30,46] (by decide)),(zu 28 1 [30,12,60] (by decide)),(zu 43 1 [41,47,35] (by decide)),(zu 63 0 [62,55,47] (by decide))⟩,⟨(zu 18 1 [19,26,2] (by decide)),(zu 30 1 [31,26,62] (by decide)),(zl 47 1 [46,43,39,63,15] (by decide)),(zb 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.2.1,(zb 25 0 (by decide)),bk1.1.2.2.2.1,bk1.1.2.2.2.1⟩,(zl 19 1 [18,17,23,27,51] (by decide)),(zl 31 0 [30,29,27,15,63] (by decide)),bk113.2.1.2.2.1⟩,⟨⟨Z309,(zb 61 0 (by decide)),Z309,Z309⟩,(zu 23 1 [22,21,31] (by decide)),bk37.1.2.2.1,(R (zl 54 1 [55,52,62,38,22] (by decide)) u117 117)⟩,⟨⟨Z597,(R (R (m.outerC [28,41,49] (by decide)) u42 42) u50 50),Z597,Z597⟩,(zu 27 0 [26,31,11] (by decide)),(zu 39 1 [37,47,55] (by decide)),(zu 60 1 [61,62,28] (by decide))⟩,⟨(zu 15 0 [11,31,47] (by decide)),(zu 29 0 [31,21,61] (by decide)),(zu 45 1 [47,37,13] (by decide)),(zu 63 1 [62,55,47] (by decide))⟩⟩,⟨⟨⟨Z152,(zb 31 2 (by decide)),Z152,Z152⟩,(zu 21 1 [20,5,53] (by decide)),(zu 33 0 [35,37,1] (by decide)),(zu 51 1 [49,55,59] (by decide))⟩,⟨⟨Z376,(R (R (m.outerC [1,42,50] (by decide)) u43 43) u51 51),Z376,Z376⟩,(zu 23 1 [19,31,55] (by decide)),(zl 37 1 [39,33,45,53,5] (by decide)),(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨Z698,(R (R (m.outerC [37,42,49] (by decide)) u43 43) u50 50),Z698,Z698⟩,(zu 27 1 [26,25,19] (by decide)),bk105.1.2.2.1,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨(zu 15 1 [13,7,31] (by decide)),(zu 29 1 [31,25,61] (by decide)),(zu 46 1 [47,42,14] (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z179,(zb 37 4 (by decide)),Z179,Z179⟩,(zl 22 0 [23,20,30,6,54] (by decide)),(zu 34 1 [35,42,50] (by decide)),(zu 53 1 [55,49,61] (by decide))⟩,⟨⟨Z473,(R (R (m.outerC [11,42,50] (by decide)) u43 43) u51 51),Z473,Z473⟩,(R (R (zl 25 0 [24,29,17,9,57] (by decide)) u25 25) u58 58),bk101.2.2.2.2.2,(R (zl 57 1 [56,59,49,41,25] (by decide)) u121 121)⟩,⟨⟨Z742,(R (R (m.outerC [41,50,62] (by decide)) u42 42) u51 51),Z742,Z742⟩,(zu 27 1 [31,19,59] (by decide)),(m.sepC 43 (by decide)),(zu 62 1 [58,54,30] (by decide))⟩,⟨(zu 17 1 [19,25,49] (by decide)),(zu 30 0 [31,22,62] (by decide)),(zl 47 0 [46,45,43,63,15] (by decide)),(zb 10 0 (by decide))⟩⟩,⟨⟨⟨Z262,(zb 55 0 (by decide)),Z262,Z262⟩,(zu 23 0 [22,19,7] (by decide)),(zl 35 0 [34,33,43,51,3] (by decide)),(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨Z545,(R (m.outerC [21,41,59] (by decide)) u42 42),Z545,Z545⟩,(R (R (zl 26 0 [27,24,30,10,58] (by decide)) u25 25) u59 59),(zu 39 0 [37,47,55] (by decide)),(R (R (zl 59 0 [58,57,63,51,43] (by decide)) u58 58) u59 59)⟩,⟨(zu 15 0 [14,13,31] (by decide)),(zu 28 1 [20,12,60] (by decide)),(zu 43 1 [41,35,11] (by decide)),(zu 63 0 [61,59,47] (by decide))⟩,⟨(zu 18 1 [22,26,50] (by decide)),(zu 30 1 [28,26,22] (by decide)),bk113.1.1.2.2.2,(zb 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.2.2.2.2.2,(zb 25 4 (by decide)),bk65.2.2.2.2.2,bk65.2.2.2.2.2⟩,(zl 19 1 [17,23,27,3,51] (by decide)),(zu 31 1 [29,23,15] (by decide)),(m.sepC 51 (by decide))⟩,⟨⟨Z331,(zb 61 3 (by decide)),Z331,Z331⟩,(zu 23 1 [22,19,7] (by decide)),bk37.2.1.1.1,(zl 55 0 [54,53,51,63,39] (by decide))⟩,⟨⟨Z614,(R (R (m.outerC [31,41,49] (by decide)) u42 42) u50 50),Z614,Z614⟩,(zu 27 0 [26,11,59] (by decide)),(zu 39 1 [35,47,7] (by decide)),(zu 61 0 [63,53,45] (by decide))⟩,⟨(zu 15 1 [14,13,7] (by decide)),(zu 29 0 [25,13,61] (by decide)),(zu 45 1 [41,61,13] (by decide)),(zu 63 1 [61,59,47] (by decide))⟩⟩,⟨⟨⟨Z156,(m.conC 11 (by decide)),Z156,Z156⟩,(zl 21 1 [20,23,17,29,5] (by decide)),(zu 33 1 [35,41,49] (by decide)),(zu 51 1 [49,59,19] (by decide))⟩,⟨⟨Z387,(R (R (R (m.outerC [2,42,49] (by decide)) u3 3) u43 43) u50 50),Z387,Z387⟩,(zl 23 1 [22,21,19,7,55] (by decide)),bk37.2.2.2.2.1,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨Z710,(R (R (m.outerC [38,42,49] (by decide)) u43 43) u50 50),Z710,Z710⟩,(zu 27 1 [26,31,11] (by decide)),bk105.2.1.1.1,(R (R (zl 62 0 [63,60,58,46,30] (by decide)) u59 59) u61 61)⟩,⟨(zu 15 1 [11,7,47] (by decide)),(zu 29 1 [25,21,13] (by decide)),(zu 46 1 [42,38,62] (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨⟨Z183,(zb 43 0 (by decide)),Z183,Z183⟩,(zu 22 1 [23,6,54] (by decide)),(zu 34 1 [38,42,2] (by decide)),(zu 53 1 [55,61,21] (by decide))⟩,⟨⟨Z501,(R (R (m.outerC [13,42,50] (by decide)) u43 43) u51 51),Z501,Z501⟩,(zu 25 1 [27,29,9] (by decide)),bk101.2.2.1.2.1,(zu 58 1 [59,62,26] (by decide))⟩,⟨⟨Z749,(R (R (m.outerC [42,49,59] (by decide)) u43 43) u50 50),Z749,Z749⟩,(zl 27 1 [26,25,31,11,59] (by decide)),(zu 43 0 [35,59,11] (by decide)),(m.sepC 63 (by decide))⟩,⟨(R (zl 17 1 [16,19,25,1,49] (by decide)) u81 81),(zu 30 0 [26,22,62] (by decide)),(zu 47 1 [45,39,63] (by decide)),(zb 11 2 (by decide))⟩⟩,⟨⟨⟨Z266,(m.conC 9 (by decide)),Z266,Z266⟩,(zu 23 0 [22,7,55] (by decide)),(zl 35 1 [34,33,39,43,3] (by decide)),(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨Z555,(R (R (m.outerC [22,41,50] (by decide)) u42 42) u51 51),Z555,Z555⟩,(zu 26 1 [27,18,58] (by decide)),(zu 39 0 [35,47,7] (by decide)),(R (zl 59 0 [58,63,51,43,27] (by decide)) u59 59)⟩,⟨(zu 15 0 [14,11,47] (by decide)),(zu 29 0 [28,31,25] (by decide)),(zl 43 1 [42,47,35,59,11] (by decide)),(zu 63 0 [61,47,31] (by decide))⟩,⟨(m.sepC 19 (by decide)),(zu 30 1 [26,22,14] (by decide)),bk113.1.2.2.2.1,(zb 19 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
