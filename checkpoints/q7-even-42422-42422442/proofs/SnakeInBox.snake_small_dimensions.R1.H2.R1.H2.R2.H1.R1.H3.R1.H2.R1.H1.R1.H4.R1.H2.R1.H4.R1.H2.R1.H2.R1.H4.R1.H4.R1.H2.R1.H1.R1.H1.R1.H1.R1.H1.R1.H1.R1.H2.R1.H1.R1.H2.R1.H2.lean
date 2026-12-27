import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s27929 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 1080956277196980264) (lf 1155209) (lf 1155209)) (lf 35737416605737) (lf 62127843385361) (lf 141304224686305)) (node (node (lf 3154370575) (lf 927851482052149320) (lf 3154370575) (lf 3154370575)) (lf 31339772813337) (lf 138553297830044) (lf 3359031)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 139104396091597) (lf 3482023)) (node (lf 1384613) (lf 5302198343) (lf 9445854497302812360888) (lf 79172488445968))) (node (node (node (lf 581647) (lf 1144008871808745516) (lf 581647) (lf 581647)) (lf 132503030849705) (lf 132506252353681) (lf 3358983)) (node (node (lf 82209907429036952849072136) (lf 1080977167917908046) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 66524279021593) (lf 140202699514015) (lf 3375433)) (node (lf 1318945) (lf 69823350956079) (lf 140203907735759) (lf 3391869)) (node (lf 12215238823) (lf 1679437) (lf 141304224719069) (lf 83570534809624))) (node (node (node (lf 11342585993) (lf 927840486935871540) (lf 11342585993) (lf 11342585993)) (lf 8855301943827497287824) (lf 2023575) (lf 3326229)) (node (node (lf 1243039680132513813) (lf 136347495841894) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 136902151184553) (lf 1908933) (lf 3277139)) (node (lf 53328528744465) (lf 105015911243935) (lf 9445818464107210014896) (lf 94564845781036)) (node (lf 12483657899) (lf 14832738445) (lf 9408965512754617893054) (lf 1008892086089154588))) (node (node (node (lf 1207006484530167821) (lf 1135007169977925686) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 9002857884217955877012) (lf 53332555767885) (lf 3326245)) (node (lf 84626873552489231146975240) (lf 35738222026781) (lf 15638012073) (lf 3260771)) (node (lf 123708011454621) (lf 141300197728441) (lf 16980549813) (lf 139646433280084)) (node (lf 131403519221903) (lf 8781650092566125265038) (lf 70926621089889) (lf 1080950779638841374)))) (node (node (node (node (lf 1220749) (lf 783720900813242412) (lf 1220749) (lf 1220749)) (lf 62126769446957) (lf 114912858284177) (lf 141303956250817)) (node (node (lf 96217938927759) (lf 1080973869383024712) (lf 96217938927759) (lf 96217938927759)) (lf 66524816023607) (lf 69825498701855) (lf 3506487)) (node (lf 103914654638229) (lf 139101174472877) (lf 15906480301) (lf 3252619)) (node (lf 3154452519) (lf 13826064583) (lf 1153058410180968632) (lf 1143993478645956624))) (node (node (node (lf 9666409167489918418952) (lf 900815590636716078) (lf 9666409167489918418952) (lf 9666409167489918418952)) (lf 106114751766697) (lf 22683730004) (lf 3490055)) (node (node (lf 114910844690577) (lf 123152953507924) (lf 114910844690577) (lf 114910844690577)) (lf 106115288719529) (lf 106390194929471084095471648) (lf 3490121)) (node (lf 53328528793629) (lf 69823216672799) (lf 139654084813006) (lf 3506557)) (node (lf 10920688686960707141640) (lf 6241755205) (lf 9335178535360133824700) (lf 1116976278525591576))) (node (node (node (lf 13490266249) (lf 1080962874266746932) (lf 13490266249) (lf 13490266249)) (lf 102816619602099) (lf 6510256153) (lf 3375385)) (node (node (lf 98966516727957) (lf 1135039055815131248) (lf 98966516727957) (lf 98966516727957)) (lf 9150449853405433594024) (lf 2007205) (lf 3211615)) (node (lf 106113677910173) (lf 140200551768223) (lf 9445818463007429755056) (lf 927841585642192950)) (node (lf 90673421238059478307602444) (lf 7449747535) (lf 70927023841377) (lf 1134992876326764572))) (node (node (node (lf 95118293082253) (lf 1116994970223263802) (lf 95118293082253) (lf 95118293082253)) (lf 93694038668630720082395158) (lf 53332555702301) (lf 3457321)) (node (lf 720660063086346376) (lf 68723839311925) (lf 1117024664621220008) (lf 3424615)) (node (lf 123708011454609) (lf 141300197630113) (lf 66528440279095) (lf 756683909886181392)) (node (lf 8781505959783715651726) (lf 44535523123217) (lf 141304359002361) (lf 774711502535229480)))) (node (node (node (node (lf 1613989) (lf 918828889634603052) (lf 1613989) (lf 1613989)) (lf 62125695639569) (lf 123709085556937) (lf 9482770506746634698944)) (node (node (lf 113260302041231) (lf 1008918474368221260) (lf 113260302041231) (lf 113260302041231)) (lf 35737953542169) (lf 15101321423) (lf 3408193)) (node (lf 1302559) (lf 1564735) (lf 62129856897103) (lf 3424633)) (node (lf 6912548903) (lf 936859236700815496) (lf 16913490106) (lf 774702706442207256))) (node (node (node (lf 4899086345) (lf 1008901981693804590) (lf 4899086345) (lf 4899086345)) (lf 132504104607917) (lf 696341) (lf 3293453)) (node (node (lf 7674638256168252850316) (lf 138546787532884) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 136901614297257) (lf 1013431976714698912) (lf 3391821)) (node (lf 53328528793617) (lf 106115691405471) (lf 13577380161132323242064) (lf 79171682992144)) (node (lf 128105521225897) (lf 7315496973) (lf 115457138711704186634747998) (lf 756690506955948060))) (node (node (node (lf 900812294652559497) (lf 900819988683227190) (lf 900812294652559497) (lf 900812294652559497)) (lf 1482805) (lf 8120967241) (lf 3490073)) (node (node (lf 3691241495) (lf 1144052852273938546) (lf 3691241495) (lf 3691241495)) (lf 105016045559979) (lf 7986798663) (lf 3375457)) (node (lf 123705863954585) (lf 96718788228421268288241712) (lf 942131) (lf 109958008569928)) (node (lf 8707709976289488437388) (lf 7449731087) (lf 70927023743073) (lf 810734801996120094))) (node (node (node (lf 112711552966797) (lf 105560767365184) (lf 112711552966797) (lf 112711552966797)) (lf 93696104730989123407757334) (lf 68725718491165) (lf 3440941)) (node (lf 828750302635262088) (lf 33538661785629) (lf 62129722466349) (lf 3178861)) (node (lf 1351717) (lf 9445602264933327044768) (lf 16712130743) (lf 819734304669483024)) (node (lf 26941189365801) (lf 53331750395977) (lf 141304358969569) (lf 837761897318531112)))) (node (node (node (node (lf 319497) (lf 94565651234860) (lf 319497) (lf 319497)) (lf 97318524526737) (lf 123709085556881) (lf 3449251)) (node (node (lf 82208726765350394861289480) (lf 1135019264605831244) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 66524279119897) (lf 140202833862815) (lf 3522881)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 69826438291535) (lf 3539321)) (node (lf 6912663591) (lf 1044949476249731208) (lf 114852675792889672658419772) (lf 864774698989781016))) (node (node (node (lf 22541666230281) (lf 819754095878783028) (lf 22541666230281) (lf 22541666230281)) (lf 132503030800529) (lf 2023647) (lf 3440913)) (node (node (lf 29139004497941) (lf 1117015860944191584) (lf 29139004497941) (lf 29139004497941)) (lf 101716973658265) (lf 942183) (lf 3457359)) (node (lf 35736342732817) (lf 140200686117047) (lf 13577380161132323012656) (lf 85768752758812)) (node (lf 8560118005452542083208) (lf 15906513101) (lf 9445881521099734106334) (lf 864776898013036572))) (node (node (node (lf 42334217707533) (lf 1008906379740315702) (lf 42334217707533) (lf 42334217707533)) (lf 93091568025198314593337364) (lf 1549304248956256328) (lf 3522845)) (node (lf 12282224791) (lf 138001260109995) (lf 16175145161) (lf 3490145)) (node (lf 88521223381137) (lf 96718788228420168508112928) (lf 66528305913909) (lf 123152148201556)) (node (lf 97318524477583) (lf 16040730831) (lf 70926889590849) (lf 927828392307965982))) (node (node (node (lf 3154255887) (lf 1116998268758147136) (lf 3154255887) (lf 3154255887)) (lf 9076653868811560468630) (lf 139103053652125) (lf 3506479)) (node (lf 12483526811) (lf 106115557187765) (lf 1639378441399271468) (lf 3375473)) (node (lf 99517413531813) (lf 13758963909) (lf 13872528070710259515448) (lf 918813496471814160)) (node (lf 62125695688745) (lf 53331750395921) (lf 141304358772929) (lf 927833889866104872))))) (node (node (node (node (node (lf 1220745) (lf 1116985074618613800) (lf 1220745) (lf 1220745)) (lf 26941055115281) (lf 62128917192721) (lf 141304224686273)) (node (node (lf 5301854223) (lf 109958813876296) (lf 5301854223) (lf 5301854223)) (lf 66524279136309) (lf 1826911) (lf 3408183)) (node (lf 85837127663781805736280076) (lf 106115557138589) (lf 132507057627309) (lf 3506545)) (node (lf 1417381) (lf 6912811079) (lf 1153058410315284664) (lf 1080943083057446928))) (node (node (node (lf 319511) (lf 810743598089142318) (lf 319511) (lf 319511)) (lf 106114751783057) (lf 8855446076609906933904) (lf 3383707)) (node (node (lf 82209907429036952849055752) (lf 1117005965339541582) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106115288719541) (lf 1144037465621381278) (lf 3408201)) (node (lf 18144022470681) (lf 69823350956063) (lf 140203907735727) (lf 3416479)) (node (lf 1384489) (lf 6241787981) (lf 141304224653533) (lf 1008889887065899032))) (node (node (node (lf 13490069641) (lf 98963697598516) (lf 13490069641) (lf 13490069641)) (lf 1466419) (lf 135254830006422) (lf 3162391)) (node (node (lf 10537345173) (lf 138546787532902) (lf 10537345173) (lf 10537345173)) (lf 136902151184537) (lf 1908901) (lf 3293523)) (node (lf 53330676293657) (lf 105015642808479) (lf 8892402629997261095088) (lf 95664357408814)) (node (lf 12483674283) (lf 8707854109071898083468) (lf 2105473) (lf 85769558212636))) (node (node (node (lf 10537279629) (lf 1144014369366884406) (lf 10537279629) (lf 10537279629)) (lf 9002857885867424645268) (lf 68725987057749) (lf 3375401)) (node (lf 101715094462613) (lf 68723839311931) (lf 136905372803273) (lf 3309923)) (node (lf 106113677861009) (lf 141300197728417) (lf 138555110105268) (lf 684626315848122384)) (node (lf 131403384971431) (lf 1712209) (lf 70926621089857) (lf 1116979577060474910)))) (node (node (node (node (lf 1351821) (lf 819749697832271916) (lf 1351821) (lf 1351821)) (lf 62125695672337) (lf 132506252353743) (lf 141303956119745)) (node (node (lf 113810124972175) (lf 1117002666804658248) (lf 113810124972175) (lf 113810124972175)) (lf 31339772715033) (lf 69825364353055) (lf 3391803)) (node (lf 103914654638221) (lf 103915996946589) (lf 139104127393965) (lf 3309943)) (node (lf 56628003282983) (lf 1646665) (lf 2056315) (lf 702645112404148248))) (node (node (node (lf 1122313) (lf 918829989146230830) (lf 1122313) (lf 1122313)) (lf 97318390276241) (lf 761941) (lf 3522823)) (node (node (lf 6493974569610265067656) (lf 7651246164) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106115288719513) (lf 141302345490593) (lf 3539273)) (node (lf 18144022437905) (lf 69823216607263) (lf 131957436039342) (lf 3539325)) (node (lf 10920724715757726105608) (lf 7315497029) (lf 9445872510601273245884) (lf 1134990677303509016))) (node (node (node (lf 92919001391241) (lf 1116991671688380468) (lf 92919001391241) (lf 92919001391241)) (lf 12215287987) (lf 8120868937) (lf 3408153)) (node (node (lf 1237015) (lf 1144046255204089968) (lf 1237015) (lf 1237015)) (lf 67624193450011) (lf 1099008067021340836) (lf 3244383)) (node (lf 123705863954589) (lf 1581121) (lf 958579) (lf 100062403919926)) (node (lf 6936768500368374268044) (lf 5436465167) (lf 70927023841345) (lf 1144000075715723292))) (node (node (node (lf 11611119757) (lf 900825486241366080) (lf 11611119757) (lf 11611119757)) (lf 93696104730989123407855654) (lf 68725718556749) (lf 3506473)) (node (lf 828750302635278484) (lf 35738221912093) (lf 1941613) (lf 3457383)) (node (lf 7084274890716363292816) (lf 7121298999747529801888) (lf 69826975162423) (lf 774698308395696144)) (node (lf 8781505959783715618958) (lf 62128917192783) (lf 141304359002353) (lf 783718701789986856)))) (node (node (node (node (lf 882795696851353736) (lf 927836088889360428) (lf 882795696851353736) (lf 882795696851353736)) (lf 62126769446929) (lf 132505178579145) (lf 9482770504547611443392)) (node (node (lf 113261375783055) (lf 112157837279308) (lf 113261375783055) (lf 113261375783055)) (lf 66524816023605) (lf 17114603743) (lf 3440961)) (node (lf 52231030431771) (lf 35738356244535) (lf 62129856897071) (lf 3449251)) (node (lf 3691372583) (lf 8560226109437932765320) (lf 2072701) (lf 783709905696964632))) (node (node (node (lf 2751668233) (lf 95665162862638) (lf 2751668233) (lf 2751668233)) (lf 132503030833297) (lf 5704818709) (lf 3326221)) (node (node (lf 7674638256168252850312) (lf 139646433378388) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 136901614297241) (lf 1153045214564941984) (lf 3539277)) (node (lf 53330676293663) (lf 140200686117051) (lf 13577380161132323242032) (lf 756688307127386136)) (node (lf 6789194545579406164104) (lf 100344827939109294114897932) (lf 115457138711704186634747966) (lf 774704905465462812))) (node (node (node (lf 1155085) (lf 918834387192741942) (lf 1155085) (lf 1155085)) (lf 33538930286629) (lf 6510157849) (lf 3391773)) (node (lf 1252030385236410391) (lf 103916399648923) (lf 6912794663) (lf 3408225)) (node (lf 106113677910161) (lf 96718788228421268288241696) (lf 2007157) (lf 112157031825484)) (node (lf 1433647) (lf 100949364644900102929432590) (lf 70927023743041) (lf 819742001250877470))) (node (node (node (lf 918828892453732493) (lf 1008911877298454592) (lf 918828892453732493) (lf 918828892453732493)) (lf 9076653869361651925142) (lf 139103322218701) (lf 3359023)) (node (lf 1269787) (lf 68723570810925) (lf 68726792233005) (lf 3309933)) (node (lf 29140078370853) (lf 1613893) (lf 17114783927) (lf 837748703178997776)) (node (lf 35737416622125) (lf 62127843418185) (lf 141304358969537) (lf 864783495082803240)))) (node (node (node (node (lf 581641) (lf 1080958476220235820) (lf 581641) (lf 581641)) (lf 132503030849709) (lf 132505178579089) (lf 3482023)) (node (node (lf 82209907356971112272592904) (lf 1144026463994789964) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 35737953443865) (lf 17114587343) (lf 3547567)) (node (lf 8191210140627843104910) (lf 35738356211743) (lf 69826438291503) (lf 3187075)) (node (lf 100617059377319) (lf 22146564172) (lf 114852675792889672658288700) (lf 900803496008810520))) (node (node (node (lf 40134926016521) (lf 864790092152569908) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607889) (lf 1826967) (lf 3457297)) (node (node (lf 46731190542357) (lf 1135030259722109024) (lf 46731190542357) (lf 46731190542357)) (lf 136901614280873) (lf 23757471846) (lf 3490127)) (node (lf 53328528777233) (lf 106115691307167) (lf 13577380161132188794928) (lf 86868264386590)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 9445881521099734106302) (lf 900805695032066076))) (node (node (node (lf 42334217805837) (lf 100063209373750) (lf 42334217805837) (lf 42334217805837)) (lf 93091568025198314593222676) (lf 1549304248956256280) (lf 3359007)) (node (lf 1253401) (lf 138001260109979) (lf 16175145129) (lf 3514795)) (node (lf 106113677893785) (lf 106115691389105) (lf 68727329169461) (lf 131948912361556)) (node (lf 131403519221927) (lf 14027448463) (lf 70926889525345) (lf 86869069692958))) (node (node (node (lf 5301739535) (lf 1135012667536064576) (lf 5301739535) (lf 5301739535)) (lf 1515577) (lf 138553499295948) (lf 3162419)) (node (lf 12483543195) (lf 106115557187757) (lf 16980517101) (lf 3408241)) (node (lf 11611218085) (lf 1646789) (lf 141303956299961) (lf 927820695726571536)) (node (lf 35737416622097) (lf 62127843418129) (lf 141304224751857) (lf 92366627831848))))) (node (node (node (node (node (lf 1351817) (lf 1134999473396531240) (lf 1351817) (lf 1351817)) (lf 62125695672361) (lf 123709085573321) (lf 141304224555201)) (node (node (lf 5301985295) (lf 1008916275344965704) (lf 5301985295) (lf 5301985295)) (lf 35737953558569) (lf 69825498701903) (lf 3424567)) (node (lf 85837127663781805736230924) (lf 139101174472885) (lf 16980484301) (lf 3539313)) (node (lf 1482917) (lf 6912860231) (lf 1121531563521933496) (lf 1116971880479080464))) (node (node (node (lf 581655) (lf 819750797343899694) (lf 581655) (lf 581655)) (lf 132504104607919) (lf 8855446076609772716176) (lf 3424519)) (node (node (lf 97317584773263) (lf 1135020364117459022) (lf 97317584773263) (lf 97317584773263)) (lf 101717107974297) (lf 1843297) (lf 3424585)) (node (lf 18144022470673) (lf 34638576148511) (lf 132507191861423) (lf 3441021)) (node (lf 89462576903014139050622984) (lf 7315529805) (lf 141304224522429) (lf 83570534957080))) (node (node (node (lf 11342651529) (lf 1008905280228687924) (lf 11342651529) (lf 11342651529)) (lf 32439284441139) (lf 6510256201) (lf 3211543)) (node (node (lf 12147957909) (lf 139646433378406) (lf 12147957909) (lf 12147957909)) (lf 136901614182553) (lf 2007277) (lf 3342675)) (node (lf 53330676293649) (lf 140200551833775) (lf 9445818464107209818288) (lf 927840484922605620)) (node (lf 1417261) (lf 1695823) (lf 70927023841401) (lf 1080949680127213596))) (node (node (node (lf 11611021453) (lf 900822187706482746) (lf 11611021453) (lf 11611021453)) (lf 1499191) (lf 53332555767837) (lf 3408169)) (node (lf 101715631349911) (lf 35738221977645) (lf 136905372803241) (lf 3342691)) (node (lf 123705863905425) (lf 106115288670369) (lf 2023543) (lf 702640714357637136)) (node (lf 105015105872015) (lf 53331750412361) (lf 70926620958785) (lf 1134993975838392350)))) (node (node (node (node (lf 1351829) (lf 864785694106058796) (lf 1351829) (lf 1351829)) (lf 35737416572945) (lf 123709085573265) (lf 141303419248833)) (node (node (lf 113811198713999) (lf 1135017065582575688) (lf 113811198713999) (lf 113811198713999)) (lf 66524279136297) (lf 1576329145255452702) (lf 3350935)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 1957999) (lf 3375481)) (node (lf 3691323431) (lf 12101424440460528091144) (lf 1702429936633921594) (lf 711652311658905624))) (node (node (node (lf 1677860873) (lf 927837188400988206) (lf 1677860873) (lf 1677860873)) (lf 132503030833321) (lf 696389) (lf 3293449)) (node (node (lf 7674566190327676371080) (lf 131949046661204) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 136902151184567) (lf 141302345474209) (lf 3195211)) (node (lf 35736342749209) (lf 106115691405495) (lf 139654017433774) (lf 3359103)) (node (lf 10920724719606218145800) (lf 5167947789) (lf 2089087) (lf 1143997876692467736))) (node (node (node (lf 110511187435657) (lf 1135006070466297908) (lf 110511187435657) (lf 110511187435657)) (lf 12483723443) (lf 5704851481) (lf 3424537)) (node (node (lf 2080579607) (lf 1135043453861691506) (lf 2080579607) (lf 2080579607)) (lf 67623924949019) (lf 7986864231) (lf 3293535)) (node (lf 88521357598865) (lf 70922862534689) (lf 974963) (lf 102261427175482)) (node (lf 8707655931444491223180) (lf 7449862223) (lf 70927023808625) (lf 756691606467575838))) (node (node (node (lf 13758603405) (lf 918839884750880832) (lf 13758603405) (lf 13758603405)) (lf 93696104730989123407855638) (lf 51132995575837) (lf 3522857)) (node (lf 828746454143238280) (lf 68723839311917) (lf 68727060930637) (lf 3506535)) (node (lf 8265006124671624773776) (lf 9445602264933595545776) (lf 13798732086666477846582) (lf 783705507650453520)) (node (lf 8781505959233624260750) (lf 53331750412305) (lf 141304359002337) (lf 810740299554258984)))) (node (node (node (node (lf 122889) (lf 94565651087404) (lf 122889) (lf 122889)) (lf 97318524526761) (lf 114912724066449) (lf 9482761497348356702400)) (node (node (lf 113261375897743) (lf 1080976068406280268) (lf 113261375897743) (lf 113261375897743)) (lf 31339638497305) (lf 15101321375) (lf 3473729)) (node (lf 86441664369572614550765582) (lf 35738356244511) (lf 69826572574799) (lf 3473785)) (node (lf 56628540203047) (lf 1044945627757707400) (lf 68726792364093) (lf 810731503461236760))) (node (node (node (lf 4899151881) (lf 1080959575731863598) (lf 4899151881) (lf 4899151881)) (lf 106114751733905) (lf 7852433429) (lf 3375377)) (node (node (lf 7674638256168252833928) (lf 123152953557088) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115288703129) (lf 1153045214564843680) (lf 3359055)) (node (lf 18143888220177) (lf 106115691372719) (lf 13577312605488510795824) (lf 927825092967776280)) (node (lf 8560118009301034123428) (lf 14027432133) (lf 115457138711704186634616894) (lf 810733702484492316))) (node (node (node (lf 24740957921293) (lf 927841586447499318) (lf 24740957921293) (lf 24740957921293)) (lf 64325255864357) (lf 8120967193) (lf 3473693)) (node (lf 10671562903) (lf 138001394393267) (lf 13208400242012120989734) (lf 3440993)) (node (lf 123705863954577) (lf 96718788228421268288176160) (lf 68727597867093) (lf 113256543453262)) (node (lf 91277957943850287122137102) (lf 14027448519) (lf 70927023611969) (lf 864777997524664350))) (node (node (node (lf 1171471) (lf 105560767512640) (lf 1171471) (lf 1171471)) (lf 9076626847213796245654) (lf 123709890863261) (lf 3440943)) (node (lf 32437673631771) (lf 68723570810909) (lf 1639378441600868396) (lf 3342701)) (node (lf 160531650773029) (lf 46734412161093) (lf 139654621749430) (lf 864770300943269904)) (node (lf 35737416622121) (lf 44535388905489) (lf 141304358904033) (lf 900812292101832744)))) (node (node (node (node (lf 188431) (lf 1116987273641869356) (lf 188431) (lf 188431)) (lf 106114751783081) (lf 132506252353737) (lf 3514795)) (node (node (lf 82209907429028706310520840) (lf 1008919573879849038) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 66524816023593) (lf 14966972575) (lf 3260741)) (node (lf 8191210140627843072142) (lf 69823350956087) (lf 61029808201775) (lf 3195259)) (node (lf 11678318759) (lf 1695949) (lf 114852675792889672121417788) (lf 918817894518325272))) (node (node (node (lf 9740205152083657228297) (lf 900818889171599412) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 7084346957107568115856) (lf 2023623) (lf 3490065)) (node (node (lf 46732801155093) (lf 1144037459111067744) (lf 46732801155093) (lf 46732801155093)) (lf 136901614280857) (lf 1941737) (lf 3162451)) (node (lf 53330676293661) (lf 140200686117039) (lf 141303419117745) (lf 927833889060798504)) (node (lf 8560118009301034107016) (lf 14832738501) (lf 9445881521099733975230) (lf 927827292796338204))) (node (node (node (lf 1206988891270283277) (lf 1080963973778374710) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 9002857885867424759972) (lf 1549304248150851608) (lf 3195173)) (node (lf 31338296188951) (lf 1548349) (lf 16712016073) (lf 3539297)) (node (lf 123705863938201) (lf 106115691323553) (lf 16980582645) (lf 136347495743572)) (node (lf 105015240155279) (lf 13893165199) (lf 70926889525313) (lf 1008893185600782366))) (node (node (node (lf 25840603766799) (lf 1144019866925023296) (lf 25840603766799) (lf 25840603766799)) (lf 35737953558581) (lf 123160135041180) (lf 3391797)) (node (lf 1286173) (lf 103916399665325) (lf 16175177933) (lf 3441009)) (node (lf 11611218085) (lf 1679557) (lf 141303956185273) (lf 79172488298512)) (node (lf 62126769446959) (lf 62128917192777) (lf 141304224751841) (lf 1008898683158921256))))) (node (node (node (node (node (lf 1613961) (lf 1144006672785489960) (lf 1613961) (lf 1613961)) (lf 35737416605713) (lf 132505178595529) (lf 141303956250849)) (node (node (lf 43433863667727) (lf 109958814023752) (lf 43433863667727) (lf 43433863667727)) (lf 35737953558553) (lf 53332689936415) (lf 3473719)) (node (lf 121508719730843) (lf 106115557073053) (lf 16980484269) (lf 3211639)) (node (lf 1368103) (lf 13893181639) (lf 1153058410315186360) (lf 1134986279256997904))) (node (node (node (lf 581671) (lf 864786793617686574) (lf 581671) (lf 581671)) (lf 132503030849681) (lf 942165) (lf 3457287)) (node (node (lf 97317584773257) (lf 1144027563506417742) (lf 97317584773257) (lf 97317584773257)) (lf 136901614297269) (lf 70925010329633) (lf 3457353)) (node (lf 35736342749213) (lf 69823216705591) (lf 140203773255855) (lf 3473789)) (node (lf 10920724719606218145828) (lf 5436448781) (lf 9445872513900345131196) (lf 1080947481103958040))) (node (node (node (lf 13490135177) (lf 98963697745972) (lf 13490135177) (lf 13490135177)) (lf 1378164162030911539) (lf 8120967253) (lf 3326231)) (node (node (lf 12147990677) (lf 1117024657037213808) (lf 12147990677) (lf 12147990677)) (lf 7084382990303170461848) (lf 2007237) (lf 3178841)) (node (lf 88521357631641) (lf 140200551833759) (lf 9445818464106941382832) (lf 98962892292148)) (node (lf 59927477723173) (lf 5436465223) (lf 70927023841393) (lf 1116978477548847132))) (node (node (node (lf 13758505101) (lf 927843785470754874) (lf 13758505101) (lf 13758505101)) (lf 34638307680279) (lf 68725987057741) (lf 3424553)) (node (lf 101715631349909) (lf 35738221977629) (lf 136904835670185) (lf 3359079)) (node (lf 123708011454617) (lf 141300197695665) (lf 69827109511271) (lf 711647913612394512)) (node (lf 131403384938639) (lf 62127843434569) (lf 70926084087873) (lf 1144001175227351070)))) (node (node (node (node (lf 1613973) (lf 900814491125088300) (lf 1613973) (lf 1613973)) (lf 62126769446953) (lf 132505178595473) (lf 9482770506747171700928)) (node (node (lf 113811198828687) (lf 1144024264971534408) (lf 113811198828687) (lf 113811198828687)) (lf 35737953542185) (lf 1576329145188204574) (lf 3375425)) (node (lf 8117414157133615890572) (lf 9298023808194401697948) (lf 69826572574823) (lf 3408249)) (node (lf 56628540153895) (lf 1044949476249747652) (lf 140204713140411) (lf 756688307932692504))) (node (node (node (lf 2751602697) (lf 95665162715182) (lf 2751602697) (lf 2751602697)) (lf 106114751766673) (lf 958549) (lf 3178765)) (node (node (lf 7674638247921714299016) (lf 136347495841876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107875993) (lf 1153045214564942032) (lf 3244363)) (node (lf 35736342749201) (lf 106115691405487) (lf 1974385) (lf 3383707)) (node (lf 10920724719606218129416) (lf 6241755149) (lf 70927023595583) (lf 711654510682161180))) (node (node (node (lf 110512261243017) (lf 864791191664197686) (lf 110512261243017) (lf 110512261243017)) (lf 12483739827) (lf 8120868889) (lf 3473689)) (node (node (lf 3691192343) (lf 1144050653250650226) (lf 3691192343) (lf 3691192343)) (lf 94905178124558541550665754) (lf 7449927751) (lf 3318163)) (node (lf 106113677910169) (lf 96716463925156082222497824) (lf 1007731) (lf 105559962058816)) (node (lf 8707709974640019669132) (lf 6375989263) (lf 70927023808577) (lf 774706004977090590))) (node (node (node (lf 13758734477) (lf 927847084005638208) (lf 13758734477) (lf 13758734477)) (lf 93696104703966975552176150) (lf 68725718556701) (lf 3391789)) (node (lf 828750302635278472) (lf 68723839311901) (lf 68727060930605) (lf 3539303)) (node (lf 8265006124671624741008) (lf 9445602264933595545760) (lf 17114800375) (lf 810727105414725648)) (node (lf 1450033) (lf 62127843434513) (lf 141304358969585) (lf 819747498809016360)))) (node (node (node (node (lf 188425) (lf 1008900882182176812) (lf 188425) (lf 188425)) (lf 106114751783085) (lf 132506252353741) (lf 3416479)) (node (node (lf 1187857) (lf 1117004865827913804) (lf 1187857) (lf 1187857)) (lf 66524279119913) (lf 140202833862863) (lf 3506497)) (node (lf 8191075032088930599054) (lf 69823350956091) (lf 62129856700463) (lf 3506553)) (node (lf 6912598055) (lf 1044949476249747592) (lf 114852675792889672658419804) (lf 819738702715994136))) (node (node (node (lf 4899282953) (lf 1116988373153497134) (lf 4899282953) (lf 4899282953)) (lf 132504104607913) (lf 1827015) (lf 3408145)) (node (node (lf 1220629) (lf 1080987063522558048) (lf 1220629) (lf 1220629)) (lf 136902151184565) (lf 1153045214430625952) (lf 3440975)) (node (lf 35736342732825) (lf 106115691372703) (lf 111225898279995991998988336) (lf 83569729503256)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 115457138711701987074490430) (lf 819740901739249692))) (node (node (node (lf 42333143965709) (lf 100063209226294) (lf 42333143965709) (lf 42333143965709)) (lf 93091568025198314593337380) (lf 8120770585) (lf 3490077)) (node (lf 12282175639) (lf 103916399583387) (lf 16712081641) (lf 3473761)) (node (lf 123708011454623) (lf 96718788228421268019740704) (lf 68727597867061) (lf 1117005965339295822)) (node (lf 105015240155303) (lf 14966989007) (lf 70926889590897) (lf 900806794543693854))) (node (node (node (lf 2080514063) (lf 1080969471336513600) (lf 2080514063) (lf 2080514063)) (lf 9076653869361651826838) (lf 139103322218653) (lf 3457327)) (node (lf 102815008792731) (lf 68723570745373) (lf 1639371844329504812) (lf 3285391)) (node (lf 160532187676709) (lf 178126521466949) (lf 2039929) (lf 900799097962299408)) (node (lf 26941189333009) (lf 62128917192781) (lf 141304358904001) (lf 918826690611347496)))) (node (node (node (node (lf 319503) (lf 1135001672419786796) (lf 319503) (lf 319503)) (lf 97318524493969) (lf 123709085524113) (lf 3547567)) (node (node (lf 82209907429036952849072140) (lf 113257348907086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 66524816023577) (lf 17114587295) (lf 3293509)) (node (lf 8191210140077751713934) (lf 35738356146207) (lf 69826438094895) (lf 3219847)) (node (lf 12215189671) (lf 1687756) (lf 114852675792886373586534460) (lf 927825093773082648))) (node (node (node (lf 10268844169) (lf 918833287681114164) (lf 10268844169) (lf 10268844169)) (lf 8855301943827497320616) (lf 1630359) (lf 3522833)) (node (node (lf 46732801187861) (lf 131949046661222) (lf 46732801187861) (lf 46732801187861)) (lf 106115288604825) (lf 2007273) (lf 3227987)) (node (lf 35736342700049) (lf 140200686117023) (lf 9445818464107210014928) (lf 92365822525480)) (node (lf 102816082665643) (lf 15906611405) (lf 9445881518900173848766) (lf 85769558065180))) (node (node (node (lf 1207006484530069517) (lf 1116992771200008246) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 9002839869819446395028) (lf 1810525) (lf 3309861)) (node (lf 3825410071) (lf 35738222026805) (lf 16712016041) (lf 3162467)) (node (lf 123705863938193) (lf 141300197744817) (lf 16712114357) (lf 138546787434580)) (node (lf 131404458762415) (lf 16040714383) (lf 70926889394241) (lf 86869069840414))) (node (node (node (lf 43433863553039) (lf 918844282797391944) (lf 43433863553039) (lf 43433863553039)) (lf 31339772813353) (lf 138553499295900) (lf 3424565)) (node (lf 85837127537679366701088780) (lf 103916399665309) (lf 16175177901) (lf 3457393)) (node (lf 12148088997) (lf 1630279) (lf 1153058410315284712) (lf 1008885489019387920)) (node (lf 62125695688721) (lf 53331750363153) (lf 141304224751809) (lf 92366627979304))))))
set_option maxRecDepth 524288 in
private def p27929 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28a2521c0d51441290603b80a0838707340e181d092a3157c4a84a3f8abe098a51ec1ad003e28ee05083a7013128e600f81ac946f136c2a44a35892a055c25a472b8d361caa280c4730a020f0a519c4730a0a0f0a513c14b144d28c624a814b096528be25a8a03096528b63048548945715cc50d490f8586182450e43b782ce17e424983b7121d28a624f8a288d1f05843474a29867e0472513c411144b11d4511c4950961288624a8442943f157c26543b7876e12d250ec4d70b0d1c8639187210b35286e249844294330d1c08e467f8e2619fa50bc18300251ca632b8728942b09c44908350942705ec3a24353863a09f41a94a119386028a476c8ed0b35283e30384d70a910c262838308941b179c0a28a0b8a760ec40514a098bde148c2a04a078576281602081bc94070edc1cf4709873e0e843aa86af87361abc35fc7090d7e10a23aac4b90ea91d5e1a4811c8e9300fc06180e88e8b136c11681bc8e7b064410181ac8e6b17c42df43bb84f60eec14f828905260a7439a8745018a1cf4022897f073a1d2425c88548e7b0e7439e84b90ff11d161ce8745084e210239ac39d0f3e12e439a43bb873a1d5c1ce842711450ed61dd83b5002528061f68145013d27fe02380ec93830fd401883b3138202724fec8ed06a927ee2b8858693f3022c058468584e2075434287130ce927d613884d513ea1a1a48cc08d016101fe03f81ff07a6246429c49f7868e17024fac7010dd51aae35583d2932b0a3c173899493e70804176835882f308ac0bc466f843e19ba4f8c413080e0e7a4f7c065015d19be04480aa839319bc0e449ed881e106c1cf46ab8d6a1cbc35043098612074230fc61f0d5527ae340864893d30c741a749e786320d3a4f2c40b082e0e7a034c0690169278e1118089016127861bc839893bf049c4eec2e706b1276e01f895692c700fc4b146a78e021a9a4ecc07b0141275e15280ea8ca31b6c32849d5896e0f5c25940b38ba6145429c40b18162000405949d380c602b24e8c31d134116de2e983230b6e0d5a4e7c5390c7a02824e6c59f11da0d624e5c9bf04b527260b38910926715e433ec9330cf9271e33f87130e4923b64768720938b032c13849c38766270631b87230d61245e4d4859e8ccf05cc172825a8ca7245c33346178c2e194c082490992120752352c38d0d4a14e24dfc67d0e4619924dec61b03a926ee2b482890af126e638c857891f315a40c785790dcf23e40d646698e0219a2311c6230dce13524cdc5f9092e12d2298c4d5133614c24dbc3eb0a2226724dac3a50a7126ce287899c93631cb431a49af863626824d6c31b05120d5a4d5c53b135325cc39049a78586160a4d2c7230e41246648c86b48cb71c542bc46218c4200a208ac077022a196c05049a391f215e24d0c92304e1267e2088405073d267626a853913372464373499980ee18a631481ac932f06b426a86630e5e1b9a314c66b0c3b00a430e8628932b0d6447581ac8d1f104423a84b68b6f16dc396868e9327102420a839e93231a04331498f881a10641cf46718cce19c40e444a18942149c1f04179857605e40de432d865a09324c6c23b083602d24c5c2c5123d26261da8394930f157c2c4464d88ea0f0a30cc6190c99261611d840f016525ee033816312f5260e16280ec930302b405a8227012925fe06b80ec92fb031413142a385460cd413b497b815a02d4111809492f317fc4bbc55d0b1125d631d835692e71c8c37d4971818612024b7c60d09691a06397868086df0c441b746718e2619c24b6c0b3077602aa32ec71f0cb91c6630f871892d70b140774969892612ba4b3c06f0399195e30e865692cb087c0cd81b692c7019c0b28419016925860cd81b292bf030c009495d80ce10640b48235016918f631e86db0e05255e206816512ad256e389868492b310340b48957811a02ca4a0c065128124a631e892906a9255630e863c92a703144a8c26304be0be4127494f8e0a14e24a6c7110df9252e339863492930e541ea8398928f137c0de49458a72250e37f8694872713841c94941811a02ba37fc7010dfd19de18381d08c37186c33b46738e5e19ca49fc33904ed24e60b18938927b058c486493b82ce24e615580ee926f02bc1ef8542926b019400949338e461c3a0e1c2fb038507a60df81e892630ad4078492f8a761c1630f8704925b0e44260839692571c4431c49298c3a1a5a493c5650afd242648486728db31b6c36c47118e261c42492c0ab07b602d2491c35712432424340491f82ca03ba48ec37d0025246e33989198e5e1be2352c6a5122f1c4c37e491582be106425b4913829612642594911857e03ba487c5f9092612ca486c2c301dd18ee31d87010d2923f6014809911fa1882485c387071d2426397868e920f1a44482c7230cf9240e26f89018abe161247fc0a107a618d439786b48cb7196c47ec72f0c6923ee04c83cb014523e633487010e2923de10783c891eb19ac354c6db0d511b7630f86dc91e7237c05045eb8bd614fa478c7010c7523be11085428cdf19bc476c7230d2123ae33387130d2523a609e829d06b1239e349835891cb180425b48e3834e00640d748e181420e3435287130c71237e31c88dd8e26199a46dc7230ca51cb6397872c91b31c4c35243c98a760f2429948d783fa235628b853891a708ac0bd806503a1) (q (ReplayFast.packedGroup 6 0xaac49f45b987ea016405143338b7216fc19985909677256c31c4b39845205ec0da4b3780aa027a08dc1490235250e4a183588c270eb405145a98b5616a42c78612966b11fc1e142f9818a097c13180ed05f2035c1274b31966203ba599c90d1663000c0754b2f8292043a553c1b9043a0da45534b2d86f6011c0094561860a15824bbc5fd12ed2cae26f82c112f12ca62ae8b278ade17a42bf407f8a2e01fa592c20b06ea1184508407d826201f201cc14100712c8e0b08480807300e405048ef8a4a23ba10bc2e504ad07a610b81e896431a041374b1f89c2252258ec2c5153a2c6e22080ec865f059c1974b1981ee046258bc13903d9046e07b811a93bb0a4c4ee4b1589ae1c8a589c46309512c4606a8af0961f105c3264b0d80ae0412301c4fb0c0615062a483d90a812c2e27f81d093232644137432f8586182c192890c83d30cbc0f44b09829a19ba50cc22302d202c22a3c545097a151a2b0c5610b55126624c8a18960f03544b549f98d2a0d620a9c15313f12c162bf84c912392c0e26b8a1e923b019c48e4b018be2161a4a7c94f0cd90c962208ac084d30c941344aff836e06f415881a0943f061450f4afd82c62bee01f80b4879b0f3429c4af98d2a0d52519c37d14652bde1bb869d0d6d07b61778358838307ac0f6821703812bd606b82a495e7055453a4af1811e0cec08e418b83f2062a577c41b047613f45164aed8ce20692575c02f0e061bf44aa88dd147328e404e4ae9934a1662573c63d0a6d28f6017863f0cda28f2572c3ad0cd62b8e4aa8a5c95c3170c2c34adf840606ba19ac3350a59194e26b8652928b25141ac40718a1208a40be8070928f0b044a34add8c1a08c427f841d89b210742a44adb824228ba329c6070b11062e0c58513035a194c4dac9b50a652b6630384d7141e2b4c56bc53f044e14b256ac573068a16fa569c4930bea12d2567c2c30c162b3c25a4ad185ba141423985fd0b552af61778abc959f10e45604acd882e239623988e49597255404c4a73882e29ca564c4dd071d2b1e2b88442958b182c1568ac38ae22b062c38abf897e160a539c23714e52af6237810494e713f45394abb8a1e1a9255cc0b7020913460cc80d1063618942688270956f13f41168a36956b23ac1a84ab38a7e0884249852c9543107c5504ab180ee18824c3c2b7130d2abe15f84e1037501a60ac8068955b1c9c2cf4aab85de0412554c2c514252a9e52681a0954b15bc2ae85829547186c36b4a2d89ae28b2550c04d01592a5e26e8441152e25ca508c05909e2284254fc8f10dfe1b8254ec2c50b091b8e2ae86e294bb29740514a9b92e603b254cc56f0b052a5e2638584952b05f41844a93841e06b236fc28b0dbd2a462b7857e951f05fc50f4a8d91be06b2394c729020925364a6857894c710540564a0d8582182c2c34989857a03aa397c98913c11c7e15c80f08e3b0af42c1471b934a167a389c02107191c0620f86f780860e42377c12b01411bb620e84d9071d1bae176859e8dd3051410680a28dcb139c1ca46e38bf61622370c21314191b7e0c781ac822f035408b46cf887a0e52346c0d701dd198634686608c831a3432046338d1a18ca323c68d0c8d1ae636786b88d3f1b3c34f46318d9e18c2316c6cf0c591b3636786cc8d7b1bdc35e469d8dee1a721cdc71f07351b6e38f871c8d771c6c35d46b58e361ad2321c71b0c8519ee38d867a8d371a6c36f43b38d360eca1e9c6db07a5135638084d48d671c0435946c38e261b0a312c7130c4918ae397862a8c431cbc31044d58dd6135236fc6ef09a91b1637684d48d871ba426a44bb8dca12ea360c6e309751af637084ba8d771b7c25d44298d8a10a235cc6c308511ade36084288d6b1af421443d38d760f4a359c6b907a51ab635b83d28c571ad41e943b38d660eca1cdc6ad073500a631580288c4b189401441e38442078a527c2a7149d286e10a8a6280ff0fbc03f497b873a25ea39ec02f0e7924de2b78a1a881f103c49b48e98bca23a2333c28f0ccd262e025898a92c3013c52c42a98552258217dc21705f529960b28a648a03105c280474982b21d22515c0d71455278e0a989e292b3088c4ac495d80822572481c2bb120516362a7858c8adb15342b64755884e1d52545c0f101de003c21f839092e710fc1ca41bb8452298a0d9c1b3098606ea358c3b30a7625cc3584071860e01c40e84a8980f22702196c45f078509d613b832d04e92a1e15f80f1001a137c52c81bd150b06e410e81a0950729541cf4a81804e06b253fc18d04fe06b21b7c5c305ba0dba53ec18d051a06b253dc39f14ea10644bd80d5146a0d9c0774a7981aa03a253bc36706b616fa03ec07d013d2636033898c94eb106403380b494e7183451b4a7189da14ea4b0c21d12c129be19b811894db182c5174a6b80ae028a17dc2fb037e072a534c567132d299e4a6853294cb107c25846278e02189c0144a6382f606f2530c38d14bf0eac29d4a5d802a027a4b3c37b0731140e31d835883c7136c281854302fa06dc0f1896694b710fc1bc839094b3035c15780ee94af10444f04a5589b22942529c19b04ed294620989e092eb0c8c4ba42a5854a03140764a4f8ae2240a526c2b113f525a6239896894970b941a74a498192004a523c0b700251c8e2ae84ca8d171c8c345491588ea2452522c0d5029e) (ReplayFast.packedGroup 6 0x132a60bc60909ae160260ac0490731304e26e8c0893e327c402489e0982308e4607c18114093036241862a879f1b644aa83cf0951253e4a781ac92130c7c4848354871f10f41c7494d96aa17344a6498d82c600fc4c64c0b81260472604c043082a0e6256fc41109fa1364376860d086e15241b28a2e94eb010c53a496d811225b22bec17315bd142e285837d030615742d5857d0995301e1158bde980b01bc1198afa956f105c55b404b80961f6a5fec5e717f9300e48286fa9803060c2654bff8bc625121e3c69906b1063e2888569031e069c331866d0c461c141e38bfa97fb0fac4a24bfb8a2214e25fcc66b17ef10b4354838c97eb12545c14bf3807e05643a480d513012fc61be818116112fbe27e837d16052fb623a815d018612c421d80e897d7012452b4421884205945694149807e05225f4c181008224724dfc9bf035d2f9e20d806707852f9633f866697c708842964abb8ba62aea498c0c5126129ee01f8a7a92f700fc4bd4149818a061448e40fb821e04340a480fa942f032450b467d8cfa096257dc41b15f5257e036895e97c308e45efc04101692f7620c8a3297b702b45e1c21f0129285e037837d142d2dc60378509030607425b2c21b0125279e15e82628def176458b46158c7602621bcc3790ded163e2df85c10b1e18521e7c3cf014107ce0f989e6846f0afc11b81bc94c7019c0218a6291071d4444148ad8eb622b23bec7310ef905f626d817c810f07f40434aa9808a2aa2008c045002127ee15989fa80fb04bc03e4b2587f62d924adc0d916e10be61fb8b24856b0ad417c44d192b61342508c20b14212e9e0238a548dc30fdc3704b9989a61e82576c17315d92e061f58b98953f100c54f48f9851a23e25bbc42717852dae0688b808ddf00b43774acf82ce2b3a545c04715152c5626b8ba693df03645bb416182c22daa271c04113dd0cc620384e282370cc408d4a2382a2288a584c4fb16292a3e26f8a8e8097012c5844a95856625fa114c22915292abe0278aae954305945504751884e1d42398c4270e611d1e21387468eb7109c3ad4737884e1cda5cec42717391d4e2138752848f15441234bd98ace13525ebc39d01aa05440748b531446030c30084809243011c074426b86ae24841354a8393e213640238397070e2a0a5eac9ed01612f4e14d813701c12f460c880330c5110d609e85df08de0bbc34b86910cae269455e84350b3d2f3e26f82c1008a06ea5e6c045058a03c24ebc0d713ad092e1258301049d17ae27d85ea95370d5434a869111e2269452e83a30b3d134e21384d2802306f4008800d15352f2e3ff8bc9884e1cfa5cdc63f0e0a18e446c8b9a978f05142544bc58ebe1d845938bc3897215743af4bc18ade1d825dfc5c30baa177c3b08bbb0ebd1d4625c87508e6312e439841c3838616225dbc2ab176d2ef613d829704fe22bc5db88569777157454842758ae20ab413a49fb89ae27ea5dcc4b904f60a5c13f875d0e962ede26b860913f52ed624484a8976714842fb85469253181c257407d83f601f418f8928944b048409c812f0f7e28943ed4bb187a61b125d7c95b0d592eb62928ba8835f0a3c0d7417d89fe284c0be822d11de2eae15781a1036d2ea627f821b0a852e9e27d85fb0a912e964c78607172d07260e48358974714842a34ba189be0b140de4aed851e0b941008aec973f1a041354b9d89721d2a3adc4b90eb52e6e1c684cf0a7123d647a838c9733144410785e70a711af635e86b68e830c7c1a7473789721d02269c4b90e6d021e18f80870a2e04cc24385e707d60d5434a861b0d66075426986bc9087210c3a3c4b90e8d21c643884b90e9d2e5e27e8b95847228da454c8a909721d620d5c17103552e4e0f88b9182e606925c7c18d17172e2c1374b8d85d217741ac4425884a1a525c1c60717052e2e30e868886d70afc114836a971308bc4924b8789fe132a5c2c1f7007524062b88900807700ec0d64b8393ca054425a4b818102064c3104b7f831a0a14138499f933e24b2570c27b15c12df616d824c926724cc12c469f87560ddc27c869f0de52dee1ac890704b12de631086488ddf01dc3774b778ae60d1c13b417f82fe097a540c01b15012dd6349834e96e708d44b6469b83de151a014c69b00512dc62b98347093209e42de811f02962dbe16d80f8884b23c40504423884a0e742114b6d929a14ea5b5c60508ee12ca588c49116212da6161816701d52cde1058b36832b0c640ca81d492df27944b74b6783a207340df830e96cb23c437f8a0a91ab07e446a4545847615125b1c95b04d92d860b2898f16a51cfe39f84b90ff52d7e0c481f903592d7626e890b86f6242a5adc49b0a4217bc5a74b118c1a102c25a449d893a053c58849ef845627ba549c19115251d4e25c875296b3135c3038b578afe131429f46ed86f61bb20e1c4c50a8105ee0bd822903852d5628a85cd0a7102ae032803f01552d4e24884b4872b011c1ca454593da15125a8c49102be103425a4b23896a2c8c2574b4f8ade16fa312c6250d592d36007800307211e3e26e89488e671e3c25c873296971464242862a89cb13942f7856f16930b142c34b478642146c0ea4b45827e2d0e21880e0810b0e140cb80850c41138e271890a9683051c0754b3f86062cba1cbc38f000e0e5a58cc14716312cf62418442927f))) (q (q (ReplayFast.packedGroup 6 0x220c2f3803f02661cfc0c084510eba137c1628ba1037208ac10f81870342099406b857114b22a545268749153a048405b85530aba18442d6849b08860dfc35c84b90a9e1cdc5bb873909e20bac02d84670e52165a35cc6bd0d722054417870b09e2144c2b68530826700fc2f3820f185a1d7464a84b90a9a285465c873901861d2454a80cb01aa2e7439d818d026626ba65cc54b0bce083c2a78ca316ee00dc09e89e71939285614782850e8e28545ce49e785ba0b9c3a38185018a279a64ac20f0d7a298414782851086215c50ac0c515291d2e1cf849108fa21c4456877d1106059401f8b61131e12c43a5873f14b20f7450a89718bfa25c45e64a15873e12444c784b108be170c3ae8a150aa212e42a5854d0a9e2e7414485790e1e1c344d2868119221d7c2f685750ec2110c18e80cb04d928563ae839f0922263c25885c30d7a215c1c181990ad228542f684811162018c27689250a62087c289882e942b1d7442b8569051215d445984430a1e0c7406589f487bb00fc21f83dd01d20024056474b82ca0e7c248898f09622d842e1803f041e30b43ae85fd0be212040618749152a03c406580d504f60af4530884311561d7c3b0874b0e760ba42a68323031a28523aec8af09721d72616c037041e0a7453088ab0a9615345b68c9b07561c54434c6690d4e2a041c6447d873e0dec63c8387008e267c4a484e1125a102464a8cb9084e32f423e8447100516a661688c70bce21e223ec39f06f631e41c38047133e2524270892d0812325465c802f084e32f46588461097e12f42618447118e21e454f8655086210b4508881d08fa030c0358b2c88fb109c43c847d0f8e015c08282e1157a0b7443485a9119932c60908145027604c43dc8cb10fa932f621388b710e61ff445c88b51977178c4b34cb9884e32de3bf8cb5888e1e12659c121027a04cc3b287671963030c06a8920992b0e7c1c38047125a10241bd894909c2267c63c873f10e222b4454877d041a179c0a28c9511561d742a5854d053a32b264ac02f028a083425c88af053a28f464a8a9292a706142af8952995f00b40668ab09557015c5554c6b85362a4a571c92f0cd60ec4571496784260644017829d1526253c33684cd0e3210bc64d441f883e259a2cec59d0b36154c63541038206291c0804b0b83060c1c0358b0a995b28f438c8c9a995706b451e866b0c3e184e4aa8613071932a61fa803719361c5447886690d4e00ec540838d003e0eb404e4ca78086264c0574ca5932229fa651c46714e226a4648425584aa167a4d5cc9109da26aa650ca5d0756187c31c838d11ba2a02530c03707e60e0c0c881ad0cd619b4354870514c1327e0908a5c9287250c29d4c9d841e0fcc1ac86950cd21a9c37f8a8114c1326e14e85789933051401b820f0076325e51e8c958cd61c144aa86e0925f0fec4978a3c99270bbc4e64a0b947a19ac3828955141532462768596991f20740f88836991b00fc24b4935875624d2645c03f0302136c11c82af036e255c0d04c89863a285252fc63f17361c1452f431986322852633c13918cd321e10782110ee932162f185d710f519c60b98670990709fc3144c8182622972178c2f10ce131fe29d801d18fb0ec404e4c7b8a1e21f263cc0470f1d29c61fb85db14e108fe01f815900c602b4492808d047d31de381853a974706045d04935875a2bb224bc183126902962fa84970a422e8c25a80a507c102c63068169047602c41ef854698eb144c3c94c738a2607e46384ba38bea2e8a638c6230df226d2338c671034d31be03b812511f931b631a809a98d713ac2654c65841a2a4c2ee866918c931a609084b498cf015c52e4c658d2a2c5a630c98f18c1318e04684e298c302341f04c5f83de267262ec2110359128604784a09233088c48c4c5b8bc208445924c59811602b22f5c5210bd5274e04589d282a727b40a94c57830201044a34a058582060426f823514093156292854698a708143b54c5189ae2e1e0c18b86989f16442e04c4d843e06840dc4c4b8a4e0d242df4c4980ae1f1204fc4030426027a30ac61506b1311e107894e988b01ec10980a096f32de45a14c438a0a13f44644bf197e22232523c053148d259e26e804312cd310661f879905421fca61fc29f053a1cca616c5e50bc221da532c48b18590ef60238390809b059420c804d01de10ec21f8a65077a0e42524c42d0d491326208841789ba011c4b343c186fa105c5f784d70c0e194c27e8ac10a7e1524264856f087a10e42968397095e089c02883c108ea2922587c37d00ce052420c8bdd007e05942b1891f01e230c421d800d09d212c41df84ca80db01b458744e7808629520f9c63b03e5013e273804e97c7137c20b860709fa2b0429f8a370ade2f8a5edcc3d17b52fae2708bea809f013c0dc43cd87d60f3c2548703079930f606a814d166130ee5a58c398da212a261bc14f01aa2cca61ac3470b36066c2c5852b0b8130ce1be84fd09ae2f9c371847e846f06040228236986310545454c1189b63042617c2e7128901fe243807e985b18ac3864c2b82c600fc078423789b608da614c4e70b0d309e26e8586871f157c1be84dd071d309626e858498270df46094c238606031e0638262871f287c2c283b9071d308611a8c0e983f137c3048a4c983b1be429d4c1b96961be260cc4fd09b2) (ReplayFast.packedGroup 6 0x11dc489475786ea00bc1098427089623041c18b9b15761a9463386b9119e144c3e387e3093620dc06a8147011e1d5a469c427110e32ec445408b803e109c23e839f01161e0c4448375007e109c22588c711a6200405581ef03ea20d44ab875891a700fc213818109be0b145d181b9043e068406b898b0eb3111445b40ab884e22fc1c1803703220e34354866b035a0a3c142884915ea2172045c01f084e11f41cf808b0b86179c2ee85e30ba603fc5b087770f021e143c3878906ea0e0c2ae856f164e1c7456084df0ede0acc3b480ab0ee103fe2138885117222d445d88bd06ea0e0c2ae856f164e1c742c184df108a0acc3fe88590157083c01b88f514fd022e00f842708fa0e7c04580ab01fe1d640f7820f0ed201145d14759884e1e041c187590ed2060402284df058a06e40c388d30f0e15745938a9d0f1215944d948d3884e11ac276853b0df62694217859f05ba0ba43b7855f12f91d66213878107060dd401b8a6115761a9413d828f050a1e2428685130ede1dc42b7849b0eda06142af80c504be1c741a282490bd2313a07fc01f08fa022c0558427073e00fc07f81ef041e07f45d187590d6311143fe40ff803e11f404580ab084e1ac446986d9088a03fa48dcbcd160e030c3d740ff807e109c3fe818109be0b145d081b9187a08ac10f81870fba205c07f883091a700fc213839f092205945b0898f0bfa17c4258848101862a545e687ef1796201c0cc856b070626ca358c03f003e11f404580ab084e017435886d9888a22d2358ca6105130a3c14284450397109c4228af510b101760d1803f003e0dd4213839f092205945b0898f0bfa12c422f848101fa030c11f80f1038a09ec53086c1118618c4276805d0d6102ae213839f0eee00fc1448885015607bc1078ba30fe902ae01f8427110e02ac3fa818109be0b145d081b9187a08ac10f81870fae203c41480ff863e0204278851303aa246c29d40ab884e00fc0a680ff08c210c421780aa829b0a3c142883d15ea214207fc03f110e14ec4da8a7109e2143c289888d101e223c414855d0bd22c9c03282190ade1304492858301ce3232055c88703221c0c37e86f90dfe195c36c88dd0cfe19cc34a81ad034e2a0400a817111a602340558121029a05641ab835909521f5c3dd8113062a0b7417580ff10ca203c02981bf0432072a055c03f0fd620f4333880f043202aa469c1a3110e06744148513032a075463988510622159415980d704ed1fae06282bd01e10a2601f8887073e12440b28b61131e17f42f884b10902223c03180c30a1e249454a8bcd01e207bc42887f504f606642b5894f00362672045c01f084e0e7c144844b0f0a022c375c4451171022e01f8427011607bc0fe8957106d022e2488165131e0f7437584270fd6200c4da842f01151bae21388c10a1a144c63088368117109c01f816514b2217c38f884b04fa12444c784b108be1bec37f89a50d2a022c3e3806308ee301c466881d09da1baa045c42705ce277c1a887e306220354045811c8e3f031438f47eb884e230401f820f14c20a3c142884b15ea217a3acc4270ed2276c3f54289803e109c23e877711160a24385c44711090a2601f84271116221c1cf849102ca2d844c784b107ba1c2c3fa8a5910a20664144871383de07f42d2c95710510a26213888b110e21442b482890b4a1eec23b888d09da15545b645a59116221c428856905120e7c24880fd090217b42d185a5111e15d44698443101e032c1758c888e17109c443820f053a1a9c44785ed1456223442884ed0aaa15a45b646a78322143c2b3894f003631c218bc55f0616098a180c0c302ba2f32075c2b301ae03aa099c13914d5007e099847d073e21c44568883042600c4353875d0e1612e400f85c30bce17742e9875916ee1d7c3b08bc1164e2b0438e84df0566210c39f8b9d14fe19ac4aa8c670d721ce439d84771461007e25c8883006222b404b801f0e7e060402284df058a2e840dc8301084622a418b873901862a544c181a1087610fc0ed81d907c10c5e0a284df008a153c2a5821308d2015c633863711b626946488b77163a279c55c4301858a137c02281810a9e152c25c821312ee0c043af863709da2694648859908e20b7417487390e8e030c51f430198ce1ae439c873b02ba2c1a00fc54f0a9612e401882130e2622a40a28a9f19461a545bb875f003e09ec1478285142a1d1c5ce80050006098c2b882dd06021c741aa874d0bd20c5c3b0401f828a00c41098c99125e009c00f83ab11c11c4e2a7854b097200c4109871304f60a3c1428a150e8e2e7400280030abe098c2b889d70b060b7409085fd164a1d7c39384ed0b311c4e2a684b90aa200c410987130e72030c0ae89af0196035c06a8b9d0e760634137812f164a1a1a4d7c54d0aa22624075884305662e740c68a7f0cd6198c33689550d021c1463f826e8e2700c409c8c9d05de2ddc4f3470b8d4e036c35a86c70e16179c22d470b8d7a1a9c3ae80310426297c63386b90f7e1f6c06180d5028e2f34075873f04f62982353c0310426178c616873f008a1c2c2a5854d0e962db42bc83b107561c5447886a70e2602723a5c28905261ca65ce8af50e8d1c2e2f18c2d0e7e011401882130d7a297c63387bf01861ae43ed80d5028e03a235cc12f148104ce3a5847d073e21c445688a90efa)) (q (ReplayFast.packedGroup 6 0x22c41e471d80d60c3438e88c1088e22d238ec04706f6252426184bf056a0e1c1c883db07ae0c340358211005e064438e87591172212c2e888cf148a1f8c03b8131147618e446e8a7f10be035c2b984428eb3084401785e10b9a211445e8297148a06b43ee866b00ee255404e805300ae2cb406187c08e3b0644023837b1292130c25f82b5070e0e441eb830d00d60844017871d1172212c230875904f609fc42f80d701de110c090814f0ae62c943f188cf0dae2ed23acc191042200bc0d6818b0cd619b441b89550e0a127429d87e30762320238ec2110116111c422408b8ab20a5c0d6894f0cda13344dc405b80b6022c3bb87f508fb00fc178c163015708d415f80f100122492045c37b008e0c2c4a484e10ed1016e055819101160b0c1868777007e058c1808c2b127a20f400480c301ae24943dd885103de08bc13f880f09e205cc02d82f0861b0dec63c40ab910e0c2c3c0408b811602aa185c03f06f60e1c4c98390815702ac385888a8603058c01f893081570e1c023892d081232da045c16700d61ddc445803f12b22d8449888290bf220f40fc888f052e170c353406b870e011c202892c80bb0e7c44186bd06f60e1c023894918f224b44cf84e1098612fc3ae83db081222a439f82b50efa178401782110322210c14b86a7035a22cc3358a4512aa1f6c03b81311475007e00f842708fa01ac43a887710d60e0c1ba805d00620e3435088d90d521bf4335808b06021fcc0c0804509be0b145d181b903de061c12480ab153a21cc2ae8a7110f50c0643a83830422064401d827b049202ac4398a7110f615742c185c30bd231ec4da40ab8156170c560424990ea15942b78c7b0c4502ae43a853b136a13b4287887b10fa15742fe8a988117109c045886a80bb007c213847d00d621ac3ba803f015601743f9818109be0b145d181b9043e068406b898b01fd017600f806b084e11f4435805d01ff1114439406981ca160a02ec1a3073e007c035842708fa21ac0558775007e21dc2488b61131e05942e185fd0962017424081ef00d208fa055c4270117112c43c406b803e109c23e808b00d6222422588c70eb2109c0558801008a2e8c0f782c509be00c407f89770c6e232446d846b0862092418087c4849304e455540ab80620dd421388bf070608340c880ab071a000c46c86a90c7219ac63386b900761f143f0827b01aa2d0207fc42718ce1ae43e289ad0fc101ae045801f08fa0e7c109806b0aee0924185837500620c342e185e70bba174c07f871d17960e0c1c688d90c72319c35c88d28e3b109c26f82c5169225dc2b788d0861b00c41ba84270e3a2f2c36c82c509be0114109842712ee0c34461863f08d613b41d9805706021f0a38ec03106ea084c213838315762e6c1c68c670d72236437e86e10a760ec42768a5d11a60484022891a861715dc21387f509be0b1418585c30bce17742e980ff12ee2232185c97d04260c2c29d88850e0605144aa871c92fb0604162804509be06e4278880f09da286c44681a10aba15c454e4913910e26d4538850f11eb2234594888e8e3b137c022818118ce29743dd805301862c74263801286170b1426f821312ee2234276853b0e06255463383010f7509262bb8213084e00bc12483750616170c2f385dd0ba603fc3ab8865118623142ae856f0e3a2b0442382b310b629fc33586a912aa0e3435c837f14861f7a432c38311ea2a4a3abc42704f60a1456085710ade218a185c375005e084c213830b097619843ab8c670d721f0c3ef80d510ca030c0a3898901d6211c53f885a90cb19ac33686a90e0a0e3429d802118f91d5e31c863f11b22374382838d0a76009c54084f103520a3c0bb430d884e319c35c87c3135a1f7a185c375005e084c2138383173629841c686b904f60a1446c86fd0a760ec452e81211662035c06a87d2849300bc2bb8213084e221c0c882490b86179c2ee85d301fe2234447855d0ade160c13d81ad0cd6255463386b90f76244c3eb4249884e221c017830d049222142308145153e284432a880f030610c418a827b051e053441e80030abe098c16e830b161a1eea18ac145032200bc1098c9703590926017821309221d5c13d828f050a053441e8851000a000c2af825f13ae098c124812102a20b744328b250fae0c5457c4757910e06440178213035a062c4a7866b105214342878955111e1ae42b787d706921cd2186c21307560eb429d870315d625541478285029a297441e8851000604844eb406b8116084c00f842708fa0e7c3ab806b06ea00c44d7838315760c341c685c30bce17742f188d901fe233c4be88cc935f109c22588c0935b030c0ae8a78861b00c41ba8213084e0e0c55d8b9b071a319c35c88d90dfa1b8429d84ed061a112c45c430d884e112c46787c70fc60c3446648d3884e1ff440387b10f9a2014186c5ed122501ae213888b0fea1c2c21388870bc6084c035812102a205743eb87bb18ce18fc47887050d2a26d44d6850f0a262144447882901ae0abc2b9834514a501ae02284270e3e01ac2ac883c80d7011444385e304261c7c52c883d10a20a4c2b489bb16da1c5427684f111e222344078c670f76030c23b806b061a043a3abc213084e068c01788d306ea1d5c2e185e70bba178c2e98cbd119a23044678383071a23644bec63918ce1ae43e387e31227) (ReplayFast.packedGroup 6 0x8440758883005e15342a882f9004e009423e8b3101ae2e74146899114f911f601280270a9a154413d82ab150226445ce42f988fa2cc406b8b9d051a0be223ec27b05560be45ce430b85561a3217cc02f0a9a15440c68a7d0cd6198c35489550d020e3413783ad003a0272075c211005e011c03589311152210c2f082970af202ae5b68715076223c43348a3880bb15342a584b9084e1cc4134803f06020c2c4218883052e00dc1b5895916c21d0c2e189a316bd016e00f805b00ba00c4055847d01d604840b386d9115623045e588b5179e0be440c46d982ce0e0c36c804511a71ac439f46d982b6053c0b3812112fa1b641ba88d303de1ac45d186ea8db31cfc3ae818109be2a9c5d140eb80b6244c07588c1121a2f2a075c37512fa00c41c1838d0d4225440018045100630dc59980eb0f9a032c36c87ee92a300c41ba8383071a1a844be8989088a254445c4989865e1a34598885f019603540cc8ab10fc525f616182bf1005254654387fc92271cfc3ae890d808a2a1a23ec01f00b611f40b3877388960daa23ec01f00b602ac02e847d03de07fc3b988f3889622aa3b9c05b00620e0c22587728fa30034004880506121fa23b9c39f0e7e20bc0c082bf008a06cc154849d01e2061c42b87db0186034403b87bf0c42015c0928c6c88fb007c02d80ab00ba112c23e46d983322ac223ec0310d7a1cfc1c182bf008a03c406187bf00ae011415f868d1222215c06580d5033231bc3ed40ab803e016c02e821108fa001400180ab0ee60dd43e8812102ce053c0ad88d307061b62469c03111a60e323e8c21100621f4446082c3186e03ac46889510fbe216c45a884700ee04c44798a7e8fa30844018838303220e3435086a90cd600ec13d890d122630dc59980eb12a2032c31080770fa609fc3e8491384f60e0c45c89130fc6246e06a8b30922700c403b813111c1243659880cb01aa188403b87e311a3182c489477380b60844018839f0d7a1d741c18191058630dc3ed8077104604840b380a111c21dcc454482385862ccc07580cb10ae2544314827f108502ae00f805b00ba112c055471d81ae2cc2055c05b08a222a40b380ab04f60a3459880d710ad02ae35e819100b60e0c1088031073e00ec53080ab0cd511f600f805b00ba0844018847d10460dd438e838311a20e34090814f02b6234e46c88e10c7201dc52e80570f5d2346498837500620e0c0c8838d0d421aa4335803b04f623443758c37121a032c3108077088a1f72468c32f0d1a212c53f885e9047016c1088031073e1af43ae838303220b0c1978c3711521f6c03b8131147623843b9c6350c7e297c1d586210e0a170c2e8853501a222cc286885709360ce45a7447d803e016c02e844b00b611f40b3836a88fb1af40c8805b07060844018839f1262210c14b803b08a2298433588a90157170c2eb85cd0d5225545a989d5116222cc1c683db08ee29141d687bf0fb6049452e405d80ba02ac192c045007e1da2055c39f003e0174134805b064a02ac0b3882281570e7c13480ab0ed22a1c3c240ab80b60e7c0558803065e1ac2192c01f00b60e7c02e844b04d31df423e873e848b0024078405d803e016c1cf803700ba0dd419280050006000401f878107060e3435086a90cd6112c3c2824502ce202a122c2c3186e1d9c340878103222ccc07580cb0ee22dac3b689510ede09fc53f82050ed60bec3b9824504d11d660f7820506121daa192c44b064a1c76460832f0db10c962258375006e0e0c0c8838d0d421aa433583250e2e07bc10288230e3a0b0c0788009124a202a38ec785103a019438e4717806e06b40d4827b02e21c5c53f81730eb2208e0b1880b888a1dfa3acc0f100121c7448680d70ee22e24405471d8f0a2e2440e47178e2e058c3b787850abe0ad238bc93101e2212c3b78009127a30dc49280cb0fa2088c310808110450c96197878512b22d8441b85c30a2607e4352405d806e0e7c35e877d0706064401f81630602210c192805d0eba0b0c49e8c371856032c06b87db0012215c492827f044618a4040882e80bb00dc14b805d06d71144454432583de08144928065102901764ac8b61105e170c0c5405b873e0174192871d0fea060415f804500b6222c114c4df17462a9c543405b80b61c2c4438045057e059c346871f01e22cc4428883d016e002406180cb01aa06642b482830ab21eec3eb846d00ae049403b836b0af210b42eb888d0452203c27889c3166d0dae38a87170e1a23c432b8681166e0414138880f05ba0c441b5471d873e0dec023806b061a25242708803088e1ff2192c39f00ba016c38e83250b862344001875911160b0c469891385862b042208b688eb3170c108802f0bc2175c2e68885111a223c0b3849116a605841ea83db0f7628ac522805710a21f5c3ac8a7c91a3170c468888b05860cbc469c8850ba2176c4478aa5111923462e188870322084401785e10bae1734442888d111e059c2488b5302c224c41ed87bb107a291402b82970fae06b43acc077024a19ac4aa809a864b0e7c02e805b0e3a221c0c88211005e022c4428461064a111c4454325858630dc3eb807702622c9451d86d70c7e12a43828489111e15bc2f98abf1225022e0b387590006022c44582c30c160c94599408b910e022c41e89d710a210bc47c475982ce221c19789311116)))) (q (q (ReplayFast.packedGroup 6 0x170c02980090dd6135c0ad826117462c5454a85430fda201c3fe87b1100a1fbc27582e7086a0d4a207c01f073e06dc40182330d610a26541888b0eee1fd40bfc03f02fd072600f839f075200dc1448781118227b401f84d70466056c1308107116a211c4628819051e1754100817305ca0eb40e48832875b0b94100828f03122e4c1908ab485130e7c00f83a9006e0dd41c18191071a1a8435486730cd60eb41448005007e001c3c28b0910160dbe205849102ba12044944289873e007c1d4803703220dd41c1838d0d4219cc354866b075a103c1b782890359103e1cf840b092205940ae878509ae181c494815b13f612043b78771162a07bc53f43ad803e0e7c1d6840f007e202a207c3b3035a0dbe0f781f5040211141b743b384f60a3c14280f1018a1c7441c43ad873e102c24884b116a62b4c3038601119e1e14240803f024a018c41b80ad03ea01d45a343a99506221c445877709ae27b401f810702b60534407883d04020b940b98233110a098444785d506e620a40e4c2270a4a02340928543015e0484275805303910dce0c8832106a21a54334861b035e00545a3426189ae15bc29085ef16ad08ce3038b60822f009c00f8a83073e21c435e88830efa1d7401f84d7020e20540ad8843022e1cfc0bfc2391745045e1c18191006e045a0adc55f018a0af458d8584822f080414781ad0cd61aa449a838c820f13fc1198065081d009e00f8a8302b611a40ad844b004d01ce63386b90f82051c3ee402782b6007c541870b022e007c54187f5008a06040ad8107012e009c090839f081605740be87bb101e01cc2368057040e0bac63386370c7e236c08280b7086602fc00983b3107a131c27982b902fe098c446897f0495056e0838117004e007c541887111061cfc1b580450302007c541888300621af41c1809702420e7c205815102ba05f43ed87bf102a01cc03b8057040e0bac04d88e10c6e0dcc1d488db1572004a08bc0270242007c5418107022e056c5418261053a11a2130ca8308d206440178121041a28f40d6861f0cd6111c4aa86b91476297401083ad071a22140a887d6822f00bc43886bd11060a741068191070632aa083c027003e041c08b826088d3112c4354261889609821b7c77f1062205c4f6803f12810986541870a822f2a0c0b28116820f009c00f8a8311061df40b2836a804f0e7c00f8027020e098422582f88683011438f42f9950621ac3fa80450e3e20f414985590e162a0c022871f107a102c24884b116a618045eb817d08be170c44687d7101e0ba4097820709e62732130ca8302b600bc0c8844b04532a0c435829d041a06b43368719088e22142058b5315a618042e1888f111a159c2aa8578820f009c00f839f020e2a0c08b8a83024a06dc22587f4836f00fc0c0823909b62eac6084107804e007c541810702b7112c4434125844e02345ea4107804e007c5418107022f112c3bb41078322009c225803f003e2a0c1cf886b053a111c442805b03de07d42d240a580c631643eb405b807e27b4541839f09222d8425884210b861804447888d0902159c2aa80630af224940568715044e01d430d8b471051009e00f8a83073e21c435e8883004e1df402d873f008a0294103881502fa102c1b540a59506220c1b580450e3e210c149840b16a62b4c5eb8a590b8622cc3ed88570ace0c8c097819901a2268202dc01f1506220c013877d00621af41c1839f041a064414e81ad08a219ac45486a912aa102c24884b116a62b4c1c681330d72170c30088b3075a1efc3ed88b10ace027406180d517ae32a403a8079000a154c2ab811d022e20bc42183410686041c1278260804f007c1cf803f004e1cfc0c0823909b630445ea81b7055e02340d04027803e0e7c01381ef03ea2f54046882e804f007c5418883006e0a7435e8191007e27b41c1839f035a1144335866907ba22a43548695014a12445b084b117ae0e3445985c30c0212043ed8373064622c40618351092e0bb440a402580ca2e2200fc01f073e0094456875b004e231c161805b100203ae0c080450451016e45f8027118e0c34444838306ea0b0c61b87e1006e06441c686a111b21aa431c866b00b601dc31080cb166604840ad8c490135016e45f8191118e0c34444838305861e0c01f816318560cbc38b800903de2492013c02708962222013c06b088e22da012c01f073e016c21384b90a96153c012812102ce058c0a7815b11521df439d873900ee015c23480270eba0b0c18688830062026c31a86370e5a269407581250bb63242092c4b9084e2ddc3af85ff0b0503ae2a7854d0972109c2b88bc1173a174424483290b69009e213802502ce22a40138bc901d6114444140eb808a0dec58f4027884e00940b388a90bc2058c3be81210a9a152c0178c5b08a21c543a8857906f6011c4a48297098612fc15a8746804b109c012875d12260b0c1868b331106032c06b8037173a009c3be821100ba254c3a3405d831a15342a8827f1949009e0c6854d0aa2109c01f83011856210c004827f124a09bc0f786870cd229fa012c4b9084e01740128bc9057e011438f80f11086003c061873900ae2c7c4418031057e03c405b854d0a9612e42a88427061624445ce80cb01aa0a0c39d8077024a026c31a86370c721a04482871104da09641b78578804b01742a6854b084e) (q (ReplayFast.packedGroup 6 0x154421389ed007e08cc0838261142a056c45487370ec21d1c5df820105ca0eb40b982570e8619fc092869302420d62013ca830ea200dc2a6854b0972109c14e800b0e62083465487730b86173c205849116a61d840a885210e761ae431c88dd035a29f40c48b9d15aa1d0a005c29d15061d442a6854b0972109c4f6803f001607bc0fa82010e86250439b400b806e1dcc0b28b61024a170c3a1857903121b9a003c01f073e01f401d8007046e02bc46940078076002c03e8007003e009c43887f310f20dd426d8045058a2aa411e86e317462034439887b03de088402c84f308c22a24413403b801601f400f839f007602bc0a980ff03de080c13484450489070e26b8609038509163ae8245102909a645c8817048b135c30484ff0a8103fe0a9839f003e00ec057807d001600c407f88c1116a0b0c4878bb7186e15bc42d87df118a0756068813109120ca408a40ff82a600ec03e800b003e0e7c1c1819103aa03fa0f5c75d186e1f6a0eac031088a1d7426b860905862edc4c38c3710ae210c3ed80d1177a266207fc0af006222a445c80ff06ea0b0c48788e1088204845994153873e007c01d80af0ee601f207fc07900ee20c424e87dc807701f40058031000e007c1cf802710ea21c443c838306ea135c1c686a10d521a04335803b0dc60dbc07f403b89ae21d40c881a304f60acc01d873d170a213c0cf81ef101a209c27f852514122ea42a0887d07aa0f5c1ed857b0ad607ac22183111389002e03e801f073e002c0a98237015e1ac4134400b803e0e7c00581ef048a0cac0ea878509ae182416181c283ab27b401f816303aa246401282c3191d103e3be836b0eb90f7e3bf88b906d70b0c0ea432b80fa112c03e839f003e0914057836a848b002c0f7807d006e001c00f839f004e21d4438877510f20e0c1ba89ed007e135c1198b15071a09840ad810710e621ec351887d10762034230855b0b9213cc179871a801701f400f839f02a602bc00582450dd60b0c0ea880a848b01f4225800a83ab058c4f6823b007e091457e400b873e007c0a980af00fa00dc35e877d11520e0c0c889ed047600fc0b1898515fa01d4005800910460566228875c82a701f4003801f073e009c438877510f208cc07f407d800e007c541839f10d6220c44382370fea064403e8777005e02bc44281531116135c30482c3121e2edc2c48c370ade214426287d7111e03442a0813109120ca40f7811482a7007c541800710d60e7c441870b015f059c588407d950608dc3fa888713da08ec01f8163130a2bf405889191766054c012807507be018c4428829111e1f5c40785470f7611840f8851b065612242e1812903aa2a8c2544007803e0e7c1a58027015e001c039815900fa08f42078207088a1ff45548816881f007c05780070696009c039839f02b208f403e844506ea135c3fe8045058a2aa45d182210dc6205c41888bb00b201e423584f3138108f626b8031073e102c2488b830c0e24a41b789fb08ee2c544bb81ef058a2f2c3e687ef0f620e0c0cc80d100ae31ba03ec01f073e0d2c01380af000e056426b80730062036c35e84290e7e0e0c3238181008a0b1455484e51746056c0dc86e3102a22cc0f782211086061c0d088b106de01642e5882f05ca099452c88a900f201f4069812111f90566039875d10061bac02288c107060dd4018840b17ae05f43f1881d025e01dc10388e080e72a0c441888b0fea135c0c08045058a2aa42728ba302b606e4371880f111e07bc110883d0342223402c82ed09e6172c4148a590ab60c840908a9a800f02bc1a58027003e08340ac800706ea103c11e8445041a00bc45a838303220e3446c86a90c7219ac35c8073035a1f7413d891a847b135c01781a3012e14bc1cf840b0922181c49481c906de117c0ae85930aba13ec58a89770afe14fc13d85650a1a149411e81c508661aec41987c30de201e402b84f5138110ce1c18191132d103e106802f11820e0c0c8838d11b21aa431c866b18ce1ae40d687c70fc609ec071c0d5028e2cc2003c159015e00bc1a58027003e2a0c1cf888b09ae038c002800716122234235836f110a103c13d828f050a20f44808850881f177c0a2820d081e203c27f8c511606154c21a883c881f177c0a28059086627ca1b7c36f0391038e5418887041a00bc0a680e3110a102c5eb86070fae27ec03b86b910a2134431c40e389ae2a0c07185c30baa177c4478bbb1119038e0a284611506135c0ad883d029a221c106802f064a203c27f840f07aa0f5c071888f06a620a410d85410bf622342ad843585d227341ac83b108671a5447886e881c713fc0c18a8309ae056c41e856f0bde2a4422185870a82131c2ae80d501c6086c009888d0fae20a402982e900f9103e26b888704c2223c1a98bad10510d4e0c8820d005e01e451d894b168d0c960a2820d00b20b9428186e88393102c3038b5282b302bc1a58027003e2a0c06d86bd11061ad43ae86c709ae056413d828f050a210c480885682b306441c1820d005e00ec22d866b028a045e3548612815f0d2c013811703920c9400f81c9051202bc3b487850302136c1628aa909ca056c5d181b90dc61dac3c4876f03de08840d0878705ca172c3b68a5908d6156c2798321024227f42cf40af803e0e7c4f6840f044e14940468957024a151c057812102b2) (ReplayFast.packedGroup 6 0x1e340908a40847b08441fd87a50d4e14ec3d683b1193e266a057c007015e08a6012839f080e136448541f983f6081c4148bad101d07c606789d08393064410681ac83870e1c37640af800e02bc0e481c283ab11243d241c9889e07220a1c13f02861dfa0e4c4470f45070e0038b99036f1154454415d870e010c4c9892c815f001c1cf80af004a0e7c0038387080a24b4015804902ba070c0db844f0f49070e2278732836f06dc0e1844f0f4d070e1fd844f0ec506de22787a702fb178c3b189670f4d05760038c3f173222b435e873f0efa04fc63582110bc60fec50540af801600963cd8021889e220a007c20903fa203c631882880170dec1c38700800f0e7c00383e3004a002c00784270ea20fc4454400f8016003c1cf800707c6009401080af02ba0fd41f883df10e50576442886b11160fe41b58776815f0e9c1d280af07ea0fc43bf88b5117200fc26b815b020e211440b815d02fe1ff20aec03703222bb2057c3e3004a22141fc83a9051100860058773004101ce1138c54807715546494021873e001c1f180250016221400fc4471105002e007839f000e0f8c01280af003e109c3a8887107ea1cc4119875d001600ec5e4401f873e003c0578007003e0fd401080730eea08cc43c40738042001c00f83f5073e124400783e300e61e043c2838309ae09845c1860706de1e243b389fb09f61b8c19187710a7e09ec0cc80d10ad614344fa40738042007c1cf8491001e001c1f1803f046605945b08bd7118212c409286010fc60e0c0db88370902200c0cb81f501021d2401b83b3019618a2010c0210896007a02dc567004f1b0c33a4021800e007c1fa839f001e02bc43886bd0efa0e0c119816508421d7409288b3036e20bc2b3873f032e07d428d8037053a265a00fc39f001e02bc00383e3004a21ac00f877700421fd403984db004e17642e7888d0bd6223a013c39f001e02bc00383e3004a21ac01087f5008a05f4407801f0eee221c441807305f205743dd82eb17ae1f5c03b82070242136c24883a7074a009c257848109f623bc29f88290a1a065c48440278bea1804447888d0646155454d4021873e001c1f18025003e1ddc00780af10d6221c44183a70042222c26b82610c0e07241b7888f024213ec1a9853f0a4a20a2010c0af10d608340178887032208a414e812102a206b43eb866b00ee2b2a00fc39f001e02bc00383e3004a21ac4438883007e08cc0b2888b024a06dc41487f5032e07d40a6805a801f0e7c00383e3004a007c213800f00420fcc1f888b6801f0e7c003801f084e0f8c248800f004e0fcc1fa8783100205945b084b1089625c44634027873e1244003801f084e0f8c01283a5110e22243fa83fb008a1ddc178816516c221ac38f8a5909620f742e1883d10a2009c38980ff12e2222a07fc55914ce26ea013c8870a1a144c6308828804b0dec1c383bc804322241fb8884801f0e7c003801f084e01ac00783fb07ea2222007c39f000e007c21383a7074a0f8c007802107e600dc45f878310ee00fc0b28b6106022b3c4ac830b004a170c42488c7106a217440d855903e223e2010c06b110e22243bb886b032200fc0b28b6106022b3c4ac80250c0a20f44458829101e223414b82f303f219c2007c39f000e007c21383a3074a003c1f98037117e1e0c0c8803f02ca2d842e180210896231c1d987eb0bfa06b442488c9085e1994174871a804300fc0f781f512ae20d2007c39f00d6001c00f842707460e9444388890eee083c01f816516c2170c007888b0fd617c42fe883d111e2234174850f0ab6167c4d489b4801f0e7c5b085c3000e0f8c0b283dd092212c4035801f084e00fc0a68889041e221c0c8834b034615dc274800f10a215a401385ed111e15d4287844318e226d406a801b00421bf426887d6804f0e7c003801f084e221c2b4803f032222240d183e3111a12042aa8063047e23e4492801b043231cc414400f81ae28ac074860f001e00342d185a10995007e45683f707e622a40358882800f007c1cf8007084e12e42a580271792136c11b804510e203fc3ae82c5155213940ad8ba318221b8c39b87610e8e07bc11087310ebe0dbc02c82e50e86172c27988a90642051454d40ff884e08dc438804515061d4401d873101fe081c39b817d08161dca07fca830ea200ec3988427046e21c43b98a830ea200c402284db030212e4213840b17ae05f43a5873b0e6e04bc35c88f10d2a03fc0de81b904421d0c0d0831f01ae0d3c15282e50e8d03fe15782b9173a1d1c18d8a4a80772a0c3a88c1119161dca013c01f1506001c3a884b9084e0e7c01b802710e202bc454803b01fe1d74161890f176e30dc0e18bc1173a1cec0f781d4822b0ca40688131022903fe1cf801f000e109c0138871015e2a0c3b9875080fb2e74386818d01a22c8201dc0af15061d442138773081d009e00f8a83000e1d4401b854f0a9612e4213839f004e1d7426b803b0e62083403e88a9028a2efc07f86e30ebe119c0a987390186038c39d86b90c6e26942cd82dd05da0ba439b8747030628fa0a9cc6705de1c8431b40ff8a9a12e42a8842704f60acc5ce818d04d60c4418e8b5b0ec101f610684d70a9a12e42a88427073e102c2488b830c0e0dbc130873b13f61b8c3b086b906462e7413d8635031a2e7a01dc4d715061d4401b854b0972))) (q (q (ReplayFast.packedGroup 6 0x1e6c1cf840b0922181c25a80a50eee05e4435819f96461b8c1b28b1482f300b42058261111e181c26b888702f21fd45268851050e0664067856b063a09c44f58b4482f3102c26b81f90922181c25a812104c2223c443819106a60a6c414852516b214fc2b2857109f6214444680cf063a172c4d040a5804a002c1cf888b001e102c130888f0922181c25784b5110e220c003879b02d22d44039815510d6120441487d709f62c540cb8081172a07bc5a387f50cf21944114400f804a002c44180070f360bc4012800b1112067c3fa888b09be0e7c003879b1106003c43582c118421ddc1fd802d16562234276846b110e12445068ac50c1615942b7844110a22c8c4c38589111e066406783db107a154c28785c7017a0a0405280e10c9e192432586ff0d02269429d82710b3e07bc18882dd06d9029606788870332048409587d715e20474414831100f207fc342400f9112003c3bb82f1014a0a44143883d149e2142052c4df05f2084c09f83fb005a029444684ed0a76091438140a589be0a64443400f91120bc402084df0922103400780a505f20c0441e8303052208f40bc430388be11b4258815f0f7508f626f88870aa6156c11e888c8603010426f81810576281c5278c4c85f3174c2ee88f482f3137c4438179111a0a662ae823d8bfa2c9c526857f111e21440f8c565033207c20bcc04109be13b44e682ed05d2203c0bc883c814b048409b812d014a1eea0cfc025001622244458883000e1e6c1cf823d0eee0bc4443829910d608441fd803309222b143058851019e0a2c36f866b0ca225545a186ef024204d43eb84b50f760f641ed816102360bcc446819f0b8e223a14cc211006604fc14d8298847b009400588891116220c003879b073e08f4178c449110908f6248840d047a21ac11fc60b02d212d211ec88700660a6c549820f0cd619b432887050452170c2f889b50a1e223a114c40d092200cc5a884b50f76055405d8bd3019a1f5a005c39f070e002c051c40709b20e5a005c39f0146002c184418b8ba2176c4038b291009002e1cf80a305f20cec1bd800b07c60f641eb8405047e0c043c784dd000a062c11e827b05160a5422488430452215a11ec31f0606170c2e885db047a231459488c2847b064411e8449105e0bc44594303828200cc195821103222b8c0d6418b89ba0dec45b818b04f60a2c14a8859045221120c5c8b50322084401981ad0cd619b44aa87050dde1f740c585c305e622f428785c70a6a22ec275872285e70cfc5a7418b916a253c0c5850f10620bcc45e4301873e002c2028303014508fe1cf800b080a102418280a2840b17442ed878916521e1a047c5f3169d002e1cf80a316ba22bc180839f16ba23040c888c7014600cc17c833b070e1244005899f040a2d341cb8785000a12fc1fd823f035a023c33585c312aa28d437787e2847f09ec14a823f1095023e1fd88c1032200cc0c581ad129e20dc331850d099e0f84657808f0fc50cee438887916ba1014224887285f3028c1cf82f906130c24202833b08920c561bd875d062a1cfa19dc37b11721ff418ac0490f1d0c261c38b5d015e200a17cc37b05360be4181878f0086050c1828309063e0c54195c44911550c7e22488ac8613083414d8033115222dc45a8299853231aa182c77d08921dfa181c8af0603112445c42f9853600cc005840516ba22bc463878511820724107813f053319ac122c65112aa09145a240a386f6001c1cf87a70f521e3c26e8b5d0056000c000804900860f8c1ec83d7080a1ccc3b187a305321e6405185d10bb609563d68b290f55028e0038b990f46118410887a503220be413d897908f61eac2768a710e061bf437d895511ba26940d480a3024204ec098878b0f1a2cfc087879505ba0952051c4611476028c217807700ae167c3c6878b05ba2cba17cc7a50316253c3c9850f0f5a0bce2f982f1867a2d3a14cc7a5062a09ec14782850f2a1e5c114c55f0ae23092012c007045200920dbc2311615009601281b6833f221c0d180330316067c414423d806601e40fb8a8d0071070622788a8836f08f422781b6833f2bc419d80d9033e0702144c44f115909ae227877c84d31124438423d800e1e8c2238b98815f0dec0248392804b02bc003823d0049091600e8a3a847b0e7c248800706f60e1c2028391072e2d340028049097e08f4122827b18820a8414c823f0fd9091611e839f080a0e1c1bd8391009200ac00582450b86113c12bc8ad0d7a21c43be873f07f6064451a8211035a1f6c33589550ddd091611e839f080a0e1c1bd8391009200ac005844f048908161cf8405070e0e5c25e837b07220004002849103de0814108820310ee206c18481d116460c1c1b18481096108160f7839f080a0e1c1cb84bd06f60e440008005001612443c1877504ae08143ac876b16460d8c0e8425783de0e7c2488405096212d41c38397097a0dec1c88001000a002c3c18775040a18143b58677090109161cf88ad0d7a1df439f818b07f6064410886a7105e253c0d688b3099e198c2508caf0fb508f61cf8405070e0e5c25f837b072201240028b4d0922001c3d387330f3208f413d82970f2a08fe1318303060a12045918363096108f60058763080a0e1c1bd839100921ccc10887a503220fec0158491035a19ac33689550e0a08f42e18a35096a) (ReplayFast.packedGroup 6 0x19a437f8b5f035a14d43a1818d0a1a2b545ce4257819a1534327868701c202e43a382a7173a0c6c5bf419f841e0fcc25c8427193a14ec16e82ef05d60b8437e875f0e6e1d3446e8507030601945af81cf037e1d0a058c54f0a9612e421384b50962170c2fe845f13561d7a012c2b7053100761bd80430f1d002e005801d004a11341224025803a002c22680b1073e12442058025022e007419e800a804b02c4012801d001611340cf4229901a086c413419f84f621c414f82910eba0d4c4214025803a002c226802506c60072012c229003a02c4005839f081612440128117089a22ba08bc60d09ae067c25a4025803a002c012844d1155009600e800b089a009203cc8030f621fbc3f687e9030a0a9c18b402580160e0c1cf80b1081608a400e8025006221c43ae813f09ae181c13088b3022e1cfc52688570332033c18e856b04e21a1c3138079105e14941108546822f0e0c01883f50392083408b866a8453007422b800a8183159c311401d800e002c5cc8229000e00743cc800b173202c41cf840b0922183422587a909ae12d4591860306ca25e200ec00b000e2e64058801d045209ec22587a909ae181c32985870abe15c43ca827d0f2d00760058007173208a40588007073e002c0128b9908961ea426b87a507060dd401883f50816124430384b504c204843d6838d0d421aa4340866b03921ccc526879703320c742b582710c460074286869b11c102c600580b1089a030211ec55f060907c60cc862282670cdc19c87e68183030400580b106ea009401883f5000e1e943d38383071a1a840f8827b047a1ea411487a50c162b145608797033204ca11ec00b089602c20f8c00b01620dd400387a5070600941fa80310f4e0e34354866b0d42030422587a90f4a0e0c01884450f46182c5628797033204cc56082c118ba1cca099c7a50aca15bc311850f0f590306058800b004a001c1cf844d06ea00c41fa87a50f4e1e641c18213071a2aec46c87ad0c721bf435c86e10f1a1e8c060827b02661ccc22587a909be15bc5804133853a08f43d440c18f4a0e0c1ba8abb0f5a126c007873308961ea426f856f0be207e46258c75149102c6005802507ea001c5cc88ad0d7a10a432080b1018204cc150828b0eba215c56282448183002c0128007173222b435e84290c8202c41fa80c102671cfc1c1845308ae22a43ae860b158a2cac160885711622b040cc84ed0aca15bc459850f0b8e14c2060c39f001600940038b99115a1af4214864101620d2c1c1803107ea025c0d18211032206b4530845308ae19ac331866d0b8622a43ae86a9195e1c142488257071a1f6c1ec83ab05e614d428788b2816321c4058833f053e0a44143875d1086293c42b40b181621cfc1fa80310426115c3ae84df027e114c454836b14be2c940f881330142193c34a88b1003a2e3406080e086d7174c2ee88b3165222c2058c13f042600c41fa8c6b15ca2192012c0250162002c003823f8ec607d6226877c8163002c003839f13da07d4058823f089a0d8e122800a847f08a45cc41f5801608fc0fa827b1822113419f43538abe194a19fc87105361cfa0fac23f001611340fa433b8922181c58a84af16a212020fac00b047e21c4122800b13da0e7c0fa873f0302010419d833d88ae22ba0fac39f09221af4005803513da115c3ae84d70c0e09840398b51095e22cc0fa882e847f001c3cc823f04f630443998c41051e0a143d487950f2e135c480423f8016001c5cc82290016001c5cc89ed073e08fc399818100820cec22587a8867708e426d860700e62bfa11fc39f0922001c3d28b9913da002c01b844b0f52135c3038261095e01cc5a887ad0f2607d6240851b03ea15744938432804b002c003839f004a113411f430986061da43058ac509be1dc44c382810edd0c1630584df0b110c0e150828b0f0a2b143b842f18ffa08d43fe8c5711710a660c2855f18450956318865e8457137c594408d808208ac271808d15fd08fe005839f000e0094456877d047e21c422b875d02f2091211fc00b073e08fc10781fd04121cfc4178815011a138c4c78244847f002c22b875d047e0a6c148873f0602210a11fc39f00161af422b875d07060fcc01a823f0b86179c2e985dd115222cc4588491081a15bc2ae84b50afe055426f87db0e7e03340c88a9310ca18a4331866d0756020434087050a6a20bc28684cd0e6a2b54188827110ad08fe005823f048b114c454423f873e1af40058a610e7e010422b875d07e610341808843047e07c445884ed05d2250a0f8c4df0aba17f45938a4d0afe22cc0f88856847f0e7c0908137025a1efc4e987da804b2e643d38763004a1e6422587a9045205e6248840d047d009622587a902f209ec1228025045109160f7820f0e66137c607402584f60fcc1ba823d0e66137c18089770f2a1eac235855b03f2009211ec7a5070600dc55d87ad0be21d5a0bcc7a508961ea41f98375001e1ccc0bc8229888a1e8a0bcc04109be060420683010f2a07e40bc81ef04122bfc631879083f3174c2ee825482f305e43d5846b0ab600920bcc40d09221e942ae85fd164e12d45a887ad02421e2c2878c2e804b13b417489170a75003e01b88648017001c012800b0f36220c00782f0814b09ec145829510a220f42af8571182d003e012800b1116003c26b8883000e)) (q (ReplayFast.packedGroup 6 0x226a055c401014710b4007406381020e7c24880070ea6002c44b830d10fe224c01f840d02ca2d8425885f10bfa120444d80c300c6143c5e68a9501e224943fb885304f607bc046c56b086502060038753073e002c44b830d10fe00ac01b80310fee1de40c082c5174601ce26f806b82ca1a34626400b800e1d4c1cf83c50d5e002c227879c80cb048c5bc4057819a04ac5a1401d8a2607fc524400b800e1d4c1cf83c50d5e002c225887e8017001c3a9839f078a1abc03584471121001e00580570eb6001c2698427003a220c032839f08ae1d7412284910816045a02bc00b084e00744418065000e134c02b84570eba091402cc27b158a2e741458281179208f43a340578016109c00e888300ca001c269839f08ae1d7402b8245006a153425c8551084e05e45628731173a033c02c8b2b1792063413786870cd2317202cc4910b861d7c59185c707b21d845e0833280af002c213800709a6007444182450016109c1cf800709a6019400e888308ae1d742a7854d0a9612e42a88179158a1cc45ce80cf00ae07bc108820b17921cdc0c082c116560c1426f894716721d7c2628001030e13b40e8826f05ba2ba4341405780160e7c213800709a6019400e888308ae1d740bc8731092200d425c8057165605845e48739026a020202bc00b084e001c2698065073e007444184570eba2b145ce80cf02f21cc4305849107e600d42a7854d0a9612e42a8875f16460f641ed805701022f2416083051582157c262844117821d1c02c88f10dde29742dc873b00a61cdc0ab8af102f5016632786870e4e03841368c9101720ca422f873914621cea02bc60b024204ac09a84b30e761ce422f82f3023632443b0874d0e4a0c9c5b1401d800e002c2698427073e0dec1c38059003a1d6c198840700e500760058427073e001c269838700b20234454827b097200742e185d10bc21d843ae856f184d00760058427073e001c269838700b20234454827b06f6019422a875d062a00745ae878f09ba1cc41eb83db000600044bc821100ad02361bd8427080a2b24039c0af0eba0a845e44059873e0e1c005805901461d6a02cc065000e002c269842709720e7c0ae873107f6016403988a90bb617442f0875f0ec21d742ae84dd164d01ce2e1802d070e0dec25c84270922101456480af146a1d745e4873b0b9a084437787610c7223745af8a7d0e862e742938ad480b3002c1cf8427000e134c032815d0e620fec016837b0a9a154403988a9028211543ae831516ba1e3c26e821107ae0f6c00280030002015c2ae897909960ab42838b9d0e6e033c0c6805904de2cec52e405782820fec2a7854b0972109c3af847b09da119c2cb872711e21bbc52e873b00b2015c39b8739060e046c07d407387f60e1c1bd854d0a96109c2028ac9015e1d745e48579042202aa032c0070016134c21380731106091400580650e62109c039888307ea001c26984b90e9e04fc016854d0aa20e7c24880c7011a1d6c20584570eba135c3038261095e12d43b0810901ee172c5bb875f0afe11dc2b88739173a319c067831d0c6a1a04136410983de081c50784ff0e6d03de25c842701ee1cec0a587390902319c2ae88f10afe1a542b88357063a2e7207bc9750d71031e21384b90e9e0a7c1488287067e1d74058c747149e2e72046c7310922109c44183f509a612e422b875d011a170c2e985dd033e1d845e08b770ebe137c26184bd09822b045e4805101621ce423b85ab0966042c08480128163084c09f802d0972109c633863911e2237412b8b5f0e76312c3a1408d84260fd409f802d0a9a12e42a8842701022f2426f808d16ee1d7c59385fd0ec229345ce80cf063a248c136408d8426153c2a584b9084e023439c80b10d2a1a4447889a514ba0ebc64840b183022e341ac874705ba157c15d80c6811b11c40a9408187ea24bc51e83b1194101ce0058427000e134c032873109721d3c1cf837b00e622a404680810eb60cc422a875c811b0a7c14d83148103002c213839f000e134c032873100e622a425c874f0bce084c1fc837b027e00b42a7854b08aa1d7418a878f09ba001400180010102157459384cb0ec2141c39b8059064a29743a388f10d2a0d641ab82dd063a098c1538b9c81031d3c2f3821307f21d7c23d84ed08ce054c4e6873905ba0b8c086810f0e9a03dc0b74073870e0dec21384b90e9e04fc2a6854b080a070c56480af0eb61d745e4833f0bc6084c65640658016109c25c874f000e134c1cf815d1106115c3ae806505220cfc180874680cb002c213800709a6115c3ae8245000e134c213803509720e7c248840d00ca1d6c26b8607067609840398b51096a12bc0f782390ec21d0c39c812102aa12045e4818906421cec27d86e3010214fc12b850d1379019620684910a9e152c25c8551084e01945e481810082137c180808d0e8e1cdc278820905ca02c40cf83590d261a4433f89a504b2166405c875f0e7217f45a8419f8972109c2e985dd178902c60908137025a1ce44e9873a80cb0fcc01a84b9084e083c058812102be055439c873b033e13ac1d584ed09e22ddc3af87370bfa060c032825d193a174c5e08ac110d2095a12ec4b9084e0b7417382e10b4e07440e787470e9a086416c874304ba2d7c3348256833f083c1f980350972109c0cf85c30ba61d845e08ac104ae) (ReplayFast.packedGroup 6 0x10445f6803b0f721d9402dc5e3053a022201dc007008e267c21b841114b6064428884b9007611cc51984af144612c400485c30bda04844ff827b01121d9c3c4848b0ace16dc3ba403b89723214003804714ae130c2088a5b0322144425c837d00b603fc00980c500761dd441d83ef005e0a5c4a7403b80b6011c0038a5709860df425c85110322104452d80ff002603140a584bd0786117c05b838507420a74177815d007625141ac81c507de1a5434b86930d221df43b784d50cae19fc4d28569157a040c12c859b00be0b34123867b0c5d0576023800714ae130c1be8013018a02dc25e899f086e10f42088bed14b614bc1ce81210272049c5458a2f0ede1d9c164860f09320d1c049811901f205543b58b67037e07640e782d304f105562778667180623da07fc00700de002449089ff024209ec01d877501130fbc017894e80770bbc4a283ef0efa1dac277803a80b712e4458887b0f0e0fbc4b3402781e21444003839d070a12e41be806700b62e643cd87a90f462fac2088c090e022f7439984bd086e1eac0c883c30bae155422f84750f16009c0b48a75145e08bc2fc87910f5a13bc17b8bd91559009e021800700ce0df460484c30026104425e83c308ea032412884b90f1602dc3d48bdd0f56175c5f5873303222e6404b852f07421e64620820f05de009c01d835909de1a5434b86690cae069c55e817704aa017a013c007073a12e43cc806706fa104460484bd078611d43c58beb0e6606443808437087e10f45ee87a90242049c5318a2f0f1a01d4307808902461e4c3cb81950ad2009a02dc00700ce14441ce8385097200fc0a4805b02c629ec45c8885108a105452d8a8b1272244457e827b10b21ff40f7822f033215a440b862302e6198c471405b800e052401f8067097214bc1ce837d00b61d7444588b910f2212c5f584110e02013452d8aa102ca2f744b18bed087a10dc13d82c9119a07bc3e38a2f08de0ba42ee855b0c1e048c3f18095024e08644e684ef1039016e28884b9000e0df402d80ff0ffa22140a9c4e1181103fe0038149007e019c25c841902ca2f744b181ef02a62fac52c8c07110621ac41e888d10a2203c2f184ef01fd054e003896303de00fc033841902ca02b45f68bdd029214bc1ce837d0ff61fd43f987ed161e20143d8870114b6178c14982c9087a10dc517860f02461f3404a8127043200ec27787e880b7001c0a4803f00ce025c2888385097214bc1be83a10346064409588a9110a21cc4228c09082a296c2f1820f053a156426184bd0e92004c1e187c1016e117c23f82e70b26016c1ac86950d2e1a4c37f86570cfe0f24082866709f2017c31886f280b7001c1ce84b9082a00fc52d87490f820de421b843d10e605240338121024e2a2c05687dd059201d40448123106222f402d8b468257068c0038149007e019c297837d073a2c3c20c816517ba258c5f6827b059202b42b180d701d202dc0068125071213a451584cb0c1e0efc25b412583de001c0338bdd0832068c297839d06fa302438084bd087a10dc1e18a2f08be170c3078123012a08640f081dd0b82162c09287bf0f721ed43e487b30aaa0ba433389c70b3504960928153029604ac393872b0dfe1a641e484ef03da20320a9c8b110f61f9440f884d0ab2199c48389de824b04940a5812b0e4e1bfc1e484ef101a049c3e7414b8aaa155c421412b8b2e166c27782ef1019049643d81270fc903c6003839d0eaa22743cf889f000e0e743aa8709114622045f5804708221fe44cf8bed14ae296c21e84370f7a130c25f81250ef600bc108812b10de0edc49d82b5114e215442085cd01e104ae1088007073a00bc3aa88a30776178c09c81c918ca19a4452869514660d6403782eb10250496003839d0e121d545f687bd114614bc0338b0f02ca2f740a48963015a09ec53d8a2f114a07bc43782c90b86183c09187d9012a049c10c803b09de204a091c089068e14ac0ce81190b822dbc13c411b87ca0e343508511042218ac35284a711c1045e3778b550919043653987828217083c29c410786ee1a9207dc035006e1cca005c139001503de0188a4881e3156447c40eb91be3112070c5111491020602289c880c710b41c6403b88de00ea005c2eb00aa1852003c0070ea6018c3ce839f078a1abc005844d10fd002e003875300c61e740058897073e0f143578b5d080a11244484063800e1d4c0058897073e0f14357830d10fe018c43680af0101031e16180ea815f0cbc00188d080c7001c3a9839f0016225c186887f078a1abc04080070ea60e7c0058897061a21fc05787790062018c44a84d711260dbc303840b09f6157458a86e30a7e15fc0f7827b058a14342b284330fed02be00387530016225c031889509ae0e7c186887f007e08cc4f6810702b622441308811107e226c2ea80af02fe1fda057c2e5000e1d4c1cf803704020eb40b9828f1056238c0928669024227e2031c0070ea60e7c0058897061a21fc1e286af00c60206222889080c7001c3a9839f0016225c186887f11260e0c1e286af0102018c3bc8213080202bc06387f7058a137c56089770ade226444d85dd0a1e2922063c0070ea6002c44b839f061a21fc44983830102018c3bc8213080202bc1e286af015609ec1428ac10ae2214a057c0070ea6224c1cf83c50d5e170c2f88a490a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac336866912aa1c1434a815d031e1e120aec00708220e741be806717ba302438088cd097a10dc1e184750f8e049443c816914ea28bc11785c3103a13bc1e441258bba049208bc17902ba045c108826a822f057401982a1032206b4335866d0e0a113c08b418f80f60fbc04483d30142170c2418c68822f255428883850d7e1df4365807b07de045c1e9415d82ba05e20bfca75145e088c1af817d833a09da0bcc00717d605be22787fa82bb001c1be8701086e10fc21e8beb0a220e741c28191054200cc0ae816914ea28bc0f782230bf20d9c1af8997033a159c2b4827710c50576003803305420644208837d00ce302425e83c308ea010c5ee838502ba07bc1078a75194e2bcc438812100ea1f540668b7882bb00cc1508191035a05740b0c44f10e1057633486950542178c22787bf1162049609b81ec809b009c003839d0eaa228c003839d089e1c22013c007004e013407480990ea22e9c3ad4099800e22fc5d38886809b009c01d8007073a0df425c8385009a1e6c3d487a70f462fac20984fd09ce2954376873300da1d8c0158001087a10fc21b81910f1601ec51987ab0132183456e8adf12de28d420e879102421e340f7835d044a01540ce88fd04ee03443cb40998e6612e43cc8c41041a072447586f6809b009c01d8007070a12e40788123009a0494441888901320edc0b3823712de223c56687f5087614642b3888d03222cc426a85550b8a09ec32d4099800e0df427e89e5073a12e43bb886b01321fd40c084db008a132c0ae856308e6180451b8ab3095d057606282b912fe06f40dc82210341052e566871f0ac5026600384b906fa13f403687bb005e083414e81c90cd619a44aa8695000e01ec1be81390dee026444680530a010496003839d070a12e45d38beb008e10444cf8a57115a1e0c4008bed086e130c25f807b03221f140928877076e059c15a88cb151628bc42485190ace2f6413d85c30ab2196a092c007005e12e4106829d02720724335866912aa1a5404c86f700a628cc4644123800e22dc5d3888481e3001c4458ba7118d0136003896303de0e740b28a7b00ce2f7420c814909720134444883d111a21ac2108c0517c2089c14982e90bb2223c40787f5105205cc1b9404d800e258c0f7803f00ce10640b280ad073a29ec5f68bdd02920df45d38beb0e02013452d8877115a212446487c5100210f421b827b0592156405f85d9145e183c09187e1012a277c10c869317ca206a01dc007073a1d543cf88a115062202013c00701e2009c02d80c101d200ec09283b702ce057421387510e621d845f5804708222a2c1f785150b9a2f24185827b005e08440a58b9c82bb04940b38007076e221c3c088c517d6011c2088a8b07de14542e687ff061609ec017821110b6052e0c6894e824b001c09284270a9615343a887310e9e2fac023841107de178c3a58bc917da15e401787390e2a04e44788c44824b001c44388750f022fac02384110bc6084c03d83ef0ffe2fb4017829d0f86002c09c8819188a01bc4788a330d2a1bdc46140e989a61e9201dc0c1000e0e740b28a7b007503063ae84271181016e4548427116900ee0038149007e019c20c816517ba00ec21385510a9615343a887470e9e1d7c52d829305d2178c0748579016e19f201dc03f000e019c20c8165015a2fb44b181491156221c43a88470f862fac0268a5b052602fc3ff81250591009e07880070972009c01d879b0f521e8c3b18beb08220fbc3998191005e084402d87990182170c2e685d70f5a25a43d540c187de001c1ce807b0a220e1425c8539133a1c0c2b3895507a61eb405084830bf22b6a02dcb99097214bc0be403b8a2212e4003839d0076016c44588b90f0a2fac0238411133e059c4018437151606441088a2f04f6022e2e1808880b71444003839d070a12e4297837d00b61dfc44283ef008e022c3fe818109c20afc557895f0e5e1b3c4b981bd0372205c3e08437122207bc1ae821d030e015409083690a5629742df8635018222f2045c04707de22a4288821101160a3414b81ca811700bc0c8804700f60e1425c89970c5206b42b480cb0cd621644aa82ab01420484077405b8a22001c1c284b9076e059c02d8777111e0fbc2e6856701161fd402280810e3e296406580d5107a21443eb8199050603fe19489f48117220c25c8191005e0844045405b82ce001c1db8511073a0e1425c8beb008e10444cf8a8b12620c2c21b827b145e170c1b3836116e2016c3b488070fde1fa41f785670332082c4ce405b8972016c1088c5280b7064428884b901121dac3b7877102e6063a01dc4b9000e00ec44588b910f21e145f5804708220fbc4018bed14b600bc3e38139188a18e446e81c904f60a3c07680c5109500ee28884b90a5e001c1be803b11521dfc442887307de011c2f182130a7232f437f818109c21a544af83990f820ed409c80c513ba211201dc511000e0e741c284b906fa00ec0c08beb008a257c1c4886b0eee1eec2f1821300f60fbc09c85390e0625541e98c45090600644ce85650ad2110c06b88508077144425c800706fa00ec3b487f30fea0fbc2f18213008e104452b853917da130c38186ff0f62255434a813914ba014c5198013100a031437b82930fd900ee28884b90322321c01d886b00b61dda01dc4b9190e001c0c88511008e) (q (ReplayFast.packedGroup 6 0x7bc0f1415d800e13f413d839d02de04ac3d4880305160a6c42f88790c1a05a40ca4117800e0e74460875d070205743d4811710f206c4216818f118e0f9c28881d1071a1e14350807b042603dc31588e10b86120c56d418f800e1d740ae87a9036210b4218842b022e21e41c0837d09fa01b40c787c70f0a01ec1f4813903ba200c0bc81ef045a078e050881d0c6e0154175861683bb083447041b1800e0e741be802b006e00c440187850302019c20c8bdd029205944b1816f015a158c10f81b1012a132c1df8a2283a30f9c00388c1022e21e40ae87a90eba0e040338bdd12c623340f785dd01c1063e003806717ba05240b28963084204ac60288cd1096089c4678803103a20dc2e583ac822f001c1ce815d0f5223043ae8381076e059c4678a7b0a321e1403d803107d2018c463842d071a1a84354862b0cd6122c0e287e3022e200a031c007073a059c53d878507d200c403d88c1076e233c28c875d070225bc241862b0d42018a0aec44d0eb90136010802708ae0132086c00706fa200403687b081ff09e407cc2db0b210136026818f01fe057413d8007073a0e041db81671662032c21d80d701aa25bc51785c301f2043442e87e1117e232c0cc85690106073e28c802881f323cc07c80451262112c42b8283108503e607c81cf03a2112c3fd41d187ce0e04108828d01c2215a0e7c769051a1dc207fc18f01fe05720e2c19118b903fe47980ff000e0714539844b1159071607f8167000e0edc2258381115a1df43fd88b312de01ec1f481910a32159c2418bb0821b001c01b8031021a1da207fc0ff11e5045e06a808081ff059c00383b70702144408b804501020c2c06580d5089622cc42b87db0ace066407f4117870203e4225877d0ff622cc1088116832b08ec2a2837106720cd20c7c007073a05a453d815c82ff0484050417d842603da0b7c0070832019c1ce803f02ca30f44c080070832019c1ce803f02ca258c5ed8b0e809b013447941078d2a1d02026c04d020e0574225816e82f3001c4f284fd06fa060402284db146e132c0de86010572158a0b7c00707020e8435b88ad10e21df434e89e500f600c41f48377144a2384106820703f61fec40a882f008a078a083c3810a220f9c083415d88962e62083c0f90896001c1d086b710e21df434e85e30426041a07cc03108961df2026c8f3009a112c07c412b800e13f41be8be70832019c5cb84ad17c1045e0c881c481f3001c0338bdd08321e844568871116205240b28963084217644218be1180a089c45987fb102a20bc01b83ac809b112c1f38511000e0e041d087a10d6e21c401f816512c604ac34e85e303de1fec1bb853914b21a9437e8857003215a43614027800e0e7438487551146112c010c00706fa009c08b804d0042109c25c854b0a9e1d443ad88a90eba2fac20884fd09b2139c0368bc9072e29443988739054200cc1bf800100f604d451983c30ebe117c07c8871032a183456e8a3503de089439b873b0e860154066818911f903e610685d905de23b437b4021804e05740268117004e001c010888b118e2fac3768803087a10fc21b80f904f60a6c145887910be06540be896e81f3001c3ae837d118e13f403687c70176139c3c2813500f623045f5880303221bb421b8a5500560e145bc80cd019e1f8c42f80f910f2055c4b740f9800e0df41ce88c714aa001460c8411000228cc2b1825109fa0f0c22f88cd0aa6139c3c2807b11822fac401819100da1f1c3768437005613641d0820d01f206940b785c30b9614fc46781778a46024c0ce895a82df0bbc00589cd02ee13dc0b0c6610de903e6003839d082229540008a33119a0df427e806d0f8e0bbc5f5880309ce1e1410683c308be1bb421b843f0eba19ac33486570d2a2af4080834f162e015407983110b86207408f8b6508390086010817f000e2fac0b7817903de001c1c2818f03220a840198161032a22b43c1807b040607dc40d883500de060c17d8b71060e1f1407c813516f2032c06680cf0fc2217424a815714dd065627e860d08390586135820d02c105e60ca817882fb0d74112817c832b0e140c78191054200cc0d686630cd21a540ca826b195e113c0038411115a1f6c3068a34838b14645344195831e09ac657844f000e0df445688710fb6295451380010f7e140437b88b0831f001c2738288822f009c003804d022e109c3a888a90eba2fac5e4819503de083c1088871031e1cc20cac00717d62f2401982a1082215342a584b9084e0654398807b07de070c31c863f0e221c142bc8b550b86175c3b089690ebd070e00380a10dde04d439d8a270e7107061f785e3027e15e44958c44832b001c5f58bc900660a84208854d0a9612e421380db06fa019c5ee8c0900861c043af84c3097a247421e843f0bae0f0c2bc84750e2a1c4439c80c90cd21a4c5af8a7d035a04943a18b9d030e0a8c4384117804e045c010888a822f01340138117018205fe22788aa822f045c0aec1c11171045e2888007070a2fac208811710060644019819502ba09ec14d828b10f2217c0bf878500f60fbc0df87030a72170c51a87e3195e18d437741bf92aa187406e80a082ff001c5f5837d073a1c040b4843d087e10dc0bf4195800e2fac40181ef041e084443c8785031f05a453a415d800e2fac4018033032210442888385035a) (ReplayFast.packedGroup 6 0x125461e8a430af628ba010c007073a304c1c4806b00ce2f7420c801b003200ac01a803701f61ffc40280af0292258c5f6804d0fe61fb40f787b100e60b9c1f385110bba25144ce81270aca290c3e6400f800e0e74010800f0ef621bc609804d114222040358007073a1fe4003839d0e12019c5ee88a50bba0e841cd8645113e0e0c20c81911526083c33286630cd2241434a80a70f3e00fc0a4816517da02b442087bd00ea02fc173855b13be18841a8825904ce034a053c007073a1134384400f8042001c1be800f014e1ddc3c08775099213745f5841113c21d8c3b4800114661e1c08387830a222a4c10785dd0cda19a438286950a660494275864d0ec9041e003839d082213744f0800114661e1c1cb8437087a00145f5876909921d8c3be877506fa13f45f7860700da28742a48c1916b21dbc5178765058e07bc2a980bd05ce04840b581770f1214b42e5821b06b21dac072cbe50d25029e0038067182610645ee804d10d6223444480a70fea01ae0c084df00820194162806b1745029e003839d110e14442ee838507120df40c88a93041e265c4a786630cda19a42b283cb0e0a1a543108533019613ac49b8a210786223c3eb847506461eec1778350801f00841c0800f0f021dd43be80a70ec603943c183e70a22028c3b4818109be01141628ba112ee07bc3c385dd14910396003839d0042003c05387630f020e2c1c484fd09ae279430385490a7e07bc28680e508661da4073c2c517c5039630389fb0ee2279426b87810aca15ac2c38789126e039456940a78042003c0fa407d832206b2007c00707020e840338bdd001e013403e88ab15ee2e6445688b110e2258c1f385110bba07bc352407d809a003c003806717ba106403e87a5117e230c43a803f0292258c5f688470f8602fc05387ff0302137c162806a814f156c0f785dd07ce0e040aa8a491032145c10c883280fb01340078007073a0e0403e807307ce02740b2896303de03842e18a2f0876124c4c588070ba61fca04ec0650e6501ce00387a710020b1401f8963030201ca03ec04d001e001c0338bdd0702064403e83e70102258c0f7808d97f206b2040c3e707021eac3cc85dd041e038203ec007073a064420c806707160e241c087a7007e05944b180ad03de01d431480cb123e24dc15988cb10ba1464046404d800e10641ce84fd009a059456c400f800e0e8406d804d00ca11344558af7115a1fec43883e7001d0196003841900ce0e745f480410602032423a815f09622f7c056849517850136003841906fa0e7427e8bef09ae2e9430383c100da152456c80c9058e029c2b88b048043001c1ce80af00421dec3cf8c13000e0e74384844d1101008630580af158a001c01080650eee1d8c3c0877d0ee2104434783850332033c51a8765009a1d9a032c60b015e2b140038c130832245444388510f36220c51a87bb070a066406787d7009b020c0324021815e008411f40278c1602bc003839d09fa135c4f283c1145a14fc1b2822515a614b2010c0070702182c0578ac515de281420c8169146a12d4249802701d21e5c3d387330f1a1eb40c880d10041009e1c0844d1156215c45687fb0fb622cc0c880cf004315ac28880830051005e0108027009a109c454875d002e020403e887081030a7414f8bc909a601143a5407d84f6115c26981671662035c5ce828d05062f241a08746802f001c213875d0a9a12e403e802b006a00dc00b80190062134c5e48731029205944b1812b12ba29640338bdd0e8e07bc10f875b10e22e743af82e90e86178c18c407d800e0e74213875d0a9e15342a584b90aa20e2c1c480e70e6201ec1f4807d10e202043ad82130382178c26985790e2a1c3c47886ff0d16028435c809d11ae2d5409081390e76014c3a187610e72035424a8349023228ac23a80c31632043c0798b9d0e9a0b7418982ce810312e42138007073a0e2c1c4837d09fa01b439c813908ae134c0408bc90302136c0bc8045099607bc11682210296028439b874302a223c417581070e7502062a6854b0972109c10680a10c7223743888a7d0af22e742e7815c80fb0fa4003807b0a9a152c25c8427070201f43ad816f1792115c26983b701021d8406a85150b9a1cec532857882df0fa42a6854b0972109c22b821109a60edc4a6876080fb15342a584b90aa2109c00389e514e618345e4845709a60edc0b388e512de28d43b0875f08761cec2e28b310af20aac03e4117831a09ba073c54d0a9612e42a88427000e019c5ee875f01ce21c42ec811717922fa405b84570af2134c3878149120a1d1c1748258822f109c25c800700ce2f743af85d90a9e15342a5839d07160e2464d87150e1e19a437f89a5022e1d6c1f3820f08ae29f45aa84d3173a05765158760822f001c0338bdd0ebe0df427e806d17ce1ce422f82ef0b35039e2138007073a05a453d84571731018e003806717d2304411c80e715f5013602688b90042112c454404d804e00840268063006a06c43d44063822e09ec460875d0702018c46383e70a22113421687a9071a05bc35088d90f0a18e403d862b031e057443c418f800e0edc0b388cf1662122c06a87e282bb084c622834d1491018e08b827b000e1d741c0837d09fa01b43e3815d0f0a01ec1f4844d085610c421687a900c621e409c81dd1006060402281790e8a))) (q (q (ReplayFast.packedGroup 6 0x10444f08397000a000421f8437146605fc43b87a7119204fc5bc80cd0fc2289c3e280bb08de04640b7885c8233001c519839d001e05fc46488770f8a0bbc106819100f60df40cb85c30be22c5c00588cb0d2a1a5c40d861b0cae14245a38101078620d407984ad068604620cbc571000e0e74007817f119221dc3e2820d0322068c04b85870afe0a9c2a984c51092065c47d80551036069412081b115aa232c2e58994836314a40ed81e112b50696003839d16e207345b3830f05ae024c168811e832f15c4177863711e2236c48286950202096458b834f01e6090c2e58311119609e408f8b4f03ce06720bfc19100f6084428883ef038a022433585c312aa05fc517418f90d61e6c4448a93027e03ae1f780ea82fb001c007807b158a182c0be818f110e03a442d8411072e1a3c067818d06fe1f0c09a8b78831f003c562817d0c16001c1ce807b070a06440c78411072e28d421b8a6d024206543d387970f1a08440688628832b05bc5bc80cd0fa5063e3cd888910a208440678bd082fb01ec26e88870f36222442883850322043610880cf0c51041e0108017000e135c083818f021a05f44f88882831f001c26481550fe905f60568167000e0df427e806d0c0e135c007807b021a27c452688870f761e6c4288385027205ba086c0ad02ce001c27e84d713ca181c2a481ef0a7e0df40368bef0a5e0e74007807b012e1fd408683c113c21bb41638005086e2c24517880502d605dc29688070436172c00587e882cf001c4358beb0fe5041e00b80210aee041c35a86c708b1041e0d184d70c0e001c4f284fd0a7e02b42a48bef0a5e003c1ce837d020e221c04c80e910ea278437683c1000a10fc21b82c718322c242a98166820f001c27e84d713ca181c2a481ef015a0df40368bef001e01ec08384c913f620f43dd886b10a20b9c09c817d17ea1f5a0bec31b09a22dd2083c007073a06440d184fd09ae2794303854903de14fc056837d00da2fbc007807b012e0f0416385710afe154c2ae810702fa1e6c3c587ab0dda10dc517816b02ee14b43d6821b0b96002c3c8417d801e025c0038bef0c0e13f426b89e50a9202b429f839d0322068c1e082c70ae215fc2a9855d020e0e1403d837d027e2de406580cd02ce10dc24a8ac90fad059e09f81a303de001c1be84fd00da279404b839d095e28bc22f816b02ee14b410d81e103be047c07981670f921ed43e587b3017a172c333890713e5059e09f80bb010a195446d88f10d2223ec02a881f1042172c58b4107834607bc003837d09fa01b41ce886b0f3221ec41d87b90dda0bd405e8437145e05ac0bb852d03a608a40b989cb0349021608082eb05de207a010c017001e001c1d0838107d20084042810711562bdc45687fb0a22137c1c686a1021e21c4109836b0d49043e26f88ab158a283442b856503e1041e0428007073a0e2c1c4800f07d20e0403d837d02ce041c08780690ffe21d40c084df008a0b14109895f02b625dc3e18847118604e42128b8c80d30fa4003839d070201ec28880690302137c02282c5174206e40f7818701c2170c5a485650872188c0bcca2f0c6a05fa034c007073a0e2c1c483e907021fcc10980e10b8617742e98805100e11cc2ae856f092624dc03484b2821f001c007807b06fa200443b818109be0114162895f174206e44bb87c503de061c4648139014218d447886210d2a032c58b89370b96232a083c10f02ce021400783e90702039c26f81070a2211343cc81f902f905be0cc80cf16f1059e042800f015e043c0aec0af158a039c0c084df058228342b28151030e065c0cc81b5043a20920a8c3e90702041c2888bf70d89039e2268732810b001c1ce808511561ffc0738150810b02b400384fd09ae2794303854903de003c1f4838100f605740a88b9910e21fec09f8a4d0442028442b882f0c6a033c042415d815a135c303800713ca13f429f850d0a9207bc297800f00f627ec0aa810d0fe61fbc09c80a111fe18e424184d117061f320aac007073a039a0a8c0ad000e13f426b89e50c0e15240f7837d00da2fbc00783e900f6052c22687330f2a1e2c55b8a4d04420b9c09c87910f2e1e4c0f980a0829711343cc40ad800e29cc0134021800e0e741c58389002e003c1f48381015a008445588bf089a1e94046818d10b604ae2b880d70566044e2218b3109562b02046c2110119043e22680e88043001c1ce838b0712003c1f48381004222b4087887717f20722087c8ad015e041a010c3e900f608442888020820f11343d340ad8346001c1ce838b0712005c00783e9070201ec1be84fd17de135c4f2860700da009c2a4853f03de143401086c1115621d442387c30d9a02fc1738139014223fc31b88f10906236c34a84af06b20d3c22f85af0202044c24640218702064403e84330c5219ac2b280cb167a0f4a007c007073a003c015809500421dec0358073006e2202039c007073a1fe2010c00f0056025401080730eed025600384dd14ad01ce003839d001e00843c0802b06fa00d401b87630ed202bc0c084df058a2e8c3ba895f17c625dc0f787650f061e1c17783e70a2217744a28121024e2c1c3b340218056001c1ce8067182610645ee806b0712008444688830fea00cc3cd80af029205944b18bed009a21ac41e80ad0f76222405f855b0bba05544078219012a) (ReplayFast.packedGroup 6 0x145437c894f0e5a061c2d98311064609dc06c873a803b068c003839d0eaa15342a88427158a009c5ce875b019e063413786870d1219a400e8883083e0084398837f00f6187200ec39d0eaa12e421383810c3a2d7c03a807b0e861cc420c8a188007005c003839d000609ec040801d005602541c48069015e029c03c8057015600c442887f504fa137c0ad80dc80af059c018805680f300ac01b814d10d501a6040801d00d200d401b803100f10206003839d04f602043cf80af10de02ec26488550712029a05dc007073a09f41428841015a1fe2040c007073a02043fc80bb10de0a441438841149e215205dc007073a02043fc84df158a182c42a898705022102040c007073a0a6c145886f158a215200ec27b000e0e7400e8069015e13241c4886b014e214413e828501ba02b43fa4069800e01a4040816701760374148879b17d61cca05dc27b000e0e3c05d879b0ae20a1c42840dd800e20f45f587ec8177001c1c789030fe90206034827b158a182c560843d00421e6c42887f50502137c4c3883c80d309ec003806901020a3c14d809d8f360e3c3ca408184f6001c4358799071e0a5441d406984f62b143058ac1087a00843cd828b10a1008600384dd08220e5a00ec27b000e0e741c58389003a02bc053802110b621d413e8285108e02b43ff402184f6001c1ce838b0712007405380af0042020404e80ab017609f442b806910b902ee05780bb00d21fec05688428177200442480ad89be01140ad40ab815609f405684df00d601140ad876e815b001c3b481490fd902ae3f7806b0ee102760038bef02aa1fb413e87ee810302bc43887f300ae05540348876804309ec003839d07160e2400e80a700420a14147808110ae2174288809c814f15c406b81128103001c5f7860713f620e2010c08107d2001c1ce807b03220074057838104f621c401088770a22084407b85c3158210e41248178804302bc0038bef0c0e20ec4fd802081030074057800701020a3c05380ab0a22027442181490ef9027610783e7070229242e1809c8157001c3c181491091029e0038bef009a1dba040c27b000e1dd401f814902ca20ec346802184fe213a00ec021003a1e943ff84df010221d41488287108e293c42d4081958a182c42d89870502211a00ec021003a0fa413d800f000e0e041d0808115ee22b45cc87fb0a220e3435088d9021e18e4438813f18890206010801d07d209ec007838102ba039c26f844d0f4e1e640fc821301c1008601087a505360a2c43a8ac510b5008600e83e9000e01ec13d800f07020e840c8802115ee22b45cc838d04221a8447080dd0c4100860c8801d07d209ec0078381004211343d387990102144410885fd01ee02762e987568043003c3058ac10aca054200ec021013a00743c087a510ea01ac14d87fe813b0084438877d173201ac14d87fa803b00742268079813a1d8a02bc77500d61fca010c27b000e0e743058ac1087228bc0b483090ec5007613d800f000e0074010829b0ec61e9c0338bdd010100860a5801d84f6001c1ce860b158210e4517816906061d8a007c007073a2f8c1e04003802e001c1ce800f000600ac00a8031003600bc01680951102001c1ce80950712003c1be87f50f3601e4443818109be05541628ba1015e257c0ad888912ee06e40f781670f7620f428883ef111a0be4177813908de2c5c2ad8695139a1acc2778483101e286c0d080d7158d000e00b8003000e0e74007889f003a220426484dd17d610444f083970f3e01cc000837f086e064451988a50042228410881c50cc619a465786950fb2289c3de812510de055c5364021800e0e74384841109ba27840008a33114a0e5c21b843d000a2fac03984c9001e025c1be84fd17de181c0368549015a287460c8b59108228bc3de81ef10de0b1c2a980bf02d605dc29688a70436172c40980e5162d0076003839d0e12227c007837d070600844508401014e1e7c057886f0156084c3fc818109be0114162895f174225dc3de88a502720bbc2ee8943003a13bc416821510250086003839d07160e2444f800f06fa13f45f784d713ca181c0368549015a14fc42087bd03de21bc28682e70272029c3cf89fb02aa2154039807d086619a42b2869514860d3c18d87d88007005c007800706fa0084083805700f2000c05784c902ce1fd4444818109be011416283ef0426257c17c89770f76223409c8b170c76311203cc00711062fac3fd400380ae001c007807b0aee02ec0b3811909ba2fac20889e1072e1ffc4008733000600041bf83ef042604fc519816f188a201431f88f10bba1c1434a853b162e2e3427780788233015c05d8167000e0e74007807b0712221c3cd8889070a04fc28883ef042605bc62288ff10a218e42418619158e032c5a140bb800e003c03d8ac50c1602ec26e8beb08220e5c34787ff0f621ccc3f7837f026a05ba05dc60b158a001c1ce800f00f6221c3cd87f510a20e1426f8a0d02de10e456d4057800e0e74007807b0176015c05784c9110e21ac4448385152614441f7817f181a198a05dc00f000e0e7444188ab115a13742088397086e05fa02bc007001e01ec0be80bb110e22fc074887509ba10444f0821107de04fc00080a1146618e447888c30c321a5402b81250fbe289c3e140bb82fa001c1ce800f00f60e140c8818f09ba)) (q (ReplayFast.packedGroup 6 0x243c02c402581a2000c4548427002e15942b78271065222f2010c007073a000c4548427113a016c00b80c70ffa06441618bb70ae222dc56085110422022a00ec007073a000c4548427113a005c1618c370fba020c02d80c70ffa06441c285770efe0f7c0b188b716661444065844101ae00a456088590ad617cc45e4005800e0e7400188a9084e227402d8385002e0df43d180050ffa137c0128873003a1dfc0a1807b02de2164158857100d211344428c1513e20e3c61283e3116e21142ae80a1004222ea034c0170562137c0c080031152109c0f781fb00cb06d40cd8830803b000c00388a9084e00743d1404d800e0e7400188a9084e227400b8c13110a010426f818100b60e14158857112ca30446078831116e07bc28e83e71492170c2ee85810aba22ea012c017000e0e7400188a9084e227400287fd09be1e8c02d838506fa0b045028b2b0efe22ec03d8025116e0fbc02688590332033c0b7861d026a1c0c3e08071102e082c277844d0a7622142e180490d9e309a026c007073a000c4548427113a00143fe8017140a1dfc01288b707de2cac45d82c109be06043d1805b070a0df42b8804d110a30a402485c30e5e06e44a381bb12e60aa421b818703de0d7c1b48817012613bc08e853b0fba32bc37c4025800e000c4548427000a1ff400b84df0f4627c40074005800e0e7400188a9084e22743d1805b070a005c0c8802510e6009c3bf814300f611345bc8885019603343ee805702de22dc42c8bef000a02f4422405781d62a4a002c003000e0e744548427113a005c02888450ae213743bf820d03460df41d0852f09fa104c52a8397000a000421b8b0918320f0c45d847f0aa6117c17480fd00ae23ec032881700c218cc37a84f7139a170c2e58549117a086c1a38093033a16f407f811e80cb05cc4df866680af001c27e80170ae2068c00188a9084e18dc47889050d2a199c12c8359069e205c12185c30622152413c821b03390096003839d000622a4213889d00b606443d1838500ae216406780270efe013403d888502de187409a866b0f82009402cc1c5116d009600180071152109c00b8025108a016c0c884fd082606dc516881703de2e4200ec01d002d015e003839d000622a4213889d00b606443d180170ae20ab4013877f009a221461385c30c1222dc28882110111013600188a9084e11343d14027802e001c00188a9084e0076609800f889a2212001c0170006109c013800f009a134c057801d10e22e7413e82850e8e02b45e4404d804e003c213805910e20a6c148828701622f22013c02b012a1d4401b8031179201ac398400f800e0e743aa84b9084e0df400780af10e200740138bc90302137c0358155008a0b145d187310eb6257c0dc81ef00f6067c39c81a10016286c39b4027801e00745ce8007073a1d54264875107020e2421380af10e212e40c680270e8e013439883e9041a015c3ad8a7f00ba19b40658705126e02cc3b04057800e01ec1be84fd09ae2794303806d0a7e1ce4286813911fe0284241863517061884068873a809b003c003839d084e02bc438801d004e1d1c5ce818d09921d441c487550972019c5ee804d12c61d7c3ad81ef0bba0f9c4a7805d0a2a032c49b8760804f001c1ce87550972109c0c2814917de0af42af80c50e621d6c131825f00f60844127824b05fe0bf43af87390e6e1774005401d800e0e7426483890255003e003839d0eaa12e421384d3003a2f245f584df00ca1d44398807b07d2003c5ce80cf004e21c409f80570e8e01a43ad819f042631144788695171a0d643af8b7715a101a6003839d0eaa01ec5f587510702137c25c842706fa13f44f2860700da152455b81090e72088439b874300aa064c47e405789be001c1ce87550972109c1be8bef12062a3c3ad8bc109d6067c1098c450a2a2b9a013c007073a1d545f587510702137c2a684b90aa2109c3058a73141a1d6c21c8bc1145e14540ab873b09160ca45b186ac801f001c00e8bc917d61d441ce875500ca1cc41f484df09a6109c56282b10ae221c40078585120604fc3ad8b770e8e084c62280218c762e3200ec4d3000e0e743aa854d0aa2109c0138883083e0084398837f00f600745ce80cf171d007621384b9000e0e740138883082213744f0800114661d7c269801d10e2107c398813f041a1d5403d8021086e10f40d1854b0aa201443a380570eb60fbc5c6863b0385015e174800706fa0e7427e860700da2d64517873902d602e40bb82590ec219fc2e588e680a3001c153838e804f001c1ce842709a6007443887550a9a12e42a88381004e2e74067818d04de1a1c37f862707960f4403d873100ce2f74026875f0eb617740854027800e0e743aa83810716109c269801d10e2068c25c80270e8e015c398805100f6083409f83e9014218dc31c863f11e2241446e87050d2a01a43ad8b8d016623845af857d0ebe1a7c3b087430bfa14d4249850d15a901a63a384d30a9612e4213800706fa13f40368a170e721cdc05c866680af001c1ce8427003a21c43aa84b906fa019c20c8bdd009a1d7c3ad85dd05d2083c1f380570e7211d40af83c3096213ac24a8943025a1cea02bc20f0bba04dc092899501721a5c011865117a5009e2b88007073a1d542a7854d0972109c5f7855f054e1d6c2c1820f07ce170c2f887610166) (ReplayFast.packedGroup 6 0xfb403d8191015e1444108879514fe09fc055c66b129e25541e984a7014101ae001832b0006050403580730ff61fd43f7838500f602bc056406b8006001c1ce80a70322000c0a0838500f601ac05780ab001622b40868856815f001c15b838e80d72144145806a814b022c00b80970006001c1ce84fd17de135c30480b3014a03a43cf87330f2e1e543cd838507da064413f8413072e28b429f843d087e08c4112850d0a5a309c3c8879301260d945c98a290cc602543c640a580060cac0018007073a029c0018141000e2fbc1c2807b015e001c1ce807b00060fb41c281410c12135c27e8097032202942098397145a14fc21e843f03de0894286852d184e024c47f827b06ca121c51481950fb50296052806a8167000c00280b1888a1e82057c7fb0fde02b63f6828102dd02ae14582951071022e00b8003000e0e742b882ad00fa022c3d380e90f421e7c399851107de08441c2807b088a1e6c61385c30be614e460d87ac8117000c1958003002e01f4003839d014e000c04584490ff5022e03d800307da0e140c8808b042200e431a86390c42237406f81ac81170c7c00140178006001c00b87a10ec6304c222879a802f000c0458005000e304c00b40a788921c2204ac487010618aa045c4490ef902062098a2c80fb182426b8571055a161a03cc00706fa054a03ac003088e21c2036c63d17f501060208b7280d7220c0b7885080d31e84032c4470005016e0608057888e22aa021c4550005009600180250f52111c3d0402780ce105402180b4804b000c2248455115d008600280178016220a007c4e7000d002e2248002800b114c001c007073a0df400b80031152109c002827b001e00ac01087a300161ff40c084df1746031c0dc895f02b621cc422827d10b215c406b8a9514b229340cd8a9d001213142ae847f078614f4054852b0c2205b4049849f068e007613985c116fa047a005c00f000e000c4548427002e00dc017800a801f001400188a9084e005c00787a3003a21cc012885904fa0a1442280ad0ff90096003839d000622a4213889d004a1dfc03d801d10e6005c00787a3000a09ec02d838506fa09942b880d715822cc42e18121004e1ff40c084df008a2e8c0dc8069153a260c4af81cb033613142ae80090f8211fc0b6883111760b9c23783c30a3a0f8c29e88ff014214ac30884830c6e0d1c4d285c10b161672013c003000e0e744548427113a00943bf801d10e6001413d805b070a005c106828f108a0e3c5f78885116e0fa407040258006001c4548427003a21cc00787a3000a0524012884504fa216200ec0031152109c00787a3000a09ec00b80c70ffa007442c895304fe211200ec007073a000c4548427113a003c3d18017000a09ec61b87dd003a01ec06387fd00b60e145db857101ae22dc5608b330a220fbc10885f3024223fc24588bc801f001413d8007073a000c4548427113a016c1c28017004e1dfc007887305360a4414387fd108a216426f838f17de157c2b88069110a22dc2c083e90b860382007c007000622a4213800504f6005c02b88590502003a02bc007073a000c4548427113a005c02b87fd165622ec26f8181004e1dfc03d800504f6016c1c2857100d622dc1f7806500da22140248c29037206ec2e18187102e06fc2778c7680db000c22688a880cb005c26f8181000a09ec00188a9084e07bc0ff806480d7307c00b4057800e000c4548427000a09ec00b8295001f21141c7800e800b001c1ce80031152109c44e805b070a005c1be80050056005401087a300ae1dfc018802f110a048c3fe84dd1506105c36789730a220fbc0c082c51746031c0ad83b515822a74598895f03de21cc42280b70b86154c2ae812102da1f0445d861102220b9c58b846f139a16b434a869309de1acc33f848d04b61b2432e817480af005c003839d000622a4213889d000a00843d1802b00b615dc1be8c13029201ac4428845116e00dc28883e70ffa0bc40c084df058a2e8c0dc887312be30f40f7821f0f821f740d082e7024e29342e189448043001c00188a9084e005c01a802d00172214609877e800b001c1ce80031152109c44e805b070a005c1be8005004221cc036877f00f601d402b87fd0302137c02282c5174606e44af81ef0342075c3e08221042a076c09c88b7102e14441f7800b11fe170c2e98483169e22f202bc007073a000c4548427113a016c036877f004221cc0028385041a015c090812f02721f743e080d50186248444283e917f201f203ac007073a000c4548427113a01b43bf807b004221cc00b800506fa15c406b82b315822cc42e1812100ae1ff40c084df008a01a454e898312be13142ae80090f8211fc45d83c3162e0f8c2124057800e0e7400188a9084e2274036877f00f60084439800500b60e14106805702460fa421688e080db000c003839d1152109c44e802110e6001402d8017182600fc442802500d622dc1f380a30ffa060426f82c5189a2e8a035c00700ce005c001805986fa0e7427e84d7009b106c5f38bf308fe157458a85fb164e2b5a012c003000e22a42138149108a005c02d857101ae0acc0268ac10e922cc43fe85c30f8230cc0908191132a083c45b4021802e0014003839d000622a4213889d00b60e1406382c30ffa30dc0c887dd01060074010885901a218743358689004a)))) (q (q (q (ReplayFast.packedGroup 6 0x8dc1be80450302257c154802900ee01ec00183ed01260afc1c28091118e1f1c288806f027623fc24384850fc629144674091800e0e741c28025018e0df4022818112be0aa4014807700f6000c1f6809301ae0afc04885110bc201bc5fd87030df225541e98b4b012a02842418133024204ec08e87ae80df060400381ef041607fc0de8809097a01bc0bd4091800e0e1401280c7046e0df4022818112be0aa4014807700f6000c1f682bf0f8a20d409d851d012222244b084e1029e00443f081ef090e23fa048c025046e000c044c445115901de0018cb50ef900a602280d71271009606d8003000e0e741be80a5004a0224384889f00761fe444081910122215422388a3058630dc06e84dd0fb2229c1ca807701a2143c2b5837f005102460128007073a02244408047113e1fe406d803b014a0844001840303221c2405a80970556035c4ff8b31054a02dc0618121029e21043de80910fb2119403b80a10c6e18e446d88dd035206b4223825302e6228c080881301ba09d407a8529033a07a44334089816a029400183ed00f6022405587ff10021fbc1c285110332037c40182c3186e1f3424380d10c49037e03287fa8157022400180a507da009405588ab0132216c108844701820b0c61b80dd0fbe03ac46240ab8112029403d800307da02d41c2819101be0394288821101c209ec05581c481c3009406f80b5000602941f6800700f602240c880e5042214441be80e1186e037407b804709ba2a5c367858701ce2cc207bc00307da223c3eb885101d7121408a40e1804a037c05a8003014a0fb403d8089032203941088511070a222c42f804701c224c4598884b0196320a072c3850006231c42e82c3186e03743f088cb090e034428c862481bf06441c28089016a02940018065115a215c10885e10ad226da044c0a500f6000c1f68025016a0aac06b80890ff61ffc40087f5070a14444ff8b31018604840a787b10f9a1194243809511fe1b440f7820b0952176c3e8408981ae0aac052807b00060fb4012808911560264443821113fe2cc40618121029e1f0c05087df08ca18fc24386dd0952111c2e18ac301810226052807b00060fb401280b50112039406f88ac81cb02241c280d70556029403d800307da144410880e50ae22ccc56080e78242170c4e740e581ae0aac052807b00060fb459880e18242053c47f84870fc5037e1c280d70556000c463888909ba15c461b8b33158203744bc87e10242170c46588c9090e2d2c056c463187102260c880d7004a02d4052800300ca220c45680470a2208442f082a501120a5c4214025804a001c1ce808d815a000a012c003017a00941c080a500060ffc05a80df1156216c45f818d011a09ec146827f0182254c42340df800e029403d8381000602d41d0844515ee046c45640dd8ade17cc5604025800e0e741c58389004a036606b82ab00061294003839d0ae230dc2218ac10be6128a066c003017712943b940b5814a036c00180070a5e2e9c05d809900761fd41c2819107da01ec066885101b203c4161890f186e15942b787d7016a223a06cc007174e007c00140cd800e0e745d387f50a5e02640c880db00760e1427e8003176e0aac06b80f1019a223c2fb83390ae624fc139819d044a148c1b685470b76280c16a85910ac20932066c4850a32159c5d840bb8006001c1ce80250aee0b0c4878bb70aca15bc05680a5000601ec05d80bd888a1fea05dc381014e22ac0f588571166064405ac0d1039d02960018007073a029405880b511421c2444f87f90ef622040a481631826210401388a3002e15640f785e111f2215205ac0a50006001c05a88ab0f0202e64438c13088e030205ac0a50162000c00380b5115a1df444187fb0a220fac0a48163017206444218027115e0a5c0f785e1129d02d61c280a50162000c05a82c3186e02e43c187770ece14441f584dd008e2a5c2438095040a25e459986d10f0e048458940b9858630dc0038385014a02c40018c13007e25ec3fa88890fae24f41f181910a22121c04180cb0c4902d60018cb5000e0e741c280a50162000c0a48163002e111c07888031116212c42f8511032230c420a802704fe0d9c1ad897b06f2278c0f7843d086e14ac4cb85bf0ad6233a058c007131a2e9c3bb40a58006001c1ce80a5015b111438440a58006029422288aa814b00941618577000e0e0400183e50742029c57b840f03d622b42438083071a144435540258006129405380218ee622ba00bc16305561c72002c003004a00141348798800b000c00b8181000a01ac024802101621e6a010c18100d60124010406b8582137c0354005814a005c1608a050302000c003839d06fa15c460f800501d21e7c3d380b50f3602b40248c29024204c43728a97128e0aa43c6843706be302a05ac7a1014f11140014005802e02940018007073a001405380030656000c0a08c1f063e02b61c2808f00f6000c1f68511015a23fa047cc1f0ae20b045028003000e0e742418487090a04cc05a821d012614ac047888f0fce30a406c8369023902d660f82c109be0604003839d128e06d4024819b111e14ac04740ad8582137c0c081ef03fe251c0da8049033620a2052c017140a000c3be808b88921d8a035ca85128d005e0018007073a005c04580a5016601ac074879f0e661e5c3cd87a7070a) (ReplayFast.packedGroup 6 0x2c0118045000a05145d3844711162e8c27281ef111e041e0518b4b0c6902d60c0834b0006179c2ef85a909be02e2005c003000e0e7405a8003000a012c0a280230302001c1f680b30016220c27089f1115a041407b410185222e32005c0b3000e0e74025807b00060fb41c28005028a008c0c0834b094a0df4080810500ca041c26f810904f6002c3d3879b0426144462280490d9e0e3c61288ff0c6e06e461487950aa615742418487134a184413e87ab0f1a1e5c23182e918690426011804b01660404032810709be000c1f68005028a0604003837d00161e9c3cd8213188a012460a86cf11e20ee4481869509961e545c6855d0f55041e00184490f5104161a580030bce177c2d4888909ba02e2080c0b30006008c00384db13e203e6224879a817b001c26d89f1000617942ef8bf1111502e6003837d18861c8c464404b8046000c003839d00961c243bd807900eb1114440404b80ea001c1be8023030201144af81a3000a0d2c00184a5073a0e84025806d011a1ddc3b28a8309c2305465984650f061b3c4b9872f07720ed42f38437099602dc06285530ede111c3c282c517462d244b5855d037207bc308816d0f0e017c13e877103360d1c29580930143170413980f9023d017e1738359139a1a5c34984ef0cae19fc082825b00be027612a8174811b001c1c2837d030201144af800300c601e444487bb0bce14441f58465027a111c44582c5187a1f5c24380951871012e003838500ea008c002800307420f940538af70efa019c03188ad0bce1444352838d03fa1a844178095009501d60118003016601b4045802300f2002c3cd406d8efa01e44414023800a000c003839d06fa01b444f88ab0ffe02343c0814507da01ec10680a111e21a5401180e900ea026444385e7008e111c060841709ba0ee40ad8847051e2e341ac88c305ca157460088188047051410683ed00f6028431c88dd0c320a6c5a280230359023603680071156000c05c807580da029c455406d800a000c04e8075028a023403983ed017a1fd454188010426179c03640ff86b20d5c17382df06221ec458c87f0817b027403a808d017a000a07bc21300db01b4622408d800600140a280db000e0e741be820d032203dc07f88a3011a00ec44085e70806011c26e897302b62104147899515261ef433580c312aa248435c81470fb10236003839d011a03fe00280f7041a000c0a2800706fa0e841c2807b014618e431f88f111ba1c1434a80ff02022e040788889008e105c26e815b0772212414781af02e2132c4af855d0f8a23242ef8b168203001407b80070742000c1c2807b028a0834051863901fe23741be852f09fa2e9c0788b03107a0a3c0e440ff87da05140ee844515ed03de1068003028a001c1ce829d039219ac4aa80a3088e1c22051c3ed13b101d6001800700ea1fec3b480a301cb200c60984450fe9016600380670006129402c40a381be01d604e80050006001c1ce819101ca1c243bd814910820a3c07b88a31826220403a88a107fa028a03ac005000e0e740a48841051e019c00184a506fa13f45f3841b00ea135c5f98669186611fc3de86950566157458a8b2705ce04f442a81ef13d2229a07bc007073a019438440e5800e064404e800500060e841c280e501ee0f940538af70efa22bc1c688d90d521bf43358b8100ea22b207bc00703220014001804d0bce14441f5820f129e09ec14780f501ee1ddc1c7876e81ef001c01f8c13029903d600387850292212a026c00f000e03c43c18c131111003e00184a5000e0e741be84fd174e003c3bb84d700ce0132073c0d5088503960c8800500060a742f28065019a016c456851107d6311a04ec003000e0e7405a809d0e66002c3fd409d8166039403d800307da00140a2820d014218e446e80e7013903ae2ef82e906b1027603d8005041a000c1f68145014218e446e8191035a001c13d829b051e02743d440e783220014072820d069631040d640e5800e0e7407287090f3e1dec226844f1102304c45140e58006001c05980e50e661da43fa8c1308aa200a072c0250166000c1f58511000a179c1a580070322083c4a78c4105361d8c070c7a918261e6a012c003004a0c7c3d340b58e1211243cf4025800602cc012844900b5003e3c2800f1115016e3be800f110500963b1800f0f35001600184a5000e0e741be8005004a21bc4388875070a016c43c80e10eea0fb403d80b50fe6060402284df058a2e8c4af815b037207bc3dc883b030e119409d80a10c6a18dc31f8b4b0c422694382887d019615bc272896b153a2d2443b816d0aa615742e185110a6e127c43d84ef05ea20342cd82150b16068429589f6816b001c1ce8005004a21bc070877500f6000c1f6805b10f221d4438837d016a21dc2888211088a21ac658804709ba028436786390c7e237438281c515c214e205ac007000a00940018871174e02d2070c005000e009402d887910e2000c60980b5888a21aa03ac00700ce000c252837d073a13f45f3841b17e630cc23f827b03562c2202dc00500ea00960018007073a0094063805b01571c24048c4471145016e012805b014a000c0638091004a016c0528003019a007a052c2bf008a06042708a85002102464578445111501de063823500ed01be22388ac80b70094063800300b6001c1ce8025018e)) (q (ReplayFast.packedGroup 6 0x1c40f7808f0f2218ac2778c1c80230014007802d00d1003e001800b000a004400780790115004e16080dc80232e6401a806c801f000c05980f8801b002c0c081a3000e0e7400280150056000c252837d074200344af800f0022025c01880f1058a2e8c0f78013018e137c20b86e502b6013c54b8a83196221dc36780b9076a10dc424896b115a1f1408680b51692164c231855b016e05b4308801904fa21740cd83470126007200cc2e7139a2c5c34a869311e219fc500825b00aa13dc0b08174802700340078005000e004401880f10132000c1f6800b03020df4015895f0036005444188890f7608dc232813b09ca21ac44780bd090a30ea008c00f001a000c026808900060034007804d0016018c222877c801f0034001800f150601ba007c0050006003c018801e801f000c00784470ef9003e005800d000612940318773111100360058005000e0094018802d0f4e1e6c26d89f08017001c1ce800b000a01cc017877b006e1c24001888118260242005c00706fa002c002800f005e00c43fa8011100613741ca84370056056c3f689730d9e000c541880100261fcc2f3821319621ffc28887fb07da006c00c8015136e14e438186fb0df21bfc32b89a51696025434a88070f9a03fc13d827d01da2b0461280e30ada00342f485530f621c1c402846505ce1b6c2cd810306aa0b2c2c64013800a003c01787ff001600c43fa8a83100214443fd800307da006c015801110060b0c26e8c37152e2cc40c589790f9a04844028487012a02b2008c005001e00bc06f400f8016001c00280190056000c1be8011001e1dd43b487810efa00dc3bb8a8319661e0c1f585110bce083c5c086fd11ba111c3c284dd02b61dbc1478945034e0b9c0b8895f0ec9003e008800b0006001c009800f01ca1fea007c005000e00dc00780270181003e0018007000a00dc02683eb001e00ac28880331826105443c80f50b52296c147820f0e921f1c09e8c2e8067144400183eb000e0e7400280370036006400a838910d6179c5c0820f0e061be44db83d3012a159424180e70fad004e008800b000600cc0018057000e001401b81490056000c009806510e2220c4568843041e2e0420a86ff14b61a543a487bf00470b9c4744013800a00dc032805a8023002c002801b0056000c00880130ed21e043be8783006e0fac288877700461e1416184dd186e2a5c10289790ece03bc3c38487012a04840564023802601943be4013800a001c01180130ffe030401b80279826221a009c0230022002c002801b0032005401580030026200440183eb0a220b0c49e8c3701ba035c3e688070fde121c2b58bb08027058c003839d000a006c00c8015000600dc02683eb0a22004c24285d116961ab437c86c30a7215ac0f780270712222c06c88508027058c003839d0096304c20a8c31004e233c4bd83790446127c21e80128097223c44582c301b9008e00180570016004400b8003004600ce22387fa8047058c003800500360064001803700ca220c4568857004e0fac28885e10ad2317a009c52b14ed00460058005000e02c44c680370ed1002e002800b005e00b4399400b8022000c0058447000e001407d801300661fd46098802802703840034011800a2e6401987fa801700143b480330ec500160018007073a0df400280230302002c44f88ab002201144af87c308ca04f4025801300a622fc05a82130799014e00188ab0a5e111404c4013800e0e74005889f009601ec00183ed000a00441be8023030201144af87c3027a12ec33081a30dae1b54478867f0146311404d81ef040e22fc029881902ea136c0098b8716e2284c05b80c50aa60b7413d825b108d012e001800b004622ac3c08079088a221a008c00b11560754001400b80460604002834b00061294003839d06fa0e840258097028a002c022895f00221c241cd87bd0d92119405388a1016a084c20180ab09be0b145d181b9021a111444086cf12e60e5461280ef169210dc2a9855d02da184445281110b5a123c25486d30dba269434c81128157000c003839d0155029e0018007073a1c2406d852f088a00ea008c02300060014025814507da004405388ad016a03da053c0070022012c03d800307da0e14011800b008a00140a28ba7110611444578ba309ca07bc08388b28023001c1ce804b00f6000c1f6838500160df40118181008a257c06d8005028a025c1a584a5014e0424082801109be0b145d1815b037207bc0c380a30c6a18dc31f88f10c42236c4d287050d2a032c4c1896b016e00240b6811101a6144429d88ff09d6120c26585530aba11fc1e184230d9e2d24308842b0216043408a87c90f6a0ba408741158302001c1ce837d02262134173827d02060d5443080f30622066c049811e82270bbc087c59b06aa162c18885c0821b076c295410b800605141ac810b0f920ba43da410b800605141ac8b1705ce2132069c003028a001c1d087c5109202e4232855b05ce2af458b859f00aa09f427b80d30c861bc2008c00b014e01940028023030204240828007073a012c03d800307da0e141be804512be051404b888b01e21f1c2708c1512e60e541098511188a11941da8437079e23fc31b80c50d2e121c46d884b0fc60b9c081835506b203cc188827b023e00440dc81d9012504260538007009601ec00183ed070a) (ReplayFast.packedGroup 6 0x5c39c80c30e922a54065805d1739005e147820f0bce12e4213813d05ce26545fe8187031a062428a8b9d0e862f043b080d705660d1413b4015851e083c2f385790e2a1c44334869311c605c44af80230e7100460028731084e000c008806d140a0562008c007073a0014398800d02921d1c01f87550006002c3ad83eb0a9a12e42a884271792004449e8c130586032c06b80d50ea203745ce873b07021d840c6827f04de121c0418515175d0046003839d000a2f24008800d0e62058c0a48747007e1d54001800b0eb60fac2a6854b09721544213875d002e0a5c5ce8579031a1c5438686ff0d022354137874301a2088c4b6873a80230034002800b0eb612e421380030b8617842e885db0eba2f045bb89a6801b001c00280030e62109c269800d0eba304c007c4530ea10036002804309a5002e0028731084e000c252805b001601643b9875c80170014001845309a50016003839d001a003c3bd8003000a00c4016803b080614bc005818106fa00ac3cf895f0e1212941d0839b11021ef436484e1182a1cbc367897308ca04ec1dc83b5086e132c0628841088e228c06382c517462b044b5855d10de06e40f7810d0b8605b430882e7022216b4013848f10aa00745e3400f801601e4003839d001a1c2403a8002801b002c0c080050056000c003837d001a0fac00780db12be0044018801511561ad444187bf0a221b1c2708c1502760ed40628843003221c410982e70036117200ec6dd04fa0f1a00dc29317fd0066003837d000a00ac00580110062005444184e112e6003c00681810036000c06380a5122222bc154814f0bc220bc03f87da802b0014003839d002200c404b800b03020df4015800f12be000c00683eb0a5e1294010801900ca005409d8025018221d444384df058a2e8c0ad86e504261b3c4b981b9184a309c077810d108e10dc2ae816d05ce230c308802710b6068413e8a1b128613bc40c4015801e0014003839d002200c40328021012e002c0c0837d0056257c006852f0346005400184a507421ee43e387bb09be0b145d1815b0dca305436789730372309461380ef021a1ed421b83b50aa615740b680b70f921844231801d004e09f43db4025801e0014003839d0022008400c8097001606041be802b12be000c00683eb0a5e00542528465027600a4109803309c2305439786cf12e60ee41da8437099602dc2a98025058a2e8c560896b0aba06e4086816d0c22009c0d081d71436076408f80f3010a195432c88db11e21cac3488b370226207a012c003000e0e740028015003600341f58011004200642328029004a003c015800b030200cc270837d182a0ed406280650e5e10dc4b986cf042604ec288809712be14bc252884b05ce233c01a885f04fa251201ac2af12c206f40dc816d021a00d2012c4851696009201ac34704e6163c1264033801a004410980030276003c0028007006201940108019012e002c0c0837d0056257c1f5852f002a1294211888b09be0b145d1815b037220f417380090342214410a827d101e0d6431d8b368013000c252800706fa15c454a8585001213142ae8b348053000c232800f000a001c1ce8011006201940108019012e002c0c0837d0056257c00683eb0a5e1294435887909c21b943678973058a2e8c0ad8585158210dc4b581b903de043441d855d0c2205b443d82f5005214ec277880d042a024c00f81a08053001c1ce800d0a5e04341be80050056002c008803110d613843678003027600641f58181002a1c0c37d8955134a2cdc2ce880d0b1608542e08347034100860028007002200c4005818106fa00ac007895f000600341f5801b002a031c03280c10f8e222c288813b155e029440e8961166e053c31a80950fc500460058181000e0df4002802b001e257c00680030022008435b877d0f7e21c40a4884305ce00a445782c5174630f410f87db010e20ba014c0210016000c05d806c8043003c06d80030016068c00280210d8218b4222803c80430194008801900160604003837d000a00ac007895f001a14bc0d18003094a0e741d080210eca1e143ba8465027a137c1628ba302b606e40f7810d0ede02fc2228777152e03bc37286cf02da10dc2c28b490aa61574308878700be09f43b880278336024c00f40218016003c0018021088a0232010c00b001a144400c800f00060fac002801b005621e41628ba3187a07bc3ea8539012a1be200cc00d0a5e002c00185e70ba2176c2d4887d045621ea008c00f0016000c25280c7002200840364011801e002c03b800500560afc0d980c70302001c1be895f000600341f5801b00ca03043c287c70a22019c014816308ca0684020866f03ca1f8c1b88487025202542e18c38801f000c00683eb0a5e002c0c081a3000e0e74002801b002a00ac252837d0742003c04b8031005a1e84074879b0a22138460a86cf12e60ee41da84cb016e154c00887a90dca2a3c2ae84370f2a03243d580fd08c6176c00c8799003a09ec13e8c29037a06e43cb8611021a066c049801f0f1a121c04a80258da22f1a00fc3470141007617481450426176c4e6835909de1a5434988f10cfe027c12d809d00c100660068003000e0014007802d001600c43cd84e106fa060460a83b9099600443d4855d0f56176c01583b5151e0324074851107d6006c00a894700d6))) (q (q (ReplayFast.packedGroup 5 0x121428a88fe802b000c0058141000e0e74002842700221d74006875b0eaa01ec1f6854d0972154410880390c6a23c4340869508a61d4400a801910e20a6c1ac801705ba2e7402885710e8e0b9c1728b8d0e721cdc5bb875f08f2142c6124019800a000c2298751084e00443ae8019015e0a543a34019800e0e740028755001601ec00183ed001a1d6c10880390c6a1cb4340842700221d742a7854d097215442298751002a005c5ce82ad01ba1d8424285150b61005e0678116802b001421380110eba1374006875b0972000c2e185d10bb62f045bb857e8023001c002800d0eb6002c2a584b90aa2109c001837d0bc2010c269801117920604022895f0e7204ec066875109c2305400a83b510e202dc06282130e961d1c1738b7a802b002c0018007073a001421384b90086134c1be8011179201140c0895f0e7204ec006875b0eaa01ec1f684e1155e02941ca873714b20aa41bf8b37029e1d0c31a873b0a2e0252008c007073a001402184d3000600343ad85e10eaa002c1f6854d0a96109c01780cd0ea2011c00a857900221c5443888f1028a311200ac297051a1ca2008c211005e17841f6854d0a9612e421385790e2a23c433486ff014629f40d68b5502622e740c387610e760aac4f7400d800e0e740028755001601ec00183ed0972109c0068ba70ea200c41c080110eba005c4388145002a2f2402284e517461d840f78221090a1d0c28f88fe802b001c1ce8005084e00443ae84d70006003425c801710e22efc005814517de1d1c5d3875100621d54106828f014618dc47889050d2a00541ac82e916ed005e003839d000a109c008875d17de1d1c3aa800d174e1d441c0800b006201ec2a684b90aa208dc1618bb7179230dc5ce8bb90e7606340688b8a8023001c002800d174e03343a8400d800e000c00284d3001a00445e4400d800e0e740028427001a21c4001800b09a605040168755041a0a6c051863711e2241434a84550eba2fbc3a3801501d62dda00ac007000a2fbc3a384d709fa152c2a8837d18a2132c39b8171042d00360018007000a134c006801189b627c4007400d8006002c003839d000a134c0a0802d09fa1d5403d854d0aa2109c5e480430eba2fbc03e8747173a0a54067818d04de1a1c478862701460e040f780810ea1002e00380050972109c001837d0e62002c3ad800d029200fc3a3801110e2179c00a8bc903022fa44af80b70e720b9c00b875d058a2e8c26f821f0372068452c80a90011005e2a6854b0aa20a4c4994015800e0e740028427002221c4398800d02921d1c01f800b0eb61d542a6854b0972000c1be820f002a1d746098751006e) (ReplayFast.packedGroup 4 0x434173801504fa2e7406b8571149a2964004819b153a05b421180930aba1b943088437003d00562f3814504260d6434a869311e219fc04f8a4704b100060018007073a0014006875b084e004c43885e70016051410980110eba003c269875507da025c252837d005e311431f86dd002a09ec142828f142a2e743a38001008e15c42af84230b0a12f419683cc802b001c1ce8005084e004c438800d0eb6002c001875507da05140178c4511e21a5431f86dd0e0a18e446e88d90bce084c00784d300221d7425c837d06b200543a8804709ba056c3a382e705ca1ce439b818312bd005601783ed07020e34471853b079a071c2ca869e8027001c1ce8005084e00443ae800f09a600343ad800b0eaa153c2a684b90006031c1618bc9186e037401782110e761d8424381310ba2145405189b10b61003e003839d000a00343ad80030eaa002c1f6854f0a9612e4213802d0282003c43885e7188a18dc4d2801309d61414284875f0e6e0bb42cc4013800e0e74005802d000a00343ad80030eaa0fb40a08427001e21c462288f10d2a084c008875d002a2f2426f818106fa132c50f8b7702021d1a007c0050006003c003839d000a00545e481810006002c0a0802d084e00443ae800d0eb61d5403d83ed09720df402486e5128e004c1bf81ef0ec2)) (q (ReplayFast.packedGroup 1 0xdf400184a5000a109c2a884b90a961d54005809700f600343ad80110eba003c269801310e200045e48181008a0b1426f895f1746056c0dc87390e8e) (ReplayFast.packedGroup 0 0x7073a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27929 : (runProg 6 (evenMask 217) (s27929,get4 s27929 0) p27929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut.1 cut.2.2.1 cut.2.2.2
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1791 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1794 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1803 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1907 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [37, 38] (by decide))
  have Z1923 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2088 := (m.upC 40 0 [41, 56] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z4682 := (m.outerC [7, 41, 50] (by decide))
  have Z4767 := (m.outerC [11, 19, 50] (by decide))
  have Z4884 := (m.outerC [11, 38, 50] (by decide))
  have Z4892 := (m.outerC [11, 41, 50] (by decide))
  have Z5082 := (m.outerC [13, 41, 50] (by decide))
  have Z5253 := (m.outerC [14, 41, 50] (by decide))
  have Z5398 := (m.outerC [19, 38, 50] (by decide))
  have Z5406 := (m.outerC [19, 41, 50] (by decide))
  have Z5542 := (m.outerC [21, 41, 50] (by decide))
  have Z5662 := (m.outerC [22, 41, 50] (by decide))
  have Z5755 := (m.outerC [25, 38, 41] (by decide))
  have Z5767 := (m.outerC [25, 41, 50] (by decide))
  have Z5850 := (m.outerC [26, 38, 50] (by decide))
  have Z5858 := (m.outerC [26, 41, 50] (by decide))
  have Z5936 := (m.outerC [28, 41, 50] (by decide))
  have Z6002 := (m.outerC [31, 41, 50] (by decide))
  have Z6057 := (m.outerC [35, 41, 50] (by decide))
  have Z6102 := (m.outerC [37, 41, 50] (by decide))
  have Z6138 := (m.outerC [38, 41, 50] (by decide))
  have Z6140 := (m.outerC [38, 41, 59] (by decide))
  have Z6179 := (m.outerC [41, 47, 50] (by decide))
  have Z6189 := (m.outerC [41, 50, 55] (by decide))
  have Z6190 := (m.outerC [41, 50, 59] (by decide))
  have Z6191 := (m.outerC [41, 50, 61] (by decide))
  have Z6192 := (m.outerC [41, 50, 62] (by decide))
  have Z6302 := (m.outerC [7, 11] (by decide))
  have Z6303 := (m.outerC [7, 13] (by decide))
  have Z6304 := (m.outerC [7, 14] (by decide))
  have Z6305 := (m.outerC [7, 19] (by decide))
  have Z6306 := (m.outerC [7, 21] (by decide))
  have Z6307 := (m.outerC [7, 22] (by decide))
  have Z6308 := (m.outerC [7, 25] (by decide))
  have Z6309 := (m.outerC [7, 26] (by decide))
  have Z6310 := (m.outerC [7, 28] (by decide))
  have Z6311 := (m.outerC [7, 31] (by decide))
  have Z6312 := (m.outerC [7, 35] (by decide))
  have Z6313 := (m.outerC [7, 37] (by decide))
  have Z6314 := (m.outerC [7, 38] (by decide))
  have Z6315 := (m.outerC [7, 41] (by decide))
  have Z6317 := (m.outerC [7, 47] (by decide))
  have Z6319 := (m.outerC [7, 50] (by decide))
  have Z6320 := (m.outerC [7, 55] (by decide))
  have Z6321 := (m.outerC [7, 59] (by decide))
  have Z6322 := (m.outerC [7, 61] (by decide))
  have Z6323 := (m.outerC [7, 62] (by decide))
  have Z6324 := (m.outerC [11, 13] (by decide))
  have Z6325 := (m.outerC [11, 14] (by decide))
  have Z6326 := (m.outerC [11, 19] (by decide))
  have Z6327 := (m.outerC [11, 21] (by decide))
  have Z6328 := (m.outerC [11, 22] (by decide))
  have Z6329 := (m.outerC [11, 25] (by decide))
  have Z6330 := (m.outerC [11, 26] (by decide))
  have Z6332 := (m.outerC [11, 31] (by decide))
  have Z6333 := (m.outerC [11, 35] (by decide))
  have Z6334 := (m.outerC [11, 37] (by decide))
  have Z6335 := (m.outerC [11, 38] (by decide))
  have Z6336 := (m.outerC [11, 41] (by decide))
  have Z6338 := (m.outerC [11, 47] (by decide))
  have Z6340 := (m.outerC [11, 50] (by decide))
  have Z6341 := (m.outerC [11, 55] (by decide))
  have Z6342 := (m.outerC [11, 59] (by decide))
  have Z6343 := (m.outerC [11, 61] (by decide))
  have Z6344 := (m.outerC [11, 62] (by decide))
  have Z6345 := (m.outerC [13, 14] (by decide))
  have Z6346 := (m.outerC [13, 19] (by decide))
  have Z6347 := (m.outerC [13, 21] (by decide))
  have Z6349 := (m.outerC [13, 25] (by decide))
  have Z6350 := (m.outerC [13, 26] (by decide))
  have Z6352 := (m.outerC [13, 31] (by decide))
  have Z6353 := (m.outerC [13, 35] (by decide))
  have Z6355 := (m.outerC [13, 38] (by decide))
  have Z6356 := (m.outerC [13, 41] (by decide))
  have Z6358 := (m.outerC [13, 47] (by decide))
  have Z6360 := (m.outerC [13, 50] (by decide))
  have Z6361 := (m.outerC [13, 55] (by decide))
  have Z6362 := (m.outerC [13, 59] (by decide))
  have Z6363 := (m.outerC [13, 61] (by decide))
  have Z6364 := (m.outerC [13, 62] (by decide))
  have Z6365 := (m.outerC [14, 19] (by decide))
  have Z6366 := (m.outerC [14, 21] (by decide))
  have Z6368 := (m.outerC [14, 25] (by decide))
  have Z6369 := (m.outerC [14, 26] (by decide))
  have Z6371 := (m.outerC [14, 31] (by decide))
  have Z6372 := (m.outerC [14, 35] (by decide))
  have Z6374 := (m.outerC [14, 38] (by decide))
  have Z6375 := (m.outerC [14, 41] (by decide))
  have Z6377 := (m.outerC [14, 47] (by decide))
  have Z6379 := (m.outerC [14, 50] (by decide))
  have Z6380 := (m.outerC [14, 55] (by decide))
  have Z6381 := (m.outerC [14, 59] (by decide))
  have Z6382 := (m.outerC [14, 61] (by decide))
  have Z6383 := (m.outerC [14, 62] (by decide))
  have Z6384 := (m.outerC [19, 21] (by decide))
  have Z6385 := (m.outerC [19, 22] (by decide))
  have Z6386 := (m.outerC [19, 25] (by decide))
  have Z6387 := (m.outerC [19, 26] (by decide))
  have Z6388 := (m.outerC [19, 28] (by decide))
  have Z6389 := (m.outerC [19, 31] (by decide))
  have Z6390 := (m.outerC [19, 35] (by decide))
  have Z6391 := (m.outerC [19, 37] (by decide))
  have Z6392 := (m.outerC [19, 38] (by decide))
  have Z6393 := (m.outerC [19, 41] (by decide))
  have Z6395 := (m.outerC [19, 47] (by decide))
  have Z6397 := (m.outerC [19, 50] (by decide))
  have Z6398 := (m.outerC [19, 55] (by decide))
  have Z6399 := (m.outerC [19, 59] (by decide))
  have Z6400 := (m.outerC [19, 61] (by decide))
  have Z6401 := (m.outerC [19, 62] (by decide))
  have Z6402 := (m.outerC [21, 22] (by decide))
  have Z6404 := (m.outerC [21, 26] (by decide))
  have Z6406 := (m.outerC [21, 31] (by decide))
  have Z6407 := (m.outerC [21, 35] (by decide))
  have Z6408 := (m.outerC [21, 37] (by decide))
  have Z6409 := (m.outerC [21, 38] (by decide))
  have Z6410 := (m.outerC [21, 41] (by decide))
  have Z6412 := (m.outerC [21, 47] (by decide))
  have Z6414 := (m.outerC [21, 50] (by decide))
  have Z6415 := (m.outerC [21, 55] (by decide))
  have Z6416 := (m.outerC [21, 59] (by decide))
  have Z6417 := (m.outerC [21, 61] (by decide))
  have Z6418 := (m.outerC [21, 62] (by decide))
  have Z6419 := (m.outerC [22, 25] (by decide))
  have Z6420 := (m.outerC [22, 26] (by decide))
  have Z6422 := (m.outerC [22, 31] (by decide))
  have Z6423 := (m.outerC [22, 35] (by decide))
  have Z6424 := (m.outerC [22, 37] (by decide))
  have Z6425 := (m.outerC [22, 38] (by decide))
  have Z6426 := (m.outerC [22, 41] (by decide))
  have Z6428 := (m.outerC [22, 47] (by decide))
  have Z6430 := (m.outerC [22, 50] (by decide))
  have Z6431 := (m.outerC [22, 55] (by decide))
  have Z6432 := (m.outerC [22, 59] (by decide))
  have Z6435 := (m.outerC [25, 26] (by decide))
  have Z6437 := (m.outerC [25, 31] (by decide))
  have Z6438 := (m.outerC [25, 35] (by decide))
  have Z6439 := (m.outerC [25, 37] (by decide))
  have Z6440 := (m.outerC [25, 38] (by decide))
  have Z6441 := (m.outerC [25, 41] (by decide))
  have Z6443 := (m.outerC [25, 47] (by decide))
  have Z6445 := (m.outerC [25, 50] (by decide))
  have Z6446 := (m.outerC [25, 55] (by decide))
  have Z6447 := (m.outerC [25, 59] (by decide))
  have Z6448 := (m.outerC [25, 61] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6453 := (m.outerC [26, 37] (by decide))
  have Z6454 := (m.outerC [26, 38] (by decide))
  have Z6455 := (m.outerC [26, 41] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6459 := (m.outerC [26, 50] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6462 := (m.outerC [26, 61] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6465 := (m.outerC [28, 35] (by decide))
  have Z6467 := (m.outerC [28, 38] (by decide))
  have Z6474 := (m.outerC [28, 59] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6478 := (m.outerC [31, 37] (by decide))
  have Z6479 := (m.outerC [31, 38] (by decide))
  have Z6480 := (m.outerC [31, 41] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6484 := (m.outerC [31, 50] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6489 := (m.outerC [35, 37] (by decide))
  have Z6490 := (m.outerC [35, 38] (by decide))
  have Z6491 := (m.outerC [35, 41] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6495 := (m.outerC [35, 50] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6498 := (m.outerC [35, 61] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
  have Z6503 := (m.outerC [37, 47] (by decide))
  have Z6505 := (m.outerC [37, 50] (by decide))
  have Z6506 := (m.outerC [37, 55] (by decide))
  have Z6507 := (m.outerC [37, 59] (by decide))
  have Z6508 := (m.outerC [37, 61] (by decide))
  have Z6509 := (m.outerC [37, 62] (by decide))
  have Z6512 := (m.outerC [38, 47] (by decide))
  have Z6514 := (m.outerC [38, 50] (by decide))
  have Z6515 := (m.outerC [38, 55] (by decide))
  have Z6516 := (m.outerC [38, 59] (by decide))
  have Z6517 := (m.outerC [38, 61] (by decide))
  have Z6518 := (m.outerC [38, 62] (by decide))
  have Z6520 := (m.outerC [41, 47] (by decide))
  have Z6522 := (m.outerC [41, 50] (by decide))
  have Z6523 := (m.outerC [41, 55] (by decide))
  have Z6524 := (m.outerC [41, 59] (by decide))
  have Z6525 := (m.outerC [41, 61] (by decide))
  have Z6526 := (m.outerC [41, 62] (by decide))
  have Z6535 := (m.outerC [47, 50] (by decide))
  have Z6536 := (m.outerC [47, 55] (by decide))
  have Z6537 := (m.outerC [47, 59] (by decide))
  have Z6538 := (m.outerC [47, 61] (by decide))
  have Z6539 := (m.outerC [47, 62] (by decide))
  have Z6545 := (m.outerC [50, 55] (by decide))
  have Z6546 := (m.outerC [50, 59] (by decide))
  have Z6547 := (m.outerC [50, 61] (by decide))
  have Z6548 := (m.outerC [50, 62] (by decide))
  have Z6549 := (m.outerC [55, 59] (by decide))
  have Z6550 := (m.outerC [55, 61] (by decide))
  have Z6551 := (m.outerC [55, 62] (by decide))
  have Z6552 := (m.outerC [59, 61] (by decide))
  have Z6553 := (m.outerC [59, 62] (by decide))
  have Z6554 := (m.outerC [61, 62] (by decide))
  intro h3 h5 h9 h44 h45 h52 h53 h69 h73 h81 h107 h109 h115 h117 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u107 (R u105 Z2101 105) 107)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u50 := (R u114 Z2522 114)
  have good : Claims4 f s27929 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1212,Z2049,Z3304⟩,⟨⟨(R u3 Z317 3),(R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z317 3),(R u3 Z317 3)⟩,Z1416,(R (R Z2380 u106 106) u109 109),Z3572⟩,⟨Z694,Z1552,Z2774,Z3830⟩,⟨(R u114 (R u66 Z925 66) 114),(R u3 Z1791 3),Z3100,(R (R (R (R (R (R (R (R (R (R (R (R Z6319 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,Z1234,Z2076,Z3340⟩,⟨⟨Z378,(R (R (R (R (R (R (R (R (R (R (R Z6515 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z378,Z378⟩,Z1433,Z2428,Z3652⟩,⟨Z777,Z1581,Z2821,Z3874⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z1924,Z3196,(R (R (R (R (R (R (R (R (R (R (R (R Z6336 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z179 66),(R (R (R (R (R (R (R (R (R (R (R Z6440 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z179 66),(R u66 Z179 66)⟩,Z1252,(R u107 (R u105 Z2212 105) 107),Z3420⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R (R (R (R (R (R (R (R (R (R (R Z6546 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1457,(R u114 (R u113 Z2551 113) 114),Z3703⟩,⟨Z795,Z1612,Z2888,(R (R Z5542 u106 106) u115 115)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R u101 Z1959 101),Z3263,(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z1358,Z2340,Z3496⟩,⟨Z586,Z1522,(R u114 Z2670 114),Z3771⟩,⟨Z819,Z1664,(R u114 Z2990 114),(R (R Z6192 u106 106) u115 115)⟩,⟨Z1184,Z2028,Z3281,(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1216,Z2063,Z3308⟩,⟨⟨Z334,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z334,Z334⟩,Z1420,Z2392,Z3578⟩,⟨Z709,Z1560,(R u114 Z2779 114),Z3854⟩,⟨(R u3 Z942 3),(R (R (R Z1833 u67 67) u97 97) u115 115),(R Z3104 u108 108),(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z113 3),(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z113 3),(R u3 Z113 3)⟩,Z1238,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u43 43) u45 45),Z3347⟩,⟨⟨Z399,(R (R (R (R (R (R (R (R (R (R (R (R Z6520 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z399,Z399⟩,Z1444,Z2459,Z3658⟩,⟨Z781,Z1591,(R (R Z2834 u115 115) u117 117),Z3878⟩,⟨(R Z1012 u52 52),(R u37 Z1929 37),Z3209,(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z183 66),(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z183 66),(R u66 Z183 66)⟩,Z1281,(R u44 Z2236 44),Z3432⟩,⟨⟨(R (R Z508 u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,Z1461,(R u114 (R u113 Z2557 113) 114),Z3752⟩,⟨Z806,Z1618,Z2892,(R Z5850 u115 115)⟩,⟨Z1121,(R u37 Z1980 37),Z3267,(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z287,(R (R (R (R (R (R (R (R (R (R (R Z6474 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z287,Z287⟩,Z1381,Z2344,Z3512⟩,⟨(R Z613 u108 108),Z1532,(R Z2679 u115 115),Z3787⟩,⟨Z823,Z1671,Z3008,(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1198,Z2037,Z3291,(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6408 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1220,Z2067,Z3314⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R (R (R (R (R (R (R (R (R Z6503 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1425,(R u107 Z2413 107),Z3615⟩,⟨Z724,Z1572,Z2793,Z3860⟩,⟨(R u3 Z946 3),(R Z1885 u108 108),(R (R (R Z3156 u109 109) u117 117) u121 121),(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z148 3),(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z148 3),(R u3 Z148 3)⟩,Z1242,(R u44 (R u41 Z2121 41) 44),Z3378⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R (R Z6525 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z403,Z403⟩,Z1448,(R Z2483 u108 108),Z3672⟩,⟨Z786,Z1601,(R Z2861 u52 52),(R (R Z4682 u106 106) u115 115)⟩,⟨Z1033,(R u37 Z1934 37),Z3232,(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z192 u67 67),(R Z192 u67 67)⟩,Z1307,(R u44 Z2240 44),Z3437⟩,⟨⟨(R u3 Z529 3),(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z529 3),(R u3 Z529 3)⟩,Z1494,(R u49 Z2589 49),Z3758⟩,⟨Z810,Z1647,(R u49 (R u41 Z2913 41) 49),(R (R Z6057 u106 106) u115 115)⟩,⟨Z1147,(R u37 Z1993 37),Z3272,(R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z293,(R (R (R (R (R (R (R (R (R (R (R (R Z6480 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z293,Z293⟩,Z1385,Z2349,Z3530⟩,⟨(R Z617 u108 108),Z1536,Z2750,Z3810⟩,⟨Z883,Z1676,(R u107 Z3035 107),(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1202,Z2041,Z3296,(R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6414 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,Z1230,Z2071,Z3333⟩,⟨⟨Z374,(R (R (R (R (R (R (R (R (R (R (R Z6508 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z374,Z374⟩,Z1429,Z2418,Z3619⟩,⟨Z773,Z1577,Z2804,Z3864⟩,⟨(R u3 Z956 3),(R Z1889 u108 108),Z3180,(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z158,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z158,Z158⟩,Z1246,(R u107 (R u105 Z2208 105) 107),Z3394⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z471,Z471⟩,Z1453,(R u49 Z2496 49),Z3684⟩,⟨Z791,Z1605,(R Z2865 u52 52),(R (R Z5082 u106 106) u115 115)⟩,⟨Z1039,(R u101 Z1953 101),Z3258,(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z263,(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z263,Z263⟩,Z1330,(R u44 (R Z2244 u43 43) 44),Z3458⟩,⟨(R u107 Z557 107),Z1510,(R u114 Z2666 114),Z3762⟩,⟨Z814,Z1651,Z2962,(R (R Z6179 u106 106) u115 115)⟩,⟨Z1180,(R u101 Z2006 101),Z3277,(R (R (R (R (R (R (R (R (R (R (R Z6374 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z306 3),(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z306 3),(R u3 Z306 3)⟩,Z1412,Z2375,Z3542⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1546,(R (R Z2759 u50 50) u53 53),Z3826⟩,⟨Z920,(R u66 Z1770 66),(R Z3074 u52 52),(R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1208,Z2045,Z3300,(R (R (R (R (R (R (R (R (R (R (R Z6392 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1213,Z2050,Z3305⟩,⟨⟨(R u3 Z318 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6491 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u3 Z318 3),(R u3 Z318 3)⟩,Z1417,Z2382,Z3574⟩,⟨Z695,Z1557,Z2776,Z3831⟩,⟨(R u114 (R u66 Z928 66) 114),(R u3 Z1794 3),(R Z3101 u108 108),(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,Z1235,Z2081,Z3341⟩,⟨⟨Z379,(R (R (R (R (R (R (R (R (R (R (R Z6516 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z379,Z379⟩,Z1440,(R Z2432 u109 109),Z3653⟩,⟨Z778,Z1582,Z2822,Z3875⟩,⟨Z989,(R u37 Z1926 37),Z3198,(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z180 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6441 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u66 Z180 66),(R u66 Z180 66)⟩,Z1254,(R (R u107 Z2221 107) u108 108),Z3422⟩,⟨⟨(R u66 Z496 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6547 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u66 Z496 66),(R u66 Z496 66)⟩,Z1458,(R u114 (R u113 Z2552 113) 114),Z3704⟩,⟨Z796,Z1615,Z2889,(R (R Z5662 u106 106) u115 115)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z1976,Z3264,(R (R (R (R (R (R (R (R (R (R (R (R Z6360 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z284 66),(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z284 66),(R u66 Z284 66)⟩,Z1359,Z2341,Z3508⟩,⟨Z594,Z1523,Z2671,Z3773⟩,⟨Z820,Z1667,(R (R Z2995 u106 106) u121 121),(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1187,Z2030,Z3282,(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1217,Z2064,Z3309⟩,⟨⟨Z335,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z335,Z335⟩,Z1421,Z2402,Z3591⟩,⟨Z711,Z1562,Z2780,Z3856⟩,⟨Z943,Z1837,Z3105,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R (R (R (R (R (R (R Z6424 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z141,Z141⟩,Z1239,(R u44 (R u41 Z2118 41) 44),Z3349⟩,⟨⟨Z400,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6522 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),Z400,Z400⟩,Z1445,Z2471,Z3660⟩,⟨Z782,Z1592,(R (R Z2836 u115 115) u117 117),Z3879⟩,⟨(R Z1013 u52 52),(R u37 Z1930 37),Z3210,(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z184,(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z184,Z184⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u44 Z2237 44),Z3433⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z512,Z512⟩,Z1482,(R u114 Z2574 114),Z3753⟩,⟨Z807,Z1625,(R u49 (R u41 Z2901 41) 49),(R (R Z5858 u106 106) u115 115)⟩,⟨Z1142,(R u37 Z1981 37),Z3268,(R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z290 66),(R u66 Z290 66)⟩,Z1382,Z2346,Z3514⟩,⟨(R Z614 u108 108),Z1533,Z2734,Z3789⟩,⟨Z824,Z1672,Z3017,(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1199,Z2038,Z3292,(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R (R (R (R (R (R (R (R (R (R (R Z6409 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z87 66),(R u66 Z87 66)⟩,Z1221,Z2068,Z3315⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R (R (R (R (R (R (R (R (R (R Z6505 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1426,(R u107 Z2414 107),Z3616⟩,⟨Z740,Z1573,Z2794,Z3861⟩,⟨(R u3 Z953 3),Z1886,Z3158,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z149 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6430 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u3 Z149 3),(R u3 Z149 3)⟩,Z1243,(R u41 Z2126 41),Z3380⟩,⟨⟨Z404,(R (R (R (R (R (R (R (R (R (R (R (R Z6526 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z404,Z404⟩,Z1449,(R Z2484 u108 108),Z3679⟩,⟨Z787,Z1602,(R Z2862 u52 52),(R Z4767 u115 115)⟩,⟨Z1036,Z1950,Z3233,(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z247,(R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z247,Z247⟩,Z1318,(R u44 Z2241 44),Z3452⟩,⟨(R (R Z535 u9 9) u43 43),Z1498,(R u49 Z2591 49),Z3759⟩,⟨Z811,Z1648,Z2946,(R (R Z6102 u106 106) u115 115)⟩,⟨Z1148,Z2002,Z3273,(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1409,Z2369,Z3536⟩,⟨Z618,Z1537,Z2754,Z3816⟩,⟨Z894,Z1731,(R u107 Z3044 107),(R (R (R (R (R (R (R (R (R (R (R Z6310 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1203,Z2042,Z3297,(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,Z1231,Z2072,Z3335⟩,⟨⟨Z375,(R (R (R (R (R (R (R (R (R (R (R Z6509 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z375,Z375⟩,Z1430,(R u107 Z2425 107),Z3620⟩,⟨Z774,Z1578,Z2805,Z3866⟩,⟨Z967,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),Z3181,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z160,(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z160,Z160⟩,Z1247,(R u107 (R u105 Z2209 105) 107),Z3395⟩,⟨⟨Z472,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z472,Z472⟩,Z1454,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u53 53),Z3686⟩,⟨Z792,Z1606,(R Z2866 u52 52),(R (R Z5253 u106 106) u115 115)⟩,⟨Z1040,(R u101 Z1954 101),Z3259,(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z267,(R (R (R (R (R (R (R (R (R (R (R (R Z6459 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z267,Z267⟩,Z1333,(R u44 (R Z2246 u43 43) 44),Z3460⟩,⟨Z565,Z1511,(R u114 Z2667 114),Z3763⟩,⟨Z815,Z1656,Z2965,(R (R Z6189 u106 106) u115 115)⟩,⟨Z1181,(R u101 Z2007 101),Z3278,(R (R (R (R (R (R (R (R (R (R (R (R Z6375 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z307 3),(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z307 3),(R u3 Z307 3)⟩,Z1413,(R (R Z2376 u106 106) u109 109),Z3553⟩,⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z1547,(R u114 Z2771 114),Z3827⟩,⟨(R u66 Z921 66),(R u114 (R u66 Z1773 66) 114),Z3085,(R (R (R (R (R (R (R (R (R (R (R Z6314 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1209,Z2046,Z3301,(R (R (R (R (R (R (R (R (R (R (R (R Z6393 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1214,Z2061,Z3306⟩,⟨⟨(R u3 Z319 3),(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z319 3),(R u3 Z319 3)⟩,Z1418,Z2390,Z3575⟩,⟨Z697,Z1558,(R u114 Z2777 114),Z3832⟩,⟨(R u114 (R u66 Z929 66) 114),(R u3 Z1803 3),(R Z3102 u108 108),(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,Z1236,Z2082,Z3343⟩,⟨⟨Z387,(R (R (R (R (R (R (R (R (R (R (R Z6517 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z387,Z387⟩,Z1442,Z2435,Z3654⟩,⟨Z779,Z1584,Z2823,Z3876⟩,⟨Z1010,(R u37 Z1927 37),Z3200,(R (R (R (R (R (R (R (R (R (R (R (R Z6340 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z181 66),(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z181 66),(R u66 Z181 66)⟩,Z1255,(R u44 Z2234 44),Z3424⟩,⟨⟨(R u66 Z499 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6548 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u66 Z499 66),(R u66 Z499 66)⟩,Z1459,(R u114 (R u113 Z2553 113) 114),Z3706⟩,⟨Z797,Z1616,Z2890,(R Z5755 u106 106)⟩,⟨Z1095,Z1977,Z3265,(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z285 66),(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z285 66),(R u66 Z285 66)⟩,Z1360,Z2342,Z3509⟩,⟨Z597,Z1530,Z2672,Z3774⟩,⟨Z821,Z1668,Z2999,(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1191,Z2035,Z3283,(R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1218,Z2065,Z3310⟩,⟨⟨Z336,(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z336,Z336⟩,Z1422,(R (R Z2405 u43 43) u45 45),Z3613⟩,⟨Z722,Z1565,Z2787,Z3858⟩,⟨(R u3 Z944 3),(R Z1860 u52 52),(R (R Z3131 u45 45) u53 53),(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z146 3),(R (R (R (R (R (R (R (R (R (R (R Z6425 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z146 3),(R u3 Z146 3)⟩,Z1240,(R u44 (R u41 Z2119 41) 44),Z3357⟩,⟨⟨Z401,(R (R (R (R (R (R (R (R (R (R (R (R Z6523 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z401,Z401⟩,Z1446,Z2477,Z3663⟩,⟨Z783,Z1599,(R (R Z2839 u115 115) u117 117),Z3880⟩,⟨(R Z1014 u52 52),(R u37 Z1931 37),Z3211,(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z185,(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z185,Z185⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u44 Z2238 44),Z3434⟩,⟨⟨(R u3 Z517 3),(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z517 3),(R u3 Z517 3)⟩,Z1485,(R u49 Z2586 49),Z3755⟩,⟨Z808,Z1644,(R u49 (R u41 Z2907 41) 49),(R (R Z5936 u106 106) u115 115)⟩,⟨Z1144,(R u37 Z1991 37),Z3269,(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z291 66),(R u66 Z291 66)⟩,Z1383,Z2347,Z3515⟩,⟨(R Z615 u108 108),Z1534,Z2748,Z3791⟩,⟨Z827,Z1673,(R Z3022 u43 43),(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1200,Z2039,Z3293,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6410 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,Z1228,Z2069,Z3316⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1427,(R u107 Z2415 107),Z3617⟩,⟨Z749,Z1575,Z2795,Z3862⟩,⟨Z954,(R Z1887 u108 108),Z3178,(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z150 3),(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z150 3),(R u3 Z150 3)⟩,Z1244,(R u41 Z2127 41),Z3392⟩,⟨⟨Z405,(R (R (R (R (R (R (R (R (R (R (R (R Z6535 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z405,Z405⟩,Z1451,(R Z2486 u108 108),Z3680⟩,⟨Z788,Z1603,(R Z2863 u52 52),(R Z4884 u115 115)⟩,⟨Z1037,(R u101 Z1951 101),Z3234,(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z261,(R (R (R (R (R (R (R (R (R (R (R Z6454 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z261,Z261⟩,Z1322,(R u44 Z2242 44),Z3455⟩,⟨(R u107 Z545 107),Z1499,(R Z2600 u52 52),Z3760⟩,⟨Z812,Z1649,Z2958,(R (R Z6138 u106 106) u115 115)⟩,⟨Z1173,(R u101 Z2004 101),Z3274,(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R (R Z6484 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z300,Z300⟩,Z1410,Z2370,Z3539⟩,⟨Z621,Z1538,(R (R Z2756 u50 50) u53 53),Z3817⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z1742,(R (R Z3047 u115 115) u121 121),(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1206,Z2043,Z3298,(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,Z1232,Z2073,Z3337⟩,⟨⟨Z376,(R (R (R (R (R (R (R (R (R (R (R Z6512 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z376,Z376⟩,Z1431,(R u107 Z2426 107),Z3637⟩,⟨Z775,Z1579,Z2806,Z3867⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u101 Z1908 101),Z3182,(R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R Z167 u2 2),(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z167 u2 2),(R Z167 u2 2)⟩,Z1248,(R u107 (R u105 Z2210 105) 107),Z3397⟩,⟨⟨Z475,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z475,Z475⟩,Z1455,(R u114 (R u113 Z2549 113) 114),Z3697⟩,⟨Z793,Z1607,Z2886,(R Z5398 u115 115)⟩,⟨Z1041,(R u101 Z1955 101),Z3260,(R (R (R (R (R (R (R (R (R (R (R Z6355 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,Z1355,(R u44 (R Z2247 u43 43) 44),Z3489⟩,⟨Z571,Z1519,(R u114 Z2668 114),Z3764⟩,⟨Z816,Z1659,(R u114 Z2983 114),(R (R Z6190 u106 106) u115 115)⟩,⟨Z1182,(R u101 Z2016 101),Z3279,(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z308,Z308⟩,Z1414,(R (R Z2377 u106 106) u109 109),Z3564⟩,⟨Z671,Z1550,(R u114 Z2772 114),Z3828⟩,⟨(R u114 Z922 114),(R u114 (R u66 Z1776 66) 114),Z3096,(R (R (R (R (R (R (R (R (R (R (R (R Z6315 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩,⟨Z1210,Z2047,Z3302,(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1215,Z2062,Z3307⟩,⟨⟨Z320,(R (R (R (R (R (R (R (R (R (R (R (R Z6495 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z320,Z320⟩,Z1419,Z2391,Z3577⟩,⟨Z707,Z1559,(R u114 Z2778 114),Z3852⟩,⟨Z936,(R u107 Z1815 107),(R Z3103 u108 108),(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,Z1237,(R u41 Z2088 41),Z3345⟩,⟨⟨Z396,(R (R (R (R (R (R (R (R (R (R (R Z6518 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z396,Z396⟩,Z1443,Z2445,Z3656⟩,⟨Z780,Z1585,Z2833,Z3877⟩,⟨(R Z1011 u52 52),(R u37 Z1928 37),Z3206,(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z182 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6445 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u66 Z182 66),(R u66 Z182 66)⟩,(R (R Z1280 u9 9) u17 17),(R u44 Z2235 44),Z3430⟩,⟨⟨(R u66 Z502 66),(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z502 66),(R u66 Z502 66)⟩,Z1460,(R u114 (R u113 Z2556 113) 114),Z3725⟩,⟨Z804,Z1617,Z2891,(R (R Z5767 u106 106) u115 115)⟩,⟨Z1113,(R u37 Z1978 37),Z3266,(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R (R (R (R (R (R (R (R (R (R Z6467 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z286 66),(R u66 Z286 66)⟩,Z1372,Z2343,Z3510⟩,⟨Z603,Z1531,Z2674,Z3784⟩,⟨Z822,Z1669,Z3004,(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1193,Z2036,Z3284,(R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1219,Z2066,Z3312⟩,⟨⟨Z346,(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z346,Z346⟩,Z1424,(R (R Z2408 u43 43) u45 45),Z3614⟩,⟨Z723,Z1568,Z2792,Z3859⟩,⟨Z945,(R Z1884 u108 108),Z3135,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z147 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6426 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u3 Z147 3),(R u3 Z147 3)⟩,Z1241,(R u44 (R u41 Z2120 41) 44),Z3372⟩,⟨⟨Z402,(R (R (R (R (R (R (R (R (R (R (R (R Z6524 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z402,Z402⟩,Z1447,(R Z2482 u108 108),Z3665⟩,⟨Z785,Z1600,Z2840,Z3881⟩,⟨(R Z1015 u52 52),(R u37 Z1933 37),Z3221,(R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z187,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z187,Z187⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u44 Z2239 44),Z3436⟩,⟨⟨(R u3 Z520 3),(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z520 3),(R u3 Z520 3)⟩,Z1489,(R u49 Z2587 49),Z3756⟩,⟨Z809,Z1646,(R u49 (R u41 Z2910 41) 49),(R (R Z6002 u106 106) u115 115)⟩,⟨Z1146,(R u37 Z1992 37),Z3271,(R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R (R (R (R (R (R (R (R (R (R Z6479 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z292 66),(R u66 Z292 66)⟩,Z1384,Z2348,Z3528⟩,⟨(R Z616 u108 108),Z1535,Z2749,Z3792⟩,⟨Z828,Z1674,(R u107 Z3031 107),(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1201,Z2040,Z3295,(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,Z1229,Z2070,Z3331⟩,⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R Z6507 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z353,Z353⟩,Z1428,Z2416,Z3618⟩,⟨Z772,Z1576,Z2797,Z3863⟩,⟨(R u3 Z955 3),(R Z1888 u108 108),Z3179,(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z151 3),(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z151 3),(R u3 Z151 3)⟩,Z1245,(R u107 (R u105 Z2207 105) 107),Z3393⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,Z1452,(R Z2487 u108 108),Z3683⟩,⟨Z789,Z1604,Z2864,(R (R Z4892 u106 106) u115 115)⟩,⟨Z1038,(R u101 Z1952 101),Z3236,(R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z262,(R (R (R (R (R (R (R (R (R (R (R (R Z6455 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z262,Z262⟩,Z1329,(R u44 Z2243 44),Z3456⟩,⟨(R u107 Z548 107),Z1500,(R u114 Z2665 114),Z3761⟩,⟨Z813,Z1650,Z2959,(R Z6140 u106 106)⟩,⟨Z1179,(R u101 Z2005 101),Z3275,(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z305 3),(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z305 3),(R u3 Z305 3)⟩,Z1411,Z2371,Z3540⟩,⟨Z647,Z1539,(R (R Z2757 u50 50) u53 53),Z3823⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z1756 u2 2) u33 33) u50 50),Z3052,(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1207,Z2044,Z3299,(R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,Z1233,Z2074,Z3339⟩,⟨⟨Z377,(R (R (R (R (R (R (R (R (R (R (R (R Z6514 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z377,Z377⟩,Z1432,(R u107 Z2427 107),Z3639⟩,⟨Z776,Z1580,Z2807,Z3868⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z3184,(R (R (R (R (R (R (R (R (R (R (R Z6335 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z178 66),(R (R (R (R (R (R (R (R (R (R (R Z6439 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z178 66),(R u66 Z178 66)⟩,Z1249,(R u107 (R u105 Z2211 105) 107),Z3399⟩,⟨⟨Z478,(R (R (R (R (R (R (R (R (R (R (R (R Z6545 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z478,Z478⟩,Z1456,(R u114 (R u113 Z2550 113) 114),Z3701⟩,⟨Z794,Z1608,Z2887,(R (R Z5406 u106 106) u115 115)⟩,⟨Z1070,(R u101 Z1958 101),Z3262,(R (R (R (R (R (R (R (R (R (R (R (R Z6356 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1357,Z2329,Z3495⟩,⟨(R u44 Z575 44),Z1520,(R u114 Z2669 114),Z3765⟩,⟨Z818,Z1660,(R u114 Z2987 114),(R (R Z6191 u106 106) u115 115)⟩,⟨Z1183,(R u101 Z2019 101),Z3280,(R (R (R (R (R (R (R (R (R (R (R (R Z6379 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨Z310,(R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z310,Z310⟩,Z1415,(R (R Z2378 u106 106) u109 109),Z3566⟩,⟨Z693,Z1551,(R u114 Z2773 114),Z3829⟩,⟨(R u114 Z924 114),Z1784,(R Z3099 u108 108),(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1211,Z2048,Z3303,(R (R (R (R (R (R (R (R (R (R (R (R Z6397 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27929 ok27929)
