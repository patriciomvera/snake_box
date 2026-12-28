import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30252 : Store4 := (node (node (node (node (node (node (lf 17925) (lf 32241667076) (lf 17925) (lf 17925)) (lf 8316454742348964) (lf 106189) (lf 9024343482937528)) (node (node (lf 10615537167) (lf 17062862799896) (lf 10615537167) (lf 10615537167)) (lf 21035958691362) (lf 126663) (lf 34557248193)) (node (node (lf 37864619035) (lf 14179586563106) (lf 37864619035) (lf 37864619035)) (lf 33468803753) (lf 17622443339936) (lf 216367)) (node (node (lf 30249665181) (lf 17070110579746) (lf 30249665181) (lf 30249665181)) (lf 17062194735) (lf 15195754031) (lf 218465))) (node (node (node (lf 77455) (lf 23365960708) (lf 77455) (lf 77455)) (lf 6697148857535630) (lf 40519) (lf 6886012574028586046)) (node (node (lf 23798817417) (lf 11566088995870) (lf 23798817417) (lf 23798817417)) (lf 8597930794895508) (lf 65385161) (lf 211867)) (node (node (lf 29704403597) (lf 16516862994466) (lf 29704403597) (lf 29704403597)) (lf 33738815155) (lf 31248999) (lf 220471)) (node (node (lf 10277415978813986) (lf 33855425570) (lf 10277415978813986) (lf 10277415978813986)) (lf 98881) (lf 33874481) (lf 211313))) (node (node (node (lf 9293627406684676) (lf 11564209947664) (lf 9293627406684676) (lf 9293627406684676)) (lf 8737020433) (lf 29661769) (lf 17347441217)) (node (node (lf 11422411269) (lf 12392068042786) (lf 11422411269) (lf 11422411269)) (lf 7664855577) (lf 34016180941) (lf 214297)) (node (node (lf 8732818973) (lf 24986547234) (lf 8732818973) (lf 8732818973)) (lf 16794286621) (lf 16267907625) (lf 204103)) (node (lf 14107828777) (lf 34544644785) (lf 25580319861300) (lf 199555))) (node (node (node (lf 10342375949) (lf 10740648392728) (lf 10342375949) (lf 10342375949)) (lf 32392961681) (lf 30716501) (lf 34560932545)) (node (node (lf 78361) (lf 13217241782306) (lf 78361) (lf 78361)) (lf 16257413657) (lf 34284617423) (lf 213289)) (node (node (lf 13036175897) (lf 15420031537186) (lf 13036175897) (lf 13036175897)) (lf 34007775901) (lf 15195216429) (lf 205139)) (node (lf 20486200251938) (lf 43781758023) (lf 34156441270) (lf 17475986537476)))) (node (node (node (node (lf 9703941) (lf 8948808670534684) (lf 9703941) (lf 9703941)) (lf 8316454742345868) (lf 47693) (lf 50766870074)) (node (node (lf 54338191) (lf 11840699515932) (lf 54338191) (lf 54338191)) (lf 92725) (lf 13042494025) (lf 201987)) (node (node (lf 5118202441940609036) (lf 16516057685026) (lf 5118202441940609036) (lf 5118202441940609036)) (lf 33470902937) (lf 121577) (lf 202035)) (node (node (lf 30249665169) (lf 26781730) (lf 30249665169) (lf 30249665169)) (lf 25954186927) (lf 17074802223) (lf 202083))) (node (node (node (lf 102055) (lf 27400356868) (lf 102055) (lf 102055)) (lf 6589012521) (lf 29138447) (lf 34560929519)) (node (node (lf 12116140825736) (lf 13765120640030) (lf 12116140825736) (lf 12116140825736)) (lf 5588619561984085014) (lf 33477202585) (lf 208141)) (node (node (lf 7753502637241484) (lf 13768341875746) (lf 7753502637241484) (lf 7753502637241484)) (lf 96829) (lf 31247911) (lf 219451)) (node (node (lf 47534757) (lf 17486992433186) (lf 47534757) (lf 47534757)) (lf 5769115597764849696) (lf 34557255345) (lf 218023))) (node (node (node (lf 52765321) (lf 12526286291984) (lf 52765321) (lf 52765321)) (lf 15179469329) (lf 29661713) (lf 17346916977)) (node (node (lf 47265941) (lf 13766462820386) (lf 47265941) (lf 47265941)) (lf 16257413687) (lf 30122809500) (lf 197915)) (node (node (lf 13027786265) (lf 14044563013666) (lf 13027786265) (lf 13027786265)) (lf 16793229853) (lf 63296201) (lf 216393)) (node (lf 5335924987307509768) (lf 9020487664496800) (lf 65399477) (lf 213919))) (node (node (node (lf 10346568197) (lf 11977602122776) (lf 10346568197) (lf 10346568197)) (lf 25950509713) (lf 24422933) (lf 34560926433)) (node (node (lf 5047131659991002120) (lf 23107491874) (lf 5047131659991002120) (lf 5047131659991002120)) (lf 24878344857) (lf 58564255) (lf 220457)) (node (node (lf 25946308253) (lf 17344184225826) (lf 25946308253) (lf 25946308253)) (lf 34006719133) (lf 66446061) (lf 217429)) (node (lf 48848043) (lf 106183) (lf 6777925770117427256) (lf 23380646916)))) (node (node (node (node (lf 9710085) (lf 30091558996) (lf 9710085) (lf 9710085)) (lf 5444222897855679502) (lf 28613133) (lf 6849983639570135100)) (node (node (lf 45956751) (lf 13764852204572) (lf 45956751) (lf 45956751)) (lf 5552520258781471780) (lf 11967697433) (lf 214277)) (node (node (lf 5119330266396239884) (lf 12531118139426) (lf 5119330266396239884) (lf 5119330266396239884)) (lf 8202774059) (lf 125677) (lf 212277)) (node (node (lf 20003) (lf 34124376098) (lf 20003) (lf 20003)) (lf 34276212407) (lf 34288819887) (lf 214375))) (node (node (node (lf 5507387909) (lf 26756100) (lf 5507387909) (lf 5507387909)) (lf 8737021481) (lf 16385086164110) (lf 9024755801373886)) (node (node (lf 7121154581) (lf 15414394373150) (lf 7121154581) (lf 7121154581)) (lf 6697699689188502) (lf 16802691669) (lf 213265)) (node (node (lf 12759350807) (lf 15417615608866) (lf 12759350807) (lf 12759350807)) (lf 16793237045) (lf 16270021223) (lf 213313)) (node (lf 13836767783) (lf 25954185905) (lf 17624595028144) (lf 203659))) (node (node (node (lf 22722978441) (lf 14175560025104) (lf 22722978441) (lf 22722978441)) (lf 25950510765) (lf 29671953) (lf 17346904641)) (node (node (lf 41759383) (lf 15415736553506) (lf 41759383) (lf 41759383)) (lf 8739121705) (lf 13044063775) (lf 217373)) (node (node (lf 4436800017) (lf 25796575266) (lf 4436800017) (lf 4436800017)) (lf 25416264365) (lf 61182633) (lf 200011)) (node (lf 6486041818646664) (lf 11428729413) (lf 17077431911) (lf 221567))) (node (node (node (lf 27555865229) (lf 13214557422616) (lf 27555865229) (lf 27555865229)) (lf 32397157033) (lf 6128983214411515924) (lf 34560406241)) (node (node (lf 6484940155332744) (lf 17065547159586) (lf 6484940155332744) (lf 6484940155332744)) (lf 33470902967) (lf 33866333) (lf 211245)) (node (node (lf 25946308241) (lf 27407194146) (lf 25946308241) (lf 25946308241)) (lf 17062723131) (lf 34020383405) (lf 203103)) (node (lf 14642600461) (lf 15971962424516) (lf 34559356601) (lf 25796575236)))) (node (node (node (node (lf 73353) (lf 20946892804) (lf 73353) (lf 73353)) (lf 32128197295) (lf 58038925) (lf 8918858818762940)) (node (node (lf 74257) (lf 15414125937692) (lf 74257) (lf 74257)) (lf 25414690453) (lf 16263713305) (lf 218373)) (node (node (lf 29703353997) (lf 14180391872546) (lf 29703353997) (lf 29703353997)) (lf 5658706694147429402) (lf 125605) (lf 210231)) (node (node (lf 7125357093) (lf 17347405463586) (lf 7125357093) (lf 7125357093)) (lf 25683648159) (lf 34154340014) (lf 202089))) (node (node (node (lf 9808646661) (lf 34124350468) (lf 9808646661) (lf 9808646661)) (lf 15183667759) (lf 29672015) (lf 17347443297)) (node (node (lf 11422413333) (lf 17338547061790) (lf 11422413333) (lf 11422413333)) (lf 8668436843023510) (lf 16801638989) (lf 202007)) (node (node (lf 7824008820894862) (lf 17341768297506) (lf 7824008820894862) (lf 7824008820894862)) (lf 8740170269) (lf 16267922985) (lf 220481)) (node (lf 48059047) (lf 34544646841) (lf 16808995413) (lf 215971))) (node (node (node (lf 3896777221) (lf 16512031147024) (lf 3896777221) (lf 3896777221)) (lf 23802499729) (lf 11829658508630032) (lf 17343758913)) (node (node (lf 48053911) (lf 17339889242146) (lf 48053911) (lf 48053911)) (lf 16255314473) (lf 24068753234974) (lf 208161)) (node (node (lf 13027785233) (lf 17480549957666) (lf 13027785233) (lf 13027785233)) (lf 25953659549) (lf 33481396905) (lf 198993)) (node (lf 8175442375036040) (lf 53842629) (lf 66974455) (lf 17063399667716))) (node (node (node (lf 27425585293) (lf 20423132184) (lf 27425585293) (lf 27425585293)) (lf 8457467243092136) (lf 111255) (lf 34560393921)) (node (node (lf 7612490269928584) (lf 12530312829986) (lf 7612490269928584) (lf 7612490269928584)) (lf 25952610985) (lf 17622443342040) (lf 219437)) (node (node (lf 25946307225) (lf 17482160576546) (lf 25946307225) (lf 25946307225)) (lf 8740691487) (lf 62233261) (lf 211297)) (node (lf 5408122769615898636) (lf 15971962424456) (lf 9024343486091480) (lf 27675630596))))) (node (node (node (node (node (lf 67650564) (lf 33317506052) (lf 67650564) (lf 67650564)) (lf 8315629705185420) (lf 105676) (lf 9024343214502072)) (node (node (lf 18564735574031) (lf 17337741755416) (lf 18564735574031) (lf 18564735574031)) (lf 25146780339) (lf 126615) (lf 9059872261914816)) (node (node (lf 25140476571) (lf 23375928354) (lf 25140476571) (lf 25140476571)) (lf 33468803737) (lf 17622442815648) (lf 219439)) (node (node (lf 25946305169) (lf 17344989535266) (lf 25946305169) (lf 25946305169)) (lf 17062194719) (lf 17075330607) (lf 220075))) (node (node (node (lf 85647) (lf 24441799684) (lf 85647) (lf 85647)) (lf 8385998717799566) (lf 48719) (lf 6886012574028577854)) (node (node (lf 11014615144584) (lf 11978407429150) (lf 11014615144584) (lf 11014615144584)) (lf 8470160919) (lf 56988313) (lf 198921)) (node (node (lf 29703350925) (lf 17066620905506) (lf 29703350925) (lf 29703350925)) (lf 25684694683) (lf 27577895) (lf 210235)) (node (node (lf 10277415978025988) (lf 34124385314) (lf 10277415978025988) (lf 10277415978025988)) (lf 17331157553) (lf 6633810031209926704) (lf 213361))) (node (node (node (lf 9293627408785417) (lf 11839088903184) (lf 9293627408785417) (lf 9293627408785417)) (lf 15183667757) (lf 20222481) (lf 17347437153)) (node (node (lf 24334643861) (lf 12529507520546) (lf 24334643861) (lf 24334643861)) (lf 16255315509) (lf 30257027741) (lf 217369)) (node (node (lf 13027786269) (lf 15418152481826) (lf 13027786269) (lf 13027786269)) (lf 8201198109) (lf 12674635349150792) (lf 206151)) (node (lf 5334235587691431944) (lf 34544644769) (lf 25580319057972) (lf 201607))) (node (node (node (lf 10346570253) (lf 10878087347224) (lf 10346570253) (lf 10346570253)) (lf 25950509737) (lf 23374357) (lf 34560930545)) (node (node (lf 5046004109876406280) (lf 13766999693346) (lf 5046004109876406280) (lf 5046004109876406280)) (lf 16255308313) (lf 30257553055) (lf 214313)) (node (node (lf 13036175889) (lf 26870321186) (lf 13036175889) (lf 13036175889)) (lf 25414687389) (lf 16805829165) (lf 206163)) (node (lf 20486200776226) (lf 54366919) (lf 127609) (lf 22575337476)))) (node (node (node (node (lf 18092549) (lf 14179592870958) (lf 18092549) (lf 18092549)) (lf 5442533085787212814) (lf 55885) (lf 34291971771)) (node (node (lf 23529857679) (lf 11978138993692) (lf 23529857679) (lf 23529857679)) (lf 15719492147) (lf 16265818709) (lf 204035)) (node (node (lf 5119328341847451660) (lf 17065815596066) (lf 5119328341847451660) (lf 5119328341847451660)) (lf 33468797593) (lf 125673) (lf 205107)) (node (node (lf 7894515137984664) (lf 32241657890) (lf 7894515137984664) (lf 7894515137984664)) (lf 25954186911) (lf 14925209135) (lf 204131))) (node (node (node (lf 13628775931016) (lf 27669316612) (lf 13628775931016) (lf 13628775931016)) (lf 8737021485) (lf 62758599) (lf 34560925407)) (node (node (lf 12116140824712) (lf 14039999595550) (lf 12116140824712) (lf 12116140824712)) (lf 33200369331) (lf 17072551989400) (lf 203023)) (node (node (lf 7753502637238412) (lf 14043220831266) (lf 7753502637238412) (lf 7753502637238412)) (lf 8740173357) (lf 27037223) (lf 208189)) (node (node (lf 47536805) (lf 17350626701346) (lf 47536805) (lf 47536805)) (lf 5769115597764845600) (lf 34557254321) (lf 221553))) (node (node (node (lf 44380809) (lf 13213483680784) (lf 44380809) (lf 44380809)) (lf 15183667729) (lf 29672009) (lf 17346916961)) (node (node (lf 77335) (lf 14041341775906) (lf 77335) (lf 77335)) (lf 7664849433) (lf 33880905884) (lf 203035)) (node (node (lf 8732818961) (lf 14182002491426) (lf 8732818961) (lf 8732818961)) (lf 5696917197384345644) (lf 63296169) (lf 218441)) (node (lf 5335924988247821320) (lf 9020487664492704) (lf 66448053) (lf 210303))) (node (node (node (lf 10346576397) (lf 12389920556056) (lf 10346576397) (lf 10346576397)) (lf 32397157037) (lf 30714437) (lf 34560926401)) (node (node (lf 5047131659991001096) (lf 15416273426466) (lf 5047131659991001096) (lf 5047131659991001096)) (lf 33468804789) (lf 66961055) (lf 203051)) (node (node (lf 30241275549) (lf 17481623703586) (lf 30241275549) (lf 30241275549)) (lf 97855) (lf 63298253) (lf 218453)) (node (lf 88621) (lf 102985) (lf 6777679273082794040) (lf 24185956356)))) (node (node (node (node (lf 18098693) (lf 32241667156) (lf 18098693) (lf 18098693)) (lf 5444222897720151054) (lf 58038981) (lf 6849983638762731580)) (node (node (lf 54345359) (lf 14039731160092) (lf 54345359) (lf 54345359)) (lf 5552520258781471764) (lf 16263719449) (lf 215971)) (node (node (lf 29704403611) (lf 13218315528226) (lf 29704403611) (lf 29704403611)) (lf 16524801587) (lf 121541) (lf 214325)) (node (node (lf 22051) (lf 30091558946) (lf 22051) (lf 22051)) (lf 25954180767) (lf 32409231023) (lf 216423))) (node (node (node (lf 9802355205) (lf 32241632260) (lf 9802355205) (lf 9802355205)) (lf 6589010449) (lf 25468489) (lf 131713)) (node (node (lf 11416121877) (lf 21233157150) (lf 11416121877) (lf 11416121877)) (lf 8668436978558118) (lf 13043542557) (lf 215313)) (node (node (lf 8463857175) (lf 24454392866) (lf 8463857175) (lf 8463857175)) (lf 8202770973) (lf 15194181193) (lf 215361)) (node (lf 13838864935) (lf 34544647865) (lf 17624595026096) (lf 211321))) (node (node (node (lf 27022140041) (lf 19349390352) (lf 27022140041) (lf 27022140041)) (lf 23802501777) (lf 11829658508630088) (lf 17345864289)) (node (node (lf 48050839) (lf 22575337506) (lf 48050839) (lf 48050839)) (lf 8739121689) (lf 17071128095) (lf 218397)) (node (node (lf 8732817945) (lf 16518473613346) (lf 8732817945) (lf 8732817945)) (lf 34006726325) (lf 33483510473) (lf 203083)) (node (lf 8175442375036068) (lf 10353936901) (lf 17077431863) (lf 19354099716))) (node (node (node (lf 27560059533) (lf 13764315333656) (lf 27560059533) (lf 27560059533)) (lf 32392958609) (lf 114393) (lf 34560406209)) (node (node (lf 7610840062175368) (lf 17340426115106) (lf 7610840062175368) (lf 7610840062175368)) (lf 24878338713) (lf 6345578553394901024) (lf 212269)) (node (node (lf 30241275537) (lf 16520084232226) (lf 30241275537) (lf 30241275537)) (lf 8740695599) (lf 32408705709) (lf 206175)) (node (lf 14645746189) (lf 14870436743304) (lf 33485083321) (lf 26870321156)))) (node (node (node (node (lf 77449) (lf 21215329284) (lf 77449) (lf 77449)) (lf 32124526223) (lf 62233229) (lf 9024618093459644)) (node (node (lf 4901607445747996680) (lf 20964721692) (lf 4901607445747996680) (lf 4901607445747996680)) (lf 8597930794902692) (lf 59093705) (lf 220075)) (node (node (lf 21650287245) (lf 24181237794) (lf 21650287245) (lf 21650287245)) (lf 5660817894048293914) (lf 101029) (lf 214327)) (node (node (lf 6050564613) (lf 17484844941346) (lf 6050564613) (lf 6050564613)) (lf 34275684015) (lf 34154060974) (lf 199021))) (node (node (node (lf 5509489161) (lf 10464696741904) (lf 5509489161) (lf 5509489161)) (lf 8737020457) (lf 25468433) (lf 17347443265)) (node (node (lf 7121152517) (lf 17475986539550) (lf 7121152517) (lf 7121152517)) (lf 94777) (lf 12504570397) (lf 206103)) (node (node (lf 7824008685366414) (lf 17479207775266) (lf 7824008685366414) (lf 7824008685366414)) (lf 16794286645) (lf 14119899689) (lf 222127)) (node (lf 48062119) (lf 25953657505) (lf 16808995381) (lf 217465))) (node (node (node (lf 6044260869) (lf 17061789058064) (lf 6044260869) (lf 6044260869)) (lf 32392961705) (lf 173140) (lf 34560932601)) (node (node (lf 81559) (lf 17477328719906) (lf 81559) (lf 81559)) (lf 16255314457) (lf 59096783) (lf 198949)) (node (node (lf 13036175901) (lf 14045636759586) (lf 13036175901) (lf 13036175901)) (lf 34007775925) (lf 17074703667368) (lf 201041)) (node (lf 8175442375035016) (lf 53579973) (lf 34290921143) (lf 12528165338116))) (node (node (node (lf 73231) (lf 15413589066776) (lf 73231) (lf 73231)) (lf 91699) (lf 114375) (lf 34559353569)) (node (node (lf 7612490269927560) (lf 13217510218786) (lf 7612490269927560) (lf 7612490269927560)) (lf 25952610969) (lf 15491736383648) (lf 210223)) (node (node (lf 30241274521) (lf 15420836846626) (lf 30241274521) (lf 30241274521)) (lf 17062723119) (lf 122479) (lf 213345)) (node (lf 5408123594653062156) (lf 15971962423432) (lf 9024343486091448) (lf 16520352668676))))) (node (node (node (node (node (lf 3412485) (lf 33855425540) (lf 3412485) (lf 3412485)) (lf 8316454742348940) (lf 105037) (lf 128635)) (node (node (lf 41755279) (lf 17475181233176) (lf 41755279) (lf 41755279)) (lf 48851123) (lf 16934844337302) (lf 197891)) (node (node (lf 48838811) (lf 15416541862946) (lf 48838811) (lf 48838811)) (lf 25952604825) (lf 52771) (lf 220463)) (node (node (lf 30241272465) (lf 17482429013026) (lf 30241272465) (lf 30241272465)) (lf 17062190623) (lf 15195741743) (lf 221537))) (node (node (node (lf 102031) (lf 25786598404) (lf 102031) (lf 102031)) (lf 8386960926002318) (lf 56911) (lf 6886012574026480702)) (node (node (lf 12114126772360) (lf 12528165340190) (lf 12114126772360) (lf 12114126772360)) (lf 5586648824694721558) (lf 65385113) (lf 201993)) (node (node (lf 29711743629) (lf 17341499861026) (lf 29711743629) (lf 29711743629)) (lf 33738815147) (lf 29150791) (lf 215355)) (node (node (lf 24338846373) (lf 17074673999906) (lf 24338846373) (lf 24338846373)) (lf 5766898775895334944) (lf 32409246385) (lf 215409))) (node (node (node (lf 40182409) (lf 11976528380944) (lf 40182409) (lf 40182409)) (lf 8737018385) (lf 29672013) (lf 17347437121)) (node (node (lf 40972437) (lf 12804386476066) (lf 40972437) (lf 40972437)) (lf 8739122729) (lf 34016180893) (lf 218393)) (node (node (lf 4437324305) (lf 16517668303906) (lf 4437324305) (lf 4437324305)) (lf 16793233965) (lf 12674084653010984) (lf 211273)) (node (lf 5335924988247821348) (lf 6803665794982048) (lf 66450165) (lf 203131))) (node (node (node (lf 6047406597) (lf 11565283689496) (lf 6047406597) (lf 6047406597)) (lf 23801975441) (lf 24422981) (lf 34560930529)) (node (node (lf 5047131659991002132) (lf 14041878648866) (lf 5047131659991002132) (lf 5047131659991002132)) (lf 25952612021) (lf 34284617375) (lf 216361)) (node (node (lf 5191528872934914064) (lf 16519547359266) (lf 5191528872934914064) (lf 5191528872934914064)) (lf 34006723245) (lf 25030561946188) (lf 212309)) (node (lf 25144679083) (lf 54366919) (lf 6777925770117435480) (lf 14179318126596)))) (node (node (node (node (lf 5511685) (lf 14181203483706) (lf 5511685) (lf 5511685)) (lf 5444222897855681574) (lf 39437) (lf 66713274)) (node (node (lf 27824824975) (lf 12390457426972) (lf 27824824975) (lf 27824824975)) (lf 15717393957) (lf 13042493977) (lf 212229)) (node (node (lf 5119330266396242964) (lf 17340694551586) (lf 5119330266396242964) (lf 5119330266396242964)) (lf 6768137019150488) (lf 119493) (lf 207155)) (node (node (lf 7894515137458320) (lf 33317496866) (lf 7894515137458320) (lf 7894515137458320)) (lf 25954184879) (lf 17074789935) (lf 207203))) (node (node (node (lf 70153) (lf 22037508) (lf 70153) (lf 70153)) (lf 6589012497) (lf 62766799) (lf 34560925375)) (node (node (lf 76309) (lf 14177439073310) (lf 76309) (lf 76309)) (lf 33201943223) (lf 113245) (lf 208143)) (node (node (lf 81439) (lf 14180660309026) (lf 81439) (lf 81439)) (lf 8740173341) (lf 6453313995429153830) (lf 209815)) (node (node (lf 85543) (lf 17488066179106) (lf 85543) (lf 85543)) (lf 5769115597763797024) (lf 17624595028200) (lf 199029))) (node (node (node (lf 52769417) (lf 13763241591824) (lf 52769417) (lf 52769417)) (lf 5480322201191733288) (lf 25465361) (lf 17346916929)) (node (node (lf 7390114327) (lf 14178781253666) (lf 7390114327) (lf 7390114327)) (lf 16255315497) (lf 114271) (lf 212253)) (node (node (lf 13027786257) (lf 25791856674) (lf 13027786257) (lf 13027786257)) (lf 25953662645) (lf 65393353) (lf 221513)) (node (lf 5335924988247820296) (lf 9020487395008672) (lf 33888004788) (lf 211867))) (node (node (node (lf 9434640309819908) (lf 12527360033816) (lf 9434640309819908) (lf 9434640309819908)) (lf 32392960657) (lf 22317589) (lf 34560918209)) (node (node (lf 24872563337) (lf 23112210466) (lf 24872563337) (lf 24872563337)) (lf 25952612009) (lf 17484870425758) (lf 204075)) (node (node (lf 21650813585) (lf 27402475554) (lf 21650813585) (lf 21650813585)) (lf 8740697647) (lf 63298221) (lf 221525)) (node (lf 8199099941) (lf 27562505) (lf 6777925770114281528) (lf 24454392836)))) (node (node (node (node (lf 18106885) (lf 19336273924) (lf 18106885) (lf 18106885)) (lf 25682075303) (lf 62233285) (lf 9024618900871388)) (node (node (lf 54353551) (lf 14177170637852) (lf 54353551) (lf 54353551)) (lf 5552519983500118036) (lf 13042487833) (lf 216325)) (node (node (lf 21112892045) (lf 13768073439266) (lf 21112892045) (lf 21112892045)) (lf 8471209499) (lf 121509) (lf 217397)) (node (node (lf 26147) (lf 16522768597026) (lf 26147) (lf 26147)) (lf 34276212383) (lf 34288279215) (lf 221543))) (node (node (node (lf 5509485061) (lf 33317471236) (lf 5509485061) (lf 5509485061)) (lf 15179472425) (lf 29662793) (lf 17347443321)) (node (node (lf 7120103941) (lf 16513910195230) (lf 7120103941) (lf 7120103941)) (lf 8668024526163094) (lf 13043538461) (lf 216337)) (node (node (lf 5155429569598860302) (lf 16517131430946) (lf 5155429569598860302) (lf 5155429569598860302)) (lf 16793237021) (lf 15194181161) (lf 217409)) (node (lf 13838868007) (lf 25954181793) (lf 17624594501808) (lf 213369))) (node (node (node (lf 13766483845257) (lf 15412515324944) (lf 13766483845257) (lf 13766483845257)) (lf 32392961709) (lf 11828556580556816) (lf 17345864257)) (node (node (lf 78487) (lf 16515252375586) (lf 78487) (lf 78487)) (lf 16257413685) (lf 17070595615) (lf 220445)) (node (node (lf 13027785241) (lf 17068231524386) (lf 13027785241) (lf 13027785241)) (lf 34006726301) (lf 33483510441) (lf 206155)) (node (lf 8174891678910600) (lf 11427678725) (lf 16271593015) (lf 20427845636))) (node (node (node (lf 27560065677) (lf 14039194289176) (lf 27560065677) (lf 27560065677)) (lf 32397157009) (lf 111303) (lf 34560402145)) (node (node (lf 7612490269928596) (lf 17477865592866) (lf 7612490269928596) (lf 7612490269928596)) (lf 33468804777) (lf 34553052833) (lf 215341)) (node (node (lf 30249665183) (lf 17069842143266) (lf 30249665183) (lf 30249665183)) (lf 8740695583) (lf 66443981) (lf 207763)) (node (lf 5406433919755634700) (lf 15969948371080) (lf 34559355577) (lf 27407194116)))) (node (node (node (node (lf 85641) (lf 22559081476) (lf 85641) (lf 85641)) (lf 32123999911) (lf 16247378249868) (lf 130687)) (node (node (lf 23794622093) (lf 16513641759772) (lf 23794622093) (lf 23794622093)) (lf 8597655513548948) (lf 65389273) (lf 220421)) (node (node (lf 29704403605) (lf 15417347172386) (lf 29704403605) (lf 29704403605)) (lf 25685227163) (lf 16799288625316) (lf 217399)) (node (node (lf 7124306437) (lf 32241667106) (lf 7124306437) (lf 7124306437)) (lf 34275679903) (lf 123505) (lf 209261))) (node (node (node (lf 9808650761) (lf 10739574650896) (lf 9808650761) (lf 9808650761)) (lf 6588486161) (lf 29662737) (lf 17347441265)) (node (node (lf 11416119813) (lf 11842310131746) (lf 11416119813) (lf 11416119813)) (lf 8739122741) (lf 16801638941) (lf 211225)) (node (node (lf 82465) (lf 13768878748706) (lf 82465) (lf 82465)) (lf 8740166173) (lf 16270021161) (lf 201031)) (node (lf 24473325735) (lf 34544646817) (lf 16271059509) (lf 219513))) (node (node (node (lf 10339228165) (lf 17336668013584) (lf 10339228165) (lf 10339228165)) (lf 25950510737) (lf 24425045) (lf 34560932593)) (node (node (lf 48053911) (lf 11980286482466) (lf 48053911) (lf 48053911)) (lf 8739115545) (lf 66962143) (lf 204069)) (node (node (lf 8732815889) (lf 14183076237346) (lf 8732815889) (lf 8732815889)) (lf 25953655453) (lf 121453) (lf 197971)) (node (lf 87595) (lf 13845172807) (lf 65400503) (lf 21233155076))) (node (node (node (lf 6316368399) (lf 20427850776) (lf 6316368399) (lf 6316368399)) (lf 7933291059) (lf 126687) (lf 34559353537)) (node (node (lf 79387) (lf 13767268129826) (lf 79387) (lf 79387)) (lf 33470902965) (lf 9022690991124640) (lf 213295)) (node (node (lf 25946307217) (lf 27675630626) (lf 25946307217) (lf 25946307217)) (lf 17062723103) (lf 17075330663) (lf 215393)) (node (lf 5408123594249619468) (lf 40525) (lf 9024343486083256) (lf 26781700))))) (node (node (node (node (node (lf 5509637) (lf 34124385284) (lf 5509637) (lf 5509637)) (lf 8316454338906252) (lf 39493) (lf 17078482491)) (node (node (lf 45949583) (lf 11565820560412) (lf 45949583) (lf 45949583)) (lf 48852147) (lf 111193) (lf 199939)) (node (node (lf 48839835) (lf 23380646946) (lf 48839835) (lf 48839835)) (lf 33470902953) (lf 92851234) (lf 198961)) (node (node (lf 30249665177) (lf 30089979938) (lf 30249665177) (lf 30249665177)) (lf 25954186935) (lf 17074802255) (lf 197987))) (node (node (node (lf 85655) (lf 26862437380) (lf 85655) (lf 85655)) (lf 90673) (lf 40463) (lf 6886012573489609790)) (node (node (lf 12116140825740) (lf 13215362728990) (lf 12116140825740) (lf 12116140825740)) (lf 5588619561984091174) (lf 33479307929) (lf 198925)) (node (node (lf 7751578088450188) (lf 13218583964706) (lf 7751578088450188) (lf 7751578088450188)) (lf 33737762475) (lf 31247943) (lf 217403)) (node (node (lf 45437605) (lf 17349552955426) (lf 45437605) (lf 45437605)) (lf 5769115597764849712) (lf 32409244337) (lf 216433))) (node (node (node (lf 44376713) (lf 12388846814224) (lf 44376713) (lf 44376713)) (lf 15183667753) (lf 25467409) (lf 17347428929)) (node (node (lf 47263893) (lf 13216704909346) (lf 47263893) (lf 47263893)) (lf 8739122713) (lf 34015124125) (lf 220441)) (node (node (lf 8732818969) (lf 13769684058146) (lf 8732818969) (lf 8732818969)) (lf 16793233949) (lf 65397481) (lf 213321)) (node (lf 5335924437551695880) (lf 9020487664496816) (lf 34022484661) (lf 212349))) (node (node (node (lf 10342373893) (lf 11840162645016) (lf 10342373893) (lf 10342373893)) (lf 32392960681) (lf 30718549) (lf 34560930497)) (node (node (lf 5047131659050690568) (lf 14179318126626) (lf 5047131659050690568) (lf 5047131659050690568)) (lf 24878344873) (lf 66961103) (lf 219433)) (node (node (lf 21650815633) (lf 17069305270306) (lf 21650815633) (lf 21650815633)) (lf 34006723229) (lf 25028950530092) (lf 214357)) (node (lf 48847019) (lf 103111) (lf 6777925770117435448) (lf 23112210436)))) (node (node (node (node (lf 9705989) (lf 17344989547598) (lf 9705989) (lf 9705989)) (lf 5444221935647476750) (lf 24418829) (lf 16809507389)) (node (node (lf 27829019279) (lf 13215094293532) (lf 27829019279) (lf 27829019279)) (lf 5550549658663143444) (lf 16263719497) (lf 213919)) (node (node (lf 5119330266396242956) (lf 17478134029346) (lf 5119330266396242956) (lf 5119330266396242956)) (lf 8738943295645848) (lf 119461) (lf 211253)) (node (node (lf 18979) (lf 33855416354) (lf 18979) (lf 18979)) (lf 25954184863) (lf 34288819919) (lf 210279))) (node (node (node (lf 3359904261) (lf 30089954308) (lf 3359904261) (lf 3359904261)) (lf 15179472429) (lf 62758543) (lf 9024756340341950)) (node (node (lf 3898878469) (lf 21228438558) (lf 3898878469) (lf 3898878469)) (lf 33200369319) (lf 13043542605) (lf 211217)) (node (node (lf 8464383511) (lf 24449674274) (lf 8464383511) (lf 8464383511)) (lf 8202775085) (lf 119401) (lf 211265)) (node (node (lf 7394316839) (lf 17488603052066) (lf 7394316839) (lf 7394316839)) (lf 5769115597495361568) (lf 16593399697584) (lf 202101))) (node (node (node (lf 52777609) (lf 14038120547344) (lf 52777609) (lf 52777609)) (lf 23802501801) (lf 29659665) (lf 17346912833)) (node (node (lf 37326699543) (lf 22570618914) (lf 37326699543) (lf 37326699543)) (lf 16255315481) (lf 17071128143) (lf 215325)) (node (node (lf 13036175903) (lf 15418957791266) (lf 13036175903) (lf 13036175903)) (lf 25953662637) (lf 65393321) (lf 197963)) (node (lf 24876765861) (lf 100933) (lf 126583) (lf 215423))) (node (node (node (lf 23260897933) (lf 12802238989336) (lf 23260897933) (lf 23260897933)) (lf 25950507665) (lf 30714389) (lf 34560406257)) (node (node (lf 29173826201) (lf 16515789248546) (lf 29173826201) (lf 29173826201)) (lf 25952611993) (lf 115297) (lf 208171)) (node (node (lf 30241275545) (lf 15420568410146) (lf 30241275545) (lf 30241275545)) (lf 8740697631) (lf 34020383437) (lf 197983)) (node (lf 8200149541) (lf 5912387942937561096) (lf 6777925769845846072) (lf 24991265796)))) (node (node (node (node (lf 4686138626356023301) (lf 20410019844) (lf 4686138626356023301) (lf 4686138626356023301)) (lf 32124526247) (lf 53840525) (lf 9024618900871356)) (node (node (lf 27829026447) (lf 20960003100) (lf 27829026447) (lf 27829026447)) (lf 5552520258781464596) (lf 16265818649) (lf 218023)) (node (node (lf 29703354005) (lf 14042952394786) (lf 29703354005) (lf 29703354005)) (lf 16524273195) (lf 125637) (lf 219445)) (node (node (lf 84517) (lf 17072526508066) (lf 84517) (lf 84517)) (lf 25684696735) (lf 34154340046) (lf 199017))) (node (node (node (lf 9804452357) (lf 33855390724) (lf 9804452357) (lf 9804452357)) (lf 8737021457) (lf 20746769) (lf 17347443313)) (node (node (lf 11415071237) (lf 17063668106270) (lf 11415071237) (lf 11415071237)) (lf 8668436978551958) (lf 16802691613) (lf 218385)) (node (node (lf 7821947101064334) (lf 17066889341986) (lf 7821947101064334) (lf 7821947101064334)) (lf 8740170285) (lf 16267923017) (lf 219457)) (node (lf 45961895) (lf 34544647857) (lf 125557) (lf 214393))) (node (node (node (lf 72205) (lf 19354108944) (lf 72205) (lf 72205)) (lf 25950510761) (lf 11829656092184592) (lf 17345856065)) (node (node (lf 48050839) (lf 17065010286626) (lf 48050839) (lf 48050839)) (lf 7664325145) (lf 24064726703134) (lf 210207)) (node (node (lf 8732817937) (lf 17343110479906) (lf 8732817937) (lf 8732817937)) (lf 25953659565) (lf 32407655081) (lf 209227)) (node (lf 8175441434724488) (lf 11428727301) (lf 17076899383) (lf 20964718596))) (node (node (node (lf 27421384845) (lf 14176633766936) (lf 27421384845) (lf 27421384845)) (lf 6767586187497616) (lf 126681) (lf 34560402113)) (node (node (lf 7612489329617032) (lf 12392873352226) (lf 7612489329617032) (lf 7612489329617032)) (lf 33468804761) (lf 34553049761) (lf 216365)) (node (node (lf 21650289297) (lf 17344721098786) (lf 21650289297) (lf 21650289297)) (lf 17062723127) (lf 66443949) (lf 209247)) (node (lf 5408123594653062180) (lf 8177644761352328) (lf 34559341241) (lf 15420836846596)))) (node (node (node (node (lf 102025) (lf 23097000964) (lf 102025) (lf 102025)) (lf 32128196267) (lf 106063) (lf 6886012574028586078)) (node (node (lf 23798817423) (lf 17063399670812) (lf 23798817423) (lf 23798817423)) (lf 8597930391455892) (lf 59093657) (lf 222127)) (node (node (lf 25409436301) (lf 24185956386) (lf 25409436301) (lf 25409436301)) (lf 25684698795) (lf 29151847) (lf 219447)) (node (node (lf 7125355013) (lf 33317506082) (lf 7125355013) (lf 7125355013)) (lf 8950050334534830) (lf 33874541) (lf 205711))) (node (node (node (lf 9808654857) (lf 10877013605392) (lf 9808654857) (lf 9808654857)) (lf 15179471401) (lf 25467465) (lf 17347441249)) (node (node (lf 11422415381) (lf 11979749609506) (lf 11422415381) (lf 11422415381)) (lf 7664855593) (lf 16801634845) (lf 213273)) (node (node (lf 4437326361) (lf 14043757704226) (lf 4437326361) (lf 4437326361)) (lf 16794286637) (lf 15194165801) (lf 202055)) (node (lf 86569) (lf 25952608929) (lf 16807930421) (lf 221561))) (node (node (node (lf 6047408653) (lf 17474107491344) (lf 6047408653) (lf 6047408653)) (lf 32397157039) (lf 23374405) (lf 34560932577)) (node (node (lf 93847) (lf 12392604915746) (lf 93847) (lf 93847)) (lf 16257413673) (lf 59096735) (lf 211241)) (node (node (lf 13027783185) (lf 26865602594) (lf 13027783185) (lf 13027783185)) (lf 34007775917) (lf 16806894125) (lf 202067)) (node (lf 7931189803) (lf 43775463495) (lf 66973367) (lf 17338547059716))) (node (node (node (lf 10615529999) (lf 16513104888856) (lf 10615529999) (lf 10615529999)) (lf 21035958167074) (lf 114327) (lf 34559345345)) (node (node (lf 7926987291) (lf 14042147085346) (lf 7926987291) (lf 7926987291)) (lf 24877814425) (lf 17622443341984) (lf 215343)) (node (node (lf 30241274513) (lf 16520352668706) (lf 30241274513) (lf 30241274513)) (lf 8470158879) (lf 15195754063) (lf 217441)) (node (lf 5408123594653059084) (lf 86547532) (lf 8777846451450040) (lf 30091558916))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26182fe09556cb3058c2d5b1ca922da56c324d96bf26e8909389cf7238956970d396955aec71a1c383d15adc6ee15e87515acccf65abca8e2da4e9b2bb8e995aac60202383b55a9c80620296a31ff8ea63afcf623af88b51cec9d61ce82715a7c652103569b1b987595a5ca9613383b55a4c09e1f394415a3c8024bf568b2009129496c802496523320092315a1c67a0885683195863136ecf3e36e567f2ee8c0159ecbba2528c0159dc4e60545673154842238dce363dc8dfd59bcb262014f271548a5a3c98e3959ac98a30a566711c8759598c36e04a8449597cb2e112565b1c9812209c544b0da859e3c7ca5a2f6944a3c754eb53a8bd9595d4ea15356530be9601593d3721f7564b32b8bd9591c80e1f74f273d48f25590cb12313563f042954558ecb362d7563711d867e1d756330118149078c186078562f3e78c4d58ad3ba0ff56270e696234db81d54e9d3a61d240bf02f83e9587c5223888bd1586cf8e3bd56170aa896e2794e9b1af841134fcd3e3a6561303795cd20ac82a2da53db00b93da3a353c34f08221583c6e61d2560b1ad8799581ce2214b5603037815557fd3a61d755fb137815157dc28219c875d4f3d3720754d1f4f38399346cd1e346802d57cc04200d8151513c20a09b4e933d48e91094d44e075424f09382521b1818d57bc02e4f68dc1362cf0636255eb00b93da35f53e34f88e91579cdca0e6558b32286fa5628759578c0e657355df4f78dc1576c39a00793f1575c396574d4e6108544f1d693a74e98d81388d44e38855cf04384a605254230cc866e14b4dc75088dc53e4ce223e48dc1366c2223668751572cbaa1648bcd571ca722ea83662f395c34f98395372cf523724d273998d2637195bf0e580120e255bb17b95b706981f1350cd423c78a5956cccda2708a0156bcd0228155ab0d9858a1ba9405569c98228155a31ba85921d6559f338898a281559b2638c313e3cf923e355974ed8751501d40615455930e58f9b2968dbe3e68f1d563c986281558b31395873e58e5d538cdc653883fd560d3aa0e6557f1c9844955ecada2d755770b8952155cc2e6054556f069950d55ac70e142556703893e9557cb5e2da955b3358b35276c0e613a81551c8c7222764837039955920ac83620a955e05255634fa815220b955f01287e9556c4d24fa5557043955312e815112bc4ae0db83b1553cf7e2f754271859425552cb9230155470388145550ca522f6440b0f280ea102553f4ea838954ec98620e553703984ca052553319b83e954bc4e60ec552b3498d81549ccee2da552313a8151547c1be380551b28d87e9545cae620e551318581ed4f5d3d62f7550f1c6856d379cde60fc550b2c98b65541cce6540cb8a30154f719b94f553fcc662d94f473198a01379cde63e48f4553ec67a53dc75e53cd3ba0fa4f6f3498f6d53bcd0228054eb3d98e333e68e31159c70e1418565539cdf636f4f6f3db8bdd538cf7237a54cb12d94c9537c98227c54db3348b35535c3ca1004ecb3478eca23854ab1ec94a9534c3720eb54cf12c94cb0db83a9531cbda3dfcd3e3df54c324f81f152fc98a30d54bb04484de52dc31205454b318581f152bc6f21054da71d693d62f34d3734d8da552ac9361fd54a71398b69528c19a2ea81ca527cbda526cd8a3c18f79525c312524c4de05554830c29481523cf7238d548b2438909521c312520c11e0544d6f34d8d6d1a6c54214e869a143547f50b8f49357cdf6357547b32b8bdd51dca9e0ed54733d38e6951bcaa21fa4f4f3d48f4d380c10e0dd805534bcd2e3804df73e68df551ac5ca1c8c72215b4fa334f8fa1504c306504546732b86f21d654633248b722f7545f2f7945b23894573da8f923b2545350b8ef9513cf923da469f1a783d13d5cd3e3d5544b3e68f65510d4421f954471ab8541510ca1a1fc543f1ba8cb21d6543b4df8d7d2e3c98e2e3539b1f3939950dc8de2f74f033c18f0150cc75a4f58bd950bcf723db540f380940e1d654071d693b75018e3107dc1f623c81e1366d3b6366542b19d874d509c30a07c536f4db8dc9508cf723d24b8f1b38b8e30d541f0bf8a05506c7b21fa54171c7856d1aac60a07c420f095824e1aa820d504c94a18481f1503cf5239a4daf3e68dad1f1c7c6502c9421f854073e68e5d500cf9238853ff2a793fb2e48bfd4fdcbfe28c83ad4fcc84e04d53ef16f80620e653eb055803205353e737293e33d48f754f7cf9237953db3e48d194f5d3a63db53d31ad8cee30b53cf1f793cb3738e973c18e953c2cd3e3c253c732e8b5935acf5235a53c33668f923bd53bf12d8b5d4eecde64edcf9239853b31ad8cee30d53af05781d54eacdc64e9cf7239953a302787e94e7c08e1fa539b25187e54e5cd363c0939321189e54e3c2b616f875d4e2ccea281538735993833dc8dc54dfcf92366537b1938c19391cf9a39153773bc8f973e68f9537bcd2e37b53733a4936f3d48d851c4c44a1c483cd4dac83e201536712193632128b45) (ReplayFast.packedGroup 6 0x619ced63688221618c4123f2585f4bd92f9616c3520ed58571f3809a5e8570f2a3970d614ce0a3e8964160dcbb22cd4bff02884e6252861660d83b62418a322ff584f0d48b962b48a392ffc6162ff4f072e28f05612cbba4ff543750d81d510ac1460548272039842a13c58471ec9399610c08a0c19555577d5de0fa4f131f387b20248a9a3c4583f0238a9e534c352534583b0d394cd3bac5963ba58131b0981160bca6e2448da23678e9250b982d60dca8e13986160ed974607b583329b89123618d8e3a48f7e60bd47a59288d660aca4e1f75827012810e2cd8c56608cc52242563b13a8ad62a5808e5298b5e3358b3658e878612b581f1f380925e8581b2ec8bf1605c4ea5c358132638c35603ca4e2f6540b1f387b2502580b0d48571601cbf6600c8ee30157ff2388f7a2f557fb24d8f5d5fdc4ea0be814d5fcc1665f797c136aceba36a82215fbc3365c0cd1a5c057eb0c48cfe28157e75f781c95f8cd223ac41e30bb81e15f7ceca35f57db24f94155f5c9265f057d303993e95d8c1aa0c2808a07c81aa0c2808a18197615f3c98654557bf0be97bd5f2c06a075575f0b9975d5f1c10a0b3814555fc1aa0229411048c12255f57c305981d55efc0e25eec4ea4fa551703a95155edc0e25eb4adf2b797255ecc94a18181e95ebc4e64fa578f3268bdd5d8c192079573302381aa0c285fe07c56272e88bd956dc4da2d854270348f870cd8d193e0c1aa5094d133448d9d2acc09e2ac4f7333d8aa62d6444700c803a1114f6311e838d3d7ca921f84f5324d80921f387e53cfc0de1b184113ccccaa2f74f2b2ab80a61fd4f235cc8a053c6ca921fa4f1716e848e0b096253c4c9421fb4f0f3b58ead2acc9422ac87ed3c1ccde3014eeb0d98395396c93e56d4e573968e5536cce5a36c4d5b3968d59354ce5a3544ddf3968ddd22dceea22d4d3b3ba8d393b9ceea3b94d773ba8d753a1ceea3a14ecf3cf8ecd001cf3e0014e833cf8e81376cf3e3764ec73d88ec5343cf623434edf3d88f31352cf623524edb3d88f5d35ccf6235c4e133d88e1139fcf6239f47ff3e187fd342cf863424ec33e08ec13a8cf823a84d233e08d21142cf821424e773e08edd364cf823644a5b39d8a593aece763ae48e33c188e1345cf063454ed73d497613b4cf723b44eab3dc8ea9344cf723444a5b3ca8a593b4cf222964a0f3c68a0d3b3cf162834ec73c48a0d3b0cf0e28348e33b588e13aeceda2384eaf3b488e13aacece23848b73b188b53a9cec222d4ea33ae88b51ffcea21ff4e9f3ab87fd34eceaa1ff4d333a987fd348ce9e1ff402f34e802d345cd3200b4d13348802d001cd160014d0f3448005342cd0e001450b3428005127c49e14247830c387811c8c5e21c8544b2ea9449515c92651556e32ec96e1519c29e519543f0a7943d4e3ccae4e353ef12293ed507c2fe50754231689421509c0a25095563024956155bc5de55b577f022978d5afc3125df41af06b96bd594c4d259455770469575521c4ba52157a32a494194e6c09a4e645671728565533c08e53354bb02394b94ffc6024ff43470c783450d0c31e0d054572de85b65e894562f757ab06a97a957ad5ea07557ab25181f15e9d2f64284d2b00b8d2a3dd563b2b5955658e50574bd90555e8cb7a05c88e15e7c4c60d383b55e6d2f64c057970e88a1e0ec52bb4bd92b9528c59e52857934bd968f4be8a624c052f70008a0a3fc4fef3fb80024bd46bb1ae80ea1044ff72018ff6000968d473c0460544fcb3f28002473556b15b956a15a578f0698e015e2c6d631987951e0c93e07c81e617d8192038941e1e081555cec9465ce578734097255e0ccfa2d9577f34089fd20aca9220a577b52781d15dac04a01197695ddc71a17287895a4c9365a457732e895915dbc9be06d96595dad51a0ea576751f8b451cbc72e13c424f037824d34acf5234a576334a802d360cd823dc8d665ca575f26f810a27d8832051541726f94155d6ca960d394c95d5c50614f575303881aa07981f217f8191566cc16566574f06b85e607c573b2a497395d2ccf656357470d48191575c6f257553f717a93f559fc5ea59f57430dc80555cfca9612d94ca28a8b695cec7ce1fc42571b0898e09557372e28a39507c986507973323989fd5cbce6a1d2494f25389f11a7c4061a784111a6cb921a641bb26f82ea06e96dd5cac81a04d57272a58b69553d54e363572326f82ea280571f172871a1e3571b2608ade20e571726182d627f57132e78909505c9860b589f51c8cbba24294161c8570f33e8b695c2cbb25c1cb8a2fc56eb2ef96c1513c9be0ba96ea09c8716513570337083995afcbbe5af56ff1848cfa2a38c015bec93e0c396f733689ba28056f327587295bbc9d60b8872b1ca82715bac93626189be27d56e70b982715b8c9ba24e8909561c6ee3208ba6311c75a5618c455b7c71e09c56db26f82715b5c3562b68a8e15ccb9228e450b15b844215c85ce0f285095b4c93a30056bf24f96bd5b3c0e2)) (q (ReplayFast.packedGroup 6 0x2a38a0212f987e2d657fb1f397f962ed2f61c896924ae929662d98af13898ad553c93a33f860e2a78a0223e8c01428d7a64bd90ee62e90a21229199428c44e41596a605b87224bd96924ae892261790a20ae84821258fca4bf8af20d38a965ac972634493023198cea15d8a6e4c181d62dc954d62ec44e41596a64bd90ee05b872262e919a428929611e84923f292fe2bc8d025a696b23c88b6a5a2930225689822a482a224985c64c192ba5f58b721ea97dd62ec44e4bd87225a492ba428929662b98b72278ff562cc97a08858af2b59785627d89e10558ab2b598a71339725628c9be09b589f5398395626d3aa1d358973618d8e3728f7e5508395624c2fe559588f29587dd622c8da1f7588724e8cf65ac98832808b5a12d987f26e8b3561bc6d61e55863138972560cc5fa552582f06a808a1e046ab02586a9603c31220d570b2e88bc93d4c7b23d456ff34083123c888325ee569b34089860c08f2154fca7216f836254f9465014ca9202284e65da814a05482ee03c96960d381de0ea80521fc555b5568b5d5a3c3525aa56870cd942637083851c8c72220155e71a0822152cc6165a5546f07c81ee0bc81913fbc94a2a3970e33e96fe12f98362d64f1315d8d1135cc33a3b547ef1ec89462a887ed1c8d2f61c895e5278c94a52c472341592f635c96a661792f641587224a58fee0b0816e24689e23fd8cb251b88964ae87ce1ec8f1202493025a387e61fa85c223c8aa2075969a46647234bd8722579d0ee2788ff63fb984622592b951bc9e23fd8fee22897a51c8d0564bd872235cc05a01b806a4ae919a1f387b251b472341596a605b8fee246880a6178d3235c8e7e2788ff64bd96864ae87be1f387b21c893025a38ca657997a602487ea1f98aa223c919a171969a07581ce09e8292555819e4808b02512569b3618d8e3728f7e2f68baa294925a0e58e0211a9201579c9e23fd88a23fb4ab300795e51c8d6a65a192ba1ec87ce415816e3fb891a61789e23fd92f62508f122a68ab25e987ee46682be00d803a29a84921c8925a16596223ba56873fb89e22258ff5193c64e0f456371f387b22a893a1344c3b600e83a5278cfee4bd89e209e8d1243b98564ae889a5e9808a58d92960ad829e44a963e45656375ef84ea61a968a0428286456546b2588d9f2dc8ec9344d2f60af82c20aa97a64a597be44a49e35a98fee41592f651a981e4ae89121ea985e58d90ee6038d9e2788d124c08cae32592964c184ea58e8306616919a5ee923201c80ae0ce8b7a3c34d133198ad64bd894a2a398163448b5a4a584c23288b365c29305367d2f65a9980e022981e4ae87aa2448ad65a6930229b982e01c800a466963a1398a965ed94a64a5968a2598daa4c1987a32e836e5a1930a0ec8d9e2e8857650b964936acb721a08da960bd6a660792ba29b89124bd9832466982e11384ea130929648085be0d8986160bd6a64bd981e4ae98324668a6e022891261d968a25998262de8b7248c9306616929616f982e5a192020d88462618c3963738dd23a58f7e1f78a4e592568704395e20528fca02b9685616c30617d8cee582583302289121398a965ed968a25998262de923217f9859609ca6e3b28e8e3da87de2938bc95a6d2f65a9980e02281aa60792ba1ea8ad62528a8e605929660c919a01c8a76344844e13084da4808fca0d883360e38dce4e08d1639980ca44a82ee07c95ba15d969a4964d135a9981e4ae92f660c919a01c8a8e2b598164a5894a02281aa1ea98762da8b5e5a28cde331982625993062cd814a1a095e202b8fca088833634458332a397b62ff580f02296a606a800e05e8182237986e44a92324c097be07897b661d929615d85d2466844e32b95c649656375a9946a60792ba1ea89122b592f605b806e58d8c66278980e4c08a6e32b8c9631f92964c1930a5ef84ea58e968a2da8b624668a1e2858b22171920207597f20d88d862de8dca48c83964ec86b61148832618580f2b58a8e6058b6a5299296113987d58dd6a660792ba01b816e1ea89124bd96364c08a6e60c929658e919a17181d63618d8e3a48f7e60387dd60cc912170983207556375a9981e4ae806e05b89122b592f62a398164a5963611384e661fc4c2466920229d85ba0d881d64db839558dd6a64bd8a8e2b598164a5981e4ae806e05b87aa2448b6a2d78cde33193064c28b36258810e61f919a16e81d635f8d8e54a8eca3c28e662df89e658d923226689a63f2915a039835610181b64fa843e0f282ce082827561fc10e02394ca052832e0d480ae3c38b7e48c587b2da8b5e32e8b3561dc2ee55957b70bb97b561cc3363b5546b5a992f661797a622692ba1f387b25e88a924e898561f8805a00d803a46690ee243894223b816e4c085c629c81d63618d8e3728f7e51a9296122964a294839551aca722b592f651a8c662da844e135839a0cd8fc951ad6a62f68bde2ea8ba22de925a4c2946a48c586f252815a06081ee181923161ac08a0c18151) (ReplayFast.packedGroup 6 0x20187220858f524ae8922415816e4bd8d2a4a5901e1ea804202b883203880e63c8912a3f28c660a9867a405930217095fe07550172018f2231996a6023816e24e975e27d915a23e93fe48c85a60cf95f63468e61010d6a6085808e20187223d492ba248905605b92f634a929640797a63fd87aa4fa814613284b201280420428fca456828e4c193025e48caa17081d63618d8e54a8e923df8e661f78bda1d68a4e1bc90154c1d15a0a38a9e5b892fa299915a4c292021bc8c8a2be954e338930619f8abe1d594722d1554f2be893a2018a0259f899a496858e2eb9589407d7a63fd8216201844e12193ea0398fc934ad6a65e98ff641588061c882163d492ba1ea92f660b883643b8fca05b89225f8901e466808e55384de47394924c097925e580ae20c857617c8f2248c8c662de833e34a8bdd407d6a6248816e1ea880629f83365fe930217197020e680ca3728dce44a8f763a5941e1f78c6633c901d5fec3365a9816e201893a5fa98c6261925a44a859603297015f8c47e117919a023955648057a71c882162018b3a202813227788b35f888b1407cbda2f78a4e2dc901d5a2c93a33d8a8e5ac94322d684c22cd47372ef8736318543326e8cd22804da72e886fa3694f5f23d8f5d209c93e184869733f8e55085c722085893e4bd88065e998464ae8696466882609e830e0b782f64a598b6122905601996a61ea88061c892f66178a76456968a05e80b25fe930216f891e36a93062608cea27c89ba4c28c822e886fa50c57fb41580b25a9817a1c888062b5848a4bd8cf62a396b26098da25ec97fa4c1582741592f635a8ed604d833603e8fca12a92015fec9822e289f223e8bf15ecc68262c48274bd90562018696466872261192ba20998b53fbc1865ec4e5728088fa62f4827019880624f8fee4a588260a582ae35cd15a5059129209c806428848a01996a61ea92fa29d9306209930216f891e3268b722f78f763728e9239548275d28a8e5a2882605e80b225e86822e4822248c8d7236850a32608cea3c84fef2018ad65a987aa5be969a3408fee3c89302256898224792fa5a2930a4c1817a31a8b72609469720198464ae98b65a992f641587221a5830e4a582f609e809620198464ae87aa06a893e2b58a964289302247968a05e80b236a93062608cea27c8b5a5cf987d36ac97a36a52ff35b8135428c61633d81ee3018b92064469702588061c898464ae81aa24f92f627881e61aa81f25d3930217f925a48c819226192961a592fe42889f60a589be45650a31c888065a98b7a4bd90a25638c66334985e29b93064c295ca19d942e39996b5085c21641592f65e9805e43b42170858805597c92617181d5428ca962b48cea6209725209ccf62fc88fa280421741587224bd96a643b816e5e9882609e985e0858ff6597929612590a246685ba62550a308590a23fd565f5a982163fd827a41587224bd82ea0c0915a5a280b2428919a29a849222792ba1f389361ec9442630803200d803a4c085c65f58d8635a8dca04d8eea0e680fa496833648096ea1c68fca128965d428c7225a4869722792b9085c27a5a990561c892f6085869646685ba1228eb263292b93acc16e24897ca3618dca3a497f91a5c7222b590565a9816e4bd96924ae87aa24890a24c085c229b81d63618d7e3638e924df8f7e1f78a4e2f58bda2db88ce2de8b7231992324c198aa2608c363f286521b380b60889689085c7222b58b3a20296a64158d223ac827a27792f64a582ea0c098ae456968a46682161a5930217197d63618dca3a488a65fec7aa2488a76395d88e0e54697340893a5ac8a8e12f877e2d69836300421741580b25a992f61c8929662b919a3408ad62028e9e395816e113846611e96b22da8b6248093022978a922c8892617197d64ae930a3618d7e36387aa2e88ed64df8f7e2f5833a2338b72085822207f8695428d6a62a5893a5ac8cf612d8b5a59f8b3649689ba2ec858e27c8bf2075895a2db97dd209d7a641596a64bd90ee05b872242897fa0ae985e621919a16e88263fd989729a889e4ae87ce1ec98c24c0892632a98965f258c324e8a9a1f8482720296a64158d223ac816e1c889de4bd8b3a20993022498a725f28d863728e920e5839a295802a1f788a5209c72241592f65a9893a2a38cf65d28f22280968a256882623d88fa3d78bf24ae8b6e63058870ae90565a9816e1c892f65a492ba1ea892262d8ad6621930229b85c20758d863638e923df87de2938bda3198c9a3c889824c158cb1f389361ec8f5d621ca9662158bb2ee89095fed0565a992f643b816e1c898ba466985e4a597fa3fd8a6a63292ba1f389361ec87e25108a9a00c80364c0944e24985c6456828a5f28d863638dca3df8eea0e5925a29496ea2f68c7a4c258cb5fe98b5631c93a33f85e22ee98bf3008bfb2858bf95fed6a641587224bd8ad6340969a3c8968a256882626082a24c198be4c085c62dc98c25fe92b9630c7aa24897f162fcd0224e970e))) (q (q (ReplayFast.packedGroup 6 0x8fe24008faa3eb8fbe6098fce2b696b240189322a08a0a0c8831e00083923738d8a5f08ff9609c0da02b84765f8c0d63548f3a1b7482328280023f943ef5f880da02b8a0a0c9831e00097a63f890024fa844e1368fea3f38dc24f783ee194867e19b900a3f58cea2088b962b48c355fec8022b596895f8c09202b8a0a00080323f9824e40097a721a8042200979b20686dd1a5c93a1a5579326094455d4c31209354eb26d88613cecdea378938237d94e9354c3260c7867a0fb4d4f0c983221bc841a2bd8b0621889c23f04d2332a85c21d64acf20086dd208c98226286de0358fad036c0da20886de02b83e328280023f883125ee88363f3901233c89823c840db208813200083e20368d4e3548f3a3488acd57fc08e54b4d2334886de575ca0a0008f5221a8fe54e9c3260c893a50f9c6821d743e320886de02b83e20f98dca34b94e9553c10a0b9814554bc10e12c814952bc3260c894ad53acfea20080024158a0a0c983223ec8146052830a0b9947e3ea900e52a8fc612c8fd252bc6f2040841552aca0a0c8831e00083860e2807e29794aa3f94feb0c8831e016808e3ef83863ed4fb328283260c8800203d810e0428fd252b900d1b7ca0a0008fe90f9ce6a0f883e602b86de28280023ef8fb253a8146043810a40386f23f44fb33ef85763ec94eb0c2947f15d8a0a0008faa17085a616e858e4018fd63f1983e3f64fb33ec8146042900d3efca0a000808e0228fb616e8fa93edca0a0008fc53eccfb231987560a38a0a0008faa24f808a06a81f13ecca0a0008f2226189823178fae0a0875631d8c9a3f089ba280893a4014faf28280023eb4c5f282800240246df39a83e20f980021b7874e1d28c6609e8f22261947624f8a0226f89ba5d8900e3f082823208fb11b7ce6a0f883e63ed827a1d78c660b986d640386f21be86ea1b78fc226e8a0a0008fbe3f48fde3178c622c88c164044fbf28280022ef8fd93edc3e20f980ae3ed947e3ef8fc151fccd232f901328280024028abe4004fbf1b586fa403810a05180365b64fb739a8f2226189823ed875e1b58fbe04281b65b64fbf28280023ef8fc226e8a0224e90063269009403ca0a0008fb93efcc761be8fbd3f0ca0a000900d3edc00251d893e28089be26e88fe022814607981f204381921748fb60a086f21be90113edcfb61bb8fc151dca0a0008faa0a98fad51cc93a5fa4e232498e21511c93a3388a054ffc3220ca85924c18ba653a4ac30c9831e2b083f14e9cb0a1074e232de8bde388930b0c7832a05c85291fcc0921fc53071bb87272e9854d04bc12e1c982714c0c0fe0c883261074d2b11a8d291b0c6c21af80f1048c12259689ca2cb52ff13a8ad65c352fb0d983914aec93a5d252970d59445496cbda48cd47e2d14e1f3918e1d480cdca3a4839a00a87dd466c68a0fe434b17c834a511515b4bf8dcd44ac54214f85ca1434ddb3768e1543bca9654b501f02395f9085ca8e085501b1b38c35405c7f600f87e12bcc4ce5d698aa5368b5d1aecaf2131834e1ae4ff705a85b60754fcb0d48d113dbc37217383ad377ca9613989fe0548cd2011810e0ea8b3628a8b5d2cfcb72517472318394750fdcd021358ada5b143c724e821733d8c05010c2161c880420c2831209e90564bd96a6201929643b8f524ae806e6178f6e0f1919a16e8eb10f1cf6e201880a5a990563a78dde010827a4bd82161c8830a43b8f524ae89220c492965e98ff601b82e645682fe44a90160f18fca2bc80e6132834e104865240743c75f0952a3998d8637b867a032901a1b786f20f183f62cf875d405d2f60858722010830a20190ee0c4929615d85a6405501f023814a011810e5e5920215d86f2406d3a65f04f6f5e98ff61c8821620192f601083124a5848e12184724668fca3db9201405c58e1709232496983e5e64f6f02395e1371c08e2a5834e05280460ea4d7303497ed34aca6a0d88b020e58dc62d1c8162d1424f13a814d010c21641587224bd96a62018f524ae97a63fd80420168012003806e01c90ee466893e06a982e3e097525cc81f24a593025e493ea48c85762478caa1328b7a3f2824e2f740435a997a63fd905620187220858f524ae87aa4bd8d2a4a5901e010893e06a808a07981f25d7815a15d915a35c919a29f8f6e3f283365c080ae4fa814604384f13dbc80603995e205180f64be92022c083625754d7301096a6085808a1c8893e06a81f215d81e605692f64158d2a4a597a63fd88063d492ba3e097525cc93025e493ea48c891e32a84ca2de8fca2f7833e093c66e58140435a992f64158d2a4a5901e5e98ff620187220858f524ae87aa43b8922010919a29f85ba35c893a23c88e64c08caa405828e0a9915a44a810a26182721b5824e09b8fca08183360e68dce37493823a58f7e39987de2f6874e2938656406424f2bc80e64fa84a6093883a0818a360f4840e19486c61d392323998b7a3db4d7320193060a382a635c530716e90173ac92f9010d6a6) (ReplayFast.packedGroup 6 0x20083f220586dd50fca0a0008c6632c8c8e4008fc22b496c93d5cb063ed827a28280023f480da0c983220c783ea37a8dee4e08e6a3d5875e1d2838631986f21b686f64038fde3f082e60b382da3ff8faa32c8ca232b807e400900a4018fe62b48b8a30598ea30a87b22644f5737b8e6a3788df62c18fb628280023f4947e16f830a0b694964018ffe3ee8c663288c8e32c94ae4028fc24008ff22b48b1e2a38b592c1c27a28280023f4808e3d58fe22c18fda50f900253c94f653f947e3f2830a1328ffe3f38cb252554f70dc808e282800219494f63f3834e13297960ea85ce2848fd610486720378fad53fc27a0008a0a3d58fe22c18fda53c943e4008fd21d7874a32c86f23ff82e640354f72828002194866e19f86563f594f640254f350f80da28283260c7800239a8dee53c84ca3f383f20fa946640486521958fd653dcb963f78352173850614d54f339a8d2e3ec8dee0008a0a50f90020dc808e03697961738fd65198fce0d395360ea98f61b754670c9831e54c543f0dc808e0368a0a0c9831e0008a9613990ee3f283aa1738a2a0d38fd65c98fce31994f52c1c0022828f563f8827a3f483220ca86e62c182fe0b382ee3ff8fba3ea947e066854a38c8e5e519943e40190022a384e653f4b070008a0a3d58fe20238fd203683260c78fae64790022c1947e3f2830a1328ffe3f38cb2525867a53c4b070008a0a64790023eb8fd23d58fe209e8b063ea830a0b68ffe3ee8cb25038ff2645c80222286dd2c1ca0a0008fd21b983260c88d2239a8d2e3ec84161068ff22bd8b061f49915348ca0a000874a348867a3f3591f28280023f48f563f886e6023827a0c8832a2a584e63f294fe152991e3ff95720c28fba0668fa9647ca0a0008fd23d58fe21b9808e1398fca09e8a963fe8fae036991e40382da3ea81666498c6632899225c9592728280021d698b239b8af634d8b5e5ec99232b49009647c9de0c8832a02380022828f563f884e63f28fd21b9827a2a594fe09683162ff900632b930662c940e3f08af63fc89ce044991b1f4886153fc3260c88e3a38c8d2e397841a1d68af653f4f57023827a28280023f483120c182fa0b884de3ff8faa3eb8fba382941a3f6819a1bf991a5e58f560119002052969603c880258e591b28283220ca800215d85f21528fd638f816236281c93d5ca0a0008fd202384de5068fda1bf819a3828fae0c8832a64690061678f55646c72228d87f6225882158cc4de0238a966188a2a2b58ada0ea80f258c4fcb282800215d97960dc8fda164857a4018fd62a78fc92b3c96a2b359176208fc155cc10a55c54c30c294c1644c0e25f1590f26d8a01105c3260c884162148419642c3260c78ac60fc41df0778909641ce6a1d75903269829227949c327089fd63fc93a08558fb0c983220c784520e38dc24f788160fc58f72a898dd63cc4724e958ef24e8cca30058eb02487f5639cdf64e9c84e4e958e302498df22088211fdca9a1fd58db0c8831e016808e0248fb62088a7e0e356230c8831e01f96220e4541306a9411635cd2e10958d332386f662c58cf5f08ea1078c1a607858bf04384c205258b7118940d620c9ce218540f1bc940e52b579b1239799354c3220c7848e0e240db0368a0a0008ffe354988240047f725087f562cc3260c8940e1065897282800206a894a40185be1648fc65d08fd9623c7d2201588723a95b9620ca0a0008872206987f2b38ff1617ca9a1fc58272bd94a95feca0a00089123fe495328280022978a7e29e8fe640187b225487f55e6c3220c78a7e0e254ab04487ca51088e62184d535e6800228280da3ff8802415981e3545497282800209e82da0bb8fba3eb86f219e8755506c5da0dc97953d5c54a38f8d8a0728f3b0598ff9382ca0a000891a3fe4d532198821353ca0a00081124bd97ba1a5c87240043ef28280022978a7e5068fe5036c0ae282800203683ee35380f6044810e20192f63f48d523f8831252597ba0558fb6400844e4e98dfe4e08e0a3ea94aa15d85c61a59005382d82e2014d5328280020438fd2354844e11c846211590023f18dc63f34d5328280025538fba0438fd21bc81122018fb23ce8dfe34b938239a8e0a4fa827a0c282fe3ea947e3eb94aa1d68d523f18c663f398aa3489001382cfb23828f5637f9382282800204492f6201804a0c8831e04f982640097fa13997a24018fb6208983f16f98372a08389609ca0a0008fbe4d8886a2978fe65f8c936573c7b24054fbf282800232a8c9e40197924024d4f282800202b83ee5538fba0c8831e0528146113827a0c4830a0bf8fe23ea8fae51f97e23f395ce13284da3f48fb640086f23488e6a3728d2e0e194aa01f88063f987ca3534d2328280021d28d221d686521a0865a19c90063198c8a4028fde3f58b923ef8fc15f8c0ae0fb81460bf8fae0008a0a0c48fe2052844e03697e15e9ccf226289fd3efcc162bb8c2d0fbc08e3ed809220883ee0c497a605082fe0c2827a0168a0a)) (q (ReplayFast.packedGroup 6 0x377867a40383ea3788df610586d61b986f63f68fc206c89d609c470f3158fb62b388024bd8ad628280023f480da0c9831e03d804a04297a23ee88221c384ea1368fe23f394ae3778dfe37e8fae4e093de5b283ea519900619f8fd64028cde2e3470f3158fb62b388024bd8ad61c28a0a0008fd203683260c893ea03980e23f38fae3778fe24bf90062a09496199ca0a0c983220c7800237f8dfa4e093de0e283ea15d859a19486661e28fda1c38fdd377c3260c794ae19e8dfa4f783e9315cace20092f62b5870a28280023f4808e2a584e658e97ae5298b5e0548fe220c8c662cd8c560428fca3778fba3ff829e5034acf1c28a0a00088060448ace3f1808e59d4acf20186de28280022b38faa5ab8ffe1f697fb02287ca5e0c94651056cb0c8831e60f56af20181121c28a0a0008ace3ea808a051815213680f23f395223f886de03683220c7955a56d882237a93825ab8f2233d983e40156af09181aa51dc93e0794acf20181121b7870a28280023f480da0c983220c78ace3ff955a20896ae51d8fe213a8d0209396ca3f380f25e08aba28483f22d98de22bd885a37d96be106824a61b578301f8b6a29798f95b2c80604480022828ace3ff870a1b7955a20896ae51d8fe20938d0213a8fd20c983220c78ada037970e2da8b624018a5e2bd885a171838a5af8dbe37d899610686c261b547701f81c21c280da282800216e8fea3738dc236293de56d8fce2b684da5ac93ea40180de3eb94765f58ff956dca0a0c9831e00083f20fa94666428aba194867a3f5900a56d8fad5abc8060008a0a2b38ffe556882201f81121b7870a03683260c8831e54881520518fe213685ba3f380f20e18dc24f783f20fa94666428aba1948fd640295b72e58cea52f555b02495331f294ff24d94412b3c806044870a28280023f4943e3f980923d595222bd8b1e3f88ace3f0543f21f86dd3d5c09252a4b0713a97812b3c2c216e98d11f6c87e208470b28280022c18fb61f68fe20c483060be82e23ff8faa3eb8fba382870a15d85c616585ae4018fda3f58b923d590022a38ace4bf8cfa6058bf637c86de2b48bb63c0896a3178fc231c99013d5ca0a00087da3f883123ff8f563fcc8724bd4f5728280021f68fe20c499163ff482b1f294411c2ca0a00087da3f883063ea8b063ed83220c78f560e28386016807e3f9870a4008a7a40187f625087b262394411c2c0022828b063ed87da3f883063ea83220c78f560e1807e3f9805a0e28a5e0c48ffe38282e23ee82fa3eb827a3f4832613a882a20094aa1f28ff21b78af63c68fc225a8a261c289a62da841a3198e063c089e520ac4ea2018ad655688293d5ca0a00087da3f883123ff82e23ee8fd20c9832236f8df63d5900213a943e20192f62b58102525c416107870a2bd8fc23358b6150fca0a00087da3f882e23ee83123ff8fd20c9832220086de21f8fe602494aa2bd8b1e106870a3f04f5721c99160104e533f98e4f2a689421f287f12b3c0da28283260c780022a398162ae8ada0fc8fcd1f6cb063ed827a28280023f48f563f394962b38e4e1bc900e0b982ce3ff8fae1f68dca39a875e4e38c6654c8cb2401900213696ad1f6ca0a0008fd239386f63f08ace2c18fb60c8831e3fa838a1f68fe63fc88061ec981e1fd8e524004ff3282800252a87ca2c794424008942394ca7a4014e4f2b3949609e8a0a0008fd20c983221d28e6a3728d2e3fa87da105841a50f8fe52b3d4960008a0a3d58fce2c18fb609e8fd203683260ca857651f85be16285a20c282da0bb90063f68fd63ff8fba3eb83562e486f253d8fde07f86323938e5234b8d36105821e2b38ff153dc5061a88535525c0022828f563f38b063ed8652525857651f85be16285a20bb90063f68fd63eb83562e4865a14d85063f754970008a0a3d58fce56d949653d8e6a53f8fe556dc65228280023f486e61bc86da3f6900e3f782ce0b68fae19c86823f5900a0d58b96141818a14f54ff0008a0a3d58fce09e875a5b28c6654c900213696c553dd49639a80022828f563f38b063ed827a3f483260c887da36f8df653d94fe106875a2bd8c6654c96ca56d90015b2c27a1d68a0a0008cb23ff82fe0c28fae3488fa954cca0a0008ada2bb90023278c5d53fc65209e8a0a0008fd21b986f21b68fda4038fde0b982ce0b68ffe3eb8faa5fe86721a096223f5900a05683562e5975553dc0022828f563f38b063ed827a3f48a5e2a08a7e40190022b684da2da8c66331875a53cc6f63f054972c18fb60c8831e3728d2e3fa838a29794961f68821525cfb219480022828f563f38b06525900e0b382da3eb86721968fd63f794f21a08c5d53cc3562bb8b9628e87b2201818a1f281b614f80561418379525ca0a0008fd20c983221bc94ae106943f6098ff11f6c3220c78b063ed83861f683893d5c27a28280023f480da0c9831e3d5865219e866e19f86563eb8fd64028fde0bf82ce0bb8b963ff8fba51f86f250f875a5038e6a3fc8dee) (ReplayFast.packedGroup 6 0x788fc60148c8632390021a48fe1078c052319815604e844e28280023f48462114846a3f88fce4008ada2d8970e2c7900631f8fc1014c156200804a04e844e28280023f48052118845211a8fe23f390022b6970e61a90063ea81e23ff943e3828fe60248a923d587ca1fa95765948b6a2c7879e3fe8fba3eb8cee3f089660598c5e096d90251a8ef5078ca0a000813a3f480521188fe211a900211384523f38ada5c39006012986a3ea85c605588020c8831e0c48d0252d96c60938b622da805a20880de2168b1e297839224c96be3f08dd23df8ffa2658bda38886c22e98fd61e685ca3f64053055804a04e844e28280023f483220ca8fc602381e24008a96054814a09e86923f884563f28fce2b6834e03797262d783aa3eb8b1e0dc8fc23f686f60148ffe33d8cea4018c5e4c1868256540530008a0a3f181e2400815620086de09680521f6425b05588021b7804a04e844e0008a0a3f1808e07890020528fd21a48fe21158fce03789de2a58ada2d78b1e3f086f60d383aa0dc8fda2bd8fca054883e04c83260c8832a3ea8316382825a1a790064c193fe38e8d2e109810621f8d563b78a891a7ca0a00081e24008a9604e844e0238fd21a48fe21158fce0d383aa01381562b68b5e21688565c996962fb8be22424693012813a113808e052815205584f320082fa58c80f21e19695078c08e05588021b78002282804a04e844e3f484723f894b60834157012813a1138a0a00088064bd81563f881e23f1808e58e8152105d0020f8c3124e941e30008a0a20181563f8813a1138fd2114846a3f390022b680e61a78a1e557404b04e8a0a0008fd2044803201288064bd81563f881e23ed845211a8fce40089da5e8831220888663ff41e30008a0a04488060558fe20428fba4bd804600c80f604e844e3f483260c8941a58e8e4e3f6900238e86fe2c298d5055c13a1138a0a0008fd211c845611890023f38fc60398dc504eca0a0008fd203681e204e8fb60558fae10583e2044810a3ec92f63ee8d2e1bc8dde0a08e6a1d58fce62d8672196857616f858a3f58fde4018fda2e4835653d441707880022828692400870a3198cb232a8ffe4018fbe24e990e20143e304e81e21d080022828692400870a0f88fe6024814605484f203988061b7955a08343e3078800228286924008fd20f88dbe37d98f2220987d0f8c13a3ed800228286924008a7e078870a3548fea5b2947e16290063f695ba6219895055c00228283e23ff869240081561b788023fc43e30008a0a1a4900205586de20095d64bd415704e81e21d080022828692400870a20288066388112051815203784f104ec13a1b7800228286924008156083c88a3ff415704e86de0008a0a1a49002201955a637413b02381e21c28a0a0008fd203688024bd813a054815604280e60388fba3f38dde3eb413b20092f607886921c28a0a0008fd203683260c784ca3f383e20428fb204e8fba37e8dde4f78fae51983f20fa8fd62ae90121948b96263820e30d81863198faa51f828e50343e320092f602381e20008a0a1c28fd203683260c781460388fae377867a40383ea3788df610586d61b98fda0dc81b201588f609c41e31c28a0a0008fe20f8878a03881e23f1808e52441e31e288024bd800228286924008fd22758a0a00081e2401878a3f8869240098da2b38fe61ec87f5078c3e20008a0a1a490020c8831e29e8d4e63681e1353c00228286924008fd21e288024bd89d76398dbd1e2c002282869240086de63886de20183e20008a0a3f88692400870a03683220c7878a3ed89d63f38ac237a9382353900629e81e30e2857616685c616c8fda3ea81e23f54d4f28280022b38e51275c4d2580478b20181120008a0a3f8870a40743ef23b8bf50f8c0022828fe21a490021c283e227588050f8c0022828fe21e28dfa4f7870a03683260c794120fb84d204e8fce35383f20f88ffd504c002282869240088024bd878a37f93826368dfa4f78fae1c280da0c9831e05484d23f383f20fa90122ae86521a18fd62e5814620c8c3633c93a721c8ffd0fbc002282869240088024bd83ee199c86a20843ef28280023f4878a37f948e00c80460428fba3938fb60128fae1a490021c280da55888360fb8a9a3f386664014e4f28283220ca800250697963f6857618286fe3ea819a1524c57044901d2e3c09239387f61ec88052b3c00228286924008a7e0c8831e0e3805a01f94123ea478b0008a0a1a490021c2878a0108802275c6de63781122008092054814613480f11e2c002282869240093a63f4470f2e58c351a4c70a28280023f480da0c983220c78ace20092f63158fb61c3805a02488221e28fe213a92fe5ef88364018fae3f38a82199838e1058dc21b593de0fa86521a4879633b90091e2ca0a000870e00d80322b388024bd870a3f48fea36f8df652b841640386d61bd82722758fc11c3cace20092f61c28a0a0008fd203683260c7870e054814613a84da0388fe23f38fae)))) (q (q (q (ReplayFast.packedGroup 6 0x2458ff9199c09a5ea444b0259419110cb9640644171a8850d0fec07a20843f32b181e10faca8e5cd43e30c9831e120867e0fa41e30c9831e07843cf2dd8521083c3923e48521078c0c60fc41631bd841904ecad254940bf0c9831e19e80bd048d36e0e140db1949789012c8ce51e403f00f804a0368a0a0c9831e000900204381223ea808a058844e12e84b21298fe23ed8fce08388064bd89520f38ffe0c281463ef80e220c813a3eb901219e94460fa900637a938207843cf08392f6000803e2828695083c002282804a05884a63f384b23ed84ba3f8844e0488faa00f900203688020f386de2b08dea4e083e1058c1620008a0a0488faa022804a08395e2201420f000803e282900220086de01281223ea808a520820d0f8cd521628fda1f4977d0f3ca0a00081223ea808a00f900229f83f9078ca7a16f8d51058c002282803e40081223ea808a012810e05892f6054830a4e94163200814a05482ee03c4123012800228281c2048857651f8fe212e83ce3ed85961718fda401837605880362ee950d058c04a0438a0a000812215d81c251f8fe212e83ce3ed85963f683761c6844a00f85c640185ae3f584420588b2e20081e21b741632ed8cce15981621e341e30008a0a012810e070812251f8fe20788ffe00f888a40043cf012808e093c36e5e54123282800204886de00f9002083804a0008a0a0f88fc612c810e023815209e952e0938fe204883ce3f6803e40083220ca95720bf8fba03c86ea066834e15294ce38f8e422978a9e2a88d8a3df90062088caa24c8bde07288de3fe43e30008a0a04886de00f90026388002282824e3f881221b788060f8800200f8a0a400848e012810e03681521298fce2b08dea4e0979a35483fb3f98a7a1f2900625094410f8c002282824e3f8803e400848e04886de09e83e240382e608343e30008a0a0938fe204886de0f38fda00f900201280da0c8832a1ba819a1528e3a38c8dee3978ac23488fce5848fad093c1221b78a0a000803e400820e04888061b78a0a000803e400804a6389485048c04a043800200f8a0a40088020fe84ba1a48fae0f88832105955640795f2024803a3ed88222258ffe51c81224018fba09f824d105c3fa20092f6282800200f84150f8c3fa20092f6282800200f90020f88666012469301284ba0be95650fec3fa28280023f886923f1804a043808e12c815209e800200f8a0a40080da0c9831e54b95360388fce3eb848653e46930fe88024bd8a0a00083ce3f6803e400804a03683260c8831e0ca848e21a8fe602487b257898ea3f3900629e8d5204e8dc236f8aba40493de38c83ea5199306194865619e8fd63f08fde3eb8b96566466712e93e90fec8024bd800200f8a0a4008666012810e000803e282900202487b263a900632a8ca63f881e23ff43cf000803e28290020f388024bd95d64e943cf201804a0008a0a0f38fe602487ca54743cf1b7800200f8a0a2209001078c04a12e94b505fcb7a4c241631ab83cd04ec3260c78486379936500fc03e2a5808e01284c22ce8a0a0c7832a000810e54b836e53381525e5835228a834e09e85763f597262d78fce31987862c88b263f88fc220192f619b880a0388fae04e86fa1d48e66389851e05f8ff904ec66e09e80da28283260c7832a000900e0b982da3ff8faa382899e058851e38a8e2e3898dee34d8f0239983fa08496161d48aca1b88f36364820100fcfb6012810e1308a0a000813a3f8803e3ff81e23f9809205286922018b2652a4693024804a0368a0a0c9831e00095e220b80e23f398ea3eb847619e90060fa93ba4e341e30008a0a00f8ffe50f8002282803e3ff880221992f500fc002282813a3f8804a04384c20788b260148cf640185be1a4815200f94e91a4c04a0438a0a000827a0bf830a27a8fae3ea886209387ca3f941e30008a0a04e8fe201284c22018ad65ac900616f81e209e82fe0c28fae3ea824e111d8ca3f9431724d9015093ca0a0008a8224c8f3a58841e30008a0a04e8fe216f804a04384c203683260c8831e05493ea016809203880e62088fae3f38a8219e8476577839104eca0a000813a20181e25bf8ffd078c13a2018a0a00092f6219981e3f9413b282800201284c22008b261b780523408ffe04e8ada2d78a921f6413b0008a0a01284c22c980523408ffe200810e04e82fa054803a055c712111413b1b7804a04384c2282800203c814a21f80923f940532d88a122d9404b28280023f4813a113804a05588020148c660788ffe0c590021a48fb611884523f88fce0c48ada0938b6a2d880de2878a1621696be26586c2192c4021e58c2e19283d11a4c002282831640081e23ff8052319815604e844e3f494ba5c98fe22b684563f343170008a0a0788ffe055813a3f4847211a8fe252e8fc5078c05204e844e28280023f481e23f1808e0c5900211c845e3298fe23f390060d387210c5c3163f0800228281e23f18052319815604e844e2a58b1e2d943170008a0a) (ReplayFast.packedGroup 6 0x2c98b1e3448fd23f085da3f687021c941a300f80022828fa605893820c8831e0e1805a01e882a3f940bf058938228283220c780021e280be3f38ada0fe81a22da8b5a11384ce3ed83e22018856101900615296ca0e18fe601694fd101c78a0fe81a20f8880624e84450f8c00228280be3f38ada0fe81a22da84ce1b88fb5068c3fa1e2803e0008a0a3e981624e08cf640183e220197e220881a23ed848a5b241a3101878a33a8c5e0fe83e220181a23eb868228280023348fc20ca832233d9006058948e15293063f680be3f38ada389831e133834e3448a3a1738b6e2b244071e28cea31783fa0f888060688fae1a08a0a0008cd23f0832a0c88cf64018162523854a4c18fda02f8fce389831e28d8ffa1b88b723f185221338fd61738d110fec03e0008a0a3e98a960c5848a3ed43e328280021e28cf6401803e3e981624e083220c7854a0f88fb612296ca0e18fe601695310f8ca0a000878a3348fc20ca832233d9006058948e15293063f68c6602f8fce2b6803e3e989d6133834e3f48d122d7846e1bd85e62bd8faa0ae98b1068ca0a000878a33d90063348fc233a8c5e31980be3f38ada058942e52383220ca880226180ea5458a3628687b23fe854a20886e22dc891e4c18fc62f48fda1338b9e0dc81be0ea8b5e10180322cd843e12740bf1e2803e0008a0a3e984820c581a202f8fae0fe86de2008ad64bd83e202b953a1ec8ac10f8c03e0008a0a3e984820c581a202f8fae1e283fa1b789862b583e10fec48203195b50f8d4660f88fd64028cea110431700f80022828fa62a583fa3ed41a30c58dee39a8de23918df600f80022828fa612081a220192f61b889c63f18bee2b39725068c31637b8e6a3788e4637d803e0008a0a3e984821e281a22fb871a2d64bef00f80022828fa6120878a3198cea33d8c5e401867e152875d275cb264ef49c700f80022828fa61e2827a0ab82960ae8fae4038faa06888061fdc9862cb41a3282800200f8fa60ae8faa0a5900e06882ae3eb827a0c9832a271812609c826e1b581fa08196823f7431700f80022828fa61e28a122898ad61b78316275424f12d824d1e2c0022828ffe1fd878a1b74bb72a587b21f393a11b8c03e0008a0a3e981624e083220c7848a0fe86e20e1807a01d8fe66158fa90fec1624e083220c78a5e2a483fa0e347f728280023ff803e1c8c88e3e946e3282800215d85be16285ba16890063f68faa3f58bba25293f915ec9421a8454b282800215d85be17085aa1648fc63ea8fd63f680965344447058948e28283220ca80021118fc21528b9e2ee8fda1bb854e15d857a1b8454b0588e26282831e0ca80023008bf215d8b6e2e48b8a3f58c5e19d8521111c7d2058948e28283220ca80022c789ce2ec890a3008c6206581be15d86d61528fd9058c03e28280023e984461b78162275471b2c98fd20c983222bd8b1e53c8419078cb263f4416311186de0008a0a00f8fa61c8844620187ca0008a0a1c290020788fe200f8fa637f83260c8893651080320278fb626d848a2188af62c78b263f081623f444470008a0a1c290021c68ffe1fd84452cbc9be24f89f52c2c7325b64acf12d8b5a3f48af64c047db28280021f6471b00f800228287192b2c5223f54ac321b88211c8c88e3ff41e30008a0a1c2900200f8fa60788d023ff87220008a0a1c290020788d023ff878b00f871b1e28fa5083ca0a0c8831e0ca800219486ae1af8fd631785b22dd820d078c002282870a40081e220092f61c68a92208803e21b8fa529fca0a0c7832a0008e9a1048c5e19486ae3f585b20f347f700f80022828fa6200886e4bd47db2478ff91c6c71a3ed87f60008a0a1c2900200f8fa637f8b5a29f8b69078ca0a000870a400803e3e981e22a487da20841e31b7871a3ed87f60008a0a1c2900200f8fa637a8b6a11384d60788fcd2a2c0763ea4a7f2bd844e12f93023f447f70008a0a1c290022b487f631749eb2178055275c88620841e320581e1254c8763ff47f70008a0a1c2900200f8fa637a8ada2b58fce1b7847a0fc47db22186dd1e2c80221d92f51c8c88e1b7471b0008a0a1c290020c7832a13887223f3878a1c48ffe1f68c6633b8cfa3358c5e4018fc21a4871a5068fda2e987f615d85f23f58b761a2961d1fdca0a000870a40084e21e287123ff87da33e90061a4871a5068fda2a58d120d48fd612b8fd216187551c6c03e0008a0a1c68fa51f6c002282870a40098621e2c00228287223f3870a40084e22a5803e3e98dea0c9831e2ae8a2a2b48ad63448c5e1b785f2031919a3f547230008a0a1c290021388a962b6834e1318d12401857617c85da3f58fda1c48ffe1c886923f498621d5c3220ca8c6633b8cd63178fc22dd87022e996562f4472300f80022828fa61c290022a5834e2b687123ff94ca1c6c09e22688211c4c4e25e144c72a7834e18384c6344470b00f80022828fa6224887a61f46e35528fd51a8c09e510469f03b8e991a5c24203b46932828002)) (q (ReplayFast.packedGroup 6 0x45a503f00092ed40ac0024cc501f0009271406c0024d55013000931d403c0024d3500b000926d401c00246b5003000935d3ffc00249d4ffb00090713fcc0024c84feb00093593f9c0024d14fe300092b13f7c0024874fdb00092f13f5c00242f4fd300093513f3c00243f4fcb00092693f1c0024d24fc300093293efc0024194fbb00092553edc0024b94fb300092493ebc0024354fab00091bd3e9c0024884f5700092353cec0024914f37000923d3bdc00248b4edf0009241394c0024744e4f0009179391c0024334e3f000908538ec00246e4e37000903d388c0024784e0f00091d9382c0024724df300091dd37ac00244b4de70009119378c00244c4ddf00090c1364c00244d4d530009125353c00241e4d23000913d339c00244e4ccf00090d932dc0024344cb30009101321c00243d4c6300090e9317c0024384c230009075300c0024844bef00091f12b3c00247d4acb00090b12b0c0024244aa700090292a2c0024714a7f00092c9282c00243949d700092b5272c0024af49c7000922925ac0024b3495300092d520bc002448482b0009251208c00245447db00090991f1c002413478f00091f91e2c0024a3477300092c11d9c00248e475700093351cac002475472700092611c8c0024c5471b00090f11c4c0024c3470f000925d1c2c00242946e300092ad1b7c0024a4469300092991a3c00248946630009049178c002463454b000924d148c0024a944af00091b5127c002467449b0009195112c0024614447000908110fc002469442700091a9107c0024a8440b0009311101c0024cf43fb00092e10fcc00249943ef00093390f8c00241143d30bf83cf037814d0e0c002108842611583c10cacb723268eca5178f6a0c9ca422f4432307488c6071431f1bd8b1210843172a987c50b4c8d62f7421f4e18385055c032055420f1068e3615341b30ba89ca1ca41a304a805502fca9e02f8ce60fb41631ad870d03ac30e06a893e1aa40c7338950102fca9e183950500fcb8a2ec8cb62fc40030008a0a00f870a400407b10384a20f4403f00f80022828fa6058942e4e083220c780be3f880c62978a122878a922a58a8e0c588223ed9006113847a11987da01e8fce3f483920838576171859a1008faa3f696ba0dd878e55b8c6633b8ffa2e78bca2dc8c5d031c00228280be3f880ea4018cfa0318fc6138817f183817e34440c70008a0a02f8fe203a9006031844e068803e0008a0a3e981624e083220c785761848a8a0e141a3282800202f8fe203184be03a900633e803e3e981a22d681b220092f62cd8952282800203a90062ec98ed06cc00228280be3f880ea4018cfa0688b5a201885a06c8ffe24e8a0227c9506078c30226541b31b7803e0008a0a1c841a30008a0a02f8fe203a900633e8329031c00228280be3f880ea4018cfa00f8fa60c983222da8052068813a2b68ad60788af63f48c5e3f388061b7885e2168b1e03183f23f08df23788d3637d841e10680fa1b587024038fda06c8272178827609e82d20ba878e07e8fae3ff865225a821d0caca22601417f28c980503ac00228280be3f880ea3f184e204e8c5e05f81623898a0a0c7832a0008d120d4834e3f58fce2dd868a14885b61618faa1128fd903ac0ea00f80022828fa605893820c8831e0fe8fe60ac8faa01d85c60e142b30269739068cb6a0148ad659b417f0588e26282800215d860a17c8faa3f5817e3fe40eb0008a0a0688ffe1a480be3f8803e3e98162389831e0ca844e0788b6a33b8c5e0f88fd203a847a3f182b215d85f23f5868a0f342b30588e26282831e0ca800234484ae0d480963f58faa1a28b7616d852103ac44e0788b5e28280020688ffe1a48b6a0f88fd22c992f620180be3f88cd63f08cee3178c66058942e3f384060ac840a0e08b763f586ae0d580e90e0cbca0e08bd1102ca0a0008b9e2e98fda06f837654342b331981623898a0a0c7832a00085761dc80ea0d58fd62dd85221a386623eb840a3f740eb1a4803e0008a0a3e981623898a7e100882e03a83ca28e8fae3f78b6e0ac896e19a8c0e4e4961a30844070008a0a3f3803e3e9844e0788b5e3f48b2620180be3f88b3a058952a3f1849a0db975a1ae834e38383a601680963eb85763ea82b263343e3113800228280be3f8803e3e984661168fc63f3834e344857617685f23f687563f541e3113800228280be3f8803e3e98a2a2b68ad63f3880611e845a3f18fd23448b26598876601441a30008a0a02f8fe200f8fa634081a21138b6a0148ada2b58fce201845a07841a30008a0a02f8fe200f8fa6058938206885760f88fb6171859a3ea8fda0c381a60fe8fe624d809a07c43fb0c8831e2a0807a0e343e3138871228a8d11068c00228280be3f88d02058948e4e083220ca83fa20181a224d88220f883220c798350fec00228280be3f8803e3e981624e083220c797e262b88223ed807a0e141a30008a0a02f8fe2340816252383220ca81a20f8cfc613887120148a2a) (ReplayFast.packedGroup 6 0x1c840034168f5600096a6201840a070871a1e0869216898462728a761ee807206a808a0ce88661c4893e0c281e606480e26248986051844e27d810e0e689ba4588dd23fc8b160d88ba2296478361189ca06a808a1e08dd51f9ca822f541c34168002070818e1028f565a988061f989ca29087222ef86925bf8dd52efd6a62018f5629087222b587e62728a7601a85ae0df833a2ef839a113846211d916239480e64fa827a21987125ac90fa24c8ff62788c6632080522c88ff12efd6a62ef8dd721987112efcdc25008dce36287422018ad63d5816a0708f2614b8b6e2ef90fa24c8ff62dd827a42890112efca8e24e8cf65ac82162d68bf2130861a2ef8b35290d6a620183821f9c06a16b833a1f380923d487b25e892121f987121fa872243e890e3298a5e2788ff609e82920aa904e58f8de9278cd863638dca3df8bda18aca42462436f0d8836d069c5ee069808a56e862a07b436f2c586f21188a5a39c874d000cf560db800212748b725289e2544862b0bb8191000d6a6201871a00084e61c898460e0c86a27240035a9880602380020e091cd140d1961c440035a9880614086923d580020e0c30a1c4984646540035a98ebe3758ea606a808e201815227880f6042810e43e904e45885aa1bc862a179870e22d91d64668e6a399800234b948e2ea8b160da838213e854d475ccae3208caa1c48ff21c8893e50c51cb19c817614b519b16a91d61d4872219c97b637a48b7201828261d8de918ac08e5e5450302384de0c1860a47397950dbc1c206396a6416816a0db919a127808e1a485a647292163fc88b63869636272806e48881d635f952a4df9402399886a1c88a962b584e62d7921e2cd98be53295e202b80e20cb8e5237a866e08487525ad851e18a8501488d6a61028b0e58d89ca0239216169890e24a89321c490fa3c9975e41386fa26a921e1d48e6e3978d8a3e581c6313819a2e7870e47bc37247b521f3198c8a4098721486c9ca48490f9485c2a60a38dea644904d472d6a658d89ca472871221a87222b584e63349725472d6a658d919721989c9409cad6408c4e65c94f2719486725b38de9328c1c6075819652246ff3329819117c67632887510dbd05a05a849e02384de11786fe472815209e8312137808e20196a658e941a3c9904e1c3872245887120db979618390fa29891953c9d02621c90211bfc45e0439161117c4de023880648580f6011810a58e941a5e585761838f260ea834e5a9904e1c390fa1028722394819a1bf836a2ea8b1611796713c9d6a62978aa2413870e43e840a272819a1bf836a2ea8b161ee8f25485d6a6201808e13781520c4871258e88721c8481f13483d1086c2122078219484c942617520f0de8055482c6e611b9405481c6ee323940547fc24610341a306a80960db81a147ec4ea61a51f711483be62751f30db810e023805547bca9e4fd51eb26d91e72c9812a646485303d8af6214991a5a951e30249441477cd8637291a5476cad25c951d732a9665474c30a0794adf32e8add472c2e257e51c72a8939d470c09e46451bf1248ee91c5c71609c51bb0d58a3927eccf226289f946dc9b653b41a31f481a146cc93e0b7943146bc6e60da8421157c7d204489b6015855e24251ab5708bd9469c36229d8395468c9be06d8909467c30a45b50572009055466d36a5a940bf2e2860e02f519724b8ca6528519306f9741463cc7a589518b29483911ccc7325b951872fc8a222d6518324e98b945fccaa1648bd930fcc3e3b48f9d45ecbf645dca222da517302397411cbcaa202783ad082c27209b815208287161cb425332085c21bd825117dc1aa5ea81e617d819145bc9b624f8a013ccc9b624e82fe2804ecf1708f31078ca0207889f1000c0023b34ec30008ec1001c0020014d0b0008d09142c0021424ec70008ec5343c0023434a0f0008a0d0f0c0020f0516b00091e9459c00247951130009111445c00244551630009205457c002486515700091ed422c002422508f000908d42ec00242e515300092d1453c00249e514b00091fd427c002427514700092d942ac00242a5143000920944fc0024b7513b000918144dc00246c5133000919144bc002468510f000910d449c00245f511f000911d425c0024255123000929d446c002470510b0009109441c00244150cb00090c9440c00248550b700090b543fc0024cb50fb000931943dc0024aa50f300092e943ac00243e50e7000920d42bc00242b50e30009325437c0024b150db000934140cc00240c50430009041416c002416502f000902d414c002414503b000903941ac00241a506f000906d418c002418505f000905d13fc00213f45030008501435c0024a050d3000927d433c00243750c70009189430c0024a150bf000928942cc00245950370009035429c002431509b0009141424c00245250870009175420c002458507f000915541ec00241f5077000914541cc0024535067000916d413c002457504b0009171411c002))) (q (q (ReplayFast.packedGroup 5 0x2dd85aa1d48e623e3881630941eb1f4874209e82ba0ab82960b1871a37a904e1c481aa24f89d246c81262cb826e47a91a209c822e08181ea156873d489c002487401b1d78e6a3998d6a389852e003801a4fc47f709e82ba0ab82961c68dea1fd904d486c05e48652232e88b0e1be8c82313521f20096a61c2886e21d89ca6328711486c92e3fd949a2f4521715d80c626551e3168838629183990ffc33e0ff51d72b684aa2d751d302d84824fc519b2b48cde2da518b1398b5d0ffc66e0ff518333d90253c5cf7638bce921f74c5358a875d2ffcb1e0144beb2c98bbf1369579290c9b6460492b3148bc11e0cb323168f2114ac52a3458e2d160c30a51d400300088023c587d61ed905a45187a60448782127808e1f491921c38f5646287222a584e6052815202b827a2908bbe160871a0bb8bfd160c16a160806e34695ea35f892a071871206695724134bbf2a5832e0cf83b63948ada28e8bea5c94a4302384e6054827a05280ae2a587a61c38f5643e85862ef871a05a806e24c95ea0cb833e2908ada3944bbf0c28bbd462cf16000880222091453c9ca4e29585513c5c0020448782127808e1f491921c38ea63a0883e27287be2a8921247891c654690fa24388e624d8946289840a533991a1c4871a4588af629087222988ca65124a43139972605483b61e1861d1e0c40a000905a3d5833a20091461f48f261e08722290869222089ca02491e253f890e25187121c6816a01a8f15290c7d220081123c9833a4518882272809248491e253f90fa24388e623b89461c485b21c68ca605a806a34a89e2328916209e95511e0d05a00087d23c98f560ce88024518112290869247e871a05a85ae01a87820e48dce362918a27287a634580ae03397f637a518b04491fa1c687d20249212478952243e890e09e8ff5290c0021f48f261e08a413c9ca7229d92191e0c80245187d20d983621c3916206f8e0247a80921e04a43000905a3d585a20ce8ebe355811220f8132290890e239991a2c98b1e4588ff211886f60e28dce36f8dca3628df639a831e0418dd61c4893e24e871a43e806a0a38ff5375cc8e0a78759290c0024168f56168833a20091461f491e227280721e983923708a422efc87e1c44a43168833a200914604491ea4588462290970250980ce3948dea296c4da0f44a43056816a1c6808a06a91d11e0c712070c87e27240035a98806070871a61189ca00088661c690fa252984627287120c2976221a974a) (ReplayFast.packedGroup 4 0x1f283fe04e840a3fc90122e88c6a2dd845a340871225f871a2b8c09a5e0497f16d82be486445b1028a921f28b662da8af62c98a262b691624e693a2394871a127845a16d836229c9591156ccfa1568315253c88627248171fe96a61c486db340830e45b45ab4899145156ca262da43ff2c78cd6014426733d894d07ad226000905a3d5936a5a8870a07a821b2238711080c05e01982021c689462724203016806651089c907ac80607a936a5a880ba47a89b6458846e2ff8dea05d8672080871a24f821a265901227c89f625f8c6633d82de08890fa413937e16a8e6257d421b19c817626d80ba33a89f225682220ff8da1080cbfe37a867205d91ea458846e07a8ebe36596a2169805e15690120ff8d863688e6a071821a1d282661b682010ffccea02e8dee221881627283fe5b18ae23944bff47a916211b89b607a96a208b871a05a85a6017855a4048cea26289fe27c82d6243904e07580fa360455b01785a605a91ea45889b627781ea3af8ee25a880ba1f486761568ff2214ccd22ff455b11b8c761bd875e39a8e6e3978d6a3628f9604d8ca203e88522e789ae313422f47a916226d81ea24f82f645b943227d8c6633a8cf63fc895a40490fa1bd8676)) (q (ReplayFast.packedGroup 3 0x2ddc90a09c871e2f047cb138849e018844e1f283620874b6715d85b216b857e43e871a116870d1f2c4e2127806211387ca22387125ca82ea03e904d1f2c88622389ca08bc71224d91b5080c5ae075417710281ea11380024168b66127921e20187d24da833a5a8870a08091e237387ca223816a05d87121c6822e37a4b67000921e201936a1f496a21c2888e1c48886272894f02794fd203cbc224247cb02e880e34545ab2ee91ed14ac17602c8529156ca8e59e445b2a38cfa59e41eb000905a07a85aa3d5870a1a487fa5a9894e1f287d62a482023a98e821ef855a43e8a92) (ReplayFast.packedGroup 1 0x201844e451870a02e8692138849e0ce80622d984be45883621f2838609e8dc2205871a05a82be346822e1e989c9205c88e2054bff27496f2))))) (ReplayFast.packedGroup 0 0x5acf5607a80024168176487840a))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,47260244),(1,205316),(6,81273430776951519302216759386629),(11,7748586372967960581),(15,17557489045720),(16,105550),(18,1776727702492177851777592),(20,34423037104),(30,2180199207077634459788),(47,34022458025),(49,8918788485787832),(54,6802699949735485),(58,30249669273),(72,5064019610049202184),(75,4006492920516525718),(78,17418435003056),(85,4294229547231038601),(88,9024617015509685),(90,63268948),(95,9024341593645225),(104,27829031577),(105,8775776666202769),(107,17553717554841),(108,8987502710697102),(110,15487834341006),(112,26869016653),(119,4439366595265245846),(120,4620567971929102529),(125,12665898739848),(128,2584131304981692426248),(130,297643186291849625917026802824),(131,285826526601979330624771110),(133,8777708608008376),(134,30086830609),(135,4919904421973346312),(147,16586135917192),(148,307639377355910267760027656),(149,4564868903552231564),(150,81287159603353500589534761202196),(153,8777500301310105),(172,63279769),(180,3470297993334291204664),(197,17143550546628),(199,2787749812204392434702),(200,5047026106874735624),(201,3470297994161211355192),(202,302803812915831054704865300),(208,20073078083621),(209,20073078082052),(210,8598273987531412),(219,81275967282946493836590971638303),(224,26873210959),(240,40012109867),(241,8777708609847992),(243,6204359473177230),(244,7928601608790670),(248,47737860),(249,2953789297323547836445),(250,8918789696620708),(251,62972006),(252,47762486),(253,16591645672109),(254,53529676),(255,17555867402928),(257,65073254),(258,52308),(261,13012456269485),(263,50383936),(265,32256352296),(266,152393391283941829856754288368776),(271,44092456),(272,9024617015503517),(273,22586347536),(274,24471694376),(278,8777495996362393),(279,2953734268966408317472),(294,27424495656),(295,44083240),(299,34135407656),(305,33470896809),(316,2226568443592515590792),(319,41085855795),(320,30117242959),(322,199172),(328,32262643776),(330,280792428536787985678733317),(338,25817546806),(342,9024342799249049),(343,2079157114273099489928),(345,8668643539643046),(348,8777157636614820),(350,33473006761),(352,7927017971458696),(362,17140188795528),(376,25813876776),(381,3898195421212783240),(394,5336455984718301192),(402,317525520959403379320046307488),(403,33735662763),(408,50364420),(409,27026079897),(419,25817022516),(420,50374720),(421,15214427054221),(422,4492388481533036692),(423,2337194865321896392848),(424,29043821737),(426,7613109955015318),(430,14113442189981),(432,17413458721421),(438,16591647244953),(439,27430787136),(440,33873262656),(447,8989158842417880),(450,37791760),(451,47753270),(452,58769492),(453,4005999924976888974),(454,39888920),(456,62971988),(457,30112530486),(458,30109909036),(459,13837355273380),(460,2079264355548810257038),(461,9024754723417775),(462,8984062307675278),(469,34150087776),(473,30112006196),(476,30117249096),(480,4331880198665231520),(482,26893914176),(483,26889195566),(497,52465668),(502,26881331216),(505,3470171787816239132713),(507,7226635512525448),(508,15971962424465),(509,7930582504063505),(511,103062604),(515,4584398230453316758),(519,7929769839895182),(520,26885001246),(521,17141399371929),(522,26891292726),(523,26884476956),(525,14113442185361),(532,17555872128688),(556,7709486782480),(557,4491930050003280520),(568,7732264681755412500),(586,17694256389814),(595,30251781289),(596,34143796296),(602,33338486856),(607,605581067610858205749765),(624,9024752978075296),(625,26890768436),(626,52471880),(629,27432884296),(630,4348696123184063112),(632,680021891438372860352284680),(634,8423316479618184),(638,4565574591384469661),(642,26883428376),(643,206950),(656,8776398367452822),(662,8494918816572046),(671,32264740936),(674,26888671276),(681,37756932),(684,3921808586737144041477),(688,24465402896),(690,32250060816),(691,25815449646),(695,8989433310568617),(696,52792473),(700,1140271225443403915678344),(705,8777502048748177),(706,4059690452150725774),(715,15491452190361),(719,310076423536460699762978836),(721,6633810031208864304),(733,615307514738665342621265038),(739,65376913),(749,32400315049),(751,16593398618769),(762,8495404421044881),(763,24473267246),(766,9024343483199672),(767,1173142872071914156534926),(768,32257925166),(776,20438855696),(783,310085877745634475672898598),(785,310085877745068840146984992),(788,309995626003514925958316044),(789,14250880090257),(791,25809682456),(792,27420301336),(801,30104666136),(808,1324535570891394305501192),(812,33325903896),(813,23393754136),(819,24467500056),(825,32253206556),(834,201220),(835,203268),(836,15967660888740),(837,7730571974458478597),(838,7514399192344694789),(839,251872813299898375226017800),(840,33326952476),(841,5786284950984870917),(842,1182630877038236160520),(843,217903),(844,103849036),(845,219933),(846,106208332),(847,221001),(848,7444105913450662950),(850,203529),(851,20975728656),(852,27421349916),(854,209679),(855,155409),(858,217873),(859,219921),(860,251820820898820601420976133),(861,207639),(866,219929),(868,40946716),(870,309920068175959094151358476),(871,3848402202825174845460),(873,158763964664843500409294176287),(874,302803674438444645644249100),(875,211743),(876,209697),(878,205605),(881,8491551565357708),(882,217897),(885,2953770297763427278879),(886,157483),(887,20977825816),(888,30105714716),(889,24200112156),(890,40937500),(892,32257400876),(893,211759),(896,6979104865329800),(898,27425544236),(899,45141036),(900,203571),(903,161589),(904,33331146796),(905,215861),(907,7659784598357313544),(908,211767),(909,45111300),(910,23398997036),(911,23123220496),(913,23125317656),(915,23129511976),(916,45131820),(917,9024340660154528),(918,7929152707572360),(925,199519),(927,203591),(928,205639),(929,207687),(932,217929),(933,219977),(934,8914932665239692),(935,106994764),(936,199252),(937,204884),(938,7588149493679556628),(939,7642192689208002580),(940,249440794308314208422596613),(942,7768293478774376468),(944,199270),(945,203366),(946,7516091899641628692),(947,3470171717243487945241),(948,7588221101526518822),(949,7658514380420550661),(950,203637),(951,32259498036),(953,207711),(954,2731995248130349347336),(957,27427641396),(960,220001),(961,8918789695582392),(962,221025),(963,280906061057376106308440069),(964,15966585309241),(965,6795093469902178312),(966,16588423661704),(967,310057506508922745335083046),(968,34418833568),(969,5588092415683620374),(970,8494304109613713),(972,9024340657781393),(973,47238196),(974,33333243956),(975,4257778537476471441),(977,15491735306369),(979,217969),(980,30252831377),(983,16591381172932),(984,2731993206473352028680),(987,8175374326646920),(988,8777502049813193),(991,221049),(992,8776399567794833),(993,3847372704584016334853),(996,158505),(997,211839),(998,5354435686350752806),(1000,221055),(1001,24474840116),(1002,24204306476),(1003,24199063576),(1004,33870116916),(1005,32265789516),(1006,27428165686),(1007,62971908),(1008,32271032416),(1009,33348972656),(1010,32260022326),(1011,32252157976),(1012,34154282096),(1013,34129116176),(1014,34144844876),(1015,34136980526),(1016,34141699136),(1017,66649190),(1018,34156379256),(1019,8773368391479958),(1020,66649172),(1021,2584727012410162155525),(1022,66649092),(1023,34139077686),(1024,34157427836),(1025,33330098216),(1026,33333768246),(1027,33885845616),(1028,66123860),(1029,31195239108),(1030,33887942776),(1031,33870641206),(1032,17624594469521),(1033,17624586343057),(1034,33881651296),(1035,39858180),(1036,40908804),(1037,41434116),(1038,44060676),(1039,33876408396),(1040,45636612),(1041,32253730846),(1042,33864349726),(1043,41461790),(1044,53516292),(1045,53779460),(1046,43012),(1047,58769412),(1048,52228),(1049,33327476766),(1050,65073156),(1051,66123780),(1052,25811255326),(1053,23395327006),(1054,21244165136),(1055,27421874206),(1056,30106239006),(1057,34132786206),(1058,23391656976),(1059,24196966416),(1060,24469072926),(1061,25807585296),(1062,22590017566),(1063,27418204176),(1064,17418433174176),(1065,21246262296),(1066,30102568976),(1067,37800976),(1068,41471006),(1069,33323806736),(1070,33860679696),(1071,32261070906),(1072,30113579066),(1073,25008567336),(1074,22588444696),(1075,25004373016),(1076,27429214266),(1077,48801850),(1078,66123878),(1079,52481096),(1080,58772576),(1081,45665326),(1082,39898136),(1083,8492100783514248),(1084,33339535436),(1085,33336389696),(1086,65073236),(1087,33344778336),(1088,33331671086),(1089,33862776856),(1090,34131213336),(1091,22589493276),(1092,23126366236),(1093,23394802716),(1094,25814925356),(1095,25810731036),(1096,30115151936),(1097,23397948456),(1098,4402316764400404628),(1099,30108860456),(1100,26887622696),(1101,33866971176),(1102,24203257896),(1103,30118297676),(1104,30110433326),(1105,53520460),(1106,27426068526),(1107,26892341306),(1108,33875359816),(1109,24204830766),(1110,5351967408485046280),(1111,33868544046),(1112,45656110),(1113,33868019756),(1114,34136456236),(1115,17622439379097),(1116,6979104060023438),(1117,17625132683440),(1118,4620463864476168368),(1119,3470171787612232122935),(1120,8777500296827537),(1121,4620463864477765848),(1122,8495820645159569),(1123,3470279979556409225272),(1124,13631062613128),(1125,26869016655),(1126,17419511124144),(1127,17622439375505),(1129,2731976178269398258184),(1130,310057506400270169133042696),(1131,2787443567430671031822),(1133,8494924601066144),(1134,8601235776170669),(1135,1398864597094799964905992),(1136,13839237993102),(1137,13839241400977),(1138,2842890548417970321925),(1139,12117084283528),(1140,2510182621587609751557),(1141,16593398619821),(1142,17626206396585),(1143,2593625597716576621064),(1144,2731975896588261541896),(1145,32404774575),(1146,32405561007),(1148,13629988875409),(1149,251749902391194040682421256),(1150,16587338097294),(1151,2180703609341604870805),(1152,1028078885760910336805048325),(1153,307625293267092017400791062),(1154,310042849596250774340381713),(1155,3573266440374525064),(1156,33473006737),(1157,2300806909330807928889),(1160,3525620211088994632223),(1164,6795939617794202160),(1174,310057506563177115817373744),(1189,8598274392283796),(1198,8777500296822941),(1214,2731995248200008353800),(1215,17143550018193),(1217,2861537421819004085286),(1240,6633810030940429872),(1242,104527),(1243,152345),(1244,168729),(1245,196449),(1246,34157192875),(1247,213789),(1248,215849),(1249,152337),(1250,8918237789139104),(1252,6345578553125412384),(1253,7732687238355525152),(1255,8176613566010001),(1256,15969948371113),(1258,164649),(1259,2584131409915930742789),(1260,4566244402815664821),(1261,164663),(1264,6362323763550496780),(1265,8989433319250152),(1266,168745),(1267,5929837186955618312),(1268,4566455715881910965),(1269,5787133851824336952),(1270,5929132123510280197),(1272,193353),(1273,193321),(1274,23664337548),(1275,2732301528775636558341),(1276,4902699262808430600),(1278,8777844836626613),(1280,213813),(1281,310042849704372900868931606),(1282,33481136841),(1285,15490927115933),(1286,13287467078280),(1287,17622438853265),(1288,5552520601974100500),(1289,3847535643688858292229),(1290,2953789297324355250736),(1291,215929),(1292,17555872133280),(1293,466143058811101598992331452936),(1294,146201),(1296,29043821704),(1298,310057432613823841855888921),(1299,4060466299472260238),(1300,193377),(1301,1182775028445374081561),(1302,6795515959262349332),(1303,310057487953669036908245012),(1304,3470243950759386327608),(1306,3848402203168772229140),(1307,3897913330444348552),(1313,7930734601642632),(1315,215863),(1319,5066557911713493048),(1320,310057377255047183787110932),(1321,9023792384922257),(1324,8777493308060296),(1325,7929770239401096),(1326,15489716015761),(1327,4620604463852648605),(1328,7929148678414984),(1329,7768717688135790648),(1330,8495400124500104),(1331,15966451091601),(1332,8175443317707400),(1333,4258025584400882340),(1334,9058977157848238),(1335,9024615539650765),(1336,5354080399124613132),(1337,155433),(1339,8494925408731808),(1341,4402105382887316132),(1343,30251781256),(1345,8918788483416760),(1346,9023791841501359),(1350,15969948355208),(1352,8492718045338760),(1354,215833),(1359,572358101433967572174879),(1360,3470297993336305250343),(1361,7223812504755336),(1363,15483260967048),(1365,13286389129864),(1370,4438345286138547350),(1371,8668643000667289),(1372,15485546341000),(1373,8493684550869640),(1375,33470886545),(1376,5786284950984869896),(1377,600867977766966145081376),(1378,307625441653030234414399519),(1379,9022690181857437),(1380,285826914830809786367626248),(1383,8918787543875741),(1384,2953789156585925263391),(1385,9024615538072224),(1386,310043200246517830529334806),(1387,8494925140296352),(1388,8987505810309792),(1390,8775776660959880),(1391,5335924988247821317),(1393,605581031121847125561864),(1394,3470297994161077125687),(1395,31195241161),(1396,5354150905308269582),(1398,367088399130114026983999672325),(1400,14111026258568),(1401,2621692699713742317580),(1402,213092582331489901412880389),(1403,5352671371206856709),(1404,23664340625),(1405,2953787185642344562205),(1406,6802218917633160),(1407,23532479116),(1409,6795513755935721492),(1410,4620600952168472736),(1411,2952652102614655196704),(1413,3248937204707034675737),(1419,7570559716849925182),(1421,53842601),(1422,8493617450930833),(1424,3525638437625740688431),(1425,5912387943475219464),(1426,3470171786992817308216),(1427,5065711212991907848),(1428,13286119907976),(1430,7824216992857750),(1431,2584726906032412174344),(1434,4620604877246153373),(1439,9024341599678121),(1441,186496214516599340449927173),(1442,4494080910584004753),(1443,8776875908354705),(1444,59085481),(1445,16586135392904),(1446,16591646720669),(1447,8315423142516797),(1448,22060108),(1449,54044750),(1450,4493760465077618833),(1452,17143558161072),(1455,8494925409780369),(1456,8988950125710486),(1457,17624594485936),(1459,7930596486883473),(1460,9024343482942136),(1461,17143547652781),(1463,4005999650098982030),(1464,17556945865878),(1466,8987503794679446),(1467,8985299121676942),(1468,8985299258256526),(1469,17553722278560),(1470,34284602009),(1471,16591646720657),(1472,251778208775648232380305413),(1473,9024618767175896),(1474,3470298205612517936728),(1475,17143558144688),(1476,15284766846071),(1477,9022690987163293),(1478,8918237785196684),(1479,4618489546111541423),(1480,17622441755295),(1481,17624594473129),(1482,4902628894064253960),(1483,7640396220881461280),(1484,7931351464751761),(1487,17624578478728),(1489,22726129813),(1490,4494080153461538973),(1491,7612422760247944),(1492,8494921497779340),(1493,4402140773417830548),(1494,16584927433352),(1495,7931354683351688),(1496,8776399564386961),(1497,6795939617795264560),(1498,8176610606128776),(1499,15487832244383),(1500,157511465458991792473604639752),(1501,3483406174286601888),(1502,310057506400270166981356552),(1503,13631064191633),(1504,27029746312),(1507,3470243950965544747576),(1508,17419506916000),(1509,12668050427016),(1511,8176061925118600),(1512,16588961320072),(1513,8917137867751581),(1516,2621692453423137695756),(1517,8493543890170513),(1518,16587339932300),(1519,16588959201937),(1520,2584132431912392471048),(1521,10947507067016),(1522,2584131410534808692741),(1523,8494923121777309),(1524,14111160483985),(1525,2584726907063205376520),(1526,15489438661273),(1527,5066133702352078868),(1529,280906061057377482312002580),(1530,8776400117006993),(1531,251778208775789313466044421),(1532,280906061057377482313052680),(1534,27835839121),(1535,293118359379615619526717460),(1536,9024343620309176),(1537,17625670340792),(1538,8777157636614825),(1539,15489447582353),(1540,4620604463847408285),(1541,8777501780312721),(1543,32400315025),(1544,4638688885627522198),(1546,3027413407775628494856),(1547,15489447572113),(1548,9024341599683253),(1550,15966452142737),(1552,25949975185),(1553,53842585),(1554,17140188801705),(1555,8918238722353833),(1556,2796992046714213399599),(1558,4566135543770985105),(1561,222764025781895357107539973),(1562,13286521512590),(1564,3921159680878854541317),(1565,14111156286097),(1566,4566138505561465006),(1568,17555464752270),(1570,3027142627609068186120),(1572,15489443117713),(1574,5354784432046764080),(1576,7927500217330830),(1577,17624594471593),(1578,17624586345129),(1579,16591646720681),(1583,16584920078472),(1584,17141401488580),(1585,33479295671),(1586,32405560009),(1599,17143962124984),(1600,3248937275075510418969),(1601,7642613042481487904),(1604,14108874580616),(1606,32002121358)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30252,get4 s30252 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30252 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32b82c20128d8e075930e22d43330cc8f92508548b185924d520c30a5a2547f4038b722f5547b1148e5151dd0964f590b951ccb722de8fb151aca722c39771519c2a25f5544726081610f9cc9e0a983e550fc5c20b4543b0ad89664e4543729c93f5504ca6e60a8bd5234c91a2e88bda3de8d8a3c0965e23489e522dca7222d540f0d991a94fbca760d891a646a8a4e4fb53ab1d693aa3ba53ff12f95094fdd2320e54c4b3e58c493c5cbb23328bf227c8b8a26548db2488d8a3a5988a07542d324988da3618d8e3a482d1236c92607588b62368f154dcd3724ef53ef2478dce3748e960b4cf7e0b487dd4e9c9b64e947372ca87351b4c6d21e953e711891a54f7cb7231a97094e9cd022a3893a4e98a0139dce7636d52cb33e8a8e2e4983223b92c94f5cb725e34a2313a92422a38cfa28853c72e498fd4efc2a65f053bb26d893a33d919a4edc9f23cc89954ebcfe21188fdd4e6c2aa5f0517b26d893a4e64a2345e8a2260053a70788f061df91994e7c5a616389c6612882900fc03e454539b33f8312280411b04696ed4e3c57616b938e3ce515b29c8466456529f4a79151237c9263738dd23628f7e07581d223781965c48bd54e5c9260e591aa3738dd22e78d8a3df890a0c9819623781cd4e3c5421ac86b626581e21de89f54e2c98a11053870ae82c242a52333738dd23628f7e22d4afb2988afa48c87314c7c4c24c743b32528a8e33e83b1099c2664d94d5f5ca8d5e0c7536733d916d099c9b60bd899609951872a38bb22c78cc6461535f33d919d4d6cbda2dc8ba240053572e88fe14d4d11a1188e394d3c5d220a4e5b1778e59496ca4a29392592c0cb7a27142032c08b4505cc1720804eaf2df81723ab40c325c82ba05980c2579534b2c98a924755347171892e29c8ba25de49c30c489c14d0c85a014533f31f8bd94ceca3a2bb900d4cdcd2e46b4f432178051350cd423d08b450e2d4e20e2515b45683950e8c4de0e849c333689c14ccc1ca50e82214cbcb52218532b2e795914c9c48e1e2411f04788614c8c47e1ca531f2c980514c6c32e0fa4b4b2d288611d7c2a619e875d4c5d31631785c6178531717085be432531332b8ca6148530f3de88d24e5530b0cf8f0d4c1cb7a0ce8ae54c0c95a4b54c6f31b8c4d4bec2f65d24f9b3ba83662eb8f994afc0624af401f01a85be12282ba5f2801e36152f724e898233889f223e96d1493ca9e24e8cf62b58bfa2d697262ec924d4bccc660c952730a992714bbc5be2de92eb0ce91c94b9c5ba3ac52e30ce92df15f92f94b6c33e02d8d190edca960ed52d705b806e1ea8ee14b4c53a14d86b206252cf4dc965d4b2ccfa2a38bf518acf7637386292fecbfa5b452c73a48ead4b0c2f626552bf0cd91d24e193ed4adc66e2ab52a72608cf24a952b30c48cf256952af1a28aad4aad36e0c852a70c48f2138ac68649f4ae729c8d863638dca3df862b18a8bd5057c2aa05745470d98a720e445273618e2a39a81c6075874a15188c21494aab2b984ce2aa8cf62da52a305b89265f2404b2458cae3c28f7e01293914a7cb720c9529b018848a1d78e6a007cd6a37293f200793ed4a4c6ca30d528f1ea92654a2c0b20ab93f14a1c2a64eb52832bf8baa0d9838a36f884235052530cd80ca0a9925222f923549dc48202d805e0ae833605b927549fc0ca619527b032923549dd3f23588d66346952a22f81d549cc0ca57a526f05e970149acb7205a52671ee8a6e1f7526324f830a50c474f4f5874d497c4820a58749495c8ce0c94aaf060833e2de96060c9496f2ab939d057c0ca25b815e4f09615478d3e656f4f933e491e1494c06a0579701493c4b62cd524b0ce91e1491cdca56f52432a3981548fc9824e2523b26689e548dc16e5f28d7e4df806a19e833608888ca57a522f115960d0edc60a13883b5371c4ce3714da73208da522dc92650d46372de8635156c5ee15640a302888b5278ca72278455f06f855d48ac09e5da52272529761480c0724804eb301f8eb145eca8e45e521f118953d486c592561518f16695c505fca9e05f4dd71be8dd51ccca6246341170458731055c03a05551ef1649305209c30e20951c3245946946cc93e5cc4f8324f8f81368ca96368519b2a391990bac2ea5db51a31f391c127ec30227e4b2f0b78b2d0facad20fa51772a7980943bc3025e94f8f13a98590ddc37655b4d0f3438d313d5c94602681e52f7c75a4ed854d0e8c08e0e843270c98bdd3b8d7de0754ebf02390ed387c2aa4eb465f24b859e1974def2459649368c4e204e4d972b493c5197cc7e2e98bd118dc17216d97e5147c33e197851e387863517dc09a17d4d832008d9505acbde2f3890e5c44003000816a360870a1c88d972249145360c8025a9870a21e8721309c86e1c24b6745188861c248171f394fd1fbc6e615347cb02587ed06cc12606c47a72bb8ce252f445b02594b105fc4e233e817d07dc09618281f50ecd176301422f177845907ac0960dc85e60ec417709e89fd) (ReplayFast.packedGroup 6 0x21990dd063c0422018212245818e4c588662dd87ce5e8981e016844622d90952ddc91644c878a01a88b5063c16e01088060848ad606385f22dd84461f6806a1718a72597880a2a48d863f58dca3358b6a11384d60e68d470cd8e3d2ddc16e24588062b5804260797be13a825644c818a259806a171965e2028d8e4c189523c289c633593922da8c962878a1645493d21ad896f305912917cc866010418f010880608489162b5827a0a482aa0638256111907a1f6806a1718a7206d87ce1ec8a925e887e200c88e65bc965a3f5908a2cd8ba231f83622d7844e46a425760797be20b418f0aa827a05b89162018ad601087aa01b928e3a38d3e47085f21118d4e42e898e33b8442063908e095833a02b802d17cd7be5ee883644380ae3e19111084cad617c8c8643290ea30898ca29c96fe282931631787aa24780724998e8e3a4937e5008f764f591062608cea428941e09e82e637790a605e92ee3eb8b9630d86521a986ca4338e4607f80ca08445f305b892617c843e43890ae01a85c663290de1ea8a8225b965e361884238b496f5bf841e249827a0a382a642890b236490da26f81b604298922dc8c9a09c844e13686d6383865719f874d17cc5f24c586561e8896e1f698ca42a496f249816e2b5981e1dc91321e2806a29c965e36393063df89c64f591522608cea2e5941e30d882e1b28a8a234c47649447a3249816e01b93ce4a3465717c892609e865611190aa425806a29c98ca42887da42e928e4f893d5195c27a249981e1e8877244c878a4288a720a382a6454882220b8b7232689be06d810a628989209c820611384da1b5914e2a286561d347a309e892601b928e3a38e923a58f7637387a244b91220a98de203893ea11384c246991411e8ca6e24990a21e88f223198cd24d683251e8c06e1ea892605b895a20c8eca4fa8b7211384c244d91a645745f3249816e17c827a1e8844642a806a59798ca36187da3a4928d1e8c92605b981e5bf877244b80724b3928d17cc92605b85f211190aa01a98ca34090a23c887da42e895a1ea928e1b0cb724b145f3249816e60796fe5ee88361dc912e02b872a1ea80724a381d30cd93d9001c006416416713885f2344408353394a65369189001c6c23ef906a418902e05987a22008b7640b88d21f488022498a960df850a00190522a986623518e1602384e604485c20b08cae05491920f88baa21f87c6020896e5468a265338d120ea918a410861e0d68af62c786e61448ffa343939a074903206682ce40d4d0f35e952a38c8f9639991ee310875218984fd234cda2138880224990522a9906e257808e3258b7255d941a0ff90360f88ffa197945264047a301088d21e88805059c16634387d2417894e1f188022219051343c042201905e632886e1f14167059905e2a989ef26d87d22008a9602384e60448852054814a46482fe03c8bc20d38ada62983aa27b804e24241673438a962018ad64178aa619894a602384e61708c6633a8cd24629572624906e3fe8b3640d903225e98be0a386fa059868202b8d99343cd0e41794ba2a94d0f20198ae41746c31b09059342cb1e62047fb09e81c91c7c09253f46c341a90621b0871e1fe903a3ef80421f4906229c902e171892634286623438e7a32b8aa604493be016807e1f187be2a487f223c88e601588620d68af62c78f1e2e88ff94efc1120b0880241487d221f87c60248a921fc88f22398056479835a41088db1188f911fed02e249883e2018fbe40e86624c588b6016807e1f187ce5e8471f418902e249871e010903a3ef87fa01d87d229c85c62009052417866226d91ea12282ba41083620e588de24d88cb22187c51fec7d229c85c6342905e1988aa639e89b647a8112410886211883622bd8b1e3fe8c822e891aa3c7807e1ef471f40b883e417866220193163ef903a63287c6215883e20198ca1f187ba01f8a72249871e0b488da3198c9a3738f7a507906e40c81664ef8d8635f8e924df92661e788ca235971a1f980ae29482221d183951c7d8ca1f1807e249827a0a990a240c906e6248c9a11384c24fb90411b0d06240b86c21fe804240e85c63ef8d0e1c74f2b0d89159343c0422008b772239051203c9d22dd471f1f48802277892640e90522a98a7225784ea04483fe3fe8ba231f8bda3de8f02640903627482e255d81b609c80921c7895620347fb3ef87fa234c8762a9480b29c85c62678c7e23447fb1fe90521e8d81e21987c51b0c926343880a1fe80424178fbe40e89b647a85c629c90420d886c22a9807611983963738dd23628e963df946640c830243b91b641b89362dc87c61e894111b0d1ea410836229c89b613a831204496be21493ea52d8ffa0168ba2192906e2658c6a03791aa1148e35192cd022b4813a43b86c22878a1619280f1343cd0e41790523ef98ca5bf87c6215c86e2a940a72a580a65108f2a2158a264624f5f34089365b1813a2898f5e078530f0b08cae29b943d3e4c5ba32b943522dca72)) (q (ReplayFast.packedGroup 6 0x1eb80ba0fd97020cd8e39217c44e119878e2a48f5d1f9c5c6017880203d803204994fe20889d61e3828a02e8f29014c13220087d602a80521f0c8860fe40532008052172c88644f405317187d220091ea34080521f08eb209e828a46d88f2015837a06e85c91f0c80211986c32219149014c8022178126014844e3ac828a172c88641f419f249800605b818e1f488021729316067843e11185e244b849a044871e26d91ea1eb8d0a44c886244984ae01b8a6e2bd86f63208ba22f68f7a3d98d8a3e5928631088124438c0a0ca88e244d8b6e2b48cea59a419f1f4819e1b090e242b871e43746c301a89261f48a721f090aa1dc912204480925108d0a23c88e61d580564798c822e8835a1b091411f0ca7201a89261f489b647a87c21f69096422881624d836211880324e58d0a3208fd51f0d1ea29c87d2044871e342878a254878e3208ba20d886c311891a9067c06a249816e1f4883e2a086c24388a0e42b841e47a8e8635d811243987c234284624808fe60948d863dd8c820a381ce2f68ba606746c301a89261b090aa42591ea42284623ac93ee09e82a63198c9a3c88d4e26290b91b0ca821ea806a249816e1f4880204486c244f912234287563208ba22f68f7a3da8d8a509965e4a1872a09e8de20f3c4da0f346c304488021f587b62a087aa01a892605b87d220f89b647a88622c786c21138b4a2d38b523ac827a3c8895a40d911626287e61f78a5629395be5ff8dce2db8a3a0cb8d1620688b11f9c06a3a48e963618dce46987e540dc7aa249816e2dc945a1a746c31ea806a249816e20086c25978eb23618d7e36393061e58e923df9426206903650495ea4458b6e0cb8ad233a915645982fe0628f864d451670538f22262818a3e180f1455c68e11891551b0ca821ea806a249816e200827a05386c21f78a4e40d91162b48cea2da8f222878a16256898a5ff818a03c8b7a3e1868e0a98de5445c6e2400915e444c462433cc824fb50372a087aa01a89261f78a4e295816e2dc869e5ff8f762048dca1e583951b0c0ae1ea806a249816e2008e8e3a48e963468d863dd8dce0cb833a1a786c22b48cea2da8f22285898a06280f21f98f8646984621a34f871b28402351c53e1938c2d1f9cace4a191151e5d14a11886dd1b0c6e24f9915d1a7ca822dc93d64d587e5172c926001816e06387d220f8802172843e4388a0e42b83fa01a89b647a871e0c496be3a1811213a87ae437814e25687c22a0864a59186c243645cb249816e06387d220085ca111912e126811213a89b647a871e34083125af97521eb83fe44c895a19284ae29b899644d8ba20928b721e685765ff45cb05b818e200806a1718a72172869e42790aa1f687ae0fd8a923d78e3e1138d711a7c92620084ea1a7827a0c482fa44f877237887ae2a489765fc813a2dc90291a7c4ea0ff8112249816e200814e5488092275877225487ae26d91ea5af8ba2192895a5ff86432dc9151172ca72171806a249816e06388021ea85ca5978eb23618d8e4c1844e3728e923df87de5048a562938b6e2dc83922f6832e0cd8c66014885a2178b2619090aa42e8e3e43b869d190c802190876640a872a2b4876f4ec8e9a0378991190c3121db9751172c7aa1f58a72171806a05b818e1f4880209e864242790aa02a881a20491ea34091b623c85ca11384d63519701172ca72171892605b83fe0148fd62178ba201597fe0de8b7a2dc908e42e85ca582464309e87d204484ea57c814e19091ea1db46430ff827a1ea87d629c85c6249816e200913e2558756204880e2e890825ff827e2db8b7a2dc8de21d9902a1ac8ad204e8cee4ec93d21e58a1e0918c1a190853d1dbc0ae13a83fe1ea85c601a892620089b619296be265895a0378f8640d8dc23a38f6a4699412114876d40dc06a249816e3468eca0cd876d3e1ca72171892605b8fde4578ba22dc97fd1dbcb72459418f01088060638cb2401876e43f8f8621d90b53e1c76e43f981e21989691dbc06a10198ca25a87aa24887ba29d87de3a48e963618dce1db8f1f21b90b51dbd8ca25a806a10196fe43d85ba4a18d22624844e13091a6440418f010818e21d818e01088061db8c86632886e282476f0638042201876e43898ca21b90dd1dbc92605b818e01088061db93163358e2e39e912e632913139eca720074e2f44898ca1e24cd701789264a387a23a4827a0ae82a23dd912244790a226186e23c88b724bc476f063805e05b88062b5804221b876e33587ce1ec8a925e898ca1f8803644b88e61718a725978d863638d6a3728f7e368844e5764da32da813a319926a40a4cd7017892605b88062b580421dc91320848d025a685c659780b20628d864c18d6a27193f2113847a1198b6a2a2878e2878a161ab94d644a476f2018ad609e82a20a282121f387b22a497a263287e200d803242088e65bc82725968b362d7876e2d642131dc969a20b418f2018042084818e308981e2198a09063c042201821206390ae6078b77) (ReplayFast.packedGroup 6 0x96d0ea2008c621f48112342910a2e88c7e096857616c859a3eb8cce141887e282450713a81122a480923c6951a5488a2628b92d20be8b6a141818a1de9129096c4ea43a8a722458bda3dd8f6a372825a060802205e8fae0e48546377836233382fa1ac977632d425b13a8c6225787ae43a8a7224589de1dd97fe50991062de8e462b48cee3eb83563cf8163264816104dc052001818e2008136126825a2238445096c18e200849a25787ae10f816e24587d20448d0a12b8ba231f876e016800a01b91322a48f1a510951a2898a2e23c88e601591e6218837a4498af6096931617882c20ca86f644d867222b844e1368b521d68e4e39792b63e5913a31086ce3028c2d22bc6f6054814a08f82420b380de30c909a3938c0a26984563114673062910e366865a1948672431975644e425b31f8802126895e1eb816e24584ea096476f06387d20448d0a12b8c7e10f8ba2200849a25787ae05b8916277876e4c585e221f82c20ca91320758ee244d80925108d7a363952a2db8ad22398f963c28e66479886264091262bd909a09486f61138c421d4815230286520b3899230c476f06387d20448d0a12b8c7e200849a25787ae05b891613a876a44c8a92024825b04e957644d825a426476b200887e1264137001816e200806a17181360af965e3618d7e3638dca3df876e29c889a1da86c222b86de1e28ace1eb934a509911922bca721228dee29495bd1dbc88e0fe476b05b806a0af965e3618dca1718a7222686c222381571f48802275815645246c30d884660e54137001806a05b89161f481361db86c242b90de107811202494420b08d0a2398fe647990e611882511b0c76e171806a05b8a721b087ae1da88ae42582c25978d7e36394263df8e3e37b934a29488da42248af2a487ae29c85c601a816e24587d204480923c694423428a2623c88e601591e60d688ae11384da56f8dce3708d8a509965e0b0911922bca72171806a05b8b6a0548c6609e94365978d8e3df8bda2e893ad1daca721db85c601a816e1f487da1e281120b08d0a59789523638ba21da476f20084be01a816e200876e21f86dd1dbca8217182c24c3965e2938d8e1dacf7e37b4137171800601a816e24587d220081361da90ae0fe90de04484ea02487ae2578a92548813a09e90da2dc8ee11dac5c601a816e2458a721b087ae257877622b876e1f691521da8cee4c748af11384ea1358d7238f476f2a4876e217c13a42e476b29c85c601a89161f6878e1da84ea0d883960ff8dd22548f7e1f0cba24cf47772458c962cf476f2a4813a171806a05b81120248f1a54695222898a2e09e82fa2da965e3b8818a1de87864c18b721508fb11dac44e29c85c605b891627788021f6878e11483fe2a289522b68ba231f97fe5158b6e2dc89c645483561db46c320f87fe3ad88ad04dc00627788021f5895604d84bf21f83f904dca821b084be04d46c31ea85c601a816e20086c211384ea135909e4228e3e06791a51b0ca8204dc87e171806a05b89161f4880242781120ff8fda2e88c7e2f68f7a362965e073827a0a48196203907d014c00606387d2200805243290ea3188c8629c89b647a8cb60d881364c58c5e11895be3748f7e1b08c220188886282881624d803600c890a3428b9e4428c8246a88c205a46c347a8cb611890ea0d88a721f481121c78d0a282910a24780722e88c8246a413720090ea47a8cb60d88c621eb8a7204d8c22018888628289360fd91b639183020cd8dde3d8852b05e819f5098dc104dcd0220090ea47a8cb60d889b629c87d2044871e0c496be5d484ea3428a0a1928996092910a2478072441881e1e68ba231a8e4615d845246a4053001819e017892605b818e1f48802014931614a85e244b849a0ae91ea02e81d64498d8611b825235a84ae04d80f6342452b017816e200852a1b090e244f87724488a721eb80ba0ae848a5c0965e0cd8d861ca8dca4d295be0d891411b0c05e249816e1f491ea15886c2437841e43988160ae80320948d0a3f946c347a856226d805e249816e1f48a721f98d0a1b083620e58dce362965e09e82ba3f8878a2e889363d191a91b0ca72017892605b8ace3f782ba3208ba2527965d158c48a1198acd14ac8021f0852a47a85c914ac6c21198eb20ae88861b74053001819e017818e1f48802014912e12689b61eb885e44c8a9220589360fd8f5e00e803600c91b6405890a3938d0a0c0876a1dd877e28d8a2e2f0818a443856215084f644e833e16d8b7a14a485f20081bb2218499014c05e249816e20085c601481ba43883fa43787ae02e89360fd91b6383827a0cd95e906ec7d206e87722a4885e45081572c9934a12f91e605588e6510485f200913e02e87ae29c85c6017892605b836211983965c08dce37483363628f7e1ca81ce2b684d60658da22168b5d06eca72171805e04c892605b87d220091ea1f9885e22c83620e58dce362965e073827a0a2819646d893602a882201581ba0de48b3452878e))) (q (q (ReplayFast.packedGroup 6 0x3618e92499802a2b989e23268b85046c40a63289ca1ee85c601a828e0a9904e37a89be5c59892334844e1308ff251a836245840c301080c21c4811a0aac8761c2411b20180426079195030c80601098ca5bf8c26272405303087d2200805200183ee1098fc63f38fb629c806a171816e046852210e8fc24c482c20aa9232223965e2b28d8e0248f7e5108dee23c8a522ea95be3f284623808c0110ecfc6249816e10985c601a83ee29c89b610e8aca0ae848a5978eb23618d8e29f8dca3df88161b0839600c8c02294991a2ca8bda3208fd110ec9b62008fb61eb8fc6249816e10985c601a83ee1f481121c7991a1ed8a7e2ad843a5978eb235f8476204881a3b28d1a37c832a2db832e4ce443b249816e171806a0fb8a7209e828e0a9904633981b609c81363c88c663168b323f484322e893ea0f48bda02b8df261c8f7504dc3ee256898a0ca900d046c00603088020148fb63f18fce10981363f082aa04682eb2238ac9046cfc23f3816e2008fb61eb83ee29c85c62578776403892601a87d2044809251088f22398056646835a046965e3b88d8635f93062db8dca5098ede0e4839637c86ae0cb844e2bb9652100818a264843a44a8c323058b31046c27a0a4815241184ba0468b310aacfb621f8a7d04dc8023ed87ae3f1892605b8426171806a0fb8a721f489b604d8aca02e888629f881624d803600c890a6468b9e0aa965e57a88de36393060cd86c23df8ede37c8c022f686ae1288b2a319971e2f042ab09e828a56c880e41141372008fb61eb8fc6249816e10985c601a83ee1f4871e1ed8a7e2ad81365978d8635f8d8e4c18e925098f7e3b78df250483562db8b724ce41371f489b604488622008fb61eb892605b85c60fb8a7204d8b323f482ea2e8904609f8ce643b900e2dc89725ff41370c488023ed87ae249816e01a89c256c895a23c811a411827e339898a207900e37c8b7203483363c340c3014800601088060fb84263f18fce29c806a171816e24980c214888b639e8fc22b28f5229f87ba4a387a23a4828e0a98f764118ce64f589be5c598924038c6632f844e2f68fd22949469030cfce0308aca04d824b21d8fc104dc92605b85c601a83ee29c886e29f87ce205893600d8032573944e28490460a2965e36393063df8ede04d8fd22e88bda3198c6a511900d04dc93626e8cda5b089f22e7898251f40c33f3892605b85c601a83ee29c80c23f0813629f87ce1ec80921fa8a1e2848a161418d7e4c18ede15191c240386b6092880a3f48cc26048c2e062896d092c2920aa8249151c02a2358ae5141c92605b85c601a965e3878292092cce6644904504dc9260fb928e1e88e9209e82923dd904606d810a5bc87c23f440c30fb8a723d492a60c48a7e40388364a38b7237c8e923a5833618a4053001805206387d220090f232c90061eb816e01a80c243f891a04d90f616e82c25f2824a35f952a42d942639981123888d0a3fa8c8e21f896a4d291020fdc462096c6f61d6413720090f243f813622390b5092c80222390f104dc80243c90fe2578cb2246806a1f4811213a8d0a3fa81362a480923c6813a55d95220528a2628b901a419827a0be8b6a31c990206280f21e18f0a4a58d8e05c8f3904dd0fe20090f221f8969030ccb2401806a05b818e20090f21eb84061f489b647a91020d8813643d846209290b60ae888625a8a92205893600d8032405890a34288622898a3628b8bc23fa8af61bd825a22e80c213b8b5228083f60b5906603e8d5d0fdd0f242d80ba32c82ba11885ba101836201a818a03b8d220fd8dfa398841a1d283ba5a743f74df8d1a088833a1948f3a150855614f40c310187ae01a85ba221896a02e82ba118836205b96c63198cea1d6901a39a8e6e3988d2e3b58d36509841a0ce80c238883ba3ce8d221b18401096d0f242d80ba0ae846216e84060d8806a5f295ea361952a0cd8d2e3998e22106875a1d283ba31986521038a021a589f1092c46216e806a05b880243c87ae10181121c7896a3ac91a60a98dc234894262968e2104dd1ea44089b632c806a05b880243c87ae1f4813642d824a221896a2a4893646d90160c08a3628b818a4e3424b11984060d8806a05b87ae221896a0fd9686388413734091021018802044871e0c496be5d484ea25a80ae1928a76265881e0928e221e6833611485765c040530148916001818e1f4880204d90ca43a8c6229c87ae096805a00380720188a0a3088a92510811223c88e63428056479910a0d68cb62e88c7e14193163178bda11891e1141c4ea141425b2008c62432825a4c585460968c5e32b90ea29c880231889161f48112342910a2e88bda3dd8dca3a4867200883920e68a560d884765918cb6391934a282467324590ea29c910a2e88bda3da8c6225787ae277877651794264418b6e2de8e462b48fae13683561b284023cf818a264853e4de8c31096c802318825a151c88e308450743a891604e83fe441910a3258b724708ba23da8bc9) (ReplayFast.packedGroup 6 0x2b0851209481ca066907a18a8c423e78f965238e5e47b875a1d484f6115865214f8e3e104818a08a823609b462b41e851220f880230286261158e3e1b2841230c80ee090823209b46272c486f61d68bde39a8d2e0c7841a041862e3558e1213f425335e952a3438e323e58e6638491ee31087523e28626304421b128843a0278a961f4951a5329386249816e086844e192862a3f58252422464b24987560949141086c926128938605b81d63638f7e0c98b7a361843a0278a9620087d254694ca3c68a261e7837e20f83aa2d7835a0dc8af60e4821a18a8fd6427908a2b0881a09486f63b58456343834236e8e1518ac926200888e3f6914a11b8251155c80240a90ba223903d10ed386200843a32b877244f888642a443b00a892605b81d63638f7e20087b62a5843a19083266138b01128c16e2a587d220091ea253802a128844e1558cea2b48b5a2c7862a19286423208fd62218fd9192c9b609e82ba0a989fe2628d4d190ca6e24981d60b48d8e29394c518ac9261e389521f682ba0944557249816e200862a10e8c9a42e888640f44a321484a210e8cea476443b00a892605b880218a87aa10e82ba427855642e443b29b892607582d23638a4e3df843918ac80227591521eb855725c8329128cc663208c9a5c98ad2400443b2f68bd229b8641070c7d220083fa42b888e438894e046c88643740a7249816e00287d22008a9602384e604489ee3428152052919209e80ae13c81c2009811a02993a254688e62898a2e5338d120ea991a408861e0d68af63198d061418f3e090823608f8c3214f8c0a13d843a383841e3f983f24398ba6192443b08d823e14f84f60b3827a2498392155867210e8ef23d9832623384a23908fa218a990231086f641d462b45a8fde3ff86e618a443b38c8f9610e91ee31086f62fb46731d58726450872a192c6ee18ac4562f745571b791223f8854a2b39072257870264093763104507062899203c86ca30c840212ed37a14f44a30b3823608f853e13d843a64091ee424443b3f787ee3ff43932ea8ba23ff421b35e8f9638c87561c991422e886ee1549642343819a26b8ee6386411b2a587b627590de1e287721eb895e32b832a454984e271861e4ad96962a240272f0816e1f488022a587d61ea806e1ed895657a832e34483aa187804e613890a3419341002c0422018bb60098cb2282800a21b8c21002d0ea29b891e201808e139963a4098c5e0028e923dd811a15d85923af8372333400b43a891e1ea928e002800e2198c86624957233a8dde42991060a08da9046d02631984e643a93d62f691062e88ade44240272018bb6010816e009811a25a90f61ea89223c7821a15d858e3af8372402421b139806e2018ad62a5886643f8082624832e0d38d2249c8e21046c8062ed811a08682ab437886e42b421b2ed821a170909621b8789086c02a249816e08687da1e282ba0758d863638d6a3df91d22a283921dc8cae0aa439362a8c6633a929d086c9264a38e923dd821a2198cd642a421b1e8827a29b892627790a23359475046c92605b81c204690de10787aa01b821a21990e1086c4e62018ad62a58082624832e0d38d9249c8e0d070c576170859e3af8372152411b07088064098c66139892605b8ad62a5821a1dc878a0aa8016046987a45489620ca411b4098c660238a96533975a0d481190aac2c224981d636388463c28f7e49589e5086c08e249816e1ea806e4a387a234f827a47393ea0ea80ae0cb802d070c8064098c662b58a9646284e60238926277808233483520d38b36093810e15d815209e87a238b811b27192b62a24027201804262b963a009896a43f889a42d402762b802602dcb764384027249802a138816e2a58026046857616d8d120cb83520d3908e2718faa1ea928e02d93d9046d8ae1e88772030c8761f6402b017806e1f6402724984e205b8a9600982be1f687aa4a38e8e470885d009c92662b816e2a5877242a87aa4a382a23a38de21ae872a02d92da34687660cb8165008c00601490fa1c6872212780c200a8802451869204687d2171806a1028a720448d0a3fc8ba232081c21c4892e0b0964a4d18f763de81963728e9236281d600980220e4835a29580561f7809227241c31f481123428ff2320840a2e885c601a8a7247a871e45889ca0d8846224c91a9030c71a127872200a880245180c2046c70a0868ea63a0802a20091461f4883e171806a1028a7226d91ea4588362119888627287be1f9881624d991a00d890a2bd9329030c80245187d2171806a1028a720448d0a3fc8ba2030871224b8c7e2f68f7a3628e1e37a82fa548809207040c310287d20448d0a3fc8ba213a8802171806a29c89b647a871e0c497525af9162272864a0d88932404899631a881e51e91a900ac04220180c21a4802a1c48866272981e0aa402b63289ca30985c601a98ca272893210280021448ea23d6802a4a18dea04681d605680265b3926650798921948e92319844e641402b)) (q (ReplayFast.packedGroup 6 0x2a584e65a3880246693ba1eb81c21e28a0a20a9152254877205b858e1bb8972271845e2df88e239b41c31eb84e646688024ee8a9621f9122321902a1c9816e01b897216392d657a8b7e0cb96aa1d94027070802e05f808e1398112054814a13c80ae09e87d234291922a5880243d89ee3fa900a43f8cb22eb858e009896a3c6951a28b8a265338d120ea9022440861e0d68d061418f3e0b38e2241984560669205070c02e05f88022f181c20298c6105fc7d20448d0a02384e6052919205488020bb817e03c845a2f041c300b808e1398112054814a13c827a1f48d0a4648a962008bc627b8bc205f80a63178cce321910a21f8a0a3c6951a28b8a265338d124088cb61878d061418f3e09082ce08f8e464298c3211589a6302921905fc08e139811205281522a587d220081aa0bb80f22ef969621681dd00bca9620081c2138813a05f802e0fe90ae43684061eb80ba25c8b7207d90ea05b805e2498f0e3b2832e35f81663cd833e3fd8e0e0af8ada6298d0243841f705f84061388a9604e90da2dc88020fe897202e87ae02582b20ed90de0cb8352019891e07d8f0d00bc1c205f84e22a5813a1f488020bc802e18585860598d1210e85da0c9908e2b087da30890b642790ba2de894e1eb89720ff90aa3b28fd63da865d0c9c4e22a5813a05f86161618d1217681661f488020c989d631890f240f8ef62538b723ee913e2ea8c9625f46171f4890e18286a225a460b1f489262458c862538a090c9c7ae05f84e22a5813a1f485860598d1210e85760c98cb225a901a3ce805e25389722df90fe0af8ee10c9c4e22a5813a05f85863448576059843a1eb87d218289722dc8eca3da83263198c6a2da8a2602783fe254460b1388a9634485da059813a1f491064548fb2407894e2de8baa0ff902a4008c7e25f45872a587d228d834e0d48a2a2da8c660278a0a25a91522a289c61a285b62ab409f0278f190c9d4720c9402f0bc81c205f84e22a5813a20087aa133858630890b642790ba05b806e25c8b723b28eba3a38f6a206941200b8f11161c17e13388021f587b61ea84e22a5813a019888631890f240f816e29b8b7216181663448b9a3bd85761768a3a3ee8ada2ea8e0a2f592da3da458705b80661ea88020d383523828ef64b685b63a38f6a50444cf247892232c402f0cb835200b843b05b81823eb42f3070817e1388a9604e81aa025860a0ac83b607a979e0d48a2a51b8b6a2438c6610e84ce221896a2a2882a45482f227144cf42d8e3e2b090ba0bc908d10ec80243c8e0a3ee903e3bd82f316192ad07dc15a05e818207d82f237941c307082b22a58802133894a1858f060998439133c1c2133809606a8a961f489b624f890a1468bc20dc85e65d383ae07b82f65d1451b24f89b62008cd22c7943227c8d964b044cf07082b218943a7200825b226913d08ac88e1dc41c320081c2086822a2828c222218c6108ac21a200822a0fe811a42b422b0868802096822a15d8a96169858e13383a6145893a33d98fe59f8b923e94517221887e42a43a7200821a1ed8a963ee83a63bd44cf200821a1ed8a9620a89c60e9c3722ee83522e491760e98b562fd425b0868802096822b425822a1b7439f24e89b633d8a01096c21a00a88021ed8a96189893a47a8cf6461967e13388be24887da1e3895220a836a2eb825a31d91520fa80c60e79199096c80227580ba1e389b624e8cf6280827a27c918605b87b6096920a39a819a3b588220cb82d60fa8995133c62624e89b633d89f22568a0209e8a9659f918600a816e20081d635e8e3213387da427908a3f58ac21ea92d620686f60da8bae1538b6e57a8216146860242344cf05b81d654a8e6635e8e322f1883e200862a13392d62218fba3f68d3245286ee0da8bae1538c763b6846e1d285162e044cf05b88021ed89d625487ae02e8c76133462b200825a2218fba3f6914a1bb846e1d6425b1e3895211b8259189c80210ec43a1f6857b42a855721f909d10ec43a12844cf454931a57a44a3200913e221877110ec802226825322389d5086c7d215e41c30708c222008c621f4821a321894e2218a09086c8022238c61070c80207090f242d821a22390fd086c80243c87d2253888625a41c320081c215d859e16d85c2152868e42586de0dc83521cb8229070c7d220081c242586de0869122253822b2218789086c80222386dd070c1c22a587d2128843a0278f1a289821a3198cae3208b5a2c78755086c1c2128843a0278a961f4951a532944223b88e63c68a264e1892605b821a2c78d0a2d78d96049844e08a8d8e39c8ca21d6805e42286f241e422b3df83262dc8555086c1c2128843a0278a9620087d254694ca3c68a2628b879e4e1892605b883e086805e3f590aa427908a2e8895e1bd8b120ca822a11384ce1d68e3e39b8e6639792b63c0942e3e599022f68c4241e8a4618981264688ac108ad0ba0708b121bd8ba21f4809e51088e623c951a249816e0ea922a344835a0dc861e) (ReplayFast.packedGroup 6 0x89831653f8a3628b8a2600d82162fc96c63dc8a4215d8b9e13b8af618683d6144822a1b182d61e9824208e840e14f83ba13d826609d83620b186f61068e0637f8d6e523972a15380fa42442c73ff90861ba8252066832109dd15e3f78bee31d83661bb8bdd099cace3f8854a41c83621c0825a0668d7a0c8422705b8a8e20087b61e2878e16e836206b832e0cd833a2a289c62b68571081c0ba0098b3a00b802205a8122055823e2a38172067822e05b80621f491221dc85ba0c594424618a3628b8a2600c80361d582063198cde40a8226450934a1ca833619f8ac6314422731980ba1eb80621f483621bd8b1206b875a0cd833a39a8e6e1ca876635a8d2e34d972a10697b203e83ba37890821b189d24cb8401081cb3a00891861d5912216e8a8e2008b6a2d68c062fc8af62168b262e78bba45084ee1c9861a0d886f60f5851209483220669082081831a1b1825a397875a31d902a1108c2e090822608e8c1a103827618f853d096c6c637d8e32106854e0ee84f6103823614f420709c826e1cf8646081863a03b840d094cd8635e952a34b8e32399841a153874a18883c237684fd08fc94224e877108bcb3a0088a8e1f488023178c86282893a47a89b66308cf60e7918632d8a3628b8a2627c8b6a3018bf244283621bd84ee15d8b9e2ee8cce186822a1b1823a262853e44184f631d8bdd08ac99603b818a1b28d4610341af3458dce0e1419f09e839e44882ba32141570098b3a0088a8e05c806220081562238c6227586de05b891a25085ba46181d63f6952a3238e661d68dd61bd907e45289d24794173158848a11e8b264759119055c2be0b18c5d048c16a0098b3a00b80222a3880233e80c610e8122111909e1f68c22423806a1eb831616b833a4ff8a26422970e0d8844e13583860678e3d048c0262ce8022031843a33e88024e98a8e0488c8644f912e1d980761eb80ba16b833a4ff8d164508dce0d884660e141230098802048888e12641230098b3a00881ae0318802018888e31881563bd891a0d8846616b833a0488171076c43a28289c606ec5ae0ce95e906bccfa2a3827a0af829a28290a6250831606d89d2049827228b8a2630187625c3416b0098b3a00b80221f5816a06b84464258c2216e862624e91ea26d8cf64228a02118827a3ac41af05a802e009880206e88022218c621b785ba0ae848a3ac416b0098b3a00b802220093a615e80262ce802220093a622685c9031c5fa4b2402f00987d220081aa0ac802e24388c203189d61f6913202e806206b878a094877247a816a25a8a8e076416b47a878e0d889b61f48a7216f86c23748f7e05a8c66320822a28041af0ac81ad031c02e23188be24388020ac87b6009891e244822e08f8446427909642d90aa01c8a762a391ea4d9826642282f60fa80c61188d4e0cb8576033970108fc802009823e06e8a8e01988020ac87b629d888644f86de4d9826612282f60fa80c6354832e15d80b25c0423f200888643c422f00b8912247890e00988021b690fe44f912e42a8a8e184822e02e8a7654183b24b2872640a844e13587660d9872a0ce857e2b1868a0e2402f0ac81aa00987d2200802e2528a8e08f87da094877247a81db33d93660998a420de8ad20318b5a07689e9094c802094423f00b8a8e25288020ac87b600987aa08f825a111909e425807229d82ce42a91ea4d9826642282f60fa80c61188d4e0cb8576033926d0b3c802155425b009880206e889a019823e1ea802e2a3894a20082b21ed8a76221913e1b79366099848a0bd83ea0318d520cb857602c926d08fc7aa00b8a8e25282b206a802620086121b68cfa60c83b2301946e1358b6e016823e111909e42a908e38f895e060833a0348f0d08fc89a12841c3200895e258903d00bc2b206a80261f4880200b89d625a87da44c80ba29c8062070878a16f848a223877247a89b624f878e24283622e791aa3198c8245b822b254827a34280f645641c30ac802e1f681af20089d61b6822900bc0261f488021ea802e126909e43c8a7201881c21b785be12283a647a914a1b093ee3738dbe3208e9637d8fda1f781ae3428a4a3ee80f646b41c320086da096402f00b86da14540a727496dd00bc7aa00987d20298a5e21f802e221844642d90aa16f807247a908a11893ee4698c823738dbe3f58e9637d8d0a06b87de03d8ac229291ad029c02621f802e221844642d90aa16f807247a851a42291123f5402f2219095009c7d22a5802e05f8026029890e1fc90ea24890dd029c02600b817e02384e6044815205284f209e87d24648a9620080a648493ba466968e20083f210790ea0fe90e243790da3cd858e25781dd029c02600b817e43a80a6101402700b817e1398a961f48802009890e1fc81c24ee81f6282891a1dc41f7248891232141c31338615009c02e05f808e1398112054814a13c80ae09e87d234291922a5880200992124ee919a5a381c2275913e40f8ef61b78c6225885a6077cb7e4b541c3)))) (q (q (q (ReplayFast.packedGroup 6 0x2ce800603e817e067905e0ac811b21f87c503ec02620090520098b3a00182b22328aa5035c87e417402f00982b22324027009802e035811a43780fa10f411b1f48b3a0ac921200840fb03e80d600b80262008b3a0fe90e2067802243a93a64ee8cf60e7892210784da3cc827a06e8e0e36480d248d40fb035880212f40d700b80261f488022ce811a00892121ed80d644c90ca1ea816e01b80fa44b89b64e993ba24e8cf60e785e213689f23cc827a393895a443899619e83ea0cb927d03ec02600b87d22ce811a0089212035876a44c40d700b87d20098b3a046802248488020488a0a275806a1eb80fa1dc91ea4e993ba33d844e1368f320898a8a035882d03ec02e1f480262ce811a0089212200812227587ae282806a05b87b62a3891a04e814e1e285ba0758d7e5098a8a2068ada03e81d9053c12204e802e1f480262ce811a0089212282891a20089d61eb806a49080c62b681da0348a8904ec02e1f480262ce811a0089212282816e0448d0a2548a8e09e82c20a4878a20884ea4908a2203181b6274871609b80a609c813a2b68576271914e07e882a1b591522a284fa303851d048c0262ce811a0088802048814e44f8c6247a93a60e787961b7827a06e8eb1053c1220098b3a04680222a3802e200814e05c81ba0708eb2113847611893ba1ca8bea45041c304680262ce8022048814e05c81ba01c8a761ea802e2008c8647a93ba33d8cb611384da3cc836256f8e4614a8ddd06ec57616e85a232193c63eb417305c81220098b3a04680222a3802e2008c5e44889b64ee893a33d844e27c8f324858eb105cc1220098b3a04680222a3802e45e8b064908a223218b262b68576450872a1148eb1053c12201c8a761ea80262ce811a008802e044827a0e78c8605b814e44885ba0a382a64208de227491e6450836211895be37094260f38729053c11a04880262ce80220e78c8605b81f601c87aa2a3802e04484ea031813a053876640a80ae0ce89723b58ead048c0262ce811a0088a8e00b880221f8c6204881721b785ba3ac879611d8b262ef8e0905cc8020468c6224480262ce80222a3802e13a8a22031813a15d8ef607081de40f412320f887e3a78d5a200811a318807229d80262ce802200b811204c827a0b082921b7907e041924228881b6274965a1c582722b6857645290d21b58e0a0d891f5046c02e00988020ac819e0469132126887e44b411b009802e06781220ac81121f48d0a046895225a877229c8ba205c419f04481aa1f4808a01591ea05a837905cc02e04491fa0ac878a1f48d0a2548026048896a32085be20089d606a808a015835a257891637b8f763de8dca3c095be1138462054878e09e923a479411b009802e048808a044880201c811a067817244f830a054412304481aa1f4808a01588022528a8e04882ee069837a2c998be2ef80f1069c94a17b8bba4fe81a5067c11a01c8a761ea802e04481aa1f4808a015835a47e8d0a009880205c814a05480ae09e82ee0c282da37880f244890fe1d5908225d817a2b6891e16f8c822e886fa5178d9a46a8b7a194865a118876643091420d594d505cc11206a87d2022805647e8d0a11384c20de816a44890fe1d5914224785be433416b02281aa24f855e530411b01c8a761ea802e04481aa1f4808a01591fa3428026200891221f86de3f68c8e04690f2252812209e82ee0b68d5241f896626986fa2798efe3bc8e923e587de29281572938c4d048c08a05495ba1308379046c02e04491fa200887e1b787d23428fda323891201c8a761ea81aa02280560d685be2e8964a46a8f763d987963a48f965df91e61f78fba2668a4a1bb8c4d03ecb9246e402f046802e00987d22008b3a10f841e0fe8ec242b806212287ae02e8f2e03e802243a8bc62a3816e16e8122438893a47a89b633d839e46190e627c8fe61bd88864378a860c594425c08a3628b8a2600d83360ce8bf23dc8a423838f362e78af60fc822a0d7825a36f8395048c88605540fb00b80fa42b411b00b80262008b3a10f83fa42b80621eb80ba03e802243a93a6031816e4388f3624682be06e40fb20083fa0ac811900bc0261f488022ce802e008816a04880fa11190961f68c2201a85ba2508316510918628d8a2e28980363f5817242a91ea26d8cf60e782165b18f72290908a24289f209e844e13b8af62b0861a0d886f62e783d6144822a09482d60c8819a41e417305b85ba200909e1eb806a0b0891a32381d635f952a5098e6638f934a0fd908903ec12205a80262ce802e0088a8e1f4880203e913212685e243289420c5944201782ba4618a3628b8a2600d84ae05c888e44b91ea26d8cf60e782165b18f72290912624289f215d84ee2bd844a18686f62e783d60da851208a82520b58322066909905cc44e11b8b5e2c9912503ec12205a8b3a00b883e05580fa1ff8eb622940fb0098b3a00b802205a8122055823e2a38172067822e01887d220087ae02e820647a89b633d839e46189f2) (ReplayFast.packedGroup 6 0xbb80d5076c04a009803e063808a201981e00e827a03581da1dc882e24f82825d78821076c02600f8806063808a09e81d2010803a04880d601281aa1d087ba01d926224f94c2428975e15d80b2348828241941d304384c20544123113847611893ea05480e60438e39035c02600f818e0228806607803a01080e261d97c662f814611380f6035896a208878e29c85be2c583621bc95d256f40d700f8026201818e61d84da113808a03898be01281aa00e874201087ba01c8076498893e53090a20798576056818602c8e224068f3a2df833102cca7601c891e48091163dd869d01dc07243f914224785be46993ca4a3404b009803e201981e0108b76009880600f981e00e8ad601080b201d886625a882e32b891629c85be50e804a3be8dd250b8dee4f58a522e8915256f8952113846232e8b622c8878d01dc02600f818e0228806607803a01080e261d807662f84da219896a1e38a8a0cd921d02cc02600f8806607803a01082b60a78076219882d01dc02600f818e0228806607803a03898765f198be1139066208907632b891616f80724fb403f0098806010807604e81d2009880601d813a048803a01080d602a82aa009880604e8ad600f87da30890aa16e893a33d96b21138eb209e82a65638d4d00fc026201813a2a38ad6010848a01881da07f81fa24e8cf65ac8b5a21b8a0a20b816e16e80b24a292763588a8a4df84aa5ec803e2cd41ff0ab82ba37741db1228026201813a2a38ad607681fa24e8cf65ac89862d689f226e88f623f8b3610d842e01541fb1dc92e632141db009880609e82ba4ae8c85035c026201807604e80420aa80762528026201813a2a3812200e8ad601081da1f690aa03587ba29d92fa33d96b2353855a2d6844e2b08af60d9858a56483962e78dc25b48bf250086062db92ea42341db2528026201813a2a38042122806206e87724be80c220b80b24a2817a3588d664df93825ec81da45489c618192f507dc94a00988065d28fee1d941db018848a4924077009804206382b20aa802606382b20108076074c44621b913101dc02606382b2048803a2018ad601080761f6896a1dc848a0188a7216f80c24af8a8a074882e02c928a05e8d624df94025ec92ee45489c62608cea2e59291074c93e00982b220182f626190a250c8b2e4548952070c8222dc8da5030c2ae0a5882e5f6882101dc026063812200e880601087aa0358a7606e90b642a891e16f926624f8e8a3a48f963dd93d642e898233a8b2e27c907a26689ba4888fd5011c0c2010403b00988062b5803a01181d2178912238b80721ea81c233d96b250784da01d911e4468dce05e83360328d15070c026201804201181d238b87aa10785e229d8072448803a06390f60c2893e24781c24f89265074c046009880600e981e01097be4bf96fe378818e43f90e21dc912e05e8306022891e29b87ba1ea807227697ba1f7872a02b81d1011c026201803a607804201188661e24077009841e201981e1e28a7601c844e13084da2b3807644640db07981f21818191011c026201981e01092fe13a818e61a81aa610830602280f6011810a27697ba02b80fa095896a44c90de1e388222a2896605e891629c8b160d889a20a1833611480da56f838e15d859a16c801607c882a27188ee15a85663e3856e13d914e45486d619a83be07f86322dc8eaa39240db3738dbe34d8f0237d822227980da108403b00988062b5812200e844642590ae42a969a6328d0235387da07680c624e98c65ac882642397222b0844e308907a15f81df09f8eb1076c026010880663287da03587aa5a68d4e05e90ae06390b624f830e247926642895ae3a390ba2568d9d00ec1220098806010803a21b8e2d070c026107880642894321b893de3f8403b00988062b5804200e813a03181c206e877244c90de08489c628298c65ac80620a880b20ce85ae20a844e4fc836608741c3009880604e882606e877100ec026201804206381aa0ac81ba25a877244c90de29c96fa340893e0c394ee42889525c8899a23e91522c38ba22088c6a21081c220a8e5a177837600e956a1e385660d8914e3038c3d070c3661c18ed258b41bb009817321b8041048c0262018042048813a030414f21d804104eca8e5024123009804206382b2030c0c203ec02617c40d7019807211140770d883360e3402f35a8525009c026200905203e87d200b9212009906220087c601d8662035905e47a935e4ee8cf60e7904240b844e1398f3209e892240e903206e807e046d1de5f040d7009802e1f480fa484811901dc0fa1f4802e48480261f1917a035402f009880241480fa0098aa600b821a232402f009906203e88022a9888e417893a4618ffa47a90422c4812219886f611b8cf626d89f20e7850a36d8a8e1f4903a0d8802e06e902e01d88861f198c253f8a3628b8a2600d98fe2fc96b22908b9e13b83e218683d608a8512096834636f8385048c0fa00988024e9888e41740fb00988024148026)) (q (ReplayFast.packedGroup 6 0x1158b72195400b00980422018ad600e8a962ed801a58e9026139918a0238c6600b803e00291824668cc62cd95fe53381d209380ae038832e09e8576011878a282882e2a287724548952246867a267815d011c7aa2198c8605b806e24895e900fc026201803a006802e4098c6602384e658e8bb62a5804206a97b600f80462a2896a1e2882e05e867a032804a1dc91b20648581012c91625982b64f09439011c02600e8a9600684e606a803e20197b600b9026319808e58e80fa017857617f819201185821ca90fe1d9891e4ad90e1011c03a0098a96006880658e84e64098c6600b81aa00f80fa01785fe15d97b6012911e011911a1a3891e1a18aad017c1aa00f81ea02394c2344912243887261ca90fe0d4891e16492b61d9403f5a380a100bc0e6371401b009880600e8bb62b5804200f8076006800a02c87da1dc8a0a4938aaa5ac816e01782ba15d860217a8a8a11391d2271882a19b802d02cc03a009801a002807600f88062ed8a962b587aa06e8c2242a816e00a89224938aaa24e8cf65ac85761808e3e2d684b6423833e2cd927226e8d4e26189f1006c07600f8026201803a2ed80da1f68772006948a25a401b0098042201803a2ed809602c8a8a12080c203f857617985fe20a89c60608b7a0cf866e006852e3198e265cf8e6648b878d03fc026010880600e8bb602580b22a2848224f90de06a8a9609381f207b878e0bd82de03f8b1620b8192208867a0d486f20eb835a0dc842220a8d2e1648e6a49740db00f803a009880606e90aa036948a42d40db00981ba201803a025803e42a80b238f90ae01d891e29b80da15d85e617f8ac24238baa0608b7a0cf866e5818bd5036c91e00981ba201803a025803e42a80b238f893e1ea81aa01d8ad607c81ee09e82f60568d4e06480ca36a90ba2608cea2e589f230a8c3626e86a630640b32a58ad62bc407700f8026010807621b8026201803a2ed8e2e62b877101dc03e00e8026201909662b90a9012c03a009880610798ae438404700e802620190f662b90fd00fc03a00988062ed804500ec0262018ad600f981e0128a8e00e913201d912e24e8cf65ac968a5208b5a130827a4328b362488bb226e8bfa2fc89f215d8b6e4c04077009880600f981e010807600ec04a009880600f981e00e8ad602c80da43790ea16e892206390e25ac968a0bf84da09e8d9249e8e0d063c026201803e60780422dd80db02c804a009880600f981e00e8ad6036818e1dc8a0a5ac968a0bf816e01a85ba11384c2136827a20b878e2a280ca0d8833649e88be06b418f03680b20128a8e009880600f981e00e8ad601087aa1ee807229d818e069827a07e893a33d96b20bf8b5a13084da2cd8bb226e8bfa2fc89f215d8b922568eb23eb8dde39181820ce8e29069c18e01c87aa02c804a009880600f803a2b5968a02d8c861ca85ba2488336347418f01c87aa02c804a009880600f803a2b5844e11d96b21ca8c8602d816e16e892209e964e5f240db02c804a009880600f981e00e80fa282816e01a85ba24682c25f28d863638dca3c280da11384c2136878e2a283620cd8385036ca8e00988062b580424668b6a4548c66258939102dc4da5f440b30128026201803e6078ad6010948202d80262018ad600f804a520981e02c87720098042201803a00f80b207f804a2a381a62b5807229d80da09e830a0b68726420836616286ea56f8dbe3728df639a875a2128c660408b6a1309141036c026010880600e803e02c81fe0128a8e069808a25281aa2b5968a03681f60748726038833a16891420d997c60e18b164208dbe37d810102cc0260128a8e00f81a60228806607803a01080fa20a836616280b209e82da0bb882220b86ea05e818e0708e6a39b8dca34b8d3656f8a3e040878e13098be46680ae5ec9151040c10246b41c300988062b5875a1d28c6619e8b6a1368a89063c47611881232a295e21e340b300980422a381a6201981e20a858a0d9808a25281aa0368fee04881d20389876271878e5f181461368b161b9882203d8a8a108829e19b8d2e5cb404b009880600f981e00e804206381aa022804a10f900644c891e29b80b244b830a498893e53090a207484ae5d7857644d91263208ba21bd909a4f589aa3d980d73e5964102cc026010880660780772199131012c02600f818e02281aa201981e00e804201281fe01d840643790e22478a8216f87aa0c2926224f90a20748fe65d781e643690e632086f642c815a2dc93d62c689aa517874e3d98c1e3124077009880600e803e063804a07f808a60781da01d896a1dc8a7216f830a498893e42889525d781c245440770358026010880600e803e063804a07f808a1ea807229d80b20c290fe01d8de216f95e262f817a081c72a02b97ed02cc07200980421ee880600e803e063804a07f808a06a87420748076498893e53090a25d7857602c90664408fea0d8810246994e60c741ff022847611881220c291425788729035c026063803e) (ReplayFast.packedGroup 6 0x2498162044808e137941a1c98baa16795fa05282fa0b88de206280f2420897606697fe18d8b6e0d28765058c07a44f812e055409b03a809a0c1913e0018fc204bc89242a409b00180ea3f081f6058407b026802229881da1eb807a04b83020c480ee06281c2205805a22484463088d4e171816e249897603395ea5fc81f2046832e0cd8b6e42e908e38f92961df8e99076ca6220187d2126913e31885c626d816e01a89260758d863638dca3df94621cc903e3f68cf2076909e1c789d63ac8b4219041db01a88061b091be45287363ee412f026802229888061f487ae01e89b604b81121c7991a07b913228285c605b806a24981d635f8d8e4c194263df89c62a294621cc8356134881e45489520628cf22bb8b962ca8f8504bc806026802201e89b61eb8a62070893627d8a022568cf204b816e249889211190ba17181f1070c09a06c802101ec7ae298912e0698c8605b806a24992a235f8d8e4c194263df87661ca873251883561ab875640a8cc22e58aee30d8c2e2648c1644a824601e8e99026c00602683060c390aa3f0817b224913d026c80607681c205e8a6202681ba07081b105ec80607681c20018fb60638179076c0063f0913e298809a0564127201802e04991221b7800614887d207681fb1c7889242541db04986de00185222208789049c27a20187d200b812605581da253913e2248c5642a41f706a89461aa41db09e8806315815606c81bb275889e42741b322081b9058c0ea44f815b2208771055c8061f480063f08fb652e894e05e412709e88061f4802e055818e298809a04981121c7809244f912e32181a605481461eb816e01a844e1348205049c27a0638a62026880604989b624d816228089f633c895a06c815a4278c620a2907d06cc446432828a426415b1eb812e05b892617181f242e828a412412f2248c21049c27a20190aa44f912e32181a6018828a42081b6274812604b96f2450875631e8d29026c8061f481aa5fe89460268f5619985f653f815a061857642a913e44b87661eb80ba01884920ce9701063c0063f08052060c09a2054157201802e06081120638a62055913227587721eb89b6070991a282816e24985c606c915225c81f106cc9b609e800633c90ee280882e23c827e06c8821055c02e20181820638a62044813220f87aa24781da07a81ee3a7849a44f8c6236c89b605b85c66468af607d903e324946207c8f763de8f66256897a3a48d8a3e589c20b287de0738fda097826205541f720189b609e800633c90ee2808d5223c827e41f81b306c812e2cc41f32dc8c9251741ef220818d07ac07201b90c9076c806070888244f41c31f4811206a808a015816a5218379063c1120018fc201489b6467808a336991a5218b31060c18206389d606ec8921f641a744b85c6321418f060818e220909d063c89e060c0063ed817b2b2807f2218a7d00bc02e00183ee01f80c321c804101fc00601f83ed019c86a25a402f00b8066201804258d887203040fb21a8789029c7ce1f2406701980a5036c0062228fc5029c0063f1880222290f1019c80200b80a6036817a03e8ca629889161f4880203f8112023919206082e22228065060cc5603f40673188fba41f816e528402b00a8c220198a0905ec0da00b80a620080fa09e8c5609e87d2001817a06d89d204996f204b8b32218417b05e8c220a4907905ec29a0af90a5058c7d206d81262ff40db00b80a624587d220080061488fb63f387ae25780da0588aca044808e13791923f2887e57e814a29f82fa0b891c606280f24118a2e0d2819a18d8edd058c006200815f2238fb5046cb7a16d8ee1036c0063f3827a0af8c562b240a720080a603e809603680ff200801b228801903ec88a1b740a7025800614880a6036c1120c195f9029c80200182ea3ed402f00b80a621c8021032c1b61f3809220d9442239810a05180e208240c3001804502cc8762b240a700b887220f880600180a361180472198a7d00bc042200802e008804601d407f200807722283f9011c02e0088042200803e011802e008804220089de01d86de43c8c622458ca605b806a171805e1908d7e363930615189e227588a24708f7e3bd8336427903e1cc8e0a0248fda2bb96523308161017c16e17197c9011c02e010804601d827a1f488021b789d631882be0a4909e41f811202481b6274805d01dc02e2228021017c0a6596920d012c06201a8c21011c02e225802100fc88a126402f010802e1f48ae2200800629f803b22289d500bc042009c802001889621f8fb5006c88a427400b2ca9919001c00a2ce802e001801a009880604e87c500bc01a00282b21f1401b002802620190622b580fa417801a33d96b2113802e19881ba2a99182520968a50784c240e902e09e9032410807e16e8922046402f0098806010800a00692fe215401b009800a03e905e41888062ce800641a81aa2478a6e06e8aa602296fe0c29262530866202d81d24288ffa15d8e36410906e32086f6))) (q (q (ReplayFast.packedGroup 6 0xb080566468baa300832a0d68af62cc86e64038c3a03794061d6819a39a8e6e34b8f0210889e604189b23568eed037c0065338c0220187d2044919200b87421138456344814a37c861e03786ca264818a1008c32193853d009c88200180263f0407b00e800a20187d200b800601e8fb644f909e298891602381124648fba1648baa5928f7a362802627597fa5108c6223988ee05b82c2328407b00e800a20187d200b807a32a8a6222080fe00f860a22290aa321877202381170449442170919223c88e64968726015991a2ea835a2bd8d4100fc03e222877103fc48611c888a42a872a45087722a8983903ec472080407f06591f101ec7ae0df88061f4883e1d080063f08aca4c48916257808e04491923f285922ea802629f8aa25fe94423f3951a23c88e623b816e0b0811a53380566468ca2300835a2cc8d8635e8d8e54a881a1b98c3a3b58e323c28e661d48552279875a0f7819a26c8e760d0403b00288061f4803a253800601e81da3ed407b22487d2253800601f403b00e8892228913d00fc7d2025978100ec0060578fc1002c8061f4803a01e80fa002849a111871e2209131002c0fa201803a26d87d2002805a01a807253f817a1f681aa24f811205a919e00f8909002c07a00b848e16f80fa32a803a20187d203f8926045800a427871e275400b26d87d234a8afa047871e205908a3f58032002411f26d87d21f6878e2548b2a0474117249848e16f8a6232a880626d8eb24fb888209e828e427914a41f811206d873a04583925038fb903fc02e16f80fa01e8caa00e88061f480fe05e818205c8d2a275417b282871e308417326d87d206a893e060890a1f6878e05a919e24a811d03fc07a00b848e16f80fa32a880600e89b61f4891e4fb8882318909e45281aa24f816a467811e24a890903ec0fa126889201e40fb00b807a1258a6232a85be01880fa05b89260ae81d64fd8d8e29494c503ec07a00e88923188182076407b201803a26d89de1f480060148fb606381aa24f8a7e24288862b2811205a919e00fc92a646403b20187d200b807a32a803a24985c200f913e44b848e01a8afa34a875645089ce04a8b2a218403f05b80fa01a803d03ec2c217089262988caa075888a363849a3df848e5508f9100ec07a20180fa00e913e32190aa5fe815900ec172201889603f97fa00e40fb01e80fa05e41732228c6103ec8a201ec8060018fc20148fb62238aca5fe802629f406722490ad00bc06600b80060fb90e201e90ae03e88023d48042055c86a43740fb019802e438807a42b80060fb88060fe87d21c78882437407b00180660fb8ec601e887a34c407b00188920fb406700b807a43f80063f180fa200804205590b63d48065055c0063f181f603ed0f220187d20018fc602980cb42d871e2208969029d0f200188923f1407b00b807a02991220018522200804203290963d480f9032c00607d8521029c80203280a60559692069817207b8a6207e816e07c82061f6808e13792a655c941a454882220a8c92528420720080425a4886a07b41f30298156200969207c81ed07ec8025a481ee07e804107bc0420018fce29f87a215d859e16d8fca3b783720d4886e0e88ac9069c91e2498a0905cc0ca029815605c969206981ee08187da02384de624957220b827e208420706e817107bc802010969207e41a72008042029815621e81730018fce05c8aca02384de6249572339827e41141735a4800629f880205c415705596361dc41572008042001886a3f040a7200804200180ea029809a3f040cb2008042032815600881a607b891e2498a0a1f3871e21e8c2107bc80201081ee1f3871e08289365738a12205805a1f3871e29881f630885c60178d8e4c18f7e42387325188fd642e8cda51141ef200804207b8312081421301a913107bc1ee082c87a11141ef21e8c221f685c61e841a7298815644b81a632192a201a89263618d8e4c18dca3df87661cc94621d5902a2ba8cc22e586b66048c2e0628c1644a832e0d593220e640cb055802203281f607b891e2498a0a30887ce1c741ef07d88020108afe09e81ee1f3871e24d881630884465bd805a00c803605b85c63f5944e2e88c7a1cc907a3de8f6626a8d8a3e58c4e09781cd07bc1f6200804209e81ee081d2a620d820621a9131081cafe29881fa171886a4548a8a32494622af847e5d941fb21a8a09032ca62055827a001912e0698c8601a892606e87721f387b207d90aa02480ca55590821fa914209f8a1211a836237883960388dd220e8f7e263946240a41f720081f321e804106ec80221a8041055c1ba05541c321e87d906ed84660b880201081ba07081ef21a87d9070c802010982e611887a06ec0062b2886e29f415720080420018fc2049d846026c86a1dc407b00b812601e86de001852244888061f4888207e878901ec8061f4807a055809a52e894e07081b9076c89e27541c320194ba1f4816325381b1026c07a0558a62026880644f8c861eb816e) (ReplayFast.packedGroup 6 0x4158872005401f00288061f49052005801e1f1802e00ed05e1c788922a9402f414888a005401f002905222080170018fbd002c00a003840600b80162008042007843e00e90e25a48155007c802010800e29e803a438886a43798463d490ea42b816e249801d00ec026003401720187d200283fa0038016438803a437871e019403b002800e22083f9005c00a01d800f00183ed002c00e00590fe0018fc60028802010803a25a8f5221e90b500ec00e0018fc606e8009005c0060038fc60098009003c00a200804200b800e005969200e8caa2988afe00f81a60148a0a21e87da023805a017942e399884201e882a512878e04384b2054957209e95a2208407b00e8a625a48052200804200f8a0a32a81a6170887a1f6808e016805e3dd8f4e4d88aba50b8e660dc807a1328a8a4ad8abe27191520d485ce26083ae286883a038875e20b407b0dc808e5a4989255c979620b882217395f6271405f02385c229896920218ece1cc946220a8b7a25491520dc81be27189ba2608cbe17389fe27c979623a813e45c405b12184720484053200804221a803900fc802010803a2bf8a6232a969206a893e025803e230891e21e87da160830a46c974e064882a62480e2572844e12c81463dd878e03d933500fc09606a803a32a9692200804221e886a1f6858246c94c206489c615d98924ad84ca2a2403b5a48802010800629f803a3f385c21e882ba0a382a62b29046339808e038954d00ed6920018a7e247880201081aa025886e2b2858246c94c23b7819215d941e6248c6613292b637c4017003800a200804200b801600e891e249803e06987ce21e817900fc03a24788c22438a6232a880201081aa060913216f848e21e87da02285820c294c200f80124a0882a174819226180e227d814626689ba03d810e254878e2e886f60d898520c7403f060918e014882a37485d23df81922f389862e889f626e895100eca6220080421d0803a4c5887a00f886a01e87ce2058f5205e805a00c8036111807e3dd8f7a3728d8a0e58eea01783622b0827a0a3908a2c2907901fc0861cc8ac25ba8fd501ec8020108caa298803a21e803e21a87424c58a0a44c87da01a807a3dd8f7a3728d8a0e683964a183360d8882e2a2878e129989101ec06a2008042298886a1cc94622f689524548a5226e898232f817650d403f1d093162988caa2008042113848e121847211190ca39391263d498925789132443805a1ee82a60b4403b298880201081aa24f818221e803a21a91321f685be02285820c294c200f8f7637295be0d9836220a878e174810e5518191014c39a0e5833a0d9934e271403f298873251889524548cbe569403b123848611c8446393912602295e1005c00e277800a200804200b80060148426063893e16f8a7229f891e01c928e3a48e963dd8dce4f5900e260886e2b2830a07f8a0656f8c66550400f002800e2008042005802658d8099009c802030401720080420018fc2219963629f400f002802e00580262008042003803a01a8872321400f1d080264c588020108caa003803a123886a21c90aa1dc8c8602487ce51088f2239803e043810a45090820d8828e50d403f1d08006015835a50d827a0a3842a420403b21c912d009c80201088720494017002880201080063f080a2014400f21e8006092400b00188061f4800a3f190f200390fe032800a029400f00280da43c400b20187d220f802e001800a00e801626d894e00f8caa298800e3a7909e2758d5a0238112247991a4648af60098fba31885922ea917e05b806e1908f7609e828e34b8152041844e12c91ae452400f00f8a6232a88061f4894e26d807e016800e01e81a600a811264691922bd888205e882a1708baa45f8f763de8f4e36280fa2d1878e11391f205481961fe407b20187d225389b600180ae01e87d902bc88200f407f2988caa1f4894e26d800622087da0238112464991a20a80261648baa182817a45f816e3dd8f7a3d38d8a03e81ce01f878d021ca622ea917d01ec112009991900fc8061f4894e26d80063ed8aca29f87ae0238112247991a4648fca16480263f3816e01e806e05b8a6e1eb88122068baa164811226d991a2bd891e001803e19081d63208d8654a8fd257a811a34b8e923998b2a1f78c0229586e6094841a0f6874901ec08e001827a0a382a6054904633984b206d827204d878100fc16e164891e001844e55c8152052904609e82fe02b819a1908ce61d188124cc402726d87d206a81a224f919e6088b31005c03a002837e20187d220f802e001807a016801634c8fb644f909e39f8d4a32a8a6224581124648fba00989d61ef80862a8944254688e6533991a4528af6512402700188963ed401701e805a00e800a20187d200b80260058caa298803e18280fe22290aa32181161dc401700b8806002803a01e8026003801601687d220f87420018fc22b28a7e4c4891625781122a897fa51091921fa951a3f388f22398fca28b8a2653385c2)) (q (ReplayFast.packedGroup 6 0x1c8a76007801a20080421ee87aa277800611381fe6248fce339892216e93721f7403b0068802010886a00780360c4801a002893a5fa88324fa844e33f803a15d9722507957e00184263f38ce6077904500dc01a200804221a803500ec93a39540370068802010800621b8ac900cc00a2a78472121878e60e8a89009c00a2a7800615d858e1698fca5348edd007c032002801e2e3801a200804202680260064033002801e2e3801a200804200180463f0402b022800a25281aa0018b8e29f807229d82ee3fb95ba3b792e23f2401f007802a0068802010887242a402b00781f6006401f0068802010800602c8fc1006c00a00188061f4801e006893a26d802a00c894e27587aa29980363ee804a427917a044803a1b7991a318816e01b8922163805206581b6073907e3618d7a1ba8e9238c8f261f740535b891f22cc404b00a880600687d200c894e275889e00740371f481be2904033201883e00a87fe3ad801a26d800a24e89de00787d2001849a014804a1b7803242788aa044803a2188c6216e8eb209e828e0a98a0227d907e0178d5100cc01e006802a126805229a880620f8d3239f89b61f4800a227806227587be0608816318803200d886229096e22bd8fba3e68fd9012c01e00a849a29a880600689b6002893a45e98c633f88265c8909e3ee8a02318804a41f859646f827a06692a9014c8060028492123909e45e86dd00ac80600689b6002893a1f4800600a811221880522e28ce23cc80762a78f162fc8b3224191f101dc01a00a800a24e880626d80523388a0209e803a3cc818a2e287d248487b645e81321eb801e00f8076220881a05e91321e2882e019816e16e88d25c08a8a0cb833a2bb8a3a27186ca15085d62f9882a328936e3ba407707a821205e40674c99131014c80600689b61f4802a044886200280060148cca2cc806612c91f257f8a9e57c94ce0bf834e03c4067201801a26d87d200a8112218800600280523328b32319893a00e8af645e921204c87ae007803e220881a05e9132454878a05b806a12385ba2d197023d3833639a8a8a0f984a60f4882d014c9b624e93b500ec9b61f481aa00e890900ac01a00788061f4816200a402f33f802d00ac7ae006801e002805200a8c22111816e01a8a6a019909612385ba01d90ba2e2807a5c080d20338e3e1b48d4d01ec00a3388b8a0cb83360ce8e3e4238aee4e286ca03b818a30d840e150853e08a83ca175850d01dc02a01990960078c9e201802a00784460148c2201a806642585ba34a908a04a848e29a801a26d87d200281b221888162bd80362d18a423d28ac24e08ee9019c01e00a844629a8052308806a05b87ae201801a26d800a24e98c633f8ac201d89fa0628d4e01980ce423833a57b92dd01dc01a0028cfe20189b624e81e1019c5fa60c8a1e1a6405b1e28c8a2544053007801a06081b100fca6629a913100ac892007401b00788061f4800a00f913e00a801a007403f00788061f4800a014801e00f812d014d212056803f222801d00ad21222589d5007c8061f4800a0018fb61eb802a148801e24e89b60148fce05b803e1098a9e2538a7e01b89222218aca044808e21891923f2858e016881a20495ea4b5832e2db94ce1bf8b31016c00a24e800609e828e0a989f60519046339823206d98a100fc0062018fb600a852200780523f389b6002893a1f485ba016803e2b292120448a7e2188eb209e828e0a989f62809046339805f33281b662882722cc823210c93e900fc8060018fb600a852200780523f3805a16e806a05b89b6002893a1eb87d204c80ba0ae8eb229f8a9a20580361f88a425b8890a28d8a2e2898fca3f48b9e0d986ee00f81ae3b7833637c805e01981c606690460b580ee06280762f889f226586ca30b84ba103407714e841615040670018fce35e952a38c8e66154854e1d2819a13d8652411853e0b58189017cb9e27d8a023198ce22f88bde26584f61b18535016c5ba01a816e1eb87d20028006113848a11d84622b28df2300921204483d229f8ce6248897603392860a98d7e57a937e0cb97b2088900e194865a2bb84020f290bd014c9b6002893a1f4800606a81822428a7e00e88862b2403b06a808a4678be2530402b0018fb61eb88061f4800a007917a24e8cfe2b280ba00e84262a7894e18380be13180ea60c8c0629f802a4038df23f38ede10e8b6e24889724c2403b00e80063ed8806002801e45e8aca02e98c63f28cfe24e87ae01883660148fce05b859600f81ae3b7832e0cd85fa2e4869a4b4983237c818a14c850e28483021e4863e47f8a05014c00a209801d00fc33a15f81ad00ec006201800a007917a2b28cfe26d893a3ed87d2113802e109847a37c888628081e229f83022bb86be2a687e203b8a36104402f2a7860e3018a32344401f0018fb620187d23f0800a001887e2238a7e4848ac9005c02e20187d2414801622087c62228039002c00a007802f00b905e415801621a887a1f18f522a9402f) (ReplayFast.packedGroup 6 0x3c012001872200380422018bb6005400f0048006006883e1f4894e0034013001840a00187220068002127801e2a38b9224e8cf63018bf218185d62ec871a01a801201088061c38ff22b5813a2c396b2272844e29d87ba3e640130018722006801e33d893a0008b922a38bf223e8a02241890230185d620091ea0de801204493ba0508055004c00612780021c8801e0318012200801a47a80321188cf624e8b922a38c0617580261b983660de8bf223e8a0209e89f224189022e7860615d80221d2865200a831628d8a265ac8f7213b8af608a824208e840e14f83ba13d820d00ac80200180021ed80aa5b5805613b8f41008c0061c2849e000872200780c6004880200691ea00c846233d893a2e48a8e30185d600986e60d986061c6806a2fc88fa27c8a022e7857639a8e5e37286c2469838628f802e0cb831628996b213b825a08a401f001849e1c8801a00890fa0ac893e29c801e010880627287ba00a801216f80361c292620c2808a3fc80b648f975e0748ba23208e52404904e458867e0db403700a801216f8a72001872200680021fd92be394803628b8b964048c9a4a686825f38de900dc00600a801229c872200687f64af8e5216f8ad600080364a68c663269012260929100dc006000802a0048a721c8801a1fd92be394835612285be0ac89ca1ee807219480363fc946a0d9870e17494f615090d6061865a37a4037006893e001872233489ba50c89f20bd898237a8682404402b00187220ac89ca00696fe309401f001802200687220ac88020678b6600b401b0018722006840a00280060008a960d4801e2e4860234484e61c298062d59176053880208687b5007c00600780422018bb6465401f00190fa0008a960d481660048cae00788021f4802a1c682c200d870a139808e53381120ea81520528f6e00c8d0a0d6804e0098bc22ea86e600e802e0278a2e289902234185061b38f3e08d853e13d8bde1158e5100ec0061f4811234290fa1c6892e0048cae1f58a6e255964a2428f663fc899a03540370018802223914500cc006458402f00189c900ac83e00182b205f800e1c2401f00180020d4857617085921c680960eb8372009401b0018722007802a1c28b8e140800600a870a2e3801900ac00600a936a1c4813a22689c900ac006002888e5a84027001870d007c0061c880220ac850200182b2006c00a272800621f96a1003c00e272401721b89c9004c0061a4400f22196a1002c712001c016001800a00490de2e390ae2508a9a00395ce22483f9004c0060038a0e21a888234e400700280060068802010801e24e803a00a8a9e0098a7e2bf802e1e2803e0118f820238032282975e16a816e00d882220a828e06686ea1d68e6a39b8e6634b8d8a389810207283221e388c200484b25a3989227191ca20b4047002801a007893a00e8026012403f002801a007893a00e802600b878a0018a7e00a8a9e319805a3278bb25c1915100dc00a006801e24e803a009802e1e2939e00a402f002801a007893a00e80060098a7e00a8802010802e07040270068802010886a002801e24e802a00d808e16a802e006975e3e0880201080063f390461488fca05b806e24880260a3819a1ba803e075402f137802d00fcd7a36b884e211826900ac00a006801e24e803a001802a29f913200f8046017878a0148062282816e01a85ba01d8c663388cca4548952019827a0bf82e620b88220f9897a1a086fa39a8ab2366406701e801e00a800a006893a00e806627d898620b407b002801a007893a00e802a01d8cca2548c66017878a44c806228285ba011800629f803e20080422bf899a26f88220a386fa562875a2948d2501dc01e002801a24e803a00a805e1e2800629f80760168c9e26e94de454407700a800a006801e24e803a014941e20b80660b98822017878a0188a0a0a9913216e806a011800629f803e01d8bfa01e89c6175882a1ba93a901ec33a56095f501dc02a002801a007893a00e805201982e6208805e1e2806228282a601191322e78bba20a819a56a40670068052002801e24e803a00a805e1e291320188a0a16e800629f803e2348a8a03980465e493ea45484a60f9878e39a836249140630078052002801a24e803a00a805e1e280460018a7e00f913206a808a489830a079975e56e94c25078186567882220a857631989c645483661ba867662695bd017c046002801a007893a00e802a0018a7e00f88020108afe44c98c633f882a2098a0a014806a3ba92b20c48dbe5c891525bd8a023e58822254899a1c18bae31b4053002801a007893a00e802a012c00629f88020708041011c02a002801a007893a00e91320018a7e019849211f87da6038a8900eca9a573402b0068802010886a00e801e00d800a24e801a0018426148804600a8fce16e8eb20a382a64119416339402b007800a24e801a00181aa02292260c294c2160975e56e941e00a818656785764118fca3198dca3b7900e1ba8e6a50a4047))))) (q (ReplayFast.packedGroup 2 0x3804220180121c28f520e04013010887a000400f002800e00187d21c7802e20f800222096a1003c0061c280063608001002c00a00080c2000800a001883e22296a1000c0060048722006800e2a580060008b9218083c5003c00600080120d487222a5801a003870a27b88062b58081) (ReplayFast.packedGroup 0 0x20019059000c00a0008006)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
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
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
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
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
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
  have Z353:=m.sepC 7 (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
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
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z518:=zu 10 0 [11,14,26] (by decide)
  have Z538:=zl 10 0 [8,14,2,26,42] (by decide)
  have Z543:=zu 10 1 [11,14,2] (by decide)
  have Z546:=zu 10 1 [11,2,26] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z555:=zu 10 1 [14,2,26] (by decide)
  have Z556:=zu 10 1 [14,2,42] (by decide)
  have Z557:=zu 10 1 [14,26,42] (by decide)
  have Z558:=zu 10 1 [2,26,42] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z621:=zu 12 0 [13,14,28] (by decide)
  have Z644:=zl 12 0 [14,8,4,28,44] (by decide)
  have Z647:=zu 12 1 [13,14,28] (by decide)
  have Z669:=zl 12 1 [13,8,4,28,44] (by decide)
  have Z670:=zl 12 1 [14,8,4,28,44] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z701:=zu 13 1 [12,15,45] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z704:=zu 13 1 [12,9,45] (by decide)
  have Z706:=zu 13 1 [12,5,45] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z731:=zu 14 0 [15,10,46] (by decide)
  have Z736:=zu 14 0 [12,10,30] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z777:=m.sepC 15 (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  intro h3 h5 h9 h40 h45 h53 h57 h67 h69 h73 h81 h106 h109 h115 h117 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u66 := (R u67 (R u65 (zu 0 1 [1,2] (by decide)) 65) 67)
  have u37 := (m.pinC 36 0 (by decide))
  have u101 := (m.pinC 36 1 (by decide))
  have u104 := (R u40 (m.sepC 39 (by decide)) 40)
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u33 := (m.missC 0 (by decide))
  have u97 := (m.missC 1 (by decide))
  have u107 := (R (R (R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u106 106) u109 109) u121 121)
  have u43 := (R u107 (m.sepC 42 (by decide)) 107)
  have u114 := (R (R (R (R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u50 := (R u114 (m.sepC 49 (by decide)) 114)
  have bk1 := C4Bank424224421x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk37 := C4Bank424224421x37 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u37 (@R f) m.upC
  have bk41 := C4Bank424224421x41 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u41 (@R f) m.upC
  have bk49 := C4Bank424224421x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224421x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk101 := C4Bank424224421x101 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u101 (@R f) m.upC
  have bk105 := C4Bank424224421x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have bk113 := C4Bank424224421x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30252 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1,(R (R (m.outerC [1,50,55] (by decide)) u66 66) u115 115),bk1.1.1.1.1,bk1.1.1.1.1⟩,(zl 21 1 [20,23,17,29,53] (by decide)),bk101.1.1.1.1,(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨⟨Z320,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z320,Z320⟩,(R (R (zl 24 0 [26,28,16,8,56] (by decide)) u9 9) u57 57),(R u107 bk105.2.1.2.1 107),(zu 63 1 [55,47,31] (by decide))⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,(zu 27 1 [25,19,59] (by decide)),(R (zl 47 1 [46,43,39,63,15] (by decide)) u104 104),(zb 22 3 (by decide))⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z819,Z819⟩,(zu 30 0 [26,22,62] (by decide)),(zu 54 0 [55,50,22] (by decide)),(zb 47 4 (by decide))⟩⟩,⟨⟨⟨(R u67 bk65.2.1.2.2.2 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 bk65.2.1.2.2.2 67),(R u67 bk65.2.1.2.2.2 67)⟩,(zl 22 1 [23,20,18,30,6] (by decide)),(R u40 bk37.2.2.1.2.2 40),(zl 62 0 [63,60,58,54,30] (by decide))⟩,⟨⟨Z396,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z396,Z396⟩,(zl 25 1 [27,29,17,9,57] (by decide)),(R u107 (zu 43 1 [42,35,59] (by decide)) 107),(m.conC 6 (by decide))⟩,⟨⟨Z712,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z712,Z712⟩,(zu 28 1 [30,24,60] (by decide)),bk49.2.2.2.2.2,(zb 26 5 (by decide))⟩,⟨⟨(R Z905 u50 50),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R Z905 u50 50),(R Z905 u50 50)⟩,(m.sepC 31 (by decide)),(R u40 (zu 55 0 [63,39,23] (by decide)) 40),(zb 55 0 (by decide))⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z164 u3 3),(R Z164 u3 3)⟩,(zu 23 0 [21,31,7] (by decide)),(R u40 (zu 39 0 [37,35,55] (by decide)) 40),(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨Z479,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z479,Z479⟩,(zu 27 0 [26,25,11] (by decide)),(zu 45 1 [47,37,61] (by decide)),(zb 11 2 (by decide))⟩,⟨⟨Z780,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z780,Z780⟩,(zu 29 0 [31,13,61] (by decide)),(zu 51 0 [59,35,19] (by decide)),(zb 34 3 (by decide))⟩,⟨(zu 19 0 [23,27,51] (by decide)),(zu 31 1 [27,23,63] (by decide)),(R (R (zl 57 0 [56,59,61,49,25] (by decide)) u50 50) u57 57),(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z262,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,13] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z262,Z262⟩,(zu 23 1 [22,7,55] (by decide)),bk41.1.2.1.1,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨Z565,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z565,Z565⟩,(zu 27 0 [31,11,59] (by decide)),(zu 46 1 [47,38,62] (by decide)),(zb 19 1 (by decide))⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z796,Z796⟩,(zu 29 1 [31,13,61] (by decide)),(zu 53 0 [55,37,21] (by decide)),(zb 40 3 (by decide))⟩,⟨(R (R (zl 20 0 [21,16,28,4,52] (by decide)) u5 5) u53 53),(R (R (R (zl 34 0 [32,38,42,50,2] (by decide)) u3 3) u33 33) u43 43),(R (R (zl 58 1 [59,56,62,50,26] (by decide)) u115 115) u121 121),(R (m.outerC [1,14,62] (by decide)) u66 66)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1,(m.outerC [13,22,62] (by decide)),bk1.1.1.2.1,bk1.1.1.2.1⟩,(zl 21 1 [23,17,29,5,53] (by decide)),(R u40 bk37.1.2.1.1 40),(R (R (R (zl 60 0 [61,56,52,44,28] (by decide)) u45 45) u53 53) u57 57)⟩,⟨⟨(R u67 Z333 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z333 67),(R u67 Z333 67)⟩,(m.sepC 25 (by decide)),(zu 43 0 [41,47,35] (by decide)),(zb 0 2 (by decide))⟩,⟨⟨Z692,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z692,Z692⟩,(zu 27 1 [31,11,59] (by decide)),(R u114 bk113.1.1.2.2.2 114),(zb 24 2 (by decide))⟩,⟨⟨Z823,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),Z823,Z823⟩,(zu 30 1 [31,28,22] (by decide)),(zu 54 0 [50,62,22] (by decide)),(zb 48 2 (by decide))⟩⟩,⟨⟨⟨(R u67 bk65.2.1.2.2.1 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 bk65.2.1.2.2.1 67),(R u67 bk65.2.1.2.2.1 67)⟩,(zu 23 0 [22,21,19] (by decide)),bk37.2.2.1.2.1,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨(R Z404 u104 104),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z404 u104 104),(R Z404 u104 104)⟩,(zl 26 0 [27,30,18,10,58] (by decide)),(zu 43 1 [35,59,11] (by decide)),(zb 5 5 (by decide))⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z721,Z721⟩,(m.sepC 29 (by decide)),bk49.2.2.1.1,(zb 28 4 (by decide))⟩,⟨⟨(R u114 Z924 114),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z924 114),(R u114 Z924 114)⟩,(zl 31 0 [30,29,27,15,63] (by decide)),(zu 55 1 [54,63,23] (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨⟨(R u67 Z174 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z174 67),(R u67 Z174 67)⟩,(zu 23 0 [19,7,55] (by decide)),(R u40 (zu 39 0 [37,55,7] (by decide)) 40),(zu 63 0 [61,59,55] (by decide))⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,(zu 27 0 [26,31,59] (by decide)),(R (R (zl 45 1 [44,47,41,37,13] (by decide)) u106 106) u109 109),(zb 12 0 (by decide))⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z784,Z784⟩,(zu 29 0 [21,13,61] (by decide)),(R u114 (zu 51 1 [49,55,35] (by decide)) 114),(zb 35 3 (by decide))⟩,⟨(zl 19 0 [18,17,27,3,51] (by decide)),(zl 31 1 [30,29,27,15,63] (by decide)),(R u114 (zu 57 1 [59,49,25] (by decide)) 114),(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z266,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z266,Z266⟩,(zu 23 1 [21,31,7] (by decide)),bk41.1.2.2.1.2,(zu 63 1 [62,55,47] (by decide))⟩,⟨⟨Z590,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z590,Z590⟩,(zu 27 1 [26,25,11] (by decide)),(R u107 (zu 46 1 [42,38,14] (by decide)) 107),(zb 19 5 (by decide))⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z806,Z806⟩,(zu 29 1 [21,13,61] (by decide)),(R u114 (zu 53 1 [55,49,61] (by decide)) 114),(zb 41 3 (by decide))⟩,⟨(R (R (R (zl 20 1 [22,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(R u107 (R u67 (zu 34 1 [38,42,2] (by decide)) 67) 107),(zl 59 0 [58,57,63,43,27] (by decide)),(R (R (m.outerC [1,22,50] (by decide)) u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2,(R (R (m.outerC [41,47,50] (by decide)) u106 106) u115 115),bk1.1.2.2.1.2,bk1.1.2.2.1.2⟩,(zl 22 0 [23,18,30,6,54] (by decide)),bk37.2.1.1.1,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨(R u67 Z343 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z343 67),(R u67 Z343 67)⟩,(zl 25 0 [24,27,29,17,57] (by decide)),(zu 43 0 [41,35,11] (by decide)),(zb 1 2 (by decide))⟩,⟨⟨Z697,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z697,Z697⟩,(zu 28 0 [29,24,20] (by decide)),(R u114 bk113.1.2.2.2.1 114),(zb 25 1 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1 49),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u49 bk1.2.1.1.1 49),(R u49 bk1.2.1.1.1 49)⟩,(zu 30 1 [31,26,62] (by decide)),(zu 54 1 [55,62,22] (by decide)),(zb 50 2 (by decide))⟩⟩,⟨⟨⟨Z153,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z153,Z153⟩,(zu 23 0 [22,19,31] (by decide)),(R (zl 38 1 [39,34,46,54,6] (by decide)) u104 104),(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z471,Z471⟩,(zl 26 1 [27,24,30,18,10] (by decide)),(zu 45 0 [47,41,61] (by decide)),(zb 7 1 (by decide))⟩,⟨⟨Z731,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z731,Z731⟩,(zu 29 0 [28,25,61] (by decide)),(zu 51 0 [50,55,59] (by decide)),(zb 31 1 (by decide))⟩,⟨(zu 18 0 [19,22,50] (by decide)),(zu 31 1 [30,27,23] (by decide)),(R (zl 55 1 [54,53,63,39,23] (by decide)) u104 104),(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z184,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z184,Z184⟩,(zu 23 1 [22,21,31] (by decide)),(R u40 (zu 39 0 [47,55,7] (by decide)) 40),(zu 63 0 [61,47,31] (by decide))⟩,⟨⟨(R u67 Z543 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z543 67),(R u67 Z543 67)⟩,(zu 27 0 [25,31,19] (by decide)),(zu 46 0 [47,38,14] (by decide)),(zb 13 3 (by decide))⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z788,Z788⟩,(zu 29 1 [28,25,21] (by decide)),(R u114 (zu 51 1 [49,35,19] (by decide)) 114),(zb 36 1 (by decide))⟩,⟨(zl 19 1 [18,17,23,27,3] (by decide)),(zu 33 0 [35,37,41] (by decide)),(zu 58 0 [59,62,50] (by decide)),(zb 62 5 (by decide))⟩⟩,⟨⟨⟨Z288,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z288,Z288⟩,(zu 23 1 [19,31,55] (by decide)),(zl 41 0 [43,45,33,57,9] (by decide)),(zu 63 1 [61,59,47] (by decide))⟩,⟨⟨Z612,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z612,Z612⟩,(zu 27 1 [26,31,59] (by decide)),(R u40 (zu 47 0 [45,39,63] (by decide)) 40),(zb 21 0 (by decide))⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z811,Z811⟩,(zu 30 0 [31,28,62] (by decide)),(zu 53 1 [55,61,21] (by decide)),(zb 46 2 (by decide))⟩,⟨(zu 21 0 [23,5,53] (by decide)),(R (zl 35 1 [34,33,39,43,51] (by decide)) u104 104),(zu 59 1 [58,63,27] (by decide)),(R (R (m.outerC [1,31,50] (by decide)) u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.2.2.2.2 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,13] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 bk65.2.2.2.2.2 67),(R u67 bk65.2.2.2.2.2 67)⟩,(zu 22 1 [23,30,54] (by decide)),bk101.1.2.2.2.2,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z353,Z353⟩,(zu 25 1 [24,29,9] (by decide)),(zu 43 0 [35,59,11] (by decide)),(zb 1 4 (by decide))⟩,⟨⟨Z706,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z706,Z706⟩,(zl 28 0 [29,30,24,20,12] (by decide)),(R u114 bk113.1.2.2.2.2 114),(zb 26 0 (by decide))⟩,⟨⟨Z894,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z894,Z894⟩,(zu 30 1 [26,22,14] (by decide)),(R (R (zl 54 1 [55,52,50,62,22] (by decide)) u115 115) u117 117),(zb 51 2 (by decide))⟩⟩,⟨⟨⟨Z157,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z157,Z157⟩,(zu 23 0 [22,31,55] (by decide)),(R u40 (zu 39 0 [38,47,55] (by decide)) 40),(zu 63 0 [62,61,47] (by decide))⟩,⟨⟨Z475,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z475,Z475⟩,(zl 26 1 [24,30,18,10,58] (by decide)),(zu 45 0 [41,37,61] (by decide)),(zb 10 2 (by decide))⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z775,Z775⟩,(zu 29 0 [31,25,13] (by decide)),(zu 51 0 [50,59,19] (by decide)),(zb 31 5 (by decide))⟩,⟨(R u67 (zu 18 1 [19,26,2] (by decide)) 67),(zu 31 1 [29,27,63] (by decide)),(zu 57 0 [59,61,41] (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z258,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z258,Z258⟩,(zu 23 1 [22,19,7] (by decide)),(R u40 (zl 39 0 [38,37,47,55,7] (by decide)) 40),(zu 63 0 [55,47,31] (by decide))⟩,⟨⟨(R u67 Z555 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z555 67),(R u67 Z555 67)⟩,(zu 27 0 [25,19,59] (by decide)),(R (R (zl 46 0 [44,42,38,62,14] (by decide)) u43 43) u45 45),(zb 15 5 (by decide))⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z792,Z792⟩,(zu 29 1 [31,25,13] (by decide)),(zu 51 1 [59,35,19] (by decide)),(zb 39 0 (by decide))⟩,⟨(zl 19 1 [18,23,27,3,51] (by decide)),(R u114 (zu 33 1 [35,37,49] (by decide)) 114),(R u107 (zu 58 1 [59,62,42] (by decide)) 107),(R (m.outerC [1,13,59] (by decide)) u66 66)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(zl 23 1 [22,21,19,31,55] (by decide)),(R u107 bk105.2.2.1.2.2 107),(zu 63 1 [61,47,31] (by decide))⟩,⟨⟨Z616,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z616,Z616⟩,(zu 27 1 [25,31,19] (by decide)),(R (zl 47 1 [46,45,43,39,63] (by decide)) u104 104),(zb 21 4 (by decide))⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z815,Z815⟩,(zu 30 0 [31,22,14] (by decide)),(R u114 (zu 53 1 [49,37,21] (by decide)) 114),(zb 47 0 (by decide))⟩,⟨(zl 21 0 [20,23,17,5,53] (by decide)),(R (zl 35 1 [34,39,43,51,3] (by decide)) u104 104),(zl 59 1 [58,57,63,51,43] (by decide)),(R (R (m.outerC [1,38,50] (by decide)) u66 66) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (m.outerC [1,50,59] (by decide)) u66 66) u115 115),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,(zl 21 1 [20,23,17,5,53] (by decide)),(R (R (R u101 (R (R (zl 36 1 [37,38,32,44,52,4] (by decide)) u69 69) u97 97) 101) u109 109) u117 117),(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(zu 24 1 [25,26,28] (by decide)),(R u107 bk105.2.2.1.2.1 107),(zl 63 1 [62,61,59,47,31] (by decide))⟩,⟨⟨Z647,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z647,Z647⟩,(zu 27 1 [25,11,59] (by decide)),(R (zl 47 1 [45,43,39,63,15] (by decide)) u104 104),(zb 22 4 (by decide))⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z820,Z820⟩,(zu 30 0 [26,14,62] (by decide)),(zu 54 0 [55,62,22] (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨⟨(R u67 bk65.2.2.1.1 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 bk65.2.2.1.1 67),(R u67 bk65.2.2.1.1 67)⟩,(zl 22 1 [23,20,18,6,54] (by decide)),(R u40 bk37.2.2.2.1 40),(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R Z401 u104 104),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z401 u104 104),(R Z401 u104 104)⟩,(zu 26 0 [24,30,10] (by decide)),(R u107 (zu 43 1 [42,35,11] (by decide)) 107),(zb 3 0 (by decide))⟩,⟨⟨Z715,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z715,Z715⟩,(zu 28 1 [30,20,12] (by decide)),bk49.2.2.1.2.2,(zb 28 0 (by decide))⟩,⟨⟨(R Z908 u50 50),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R Z908 u50 50),(R Z908 u50 50)⟩,(zu 31 0 [29,23,63] (by decide)),(zl 55 0 [54,53,51,63,23] (by decide)),(zb 55 1 (by decide))⟩⟩,⟨⟨⟨(R Z166 u3 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z166 u3 3),(R Z166 u3 3)⟩,(zu 23 0 [21,31,55] (by decide)),(R u40 (zu 39 0 [37,35,7] (by decide)) 40),(zu 63 0 [62,55,47] (by decide))⟩,⟨⟨Z497,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z497,Z497⟩,(zu 27 0 [26,25,59] (by decide)),(zu 45 1 [47,37,13] (by decide)),(zb 11 3 (by decide))⟩,⟨⟨Z781,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z781,Z781⟩,(zu 29 0 [25,21,13] (by decide)),(R (zl 51 0 [50,49,55,59,35] (by decide)) u50 50),(zb 34 4 (by decide))⟩,⟨(zl 19 0 [18,17,23,27,3] (by decide)),(zu 31 1 [27,15,63] (by decide)),(R (R (zl 57 0 [56,61,49,41,25] (by decide)) u50 50) u57 57),(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z263,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,14] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z263,Z263⟩,(zu 23 1 [21,19,31] (by decide)),bk41.1.2.1.2.1,(zu 63 1 [62,59,55] (by decide))⟩,⟨⟨Z586,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z586,Z586⟩,(zu 27 0 [19,11,59] (by decide)),(zu 46 1 [47,38,14] (by decide)),(zb 19 2 (by decide))⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z797,Z797⟩,(zu 29 1 [25,21,13] (by decide)),(zu 53 0 [61,37,21] (by decide)),(zb 40 4 (by decide))⟩,⟨(R (R (zl 20 0 [22,16,28,4,52] (by decide)) u5 5) u53 53),(R u107 (zu 34 1 [35,38,42] (by decide)) 107),(m.sepC 59 (by decide)),(R (R (m.outerC [1,19,50] (by decide)) u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1,(R (m.outerC [22,38,50] (by decide)) u115 115),bk1.1.1.2.2.1,bk1.1.1.2.2.1⟩,(zl 22 0 [23,20,18,30,6] (by decide)),(R u40 bk37.1.2.1.2 40),(zu 60 1 [61,62,28] (by decide))⟩,⟨⟨Z334,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z334,Z334⟩,(zu 25 0 [24,29,57] (by decide)),(zu 43 0 [41,47,59] (by decide)),(zb 0 3 (by decide))⟩,⟨⟨Z693,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z693,Z693⟩,(zu 27 1 [19,11,59] (by decide)),(R u114 bk113.1.2.1.1 114),(zb 24 3 (by decide))⟩,⟨⟨Z826,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z826,Z826⟩,(zu 30 1 [31,28,14] (by decide)),(zu 54 0 [50,38,22] (by decide)),(zb 48 3 (by decide))⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z139 67),(R u67 Z139 67)⟩,(zu 23 0 [22,21,31] (by decide)),bk101.2.1.2.1,(zu 62 1 [63,54,46] (by decide))⟩,⟨⟨(R Z405 u104 104),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z405 u104 104),(R Z405 u104 104)⟩,(zu 26 1 [27,24,58] (by decide)),(R (zl 43 1 [41,47,35,59,11] (by decide)) u106 106),(zb 6 2 (by decide))⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,(zu 29 0 [28,31,21] (by decide)),bk49.2.1.1.2.2,(zb 29 5 (by decide))⟩,⟨⟨(R u114 Z927 114),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [59,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z927 114),(R u114 Z927 114)⟩,(zl 31 0 [30,29,23,15,63] (by decide)),(zu 55 1 [53,63,23] (by decide)),(zb 55 5 (by decide))⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z175 67),(R u67 Z175 67)⟩,(zu 23 0 [31,7,55] (by decide)),(R u40 (zu 39 0 [35,47,55] (by decide)) 40),(zu 63 0 [61,59,47] (by decide))⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z512,Z512⟩,(zu 27 0 [26,19,11] (by decide)),(R (R (zl 45 1 [44,41,37,61,13] (by decide)) u106 106) u109 109),(zb 12 2 (by decide))⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z785,Z785⟩,(zl 29 0 [28,31,25,21,61] (by decide)),(R u114 (zu 51 1 [49,55,19] (by decide)) 114),(zb 35 4 (by decide))⟩,⟨(zl 19 0 [18,23,27,3,51] (by decide)),(zl 31 1 [30,29,23,15,63] (by decide)),(R u114 (zu 57 1 [61,49,25] (by decide)) 114),(zb 62 0 (by decide))⟩⟩,⟨⟨⟨Z267,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z267,Z267⟩,(zu 23 1 [21,31,55] (by decide)),bk41.1.1.1.2.2,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨Z591,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z591,Z591⟩,(zu 27 1 [26,25,59] (by decide)),(R u107 (zu 46 1 [42,62,14] (by decide)) 107),(zb 20 2 (by decide))⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z807,Z807⟩,(m.sepC 30 (by decide)),(R u114 (zu 53 1 [55,49,37] (by decide)) 114),(zb 41 4 (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.sepC 35 (by decide)),(zl 59 0 [58,57,51,43,27] (by decide)),(R (R (m.outerC [1,25,50] (by decide)) u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.2.1,(R (R (m.outerC [41,50,55] (by decide)) u106 106) u115 115),bk1.1.2.2.2.1,bk1.1.2.2.2.1⟩,(zl 22 0 [20,18,30,6,54] (by decide)),bk101.1.1.1.2,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨(R u67 Z344 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z344 67),(R u67 Z344 67)⟩,(zl 25 0 [24,27,29,9,57] (by decide)),(zu 43 0 [41,59,11] (by decide)),(m.conC 8 (by decide))⟩,⟨⟨Z701,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z701,Z701⟩,(zu 28 0 [29,24,60] (by decide)),(R u114 bk113.1.2.2.1 114),(zb 25 2 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.2.1 49),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u49 bk1.2.1.1.2.1 49),(R u49 bk1.2.1.1.2.1 49)⟩,(zu 30 1 [31,22,14] (by decide)),(zu 54 1 [55,38,22] (by decide)),(zb 50 3 (by decide))⟩⟩,⟨⟨⟨Z154,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z154,Z154⟩,(zu 23 0 [22,19,7] (by decide)),(R u40 (zu 39 0 [38,35,47] (by decide)) 40),(m.sepC 63 (by decide))⟩,⟨⟨Z472,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z472,Z472⟩,(zl 26 1 [27,24,30,18,58] (by decide)),(zu 45 0 [47,41,13] (by decide)),(zb 7 2 (by decide))⟩,⟨⟨Z736,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z736,Z736⟩,(zu 29 0 [28,21,13] (by decide)),(zu 51 0 [50,55,35] (by decide)),(zb 31 2 (by decide))⟩,⟨(zu 18 0 [19,26,50] (by decide)),(zu 31 1 [30,27,63] (by decide)),(R (zl 55 1 [54,51,63,39,23] (by decide)) u104 104),(zb 59 0 (by decide))⟩⟩,⟨⟨⟨Z186,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z186,Z186⟩,(zu 23 1 [22,21,7] (by decide)),(R u40 (zl 39 0 [38,37,35,47,55] (by decide)) 40),(zu 63 0 [59,55,47] (by decide))⟩,⟨⟨(R u67 Z546 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u67 Z546 67),(R u67 Z546 67)⟩,(zu 27 0 [25,31,11] (by decide)),(zu 46 0 [47,62,14] (by decide)),(zb 13 4 (by decide))⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z789,Z789⟩,(zu 29 1 [28,25,61] (by decide)),(zu 51 1 [55,59,35] (by decide)),(zb 36 2 (by decide))⟩,⟨(zl 19 1 [18,17,23,27,51] (by decide)),(zu 33 0 [35,37,1] (by decide)),(zu 58 0 [59,62,26] (by decide)),(R (R (m.outerC [1,7,50] (by decide)) u66 66) u115 115)⟩⟩,⟨⟨⟨Z289,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z289,Z289⟩,(zu 23 1 [19,7,55] (by decide)),(R u107 bk105.2.2.2.2.1 107),(zu 63 1 [61,59,31] (by decide))⟩,⟨⟨Z613,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z613,Z613⟩,(zu 27 1 [26,19,11] (by decide)),(zl 47 0 [46,45,43,63,15] (by decide)),(zb 21 1 (by decide))⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z812,Z812⟩,(zu 30 0 [31,26,22] (by decide)),(zu 53 1 [55,37,21] (by decide)),(zb 46 4 (by decide))⟩,⟨(zu 21 0 [29,5,53] (by decide)),(R (zl 35 1 [34,33,39,43,3] (by decide)) u104 104),(zu 59 1 [58,51,27] (by decide)),(R (R (m.outerC [1,35,50] (by decide)) u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.2.1.2.2 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,14] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 bk65.2.2.1.2.2 67),(R u67 bk65.2.2.1.2.2 67)⟩,(zu 22 1 [23,6,54] (by decide)),bk101.2.1.1.1,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨Z374,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z374,Z374⟩,(zl 25 1 [24,27,29,17,57] (by decide)),(R u107 (zu 43 1 [42,47,35] (by decide)) 107),(m.conC 10 (by decide))⟩,⟨⟨Z708,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z708,Z708⟩,(zl 28 0 [29,30,24,12,60] (by decide)),(R u114 bk113.1.1.1.2 114),(zb 26 2 (by decide))⟩,⟨⟨Z895,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z895,Z895⟩,(zu 30 1 [26,22,62] (by decide)),(R (R (zl 54 1 [52,50,62,38,22] (by decide)) u115 115) u117 117),(zb 53 0 (by decide))⟩⟩,⟨⟨⟨Z158,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,11] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z158,Z158⟩,(zu 23 0 [21,19,31] (by decide)),(R u40 (zu 39 0 [38,47,7] (by decide)) 40),(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨Z476,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z476,Z476⟩,(m.sepC 27 (by decide)),(zu 45 0 [41,37,13] (by decide)),(zb 10 4 (by decide))⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z776,Z776⟩,(zu 29 0 [31,25,61] (by decide)),(zu 51 0 [50,35,19] (by decide)),(m.conC 11 (by decide))⟩,⟨(R u67 (zu 18 1 [22,26,2] (by decide)) 67),(zu 31 1 [29,23,15] (by decide)),(zu 57 0 [59,61,25] (by decide)),(zb 59 3 (by decide))⟩⟩,⟨⟨⟨Z259,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z259,Z259⟩,(zu 23 1 [22,19,55] (by decide)),(R (R (R (R u41 (R (R (zl 40 0 [41,42,44,32,56,8] (by decide)) u9 9) u33 33) 41) u43 43) u45 45) u57 57),(zu 63 1 [62,61,59] (by decide))⟩,⟨⟨(R u107 (R u67 Z556 67) 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z556 67) 107),(R u107 (R u67 Z556 67) 107)⟩,(zu 27 0 [25,11,59] (by decide)),(R u107 (zu 46 1 [47,42,38] (by decide)) 107),(zb 17 0 (by decide))⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z793,Z793⟩,(zu 29 1 [31,25,61] (by decide)),(R (zl 51 1 [50,55,59,35,19] (by decide)) u115 115),(zb 39 1 (by decide))⟩,⟨(zl 19 1 [17,23,27,3,51] (by decide)),(R (R (R (zl 33 1 [32,35,37,41,1] (by decide)) u66 66) u97 97) u106 106),(zu 58 1 [59,62,26] (by decide)),(R (m.outerC [1,14,26] (by decide)) u66 66)⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z300,Z300⟩,(m.sepC 24 (by decide)),(R u107 bk105.2.1.2.2.2 107),(zu 63 1 [59,55,47] (by decide))⟩,⟨⟨Z617,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z617,Z617⟩,(zu 27 1 [25,31,11] (by decide)),(R (zl 47 1 [46,45,43,39,15] (by decide)) u104 104),(zb 22 0 (by decide))⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z816,Z816⟩,(zu 30 0 [31,22,62] (by decide)),(m.sepC 54 (by decide)),(zb 47 1 (by decide))⟩,⟨(zl 21 0 [20,23,29,5,53] (by decide)),(R (zl 35 1 [33,39,43,51,3] (by decide)) u104 104),(zl 59 1 [58,57,63,51,27] (by decide)),(R (m.outerC [1,38,55] (by decide)) u66 66)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2,(R (R (m.outerC [1,50,61] (by decide)) u66 66) u115 115),bk1.1.1.2.2.2,bk1.1.1.2.2.2⟩,(zl 21 1 [20,23,29,5,53] (by decide)),(m.sepC 37 (by decide)),(m.sepC 60 (by decide))⟩,⟨⟨(R u67 Z331 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z331 67),(R u67 Z331 67)⟩,(R (R (R (zl 24 1 [25,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(R u107 (zl 42 1 [43,46,34,58,10] (by decide)) 107),(zb 0 0 (by decide))⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,(zu 27 1 [31,19,11] (by decide)),bk49.1.1.1.2,(zb 22 5 (by decide))⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,(zu 30 0 [22,14,62] (by decide)),(zu 54 0 [55,38,22] (by decide)),(zb 47 5 (by decide))⟩⟩,⟨⟨⟨(R u67 bk65.2.2.1.2.1 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 bk65.2.2.1.2.1 67),(R u67 bk65.2.2.1.2.1 67)⟩,(zl 22 1 [23,18,30,6,54] (by decide)),(R u40 bk37.2.2.2.2.1 40),(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R Z402 u104 104),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z402 u104 104),(R Z402 u104 104)⟩,(zl 26 0 [27,24,30,18,10] (by decide)),(R u107 (zu 43 1 [42,59,11] (by decide)) 107),(zb 3 2 (by decide))⟩,⟨⟨Z717,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z717,Z717⟩,(zu 28 1 [30,20,60] (by decide)),bk49.2.1.2.2.1,(zb 28 2 (by decide))⟩,⟨⟨Z920,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z920,Z920⟩,(zl 31 0 [30,29,27,23,15] (by decide)),(zu 55 1 [54,53,23] (by decide)),(zb 55 2 (by decide))⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z172 67),(R u67 Z172 67)⟩,(zu 23 0 [19,31,7] (by decide)),(R u40 (zu 39 0 [37,47,55] (by decide)) 40),(zu 63 0 [62,55,31] (by decide))⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,28] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R Z507 u66 66) u73 73) u106 106)⟩,(zu 27 0 [26,31,19] (by decide)),(zu 45 1 [47,61,13] (by decide)),(zb 11 4 (by decide))⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z782,Z782⟩,(zu 29 0 [25,21,61] (by decide)),(R (zl 51 0 [50,49,55,35,19] (by decide)) u50 50),(zb 35 0 (by decide))⟩,⟨(zl 19 0 [18,17,23,27,51] (by decide)),(zl 31 1 [30,29,27,23,15] (by decide)),(R u114 (zu 57 1 [59,61,49] (by decide)) 114),(zb 60 2 (by decide))⟩⟩,⟨⟨⟨Z264,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z264,Z264⟩,(zu 23 1 [21,19,7] (by decide)),bk41.1.2.1.2.2,(zu 63 1 [62,59,47] (by decide))⟩,⟨⟨Z588,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z588,Z588⟩,(zu 27 1 [26,25,31] (by decide)),(zu 46 1 [47,62,14] (by decide)),(zb 19 3 (by decide))⟩,⟨⟨Z801,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z801,Z801⟩,(zu 29 1 [25,21,61] (by decide)),(R (R (zl 53 0 [52,55,49,61,37] (by decide)) u50 50) u53 53),(zb 41 1 (by decide))⟩,⟨(zu 20 1 [21,22,28] (by decide)),(R u67 (zu 34 1 [35,38,2] (by decide)) 67),(zl 59 0 [58,57,63,51,43] (by decide)),(R (m.outerC [1,21,38] (by decide)) u66 66)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.1,(R (m.outerC [28,38,50] (by decide)) u115 115),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,(zl 22 0 [23,20,18,30,54] (by decide)),(R u40 bk37.1.2.2.1 40),(R (R (R (zl 60 1 [62,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨⟨Z335,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z335,Z335⟩,(zu 25 0 [24,17,57] (by decide)),(zu 43 0 [41,47,11] (by decide)),(zb 1 1 (by decide))⟩,⟨⟨Z694,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z694,Z694⟩,(zl 27 1 [26,25,31,19,11] (by decide)),(R u114 bk113.1.1.2.2.1 114),(zb 24 4 (by decide))⟩,⟨⟨Z829,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z829,Z829⟩,(zu 30 1 [31,26,22] (by decide)),(zu 54 0 [62,38,22] (by decide)),(zb 48 4 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z141,Z141⟩,(zu 23 0 [22,21,7] (by decide)),bk101.2.1.2.2.2,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,(zu 26 1 [27,30,58] (by decide)),(m.sepC 45 (by decide)),(zb 6 5 (by decide))⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z724,Z724⟩,(zu 29 0 [28,31,13] (by decide)),(zl 50 0 [51,54,58,34,18] (by decide)),(m.conC 5 (by decide))⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [59,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,(zl 31 0 [30,27,23,15,63] (by decide)),(R (zl 55 1 [54,53,51,63,39] (by decide)) u104 104),(zb 57 0 (by decide))⟩⟩,⟨⟨⟨(R u67 Z176 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z176 67),(R u67 Z176 67)⟩,(zl 23 0 [22,21,19,31,55] (by decide)),(R u40 (zu 39 0 [35,47,7] (by decide)) 40),(zu 63 0 [61,59,31] (by decide))⟩,⟨⟨Z518,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z518,Z518⟩,(zu 27 0 [26,19,59] (by decide)),(m.sepC 46 (by decide)),(zb 13 1 (by decide))⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z786,Z786⟩,(zu 29 1 [28,31,25] (by decide)),(R u114 (zu 51 1 [49,59,35] (by decide)) 114),(zb 35 5 (by decide))⟩,⟨(zl 19 0 [17,23,27,3,51] (by decide)),(zl 31 1 [29,27,23,15,63] (by decide)),(R (R (zl 57 1 [56,59,61,41,25] (by decide)) u106 106) u121 121),(m.conC 6 (by decide))⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z270 u5 5),(R Z270 u5 5)⟩,(zu 23 1 [21,7,55] (by decide)),bk41.1.1.2.1,(zu 63 1 [62,47,31] (by decide))⟩,⟨⟨Z608,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z608,Z608⟩,(zu 27 1 [26,31,19] (by decide)),(R (zl 46 1 [47,44,38,62,14] (by decide)) u109 109),(zb 20 3 (by decide))⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z808,Z808⟩,(zu 30 0 [31,28,22] (by decide)),(R u114 (zu 53 1 [55,49,21] (by decide)) 114),(zb 41 5 (by decide))⟩,⟨(zu 21 0 [20,17,29] (by decide)),(R u40 (zu 35 0 [39,51,3] (by decide)) 40),(zl 59 0 [58,63,51,43,27] (by decide)),(R (R (m.outerC [1,26,50] (by decide)) u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.1.2.2,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,7] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),bk1.1.1.1.2.2,bk1.1.1.1.2.2⟩,(zu 22 1 [23,18,30] (by decide)),bk101.1.1.2.1,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u67 Z345 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z345 67),(R u67 Z345 67)⟩,(zl 25 0 [24,27,17,9,57] (by decide)),(zu 43 0 [47,35,11] (by decide)),(zb 1 3 (by decide))⟩,⟨⟨Z702,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z702,Z702⟩,(zu 28 0 [30,24,12] (by decide)),(R u114 bk113.1.2.1.2 114),(zb 25 3 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.2.2 49),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 bk1.2.1.1.2.2 49),(R u49 bk1.2.1.1.2.2 49)⟩,(zu 30 1 [31,14,62] (by decide)),(zu 54 1 [62,38,22] (by decide)),(zb 50 5 (by decide))⟩⟩,⟨⟨⟨Z155,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z155,Z155⟩,(zu 23 0 [22,19,55] (by decide)),(R u40 (zu 39 0 [38,35,55] (by decide)) 40),(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨Z473,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z473,Z473⟩,(zl 26 1 [27,24,18,10,58] (by decide)),(zu 45 0 [47,37,13] (by decide)),(zb 7 3 (by decide))⟩,⟨⟨Z749,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z749,Z749⟩,(zu 29 0 [28,13,61] (by decide)),(zu 51 0 [50,55,19] (by decide)),(zb 31 3 (by decide))⟩,⟨(zu 18 0 [22,26,50] (by decide)),(zu 31 1 [30,23,15] (by decide)),(R (zl 55 1 [53,51,63,39,23] (by decide)) u104 104),(zb 59 1 (by decide))⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z193 u66 66),(R Z193 u66 66)⟩,(zu 23 1 [22,21,55] (by decide)),(R u40 (zl 39 0 [38,37,35,47,7] (by decide)) 40),(zu 63 0 [59,55,31] (by decide))⟩,⟨⟨(R u107 (R u67 Z547 67) 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z547 67) 107),(R u107 (R u67 Z547 67) 107)⟩,(zu 27 0 [25,31,59] (by decide)),(zu 46 0 [38,62,14] (by decide)),(zb 13 5 (by decide))⟩,⟨⟨Z790,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z790,Z790⟩,(zu 29 1 [28,13,61] (by decide)),(zu 51 1 [55,59,19] (by decide)),(zb 36 4 (by decide))⟩,⟨(zl 19 1 [18,17,23,3,51] (by decide)),(zu 33 0 [35,41,1] (by decide)),(zu 58 0 [59,50,26] (by decide)),(R (R (m.outerC [1,11,50] (by decide)) u66 66) u115 115)⟩⟩,⟨⟨⟨Z293,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z293,Z293⟩,(zu 23 1 [31,7,55] (by decide)),(R u107 bk105.2.2.2.1 107),(zu 63 1 [61,55,47] (by decide))⟩,⟨⟨Z614,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z614,Z614⟩,(zu 27 1 [26,19,59] (by decide)),(zu 47 1 [46,63,15] (by decide)),(zb 21 2 (by decide))⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z813,Z813⟩,(zu 30 0 [31,26,14] (by decide)),(R u114 (zu 53 1 [49,61,37] (by decide)) 114),(m.conC 4 (by decide))⟩,⟨(zl 21 0 [20,23,17,29,5] (by decide)),(R (zl 35 1 [34,33,39,51,3] (by decide)) u104 104),(zu 59 1 [57,63,27] (by decide)),(R (R (m.outerC [1,37,50] (by decide)) u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.2.2.1 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 bk65.2.2.2.1 67),(R u67 bk65.2.2.2.1 67)⟩,(zu 22 1 [20,18,54] (by decide)),(R (zl 37 1 [39,33,45,53,5] (by decide)) u104 104),(m.sepC 62 (by decide))⟩,⟨⟨Z382,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z382,Z382⟩,(zl 25 1 [24,27,17,9,57] (by decide)),(R u107 (zu 43 1 [42,47,59] (by decide)) 107),(zb 1 5 (by decide))⟩,⟨⟨Z710,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z710,Z710⟩,(zu 28 1 [29,30,12] (by decide)),(R u114 (zl 49 1 [51,53,57,33,17] (by decide)) 114),(zb 26 3 (by decide))⟩,⟨⟨Z897,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z897,Z897⟩,(zu 30 1 [22,14,62] (by decide)),(m.sepC 55 (by decide)),(zb 53 5 (by decide))⟩⟩,⟨⟨⟨Z160,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,13] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z160,Z160⟩,(zu 23 0 [21,19,7] (by decide)),(R u40 (zu 39 0 [38,55,7] (by decide)) 40),(zu 63 0 [62,59,55] (by decide))⟩,⟨⟨Z477,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z477,Z477⟩,(zu 27 0 [26,25,31] (by decide)),(zu 45 0 [41,61,13] (by decide)),(zb 11 0 (by decide))⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z777,Z777⟩,(zu 29 0 [31,21,13] (by decide)),(zu 51 0 [55,59,19] (by decide)),(zb 34 1 (by decide))⟩,⟨(R (R (zl 18 1 [19,16,22,26,50] (by decide)) u81 81) u115 115),(zu 31 1 [29,15,63] (by decide)),(zu 57 0 [59,41,25] (by decide)),(zb 59 4 (by decide))⟩⟩,⟨⟨⟨Z260,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z260,Z260⟩,(zu 23 1 [22,31,7] (by decide)),bk41.1.1.2.2.2,(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨(R u107 Z557 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z557 107),(R u107 Z557 107)⟩,(zu 27 0 [31,19,11] (by decide)),(R u107 (zu 46 1 [47,42,62] (by decide)) 107),(zb 17 3 (by decide))⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z794,Z794⟩,(zu 29 1 [31,21,13] (by decide)),(m.sepC 53 (by decide)),(zb 40 0 (by decide))⟩,⟨(m.sepC 20 (by decide)),(zu 34 0 [35,38,50] (by decide)),(R u107 (zu 58 1 [59,42,26] (by decide)) 107),(R (R (m.outerC [1,14,50] (by decide)) u66 66) u115 115)⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z308,Z308⟩,(zu 24 0 [25,26,28] (by decide)),(R u107 bk105.2.2.1.1 107),(zu 63 1 [59,55,31] (by decide))⟩,⟨⟨Z618,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z618,Z618⟩,(zu 27 1 [25,31,59] (by decide)),(zl 47 1 [46,45,43,63,15] (by decide)),(zb 22 1 (by decide))⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z817,Z817⟩,(zu 30 0 [31,14,62] (by decide)),(zu 54 0 [55,50,62] (by decide)),(zb 47 2 (by decide))⟩,⟨(zl 21 0 [20,17,29,5,53] (by decide)),bk37.1.1.1.1,(zl 59 1 [58,57,63,43,27] (by decide)),(R (R (R (m.outerC [1,41,50] (by decide)) u66 66) u106 106) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1,(R (R (m.outerC [1,50,62] (by decide)) u66 66) u115 115),bk1.1.2.1.1,bk1.1.2.1.1⟩,(zl 21 1 [20,17,29,5,53] (by decide)),(R u40 bk37.1.1.2.2.2 40),(zu 60 0 [61,62,28] (by decide))⟩,⟨⟨(R u67 Z332 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z332 67),(R u67 Z332 67)⟩,(R (R (R (zl 24 1 [26,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(m.sepC 43 (by decide)),(zb 0 1 (by decide))⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,(zu 27 1 [31,19,59] (by decide)),(R (R (R (R u49 (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u33 33) 49) u50 50) u53 53) u57 57),(zb 23 0 (by decide))⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z822,Z822⟩,(zu 30 1 [31,28,26] (by decide)),(zu 54 0 [50,62,38] (by decide)),(zb 48 0 (by decide))⟩⟩,⟨⟨⟨(R u67 bk65.2.1.1.2 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 bk65.2.1.1.2 67),(R u67 bk65.2.1.1.2 67)⟩,(m.sepC 23 (by decide)),(R u40 bk37.2.2.2.2.2 40),(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R Z403 u104 104),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z403 u104 104),(R Z403 u104 104)⟩,(zl 26 0 [27,24,30,18,58] (by decide)),(zu 43 1 [47,59,11] (by decide)),(zb 5 0 (by decide))⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z719,Z719⟩,(zu 28 1 [24,20,60] (by decide)),bk49.2.2.1.2.1,(zb 28 3 (by decide))⟩,⟨⟨(R u114 Z922 114),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z922 114),(R u114 Z922 114)⟩,(zl 31 0 [30,29,27,23,63] (by decide)),(zu 55 1 [54,51,23] (by decide)),(zb 55 3 (by decide))⟩⟩,⟨⟨⟨(R u67 Z173 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z173 67),(R u67 Z173 67)⟩,(zu 23 0 [19,31,55] (by decide)),(R u40 (zu 39 0 [37,47,7] (by decide)) 40),(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,(zu 27 0 [26,31,11] (by decide)),(zu 45 1 [37,61,13] (by decide)),(zb 11 5 (by decide))⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z783,Z783⟩,(zu 29 0 [25,13,61] (by decide)),(R u114 (zu 51 1 [49,55,59] (by decide)) 114),(zb 35 1 (by decide))⟩,⟨(zl 19 0 [18,17,23,3,51] (by decide)),(zl 31 1 [30,29,27,23,63] (by decide)),(zu 57 1 [59,61,25] (by decide)),(zb 61 1 (by decide))⟩⟩,⟨⟨⟨Z265,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z265,Z265⟩,(zu 23 1 [21,19,55] (by decide)),bk41.1.2.2.1.1,(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨Z589,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z589,Z589⟩,(zu 27 1 [26,25,19] (by decide)),(R u107 (zu 46 1 [42,38,62] (by decide)) 107),(zb 19 4 (by decide))⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z805,Z805⟩,(zu 29 1 [25,13,61] (by decide)),(R (R (zl 53 0 [52,55,49,37,21] (by decide)) u50 50) u53 53),(zb 41 2 (by decide))⟩,⟨(R (R (R (zl 20 1 [21,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(R u107 (R u67 (zu 34 1 [35,42,2] (by decide)) 67) 107),(zl 59 0 [58,57,63,51,27] (by decide)),(R (R (m.outerC [1,21,50] (by decide)) u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1,(R (m.outerC [38,50,61] (by decide)) u115 115),bk1.1.2.1.2.1,bk1.1.2.1.2.1⟩,(zl 22 0 [23,20,18,6,54] (by decide)),bk37.1.2.2.2.2,(zu 61 0 [60,45,29] (by decide))⟩,⟨⟨Z336,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z336,Z336⟩,(zl 25 0 [24,27,29,17,9] (by decide)),(zu 43 0 [41,35,59] (by decide)),(m.conC 7 (by decide))⟩,⟨⟨Z695,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z695,Z695⟩,(zl 27 1 [26,25,31,11,59] (by decide)),(R u114 bk113.1.1.2.1 114),(zb 25 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2 49),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u49 bk1.1.2.2.2.2 49),(R u49 bk1.1.2.2.2.2 49)⟩,(zu 30 1 [31,26,14] (by decide)),(zu 54 1 [55,62,38] (by decide)),(zb 50 0 (by decide))⟩⟩,⟨⟨⟨Z152,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z152,Z152⟩,(zu 23 0 [22,21,55] (by decide)),bk101.2.2.1.2.1,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨Z470,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z470,Z470⟩,(zu 26 1 [27,18,58] (by decide)),(zu 45 0 [47,41,37] (by decide)),(zb 7 0 (by decide))⟩,⟨⟨Z730,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z730,Z730⟩,(zu 29 0 [28,25,21] (by decide)),(m.sepC 51 (by decide)),(zb 31 0 (by decide))⟩,⟨⟨Z941,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [61,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z941,Z941⟩,(zl 31 0 [29,27,23,15,63] (by decide)),(R (zl 55 1 [54,53,51,39,23] (by decide)) u104 104),(zb 57 2 (by decide))⟩⟩,⟨⟨⟨(R u67 Z177 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z177 67),(R u67 Z177 67)⟩,(zu 23 1 [22,21,19] (by decide)),(R u40 (zu 39 0 [35,55,7] (by decide)) 40),(zu 63 0 [61,55,31] (by decide))⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,(zu 27 0 [26,11,59] (by decide)),(zu 46 0 [47,38,62] (by decide)),(zb 13 2 (by decide))⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z787,Z787⟩,(zu 29 1 [28,31,21] (by decide)),(R u114 (zu 51 1 [49,59,19] (by decide)) 114),(zb 36 0 (by decide))⟩,⟨(zu 19 1 [17,23,27] (by decide)),(m.sepC 33 (by decide)),(m.sepC 58 (by decide)),(zb 62 2 (by decide))⟩⟩,⟨⟨⟨Z287,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,28] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z287,Z287⟩,(zu 23 1 [19,31,7] (by decide)),bk41.1.2.2.2.1,(zu 63 1 [61,59,55] (by decide))⟩,⟨⟨Z610,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z610,Z610⟩,(zu 27 1 [26,31,11] (by decide)),(m.sepC 47 (by decide)),(zb 20 5 (by decide))⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z810,Z810⟩,(zu 30 0 [31,28,14] (by decide)),(zu 53 1 [55,61,37] (by decide)),(zb 46 0 (by decide))⟩,⟨(zu 21 0 [23,17,29] (by decide)),(zl 35 0 [34,33,43,51,3] (by decide)),(zl 59 0 [57,63,51,43,27] (by decide)),(R (R (m.outerC [1,28,50] (by decide)) u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨Z61,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,11] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z61,Z61⟩,(zu 22 1 [23,18,54] (by decide)),bk101.1.1.2.2.1,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨Z346,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z346,Z346⟩,(zl 25 0 [27,29,17,9,57] (by decide)),(zu 43 0 [47,59,11] (by decide)),(m.conC 9 (by decide))⟩,⟨⟨Z704,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z704,Z704⟩,(zu 28 0 [24,20,60] (by decide)),(R u114 bk113.2.1.1.1 114),(zb 25 4 (by decide))⟩,⟨⟨Z883,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z883,Z883⟩,(zu 30 1 [28,22,14] (by decide)),(R (R (zl 54 1 [55,52,50,62,38] (by decide)) u115 115) u117 117),(zb 51 0 (by decide))⟩⟩,⟨⟨⟨Z156,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z156,Z156⟩,(zu 23 0 [22,31,7] (by decide)),(R u40 (zu 39 0 [38,35,7] (by decide)) 40),(zu 63 0 [62,61,55] (by decide))⟩,⟨⟨Z474,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z474,Z474⟩,(zl 26 1 [27,30,18,10,58] (by decide)),(zu 45 0 [47,61,13] (by decide)),(zb 7 4 (by decide))⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z772,Z772⟩,(zu 29 0 [31,25,21] (by decide)),(zu 51 0 [50,59,35] (by decide)),(zb 31 4 (by decide))⟩,⟨(R u67 (zu 18 1 [19,22,2] (by decide)) 67),(zu 31 1 [30,23,63] (by decide)),(m.sepC 57 (by decide)),(zb 59 2 (by decide))⟩⟩,⟨⟨⟨Z247,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z247,Z247⟩,(zu 23 1 [22,19,31] (by decide)),(R u40 (zl 39 0 [38,37,35,55,7] (by decide)) 40),(zu 63 0 [59,47,31] (by decide))⟩,⟨⟨(R u107 Z548 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z548 107),(R u107 Z548 107)⟩,(zu 27 0 [25,19,11] (by decide)),(R (R (zl 46 0 [47,44,42,38,14] (by decide)) u43 43) u45 45),(zb 14 0 (by decide))⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z791,Z791⟩,(zu 29 1 [31,25,21] (by decide)),(zu 51 1 [55,35,19] (by decide)),(zb 36 5 (by decide))⟩,⟨(zl 19 1 [18,17,27,3,51] (by decide)),(zu 33 0 [37,41,1] (by decide)),(zu 58 0 [62,50,26] (by decide)),(R (R (m.outerC [1,13,50] (by decide)) u66 66) u115 115)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(zl 23 1 [22,21,19,31,7] (by decide)),(R u107 bk105.2.2.2.2.2 107),(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨Z615,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z615,Z615⟩,(zu 27 1 [26,11,59] (by decide)),(zu 47 1 [43,63,15] (by decide)),(zb 21 3 (by decide))⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z814,Z814⟩,(zu 30 0 [31,26,62] (by decide)),(R u114 (zu 53 1 [49,61,21] (by decide)) 114),(zb 46 5 (by decide))⟩,⟨(zl 21 0 [20,23,17,29,53] (by decide)),(zl 35 1 [34,33,43,51,3] (by decide)),(zu 59 1 [63,43,27] (by decide)),(R (m.outerC [1,38,47] (by decide)) u66 66)⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.2.2.2.1 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 bk65.2.2.2.2.1 67),(R u67 bk65.2.2.2.2.1 67)⟩,(zu 22 1 [20,30,54] (by decide)),(m.sepC 38 (by decide)),(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z387,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z387,Z387⟩,(zl 25 1 [24,29,17,9,57] (by decide)),(R u107 (zu 43 1 [42,47,11] (by decide)) 107),(m.conC 11 (by decide))⟩,⟨⟨Z711,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z711,Z711⟩,(zu 28 1 [30,24,20] (by decide)),bk49.2.2.2.2.1,(zb 26 4 (by decide))⟩,⟨⟨Z900,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z900,Z900⟩,(zl 30 1 [31,28,26,22,62] (by decide)),(R u40 (zu 55 0 [53,63,39] (by decide)) 40),(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,14] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z161,Z161⟩,(zu 23 0 [21,19,55] (by decide)),(R u40 (zu 39 0 [37,35,47] (by decide)) 40),(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨Z478,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z478,Z478⟩,(zu 27 0 [26,25,19] (by decide)),(zu 45 0 [37,61,13] (by decide)),(zb 11 1 (by decide))⟩,⟨⟨Z778,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z778,Z778⟩,(zu 29 0 [31,21,61] (by decide)),(zu 51 0 [55,35,19] (by decide)),(zb 34 2 (by decide))⟩,⟨(m.sepC 19 (by decide)),(zu 31 1 [27,23,15] (by decide)),(zu 57 0 [61,41,25] (by decide)),(zb 59 5 (by decide))⟩⟩,⟨⟨⟨Z261,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z261,Z261⟩,(zu 23 1 [22,31,55] (by decide)),bk41.1.1.2.2.1,(zu 63 1 [62,61,47] (by decide))⟩,⟨⟨(R u107 (R u67 Z558 67) 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z558 67) 107),(R u107 (R u67 Z558 67) 107)⟩,(zu 27 0 [31,19,59] (by decide)),(R u107 (zu 46 1 [47,42,14] (by decide)) 107),(zb 19 0 (by decide))⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z795,Z795⟩,(zu 29 1 [31,21,61] (by decide)),(zu 53 0 [55,61,21] (by decide)),(zb 40 2 (by decide))⟩,⟨(zu 20 0 [21,22,28] (by decide)),(R (R (R (zl 34 0 [35,32,38,42,2] (by decide)) u3 3) u33 33) u43 43),(R u107 (zu 58 1 [62,42,26] (by decide)) 107),(R (m.outerC [1,14,61] (by decide)) u66 66)⟩⟩,⟨⟨⟨Z310,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z310,Z310⟩,(R (R (zl 24 0 [25,28,16,8,56] (by decide)) u9 9) u57 57),(R u107 bk105.2.1.2.2.1 107),(zu 63 1 [59,47,31] (by decide))⟩,⟨⟨Z621,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z621,Z621⟩,(zu 27 1 [25,19,11] (by decide)),(R (zl 47 1 [46,45,39,63,15] (by decide)) u104 104),(zb 22 2 (by decide))⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,(zu 30 0 [26,22,14] (by decide)),(zu 54 0 [55,50,38] (by decide)),(zb 47 3 (by decide))⟩,⟨(zl 21 0 [23,17,29,5,53] (by decide)),(R (R (R u37 (R (R (zl 36 0 [37,38,32,44,52,4] (by decide)) u5 5) u33 33) 37) u45 45) u53 53),(zl 59 1 [58,57,51,43,27] (by decide)),(R (R (m.outerC [1,47,50] (by decide)) u66 66) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
