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
private def s28562 : Store4 := (node (node (node (node (node (node (lf 17925) (lf 17063399667716) (lf 17925) (lf 17925)) (lf 8175442375035016) (lf 11428727301) (lf 9023792654438576)) (node (node (lf 73231) (lf 13766999693346) (lf 73231) (lf 73231)) (lf 23802499729) (lf 16385086430862) (lf 17347441249)) (node (lf 93847) (lf 16257413685) (lf 13042487833) (lf 211225)) (node (lf 13036175897) (lf 34007775917) (lf 122601) (lf 200011))) (node (node (node (lf 85647) (lf 58769412) (lf 85647) (lf 85647)) (lf 31855037069) (lf 5912387943877871624) (lf 17077431863)) (node (node (lf 74257) (lf 16518473613346) (lf 74257) (lf 74257)) (lf 8457467243092136) (lf 15187874321) (lf 34560932593)) (node (lf 7926987291) (lf 24878338713) (lf 16802691661) (lf 219433)) (node (lf 30241274513) (lf 8471211551) (lf 63296169) (lf 206173))) (node (node (node (lf 44376713) (lf 13763241591824) (lf 44376713) (lf 44376713)) (lf 32124526223) (lf 28621389) (lf 6777679273082794040)) (node (node (lf 7329364009621640) (lf 16522768597026) (lf 7329364009621640) (lf 7329364009621640)) (lf 25414683285) (lf 30253879953) (lf 34559353537)) (node (lf 12758822415) (lf 5658706694147429402) (lf 13044063775) (lf 217397)) (node (lf 7124306437) (lf 25684700847) (lf 34019318445) (lf 203117))) (node (node (node (lf 10346570253) (lf 13215094293532) (lf 10346570253) (lf 10346570253)) (lf 15179472401) (lf 24945231) (lf 129661)) (node (lf 24334643861) (lf 8668024526163094) (lf 6128983214411515924) (lf 201993)) (node (lf 8732818973) (lf 16794286645) (lf 6344487631432228896) (lf 215361)) (node (lf 89767) (lf 25954187937) (lf 66969263) (lf 213369)))) (node (node (node (node (lf 18092549) (lf 17475986537476) (lf 18092549) (lf 18092549)) (lf 48848043) (lf 102597) (lf 9023792384942256)) (node (node (lf 10615537167) (lf 45636642) (lf 10615537167) (lf 10615537167)) (lf 32392961681) (lf 10892382737) (lf 17347428929)) (node (lf 5047131659991002132) (lf 8739115545) (lf 65389273) (lf 218393)) (node (lf 25946308253) (lf 34006719133) (lf 122535) (lf 215373))) (node (node (node (lf 3359904261) (lf 66649092) (lf 3359904261) (lf 3359904261)) (lf 8316454742348940) (lf 15971962423432) (lf 66974455)) (node (node (lf 4902734447180520460) (lf 14045636759586) (lf 4902734447180520460) (lf 4902734447180520460)) (lf 48851123) (lf 32401366729) (lf 34560930529)) (node (lf 48839835) (lf 25952610969) (lf 12504570397) (lf 215341)) (node (lf 30249665177) (lf 17062194719) (lf 33483510441) (lf 215393))) (node (node (node (lf 52777609) (lf 10878087347224) (lf 52777609) (lf 52777609)) (lf 8386960926002318) (lf 54893253) (lf 34559341241)) (node (node (lf 7330465535301768) (lf 65073186) (lf 7330465535301768) (lf 7330465535301768)) (lf 8597930794902676) (lf 8459670569193616) (lf 9059872261914816)) (node (lf 5155429569598860302) (lf 33738815147) (lf 66962143) (lf 213303)) (node (lf 47272101) (lf 34275684015) (lf 122479) (lf 211313))) (node (node (node (lf 10346576397) (lf 13765120640030) (lf 10346576397) (lf 10346576397)) (lf 8737020433) (lf 29138503) (lf 6886012574026480702)) (node (lf 77335) (lf 8739122741) (lf 126687) (lf 208141)) (node (lf 13027786265) (lf 8201198109) (lf 6345578553125412896) (lf 202053)) (node (lf 5335924988247821348) (lf 25952608929) (lf 17343765097) (lf 219513)))) (node (node (node (node (lf 9710085) (lf 47212548) (lf 9710085) (lf 9710085)) (lf 5406433919755634700) (lf 102985) (lf 16271059509)) (node (node (lf 45949583) (lf 15417615608866) (lf 45949583) (lf 45949583)) (lf 25950509713) (lf 13040392777) (lf 17346912865)) (node (lf 29173826201) (lf 5622748059043647512) (lf 65385113) (lf 217375)) (node (lf 30241275545) (lf 17062723131) (lf 16270021193) (lf 198993))) (node (node (node (lf 9804452357) (lf 25814925356) (lf 9804452357) (lf 9804452357)) (lf 14910508559) (lf 106189) (lf 130807)) (node (node (lf 23798817423) (lf 16519547359266) (lf 23798817423) (lf 23798817423)) (lf 5552520258781471780) (lf 32401366673) (lf 34560918209)) (node (lf 12489861645) (lf 33468803737) (lf 34016180941) (lf 210223)) (node (lf 7894515137984656) (lf 25954186911) (lf 16806894157) (lf 221537))) (node (node (node (lf 27022144137) (lf 13214557422616) (lf 27022144137) (lf 27022144137)) (lf 8737021485) (lf 58038981) (lf 8777846451450040)) (node (lf 11416121877) (lf 5586648824694721558) (lf 30716501) (lf 213919)) (node (lf 29980705439) (lf 8740173365) (lf 34284617375) (lf 220471)) (node (lf 20210785996322) (lf 8950050334530718) (lf 17074789935) (lf 218023))) (node (node (node (lf 9434640312967181) (lf 12529507520546) (lf 9434640312967181) (lf 9434640312967181)) (lf 15183667753) (lf 29138447) (lf 9024756340350174)) (node (lf 41759383) (lf 8739122729) (lf 111193) (lf 213265)) (node (lf 4436800017) (lf 25953662645) (lf 34553049761) (lf 204103)) (node (lf 5335924988247820296) (lf 9020487664496816) (lf 6633810031209914416) (lf 213919)))) (node (node (node (node (lf 73353) (lf 52465668) (lf 73353) (lf 73353)) (lf 25412589221) (lf 5911824443228325896) (lf 66187509)) (node (node (lf 54345359) (lf 48788514) (lf 54345359) (lf 54345359)) (lf 32397157033) (lf 13040392721) (lf 17345864257)) (node (lf 7612489329617032) (lf 33468804789) (lf 113245) (lf 211241)) (node (lf 21650289297) (lf 8740691487) (lf 24755147166280) (lf 212309))) (node (node (node (lf 9808650761) (lf 17412) (lf 9808650761) (lf 9808650761)) (lf 5444222897855679502) (lf 28615245) (lf 17345867369)) (node (node (lf 28097979021) (lf 16520084232226) (lf 28097979021) (lf 28097979021)) (lf 32930883237) (lf 32405562061) (lf 34560402145)) (node (lf 7753502637241484) (lf 33468797593) (lf 30122809500) (lf 219439)) (node (lf 26147) (lf 34276212407) (lf 25030561142828) (lf 204131))) (node (node (node (lf 6044260869) (lf 39863320) (lf 6044260869) (lf 6044260869)) (lf 6589010449) (lf 62233229) (lf 17078482491)) (node (lf 7121152517) (lf 5588619561848556566) (lf 24422933) (lf 218023)) (node (lf 7824008820894862) (lf 16793237045) (lf 34284084895) (lf 205117)) (node (lf 48059047) (lf 5769115597764849696) (lf 63299247) (lf 198007))) (node (node (node (lf 27560065677) (lf 15415736553506) (lf 27560065677) (lf 27560065677)) (lf 25950510765) (lf 54894223) (lf 17347443313)) (node (lf 78487) (lf 16255315497) (lf 16263719497) (lf 220433)) (node (lf 13027785233) (lf 25953659565) (lf 9022690991120544) (lf 216393)) (node (lf 8175442375036068) (lf 100933) (lf 34557254321) (lf 221567))))) (node (node (node (node (node (lf 3412485) (lf 12528165338116) (lf 3412485) (lf 3412485)) (lf 87595) (lf 22276404711493) (lf 8495820645179568)) (node (node (lf 6316368399) (lf 45111330) (lf 6316368399) (lf 6316368399)) (lf 32392961705) (lf 107089) (lf 17347441217)) (node (lf 78361) (lf 7664325145) (lf 16265818649) (lf 213273)) (node (lf 13036175889) (lf 34007775901) (lf 126697) (lf 203083))) (node (node (node (lf 85655) (lf 62971908) (lf 85655) (lf 85655)) (lf 6626779844921484) (lf 15971964261060) (lf 50230521975)) (node (node (lf 4901607445747996680) (lf 17068231524386) (lf 4901607445747996680) (lf 4901607445747996680)) (lf 8457467243092112) (lf 15192072721) (lf 34560932577)) (node (lf 37864618011) (lf 33468804777) (lf 13043538461) (lf 220457)) (node (lf 30249665181) (lf 8471207455) (lf 65393353) (lf 207763))) (node (node (node (lf 52765321) (lf 14038120547344) (lf 52765321) (lf 52765321)) (lf 6697148857535630) (lf 24418829) (lf 6777925770114281528)) (node (node (lf 7330463521249416) (lf 17072526508066) (lf 7330463521249416) (lf 7330463521249416)) (lf 32930876053) (lf 32401363601) (lf 34559345345)) (node (lf 5154301607972187150) (lf 5660817894048293930) (lf 17071128095) (lf 219445)) (node (lf 7125355013) (lf 25684696735) (lf 33885903564) (lf 209261))) (node (node (node (lf 6047406597) (lf 40911900) (lf 6047406597) (lf 6047406597)) (lf 8737020457) (lf 29139535) (lf 9024618898766012)) (node (lf 40972437) (lf 8668436978551958) (lf 114393) (lf 198925)) (node (lf 13027786269) (lf 8740166173) (lf 6345578553394901024) (lf 217409)) (node (lf 93863) (lf 25954185905) (lf 62758575) (lf 214393)))) (node (node (node (node (lf 5511685) (lf 44060676) (lf 5511685) (lf 5511685)) (lf 88621) (lf 104645) (lf 125557)) (node (node (lf 18564735574031) (lf 47212578) (lf 18564735574031) (lf 18564735574031)) (lf 25950509737) (lf 15192072783) (lf 17346916977)) (node (lf 5047131659050690568) (lf 16257413673) (lf 59093657) (lf 220441)) (node (lf 30241275549) (lf 97855) (lf 126631) (lf 216397))) (node (node (node (lf 5507387909) (lf 27418204176) (lf 5507387909) (lf 5507387909)) (lf 8316454338906252) (lf 15971964261000) (lf 127735)) (node (node (lf 4902734447180520456) (lf 14183076237346) (lf 4902734447180520456) (lf 4902734447180520456)) (lf 48852147) (lf 28105872017) (lf 34560930497)) (node (lf 80413) (lf 33470902965) (lf 16801638941) (lf 216365)) (node (lf 30249665169) (lf 17062190623) (lf 33481396905) (lf 217441))) (node (node (node (lf 22722978441) (lf 11565283689496) (lf 22722978441) (lf 22722978441)) (lf 8386960790473870) (lf 58041037) (lf 9024343486091480)) (node (node (lf 76309) (lf 66123810) (lf 76309) (lf 76309)) (lf 8597655513548948) (lf 173140) (lf 9059872259817664)) (node (lf 25677872791) (lf 33737762459) (lf 59096735) (lf 214327)) (node (lf 47274149) (lf 34275683999) (lf 17075330639) (lf 213361))) (node (node (node (lf 9432439139080708) (lf 15414394373150) (lf 9432439139080708) (lf 9432439139080708)) (lf 15183667757) (lf 20745743) (lf 6886012573489609790)) (node (lf 7390114327) (lf 7664855593) (lf 114327) (lf 200975)) (node (lf 8732818961) (lf 16793233949) (lf 30257560225) (lf 204101)) (node (lf 5335924437551695880) (lf 34544644785) (lf 6633810031209926736) (lf 221561)))) (node (node (node (node (lf 18098693) (lf 47737860) (lf 18098693) (lf 18098693)) (lf 5408123594653062180) (lf 14112034373) (lf 16807930421)) (node (node (lf 54338191) (lf 47737890) (lf 54338191) (lf 54338191)) (lf 32397157037) (lf 15187876425) (lf 17346912833)) (node (lf 6484940155332744) (lf 25952612021) (lf 33479307929) (lf 218399)) (node (lf 25946308241) (lf 8740695599) (lf 16270021161) (lf 197971))) (node (node (node (lf 9808646661) (lf 25815449646) (lf 9808646661) (lf 9808646661)) (lf 5442533085787212814) (lf 105676) (lf 66973367)) (node (node (lf 28093784719) (lf 17069305270306) (lf 28093784719) (lf 28093784719)) (lf 5552519983500118036) (lf 30253882057) (lf 34560406257)) (node (lf 12498254349) (lf 25952604825) (lf 30257027741) (lf 213295)) (node (lf 18979) (lf 34276212411) (lf 16806894125) (lf 197987))) (node (node (node (lf 13766483845257) (lf 13764315333656) (lf 13766483845257) (lf 13766483845257)) (lf 6589012497) (lf 62233285) (lf 9024343482937528)) (node (lf 7120103941) (lf 5588619561984091174) (lf 23374357) (lf 214277)) (node (lf 6696047194221710) (lf 8740173357) (lf 66961103) (lf 198969)) (node (lf 45961895) (lf 98881) (lf 25168269336142) (lf 219505))) (node (node (node (lf 23260897933) (lf 13216704909346) (lf 23260897933) (lf 23260897933)) (lf 15179469329) (lf 6020685853485730830) (lf 9024755801373886)) (node (lf 24603603607) (lf 8739122713) (lf 13042494025) (lf 215313)) (node (lf 8732817945) (lf 25953662637) (lf 9022690991124688) (lf 206151)) (node (lf 24876765833) (lf 9020487664496800) (lf 6633810031208865840) (lf 210303)))) (node (node (node (node (lf 77449) (lf 53516292) (lf 77449) (lf 77449)) (lf 23264578189) (lf 5912387393181747208) (lf 65137332)) (node (node (lf 54353551) (lf 13769684058146) (lf 54353551) (lf 54353551)) (lf 32392958609) (lf 15187876369) (lf 17345856065)) (node (lf 7612490269928584) (lf 25952612009) (lf 13043542605) (lf 213289)) (node (lf 25946307225) (lf 17062723119) (lf 24755147166248) (lf 214357))) (node (node (node (lf 9808654857) (lf 10464696741904) (lf 9808654857) (lf 9808654857)) (lf 5444222897720151054) (lf 21273101) (lf 6777925770117435480)) (node (node (lf 28097979017) (lf 54041634) (lf 28097979017) (lf 28097979017)) (lf 25415740069) (lf 30253882001) (lf 34560402113)) (node (lf 7753502233798796) (lf 6768137019150488) (lf 33881701020) (lf 220463)) (node (lf 84517) (lf 25954180767) (lf 34020383437) (lf 207203))) (node (node (node (lf 10339228165) (lf 16513104888856) (lf 10339228165) (lf 10339228165)) (lf 15179472425) (lf 8318658068973708) (lf 34291971771)) (node (lf 11416119813) (lf 25684176535) (lf 30714437) (lf 220075)) (node (lf 82465) (lf 8202770973) (lf 17484870425758) (lf 209815)) (node (lf 86695) (lf 5769115597764845600) (lf 34288819919) (lf 203659))) (node (node (node (lf 23126417549) (lf 44060706) (lf 23126417549) (lf 23126417549)) (lf 23802501777) (lf 62766799) (lf 17347443297)) (node (lf 48050839) (lf 16255315481) (lf 11967697433) (lf 200983)) (node (lf 13036175901) (lf 25953659549) (lf 9022690990071968) (lf 218441)) (node (lf 8174891678910600) (lf 11428729413) (lf 34557252305) (lf 37756932))))) (node (node (node (node (node (lf 5509637) (lf 41434116) (lf 5509637) (lf 5509637)) (lf 25144679083) (lf 22276404709892) (lf 9023792654426288)) (node (node (lf 10611335695) (lf 13767268129826) (lf 10611335695) (lf 10611335695)) (lf 25950510737) (lf 13040393801) (lf 17347437153)) (node (lf 5046004109876406280) (lf 16255314473) (lf 16263713305) (lf 214297)) (node (lf 21650815641) (lf 25414687389) (lf 119463) (lf 206155))) (node (node (node (lf 22319537288) (lf 65073156) (lf 22319537288) (lf 22319537288)) (lf 8316454742348964) (lf 14871377053832) (lf 50230521398)) (node (node (lf 4902733345654839304) (lf 17343110479906) (lf 4902733345654839304) (lf 4902733345654839304)) (lf 7933291059) (lf 6056785156821258256) (lf 34560932545)) (node (lf 25140476571) (lf 33468804761) (lf 16802691613) (lf 211245)) (node (lf 25946305169) (lf 8470158879) (lf 65393321) (lf 211297))) (node (node (node (lf 44380809) (lf 15412515324944) (lf 44380809) (lf 44380809)) (lf 8386960926004390) (lf 28613133) (lf 6777925769845846072)) (node (node (lf 7330465535302796) (lf 17484844941346) (lf 7330465535302796) (lf 7330465535302796)) (lf 6627330676574356) (lf 32405562001) (lf 34557248193)) (node (lf 5155429569598862358) (lf 25684698795) (lf 17070595615) (lf 220469)) (node (lf 10277415978813986) (lf 34275686063) (lf 33885903532) (lf 205711))) (node (node (node (lf 10342373893) (lf 11566088995870) (lf 10342373893) (lf 10342373893)) (lf 6588486161) (lf 21274127) (lf 8918858818762940)) (node (lf 47263893) (lf 8668436843023510) (lf 126681) (lf 203021)) (node (lf 4437324305) (lf 16794286637) (lf 6345578553394896928) (lf 219457)) (node (lf 86569) (lf 25954181793) (lf 17487022103726) (lf 215971)))) (node (node (node (node (lf 9705989) (lf 45111300) (lf 9705989) (lf 9705989)) (lf 14642600461) (lf 85495879) (lf 16808995413)) (node (node (lf 18564739775503) (lf 13218583964706) (lf 18564739775503) (lf 18564739775503)) (lf 23801975441) (lf 13040393745) (lf 17346916961)) (node (lf 5047131659991002120) (lf 16257413657) (lf 65385161) (lf 197915)) (node (lf 21650813585) (lf 8740697647) (lf 33080070310) (lf 210255))) (node (node (node (lf 9802355205) (lf 8948808670534684) (lf 9802355205) (lf 9802355205)) (lf 8316454742345868) (lf 40525) (lf 65400503)) (node (node (lf 4902734447180519432) (lf 15420031537186) (lf 4902734447180519432) (lf 4902734447180519432)) (lf 92725) (lf 32405562063) (lf 34560926433)) (node (lf 8194897421) (lf 24877814425) (lf 12252695611349020) (lf 219437)) (node (lf 6766484524183696) (lf 25954186935) (lf 17074703667368) (lf 218465))) (node (node (node (lf 27017945737) (lf 11977602122776) (lf 27017945737) (lf 27017945737)) (lf 90673) (lf 62235341) (lf 9024343486091448)) (node (node (lf 3898878469) (lf 66649122) (lf 3898878469) (lf 3898878469)) (lf 8597930794895508) (lf 24425045) (lf 9059871722946752)) (node (lf 25677872783) (lf 33737758363) (lf 34284617423) (lf 217399)) (node (lf 85543) (lf 34275679903) (lf 17075330607) (lf 215409))) (node (node (node (lf 9434638162336260) (lf 41436190) (lf 9434638162336260) (lf 9434638162336260)) (lf 15179471377) (lf 29146703) (lf 34560929471)) (node (lf 37320405015) (lf 7664855577) (lf 126615) (lf 204047)) (node (lf 13027786257) (lf 16793229853) (lf 34553052833) (lf 206149)) (node (lf 5335924987307509768) (lf 34544644769) (lf 6633810031209926704) (lf 199555)))) (node (node (node (node (lf 18106885) (lf 48788484) (lf 18106885) (lf 18106885)) (lf 5408122769615898636) (lf 14116229703) (lf 25580319861300)) (node (node (lf 27829019279) (lf 16517131430946) (lf 27829019279) (lf 27829019279)) (lf 32392960657) (lf 10891858449) (lf 17346904641)) (node (lf 7610840062175368) (lf 24878344873) (lf 33477202585) (lf 198949)) (node (lf 30241275537) (lf 8740695583) (lf 15194165801) (lf 202067))) (node (node (node (lf 5509489161) (lf 30118297676) (lf 5509489161) (lf 5509489161)) (lf 5444222897855681574) (lf 105037) (lf 126647)) (node (node (lf 28097979023) (lf 17481623703586) (lf 28097979023) (lf 28097979023)) (lf 5552520258781464596) (lf 32401365705) (lf 34560406241)) (node (lf 6625678181607564) (lf 33470902953) (lf 34016180893) (lf 215343)) (node (lf 20003) (lf 25954184879) (lf 15195216429) (lf 200035))) (node (node (node (lf 72205) (lf 14039194289176) (lf 72205) (lf 72205)) (lf 15179472429) (lf 53840525) (lf 9024343214502072)) (node (lf 11415071237) (lf 5588619149531696150) (lf 24422981) (lf 215971)) (node (lf 7821947101064334) (lf 8740173341) (lf 58564255) (lf 212283)) (node (lf 45961895) (lf 5766898775895334944) (lf 66970351) (lf 221553))) (node (node (node (lf 27555865229) (lf 13766462820386) (lf 27555865229) (lf 27555865229)) (lf 15183667729) (lf 58565327) (lf 131713)) (node (lf 41759383) (lf 16257413687) (lf 16265818709) (lf 216337)) (node (lf 13027785241) (lf 25953662621) (lf 7931769028452512) (lf 213321)) (node (lf 31321313929) (lf 9020487664492704) (lf 6633810030940430384) (lf 211867)))) (node (node (node (node (lf 85641) (lf 54041604) (lf 85641) (lf 85641)) (lf 31855040165) (lf 5912387942937561096) (lf 66185908)) (node (node (lf 27829026447) (lf 15418957791266) (lf 27829026447) (lf 27829026447)) (lf 32397157009) (lf 15192072777) (lf 17343758913)) (node (lf 7612490269927560) (lf 25952611993) (lf 16802691669) (lf 214313)) (node (lf 30241274521) (lf 17062723103) (lf 65397481) (lf 217429))) (node (node (node (lf 9293627406684676) (lf 11564209947664) (lf 9293627406684676) (lf 9293627406684676)) (lf 25682075279) (lf 28613189) (lf 6777925770117435448)) (node (node (lf 28097987217) (lf 43042) (lf 28097987217) (lf 28097987217)) (lf 32932983477) (lf 32401365649) (lf 34560393921)) (node (lf 7753502637238412) (lf 8738943295645864) (lf 114271) (lf 212277)) (node (lf 7125357093) (lf 34276212399) (lf 34020383405) (lf 199017))) (node (node (node (lf 6047408653) (lf 17062862799896) (lf 6047408653) (lf 6047408653)) (lf 8737021457) (lf 106063) (lf 66188986)) (node (lf 11422415381) (lf 6697699689188502) (lf 22317589) (lf 220421)) (node (lf 4437326361) (lf 8740170285) (lf 115297) (lf 211265)) (node (lf 48062119) (lf 5769115597763797024) (lf 32409231023) (lf 209271))) (node (node (node (lf 27421384845) (lf 16515252375586) (lf 27421384845) (lf 27421384845)) (lf 32392961709) (lf 58564239) (lf 17347443265)) (node (lf 48053911) (lf 8739121705) (lf 16263719449) (lf 205079)) (node (lf 8732815889) (lf 34007775925) (lf 9022690721636512) (lf 221513)) (node (lf 8175441434724488) (lf 10353936901) (lf 32407659185) (lf 39858180))))) (node (node (node (node (node (lf 9703941) (lf 17338547059716) (lf 9703941) (lf 9703941)) (lf 48847019) (lf 53579973) (lf 9023792653377712)) (node (node (lf 10615529999) (lf 15416541862946) (lf 10615529999) (lf 10615529999)) (lf 32397157039) (lf 15187877449) (lf 17347437121)) (node (lf 5047130009783248904) (lf 16255314457) (lf 59093705) (lf 217369)) (node (lf 21650815633) (lf 34006723229) (lf 126703) (lf 212301))) (node (node (node (lf 70153) (lf 66123780) (lf 70153) (lf 70153)) (lf 8315629705185420) (lf 15970888681608) (lf 66974455)) (node (node (lf 4902734445166467080) (lf 17480549957666) (lf 4902734445166467080) (lf 4902734445166467080)) (lf 25146780339) (lf 30253883081) (lf 34560930545)) (node (lf 48838811) (lf 25952610985) (lf 16801638989) (lf 212269)) (node (lf 30241272465) (lf 17062194735) (lf 61182633) (lf 213345))) (node (node (node (lf 52769417) (lf 37766160) (lf 52769417) (lf 52769417)) (lf 8385998717799566) (lf 5984586550283110412) (lf 34559349433)) (node (node (lf 7330465535302792) (lf 62971938) (lf 7330465535302792) (lf 7330465535302792)) (lf 8597930794902692) (lf 8459670569717904) (lf 9059872261923008)) (node (lf 5155429569598862350) (lf 25684694683) (lf 59096783) (lf 210231)) (node (lf 24338846373) (lf 25683648159) (lf 33885100204) (lf 207215))) (node (node (node (lf 10346568197) (lf 13215362728990) (lf 10346568197) (lf 10346568197)) (lf 15179471401) (lf 24944199) (lf 9024618093459644)) (node (lf 47265941) (lf 94777) (lf 111255) (lf 206093)) (node (lf 8732818969) (lf 16794286621) (lf 6345578553393848352) (lf 220481)) (node (lf 5334235587691431944) (lf 34544647857) (lf 123505) (lf 217465)))) (node (node (node (node (lf 18094597) (lf 45636612) (lf 18094597) (lf 18094597)) (lf 14645746189) (lf 85498951) (lf 16808995381)) (node (node (lf 41755279) (lf 13768341875746) (lf 41755279) (lf 41755279)) (lf 32392960681) (lf 15187877393) (lf 17346916929)) (node (lf 5047131659991001096) (lf 16255308313) (lf 56988313) (lf 210207)) (node (lf 25946308249) (lf 8740697631) (lf 119401) (lf 216399))) (node (node (node (lf 5509485061) (lf 23398997036) (lf 5509485061) (lf 5509485061)) (lf 89647) (lf 86547532) (lf 65400503)) (node (node (lf 28089589389) (lf 52465698) (lf 28089589389) (lf 28089589389)) (lf 5550549658663143444) (lf 30253883025) (lf 34560926401)) (node (lf 12489864717) (lf 33468803753) (lf 12252695206336540) (lf 220461)) (node (lf 7894515137984664) (lf 25954186927) (lf 121453) (lf 220075))) (node (node (node (lf 27022140041) (lf 12527360033816) (lf 27022140041) (lf 27022140041)) (lf 6589012521) (lf 54893197) (lf 9024343486083256)) (node (node (lf 7121154581) (lf 17074673999906) (lf 7121154581) (lf 7121154581)) (lf 93751) (lf 23374405) (lf 212229)) (node (lf 29972840079) (lf 96829) (lf 30257553055) (lf 219447)) (node (lf 7394316839) (lf 8950050334534814) (lf 15195741743) (lf 216433))) (node (node (node (lf 9434640309819908) (lf 17063668106270) (lf 9434640309819908) (lf 9434640309819908)) (lf 8737018385) (lf 24944143) (lf 34560917183)) (node (lf 37326699543) (lf 16255315509) (lf 33075867798) (lf 211217)) (node (lf 13036175903) (lf 5696917197384341532) (lf 34553051809) (lf 201031)) (node (lf 5335924988247821320) (lf 6803665794982048) (lf 6633282059200667696) (lf 201607)))) (node (node (node (node (lf 4686138626356023301) (lf 50364420) (lf 4686138626356023301) (lf 4686138626356023301)) (lf 5408123594249619468) (lf 5912387943877872708) (lf 34022484661)) (node (node (lf 45956751) (lf 17066889341986) (lf 45956751) (lf 45956751)) (lf 25950507665) (lf 15192072781) (lf 17345864289)) (node (lf 7612490269928596) (lf 24878344857) (lf 17072551989400) (lf 200999)) (node (lf 30249665183) (lf 17062723127) (lf 16267907625) (lf 205139))) (node (node (node (lf 9804456457) (lf 33876408396) (lf 9804456457) (lf 9804456457)) (lf 5444221935647476750) (lf 24420941) (lf 127609)) (node (node (lf 21647137417) (lf 53516322) (lf 21647137417) (lf 21647137417)) (lf 24340417173) (lf 28105347729) (lf 34560406209)) (node (lf 7751578088450188) (lf 33470902937) (lf 34015124125) (lf 216367)) (node (lf 22051) (lf 25954184863) (lf 25028950530092) (lf 202083))) (node (node (node (lf 3896777221) (lf 15413589066776) (lf 3896777221) (lf 3896777221)) (lf 8737021481) (lf 58038925) (lf 128635)) (node (lf 11422413333) (lf 5588619561984085014) (lf 30718549) (lf 216325)) (node (lf 7824008820896918) (lf 16794286651) (lf 66961055) (lf 203069)) (node (lf 48059047) (lf 5769115597764849712) (lf 63299279) (lf 199029))) (node (node (node (lf 27560059533) (lf 14041341775906) (lf 27560059533) (lf 27560059533)) (lf 23802501801) (lf 62759631) (lf 17347443321)) (node (lf 48050839) (lf 7664849433) (lf 13042493977) (lf 218385)) (node (lf 8732817937) (lf 34006726301) (lf 9022690991124640) (lf 214345)) (node (lf 6486041818646664) (lf 9020487395008672) (lf 34557255345) (lf 215423)))) (node (node (node (node (lf 77455) (lf 43012) (lf 77455) (lf 77455)) (lf 31855040141) (lf 5912387943877872648) (lf 126583)) (node (node (lf 14179607584911) (lf 50364450) (lf 14179607584911) (lf 14179607584911)) (lf 6767586187497616) (lf 13040390673) (lf 34560932601)) (node (lf 79387) (lf 33470902967) (lf 13043542557) (lf 216361)) (node (lf 25946307217) (lf 8471211567) (lf 63296201) (lf 203101))) (node (node (node (lf 40182409) (lf 13213483680784) (lf 40182409) (lf 40182409)) (lf 32128197295) (lf 20220429) (lf 6777925770117427256)) (node (node (lf 6203464102779016) (lf 58769442) (lf 6203464102779016) (lf 6203464102779016)) (lf 32931932837) (lf 32405562057) (lf 34559353569)) (node (lf 81439) (lf 16524801563) (lf 17071128143) (lf 214325)) (node (lf 6050564613) (lf 34276212383) (lf 32408705709) (lf 199021))) (node (node (node (lf 10342375949) (lf 17475181233176) (lf 10342375949) (lf 10342375949)) (lf 15183667759) (lf 21274183) (lf 66713274)) (node (lf 11422411269) (lf 8668436978558118) (lf 30714389) (lf 222127)) (node (lf 4437326353) (lf 8740170269) (lf 6345578553394901072) (lf 213313)) (node (lf 48062119) (lf 5769115597495361568) (lf 66969295) (lf 211321))) (node (node (node (lf 27425585293) (lf 17065010286626) (lf 27425585293) (lf 27425585293)) (lf 25950510761) (lf 62758543) (lf 17347441265)) (node (lf 81559) (lf 8739121689) (lf 16265818697) (lf 208151)) (node (lf 13027783185) (lf 25953655453) (lf 181282) (lf 197963)) (node (lf 8175442375036040) (lf 11427678725) (lf 9023792654438608) (lf 40908804))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x475c21e0568e0b4758e0951cd56a0874f1751c8c1136cc88e36c8f1555fc84248ac02e48a8ee955ece8e38055773d38ad155cc95a25c886555bcb92240556b46d8841559c12606355631be87ed557ca9e240555b0398191555c356554c52e063554f0498865552c56a551d27a3814da346d821d367cda2367802d550c03e00d818d54fc24e0aa4ef33e88ef14c3d30e087553b48b925d54dcdbe385553307e92a954bc816211552b0be8219549c13a12455233d78e1152cc97252c551f1bf87e9546cd0e2e58be5545c4c20418155544c02e48a8e05490d2423bc550f36c8e0e08654af343873a52b87b9542c0ee53f550748e8e3511cd3ce11c530f1ee91f23824e7b4c38e79540c88e3788fe23c3538b3d6938a41954ff04884f606154eb53a83e10dec37a1ae85694aed2ba38e54fb35a8c9d53dc83653cd2be2f954ef039817d53ace7a3f88e35539d2460f74e3f3e88e3d36acdaa38e800f0f7800e0f454e319294df07b8235536d3562f954d73588a9a2bd54d321c8be5533cd8632754cb2288849001c152001815537bcd6a29a8af936dcdee0f88db639054c7361866e32754c3259894e21954bf3a58fca3fb54bb476815952dc96652cca662be54af3358fe73f98eb952ac95625b8865257c95e25d8865529c84a4be88aa06054a31dd8491527cb4a19a83fd526c65e0e38401525cfce3e78be5524c1ee4fe548f170926e522c75a154548703a924d520c0ee51fc53a25e819151ed33a2ad547703b946551cc96e229884d51bc96e493946b22a884d519c5224935463048850a4b9889e063545f13f945b0e983fd515d3be32254532248851513cc52277544b0708361511c40a03c8451510ca6622d543f03b851a061543b3188b1950dc6ba108543314d83fd50bcdaa382542b1c58491509d21e2b3542314e8962063468b1a28555507c3a60fb541b0809341505cbae30154132df88b5503c67208c540b14783f5501ca664ac540329982794ffcb0a0fb53fb1da85c54fdd36611953f33168b194fbc33a08e53eb29e8901387ce1e3fa8f494f9c42a4f8cbea393ce4e3e5cfe23e552031b187be48084214f7ce621194fbf3ef8e8f3fa8e8d4f6c75a4f5c54e16f53d311b93cf4cf8e31398ce623fa8e494f0c5064f04e2736d8e253cccda23cc89c14f2c18e227817d4f1c5024f0c3a60fd53bf36f8fd54eeca1608d53b7049852e4ecc356257818d4ebc67208d53ab1cc84654e9cb7648553a314d8c114e7cc8a4c48ad14e6ce123d78fd14e5c3564e4c52e064538f37b938b3d78fa54c2d30a1ec5383257834e4e053873f28e954e0c12a063537f054937b36d8ded4ddcfaa2f95373322936f4b48f994dac46e4d9d33e3774fc73798dea36a8db23f18f564d1536334d8c894d7cbe63e78ec54d6cad22fa93573d58f9f3e88f9d4d4c6460ec8b4a0fe534f04a8bc6240534b2d388554d1c9ea34b8ad226b8c894d0c1220ee804939bcdb239b533f3fa8e614cec7721714ff336f8ff14cdc466388828d4ccc3c601252970d292954cbcd361cc87b94cac35218e82354c9cd163068c894c8c34a089531724e8d2e4c58acd4c7ca3e3f0cc8a2708fc23f88f314c6ca862b3531732193134b48f514c3cfe23f046e71b984114c2cdbe3b3530734b8be94c0cdbe39d52ff2fa8fab36f8fa94bec81621252f71bc859916bc5ae36d8e9d4bcd2d237952ef27a8d2e3088c894bac72a34e87b94b9c122142817d4b8c9be3224e2339b8fa238852df2b492db3b292d73d78f594b4cfca3f1528f39b928e1ee52cf05f88f206452cb194823b08e89ce08952c72f992c33988fea3e451b346c8e3d4afceee4aecfca3e652b71c38c2e333500b00090094acc34225d8af94abc5320ff52ab1db85c54a9c66608d52a32d3929f205884d4a6c75e13c840a12246ef3588a922bb426f09e826e1bb82514a5ca2219b82354a4cdea4a3cfa23b1528b3fa8e1d4a1ca1a21146eb09b827a1ba82514a0c436103527f0bd86be1ec856a3af927b3f88e7949dcb5649cc8522158892205526f0eb85c549ac156499c8e637792633fa8f19052c7fa02d88424768149497c1462328159496c34609e52572b391e6055525318580560f8524f0648032062524b47d87bd491ce3e490cfa23f3523f13891a548ecfe2393523702c9233056922f00b8de248acfe236752270ec83fd488ce423bdcf5e3bd521f36f8f61486d1ce05552172ea8d422ff52133e88de9483c9fe2428841482cb422ec850630152071ed92033938fe23af51ff066821d47ec7ba47dce3a47ccfca3b051ef020884d47aca1e21251e737a8fa23d551e32b188c22b451df0558836476ceee475cfca37951d32cf8845473cde6472cfca38e4fe73fa8fe5395cdb239551c73828fca3d451c32108f5246fcfca3bb4c0b3048b0230251bb2e0845946dcef246ccfa238351af12491ab1d7840d469cbea2318bd9468c51a11484120488049419c4be418cb9e2f9505f41884d612f905d418d06612a9061) (ReplayFast.packedGroup 6 0x369cda600b50db40290d9468c082468565f13b965d54dc63254d57270d497255a3c11e5a356cf18c96cd51ec63e51e545b13b9459290c92e29053172c8931559ecc5259e54cb22594c94cbc2de4cb52eb0b792e9494c4de49452b30d092b1025cb42025437b17e837951bc08651b549318e94915cec5165ce572b01f97295acc9725ac55db19395d95a7c6525a755a714895a5570c31e5705757253955d0ecc6460ec55ef2d095ed47ac08e47a53db18993d94f1c0824f153b702093b50e8c36a0e8438b0d9838949dca1a49d575307c97495d3c7722f25513544821d0a9c7760a9574b28782353d7cf5e2b457474b084695d0c9ce2144e0b38281553cdc9c222397423cd536b3bb8841455d5f64554f974da81553c3c88e2fa8f963c357433f28f115cfc3ae5b492aa04f573b0e386f21165737171973352285c156ad2d62b44eef56a8eed4ffd3fe100572f0f080495cac1ee4d0572725d8a1608d822a19481ce03a92b21f581915c8ca1e5b6571f36296b55c6cb622fa571704081815c4cd823034f1725e8b3e3c5570f05591e62b0534b283934953bc4f253b4e3b5c2814e00acde63f28e3a3bb83e200a88415c2c01a00797070f8970348888415bfca9607f95bd53bc66a2d29459476c02600591d9384c51a53b45af16b8e1136bcdae00b56fb0f18c5a171550f3288ca63598c3937ad50e37a52934a487bd5bdc81621456f33aa8ebd22bc9762a5811e2ba88ae06056af2a596ad5bbcb7e48256eb2a496a95b9c1f619082355b8cece1ee56df283896621556db2cf96d952ccd7e52c56db25a885554dcb4a3178ca208096cd3d8cf6254d821d5b5c62a17156d30eb80495b3d35215c83b15b2c51e58c4fe31c18a6e09e4eab3f88ea95b1ca622e088b54acca664ac96c32718af15afce3e3d546e711386e611656bb31693f9051c15621d81455adcb4230456b32988b7622d56870748c3e27743170c596855abca660c58ae951ecc5e27792aa51e56ab2bd960a2bb56a73608c1154fca960cb96860ac876254f56a338d83e13f9c7ba3f98cd1576c516576566319b8d822ce8ca51bbca160d48d622a496621bb569f0cd81c208b569b2ab96915a5cd6228394b70d194b55a4c77e0ac568f0c989762a5924e0ac82aa03a968b1d8824d5a1ca0e2598a662a58ae95a0cbca2c652b72dd92b559fca122a589dd59eca9228489dd59dcb4259cc5320fc566f1db82b159ac0aa49356672a582b1598c8962bd565f1718486172862a1028551596ca1232956572d09301594ca1a329563b2859639593cde63f28eee20c564b2a882b1591c93e2b0564318d85c558fca0e58eca922774e7f3f28e7d58dc6fe09c56332d0962f0ed83fd58ac4c22e68be5589c76a1d68411588c66e579561f31589dd540d502056561b35f8b3a304561734e83062fa96132228159583ca1e0238855582c896219531727f9315581c85e3c18f2b3ed8f2a265541f13b941d580c942056534b02489664d255ff016894202b91db476815957ed1da00151f311e886205891f145dc86245d55f7000903952ed4ba20f53a325e93a157cc91a0c1815157bc5062ec95eb300889a30355df21092220f555db0e383f10eccc5a0ec85c1025c3b60259431476d1da210530331a83c62c6414b24a805a05251f30a6813d44cd5da173913e44c80020da836e57b83b647c903a4098c6a080926e2c685c21c58b922ea8bb2414901e577919257a8c9a3298ffa2788a1228685fe410903240883022428d1229f85724c055df080913e173861a1808ffa57790214c0c3f22b3849a3d8930211a55ef44c80022eb83b647c8b1a31a9025577c08a153804a0fe87a20a6856e08951f317385e617a8ffa579919144cd5de46485ce57a8ffa17985fe41c91264458c560ec81aa0808c9a32985c61708c1630b89e22848a1a1c5854e15c919645f915e44c83f20c08d2a28e87fe1ab849a27087b647c8f3557ac5ce579ca223158ca5578cc5e32955df173861a17a86023fe91260ec8c6a07d85c2171808a4458b1a0ff83fa012856e2ec8bae14d813e0a68225576d5da46490f6185913d576c5ce315913e3298a223fe861243dd01643d519346490b30009049405c0024054ffb42c80023fe513f44f902f000902d564c6a256455d71ee92920014f1f2398ec63e88f1d557c1325574e973a58fca39a55d30c2959d549cbba54955cf0e9812e1244f5f47981593d6cf5e3d68acd572c2ce1ee55c70e9813612455c307895bf1dd95bb04b82b13efcfbe32155b723b886556cc0ea21955af3ef85a556acfca3d48ad1569c33e55651b746d88394d6d22220f4a432d88a424d654f353c883d568c73a1ee41e70798225526c51a526559f0708225498c8e64988f49254c96a2548865566cace4b687b94c2c2f61af93094aed2ba0f8530b2b3930a3d8559746c821d564ceba1ec4fd74d58be13a2c96225e886536fcfd61588dbe3a2558f4db8bd5562c0ba10855870ba8a4a2b14efb36f8ef9560c4e6)) (q (ReplayFast.packedGroup 6 0x4048a922bd89ca339900a1cc90530008bc2407500f33e873a40350130009051401c95e000990628596aa2a58a92275807e060822a08d8122073862e40182c21cc873a4165007401872e40459070008ffa0b98ffd640c95e284980539ec9fa39e58ff2848d6a2be4fbf0da837217a98ca3108fbd5eac36e0da97a963ec8be20e53473908e464b593be4d158f70db83662da842963cc8f62c64497124849613c840d63bcd4a33358eb4f383d1639cb9e11b53e7136836e0d98b6a03093e536fcdbe322522718d922539ecc223228e7a63849633578baa57a8c0e2588865638c3660dc81ae15958db51498da21958df3158a1a636c9de23a8855635c086634d452215895621958cf2a08291632c72e31085a504ec13a1dd82b13e5c10e2e7836a0db8f95631c10e0da836e11b58c327a8d2e2b447071c1870203f58af2d398ad4cac1ee4ca58bf2dd8d7630258bb1de8bc212458b718f876e07e96f95fcc97a5fc58af14b98ad62cc52e19a8b4a58bc08258b57ff25e97fd62bd46e21958ab18d83ae54c58a72598845620d8820fe58a34d58acd627c5322d095e9626cb4a3138ca5625c3121f7525b1bf9259624c77a124570b199808a61f402b5c2802a056588f13283e14bdc64e0e392f5616c1ee08c54332d09431554c08255451db35c8ccd376cdda37e51d3074985936dcdb6056496b25a91d13f7c2fa1868a0a476821e5f38e0e0078fdd4d7d35e1ef588b069860e08758870fe83fe620c5160e551c34708ac161fc53258c587b3068fc125fcb3e25f8c1161dc08a0ff54d35348bd961cca923568af561bcb623458f0d61ac1c25dd586725c8a62618cd723dd585f27e861e087585b0408049615cc5e27758534de8155613c342521584b50b92d24b845af0b2875216b8209611c1f2611447b11e8049611c07e5c952a702292a55f8cd8a25c97e1610cd8a25c8a660d18f7558dc0e658d555b0cc955960fc6725b2583b08d82320cd81cd4ebca224eb58374bf8e454afc8424af8bdd100c40200e83f160cca3a3068f31558c34a1948d76558527f308927d60bc33252157730cc977160ace6e3d5582701f834a063582304184b205557c35f089c1607ca3a3069575606cf622b341eb07a9699605c77e1f955030308b6a54052e34b8821d604c21e26f8c7d4f4d3d20f7580f01f834a518539f27a89aa26d939d5a0cc5232555f734d89ea26c89be2b493124d84cab32689ca32a517745d88654dbc53a0cf8189068c1a25fe979d4a1cb464a1517757d9175323c34e07c8a1601f823631597f65b0967a2048a664ac80ea52c8dee32388b649381822e284f6010968131ed36e31e56a336796a1602cb7e1498c091a6ccc61a68251601c3563618af9600c13e012559f0cc959d491d2460f857ff14e83b62d080825eb92ae0fd83965208b7e1f68c095fecf3238156af28596ad5fdc0865ed57f35e3853a22c96a55fbc9fa5e756c703b96c55fac0ee49356c307c834e01f823607c834e01f86625b0541329994115f9cd8a5f8c35614e978e22c8c095e1ca125e157df2ec8c055f6c3960fd57d72ce83b64e8808214d96322df83f619783955e4c33e5e457af14e864e5eb56a72ce96a55f4c05e08757cf018861a51c57cb2ce8c99531ca1631594c55f1c96a2cf93a55f0cef221057bf07081f25dd48af0ca88ad5eec11e0c381815edca1a2d194515ecc1f201f92955ebc08258c57ab1c98465528c12e52857a704b80495e8c1fe59f579f068821d5e6c3b601257971a684115e4c0ea5e3c97a14e924d5e2ccf655d4b373de8b355e1c66a3618ca55e0c2fa02c84d2475541303c94115dcc0ea5dc577f25d92b15decd7a25c85322dd96b5522d6fa52283b15ddca22198822d5dcc97a14d924d5dbc84249093615daca3e55dcf3255d429f0ed81f2022804a3158a222d2867258783fe2c68236120829e058813d5d9c6164d852cb0cd92c95d8c1f2288961e1988a7a08b82b62b0545351488555d7c8a222591e95d6cd1e32256c3073822928acb460238a2a214561702081f20d394df19682353fac0ce0df8d9d3f7d2120564fdb00c803a1234fcb25f91d13edca6a1c482753ecc1d60854fa307c8049260ca0e26080862124f8b34c8c893ddd6c22be49872cf89862134f730c184de0564f6f047969936bcdae2704b572868b562144f6b0ad82353d9c4ea5854f4727288513d0ca165374eb75488ef608589ba2104dd33ad8dd137fceb637f4f073d18f053b6cf463b64dcf3d18dcd3b9cf463b94f3b3d18f413c9cf8a3c94ed73e28ed5376cf8a3764ee33e28ee13c6cfb63c64ed33ed8ed1370cfb63704f133f78f11217cfde2174f0b3f68f093c0cfda3c04dbb3f68db93cbcfda3ec4e1b3f68e1936bcfa236b4da73f28da5239cfea2394aff3dd8afd3c9cf722bf4f1b3db8afd3c4cf6a2bf4f0b3d98afd270cf3a27049973cb89953c0cf2626548e73c688e5223cf12223485f3c0885d3c1cf0a2174eff3c1885d36ecefe217402f36e802d) (ReplayFast.packedGroup 6 0x126924e0618356020902e12b90151c7c95e00088665f9902e1c7849a12884ae493901a4058b7e02096b62d081862b88ada301803e2f6cb0e277471f25788665f9902e0008bda347871e406852a2df924e3028cea35c99024134d1f3948e4a472933e644471f257836e0d98002109871e1b28d5a41383423474bdb25788665f9902e000903a0db8366047900a1cc905a3998e6e48e8ec62f6924e14a901a109871e1b28d5a4138d1f29998612f6c95e00082b60d383420588ffa356871e4068b7e302961a33a96aa412471f0db83661b18425096c95e02a80024bf902e5c594660ca900a0968e324cf871e049812240e905a407471f0968e3e3b18e324cf8e3648e94660ca900a0d08d5a0d38ffa0ad80aa25792fe40b97160008bda413841e34788662b580d2406974a645901e40583c2398861240a86aa1c7574b0db836a1cc846a535cb922e689022a69011398cbc613d94fe1028fd9347c0022189176416991640790160f086121c7869e1b186aa406902a13d8b8210284511c7c36e0d9800210987aa40687161c784f6121840a40a425b5198342356834e3fe80aa25792fe40b9716107836e0d9800209694d640680d21b18ad61098e62644425b519832a4028342356834e3fe82b602a895e4bf902e5c580022f6904e107836e0d981020498122219901e29899121cc8e723998e6e389923a3b1974a42c8a1235a8ae629e828e09684261ea901a2e08d1d5d2cd325aac61a1ee546702a895e4bf902e5c580022f6904e10794664038182049886640e8a6264498fe39d904a3ea8d324698b1e2c89749519c0aa25792fe40b97160db836a38c933e519901602099165aa818240281024ea54673918faa02a895e4bf902e5c580022f6904e107946633a8d6a4128b2648f8bea40e8876643c8622b554673908ef602a895e0008bda4138f7629888662b58816049887621f8a8e26081822bd903201389e22ca88414bfc0022f6904e25780aa0d58d7a49385224068f762988a6a2b580d23564bdb25780aa0008bda40692fe40b835651952ff0008bda406841e25780aa34997164bf886245d990e403991253f8e764078faa2e791a62f88b1e2439749643c95e5c5800238c8e464cf8faa64791a602080864058b2a40c52ff02a895e5c58d260008bda406841e2198ad60498876640924e060851a021900e40590323918b2a4bf59030ad834e0d08ffa35686ce5358e3e3b187b640187bd5c5c4e212f9921535c95e4038186146990e4054bdb107895e02a836e0d98bda40b84d61b284263948e4a472933e40399122198ad604980d206083423564bdb107895e02a836a0d980020d5924e126852e4058bda2198ad6049887621f8182013808640c8b2a0f58e423918ef63ea88422fa89e233c94d64044bdb2578356493852e4058002142901e126836e0da836621891762e799266408f764128cea2c98bda3e68f92472933e0f5846e0139715649c36e0da83660008a662288d5a26098461b690323fe842601d8b2a39491ca0f5441f25780022d7888a2b5841e40b83561eb8b6e51d904e4118b664064b6f14e8d8a30247af35e8a623dd441f2228b5e02a8142000841e0378dc63748f862db8b721eb84e212f992564ac0825995927257992340599170208002599901d1ebcdba2b580024068d26000903e1eb99123908e465488faa6478032020808601f8ffe40590323fe8b2a24389f64199916407591f257800253f96aa407905a40247af257800239a8e6e4728ec640394fe5aa901e4028732646881222d8a6635686ce34787ad646c36a0d980025b797b64d28b1e412901618583d1645c95e53f84f6013818a0ad83425e78d59639c36e0da98e5107c88a2b580aa106841e38f8e6e644c862257800245d900e5aa900a416901e048966606090160d38ffa643c612642c36a0d980020f383d201d8b1e5d2d03228388555aac11e0ca8181599c1221408185416c36e0da90371cc8112119500f0da836601380823ff83ce4054ad70009035107cec6106841e2d780aa2b58d1f25780023ff8d1e4018182048811e40287324075007173834e0ca900a3fe873a186861240490b24058d522849899347cffe173800234782b60d387b633a8ffa186861217990b240590262848b4a5784d1f2578d1e060900304790093ffc08201f90161848ff9347c95e3478cea1ed82c20b38d5a29988b63fe807e060803e5d28811347c0023dd8a662988d4635682c21ed8cfa34790122a48af62849049356c0023ff4d47000904d2b5c8623b1841a107895e0008ad61eb87aa33a82b63dd8a666418a165aa8a962a496c240290120b08d064004ad73b1841a10780aa35182b61ef8cea0ca87162d7895e40287321ce90122b588b62a48ae628388112b5cad631890523394d47106841e02a9006351900e4044d470008d5a351904e2d99045403c716257873a402811e060803659950072188ec62578f762998a6240187be1c5895e403811e07f9665403c716000900e))) (q (q (ReplayFast.packedGroup 6 0x40e90124078d123fc46ab0008b1e2ce936241246833a287a60da836600083ce0f6849a12b84c62c78b2e493901e40690b20c38bb2124848e3038b1a1028d4e316879d095c25a0009042091807e3fe8302021903228080824058ffe00e8032013825e4118e8a1e980aa050836a0d982561aa8682406852a493924a2198ad62eb99322408f5638f83ce12b835e0a89526407524b000901a0c08a020da836621a80de2df8dc63b48e420f383da12b8b1e5f7901d3b4d5225e78f011a0cffe13186c6492900d091c00209790463a2825a41080aa65382460bd86aa1a0900a0478186060849a14a85360c6901a4058ffa03486c61848ad61ef88623b2903a4b591e2386ca3e40f46ab0008d3634a8d1242c904e4048b3a4858b762de8ad603490191a0c00202a825e4118e8a4a3901e1cc825a41082460bd836e0dc8e1a1738ed240584ae18585fa178861242c90224098ffa0f181ee31685c2153902a1aa82421ed96f21a04ed30ed9431386c00202a825e4118e8a4a3901e1cc827e096904209182f6095994e1e98e1a40583b614d8b4250c8192061835e049865a088903a408885665c90322429309386c73200084ae3fc87ba40e8eca21892d664c8ad5091c00202a825e4118e8a4a3901e0969042356824640584ae5ee900a56782de3868ed22029039567c00217385fa178861240890263fe81ee567528f04885120614ff312b88093b4ce1a0919016356825a0009042653825e4118e8a02a88620498ad6061818264c849a144830e0cc921e407900a3fe8ece1cc86121ee4e1b0968002410825e4118e8a34d8d2a34490b241390122ce8baa4858b762198126334caa6240467f4e185a1091cd5a000825e4118e8a096904202a81420ed85362d09432645819206185ce0ad830e0408126402886640e8a8221a80da3718e1a0918cea34d97d642c42471cc836e0da800220284a24068b7e3018b922ea84764048e7239d8e6e3898ff23b1828e33487b219f8245202c7324a39059097c25a000904202a814209782b60c082f60b78ffa402807e04781e2653817e060849a24194aa40c880a64e9015202cd5a34e8b2a64f995a3908e463bd8faa2f98bea4b5880a222990d202c002219903a21a80da3728ed2202593f00085ce17e95d2408425f09680024108d3a0db837264f85ce3ff994e6529016138861218585fa1788ffa42c902240983c607b8c5a5be85c256787161538d5a40a86aa1ed8eca3af92d63aa99321a08ad609788624789039652c25a000904264f8ffe65385ce34e836e0da83b6652882e0ff8502407995e42c8f5a01281d265899662c6996a2ef903a24599722b38f5639b905a11a900a1c981fa40959732a0996f64e900965acd3a2f3836e0da90122f28736218846a2b58e724b59931659c36e0da83720008c3e3138c5a40490261cd846a3a585b1658cb922e68b1a31390113d6c0020498f5a40e595f000993e1738ffe0ed825a410882e0ff850240783fa1468396406994a6538d3a18685ea3fe902607b959e35680d22b5886240e804a3d6c916040811e639900a39c8a823d6482f3ff83b665285ce34e836e0da80022c78b062d38b4a40c904a24e861a17a8ffa409972a07b96d249b901e04081261c5846620b9039652c5ce000849a135962e0fb901a2d2838e4128602408593f0968002410994a3fe807e653993d656c4e264759570da836613883d1654c86240e594f278800240f89e627a903242c98d32d198d1652c25a000904265289ee40f594b0968002410993f506993d651c50212459432f09011506d21e3b38f524e18f5638f836a0dc8002635901602083b664e900a50684be407812201281d208090261ca85a1506cd3a00087ba4ba8732409941a40758d70da836600084e20f4991e2c78b2640c98d628690b164fc25a000904234e99322b5886240e89162b38a82402993a40584e26488b2a2c990325fd90b164ec11e02099370ed992d64cc8762218ad164bc1fe01259270db836a4a3846940dc36e0da84be40d482f4b09065202c8d2236882e2af89aa2025923245836a0d983d23908e464b58faa2b388da2f9591f0da83662ca83d1644cd364b7932d640d82a11d56832889681618c2d2342900a5a690115d2cb2a0da836612d83d63908e323bd933e20f88d663957172ca836a0d984b60f58e4238c8ef64cf887e2b5886245d811263941eb6398be60448d0a40281ea40455df01d95dd5c0d42638556ab611886557acb2e0f44def2848ded519cd7a4bfca6a2bc487f21d887e2104ed73ea8bdd265c00220f883627d880a3b5899546cc81e3b889952b7d7020f6455f39f855d107cade22d425b25780aa0da8366000825a411841e645901e40583c20488bb2144849249381861c582b60d5834e0d0804e021902e3fe8d5a40c8ffe2b8886640f881227d96b25e7904e383942e1b38e3e3b087b20f68cea2c795e91c7d1b20f6441f02a841e000825a411871e398c1262578d1f2eb8ae32a389012b6c95e) (ReplayFast.packedGroup 6 0x904202a807a3fe834a01f92e640780da405970a0ed852e19998b24e490464b3817e4ff962e412890634b886640e960a00f8b1e2268b9e08981ea12a901a0e381ce1bf96361f784521a391a107ad2c65f540db000807a3fe807e035902e02a834a4b9901e0da8366036903252a8bd24938182412849a14e90465f58b2663a40db000807a3fe807e035902e02a834a4b9901e0969042036849a14e904624e8b2a6478e32391933e3ea97d62f58ad6218903a2e781e92f5c07e035902e0968002410888a2fa8d2e42c871f07c9295036c00249392ce05f8e8a40e810241184b663993ce647407b035902e096800241080aa0da8366036901a1488f164118f02653807a04992ce06182b652a90322f5901601d8b2a1c782552f5c0023c080aa035902e036901a148807a049818652a90324b3833e35682b62188ad609690426538f1641183b662c804a41281d234b8b2264c8f52037d42e4b4821232281960678c164bd902101ec25a00090423c0994e02a80d640b80da4068f164118522050886640e886a24580de3718dca3748f2e3708f865538ed240583b662c99724128d2e2b38f563d48f9e50b92d201e90322c893163228c4a4e492e6226901e5ce8b9e2f54c4b2c88f9e21a800240685220c9900a312889a059973a0978bd74088bd63078b71312ce6e0db836a06199160408b9e11d87561d28c4901ed016050800220898ae01e82553b4c52255380023c59046245994e5f6833e3568ed240c94aa2f494fe412901e34b8b2612d99213b4c36a0d980762ca8ed239083d95f6c00251d92e652a901e5ebd032561c0765d2554f0ad82d240093c93c0c00202a825a41080d640b80da4068f1641181420da83660138082021803200d901640c8a0224e8b2a0f68e425488ef64b5887e210883e2b580de2188dc640e88ce3c089ba26a821e2af82b66184f17148836a0d980023a2924e0ad8266405841a013808640c8a020958e0e38f83da2c78b2e42c96a63608b7e3038bae219441b1488e8a493833e3568326402836e0da800265394fe061901e0408126219903a60298be2a08cea357904e40495861d58ba264042673a280825ff954e06140db035902e0008416036901602083b614b826241197ae2d097d9098c002035902e62c904a0969042020994e14b80aa34b82620348185098c002048811e407900a12a82d23d640d300080d640b98b241294aa40c8b22241825a4108d2e020994e14b83b602a817e0ad833e35680d22b5886245d99722b38f563e7825e2f9841a2f5425f0008b922e78b96407989240440db035902e096800241080aa03682b60ba82d2356900a047824641184ce097890652a903228080762ca991e3908e463bd8faa21f883e2b5886240e974a234901e2f983c214294a23429941097c0d640b825a000904202a836a0d98182493804e021850a0f390324078e42280893a2ca974a3bd887e5f740db035902e02a836e0da8002097930a036807640c94aa0998102049812240e901e09898e611b90462e8853a2cf89624044263000825e036807640c94aa2f4904a099812621980aa4c280d640b836a0d98e7239a92d647282620f4978e2c990452f4ca1a2d18855098c25e00080da01d903252a8266047900a0969042049903a2a0886602a930a65380d640b833e0588d5a098904662f8f164138cea5614263047900a0968002410812640e8a82048901e0db836a0d997d62458f5a39a8e662b091ca48e8261099c0aa4c2825a000904265380d640b836e0da8366061818214e850a0c9833e411901e4028d5a0348ad6218903a2458b9e2a0811211b8e7239a8e664b591ca48e8ace2b082630f48bd20998425036c0aa097930a0968002410994e035902e0da83660f38e4238c95223bd92d64cf821e09592e640782622418e8a52a904640c97d6036974a03497df6439039098c002035902e02a92e6407826241197d60604257000833e0958d595f5c00204081266399039098c25a000904265380d640b80aa0db836a14e928e493818640783260cf8102049900a356846e40e8a8209895272318ac14c2c002133849e411901e3a2928d097c0d640b836a0d98002013808640c825e39083ce0f6849a133849e2c78b2e411901e42c8e8a2ec9711097c25a00090420219032280803201395223bd92d608780da095d79e40f40db035902e096800241080aa0508d5a0368ad621f8b2a41182473a2936d035c25a000904202a814209790463a282460138082021803200e807e3ff901640c8ffa28083020958d5a1a08e425488ef64b5821e035901a131924a03688662b5890221d888629e8ac1036c002218886a40e80da2428dc63c089b226e8ac22338831492c0022e48baa2ec90124078d120c3c73664940d70918ffe01f8ffa0968002410808640c8a020c0804e02a825e411803200e8082405825635686823909522087821a39193be3a28142105852a035924e371830e40281d63c0902626f86aa4c08bae2ea8bb2)) (q (ReplayFast.packedGroup 6 0x202c36e0da80021cc8ff22028476405849a1288e7239a83b60fd901a4b58e7e0e38ac640889ae6384c73000828a40c80862418ad624b9046311cb3e4a7428b000892224297dd0a0c002653808601f90322808ff909fc00240f827e65389e6021903109fc0020a2902608083c609f900a1cc903e0db836a0d98c46012804e020807e3ff90163fe84ae0f38e4238c95224b5933e086821e11989b20a08ac1311c0020a2902609f900a1cc836e0da8102049886640e8a822178ace3d58e6e416847640d84ae2e490465959015217c00234e90463a2954d0a2c27e4028732000903e0d9828a12684be12884ae411901a4058e8a2d080820ed94320fd994e173838e408885e3fe955a60f8d5a41281ba34d927d217c36a0dc81d606b859f168957a084428b09f900a1cc800240f836e0da83720a28ffa17989ee07585a23a68e9e3a38e6e54892d63ae905a5ea846a08492ea40e81022e489b24118ac23a293e90a2c27e4028732000807e07c994e0a28e724b5859e40583b6012812640e829e65c904a34d8acd167ce6e3b18e6648e8e6a472807a0db836a0d9800217883d263587ba2c7904633a8d2a3a2924a2ff904e2d78b7a10a90190a2c1f21cc800240f905a5ea903a04088620128ad60ed8a3640585e264490b2288961e29e8aa62b090124878d125b8427f000903e09f811e64e81fe40584ae56a859e409872637e992e2c58b122178ffa31193de40e8aaa24089de3a28a22411828a4124c470da83660dc8e6a39b91ca4e18ec60f485a216987ba31c81da3448c4637f8fb9217c11e0008dfa64b8b0a2c4859e409872656a993a40584ae0da83662178e6a39b91ca3b198d60f387ba41180763a29032553929d217c72612b827e000903e05097aa4f7811640e8dd62aa885e2408e8a52a904640c87f63e14dfb000859e409872656a993a40584ae40f836e0da8372013808600e807e40390323fe8e4238c89e65488ef64cf8e8e087846a16989ba2e48c3e2108b1e2c6459f00095aa64e901612b811e09f903e16783c664b804e021807e40390323fe8e4238c89e65488ef64b5933e087821a26c89ba0778ac220c8dfa3c08ee220755ab64e901604780023ff85e264b83c6409559740985e63fe482f173882e58b48833908e464b58faa2b488822fa554f0008d2a3448d36413901242c8b762ce9215543cbbe2a689011ebc3561eb4e4b2e7836e0d9842a3928e5e4cf8faa63988ca2f753df0db836a11988e211a53933968e4a4b5933e3c08abd4ddc8d626553370db836a0d9849e0f58e4238d8ef648e842a21c887a21053170c08ad14c2d95a2ca937639152e724389f65614e4f3938be14b0cbe64b098e54a5d8f624b8a4656a8e59468d7020844f870da83662ca8a025774f2f0db836a5d18be13c0c36e0da88da237846d3b4c36e0da8e4238c92d64cf846e23288de2b04e1f0da836601d95960f64dc7551821d370c72664947c32ce83bf3158a2254341e719081e50a2cb264d19955099c2c609082632a1816a3878289096c3be4fe416b3429319035c7da30340d33a2853a62f407b09680aa0db836a0009042035902e01e85ce0348082021803200e803601f901640c8ffa280861e17b860642c902640898b631696fa170900a4f693fa1c5877258982d240a901e4048dc62a190463a2853a0918b3a360924e3568b1a32687c20908bae15c844640e901a044849e4cd40d301e85ce035902e096800241080aa0db836a0d980d24118e8a14e82664a3924e0619016407834a0cf8102049803e3fe8d5a219861e17b841a62f90b2409901a41396a65be930a1b68b5e1c593de10940d301e85ce035902e096800241080aa034816a4128dc23fe861e1839016408852e4ff82622f54dc3000904a34b8bce173834a4b98dc208d89ca287903224e8b2237490162d685f240983c64c085c601288fe5d34dd300092e640783b614b804a4b381ea2e79039370c34a000803e07b817e409852e17c901505ac25a0009042653807a035902e62c9016370850a407816a52a90323718dcb1c78ff9371c00217b8076409971662d900905ac16a00080d640b8dc2142901e62c9016096904265380aa06083260d28dc6402416b00080d640b8dc2142901e62c90160969042653811e00f816a4028bd23744dc3035902e62c90160968002410994e02a8dc2048811e00f901e4028dca49394aa374d0325c580764a58ff9372c11e4028002048901e035902e62c90160969042653834a0598dc73fe8bd240c80765c54dc3035902e62c90160968002410994e01e85ce02a817e06183260d294aa4028ffa40c85ee01d9716409901e0f18dc1034c00201e85ce035902e02a80d242c98b240584b640783c24b9834a3fe85ee4098dc33168c4b08093f9034c49a01e85ce035902e02a8002036817e061834a3fe861e183901640893fe0348bd70e39019036c49a1738002048804200f901e12a84b6406901658b93fe2c1838e40885de5cd902501ec0d640b825a) (ReplayFast.packedGroup 6 0x76c176000903a07690b212790321ccd4aa2f4449f000903a07690b2245828205d811640b958637241db2e7891605d836a0d98b2634b8be63e68f92472933e0f485ce1878ffa045902e0d297d663993de044871640281e208d89c60ac4177045902e01e836e0da8366000804e0219032076853a1488176411901a2ca83d638d923a63d842a2b58b66218904e40e87ae243974a0a09041076c07e3fe8002021903200c804e045902e01e836a0d981da4118b2a0f58e4238d8e323918ef648e933e3ea849e410895e0d58732219903a21a890e4dd98e51ccc36e0da80022188ad624998f640694d62f7846a5348b621c58cea41387021fa449f0da83660138002021903207690462ca83d63908ef60a0893a5d2884240e88622b582471fd903d076c07e3fe8002021903200e8032013811640b8e8a127904207687322188bae2408ad63038c061b98d762e38d5a03982451ccc11640b81da2589012000849e41082823a2807e3fe8036013836a0d9886640e979262f8ba2356904e0ba8a4a33d8ed247883ce3d585ce18785ee39b90b240993de1c596f9076c002021903212790420a282823a2807e3fe804e045902e0db836a0d98b1e2c083d63908e325488ef64cf81da20f924e1cc903a23588d211b47330a08e8a01f8ffa000808640c803a00c804e01e88622408ad61b9933635680e6406449f3a28032045902e5f98d1e21940db33b904d035c002407811640b849a03680d6405849e12d901a4118e8a6098ffa095804e021803a40c816e51d924e2198ad60398bae356890232386e729e836a0d980020a0828a0ba8a462b08f5638f85722c78b3a0f6861e41245732748b1905bc03600e80020d5816e4108f16173860618785ee40890b240986f23608c5a5be8b3a32685c2589857211142573a298263fe807a000818e06195a60ad835603b8d5a41088662b58c720a08bae291890229e8ac23d58f5250b81da3018b5e36c903e4a787f640c41db00082b62ce8b3e4129032187807609540d7045902e00083b6035993a402855e1d2820240940d765b83b6020849a045902e00081da21986e64118e8a50c8b425088bae03546e70768002045902e21993b64108c720a08ad602083b601298b2412849a12a8d2e40686e63848d5a0b18a462b48f524e18ac607c841a3fe46e70a0800262c904a02082b60d2833e3fe8d5a2918ad23d493862b1841b00085ce18393fe0cac38e40841db02083b601281d2126811640b836e0da800221893ca07697fe40e82b641090460448a822e782923888475036c49a000901e045902e0db836a040812600c811e010803e219903a40281da41082820ca901a03b841a5e3947641194aa22684b62e790321b990160e398b2408904a34b80da2c8855e11d8e6a4b48c8a308903d157c002157441b0498866000832a40680ee047900a40e81da4108a820a0803e0108032040811640b836e0da82b60d28ffa106904612d89162e7901662c904a34b8ace3d58e6e11d855f1c587561d29012110d02631996410cac11640b800212a849e41197fe40541db045902e000895e5f98356411947612a9019045c36e0da83660dc80020459042257832a076849a12f84a212b9046406901602083b650c8b4217383f60e390221108102049886603b8b7e0648c060d0834e2e48d5a3fe84761af819e1578e69110c1da12b901612683b6020800212f90462d083f6128901a04590422578ada50f844250588650cac7324008329076c1da3ff85ce00081164108dda00f8dfa3fe861a18485e617f90b240590264088dff284953537ec34e4ee4ddb0768dda3ff8dc20124ddb00083b60f190161789025370c00208081f25654c8f2a390411b3cbbe404432b000811641087161c987321cd9026402901207e832a592427f0da837200081d207b88c9076c002045904225781da402873209f8e6a39b91ca4e18ec64038ac6370804a049886664690322048dda4098c8e3fe82ce1ee87aa33a92b235686c61b3901a5b1904d323c866257836a0d980020d38a1632396e641295ea4054ddb219895e0da837200085a216981d630f8ffa58e8c8e40498ca4124dc3403895e0da837200083b60f18b1640590266428ffa285963a27790122a398ca2198c8e42c4ac70da837200081d208088cb168902509fc7320db836a000905a119846a40e81022e48ae1076c0020459042257836e0da811e0ca8a9607f82b21c581da38c933e4f7846a55b9039076d93a40581fe2a5811e257900e642992e3fe8b1628589dd045c1420da8366000827e0ad82de0bd83024028d5a3fe811e01f81e2232903264e95aa64b90160f184ae409811638c83d26358b2e41190b23a28a2258781822aa95b1045c7260da83724cf8e8e5ea93de168811637681d9232c07e52a804a202c1822c280ea4a7427f0a0800209f89060a290320218bd24128d3631c886240e891623088c623290462cf898640f960e22a8ffa186880a402811e64b81860f1849a3709025)))) (q (q (q (ReplayFast.packedGroup 6 0x6384360d080fd10bc0d6140808200085ce10b962e4108b4a4e0904a1868ff910fc0d6140808205b8002411812201e836e0d988624f2903a0ad890e10f943e599901a03a84d635686c61088e5a39592d63b1859e1ef87b6401904110fc16e0009046218903a24380d6048808214093ca0ad895e41099722b3941a10bc0d6140816e000882e41142a300087ba4ba87161ce9026404862a31993d5095cc22638412b10580d604a8bc612684ce135901640b83aa65191aa123416f05b8e8a035920a020966622c8866258934d061c36e0d984c6480416f03585123a2807a0db836600090160488bb20f0848e12487160a8816e40b82564f2818654282b622c80ea4068c0a35684c633a86c64818421095c0d61448bb204883c212384920a8816e40b8e8a000804e021807e3ff90323fe842e09582b6521990510bc0d61448bb204883c212384920a8816e40b807a0db83660008b5e2dd8b7e413901a1b284c610b950640342570da83660008c0a3018cea2c78b3a0f6904a3908e4628295224ef8ac505bc0d604885123a298261d78ffa103825605b94750a8c0d62ec812214483c2124848e3a280022198ad64d388ca40c82a240b98261d7889a3fe840e013816e49380e610f8d5a2db86e641042a300088ca40c8e8a21980d64d38bb204885120f084921e98a4606281860ad82a2013807e3ff8ffa2b890420d782821a08e4239195224ef86aa0874a4700088ca40c8e8a21980d64d38bb204885120f08492123807a0da8372258804e01f8ffe3fe8a4633a8cde4048a4a3908e3638c8e46548923a3a393be29c8c062c78b3a4128a0a63290261e3900a0b38ac74b8903d29cc36e0d980022d7843e40684c610a4a4b0da836600083ce0f684c62c7901a10f8c051aac002274903e63c89be1aa4a470db836a0d980023028c0e2d7843e2c7901a0f684c65418429258c1220f089d601248cb3a28086311487b28388451fad1ae3f646931a484111c1cd02404441b5a282b107ac52203992cd076cb224c1417707585a1059d90e45d415f2858229045c53a5c440df0db836650d40d701e8002407811640b80d605d80820ed98b214b904a07689063a2895e52a904641090322c8828234b815e0ad834a0cf83260598ffa356900a01281d20378ad6218903a0448b9e4b040df34b800229192962b4901a3d4841a037415f000811640b817662c904a0768e8a411895e4108d2e0a094aa40c8b22241852e0ed808201e815e4f2817e2b5804a07a8d5a384901a63d8b6a4f841eb0748ad629181ea0ba82c63fe81e240241eb2b5836a0dc80022908ad24138f563d487063e793862f98b9a4048d4a1fb87ea17386361c588c9057c906020803e0578dd1076c002045902e05d98b2412852e0ed807a0db83660769552550924e049811e219903a62b900a5ff80ea03b90321579046356901a24393de2c88b9e39981ea48e8cea108869e1b487ee1939021076c002045902e05d98b241282b60d5834a0cf83264108ffa356900a0a081da2c78b022d08b4e411903234b893a3d6859e3d58f9e2f98b9e2e6903a3349011167c2820008e1a2b441db14b80820da8372000962e48985ce193902640881d61d2819e1674177045902e000901605d81da4118e8a14e887a410828222688625e498be40e8d5a4138a4a2b182b60c98a724028b1e25890121d58cf64f7982a4784ac7000811640b901605d81da411887a410889a5e48d5a3a2853a62f904e292886240e828201e836e0d994825e397f240688aa41286da2618d1a10890320a2939129cc002045902e4058176076904621e904222697923568e8a14e98be4138a4a218903a0a082b60d283263fe900a1eb8a823908ed24b59525226c53a3a28866049818e09581860cf80fd21ec53a3a297e60d582475598865076d01605d800207690422578732091887a40c890e24997dd21ec1762578732045902e0d5836a0d980022838bd2212904a21e83d21eb85ce17c8ffa1c7823521ec11640b807a0008e3638c923a4cf97d6063818214888aa40698f62b547330008b2a2c98731091c11640b8356257817601e80020918ad6218947640e96aa4068ffa3928b664138d7a2988afa2788a0e5eb47af0da836600083d60f48076187873340c8bd242c4247257811640b807a000886a21981264ec94d6148901a63d8b6a3b58e5d076d01605d811640b836a0d980020a081da21881262b58c72091904a2c98d2e1cc87ae0f485f2409933218781ee3fe47af01e800238d888248e82b663d818e14890191ccc00240582464128d2e2c981da2188c722b58bce0da836652a88ee40c8b5a1cc8ffa01d8f860f5887a60d473300082464128d2e2c981da2188c722b582822ae8176045902e01e836a0d9834a4c0903e4098a361fd85f261b8f0e0f4904e2d78b6a391901a3ea93be14887022f98c8a4b38b9a30580e64048a7263b471f07b9025127c77e33942470008176076873240c886231c8ad6045902e1c78ffa0918f85) (ReplayFast.packedGroup 6 0x26b936101ecb26185995501dc16e035807a00081220f0904603f901601d808601f90323fe817640b8ffe138995a38d8e3e48e8ec606188662b5817e2f198f6409901a13d84921c587921e390124028d0e572418705d902e03f901605b8002411807602190323ff995a3918faa3908ef61388b2a01f8ffa00d804e218886a40e890e546899640488d24c2885e34c904259e90b105fc17640b80fe405816e000904601d808640c8ffe6568e323a38e3648e84e201f8ffa00d80d60f0812201e836a0dc88662b58bc624998f640684f6124871616885a60758c3e4028b1a2d6903e59f87f63e1904105dc0fe405816e000904601d808640c8b2a01f8ffa00d804e03583c2048836a0d9837214280de0f68e323a3817e2198bc6528849240287161da8176409417f0d9807601380fe405816e000904602190322ca836a03583c200d807e3fe80de0f68e3649e8e424b58ef6048850a62e9012218886a40e890e26588ce40f89f63ad884226d89aa638902205c9026075900a5a390423428abd05cc76a189812b31a85c5037c00217385ee18790265ae90b101dc0fe405816e000904603583c2048836a0d9812a037902e14298ba4048172410828205f890652a90322ca8186219903a518980e29f82b63fe8ace01d8f5638f83da17b902607ac202012418705f890600080d604880de40b817241082820f0850a62e901205b90462f1804a528849212381d240287161d7902a103818607a8266356418700080de40b80d604883c21428bc6124875e40a8716528900a01281d205f890605c90420a098ba404816e41182b60cf82620908d5905fc0d604883c205f84d6219417f037902e035850a048818e0c9900a0ad80fe405816e00090461cc817241082820f098ba404812a218950a40e901a097891613394da05a417305f80d5037c12a03f9016035807a00080de410895e10b82b60a583420d38bc63568ffa2198612542818640640df03f901605b800241184e204a80d60a080de1cc842e0ad85b603780fe405816e00090461cc84e210f80d5037c282037901203f901605b800241184e204a80d60f081220da836624194aa40c8b2a05c80023918faa546903a2188ad622082de05ed92e40240df03f901605b800241184e2035836a0d9859e52a90322ca80de39491ca05cc3d6655807610d40df00080d604883c22f0816e41180fe405859e257904252a90321a0849213d901a05c817a2ca84e201e836e0d980de63d842216c90222b5869e1b183022258d5a3fe81c209e468313880021e4879a409900a17892ea47d9959167c0d62f080fe405816e0009046138812a1cc842e0ad8296410828216785b738d923a16c901a5428ad631c888116cc28203f901605b800241184e204a807a0db836663d84222b586c62188d5a40e959e648459f1cc84e200099561eb85ce17886163fe902642c879207b96f910bc0fe405816e00090461cc84e20358122063818213d901a10b8e52472843f65587ae10dc5e23fe972a409442f03f901605b800241184e201e836e0d998f61088ad61b180ea356429703f901605b800241184e204a80d60f0812201e82b60d0834e3568ffa184990a0618e3e4068ec613d942a1ee412b03f901605b800241180d6048807a0db836633a829642c812a40b84e234e8d26343904241390122578a1254388665428a62501901a63f8d5a1b1834e1088ffa3948612472990904ac16e000904603583c2048850a62e9012342812a410429705b800241180d60488d3234b902e410817f142812b257835606340ff05b800241180d6048808203f902e62c904a04a8d2e410895e555412b05b8002411812a40c80fe40b98b24128b22035808205f945e17386661938ffa084d02239e903d05fc21200080fe40b98b24128296035850202083c2048836a0dc8b02012849212394a207487161da877a1d7900a40990124a0840e31094fe05f85b2241895e0ad8e9e41092d64c6421305b8002411812a40c80fe40b98b24128b22035850202083c204893c64ff8b02173866619384923fe90221de901240f8cfe39e40ff0a580d6140808205b800241183c2048836a0dc80fe4f193fe2c78b022d285ce012849241281d216d871634c90261688fbe3a78ea240495224ef879a322900a07c903e3fe89be0b3821103fc296000812a40c808205b904603580fe33a8d3234e8d2634390b2410904e4048a122d28c4e325895e30b966616780ee0e54297000812a40c80d61408082048994e410895e063834e3fe89f640f412b02080d652a8b4e4a8946a59940ff0358502020816e00090460f081220da837210f88662b58bc65718926012848e1c581d210b80fe410812a05f82b60a5843640487921e2902640a840e168838e3a39592408443740282b6000904205b9046506816904ac16e0009046035807a10d928240687861e2812a63d900a4048e5a0b792d605a459f03581220f0886602084d701289d64d340ff035850202081222579666)) (q (ReplayFast.packedGroup 6 0xc881e20d983720008a1640f8e8608a8c2240781964f7856649e8e65366c30e000902240e82a23fe808a0ed88661e98cb601d901a0e586ba0fd83fa19c864242c90262b184820ad82d60bb900a3568a662238e8655c85452b1c0021c5872e1ca8726404900a40781e22a8832256e44830da83721ea8ec63b08e6e4e193de38498ca366430f21982a23fe80021968ed62b183b60228b92388903a0fe83fe374838e4068dca4108c724028eb60c387ba6498ec24079386120827e0124dcb1e98cb601d8dca15184823e84ee31ca90093b5cb4a42c8b4e2d08b062c28b1e0a88ffa1968cb6000808a40e904640c8dd213a891e34c8c124078e864028eb61ee8ece3b08faa48793865468be609f90122368ed258e90413b4c9fe2b34e8707897a52b1c2a23fe865a2198cb600083b6022903a0fe83fe0e3849a4068dd23a18eb640281e25748d5a05d86c602e8e5a395937a3b187be2b1849a32d800257c810e34e901e14190453adc716000873a1ca90124098c6607b926d3a1c2a23fe865a0228dd200083b60fe838e40683fe126830e1ee8ec24e18e12397d302409430f0a88ffa196808a374849a32d80020c387aa3b18ec23958e6e4e181764f7827e356901e070850608990460ce8d3a4104e130da83721698c3e2c64dd332d80020b583064028ac731c90410c3c0021b186ca356904e070830e4fb90410c3ca6e33a800234e8d3641192b642c42a332d82a20be80020c38b1e2d28b422d3904a411903228284ea34c894221f92123bc8722055883e2b588d6654487f32d82fa0008e0e3f38ac51c8d2123bc887e056430f0ed8cb60a882fa0008dd20c3900a1c890263848b1a2e48e4a38890121ce99261ee901e3b18bc62ec921240e9046042891e0554e1b124901d1c8c30e4028cb60a882fa0da837200081d61ca87221684e133748cb60a882fa16d9012392930116dc00216d430f37483b632d82a20be800238490262c68e4a404830e16dcd1238690410c3ce222e4800216d903a2f1830d388ccb600084ea12e90462ec901d16dcb9200085b60c3c30e4074e1b33a8d0642c864659645b72e481fa0ed8cb60008bb204b878e597904616d926e4068d0e2478092191862a40c904a4088b221ae935d384cdd20ed8cb60a8800207f903e2c68e1227889ee2778a964104e1332d82fa39290123848e1a0874e133888cb60da83720008e0250b8e8e3b098ca3844e1b388800240f8cb60be89b226f8e1a3978c424108e7b59f90b1397ccb60be80023728d1241184ea25187ba4b69315392ccb60008bbe4148baa40e84ba411891e3e54e1b388836a0dc8e1a1694e231c9872e3664e1b2e48cb60008e9a39b8e1a4048bbe414903a12e98c5386ce8e3ae8ea24ef8cb6000872e3768e1342c967e4108dca344904613a87b9376cd0631f4dd332d82a20be836a0dc800230f85ba4098c56318903e412901227e8d066328e9e3a895224ef98111c8ce9e548952a08289a640f45bb2c393010f9c002316904a31990123418b0e0ed87be1ee87161c8873640a901e04b849213b804a40683e61ae85ba153902132dc0760008ff50a8c04e000806e0ed90322d382a221992a223c88ee01289da2c642a32d383b60be8002218903a40f96de5ed9452410904a27889ce272891a34d804a2c68b92372904613a82a24088c360958e823a18e7e3e792d63b08be263087be2d78a3232d4dcb000924a2ec84ba40742a324684ea0a88ec63b28e6e4b582ae2b3905229f90110a8c3b600087ba1c5871a40a82a2402812e40787265b590251c6c71a1c88d9b414901132dc69e1e980021b086a2413902a3338cca32d8d9929dcc22180936122dca7622d4dc71308f9536cc91220c8d472358155347ce7e50b81ae1818a72337c9a20874c8f0d481f228592a531cc32207893b9311c36e0da81064ea4c130ab8b9e4b1488b64c888a3d58f9e0764bdf13687f628d95012e3d85239c4b6f0428a82495416739c8e764b58faa2b48ace2f98a3623681652b8cc221778c892b6c77e35283121f94963139836a0d98b2a2584a4b0bf8a4929cc6066384a4b01a8155291c36a0d98b2e258c0720f548cb043883205588d2377933e631489b24689b226e883223388d65c3488f2a58a162ba48832e898c5217cd121e2428328e828120bc3660dc81ae30987af37185651e6c8fe012478b29f8acd1e1c36a0dc8cea35d8d5e3519012307874e31095ae31f473314c95725c746e723881551b6c10a05546ab24d891e05946830239751189c7160db836a119846a0418b9a402877e40445b707e96d116cd5ce402459f32d841113dc34650044d749e85650abc10e639424b09282ad10fc36e0d980ba1b6842110dc072056442b488842910bca521fd888d10ac84220d89f246c42670db836609942973d48de60bf9932056428329f8cf62af427b25c9441099c0c210a426330488ee300418729f8d022b3417f03098f505dc36e0d986c6562416f28f82f263040ff3458c1e32240d7) (ReplayFast.packedGroup 6 0x40b840a110902613f83b6528900a11782a240484320ff83f6199864e3fe83960c3824110cccb6098902e13f83b610294a2402810a1aa8002110902603f8b4e40c84321998ffa0b281d601b8a0a37a815510cc0022d390322c7826240b84fe10283b6528900a11090260a890121de848a32d86aa03f83660dc83ee16c929a0e3843240a90221f88cea3528d62413904230786b227f8dbd16cc002406839610386e21f787e20ad8cea3528d6241390422d98a8246993563b4444313f83b618d92261da8b0649b803e12442a31d482a1102c26240b84fe11783b60da83720008b0241483fe0fd9226404866619a864e4098ffa42c90220e58c4210285a616a830e07497a6402440b00082873a4927a0a440ff0ed80020a1900a03f901e04b992d03fc26240b83b61268286402843a0ff866a42c8002102902632d836e0da8372130904603f8b922eb8baa45d9012043874e31085a63a5847503fc00232d84c2411826240b83b61268286402843a0ff866a42c832a5769022102902603f8ffa1108866123c13264b4443098902e0008b7e62787321e18a06410443b12683b632d80022c08b425289046130901d102c3b618d92262c195310a1c26240b832a12683b632d80020a187160c3902618d922661f8b062c0904649b84c200f8e190c3c0021d087521d2902a404901e41492990a1c49a098902e32d80020a1830e18d922661f8b0241184c2407876a571430f0a1826240b832a03f8ffa0da8372000902607585a23a48ea249e93be0c3432b0ed8cb6000901a13684a6411901e2d092ae4f0864e0e5430f000902603f8ffa12683b6098902e32d830e41184c240794ee2f1813642c804a62e90122768cfe310903e2c689fa2c78c850c3c0fe3fe83b6098902e0008b424ab95da19a902242c8293095903d0a1c0fe3fe8cb60b2849a0ed826240b836a0dc8002219917604282864118b424ab83f6489864e40983960758b7e16887323a7904238998cd0a1c0fe3fe849a0ed826240b8cb600084da130901a40794ee42c824240482a24098636489876a2c18b02124803e0964243000901e0ed826240b98ba1de905200f929a40a844232d810a0b2836a0dc800207585a23a78e260a482862a082424108d5a0d18d6254740ff12683b6098902e32d80025c2866641183fe0fb86aa13684c22c78b062c08b4a2d3901a40790b240c838e524929a5289022409902a40287423e8813645d82a2404877a12284321f787e20ad835233a8d4a410904e2a089fe3b4931203f42a30da837233f8b962a28c4233594be169426332d80021e982a23fe830e0ed808a0d8900a3ad832a19c865a19090b240885b212684ea13484ba3889046406901e2d081364f0848e5718b1a10e840a0988cda1e745b332d836240282d600085b21ea87ba1af86c233a8d3234d8d06356904e4119042404833a29a8a9a55c8af116cc3624028cb60008ec63b08e6e4e18c4609f901e141c136012432b0a88ffa0c383b602283624028eb632d800237484820ca8d5a141904616c8c4640781363e845b30008e6a39b93863b1827e1ee804a3498d3a34c88f2413904242c833a37b45070a88ffa0228482374830e0ed83624028eb62188ad632d800258c96ca141901a40780c231183e639a804a4e1827d120ccb6000849a13a9632411432b0a88ffa0c383b602283624028eb637488622b58cb602f83e6012827e3a38eba3a68e6e395800205d8c461ea901a40786be0ca941d0f9c8622b58cb6000810204d88f240792a212e8c4640c8e7224a937d0d8c1e204c804907dc23a07d83622858231079c30a079412b07d81290c3c30e21982a23fe8cb600083b6022903a4088482410830624683e612684ea13484ba3889046406901e2d095ee3a1983e5bb8cea19090b2254902640c89fe16c8e123a78e8e4b58eba1e287b240486c2350904d16cc7161ca85b10f9ccb6000848241083060c3903a0a88ffa02283b621986a2372901e0438eca3a1904634e98e62e78d9a39b99264028ec61c5872607890260f9926d3b2ccb60c182a23fe800219c864242c90261c997aa4cf8eba34d87b93a1c3fa5b28395372c2a23fe808a0ed80023a1904657b8cea3724e870a88ffa02283b634e8dcb3668e864024d9b32d891a0c182a23fe80022a08eb61ee8eca4b58ace2b2899a40f46a332d891a0c182a23fe808a0ed80022c78b4a2d08b4e42c904640c8d3627f8c124078e864028a823ad9599120c00240e82a23fe808a0ed886632d86a21208b1e2c18b4a2d090b2411891e34c8c124078e8640282d63ad87ba3b18ec23e79386546827e58e90111a8ccb600084ea13484ba411901a40795725bb44830c38002408903a3668dca00082a23fe8cb640282d63ad8ed6409830e408903a02283b621980760a781f201290b204f848213b869e1b086be1a8904e356902a2e094453b5c08a0ed807619081ee51698013adc0023ad872a1909025372c2a23fe808a0ed800231c867219090b24098ac6))) (q (q (ReplayFast.packedGroup 6 0x2490320228ffa098902e013843e4118cb61aa849e0848b4a42c8a0a0fa8b022c18b1e0ed803200d829240480da0da8372168901e52895c6096900a1c590260758c42169957a08645a30a4901232d84c2090962a4028f920cb8a9e16882b1127ccb6000849a13f8516407901a3e5846e40e937a218815a0308ad5084c26240b83b603f804e00c8036000809240c843e4118cb61aa829240480da084849e2c388f62f1978640790b213082422c8900a58a832e0ac8f92168d33e189449f084826240b83b603f804e00c8036000809240c843e4118cb61aa8292404808a3fe836a2c68c3e127901e3f694a2571900a589875e409840e07595da16b902206b903d127ccb6098800203f804e024903210f90461aa803600c83b640b84c2090900a0cb8a9e0ac87161db8626409849e39a4213098902e0ed80fe013803200d8002024903210f904632d86aa0a490120369176097821216885ab371901d168cb1a30f80320008fda528849240287165898a8a33590263fb849f4e18e11084c86621a826245d902e0ed80fe013803200d8002024903210f904632d86aa036808a3fe8b0e5e190b22c8848a136901a5768211123c636096448b32d8be63e98ef64de8d46265443f40b8cb60008b4214c95721cc8d8a3038bb22eb8baa407886645d90122df810e244901a1298b8e22040db40b800233a843e4118b4214c95723038b0e2eb8baa5e1886640490b25de80d910fd02e32d86aa0a4901210cccfe42c8b4a0c3cc565e14293000817a402824240784fe62e424332d836e0da84c2041951615793f505ec32e2a8969103fc3b6098902e32d800203f8242407817a2c78b062c08b4a2d08b4e42c904640c86aa0a4843e402830e3fe806e10c8f9633a8d2e33f903a41090122a7849d10fc29232d8262000817a2d090461aa8b4e40c8b4a42c8b1e090901e03f83b640b836e0da8106122904210f8c1240e88622b58c8e3fe8a0a01b81561c88dde383933e0868466074855d122ccb60008d2e27f8c1240e88622b5848a2228151122c0023f1903d10fc002090901e32d81060a4826205e8b4241186aa2d390322d290b22c08b0603f902e33a8cfe404843e3fe806e3e5815640e8dde2a6933e1898ce510fc262323902d0a4c26240b843e0a4900910fccb6098800205e8b4241186aa2d290b22c08b062c7824240780fe0ed902e0c38ffa0bf904210c8cea33f90122a8849d10cccb60008c1212390390c3ccb61aa83b640b80021998c720d8904245d8d2e304429332d80020b282da10f8ff905ec002090901e03f83b6098902e32d817a14c8516411901a1aa846e4b582923fe86660fe83960c3900a10c82da10fcc8e410443332d846e4b5830e40281064de815202e8432356430f32d80020c781e231c95d208d90423568a2240f8a3e0bc98c242c429303f8002090901e098902e05e8532411851640682ae3a6830e0ed8cb60a482e21688d590abccb60008e5639b843d0a4c0fe0008242407826240b817a14c9046145901a11b937a0c38cb61aa83b6122917604382ae0a48e6a3569386168cb1a30f8e5e092c36a0dc800216985aa1c5874a1cf874e074900a40a90122ab8249122c46e4de8cb60da837200088622b58b1a030817e30f815239481020419386012900a07481fa16a902511bccb60008e5a39c843f05f82ae5f7430f000826240b817a145901a14c9046090901e03f83b632d80760db836a2e48b0e0c3902618d9532402810611b8e6648e817e2b58862080973d0c3cb0e32d8262000902e05e853241186aa145901a090901e03f828639c8e6a39992d64de8e7e48e817e2b5886245d8bca0c390b219a978635590426268a222868ffa40c82fe01b8f950c3c002090901e32d826240b817a145901a14c904603f817e2b5886245d810e1aa83b60db83660c38ffa19983fa0e5843235680ba10f8422054904e1a786b60ad8d4a40a87661f944330cd840b07082390c3c002090901e32d82622189176043902e05e853241186aa145901a03f903e0959022193829235686f60c382b60bf82ca410900a35898150c3c00240f89fa218901e0ed8cb601d8f9601b90324d2945241089ce34b91e20128a3a04f8ada41342930b880ba054424b0c4824905ec002090901e03f83b6098902e52783fe48990b2199864e4098ffa408817a0a18e6a39f82910a1cb9232d836e0da800211a98c61d386ce40e417b0ed826240b80024899026090901e03f8cb6102830e0a1810605e430f10283b60fd826240b83fe19383960009226409830e05e440b0ed826240b80024899026090901e03f81022c682861d38c6240442870db836a3848e9611942430ed826240b836a0dc800213f840a528900a110902652790b209090462d092ae5c293c21938ffa4088396075830e0a185a1090c26240b83b613f949e42c80021028442409836a0dc824240e95c604d877a01290120748cfe31085aa3a893be2768b1a2c78b4e32190322828fa23fe42430008262) (ReplayFast.packedGroup 6 0x4098cb603685ce61f90461aa83ca156825e42c817e3fe862207b8ea608c822628782b60d483360c790324108d5a4028b2234b80ba4f9823e36e417f40b8cb605f82ca40298aa2c185b905fccb600080da173902e61f90461aa83b605f917607a903201b849e37183fe4078b0211041eb05f902e03685ce01d8b4e517820231a973d05fd02e0ca80024068cb603685ce61f90461aa83b62188ad605f80c2396937a054810207a425f079902e00080fe4098cb603685ce61f90461aa83b601d8b4a62d949e3168262517900a3fe82ca127806e0809032637973d03fccb6079800203685ce40b987e41186aa0ed82663fe85f617690b24088b4a52781f6517830e126901a40790420bf849e01b90322f48b5665888922198ad609780fd099ccb6079800203685ce40b987e41186aa07c82320898a1e28882b60d483360c7903242c9042356900a2c885de34b902207d901a0ca80ba4f98ad6218917608fc10a2a081524798ed107dc5160e393fd079c0da173800207d90b207990261798ffa2888dc208c41e703685ce0ed81f642c8b4a0fe8cb60798d5a0bb84820008c5a0988ffa17f823e4088cea0e3901a05d86c63958ec61ed871616f854e2c6871a40a426303685ce288985907dc1e61e980da173800218685ea3fe902607b822607d8002036861a3fe85ea40981ee0ed80da173804a0a6812907dc07607d40bf036861a3fe800217a902607b8cb60bb83b621893322b5836202f83e640241e703685ce12083b60db836a00081e62198ad609890b218685ea3fe9026374836207b900a08c82260128eb6278833a04081360f9904240788762218d362b4982a119426307988660ed8b4a07e824b3158b1907ec0da17383b60fe83fe1e980760008bae23f8bc601285460e3902217f85d21c78ff9079c00221881e60928cea07e90322f488922d5424b08f829e3fe423f2d280da173800217985fe40990223168c9a37096cd07ec1e6000886240e80da173848232d823e3fe82fa17985fe409902207e8dfe41041fb32d806e24480da17380022808b6e40281fa5be87961e39012407878a60a888108fc8620a781e7000886240e80da173848232d90b2186860217a8ffa408902607b8dd20798232089900a2788a1e0ce810a3ad9032410828a34d8a822b38f563d2921e484928a3b381520a387b602a823e1a7827629b904e30c86ca2f58599084d89e3008ad62d78265067cce2339876632e40ff05f8b6a39340db098902e32d80020ed80fe013803202280923fe903203690420bf8a0208490462d08532067901e2ec8fda12484321c5962608690263808e8e384419f00082124118b4203f809240c808a3fe80da4108a0232d893e0ed819e40e88622eb8ad62c68c62404824a3a78e5e1d38e11092ccb60bf8c6240492d60928d0231590b1092c0022b48a3640f419f00082124118b4232d80fe0228ffa03690420bf809240c893e01383b6098902e216810e2b5819e40895da40684a60558dde4cf888263190122e48d5e627419f2168ad600082124118b4203f809240c808a3fe80da4108a0201383b6098902e092989e2c68cea3608d5e35d8c3e42c9012413819e3078fd231f424b32d810e000821241180da41080fe02490320228ffa00d804e0ed826240b836e0da8b922c38baa404819e39c8476157874e40298aa409419f29f885a2808cb60bf893e54892d60878ace59181ae0678cf62978f2a3cf421332d80fe0228ffa00080da41082fe024903224f804e092917616a8262092917640b80fe0138cb60228ffa00080da41082fe024903224f849e28080320ed98ba4048d0a1e28f563d48ef250b821e08684322c0903e06b889a40884da084443300c80025288fda124900a58982a30759025092c26240b80fe0138cb60228ffa00080da41082fe024903224f849e28080320ed836a0dc825e092901e62e8bc640494a23f695c64028716589816a4098f52075867d097cd2e34290b24048b4a3138bbe2c6424b098902e0ed80fe013803632d808a3fe800203690420bf809240c893e090900a1308bce01d88622648ad628080320a5942e08788622b58cb60bf893e0008aaa40f890206b8bde2c09022084d5da40640db03f808a3fe803600c826240b8cb600080da0ad82e20b28d5a402817a4048212407825e2a782b21db90260a49046130862639a93860928c3e3108e790a4cb4214c95723628bae303425f000826240b80fe0228ffa32d80da0b88d5a219825e6109045097ccb600080fe024903209891762448212407902e00c80360228ffa03682ca402817a40482e235683b62f384c22f2888239a8e764e18faa097843258a425f0008b1e2c88b1a42c8c3e316824a4094213098902e03f80360228ffa32d80da0b2900a0ad8a9656f40db00080fe02490320228ffa00d803201383b6098902e32d80da10f90461aa8292404849e0848b1e2c18b4a0fa90b2168886645d886a097848a130843a407900a09682a240945a300080fe)) (q (ReplayFast.packedGroup 5 0x2c18b4a42c861a18085ea3fe902240981ee15b85c102ec3b603685ce00084fe02e904661f8bb207a40bb13f80fe0ed80da1738cb600086aa09094a2402826251784425278b4e40990b240c85f61778ffa40881c207d903e356901a0ca81f232389f20af80ba0129042040813634b8a3e054917647991e1098c4fe0ed81eb07a825d090ccb61aa84fe03f83b603685ce0008b0e2c08bc60ff823e1009176013803602281ea07990261618ffa40685f613690b25e18ca232690422788cea0bf81c62db89c640282130c495bd03fc3b603685ce32d800203f804e00c808a0248ffa40c81ea406817640b81e6090902617d90b22d2830e410893e0bf8a02084901e13f98ba404825e2f18bb245d90461368d0a2db878a4028f561dd9212121815a10380ba1b89896356425f00c87e9084ccb603f808a3fe800205d902e036824240985f642c8b4a0c390420bf81ea406809240c804e12980c23778de24de933e48e846e0a1904614c8d82084424303f817640b808a3fe803601383b632d800231a98aa123823e402901e2d082ca41186aa09040c332d84a60008146043903a2188ad624a80c2056414732d8002051423f05d902e00081ea406809240c808a3fe803601383b603685ce32d836e0da8b1a62a926e1238b92402871640782ca129846a0418e724de8147055814624497dd089c17640b800207a901a02490320228ffa00d804e0ed80da1738cb60db836a2d298b631696fa0c3900a2c6848e1c590420b28b92407893e129846a0418b8d05dc00207a901a0228ffa00d804e0ed80da1738cb60db83660dc861a0be85e617f84d242c90264088b4a31683b25be854e2c6871640a8e4a1a9901232f85b61ed8ec63af8e563aa817610884261a18d5a0308b5e32c8ad64138c2e29b870e33241eb000809240c808a3fe803601383b603685ce32d836e0da81ea40b861a0be85e617f90b240990222d28c5a5be838e2c687160fc8b92388847e392851e40790124118bca11a85b6250886239c8f2e2b5937a58441eb0228ffa00d804e0ed80da1738cb600081e60e395da59d8b062d2904642c86aa17d902662a848e402901e0b28241079c08a3fe803603685ce0009022176860e409948a42c40ff0ed80da1738002079902e03f902607a851607d83fe52790222c190b21838ffa07b948d07ac00203f9026079902e0ed80da17381ea40883960fe93fe4d48b0642c860e3fe81ee08987ca49b41eb079902e0ca800240680fe) (ReplayFast.packedGroup 4 0x40b80fe0ed82264d4949e145839605f856e3fe81ee0ec412b02f902e00080ba40780fe03685ce32d903e04a902617d85de3fe90225c2808a0708c8e41181f635690421aa84c240689ea34b82f228f82ae3d58ad104ac0be40b800202e901e03f83b603685ce32d820231a85c249b87721d69012154856e59d90461aa84c21898b9a33f8e763ea8be62c7823e0fe40bf00080ba40780fe0ed80da1738cb601d817605484ba07e90b2186860217a8ffa408902637481ee0708d5a02f812a219903a012871647c93de04f96e65d48f4239c8796278903241092d6404891234d878907ec002090902603685ce0ed81762d283fa03f82024c083b207e856e0a781c9090c0da17383b605d8b4a0fe80fe00085e61748ffa4088a2207ac58609940bb03f83b603685ce00080ba40b817605484ee07a83fa0e5858609090b209890261798ffa28882673158ca1098c24242c80fe03685ce0ed80ba40b817607a83fa05484ee0e5856e37083b1090c0fe03685ce0ed80ba40b817607a83fa05484ee0e5856e000861a17a8ffa40981ee31a85c107ac0ba40b815205d83b603685ce0008b062d290b218685ea3fe902607b847a49b415305d80fe0ed80da17380020ff93fe))))) (q (ReplayFast.packedGroup 2 0x2d280be40b80ba40783b632d830e576904240684a603f8ffa0bf8176013809240c80c2377933e0a1824905dccb6000812a42c80be40b8b4a0c3904203f8ffa0bf83b603685ce61f949e41186aa127806e49d903103fc12a42c8b4a03f83b603685ce0228a2207a83f9054c12a42c80be) (ReplayFast.packedGroup 1 0xbb03685ce0ed80be40b812a42c8b4a02e81e6620949d02ec002054902604a90b2)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,4902734447180520453),(3,5335924988247821317),(10,128958913493567009574462164997),(11,7748586372967960581),(29,74275),(30,10422904378642979),(37,16586134336145),(46,86563),(52,17418427925137),(53,1776727702492177851777592),(55,1783269173773480511001),(69,4494081048963023505),(78,4006492920516525718),(81,4902488156982483976),(82,960818673119203171333),(87,7927499410974856),(89,375405851501685323198034363936),(90,3248918768095252725791),(91,3248810681703793179153),(92,6803183816756374),(94,8987502710697102),(97,3248919049570229460512),(103,4620675383698242753),(104,280906061057377482313052680),(118,3396384635050994471472),(125,6803252535710344),(132,7824216992594582),(142,12665898739848),(145,7332391832068744),(146,33482723494),(149,5552697898628826649),(150,8668643136986774),(151,4294229547231038601),(155,4565394401122396300),(158,4349789042046483084),(159,10917689710637091),(160,3248919190307719127119),(164,16591647244969),(165,1016103047641270512704037384),(167,33474302617),(168,12511112080900),(169,3482947193942912142),(197,15489449672349),(216,14247253586568),(222,5552520601974100500),(226,20073078083621),(232,39474191399),(236,17135758299798),(239,8777501230852249),(256,15967660888740),(258,6486384205705864),(262,2051071011540999941262),(263,2374665942324852376204),(266,2741524901848259266568),(267,3875764806697569499660),(268,1125706510428917147120151),(269,2510200917668466270732),(284,5354150905308269582),(290,41610133552430927197788173875819016),(293,4294230510780894350),(309,7516089421033654292),(317,4060465749044832396),(321,14248463379592),(348,32004751014),(359,17557489540267),(393,2788941862029296944657),(416,27026079897),(418,25683388075),(420,33738808491),(422,2365749202913097235611),(426,15187854865),(438,2510201128773490582024),(441,2510759612444108136968),(442,3969969272263092364),(443,17553719394969),(449,17472092946979),(486,16451781602440),(491,280886875866445378987763720),(496,17143544506521),(514,1922088164572564626568),(523,591109000295793853215240),(535,3248918204525750026784),(542,15973172220612),(543,1025774675847627458187375112),(544,5444822200412292625),(547,7931629964181145),(550,406279280848272793132487418376),(555,7931354683351688),(557,2328549046956206405772),(562,208003830962759358626893798580744),(569,7443823335734807566),(596,63283913),(599,59089553),(600,10422349247825425),(602,16590438765252),(607,9023792383103664),(608,30251780241),(609,16588423111304),(624,7642192689208002580),(650,33473005721),(656,605617870604805323644960),(657,5336524290804434449),(658,2510507408733730251278),(668,5552521976362583577),(669,3470171293929362981429),(689,7927006540623395),(693,53516323),(695,251872877917545827797583880),(696,3470297993334291197493),(703,206882),(717,26679292514856),(731,309943892470857416522342920),(756,33474843272),(758,32136343702),(770,17624594489520),(785,5442638638901640721),(786,8668643136986790),(798,6651824980551061560),(803,30249669273),(810,17625670340792),(813,17936),(820,17555465019022),(823,2584654849469166397448),(839,3884572718983091859976),(854,40912412),(871,7514399192344694789),(872,5929837186955618312),(873,7586456786382622725),(874,7587724801933069317),(875,280906061057376106308440069),(876,794340634432987146112475656),(877,251834877173442669734795272),(883,207629),(884,6484456814954017),(886,3470279979901613277752),(894,7929148678414984),(898,5064864033765858312),(900,2863540932460331167267),(903,491939087981924556222996),(910,128958913493567009572448112645),(911,217897),(920,32405560977),(930,63283857),(931,211767),(948,3248937063969544245792),(950,207685),(952,10866418019875),(953,207687),(955,5931247387407327264),(956,217929),(957,219977),(958,221001),(959,103849036),(961,106208332),(962,199202),(964,201250),(966,203298),(967,5786498672862465038),(969,205346),(972,7516091899641628692),(973,280981655869234529226991628),(974,207709),(977,17004902058120),(983,309943929508495936385718280),(984,6362182751183185928),(985,891054931037663617660232200),(986,7612489329610785),(987,8985299258256529),(988,2510507409901959256072),(989,17622442811552),(994,3470171717243487945272),(999,217969),(1000,22320323720),(1002,221041),(1004,2584131411496747149320),(1005,4565571216201033868),(1008,310057487953669036908245012),(1010,16591649608388),(1013,6363594053567684656),(1015,293051913648063029035929605),(1016,4564868903552231564),(1017,310085877600953652071129120),(1018,3847535643688858292229),(1022,77848),(1026,41436702),(1028,66649123),(1029,44060707),(1035,50364451),(1044,34288196643),(1047,13217538564657),(1048,3396510735563400962095),(1049,3396510735563400970799),(1068,65073187),(1078,80926),(1085,86056),(1100,9023791837522489),(1103,98368),(1109,27701320776),(1117,105550),(1124,127096),(1128,309943947955240559853186068),(1129,6633810030940429872),(1133,5065711212991907848),(1134,4564868562106534028),(1135,215881),(1136,251915508686079083263574024),(1137,181017),(1138,215849),(1139,152337),(1140,22315806223),(1141,213149250945457119270541320),(1142,4566244402816989372),(1143,251835034368034866154707976),(1144,6345578553125412384),(1145,181009),(1146,27970078873),(1147,8177095005000337),(1149,164649),(1150,5354784432045711392),(1151,2584131409915930742789),(1154,16593123892905),(1155,3027449436159122638856),(1156,217873),(1157,8989433318723792),(1158,5353094409917570056),(1159,221025),(1160,168745),(1162,5929132123510280197),(1163,4920325806979289093),(1164,193749695430679195779338245),(1165,193749695592950344890716165),(1167,3396510735841500103209),(1168,193353),(1169,6795091267515861000),(1170,2227141519484154562080),(1171,14317315498636),(1172,2732301528775636558341),(1174,4060993512612898956),(1175,4902699262808430600),(1176,6362959425165888526),(1177,4921807544407329806),(1178,266408322059974804597120008),(1180,31195239048),(1181,33472991880),(1182,213813),(1185,33474843332),(1187,8493750850754696),(1188,4922438867549708320),(1190,8387168560831142),(1191,15970889470600),(1192,14321084355208),(1194,4438345286134873750),(1198,6650976079440005128),(1199,273737693546801011876716552),(1202,6803043150801032),(1205,220001),(1207,5787132199331471392),(1208,466143058811101598992331452936),(1209,1043775048626131453465),(1211,3470171611070956073013),(1212,193297),(1213,8598273987531412),(1214,14871377842824),(1215,4620603156299071645),(1216,62509239),(1219,309901178709886328325285896),(1220,193377),(1221,3248936219200211419673),(1223,158749433832368618889568860692),(1224,3483263371045839496),(1225,3470243950759386327608),(1226,7931353079034504),(1227,2953662211371562982943),(1230,4602340263054888086),(1231,211759),(1232,12599191741064),(1233,1403660912721627543793696),(1234,30252831401),(1235,15283695476369),(1238,5353941590083931144),(1241,155409),(1242,309977032263077481730293768),(1243,4348801674148912268),(1244,6651824980279472184),(1246,219921),(1250,3258160155010579333679),(1251,189201),(1253,4060571299607812232),(1254,193305),(1255,605580814739955005026336),(1256,4620181701089645201),(1257,8989433317662925),(1259,8772543756709000),(1261,15489716015761),(1263,221049),(1267,155433),(1268,266455323804618611079257096),(1270,8668643539643046),(1271,10631117543595555),(1276,17143154437798),(1277,4920115529012235278),(1278,4438345286137236630),(1279,12668050425992),(1281,9022690181855889),(1282,4349644726305638536),(1283,4493196687398480008),(1284,4349400845722409629),(1288,4348766490179476616),(1289,7768716035642925088),(1291,215833),(1292,8492100783514248),(1294,34288029862),(1295,3754219597440818312),(1298,2069500480225720740496),(1299,17556945088662),(1300,15971963474568),(1301,7768717687867355192),(1303,8176061925642888),(1305,4565574590310727837),(1307,8176888841322641),(1308,251872877917545826586208264),(1309,7332462836662417),(1310,2300662476449498614934),(1311,4348696121435297928),(1315,2272432786502937037974),(1317,6795939617794203696),(1318,4493760464674955912),(1320,8387167084432543),(1321,3898442261570329736),(1322,54891153),(1323,307625441653030234414399519),(1324,4494080153461538973),(1325,4619617373121774237),(1326,251872877917615645572470792),(1328,59089609),(1329,17143957914265),(1330,15216049230472),(1331,4494257382202901176),(1334,6363594053566636080),(1335,3897490084502776968),(1336,8775776660959880),(1337,6795091267515862024),(1338,5570112168871086088),(1340,310019653681432569763618824),(1341,310019653681150613347393544),(1342,4566420669348556984),(1346,7332460420735624),(1348,213092582331489901412880389),(1349,2510795639039956099592),(1350,3396492721164891488816),(1352,219929),(1355,15971964262601),(1356,8668643136982175),(1357,8775776666473096),(1358,191331843791449937429925893),(1359,4060466299472260238),(1361,158489),(1362,5066131499025451028),(1367,16385489084063),(1368,4566135543770985105),(1370,5065711213932218376),(1372,63292113),(1373,310033700660872262009765908),(1375,251872877917544450582646789),(1376,140100373690067327393305204744),(1379,6795939617795264592),(1384,2953789367692292014111),(1389,62759628),(1391,7824216992857750),(1392,15281673813657),(1397,309863399778023371161476101),(1398,8176061522465446),(1400,9024341599678647),(1401,17625667170457),(1405,572367325511893311832085),(1406,128958913493783181736086605829),(1407,273709174321310811137778181),(1408,2510795392818067281928),(1409,22060108),(1411,31193141913),(1413,7931351464751761),(1414,8777501778485424),(1415,33478520982),(1416,17625667175065),(1417,25954184875),(1418,3396511228766306983441),(1419,15967660888721),(1420,16586136179336),(1422,17556543189654),(1423,17556543214230),(1425,3248377667293299359761),(1427,4921032525206816776),(1428,9024343482929848),(1430,9024343482942136),(1432,8777846044590745),(1434,14317315498509),(1435,4005999650098982030),(1436,4349646102709226660),(1437,8492721272868004),(1439,17144226332310),(1440,9024756205605017),(1441,29853019671),(1445,8987504332341917),(1446,8985299258256526),(1447,7613111564841622),(1448,251778208775648232380305413),(1451,7930804927543961),(1452,8918237785196684),(1453,9023792378634409),(1455,181033),(1456,8776399564386961),(1458,16586135392904),(1459,4494218000024808584),(1460,12598386433160),(1462,16590438765192),(1463,15973171434120),(1466,9024752977026208),(1468,164667),(1469,15971963212424),(1470,17136699403926),(1471,15487832244383),(1473,251872877917545828737894408),(1474,32397152921),(1478,3396511158397562821168),(1480,16588961297032),(1481,4060465744345375368),(1483,23527496840),(1484,2272433032862666673302),(1485,4438345286138547350),(1487,595766094177771859589275784),(1488,15969947823752),(1492,13837352907400),(1493,16385488818847),(1494,3470243950965544747576),(1495,29715960473),(1496,1664572887606814626066512),(1497,3470171716624073130537),(1498,310033700588708769638136340),(1499,150071707566051000093608538120),(1500,8493543890170513),(1501,8773368390429844),(1503,17622438853265),(1504,213149334100378035876532229),(1505,8777844838990505),(1506,157521165134986479399150305300),(1508,16588959201937),(1509,33734350491),(1510,22722190472),(1511,2584132431912392471048),(1512,33484817055),(1516,33470886545),(1517,33474056840),(1518,7329296901544072),(1519,17135485139609),(1520,280962766403303050109265928),(1521,17557486934729),(1522,9024343486096056),(1523,150042617631448559707855529989),(1524,2584131410534808692741),(1527,10488923652),(1528,16591646720657),(1530,7332460554961041),(1531,2584726907063205376520),(1532,8777497609322641),(1533,33474056849),(1534,5066133702352078868),(1537,4493516859911537297),(1538,9023788619760301),(1539,14113442706065),(1540,466143058811353800571464200712),(1542,309943947955240559853185032),(1543,310076423410218965878718484),(1544,2510200002392547402248),(1545,7331635915989646),(1547,7332460550763153),(1548,3848402203168772229140),(1550,3897913330444348552),(1552,16591646720669),(1553,15489447572113),(1554,1018521120929941057527886344),(1555,7930804932000401),(1557,17141002759830),(1559,2584726906032412174344),(1561,17418433174176),(1562,8773368391479958),(1564,8988606532264096),(1565,8175442375036057),(1566,310076423536460699762978836),(1567,16587346236040),(1569,4186143706600262792),(1570,2584727012410162155525),(1571,2731993593776725565960),(1574,9024756198240425),(1575,9023792646292137),(1576,6651823328055042080),(1577,8178265251746500),(1580,33470894737),(1581,33470901919),(1583,8918235503493808),(1584,3248810681704734040096),(1585,5444224066086782481),(1588,17140193501832),(1590,8671327496252552),(1591,8776879404559496),(1592,5552521976768382489),(1596,16936188354214),(1598,3027142627334996396040),(1599,8918787544948896),(1604,150025711633352857292956778527),(1610,14317183640204),(1611,22321896584),(1613,22724549768),(1614,44383889),(1621,5336244948417139235)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28562,get4 s28562 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28562 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17385d617e902640b81af31681775cc96f9054c0c2000902202f80da42c80ba4058cb6137815240b40db000808e40c804e02e901632d836a0d9860a2cb83da3908e363bd927a036904224f817a40f40db0d980ba405860a0da804e000808e40c8b2e0f68e464ef8e3649e8e423bd803a036903e02e90162cb860a32d800230889f205e8c82250891230f904640e8bae2c640db0d980ba405860a0da804e000808e40c8b2e0f68e3649e8e423bd803632d8b0640f8a1605e89de2448a8e40e40bf0308036000902201380ba01d8ffa029817628380be42c80da2c181ad036c0be42c8a0e03681af32d800240f89de07a8a960b29009036d4c221e90b2283800206b88a240f89d203681e906bd4c2205887902fd4c22838b4602f9285036c2b62ba40bf02e90161818cb60da83660008c5640f881659f88a640282ca02f80da3a08e3e0f3849a139961a41140bf06b80ba4058606000882e087904e3818d6a49e80bd05dc00240880ba4058ffa181807603080a600d803a0138cb60d9837241082fe05d90b22d18a1a315961e40f8a7a63c89ee34781ae40e8f52087891a2b08e0626b84d505dccb63fe800241082fe40881ea40f40c302e901632d800203090b2408826641081762c78b2e2c9903241189522158a1e3fe903e0bf81e905dc0ba405860a32d836a0d9800205d83da0f4806a01c84e63fe90324118b3e089417702e90161828cb60d983720008e4238d8e463bd927a4ef903e30889ea09581765d985663fe902e06581ba07c8d5a0cd822a287903201c893e210429b0f18c6607b863a4ce426703090b20009022099904e02e90161828cb60da8366000903e0a3829a41182ae3a08e3e0f6806a01c8ffa40c8a1607e42af000903e0a3829a4118c1e02e901618283660dc8176158827e1b586c22198d5a610902d0a6cc1e02e90161828cb60da83661398d160f48e36391927a4ef80da322428f02e90160008b1e2cb90320a2ca0e5308855099c0ba40580c242c8002408860a0998c3609f88660a28b1e2cb96de40c428b02e9016182826609f8866298800240e903e3088cb60da83660dc828640c8a0e08f81fa229904613983d238d8e4649e93be0368562322869e33a8ccd0a1c0ba4058cb60da836601c89f22448add09fc0ba4058cb60da8366000886222e8ad6205823e40c8b2e01c892a10a83d9099c0ba405860a32d836a0d980021fc823e40c8b2e01c83da38d927a40f817702e901618283660dc8c2205d423f283823d098c91224a97dd08fd4c221241fb2cf81f9089ca1e07ec95221541eb02e90161828cb601a825606b9546617417b02e901632d80720d98372036884226d817726e856504ac66e05d9621036c3660dc823d030c00240880da01180420f183c22c58b122c2902640780c240b812a3fe8a2219b983904ad02e02e901632d84b2175836a0d9800201a83ce390937a04a87161d2874e4029012355817a33990422ac9176043891a292412b0da836602e90161758cb612c806a0f38e324cf8e42548836e00093de119903a041900a59f98de40f904240c81ae27d82fe08740c302e901632d800203683c240784b240883c640985d62c28b16011836a0d987a61c9812a3fe86760be806a03083ce33a91f904ac72602e901632d84b20da83660008a2204a903201c83ce38c933e31193de402903a2aa961d04aca2263640db000902202e901632d80da40b85fa13781ea3fe8a2207e807240c8b462f48852089812a25488923a38c4e31690462198eba40490260d8872e343900a0b587b908fc9a6268856507ec00207e90261928dd208f41fb02e901617e836a0d98cb613783ce38c8e8e0908e424de837200082621698c3e07e82d60c1900a59f9041098ccb60008ac6410830608f424300081ee078827e3b8902508fc0ba40585fa0da836632d84de0f38e424de81f9089c0022d1812a2c38c4e3169012409872e38441fb288800207c804a587810223e814621997b640c41eb02e901632d80da40b84de000902217e836a0d982fa01a83ce3908e36548927a40f8a7206b8cdd036c00240880ba4058cb60368b1e2ce8b4641190321aa89623908e363bd927a07a8ffa40f80ba4058cb601c8a7227d89b621041eb288866e07c9839079c0ba4058cb613986aa0008cea35b8d562f98bea41390122e58b625f740db0368ffa288817f19b8c5632981773288d6e30e415319b800202e901632d84e61f09045036c0ba4058cb600080da13984b2411901e2ec8249036c00240880ba405860632d806a0da83660f38e3649e8c5603682fe05440db000902202e9016181836a0d98cb601a83ce315812a40c8e3649e80da054d0422848d8602fc0be32540db02e901632d806a0da836618183ce390937a0518102036412b2f48a1a2148b1a22495b5036d52202e90161818cb601a8a02036821903fc1564748219036c1d201240bf00080bd030c0ba4058cb60da8366000806a18183ce38d927a3158c9a02fcc16638903d) (ReplayFast.packedGroup 6 0x411903a13989620428e424de814505cc3c20378ffa02f81ee05c41670378ffa17380be02e901600085e2185902642c81ee2888c5a5be87161e48782404902a05986ae4138c2e53e416702e901632d84de02f836e0dc80020598c2e4138cb233e86865bc87b5059c0ba4058cb6137800201a903201c836a0d98ca23278b1e33a83d647d87b5055c0ba4058002059902617c90b231580de3fe80ba40585f242c8a22178902e1738cb6000806a40c807202f966241184e62588b2a3908e464de8faa05581e60428c9e40e8c2e218903e4138ad62798d2229041672ae83c20378ffa17380be02e901607b816640b861642c8a2231696fa1e490120678ca23298b1a30b8bb2365419f02e901632d84de000806a40c80720da83662c78b3a0f590463908e464b5937a3ea816a3d9951a2799605059c1ee0f0817202f40df000806a40c80be02e901632d8076081861e18485ee02990b240b90260f198b631693da402902a0b28166410893e07a901e037803e06741eb02e901632d800201a903201c836e0da84b204187464fd9821067ccb6000806a40c893e0f180ba4058072117876a1258b924148bc62ec9012219903a4118d0a21a84e62ca8489059cc5a62d83c602f80762848202277804a05c8a8e04f406b02e901600081665308a0e01a90b22d18bd20238ffa06785ce18485ee40b902636195e1067c19e05994c201a90b22f4808e3fe80360138b4628380be32d800207a903a315967e40282ca042807a4118d7e05e8ca603f821907ac166530806a42c92862188815067c166530806a42c8bd20238ffa4a18b4628380ba405800240f881631589a6218903a06785ce1848ca6361902d067ccb605994c201a90b22f48036315967e402810a0238ffa0b2804e2d18a0e02f800201e904635f817a329820a03fc6320a8407b02e901632d836a0d984e6247921a0f3406b0598a0e53080ba4058cb6000819e03f84de01a807a3fe808e054828e08f885641199561fc8b0638c8e463a38faa090827e58f822501ec00227e903d01ac0ba4058cb603f84de067816628394c20da8366000806a4118b3e05488563fe804e00e82fa0f38e4238c8e46548933e4ef821e07a8b1a30f8c62404903e26f8dd901ac0fe06780ba4058b2634c807a39193be3228c8630f806a3fe80fe06780ba405807a38c8e8e090808e3918faa2c98cb61378166000903e26d963a09f8227404903a247951901ac0ba405807a38f8d322c98cb601a887d03fc19e02f80ba4058cb60da8366000902e0898ffa01a80fe00c803a00d8266096903e40289fa0ab904613986aa2c983d239095224de821a60881d6407817240942af000903e02e901632d82263fe806a0598a0e2cf8fca05e88165e79842356426703f803600c902e0898ffa32d82ca402825b0598a0e2a5953e27788662c3975503fc0ba4058cb640b82263fe806a067816628394c20da8366000828e08f88560f68b0a2cf8e4241195224de84e61aa903e4be89fa22880fe0ad82ca2ba8a9640240ff02e901632d806a03f422705980be07ec08e19483525d4419f0598a0e02e9016000861e18585f23fe902e409808e4ca416702e901632d8002410903e0678ffa05481f241184e625181fa42c89ea2c98d2e0898256173861617c902e05990260f18c6a09685c6189901d095c0ba4058b2632d8946139836a0d993460f442270678ffa023800241080be32d82b60c19752194902d07ec19e06ecffa287808e2d197b65bd419f000904240f80ba4058cb60da836601a82fe27b81ba42c8b462868c560958226411817a07e821a00e819e2c683ce4f381e9095cc5602e9016000861217b902e40983c6080947a63c961d089ccb625180ba40584e627b82fe01a836a0d983ce39095224b5821e08689b20748ac229e961d06eccb60bf80ba405806a000903e0da861e06e90462c984e625193460f741bb02e9016187800240f89ee32d82fe01a836a0d989522cf817a087821a26c819e0f38e4238c8e464b5933e4ef81ba07a8b1a00e884e4a78862229903a2ff8cea47841eb32d80022e48bb22eb901e631903906ec0ba405861e27b8cb60bf806a30f8c621c19811067cb3e25480ba4058cb6000849a13784ca12c902e406901e0f08bb22c68c0610c89ca2df96f505ec0ba4058cb60da83660008e0e3808e3e3a383ce12684de13284b240b901a40783c22ec929a4c094a240a902640287423844153287808e07e412b26d8c89036d6be0f340c32ea819d02fc00207a904206e80be030902203690b2288808e40c803600e804e02e901632d836a0d9903e315961e59f8a7a2a3900a40e8912042817a2c78b2a0548b1a04a90460f38b922ec902e3908e32239901e0b58ef620a882623241eb06e80be030800240880da42c8a22023903200e804e02e901632d893e40f8c5605e8b1e2ca81522c6812a411902e0c1924905ec0ba405836a0d983da3908e363bd927a05e41bb030800240880be03690b200d803a02e9016)) (q (ReplayFast.packedGroup 6 0x91710a8c002441428f000909d0a1c002426427f00090b9099c00242b426300090a9096c00242842570009075093c0024404243000916108fc002429423b000915108bc00245942270009169084c00244741eb00090d1079c00242041e30009109067c00244d418b000915905ec00246241670009121051c002452410700090e503fc00244640f70009141037c00243b40bf00090e102ec00241e407b00090f901dc342039818901ac93202d8f71000c00232d80ba405806a40c8072037810601d81d207c81fe40f8ffa40289f60b281e20868b1e2ca817a4114077000806a40c80f601d90b227c903d01dc0f601d80de02e901632d800201a903201c80be5878c5640f89f62798ffa4108a8e59f903a402810a03f9046079807903fc0be1988b3a35f95e503dc07603f8ffa03d90b25878a7a0678146059419f000903e31580be198810603780ba4058cb601a903201c836a0d98b1e2ca95e64118cea359966235f904e40b904228e84de036c0da2af414701d80f642c961e29e800240f8c5603f8ffa04180de02e901632d806a40c80720da83660f68e423bd937a21087f62b5886240e88d6067904259f900a07a807a0519046137966240b41eb03d90b203f8ffa02f8cb6079c2b60af97760708d59067c00240f810602e901632d806a40c80720d980de0da83da3908ef621089aa4b580be5d88ac207082f2356416704180de02e901632d800201a903201c836a0d9935a0f640f704180ba4058cb6000806a40c80722cb8366037836a0f68e423bd884220f80f639193be4b580fe3fe807602f903e1fd89aa26d8ad6320886230f903a23381664108ac25d982f240b969e3564167000963a4048d0633f8cee40b9046413835261940ff04180de02e901632d800201a903201c836a0d980fe0bf82ca410900a05c90b22cb83da3908a963bd81662104173315967d03fc07604180de02e901632d800201a903201c80be0da83660788b1e2cb8b2a42c90465878c5605e903e29e821e08689b203f90422b08f5638f83ce137902e1958d8232940ff315807602f800235f967e32980fe4024107000806a40c826232d4077037800201a903202e901632d80762788106402903e0678ffa02982ca079904228490b22cb8e1e07889ba2448171079ccb60678ffa0b289ca27880de02e9016000806a40c80722ae893e28b81e20798b1e2ca8a8607a90462b3817a3d5821a48481d660890264078bb24c0419f000903e27189ca27880de02e901632d806a40c80720da83662888a1642c90422cb893e0b683da0958e424118ef64de8842608939e4078cea34d8d022ec902e404877a33941070418ffa06781e600080ba405806a40c89e232d8a12410893e0bf81e22ca90462c780de01c836a0d989ca271817a40f821e5e789b235681ea2b48f5638f83ce13784b240b821240741eb02f800233a8cf6344904e40b8c2e1958c99079c00202e901601a90322788cb6284904224f82fe0788b2a4118b1e03780720db836a0d990123138d4e2ea89c605e81e640f8b1a339821e0f0871640784b20f38e4238c8ef64cf8832226846a2e9881e3b98f8d079c0de02e901632d800201a903201c817a40f89ba08741e303780ba4058cb6000806a40c80720da83660f68e1e3908ef621089ba40f419f02e807601a81060298ffa27880de000903240590b22cb89c640f8a2e059828605cc27e40e4167000903e037806a40c80ba4058cb61fd89ba2b58e1e21882b60be82e240e902e35695be610901e4b99045041c9e203780ba4058cb6000806a40c807202f836a0d98a2228590b24108b2e24f83da3908ef621080f633a8d363468d0240b904e404831e1be877e19487e503dc36602e9016037836a32d800201a903201c8b2e0f68e464ef8c8a26d903d037c0ba405800217380de3fe810640281e203d8a2242c861617c902e40983c631a92a903dc0be17380de3fe810640281e20558d5a02e901632d800203d901e12c806a40c80720598a962ab8aaa410901240e82f2220810e4d98145059c0de3fe810640281e202e9016000961e27790b231a85f24094157070830a08b410702e901632d800203d901e12c80de3fe85ce01a903201c80be041815605981460ad82da0af904235681c2285822d059c15600080f64078cb604180ba40584b2173806a40c836e0da8dde379933e472846629187161d290b25be9025055c0de04bc1f23fe40f70378ffa17380be02e901632d800203d900a05582b60b582be40b8d5a05c81c240985f242c8a2208e80365a740f70378ffa04b902e5708a9603d412f0378ffa07885ce02e901600085e2185902642c878e5be40f704b80de3fe81e2173806a02f80ba405807600095c20c787760a9817240985f242c8a225a7824e1b888121f787e62aa850e13c8d6e219898e03d8b8a22d4157000806a40c8cb6059904224f8155059c0de3fe80ba4058cb6000806a40c8072059902e05c902617c90b228881f231589de5988a8e) (ReplayFast.packedGroup 6 0x4ac9f23908e463bd93be04a8839339c3461fb4ce33069759337c2ea5e7413b2aa81392a8ce4239195224ef8aa116cc35216c40ff17780fd336ca366304cd734e84311a2d6261a24cb72ce8cb5333c1022404cbf24b8d225c64cbb33f962932dce8a0454cb327b83023798df250b921e08789b24c54c9f57d88f92f5cd7e2f54c8b0ce94b1320d4f626794f12bac05e18584de0be97d22ba8e0d31fca0e02196d9162c6f20e38589031c2e60314c7b46d8ad931cc5fa0f84af306d8af1319c10a1ca95d5102c3321024c5f26b8a89316cfa64b5937a313cace2378005270ca3e2704c470bc874106cc1b236747073138705307cb5259c4c132d19651303c1aa01887fe2634ba74878ba620c4c030cf87ed23eca0608788fa38589ae515421b2b38f5250b821a00291a1226cd825f2406f01b8a0250b91be226821d2ffcb922f94beb01989f25f04bdf3bc89c12f5cb3a31596592f4c4da02c838648c4bbb01484da02c91d52e9c8ce2b34b9b305874306d9769028c0a21d04b8f4739251056d25200681592dbd1c647843ab0ea8b6d2e2cd526264b6f02785020ff4b6b34b89ea3224b5734b89ea4c74b172988d7a2bd4aff15286dd2bdc9762bd4afb27e8a3a34688f92bdc3563dd4af302b922e2b74aef36a8f99035c9ea34d921e4ef80d647847671d98e352bad21238f925e00692512b7c0ae0bb925d2b6c2e647f4ad70b397d12b4c96e1ad47bf34a8a3a4b787bd031c0c6544441f10793a1262ca16262834e61c419b017819a5a84ac730e8c952b0d54a087426b1bf833e09a4ab31c091b910dc4ca10d4aaf18d973d22dc2de22d482f015882d1b5cb2a1b5489b26988992a9ca0a5f34aa327e92e12a6c05a38e4a8b27f976d21ec2fe21e474f24e874d158c9ea158429724c82952a1c91a2db4a73346981d29bca225b04a6b0149781297c08e5c8483f018883d292c8624a7406b0158069097c03a09741db24e81d9291c9ea60c4a432859615256c08653246cb03a86c90cbc32e5bf413725681351a8c3461a849db25d984d07dc64e07d488f2ef94390c8c32222349bf0d1946526ec53a55849b707092c90e8c10e0e849ab287808e08a49975638ae1264cc3a32645a725c85a50fbc0820fb498f5fe821d258c08250c48fb2b4984a3d448cb3408c4231f48b727a9911224c86a219488b0248b4e49c487b25188791d0ca1e21f8741220c05a580487f0228a1e2d39451159d4ea159487b34b87b1215c4ea01489422c88fdd0ebc3ae523483f0698a02087482f0e084de48c482b02283ae19083fd18ec3c218e48270bf81a648c47f71fe884118fcc5e18f97351fac9ca00e8b191eac60e0bf87a916cca1616c47e749980051f4d1e600147cb48480051eac0521ea475b28087591edcb3a3609621030cd5e03047b328198191eaca06622939a31f44fb13e8c051e7c0b2134925d1e5c53630142bb0ae988916aca8e16a47933d4878f50b97d11c5c1f21c5415f0d3815d170ce8a170476f02081f21db478b07c97991e1d4aa4a845af52a85ad1b5c4e224987860f845af21885ae27186d501dc52a01d478748888351e0c1225cb476749e876105dc1ee31683c605d464b19281ee01f94e21d982311dec51a0e5476f28893ae50387670cc81cd1d8c6be06c85691d7d8fa210475b018890a606475314d96b51d3c3022808d3a606474b2848c951d1c11e64d47432d396f51cfd4aa1ad46eb0d58a6603a86e91cdca322be473300f89dd1cbca1a02198d11c8c126240471f1b08d261ef450701f93210e9c1f202283a6141471b2ea82491c5ca22587470f14e982501cc4b201c83dd1c1cd4e32946e30e98122020804904dca8e2ee813624046d702192f91b3c86254b46cb0cf8fe10aac31a0aa46c70d0924d1adcb4e47b46b32ea8b422c646af3c1850d1aac7620ac46a731e8be91a8cd7a29a8aed16cca8e16c468701c982119fd4e6321463b2ec8249189c91a12c810e292427703c8a6e09d462312d906117ac3c22ec8b19170c3b62eb804a275890116fca9607f89dd16ecaa651345b708096d116ccd8a2568af5092cb3a09245af049895602189022c0929d16aca1261545a73628b3a28485a63158ca61958c3a29898be1f498fd169ca122ce8d8a3158c95168cd0618687364c3459b2e58cfe2f9458721889564be456f1868f89158cd2e26f89b2322931263040030008f25157c0023c445530008f09151c0023c6450f0008afd13fc00243144f30009111135c00245e449f0009195124c002445448f000915d122c0024214487000916d120c00245f447f000908911ec002443447700090e911bc00243c446b00090c1119c00241f445f0009139110c00242f443f000909510ec0024614433000914510ac00241c44270009091108c002432440f00090d50fcc00243343e700090dd0f4c00244b43cf00090fd0dcc002453436f00091990dac002463436700091250cac002423431300090b50c3c00244a430b000919d0abc00246042a7))) (q (q (ReplayFast.packedGroup 6 0x244894224a917621882a503cc9f215785463fe8df624f861e06a8cd23bc8ef63838e4261782160be82fe0b281de44f8482436832e13c839e01c402b13580f2046802a0569191070c1c20ce89a9056c86245d886a07c90f60ca85520da8f7e1b9891e34c89ae120848e259975e58383222c190da58f82d60db8b96056402b04680f200a9191076c2d6319402b297886245d90f60ca848e015861624484de36e89f2334802a1208ef20ad98663f38ce2127411b0768866205842e03c919221988ba43d84860ca855e123836a015861624a84de3b78dd627c8d3200a8a9a2078c820b5812a1188119076c866205842e03c91922198bae43d832a151848e01584de1858dba24f89f21208a9a2a39572333413327a89c103cc132218917643d919244f832a194805603c836a13981da12381fa1a084820ad831e27a8d2e2a190d9076c4e62189176247855e38b85523df805621a87fe27c88423bc91be3bd8fce3798f9a390859a0e8836e1bb829a120836607685f233e40f321891761578e2e0159192297848e1ff89f224488423bc91be3bd8f563798e420e882a21bc8b7e14980f213f81b602b870a0dd845a2278c0a62f8d8a357849e12082820db40f31bc8652070833603c8fe21f7845230c868a1644133219881610b81f243d919244f865216c848e1ff81321bd84fd10bc1f2287808e47a96f623c8b0a012413338e81b6219806627c8486294832a0da892a1398bea3348a4e57f8c163ba8ef246f849e0ad82be3678f561be90da0dd842e04c8a9e35d86aa155858d10bc42e0ca84820da887205b46f743d919216c886622e81f226d969e013803a02389e22728a161238b5a20e888e2c691be2f18f9a121832a12084f20db836a24a8d2e58a45b321985b2054848e1bd80fa13f87fe38e81b627c806621988ba20e8eea46f8d9e0dd837e0a886f2149845a2d78b7a10b906a291906d10bc42e24884811bdcbae19481f226d86f60cd969e00e803227289c62c689022fe8bf61fb4e3b02b80ca415483b20e8e33207855e3b74e27018922a1d7470b244805a55f45970e3870a1654da70ba8a3e263401701583e2390952224682fe36d80165f4402f00b8da63be8de620d88d605349a75c189a65a84e23126800d1c2c58e1c281c52d4c65e2d48b8d387c09249d4d5b24b8d3a3524c031bd8c01339c6f63394b8f0e38d59026ca1e02692f9008c05e13782fa2ba80160088b8e4974be30be894202c8e1e2f8494713a83062514adb2b6884100ac06600a4e1f4e3888137bc9222428efd24fc92a2448efd01ac30624f84de01992123bc806a3dc8efe0078db12b6cef23838ad90eed29a0ee470f3a281261c3493324689323bf4c5b015837e6234a03455886208e49ff0bf8c5915bc842490856d251c9fe016894634b8b222348a012b3ca1602281f25374a6f07c834e61a8a6d056c0561398be63e98f9a4de91ca0564a0324594f22f988ce62848e30bf805613989162ca8a0231688d323488e252e801e47747f7017892e2ca8a021fd4acb1878561266caca2668acd326c9ee3264d4b28d830227b8d4926cc9b23d74c4f18482fa06a805613a894627b8d3a47597d232c80b63858dee3bf474f0c0874e0878e0e3bc8832233881d0a5c29620c881e2e98db10a5cef246f8f5637982963138efd386c90e2498f05384c93a0c0947134fc94213880662ca87fe2798d3a2108ef246f8f563798c4e01a8f05326cd2228e82fe3804c533148d3e3264e0b27b8a3a2d98fd64c5432707f832516ac20216a47bb34387b9380c0523d74dff2579509372c3025f44cfb4c98b7126bc4e22c9861634c89f224380663348ef246f8ef63f38f9a390932648f83e20df8b711b9c91627a84e22c9861634c8dca01583063168df21b948db24589ea2c9861634c87fe019920e2a28ef246f89ae3d58f9a2af88da33e4def4878c4f0c18c4d1f2c7ca3834deb3778476017823d358cd625ba4b6336f847601581e5293ca4e3068b623cd4de3139861e4754d173068d163f04ddf019806210f4ddb06a861e01788f9316c9161398c5a2f94dd306a861e5f44d5328e8d51372c3060354dc727d9511370c1ce0574ba73798df246f8ba5144c97a14a97e9048c122144818d11cc47200343d73838ef236c422b08a823619881cd0e8c37e02c84ca0f583e205385f20e84dbf016806602e4dbb0c1893e3174dab4bc814d366c1aa0bf9575317c6162cb8c5d365c92a27d91d51dac92a200805601a89e659344970bf8306096443702c84350eec76a0ee849535dcaaa59b4d6712e85a1317cd363174d5b1478401355c4ae1684d5327a8d1a61e4c870858c8631081dd0c9c3263db4cd31ff8b2e2104bb72ed8cd1352cf624c547bf1b087bd351c60a4bb4d4329e9685158cd2e1584d270b897ed347c2e238297ed33ecb2a1388be533dcef220c43df0bd8a3e478412b185812a0f74cef1868c9d317ccee4e78c5d33bc9e64e7936919fcc4219f456315888f9327cd360c08c9d) (ReplayFast.packedGroup 6 0x123864e61f80322d083b6129890624491762eb857224044a71ff8532193805206a848205b8d8a0b88ce613f42f300680720bc84a61238b4208cc05a1ff83b615184823fe913e0a8893e285865a02281f202c84d208d83fa08c82b60dd819648c44a72d08b8e10dc65a3fe42f35c28ff901cc072006425f01683b6196808a07c804a0fe93fe0408b1e12695f906ecc621ac4073464855e151848e27a8df624f87fe016804601c8ffa06a81b644f816e0da8d2e2c8884223e8ef217d8e0e3d5820e3368ed20778a823bf416f19383b62d09676576816e0dd92360a841b727a861a34d8d4a08787b23bf8e0e2338cf505bc49a2d083b6193987e57682a212984f22ec825d01cc04601687fe151893e27a83b602281f2012810201c836a2c888420528ef23bf8f56251816e44f89b613f4073022865a01189ea0ed8b425c296325b283fa44f849a0a8837634d80b226c9231011c2fe0bc83063fe84fe44f808a26d401b13590f60ca801a01c81b62c78c560118a1a49c803a00d808e2c6961e23d917606e84363fe41bb0068072155804706d81560118ffa06a863a151848e120857a13c893e27d8bd60b28686173878e37941b70ca8b1e31581b6286927200e80362c6961e23d81ba15582fe27b81aa45d891a286961e29e8aba31585460da8c4e44f865651e8c120d98cea17b879226645572088c6e2f382db1548f7a2cc41bb2868b1e0b641b72c781560118ffa0bf89ee06a8546123893e1ff80c244f84ca01a8e0d030cc561958d822268ca63058c2e271849e0308a3a5e2836d055c48e2ca8369011c046055848d01cc07243d414712e87d22174073006807206d832a2868b4649c80365878c5600e8b1a23d917606e814610dc36a139891e10d8a1a2d1927200d961e315803a2c688f645d8a7a2e4804e208855e15e8ede042881a49a414706e8a1a2d1927200d961e315803a2c688f645d8b9227b836a27f8cea3488d3a3048c961958c2e05142db49c808e3fe41b706d83290afc65653341b701c801a0b6886245d81b60af84360158546123836a15e893e1ff89f61d784e604291be16444370b285790afc86245d886a24682fe27b8056154848e0da8f7e1ff875e13988e246f88d23488de64af84362dc41b70b6886245d807200685560af858d00bc1b602b802d163cc56151848e3fe836a120857a24f81f2139963a042836e0018b9637c8faa5468be644f8cf25318c2e12742bf15582be00644fb23588350afc2b615e82be13e455701c801a155858d164cde6001458f143848e3fe836a34f87fe27981f228884e657f913e5a784fd155c01a0ad82f213ecffa5ef84fd0b6c07200682da155857a0b2848e27d84f915ecc5612097a2436455727b82fe13ec86622e8056157854612384860da8ede24f80b6139881e52e42db219805622e855e151848e3fe836a3b7893e1ff81f22888716207846216e8aaa20d84820db90da3bc89e60b68f5605a44cb06a861227b8dc9101c2fa0b2845e16f83f101cc01a01c84fa5ed803a0928b9200d8a1a5878a7a25a88aa229804e2548152208886245d863a2ce8c560ca855e13c8ffa1328ede043881a155848235f85a62f5897e325913218c857e14f857a0d984560e784064f445570bf891a1f944fb0068072218917618e832a15184f2123805624f84b204387fe0558ffa27d88422a691be1738de62f5862612041571ff854624f8b3a31581f228886621c595e632887062f58ab633a8c1612081562798c4613f44632848a8e58740472eb824a00e804628886621c587b608c83c22f58aaa51243c3288986a08a40732198bae092839a2ce930222e82a618e832a157854613c848e0d980563b7893e1ff881e20d8ef6390807217885ee44f83231ed8ff9006c01a13542a72198816066401b00682a646443172ec84f90a9c46243d886245d8b1e2c98b2e0ca836a123805629789523fe89fa18783c21208a0e5b7832225a803637488a6383942e4848ec2132925e02b84fe0c59842436913e14982a60db4527318963d132c49a12c8c062ec84f10f0c9fa0bf891a3748e0e3859212487862606184f20db83c22ec9439118d0f60e8c8162198b262cb83370da819a123401b00684d50a9cd0656842831878a0600540f31399705006c01a464402b55c9411006c01a0ca402321d88862fa401b00a80f243d801a3fe848e27e80220a0917612088620a6419b2eb89522cf8a4a1fa8845006c0563fe848e44f861e06a89fa0a08482066836a0a6886245d891e0c88de2007801a0a943230a6831f0b882ca13f831643642a70a6886245d891e13980565a883e202b8e4613f8faa5a5859a0db429b28388662058a8e25388462128b0600d89dd066ca0e2548fca36287f220594b660284fe0a880ae0df84ca066428327e81aa187854601589320bf8afa23e8dd2158849e3408e0e0da836e38f89522cf92163168b7a0a840f300a80f243d415b25088222ae82fe34b8a2e0838c763508ed103ccdde03c411b)) (q (ReplayFast.packedGroup 6 0x1c836905ac06628f91c104ac01a03097b262c8dde19589e61ff882201c855e0da8ffa43d8df606a81562108ef23838f5604a820e08781d217b8366077816a5be412b27987fe00680c25ec98b2377807220890f6055884246f8f9a3bc8f563ba8ffa06a85523eb836a1518c6e15682b6051832607f836e342812a3cc8abe30a8a7a29f95be3bf84f212d8cbd04ac0720da801a5ec81460c9836e3428ffa0ba84fe62c90f6151865628d8a3a3bf849e1888d6e13c850a30040c3030812a01c836a464913e3fe8b22186806232741b70e3851a0fb40c3006807e07c878204a80c227980720da919244f84f22c88d2e06d90f60ed865a012840a04984fe45d938a0f741b70198c5d065ca8245d412b065864e00680820ed852e0ff8b062c7874604a80c227987fe01c836a4648ffa4368062158884217d8ef20d98f5608085c605ac77205a836d065c12a37780c201c836a4648ffa43d8b222b2412b030801a01f81f20d2865226d8782141812a0ed852e07d804a4ff83fe04985822c791761fb8cea01c836a46484fe13c82a228f84aa2e794da630412b006807e26d80c227980720da919243d84fe34b80663348a3e3bb40c3030812a05ed13e0c08ff904ac0c2006812a0208746051cffa04cc2d2436412b0308dde2798072006855e0da91923fe90f637d8b2234b861e06a82d233490da3bc83263838fce321836d030c072030801a01f81f21e0855e0da919213c913e3b78b2234b84be0bd82de13f90da102811e196804a43d839a01988da2078129030c01a01f81f20ad865226d823627180c213f82c643640c3047841a0aa407301c801a3a2855e1238ede1cb808605482a620691922618ffa21889ea1fc88aa06a91764a384f2030913e34d830229c849e5f1861a0db8ba22178a7e3d287b2239805e040811243d993643640c301c848e0548ffa06a82a6006808626188aa1fc872e46489ea51f80d20ad8a72127407301c811603090f5045cb3a0068536197962d030c0c244f87fe27980722ce80e63fe83021578ede0068e8a01984ca3838e163bc921e20c881e233885a217899a121836e34a810f4e9849d039cc56006807e07c8a2219895e60f0840a3288cea0ad8b9a13f40c301c801a3a28b3a0458bae21997f20ad97b227987fe3fe81aa03040731ff801a464854601c90f60ed8962193865a44f8ffa0c081aa01881b501cc9e60068e8a2cb80663348eea3bc8ef63838e4201c913e1858c5e13282b60b78ffa436807e047992e063839a3884073383806627987fe0068e8a14e80723fe81aa1878dd233782b613f924e5e480e61218fea0a84073006807e07c865226d89ba14184fe12781963068131006c01a135402b4d28299006c32a006807200a40fb01183b62d28c562c6863a06e8bae0a1917604380f901cc0460ed8b4a3158b1a2e48e1e197848e3fe87fe27d807244f81461208bd6596836a33a8d6a13a849e05b82a22d98be105bc65e2848b8a2f583b62d28c562c6838e0fe840200d84ee1188bc9051c0463fe82fa387848e016854624f855e3b781460da84ea34e8295051c0463fe82fa387848e016854624f83b62d28c562c68b5206e8bae0a8836e45d80b21348d122e9925d01cc0463fe81aa387848e01687fe151893e2d28c5619783b657697860a8848202c82fe05b836a1368c9a1278c2e35b8ca9011c3b62d28c562c6808a07c879a0a7402b0ca801a00a8b4e0249272283807212080a22d3809249c83b62728b1a273804a23f91760118ffa040891a051416701483fa0fd85ce12687ca08741470bf8052464836a44f84ea34c861a32c8005011c3b62d3809249c89ca2c689ce01288fe45d810228389e202881ba17a804603e411b0e39409011c05206a919212084f244f836e0118d6503ec2660a1825a1108306246814501cc01a0ed802a2d3809249c89ca2c689ce01288fe28389e2028864e576987e5178aae3fe81aa464854612082a20da836624c804617d8bb900ac02a08c8072123919244f88560da407308c802a01c848e03e9192120811a27d87fe01482a20da80b21368b2221091be3798f9a220814e0ad82ca04090da0cb81fe5a684f232e836d03ec01a19382060ed95da07d85161bc8b1e2c1803603e816610e40fb1bc85160e3864e05e8346071858a4bd8c3235e87e21a2844a1118b8203e417b1bc85160e3864e1f787ee35e8c32165868a112844622c8b85059c05204687fe27d884246f8f9a3798ef238381aa0ab817a08785f605993fa54c847a545840d05ec2b60b287de1fb840e1df877633a817a58a847908cc02a01c801a0bc848e006825e1ff91921208ffa44f82320da89f22b384ea2c782b60ce95fe13f425f006838e1ff919215184823fe89f224f8a16196808a07c8f6a09742f31208c8e3fe402b01c881200682f2129848e00a913e27d81aa46485460a8861a24f8a6900acb420f28b8e173841627d87fe01481aa1568552120913e38a82fa0e2951202b80b613f802a12144a7) (ReplayFast.packedGroup 6 0x44f80821d1802a436848e0b387fe2a9412b00380e6045c01a3fe8a4243d411300380e604489fa06a801a25790f6020852e193812a4ed93964ff848e45d80aa0dd87fe38941130448019003c1fe045805e06a800e01c801a464913e1cb857a184848e0b387fe27d956a5f441ff003801a464872e045805e06a801a039895e00391921238c5628498061ff89f60af8a322108c162f7417332b8fe5045c072083800f01d801a00380e6045817212380860a68a0e218886a22b9176071c61e27e805e15490da44f8f7e1388d320b38dd22a88e0e38583e23e793be0df8cfa4694173045801a039895e003861e0d5848e021829a283898205a88625b78b162568d6252988aa2c18b0a2bd803e4938cea12687d61f385c601d82a2127836e0d98c1a2d98c421a9411700680e6003861e27e805e01d87fe2108ef21548fce3df93261278116219889245d8b1626b913d045c00e27e805e1ff884246f8f9a00680e625780762a381264d3890213c8b922ef84b62f98cfe0db400f3fe801a05c81c604580e600681f237e862e1738782285807644f848e00384e21498586391836e45d8faa54641c7021807e08f417304580e601d801a1ff806627c88423bd8e423fe807e07c8dfa1e085ce18b800f44f836613c84e2003411700680e6044cffa01f81f21948df9039c07212040770da811201d807207181fe0398476045822d039c07201d811207180e606381aa00687fe27d80622108ef2383817208683b6045874625884320f985ce0b3821d086c1aa0f38c562f58a1218c85be086417306a801a00d80820f38bd618c8172086c5ce02f8fb210841c711b811610e41130da807212081fe123807201d818e27e81aa00681121ff80622108eea3bc8e0e07183b60208b4214d89620fd85ce0dd821e36782b659a41c701d90f5063c01a0718ffa06390f5071c08201f843d063c65a063407701c801a086807606d81c607f848d01dc072039807608681de01781aa1ff89f6210913e4648ef215e8e0e2b5421b01c821a120848e07f8369086c07618789fa01781aa039801a01c81121ff8cd20da913e1208ef22a98ada3f382b60b384fe33890da1278a9635c92fd01dc07201d820f00684823fe8a6e464407701d80e601c812107fc01a31f8299048c01a044836a44f84823fe86160d38a1626281f2054812208d836e12384f218b8d0601989f212b83660e7867d077c5ce18484321178bd603d41975c197d2126819501dc076077801a021803601380e601c836a44f8482123919218487fe27d8ada35f846228484fe501886501dc1de18789fa006808600c804e0398072044836a44f848212387fe2b684fe01d82a20df84c65c141df006807e3fe41c70c2872e09041b710e872e06241970ad924d063c1f237e846e02582ad044c95e3a282ad039c072030c01a0da8482028ce8a5f88866026cbae2a3872101cc09a2c780a2071807217380c2006855e123913e3b7872e52a8086292929e213881a035919245d88aa43d992a1d184f243684be2e7932e0448a823c7409b06389ee07180a201c809a19780e618a801a020874619685ce030848e05e90da0d994aa2d381d62928196086418f01c8436026c0c200681b602690f5003c39e003409b07180a20398072173913e464809a3fe805e327409b07180a244f84e200680c2123808652a807217381f218b809a1e0836621884f245d86220e78aed028c1c601c865619380a243d80d72c99191028c0d600680a202194aa01c86521938656071919243d8d2e37682b6051811e07f94a606389c61f182b1035c0721948ff9028c0c21234073030801a06d807203081c603581de2c780a2006855e123913e4648ede52a8086292929e21392721868b26206917622a89ce43d992a0ed874658b84f201290da1268b9e0408a823c7932d077c01a077872e62c815611d41df006848e464812a2c990f5035c0c200680d606dc72e12340d707181de03980a208180c2006848e44f817a46494aa021861a37690f60ed87462d383aa06d90da29284f241791764cb80d63b341f731882020f19339077c0a208181c6030801a123872e52a808604a919243d8d2e37682b605182ea04784fe202992d039cd2e33540a303981c6030801a123913e3fe872e02181f2028868210291921e090f60c684fe13c861613890da28f88b5039c0c2039416b148947609140e7006848e0398ff904ac52e2d3962d039c34a1a040c3071812a03089e61ff855e44f8ede03985ce19786623778ffa06a874d039c1c604a913e34e855e3b780c231589e61ff882201c801a05a8b1e05580e643d8ffa0ed8082526874658b81aa0188b1a0a8849a140874e2e485e6382836612782020ec96fa15396ce31487a105ac1c604a913e34e80c227987fe006816a3fe81aa0188e12210861217991be43d83663e680822d2949a08093424c0905e2ff416b030812a07789e61ff801a01f8716011840a29e90f605a84fd077c01a0ad817a01f81f20f041c7)))) (q (q (q (ReplayFast.packedGroup 6 0x27c8071032c9f638c8831028c02244f885a45d886a205819a123832a21691762eb84d60498e8a028890227490f621691761c381aa070816a3fe885a45d81aa04981be2eb880227d80ca36795123ba82b6508803a2c68b1e210886e2488dae3088439032c85a45d8e8a04980aa032936e13f40230038492008885a45d886a205913e0da80ce1238b4e02492a25d088f25e640cf135885a45d82420ca82364648c2224d80b60ed81be2008b2227c88422938eea12780ce3cc82a228d8a52145870212084fe2a38d7a0d186a226f87ee27289ce23b88f25e683ea2c6423724d80b621691760ed84d63158e1e0118b4a1238ffa2238b1a5e189f60db8bc61208d0a08d84f1090c4d606f8802216917621a881604980821cf98b24ed979a16d848e464848207c83662c88c2227c8a3634b8ffa1768fc108dca360bf84c238042332d3809205cd2a23d1817104ec85a45d886a387810e10e4023003849204e885a45d886a00880b6135881620081be070836a43d855e10b8d9e24d8ede1238eea2078b2a20d417b0f19735008c13a216917621a84d6205880206f81c20da90f644f855e0ca842e5ec8ede1239192035881e2498c22008922a20d413b003849204e80b60708216135836a43d8ffa123880206f893605484e648c80d605e82ca3158a1a120821b16f90d9085c0b61fe836a43d8ffa2ca815104ec00e124885a45d813a07f420f216917608f85ae095413b2169176070813a13588020da90f63fe832a12089262ca860627d8a8e25797064d384b613c413b0038492216917604e81ff0ca816f16b848d04ec85a45d81c200384d606f88020728922279836a43d913e3fe832a1fd8b2a1818eea3bc8ef65c18fea367816e3838e4212d82a202a84fe08583da13c833e09a81d20e6813a2f1929a09441fb19a8c1d077c5522cd41c707b9735070c38243d41b30f193f106acbae32d418f06980520bf8bd105ec17a014805610f417b43d83822098ff905cc8ee2c6416f03281b1033c3860338d9d03cc38203c416b182860609f415306983821398151055cb22123415318196a1051c3820158db5050c0820ed8141048c38204841430fe877a0ff412b0c085fe20f41231388c71046cb220188a0a15b41170168062095410f024894e4a840e7125811603982fa04341170b582ca096410f2248bae0bf82ca11780c60fc40e72248bae0998426031d572557400f00384d5030c68e172409b24e8077245892e45d886216b823900aca463d391e1006c1262a3809a24083122c4807e3e8400f003890600680c2123872e02185ae464886600a90f60318b1e01d80d6213960e27a836a1fc88aa3fe928e06a805e13c80e644f817a13284ae38185a2291810e0db40e700a90f600680c2123872e464800e24185ae21980c62c7960e3fe861e01781aa021884e1fc80d60da807627a979203484fe1278c1a369402b003801a030848e16b917623188c221980861cb89060ed874600a86b621f8b4e436848222988a222a8146245992a0da84f214d81ba258811a1d483f60db85ce19382a233a8d9215d857e1d5913e128817233240c700680c212385ae45d8892219872e46480860038906039891612080c62608a0e2c188a222a85be0458ffa017861e07183562bd8b1605a924e33a849e0a8849a2d9837e4ae91a5045c0c2123800e00685ae45d891612080c62c18a0e16f90da219898222a88c6230872e464890607c834e07e868258e81c2493913e173862e0db84fe126836631082c252b40e700680c212385ae22488661cb919202185523c8800e24181420da894a054898627a8ffa1fc88aa06a805e187928e35484f212780d25f1913e05e8d560db40c31438546003890600688221ff8dee38688121208076030836a44f809a219917622f811213f80e643d818e0ed89f601889621738c79039c01a2088812151800e37b84821438e1a0da8906026886604484fe45d88be030913e01d87fe01980e608389f60778c79039c066006882220485460038dee120850e386836a241809a219811213f917622f80c244f80761ff89f21858c7a039411303a89da09e8bf25df40e7003850e386854637b80c201d801a3fe807e04840730198cd1003c07201d800d031c01a021828901dc48201d8b1e00691920838c561cb857a28481aa12389f601880c643d81fe020865e2e2913e54d962e596836e0b383661268cea1ce85e64c340c701d820e00691921cb848e27d8482284857a315895e2c78b2a05580c235f81de44f8c960b38c1630b8c0e1278a322958f760d084fd01dc01a120895e2c7807643d81160ed80821d1802a06a89fa436848e1ff80622c8836a0308536258811a44f83f617382a20b38376031951213f80aa1b140770068b262cb83a20da8c7e123400f04a80e6044800e01d801a46490f6315872e1978a122d2816e0ed848e328962e2c682a21ff89f60188c2e1268b921278b664af41ff006919262c90f5044c12a06a80e6044800e00690f6) (ReplayFast.packedGroup 6 0x13884d61c580ae011848e0488d3e39184823ea8a92038d51a0db40cb0f28382008800244f85fa138850e37384d606f801a0ca8172035919204896a23088e36032927a0de80e105cc01a1438f060f2802207c807e1e084f22e788ba219855a0e0800244f85fa1388a2202b864a011848e0d98122243839e1c98e4211c8ef613e41532cb8be901bc2fe01b409f0278785052c9f2334413b2c98d4504dc9ea29d410b27b8cdd03cca2632240c310b823902bc08e5ed403b25b975e07c833260b868209c854219e82520308455000c1f2135801a00080d600b850e12191923c18c2200e832a139891e0f88e463ea93be1668b6a0db86ee120403b0068486135980e61184f212084b64918d4500bc55a17385d618283d231a8179000c7a615684d606f801a5ec8a2219b817e05d8b1e2d1850e000832a0d9848e3c18e1a3ac84e617589a603c802e0f880b226889e638d8566120927a15294c615a86de3308c39008d0f615681ca13581be070801a00884e614384863fe8f0618180ae13f803a0359192054813627e80aa02c84822ba82a2299925a44f40af02b82e254e403b315801a1438f0624786060008eb23b9848615184e613584fe04e8b1e2ca80462068a1a5ed80da00e80362c6961e2e48a7a052913e0be8c4e1f984820428219052ca1a13f801a121855a135863e0d9814a05c818e1208d8652d41731e984fe006848606f82a21bf814e13d8481053c9ee0bf898e1eb8ac228e8afd052cc163098c9635b849d04ecc56006850e3c1891e181848613984d605481360f880aa02c848239082a22848a6616f937a49690da10186d904dc9ee00540c715685fa18185d60318259043ca1a2d186ce21488ea00d961d008c55a07284d606f801a04380d605a850e0ca84864648ffa3738f0630889fa00880ca2d5913e1208b161278a56345402327e801a121832a06f84fe03a8022123896e02197ba436812e44f812234c82ce2a8412f00684861b286ea1278d521204023006890e38980225c1410f13581be006850e0ca84863fe8dce3c1872e1818046123890e27d875e38997063bc80aa1338e0e0388196337897612040db22788aa4a140cb1d98121031c28e02ec2020f1863d02dc9ee36940a317e860a10c40472ca848d008c4ce038401b0038492216917621a8816028842e12380a207c885a45d801a0ed808a0128126008805a0ca40232169176028801a02281f20ed804a049810201183a61358802008850e13c91920ca8ee612e89f202d892a207964e053401b033885a45d81c202e80a213581be200802214390f60da8ee617e8bae207801a0ca80b624a876a20b84820b580c6436401b21691760da8bae07c82061358022049807e3a2804a2ed878200689020e6836e13c848229e8d1212b892228d89e603640bb02881f2216917602e83b602280460d8804a040812613580220ca919243689f22c882d605240bb033885a07084d6200802214390f63b985fa20786d5028c85a45d886a20580ba0ed80a2032823208f40cb02880ca216917621a88160cd40cb02880ca014812d032c02217f80a202e84d606f8d5a032810e02d82fa13a893647589fa04e848d043c85a45d886a079810e11f40cb00884d6356885a45d886a2058126020873e1d185b65e6818a07a821207489d625782ce1ca934e240820a0788bbe50b84be0898ec21ee40a302e8ffa21691760ed84d606f802217f806205c80a202d82fa36584ba13c836a18e813606e80c9028c17221691760da80a20ca417313589f6018802217f81be2168802249850e3b9881e20c8ef2383821e0be82ce039c32a64e90d902ecffa039885a45d81c213581be200886a205802217f80ba05c80b60be8052367951238189fa27b820a07481aa118822e066830906ac85a45d886a205818a06682ad02ec1c213581be200802205c80b60be805224d80b905cc0e604bc85a07f9175039c1c213581be20080221e98dde04b80b624a8216039882e10f85fe371412f377812e3fe885a45d81720ca8e620da41730ca802217f84d606f885a45d8126120836a2488d4a3a28bb6344836d04bcffa0ca800e135885a45d812e1208a8e249880200887a6049895e24081722c08b0e28485aa19d8ca63288d6a30e412f008812e17e90f505cd192308811904bcdde13581be0088d5a3fe40bb13a9231008c85a45d812e21a8022013881602e83b6123816f2d3817104bc022016832a008806202e885a45d804e049812e5e640bb06a80ba216917621a88160088056014847610b843d02ec1aa216917621a8816008816e02e81e6017842e083416f06a885a05b917506ac022033c06643d40731778b69008c00e124802221a88162169176066848e008807244f885a45d80a22eb8b420ed824a22384d65c282920ca8ffa032c92a20089f6464836e1208c223408a3636640a30498082170407300880a244f84d6200885a45d81c206f80b63678eea21a8816066848e43d892a21684d620080ca0c89192)) (q (ReplayFast.packedGroup 6 0x3f8431015c07a175830d013cb7e0c5403b13480b254e402312e84f1006c6360eb400b05a81020f34003013800a0008022205886622e810e01c8019008c04e002800201580220198039008c72e2038021015c056156876e00240570138002021805e00e8002027804f0028862015829e00080ce000804e00297b61234057000804e00297b612380623fe400b030800a000801a0168056038401b0068489030c0c2035800201590f5030c0c2000887e03580df016848d035c00a0ca40c3002801e00040730168071014d88607b8b060eb401f3fe80520ca400b007801a002800200e805e019881621980c2021403b00680dd007c86245d810a00280020138bce15684d64648c2230d839243d81f2035860a019878212384f225b8a1e5d791ea12d8b9e58388aa229801e2c28b0612085be58f834e5c9815e3dd81920738d8e1508712115803a33282721a58411042c00a0398001040c16a183843d039cffa01790f5002c00a000804e21981261e2809f021806221988ba0278071021c01a098400b218917604080e6000804e135848e46481f227c890e0558c221e084f22e7800a44f860234c9372419400b1518f8207c83b6000800a004804e156801a323852e199808612093fe0d98d2e0e585de26584163548b71040cffa0398002018848d039c87e3fe88620ed8b4e135888a2728b1a2e4800201389ce01281024d2993a45d8822143919243684823b98a820b48d2e245881a4988999026c3ce180810501dca3e04282ea2db40371af82ee4a48add00cd79633240271c08d6e331401f2458075000c01e00090f5007c02600788ba0a788ba219801e00c84d64648c2221f81f2123815624387fe27c875e3bc91be3f38f9a166836e318963a120813634b8b6a44f8ae217381f60d9401f0098ffa00d801e026890e0698b4a22e88660ed80322f3850e135913e3b987fe27d85fe315874e2c6848228485be43682ce0878e0e50b92123bc8ec236c871e0ca849e020897635a8a622b989d62a487822f2409b007808f387848d00dcffa0078032023855a19a83b62d2988600d81ae05084d60ca83661ff89f631585da5e1848201b82fe37983d620f408f156866a0ed8b4a6218092123401f3fe808e007890e135919244f8c221ff8119023cffa069801e22e8866156850e13591923ce8c2218381ca026808e0ca401f1238ffa2228a0e00781a600c84d6464913e120860e34c89160c08cb21ec88de2a08006039401f15683b62d38092621863617387a606988ba219803215184d646483663ab8c2227e934a51481ca12089ce245804a040808e0ca82fe0598d1e4758bba0dd801e053408f14b808d01dcd2e5258b6901cc01a28040331268002156803243d804621891760ed808a01d84d64648c2221f81f212387fe2c889f21d78ef23f3811e0ca84ea44f8c8e01c411f1268076464887e1238b2207c8c2202283b615686e213c84be44f984601cc08612080720d94033126800215690f63fe81a600c804621891760ed850e13591923ce8c2218381ca023832a13084f2026848e0248b4e4d2945212089ca21e8b1a29f8bc20db409b27e801a1ff8b221d78eea3bc8f323838f563f38d260569326296408f18381a600090f664e90da023848e2d3934a51b84820ad809a34b8a821ec408f436860e27e8c2206987fe2438b22046884244f8ef204b8e0e0ae84fd00ccffa069800243d855a2d2804621891760ed8c5600c8b1a023832a13084ea13c913e2f0866a5e18c4a0db84820d982fe29f8d0a1768759023c046218917613589f624387fe1438ee60ed8b4a126808205083f6173866a0e5913e12f874e13c8dfe120403315684d606f83b600080e221891761268b4a3878c5608f8b1a047808e079866a5e1891e13083fe06281e200c89ee0bf8bc2176821e0898e163428a7e509411f0ed8b4a3158b1a31b849a020993a05083f607a85ce191866a0e5821206781d612f82ce078950a2f0890625d822606d8d0e29f89ee46840e300680de219823a0ed8092205816d032c5fe1838431023c1e613a819d00cc3b6024803600c81e608484c21368636078824e0ee8b0e5cd408719983fe2c1973501dcb4a0ed867261d404721988ba009c01a1ab400300680021fc801e1438eda3c188ba21980263fe807646480461238806287808e214884a2c281f2241896625b804a120832a040813a1398da901dc0263fe80021fc8a2a03240470118001009c01a1438f0622e88663b6800200780261fc838218180ca208880626780e2035919201d832a139891e0a081460c7848101dc822006850e3c188ba219896e021884e2128b0a28389ce120804a01d811e04c8561038cb464a18a1a629890625b84820ca82fe56040cb000848e011c7fe1354023006886608e89564a140030f28382006802207c8002135850e151913e3c18f8213880ca2478046035919204886e626b8e46120848e3ea85260384047006850e3c180ca24788ba21983ca0e08022000913e) (ReplayFast.packedGroup 6 0x5c006135886245d800200580ae0a781c20088026007836a12387fe36f802e0ca848213780f22bc84fd007c026001801602b881215680920078481009c02e2188006005829e009917615684d600a8dbe24289e61ff800206f81c21c58a7a0da863a0088392151832a01a84de0c18f562bc953a1ef803a266964621784fe02a849e0a88cea28c836e2dd8712115859e331402f2188006005829e43d402b001801602b848d009caba218855a00180161c58a2207c800201f836a2ce897a009822a0c68ab635393a630e9681009c97a01f871621880ea0cc97ba0608ab60108719008c00200180160da87b644f4017156801600181ca0088392024802a1e98026120863a2ce8c562188d7e28489722f585be325867604f8c3a08083c606c804a2dd8a6261980a6586835a036853e1c48fb61a6845611387122fb8ac5009cffa135802627d801600a80060248b3a31580321208c1635f8749005cffa218917600584d600b8006008809218e8035005c02e0018022218809218e81c231b84d645d8002005402f2189176009890a13589e6024897a00a800618e8b3a0088ffa43d84f20c0812a12b87be385849e48793a6217836d00ac006024802a44f85a6120402b3fe8006008802e00a8862024863a135917600dc32a43d84f212c862601b8de500bc4d6000886245d800631b8022070809218e802a005cffa0ca90f60b684f227b84b2005402b024802a00880065fd8dea02484d606f80261ff8ffa44f80d25e4849e13f8c2602d402700197f612340230018c6e15684d606f886245d80020f28092002801200887fe0458ffa077832a27d875e0be8da1008c08e00140130ed81ba38788122d28c56218897a64e853600f81420208ab60fd83962df943e1d48c921cc400b15680063158b4a0ed809218e913e36081fa19a853226483962dd98be1c0889622784521f886920094007156800600280520088b420ed80120218071008c00a173800607c855a026802e0f385de02f8c6a0f181c5004c006156800a0148b425c283b6021805d002c0062189176135800a46480922978012070802212387fe27c8dbe0ca90f624484de2cb9705008c862297881215684d63089176007848e1ff90f61208b2e019890a2a2401f01f81f200840130018092297855a464800a004801e0378329007c862297855a0ed8b4202181ba004801e45d832a120848e0d9836e2448972341804e00d81da13f96ae436401f1358c22218917627a85460ca83660db89320c188ca4c48185004c3b606e8b420228a5e20481f2218897a025993a14d803e0fd8ab60e58b7e14487960888bd9002c0064648092297800a004801e5c28b61007c19e0168465004c012297855a1358c2200780ce123401f2188a5e2049176135970a0ed993a00f977206781ba0fc845e11a89f224283720b18d021d0400b21880060248a5e135919230881be45d801e002806244f832a120848e43d891228589720d48d8a1ff87360544063218855a070839213581be45d89ea151913e0ca848e43d89321ff8b2e1c2970635480aa02c849a1278ab20a8401f13581be002801e00a40230448dc1007ca5e44f848e43d80d21ff8b2e354849d002d70a44f400700280220028006024855a30d91920188ffa120897213589fa30881be2189176007832a0be988a3838e06484927a1e782a22df80760708ac21d8869e1b084fe1278a6647640770be8b420ed920a01381ba13c85a20db40633fe80921359192308800a00189fa00c403f25e8b420ed808214d83f60e58b7e03b841e144403313581be1208c7e204848e04480621ff84fe0b986be0688ac2295838612782a203b96b1002c55a00c809e00240333fe9192001809200c84d630889fa13581be44f801e0ca8482610897236284fe60282e20a883861b48ac100cc092001802b44f97e2120402317f860209f400700c802a1e9809213581be21891763fe9192151801e0ca80ca0c08c2234d89321ea8cee32c87b230f8b1e23785ea008800500cc86215680922ae8032070839245d800a00a84d600f81be3fe919203983023088d362b080761a786ba13f82a203a8b7e14a8459027c09e18385de096801a0a3409f156827e10c85da0f4801b080801900ac02a21884d645d803e0248ffa464854644f801e0ca89320bf988a3838e164848ef248781860db8baa3578c6262790f6189814a13c848e2cf85e900fc9ea27b827d00cc97a0728c362188b420ed808264e853605083f606e83962ad8b7e144943e4e8879600f87da3648b0e0d789de00c8a2d00ac09213581be21891763fe919244f89ee18380d25e4849e13f8d1a0ba80760048029024c0020da403302483b622289ce0128b4e64e8ad203a86e222888a609b81620fd83961c4845200c827500aca3a00a401b31a8019015c002015409b0288099014c5ce000855a0c2860218285de03d807a0c383b60228051021c08a190882a0fe851e0e5404f13484ba0a8804e13c407317486020f4405f))) (q (ReplayFast.packedGroup 2 0x1f08079004c01600285fe17e87a6173800615684d6000831210f8bd63878012099823e09589e603e400b00585ce001855a0068b3a0ef8016001855a031800a10f810617680ba02f401b00585ce0018862156800203d801a0a78176015401b00580061568002031831201e85da006830d) (ReplayFast.packedGroup 1 0x10a800e1248046000855a218800600585ce00285fa004829e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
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
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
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
  intro h3 h5 h9 h45 h50 h53 h57 h67 h69 h73 h81 h106 h109 h115 h117 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u66 := (R u67 (R u65 (zu 0 1 [1,2] (by decide)) 65) 67)
  have u37 := (m.pinC 36 0 (by decide))
  have u101 := (m.pinC 36 1 (by decide))
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u114 := (R u115 (R u113 (zu 48 1 [49,50] (by decide)) 113) 115)
  have u51 := (R u115 (m.sepC 50 (by decide)) 115)
  have u33 := (m.missC 0 (by decide))
  have u97 := (m.missC 1 (by decide))
  have u107 := (R (R (R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u106 106) u109 109) u121 121)
  have u43 := (R u107 (m.sepC 42 (by decide)) 107)
  have u99 := (R u115 (R u107 (R u67 (zu 34 1 [42,50,2] (by decide)) 67) 107) 115)
  have bk1 := C4Bank424224421x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk37 := C4Bank424224421x37 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u37 (@R f) m.upC
  have bk41 := C4Bank424224421x41 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u41 (@R f) m.upC
  have bk65 := C4Bank424224421x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk101 := C4Bank424224421x101 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u101 (@R f) m.upC
  have bk105 := C4Bank424224421x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have bk113 := C4Bank424224421x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28562 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1,(R (m.outerC [1,13,59] (by decide)) u66 66),bk1.1.1.1.1,bk1.1.1.1.1⟩,(zl 19 1 [17,23,27,3,51] (by decide)),(zu 33 0 [37,41,1] (by decide)),(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z300,Z300⟩,(zu 23 1 [22,19,7] (by decide)),(R (zl 38 1 [39,34,46,54,6] (by decide)) u99 99),(zu 63 0 [62,59,47] (by decide))⟩,⟨(R u107 (R u67 (zu 10 1 [2,26,42] (by decide)) 67) 107),(zu 27 0 [25,31,59] (by decide)),(zu 43 0 [47,35,11] (by decide)),(zb 11 0 (by decide))⟩,⟨(zu 15 0 [11,31,47] (by decide)),(zu 29 1 [31,21,61] (by decide)),(R u115 bk113.2.2.2.2.1 115),(zb 36 1 (by decide))⟩⟩,⟨⟨⟨(R u67 bk65.2.2.1.1 67),(R (R (R (m.outerC [1,47,49] (by decide)) u50 50) u66 66) u114 114),(R u67 bk65.2.2.1.1 67),(R u67 bk65.2.2.1.1 67)⟩,(zu 21 1 [17,5,53] (by decide)),(zl 35 0 [33,39,43,51,3] (by decide)),(zu 58 0 [59,62,26] (by decide))⟩,⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z353,Z353⟩,(zl 23 1 [22,21,19,31,55] (by decide)),(zu 39 0 [35,55,7] (by decide)),(zu 63 1 [62,61,55] (by decide))⟩,⟨(zu 12 0 [13,14,28] (by decide)),(zu 27 1 [26,19,11] (by decide)),(zu 45 0 [47,37,61] (by decide)),(zb 19 4 (by decide))⟩,⟨(zu 15 1 [13,7,47] (by decide)),(zu 30 0 [28,26,14] (by decide)),(R u115 (zu 51 1 [50,55,19] (by decide)) 115),(zb 45 4 (by decide))⟩⟩,⟨⟨⟨(R u67 Z173 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z173 67),(R u67 Z173 67)⟩,(zu 22 1 [23,6,54] (by decide)),bk37.1.2.2.2.1,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨Z401,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z401,Z401⟩,(zu 25 1 [29,17,9] (by decide)),(zu 39 1 [35,47,7] (by decide)),(zu 63 1 [59,55,31] (by decide))⟩,⟨(zu 14 0 [10,6,46] (by decide)),(zl 28 0 [29,30,24,20,12] (by decide)),(zu 46 0 [47,38,14] (by decide)),(zb 25 3 (by decide))⟩,⟨(zu 17 0 [19,25,1] (by decide)),(zu 30 1 [28,26,22] (by decide)),(zu 53 1 [61,37,21] (by decide)),(zb 53 2 (by decide))⟩⟩,⟨⟨⟨Z263,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z263,Z263⟩,(zu 23 0 [22,7,55] (by decide)),bk37.2.2.2.1,(m.sepC 61 (by decide))⟩,⟨(zu 9 1 [11,13,25] (by decide)),(zl 26 1 [27,24,18,10,58] (by decide)),(zl 41 0 [43,45,33,57,9] (by decide)),(zb 3 2 (by decide))⟩,⟨(zu 15 0 [14,13,31] (by decide)),(zu 29 0 [31,25,61] (by decide)),(zl 47 0 [46,45,43,39,15] (by decide)),(zb 31 2 (by decide))⟩,⟨(R u115 (R u67 (zu 18 1 [22,2,50] (by decide)) 67) 115),(zu 31 1 [30,29,15] (by decide)),(R u115 (zu 54 1 [50,62,22] (by decide)) 115),(zb 59 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1,(R (m.outerC [1,14,62] (by decide)) u66 66),bk1.1.1.2.2.1,bk1.1.1.2.2.1⟩,(R (R (R (zl 20 1 [22,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(R (R (R (R (zl 33 1 [32,35,41,49,1] (by decide)) u66 66) u97 97) u106 106) u114 114),(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨⟨Z320,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z320,Z320⟩,(zu 23 1 [22,7,55] (by decide)),(zu 39 0 [38,35,7] (by decide)),(zu 63 0 [62,47,31] (by decide))⟩,⟨(zl 11 0 [10,9,15,27,43] (by decide)),(zu 27 0 [31,19,11] (by decide)),(R u107 (zu 43 1 [42,47,59] (by decide)) 107),(zb 11 4 (by decide))⟩,⟨(zu 15 1 [14,13,31] (by decide)),(zu 29 1 [21,13,61] (by decide)),(R u115 bk113.2.1.2.1 115),(zb 37 2 (by decide))⟩⟩,⟨⟨⟨Z152,(R (R (R (m.outerC [1,49,62] (by decide)) u50 50) u66 66) u114 114),Z152,Z152⟩,(zl 21 1 [20,23,29,5,53] (by decide)),(R (zl 35 1 [34,33,43,51,3] (by decide)) u99 99),(R u107 (zu 58 1 [59,62,42] (by decide)) 107)⟩,⟨⟨Z377,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z377,Z377⟩,(R (R (R (zl 24 1 [25,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zu 39 1 [38,35,55] (by decide)),(zu 63 1 [62,59,47] (by decide))⟩,⟨(R (R (R (zl 12 1 [14,8,4,28,44] (by decide)) u69 69) u73 73) u109 109),(zu 27 1 [25,31,11] (by decide)),(zu 45 0 [41,37,13] (by decide)),(zb 21 2 (by decide))⟩,⟨(zu 15 1 [11,31,47] (by decide)),(zu 30 0 [26,14,62] (by decide)),(zu 51 1 [55,59,19] (by decide)),(zb 47 2 (by decide))⟩⟩,⟨⟨⟨(R u67 Z177 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,14] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z177 67),(R u67 Z177 67)⟩,(zl 22 1 [23,18,30,6,54] (by decide)),bk101.1.1.2.2.2,(zu 59 1 [63,43,27] (by decide))⟩,⟨⟨Z405,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [49,59] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z405,Z405⟩,(zl 25 1 [24,27,29,9,57] (by decide)),(zl 39 1 [37,35,47,55,7] (by decide)),(zl 63 1 [62,61,59,47,31] (by decide))⟩,⟨(zl 14 0 [15,10,6,30,46] (by decide)),(zu 28 1 [30,20,60] (by decide)),(R u107 (zu 46 1 [47,42,62] (by decide)) 107),(zb 26 1 (by decide))⟩,⟨(R (R (R (zl 17 1 [16,19,25,1,49] (by decide)) u66 66) u81 81) u114 114),(zu 30 1 [26,22,62] (by decide)),(m.sepC 54 (by decide)),(zb 55 0 (by decide))⟩⟩,⟨⟨⟨Z267,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z267,Z267⟩,(zu 23 0 [21,31,7] (by decide)),bk37.2.1.2.1,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨(m.sepC 10 (by decide)),(zu 27 0 [26,25,31] (by decide)),(R u107 bk105.2.2.1.1 107),(zb 5 5 (by decide))⟩,⟨(zu 15 0 [14,11,47] (by decide)),(zu 29 0 [25,21,13] (by decide)),(zl 47 0 [45,43,39,63,15] (by decide)),(zb 33 2 (by decide))⟩,⟨(zl 19 0 [18,17,23,27,51] (by decide)),(zu 31 1 [27,23,15] (by decide)),(zu 55 0 [53,51,63] (by decide)),(zb 59 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2,(R (R (R (m.outerC [1,25,49] (by decide)) u50 50) u66 66) u114 114),bk1.1.2.2.1.2,bk1.1.2.2.1.2⟩,(zl 21 0 [20,23,17,29,5] (by decide)),(m.sepC 35 (by decide)),(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R u67 Z332 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z332 67),(R u67 Z332 67)⟩,(zu 23 1 [21,31,7] (by decide)),(zu 39 0 [37,35,47] (by decide)),(zu 63 0 [61,55,47] (by decide))⟩,⟨(zu 11 1 [15,27,43] (by decide)),(zl 27 0 [26,25,31,19,11] (by decide)),(R u107 (zu 43 1 [42,59,11] (by decide)) 107),(zb 14 3 (by decide))⟩,⟨(zu 15 1 [14,11,47] (by decide)),(zu 30 0 [31,28,62] (by decide)),(zu 51 0 [55,59,35] (by decide)),(zb 39 0 (by decide))⟩⟩,⟨⟨⟨Z156,(R (R (m.outerC [21,31,49] (by decide)) u50 50) u114 114),Z156,Z156⟩,(zu 22 0 [18,6,54] (by decide)),bk101.1.1.1.1,(R u115 (R u107 (zu 58 1 [62,50,42] (by decide)) 107) 115)⟩,⟨⟨Z387,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z387,Z387⟩,(zl 25 0 [24,27,29,17,57] (by decide)),(zu 39 1 [38,55,7] (by decide)),(zu 63 1 [62,47,31] (by decide))⟩,⟨(zu 13 0 [9,5,45] (by decide)),(zu 27 1 [25,11,59] (by decide)),(zu 45 1 [47,37,61] (by decide)),(zb 22 0 (by decide))⟩,⟨(zl 15 1 [14,13,7,31,47] (by decide)),(zu 30 1 [31,28,14] (by decide)),(zu 53 0 [55,61,37] (by decide)),(zb 47 5 (by decide))⟩⟩,⟨⟨⟨Z187,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z187,Z187⟩,(zu 23 0 [22,21,31] (by decide)),bk101.1.1.1.2,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨(zu 9 0 [11,13,41] (by decide)),(zl 26 0 [27,24,30,18,10] (by decide)),bk41.1.2.1.1,(m.conC 7 (by decide))⟩,⟨(zu 14 1 [15,30,46] (by decide)),(zu 29 0 [28,31,25] (by decide)),(zu 46 1 [47,62,14] (by decide)),(zb 26 5 (by decide))⟩,⟨(R (R (zl 18 0 [16,22,26,2,50] (by decide)) u3 3) u51 51),(zl 30 1 [31,28,22,14,62] (by decide)),(zu 54 0 [62,38,22] (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z271 u5 5),(R Z271 u5 5)⟩,(zu 23 0 [19,31,55] (by decide)),bk37.2.2.1.2.1,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨(R u67 (zu 10 1 [11,14,2] (by decide)) 67),(zu 27 0 [26,31,19] (by decide)),(m.sepC 43 (by decide)),(zb 7 1 (by decide))⟩,⟨(zu 15 0 [13,11,7] (by decide)),(zu 29 1 [28,31,25] (by decide)),(zu 47 1 [43,63,15] (by decide)),(zb 34 3 (by decide))⟩,⟨(zl 19 0 [17,23,27,3,51] (by decide)),(zl 31 1 [30,29,27,23,63] (by decide)),(zl 55 0 [54,53,63,39,23] (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.2.2.2.2 67),(R (R (R (m.outerC [1,35,49] (by decide)) u50 50) u66 66) u114 114),(R u67 bk65.2.2.2.2.2 67),(R u67 bk65.2.2.2.2.2 67)⟩,(zu 21 1 [20,17,29] (by decide)),(zl 35 0 [34,33,39,43,3] (by decide)),(R (R (R (zl 57 1 [56,59,61,49,41] (by decide)) u106 106) u114 114) u121 121)⟩,⟨⟨(R u67 Z344 67),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u67 Z344 67),(R u67 Z344 67)⟩,(zu 23 1 [19,31,55] (by decide)),(zu 39 0 [37,47,7] (by decide)),(zu 63 0 [59,55,31] (by decide))⟩,⟨(zl 11 1 [10,9,3,27,43] (by decide)),(zu 27 1 [26,25,59] (by decide)),(m.sepC 45 (by decide)),(zb 19 0 (by decide))⟩,⟨(zu 15 1 [13,11,7] (by decide)),(zu 30 0 [31,22,14] (by decide)),(R (R (zl 51 0 [50,49,55,59,35] (by decide)) u50 50) u51 51),(zb 41 1 (by decide))⟩⟩,⟨⟨⟨Z160,(R (R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z160,Z160⟩,(zl 22 0 [23,18,30,6,54] (by decide)),bk37.1.2.1.2,(zu 59 0 [58,63,51] (by decide))⟩,⟨⟨Z395,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z395,Z395⟩,(zu 25 1 [24,17,57] (by decide)),(zu 39 1 [37,47,55] (by decide)),(zu 63 1 [61,55,47] (by decide))⟩,⟨(zl 13 1 [12,15,5,29,45] (by decide)),(zu 27 1 [19,11,59] (by decide)),(R (R (zl 45 1 [44,47,41,37,13] (by decide)) u106 106) u109 109),(zb 22 4 (by decide))⟩,⟨(R u49 bk1.2.1.1.2.2 49),(zu 30 1 [31,26,62] (by decide)),(R (R (zl 53 0 [52,49,61,37,21] (by decide)) u50 50) u53 53),(zb 48 3 (by decide))⟩⟩,⟨⟨⟨Z259,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z259,Z259⟩,(zu 23 0 [22,19,7] (by decide)),bk101.2.1.1.1,(zu 60 0 [61,62,28] (by decide))⟩,⟨(zu 9 0 [13,1,25] (by decide)),(zl 26 0 [24,30,18,10,58] (by decide)),bk41.1.2.2.1.2,(m.conC 9 (by decide))⟩,⟨(zl 14 1 [15,10,6,30,46] (by decide)),(zu 29 0 [28,25,61] (by decide)),(zu 46 1 [38,62,14] (by decide)),(zb 29 3 (by decide))⟩,⟨(R u115 (zu 18 1 [19,26,50] (by decide)) 115),(zl 31 0 [30,29,27,15,63] (by decide)),(R u115 (zu 54 1 [55,50,22] (by decide)) 115),(zb 58 0 (by decide))⟩⟩,⟨⟨⟨Z293,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z293,Z293⟩,(zu 23 1 [22,21,31] (by decide)),bk101.2.2.2.2.2,(zu 63 0 [62,61,55] (by decide))⟩,⟨(R u107 (R u67 (zu 10 1 [11,2,42] (by decide)) 67) 107),(zu 27 0 [26,19,59] (by decide)),(zu 43 0 [41,35,59] (by decide)),(zb 7 5 (by decide))⟩,⟨(zu 15 0 [13,7,47] (by decide)),(zu 29 1 [31,25,21] (by decide)),(zl 47 1 [46,45,39,63,15] (by decide)),(zb 35 3 (by decide))⟩,⟨(zl 19 1 [18,17,23,27,51] (by decide)),(m.sepC 33 (by decide)),(zu 55 1 [53,63,23] (by decide)),(zb 62 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2,(R (m.outerC [1,14,26] (by decide)) u66 66),bk1.1.1.2.2.2,bk1.1.1.2.2.2⟩,(m.sepC 20 (by decide)),(R (R (zl 33 0 [32,35,37,41,49] (by decide)) u33 33) u50 50),(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z308,Z308⟩,(zu 23 1 [22,19,55] (by decide)),(m.sepC 39 (by decide)),(zu 63 0 [62,59,31] (by decide))⟩,⟨(m.sepC 11 (by decide)),(zu 27 0 [25,19,11] (by decide)),(zu 43 0 [47,59,11] (by decide)),(zb 11 1 (by decide))⟩,⟨(zu 15 0 [7,31,47] (by decide)),(zu 29 1 [31,13,61] (by decide)),(R u115 bk113.2.2.2.2.2 115),(zb 36 2 (by decide))⟩⟩,⟨⟨⟨(R u67 bk65.2.1.1.2 67),(R (R (R (m.outerC [1,49,55] (by decide)) u50 50) u66 66) u114 114),(R u67 bk65.2.1.1.2 67),(R u67 bk65.2.1.1.2 67)⟩,(zl 21 1 [20,23,17,29,5] (by decide)),(R (zl 35 1 [34,33,39,43,51] (by decide)) u99 99),(R (R (R (zl 58 0 [59,56,62,50,42] (by decide)) u43 43) u51 51) u57 57)⟩,⟨⟨Z374,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z374,Z374⟩,(zl 23 1 [22,21,31,7,55] (by decide)),(zu 39 0 [47,55,7] (by decide)),(zu 63 1 [62,61,47] (by decide))⟩,⟨(R (R (R (zl 12 0 [13,8,4,28,44] (by decide)) u5 5) u9 9) u45 45),(zu 27 1 [26,19,59] (by decide)),(zu 45 0 [47,37,13] (by decide)),(zb 19 5 (by decide))⟩,⟨(zu 15 1 [13,31,47] (by decide)),(zu 30 0 [28,22,14] (by decide)),(R u115 (zu 51 1 [50,59,35] (by decide)) 115),(m.conC 4 (by decide))⟩⟩,⟨⟨⟨(R u67 Z174 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z174 67),(R u67 Z174 67)⟩,(zl 22 1 [23,20,18,30,6] (by decide)),bk37.1.2.2.2.2,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨Z402,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z402,Z402⟩,(zu 25 1 [17,9,57] (by decide)),(zu 39 1 [35,55,7] (by decide)),(zu 63 1 [59,47,31] (by decide))⟩,⟨(zl 14 0 [15,12,10,6,30] (by decide)),(zl 28 0 [29,30,24,20,60] (by decide)),(zu 46 0 [47,62,14] (by decide)),(zb 25 4 (by decide))⟩,⟨(zu 17 0 [21,25,1] (by decide)),(zu 30 1 [28,22,14] (by decide)),(R (R (zl 53 1 [52,55,49,61,37] (by decide)) u114 114) u117 117),(zb 53 5 (by decide))⟩⟩,⟨⟨⟨Z264,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z264,Z264⟩,(zu 23 0 [21,19,31] (by decide)),bk37.2.2.2.2.1,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨(R (R (R (zl 9 1 [8,11,13,1,41] (by decide)) u66 66) u73 73) u106 106),(zl 26 1 [27,30,18,10,58] (by decide)),(R u107 bk105.2.2.2.2.1 107),(zb 5 0 (by decide))⟩,⟨(zu 15 0 [14,13,47] (by decide)),(zu 29 0 [31,21,13] (by decide)),(zl 47 0 [46,45,43,63,15] (by decide)),(zb 31 3 (by decide))⟩,⟨(R u115 (R u67 (zu 18 1 [26,2,50] (by decide)) 67) 115),(zu 31 1 [30,27,23] (by decide)),(R u115 (zu 54 1 [50,38,22] (by decide)) 115),(zb 59 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.1,(R (R (R (m.outerC [1,19,49] (by decide)) u50 50) u66 66) u114 114),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,(m.sepC 21 (by decide)),(R (R (R (R (zl 33 1 [32,37,41,49,1] (by decide)) u66 66) u97 97) u106 106) u114 114),(m.sepC 57 (by decide))⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(zu 23 1 [21,19,31] (by decide)),(zu 39 0 [38,47,55] (by decide)),(zu 63 0 [61,59,55] (by decide))⟩,⟨(zl 11 0 [10,9,3,27,43] (by decide)),(zu 27 0 [31,19,59] (by decide)),(R u107 (zu 43 1 [42,47,11] (by decide)) 107),(zb 11 5 (by decide))⟩,⟨(zu 15 1 [14,13,47] (by decide)),(m.sepC 30 (by decide)),(R u115 bk113.2.2.1.1 115),(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z153,(R (R (m.outerC [7,37,49] (by decide)) u50 50) u114 114),Z153,Z153⟩,(zl 21 1 [20,17,29,5,53] (by decide)),(R (zl 35 1 [34,39,43,51,3] (by decide)) u99 99),(R u115 (R u107 (zu 58 1 [59,50,42] (by decide)) 107) 115)⟩,⟨⟨Z378,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z378,Z378⟩,(R (R (R (zl 24 1 [26,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zu 39 1 [38,35,7] (by decide)),(zu 63 1 [62,59,31] (by decide))⟩,⟨(m.sepC 13 (by decide)),(zu 27 1 [25,31,59] (by decide)),(zu 45 0 [41,61,13] (by decide)),(zb 21 3 (by decide))⟩,⟨(zu 15 1 [7,31,47] (by decide)),(zu 30 0 [22,14,62] (by decide)),(zu 51 1 [59,35,19] (by decide)),(zb 47 3 (by decide))⟩⟩,⟨⟨⟨Z184,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z184,Z184⟩,(zl 22 1 [20,18,30,6,54] (by decide)),bk101.1.2.1.1,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [49,61] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z459,Z459⟩,(zl 25 1 [24,27,17,9,57] (by decide)),(R (R (R (R u41 (R (R (zl 40 0 [41,42,44,32,56,8] (by decide)) u9 9) u33 33) 41) u43 43) u45 45) u57 57),(zl 63 1 [62,61,55,47,31] (by decide))⟩,⟨(zu 14 1 [15,10,30] (by decide)),(zu 28 1 [24,12,60] (by decide)),(R u107 (zu 46 1 [47,42,14] (by decide)) 107),(zb 26 2 (by decide))⟩,⟨(R (R (R (zl 17 1 [16,21,25,1,49] (by decide)) u66 66) u81 81) u114 114),(zu 30 1 [26,14,62] (by decide)),(zu 54 0 [55,62,38] (by decide)),(zb 55 1 (by decide))⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z268 u5 5),(R Z268 u5 5)⟩,(zu 23 0 [21,31,55] (by decide)),bk37.2.1.2.2.1,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨(zu 10 0 [11,14,26] (by decide)),(zu 27 0 [26,25,19] (by decide)),(R u107 bk105.2.1.2.2.1 107),(zb 6 1 (by decide))⟩,⟨(zu 15 0 [14,7,31] (by decide)),(zu 29 0 [25,13,61] (by decide)),(zu 47 1 [46,45,15] (by decide)),(zb 33 3 (by decide))⟩,⟨(zl 19 0 [18,17,23,3,51] (by decide)),(zu 31 1 [27,23,63] (by decide)),(zl 55 0 [54,53,51,63,39] (by decide)),(zb 59 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.2.1,(R (R (R (m.outerC [1,26,49] (by decide)) u50 50) u66 66) u114 114),bk1.1.2.2.2.1,bk1.1.2.2.2.1⟩,(zl 21 0 [20,23,17,29,53] (by decide)),(zu 35 0 [34,33,51] (by decide)),(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R u67 Z333 67),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u67 Z333 67),(R u67 Z333 67)⟩,(zu 23 1 [21,31,55] (by decide)),(zu 39 0 [37,35,55] (by decide)),(zu 63 0 [61,55,31] (by decide))⟩,⟨(zl 11 1 [10,9,15,3,27] (by decide)),(zu 27 1 [26,25,31] (by decide)),(zu 43 1 [47,59,11] (by decide)),(zb 14 4 (by decide))⟩,⟨(zu 15 1 [14,7,31] (by decide)),(zu 30 0 [31,26,22] (by decide)),(zu 51 0 [55,59,19] (by decide)),(zb 40 0 (by decide))⟩⟩,⟨⟨⟨Z157,(R (R (m.outerC [22,31,49] (by decide)) u50 50) u114 114),Z157,Z157⟩,(zl 22 0 [23,20,18,30,6] (by decide)),(R (R (R u101 (R (R (zl 36 1 [37,38,32,44,52,4] (by decide)) u69 69) u97 97) 101) u109 109) u117 117),(R u115 (zu 58 1 [62,50,26] (by decide)) 115)⟩,⟨⟨Z388,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z388,Z388⟩,(zl 25 0 [24,27,17,9,57] (by decide)),(zu 39 1 [37,35,47] (by decide)),(zu 63 1 [61,59,55] (by decide))⟩,⟨(zu 13 0 [5,29,45] (by decide)),(zu 27 1 [31,19,11] (by decide)),(zu 45 1 [47,37,13] (by decide)),(zb 22 1 (by decide))⟩,⟨(R u49 bk1.1.2.2.2.2 49),(zu 30 1 [31,28,62] (by decide)),(zu 53 0 [55,61,21] (by decide)),(zb 48 0 (by decide))⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z193 u66 66),(R Z193 u66 66)⟩,(zu 23 0 [22,21,7] (by decide)),bk101.1.1.2.1,(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨(zu 9 0 [11,1,25] (by decide)),(zl 26 0 [27,24,30,18,58] (by decide)),bk41.1.2.1.2.1,(zb 1 2 (by decide))⟩,⟨(zl 14 1 [15,12,10,6,30] (by decide)),(zu 29 0 [28,31,21] (by decide)),(R u107 (zu 46 1 [42,38,62] (by decide)) 107),(zb 27 0 (by decide))⟩,⟨(R u67 (zu 18 1 [19,22,2] (by decide)) 67),(m.sepC 31 (by decide)),(R (R (zl 54 0 [55,52,50,62,38] (by decide)) u51 51) u53 53),(zb 55 4 (by decide))⟩⟩,⟨⟨⟨Z287,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z287,Z287⟩,(zu 23 0 [19,7,55] (by decide)),(zl 38 0 [39,34,46,54,6] (by decide)),(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨(zu 10 1 [11,14,26] (by decide)),(zu 27 0 [26,31,11] (by decide)),(zu 43 0 [41,47,35] (by decide)),(zb 7 2 (by decide))⟩,⟨(zu 15 0 [13,11,31] (by decide)),(zu 29 1 [28,31,21] (by decide)),(zl 47 1 [46,45,43,39,63] (by decide)),(zb 34 4 (by decide))⟩,⟨(zu 19 1 [23,27,3] (by decide)),(zl 31 1 [30,29,27,15,63] (by decide)),(zl 55 0 [54,51,63,39,23] (by decide)),(zb 62 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.2.1.2.2 67),(R (R (R (m.outerC [1,37,49] (by decide)) u50 50) u66 66) u114 114),(R u67 bk65.2.2.1.2.2 67),(R u67 bk65.2.2.1.2.2 67)⟩,(zu 21 1 [20,17,5] (by decide)),(zl 35 0 [34,33,39,51,3] (by decide)),(R (R (R (zl 57 1 [56,59,49,41,25] (by decide)) u106 106) u114 114) u121 121)⟩,⟨⟨(R u67 Z345 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z345 67),(R u67 Z345 67)⟩,(zu 23 1 [19,7,55] (by decide)),(zu 39 0 [37,55,7] (by decide)),(zu 63 0 [59,47,31] (by decide))⟩,⟨(zl 11 1 [10,15,3,27,43] (by decide)),(zu 27 1 [26,31,19] (by decide)),(zu 45 0 [47,41,37] (by decide)),(zb 19 1 (by decide))⟩,⟨(zu 15 1 [13,11,31] (by decide)),(zu 30 0 [31,22,62] (by decide)),(R (R (zl 51 0 [50,49,55,59,19] (by decide)) u50 50) u51 51),(zb 41 2 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,11] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z161,Z161⟩,(zl 22 0 [20,18,30,6,54] (by decide)),bk37.1.2.2.1,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨Z398,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z398,Z398⟩,(zu 25 1 [27,29,17] (by decide)),(zu 39 1 [37,47,7] (by decide)),(zu 63 1 [61,55,31] (by decide))⟩,⟨(zl 13 1 [12,9,5,29,45] (by decide)),(zl 27 1 [26,25,31,19,11] (by decide)),(R (R (zl 45 1 [44,47,41,61,13] (by decide)) u106 106) u109 109),(zb 22 5 (by decide))⟩,⟨(m.sepC 17 (by decide)),(zu 30 1 [31,22,14] (by decide)),(zu 53 1 [55,61,37] (by decide)),(zb 48 4 (by decide))⟩⟩,⟨⟨⟨Z260,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z260,Z260⟩,(zu 23 0 [22,19,55] (by decide)),(zl 37 1 [39,33,45,53,5] (by decide)),(zu 60 1 [61,62,28] (by decide))⟩,⟨(zu 9 0 [13,1,41] (by decide)),(zu 26 1 [27,30,10] (by decide)),bk41.1.1.1.2.2,(m.conC 10 (by decide))⟩,⟨(m.sepC 15 (by decide)),(zu 29 0 [28,21,13] (by decide)),(R (zl 46 1 [47,44,38,62,14] (by decide)) u109 109),(m.conC 5 (by decide))⟩,⟨(R u115 (R u67 (zu 18 1 [19,2,50] (by decide)) 67) 115),(zl 31 0 [30,29,23,15,63] (by decide)),(zu 54 1 [55,62,38] (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(zu 23 1 [22,21,7] (by decide)),bk101.2.1.2.2.2,(zu 63 0 [62,61,47] (by decide))⟩,⟨(R u107 (zu 10 1 [11,26,42] (by decide)) 107),(zu 27 0 [26,11,59] (by decide)),(zu 43 0 [41,35,11] (by decide)),(zb 10 1 (by decide))⟩,⟨(zu 15 0 [13,31,47] (by decide)),(zu 29 1 [31,25,13] (by decide)),(zl 47 1 [46,43,39,63,15] (by decide)),(zb 35 4 (by decide))⟩,⟨(zl 19 1 [18,17,23,3,51] (by decide)),(zu 33 0 [35,37,41] (by decide)),(zu 55 1 [51,63,39] (by decide)),(R (R (R (m.outerC [1,7,49] (by decide)) u50 50) u66 66) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1,(R (R (R (m.outerC [1,14,49] (by decide)) u50 50) u66 66) u114 114),bk1.1.2.1.1,bk1.1.2.1.1⟩,(zu 20 1 [21,22,28] (by decide)),(R (R (zl 33 0 [32,37,41,49,1] (by decide)) u33 33) u50 50),(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨⟨Z309,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z309,Z309⟩,(zu 23 1 [22,31,7] (by decide)),(zu 39 0 [38,35,47] (by decide)),(zu 63 0 [62,55,47] (by decide))⟩,⟨(zl 11 0 [10,9,15,3,27] (by decide)),(zu 27 0 [25,19,59] (by decide)),(zu 43 0 [35,59,11] (by decide)),(zb 11 2 (by decide))⟩,⟨(zu 15 1 [14,13,11] (by decide)),(zu 29 1 [25,21,13] (by decide)),(R u115 bk113.2.2.1.2.2 115),(zb 36 4 (by decide))⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),(R (R (R (m.outerC [1,49,59] (by decide)) u50 50) u66 66) u114 114),(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,(zl 21 1 [20,23,17,29,53] (by decide)),(R (zl 35 1 [34,33,39,43,3] (by decide)) u99 99),(R (R (R (zl 58 0 [56,62,50,42,26] (by decide)) u43 43) u51 51) u57 57)⟩,⟨⟨Z375,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z375,Z375⟩,(zu 24 0 [25,26,28] (by decide)),(zl 39 0 [37,35,47,55,7] (by decide)),(zu 63 1 [62,61,31] (by decide))⟩,⟨(zu 12 1 [13,14,28] (by decide)),(zu 27 1 [26,11,59] (by decide)),(zu 45 0 [47,61,13] (by decide)),(zb 21 0 (by decide))⟩,⟨(zu 15 1 [11,7,31] (by decide)),(zu 30 0 [26,22,14] (by decide)),(R u115 (zu 51 1 [50,59,19] (by decide)) 115),(zb 47 0 (by decide))⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z175 67),(R u67 Z175 67)⟩,(zl 22 1 [23,20,18,30,54] (by decide)),bk37.2.1.1.1,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z403,Z403⟩,(zl 25 1 [24,27,29,17,9] (by decide)),(zu 39 1 [47,55,7] (by decide)),(zu 63 1 [55,47,31] (by decide))⟩,⟨(zl 14 0 [15,12,10,30,46] (by decide)),(zu 28 1 [30,24,20] (by decide)),(zu 46 0 [38,62,14] (by decide)),(zb 25 5 (by decide))⟩,⟨(R (zl 17 0 [16,19,21,25,49] (by decide)) u50 50),(zu 30 1 [28,22,62] (by decide)),(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u114 114) u117 117),(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z265,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z265,Z265⟩,(zu 23 0 [21,19,7] (by decide)),bk37.2.2.2.2.2,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨(R (R (R (zl 9 1 [8,11,1,25,41] (by decide)) u66 66) u73 73) u106 106),(zl 26 1 [24,30,18,10,58] (by decide)),(R u107 bk105.2.2.2.2.2 107),(zb 5 2 (by decide))⟩,⟨(zu 15 0 [14,11,7] (by decide)),(zu 29 0 [31,21,61] (by decide)),(zl 47 0 [46,45,39,63,15] (by decide)),(zb 31 4 (by decide))⟩,⟨(m.sepC 19 (by decide)),(zu 31 1 [30,23,15] (by decide)),(R (zl 54 1 [55,52,62,38,22] (by decide)) u117 117),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1,(R (R (R (m.outerC [1,21,49] (by decide)) u50 50) u66 66) u114 114),bk1.1.2.1.2.1,bk1.1.2.1.2.1⟩,(zu 21 0 [23,5,53] (by decide)),(R (R (R (R (zl 34 0 [35,32,42,50,2] (by decide)) u3 3) u33 33) u43 43) u51 51),(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(zu 23 1 [21,19,7] (by decide)),(zu 39 0 [38,47,7] (by decide)),(zu 63 0 [61,59,47] (by decide))⟩,⟨(zl 11 0 [10,15,3,27,43] (by decide)),(zu 27 0 [31,11,59] (by decide)),(R u107 (zu 43 1 [42,35,59] (by decide)) 107),(zb 12 0 (by decide))⟩,⟨(zu 15 1 [14,11,7] (by decide)),(zu 30 0 [31,28,22] (by decide)),(R u115 (R (zl 50 1 [51,54,58,34,18] (by decide)) u99 99) 115),(zb 38 0 (by decide))⟩⟩,⟨⟨⟨Z154,(m.outerC [13,22,62] (by decide)),Z154,Z154⟩,(zl 21 1 [23,17,29,5,53] (by decide)),bk37.1.1.1.1,(R u115 (zu 58 1 [59,50,26] (by decide)) 115)⟩,⟨⟨Z379,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z379,Z379⟩,(m.sepC 25 (by decide)),(zu 39 1 [38,47,55] (by decide)),(zu 63 1 [62,55,47] (by decide))⟩,⟨(zu 13 0 [12,5,29] (by decide)),(zu 27 1 [25,19,11] (by decide)),(R (zl 45 0 [44,47,37,61,13] (by decide)) u45 45),(zb 21 4 (by decide))⟩,⟨(zl 15 1 [14,13,11,7,31] (by decide)),(zu 30 1 [31,28,26] (by decide)),(R (zl 51 1 [49,55,59,35,19] (by decide)) u114 114),(zb 47 4 (by decide))⟩⟩,⟨⟨⟨Z185,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z185,Z185⟩,(m.sepC 23 (by decide)),bk101.1.2.1.2,(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨⟨Z470,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [49,62] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z470,Z470⟩,(zl 25 1 [27,29,17,9,57] (by decide)),bk41.1.1.2.2.2,(zl 63 1 [62,59,55,47,31] (by decide))⟩,⟨(zu 14 1 [15,6,30] (by decide)),(zu 28 1 [20,12,60] (by decide)),(zu 46 1 [47,38,62] (by decide)),(zb 26 3 (by decide))⟩,⟨(m.sepC 18 (by decide)),(zu 30 1 [22,14,62] (by decide)),(zu 54 0 [55,62,22] (by decide)),(zb 55 2 (by decide))⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R Z269 u5 5),(R Z269 u5 5)⟩,(zu 23 0 [21,7,55] (by decide)),bk37.2.1.2.2.2,(zu 62 1 [63,58,30] (by decide))⟩,⟨(R (R (R (zl 10 0 [11,8,14,2,42] (by decide)) u3 3) u9 9) u43 43),(zu 27 0 [26,25,11] (by decide)),(R u107 bk105.2.2.1.2.1 107),(zb 6 3 (by decide))⟩,⟨(zu 15 0 [14,7,47] (by decide)),(zu 29 0 [21,13,61] (by decide)),(zu 47 1 [46,63,15] (by decide)),(zb 33 4 (by decide))⟩,⟨(zl 19 0 [18,17,27,3,51] (by decide)),(zu 31 1 [27,15,63] (by decide)),(zl 55 0 [54,53,51,63,23] (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.1.2.2,(R (R (R (m.outerC [1,28,49] (by decide)) u50 50) u66 66) u114 114),bk1.1.1.1.2.2,bk1.1.1.1.2.2⟩,(zl 21 0 [20,23,17,5,53] (by decide)),(zu 35 0 [34,43,51] (by decide)),(R (R (zl 57 0 [56,59,61,49,25] (by decide)) u50 50) u57 57)⟩,⟨⟨Z336,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z336,Z336⟩,(zu 23 1 [21,7,55] (by decide)),(zu 39 0 [37,35,7] (by decide)),(zu 63 0 [61,47,31] (by decide))⟩,⟨(zl 11 1 [10,9,15,3,43] (by decide)),(zu 27 1 [26,25,19] (by decide)),(zu 43 1 [35,59,11] (by decide)),(zb 17 0 (by decide))⟩,⟨(zu 15 1 [14,7,47] (by decide)),(zu 30 0 [31,26,14] (by decide)),(zu 51 0 [55,35,19] (by decide)),(zb 40 2 (by decide))⟩⟩,⟨⟨⟨Z158,(R (R (m.outerC [37,47,49] (by decide)) u50 50) u114 114),Z158,Z158⟩,(zl 22 0 [23,20,18,30,54] (by decide)),(m.sepC 37 (by decide)),(R u115 (R u107 (zu 58 1 [50,42,26] (by decide)) 107) 115)⟩,⟨⟨Z389,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z389,Z389⟩,(zl 25 0 [27,29,17,9,57] (by decide)),(zu 39 1 [37,35,55] (by decide)),(zu 63 1 [61,59,47] (by decide))⟩,⟨(zl 13 1 [12,15,9,5,29] (by decide)),(zu 27 1 [31,19,59] (by decide)),(zu 45 1 [47,61,13] (by decide)),(zb 22 2 (by decide))⟩,⟨(R u49 bk1.2.1.1.1 49),(zu 30 1 [31,26,22] (by decide)),(zu 53 0 [55,37,21] (by decide)),(zb 48 1 (by decide))⟩⟩,⟨⟨⟨Z247,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z247,Z247⟩,(zu 23 0 [22,21,55] (by decide)),bk101.1.1.2.2.1,(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨(zu 9 0 [11,1,41] (by decide)),(zl 26 0 [27,24,18,10,58] (by decide)),bk41.1.2.1.2.2,(m.conC 8 (by decide))⟩,⟨(zl 14 1 [15,12,10,6,46] (by decide)),(zu 29 0 [28,31,13] (by decide)),(R u107 (zu 46 1 [42,38,14] (by decide)) 107),(zb 28 1 (by decide))⟩,⟨(R u115 (zu 18 1 [19,22,50] (by decide)) 115),(zl 31 0 [30,29,27,23,15] (by decide)),(R u115 (zu 54 1 [55,50,62] (by decide)) 115),(zb 55 5 (by decide))⟩⟩,⟨⟨⟨Z288,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z288,Z288⟩,(zu 23 0 [31,7,55] (by decide)),bk101.2.2.2.1,(m.sepC 63 (by decide))⟩,⟨(R u107 (zu 10 1 [11,14,42] (by decide)) 107),(zu 27 0 [26,31,59] (by decide)),(zu 43 0 [41,47,59] (by decide)),(zb 7 3 (by decide))⟩,⟨(zu 15 0 [13,11,47] (by decide)),(zu 29 1 [28,31,13] (by decide)),(zl 47 1 [46,45,43,39,15] (by decide)),(zb 35 1 (by decide))⟩,⟨(zu 19 1 [27,3,51] (by decide)),(zl 31 1 [30,29,23,15,63] (by decide)),(zl 55 0 [53,51,63,39,23] (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.2.2.1 67),(R (R (R (m.outerC [1,38,49] (by decide)) u50 50) u66 66) u114 114),(R u67 bk65.2.2.2.1 67),(R u67 bk65.2.2.2.1 67)⟩,(zu 21 1 [20,17,53] (by decide)),(zl 35 0 [34,33,43,51,3] (by decide)),(R (R (R (zl 57 1 [56,61,49,41,25] (by decide)) u106 106) u114 114) u121 121)⟩,⟨⟨Z346,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z346,Z346⟩,(zu 23 1 [31,7,55] (by decide)),(zu 39 0 [35,47,55] (by decide)),(zu 63 0 [55,47,31] (by decide))⟩,⟨(zl 11 1 [9,15,3,27,43] (by decide)),(zu 27 1 [26,31,11] (by decide)),(zu 45 0 [47,41,61] (by decide)),(zb 19 2 (by decide))⟩,⟨(zu 15 1 [13,11,47] (by decide)),(zu 30 0 [31,14,62] (by decide)),(R u115 (zu 51 1 [50,55,59] (by decide)) 115),(zb 41 3 (by decide))⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z164 u3 3),(R Z164 u3 3)⟩,(zu 22 1 [23,30,6] (by decide)),bk37.1.1.2.1,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨Z399,(R (R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u114 114) u117 117) u121 121),Z399,Z399⟩,(zu 25 1 [27,29,57] (by decide)),(zu 39 1 [37,55,7] (by decide)),(zu 63 1 [61,47,31] (by decide))⟩,⟨(zl 13 1 [15,9,5,29,45] (by decide)),(zl 27 1 [26,25,31,19,59] (by decide)),(m.sepC 46 (by decide)),(zb 25 1 (by decide))⟩,⟨(zu 17 0 [19,21,25] (by decide)),(zu 30 1 [31,22,62] (by decide)),(zu 53 1 [55,61,21] (by decide)),(zb 51 0 (by decide))⟩⟩,⟨⟨⟨Z261,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z261,Z261⟩,(zu 23 0 [22,31,7] (by decide)),(m.sepC 38 (by decide)),(R (R (R (zl 60 1 [61,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨(zu 9 0 [13,25,41] (by decide)),(zl 26 1 [27,24,30,18,10] (by decide)),bk41.1.1.2.1,(zb 1 5 (by decide))⟩,⟨(zu 15 0 [14,13,11] (by decide)),(zu 29 0 [31,25,21] (by decide)),(m.sepC 47 (by decide)),(zb 31 0 (by decide))⟩,⟨(R u67 (zu 18 1 [22,26,2] (by decide)) 67),(zl 31 0 [30,27,23,15,63] (by decide)),(zu 54 1 [55,38,22] (by decide)),(zb 58 5 (by decide))⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(zu 23 1 [22,21,55] (by decide)),bk101.2.2.1.1,(zu 63 0 [62,61,31] (by decide))⟩,⟨(R u67 (zu 10 1 [14,2,26] (by decide)) 67),(zu 27 0 [25,31,19] (by decide)),(zu 43 0 [41,59,11] (by decide)),(zb 10 3 (by decide))⟩,⟨(zu 15 0 [11,7,31] (by decide)),(zu 29 1 [31,25,61] (by decide)),(zl 47 1 [45,43,39,63,15] (by decide)),(zb 35 5 (by decide))⟩,⟨(zl 19 1 [18,17,27,3,51] (by decide)),(zu 33 0 [35,37,1] (by decide)),(zu 55 1 [51,39,23] (by decide)),(R (R (R (m.outerC [1,11,49] (by decide)) u50 50) u66 66) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1,(R (m.outerC [1,14,61] (by decide)) u66 66),bk1.1.1.2.1,bk1.1.1.2.1⟩,(R (R (R (zl 20 1 [21,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(R (R (R (zl 33 1 [32,35,37,49,1] (by decide)) u66 66) u97 97) u114 114),(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨⟨Z310,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z310,Z310⟩,(zu 23 1 [22,31,55] (by decide)),(zu 39 0 [38,35,55] (by decide)),(zu 63 0 [62,55,31] (by decide))⟩,⟨(zl 11 0 [10,9,15,3,43] (by decide)),(zu 27 0 [25,11,59] (by decide)),(R u107 (zu 43 1 [42,47,35] (by decide)) 107),(zb 11 3 (by decide))⟩,⟨(zu 15 1 [14,13,7] (by decide)),(zu 29 1 [25,13,61] (by decide)),(R u115 bk113.2.1.2.2.2 115),(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (R (m.outerC [1,49,61] (by decide)) u50 50) u66 66) u114 114),Z141,Z141⟩,(zl 21 1 [20,23,17,5,53] (by decide)),(R (zl 35 1 [34,33,39,51,3] (by decide)) u99 99),(R u115 (zu 58 1 [59,62,50] (by decide)) 115)⟩,⟨⟨Z376,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z376,Z376⟩,(zu 24 1 [25,26,28] (by decide)),(zu 39 1 [38,35,47] (by decide)),(zu 63 1 [62,59,55] (by decide))⟩,⟨(R (R (R (zl 12 1 [13,8,4,28,44] (by decide)) u69 69) u73 73) u109 109),(zu 27 1 [25,31,19] (by decide)),(zu 45 0 [41,37,61] (by decide)),(zb 21 1 (by decide))⟩,⟨(zu 15 1 [11,7,47] (by decide)),(zu 30 0 [26,22,62] (by decide)),(R u115 (zu 51 1 [50,35,19] (by decide)) 115),(zb 47 1 (by decide))⟩⟩,⟨⟨⟨(R u67 Z176 67),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u67 Z176 67),(R u67 Z176 67)⟩,(zl 22 1 [23,20,18,6,54] (by decide)),(zl 37 0 [39,33,45,53,5] (by decide)),(zu 59 1 [63,51,27] (by decide))⟩,⟨⟨Z404,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [49,55] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z404,Z404⟩,(zl 25 1 [24,27,29,17,57] (by decide)),(zl 39 1 [38,35,47,55,7] (by decide)),(zl 63 1 [62,61,59,55,31] (by decide))⟩,⟨(zl 14 0 [15,12,6,30,46] (by decide)),(zu 28 1 [30,20,12] (by decide)),(R u107 (zu 46 1 [47,42,38] (by decide)) 107),(zb 26 0 (by decide))⟩,⟨(zu 17 1 [19,21,25] (by decide)),(zu 30 1 [26,22,14] (by decide)),(R (R (zl 53 1 [52,49,61,37,21] (by decide)) u114 114) u117 117),(zb 54 4 (by decide))⟩⟩,⟨⟨⟨Z266,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z266,Z266⟩,(zu 23 0 [21,19,55] (by decide)),bk37.2.1.1.2,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨(R (R (R (zl 9 1 [8,13,1,25,41] (by decide)) u66 66) u73 73) u106 106),(m.sepC 27 (by decide)),(R u107 bk105.2.2.1.2.2 107),(zb 5 4 (by decide))⟩,⟨(zu 15 0 [14,11,31] (by decide)),(zu 29 0 [31,13,61] (by decide)),(zl 47 0 [46,43,39,63,15] (by decide)),(zb 31 5 (by decide))⟩,⟨(zl 19 0 [18,17,23,27,3] (by decide)),(zu 31 1 [30,23,63] (by decide)),(m.sepC 55 (by decide)),(zb 59 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2,(R (R (R (m.outerC [1,22,49] (by decide)) u50 50) u66 66) u114 114),bk1.1.2.1.2.2,bk1.1.2.1.2.2⟩,(zu 21 0 [29,5,53] (by decide)),(R (R (R (R (zl 34 0 [32,38,42,50,2] (by decide)) u3 3) u33 33) u43 43) u51 51),(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R u67 Z331 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z331 67),(R u67 Z331 67)⟩,(zu 23 1 [21,19,55] (by decide)),(zu 39 0 [38,55,7] (by decide)),(zu 63 0 [61,59,31] (by decide))⟩,⟨(zl 11 0 [9,15,3,27,43] (by decide)),(zu 27 0 [19,11,59] (by decide)),(R u107 (zu 43 1 [42,35,11] (by decide)) 107),(zb 14 0 (by decide))⟩,⟨(zu 15 1 [14,11,31] (by decide)),(zu 30 0 [31,28,14] (by decide)),(m.sepC 51 (by decide)),(zb 38 3 (by decide))⟩⟩,⟨⟨⟨Z155,(R (R (m.outerC [21,22,49] (by decide)) u50 50) u114 114),Z155,Z155⟩,(m.sepC 22 (by decide)),(R (R (R u37 (R (R (zl 36 0 [37,38,32,44,52,4] (by decide)) u5 5) u33 33) 37) u45 45) u53 53),(R u107 (zu 58 1 [59,42,26] (by decide)) 107)⟩,⟨⟨Z383,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z383,Z383⟩,(zl 25 0 [24,27,29,17,9] (by decide)),(zu 39 1 [38,47,7] (by decide)),(zu 63 1 [62,55,31] (by decide))⟩,⟨(zu 13 0 [12,5,45] (by decide)),(zu 27 1 [25,19,59] (by decide)),(R (zl 45 0 [44,41,37,61,13] (by decide)) u45 45),(zb 21 5 (by decide))⟩,⟨(zl 15 1 [14,13,11,31,47] (by decide)),(zu 30 1 [31,28,22] (by decide)),(m.sepC 53 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z186,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z186,Z186⟩,(zu 23 0 [22,21,19] (by decide)),bk101.1.2.2.1,(zl 59 1 [58,57,63,43,27] (by decide))⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z471,Z471⟩,(m.sepC 26 (by decide)),bk41.1.1.2.2.1,(zb 1 1 (by decide))⟩,⟨(zu 14 1 [15,6,46] (by decide)),(m.sepC 29 (by decide)),(zu 46 1 [47,38,14] (by decide)),(zb 26 4 (by decide))⟩,⟨(zu 18 0 [19,22,26] (by decide)),(zl 30 1 [31,28,26,14,62] (by decide)),(zu 54 0 [55,38,22] (by decide)),(zb 55 3 (by decide))⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z270 u5 5),(R Z270 u5 5)⟩,(zu 23 0 [19,31,7] (by decide)),bk37.2.2.1.1,(zu 62 1 [63,46,30] (by decide))⟩,⟨(R (R (R (zl 10 0 [8,14,2,26,42] (by decide)) u3 3) u9 9) u43 43),(zu 27 0 [26,25,59] (by decide)),(R u107 (R (zl 42 1 [43,46,34,58,10] (by decide)) u99 99) 107),(zb 7 0 (by decide))⟩,⟨(zu 15 0 [14,31,47] (by decide)),(zl 29 0 [28,31,21,13,61] (by decide)),(zu 47 1 [45,63,15] (by decide)),(zb 34 1 (by decide))⟩,⟨(zl 19 0 [18,23,27,3,51] (by decide)),(zl 31 1 [30,29,27,23,15] (by decide)),(zl 55 0 [54,53,51,39,23] (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z61,(R (R (R (m.outerC [1,31,49] (by decide)) u50 50) u66 66) u114 114),Z61,Z61⟩,(zl 21 0 [20,17,29,5,53] (by decide)),(zl 35 0 [34,33,39,43,51] (by decide)),(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨(R u67 Z343 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z343 67),(R u67 Z343 67)⟩,(zu 23 1 [19,31,7] (by decide)),(zu 39 0 [37,47,55] (by decide)),(zu 63 0 [59,55,47] (by decide))⟩,⟨(zl 11 1 [10,9,15,27,43] (by decide)),(zu 27 1 [26,25,11] (by decide)),(R (zl 43 1 [41,47,35,59,11] (by decide)) u106 106),(zb 18 1 (by decide))⟩,⟨(zu 15 1 [14,31,47] (by decide)),(zu 30 0 [31,26,62] (by decide)),(zu 51 0 [59,35,19] (by decide)),(zb 40 3 (by decide))⟩⟩,⟨⟨⟨Z159,(R (R (m.outerC [37,49,61] (by decide)) u50 50) u114 114),Z159,Z159⟩,(zl 22 0 [23,20,18,6,54] (by decide)),bk37.1.2.1.1,(m.sepC 59 (by decide))⟩,⟨⟨Z390,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z390,Z390⟩,(zu 25 1 [24,17,9] (by decide)),(zu 39 1 [37,35,7] (by decide)),(zu 63 1 [61,59,31] (by decide))⟩,⟨(zl 13 1 [12,15,9,5,45] (by decide)),(zu 27 1 [31,11,59] (by decide)),(zu 45 1 [37,61,13] (by decide)),(zb 22 3 (by decide))⟩,⟨(R u49 bk1.2.1.1.2.1 49),(zu 30 1 [31,26,14] (by decide)),(R (R (zl 53 0 [52,55,49,37,21] (by decide)) u50 50) u53 53),(zb 48 2 (by decide))⟩⟩,⟨⟨⟨Z258,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z258,Z258⟩,(zu 23 0 [22,19,31] (by decide)),bk101.1.2.2.2.2,(m.sepC 60 (by decide))⟩,⟨(zu 9 0 [11,25,41] (by decide)),(zl 26 0 [27,30,18,10,58] (by decide)),bk41.1.2.2.1.1,(zb 1 3 (by decide))⟩,⟨(zl 14 1 [15,12,10,30,46] (by decide)),(zu 29 0 [28,31,61] (by decide)),(R u107 (zu 46 1 [42,62,14] (by decide)) 107),(zb 29 2 (by decide))⟩,⟨(R u67 (zu 18 1 [19,26,2] (by decide)) 67),(zl 31 0 [30,29,27,23,63] (by decide)),(R u115 (zu 54 1 [55,50,38] (by decide)) 115),(zb 57 0 (by decide))⟩⟩,⟨⟨⟨Z289,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z289,Z289⟩,(zu 23 1 [22,21,19] (by decide)),bk101.2.2.2.2.1,(zu 63 0 [62,61,59] (by decide))⟩,⟨(R u67 (zu 10 1 [11,2,26] (by decide)) 67),(zu 27 0 [26,19,11] (by decide)),(zu 43 0 [41,47,11] (by decide)),(zb 7 4 (by decide))⟩,⟨(zu 15 0 [13,7,31] (by decide)),(zu 29 1 [28,13,61] (by decide)),(zl 47 1 [46,45,43,63,15] (by decide)),(zb 35 2 (by decide))⟩,⟨(zl 19 1 [18,17,23,27,3] (by decide)),(zl 31 1 [29,27,23,15,63] (by decide)),(zu 55 1 [54,63,23] (by decide)),(zb 62 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.1.2.2.2 67),(R (R (R (R (m.outerC [1,41,49] (by decide)) u50 50) u66 66) u106 106) u114 114),(R u67 bk65.2.1.2.2.2 67),(R u67 bk65.2.1.2.2.2 67)⟩,(zu 21 1 [20,5,53] (by decide)),(zl 35 0 [34,39,43,51,3] (by decide)),(m.sepC 58 (by decide))⟩,⟨⟨(R Z350 u69 69),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R Z350 u69 69),(R Z350 u69 69)⟩,(zl 23 1 [22,21,19,31,7] (by decide)),(zu 39 0 [35,47,7] (by decide)),(zu 63 1 [62,61,59] (by decide))⟩,⟨(m.sepC 12 (by decide)),(zu 27 1 [26,31,59] (by decide)),(zu 45 0 [47,41,13] (by decide)),(zb 19 3 (by decide))⟩,⟨(zu 15 1 [13,7,31] (by decide)),(zu 30 0 [28,26,22] (by decide)),(R u115 (zu 51 1 [50,55,35] (by decide)) 115),(zb 45 2 (by decide))⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z172 67),(R u67 Z172 67)⟩,(zu 22 1 [23,30,54] (by decide)),bk37.1.1.2.2.1,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨Z400,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,49] (by decide)) u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z400,Z400⟩,(zu 25 1 [27,17,57] (by decide)),(zu 39 1 [35,47,55] (by decide)),(zu 63 1 [59,55,47] (by decide))⟩,⟨(m.sepC 14 (by decide)),(zu 28 0 [29,12,60] (by decide)),(zu 46 0 [47,38,62] (by decide)),(zb 25 2 (by decide))⟩,⟨(zu 17 0 [19,21,1] (by decide)),(zu 30 1 [31,14,62] (by decide)),(zu 53 1 [55,37,21] (by decide)),(zb 53 0 (by decide))⟩⟩,⟨⟨⟨Z262,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z262,Z262⟩,(zu 23 0 [22,31,55] (by decide)),bk37.2.2.1.2.2,(R (R (R (zl 60 1 [62,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨(zu 9 0 [1,25,41] (by decide)),(zl 26 1 [27,24,30,18,58] (by decide)),bk41.1.2.2.2.1,(m.conC 11 (by decide))⟩,⟨(zu 15 0 [14,13,7] (by decide)),(zu 29 0 [31,25,13] (by decide)),(zl 47 0 [46,45,43,39,63] (by decide)),(zb 31 1 (by decide))⟩,⟨(R u115 (zu 18 1 [22,26,50] (by decide)) 115),(zl 31 0 [29,27,23,15,63] (by decide)),(R u115 (zu 54 1 [50,62,38] (by decide)) 115),(zb 59 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(zu 23 1 [22,19,31] (by decide)),bk101.2.2.1.2.1,(zu 63 0 [62,59,55] (by decide))⟩,⟨(R u107 (R u67 (zu 10 1 [14,2,42] (by decide)) 67) 107),(zu 27 0 [25,31,11] (by decide)),(zu 43 0 [47,35,59] (by decide)),(zb 10 5 (by decide))⟩,⟨(zu 15 0 [11,7,47] (by decide)),(zu 29 1 [31,21,13] (by decide)),(R (R (R (R (R u49 (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u33 33) 49) u50 50) u51 51) u53 53) u57 57),(zb 36 0 (by decide))⟩,⟨(zl 19 1 [18,23,27,3,51] (by decide)),(zu 33 0 [35,41,1] (by decide)),(zl 55 1 [54,53,51,63,39] (by decide)),(R (R (R (m.outerC [1,13,49] (by decide)) u50 50) u66 66) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
