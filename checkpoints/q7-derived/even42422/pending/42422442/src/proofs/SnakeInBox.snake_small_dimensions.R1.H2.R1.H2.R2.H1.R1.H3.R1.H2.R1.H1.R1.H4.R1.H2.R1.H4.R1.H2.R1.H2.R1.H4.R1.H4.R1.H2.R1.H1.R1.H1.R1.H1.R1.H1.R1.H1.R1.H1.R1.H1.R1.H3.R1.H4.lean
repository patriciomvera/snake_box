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
private def s61210 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 70927023743041) (lf 2113540) (lf 2113540)) (node (lf 1351717) (lf 927843783457488954) (lf 1351717) (lf 1351717)) (lf 35738222026805) (lf 53332555767837)) (node (node (lf 1171471) (lf 3244303) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 94568469331996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9371810785588751548590) (lf 958573)) (node (node (lf 10671562903) (lf 3473717) (lf 10671562903) (lf 10671562903)) (node (lf 106114751766673) (lf 113261375242286) (lf 106114751766673) (lf 106114751766673)) (lf 1679437) (lf 132507191861423)) (node (node (lf 86441664369572614550798358) (lf 3244383) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 31339772813337) (lf 139651802185806) (lf 31339772813337) (lf 31339772813337)) (lf 132505178595529) (lf 113643749955258445950943320))) (node (node (node (lf 1368207) (lf 141304358969585) (lf 1368207) (lf 1368207)) (node (lf 30239724216359) (lf 12885426180) (lf 30239724216359) (lf 30239724216359)) (lf 95509714830349899919622172) (lf 138553297830044)) (node (node (lf 113811198828687) (lf 3408153) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524510351) (lf 95668115193886) (lf 97318524510351) (lf 97318524510351)) (lf 96718788228420168508112928) (lf 7584161833)) (node (node (lf 84628054252196339615170568) (lf 3547567) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12483739827) (lf 138550545711156) (lf 12483739827) (lf 12483739827)) (lf 15906480325) (lf 111225344864161882050265136)) (node (node (lf 1318945) (lf 3195245) (lf 1318945) (lf 1318945)) (lf 66524816023577) (lf 8855446076609906933904) (lf 9445854497302006923448))) (node (node (node (lf 9740205152083120300036) (lf 9482770506747171700960) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 89464347790445215167578120) (lf 100065222246416) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 139100905971885) (lf 14966972575)) (node (node (lf 97317584773263) (lf 3293473) (lf 97317584773263) (lf 97317584773263)) (node (lf 26941189365777) (lf 100066832859176) (lf 26941189365777) (lf 26941189365777)) (lf 5167980613) (lf 136905372803241)) (node (node (lf 155035032059931) (lf 3342667) (lf 155035032059931) (lf 155035032059931)) (node (lf 101716973625493) (lf 123157785346106) (lf 101716973625493) (lf 101716973625493)) (lf 7449731087) (lf 68727597867093)) (node (node (lf 53330676293661) (lf 3162487) (lf 53330676293661) (lf 53330676293661)) (lf 101716973658265) (lf 1777815) (lf 9445872513900345131196))) (node (node (node (lf 24740957921293) (lf 3424517) (lf 24740957921293) (lf 24740957921293)) (node (lf 163831125213227) (lf 95667712540696) (lf 163831125213227) (lf 163831125213227)) (lf 106115691405495) (lf 141302345490653)) (node (node (lf 46730922074117) (lf 3391789) (lf 46730922074117) (lf 46730922074117)) (node (lf 62125695639569) (lf 105564659515436) (lf 62125695639569) (lf 62125695639569)) (lf 99135164195684672269221896) (lf 132507057627309)) (node (node (lf 85837127663781805736230924) (lf 3277139) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 34638307581975) (lf 123158724870216) (lf 34638307581975) (lf 34638307581975)) (lf 53331750395977) (lf 205616728432694)) (node (node (lf 123708011454623) (lf 3244411) (lf 123708011454623) (lf 123708011454623)) (lf 67623924883483) (lf 12691900407449987481672) (lf 141304358887647)))) (node (node (node (node (lf 4630585349) (lf 70926889590849) (lf 4630585349) (lf 4630585349)) (node (lf 29139809902597) (lf 1144027563506171982) (lf 29139809902597) (lf 29139809902597)) (lf 68723570860085) (lf 68725718556749)) (node (node (lf 43433863667727) (lf 3440913) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488437388) (lf 105563585773596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 35738356260913) (lf 958501)) (node (node (lf 1253527) (lf 3309881) (lf 1253527) (lf 1253527)) (node (lf 132504104607913) (lf 136351119769646) (lf 132504104607913) (lf 132504104607913)) (lf 5436448781) (lf 140203773255855)) (node (node (lf 88521357615247) (lf 3440993) (lf 88521357615247) (lf 88521357615247)) (node (lf 66524816023607) (lf 16912449620) (lf 66524816023607) (lf 66524816023607)) (lf 132505178595473) (lf 113643749955258445145505848))) (node (node (node (lf 13745036271621) (lf 141304358904001) (lf 13745036271621) (lf 13745036271621)) (node (lf 11745435815) (lf 15033171972) (lf 11745435815) (lf 11745435815)) (lf 103916399665325) (lf 69825498701855)) (node (node (lf 26939175854093) (lf 3522841) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403519221903) (lf 109961766567966) (lf 131403519221903) (lf 131403519221903)) (lf 106115557171377) (lf 66528037642313)) (node (node (lf 101715631349897) (lf 3260743) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339638464533) (lf 112162400469046) (lf 31339638464533) (lf 31339638464533)) (lf 15906480269) (lf 141303419363505)) (node (node (lf 53328528793629) (lf 3162479) (lf 53328528793629) (lf 53328528793629)) (lf 101717107974313) (lf 5973385285) (lf 140204713140411))) (node (node (node (lf 11342651529) (lf 3162371) (lf 11342651529) (lf 11342651529)) (node (lf 101716705222793) (lf 112159850332176) (lf 101716705222793) (lf 101716705222793)) (lf 35738356244527) (lf 1843297)) (node (node (lf 114909770817673) (lf 3309863) (lf 114909770817673) (lf 114909770817673)) (node (lf 62125695688745) (lf 112161460944936) (lf 62125695688745) (lf 62125695688745)) (lf 4899512325) (lf 8389533805)) (node (node (lf 12483543195) (lf 3539277) (lf 12483543195) (lf 12483543195)) (node (lf 134702859460773) (lf 109964048269376) (lf 134702859460773) (lf 134702859460773)) (lf 14027448463) (lf 66528305913909)) (node (node (lf 53330676293649) (lf 3309943) (lf 53330676293649) (lf 53330676293649)) (lf 136902151184553) (lf 135254830153878) (lf 9445872510601273245884))) (node (node (node (lf 42333143932933) (lf 3490053) (lf 42333143932933) (lf 42333143932933)) (node (lf 12483657899) (lf 105563317338136) (lf 12483657899) (lf 12483657899)) (lf 106115691372719) (lf 141302345490593)) (node (node (lf 46732801187861) (lf 3522861) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 11543412780) (lf 106114751783085) (lf 106114751783085)) (lf 99135754527527676485861384) (lf 131957301805228)) (node (node (lf 8117288054694580748428) (lf 3424597) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 93696104730989123407855654) (lf 139651399532616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 53331750395921) (lf 2040055)) (node (node (lf 106113677893777) (lf 3539325) (lf 106113677893777) (lf 106113677893777)) (lf 105015911276715) (lf 16711950553) (lf 140203773386943)))) (node (node (node (node (lf 2483200005) (lf 70926621089889) (lf 2483200005) (lf 2483200005)) (node (lf 3557138469) (lf 10469212164) (lf 3557138469) (lf 3557138469)) (lf 68723839311925) (lf 12839366271999003951132)) (node (node (lf 10671497359) (lf 3277077) (lf 10671497359) (lf 10671497359)) (node (lf 61027123585063) (lf 10469670940) (lf 61027123585063) (lf 61027123585063)) (lf 70922862567473) (lf 1908903)) (node (node (lf 12282224791) (lf 3309885) (lf 12282224791) (lf 12282224791)) (node (lf 8855301943827497320616) (lf 105565196386356) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 6241755149) (lf 62129856946225)) (node (node (lf 122608365609119) (lf 3539297) (lf 122608365609119) (lf 122608365609119)) (node (lf 35737953542185) (lf 138553498501216) (lf 35737953542185) (lf 35737953542185)) (lf 132506252353741) (lf 141303956185305))) (node (node (node (lf 40133852209157) (lf 141304224751809) (lf 40133852209157) (lf 40133852209157)) (node (lf 1384615) (lf 17046683652) (lf 1384615) (lf 1384615)) (lf 139100906021021) (lf 1576329145255452702)) (node (node (lf 44532435656717) (lf 3391773) (lf 44532435656717) (lf 44532435656717)) (node (lf 8781505959783715651750) (lf 123155906297886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 141300197695649) (lf 13282196226605859799080)) (node (node (lf 6789122479188201341064) (lf 3424585) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93091568025198314593222676) (lf 131953610063926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6376005711) (lf 9445818464107210014928)) (node (node (lf 35736342749201) (lf 3375473) (lf 35736342749201) (lf 35736342749201)) (lf 106115288719513) (lf 7852499029) (lf 2072701))) (node (node (node (lf 110511187435657) (lf 3227907) (lf 110511187435657) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 131951059927056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356146207) (lf 70925010313249)) (node (node (lf 7674638247921714299016) (lf 3424553) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737416605737) (lf 131952670539816) (lf 35737416605737) (lf 35737416605737)) (lf 5704818693) (lf 68727060930605)) (node (node (lf 51129505521685) (lf 3490127) (lf 51129505521685) (lf 51129505521685)) (node (lf 9002857885867424759972) (lf 123158187999296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1071978771065200782) (lf 13724936103172250435636)) (node (node (lf 88521357631633) (lf 3424633) (lf 88521357631633) (lf 88521357631633)) (lf 9150449853405433594024) (lf 53332287332377) (lf 115457138711704186634747998))) (node (node (node (lf 9887797121271134789636) (lf 3383707) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 59926672416781) (lf 10201235480) (lf 59926672416781) (lf 59926672416781)) (lf 140200686117039) (lf 9445746397716005191840)) (node (node (lf 10470228117) (lf 3522863) (lf 10470228117) (lf 10470228117)) (node (lf 97318524493969) (lf 138550008840236) (lf 97318524493969) (lf 97318524493969)) (lf 1044949476249731208) (lf 62129856700463)) (node (node (lf 8117414157133615890572) (lf 3178841) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7010591510958326464662) (lf 136353133035596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 62127843385361) (lf 17114783927)) (node (node (lf 123705863905425) (lf 3539327) (lf 123705863905425) (lf 123705863905425)) (lf 138001528610971) (lf 16711884953) (lf 70927023841401)))) (node (node (node (node (lf 1171593) (lf 141304359002361) (lf 1171593) (lf 1171593)) (node (lf 11544101029) (lf 11677319172) (lf 11544101029) (lf 11544101029)) (lf 33538661785629) (lf 123709890863261)) (node (node (lf 113811198713999) (lf 3277079) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957880799342247591950) (lf 138548935098396) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 96718788228421268288241712) (lf 135255904026790)) (node (node (lf 31338296188937) (lf 3440961) (lf 31338296188937) (lf 31338296188937)) (node (lf 32439284441139) (lf 12080283700) (lf 32439284441139) (lf 32439284441139)) (lf 14832771277) (lf 70926084153425)) (node (node (lf 8191075032088930599054) (lf 3506533) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 66524279119913) (lf 139654083887216) (lf 66524279119913) (lf 66524279119913)) (lf 123709085524113) (lf 9445854497302812360920))) (node (node (node (lf 40134926016521) (lf 141303956250849) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499303) (lf 92368640737296) (lf 1499303) (lf 1499303)) (lf 106115557073053) (lf 15101321375)) (node (node (lf 82209907429028706310520840) (lf 3473695) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 8781505959233624260750) (lf 139648580960286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9445602264933595480224) (lf 16712016073)) (node (node (lf 7969822190145161576584) (lf 3162443) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 134702322573461) (lf 105565599039546) (lf 134702322573461) (lf 134702322573461)) (lf 7449731143) (lf 9445818464106941382832)) (node (node (lf 35736342732825) (lf 3482023) (lf 35736342732825) (lf 35736342732825)) (lf 136901614297241) (lf 7852433429) (lf 68726792364093))) (node (node (node (lf 1155085) (lf 3326211) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034123400) (lf 85772107743256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 34638307647519) (lf 106390194929471084095537184)) (node (node (lf 1220629) (lf 3162411) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 95669054717996) (lf 62126769446957) (lf 62126769446957)) (lf 21878079559) (lf 7315497005)) (node (node (lf 51131384569869) (lf 3342673) (lf 51131384569869) (lf 51131384569869)) (node (lf 1499191) (lf 139650862661696) (lf 1499191) (lf 1499191)) (lf 44535523123217) (lf 16913440948)) (node (node (lf 106113677910169) (lf 3539321) (lf 106113677910169) (lf 106113677910169)) (lf 1531963) (lf 66526963769417) (lf 115457138711701987074490430))) (node (node (node (lf 112711552966797) (lf 3244301) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307602444) (lf 138548666662936) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 105015642808479) (lf 893033)) (node (node (lf 30238650343447) (lf 3277107) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849681) (lf 102266258800686) (lf 132503030849681) (lf 132503030849681)) (lf 647245) (lf 17114734831)) (node (node (lf 34636696870935) (lf 3244381) (lf 34636696870935) (lf 34636696870935)) (node (lf 9076653868811560468630) (lf 123159127523406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 101553901283135817486237712) (lf 66528440393785)) (node (node (lf 8264866511433774596240) (lf 9297942734051098345516) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 138001260044443) (lf 1117015867454455960) (lf 70927023808625))))) (node (node (node (node (node (lf 872488965) (lf 70927023611969) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 927851480038883400) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026797) (lf 68725987057741)) (node (node (lf 25840603766799) (lf 3260687) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 95667980976156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9371810785588751483038) (lf 892997)) (node (node (lf 100615985504407) (lf 3506485) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607917) (lf 11677630510) (lf 132504104607917) (lf 132504104607917)) (lf 5436448837) (lf 17114718415)) (node (node (lf 86441664369572614550798350) (lf 3318163) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 66524279136309) (lf 15033172052) (lf 66524279136309) (lf 66524279136309)) (lf 114912858284177) (lf 113643749955258445950943288))) (node (node (node (lf 1368215) (lf 141304358969569) (lf 1368215) (lf 1368215)) (node (lf 161631833489447) (lf 13422362628) (lf 161631833489447) (lf 161631833489447)) (lf 95509714816837451367415836) (lf 1826911)) (node (node (lf 927837191354318991) (lf 3424537) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 131403519221931) (lf 98966650126366) (lf 131403519221931) (lf 131403519221931)) (lf 106115691323553) (lf 8121032777)) (node (node (lf 84628054252200188107210760) (lf 3162439) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1482805) (lf 139650057355316) (lf 1482805) (lf 1482805)) (lf 13758931085) (lf 111225898279995991998988336)) (node (node (lf 18144022470681) (lf 3244397) (lf 18144022470681) (lf 18144022470681)) (lf 66524279021593) (lf 8855446076609772716176) (lf 9445854496202495295672))) (node (node (node (lf 10268844169) (lf 9482770506747171700928) (lf 10268844169) (lf 10268844169)) (node (lf 89464347826474012186542088) (lf 102264245534736) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 139100905971869) (lf 17114587295)) (node (node (lf 114909770817679) (lf 3162407) (lf 114909770817679) (lf 114909770817679)) (node (lf 62125695688749) (lf 102265856147496) (lf 62125695688749) (lf 62125695688749)) (lf 42336097181701) (lf 136904835670185)) (node (node (lf 155035032076315) (lf 3391821) (lf 155035032076315) (lf 155035032076315)) (node (lf 134702591025317) (lf 131953878499386) (lf 134702591025317) (lf 134702591025317)) (lf 100949364644900102929432590) (lf 68727597867061)) (node (node (lf 35736342700049) (lf 3211639) (lf 35736342700049) (lf 35736342700049)) (lf 136901614280873) (lf 2023647) (lf 9445872513900345000124))) (node (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (node (lf 163831125229611) (lf 98966247473176) (lf 163831125229611) (lf 163831125229611)) (lf 106115691405487) (lf 123710025212065)) (node (node (lf 46732801155093) (lf 3440941) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446929) (lf 109962706092076) (lf 62126769446929) (lf 62126769446929)) (lf 99135754491495030974873608) (lf 139104127393965)) (node (node (lf 86322065875085) (lf 3293523) (lf 86322065875085) (lf 86322065875085)) (node (lf 65425170161687) (lf 131954818023496) (lf 65425170161687) (lf 65425170161687)) (lf 62127843418185) (lf 205617131085878)) (node (node (lf 88521223381137) (lf 3391869) (lf 88521223381137) (lf 88521223381137)) (lf 94905178124557991190806554) (lf 12691792317210304249880) (lf 141304358887615)))) (node (node (node (node (lf 1409392645) (lf 70926889525345) (lf 1409392645) (lf 1409392645)) (node (lf 3557105701) (lf 8855446074954330406990) (lf 3557105701) (lf 3557105701)) (lf 68723570860077) (lf 51132995575837)) (node (node (lf 1216014782356914191) (lf 3457297) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1433647) (lf 109961632350236) (lf 1433647) (lf 1433647)) (lf 35738356260897) (lf 13134604257418583506980)) (node (node (lf 12282175639) (lf 3391803) (lf 12282175639) (lf 12282175639)) (node (lf 132503030800529) (lf 138550143057966) (lf 132503030800529) (lf 132503030800529)) (lf 6241755205) (lf 1144046262788145326)) (node (node (lf 122606352326811) (lf 3473761) (lf 122606352326811) (lf 122606352326811)) (node (lf 31339772715033) (lf 17046683732) (lf 31339772715033) (lf 31339772715033)) (lf 123709085556937) (lf 113643749955257345633878072))) (node (node (node (lf 22541129293829) (lf 141304358772929) (lf 22541129293829) (lf 22541129293829)) (node (lf 11745435815) (lf 16107044868) (lf 11745435815) (lf 11745435815)) (lf 103916399665309) (lf 69825364353055)) (node (node (lf 44531361898509) (lf 3162395) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015105904783) (lf 112160789856286) (lf 105015105904783) (lf 105015105904783)) (lf 106115557171361) (lf 66528037642281)) (node (node (lf 119307817394313) (lf 3342663) (lf 119307817394313) (lf 119307817394313)) (node (lf 93089501971846011145191444) (lf 113261912113206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8707854109071898083468) (lf 141303419347121)) (node (node (lf 18144022437905) (lf 3211631) (lf 18144022437905) (lf 18144022437905)) (lf 101717107974297) (lf 7852466261) (lf 17047716091))) (node (node (node (lf 13490135177) (lf 3187075) (lf 13490135177) (lf 13490135177)) (node (lf 128105521225897) (lf 113259361976336) (lf 128105521225897) (lf 128105521225897)) (lf 35738356211759) (lf 70925010329693)) (node (node (lf 114910844559497) (lf 3326247) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416622097) (lf 113260972589096) (lf 35737416622097) (lf 35737416622097)) (lf 5704884293) (lf 7584194637)) (node (node (lf 1286173) (lf 3359055) (lf 1286173) (lf 1286173)) (node (lf 134702859460757) (lf 112163071557696) (lf 134702859460757) (lf 134702859460757)) (lf 16040845519) (lf 8389566549)) (node (node (lf 87045020344130017658339344) (lf 3342711) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136902151184537) (lf 1777753) (lf 2089087))) (node (node (node (lf 42334217674757) (lf 3514795) (lf 42334217674757) (lf 42334217674757)) (node (lf 12483674283) (lf 109961363914776) (lf 12483674283) (lf 12483674283)) (lf 106115691372703) (lf 141302345474209)) (node (node (lf 46732801122309) (lf 3359023) (lf 46732801122309) (lf 46732801122309)) (node (lf 97318524526737) (lf 123156845821996) (lf 97318524526737) (lf 97318524526737)) (lf 128107132035209) (lf 1957999)) (node (node (lf 8117414157133615939732) (lf 3473749) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 93696104730989123407757334) (lf 13690896460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 62127843418129) (lf 16712130743)) (node (node (lf 123705863938193) (lf 3359103) (lf 123705863938193) (lf 123705863938193)) (lf 138001528610995) (lf 15101272217) (lf 9445881521099734106334)))) (node (node (node (node (lf 4630683653) (lf 70926621089857) (lf 4630683653) (lf 4630683653)) (node (lf 3020201989) (lf 10603446276) (lf 3020201989) (lf 3020201989)) (lf 35738221912093) (lf 12839492374438441746460)) (node (node (lf 11745239183) (lf 3162391) (lf 11745239183) (lf 11745239183)) (node (lf 61026049777679) (lf 123155772080156) (lf 61026049777679) (lf 61026049777679)) (lf 70922862567457) (lf 2023663)) (node (node (lf 1499287) (lf 3350935) (lf 1499287) (lf 1499287)) (node (lf 8855234388183685070992) (lf 109963242962996) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315496973) (lf 70926084186193)) (node (node (lf 105014032031887) (lf 3391845) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953542169) (lf 139653010145376) (lf 35737953542169) (lf 35737953542169)) (lf 123709085556881) (lf 141303956185273))) (node (node (node (lf 40134925950981) (lf 141304224686305) (lf 40134925950981) (lf 40134925950981)) (node (lf 12282355879) (lf 83572547584016) (lf 12282355879) (lf 12282355879)) (lf 106115557138605) (lf 1576329145188204574)) (node (node (lf 26940249612297) (lf 3473693) (lf 26940249612297) (lf 26940249612297)) (node (lf 8781442908838841073806) (lf 131951999451166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 7121298999747529801888) (lf 16712081641)) (node (node (lf 7969714099905612644488) (lf 3457353) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101716973740197) (lf 136351656640566) (lf 101716973740197) (lf 101716973740197)) (lf 7449747535) (lf 9445818464107210014896)) (node (node (lf 53328528793617) (lf 3408241) (lf 53328528793617) (lf 53328528793617)) (lf 136902151184567) (lf 6241820693) (lf 70926889492573))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118009301034123428) (lf 136349106503696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823350956079) (lf 70925010214945)) (node (node (lf 7674638256168252850316) (lf 3457321) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 26941055115281) (lf 136350717116456) (lf 26941055115281) (lf 26941055115281)) (lf 13691846853) (lf 62129722466349)) (node (node (lf 33537319477261) (lf 3539279) (lf 33537319477261) (lf 33537319477261)) (node (lf 9002857885867424759956) (lf 131954281152576) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1712209) (lf 139104933028021)) (node (node (lf 106113677910173) (lf 3449251) (lf 106113677910173) (lf 106113677910173)) (lf 9150449853405433594008) (lf 66526426865737) (lf 115457138711704186634747966))) (node (node (node (lf 95118293082253) (lf 3178761) (lf 95118293082253) (lf 95118293082253)) (node (lf 59927477723149) (lf 123155503644696) (lf 59927477723149) (lf 59927477723149)) (lf 140200686117023) (lf 9445746397716005126304)) (node (node (lf 12080840853) (lf 3244337) (lf 12080840853) (lf 12080840853)) (node (lf 132503030849705) (lf 139649520484396) (lf 132503030849705) (lf 132503030849705)) (lf 1044953874296242312) (lf 69826438094895)) (node (node (lf 1302559) (lf 3211609) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925158) (lf 138552156323916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 62128917192721) (lf 17114783927)) (node (node (lf 123708011454617) (lf 7600878299267658596380) (lf 123708011454617) (lf 123708011454617)) (lf 102816351084699) (lf 136904298930377) (lf 70927023841393)))) (node (node (node (node (lf 1237129) (lf 141304359002353) (lf 1237129) (lf 1237129)) (node (lf 12080971941) (lf 12080021508) (lf 12080971941) (lf 12080971941)) (lf 68723570810925) (lf 139103322218653)) (node (node (lf 11745353871) (lf 3293463) (lf 11745353871) (lf 11745353871)) (node (lf 91277957943850287122169870) (lf 139648446742556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 96718788228421268288241696) (lf 1908841)) (node (node (lf 84626873552489231146975240) (lf 3473729) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 168229171806259) (lf 123157382692916) (lf 168229171806259) (lf 168229171806259)) (lf 15906513101) (lf 70926084153393)) (node (node (lf 8191210140627843104918) (lf 3539301) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279119897) (lf 138555109113976) (lf 66524279119897) (lf 66524279119897)) (lf 132505178546321) (lf 9445854497302812360888))) (node (node (node (lf 40134926082057) (lf 141303956250817) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 94567664025616) (lf 1384489) (lf 1384489)) (lf 139101174472877) (lf 123710025097375)) (node (node (lf 82209907429036952849072140) (lf 3490079) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1450033) (lf 94569274638376) (lf 1450033) (lf 1450033)) (lf 9445602263833815416992) (lf 16712016041)) (node (node (lf 7969822190145161560200) (lf 3195211) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447589) (lf 109963645616186) (lf 103916265447589) (lf 103916265447589)) (lf 5302181903) (lf 9445818463007429755056)) (node (node (lf 53328528777241) (lf 3506545) (lf 53328528777241) (lf 53328528777241)) (lf 106115288703145) (lf 102762974726248130400518164) (lf 114852675792886373586534460))) (node (node (node (lf 15944059559941) (lf 3350935) (lf 15944059559941) (lf 15944059559941)) (node (lf 8560118009301034107016) (lf 86871619387416) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823216672815) (lf 106390194929471084095471648)) (node (node (lf 15944596496389) (lf 3244331) (lf 15944596496389) (lf 15944596496389)) (node (lf 62125695672337) (lf 98967589650476) (lf 62125695672337) (lf 62125695672337)) (lf 21878128711) (lf 13429788193594314162220)) (node (node (lf 85835946946058649289785356) (lf 3162451) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 34638441930791) (lf 112163608428616) (lf 34638441930791) (lf 34638441930791)) (lf 62128917192783) (lf 2023543)) (node (node (lf 123705863954585) (lf 3162491) (lf 123705863954585) (lf 123705863954585)) (lf 67624059232307) (lf 53332287234073) (lf 141304358985967))) (node (node (node (lf 112160656195725) (lf 3260685) (lf 112160656195725) (lf 112160656195725)) (node (lf 95119232770189) (lf 139648178307096) (lf 95119232770189) (lf 95119232770189)) (lf 140200551833775) (lf 958569)) (node (node (lf 152834129723415) (lf 3309875) (lf 152834129723415) (lf 152834129723415)) (node (lf 106114751766697) (lf 105564793733166) (lf 106114751766697) (lf 106114751766697)) (lf 22146564172) (lf 16175194319)) (node (node (lf 52228882915351) (lf 3277149) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515577) (lf 131955220676686) (lf 1515577) (lf 1515577)) (lf 101553901350691461298487312) (lf 70926621122665)) (node (node (lf 8265006124671624773784) (lf 9298059827641410191404) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 9224227824150620029098) (lf 1810525) (lf 70927023808609))))) (node (node (node (node (node (lf 1409359877) (lf 70926889590897) (lf 1409359877) (lf 1409359877)) (node (lf 24741763391493) (lf 8855365006862502707272) (lf 24741763391493) (lf 24741763391493)) (lf 35738222026781) (lf 53332555702301)) (node (node (lf 43432789811215) (lf 3375377) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707709976289488486540) (lf 98966515908636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9371810785588483047582) (lf 892965)) (node (node (lf 10671562903) (lf 3522869) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833297) (lf 123156980039726) (lf 132503030833297) (lf 132503030833297)) (lf 6241787981) (lf 17114718383)) (node (node (lf 86441664369572614550765582) (lf 3375457) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35737953558569) (lf 16107044948) (lf 35737953558569) (lf 35737953558569)) (lf 132506252353743) (lf 113643749955258445950812216))) (node (node (node (lf 91269532598408) (lf 141304358969537) (lf 91269532598408) (lf 91269532598408)) (node (lf 161631833538599) (lf 13825064964) (lf 161631833538599) (lf 161631833538599)) (lf 106115557187757) (lf 69825498701903)) (node (node (lf 1187857) (lf 3473689) (lf 1187857) (lf 1187857)) (node (lf 105015240155279) (lf 100066161770526) (lf 105015240155279) (lf 105015240155279)) (lf 141300197744817) (lf 8121032745)) (node (node (lf 84628054252200188107194376) (lf 3211591) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33538930286629) (lf 105565330604086) (lf 33538930286629) (lf 33538930286629)) (lf 15906611405) (lf 111225898279995991730552880)) (node (node (lf 18144022470673) (lf 3260781) (lf 18144022470673) (lf 18144022470673)) (lf 94300641436780481776877592) (lf 2768980) (lf 2056315))) (node (node (node (lf 11342585993) (lf 9482770506747171569856) (lf 11342585993) (lf 11342585993)) (node (lf 89464347826477860678582280) (lf 105562780467216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 139100905906333) (lf 140202699514015)) (node (node (lf 114910844559503) (lf 3211559) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737416622121) (lf 105564391079976) (lf 35737416622121) (lf 35737416622121)) (lf 5704851525) (lf 1117024664621220008)) (node (node (lf 102815008792731) (lf 3440973) (lf 102815008792731) (lf 102815008792731)) (node (lf 134702591025301) (lf 136351925076026) (lf 134702591025301) (lf 134702591025301)) (lf 14966989007) (lf 8121131093)) (node (node (lf 53328528744465) (lf 3228023) (lf 53328528744465) (lf 53328528744465)) (lf 136901614280857) (lf 1826967) (lf 9445872513899808129212))) (node (node (node (lf 42334217707533) (lf 3457285) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816082665643) (lf 100065759117336) (lf 102816082665643) (lf 102816082665643)) (lf 106115691405471) (lf 141302345490641)) (node (node (lf 29139004465157) (lf 3457325) (lf 29139004465157) (lf 29139004465157)) (node (lf 91880723694654925561987088) (lf 112161729380396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135754527523827993837576) (lf 138554573168844)) (node (node (lf 121506572230805) (lf 3342675) (lf 121506572230805) (lf 121506572230805)) (node (lf 65424633159703) (lf 136352864600136) (lf 65424633159703) (lf 65424633159703)) (lf 44535388905489) (lf 17114800375)) (node (node (lf 106113677893785) (lf 3416479) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559987) (lf 12691900407449987383320) (lf 141304358756543)))) (node (node (node (node (lf 2483134469) (lf 70926889525313) (lf 2483134469) (lf 2483134469)) (node (lf 2751766533) (lf 9663807492) (lf 2751766533) (lf 2751766533)) (lf 35738221977645) (lf 68725718556701)) (node (node (lf 1216014783430656015) (lf 3490065) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 61026049810471) (lf 112160655638556) (lf 61026049810471) (lf 61026049810471)) (lf 70922862583869) (lf 1958121)) (node (node (lf 12282224791) (lf 3195197) (lf 12282224791) (lf 12282224791)) (node (lf 132504104607889) (lf 139649654702126) (lf 132504104607889) (lf 132504104607889)) (lf 5167947789) (lf 1974385)) (node (node (lf 105014166282383) (lf 3490145) (lf 105014166282383) (lf 105014166282383)) (node (lf 66524279136297) (lf 131956428636256) (lf 66524279136297) (lf 66524279136297)) (lf 132505178579145) (lf 141303956299961))) (node (node (node (lf 40133315338245) (lf 141304224751857) (lf 40133315338245) (lf 40133315338245)) (node (lf 12282306727) (lf 16643981316) (lf 12282306727) (lf 12282306727)) (lf 139100906021045) (lf 1576329145255452750)) (node (node (lf 26940249612303) (lf 3244315) (lf 26940249612303) (lf 26940249612303)) (node (lf 131403384971407) (lf 113260301500446) (lf 131403384971407) (lf 131403384971407)) (lf 106115288670369) (lf 62129453998121)) (node (node (lf 119309428072601) (lf 3375433) (lf 119309428072601) (lf 119309428072601)) (node (lf 93091568025198314593337380) (lf 12214501430) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1695823) (lf 141303419314385)) (node (node (lf 35736342749209) (lf 3244399) (lf 35736342749209) (lf 35736342749209)) (lf 136901614297269) (lf 5973385237) (lf 16913490106))) (node (node (node (lf 13490266249) (lf 3195139) (lf 13490266249) (lf 13490266249)) (node (lf 128104984289417) (lf 9664364560) (lf 128104984289417) (lf 128104984289417)) (lf 35738356211743) (lf 70925010313297)) (node (node (lf 6493974569610265067656) (lf 3375401) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 62126769446959) (lf 11274977320) (lf 62126769446959) (lf 62126769446959)) (lf 46734412128261) (lf 7584194605)) (node (node (lf 33537051025421) (lf 3440975) (lf 33537051025421) (lf 33537051025421)) (node (lf 134702322458773) (lf 113262583201856) (lf 134702322458773) (lf 134702322458773)) (lf 14966972559) (lf 8389566517)) (node (node (lf 87046201075363972919820312) (lf 3375481) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 136901614182553) (lf 53332287332425) (lf 69827243729007))) (node (node (node (lf 9887797112474236461060) (lf 3522821) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1417261) (lf 112160387203096) (lf 1417261) (lf 1417261)) (lf 140200686117047) (lf 9445746397716005191888)) (node (node (lf 10182836931263069331460) (lf 3440943) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 132503030849709) (lf 131952938975276) (lf 132503030849709) (lf 132503030849709)) (lf 1044953874766045380) (lf 69826572574799)) (node (node (lf 8117414157133615939724) (lf 3490133) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 135802505339063) (lf 123158993305676) (lf 135802505339063) (lf 135802505339063)) (lf 62128917192777) (lf 16712130743)) (node (node (lf 123708011454621) (lf 3383707) (lf 123708011454621) (lf 123708011454621)) (lf 105015911211163) (lf 16711885001) (lf 9445881518900173848766)))) (node (node (node (node (lf 4630814725) (lf 70926620958785) (lf 4630814725) (lf 4630814725)) (node (lf 3557072901) (lf 11274616836) (lf 3557072901) (lf 3557072901)) (lf 68723839311917) (lf 12839492372788570325020)) (node (node (lf 13892722831) (lf 3211543) (lf 13892722831) (lf 13892722831)) (node (lf 91276186993368266130636814) (lf 131951865233436) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 70922862469153) (lf 1958055)) (node (node (lf 1253401) (lf 3375425) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497287824) (lf 112162266251316) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 100344827939109294114897932) (lf 70926084186161)) (node (node (lf 122606218076303) (lf 3424613) (lf 122606218076303) (lf 122606218076303)) (node (lf 66524816023605) (lf 136355548954736) (lf 66524816023605) (lf 66524816023605)) (lf 132505178579089) (lf 141303956054201))) (node (node (node (lf 22541666230281) (lf 141304224686273) (lf 22541666230281) (lf 22541666230281)) (node (lf 12282355879) (lf 85771570872336) (lf 12282355879) (lf 12282355879)) (lf 106115557138589) (lf 15101321423)) (node (node (lf 82208726765350394861289480) (lf 3490077) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8781505959783715651726) (lf 136350046027806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9445602264933595545776) (lf 16175145161)) (node (node (lf 7969822190145161576596) (lf 3490121) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 99517816152213) (lf 138550679928886) (lf 99517816152213) (lf 99517816152213)) (lf 5436465167) (lf 8892402629997261095088)) (node (node (lf 53330676293663) (lf 3441009) (lf 53330676293663) (lf 53330676293663)) (lf 101717107875993) (lf 7852433477) (lf 70926889492541))) (node (node (node (lf 110512261243017) (lf 3260675) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 138548129792016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823350956063) (lf 106390194929471084095537232)) (node (node (lf 7674638256168252850312) (lf 3506473) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 62125695672361) (lf 138549740404776) (lf 62125695672361) (lf 62125695672361)) (lf 1638597) (lf 8389501005)) (node (node (lf 51129505521677) (lf 3178833) (lf 51129505521677) (lf 51129505521677)) (node (lf 9002839869819446395028) (lf 136352327729216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53331750412361) (lf 16913465589)) (node (node (lf 123705863954589) (lf 3473785) (lf 123705863954589) (lf 123705863954589)) (lf 9150449853405433495704) (lf 48933972287513) (lf 115457138711704186634616894))) (node (node (node (lf 112710479126669) (lf 3178765) (lf 112710479126669) (lf 112710479126669)) (node (lf 90673421238059478307651620) (lf 131951596797976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 105015911309487) (lf 9445746397715736690848)) (node (node (lf 12080873621) (lf 3309873) (lf 12080873621) (lf 12080873621)) (node (lf 106114751783057) (lf 98967723868206) (lf 106114751783057) (lf 106114751783057)) (lf 1044953874766045320) (lf 1648386740367253550)) (node (node (lf 52229017165839) (lf 3227993) (lf 52229017165839) (lf 52229017165839)) (node (lf 9076626847213796245654) (lf 139651667968076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 101553901350691461298487368) (lf 2023607)) (node (node (lf 123708011454609) (lf 927827290783072284) (lf 123708011454609) (lf 123708011454609)) (lf 138001260109995) (lf 123709622395033) (lf 70927023841377)))) (node (node (node (node (lf 1368201) (lf 141304359002337) (lf 1368201) (lf 1368201)) (node (lf 12081004709) (lf 12214255620) (lf 12081004709) (lf 12081004709)) (lf 68723570810909) (lf 139103053652125)) (node (node (lf 13892837519) (lf 3326231) (lf 13892837519) (lf 13892837519)) (node (lf 91277957943850287122137102) (lf 92369580261406) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 96718788228421268288176160) (lf 8121098345)) (node (node (lf 84628054144109948558278664) (lf 3506497) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 102816619602099) (lf 131953475846196) (lf 102816619602099) (lf 102816619602099)) (lf 14027432077) (lf 111225898279995991999184976)) (node (node (lf 8191210140627843072142) (lf 3178857) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35737953443865) (lf 139654620758136) (lf 35737953443865) (lf 35737953443865)) (lf 132506252353681) (lf 9445854497302812229816))) (node (node (node (lf 9740061028098951421956) (lf 141303956119745) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 89462576903014139050622984) (lf 95667175669776) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 139101174472861) (lf 140202833862815)) (node (node (lf 82209907429036952849072136) (lf 3522847) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 26941189365801) (lf 95668786282536) (lf 26941189365801) (lf 26941189365801)) (lf 1613893) (lf 15638012073)) (node (node (lf 1269787) (lf 3244363) (lf 1269787) (lf 1269787)) (node (lf 103916265447573) (lf 113262180548666) (lf 103916265447573) (lf 103916265447573)) (lf 7449862223) (lf 2007157)) (node (node (lf 35736342732817) (lf 3539313) (lf 35736342732817) (lf 35736342732817)) (lf 106115288703129) (lf 1827033) (lf 139105067245789))) (node (node (node (lf 24740152582149) (lf 3391749) (lf 24740152582149) (lf 24740152582149)) (node (lf 1400875) (lf 92369177608216) (lf 1400875) (lf 1400875)) (lf 69823216672799) (lf 106390194929471083827036192)) (node (node (lf 46731190542357) (lf 3326251) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416572945) (lf 100067101294636) (lf 35737416572945) (lf 35737416572945)) (lf 1646665) (lf 139104396091597)) (node (node (lf 85837127537679366701088780) (lf 3195219) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 31339772698647) (lf 113263120072776) (lf 31339772698647) (lf 31339772698647)) (lf 53331750412305) (lf 69827109511223)) (node (node (lf 106113677910161) (lf 3187075) (lf 106113677910161) (lf 106113677910161)) (lf 67624059232299) (lf 66526963769369) (lf 141304358985951))) (node (node (node (lf 112161729937549) (lf 3293453) (lf 112161729937549) (lf 112161729937549)) (node (lf 130303739125901) (lf 86871887822876) (lf 130303739125901) (lf 130303739125901)) (lf 140200551833759) (lf 860229)) (node (node (lf 152835740336151) (lf 3391797) (lf 152835740336151) (lf 152835740336151)) (node (lf 97318390276241) (lf 109962840309806) (lf 97318390276241) (lf 97318390276241)) (lf 1695949) (lf 16175194287)) (node (node (lf 86440483642843358226989070) (lf 3342685) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 35737953558581) (lf 136353267253326) (lf 35737953558581) (lf 35737953558581)) (lf 101553901350691461164236816) (lf 70926621122617)) (node (node (lf 8265006124671624773776) (lf 927836086876094508) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9224218816401005428890) (lf 53332555767885) (lf 70927023808577))))) (node (node (node (node (node (lf 2483101701) (lf 70926889590881) (lf 2483101701) (lf 2483101701)) (node (lf 3020234789) (lf 1008919572671791182) (lf 3020234789) (lf 3020234789)) (lf 33539064504365) (lf 68725987057693)) (node (node (lf 43433863553039) (lf 3408145) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707709974640019669132) (lf 100066027552796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1581121) (lf 958533)) (node (node (lf 12282175639) (lf 3359031) (lf 12282175639) (lf 12282175639)) (node (lf 106114751733905) (lf 131953073193006) (lf 106114751733905) (lf 106114751733905)) (lf 7315529805) (lf 16040714415)) (node (node (lf 86441664369572064459407374) (lf 3408225) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35737953558553) (lf 16643981396) (lf 35737953558553) (lf 35737953558553)) (lf 123709085573265) (lf 113643491687329514818043960))) (node (node (node (lf 1122313) (lf 141304358904033) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 688132) (lf 100617059377319) (lf 100617059377319)) (lf 106115557187741) (lf 53332689936415)) (node (node (lf 18143082831885) (lf 3490073) (lf 18143082831885) (lf 18143082831885)) (node (lf 131404458762415) (lf 105563719991326) (lf 131404458762415) (lf 131404458762415)) (lf 141300197744801) (lf 7047028777)) (node (node (lf 88520954912905) (lf 3227975) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538930286613) (lf 109963377180726) (lf 33538930286613) (lf 33538930286613)) (lf 14832738445) (lf 111225898279994892218925104)) (node (node (lf 35736342749213) (lf 3309933) (lf 35736342749213) (lf 35736342749213)) (lf 106115288719541) (lf 6241853525) (lf 207816020156474))) (node (node (node (lf 13490069641) (lf 9482770504547611443392) (lf 13490069641) (lf 13490069641)) (node (lf 89464347826477860678565896) (lf 109960827043856) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1564735) (lf 1144037465621381278)) (node (node (lf 97317584773261) (lf 3227943) (lf 97317584773261) (lf 97317584773261)) (node (lf 26941189333009) (lf 109962437656616) (lf 26941189333009) (lf 26941189333009)) (lf 46734143692805) (lf 1941613)) (node (node (lf 12483526811) (lf 3490125) (lf 12483526811) (lf 12483526811)) (node (lf 103915996881045) (lf 139650460008506) (lf 103915996881045) (lf 103915996881045)) (lf 16040730831) (lf 8121131061)) (node (node (lf 53330676293657) (lf 3252619) (lf 53330676293657) (lf 53330676293657)) (lf 106115288604825) (lf 2023575) (lf 9335178535360133824700))) (node (node (node (lf 24740957888517) (lf 3482023) (lf 24740957888517) (lf 24740957888517)) (node (lf 11678351531) (lf 102264782405656) (lf 11678351531) (lf 11678351531)) (lf 140200686117051) (lf 123710025113761)) (node (node (lf 46731190509573) (lf 3506477) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318524526761) (lf 113261241024556) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485877768) (lf 138554573168812)) (node (node (lf 6936696433977169445004) (lf 3391829) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 93694038668630720082395158) (lf 138551887888456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 62128917192781) (lf 17114800375)) (node (node (lf 123705863938201) (lf 3441021) (lf 123705863938201) (lf 123705863938201)) (lf 103916399648923) (lf 15101272265) (lf 140204578824415)))) (node (node (node (node (lf 4630618117) (lf 70926889394241) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338053) (lf 10200743940) (lf 29140078338053) (lf 29140078338053)) (lf 35738221977629) (lf 68725718491165)) (node (node (lf 1216014783430770703) (lf 3522833) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 61026049810447) (lf 113260167282716) (lf 61026049810447) (lf 61026049810447)) (lf 35738221944865) (lf 2023657)) (node (node (lf 1302679) (lf 3244349) (lf 1302679) (lf 1302679)) (node (lf 7084346957107568115856) (lf 100067638165556) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315628109) (lf 70926084202605)) (node (node (lf 122606352326799) (lf 3514795) (lf 122606352326799) (lf 122606352326799)) (node (lf 66524279136281) (lf 136354475212896) (lf 66524279136281) (lf 66524279136281)) (lf 114912724066449) (lf 136905641238745))) (node (node (node (lf 22541666164741) (lf 141304224751841) (lf 22541666164741) (lf 22541666164741)) (node (lf 12282306727) (lf 16912449540) (lf 12282306727) (lf 12282306727)) (lf 103916399599773) (lf 1576312652513787934)) (node (node (lf 26940249612301) (lf 3293467) (lf 26940249612301) (lf 26940249612301)) (node (lf 131404458745999) (lf 10603888670) (lf 131404458745999) (lf 131404458745999)) (lf 141300197695665) (lf 66527500509225)) (node (node (lf 119309428007049) (lf 3408201) (lf 119309428007049) (lf 119309428007049)) (node (lf 93091568007182266614972436) (lf 123157516910646) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 5436465223) (lf 132506789224625)) (node (node (lf 53328528793625) (lf 3285391) (lf 53328528793625) (lf 53328528793625)) (lf 106115288719529) (lf 6241820741) (lf 17047707834))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160329) (lf 123154966773776) (lf 128105521160329) (lf 128105521160329)) (lf 69823350956087) (lf 53332555735073)) (node (node (lf 7674566190327676371080) (lf 3408169) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 62125695688721) (lf 123156577386536) (lf 62125695688721) (lf 62125695688721)) (lf 5167947781) (lf 68727060930637)) (node (node (lf 18143888187405) (lf 3457359) (lf 18143888187405) (lf 18143888187405)) (node (lf 6936804533563976614036) (lf 12885590080) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16040714383) (lf 7852433461)) (node (node (lf 88521357631641) (lf 3408249) (lf 88521357631641) (lf 88521357631641)) (lf 7084382990303170461848) (lf 66526963769429) (lf 69826975096895))) (node (node (node (lf 9887797121271134814221) (lf 3547567) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 59926672416811) (lf 113259898847256) (lf 59926672416811) (lf 59926672416811)) (lf 106115691307167) (lf 8302034753247350751392)) (node (node (lf 99516339658901) (lf 3457327) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783081) (lf 136350985551916) (lf 106114751783081) (lf 106114751783081)) (lf 972891882211803272) (lf 69826572574767)) (node (node (lf 8117414155484147122316) (lf 3539285) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 135802505322663) (lf 131955086458956) (lf 135802505322663) (lf 135802505322663)) (lf 53331750363153) (lf 2089207)) (node (node (lf 106113677861009) (lf 3473791) (lf 106113677861009) (lf 106113677861009)) (lf 138001528610987) (lf 14564270233) (lf 2105473)))) (node (node (node (node (lf 78582687194285503361908741) (lf 70926084087873) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 99517413531813) (lf 11543085060) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311901) (lf 139103322218701)) (node (node (lf 96217938927759) (lf 3227927) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 136349911810076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 96716463925156082222497824) (lf 2023591)) (node (node (lf 31338296188949) (lf 3408193) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466419) (lf 113261777895476) (lf 1466419) (lf 1466419)) (lf 14027432133) (lf 62129722499121)) (node (node (lf 122608365592731) (lf 3457381) (lf 122608365592731) (lf 122608365592731)) (node (lf 31339638497305) (lf 138554572243056) (lf 31339638497305) (lf 31339638497305)) (lf 132506252353737) (lf 136904835801273))) (node (node (node (lf 40133852274697) (lf 141304224555201) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433767) (lf 86871082516496) (lf 1433767) (lf 1433767)) (lf 139101174472885) (lf 17114603743)) (node (node (lf 82209907356971112272592904) (lf 3359007) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8781505959783715618958) (lf 138549069316126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9445602264933595545760) (lf 16175145129)) (node (node (lf 7969822186296669536392) (lf 3539273) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 134702322573477) (lf 139650191573046) (lf 134702322573477) (lf 134702322573477)) (lf 6375989319) (lf 9445818464107209818288)) (node (node (lf 18143888220177) (lf 3457393) (lf 18143888220177) (lf 18143888220177)) (lf 136901614297257) (lf 5704818709) (lf 70926889361469))) (node (node (node (lf 900812294652559497) (lf 3293443) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8560118005452542083208) (lf 139647641436176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823216705567) (lf 106389051217826615441096736)) (node (node (lf 7674638256168252833928) (lf 3522857) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416605713) (lf 139649252048936) (lf 35737416605713) (lf 35737416605713)) (lf 1671365) (lf 8389500973)) (node (node (lf 51131384602653) (lf 3211601) (lf 51131384602653) (lf 51131384602653)) (node (lf 9002857885867424645268) (lf 138551351017536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 62127843434569) (lf 16645005492)) (node (node (lf 88521357598865) (lf 3506553) (lf 88521357598865) (lf 88521357598865)) (lf 9150449853405299277976) (lf 66526426865689) (lf 115457138711704186097745982))) (node (node (node (lf 112711552868493) (lf 3195149) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421184014633310388236) (lf 136349643374616) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 140200551866551) (lf 9445746396616225063072)) (node (node (lf 1237015) (lf 3162419) (lf 1237015) (lf 1237015)) (node (lf 132504104607919) (lf 100067235512366) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443753096) (lf 1648386740299874350)) (node (node (lf 17044242358287) (lf 3178845) (lf 17044242358287) (lf 17044242358287)) (node (lf 9076653869361651826838) (lf 13825114190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 101553310987325458780586000) (lf 2039929)) (node (node (lf 7084274890716363292816) (lf 9371873816738053865500) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 138001260109979) (lf 136904298930329) (lf 70927023841345)))) (node (node (node (node (lf 1237135) (lf 141304359002305) (lf 1237135) (lf 1237135)) (node (lf 1368103) (lf 12482723844) (lf 1368103) (lf 1368103)) (lf 68723570745373) (lf 138553499295948)) (node (node (lf 13892968591) (lf 3375385) (lf 13892968591) (lf 13892968591)) (node (lf 91277957943849737030778894) (lf 94568603549726) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 96718788228421268019740704) (lf 7584161865)) (node (node (lf 84628054252200188107210772) (lf 3522881) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12483723443) (lf 136351522422836) (lf 12483723443) (lf 12483723443)) (lf 14832738501) (lf 111225898279995991999184944)) (node (node (lf 8191210140077751713934) (lf 3178861) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 66524816023593) (lf 139654889193596) (lf 66524816023593) (lf 66524816023593)) (lf 8855446076609906966728) (lf 9187586568371679461560))) (node (node (node (lf 9740205143287027277828) (lf 141303419248833) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 89464347826477860678582308) (lf 98965710602256) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 103915996946589) (lf 17114587343)) (node (node (lf 82209907429036952849055752) (lf 3277089) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 35737416622125) (lf 98967321215016) (lf 35737416622125) (lf 35737416622125)) (lf 46734412161093) (lf 136905372803273)) (node (node (lf 32437673631771) (lf 3260747) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702859493557) (lf 12482936890) (lf 134702859493557) (lf 134702859493557)) (lf 6375989263) (lf 8389599349)) (node (node (lf 53328528777233) (lf 3178869) (lf 53328528777233) (lf 53328528777233)) (lf 136902151184565) (lf 2023641) (lf 9445872513900345131228))) (node (node (node (lf 42332338626565) (lf 3416479) (lf 42332338626565) (lf 42332338626565)) (node (lf 32438747504683) (lf 94568200896536) (lf 32438747504683) (lf 32438747504683)) (lf 69823216607263) (lf 106390194929469984315408416)) (node (node (lf 29138736029701) (lf 3375405) (lf 29138736029701) (lf 29138736029701)) (node (lf 62126769446953) (lf 102266124582956) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527527676485877828) (lf 139104396091565)) (node (node (lf 85837127663781805736280084) (lf 3227987) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 65424633258007) (lf 13422461000) (lf 65424633258007) (lf 65424633258007)) (lf 62127843434513) (lf 205617131094135)) (node (node (lf 123705863954577) (lf 3219847) (lf 123705863954577) (lf 123705863954577)) (lf 67624059232283) (lf 66526426767385) (lf 141304358953151))) (node (node (node (lf 112161730035853) (lf 3326221) (lf 112161730035853) (lf 112161730035853)) (node (lf 6936768500368374268044) (lf 92369446043676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 140200551768223) (lf 860197)) (node (node (lf 152835740385303) (lf 3424565) (lf 152835740385303) (lf 152835740385303)) (node (lf 132503030833321) (lf 112161863598126) (lf 132503030833321) (lf 132503030833321)) (lf 1687756) (lf 140203907735759)) (node (node (lf 86441664234464075638292494) (lf 3162463) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 31339772813353) (lf 138552290541646) (lf 31339772813353) (lf 31339772813353)) (lf 123709085573321) (lf 66528306077753)) (node (node (lf 8265006124671624741008) (lf 927837186387722286) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1548349) (lf 68725987057749) (lf 70927023743073))))))
set_option maxRecDepth 524288 in
private def p61210 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x318e4f689b097632ec44694c61809a13d262fc4c50ae21a7c62ec4e90e4e316e4988c5993a626d262bc44318ab1d4c3e44c5383d6164c33b4c5186120962627c46b06ed31361e3813898971af4624c4d709e10ac623182e904ca0ac2218c82b0c6e19c20b4c17102d210c40a44c478be20f2c09c4c45911626e448d4c43834a021409f80b7188330940c14c3f93da22da61ec5ed09d930ee45b8c3993da245261bc16902e2109c0a44c358382103c24d83311867245c618c9e511f91b0e3618c2f89e613d428b84d6985b08b41bb4c2b817a30a62a18885184f27b44a54c25916e27b44424c238986017c2748be3016d308605b8be309cd307e05a8535017d30760f68170983719745f880bc98330e7c0158246982f035c00c80d2982b234c609c9b913a9304616f8ba6981709e44438c0993ca2382602c2d717d701745edc0bf17a7005c4438bc393ca21725d7c22f04b12eb62728bab91aa24d64c789348ef32eb43bc49f190de2642458c24717b602f2438c6f910361cc2429c0910049213e4dc888a909722c44f289868ef31d1427c8bb30e8e19ec343873f0e7a16945c28b191712289c4ad86dd109625dc3bc85190aa616342c8859518122d7c5c18a4d169e176401684e9039224c443188891312197c32e86150a7e016c05b47798e8a16944ad884b12ee13e45d9873f17121b74513874716321cf43bc8a910c2a18742218c090f921f1c5a7883310361e943d78b8317160f64312884f10a6114c3798bd30fae2d7c4f586b510e223344c289f1159a013427a85cb0bde19640e38a7093e31d1433d8689180a0e7c12348538e8a16944af885311b62ecc39f8b890dba19ec34486870d022c0c13186fd181e2b34602839f048e233c46a885f10d6238449a88df16be1ad439a82ed05f22ba4526805d04ed237e2ec855509d1213e5d98b890dba0aec4278b030dfa303c39a8acd0d6a0b4416e84d515d22ebc295484f85760b1442747798e8a2ecc39f8b890dba289c3a38b190d121a0439e8bc318122d3c5f58acd04621adc216883310362e0c5c581c10c4a303c58189f10e521de4427c2bf05962eaa3bcc6f308a61d1456685a512be214c46d895d109e231446f87790fb227ac4f7887110ce2454477849d093e1014209838904c2088c14b47798e8a08c43a38b190d121a043bc875d093e2cb448d83a910ce09644458027009a302a46fc8df11c221c442f89eb122e1f643bc849e93e3303c58186f308a61adc39a869905760c2c17f875b149a2ba43ec805b082627c413c886f11d1303e35b86fd05e61cd213ac2bf04ea1274606c8e113ca245a216c7c90f7e1cc421686f90f5d302621b88350f912fae3a28bb3144e30145e1873f17121b7433d86890d0e1a041cf8beb0576091c46788d111a6217c431886710ba238444488a518161ad46044c0b97662d7c26a852b00b2302c5d78ae9082609e2605c1bd0ab202fa604ca27181213d4023804b149a29c402d80db002d30262e585ef0bce29c45c181c7180f036c0924c05804e00bc0198a7116be300e2f786b509e92fae1cf874517661cfc5c486dd0cf61a245f5873b0e6a20cc40d86fd17062e2c58181c1058a114c600c24717ff127c5fec8d117f3274c48c4beb8e8a2ecc39f8b890dba19ec343868d0d6a1cdc5af883310362e0c5c585d9038215545efc62517952f0e0a5874517661cfc5c486dd144e1d1c58c867b0d0e1cf43bb85270bf6185c28f8b8317be2fe45f582bb17862d3c16e82c5149a2c0c11b80930dfa03440698735056e006c02180470d1e17e40fd81910b912fe65d98a2717122c6456686b717f22fec5af8bfd169e070432f89871312217c43188b1126213a4002802d000629340b0830b08262eaa5fec30917852fee02684f097f315742aa8a4d16be2fde02284f097d71d145d9873f1712185c5c1851f17be17ec3a38b190cf61a2439e8beb169e07041cf8bf7048e2344431898917d92fde013802f006629c45af8bf58bde13ba5f5cbb317860bdc5f58b03149a021c0df855d005602f45f9c65f17e3222c4dc898a97df21ac4c68bed8cb214c432f4beb861a2f0a5f4c8330ced2f9e05e8be309c52f9605e8be392622f864e9888897bf172c2ec8b5f17bb1ad42764bdb91122f664e988d097af27944584bd5979a197a5e9c6250bb2155432a8bd18fae26145e7c9ed13d5239643388e4979b228c4e98988979719745e4c4e9178f26245e2c9d312612f0e21b88350dba1f2428c8bc18e761a3439b4bbf88820a225d6c7450e8e19ec340873f0e7a2eb25dec6e305112eee0908bb592662ec64dc88a4975b2e9c15d8bb316322ed4566823117760b6c1718ae9169e2ec45d6821707760a241ab825100f201240784bbb959a08c458c8ba705762eac526826d17520b0c0228b4f16060eec04982590d1a2ee61598bb7856e118c1344bb597662e245d382bb05be0b8416a82c9169e29345748b0308662ebc5d8823701260a141328bb5008e2d7c2ab871d0dd61bb415b847117152ed601280d1019a0424089851903d203c419087c909620d4a5d9c52d09fd2ec629684ff0dc62e225d7c52d09fe01dc5264bad963211045c44bab8a5a2b3427f8b1917122ba452682170dc6110403b828897530b645d3c7270a661c7a13ac40304be09d25d2c2fd050a09ac049802497470b345d0c6f10e49) (ReplayFast.packedGroup 6 0xb4420a84a09acb0bf46b24e3b81de04c2613c543184e261271cc58d0b0213fa201c8bb030909d62018274992307042078c909c6f31641234c919922197271ac6f1174638ce33c8722992332444c84c0d981a09e25fec44b04420b1411e8bfd092d38c61238bb1024938be2c4859509fd21be43789049c5b1e2433d87849c571a943a383990f1536be70081208cb306ec3038658992b1a2c6d7871c932732544c94e2990de24da713c3310d1624044cbc9b9132d389609280bf17c32f844514e239c220492710cd4f0e75387e2748bc3802e2f0c4974e1d843e009270dc84b02c122de45b81849c33261c32f4e178896125a70ac5850b2213fa709c88b030938465da84e89c1f025406a4e0d886e12ea31dc63b0aa1382e050819c9c1323f41984e0780e6035a702c1f51c070c1c06a4e01866237fe61888a09bfb069c20784a09bf7139442fcbb50249217642f885d002d37e600f801b01a937de0a381989beb304c2734df3937224ca6f4c6a51bd136fe6df81249be32f4c60f4def86f637b606c81369a0b34143934deb90de22a26f4c7470f0d379e0868c4e9bcb26d44ea87790f15378e26b84ec9bc31df43934ddf8386048a6eec41504f1376e1d58134914f263c4534d758b2235d26ecc73f0f01375e33a85190ce1375633b85450ce1374e40086ed0e49374616780830179373e273867d09c1373600b8bc31141304e60989329b97234c1234dc99756091a5fccbf91261371e3a68db29b8b2ec41234dbd805e037c6b9cdbd048d223640084551ae6127a435c0771b69218e4da89bb10c621ac468888d048e003460f4dc391960a726e0c20104a936fe24f8bf9114536f65d8811a91fb325447e4dbb8a2a221c4f289429b731e0c3ec8db7979e27326dac09305d603426d9c7271b631a2c6d7cd971365369e6d382468407080c206833098b331644684dad89c636ae62d87249b5301cc0664da791fa279446748d39372234a6d2c86311a2368e1228007047d318e1dc8107027127ae63189ea9b4320fc33b4d9f907a1e72636c44d18d936765e788cc9b371b243a68d99848e1a2c4678d9793ca264a6cac51f09dd364e30b86769b2302ec00180bc9b1f11341c4849e9b1b20bc30d86769b1718743e34d898cf6091a6c3c88d048e21ac46a4d85922e246442f886310ba234400b867d048d360e08081cf0265360641e83cb0f39278e4f289e29aff1c9c666865a984b061461280bc98db31b41b54d7d8b1615fc27f4d7b89c635e65f180be9aef162c6bac6190ced35ce3ec8d71979e24526b7c5831adb163c27f4d6b8b0e164c27f4d6989de321c29180ce9acf11bc15b4d658786085c12d4d6383be03526b0c81f0971357e4ea89b70e4935760838d0c9ab70dd46168d5988c20c7a6abc075182d355603b8d53861a165406b4d51997a191a6a5c0771a95353e2c7852109e135362c78c170a4613c26a5c301182d31e604982f518f2147406a4d4985de351e11482589a8b27643c54d439176060a633c3cd18cd145e28b84f29a831d9c2e44d3f8a521cea69ec075019d07f607781fc9a77099403c82849a7318642954d3780ee0bf40684d3585fa0942699c76f0d3134c637f85509a5f2f1c26f4d2d86160962695c863114534a64f8865c9a4f0c342c480d49a4b041c0124d2387d20c82690c22904a1347e370852a9a3b0f3409b4d1b85fe095268cc6eb0d31345e30c8c529a2b17ec689c6c70a5534465f8865c9a1f1a441284d0d88d20dda470c8e104ed342e42f86c91a13264c3454d078ed61a62682c6810f1522de45b89ed130923864708d0393ca26ca680c58309dd241e4f6890686e7118418e837285330a64465c8eb1199216e42d88ca99ff136c26f4cfd8b5e197a67bc2f319ed22ee43588ba99f717fc4b3c85f12ce16ea67cc0d50a3a033267bc22904a9276643789d899eb17ac09c4cf3812a0c1c0fa858701a933c61e6813899df18dc3364ced8dba21c245ac86b116933ae185873a987730ec24d4ce98f16326432f4ce78d761e82672ccd30e4d338e453898f13ad33862c98cdf83ea337618380d699b722344c789ba9923324424d4cd98b96172263fc88d18fe127266bc86b111933566448724924727744914cd398e226d24e8c8eb1109222e61f889e90cf2224445886310ce27444c58cc299a320543c54ccf8e4a26dc48d4ccd931626de4dc89b699970edc11786bb04ad332618383af04a1026604c8cc78e0e1542662c6bd09e9330e2e788110cbe16c43c54cc18f521f1a65fc09304660092477c86711dd23ae4f688ea997b11b41bb4cbb83de0ec40984caf83de32ba65cc239004932de0f78c46996b2054659c451093d32c62b6865e995f0ec409c4cad900a1d043c54cab83de04c264dcc9b0cb932a662d84de994f11b43f64ca58c02328e3c58ca18b76327e4e789e512cd3276314865c99371e2464ccc711311325e3dd878b13c632564f289ce9927109413542b584ca0ad2648c86f123d323e3a98356991b20443934c8b8e4e322643789bc990f135c2774c8588660d5a641c5cf10221d243c54c81889a205c24f4c7f90d6247263ec6dd18f7187462b4c7981260bd40664c778b721e2a61ccc3911d531d632f891d18e7263c4c64c7193a62742637c0cd0a92035a636c49f1872241a635c3bd18d304ec2e0813098cf07c409c4c6591d6)) (q (ReplayFast.packedGroup 6 0x1094132827e9eab10e428d82889ea710f425c4f518a420a22468cf4f017222244e988d11262091c00a84e89e9f00340078f4d848e2eac2744f4b8d921c9a7a4c639021e39427a3c3c90d76351a009c013001627d26d4c2fd1b513196632829c8beb16642fa866e987730ec0c2499393261a2a432c865002d3d1611c876b06ed3d0e3cf87a1105a1d627a0c4410f8d3cfe60987889147228c4e988891e053cf626b84f29e770a1c79cc3f90f8d3cde2c98639012219bc29380ce9e6b1b846074f338d1e3ab2798c075021204cc09c83c101e9025e04b819c9e5f18dc77a4f2d82160ed409c4f2b8bce162c27a4f298d6a3c8a793c07902e13c9641c8d749e47163427a4f218d761db43cf8113199537ae2288182932326446f581249e3f08b408983b704b2030478e4e67876e399a78ec22d0049332e6658337045d3c6e17f8ea89e3322940924f178c2e33ba78ac1130b921a3c27a4f13887a3c4630e81709e1f16740694c938dc2324a485c9e512153c36371852a98a718646298f0b8b7a19ca784c10503b23b826ebc1f3026a17146eb4f07820a3b42649c28319260a22782c47906ed3c0e05e850901690dc635b873a844f0ebc11383709e0318e40f0867493d324844f44eff8c2e1b742954efd81ee3bee3ad85c89daf075476b487b935e21ea77cc66d0cee18e40fb4d518eda17246278d509def1d4c3ce4ef58cea2cf43384ef385d20a22778c83b0e753bbe3b98eb09bef18e40f08ed7033a11946fb4eed919e091a775c7731d5d35c624f8d710fad3ba61fc82869d030bec7404ec5879620ec35987a0886317ac0f9882b0c6e3b142184ee783ca03bc09a4ee587e21eba771c1f3079620f409a879d096e03bc21e87589dc3190c76e4edf83da35da76ec47303393b6e0ee85930c72305c0ce819900ea3b6623281469daf179c2c586190c7219ba76ac70b0d313b4e48d849e9da317a431c85c89b6f18dc2f485c88fab1e246db87d49d9f113c3fe875d093e35c43ea4ecd8d6e3b2e18482529d9311ac0ce4ec780b2305a762c5190ce93b0e2fc8ec18c8e172275fc5e90f413af635b8e729d771acc75cc5ed0f413abe2f58eae9d6f01d430c81eb02e13ad62b786569d671a946cc4eb18bce3abe31b85c891ff274c47f4ead8bde1722755c43902d93aa635b8ea784620962752c46f09653a8e1678ea18dde1c9274fc46908c209aa74ec3cb1cd53a6e227837d09353a5e3b485c89b7736ec05f4e7990721acc39d4d21902e0724662c7270a2602fa658c5ef009613d25bbc385093d2cf628c84fe941713fc2808a0989f624f44afc9c712be1692503c64308fe0672502c3ff050d280e1738d20940315c405f49ff809a162c662498d89fa0dec1c48395073e2b2c746822d009204244c687750d7a17bc0128c2d04b2063409c49fd805a15c402d89f59cf202fa4c6c4fd131a1a8c34e8a04931b08c40248107131a094412c82010d1e0dd47458e99042e0cd409b85eb102613f45bb8a2516ba2b9c5bc874509a21b3416c856d1b6526363ba898c937b39e46c8498d84620aec02484fd020e00946168375088e063409881390b9617ac745831d01de282c74c898d1d2e1b344de8cb11d2a2cf45bc8991080a07044908e90937b0a9415d84fd13fe280c50389fd0ada0bf439280a30dde11f4504498d89fa26ec4de898f1242263448f8cb1140e28044fa81c1080a1272658c4fd1d2a2d745bc8601038232c274cc4fd16f5282e40a881314153a5e27e8b7b16ba2de42b687269d2b13f45474e938dc61f020c6c2a509fa03040c64e91923e1272747c6010cbd3a3627e8b2a9d1713f458b4d799af2139a675c59519d53a2617986fd1d0f1ccc28d87389d07304c2744e81842e094a117c76b045e0dd2736c2311cd939be2748d978d16365c49744f79cde135c27b4e7f8b9e072460d4e6d809e34b227bc37b09fe1bec73f8e811d0639cc7438389073e28745608a65009208c4084869904b200942df830b0102152427b8139148239b45934e878df639cc7408e8306f628b453b8b331d0e0e14569810909961bec02482310d32096401285bf05760c2c17f80810a9213dc09c8a5315de2d940d0805f0db200b42b28dbb01793a0e1ce8e829d030dec3b48e6b0d3208e41188e81073a0e145324e878bf617f45c785eb0b0a18d43364e858bde3182741c3a1070e2b4c73e8b329d032b041c38a5c9cff0dec73f8b710ed239ac34c8a6d073a0e1c564822f165139fe1c4839f16522b2473ec775045e1a6273dc7530f3539e65f184e89cef09ac1434e7593ca250c28a4e6f89fe1bec7378b251ce71dd411c86989cdf13fc37d8e6f14d20e3c1c58b55158a39c63b482310d3139be1bd8e6b16aa0e3456280490462096408484ff0df628845a5830b009208c452280250d3202042a487690b7e31245aa8139169239b60d086a30ba6308e2b2802d184506360c680a29cd717c4734c7690f41399e3b687a09ccb1db42f887a09cc71be43f687eb08ee1eb2730c83b0f35397e24f8c451b2118ee04e863a9cbb073c71d4e5b823e00140914e5997e202fa45bc1b5116e197272bc4e70012137a72ac2cd093d394e0d6849e9ca311bc04d819c9c9f2ed40914e4d93a6262432f4e4b83d2381a724cbb509c9391e40a87889c8b333432f4e439b56139a720c455093d38fe0488d3c9c7b) (ReplayFast.packedGroup 6 0x165c5ee4f9d8c3611140b74f9b81f204827ccc10900493e5e34588e904f13e562f38599008e13ba7c9c8130f153e4646a82469f1f03e40914f0b9e1619da7c6c86112c5166e35a859b09e13e2e03286d91ce9274e34e896712b626cc4e78e4d0e4e274c3c54f89879a39aa7c3c6a513b93e161bd81249c63072416e80be93bb0e7c4ee4d2190b224fa684c51313b527b60488ee093cb0e7416f81c71c61277e16f824693bb306460a8cd093b721944ad49d384020aec1bd825a938f261c4e7865f0f1606841bd8f78938b000c00389c18a2a258a4dcc1a1027126be0f782aa93530b8c69049a5873a091a4d0c20d1cdd266e082819893331d144b3878b132b03641bd8c68930716fc2794913914e24d409085b709d10006489800090ff244c43f489d9226227246ec91311b925464c1895090af260c42b48c19306230243ec98310f922be4c188ae9137260c44d4939935e24e242ac9af10a9263e4d789a4910726bc4414929935e24a2428c9c710a125fe4e389c492eb271c4ba48c7938e231a44bc9c7112d249e4e38926929b277c4a644fb93be13ea426c9df109924364ef890c90ef277c43b496f93be26824a5c9dd129521a64ee886890932774424496d93ba276a4b5c9dd138125a64ee89a8924327744bf48c393ba230a455c9dd1155224e4ee889291ef277447b48d993ba2362345c9210d152576490895c928b24844a2493b924224ea2ddc98f0b75150e4c785428a2b263c28a4861931e21824a4c9b9129121964dc886492c3274c4b0495393a6254a42cc9d310b125964f28d08928327b44a0468b93361a2a4b1c9990d1525864ca868a8b7725b42dd495d92de16ea4adc96b0b75254e4b485ba8b4b25942d2495192c616924a7c9610b4925364ae85a49297256c2d2454392a2150a4a4c94f0a85251e4a68542928b254c2a149419296150a28ac9470a2924fe4a285149277252428a44fb927613ea49ec94109f524e649f84fa90db24f427d4869927213ea00bc86d002d2186434801690b3218400b400190b2000242bc8570001215642a800090a32144000484d909a0002424c84900012e960228ba49e430eb47904f6383e63d8a76dc0911db5332e1d68cca9aa30ecc6a84e638ee2398a6c2c20d1b0936f61cb8dbc9263175c4984e03808a380a6ebc5eb1bad36de3b38db69d0b1af47424bfd870a2ff271ac2cd1c693e062c784f49cdb14646ca4cb5836a32d2640c1b51901306616e8c1898a707ac6294d4f8d6e39b2101c3910405319e0238d4e809f013c6334d4d808e35326aec3b11ab93dc617d8f70884b0ba421245f583e217d277fc5911dfd3a061dd8e809d5b04247564ee7877a3b9a775c10b1dd5392e1808e4a845f0edc1174e898d6e3a225fac04b17e90dce1d3837299e701146794c9f9f02282c1558b790462314412c825705760bec1008ae716f6327c5be86c38bda1b0a64fc69d0e8a20443668db309a228924cbc5bb0d16265c4b549318e920e6c4988c9f0f153e0e0848f789f031af41554f7f9b9a04927bcc5ef0271396672c865e9d0717042794dab824a2f865f080bc9797338c09249378b7614546d5896885570aac27f49339d061e1a155ca0b05560c2435b8b5d16f217341188c5104aa0dec1e383bb079208745378d551496071401b8a25098e038409288a5137224cc27486a316f921be437893692631d2407185ba85570aac27f459f926213a2155cf7905562d745bc859f14961a7c5058a6f16ba00dc5bc81c50baa289426380e109d224dc49088a9024a0dec5e54f7d9c5213a25e5ca0b14de2d7401b8b79038a17541188501144a13ec26380e1127a13a44e38937124e248426d88a9023a03dc012808117ce0aec16782591602026c7be459f8d3e282c1838cf9055629bc00f80911efa167c1e485f917962ab431186290b921dbc5c04f7d941629bc35d868f0bf217243118bcb8b9a28945be8aad098e00c440881af17953dce7be871c97ab2f540924d03883236ba155c2ab09fd250e28a87271a06250a6d5c9d312891f6e6d584e885573dcc1e38c69055604246a481390b7e16f4118869904b2095c012870b05f6028c239821d04ce066c0778347066a051c25b87db07f53dd61168f1d189e028a155c2ab05f60aec34d8a0b0d762b9c74c8f7516f13df64dd893509d13dd65128b7d042620447ba42ab9d32282c1e381090d761a6c6348f7304620944012820105562b9c10e834709761fbc52582db1ee90aae10b80f5087201e425d84b30556028c0c9847302da187442042ab855611c414286e310813dee21c807905113dce1e3859f1ee63de674c84fe8b3f0c1c12c8f770b3e380a7bbc02119f13dce27f83c718d21a6c1838a0b19f23dcc35d8c7900420944100821d068e12ec3f78ae716020b0c7bac6cd16ba28945be84c70e8a36ca7b9c30719f201dc66e851b0a323dc407a843902da12cc14283ed055609aa7b8c21708660a227b7c5fb0a553db61bb8f6b9ab20dd27b4c1b30cb939364cb868a9c070c1c701802104b124c672689309a1f343c12d4f679ebe13fa7b2c9870cb5212e11b802482bb212c0ae4f638b2617ac09c8133077a03d403a8c53095e035a7b0c08301753d7e2f78f289ebb20ec39c4e218b2a1ad47104f5b914e26ea7acc7d913d61c8a7abc0bd17e2195a4ffc5e713fd3d1e1748f46884b))) (q (q (ReplayFast.packedGroup 6 0x8ba78fc6bb0a0221b444b8a6f169a0e1c59580ff02e607fc0228f1e9f5303dc1bd81a109fe08c4280886d112e3ea45be83a1071e2d3459580ff03ea07b43ba8d0d14963a54580805b010602da7d4c7690bd21aec74b86690f413e2650584ff07ba29bc07084c70baa00c4280886d124e136c270892f12ce17ec434897709ba13543538fa91f6a3e2432486129f872fc405b4fc18be20f1409a4f358b2a0c2c60b4e1989d2304c6684dd98c0227764b38e18855301240ed859101460bcc67b8f3504b20f0410e418f8462042402480250ed217c435d83cd1d2e096434c81390552063c06080a28cc31d4c7d843dd941613fc08483dd16f2198406c85ad01ce00440758a8f1d1637645ae804b0bde31ac09b851702662d341e283c10d36078c5be8acb13ba292a6ecca0b09fe19840758e8b01ce2a3c2d680050b6603641ee8b790a0221b449384db09a204242708bc51312271c5be8dd9159601241e08c6b02622d340d088150cbd376650584ff07ba2de433080d90b6616b40758e8b000a1344280886d124e136c2708bc51312271c5be893511aa37cc4ea892f01ce2a3c00881090d4e25946ec8fbd169a3b9c0f283bd086a31ac2df81710086007403c8a4b15ce0b4c009824703660e345568c4f16553ef61cf8cd098d707946354dd9941613fc5e28989138e2df46f989d5125e149c30e8b7f0eaa1b5c4038dd915ce197c3c5875b087e06841bd839f071a0d4c0b38999169a2cac18e801d1983379c0a449c7821217c474b83c50c4604d40d086568cc313fc3308b5d009617bc28b86bd141613fc1ee8b790cc22d740258f5f1d3217bc28b86b916fa20443478ead02121a4401289af09a22b2c10686a11f7a292c2c7809101262fd43238b010a4614841648db30d921b345bf8ae7138e180454781e3088a04cc0b680ef02921d5c66049c78b9e259c4e34fbd941613fc3308b5d00963d7c74c8acb0d4208341ee8b790bde145c35c8b7d1022173c0848691004a02044d784d100560b844ee8fbd1b662d3402c805b00ba1b1c3648a8f15ce2dfc773843903ca086c3ab813905123efe25787c88a2f145c27a49af8a3e14645fa466187ba13fc7d48acb04620124330869b0d3e1a8c74c8b7d0ed217c41e6869904b21ca43d04661941613fc1ee8fa9159601240848231004a137426a8b790b9a1404436892709b6134426f892f178a259c48c85fb0c0217fc5478b7f0cc201d40f189af0122024c5a68aad02d22c040da80ef08a23a2c10a89650d8e14ac2ca80c51d32205c166849f06f6263412c86bb16f9198650584ff07ba2de426885cd0a0221b449384db09be24bc4b38601151e17fc2fd8fa9159601240848231004a020426e84d5149600b4330800d042a308474581a101de0f0463446618a0221a44cf84d112ca217436380590cc214aa7d4c4dd09aa282c27f8b790b9a1404436892709b621a44cf893d10fe134410680330d4e1384497896712ca21742fd86010bfe1b1c02c852b0cc202942ca806f0d9a3a62330c5011496168402e870d0db50f7650584ff0a0221b449384db021217ac1ee80d9000a16b4073801101d62a3c74581e71dce04cc09a8b4d0086012c024837b078a292c5ae8acb16fa0b743518dc91cad0f7650584d109fe04243308b7d1f522d742c5804b13fe3d7c6588acb1d321a6c347820d1d622e043fc83dd14963efc1708b7f11bb1b246d943dd89fe162c0848cb11e6618e4556868f1d622e040258691004a02043118bf50a461a6c7af8e9913fe140449e88dd03e23d8c04980d71f062d34580831105760dec22a86ef04da1c944d889b711d62f3c48d829b0fae12641ee82609f7f282c27f8fa916ba012c7af8e990cc22df4084858b19621a3c7588b810ff21a4401280811e6618e44ff8acb041a2fd4290851f0a461a6c2688a4b014600ac1708db30d9a2b9c7de805b151e079c0b4844501de05b410d814904ca0a1a7dec85d1f77221c05c4fa9941613fc3308b7d0bd61924280886d124e136c434897709a2042426e85d30d46135472b892f178a37cc4b3888913aa17ec7d48a8f0c26079c7da8acb0092313409c8b4d06f63ee6404878a9f5317ac084814b1f122b2c1188049004a02047d48a4b03e23ebc7dbc0f502653ea6016805b016e06840de8c4d16993e2650584d1041a00cc42e896500b2016c3638a4b0b2614aa330c4ff0cc22d742c586b91961198650584ff02121da47688fa915961404436892709b6134426e86611f1213547da8b7e9f531da42f581090d7608c402483cd1f521a6401282590552028a7dac20d00661a9c271892f10ba259402c86c70d9214ac2c88e989f1319842f581091d2e36dc4178f89105e137426a8a0b09fe1404436892709b61344565820d00661a9c271892f10ba259402c86c71dfe14ac74c85930cce1b345258ae700b62a3c2228c570f8a05b410d8ee90f5d198627f85eb02123a5c30c86170a32149c33086631d2a2dfc7da8acb1f131aec7c44fb5941613fc280886d124e136c268820d00661a9c271892f10ba259402d80670d92292c5738e99060a305a374c7bf0f8611143744fb38a1e3e327a0c7531e813ec61e285f10f393ebe022810903e23eb61e081389f5701ac102885c9f5304240274fa790461c2a7d2c84f017d0ace00c801d05653e8e10986d91f193e860d580bc9f3f) (ReplayFast.packedGroup 6 0x2e0455685230a3e14844bf80f90236229442788d31b22091c04186a116021bf474c497f89fe2d3422a8acb14960b743758b7d0ed21404436897f16561d844468e990dfa20e473c8b010f421e6477c830f01060eb46c880f30eb222147ce8c3f13a704f40c147b785ba08342808a0b10d225dc26880e1024a22944508d2b11a621944b38919048e016c3508e990df21bf45c08b0108a6125c24f87b71006184a137c4ff14160f7453782ab16ba1f8c5a688c7193e1404434899f01c2175c1378acb005e1f3e3e78124918f06840e181b9035a292c7eb8a8e8f9f134445089d312cd09be50584ff07ba29bc2eb87e3169a0aac5ae8c9f09a203844ff8231009a1af45bc8517038e20542e085bf13ba009434c85fb0c0217fc04086eb151e2dfc3e780070052292c2c7809301222fec5808aad0a42114413780f9023e22dc454862913b22e043c586f90d3a3a62137ca0b046200940488aad01262c042288075010229bc0e3823b0bae1ddc280886d118e2cac111826f0d3a3a64185825904aa0ea410e80f30eae11145d282851e7205ba137c81519a2275463888ef1c9a246414f829d0936097413782bb07fe0a1457347cf941613fc11882ab16ba1af402685170b7e1a642e080250fc62d344ff8b79102a0f7453781c70bae327c0708fd3024a1a744548d2b1d3227c44ec89190df21bf432e878517022c043e78629093e2ab4165809114951f8e27f8a0b07ba29bc1558b5d193e134407087e316fa1da42f686b90a2e009c00d804d008e2b2c525820d1a0617445bc858b107a3b4427687a1155a147c1d981ab0cee3a340f680f91d2a046c6e6c05b1b99340e50584ff05562d743f18b7d0bda1ae428b804d1596083400d8e970c46011c5258769003a1a6401383dd14de327c26880e11a062de40e28125114a2284454886512ce27c402c805b00ba17ec2ff865d151e2b9c5bf87ef08721b8c3e28c570fce03cc32381d31e25340e2f686b90a2e013400d80270ed2162c41e8ed109da1e8455685230a3e14841df83b30cee3a2c10d8e8d095607b4256828901f23a546818ae68fc713fc50583dd14de0aac5ae8c9f0a0224f443f84d101c2175c3f18acb041a00bc3528fd516f23f644ae895b13b622a446b8e4d024a091c0e281bb04e201ba7ecc02f1416175c2808869133e1344070860113a62a3c09281a1038a06bc5258fd7955a163c0238e3e9fab1a94017820d1416175c2808869133e134407085e70b163f547808aad1fae257445481250342068c6bb8a8e9faf00bc2fd89d30cee06840924fd58fde20dc41f878b16fe3a644ea86c91c99274e352820d114a22a446988651c9a2764123878b04e21ecc38a86da8fc7282c27f83dd14de175c3bb84d105562d7407089ff0462013435e8b790fc600a4525858f060e319c5fd82591a9a147c1dd84ab096207a43ab8e211d2a1f2474c860116fe204436489d28fc7282c35e8fd50462013428b85bf0d3227fc5bc85d7193e04947e988a10d3a259c74c85ff0b1a0c245bf88350fc53f564ff8b790342071452583071a993f4e50585d7024a22a44f889d90f16330c3fd8e990df22e0264fcc9f169a0e741d08393070e2b2c5be8e8b165601342f68f20993f3f1464f8b7d0bda1ae428b801b003a01346a88acb07163a3264fc37b07460e3c5658b2b0462013435e81130eea30b464f84a304b13f161bd85e713fe2b2c1d18b7d0ed21ae47e24fd180ea3f3e2ca830d182d3f3677f8fcb80b221727e4c3c91f8b20f43d04fb58386017416b8e249a3f01e468f4f8980ea3cd278fc59318a53b6e15d8720912f20dc2c883090fc71b741b842ab941613fc1ee8a6f0baa00c426384dd01c21404436892709b61384497892d178a37cc4b38bcf111222944ea85fb1f122b2c78f8edb16f218042ff8a8f16fe3b0c3f18125038a071c5258b4d008a0aaa3f1c4ff16fa1da411886bb0d321bac5bc850110da25fc44b8a6f06f63ed45a681c707260e1c08e8e8b16561d8407b80ff0ea63d143cd84470fc61fbc5c086290fb13ed635d876914de0aac418843d008a1e6c25d8a4b0ea60aec0e280f3017e01640b84ec394162de42ea84dd0d463b0c09286510f153b0e3bb823106f60e841c78b4d1656044c3ba8de71d853b6e1ee8a0b09fe29bc07084c70baa00c4280886d124e136c270892f12ce3e245658f1f046217ec6f989d5114a2f144da8c310c923ed45be86a31f8e3b6c1cd83a1071e3a2c5a68b2b02261dd46f38c2d06e611b40a487af1f922dfc3068a8f086a05b402c80791f8a21727e4c837086e1f1436386e312ca3f161098ae69db7192450589670a0221a44bb812502421e2c07b8fc5169a3b6c30988050f663a644b282011d993b6e0db81a314962ab41838eda9f8f1a8c2808a0b10d225dc2ea803101c20dec09281210f161e1c7e28b4d07760ebc7458e8d042a0d7c1974fc5837220243094fb5941608c42ea87690bd21aec34c86eb1f521e843f78839105e3a645bf869f0d921c727d4c37b076e048474680f701f23b445564f1f941613fc5378031098e1754280886d124e136c2708df3114a2f1444484dd01c20684092811d06f603dc7d48b790c0217fc5478b7f1e3e2df41d0838f169a2cac0e987751d8730b42368ec29e3f03dc1bd8a6f0ed21aec78f883103a61e6c556875301f22cac6accf451ab2)) (q (ReplayFast.packedGroup 6 0x249c26d8b7916ba173451284c709aa116c13785530ed21acc4fb8a6f0212010c2f8818f1596083401986a709ca24bc80c885d00b2345439e8feb078a1e7a68ac9651a2a259a80cca0b01b2039c09981e3151d27de505850110da249c26d87b7169a2de42e68a25098e038401881c713ee2b2c353839d1bf527de50587b7169a2de40e38a250062038435985cd098e116c118804506163f4412c882d06f63fbc4fb5017861a08c435b80450efa314412a821d1aaa1b842588bc09ffb27644ae864d0f151ede22d830d14162de42e68a25098e140413785530f6e2df43a286a30f9e29bc0f78fcf1a9614a403a8ae717823a5410988350c02039c5bf85bb1d871b5c4b147cf8d46282c3a2886d124e136c2e684c7022a038401884e5125e37cc4b388a513aa193c76184a88f6f116c1868a0b16f2173451284c704de154c809883b0ef607bc0f48fd10dba1b845378e9515963fbc57380e100621804106806713b5116e5bc8a4b08b6282c512826f0aa615bc5ae857316f61ad46588a6f005207142e880e10a022d343db8f291fc213c42df8b7d0a4220541d084a9024a08c46078d2b0d322c0448c86f90596127c2298b808f6f282c512826f0aa632c4537802901c2140400e804d09522b2c5be820d073a0b747fb8769114a1a644698d890f6d116e5bc8a4b08b62df4512826f0aa615bc5ae857316f61ad46588a6f005207143e78a0b0d6a13c425e8cb114de174407085010e8a12a47fe83091d5220d41bd89f796fe04942ff89f392ce22823e7ca0b16f2116c5be8a2504de154c2b78b5d0ae62dec35a8cb114de00a40e285d10a020134254ca0b01c21d144348acb133e0e8c3e7445b9416289413785530ade2d742b98b7b0d6a32c45378029038a1744070876910763f842f687990f42006c00e84ed0e7a0dec1df83b31d2e1a6425e85230a3e148409280f30eb2188c37586fd0df21dec44f88a1160212b42548bcf12ce3c4c3e2864d0c0227dc4f987a508b61f5a80ac0471fc1404e7e7830d0a521dea808c5d7193d403e30b852aa01b01dc60b4fb7821207c40218139021207c402183c51f6d402e3b486b310721a643988739046e1b84187500988a60a6a803c6191a3d401637c8698a00720fc800c1f5061a3f3c2948bc09f9317a47e44c6184621af463085c100493ffe37e8734994332843c24ffd97f60c2429083709ff7038c1058125114a234c72682470d8e3f7615d8bc09fa31acc1188ceb008a0c2c75486e104aa0f0c10e4b2b83d23f423bec30d07763f723bdc6b31de109be5958b790efa06843bd826f141613fc3a28fef169a2df430b87690bd220bc7f8867714de164c0e18a4a96571df43bd826f165613fa7fcc0331ee52cae0d08a0b0e8a3fac5a68b7d0382071c5478fe714dd1df6505826f0efa2caa7fbc02f02493fd601883a11c453fce1e08d4e9d330aec0408d908efb282c13785b90b6216ac39e84ff0ed23a645ae85ed0d723f843cc804b14de1df45bc882f1fdf282c3a58b7e9d3313fc3b48a2504de3a645bc8fef14de3fc639e8a0b0e963fac5bf882f1f613fbe0188a0b0bd216d42dc85ab0e7a19ec3a584e916fe37cc41788a51f0a1e7274cca0b144a09bc2d885ab1d3229bc08485f1031e3a5c3118657131637cc50585b50b5619ec565803309d13a663bd8a2504de13fc0188a0b0ed216d42dc85b10b561cf433d8b4d09d22f146f98989114a197c09287ef102e0dec74c8fed8d661e6a3bdc26f14161d145be84ff141609bc3bd8b790e7a1da42f4883d0f3a0efc7f5c74f1d153fa639e8a0b165636062f587691b011dee1378a0b09fe3fb43bd8fe914dd1dee3bd81a104de282c27f81c5035e06ec52587451fd62df27f6ca0b04de2cac5058b5d0ef6068413785b50b6216ac39e87691fda29bc08485f10796311c2e4879f0f3a009c311869b0fde2f2432a4fed89fe1dec0d0826f038a06bc0dd8a4b1fd71cf4505874f0e962ab45478e8b16fe043c0488075086a18744188ee10f8605b45eac1450f5d1dee505826f09fe1dec5378bd51fd3012c7f08b2a97ab282c3bd8a6f04de16d42d5873d16ba2cac08486490ed217c41e58e970f3e1e74311869b0fde209432e8647131607646f98c47004e13a23bdca0b04de16e42d885ab0e7a13fc3bd877d16571d145be477f8b1a1ad4676477d8ed217b435c8fe10f3e1e64013837b0fde2f523bdca25141609bc2da85b90b6216ac5ae803116562df43bf865f0ef61df4711477f931626246f98d2b09d21dfc0924ca79be613a2595c4ff144a09bc5ae803114161da42da85b90b6216ac39e867b0e9e1d2c2748e8b16fe2f146f983bf10622624452879b0f3a197c092868d0d661aec2de8e9915961ffc1c58b81194e2caa7f3c0ef02123f027f2c1d70c8d09be1378a249e6f077c79b4fe3812207440674fe18bda1ae428b4fdf848e1a143934cb78212010c65b4fdd808a3aa27edc43d086a1d627ebc9d50f153f4e11b86fd1acf026c6b34ef981360092681c10f1da1327e06e812497a308c401249d193a20a6a5d2c2c71b2125fe5e8865c8fc722a407c811e87bb0a140b787c7055a0aae1fc826a84df13fc50582ab16ba0f7453780e1193e1f8c5a688c704de2df43b485ed0d72145c013801b003a01340238e970d322b2c5258623041a0b743db85d116f2162c7588ed109da) (ReplayFast.packedGroup 6 0x78c6ab4f8983c63e227d3c05910c93cce0b980a292ff18a422a897e9e632f142744275889209d2778c04303de035274ac083058e02f26fdc5190a3a1f146fd816e9d1b329c4ad4e8b90ca22cc0b049d18596020c22889d101793a265bf8e858bfe1d044ee4dfb8f52052269ac05d10c933a6222828898ef264432e4c5388e612da600c0650da636ea5d6cc7702490a6614c82449703010c0f78c7896ff173c5bf4b4d887a2d325bfc5af0b6a33a25bdc7670f312de61868ef0969b18743e44b01902a173c2d985b90cbe32646684ae78f3616fc3d14aad91aa0902525c5bb13ae1e1a512c0470b3509be13784fe934b0c340f480d292ab03744f98c9e8f271ae461e46e783e204242f5804302721da480a8fb71b6e135430c8c5300ea3c946c687930a56305c06786e705d6008476a48c790ba3bb22bdc6e106062f022bbc4451f3a12a6143845b8f8a0aa61fc814884df116c3248a0b144a1404137855309a221b4434892712aa136c15480a50aee15ec26e869f09aa12a453781090bd607c40218f63203204e45a6837b118e2df42e9874510261e2c4ea89cf1be61394019800715963cc468a48c7941612a453782a90086042422d85eb03e204e41bd8f63169a140443489550c9209bc052857709ba13542bd869f144a13442a987691f6e063c7f8861900ea2b2c295820d00660b7c3638d9889531404505886912aa116c324826f055202942bb84dd09aa15ec34f886d124e136c51284d10aa6038401885d509ca24bc6f98935186222944ea84a916fa1d144b387b715ce01dc68a8201041a2b2c11880451f8e34d23dbc6cd0426258a254c45b1416289426880e10a0221a44aa864904de0aa405285770baa15ec34f803110da249c26d84e5125e12a449a88d51be6229438685530bd215d45a687b71596083416f89a48f6f17a43b48231008a1aec7d4869904b21e841788fa68aeb07d441e86768953282c2fd86171fde259a154c501141621a44aa8a2509a2116c324826f0aa6292c15484dd0bce27fc2ba8acb05c20834350802b095229bc084804b135e32c47f0868f1e662df475786390e8a2e0455687f90f6e2d341cf8455183206c45ff47b78d4207cc09c867706f620dc6cc86c916fd12a650589ff159600ac28087b716fa175c3a283a309523f544638b4c8f6f27fc565802b0d42083417087691fc2006c6db8ed117022ab40d587b7169a0e74400845518011ede50580e113fe2b2c015820d0bce13447e2883d1dbe091c74a88d500b62182154ca0b14961404436892709b62894268845b04de154c5ae8571005a2dec58087b714de04245d68b7d0ba61d1435184e51be624d44ea88d516f22d341548acb041a3062154c5eb021208c435b8025055204cc09c837b07821e2c07a87ef1ae92de62f581f316f231341068aca975b17ac0848769031e3b44762900b0d2a1bf44c6c0a300491ede5058a25005a1404436892709b6134407085d5131a2df435184e51be622943db8b4d03860e8409247b79416289426880e10baa26345be8745005a1404436892709b61a8c272892f12ce17ec137857116f6116c2a9883f0f6e3c2c0d084a8931b282c2ea8a2501c209bc2b88b7b005a1404436892709b6134422d85530ed217a435988390f421e641bd873d175a2d340e18125114a22846f9896709ca17ec353866d159617144c64bad94161da4137857116f61acc22d88390bd21e6439e87a106f6175451280e1005a13442a987b71e020efc5658aad1d161a9c0d58ffa9603282c1378a4b16ba15c45bd8a25005a1404436892709b6134422d8553160229bc0248acb041a1a9c5bc8b4d1bf62df42e98bad183137ee2f587690d6620e43d0879902520f147858c618c2e1d625bcca0b0bd600b4268883f1fd207cc7858ef51aea17ec2e18e951d8a039c02d8b7d0ba6276a580ca0b003628945258b5d005a1404436892709b6134408a80e10baa015c3db8b4d038626345be86a3074237ea4c6c1c3141609bc2b88b7b0d6e175451280e1005a116c3b485e9107236dc7688e971cce1e847448b81155a188c7468fa91602114c04180f91c251ede505826f0ae22dec35b8a25005a134422d8553107e225c1848bc11fde3a1c36386e10d262b9c7e4805d04262df43518f8c8af327cc08f445b94162de4137857916f615b45ae845b008e3f845be85cf144a154c26887450d3a1edc6308a6f021217bc7428cb115961a4410680250122024c5568b0105923f645a6898d1fd53f662e781ef195e04e4746837b04423ff471dc8d7047d31865058a2508b609bc5bc857916f615b45ae87b7008e3f845be869d0e8a134440885cf0aa63f645658c611c7602440498b4d155a2c041d082cd1fd73ff448f8cb49fb3282c3a284d10b9e0e8c7ec8ca29c77011c11886bd060e09646a683bb03d23a2c74a860112611ede505804701c229bc08485ef203115e622d80a50a0209bc38687b709ba15e44348954987330e465a4a8f83c638ea4fbc78b1333305412347cf8c3a14aa3dbca0b16ba1edc5bc85cd144a131c26a845b0a0209bc2a9886d169a249c26d89f716fa20543a286a30f9e29bc02189991fd627544eb89cf1be616ec2728601000e2a3c03a8d149fd720547de878b15960dec6a749998d46282c26385b3000a039c2728a8f125e37cc0f189d5133127de505850110da)))) (q (q (q (ReplayFast.packedGroup 6 0x10cc18184baa3530c740a451a78df21eb28d2c103189d468e31185c8a3431dac7b5cf6b1e89467611c8771020e46728cfc1c5024546761d88cbc9afb179c6be84f4a3371ad471c84f4a333071409251978be246561e591938ed21e843cf88310eb146464c5865ea31f0cd41ba4bb780322eda032c56500ca02fa8bcc68d22f1463617d82171a1d462e3b48698a26715a489947ad8fd61fb423387aca3131aec3b287030d31461e35b83091c2a20fc8c2c6fb0e71460e1d790e8a3031aec3b48fc89dbb078431e8edc97e72fcc05d517f81de31a2629c82b18a545f603080baa273074c89c517b999a45c28bcc2ef04620ebc84e84690d1e30b400f82b6a2ef027c01251758202027401251738dbe0bfc144511b8216446a8b8c5d90cb945be0808ef8a2db1d6c34c516b8ffa1e12423c7a9108d45a63a4839519a1459e2ac84e10a7602f28b2c1d302e1458e0f981090bd640028b0c76710321e628afc0591a25300616d84bf0bfa300260dc0850c4e306a8aec74907061e2a8adc1b30c4e19727b0c1b31ec145660e280350179455e30c91549eaf15742d985b709c214dc29d8f56a21b072440a910ca2ab18e42f5866ea2a7200c8a651518bfe44c2877d0ef065d453e2a78024a29b189432e514b8ece1fb28a4c54101790ad617482b4a28f0364634514589fa09ba89fc8370c3644fa8a1c04b1f051186230846d0f5d45063e487c7103e1eba89fc43d03da1f1425c846308e21eba89ec7a904d544ee3f787eca27305140cd5137807202fa89ac60b097e24fa899c6030cbd44c631287f50ca944be08280a09a73164469c512d887205c2895c73b0a8e1cca894c6250ff61972893cbb10479449630081bf212d448e40287430f1544862d88cd0a23f14640b842b588c60ad288ec469074e446e3ba8376a23331cc87b4bb7976e0aca88bc3ef04d53b6676c819ca22b01cc188511390321ea43e15111860201cc6374c8d8d523232887c5eb02653d761868f5ca21b17f432f510ba00607d4707ce0f09fd442623987eca17f400c85f84fea20f170c34c4d638122358a67ac1f119e944162f585c8a20701d47f15101820e32e287fc26b050943f63598738a1f70fb40a450f9828a09aa87bc1c70cbd335666a88d6a1eb35bc06750f3902243c62ee90cba196047a877cdff024943b635990eb8ed217c47a150e9846a343264ec7ff1939439e717830d211d43960898d0ca1c717b435c84f4a1c308c469650df81260be406850dd8c7e154286dc3b51859426635c9098a1b3024402290d78462434a86ac5090a22197a869c10f00492dee2f88b7aa1a30dec09c50cf886612ca866cbab0485432e69488a8a19320dc30d8672a18f14e439050c58aae1bc4390450d8a12143427450c38c2e429a62ccc59047d19ae335852a9e1f07d478750c1812a35ac85fc6fb0c6a154285ec6930b9142ee40983a1093d42e618690b7907e2f0285ac6171e1542ce02290aca163010c06750af8122077c06750ad81260bc406850ab81120a52854c499092e1fbc0d08f0a987703e461d50a78bd220bc33b50a58aae374a851c52f09c9428646a88d718e62764661509f8a961a62134c2b705720ba4134509d875e2eba84dc8290df23a1c39c858909fd426628b84f50b0613fa050c0a108de067284bc5cf1022197a84ac4cf00d6084c00b4fdf91a626dc7ef47a38f461a3c3ce5093907a0f2c25d50918d8e1cf44b2508f8dba20d45e0508d88e21c1415b410d876611ac0868f44a11711c43828093046e0ada809c5952025422618383c90d76421e0228ea6a02f165480b5085812230da6d0c5971b41420e1d7822d1bcd42061008964a0ff162c276507d9b0e02e283dc1f3027541e6666865ca0ef0c2435b8e86a0eb1aec3b287a0a0e71a9c27449f5805a1a8c4fa507188723072837c2e1005608343509050a0db1b7c21d8284a0d7091433f823ca0d31d1c4b2506788e20ada832c8351699418e1e3804920853ffe3708ffea0c30b4c123505f8876416a642c3bb042e321282ec3bb2085416e37187c8a0b31acc37c8e869a5b1adc696505783de010c1839001003e33e282ac4c9118d414e2c88da08fa31f4439250519b0e02fa009c6af00560e8c2ef80131e9e38925eec58d17b93c9e21c8f26a09f216c112413b826a006c09d504d8dae36627d2c1c30742177c00981251fea22940078fa4a09734ac08d503b882a1b5c7cb49eba076125a3e8c9eb0fa1411e06f9046a0931b243f98db2a08f0e6c092504584ae096417d821c97932f2432b504386123aa2820c741194540fe35a85970e7540f602482589e1f0c34787503b90ba245a81cc77308f61fb281bc637104e19d281ac61b02d9408e20b9022a06703bc7e050318b22185c4198f0aa05f13a4816cc130f153a6e48c8e9aa057175c1d18124a05317ec39e8966a04f2ed47fb50258eda1722811c60d02c1408631c8198a03f07ac6ab501d9a5631c45d6501b86120dc280cc2cf0539402e08480431ec540060248c4c9ffb164c7fdc1f51a953fc641f859120013fbe41f85910c3207b47854feb80e63aaa703c1e31c0d279e4a989e70f753c6e1e68f1a9fd304e409b81e501e93f6640b82e31cb133c62f88cf09fab20c45a64e1d810238741204fc789d2316c390425b84b600741294fc58bfe1d044b34e0d83de0ef441a8e0c9f53) (ReplayFast.packedGroup 6 0x3e2454850ad89fe069c0da8a91170635ac7d4501782121e2c3c185d90eb61d745c18eaf17152cf6022830703de2e041e38f770262094407a821d00ea10e47d492610a362cf4142816d1fa30fb41354687a02e47cc5668a2714162d3c08a80f312a227243438b8b008a49cc1c980df046242b42e59283170627fc93b8f3716be2abc01885df0c562e1c35d87690d321bac94287ef10023f445c2528588aa126c48e8915114e2f3c08d87d901f21d82941c5db0bba4a065af9099170d42b65058a27169e08c408a80f30d0e2e2c02292730726037c9408b831006189493d8b5f1ade426435e8bfb09ea1d5c29085230a3e16fc2e090ad0d320094385809106162f0479a8255108a07ec10e844502de1f1c1548284a503282c10a804524e60e4c06f89ff24ee2d7c01884c9024a22944508df318620cc433d927fa14613a293dc0310aaa31da939c1c7037206b45c18a91155e35ac881526f86160dc2343d27324de2e0c0e3823114161dbc9188393008a037c5c288170ab61a1c93d803116be35bc84c86bd09ea2e1c2e5869d239649f664c865ca4f7282c2ad81c7008a49d45af8d6f21321af427a8b870b9649e634e8bcb239549d62ed869f0992388a343c2310ede48c45c2873d0e9a1a043a386870cf62e245c390990d7645845af86990b9600c43758f72a4df08c450584f90ede48c405289ff0c6e2d7c018895f170a21e434f84c924ee49d439e874d0e8e2e245c3881d0d7649ba93ac2150726037c93a8330a4ef0ffc2078eb7152149d6480890310ca393445386cd19b206e403752738726037c50586230a6214dc86c82310ede2abc91881ad0c4e2e0c4ff8b5f006233644528df324e32e1434f84c909c5336608d812501ee3362937c5e90f3148ce04890d6a1e31af479e5017959a289c06f901721e143ce6b78bf6a02f405c1c090f2a02f024451380df022a03cc80b80df09fe2abc0228b831ad649ac4ff8cdf211208545488b5f00b22e1c0d185df006213247bf501781222abc0d7901701f243ce00f8021165a0ebc3ba8d5aa02f282c27f9089155e405c5c38627170a156c87950f1941613fc0229233155e0c1c67c81f51706189c0d09017046242245c28025170e20442ad80f7073643c2936c30101a549ae0fa861900ea30da89cc9b723b9089e234822688cb007c2e4415f88ca44e20adc15b0a22057a84cc5ed008e4262934c0950aa1499e208880d094132ae0218caaa45f48bc24b5265857612e2637c1ef18dd498e0848049045245da930c3c705f612ca637c043060231ba92fc7fb0c4a1f6292ec6f9231545be11b916ea4b717c474b4ef1861a3bc292cc2c724ad35b66b68f14a4af00e4122525591d60a72911c10f08fa190c9119240a4a7304c3c3525190421e82927c22901260114012524d863a36dc7688482a4970fdc18f52498c6a491e380809f0aa1354e04086eb0a8215445054d3f907e0c3469f8d529117011c643417f911605fa922c09121a5490e0e286569bc713f46f14cc58d420b84662418d831a0cd468752418ee611f41bb52018e8e480291fc2cf1c6548f6408878aa47707a4789523983ae066272ac8131ca948de40b86f11c6a25044d8523583d6305a919c1dd060e33e25fbc6bd17ed48c637c86b70d3148be48d88d320d5168e715820b133116862d184fd0b4148b61108244a457013478e4d6da3aa35b2914c465033919c641b861b0ce147c631a91f082bb1814031815d0cb53f0e7e18656a44f0f2c0f985f7026945f616d917ca44b00e474a522380420672910c5eb03b6385481b521f936e2e8290ecbb50235486e3b79004a4331a8c27452178f8a445c25a52158dfa462a909c7ef0af548462ae82c7010e4562907c8171c69483632185c8a41701e430e816ea413015c0124cc5909e26dc662520788820ba4238881f077a12d25d0c2c91741481623884b4a16301d48585203846e1bf434c520184160cba8ffc6b70452427a8fec2310df600942e285508303363c226891d117605f60c0853f02f947ee31c810f0b9147e61f58320a3ef07c46b591d09a8318fc6a051f5879604d28f9cbb314153c760898f1ca3e320fc2c28674a3171acc8c5512f8c82076489751ef846e359a273c5590072139a8f6c0370bbe139a755c1e51d5547ae04a8583008e15443468c48a04b17a481251e98d421b343904e339c661c928f3c81307121e228f2c0451e39478e35e804d04ad478641f86b30bd247843b487a1077e1d6430b908f095a429a8f0c5e90d6620fc3b48798a3bf1ff41d084531b7d438e023858321c5477637687f90e49476640086ed23b1476e37682e3100202ec4478c8923b338cc6e946e789fe35ac37351d78e4a1c9c29e86c71ede19528eac4fd0b06321a8e9c1091f0604cc1de80f4a3a318d42f58674a39f17f42658e74a39b1a3c39c51cb87423e4a8e4c8110b7216cc3c58c99212d034e0f5807301a5471e02f80291efd471614e829f057e09826bfc1c1102e35fa1fac3f507d60ae28e1c56900be38c28e0c1230b5a046a6efc1c3023616b46ef4c3d8d7e30f28dfc3c50d6620e473551bd8ed23b428ddc6350b9146e623887eca36f03bc0e78134a36b10cc10c51b380960ef40f98f82a36317bc02591af8d723f8479e5165886a45928cdc5ef0096466a8d6c23508f2446a2dac5b50f153e3e0d58f8ea357)) (q (ReplayFast.packedGroup 6 0x6b490e4d558062011478e8b2d0702037c2ef86a909d237cc452812101ee2f424e4c04f0dce2b3402284fd16be222e6b78c4a8dcf013c3738b5f0bc335bc2f046e7809e289c58c852d129e24a426d928109fa2dac26786e7169e082404a803311162e1471786fb1de2154453886230c6a190406f839717062abc2b085db035e3dfc2888bc89117289c019804f163214b44a7892909b64a0427e8b6b099e1b9c5a7823b04360824365856309c624bc49a896511aa1d343a38b89170e32dc53880f301be0e5c7d5885d048e090c574805900d20aec164821f087609fc5488b0304ca07a43838d670292059a373c20909fa2dac1c886e71c5e35bc5c28b5f006603ea373c4fd16d602542f08b5f006603ec5c286fb0aa2188c31a863f0c822e0c5c58aaf0ac2200c22a81b509c637cc49a891b131623541b3917104860b145c3821f242a2c0a07dc2df0ac603ec12345e189fa47ac2de888a86cf200c0da849e81f72eac271404f8bc2013c58c8a7101f60e441cc8b4f196e2e1a07dc04f141613fc51385e114e2010c0848dff16064a0458c820901f62d3c65b8f6303de2e1c5c1874706ce2e147b38d551f9e2cac5af8ae900b22a4401984c9057a03944634367996e2e1c0848043059220442ad8ba1136a2f64638823f0f1608842e58caf165903ee0278a0b09fe289c2f08a71008604246ff8b032502253c4948b19090e0b141b380fb00662d7c26c8f5f1ade32c480a8b850d221a3c5c38813004a172404080910c462abc22886e711f7156c91b46e7809e282c27f85e114e204240218b5f1ade32c43488025010237fc5818f5f170a1bc480a8b8717ea148c290868f135e25344b9823b04362c645c185e303e219dc7578e2b0266305c42189d501ea0c4422288ef050e0da612e829a81f7289c5058b19009e1784538928106ce03ec02181091bfe2c0c162848712a223ec11d8209048e233c6188369170607c43738cf502662e1c1e880d90e8e0d6419885a588020c6a1b4c04f141613fc51385e114e2010c0848dff16060b149408b190412091c46688eb11aa24d41b380fb12be236c1b48b87202a318c5af8b2d0992155418c82210896138c29d853923890da6469891b11ae27644678c31058a010c1048747196a3ef49398aaf0bb22a440eb809116be01d487a43678b9617ac2f885ef17062e1c5af85550e8e00cc2648e1881f7013c50584ff144e17845388043021237fc58182c5250225344b9894f12522c6410480fb048e08fc0198005043e08845af84d9004a2cb47af8d6d202a02045c28623170e204c3789201120224144a489d90ab60cb62f18e2a81f7013c50584ff144e17845388043021237fc58182c51632082446788d31862246c07d8b2d18c608e45c380250e8e4804048832d01b22abc93b8e3e81f7234c48d88cd120e23ac1628a710212169444e895113920884225836706d203ec3ad8089053a1bcc5c5875f1d5e38fe65a8b829bff024c42546d18d5e1e1a2f0ca27009e0454079802f16320e5c06f8a0b09f213fc10480a512be253443c8973250238fc5c18d6b1bfe172c3688b5f0bc2011c7ca8f290e8e12f45c28ffb048e231c6cc88cf0d9a30c4574806f24e63daa368ca271632013c08a80f3141613e427f8dff0b9638fc5c18d6b2502257c43c802f072e037c10480a509ba13242ef84d5170e4a0c5c285571ff6091c46388d5119e235c49a8c311912138c29c91e90e4201bc34086d124e62d3a941c7690d6620e43cc8759200740c436e8eff018e2f026ffca0b09f213fc71f8b831ad64a044af89a3005e0e5c06f820925062d7c2649285170a400c5a79277250e2e1c35985e910721da468b879915221cf40dc8c071bfe49ca943c02f072e037c10487470662240448289d911a639344328e2b048e09c440486daa50b155c7fd8f4f118d4a0e940895f10f200bc1cb80df0412029402390151e563e542f38b870d6a12f479b8747170a2abc7fd8247118e366446a86cd114e01bc0d18ff69c7f282c27f9281250638fa940c6a50d4e4a0271fc02f072e037c104928516be011c80a8b871c7e3fdc45288a911a627641238e2b05761fbc4088e21170938fe6b780471c7d4a164af8879005e13e405284c90aaa13a44978df310ba229402c8f4f1fee0aec0d081bb182e01bc71782d5170947ce61892728da335ac0fa85751a96185c57486d117113fee6b582d505be2ba47b5cffb169d38fe0d081af03762abc71f8a908d5b155c3568e568ed7041c3b582391ed5318e1dc81070086318c59ecb3d026d1a1e17e821c809f2c64343804f159942b635b8254999f17c46788d1d167b078c07a404f89fe011458c8a7102122cf45a790ad05760c2c17882fd170a2c0c574840d009e48cc557404f94161bc4084804509fe11448f98b830bd607c40278cf513fe2e1c1bd8b5f250a1aa42ab8ccf093147ce22881b5102e156c24e891b136e38d2856ca2709fe042459e8b4f008a2c6485681e303e2075c07a8a9117062abc8f98b870be234728f9c0e502120e5440a82150e8e493c61a8451160542b65058109008a13fc67c8cf10122024c5c38aaf1606114485691f3250b20543fe881317062e2c5c285eb1ad640da8f9c747042a0e548f9891b123226dc47f927315223e247d48b850aa61a745d15273881e039419851f3872a395424d8b85081e) (ReplayFast.packedGroup 6 0x2e1c37f90fc8ce72e244af89e111b6103c200840d15222cfc3d3826115d21b7c33987ef10061cdc37f8b8a8ce722145e7836d12a223243088aaf021e02740a285c90aa2067c3ad86eb0dfe111c3e98b8a8c23213c48d888511d60b2c2288083093e0a541c8837d04450c9e1658bb3141215a44af88ad00be13fc31185bd0c7e19043108b8b155e02fc4018453010622143078c3f081e10040a08182864b2ecc504856909fe0db402f809f0e02154431185bd0c7e19045c58aaf100611543088621017e2224447884f13e2246c32d849d06ce142c193832510b11886013802d190e2d7a308c09f0e0215442e182dd23fe2b32301ca090ad20db4208880f0c061844581809f0e021544311863f0c82196c5c58aaf13e2115448f849d09360b741c98acd24c629c2308ca09101e10442b4836d00be183c224c449155d183e1658f6108a231fa224c641013a05e637d8550828713fc1b68bb31412017c924863516060b2c3088a9101ca103c0a18a71021217ac2e481790c422e24336866f0c1e1fbc41c81db02c22e1c5578bd7072a245c6fe417990661bec8e6415b80562b320a1c6111522103c072924916060b2c1b6895f115a28241c980290e862e2433988a51166246c08d815b092e05e422481428ce720cc02f884f11ca02fc2b2850716be49dc81f86df15d118469248b03059618d41b68a090c2229c406f839300521d0c5c488330c3619cc33681d50b962abc092808311451d0e014839301be492458186350c920db44af89811412017c20887431716209c37f87390e6e1a6c3638215099e1d347c6474385961fdc22984a11236247448a884f114e2f3c05a8cd90106354c3ad862f0fb118469248b03059618d4324836d129a25cc02f8115021217ac0f391d10b9240dc33787ef106620e43ad8b8b0bf62e245c3845308221d0c1ca849b1236246448b884f18e2278c3c287bb0bc6141c01680be86db121c0d081c3037a06c40e48a7115222abc5c181090bd61904910809d22aa066492491fb033a05940a2813506da120200ac04f144e13f45058b19002a2d3c5268baf042a41643088bc122ae4a6c94e92a193d24a7e0e488e917054a763a3874d170e20b45c4529b944e013c00a8b4f163229345d790590c222f041ff840f080210442068a91167e2e24574882d0c3a01e468f8757050a13543e383f90d6a05bc65880f2a2af0b741658acd181e2c0a4f4c4a11236246442788ff066200140058c1e91d306840e181bd036229c45489157155d18464af8979042a140436386e10dba2ba45c4805d081a0b5c93b874d181a23a40de81c913d218443dd50598fde2f0436e8b8910121fdc5c3905917154a664278d90a4f7234c60c4e61801e02da605c5db24f52ebe1bd839307220df45388acd165a1adc0248bae8c2b00b40e488150bb2395c6f98bc51316275444491710cbe334429f8743016e016c30a4015809e005452684fd141615642ae8b5f17061ad42f3883f0e76148483f4015944e2c640278c0b107e423c2bd8bc10eb214947f78f0b034239845268b8915d22a4410a801525321d3420e805d01ca4a5e43289010661302e5138b19009e423c5c18759181639845268b89042a4a640e281bf14e22a448318acd04363dec574805d0dae106c169827911c62f64123869b0d4e32c45af4c0ba11e1d6458c8c0b1cc30dec94b8a71072e0e041cd8acd165a39845c35297a0c62b341cc8f65970e3a76359883b1d39302e513804f09fa2c648478a0b149a2e2410a92991eca002c06f929714e22ba483186d708362b341698c0b183d3d96513908f009e2c643ac80152536293494c821517123d945c386b310761da474e87990af629c42e58ae900ba3dfa94dc4fd1416188c3128b8b0ede469e41491a69ecb201c5138b19042a013c5268f6518ee2ba4538805d20c62f6c1698acca53300a40158a7120c62b3294bca271632037c0728a711522418c10d8f7a9ecb289c58c8215009e293463b8a7120c6086c7bd8a9100b6181c42e8f6498ef177463b4f7b8dc23dea730c6b70eea398200ac00f0012005425e84c90cfa29345af86b517ea2f743c984f117f629c42df8b87003a2b341cd869920a20b1c37e8b02a52b1a943a387390e6a1fbc36389931c554a4e3418720a5233f7405c528d8e624a3439d5277841e49da947c2ed0e694a3615d86eb18554a2e02e82d7183d4a262af91dca50f335c05c52858d4a00ac16e8d990a0e41427b3cf6724e54a0e1c886a705ba414292dc6dd24b54a061858734a4ef103413c486f90de49ca92dc6f90e6148de3528786a43b27546f984e48be71ae42f984eca38b047445288a910ca27c4281850b0cad303660684a0a21f2ec47fb50f58c6a40927fdc63f0b913dae1978f6790c2240a71fc10924b535560f8910e939338bc8fe46e7800a001c197404f809e025429684fd144e2c644a78b6b12521b9c56680451e3a2cb44e484c31aaa154c7178d6b170a2e0c71f8b870d5220442ec8e7113aa37cc67f4e7187061d1c3c54e3f809e35542a386e7159a1aec7384ccf808a04246674d55809e02543738acd008a35548fe8b849aab27240278a27012a1b9c5668045163235545388d6d82122f426aac4fd16d6158c2618095008a3c74596894f125214b406f8381006235545c3823121ae422426d8025155e2d3c34f84e301ee))) (q (q (ReplayFast.packedGroup 6 0x1abc1cc803304122ecc5b584c3149a2e144a7856505c224a412388d5126a136c2714da78be247d26add2631599354e0848b5f152217bc02581e5026534c602485ef0d7a145a653cda7065d31fe04e8edc987b043c906458185c600a42b886a91f49139e1168d5a85db0c0c7bd40158b0213f450580150b1a16442a98a271632013c5268b5f005a139c5a78b830392184456682ed0d462e1c0c78a7101be0e4c2ed8125114a213c6f988b309922c0c1659166975f0ffc19842ed941607243088acd0d6e00b43e98df3178a22944ea888925160bb45748baf13d629c40328915165a2e1c2ec88151ce127ae06f85db024924560248f1a8fa7282c26484e911be176c5c3818f14e11846016820907220b743539051048e003c46a893519ae138c29d8d9089cf289c027858109fa282c52680150b1a2d7c01685910aa62c643e98915159a18445c18a71038a037c2ed8ff7114a213c6f986a709ce13a429d8e60922b160451380150b222e0c2c68b5f0fa629c42ed804f149a071458c80df0d6e0c2401685190a3614742a984c9122a096c10e89a3170e1da441d88b30f361d6421d921720d9268e26486a31c22411a48ac37b079204945c388a50d46329a3e9cb19021224542c084fd1416289c00a85910b1a2d7c5c1804f149a140458c895f134600b43868e9d20c62e1c566821509921a8c2ec874711be24bc6f9893512ca275446a878b048e201c16986da8b0300542a98a271632013c5b584f9141615242a285470b0a16043e989eb149a2d7c261802d170638fc10a8b870d4617643a384e91c3224bc6f98935169e25944ea88d520c61b643c58acd15d21fec123824306062e2c163821f211a2c0a614c20905ba2f6a5f8c049078e31a209ac5cb0bb204d41e58b8693d72dac27c8a0b144e013c58c80150a8e16142c087d30a8a27ac5a783951c7e2e1a4f5ca27009e2c6400a8b6b09f2282c2a385850b021f4c084891586f6184456683090d6e01240328fe9165a17c41c18b868fa71f4c538839707022b3475e8b2c8fa72e0c5af84c3149a00b402f8a7101be07142ed82a9842a3dfa032c049045a0ed412c4015944e2c6400a804f149a01941548b870fa62b3401586a5073213f4505821505761c3412388d519ae24545a782f706062c0c574808700ba2fc460f80b916be157435a8cb1170629c47f781b7152124561cc82150d4a091c4678c3111aa335c3a384fd141614044af89a3253e4a2c60f800b001e0cc41b684110db51f4e3a384fd1416085415d86b706120bfc5a78ae9072a103495087ef0ffa20245c5925b17110aa651380151632013c526806509fa085415d876911662c0c48a82a9159a0c2411882ff031e48c45a78ae914e22e2c02e840d01be0e4c01481c308a627aa154ca271632013c00a8915149a019401587d3169e0e445138b19009e00545268065122a00ac3e98b4f09fa282c4598b03010e1acc10a82bb05522fc45af8cb114e2037c0e18df097e31564353907c8553289c00a8b19009e293403288b30476245401587d3061e1b845a784fd1416085415d805900b62a4415484dd0ab21a9c26a82471a7223545c18cd703920bb2154ca271632013c00a8a4d00b62a4402c8065116608ec48a802b0fa60c3c3708b4f043613f45058b03010e1da4359894f12522d7c26c87931fc232c42f6851f003600740798a711d2e462c0e186230e524a343cc855d0eb22e0c2228f9d0f8a3b4415482868fa70aec18187d300ba2ba248ac4bd09921e4c5af48b3846e48523e9c4fd141608548f08e9d170629c42ae81c501be2f6a032c2150576135c27f862116d6017c2678065169e0c241818acd15d2184436c836d170e1e4c74e8b5f14e21a9c06f88c686db1d1c7594065899e017c37d821505760db44598b87072a1d1c9428acd0d6e0bcc17f8bfb16062ba45af87d300c922ce3c9918b16be08c42b292831599228e93d88a48c230dec1cc839706fe2e1c53886111659209e1cb812485db0aec6c8928b010e2ba41768b028fa71034443884f1812246c93b849709421b1c22987ef17161bfc398450380be335c4308503017d1d0e072805b1ed51b7e3b683b31ed918ce3598e648c231acc41d8e64889316fc00e8698828700642a84015802a013c51381430c222c645268b4f09f2282c22486b50c662e1c26b86fb1bc62fec10a84cf0b964a54566463389ae30f2224c05f09f2282c5af84c3005a11245388633170607142ed8673170e1acc41d91848ce7037c261839b042a471a319c0df107e18cc5c38bc1042a1d1c35186c71f1918ce41f86b32309112622484f914162e0c41f81f323a1112627c8a0b16be3d9431981b3089118ce2b4805f09f2282c261802d0bb218cc9238b0313ea418c1638acc8c67188c2ec8a0b0c7e253c5c589290ff619744c58df309b61382308c01516d5183e3638bc08c0717ac8f8432798523642192cbf11b21050e00a804f144e2c6427f8bb31412293402f836d02862e0c2b48603064a2c0c16583270dbe188405f8611109e246c3074621805200b43108a710bde2d7a308c95f11b610042068261167e103c548884f1236223c4f886df059628242b4836d12a223244c086730b961704308865d155e18cc04e814508a6066424f81cf072629c2307c2cb06da183c24e8aaf08a602746988b8a8dbf1fbc40188151716) (ReplayFast.packedGroup 6 0xcac566856b09fe017c06f8029033e2d3c03e85c90b96057405f88891a563364823837b07022e1c6ac8b2c82bb172c5268b8506562b341678b03013e08a48bb804d16be19cc5c385e90b42331a03ec04f144e29340d58b6b002a2e142b58b1909fe017c06f8029033e2d3c31186350a96153431f8b8317161ffc03e8a9102ba181409f865b167e262c42780bf1ba20b6c58182b515d101f65b58a2709fe18d45c18015170a18fc5c587ff0a9a152c3118b19009e29340d5832b159a15ac02f80df0052067c5a780fb01e6052c03e8263063e2cfc1138b03059e1bbc6e88083057222144758bcf05360f843eb432b8ad6017c1cb906e844f08a41139177165a01341c080f916be176c865426392be22b446d856b00be0f640a082b91606098c15a8ae9041e0b6c36982770a06239a15ccdd10106310203ec4ff0c7e2e2c2a6854b088e117422f8457165a2c0c59f823305620adc15c842706ee0de403e84ad07e6059a0cfc39303862e142b582e3017e22244278d2b1236046c07b84810942127c200840f167e2a440cf8cd90c7e19045c58455155d067e22380f70b86067c55780f908aa2cb43b98b8a833f02740a2819e82b71d9c61e41358ff21f5a07dc015170a03ec513804f149a016c084814b01ea2c64072815b026a00b42b88b4f0c420cac3e98acd04121ab43538b870be20f2c6d38fe90342007482891a106fe2cb23e9c32b144e2c6407d80e5029603d40278a4d00b604d40ad8b4f0c4213f45058571005a04240248bf1078e458c0d081d91fd22e0c55785cb0be2306c34bc811170d0cae513804f163203ec0a580f502b603945268135169e15c4016805b02120b3c16d82e116062ba45668049078e3d1c7f48b8709920caa310c4ff0c420b3c17088d08c432dac2618bb30ae200b431081a11aa60cb2310c10917e2369c5668b8704120e6435388c68c2348a40a3899a826b289c0278b1901f6052c07a815b0c2204d41708acd00922d7c30ac5ef1a6243c2308c14b03422d3c5af850b8bde0dbe02591d2826b04d44448bd9144e013c58c80fb029603d40ad8109169e2d7c2f7804b1fd20dec1e383cb159a2e1c104802b0d56091a09ac0fb144e016c0278b19029603d40ad8109026a13f45b5856b169e2d7c05f85ef009600ac7f483c7159904d609a8b5e865b00b4500415b881e04240728a4d00b606f4171815b16be00b42b880bf110e213c5eb891b02c20cb450584f90c220dbc56680491a3a04dc5c3837b10261282196c4fd0a5a2dac2858d5282b70b8c08485ef0096120409b837b0942246c427813509fa1a5a09aca0b09fe307c698815a81f7005408a8a271632013c09a810901f613f42808a0b169e2a445268b85129a157c17189730c2a2d7c2f7804b1a62145c2408acd0d361ae410483910056091c5c388d511ae335c64489d90e4a15046c881c906591856084836f0902282c171855f021218540e481b117062abc8de869f23f62e1c3ad876f072a1d1c3c18b8b2272275230ac02d05c6282c2af81090c222b340248615031e08c434f8b83170e00940f383950e8e02047968d91165a222463890168c2b063c34f84c9170e0e542ec87471c310dbe0168a0b12be25e42af81090be217ac2408b8717060e5435481c90c2a184429b8acd0fa62f1c8b840fb802a289c0278b19026a2ecc5488b6b149a2e145a7805f0ad60b8c07d85eb0bde2e0c2d08b5f039218842618d53017d03ee5d984ff01f62d7c025869681f72d3c4a7892905c615ac02f802d0986354c1b78049159a08241c886a709b603ea240c813102e20045c38b831b6e2e2a1b7c95f11022d3c08480bf017206840e481b1010204cc5c18aaf011e009431a899b028a06748fd828b02ca0dbc6ea87df0901354e4a7892911122f1426d8c478d3e138a34bc4ff0212321c2a48545004a1a5c2e448d19ab62c0a189c1c90cb508b63c587830b963bea09aca27009e2c6400a813501ea079406c8109045a0c4c5c385f10796311c8009143004e007456691a1041229345c28b6b16be2cb402f82e109861a9c1bf88c68627079408480d9149a2e145b5805f0ad60c4c8a18b5f005a1aa4261832b20022b3410482e10732231a195c6a90b9613a4497821510b90c4e02f80d906f60f1c566820905c200ac35584cf118d08b608481e5163213f45058a4d170a157c1168b5f0bde012c7c18d310a2e311c1bd8acd0d362e1c10482e10056091c46a88d719ae32248ee8b8b08622e0c4088ba10e4a2c0c2a080bd036645bc557422d89fa282c5268b850abe04240f28b19005a08b45c385f10796311c800801d159a082435382e123422cb41bf8247119e235c6188c8911a21da44af890f06562cfc21383130eb21e72468c7ef104a1c943768b8a8627121c3d88831097612dc3ce84630e7a0c4c198826d08410cae18c832f06561cf4204879d10622e22116c4fd14162934016855f02121aa43568acd00920f1c8b190011706172c2df88110fa637cc4ea8e71165a08b46868f748d5b1aa401684fd1416157c10482e10732091c46a88d7126a32248ee8b8b08622e0c40885d90e4a14e435641359aa6042470884fd14162a445268b8503ca00b42ac8bf11b4e2b345c382090d4e0b841cc824711aa235c49a8c8923ba2e2c2188b83026a1ab429d88d09c23354c54881e517e22b340848da7170e)) (q (ReplayFast.packedGroup 6 0x13244fa4e198bbe3fd25d6c5d7175918ce2ec8e188b470e642d1404f8e92013a1b6c20b06d90ee61dc8632998b15ac6624f818abe476a7bdc5cf239130062b38c009837157460d4f75861a426a7b2c6a11fbd37ee28d8dfa9ebf07247ec497f836a25fa742c8071d093d662f88fb69e9f00a47d24f4980523ed27a3c06b1f4538860238e209e3700cc7a74efb80963d7a4e2c0091389244e2ea89129353159c4d449e38ba6278a473c5c311cd140e018850293d700c44f54ef389fa31224e8c1b113a13b3e1c48ece8fbf0ebc3ef436788aa0d9a76ec399240137a61cc8de89d7b0b548f44eb38056470a5dbc01d176d32362b68c8c846b08d488e4ea78b9e3f12738c5eb1f5d39b60238f809cd3011c7364e6582224902708c075247538360f08f489bb71614924467183da19c26dec593203d357608390da9ab70ec48d24d5987764632699c7031a65354e0f491109a3b076c8aa4cc783da432264bc1f32125322e2ce90b898d70c347064c4183d23faa59fc0ef18d52c661198d5c941721444364a018d461b5c64b49f389ca41cc29784da93c71a8c2628745205d01f6114807c934717bc02581328ee3070c0d88a5a82071dc423e810306ee0de41d5831e92e71d643cd49178b224782473c5bd0f421e641df875891a30e74162906a916b0e740dc811a915b011412847df88da207c17d84b48fa719e43408cd08f7727cc0924773808a34b238dc1c1101e183420b891d122e22d44f190230b721eea356c1bb180d1a5e35287450f0d19f62ee838f057119ce0e984bb087210d410e462f817e2f6c447867d1915188635d83c905f6012475345798216376a213c65f203a262215cc7fb0eba1e120cfc5cf01f715a4886407d85ce0952027c0e3073615e200ac50109fd004e51380fb14e201f427e8a0b009e29340148b1901be03cc00a8b850abe067c0098b4f07260b8c15c84271112223c6958bc517b2322408d80f70c4203e422b8aae8c432e1417184fd1416157c31084811c6518865058b2d12a223245c286eb0a721bc493882251ce608545af823d0d7a2b3222bc4fd1416120471986ed17161dbc61e442785c613f4505855f183e364402c805b0a8202145488aaf021e120471989b71236499c2508b8907fe100430e8b3f065705140b742b985c613f4505855f0052172c2e0812509022294113c84f136e36442a08e328027289c58c80fb01e6013c5268a7100fa00545c2819f09fa282c2af8029044e004c5c382b90b9617b45af8427159a08c4195442780520e5c17086a71e9d0ae65138b1901f629c403e84fd1416013c526822700ba2ba40098b8708ae2b341cb862100b62a4421c800d00b203cc00a8b85033e157c014821b0d42091c46a88d719ae32246c88541010e1c8458186c71de5004e51380fb14e201f427e8a0b009e2934113805b1522003c0068b1901e600545c2819f0abe00a4213862100260ae45664013873613f4505855f0052037c35580131b7a091c5af80f711aa229c66b81251b2217740408085170637dc557442796320e6c01485cb0b7a170482388a913b21ddc3ab87470d3a1a2c11691230d8e1fbc5a68b88844f289c58c80fb01e6013c5268a7100fa00545c2819f09fa282c2af802901be089c16782e116062b3411484270c42172c2de85c106562e1c1cd9047114a213c05b80850a7e2abc63b8e5103c22e0a310c015144e2e140278a4d05c22b3407d8a7100fa13f45058b1901e6067c2af802908ae2e1c15cc2b90a07177c4d1445787921aec8c9442785c22b341678b0304520b6c57487ef0e36109c22b8b8707921aec73444578fde1ddc408880517062e2430b86e308761d5c3e4442789fa282c2af80291632172c1958b87208e20444528b83109e37cc4ff80b716be14ec8f6432b8b822c6406f85e90bda0f245c18b5f234249d41c08b2c844f13f45c280291632037c11384fd1416157c05f888f191208545ed867d0d061c9a113ca0b170a157c01480bf11122f1406f832b044e170c5c28a0b0dd614e437686f124e22e2c5818b5f046e1a6431b86b90d2e2e0a195c7ef14160cac37586ed0de22e2c581876f23710cae505855f0052037c113c0bf111e322410a8bdb0cfa4a4a0cfc4fd1416157c01480df034207140e181b703562e0c5a78a91155e18647a48f271dae2c0c5748b5f059e021c02e820f0172221c264885c80fb013c5138a4d16d6017c5d984ff002a2c6406f8029033e2d3c03e875b170a16fc2e185c70ad6257c4c08227034207140db81ab170618bc5488aaf18fe3d24338809d033a2e2c5818b89088e1bbc16786cf0fe63d62113c32b159a109c22b8227170d115e2e385c30b7e3a5a213c5bf05732d7c131c04d02bb1af4617407d944e2dac58c8015009e293427f805f01be00a40cf8b4f17662e142b5807d155e043c04e86410b920574131832b017e2b3444490831a562cb41c08cd884c7172c087894f125206840e28ee11ca22e0c5c58b030bd2179c3778b8716be1fe435484db1c850576320810f170a293402f80df0052067c5a782cf02ba2c0c0d080a080fb013c5138a4d16d600545c2856b163213fc02f80df0052067c5a781ab06562b3403e80f70226006c2e08b2d0702046c452884f017e374416d8b0315d23d1c5c390f116be089e2ef867280fb289c58c804f149a2dac00a8b850356) (ReplayFast.packedGroup 6 0x4cde2fe90969c1711e47055335902e2d52413c0e3104d348e74f8d22a66723544538ddea6631acc99351b98e1246e2997c39f0f05419e2b29066a65b0b745a9532b83522ad2833c1bf00c635e2177c2ef20cd4ca63fc8ea2a64f38bc7ae47df88761f7a992c47104d54c8e57e82c115c54c86384847f0fd902ee2b982e301754c7e2e881c71112223c69589f1024a16cc87b531d87420e7c52e531b902a20445a953199602109a1a5cfdb069603d2954c55f25514ac641c92b0a62f1d2c6cc4d9583e2164c0288f790b8a36542fa4f2583ce3c9298ac5e7008e3ca2989c5e90c2e20bc33685c31d7d4c46109805d0d9a3e32987c1f5060212ea986c355069e10dc3aa530b8866085c1a750b9837242e2984c6a5073e1d142eb91cb182a277a7eec7ef1fb94c1e01883a113c54a6e0e1929a9c93392488853058d9220145d34d3f8b2607d469f53038722091a980c39f0e9208249394f5b90260e847ad52ff81ce475a317c05b0c5d397e042844d1cbd4bf60f1917ea5f71a9c7a652f98c024ae297bc6cd042636ca97ac5b10c654bce4dd8c7319ae4bc632e853f1b214bbe6f989b7238d4bb63aa835687e70fcc0a452eb8c02256a974c1bf1bb14b9e2e692a0a5cb26ec71952e3936a3e8a612c08508aa30927c3c20d1f0d1a0e02d80e510b918be317868317b549463b29250a5c326dc5d352df80ba217296ec98b22e13b2e3608eca9d731ae475c52db81c200c426387baa5b324bc27444e193e24a9427052d789a2083492d52d583d212ea969c03b13c54b461aa8351086a03c2213c5dd024a109c45485b11a894b3e35c85ed0f3d4b363a5861517d94b2e183909ca59319744c48d2b024600148654fed90763fb2963c22504814b1621b8350a5871ffc2ad81c5010e0b3c192914c995332a438e52c1936e3b4a95fc53f0cb93d5e01b85db1a562f147ab8124a57b038401786a1041a279294dc02905c64a6c09252bb8ab6047c86588a50a7a26dc71952b98066174c74652b784260b6c5f552b59be6256a959c38d13c53ebe6398cd71f5e196a69acd3513154ac635987691d7d4abe16d805d041e2f6a956c05d1c494aae07c8184a5530b3c04380bca54f235c6448ba099ab335412252a58a6e1972951c73d1bb14a8634f8555005a0b8c2748227178a262c4448fb49bb3039c6ec529f8caa18564b3898680ab015430a529d85c6089c769507d8e9617fc4ee4c0b8aaa00c460581250a6e41f294dc22711494a565e68beca527155c80b49df805e08344ef4f5b838600a4171855f024a3d6c392528d81b22f0a942c1b72507016c7bf527b8abe0b3c3788087017a336c71942278abe089a608c98b131226dc63887d3182108ae115927aa0eb239413c4823904641d293dc05305e2096293ac8110b9e1e2a938c05b0c02276a139cc3112ca21741398330a4cf20fc2bd4ca59022173c652525b8bfe1b244cb52498c2e20dc910524783ea164c41b8d92a3e708140178ff71efe229446991f31c9948862c99220a483068491dc5fb1e1548de2eb85ff100e109a914c7050d3148860fa8f0aa4331a8417088c6a42f106474550938376424a906c6cd1c9948061848e39211d37d66fa8786a3ff180440889dca3eb1aac45288a911a639344ec82470e2a1e2a8f9c271048d47c639f9236a3d301d40f18170a3c3173c4ee418181f206028edc6a51f7940d60f39034914708340e191930d4a228a8ebc05b17a644728e9c087059636428e6ccdb1b21255626880e10bae1d147bf815912a9472634e8e269b4b36944da51c789be14e471948fd91fa3b7239dc6e105fe1b042c888390e75470e6f984dea34b164c37083051cf1464e07085d71fed44862e7881513e227648908beca31b18343dd51858aae00cc4f151578b9a1554839515581c200bc8154e898ab6173c7bd8e88a27315544f15137a3e6233a891c69f09d1447602d81bd183d44460dc8c06a21b15647a750c98d9a084c2d44e278bae204c16c86cd0e8a43245d345a989a203ac3a78e2682c3081403381b920da16a40b050fd8b1e2fda5d4cdb1175143c60e180351ae5432666991ca98eb0b5c02e80290386081407090c88943203c2ff8c7509413a2e0338e8aa1b7370c11e50c9983e221c444885d1a5616a409250b980ce3dfa851c247175627ca84dc6d712c940de35190a3202d19ae3358cea8b3b17ac2ce81f1206d2fbe30081c117dd23f647e8e2a9d3723fc74d509380ce181c06d8e1b0cb1420e60a8da2a0fb2ed46e7506d805e036c46350599c4a00448285023902636ca80fc9931f7931f61808c7ca03b186476b8c36a02f174c262921896f31acc5bc4dc980763722800c7590f3137261cb84c504161a9c6e48ff5807641ca7f5c0dd0e9e082c1cb824711aa233c45385bb186204940ab83309e97202c7a54fdf879620f46eb4bf38ade06fc5f94c938606324a7aac17102de074c0a44e019c02049263ecf551c95059e21c81e902cd2ef621d8bbc8813102463e4fd996fe328a7e2c4c51f6f00e48394be98c2e2fa263ec74d066127962e889e497af263c4bd45af905a31f20b0c0e11fee22845eb802f082608140b085af1efd3ed640b82e30cba3ebe29f80bc9c2f0afc70b4fa585a644da129c6bb0792094a7d1c55b23ad280639f8a0093e71a9c4f94c29805630a27c1c03124e93d5e2d68f5693eb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x516e2eb80e11f673ecc4ed545980b23e32a2bc5fd0ac24ae2214c6e110d60a0c144842904d551561a8843f01e11b061e186c126e51b0e02686c2a8a71d4c1aa8351088603c2a28c567102e264296ac43525a94d1621a9344a89f04240f29032a23326ec2d89118977f085c03b82fd177d4dce10b93729ac70c2c6b140518bde0144643544d85760352a25c2e303925082a24c7f5229950fea1f84e8a21b1abc16e910ca88f15842aa886ca88b15942ac886ca887017c0e1832ca883130c02f85651b7550fe6f988a5222150f60fa8c1684670ac4119446388d2118c190543b850e0a24a1cc26506294c3e219930ea86f38bc04a8ef0a86b011c6b79102a0b30714017805f20b150ce17a84b2a8630fdc3e352f18aba15a443650618aba4bc2102c02b040a4182849c41f212504c60218df9026129be537942f89fa29b25aed42916b950b653b919b16c950ae27e8b70a85313f45ad542780b62a02a12d14514911c063808bb6a5e7071497954238cb22f343564e5b93ae229c72d54218bb200b42b988110d52003c6bc4fad8bd601240848fac9d3f3a7c259541f8dda2232a0ec10903e240cc7ac49338746177c49948b581b603e445a4e4380be28226bcc55b1c861c9429b9078801f14e42a08d79001e2f9a3e8c55b0dda18943e852bf8ab60b8495f541b834e35c2a0ccbb52381505e31394158cb6169c32e54138bae472aa08c5cf27cd26462fe81c70ba226428dcc63f237133f62ea8817038e1c944dd893518e633f426f52bfa2b2071495f540f83b2450a711c56d038e388aa06c5350a6206123b3c76710321e6aa05c0590a55502616d8a5ea80f078c54442b5856a08caa02c627179127b608789eca80707247da50f5822643d23c6c63502121e342e44cf1821233c228accd70a2a02fc2fd81a11ba90a8e14482a3050d500613287aea7ff200424f53fd94d20b8c5194c5b92861c9c0018c5b0a191eb63b388250f5933c60248cf0a7f70e1411f53f987163e6a3c6c109008647dc3c68cf4a7ef37cc1c38f18a7eb1fbc7d853f384120dfc9c353f185c60b641668a0d142e28649f7c0451ad621aa9f6c1c71fed3fe62b68ff8a7d71aa42ad881305c6072401684e111be2f1c97851498ab6173c16f86ab073e204c9d7802b03924bcc4479148a7d32bbc4358b08a7cf31cc66b92f0a7cb297c4358a60a7c718dc5b453e18742071c66152f183924bc29efc0ef23d14f761668abca5334a6445253dba7aa2b1c0178a6a9e5f20ac7974937a7222b1c0158a468d9f18243a086cf126d4f6655393d781f22c929eac0330062297263fcad718fe2a729e9c5eb1ba94f4626386a9005a3dca9e7c02d25514f363138aa6a6df4dbc51993cb805a29aa9e4c1b3038a296a9e3c4b10f914f163a4839b0f754f0e16789fc8da701ac36982c312854f063f78ca2a77f207c56b53bd81c20e8c01784269f5f0b84015855b25e61c942d38faf13754eee16a8bbd14754bce2ad82e125e61c929dcc62715394ede07083a31fed4ed60178a32932b24d446a8e29002e265412153b38aaa2f22730c657131626244278e6112a54ec62ff90409f87016c3008fc2a75f072489053ad9426397450d53ab8baa3dfa9d4c0f51aa9386e2e786010382386c9a553a783823762704ce090f0d1386444888f178a13829d2c02d14a5451e0d09146a747454453c500d8b2a0c1480642f981260be406a53a19b86368a9cec84f27394e7e7ab8125111222949cecdf322cd4e6e18b8374a73304cc09c83c501e925063158940a72f1fd46ec4ba5810e2e929cac0eb04121d2419853938c024d729c8c02d006628e29c7c1c90ade4dd28fcc46123f109a62e7805f00560b74134538d87fe4e2e3d287c6a7131fec5ac5375873e1abc9ba538790c2235411e5385838a0724534538380b6231a134c5fd0ad2072440a8e58846711a411982689d93190476453818ff618a432a46758c6a17ac4198674a6ff16e4463537d8f4a3b3a9bdc56f038a3a129bcc5cd171d4dde16591dea6eb205490e537385fe096a9b8c05d15dd4dbe0148031148d41662b49058a6db177c261936b8aca13a29b4d1031565281612e8a04a083173c4039040a6cf01cc60b53658eba03fa4f6c1dd13d94d8e26386af09d14d8602e8aba82c30b440b046ff8dfe43729afc3a10bae038c3a4812522d7338c8b551e1902247822cfc3a3038a1abc2b784270b66167a4c8c99121ed041608285c8a6bb189c32b4bef97de2a529adc5fb12cd128620884a0a6b3203c5f64c838732320a04bc1dd012d3bf63118efc8b6f20442db535796060af45745355834202f29a9c5d7193e338c7dc5011836e40425f0c1b717c240429a8ca9d1dae29fa4d3c87d134d4d3e2928f0a9bfb30cc6fe4fa580c23e929a6c623185516d61d085b4a69707043008beca5eb0e8498c521d8b3e2dfc97a459f8b9a2dfc2cf4bad902207142dbcf7b084d16d62eb85b7114a22a46f985b48b6f175c0928bad0b6e487298cc815038e4c629a4cbb5193d16d64ec85b509c94d1e0a281fea68b07b425d4fb98e823ee230dc61b1e15327e0dc8c9ea68706ec64f534195aa331c53f533f8c6a17a42c3883d03ea19d28a5c82522954ce60e29336897f12fc99c533d836602da301c1f30c053f6640a85cf16023f62798c8890b9a3cc299dc38316494ce62fe85cd13b9) (ReplayFast.packedGroup 6 0x3bec26884fd04de1d141fa8a7f14722b1c073805b005a174c70f9463042624bc6f98abb12ce40e4181860d159e2b5470a908e87eb1d140818d19077a3bec268820d07ea291c0158a8b01ce016c4328f8d20722d842f581f3107e38545f491ab16ce1b5c57150398b9e4baa68cc43501de079468c85250a5205c268cc1e501de10d41de8d19060608641ab930d0eaa20d430e84b723f21f121fac20d0e8a040c77d84d509a213f413793910ba6518c6f98e2907ea40e451a80e712b6005c306860100b2295477f8a4ea073040c27e826f27220fd43a284d1041a518c49789650d8e174c1de8b3f086a03bc7f7801d149e155468c82bb06063d3410c838d06ae29043aa911b08c220d47b0c61d0f8934660f280ef086a0ef409584bb043220d497643f58e8a134410684fd04de518c49789650d8e2f144448df3131638a41fa8d191c17039c02d80169a331d14268820d09fa09bca31892f12ca1b1c5e28889077a346454985eb03e620fc70a8be923562a6436b8a809a3315642e983bd0c22016402e800b15023a9c95c843306062a642fd8285106a1f1425a83ef04d6481c3d746118ab2042470f80d90e5e29f40ec813b18d216f400c86108e5f021499e43f589fa09bc2ac85d3077a2cfc21a80ef03ca3fbc00e884b07ea3d3405c872f071a02145978ab108d6446a1fac2bb058e0b4c1fa812b0dfa2b62397c5590ba63d341c6872e9097016400581710f7b17ec95c472f8ab2174c70f85b30172021c29f86550fde1fec25d82f7161a1cb68ce8af687eb2cfc15d82c705a604ac5db8ad8825710cc1de80ef03ca01e478984b3050a1d546918352820713fc26b8f3d09a2040c13d939102562d4c5aa8ac5148a2d2c365856b0e8a08346cb901684f713445638b65148e2d8c5ad820d0e8a00ac02f86cb0ad63e344b085b3127d04ae27f84d71e7a1b14268939102562dc45698a53172a083402f85650d960b840978a9701ce216489a412f82122cfc773801d0b9616fc68c8fc682574e4426884ff0a5a174c09580e729062b24524886d041a016c49380171c5227ca095c5d327221344084812b14fe28e45648ad11dce017c2b286cb0bd613a456791cf125d04ae26884ff0a5a04240958a4910da2dbc546892705c215c459f8ee709b600742df85eb0d322db437588111b5904ae3a28109025628d45288ee70d9617ac7378a4e825708342e98745077a1344084805f0aca4dac4978df310ba25944c585b30d962a5459f8ee7003a17ac6998b8d17321fec9598655166218a488d846b1565040e26884ff09ae3cf408486fb29022d545628b49148a2d2c2e9803329064dac5448df313aa04bc00e810302562d443478635220904be01984d126d624d446a8bc511120834084812f06f64dfc12182c7043e45dc57d412f81de159401981091cba31a455381a118463a54040884b15f5040e01984d10ba64dac6f989d50e8a1bec084801d02561a3c081837b075604bc3688b250b921d7431f8b5882571a64739875b164a0e3434b41038e8a134410680330ba64dac49789650daa2d5c36c8ae10d8e017c42e85b301de1594084868f020604ec2e481a10c462f22081c68f0032007421f803309a2017c10685d326d624bc42e85b3178a22246f989d5131603bc2b287450df604242de812b0aa21cbc396810304f62bec163937f1ec20e345538b25133605141ba826b066e0a0213dc01d087e0acc13283f5069e0dd413d8b2502e20e343de82b90fd62d621fac019003a0fd419087eb1c162d649c08aa68207006400e803309a2174c9b58bc5111203bc2b2805f06a61f041fa8afb058e4dfc7b0838d154e2c944cd814502061eba1fac3f5064240e43d7548189a213fc26b8f3d0c0651fca408ac716ca2a2c5238b6116b608343a280e70056017ca42c5cf0bfa276aa40c4ff0c061344a4080e7272252145b88ad314a62e3c034820d0aca1734a395485a722039c26887450ba6520c5648a4916da08349385483a722039c034860b0ba613443a2895b1be6405c4ed8565041a28e2a40c4ff28fe180c1de86fb02122a5c5468a9314fe1d1473786c70db21b545408a99060620d48d5912b0e6e1a3c34885490a8a009409585c89e7b04242f7804b17ea3cf42a48691004951fe37d83bd02122cfc21a81e51dce007400c85bf0b7a1a642a8872f0e5a12ea88cc6cd05b213442ad88170e4e446497b547580622f0c93f545580ba038401481c310b251d2214c0771c5e10a270dc8151c351efe290851f0f7d387e2ac802d1c3d3df601885631efa42521aac21728aa0d52a3ec6cb1b6616c44a14e8d8062133c07085d50c121d2c74646158c0218549a5547b8d9a0b0c862547981b642e2a3bc5fb0f8d51d6444928a980b084c60252d1837618043dd51b5a5a246d41a95027873a00cc2b081c7204e41caa39c0171c5241ca9b5c6a726d551c61cf88150bfa334465189d5000a372aa37c3a301c2231aa36c02b048e2354453855d038a41440058ff6a8d71b346bf54698baa13942979072a8cf005c42c8e291112138c29d80b8a8cb1b5c7c654638ba640daa2fc221270d4dfe267820d0d4e00cc9bf85ad0b56517a9bfc20d00661a9c12388d5126a133ca2e850d26fd51867a685ad118d39be267820d0d4e00cc2b085cd1cdd270635385651381517e6cc8513118d51766cc85071e99)) (q (ReplayFast.packedGroup 6 0x2c2410f87751e0a2ad213dcefb09aa13f413784d10e8a050c5238ac705ba0834015839f1b32306497f86c711ae2a2c9d78b610bd6385430c81e71a72347c5f4805915c640ec5b341438e8a134427e826f02124e442e99463125e37cc5e289351316275444488d5028628e42ac81cf159e385413d8a7f01ce016c0de8967016e17ec0428d1d153909ee70a84fd04de186468f8d1d15762a740d8928a839f15642e98815039218cca0a90610f020dec1c4862705961d6c5608a9d157a08e47824143841a0e7c8ed8c19048e25943c58a4f05761b1c3f78e15178103ee13d814309fe1bec26b8f3d0206042407d86350bd638542e485510ede1dd404e81cf16e22b4c5298a9716ca134402f8565041a00ac0de82dd01ce2f6a0e7c1cf148e2d6c5458ac716d22c9c55481bd05ba017c073802b073e1ff46c28d8e839f4e440e78a7f29062b2213dc4ff09ae3cf4081827b16e22b4c5298b9516ca134402f8565041a00ac16e946128fa0e1440b880116662e3c7758b9c84f709ec9c885d304d228e45648ad10d960b8c4098c5e84d3174c3a284d109fe14b4106839f0256292452882df28b9050e07784ff09ae3cf4081814301f703ec5b88ad314a62d945c784d10aca00ac7988eb281f703ec5238b5b158e09a45b040fba722174c0e78a3915922b3c2b280fb178e405a0a1c6fb021218d42f58e1503ce050c09941cf8ba61d1426884ff0a5a08341cf812b149251741628a3d1bb6293c2b0863282570e7c10685d309a20b7460c937f11aa21b449a892713e5040e08184fd04de13440e7812b16a62d545628a450abe0b843a2820d00561cb454480e700b62184432801724322f6c4dd90391c520dec1c681a123ba2d44a318b2522863bac5b4472d89fa09bc522802b041a2d4c170855f021203bc3968b490bde012c4d181370342079c1bd8b512142091a396c4fd04de2914015820d0e8a2d4c170855f09a2042426e85d328c63d3426a892f178a24d41c68965136a1edc59286c70d924774570877516ae2d6403c861d1d5e07362d0852a8257073c268810309fa09bc1de812b039a294c5288a350e8a039c3968a472366450c52781a10b9e156c8ff472d81ce1d1427e826f14720ef4268939128c6155c6f98bc5126a4ae481c89b50f6e18345278a3b14aa07cc2188433106e295c25d82bb23b9073609581cf09a2040c27e826f039a2b4c5ca8a97041a00ac2af82e101ce016c42c8bdb111206fc0d280b9171e2ad40438e0d1611073626884fd04de1d140e6872d14fe2b1c56891b30abe2b3c2e7881125d11cb627e826f077a18443a284d1041a1cb44cd855f1182016c54591b31525266e5b191b317192306015886113760ef43de91b322862e340d0884b85c22f6a3dec4fd04de2d8c5b082e1086247745b4472d8056173c396805b15162a548a182e1102206840ec8c1b14f91cb62ae861110b2219444490390e5e2a2ca078a7c8c23042406c80e7151617bc0258136839b0ef426884fd04de13749c885d324fe156426a8df31316073453f8ad101ce016c8928e1f159e1a142188ad70ff21bb49e841cd89a213f413785d324fe2f144da8e29125e15643a2820d12ca1b1c0e683f5002e016c54a8a9305c210c48ee8a9a87eb03640738a930bd641ea0e6c4fd04de15642e984dd0c9216840e6805900161ef429541cda4fe2f144448e1f01ce1842095c1cf09a2040c27e826f02122cfc77380270096172c2df85eb025628e45298a4714a2293c93f855710222f1495989b514822e8458c8a3c82572cfc00e81091dce16fc02586c50d321bac2e5802703ca03bc26884fd04de04ac5b28ad3172a15641708fc70d921b345cd81cd15dd04ae0848ee70bd62cfc02581e501de134427e826f0e8a04ac5638b6316c208342af82e1102236cc97b86c915c62d9c0e6c0791e2504ae3a28b3f003a042477385bf00961b1434c86eb0bd6172c01384d109fa09bc93f8559178a24d44da81cd15a22b3c3db8811157638cc9e882bb0d8e04aa0e6c4d109fa09bc59f802702123b9c2e5927f126a23545e288891be6262c49785590e8a0794077843502960ef408a820d1096259470f86c70b660fd423f8f4d13ea090405c838d010e14fc11288c911821cb404281cc8e5b1cbc32a87ef102212dc559846f160d11fe17082d315d90fd627e826f167e009c0848ee70b9649fc5e288890ab204ac15d82e91e9a02e4385838d010e1cb20e7c4d1020613f41378efb07ea2d545628b49148a08349c894631c52073c7058a88839f13f41378efb169213445aa9463126a23545e288891be627544c5892f0ab208343a280ef039e2d442f581e71aea15e43f792b31649073e07784fd04de3bec5a4855916aa174c26a847f00ba002c57092b91d4e10fc2fd8b571096347c0d081cf22522d6440d8dfa88ff13f41378efb169215645aa85d31c3e1cbc2d98aa713360dec7a6878b04860aec16387fb043e2bec5ac86fd013611fc15b499b89fa09bc3978aa7039e03bc5aa8109236e39742de8019133605148828ae105a6081405c838d010e2c948d68afaa20b13f4137843f00f205c430e875516ae0d4c898832124462d621fac1031df6134427e826f1a320fd454b8b6515a6294c073805b272208342ac8859002e387c4448e290b5617342718f8d171e14ec363883f1c2a4a421fac1031a32) (ReplayFast.packedGroup 6 0x2b2c27e8ac8825f03ec0818a5d01c21d142e993d5098e137409786c515a215c49889017157624bc6f98bc50866259c452898b13aa22244da85fb0c5e2b3c2cf84fd04de1cdc55e93cf059e1bc486281a1036e06ac98291dd1c661b1c53f8a9d15aa2b5c3f787c91e4e11cc1a284b68e6f03847068a9d0356049408e838f01ee08d4560459f8ae2405c6f989d5114a03843a285d309fe2b242cf863529063a342a38a7f15aa39cc3388ac10b820e3c11681210ff203e463f462f8ae2137432481c5102217e408e87811dfa45c2097c0e10ba6131c0978acf107e38542cf84fd1fde15ec1378a7f1576016c10994748b3f13fc5648635290615947469340825f03843a285d3098e15bc0e2937b202e2b544978df3086e20d44b388a50bf617f4092811d15920dec1c780f70dba2b043e28775047211841bb41038ba64f54263820d02060e7c16e812b0ab23d32081c4dd00ae4f54081812f02a315642b8856504de13f45b7412f841a1d142e984c7202e24bc49a896511aa04bc7a683a314ea1b2ca17859e825f0b840a88a7482074f54106874509ba015c2e984c7020613f413794630ab224bc49a896511aa1b1c2cf82bb058e05440978a6114d229cc37e883f1c2a1cda2cfc5d3098e3d34120837b07460e3410f8a6914ca044c3ba8457989e0ad611a898c825f2f144448df313160aec16382d302a2298452f8a690dfa08dc15891ef086605249e48a5b22520214313872f14f63f0ca0a865700b220a42388a59100e17ec0b784b514f20d143e44103841a137402b85d327aa131c27f8103025e115c7a682b5074629a222bc20d0ba6131c2b2944514da249c1d190a2856b13fc10687450ba64f5426390171e9a24bc1d1896514da29cca4186d51c2a18d452c8cc714f104be10685d3098e0b1c09781511fea27cc493944482a303844978df3114a40ac057885c825f29cc6ed8a6082071d142638103169629a4070945682071d14263820d0ade405c49789650d8e24d446a8bc5111213fc2e981031e9a09041bd83a3071a087c5368a6500be044c3ba8c4f279202fa081c56f202e37cc45286fb0ba60aec16381030fde1fec5e0912b0a921a4486993c9276e29848468a7a82070b4c163856f0b3e4acc5308a5f14ca027c15a40fb81f629345c38103170a2b34170802b0212253c494820d025e2d3c60c881311aa235c49a8cd7191205445af85ef009630bc34786911d5a0094040854d09fe09bc4d7855f223a4c1405c80bd15222e2402c81a101de115c0b4415185c200ac2b884c909c638cc29c84da825f2b341068b8702062e14170802b02120ef40978b5f0bde012c8d991431dce04dc5c181a1152203642b988110c5d04be1de8acd041a2e1c0818b8505c200ac08484dd0ae21324362812f09fa09bc0a88b830bd607cc2188ee702762e2c54880d923ba016c13dc859136905462b882e100561764a108f4d03660e345578b2d0eea08e46ad412f899215c44a7892916d62ecc02f86cb09b604bc2718a91125e2f1473a885d111205441964103a3362d7c081827b169d18163b78eae84f700b4566894f12be08341cf82dd12521324a228c191e9a23542ec893519ae2e0c2718e1509b62ecc29d88e91b21040e1de919b16be00b4566820d0992040c27e8d1904de2a4402d827b170617ac0f9883f1c2a2fa409d91ab17120364574873f28c909ee02d895f288a132401685d911be06fc5e289f511120aec163872f16063f4c5574103a3362d7c4af94450992253c4418929005a13fc5b58bb30c0651fc02f84db17062a4427185d90c0a419c0df892f184239d47c582c717921b545748b03011e2e249038629171503ee084810301f613f4137827b11362b4c5298b9509a2083416e802b0abe4bfc54b80ef13362d942f7804b1aea268c6c18137171e068455a837b0756205c72f8b32933713f4137802b09a20b7410692ff152e03bc084872d171e17ac30c81e702760deca30805900ba05c421f8aee913713f41378109039e226c51c8ac715a217bc025855f05c6204c28b868f0d223ab401286230102266c56785cf039234446c8499b8bde042475891fb1aea2b5c54e8a7f0362016c7c0489b8e8a134427e826f02120454106839f1336294452382df102617bc02585170d1e1a4475680250c4602046c282471b4600147058a4f1d6247ec6ba8a57146e028c51a86ed08aa069c145888d093e1d7448e8225117623240c2889b01f9382e084855b194a49d451a89d701de31cc4d181a1282936162f788130212235c46989d9123649d45278eb123f635d452b8a37146a11540d3849e93370e7c27e826f02120b7460c802b25fe235446b8cd7191227649d785790bde012c28b868f0d220094040899b1d6235d454a9289153535d607781e71345266e0848a93171a03bc2af9355134515e65b18b610abe204c8ee93e30459073e3a284d102124e442e994631be62f1449a898b13aa22244da88d50af228e456881cf0ab20b8c40991dd159e1e0456b875b1d5d15e6106839f18321e2c4098a5084f703ec27e826f0206042477d827b15a6294c5b284d1041a00ac2ac82dd25fe2a5c077872d171e17ac70a861903ce347409d85791e162ad41bd8b330fde23060d88e5e8e5b0b742ac802b041a13440e491570b9a2f1449a8f4d111223541bd8385017a2e941208b33010a))) (q (q (ReplayFast.packedGroup 6 0x44c3ba8239046a379c5848ab5058e306c5ed87ef00ba15ec577493b838a00ac6f98bc5114a22247fb811d24220e741c580f716122d5411a8b3291bf0384015820d09a22dc402f885d125e1c3c5c7889b16ca17542b28ff48e1f1344070805f002e17442b485fd12761a044ed40a781f6029c51c8a3309a21d1410683a3005e03842eb8631148e1c3c27e88df149e179c2c5894714a24c248fa8a45232606847978a570ff21e2c65189d50bf6393433b86c9106e29524a3c58b0bce175c01783a317ba148428f8923276e229445488d313b2091c3c582bb0fde40fa491c1a120a619bc5228639124306b451b48df874603842eb8631148e1c3c27e826f005e08343a284d125a228d49d88a550c3a110c1388a512612156c4089275148a16dc4ea81a1035e26dc7b28e4d10ca28dc5d082bb05aa1b1c02c9165147a28ec2378289068212ca138c4d127622954280820d0e8a1c343bf8a570ff61e2c4ea88d31c9a2194123827100de269c36d470f8e8a134427f84d71492226c2248a4f14a217f44088ca28c63175c070802f074608343a284d10206292427e826f28c651d44978df3126a25944b388a513aa23548c9878b048e055424a86510e2a28d45228a4f1fde2942081c20d0e8a13447d980b18a12144495c40a781f6040c0538ac714ba1d1407080290bae02c43188acf0b161cdc3878ac5263a049445489d923961e2c7dc8ad10ffa2b5435a87b399da2b5a387c0b10c622b3c39b84fd04de175c01480e10e8a02d4568855f0e1e1ecc0068e25183e0e3c4478ac11912044c77791dd15ad1ece27e826f0abe179c2688bdb00b629fc76f87ef106e36cc3648ad48e6f06dc0d593508e1f157c2eb80290e8a134415d82cf157a383439b8a9d114a02140d5884f016e003402d8e4d14fe1b1c364913f15a902d62c585e709fa09bc01480e109a23fbc41f8f9f14fe15ec7808521036e016c55d8a9d1782084c04282bb016918c605884fd04de175c01480e1038a157497a8ac5084e2b44408927b0b6e2af41c78ac1022608d2213c4d109fa09bc2ae8e8515aa38e441a877f0af62b5c55d9129042634d2058c0e10e8a134427f84d71592226c2248acf15a207142b485fd23c1029e01580a7073e0b742688745041a228c60c8d9914d6235446b88d30d8e335c4ec891b016213f4137911d275e29645398ed70bce162c3b88a5b010a36442af8a750d6a3ca400d84270fde1ff439886f914f5109e116849f0c6e115453d415f92b63ee45eb40b1814e0e7c4518a6b11be226c53940a7805613443a2820d084e25a427e850104de04bc4cd83a301c2175c0af8c4f048e366446388d511ae2f6402e805b114e16ec4ec919302421e1c3c580b10356029c3d9861312ee25ec49188931242263c26c80ff0db61d743878631128d313e2eb80e1074600ac17082c716a62e3458385e71c1a2acc0d593b71efe22a402d89d9152a1e2c3f78ede82bf175c07083a3041a1d14268802b16c62d845a482e124324c448fa8d9900b2016c571919302421b1c3648a8b086606840d580f716ce18640b88aa9106e1f241a686391c1a057c73b499b884e25a409784fd04de08343a284d1005629a45398a6b14ea179c2c582e10abe266c1238d9911ae1b246448a7923ba20dc30b8cef14f5266e27e826f0abe0b843a284d100560dec1c68a6502263bbc3ba823906e6379c11a8a7b0292296c53087f924f64bdc0d081a514be296421980790c3205b2097c501041a1d14268802b0e1a165c1d180e10bae04bc71c899b118e091c6cc805d00b6235446b85bb13b21e2c3d98bd78c262f5c36d499b8bae03841d1820d0e8a134401582bb184202bc9db88a5115239344ec899a984321947c689d513371b1c3c587ef178104be5b08b49107e38547f7857b15162b8c02d812e8b2f13f4137802b14d229cc53585e70b2e20fc7f786b51e0229644748a5b01ce016c04281a5016b217444380b492d3109c10684d1005613fc26b89690892226c5c68b6d14e60b8402f946e92d31d142688b5b14d6017ca2d4427841a1d14268802b0b9e237c27e826f0aba192c4a283a301c20714a369237084e1eec7bf85b705760b1c23f8b970fde1fec2fd805916a62c1c2198bbd0dc61f245cc8343240925162ae85cf0e8a00ac5348a7505c2204461086f59eca3f5a325c4fd04de157428085cf041a1d14268802b0e1a266c1d180e1038a51b491b8427276e1eec7bf91f3058e02a43fd864b114a22a472686db133e248c4b484d90dea25124cdc4fd04de157410684d1005629a45358e390d6a23a44cd8c21048e231c467805d1d4e297c53c88350af530862e7802b06f60e3453281130eea08e41bb8de708da4f2452d8a7b0ff6306a4cdc5cf041a1d14015800b1336091c82888d511ae06849e48cd713b2043c05c878b01021fec7708a7a933716cc00585cf00560dec1c68a6502261dd411c83771bce11b49e48a7b0ff63962474c2bb058e0b4c5308fff14bd237e2e7820d0e8a134401584ff09ae13b422488df074603840e293b70f7647d42fe8b6e91bf08342688a7514da0b842b9881100be51f2276cb5b14d6017c2fe80e113b5112637d8e390d6a3bcc22484ec9137179c27f84d7110718d42bf84ed09de2166347801b0b9104be169906c820703ec263810314ba03840978ac5038638642ac85650b3f) (ReplayFast.packedGroup 6 0x1cf467d4cef84de1acc3b481090be20f1471f8e9d1cd61e7c92892b10c8e29143f7873d149e46dc2e68555274e28d23dac20d09fa09bc45987690f6a03846778d190bd2245c95891fb06f60eb469a8afd16922aa459382c701f243c269ac0e100560834268855928d2175470f8df31e9a22940578ff69a330384015820d09a222cc5b08b050ab251a42ea8e1f058e2f1402e8f4d11122bac1bd839d174a2d440d0883b235533be3da80e10056083426884fd04de22cc3b485d1038a346457e82c728da37c41bd838b073a017402d8b2716922b8c545811319dd346627e826f0aba07142e880e10056083426888b30ed23fd470f8df3178a017402d88a511123fdc08e921106f60e2c1ce80f715062b6457b8afb19df0bb411c837519830cdc7f647b589fa251c015820d09a209bc45986b30ed229ac5308559058e31fc53985e91072245c95891fb0f3229a41bd83ad14b61cf43a987711b32299453c8bfd0f6a397a63fc087058e1564015820d09a217348ab8f4d178a24d41bd888911aa364412093c90392087c1108a691bce29924a3c02b041a134413788b30d661da408485f1078a38fc74e8e6b0f3e494495886470fde20b439e91b718fe251c5828b5115260b1c97f4c7f80562bf43088b4915160b1c8eb49478aba00ac26885cd22ae4ba46f98a8915322a6c4c581c92891128e27f86fb2316008c46f81fd043e1acc73983351166134410684a3146629245238a41149e00bc2ea85611fea0e2c86644a3841a1344015842d01c2128c2e8870f15fe2d6c59482c70ade0e2c78d938691bf17a431a8e96894700ac5b68b61160a2cbc02f8565058e0e2ca3041fd8df6462c00e80230be20f1471f8e9d026e02d4958864103f910b6015820d09a229b45358a6100be0b1c12088d5126a21842d6936a816b17c48199398814f029c05a8b870d4a2b3219ac4ff09ae112205ac0a70d3602d45698a5309a2083433d86a10d4e00ac5ca8b651c72466c53b80e111be13f41378947171e179c7958bdd003a006c290851f0a4624ec2518b9d18fe33046f8805d00b62bbc54b8ed7087e3fbc55a8b55010a115431580fb16121bcc6368693066a1fbc3fb8b9b085a1f143d78cef166634461108dc311a133be18e837906ea0fc41a2816e866b115421f849f1ae2246c48e87a511de22ec14d818304ba04f41f0828702de2d1419a83fc98db39cc34c873116661d6c3f7822101f231b2660c1a10386414c5aa4c7f85760b1c39a86fd1611251e46f84fd04de0384015820d09a217440e289471fee1eec7bf88a50bfe01744278b9b15de484436e8b0901f71bf494740b58d3603ec3528a3909a219fc351869d158e2b448cd8a5d01c2175c0148427159e1cdc05a8f2b158a007400d931d12763dfc0928ad700b622a469587fd14fe276448c8ed71c5a2a743ad84550d32127c37e82cb1579109e8cd8a5d0052175c07084d109fa09bc0e2855d1d0a109c56a8ac50efe4c7440a8ad71337189463b493b8ede3ac207dc4ff09ae1a94351869d158e112456840a781f6029c5388b87149a2b3449d84fd04de266c5af83a3005208346608b8505c2157c1238c7f11ae2e0c64485e70b164c148ee8b891716185c40e8cee998313f413783a3005238e435a8bd7048e235446988a719ae246c63f8b830bce3cac5ee801b0a3e330460f805b00162a4408d8ed71fde2abc5a780f9165a3bbc5c587fd1c8133060d081c320a62d3a63fc3a30bba51b25ebc2bb058e0b4c5818fff15d1266e1d185df0ab244345a7802912a2232410684c91fea3d346f9893505760b8416388a511aa2e145818243046e1bf41128d671f1e2aba4c7c2e11e9924ee53883a309ae13fc5268b6b099e083449d8b5f113611245c18b850bba0b8482c493b94e20e8c526802909ba177c2b2936d1e9a015c6f982e1058e22945c28b031bb608dc8bb8b8301ee467a053c0fb014e2b4c5298a7709a2083401580e111be13f4137893b171e263c5b2899b172a0b842af8bd72432091c02d88d5152e335c76b8ab5010a3e825ebc4fd04de157c17085e7005608341bd839d07162d5459981130eea08e411a8de716122ad40d58bdb24f6016c3f78edf152d266e49d8b8f11be263c5b2858b0bce13f413780e10056083426886b51f3e3ca4290851f0a46007400d84a3133616ac5eb8b5505ba070c63a92ff21e2091c6cc8aef152e235446688d31dae10fc66b88bb11d6246c55a808501f202f459985330a623bbc7398b9d0dfa11545848497093e060c14d87b50fde04f412e8b9b0f9205bc1a6828697af3fbc41f8a971782016c15d906c9337162c2f38f9f0a42147c794801d0036128c015899b16aa0b740e189a7a21e091a4cdc5e71f3e147c7f78da1152e068494144a38bce0dec1ce838b16aa2ccc41f8da10eea0ddc2518bc0931f24ec5c788df09fa09bc070802b041a134426e85d50ab249fca3a84d5126a016402e805b11aa2bbc54b8619087e25a45ca82e11e9a09041bd839d0716087c5aa8b3303da1dd41b98cc102d925a670a90069277237c27e826f01c200ac10684d10ba224eca348b6512d22e5495e82e116aa51b41bd838b1666044c3ba823906ee08d42368b0925862e724b4c1c509fa09bc0158e390d6a251c7bf946d00ba0aec1638aef1ffe2c224a3c4fd04de15740e2802b06f60e741c58b551666)) (q (ReplayFast.packedGroup 6 0x262c22b81a1179217ec2d985b10bfa21744b2915f1491115e71f8623021213443b490331f8228d406c860112ce195439e93f4856b18d471f42a580560a6405387690a2a13f413782a5022a015c22b8bc3041a33ec5b18b6105c2157c2f491fb155202146c8888917b2091c120838b073a087c5938b4902260ad267dc20d09a20384015855928d2175469a8df3178a24d41c5839d114a222446a811d174a03dc67d82e11c3a364267dcb53166208d45834bc38ed206ac3da82e119f606ac10684d1036e070c0d080e109fa09bc015876928d2175469a9475126a0e2c02c88d50482087c2b985e923f6356c53e8aa5086a18641b98661829205b22b9cb5115620434597445789fa09bc26a86490ba216841068573257a0b84a36837b071619845a48b27022608e422b466189a215740e2802b22ae212c5e2853f111245622b9c1c509fa09bc5b18d3510960dec1c5839d0c4e2cc45a98ab30472379a152c51509fa09bc0158299014e1da42b982a509a208343308a6b14ea29cc2ac82e10bd247ec7058a5b14b2021430c8d9117ce223c29c8c890e4238cc36386c90fde315c53c4661841a13440158109078a340c170866116c238a45e146618abe042426887691c1619847838eaf1c5229f454d80850dda36444478c890e4247643648a8915321d4c6c04e2983ce40ca330c55f078a17c408484d10ed22a4c8db8ab1010a36445f3888f0a7232243908e330d921fbc3308b909c17039c6ddc05b28cd340e10684d100562d8c5c687b50ab202146818d9111122f1427485ad28ce016c25181e71529340e15d82dd08fe2d4c662c433192d0a962b9851509fa09bc0158299014e1da40d0820d198a0b84681805714e617a48fd8a5b0ee206945348a59077e20f421a87a1268a12dc77a86910b8a009415280a29a07157c26881a10ed204247e080d91a06016c0d2946715523c1c5b04d038212068481984d10ed22a4c7838eaf14fa2a6c0d88a891b021cf43a99049153133160d084a3034a1ed22b9c51509fa09bc01584d50532029c324855d0b4215cc2688cc514d629d48ab884b05c22f1429f88891b21331610684d109fa09bc2ae802b09aa0f1471f862310962d8c1708bc3289e2d2440b8227131650525e1ca8b0c22016c6f8484b841a13442ae802b0b9a455c5e4892f0bf616cc2d88e1f22be25922b9c2990c92168428a84fd04de029c3b481a1037e06cc0e484a30ae6015c53593c918fe043c53082371df115ce10684d105c213f4137802b09aa042405a90331f8200645448a7d1516036477085cd22ae387c54d8df3178a01643ff898b25c514560158299014e145408a80e100ae15cc68181ab09a208345e18b5b16c6017c2b5884a9787083426880e1005617546628b6f00be2f0c9b54d038a2a1da43da8cc519f72aa46818b60998b0b8410684d101c213fc01585710baa3fd47a6892f0716217402f8b6d21ea2ca23dac769171a340c559457381c213fc296802b038a1344106870f16de2d6c43682e10ae63e0c493838b09b62ca45f38113010232e228ac4ff0056134410687b50a2a042466288df171a2db45b082e100be1b2c2b594410b662f6a28ac20d09a213fc015876914da29ac53a8a7300be1b2c2b582e10bd251f4a3087ef06f61e7428a873d12c533160d081091c7e40cc46f86411526069455847b5805613443da8dbb1c7e33ec3118cef0ae6205ca0a898b1be633145ad85cd09d136ee268802b14da29d402f85690bfa1b2c1708dba99f70834268802b078a38fc3118cef05c233eca278b4b169217f4365944099f715cc67d8b5b0c22017c5ed4cfb8ae617345e489fd0bfa2a32677cb6316de15942e685fd17911ed610684d109fe00ac0d081bf0366128c2b987b514da29ac02f85fd0d9639bc2dc8d208f6b042471f90330c8229f2251ca751fce2a5214cc0a70ed222cc25187b51fc217b48cd8e39004e2f7428f820d1a320a645228a3d14660e74162824711aa229c2cb8a4f256247ec49183ad146e470407c8a408b2f03841ce85d127d90a6605387690f6a346410684a31fc200748c586f90dd617b45ee85230a4212f40138e3909fa09bc45986b30b2e03844748cef1ab637c402d8cfb073a091c87888cd11a623ac48d8d8310724ac48fd903f0f320eb41a1830f067e0a1c12e8d85010e0a646d0c29b044211445524d85954203e457b4d8391662c145c98a9308a616bc24f87f7172133ee459876916a22bec5ac92b123f6021c1bd83ad154e091c592845f19f5356e0e181ab16a247ec5534d19877e20ec75d4cef81c208343b485d1038a1574a36837b073a4b3c75d87530fde20ec83e8b5691d322cc15d82dd058e1dec57d45979fc200748c586f90dd617b45ee84bd004e38e48cd84dd09fa09bc45986b314c223a453d808719de29cc2cb92b108a60dec1d6824714ca33ee466822124a933be27e826f233622cc53080871c721acc4748fe1003617b474b8623004e1da42ae898d1b2222244478bd913e2091ca0a837b0fde3aea4c6c6b3037e072452c8a690b5e20ec4734921838a157419347b5814e128c27e826f11661da426887b5148e4e446778057146651a42ea892f1be622944c68cfb149e17a448b91fb124229124c6c0e1023a3fdc07b838b073a29045228239021a263267dc0e10ed206ec0e38a35148a16bc1df8fed14aa) (ReplayFast.packedGroup 6 0xac5398a6114d229ec958808708a60dec1d68a65128f088486d450d805613b43b48cfb1166251c15286a716c22bf42f491fb25622aa41bd83bf075a2d24593822101f24ccc46844ed8ed213b4268867b0d421a9c5288a4723360cd468c8a33148a038401785d1073a071c96887bb146a17fc2d78a5489db1a6c3b4802b09da17b4617801d00361a6474b854b04de15744c680e10ba2071468184d10cf61a84286837b077e3fdc3dd8b53115217fc4f88b9722a61d4c8b08b989a0726340e285d101c217b434d8c2f00363a5c3b4801d0d32152c137855d09fe188c01588b31c72346437c8bdd097a1484474820d0cf637c402d8d030b2e2294454884f13e22e948a98b0c9a0722cc2ae8a8915f616bc0438b570bfe39824c6c5ed0d3630bc00d8e970ed2007434c854b04de157427f862300961a8453a88b31a321be44c68a6114d229ec5d28803111e27c4a0a44ed805633ec4598947054a03842e881c509a2083433d86a709da2bf427e82c704de37c4908805b110e2a2c4b385af0bfe2d9a67dc6a10d4e2d8a4a3c1fd128d0a963538a6a8533029c3b4829909a228e415286b90bda30bc013801d0036012c34c8e9714ba188c2a584ff04de15cc567858b23f633146db8737153a2b1456b808508aa2ffc95892cf1d724c4c568873d0fde2b542af82e31f021b240068db297ff0dec1d68ac101f2269e7098dde8ae71ae43b485ed185e007434c801b1d2e152c137804b14ba03842ae85d1038a15cc56889a706f60efc56288172535269e35c85ed185e012c52e85d101c2006c74b86230ed24b3c75c84570fde261ca0a45738d7217b4617804b14ba07142e88769003a1a6400d8e970a9609bc2ae88b31a321be455e8ac515ae021c192c2cb064a454a152c299147213440538769158e4e441528acf0bd247ec54e857314ba03842ea81ab11ba2b442b884e91be62f144528889023a374407b80f9157a237c560826f046a021456282e31b2123763b485e923f62a740d580e109a21acc45988391c2a4ac455e879906f60efc1d680830e7a04943dd8ac51582227c2fd845101f230fc3368623030915ce3b485e923f62a742688109078a3abc71488df25622b5c53f826f15a21bb4073805b034a156404292b71f0202dc55d8ac5110e223c219885d1912325c3428eda854b0a6456393911472134405387690b9a15bc274892f1be62f14452898b11120a94568857314ba015c07081c51f0604741bd80f710b62b2427e826f279e2af411b802501362a747da80f9158a3434560485b80be1b2c8e745738ade17343b48e3f0c4615cc75a94150b661fbc22b8fb08ae704240d081bf206629fa152ca3909a2029c35982a514ba03840e2812506f6115c57385158fde20b483e8ad488af134439e875312ce17fc56a42a5814e1acc51c85f1078a3a740fe9251158a09bc56b81c922a50a66053876905320a9435c85ed185e006c02584571466294428a8a4f23f636dc6628a3714ae29144008455073a0b7c0d68bff13bd14562f686b9185e1da40258a3301c2174495e8a45077e4b3c39e875325ae295222bc5ed0d7230bc00d8e970ed2007434c854b04de188c375802709ba115c4d3851505c2157c2b9820d11ba33ec8fd8db70e160a2c42d8085154e2ae41ce88631ba5216e6c88c2b111213645ec892b048e090442d838b044933ee2af82e116a20e744ef886311aa476466b8b93174a1c1458248dd89a21da41df8cc5259e3ae439e87530fde23745c8457385c217b435c8c2f0ed2009c0e181ab1ab60efc66284d1041a4b3c2b9873d0ea60e2c6cc86c9172114564d3845701c217b435c8c2f00361da40138b8d0f6a36dc10681ab173233145a982dd073a115412390f111a603e448d8b31093e0eb428a4cc5877e20f475c49a788ae17b435c8c2f00363a5c3b4801d0d32152c13786eb0ba2269c97987ef1016205c75c8799077e1d4c5ab49a78bda1ae4617801b1d2e1da400e86990a9609bc2ae8457038a1744070820d0a1a0dec1df932d28d914363b484d1259e3ae43a987ef20fa2e5a22bc5ed0d7230bc00d8e970ed2007434c854b04de13fc375804b004e29d410682e10abe115c539858b20fe47ec28f8a5b010a14346c88889111e2f6464482471c660dec28ac7ef1d7114360d087711e1620f4534445785c21ae42f68c2f0096083400d8e970ed2007434c854b04de1bac22b8faf0fde205c75c83bf14d1115e2f686b9185e006c74b8769003a1a642a5826f0abe012c26881c9279229a40ad83bf14f64b3c3ff873d0ea636cc3648a78854b0a9414c80a70ed2291c528820d2722115c51980e10baa145452785e923f628dc2868bc3148a0e7416f81ad134d2f0e1df8d9e8a1b1754070820d09a21cf43a98a550d9225947c6892f28d214344f9892710d914562ea80e1041a13443b492bd0ada29147fa83bf125e37cc42e88a5131614547c1811d071603dc52082391e8a379c2368a37193a295a28ad2bd148a0efc2b685d5034206ec0d78a35146e10d40868a4107163c6c15d82c9096611bc51e4457841a13445288a470ed2042471f8457149e18d4757826f14ae155c28a8bc31b023ec4522882f23b229544da874b0d9225825e1c4d10e7a1d4c8248a548a2b0aec16a82df1476331452244579c7e188c2688a51148e1354324856d0b9a1684274892f1be6)))) (q (q (q (ReplayFast.packedGroup 6 0x2d5416b8aee8ae72d2c5b88815260d0c4e118835b0ba200a407081fd0d6e0c9c26883bb20860c247668e8104021c3c1898bdb00ba2bbc5718ae5074a4512189c15b064e0c4c1378481074a4c8a240caef05822c221d2c4d10d46405c70f8df300ba262c8948af286b71dbc918431389fa1c0457f82c115c90a6605381fd064e192414c831314ee29ac2fc8a690d4600b480b8815243a37cc1c4898b14ca45c4089877523450c4e05381fd0d6e0c9c11883c100924dcc12b8ea904020aec1798312864f15742b7856916b90c4e08480a7046201240128081078213446c888871112223c5e289f1064e2d945a485cf0e8a20540cf8dd916b62a2c27e8312864f302408480a70462012401283c109a200b42e6901709d22d54577867900ba473c13c8b71082613f454b83139cba028a14cc1fd0d6e08c41dd906320860c247408a7714d6297c2e7856f00ba27d4160815b14c107f60d081c5037e07240fe8a6915120f04024917e83fb06fc0e286b709a208c41dd906320860c247668e8114ee29ac9e48a59004e080452f85cf0e8a1a8c2b7867309d220d4497909b14f1056e37e8bb68157012459f40a78156293456680a70ed207f45c2829909ba1ae42f68c2f003a006c02586991d2e29c437586230a9609bc4a7855f125213640ad8b8323f633146db8aaf169e2e2c385828b064d056e350855f1d2e188c170802b0ed207144908085010e2abc581815b17161ffc719886306f60e2c7828b2c85332e14170802b0ed2257c5af8cfb041a1324a22831305322e0c2f491fb155e06ac27680851b222f9c1ae8889111e14e43f78bd919121c8412386c906f63bdc5c4429992be5114264820d129e24a44a888c90056176c14c89f31e9a24d41c588d5258d0c4e3b48a71021217c41ad81a1062640cc5c18a9123f60694557435b94e204244af944509920b8401584ed06b62d3c240835d0a8214ec6d6435d899236445f3888f0a723224719435b80560b8426484ed14e238fc311810912be5114106895112121ddc1918487289e2a4402d906f28ce02fc1d280d9110a22247e08c3f178a2f640ec84e304822abc29d835d06b60612276c95f288a253c4948a0909b6017c6bd4313821206840df9033152107f60558acd149a00ac05387690d6622cc0fe84dd0bda466c19a8e391a3230bc53884fd17ae2d3c00e801b04de1a6474b894f1606021c37586f90c4624a45c584d908a624845c192b1075a344459641fd814e22cc0558acd149a00ac3b4895f16062d7c1069445058e1a9c0fe8a7105322e0c2f491fb25622abc1bd81ab1b0e3a5214cc2c712be5114264894f125200ac2ed81c513e62f1444480bf174a390a0fec0ab014e22cc58186b3149a2b343b481090be20f1471f8e6b1d8a07f495892510c461fbc4168b4f04de2e0c3238b8903922e948db888f152227c4303831281570a6434d80a70ed202ac51c84ed15a21a7c56385ed0ae630bc567801d0036012c8fd8db71136331434c88df14ba2a7456b8737158a1bac137808510020b8c2af91cd1c6513b60558a3905321a6c05387690eee1c344598abd09da2b1c35885ed0ae6466c19a8d19133a30bc5678a5d0a022b144348027003647ec39b92b1010e3a5c54e862308a22ffa276c0ab014e22cc55e82990cfe134451c869b272213b452e80e10baa2374567870f0ade071456484fd04de021c2868ac505964bfc6c88a7f09c216bc4078ad48a1b1da41df883b1fda1e843a984570b7a2b544c391a728922b5a276d3910156029c4598abd09a228e414c869b0ed217c41e28e6b1d8a07f495887ef158a09bc56781c90596157404385cd06d313846c840ab85321a6c053876909da02ac52786a10d4e17a48fd8a51148e30bc51b88b323360cd468c92b1004e007451e8a3309fa29141d68699058a11441378a410dd6022468840ab814e0a64276869b0ed200ac28685ed185e007400d804b0d323a5c2a584ff04de02ac1b484d1041a1a845c687b520fe33146db81ab010a148428f852316a62e6438582dd073a4bfca2a8455152a2bb421f898d1d721e641a182a2931b188c3f78669093e05b448e8947827a350a193c39d05ba02140d5802b1b220c9c612888909b203e45ec892b209e41aa1b4c6a114e902ae05382990a1a17b434d8c2f00363a5c3b4801d0d32152c13784ff0c461bac025802b09da22cc71c8d190df22f7425e85210a3e148c10688e9131a03846ad8df100ba016c4a3839d13a202ac1b483ad188a47ec41c8e790f3219dc1878753067e0d0c1a281f7050e05bc12e813d1a06360c45c891b1bd62ae455b84530fee127a6c1c8d311de36848354d03961a2a846c28455134d31161ce88b3160a360c597891b0442234c46843698bda2f7429185210df222cc375876925623aec5828b9315d62a4c6c1872908a610fc48d828511de0da24e8c0a7053213b4286869b0bda30bc0258769003a1a64375801b1d2e152c1378d190df2083471c84ff17ba1484474898d128e0e7425e802b1ab603846f8805b0a4622cc6818ddf188a47ec41c92b11cf21e641d6830f067e0d0c6c28287010e2e9412e888513a223ac8048ab8988b22cc5828d83188a2e92681c8b30ed22294695884f123236445d28d83010a47ec5504947916600ac3b48b5115f62d648fd92b1010e2a9c1bd83ad08be251c592498d9166) (ReplayFast.packedGroup 6 0xb41dd82311d02356417d868d0032012453b8a7514e615c480b8bc5111226d40c881a103da07840788a5b261637445308463056d06466ac804904623a0434d843305f60eec25d84b30fde20ac41b8a7b0eaa3a8c1aa846314c105e605584d5014e08c435b835b0322038401481fd02f22d945a48b690bae0e840e187fd024a22a44ec8e2d0eb6480c9bb8afc82f300a407084c70baa05e439c81c311ba15642b2826f09fa2b945b8821300ba0e847bf48dd8386131c01480e10f12301457747898d46386239cc4c716aa1a8c57087451e8e084c02e8b4b1c3e45120bcc5d5098e00a407086b70462085c17f937304aa0dec00c8179024a22946f9849d288a15642b2892704de136c27e84e50d462dc224ec5d501c200a409288a51be6131c27490170cf619fc5c792db1efe3854288805b16e2401c54b4179836e06ac0e18a89154e2d444b486391c2a05e427f41fd8052038435b82310776410c1848ecd1d02056c10081f903fa2d845718afd09a2385441f82c1268a1ce454586fb036e37c413741fd8776410c00c86b7046207f42a9855904de1bec883855083fb038411883bb1d9a080426380290d6e3a040fc885d125e1754821830902b613a480b867b171e12044ed8e15107e49045ed41f980ba017c4848aeb1fde2b920c8c0a704620d6c055819103f207f45b28b6114d62d245718b690bd60f0402481090ffa084c02e82d70272009475481a103ce076c1798a8b15522bf4051841308a213f424e8b5b12361b6483a41fd84620d6c35b84c7005a07f4a2285590aca249c13784db09fa1bec5a58b7116ea39cc34c87fd0ba61a8c594875b09ca0e2479f41fd805a131c0fe81a10f1229dc5778b8f07820124084862f042601742f588871bda21723c4c02d0ba6405c5e288890c5e29a452f805d05ae27d2317c2310782012408480251d323aa20fec1fd14ee3eb45c741fd8d6e00b426387450d46405c49781fd14e629a452f821300ba0b5c81d896514f21b648188a6c83fb00b4263823107820124634825701b203bc100890910b907e6118835b0d6e085c17f937304aa0dec1d483c1004e299453b8a6b14f629a43ae85d30d4613443fe878913c62754a2285591be6249c26d84e483231adc11883bb20c6410c1848ecd1d0229dc5358a73004e080452f87450d46134470a883f00ba4d1480d8a590d8e039c7c640ab864e07f4055802903f206443178b6516922d8c34e92f48c5f07142e884d10c5e2e545aa82e3102e218c95087368c5f07142e8802901c2045426887450d46405c70c8df316a622944c589d50c5d07e60e2802901c20c9c268829903f21f7e5b192b715c50a662688b95256e2bba0fcc5d10052038408a84d10e8a1a8c80b892f1be6259c452898b13aa17f43178b6f15da13f4109805d28ea09ba0c8c0a70776192405581150bf207142e880e103fa0c9c2688231042e356474082fb0866006c34d868f0b9206445b28b630e8a3a1440891e116ce37642fe8a8b074a2d6a0c8c62305f607142e88029022a19242748bc91be616c42fe85ff114a262c4ea865d0fde12d425d819103f20a645b883a517350a660e285d101c200a409281150c5e0e3c3fd8b99172e1f7c59840ab8c9207f42d08327014e134426a80ab053226f446e8b6516922d8c5718745102a0b8c34e92f691bb1344118802d0b9a24a4442820100920424012808111ba13f413789d1172a2d5440b92a093a300b426887450d46405c4978bc512ca222436380b700b20174005852b15da17ec8f049bd814e07f414c80ab064e1344118821712522d945358b4916c6173c3a283c10092042440a82e3004a280c6ec80811516364472e88870146254642d94289253134401685cd124229dc53a8a69202e4fac497826f10b650ba490c02d04620f040248109004a095c68780810d360aec4de429981560c9c268829912422d945b18ae30e8a1a7440882db25ed24862688231005a1734442804902122cfc0128081121202dc4448bc5202e13a434f8b9492130174a1348dd8b9a00b446e8b9515de30045b848dd805a13443a286a3202e308c49a8ae50f6e2dba14cc649046235647408027003601243478a7714d617e453a90170b9220446f9862325b902ae0df81b3039202ac5348aa715120f0402481091cb902ae0df83270532237453580ab151523760df81a109a200b42e6888500922fc459f80d9152e2a5454087450d464c42442c4d114ee29d452f86738e8a1a8c2b9c4e9126a1eda14cc2fb053213fc1dd81bf0342192410b8d590866012425984bb279229642398841074b01e45de4313a81229d214cc64904623564740801b00921a3c2fc93c90c8217220fec327014e13440fe829901c200a42e883130ce60e945b28b490e8a3a141d08f4925a22d9c7128ae31516110c02c821722e50e96118835b0ba200a407086b709a2218c2b984fd04de0e949b9837b273d0e961d2800d042627d457743a589a22f6c1d2937090c700a438785fd0d0a5102339c3130ba200a407081fd064e13443398b6516921d1474283a1102a0b5c9688b6713222b8c545844316b6085c03c91728ce708c41ad85d100520384268867306f6049445288a91be627c480b84e916aa2e7433f91530e1e1cde13784fd0ae519ce15d823106b6174401480e10d6e4dcc12d82010e1e15cc27e826f074a)) (q (ReplayFast.packedGroup 6 0x13f48ba8a49146e17f436c8629036a27145e4400f814e0eec821804d001a029c8318a3301c208c41dd8ecd0402410c01383090d6e3a0426a835b14a6295c5238a3b0e8a175c26886a31e8e292427e826f28c651d44978df300b2019c4b38965131628d42fd86c70dae3fbc21a852b14aa293c2a988352252068425d400d814e08c400686bd009a015461785cb0bce16fc2e08699004a1bac2a7826f001e05ac0bc80e1027e2e3c5c68b510d3a3d6a09fc0550d7a013461785e7046216fc34c86eb0b8200942a7826f02d605e401480e10102172c0e2855d09a20644100821702c60a64382813f16a6515457641918052095c12a837b05764a64092417994ee29d45398a6905c6204c2af941125c905ae11886bd009a30bc2df86990b8200942a7826f0102179c2e5805506b638e49018bfb097a02ac0a3816315d62d44109945482c700a407081c50aba05ac1bd8125114222a4339816282d7157402686bd0462478c12c820105762f6c6c8805d111e058e5708af313e2454a0a3c2171a3502ae5398a6114d229ec0e4855d0649003e0538231001a1af40268c2f0b7e1a642e080250a9e09bc2f3805507763a048218d4923c6096410082bb001e038401484d10156157c09f8b8f038a0a6209fc4d1005203843a2869d26222bac56c81c5102249ea055c02901c22e3457681c50aba2faa007ca7714ea29cc52f84d10e8a1a742af881125ed00360558179001e03840148191001a2d945a48b630bae1d140e183a124f1003601480e1014e08c42ea8151027e003446e8738827f05442ea84c7005203845ca8b550d3e070c17184e91be62f144528889024a0474a218d9106f60e1c07b8b71166613f43ba837704de4f3c0428b0908f22ad2006c0a7042e05442ea84c70052038408a82310ee21d143519017125e37cc5e288a5111220ac5a9824d024a04741bd838f01ee2c943ba837506ee0c7418b84471672051c09f8163154e07dc6e8843f15f60b9c23d825b16b21a34159825d02d60164006828902ef1b1c4b2416b8e8a00a480b8df313aa175435187f90f022294070811d178a2224497890b098e217405b868502ee4f443e683e282c7131c0ea847915124f0c57d41478462343c74c8024827f08c43ba8375063a2ce41bb8447062e131c3a29017125e259c2fd8bc5136a22246f989d512161a8c10b8147154e05246e88afb05ce11ec12d87af16b21a343fc82b30f0209740b18a8900b604fc42e83e30d0a1f349e84163887e05b40b5805904fa01e419c8b4b0f8e1b3c5ab4147803208c43ba8375063a0ddc23c902102c6051a126c0e1098e20ac01490171be62754452892d11d61a8c3a285d5046206840d58aa7021e09341bd83a913c604843c38b250ff21d6c1b1836516b20d3c0128081013a026c1378afb0de240621a7c10f046200641278a071a661a6457d826f0dd60b3c043829c849b0384263882b03562a9c31c810f036e2a2421f81a10baa1d140149017125e259c2fd8bc5136a222435182170462093412b8d0f004a280c347868d0576020404e8afb017209bc99480590de22d640b68e33032644ea126c0e1098e20ac0d58aa70c72043c0db8a89034200a480b8bc5136a1a8c00c9021033a058c23c8a07164a2d641c787f913c5058e0a2843f042e08c457d826b26522d64911832106a20d3c3aa8163050e09fc371824d1a6613fa415c1c30f111dc65a8858117190646007802901c204540bc80ab014e06445b28b6116c613443a2807b0d3a4c445714191814e0eec01480e10462131c2ea815103221dc45ca8aef0d3e19cc96c477182a21754263802901c20d543519017125e37cc5e288a5111226d43398aed0ee2049408e838f01ee2b743ba8d0d1bce2b646e88a9e8ee306840db81ab15022a7c21a8e0d15b24ca46298af28ce7084c96f4355898e2bac3398b8c8323029c1dd811504623a046ac82fb08661a6c347801b00f606445c7407b88660bec10b83bb06aa07b4078930b190a1d5441b84b51a460a0413f86e300f50d5621982fb042e0eec25984bb106e1d541aa8d23050209fc29486e4832300a40a884c70baa13a45e289b5111237cc45280e1171a0644092838f165e34346f38b051ba22ac20c8c1a1035612cc25d8ab108e611bc3f78b931d462c12007c1790156029c0c8800f16ca2d845358b4916c61d142688fad0bd60f04024810905c61a740f381db1516016c0f08ae304261b34196c4131f2d07861188025042e280c1968256801f029c263802d02a2003c3b88b9514ee2bbc5c783c1009204240f092b70bd637b23b8c151005a08c42e99017110a2f1402481091112009404081e11b2202dc02e8aed05c62b820f0c1a11f5a0782007c151014e003c0538217046229dc5c783c1009204242f58fad1406095c01281db065b1a3c8dd80a2801f085c01684c70ba61a8c80b8bc5111226d43b8892114ea29a41718813065a1c9402f800f14dd1dc60169017178a26d46f989d50d46174c3a28217046206840f08fad14ea29a41718771102606f4393810f13c61e0452c86c70d960dec1c4875b087e29b4532807906ea0c747828e7683c306845398b510782012463481bd01de2a4a0c8c19116c2458c5354191856e07f401681910ae2078215bcb8d22c629d20feca7722c62e3a0f0c4c70e8a174c351888522c62bac2b98b8c8323) (ReplayFast.packedGroup 6 0x945c2808117062d7c34e84c9005a17642748bc511122a4457481bf22f902fe4ff889a801b029c00683c30d861da435d807d017e28cc52385d504fa293c2f492b103aa1e7c5288a3b0e7a1a7c0f0427d817e029c006807d14661b0c52380310baa134411886bb0ed21a6437583c304fa294434f856d09d22f144da82991476085c740825b148a0aec40b8e3285331a7c01885d509a21b340f08f730e7a1fbc573427d817e029c006807d14661b0c52385d509a2038411886bb0ed21a641e1835b0df6295c137855504fa29140e3880320fa29543a9882d15cd09f605f80a7001a1b0c52382310d761da434c86fb04de15541ad8a5700fa28cc2ea84d101c20f0c765883b1fda0c241a484bb0ea6068413e8a54817f029c00686c309a202fc070802905320d441b1815116c615ac2af8b5c86c7029c006836309a202fc070802905320d4411886bb0ed21a6437586c307860da41d286390e722b8c5a481c3256d1ce62ea91228c731da44978bc50ce626d45758ae11d7e0b8c3f78e32874b00a407084d10f6a2bb45a981ab18090da6053800d06c6134405f80e100520a641a882310d761da434c86eb0d8613541e1821703aa096c5b085a1171a2d4415d85d50d3e070c7e389fd0d8e1b2c3648a9316da2e4403c87ce86c7134405f80e100520a641a886bb0ed21b0c1188e811f922bac5b08b8d0ce617540a8869f25b10d4611886bb0ed21a6436183c30d8222cc95886fb15d62c145b0826f00ba19cc1608559010e3eea14cc0bf005208c435d87690d321bac36183c3064e071414c834f042e3a0412d82bb05ce0d445a48b6315fa205c719927b1366254413743518ba2071401484d110c60d4427f826f06c61a7c6bc8fc713fa1fbc40b880b0d8e2a2463d8b5686c71da45a98b07010e364427087ef101e1e6c3a98b9686a313f42968b6f169621b434f892709b633f21a7c1c5064e00a407084d10fbe17440e2802901c213441a7821300ba4adc339870f110e24bc5b780b71b9e13f429d826e869f1344576869f09d224bc6f98bc510b6262c4448ae509fa09bc9548ad90e0a2bcc196c7ff22990a6605f85d1038a1b0c193802909a208c435d87690d321b04459835b0df609bc14c832505662b8a192c02901c21344109805d28aa2f6c1608afa85672b8456c8af30596021c4018368853308c41ad88b30d8202fc2e881c50d860c9c01480e109a21da41e18ecb1fda080439e8753053201745ed89db058217fc585429989a22bcc578827d8fea41f205fc4d100fa1aec3b486c3078629ac05f8a730bd24ac475f81d50f3e29d40a887ef14be0c4c39e869f25ed02fe03e86c314d600b426882310d761da434c86eb0c920c9c2e680bf14d2093453a869f05c6205c3ed424d80fa08c435d87690d3222cc1ad86fb14c209bc04380aa817f01f43618a6b0b9a0c9c01684d104621aec3b486990dd63a0452f80bf14ea0c4c34f86cd1f8d02fe03e86bb04623a0452f805d0d8629ac01687690d320f0c459835b1d961bec41d8fed0612298453d834904de12ec3a982c1034229e405f87f509c107561e185e910464ac411886bb0ed21a6410b825704b6006c17388df0e1504fe02e82d71006138460f407d8462003e35d87690d320124084914f031d00360538231001a294c3a2800f14a21a7409f8a470d7a013402a8c2f1466172c2f385bf0b82293c34c80251022153c137855b03aa29148e5911913aa28ec4db821700fa2e8c51e41d5801a003c528813f148e029c35e804d185e179c52782310b8200942df86990a9e09bc2ad8a5310221a74268874507763a0412c8a3b02f30aec97b413f801a294c0078a510d3a1d1405385d3027e28cc0bc8a4f03c228ec03d8a4510264c1c2b181d483c300c407084d11efa15cc0eaca490aae45120bcc00d027e28cc01880e114a6174c0078a510d3a13443a280a70ada20449838573202e291451d892f1be6085c17d89671d4e40e42fe8a55146a0e94524413f801a294c0078a510d3a13443a280a707820124084813f148a05e45278fad0bd6079c0ed8a3503c228ec10986cd05b2019c1964179801a294c0078a51027e2914409869d09a21d142b681791476064616c92f682f300340078a510ada294c09f8a451026029c0248231021200941e085d30d3a13443a282171406343c51e82bb02c6292427e826f01462e8c72e89b7146a05ae073903882c715b426885fd0d96316a09fc0a700920034529800f14a21a74268874522c62cfc6ac8a4f146a28ec073903904264832007c00d14a61d1405382310d6e0d6c52b800f148a1ff409f8a47009a015419a8c2f028e3cac51985bf0b8228ec52783a10d32480c01281c70dd628f40408453057e127c48d891911de31c414d867d04be290452183a9063a0dd209fc00d014e08c41ad8a5714a6003c52287fd09a21d142e986a3027e28cc070803107424c1c651878b0a0a27545248df309fa40dc137413f801a294c351800f148a029c35b84d10e8a08c41e0804902124dcc12c8257004a28ec15d82f3040204fc5278fad03ce076c51a80a300ce104c27e8f970db2292209fc0a7009208c435b83c104b20bcc00693731476294c35185d3001e29141ad8a570e8a058c27e813f0ac229220b1c0a7009208c4084802507820034529826f0146397451a80e700ce104c70d413f89a2))) (q (q (ReplayFast.packedGroup 6 0x441b4836311661acc2e684c709ba29745348a61054a41cc10682c5038206d46f989351e9a296452d898b11aa0dec1c2824114ca087c7328e7314f61bec27f826f0b5e4e8a1d2c0110d661da42e684c7001a010c08485f1078a39ac05a92fd026e1e7c3f7882d0342036439e8dd920fa2a621b4c6b3001a0c2c1e1908686c7004435987690b9a131c0068e2f077e422465b830d10762de47ae8f751fda4f5496a86c70df61cf43a984ff04de404c0d0807b01c2143435389a080f717342638a7b14b24e5c53c401189ba13542e684c7001a38bc03d80110462011435b830b0ee60d6c12a837b07520f041008363000a00c453d8a6514ee29a43ae87450d46334452589d50bf617f43008e4d14da296436380750a550d8e2e6835114ee2d545ce80e1038e200c60589910e6d0d4626387450d46278c3199388802301ec2e684c7001a38bc0088027000a00cc9ea8ad3158a1d14351881505323a146ec89dd097e2b5453f85fb1592110c9ef4299902a1734263800d038206d453f8a9d25fa3f8c1bd8075194617f4564401180f617342638011014e2b4c5aa828fa0e607865da8596814f03842e684c70e8a1a8c80b92f5125e37cc5628967114a0e8c0f0902a802301ec2e684c7001a00445698a7716aa1a9c839820d0086042449a8dff11aa2c2416282411e9a087c1bd802525fa024404a8a97156a09bc30081c12809004603d85cd098e003471787450d46405c6f989d504fa010c0538011158a20543198dd906f64bf453f40119be6275449786a30e8a137426a85cd098e08347de89650d8e00444b3810310ba17eca058b4a8023003408480431bfe039ca03801084fb29747de8a68814f068480b8df3125e1d1403d85cd098e0034717804305f200444b390390ca2278c1bd92fd15120e7c53f4011801a010c6f989d5125e1a8c3a285cd098e0364005801118d225941bd83ab0fa62c945628afb0442265203dc00d0efa003418685cd098e38bc053807b01c209dc5699073041a24bc6f9885d1316016460b81a103d22a5c300806700d2197c577921316e109de07085cd098e1d1480b892f1be63a9c4b388a50bfa04c41d1919303c319444f1413195aa439c56440a78b9a131c0068e2f004e001401993d515a62cfc6358ef114fe2b540488e8503522a7203dc5cd098e003403d81ef03d2297453b8a5920e61d140738601256901ee006830d0b9a131c7178c171bf2016403d80a715a629dc839820d077a4a3409840a7861a131c7178745202e24bc6f980a709fe2cac873852917821fbc4f1837b027e03640738cab14b104fe75390391531029e27e943714ba29b452f86d91cdd01ee26e800d00ee01cc27f943714ba0a9453b8a6d14b2039c081400d814e0034526807b07861b0c5af813f0ade15c45c192b1170904fe053807b0d761da400686c316be0f0c526813f170617a40ea92b11f923afc3cf8b85169e1fbc39e82e309921a7c97b8ae8827f003452680a700f61b0c5af802d00fa29c42ed81c503c22d3c09f8b8505c6205c264869f254213b209fc00d03c22d3c053807b00fa29c452681c50d862d7c2ed802d04621aec3b486990d820d6c37d826f09922ba409f8b8a83c30034053807b0d862d7c03e8a710bb608c435d87690d321bac526802d1d0207845c284c90d3e2ba436682db1f8d0786053807b0d7608c4740800d00fa29c452681c50d862d7c2ed802d0ed21a641e188b306b61bec7f6826f0ea613245748b0317162e2402e82c1010e1fd427080b880f701ec0068a4d014e257ca2292f116be02fc5c1407b801a029c0f08b83017e2d7c2648b870d462934016807b04622d3c13b8b850b020b8c4098a71009204247d68025034202041ae84ec84ef003403d8b4f014e07845c180bf16be13245c386a3149a00b426a8e1504ee29c42ef8f4f07420b2c16b943f16062ba45488ddb200e13fa13bc0a70d6e003452680bf16be00b411883c1009204247d685eb26e6095c12c813703422ba410082bb01b20174a3384ec83c301ec0068b87149a029c11881e116be1af40268055185e29c42e585bf0b8200a40e28699004a1bac040854f04de2d3c4a68815124a136413b8b8505c64f9c9724277801a2934053823106b6051c5c58ae90c4a0b5c61541e1801a2e1c2ec86a3149a00b426484e9178a26d4444807b169e07845c2944b135228220f0c00d170e17643518a4d005a13242748df3131601ec5a78815039245c44a68895178a22244ea88a5014e08c41ad862f171629c431483a11c5a4d94091407b801a07845388b87014e09f45c180bf16be177c3518a4d005213242748bc5136a22244978c09129a26ac14c8b8500f62ba4109805d0d9a0b6c05c82771f8e1c9c2a0828f0ff21bda14cc00d014e02fc5af84c9149a00a41dd86b7061220fc9b9934515d22a4406d867284fb003452681e114e200a405383bb170e08c40e2827d170a204414c8b5f0d7a01346178d490b7e170434c80250a9e09bc93d8b02853300345c3827d170a204434e81e114e229340e285dd0c9200a405384dd099217e42748df3131645c4311829915d2017416d89f4853308c474088591ab109f600681e114e229340e28b870bba029c1dd82310d6e31441849373009a056c5af8ae91606017416089f483c300345c38a4d014e08c4024810900aa458c8318b3f1ab2) (ReplayFast.packedGroup 6 0x266652e81af153926569ea8091021e00942e482390c8213fc7bb8301110a0e8c1c78ac090e3173426388110ca229d407089668fc3006c00e90171be627544c586a30e8a173432489e30f020dec3ad85c90d32188c84f865509fe17ec03a816d10e2191c3f087e9096d21c64f6819728661c2a14cc00d00860424438829904620f0401292fd012226540e081a9154d265654481b514f90a6600888710532265454b81c116a926562e684c70e8a1a8c4c8860103822b1407392b893231a8c2638a95151229fc16f8033041a0e7c7a64299802221c40068043021237fc2e692fd06f625fc98d829892ff131c5ca8b0915a62d5434f82cd006608347a64299801a010c97e837b01de06842e684c70e8a1a8c4f1800500664ec46518ac515aa17ec2fe8299088605c428e8ac890e3003402181091bfe06842e684c700220ef459f8cab027203642de84ed12521d14351887104620c1c6ac88ad068e12ec3f789510c0206a42dd8ab30f6e2a7a4a8ca9515062a04490c2c325ed21c649486a30e8a1374362892110e2204454a4929a6562a5a490c4c70e8a1a8c4388a7f10b2515c486d19d1ce62a3446ec4fd0e1521c6263860103524ae454e485994fe2a1c01992b289db024476c92388023003400884ed21321acc4598369158e2bf442c85cb0ba229ac0218109196e0f1471f8e6b016a2d2492892fd0c461fbc41681a1058a2da4545941516ce114c4f884171d212166008800d09da42644598afd06d22b1c35984d110b229ac070802f10c621c45a485970c6622945b388d30ea620b44688ae704420eb45934871802213b4006909910b229ac43186b30ed213441df830d10763dd47f692d516d21cf43a98a8b272e2d9a431c00d213219cc0dd83bf061a20ec96a8a8a90b313b4359800d21321da42688011008604242f883c51cd602d497e879f0fde06849518a8a89db004427685cf0ba250b23aad19b14ed13b6008800d1c5e19242768231008a1adc185908704aa0d6c1bd83a907760f041a1833b0a1a1d5442c83350b363bcc7108c670a3e148c13787ef108a4a043e380d10dd61e94048887110c625fc5528ab50cfb1d14894898918e219f2431c0e115722cdc313886290e303845ac8b25154e1894431c0f92195216607084d116ca2da43e6874513ae273c4b38c730bfa44a45ae47cd96ca2da459387450cf91d565348a6b14ee29ec5328ef30e8a0ae413789d718e6454a286c00d0d6e0c2c84383c1077619cc31c44ed89a200440068e2f064613b43b8850d004e00143aa87cd005e2b4c5628ac70e8a3a1440a83a1066a1ad42cd8ad51bb213f4676852314fe09bc56b90df1fc6454c3128abd153a262c4c289f108a61bcc044897f187e247c24d8949030632d426c83df057e249448684228eab14340038005004e0044276877109a20034084919b1bfe2d945a48ac715fa1d1474286a5102a0e7c1628b671fb23764a3885fb0eaa2a2a286c01109da1dc4268800d0a1a1f3407087df066a13f4137885915a62b14742881507422b5463b877f0c4a2b5a42cc4fd04de0384268882b16aa18cc2cb8b9b11521dfc4f89153173920ae07084d11d0a1a941d19319277a2d5c3fd877f16b11f7e5b28b49158e1f6e35292f48f9b0044276877109a200347178a6914d629dc52e8815263a011c19a86b50b361d14352878b16024ec427e852113ae29e4137887118e61df68948a7a8a1b13448cd850d16ca2d240f18745102a3764545477189a200340d086730c72466c2868b6516922b1c00280070c5e1d141cf881503821a9415d93b119462a2ca388b670bf61d560778b5b0e6f110c8f446738342003471781bb035e071c5448aa7169202440238d3d066918e60068e2f14d229ac0e081b5008e0cd452c910314b51436717804323360be45b28b49158e2bf43a2839f041a0b14352899923b513b62688011001a0c3428680050c5e18e4276802f15a62b1c74283350a0204c2276c00d061a004453584ed16560cd231cc4d100220034635919b16ce3a145b2462f804e003471781a1074a03545638091012a00bc55484ff14d606a47d48a8a8a1b003418684d100220d8c0d081ef03d213b4070862f1d0a143456a8ac721ce0cd2317c00d061a06840f781e909da0384268801116ca0cd48738e2117361fbc83e450d81c213443a283a31d0a1eec9688a990bfa439c54644ed89a200440068a6b14ee296419a8e210e8a1fbc6ec4363801a0c342688e2f182e01641d28b65158e1d14352820d06c629ac07083a318410d8e0068043167e0d8c4ed860115150e9600683350d6a35321b1c00d00860ef459f8610802300441b483a527aa00441b483630d66173426384ed0a1a03843178ac50a2a18cc56a875315ce0dec09288a5114237cc274867b12ce4b442fe8a7f0b5e2b22319c80f20f918be28680e109da0d8c00886b30ed2173426390731be622944c585971fee0dec1c58b251ce61be437d8b5904de4534a2487ef1cf62d5a286c4ed074a00441b4836311661acc2e684c709ba29745348a61054a41cc10682c51be63d344c5838514ca39cc37c86fb14f6454c13744ed80220da41b185cd098e003471781a109da03840e381bb035e2b145448aa720e60834048892f1be621744c58059182e033c182801d15c2462c7d586f90df62d2c5ac826f0b5e45445ab44ed874a)) (q (ReplayFast.packedGroup 6 0x3842e684c7001a05ac65b908927aa1a7c274892f0ae6259c2fd85fd0c0226ac42c81e915022a3454c86e318a921660068cb721120efc25d84b7060208645788af328a61d4c889846d06410d8606580e10b9a131c006816b196e42249ea87e10d3e13a45e289b51be6262c14c83bf0022197c83e85fb0b6217f43008573135621641b081e915022a3454c86e30ea620c43e4485992a200321b0c859097632744128831173d032e2e684c7001a05ac65b908927aa1f8434f84e91be6262c14c83bf0ed20d8432b865f0c461fbc40587ff14f229ec3a9843713da1d9c3ce8a5b0d1a1a442e0862704de02542a880250192032c25d43618fc200340b58cb70b9a16c430089a106c11f8614c800d02d632dc84493d5077e1734263801115a229d43539073041a03844978df3114a262c08e812501ee0e2c5988f45021a11842368ab3173218a432b865d0bf616c430085ff0fde25945cb89ab0d8e1f1214cc00d02d632dc84493d5077e1da42e684c703420a6434f84e9178a26d43f081bb035e26a439e86810e9626ac4de87ef0ffe1e6c3ce84bb0d1a1a442de85c105760bd44e890c513eb09bc04a8551019600924e8cb0d13da2a824dec727057621624d5c435086e2a624d4c7e1035e06ec07085cd098e00340b58cb721124f5414c869f09d22f144da892f03420efc008857312ce17ec2ff8651132221644a8c2bb05ea0c043938af10d8e20c462b895090b3216425d882510622b545cf82c91d41264621a84331501216625984bb10622c2c2378ab68fc31734263800d02d632dc84493d505321a7c274893511aa2f144da81a1077e297410683610d021d2c53c8437106212ec25b82bb05ea1c9c1208a610ffe088453d846d14c90d860069089196e297410684c727aa1a7c274892f077e15cc4b28a5f0d920c042198a79106212ea14cc1a1001a05ac65b908927aa0efc2e684c700222b4453a86a720e608340dd81af126a2a5455988d5086a0434598838b04863d3411082bb1d4a2c1a0b5c5cd098e0044006829906c21f84118816b172a2d5453b869f102e03840188e2309d20dec6f988ad13162bbc87b85b10ae505ae008836105321f84118816b098e00343a286a30e6e204442c88ad06f63dec9d88f83097e29e4536897f8dc62efa42cc8110d461d142638859006229a4486c19114bd216635187450b9a131c442857325ea2b8239bc4c714ea2d4c070878886c30a640b58011001a010c0848dff06c208c41e09233004a4bf404a826f115a1cdc5ca8b5516122ad454b8aef0d3e0b34313860128d51cde3a286a30e6e204442c48ad842e0bf445647378b9a131c5a98a95102a37621b0c00d008604246ff829902d61734263801106c22e545698b5512fe00cc839881706f637cc97e898b1d1e2a5a1b0c00d00860a640b585cd098e00443a286a306c220446ec899101de4bf41bd8f7b13c64ec465184bf00662b542fd873715910d865688b5300664dd214cc16b0b9a131c008800d053224341188045060e35641dd923304b21a6c1b08b9514ee2bbc55a80e100623df42b98b710b6213f45e4862704dd0d8648683bb001a0114118830704b21a3c34d8d590c92137414c85f902d6173426380110e8a0d84070803109d237cc452898b2072047407b85c90c4619743f7881125aa2a521b0c7450b9a131c53a88111bb20d844d0c1e914b1243632484dd053217e40b585cd098e004436293d5121a2e545698a770e7203846f98f83114a0dec1c5811d166603dc3ba82391ce60ddc6f3846d0b92152c323490da7aa17343a286a3202e37cc452898b13aa0d1c4089097198650543c085b30c461d6c2e480f702260474532838d14b90d1e56893b714e90a660b585cd00220034021810903de0ef459f8dff19560a6411883071ab200946878259012a0d1c34d826f09761fbc42c85b10e8a2fb45ca8b0915de262c4db947a90b317342638dd912a10a6600681ef0212010c59f83bd027216f42768cab01b237fc0b585cd098e137400886c505322e545698a97156a1a7c0199073041a18044978bc910ba189c034942b04dd0a6626387450d460a644088ad125f22a5214cc7450b9a131c6ec84bf121a21620b5c011001a0a640b587e1008a48cc4cc81af038e2a9a4ccca69036a296a3f0c7e1172a2b4c5aa92bd14ed1f869ea85cd0e8a1a8c80b80a71be6275413e416b85320684008800d02d608c402283071ab20eec12c869b246621c43a287e10fde201c40884bb086e2e5a438ca77035e2ad23f0c1a10b9a131c1b08031035e2acc2b98a9e86c317342638a75110a297c00287b725ee16ec16185fd14c231e4536416b853200441b0816b152e06ec53b416ba7aa131c3a29017125e37cc43889e302d629641d18a7e86c30a649ea81a10b9a131c008800d086a1f845ca8ad314ee1a7c39c820d035e24b46f98935156a2f3c45288d513da2e743ff8361043e08e4121838b16650d8600689ed173a043c07084c713320dec1d381211e9a090c59982bb05920d841b28b091ace394437586230fb12666263899516660e2c7a682bb059212cc2378b08932b1dd46f347e1886a0a649ea801109ba1b1432485f903421734263800d0e8a1a8c80b892f1be624d44ea887113c61e043f0837b0eb626544cc820d25660e8c4b1888514ca1b1c1808073022608e4686837321fd) (ReplayFast.packedGroup 6 0x2d92147c28f033a032c008800d08f229ac53490991ade011c40b8a770fd60a440e0879b14b11fae006909914ee1d1426882310d7a22b4843817914bd0a463a285cf14d2205c2688a5d263a09f410682df053242846d189d518e251c452f89b7123229b44358e33093e0a44530479b83422664048810f24663f8c06a8dff222911e6147819d01960034021810925fa37fc23c879b213238fc5a48a8b15fa188c40b9415131626dc3f5881980fa2b1a3f5c601102e0b7c6bf86cb16b62e848a2479b88f2010c0848dff0f5a1e6c2e585cf02722d945aa8b0903ae475455a826f0c4e2e8c3f0cccd28291e6e3d68043021237fc23d8d6f00a213f4658826f0d1e1e6c3118eac8f5b204499a479b89a219744c589b70dd2376434087450e3a1bc458446e995122e8c541447b89a211ea23cc1a122862d240e08a8a851f0674065800d0f221e5c2e7869d08f205dc535828f0dd11e5e3c88b6502c629da3c8d099196e29aa23cc0cb09a2067400684790dd229ac53b8a5d1ade011c3a288110532376452f8e4b14b11ba6268819d0196003402181ef22862cfc23dcb6515161d144088dd888f3032c268819d001a06841478a6b14ee35bc023874507c6297452f845790220a621f1c3011a96383a14cc2d525ed0a3e0d0800d008604248a18b3f02722a2c2de81a909da2aa20cec0cb002200345b190991ade011c2688b950b9e1d140cc8b53102a067453a80e10742071c4ee8dd90bfa2a545b784fd00ea09bc7f18ab30c4e31dc865865d005e03dc4f88ad1249e247c35e9087051b2c1c15d8cb4833b004400680cb16c642645ca819916a620543a285cf09a2011c8a192fd0342376454a4199a1322e540238d6f02c629d40bb8ad102f71a940b54177860e1af4843416b81c21d142e784d1005e0e8c9688a951c962bb48f98f47035e4da45b7416383de450a065c00d098e17340b5876901960a3c34f816306f60f0c1e293d509d224bc6f98935114a262c46a816501c2388c9a181211f062b1454480f7034206bc1068f4d154e217412182c90122016410f8afb0332281c4b38b590d021ffc7fc86550dd6188c34c87971d2d05969ea869f098e2974534820d05be3d320b1c28f0d3e032c0b58769098e00340b180310e722f144da81650462011435d8d65210e1a6415d86eb0e4a1c8440b86cd15c1059614781630062131c39c893511aa2f144da8df3114a24bc070869f019605ac3b485cd033a3e0c08e80f702ca1fbc40587ff102e2d645628b57041a0e2c3a9885d164a1e743cd82391e8a0dd418e8e650b7a1a34223847b062e2ce455387eb15f61e9416482410532110c0bd85fb0b6205dc3e4417b92161a7c2e68bc912ce05ec34083e3051a1c8214cc2991512189c03481d184de13f45a5416582c600c414784c70e7237cc45285cd01c2067408e80f71f06262c497869f019605ac006907d0cbe50542fd85b10bfa18042b9845716962a240b284fd03a24f34137445781c21da495e838708ae2b545648a7f15762b0422186e304720dd418e8c570f8e20643d74165833a173414781630062131c39c8df31316197c30085fd0bf6038483e88a5023a03dc7c180cb02d61da40068ac516ae2d2c544838b088601d40b28b2502da08e48d48374833b058c018828f0d3e032c2e684c7001a06840e381bb035e2b145448aa7041a024408781650ffe2d64503922315f62c94164838b1e990596263828f02c600c439c892f0b9a03840b580cb0d3e083442e80590332259c340800d01222f144da8165003a1c9c15d80cc833317ec2d885ff12ca2d5c36387530886315c3e3816d10322f520b2c10f001a024414781630062131c39c8bc5136a37cc4c5892f01c21a7c065816b0ed2173400889670caa1cf4340874b0c463fe43938b571d2e06740cc86eb0a7a0b2422181450d3209bc57d879109fa4c8423c87af06421ba40b2835282c70a3c34f80cb02d61da42e684c7001a058c11880450d7601f46b29233210e1a645348a5f13320aec375881725ee1c941b0c5b11c89058e147869f019605ac2e684c706c229a49ea8a5d102e13a410682df178a3d340b189b5070a29b453284fd02263d141378ba11ba6298423d8a7a86c30a3c34f80cb02d61734263800d008604242f88e3f02724bf46ff862303420a640198ac5157a29fc40b82cd0c0237643408d7e8533173426384e9179237cc300898b1512205ca0a428f819605ac2e684c700222d4c14c83c3078a4f54568828f14e90a66008816b01962d4c14c87690b9a131c00683610d361a9c5688231008a01f4843869914ea0bc40708633172e1d4c3b3879f09471c2c2e0914e86c300440b580cb16a60a642e684c7001a0d8453a80e1006218cc2748b971be61d4c4528597023a049456880f7070e08c402286bb249e2cc40128e730ece02543854361802205ac0658b5305321734263800d008638fc03e92fd0c462b4454a80330c022f2214cc1a1038e070425140cb82d61da42e684c7001a0efc8448cb727aa0a643f0869f09d224bc6f98bc5114a262c4da80cb01c2047407b83610fde202c3ff88590e7a1a042d886890f361e7432b885d0d1a1a442de80590f5a10dc4a884bb25aa12d40788c8f06a6086469182850dc613fc04a8551019200924a8c2bb0e4214f44fa47ad8f5a2e7a42cc7e106c21ffc40587ef0196)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2af45d1826e8433004413d87ad0196003414792bd169235bc0238218851f004413d87ad019a0dec065800d06ae35bc023829114ee2d5408483ab00a20b7c6ff8b3309fa0a3c5844291801a032c066801104f60d5c0238d6f0f5a0dec3a2927506c20f5414881130472214c4cc436198e224644ea89b7001a011c6b7827b002203341bd8109075601446ff84fd196209bc3488ba1004a2bec57b809105be3204550435786f600345358b651692010c08483ab0b9e1d1416f91db1bfe2c9c4ea8afd11a608846d1428f84de2e841108da484f7004406683bf077609ec350869d15a509ee06683bd074e0eec1df801106f600341478d6f008e0d5c07084d106c22b4c3a28811194a09ec53f81e91c961e6a1b0c4d10ba203840238d6f041a00bc1b08b3308c61ffc5ce89ed10e23fdc7bf88a500b2234c121824704420aec22b4463805e0d8410684d10ba203840238d6f04f63fdc7bf88a500b23d9415d82c908af03440498b0884f7011c6b7827a86c3011c6b788110b6e09ee0d0845707c609ea1abc00d051e011c6b780cd077a0eec1df801106f629dc52e87451022134414c8a5f1c9629640738ca4851f03341de83bb077e00441bd80cb14d62d9456384d101c217443a2881124ea083401793bd25ae0a646518ca513aa275c7b2886103422d9c57189910bf617f454582bb00b205c45ad83411779004606680cb002200345b190991ade011c5ca85cf01e22d4c40a819d0d361a947798c2f15a209bc65885c1046248cc1d48a75004a2acc5988081089a189c07c88b6833b1d142e7837b001a33444ea89d711a6229c0bd8a7501c2071c1a3811f24660ea455980f9166105ee1bd800d02120f041d58dff15a22cc45838221058a368a078c00d07760ef4568817b14e903360658011001a067414780e10ba2033434d80f106ae1da484c8b4919f62b1c268867b102e071c118908720fa277434c82f116ce17f43a98b5b0ece23721abc0110196067406680f10d360a3c00687ad0d421a745698b6516aa0114919822b1ade3bcc0e38ab5161209bc1a9c6270fc238d2078c00d01e242648448cfb158d03c600686a10d3a2b4c0bb8b64819b0a3c2e880e1033a032c008800d019a03c43b490991692134440b81c7257a41f45638b670462011435d8753210e1d9c34c879f05e2128a078c0cd051e067400687ad01e235bc023821906a62b1456983218642071c2334353801a03c40238d6f033a03343d6828f0ba208c435e88ad1de630bc843826f0b7e0aec34c86eb0e4a26ec4da8c7318e20d4c5aa911915dd0d4e268874527c24bdc57043218f5a086426885d101c22b1456981c70e8a47848e585fd13ae2b2463984fd00ea50541378fe32771086626885d101c24af40178b550e8a0e8c9de829925a206bc5708a89154e01cc7f140f189a2033414785d1033a032c0068b6516921d1497a93092396001c56389d50462393445686cd15c5033614785d101c20674065800d019a1da484c9089158e083401780f10fde202c3ff8b6716d21d4c4f6847b0ece1e745548b270d1a16f41c593f92296229423888d315fa0b2412340f1801a033484c80cb21122b1c268828f0ba2038408a819d064203c454586010376376483e865f0e7a1a045b3898b236a10dc4188c8f136e08643938301059212d42318afc86430a3c00680cd2132032c8448ac7005e0834268819d03d210d4190873d0d0216c43a58b6710624b5425b82bb05ea0c043938afd15c626d43698bd916b6091c30e838b0f8611845934321801a033484c80cb21122b1c268828f0ba203840ce92d705322d9c571883106024b52066c4d1051e17440708115033a00340668d6f008e05dc1b080f108ae0d5c3f7880b10221ffc5698a9717362e74106802f086e11ec599838b25a23dfc39e806700d20d4c5778b7106421ea4749447b8ede044c11c8cbc86af00340ce828f019a35bc023817706c2115c08a80f109a21744070907d08ce2b4c54b8b9b041a00bc3008dd9086e197c39e868113160d5c4db886504321c9c02c82c91b6a2c22233c4d10ba21d149de8dd914fd115e26881a103760f8c54b8a7f15021d1422b4361801a03340bb80471ade1344147819d03d210d4725821908f60d843f7880b10221ffc96a84b715a62bbc5cd8b9d0576119c106802f0d9a11b41908b33258a0e2c39e8d9886c313442e8879b15a62bbc16a86cd05320d84393479b89a203843a293bd23c22aec2fe92f715920aec6ab447b808e35bc72581e902ee045413d87ef10221ffc25b887108e62e7213dc1af008e35bc26880e1022a11ec5698aef10e2083401782d50d9a3f8c393805904f511ee0238d6f09a21d1423d8a9d15760244a2692f688f71d140238d6f09a20384106802f07460a6493a8a9f13aa3e9c7f140cd89a20a3c2e8819d019600345b2874510221e6c0668ac71ab248cc5718aa90f6e4bdc0d78c73058611ec99b8afd03d231e45ad40cd90221d1426885d101c200bc1d18299277a4b4457181a1035e2a2c180807315520244066479b833a20443a284d1051e174407080cb001a009c0228ac707464b5c14c93bd19464b445b389ab15c606840d785fb0bfa2a2c1808c4100e62aa45ad8145177a459460b851b069a4502147c19d0196003414786a10d3a11e4535909914ed11e600684792132206223ccad300aa) (ReplayFast.packedGroup 6 0x6b41a391f3114a2bb44698db5048e27f61628b06892b0e8c2eb802f01c213545a4820d0e8a12524fac3a30bae00bc070800d08c62d445b08b8d041a0cd42cd852321be2c14162824711aa229c8159111035a2a4c7f18ab093a3183c017800d0022118c233460f82c201fc008800d0c1e26ac48589bd213222dc5ca49bd801a29aca0e8b64935700344d489ab172a507453a49ab8066131c106800d13560dec4de8a6914ee1da435988b3107217a45308799058a1cf43a9937f1b3229e453686d7234a297a4dec37b0066131c106800d021207c4a0e83ab1bfe35545aa8b33161203640778221058a2a5c9c3937f00ce2dc48068aee93574ac41908a76935300345a88a73171e2e3408485f11c7e0f1405a86b3116649440eb8b050c8e0b1427e809519722db4597838526fd183e0b0807f002200343a2860f02f61d9c45b8a6b08ae2d24084859d06f60eac6ff8b69164e2bf43fe82210eba0b14841932e82f700342318b8d16c629d45a9889b0bce3e540848d75135e07c41cf8f371b2a148c49d8dff152a3c2c559817b182e2e6458387ef034e117c46982bb1da525460068767116e29ac22b8b49021216741bd83ab1bfe2da45938afd0ffa08843ae8243182a4cba45bc00d262a226a3b3ca7323362d82307c01100fe05840068033202e24d446a860f171a29d45a9817b0641183e019801100fe058480b8df313aa174c10684d1001a118c10b8b5114d207c42f5859d021204e45ac837b07561a5c3ae8b2482c301fc006801108c6009c00d80470c1e1d9c42987c312162d945b18b491072237c2f484ff234a345c571816115151f0e10684d101c2175446e892f1be6217445280590f85214e1bd839d16aa2d449588b528f873d347fb828f85760a3a3b3c60f01c2003402384d5004e01fc00884630bae0e8c106874508ce2d2424ac6d31142233c4e7902b048e12543c546d389a2259442e89670d8e144c02c85fb0a562d6a307c00d0086011c00d802700fe00442318a6914d629d453984d1041a085c53b88b310724ac446f85e914c20dec27f82c5234a345ca308a5f00ce296210bc7450ba60e7c80b89e31e9a24bc3f782bb0c1e259203fc00d0022118c3e183bb00fe2b4410b8ace80ff1f0c1df807f0022003423186d310a62e545c7830d22151b4e017820d01c2134400c80470da61d9c5b280590baa51ca3e1c07f01c20044268800d08c61f0c4a889a103ea0f8c4d585d5006213a44d4892f116e084c5778aed06d22aea4d5c00d13562b440bb8b62935700341869043074a2b1a4d4c5d70e8a07d41f180e109a200c4274892f12ce17ec785883f15a22bb466e82131f9526865679043171925463e1807f01c20044268800d041a00bc42988b7125e2374485895113232e5484c8b6292a300340fa830d25620e945b2490b971e42645b048dd8baa41ca45bc4d108c6217402c885903ea0f8c60b80cf061a02545ca8aed09fe17a441e80671a2e2a5242cc4d108c62e3c5c687690f35214e03f802f0022083407084d1001a118c3a285d70746119c3f5881903ea226c1f19315249231e45768b97160e1b5c15e8d9890330384268800d171a0c3419a83a51656439c0d08a93231a2e423f5c74509a2118c5b08b6303ea0c347638c208f8700340088463003201143e18ad1217e2b3a3e1c00d008e01fc00886d30f862d945b092b116c51f0e006801100fe1b4c1068019004e038426884630baa41cc497885d00b21d9c3b4879b171a1ea60fa85e9107a3c2c8148bc28f370c343bd90911fd91d9e5ca8f0f171d1b4e10680470032009c07084d108c61d142eb83a308ce2d845b18f0f061a11e602c8c2088cf0e8c2eb820d01c213447fa8f4d125e37cc15d885d114a0164815828f8342305a03fc00d0022118c03f83bd14ea085c539407f801a0044231807f08ce115c23c828f094629d48218a5c8947042467a8acf1a9e2e3223cc47914ea29cc9588a7688f3042465b8cf5171d119e006816314ea29cc7f8833488c735ac7178b8c88af2d845358321821233d2147c0110e8a01fc10684d1001a00cc80b892f12ca1b1c13d8a75191629ca13dc00d021207bc59f8cf507c60fd45498aeb00ce217203fc00d0032010c53a8a73061a3fc40fa883f1e1e4b548d5807e843338bc10bcff1019b13fc065c6fb0c6a49a2008c00d0196033400882170d42086484c83c3158d0866065821700221a8434e84790d3609ec066837b001a1eb45b28b5515a629dc6b780471de648cc1d485d1038e115c137421784f60044066837b0196003410c804507860f0491983a90f5a0a3c2e883211ade1af4779826f042e0d5c4388457956a2ccc07c83618c4e4b221abc74524e9085e10c8231019603341bd801104f60f0c006804524660ea414783210d7a30bc2df86990dd635bc6258bf70a46174407087ad13aa275c4db88a70e4a1c7415d86cd182e09540d08217023e2b7407c8a9e864317440708b6516922aa45938745038e03e493a829199c6047a147c01104f6033410c83c30f5a0034022923307820dec0658a7714d6266452d87451ade1af493a8ef313ae09bc6399416843309ec00880cd0196003410c9099078a2d2456392bd14d5086613d8011019a0dec065800d0f5a08645698ac5158e1d146b7804724ea27544db805106422972028c0471ade04240288dff09fa)) (q (ReplayFast.packedGroup 6 0x3448584d1006605345398739126a23540648b510f070e744ef40c9802200340b0890b006601fc268814d14e61ce449a88d51be622942ea80e1041a03243c18b2f07164fe41218ab10f1f087c9224783819205840088b8f077e0034485803300fe13440a68a730e722f144da87690e1a044c11c8f451a1a11842368025160a2e4c04a82c90dde354438587210e4a3af434c86c70d921fbc575878f172210cc3e040c982c200445c783bf001a242c019807f09a2053453987391be622942ea80e1041a1e0c597838b27f23d343e18ab105760b2416a80c9160a2bac23790ce8f07006c00e816100222e3c1df800d121600cc03f84d1029a29cc39c8bc5136a24bc2ea80e10ed23d14686837308da2c145c982c90dde1c8475e86c70d021b245758967172210cc2fd875322810536006801102c2242c019820d09a22e3c03f8043021232dc1e280b50be238fc6ff8b5125fa04dc0d081d70c462c1416f8a931562114437a8b2f070a2ff4a30937f048e05345b688d509fa22ec137808903051bd671f83c502121da411c8f4506ea0ce418e8fb10fca120a0b0c07f001a0584070802f0bae0e8c3c18d6b17aa2fe424a889b1f2a12f428f8523041a1d148fa902b03423c2c60b87ef05761bd25fccbd5001a1e0c6b581610746175c01780e100fe07d45f3889b0bce3e5473485232442305c3f782bb0e8a1bd25f3c00d09aa134410687450da6233c4e782470f160aec38a9459182d2f5600687831ad6058401784668f0705841d185d7005e038403f8011001a134410693090e8a47d45a8902b034205945b08d6f008e0f8c57582d507eb1b346cc41658e8a13a44f18f4d125e1c544b2416180fe00340b08d6b07ea05945cf878314d229ac268820d0e8a0b7c1cf88131136179c7ca8c2f23aa36cc14c8f370a42147c291868f0d2209bc3648a5f14b636d453c8a6108822e843788451011226d44d889b717b223ac48d8da305363954110825d0342069c532828714b2044c0b48341231d1e0e0068165173e0fd40b08d6b047601fc386810903e217ac0998cf51bfe0cf41a0837b07561344106874517aa0b7c4098db305321b1c36486cb17ae226c7ca8d691276475479b8523010209bc60b8311050e09745f389b513622f6463888eb1b461e0c5f582210eba2c325f5caa515ee1144378829a97cf38d46e98b0c97af00346b584d515c62d9c5ad8077201d2f56006810919ea0eac1bd8dff0bd607c46b5807f16922bec592889b135e475416482211e1609bc6d187ef254d2e7e023804314d505961fa816100fe003426380330ba613a449781650086042467a837b041a1d144f189650e2a3d320b2c5d3047629a41cf816487eb00340b08d6b00fe07d439b83f509a21d14535804711360f8c9248a5f14f2201414c4737808604241de8cf487eb174c263803309d224bc006816103ea35ac3bb807f0e1a221410687451a9625943658a6c82c301fc008800d14e613441068745008604246ff8b05059205845a8839f102636cc3658b6d09fa09bc5d089b5136e2f64638891b1b461e2c10f82210b962cbc1d5911b0272111c0d08e5482c301fc008800d14e6010c0848dff160a0b243a2820d09a21c340f783bd167e058c09c845707ea2a4c2e580331e9a4ae43058355071a2db4180843300ee0f8c597851b1d3e0a1203fc011001a01fc0b084a30e6e2e7c5c68b9515a22d4c268876921320f0c2f487b5008a1aec5b18f21035a421c75f85d500622cc415d87ef09d20e1c2268bbf97f2127a5cfc73702c2004441988b7173e2b1c5dac36916c92e7e00881610e6e20cc03f84a301c2003426385d5006213a46f988a5173e2ce4118836924661dcc5aa8ab506f606b40924b3981c22b4c3b492b10bd20eb48fd8b38973f0384006801b008a2b4c95883ad237a2ce61bd8ac11f362a72419cacf06d22e3a39bc01100fe05842518115001a20cc5c68ad116a6011491980bf15662d8c0d687369067004403f81610946175c070800d160222dc59c8ac7169208c4022923306b60e843a2877315522da41d481ad0ffa20cc5934b39802201fc0b084a31602175c070800d08c6131c01884e9125e37cc4528b390462011435b830b0ee609541bd8201024a21740d08ec69673004403f81610946175c263803109d224bc070800d08c62b143a293071c32259c3f792409603175c070800d159e2d44118804524660d6c3a283a10ee62ac45c983a9035a1ff459788338f1603e414844a38c1e281c2518833160229741e18a76960300341e08a7da83a2b4a419c60f140e22dc52685d3106529360068ac71ce229aa503c00d15a239c453a48338e8a134400689d10c1e118c251837b140e29a452e82310d6e0c2c1ad814704aa29ec52f82010ffa1e2c4ea8e4d0d8e1b5c937883314f1281e1bd800d02120f040f8859d1aaa2b1456b80d901de1ff453f8ca30bf61834785883315a9128e00689d10946438452e49d1808a010c52e460f801a2b3c53980450782128a0b0c07f00220034307816110a627444858991140700bc07088b716922d94106876911664ac42f483ad23f62bf45938aa9058a03e40d68d7293a3004403f860f02c2214c017800d08c61f0a0b0c60f005e038408a8161047601fc006801108c6175c1d189d113ea125444d85e71f2a22dc79b84bd0a462d4c559820d0e8a) (ReplayFast.packedGroup 6 0x17540068045246608c40708b55156a06b408e812501ee0dec9278025115a2c2404a810d15dd0326268866301c204542ba8499029a032403f800d158a2b4c3b490990bd247ec5638a9d27aa17540d684e9125e24b46f98bc5179e22944da811d01ee36dc74b88df15ae188c137845510021bb43eb8dd30e3a1e9416c86c70d021b2455d896715aa17ec7a046638aea0534064807f001a274426885f51ce229dc3b483c30bd21aec6b2879f0f42421c52f81798e7a1fbc0bc45f5801a29f452e4575829a032403f8011001a2b3c5c7890b0462011435d8d6509a21da403e83c3210e1a645758a7305761bac36685d500623f1a24cc14d0192004400681611ad61cdc1aa80e109a212648448045060e0eec0bb8cf319be343c5b2826f00b208042ea9474893303240a684d1001a00440b0873706aa01fc5698769213217a41df883d158e2f0c98785d500621cf42b98aba86ab29dc8448a5c82c32b3c8448b8e829b032403f800d029a05841aa80e10bae1d1424c84a50aea48cc05f8aa9169206b41d091cb13ae31c44538919023e03dc9278afd0b5b114472a4575801a032424c84a50e8a0d542eb81611ad6053403f8ac5158e204c8e5889b13aa13f44db826f1c4e38d455d886b157912960238045158d12663a284d106aa175c070814d019201fc00680310ae6405c6f988a513aa472c5628ae10462011491988ad154e0dec1d493d702410d560b0814d019201fc00689d106aa0dec24c8a4d017e226c2f38ac514ba3cdc409810907562a740288d751bfe2b0422689b714fe2af448d81a71ca912661aa837b02c21d14268814d00fe00342e984991ce229a4409878b13c627540038e4d0d921b2c53c8a6d12fe1b3452f44998ba60d541bd80c902c21d14268800d13a2053403f8ac514ba204c08483ab0f16278c6aa8dff1582275c638800501de2af422585bb123229fc1668e5502ae12621aac0c902c21d14268800d13a2053403f832114ba29a411888ad102624320b0c14d019201fc008800d159e2d4402287451026058453985d7260e472c5b089d51ade1af45fb8c4b136e3bcc291826f216638d45824161802213440648acf046201fc00681090782493c4568b0515d60afc97b414d819201fc006814d1ad607d40b080e10bae13443a283550816011c05f889b0bce0f8c7348c7924422aec55e87ef1241102e268800d1ad62b1c0228d5919e6337c57184ff00ea1edc9248a8b0b7618345b343558e8a13442eb80e103ea35ac0188573202e24bc4b385fb1e161fbc41b89e3071e0d541f18abb15ba2bc41188cc90d9242021aacd6b0032011455d8ad524da183453f4161801a1cdc0fa8d6b13a229741f183bb02ee33cc70284d10e8a297c526826f0126084c3668a6112c226d4a3d414d819201fc3868011001a2b3c1188045060e35641dd817709a21d146878aeb16c2080436685d312c20d544da803114e604249278025160a0254086d47b04dd032603f800d02c203246b585ad01c200bc086814d0f860bac84c80471136179c5aa84fd1e563cdc16f89df04de1a3c55a88d511ae06b44538c8919b2374c31b8b9c85d700bc0708b4916ca0b7c4ef87690bd2235446b91fb114e322455481ad19b218d431b826f1ba62da20a6c20d09a204342d6802f01c200340648d6b02c201fc1bd838b073a2c945aa90f50eda044c81282391e8a0dd484c85e909fe09bc6db91bd063a13545a4946916b2120c2ea892f178a1bb4a3a89b500b23af457082eb182e198c334852b21221e72086c5ad005e00340648d6b02c201fc0fa84d1041a04340a69099008e226c1f1924915de2e6c16a86cd262d053600680c91ad616b4017810d0f8613440fa816100fe2d943b485e9077e4cfc41e8bc309fe3cbc6c9930f0e7a2da45b3814d15c5043600680c903ea16b46b5816106f60e2c08690991136179c7ca8b331cd2148c089877504720ddc91084a5182d043603f8161019216b41c5840b001a35ac0fa810d07c60dec2688b2716ca2b8c87a876d08f617a441e84ff16d22f0c6c9873d029a2d9a205c4dd0be904362d6838b06f6003406481f5005e03846b5816100fe007402384d1041a17d45938b6521ea1db41b9810d0bd220f42ba84ff16762aa46c98f1f261e17ec5b38a8b15c6102c0d18e8a8beb0834268800d03ea00bc0708d6b0baa1ce44978bc510ba26d402c8c17060217d43b487a88beb08ec38686c516662bbc73986eb1d7916b600680c91ad6058403f870d0fca16b45fc82df18022f544de90991136179c7ca8a771e6e3654290851f021207c455a83ab0bea3c2c6ba893b1aaa37fc59986230fde210c54b8b9d067a0d14584844d0f8e069c3778c058f4a35c25eac00d02c203243f285ad17f2300403f82df041a13446b584dd006651847a6937f09aa01642d58d990d8e1b24602941d17aa29b2602cb71201e2e6a600c37b070a0c8453b8a650ed2044c11c8f45197e49341ba4bff863a120a5fcc00d16aa507453445ad8fca058410684d1001a03246b5807f004e006c0238043173e135453b8a6911be36dc16f84ff04de29ec4008dd3137624d427485ad0b5621846d980590d8e1b245eac52b0c2e29e23f2c16109a200340648d6b00fe07d439b8a770ed217a41df933f107a2f0c79784ff1b264c3c39e8a7b14f2297c0a6c7f3053103260b0807f0022))) (q (q (ReplayFast.packedGroup 6 0x2d6c3b486b3078a17c42fe85070f3e4bf4308873d132d05ee00687910f2e0ef453b416b84f6083426880110aa600343a2816b0b9e175c4bf8b9f02f505ae3a2827b041a08ec26880110aa60034052827d022a038401783a302d6125402385e109fe005432789f50afa179c45b895912ae3cdc5a9887f12de2acc0d6834723e63dfc452806f1c9a4d4c36d464f874603843c7864f0ca6328a3c7c3a3005e03849db87bb115219346a2416b84fa0e8c01780e10e8a09ec10684d10022154c006816b0fd6206444d8f95116e07d492485231a962e5c60b8aed057641320b5c27d074600bc07087450eee09ec11d84d10022154c00692d127621e3c02385e102d613fc5958951a1ce2a623c7c00d16c62a2c0f4836284fb1d1413d820d09a200442a9800d173e09f44bf817b8fca105c27f817b116e25445358b49000604240f88dff201a40c457e8ae316ce0b1481d427d801a09ec5cf874504761344008862f135213f4137827d14ea2d4c8ed8815033a275c97e8bee84fb003400884d10e8a26a427e826f173e1ddc11d85530ee21e3c13e8a6914d6275c638839f102a166c63989190a464d2c86f8a5914c23f8c1628cb514b51e3e084919b1bfe2d2457e839f22420b1446b891f196a368c3c78aa89353083427f85e116b62d24283901e92ff1d9c5c6462f801a0a3c13784ff173e00442a9862f01e206645b1462f8eee13440068b2b061a439c4d483a506c62a2c5b380050c5e25fa4d4c1a103de296453c80e712ff180440387a99d4e1cae4c38bec851f17845b1943714d509ee10680110aa6003426e803309aa1cac3d4827b0baa0a3c3f284ff082e26ac5fc801b008629dc53a92b1116646f48d2833f075a298452d8a5f14b2299420981a717f9105e00680110aa61f9427f8ff10e6e29d2147c00d171e29cc0218cb7135109ee00680110e561ea426e84d500660834268855304f6038420b897f10a6243427e826f24fe51d46f9893500b2229446a8125051e091a486c4ff121a18d4065937f013227f45a9497f90b213fc7f8924912421d2c5cb485981964cfc5ca4417801a004439587a9006608342688b8f171a22cc582885910a62d44162937f048e2db446a84fd126a105a42cc00d00221cac3d48b8d171e1acc019820d09a2154c1df8f5d10b21bec4978417a8d209ba13dc00d00221cac3d48033041a154c13d89ab0036010c5398a7714ea29a43f287690bd220e495888b30d6646f427f87991a2e0eb45308a5b0ea6296453281a714f2105c5fe47a9806608342688555288e15842e6826f124e13f44f98b7116de24d445986b30df6235457f918b264e087c5a582c504811cae26e84d50066083426880110aa600342e987450e561ea40708103124224345b6492181c2134427e826f24fe51d449780591a29243627f80cb16dd23465c68b6d09fa2cac873826f15262e4493f860d25691ea6006801109a2174c3a2872b09ba1354019820d0aa609ec3d487e509fe09bc93f892f1be627544468a69073e3ee453c8a75067e29640738fcc911b010c08481f1064235541bd80d90f16259c3f7923a8fcb025431a80cb0aa229d434a80431f311ea63a285d3006608342688a7316a2010c084839f1bfe2c14162945d048e2db446a84fd126a518c137427b89a200343d484ff04de49fc497827b14e63fc453a427b89a200442a9800d00860ef413d47a98022154c00687a90e6e032c53a47a9971a50dc539472b8066154c2aa94470ac209bc49384fd012a27cc5b78df30dfe27545ba8fbd0ff62d2c3c59437074629b2391c2bf180a1f1a2fac75d034e223219fc0751b7a34e43958f1e80ff00cc9b14011801a004403f869b0192047433c86630d0205342528179158e2d9411892330ed217a4844836907862aa434c88231e422d245b190871d7e06b43758b69164e0aec3f7872308aa0e1c960414d8cfe19ec268869b001a1a7c3b6833f008a48cc2fa80e10baa00c43ce87690bd20da41e188231e422d4c55990871d7e2e6459881ad02991e76070800d008a48cc1188d6b172a2d5455a830b0ee6051c0d6837b15de3dfc85c8059246a2a5a2fac00d1ce2281c1b48a76867f00345688ad30bea20e495887690bd203842ea80310f322ce43a9833f068a22944508ad510ca259c288860d15923adc53f476d801a35ac0fa84990776380a24ccad109322b4a340c69b023a198c06486a70d4205e4070802f16ca2d8c2ba87690bd222cc9588853169247ec57e83ad15522c9c0d680f90442046c5d888d08cc700340238d7c8aeb2d945b18499877e4ac20bcc00d137a2e7c6be414d85761fbc22a83871b7d0476064800d12161a9c34f88331719032600680c90cf61a7435186a5094a04341189233017e2aa45268b6301c2175c1ad877316d20dec1dd83a916922c9c0d680f90eba45ac08f410d95a222dc56340c98eee1a6c006869d0d461a942318b8d16c2129456783350b363bcc118830b24660d6c290851f04de1dcc0a38d4d04aa38845588b93181e18ac1dd83a915d6068419d8343108a2c145a88b2f0f8e0afc9be407f801a01fc0a6857509a2032405f810d16ca1da41e185e90d76075475f90870f3e05e4571410d819208c426886630aea12640a6807f001a175401884e91be62f1445289b5021a1da41e186bb1d7e421c34c87ef05761bac719410d8062) (ReplayFast.packedGroup 6 0x2d243b485e905be0e748fd89df155223540d688a7024a16ac6cc86118d8e1842334c02f01c20834268866916b62d2428482df073a231a334c4ff0a5a00bc26885630baa21b45a58927073a27cc5d589de8ca70034008816b052a0fd42208179005e038410684d10aa607d43298f950bce226c84c85e10a3e491c6a58aef173609bc33b82d50d9a1d2c29987ef0ea9194e1fa844103ea13442a9865309fa352c924826f0aae2d945718b670bd220f4366874b1a2e3e340338a8a8ca713fc99f8b650ac62dc2220c90b0aae158c13784fd16d90fd62b68574852b05e401780e102d6083426880110aa600343a293090bae0e8c32791f5232604840d080f7052a011c2f08dff09fe0fd45a883e306990fd67ca85e70a3e148c33b8c170fde0aec4fb434d841a13445828aeb05920fd214ac179074605ac2eb84d1041a00bc3a291f523260684008864f01c2154c00684d517ce24842ab856309fe2db44368635124e02644f98aff126a0b247c8417982d600440068295068a2e7c2ba817b12162fe40bc89bd0bce0b7c60086b90d1e178453b91fb04de04241908ab50a6a14cc6ff83ab16122ccc22887ea868b0044006856d0aae158c13784fd16e22db4a0e8a6c852b05ac10684d10022154c006874504fa2e7c1a685cb0ca61784643826f0f1e1e5c14a8a6910260d144358a5f0d9a2ea21a2c16b0f1e0034008827d173e0d342e586530f2e0a54534881305be0e7c2a98c871e6e296c2f0826f0a6614c429a84ef0a46147c2908c2f0d221a3c3a2820d0476134453084512742088453281131dde3c5419e8a7b068a06843348e551ae2246c3d289b71c9a4c143668a7914be11043e2434594f6296c5348a6108a2204c3bb870d0022154c0068677182e210c1888441068a29640d38e551ae2246c3d288ef0f8e0a6c1a1825d050d0d16220816d02e205241a083451e750cf61bb8bff06e90a560088553190e003479b85e104de14cc298853509de148c28f85210eee05ac386823b021207c41908d751aaa37fc49d8677182e0dec1d5833d06820d143f7884305760c443e382870f4a0974429888d12ae112c11082951196368a4abcaa5166e2a1c228941a911b2c345508a8315ee1174a0d485395f62a9c5ac881908be04d46ce8da28f2f1e3c008800d0ca6178413785330a6a154c0b5827d173e0d342e58c8709de148c2908c2f0d2215d45398b5102120e7c16f8dff004a2c140488ab108a21e5c8a183ab165e1fae11093a08f2f00340488ab108a205ac16f839f002214cc29a8745041a13440d080c11caa246c47789b71c9a0a6c98286cd04ba2e44575844105091e3e008800d0ca6178413785330aa605ac13e8b9f069a172c64384ef0a46147c2ba8745041a13443958a73248e07d49108a79182e1fbc3c74653801a00440b5827d0aea2e7c3a2820d09a22d84535845702121cdc1bd83ab1bfe2d245938afd05be08846d188cf12ca1b1c28386118d921b345eb434d801a00440b5827d0aea2e7c3a2820d09a2154c30884fd04de14d429885330ca61e5c3f58f950bce148428f85231e6e214c5348a5b073e0b7c409878b13aa273463888d311de26dc7268bcf123208fc98286cd14f2297c220886b14c208842288a65093e0a6c0898eef0342069c12e8a7b14b20a1c09a8171069a4e2a429c5e7002214cc29885350e8a1ddc0b5870d041a08ec2a9800d021207c41908d551bfe24ec33b8c1706f60eac19e8341068a1fbc42182bb06221e2c14387c713aa273412e87a511a623bc5e7823f10322fac1108b0d1542117409a481995f6088459247eb8f2e194c00680110e8a05ac13e8575173e08342a98a7316a20424658839f05be204c6ff86910f162c1401289d518e202444698919156208fc2288221093e2cbc0d083ab22851e5e3298011001a13443a2816b04fa15d430884fd04de14cc10685530e5629cc7ca924903ea148c53c8c17100a1e3e36482bb0eab36c438f472b877a058a329c00d002213443a2816b04fa15d43088b9f16c229ac22b810920160dec1d58dff16922c9c57e82df10260884841878a8c232e7c27f85e116c229ac22b8b5b021235548fb837b0a0a03649e045758ab6159c13784fd0bc22d6a13ec74509a2154c019856d0aae158c2e9826f10da13f44938b6d14da27cc4978df304f72754446416b84fa05ac2e8861082d709f4006827b02d6264448588b70aea214c501461184fa00bc070800d04f605ac4c8820d047615f43089099008e3ca435a85bf24062c241b1865316a90d8e006909909fa09bc2688b2b061a439c1b18a971c422e6c0d086010fde4b32308c20d04f605ac006899104fa00bc2be8b6510c622cc57e86111692194e2cb839d058a3712308c6b30ed213f413784d10022154c0068b2b21ce0efc7ba8a8b16ce1e6c5b486010fea1caa2bec0e10022154c00684ff066a025437d8b6516b615448c588630a12188c3208239238a2aa407c8b2684fb003413d816b132208345cf857d121609f42e5861109fa3ca424a4611841a09ec0b5800d132215f4485827d0b5605ec268801109fe0cd437d8b6516b62d248c588b30a0e087c11c8afd0d162c9c16288d727f515f645b89bc84fb1924006827d09fa125484c8754892b00345cf8b6514d61acc08483c5016a17c471f92511fc909f60068b9f09a2004419a8b6514d6)) (q (ReplayFast.packedGroup 6 0x1a6c0088553001a0a9424a8b9f02120f1405a92fd09fa025437f8e6b03422a2c5ad8cb916d21fbc4168509164e114c5b3871b16ed05ee07886a716ca1da467d86810cfe1a6c0088553001a0c340bd8f75264e0efc5bc883b005e17445b486fb1fda4b542be826f0ea62a2c370853116ce2b8c3fa909282d71a8c3528ac681e300442a9800d01e20fd40ce9099008e178427f816b246602fc5fb8d31171e29cc55885230e8a175c8598b05051a2d441a2c1ad0742472c2288c7112323952146c653001905ae006819d0bc209bc27f80472132004407883f502d613442a98acf15a63e542f387450a463cdc54e828d158a0d1452e931d0bae06b471391cb157631c443589190b5a2af21a2c16b001a00442a984d101e2067402385e109fe09bc1fa8acf21322b4c3a28f950a460a3456285e71e6e2a74331868f0a6614c408481f1064235d47578c1706f60eac53f8ad7057617d4560428d83ea49241f18c1715aa2aec15d86c9260a084c6d8419d801a004407883f502d613440bc8231008a0674220828d16ca1da41e185e90d76075434c82571d7e1e7c8438ae30dd608043f7873d05761b343aa428d801a004407883f5033a11040b5817909a2155c2b1834504de21b42ea803109fa249c5b884db0ed20f0c2f486bb03aa13943cf8ae5126a1cf43db4199833208ae8448b64833b0034008816b01e205e4022923307ea13443a2819d04562d845548b49149a204c07085d723960e840d689d513ae328c4538505024a001c3088e4c845700340229233002203c41fa85570ac609bc43684fd124e2d2c5558b6d09b6204c7388a6d006206b42da419d8e8a0034008816b01e205e402283f5077606645b0845701c2175c20541998aae158c13784fd19e62db20bccac70aae158c2cf40f182d6004400680f102f2137484c80470bc21c4c4c88ad309fe09bc794859b0d6a22dc1858231246614c429985bf0a42147c5c78ea91c4209541ad814710e2480c1bd83bb0fde211419d8343173a2bbc5848b550f8e114c15f8c0482f303c40b584d10022154c00684d5021a1e3c0bc84a301c217540188199046201140ce8b8d172a1da41e185e90d76075412b879f15da080439e8f4712422dba0cec00d008a08c40bc84d110660da435b830b1b821e720ccc16b01e2043400680110f1e05e425180310baa13442a98ad1159e1e5c59c826f114a37cc93f4179801a058424c876d21121adc5ca410d958e2ed45b140f182d6043426e80f1094e1faa078c00d021a1784137804701e205e40b5819915a22d4c11892330d7a0e840e3819d22422acc12c822b123e0a320ccc649002200342f0826f0a6614c429a84ff008e13742eb80e1022a1d142a98f290b361ad433985bf0a42147c2919203033208c4919877306160d6c9378f3504aa0dec1d487ef03f60cec1a0878b02de275c4e6813d114e22ec5e7811f1b0a4f646f58aa51572112c3ae925e83331ad400685e109fe011c79485bf2406166c29184dd0ce6004413785330a6214d42eb80e10e8a05ac268855306462b1455e83a1102a448466893b11946247c45e89cd15aa18045e7877f14fe2b5c7f184530fae2a740c1849f09360f7c0a082bf084622bc488410d81e205e43a2816b09a200442a9800d09aa066420b84fd04de14bc29a85310fc61fac446810d16c62d2411892330ee61adc1ad833f07422aa41d4814716d22a2c0d68b2715c61ff422a84131875223627e826f0bae1d14268803124fe24846f98201042622944468ad116a62bb41d0911105fa36f454a488d867e214c118830b2159214e2eb8ac514fe0e8488847eb81e205e40b58b0117191f8e2eb8027008a12945688acf158a0cfc1d08e4914fd105e2eb855309fe02543cb8045246647f420b8ab316c62d4c28281ad07424b6a0ccc0f102f2175c070816b00220034307878f09fa2b1c5b18b49094a09bc11892330a1a1dcc1d08aa9075244843f18b2681e305ac00687eb09ba011c0788199094f02fc086419993420eec56740f1801a1fac02381790022154c25380f10331129e00685e1002a13fc02380e102d613440088553061a3ca42cd86b5074a38842df85c10a421cd425884a70d2a410c1bb8131158217fc1c790408fd705e42eb80e10e8a05ac26880110aa6003426a829500621e3c3f584ff002a248446882131fe207d46a58aec8fd702543cb804523fa38145c6479795a2032c567478f8c1e15548a24295801a129414a460f8c1e01142528561159105e63bb816b0022154c00689d102f2128c32485cf0c5e178427f826f0a6219a440a871314ba29d4118923317ee1af43b9830b1c420d6c52d85210a3e0dec1d4825514f62114532833b068611543ae87c70f4a1f52389d19b00aa2b42334cb53233629a2317c00d13a2004430784fd04de15545638b631fe629aa307c55309fe025420b8561158e47f45b1441789fe2dbc8fe8ac882f300344e88011082e183c2e7817909fa09bc2aa82950c5e194e1dd8176852b2b1c82e8b6282f313fc147856116de50dc536416b89a20044006820d02d605e4070802f052a0fd422086530cd2426402386630bce226c5aa8f370d1e0b7c1ce8ab513be06b446a88d3114e246c0928cd90b5618dc6cc8b9d0e263902334c653001a00440b5829507ea11040bc802f01c20834268866909fa1404137855716ca) (ReplayFast.packedGroup 6 0x10c0848dff16060b140788b5f09b235bc2f0919b04de2e1465886f107ea1a3c3488e331d5a00944dd86230102150a078c6a5041a00cc26494470bb23d32064c011129626fc106895f001a0c8c0648b870ed2426465b83bf16be29c401986a70992511c2ed8ff5125e2f144da80f1170a047458182c91e9a3d2c1c58b890ea22cb43a98831086e25940898f450d8e11843e0411d8022003410680c9170e1da41df909916be1a9c2648cb714e2257ca2385db1fea24bc0788b851be6262c452803305ea024c11b908d17164394596838b0d5a2a440f48435096611bc55781af193903c6717879a819300444a688c5041a003435280c9170a0fd440880f114e200bc1d185dd023a2d7c6b780470bc213fc137814d16060b2471b8ba0829b0bd4049823710d637fc5dc85c10d1a30ba08ec3a3005e1a9410684c91e9a047415d82c91716422c581411d874600bc352820d09923fd47a68df3126a0b244ea88d51c5a090c3ae822481e300440648b85102200341fa86a5129a2494106804302120ef459f8cab0e5607bc6ff8a9101b22d7c09c8b03006613242ec85bd13e613b44978df3178a2abc42e898b136a06a486a8ba11411032600886a5001a0c340648a71005e0e8c2ee80f1023a2d7c35a8335074a38847ba8b2b21ce07743f78b8b15222e24557862928450476017830d1c5e2534492820d12be1324a2389f31e9a37cc4528c0715222cac0f484ff182e025437d8d2700e62edc9ab40f1805e00341868e2f002208344af81a1035e06ec1d28c17155e2a445af8091165601cc264944701aa13fc57487011e9a0af458140c9801a38bc00886a512be010c8cd94371de22cfc6358b5f04de02445488b8900661324a2385d9155e06a43039404802300442a9800d01e21a6c33c867f0192137484c80470bc231242788c2f0cc632c413785210b7e170408e85310a6637fc2ad817b047608c4919828d029a2c244c886b110e22ad45aa845124de48c43b98147133a1fbc4228b9d06f62bbc4b687b1057e09d43d38d70829b03240bd828d001a011c91980110bc209bc078869b0cc604742ad8c2f0b8237fc29885350b960754070814d160e2acc5a98451035e0e840bf83a9166203e4709811e82ff0534008800d0192178413780f10d36198c08e855b09a219ec0238c2f0b960754070817b051a2d4c40a8615152a0e849198ab3035e17046ff8b0708a208c401285310a6a154c62484f10a46147c33f8679115a421c57682bb018209d465a8b43123a10ac45d89d302d905360ea80e1019205ec146800d008e48cc11880f10d3630bc2e08dff0022178413785330a6214d4331811d0b7e172c2a98c4909e2148c28f85211962426426e867b061649bc79a92310a1a1dcc0a382550fde21140fd837b07520cec1a0834302de1f1c09e87a5029a099c0bf80f91b0a2b7459b8451057e35c20bfc17f023d099e54f8aa1154a2ae415f8ece829b03845ac8b2527b205320eac0c902f60a340068047246608c400885e104de03c434d8663023a156c61785c11bfe14cc29885bf0aa63124278851f0a4232c484c84dd0cd229d431c8a6114b62054185926f24621dcc0a3845104aa211453d837b14be0cec1a1872282f7004400680c90bc209bc078869b0cc604742ad8047185e17046ff85cb0aa6312427885231962426426e867b09a205ec5698a7716122644070802f06c62d543b882c50b2e0e7469587bb25a224643268a97093e3f8c2288ab482f7004400680c90bc209bc078869b0cc604742ad8047185e17046ff85330a6214d42df85cb0aa6312427885230a420054658909909ba19fc33c867b09a21a945688a5d157a03840868ac50ee2205498e861514fe3f8c54e845103321be40bd8ad707aa075415d8305196a477c6b88abb04ce247400187a504ea22ec6068ac303060ffc18e813d07f90756008855301e21a6c00680c9008e3124658909909a2178400a8c2f0b96198c08e826f0a621a942ad8ad114ba043427885210b7e14d429985c11bfe2af4562931d0a4619ec07088150c2a29fc7f18a9d033205ec1ea86f915ae1a5422884dd0ee219fc33c8e21108a110c0ea8abb04ce0afc13a8cb51ae22b0c48e87a5063a251c1fe41d5888610a41428341066609ac905819d87da0de20ccc4510d321cd410f82bb18720a720bdc0f10d4a00442a9800d0192011c34d8c4909e2148c268867b0bc209bc61785cb0cc604746588a5d01c20054298855b15a2043456288150c2a29fc7f18a9d263a426426e87710b8237fc2df86950df22b5c19e8ac101f2053614882b8821b0384595813114fe201c75389870cb10326078867f0cf21a6c008800d01921a7434f86a10e320fd40bc84a516c22d940cc8231246626f43b483c30bd207545a48aa9035a3afc411879f210e095c7908ae3105e0bc419b83490f562bf4242826707f609d459d40c981e20044006817b047603240a6810c819300340bd8045246608c411d80f100221ddc35180c916c60a54554862f0c1e14343b9835b169213f41d48b6904de2c9c3e6862908aa14d407c840313ad05ee0788011001a05ac0bd8ac7029b05343c7811c82f703c433f867b09a21a9c3408cfb16ca05ec5a4819d01c200bc2e88863073a15f43dd92d10bfe2a2c2d78b66833b03c43538cfb16ca22cc57e817b16920b1434086490cf2)))) (q (q (q (ReplayFast.packedGroup 6 0xe641cb8a7686db0e641b644178056085406f83972431104e4068dc688170114118840a88070824201440b84ae1a1c12c4405838e0e4c4f5440385be4c0a1fec69f0d422b1a1fdc6ef1f8d0f8e01783a3048d0f7e016803114650f563e487dd0f8d0ef61829366874b0fc40a4436b949e0a5451b43698d421e0a00ac01522ea0d8c5b18aa90ad61b2c4098727137626dc66b891b1b22363c0408d25164d0d960a28aa886c70d8c34e869f16c90d8e5ca86a316c50d8601493ca8693097c4704343809a15fc625433d8d464db214ac6fb05290cd600a82bb05c20b1c53a8b0703561c1c8f78ab2866724bc5e28965136a3782152d385066a0a940e18332866b06c40d58a688667005437d81c503562d4414a8aa6854b005437d8a7314b60a5670a863a85231a9c3528b64851b0efc41e87a284eb1bc4366869f0aae51ec7e389b50b562582133c5650bfa17347af417b8d4a155c0b240db8c0206a42ad91e0819b017c10684d10ad61a843658d210b623e3205ac6a71a6900460e1855d0ba2165c5e69152801b003400880b5159a01140668a7101b6099c0bd8b8721320f0c35d8d6516be421c15d82f104621da435d86990dd62e1434f84c900622d3c57486cd04ea09bc38585571f8e172c2ed8823170509d64a6892509fa14b46998b6b09b62e2c2b188011b5905ee00880db170a1a7413380cd14e2003405a8acd008a48cc1188aaf129a2d3c49281ad0742204c13a8b5f09b2178405f86bd185e09bc5c185cb0b82156c313817b004a2c0c04088fa84eb00c42ef84c904ea09bc93f8df3178a379213ac52d012a136c01284e501ee393a133c01101b62e140668a71001a02d45668045060e35641dd9089051a421c5c38b5f0d3600c42ef826721122e1c1c784c90bbe00c40229233155e253457480f9124a09d427f826f0aae49fc2b98df30e7e22945c48123249206bc5c14275806214b467984db170613940d78e4e84cf132418390870d1e1a6c8448b8704622ba459686cd02264794686847b012a2c0c5c5826f0de21fe42ab8f7281e3189c93e40db80220334538800d016a2b34022923304620da43b9835b170e0dec1dd83a901e22abc5c58b4f165a1d740d687fd01f2036a078c011016a2b341b48b870d6e0334538800d008a172c2ef8c2f16bd036e72d8e2c819b003400880b5159a0114919823102120f0402a8e7100fa493c0128773115a4bf45af8b83170e02545c2881104de2abc354856d0c4e2c0c5748a9128f606a48bd40c98c56507a05ac011001a253410689c3016a2e0c0648b4f019a2e1c3b49099283a17a48fd8b5f14e22abc01986a7073a06b406d8b03058a114412388cd11ae234c4838c891236127c1338b8501e2200407b81130ebe2cb4110836a84cf004410680c9169e003405a8b83019a2e1ca0e8a71073a42645af86a70066036c58182c5048e235445385e90ed247ec55784d51ad6032c95884ff075a0cfc59688b51521036e2f4876923f62abc0d6839d21322d7c35380331ad622cc5c282df13be235446b88d3114e322448d80f101ee044c2e2811b165a026406c80db089a13fc548849707fe3ada078c8df1b6e09bc8528b8a819b00440648b4f016a2e0c4a689c3001a1a941cf80f1019a2d7c02385e1116e179c44d826f170a3cdc16f89df10262abc46b88d3035a32244ec891b0ef242ec6c7932f08aa1d8a066c0f1005e00440648b4f073e1a9400680b5170635ac4a6892509ba177c26a811d1be624d445288d52222277c5488b85067e0332078c01101922d3c1cf86a5016a2e0c4a58971001a29c4021810903e20c846aa8dff075603640778b03165a2a4416282210896368c46b88d313b2246c07881d516be178c8cd893b170a2e2c3ae91e683ab0834019905481e335ac02c8067215e305c5748aaf060a069c72a8b848193003400880b5170635ac10681f50e6e29c401780c9170e1da484c933f077e20f42f491fb16be13fc68b8f0b261e491c55784c9152217ec5748b8901b6068c20f8e8a8193004400680b517061cdc538802f129a249407888d5126a03245af84c90bbe27ca064c0f111ae322400880c916061a9400680b5170607d46b580470bc222dc2f383e304de3cbc5c28ae917160b2436687f9174d047626489f281e300440648b03001a02d45c1873714e20e8c352802f041a090c123822105920af45968b8515d20e9c41f930e8193004400680b517061cdc53883a3005e07d46b5894d124a083417a8093046e305c6fc908d01aa016411a8b8b008e2cb45af875d0992177c4f9892f1be621744ea80db1c5a47c454887ef0c362e2205ac011041a257c00680c9169e03c45c3909916be00cc35384c9288e02d4538839d0bb63d3416f82c5170a22cc58140b5802200340648b4f01e22e1c84c8b5f09921a9c019895f11b608340218109078a02d42f88dff25fa04dc0d081d716062a4406c86f5155e0b145968451070a08845fe88c7048e10142098069119a098450488eb215503c64a688c5041a257c352839f01e229c401781c70bba04745af80470bc209bc0bf88a911ae048c12380f7058a37fc581417f902a32244ec877923b505ee04982371bfe434c07b8361155d04762ee81c7005e0e7c352820d0992511c7fa8f4d1be624d416288a513aa23540918e4704860d9411240f1902a0e7c4a6892512be) (ReplayFast.packedGroup 6 0x237453b936b0c064de213bc50109ae13e413784490df600340098e9d1166462c2be821f0859040e00684f904de085400980eb00d6140426b84490df613340818ac5169229143a786a7012a38bc7a3855101962b843118b51060a17f42e6850d13b5040e00684f904de085400980eb0a02135c22484cd0e1a040c5638a470e9e38bc24d828f061a2d9414883970bae0cd42898c208207003427c826f042a004c07584cd020628e43a786a704ee28cc3018e9d149e515c529427789f209bc0068013099a1a9c7a38a3b06061bec31885d514a60cd4359883b0d8e1cca081c4f904de1bec00680130e1a0254717849b286e08642a885c302061e5c5698a5d0ac209da081c4f904de50dc24d821501d6108c2828a770afa040a282c4f904de126c04a80eb0df613342ea850710ba3dfc49781a11a4e007434c869b09d214142b089db0e922e3a283c30d09f209bc24d8e2f012a01640348509182e26940d08503152d133e06f839b1ed50ff611093f2849f0cd428387c280d701ac00684f904de0ff41188501163a2c4426b824f0c1e2c4a127c00d09f209bc00986cb099e08c42b1869f0a8e28fc02f861b163e1d1480b85d30ae624bc5e28adb10b639d489a82fb163618245428635164207b421e8671198e20dc127461b801a151c51f85630026133c3b4807d0d76298c7e487391636216c49745478ac6003427c826f00260254022908919e62f4478e8b1f16360424587881114c60e3c4f144bb8d7a01346258e830a922f42127c4bb0b7e17042a3854917a2093c34c460b8bfa292a1fec21500d613e4137800d0a0208c400984d701d61d3c1fe8b530c162d8c307c6bd009a125662589830929182e006801301d60854267860b14a2017c2b2885d125e405c5ca876900fa1aec7e48a750e1e2e32305c00d00261d3c07584f904de133c04a8045211233cc9198bd11e3a2e545c68ab302122cc42e985fd14ea0e040d787ba87fb003400984cf00d61b2c1fe805f0ad6005c6908f8d082e17ec2fe86090c161a7430d860f1691186e27c826f0a021b0c1a18b8e8c1f13e4137836316c22d9c54588310bd207b46ea43fd8d96003400984f904de01ac1fe8049021201f402a8bd106c6025419a8a470ba6294a1fec00d002608ec27c826f07fa177c307861196921784522460f8d96003400984f904de183c19a869d04561b0c2f08a52866b133c19a460f801a004c2e585d704c608ae1158a4687fb1b2c267856301421a7c5348a3312c60d5449a901680d7133c1fe806b09f209bc0068501163a2afc58886cb041a004c26b8f3d1626183c51f805f019a16e42d989c08c1f158c00684f904de004c10686a1099e02540218cb722022c7c587838d0ba605922fac2391ed90ff603584f904de003428083fd0212004c26b80eb1e7a17cc5b180cd158d17ce267821500be003400980eb10ba24bc00b874f09f209bc2b285ad202e105c5c688df1729105e365869f0d150ff603584f904de0034280801309ae03ac79e83fd16a62b445288b63196e1a9c5ca81038ba6040a1fec6cb07fa0034009874f01d6085426784f904de258c7a38f8d126a01642848417148e2d246378ae2882f00340098109042a13e413785ad202e15fc20b8b5511be2d422bfc4f904de293c46f8a52882f13e41378c6f196e2bba19ace4d1f1a14444ad406b80d6003419a8b1d157e298c00980e101990cd6035800d0bea133c03580b109f209bc10a805f001a140406f885d1142233c00984d70e1e105c5a98ad116c62e342bf85f3172a1a941f183352055105e00680130e1e1d3c06f84cf00be13e413786cb082e3e345638acf0d3615fc2f38de28163085400680b10beb29d452e801301d60332058c5650986017c00680df10ba24bc009873911ba2b42035c4f904de0034280801309ae133403580b1163a2afc5318b1b162228fc1068f95267e2c4c58f8745014102c6035850109ae003400982150162059c2efc4f904de29ac2f08a3282cf1d3c07584cd09f209bc0b38a511472291c52786cb0d4215fc2f98f8d12c6294c28885d70b75059e27c826f0bc22d8c5638b610d961a841cb86351ad6366404c82c915f902c610a806b001a004c266874f016229440508a3281631d3c27c826f042a03ac266816714ea2974534857d14e61b2c7c6933f016229da0b3c4cd09f209bc2ea80a116a62b445c684630d4e040c42c40a18ac61b2c34f8d970e7101ae0068013099a03cc27c826f043617f42ef8b1d157e298c5888a3f07ea1b2c35080e10ba208342f08d2116260164034806b1d1a040c5428adb16422c7c0f48d53088a059c1808831182e006c13f84b907da151413580a10291177e0068013042a177c2f1c0eb0bfa133427c826f0e9e17d42f08a511472178c51945f58bfa13345b18ac714d6178e36586a10ba2265a2efc215001a004c2d6c5cd01d617f4266874f13b616ec28989631cde1a7c56845ab87923b2a068c0d1060a2aea2cfc029147115f63538a5c886f08c402486b7079a245421b45358d76102a286c56100b2144460b81a1179113b61c8839714d1129e0838f6c894b1ebc3e244a38472341a24dc6fb2661126606f8029038a4aba215c04b085512562a38698890b1aec11880490c4210da220c6cb042a41a221bc21d04ad10d6322910888571af41e38231208910a6104898e8847)) (q (ReplayFast.packedGroup 6 0x154404c870315fa2da41668801093e246c48c88e511fe49dc9398ae3151607ac6d44167801a004c266806b07ea17f440b85d113b902c60358393014201fc006801301d61334a2880b10236017c0e182e30ad608545ed411b89f209bc2808a470686293a058c06b001a004ca2884f904de140426b8095008a43cc9198f1d17a22d845548b2701ee17146b581ad089a02642a8811b15fa1c0c69582cd16d224649ff40a189f209bc03f8231001a004c075806b014208543a780b114ea1bec15a835b231628cc53d8a770aca00b43fe80d3872a278a058c00d09f209bc00984cd0ac61b2c34f89610162009c001802d138a44d451985fb0bfa296404a8a7303d62f4431a8d6b0b8219ba058c00d09f209bc34f86cb0026133420b9095002e0cd452f805f00d217345198a5914e602546b582fd01a50286006801301d61334035839300621754050805f03860aa2050c0a1006201ac1c9800d002603ac26684f904de08543a7824f016206b40b382b506d5059e52890d9156502c62ea8031099a3dfc28892da814300340098031099a0854050407f801a004c07584f904de140426b807f016229742ef8a6b005611240668a74816301fc00684f904de085400980eb099a140426b806b0726059c058805f038600a442e8f7f1142175c2e8811b01ee032c46f828196ca11245ca40cb89f209bc28084d716c211245c640b180d60e4c03f800d002603ac26684f904de140426b80b10e9e11245638a47005e38bc0658b61049f17441934167801a085400980eb099a01ac38680b100be070c014856b050102c603f800d09f209bc10a850109ae004c2f18167005e28e42f08ac680ff003410a801301d61334035848727aa01fc02f856501620a946148a5d07264eaa03fd3d5001a004c035828f00fe29745198391049e29cc1b1c5cd020501fe035839300fe0d86006801300d613e4137824f14a228e46ed937f067b0b1451e424f8c9213e4137800d002601ac24385011ad624343cb407f801a004c075806b049e28e403f8a4e849f003400985d500d60e4c10a80eb099a1d3c1938463159e1a9c12743278bfa071c3dd428f801a004c035828f14ba0b7c181c39126fd0a3e9ea800d042a004c26680a18e9e0282140c2e317b509de20690c8820717f407580330412130c3a78d091cdd01fe26185db204d01ae27c826f001a1404035802709ae01fc0818abf046208ac589802d0062086651f823f14c5040e03f84f904de0034035803300562c4c2f08a3e80ff13e4137850109ae01ac013807f0462040c1158b49001a004c27c826f02061404035802709ae01fc118822b0e9e001c0048219148e0d84931807d22c6418c57e8b6506c62d845b182cf064e20443658db284571af424a4219820601fc27c826f0a02135c006801300d60294879908919e60ad4115836316c22d8c3a483f50431040e03f84f904de01ac013802d0062040c5228a69047f02546b6410380d600c401684dd00fe0034009810314661d3c03e916320c60d8c5278a510ac208662fe86cb1389040e035803109ba01fc27c826f001a004c0048027012a422467982b517a23c740848a6514ee29d4539838306c611044e7835680ff13e4137807f0432040c308421989f209bc28084d700d600ac0148ac71e7a2972081c07f09f209bc28084d700d6040c51c8a47005e3cf42ef410380fe13e4137800d002601ac0038009004e02542f08ac70e9e00bc2ef828f0f22042436586a116ca37fc012896507322bf410f88cf059208fa03fc4f904de0034009806b0012000c002802709ba4f54019939102122b1404a9437196e07bc65c874f15a20d8c5698ac10d96158c2e984410706271436789cf06ae17ec56a8acf106e4f4a035c4f904de0034280806b0026135c37d844902062c44589807f0d6e08c473e82b520c6461c699918b161e28fc5318b1b16462c7c2b2838f0a0901fe006850109ae13e413784491626004c266821b157e08343538219147e017c2b2807f125e217407380e10b7216cc5428a6304ee25947c581e50eae1b1c36a8adb16420c0c21c88350f820a0425c83ef264a1eba10cc4f904de003428084d708922c4c35380131c5e126ca1b8219163e298c58d856108cd040e035850109ae13e41378449001a004c08182b5067a2d245239063230e0854535870f16c10cf603584f904de1bec08186b704621a643ad918b1cfa003400980eb067a2c945aa82150e9e0e0c2e98294867b13e413782b50df61adc11886990eb6462c6998e7d001a004c8319187085a159419e8a6514f629dc53983830a0b1fec4f1433d81d6085402f84cd10ba24bc19e870f171d10b6006801301d613345208a531466293c3a786a30702174c30542b5812a01144e44295899a1a8c19a850f1495040e006801301d601ac28084d709f209bc22484cd042a040c02f885d125e0a545628b4926d617542e985cd14d22d5415a8b50852b003400984cd09f209bc10a80eb00be217449788870a02135c224842d158e1d3c14a8a6b0c063a745b0948516c90a5627c826f0a02135c224800d0df6004c3878b610c6a376c70a829515fa154455482c7010206ac781442d89f209bc37d800d0026159403f901715a63a748c58a5d00461c3c46f8ace80ff15940068013099a237413b842d0ba601fa216c4f9001a004c266826f0aca) (ReplayFast.packedGroup 6 0x67c8ab946914e628cc2c9943c833f01643a780eb125e37cc618896506621b1c1ff81590512256c2ea8a5e81a3135419180130d42032c27e826f0eee03cc06884ed02cf1a843a780eb0236291c5358a8b169201d44f282df121636642c981538c32344a08dc6a10e9e155c08d82df00d636647a686cd0baa17345198a5f14f229cc52c812b888a3ada08dc6a10e9e03ac53494690baa0334a3a40d18646004c35080cb0e9e03cc075810301a2291c5358a8b03d238441cb807516ce1b2403585a905760ffc88f8c168207121c350892f10ba259406686c9072e28cc52c8e1114f1034627e826f28d2034452c40cd8d420054497893504e62354037824710ea21f416488c312220332068c4fd04de455ca348a73146620f478f40cd8d4224bc49a8c3112ca235419783310d92090c21083190449032e3a780eb002a13fc5368a490a5a42641cb84fb127a2d6c492887f0baa04744978df31862217413988a5066201bc0a98c0681730e441cc8b5481630c5413f40a190264a6a035c6a11b3501a603b805f86022ef200bc3010511005627c826f001a140400984d7002a005c58985e108923cf451f8b1d14c600a407080cd09762afa00bc01509f209bc0068017004e00cc016803104322afa00bc4f904de003400a801300d6005c1188069147e159402f8b1d0df61adc8c5835b1ce62c7c03fcb23161e0e2403ec7fd13c5017e006801500d228fc2b2805f002e004c266806b0d961a7c171807d18be169c4a1407d89f209bc1188015001a01ac4098801163e4624591406989f209bc00b8231001a005400984cd00d6025402282b524663c740128b1d15462c3c084856314c603842ea8739035a4fda00bc4dd09f209bc0068015002613340358501157e0834353801700be159416e812b28c22c7c1ce838514c62c3c71f90f50472188c2a58b1b231607241338cee802f003400a8abf0d4e083400984cd00d628fc00b937f05be0b1458e836115ea38bc58d88b30ac2085c58f401789f209bc04a8015001a01ac1ce838514c62c3c0219100802b13e4137850109ae0034009806b01d601fc08a81091e7a005c10a874f00d2009c0508ac70462498c03e8bd122ea2bf45b280950a9e15245548395148e06c416580150e1a1adc1ad8e7316d22c9c3fe8d8f123a246463988ff033e49cc198897f151610440f3867516cd02860348027001a004c27c826f0a02135c03f8f3d002e1d3c10a8109022a03ac266806b072200ac52380951bfe44040128afd164e087c34a82c5089602845b18e2f0dfe1f942a88b6916c219044018aa9186a0d9c545891903c60ef447f820315c5028636586a10d1638ea034c4f904de003428084d700fe3cf400b82150212004c07584cd00d601a456382310092498c5e8917515fa020404a8aa9148e06c402f82cb17a63c0a034c4f904de003428084d700fe3cf400b8215002603ac266806b072201a4523805f019a0b745b19387118e1bec10f918b052101a60358391001a004c27c826f0a02135c03f8f3d002e1d3c10a8109022a03ac2668095173e00946ff821f15fa0b149c3805900d2144c5458d9903c61a840678e2f16c5005e03f8109001a004c07584cd09f209bc03580a1002e08c4024807d004a02542a780b1000e00b45298a510e9e0e542e986a30d6e1a643ad8a4b0f0e143c4c940b189f209bc03f8017009204241188025010201f4931800d002603ac266806b042a02c402f856510ba221c49780b9202e0b2c58440b1801a004c3a7821509f209bc03f80170092042411880250a9e025403e80a101d601ac5298a51072a174c14a86b722d9005e050800d002603ac26684f904de01ac00b803327222b4404a8e2f0e9e1bec37f87970aa22b5c2b085fd0b9a188c401929e802f003410a807f0212004c07584cd00d61d3c05880cb00be159442e8017125e405c068810305ba0c0a081c4f904de2b3c46f8ad281a317f42e6895c81970284006801300d628e41c8836106c6293a058c0a100fe042408a84f904de0034009806b008637fc05884630f2e1f941c8937f058a2c12058c07f008613e41378095001a004c3a7821501d613342fe85cd0b5a257408189db1c5e425402c80d0814301fc084800d0026133427c826f00d6158c05082310092498c0128095042a1d3c365869f0162271401685fd147a15fc1669022816313e4137807f014201240848231004a0254006801301d6133410a874f082e1b2c34f8017066a017c2e985cd0afd02862b1807f0212003400984cd09f209bc03582150142009c0018033272237fc55e869f059a51f43f7881723ee2b3a050c70d00fe04242f9800d09f209bc10a870d00fe004c07584cd00d61d3c20b86cb0d3e16b446b83350806172c2e98a39159e1e34569407f89f209bc28084d700fe08c405080b10c1e29aa058c0a109f209bc03f82310a02135c05880cb004e00a41158167148d032e035811b0386017c0588393014201fc006801301d6133427c826f0a020854387885d1efe032c45085d70c6a0d0c66c876916c9046e058806b0726028403f800d002603ac26684f904de140426b874f049e032c08d8f9502cf0ad45b140b180d60e4c05084f904de01fc118800d002603ac28084d70162009c0018007005208ac523874f0d9602549198f1d17a22aa459385c5035a11340b38b611ad6))) (q (q (ReplayFast.packedGroup 6 0x5e451c8015159213f4137832300261d3c52e80f301d6085410d82a70d3e2b1c2f68fe105460aa400e801b0dbe2b041c082e901962b3a174c55f01d612642e881c51576049421c88a50512213c17492a915790a9e51c870d26220a9c55d4301802a017c56484fd04de05e451c855f0ed22974191801301d60e4c0e182b5158e17b47f0801b05d62b3c8fd8eb1153a2b5c400845525390bae40b85d125350ad62ea885f0e710a9e00a8ac900f21da427e8439054e17b435c8fe1003a006c34c8e9705520a24174870b104a3ae447384ad1e250aa6290851b0f250a9e00a8ac900f22b1c26a85d51242146483885a082f30c8c009805f0e9e297400a8ac901e603ac10a909902f22b1c26a869f0baa1ce4490892f1be6164c4b388a5159e17fc202860115aa2b147088a7e833f016c0db8df0819720f476f405f8646086c10a805f05c20294079801301d61c343a786a12622032c2119219048e01ac6cc805900b6235446788d70d8e229c61889d906620ffc153819f056a0aa427e826f014a0b5417588a323262a245ab81a11e210bae5778b9b152e2e3c144828724163b5c18a826502910ad627e826f0646004c3a780eb0846091c4678c3106620ffc0798487056a296453b8a790c3a30744a28a72856b091c46b89d911aa229c075874f194e005416a827f0bae464c2dd81211bd206ac309835f01fe224c4bb427f95de2e6c54b8b8f0c3a41c20cfc4fd04de0b84350824711aa24d490c805b00b2029438684d5033e09fc535946314ed09fe3508d3504fe228c5a442a78d4200545368b71151a228c2eb8357169616ec5b685fb1839032e191821b042a017c00980eb049e486402d82150646004c3a780eb049e086c02f82e10d42091c4678c3106620ffc46b8c89194e0c5c6cc86c72432016438680cb09fa09bc2af8769262203cc15a85ed0d723f8400e801b0d323a5c3758e330fde1e6475c875906060bac1e783790fd21c2c153847505122b7c2008ae085d70bac18043038fde0b843ff82d514f629643f38f6085d717b42c58edf21860bac540430195262bac78982eb895a0a2216ac5d128d9093e1918391072e0dfc1278a68856b135438682150646086c02f82e1019613f413787770d42004c075874f262202940799219048e01ac6cc805911aa233c363893518620cc41ff819f04fe0aa65348a5f08020a24143943914cd09fe2af86a11a6a2d2417589e516c1067e0b3946922ae296453c8a7303da3c4a0b3ca8b16ce187460e81cc81970c8c009801509fe29b426b839701962d6c068c5ed0d72378c279854500363a5a065c1510baa4bea02fc0cb08460c8c00986a10e9e0344147805f0206059c5228a6916aa163c02385d704ce3faa0b3c0cb0646004c35080d100be040c21182190e9e03ac0b38a3314ee29e4652924914e5059e081832300261a8410c874f01d6059c5298a55194a175c52791f5180e179c2c588370c2e068433b416789ba0c8c00986a10b1e011c0a6811d1fd6175c2e88b9b2492242a08ec2bb05920b5456c8b0b00ee2ef202fc4230646004c08e84fd00be09fc137411d8e9e108c075801509fe29b45b88b5b0a5a174c27d8feb02ca249415d82d50e2e04740cf8f8c81a30c8c009874f0196108c35080f301a2040c0b382a9146629645348a7705be204c0358d990b4629e436685cf14be04ac53942a98552294c9848a44855313743a786a101d6163c0238267048e233c46b8c3113b20cc41ff82a92612279454b8eb712150aa65aa8a8906ae3adc5a8426785be0b2416a8afb10d62b820b3c0cb01a2040c19180130e9e108c350875701e6059c5298a3504ce01ac6cc8a550d8e2d3451985d70fde168a0b3c32300261d3c075858f008e053408d88c7048e01ac6cc8059119e1b1c3668c3106620ffc00b8a811c222bc208dc2c905aa2a0c56c807518f9040e00a84ff0bc22922068c423064603cc00984d501a213f413786a10206059c08d8a6b26122d22081c74f01d6040c1548a6b252629da154d469148e2d945458e110bae2d9c14ac6c9132632b2068c74f01d6005427f8a6d16e22d6c29683970ba64c2427d8925023a033649780cd10b9032e3b4832301e6004c075870d0e9e1a8406584fd01a23f8480a86b9003a006c5198699072e0a5451a8219051e295452286df14820a8c15288c7194e3fac03383190ba228ec5218a4f084a24ec38542a585764eea151c51d0a461e4a14ac3970ed23f8400e86b90d32006c80a84fd0d420c8c009874f01d61c341488a4505be2794463806b1b32293c02c8a550d8e1b3449d8a3b0e16111415142918d420c8c009874f01d61b7c5208267118e329c0358d9900b20c6452a86c70d9a290c30e8831087a1f1451d8ee902dd099e15d82c905aa28f451d80790872109414485251ea9034619180130d42032c27e826f01a2099c276827f8d421d3c1478a6904fe2d22147d137080509fe2ab86a10e9e03aca3485d528ea3d342b982bb033d099e068832300261a84065805f072e0dfc127ca650487044c11c86de80bf1a8419180130e9e03ac02f8a4714d608645b3924916c208962e892d084331b2420e85a880bf13f413786a10646004c3a780eb0aae089402c806704320aec0358f4d0baa28cc52f805f14f1089627e826f0d4221747c6892f0d92455ca348a7914e64924519421980b2) (ReplayFast.packedGroup 6 0x246c46b8c8911aa31cc49a8d990d8e486402d805900d64c44052821b00be0334084870d0ed238fc2f8819509fa09bc2af829d09aa0a3c152890915122a4ca1d84011ba636dc5a342a589fa09bc084870d0606079c78386191b6e05b40a4943b15c2374c579428f8d42455c147429d80963f82147c6490e1a13545a48a8b0b420ba440b8fa2832b005427f8b4b11be35043208b6d16ea0d9c55541278646086c10a805f019a049c1c8837f017229140bdcb250be2318a093c6a10646004c3a7821b042a017c066810901d61c3409384fd04de0654021817b1bfe05e46cc806b048e231c65386c70d9a233c46b8059062e30c464489d906620ffc147829d0bde145c348868f004a02440ce80f513463554060828915d506762c789af0212078c7d4914302da0c441e88149033a0a1a14ec6a10212010c6ff8179048e23546cc86cd118e09bc009870d002a1b1414e80f51aaa2e3c0a88b60853b04240218dff0296078c037887f12fa184c2dd85cb02720f443ba823906f239cc2e487e90e150a3e191801307ea1eb46418ba116110656350870d148a0b7c201828f1b3201ac46388cf146a1b1c3668a5500b230c451d844506620a241438401062a0994521417b8be21ddc191801301d61d3c09384fd04de1a8408481152132010c6318dff02f236640358247118e1b3446a88cf119a235c49a8c3111d63224198817b032a3d64549828f16a1065649a817909fa09bc3508015029601bc43c887f12ea25f430985bb0bca155c62385390a761c943f78f1f165e2d445828221091a0a720bdc3f522ae2bf49078b4882f30b7c1648afa824f1a8400a84ff169614b416f828f127a3664463887f0d9a01ba066c109024e040c19180130d421d5c075874f019a0294170931124323664035824700b2016c36388d5119e235c49a8cd71862276419883ff02f213f4137855f054a0cd402585ef135e145c348868f004a3ab404080bd03420dbc0b68195014605242128aeb02f62bc219ac6a105c2091c46b89d902f213f4137855f1912029438684d5066a05445cd8a97060620dc5a643358f7a2d92152c4fd04de0c8c0098c8322ae2bbc5cd8a9716ca0a245a681e5095e450a0bcc01509fe2dc45b98a8d06ae2db431a85eb0ce1040e191837b06fe0e6459987750be9033619180130e9e049c350811501d6040c27e826f019a294c0a88a47009617bc28b868f02f228d41b78ca503e6293a0bcc323002613f41378151148e3ab43118109009617bc7f483b114821d3c0bc85cf149e10c48fd8edf14ae28dc3f786ed04fb1d7422e8db882f31d3c14a8a5502f2293c0bdc8371dbd05e60758c83102227542d1886500b20a920a8c5d302f503361918013022a049c081874f0d421d5c0f78043019a17bc2c7914306de2fd47d48e4b0a420aec2578d9900d62d343668af0819b0c8c0098115024e040c8058043170207bc27e826f0d42042406680f50266172c0a88b8f02f62d820a8c32300261d3c35080eb07ea496c08e824725f6235c5b289d91905033627e826f0646004c3a7848701d6052c03a80cd023631f46cc834d0d9a455c57141038d4200545248b7102062d6c2e9827d02c9049e19185f1232a1ae426a869b07961dac71f8623196e1da4084801301d61d3c0bc82e12622054427e826f0abe049c1bf8b2715ba519c7058059150e079421c8291165e36047838619107a1d640b686e309510a46170870d0c9217348ab85a1125e37cc5e2884b12ce262c4da86511f45049e084832307961dac2f891950d361ae40bc815109fa09bc17080130e9e135465b80eb0e1a48646cc806b048e016402d86c711aa233c49a8c3106620ffc0938fdf1b4e059c0f291571525049e19180130e9e03ac0bc82e10be2465434d8247119e30c419883ff1b321b1c90c805900d604241e5876b0d72054426a8fe9196e1da438680f5024e0a4417483031b023c1c30c883d1dc60c9e3ac816d074a1f12181cb910b421f3a174c6490b9a16843e78b6685230c8c009874f01d605e417085f1232a1a6c12388cf18620cc41ff8d990d8e486402c806b02120f2c3b586b902a213f4137855f2622135465b87690e1a10a43698b6715c6168481a82871e0e43ec77141518646004c386801509fe2ca45ad88df06fe05445b685cd085105e619185f1232a1a4435c869b07961dac71f8623196e042400980151492290452384fd06fe09bc0bc8fdf1b4e0a4452781a1146a173430093b282f332dc00a8a4909fa09bc19183cb0ed629041bf85f1232a1ae452380130e9e04247f48769090e03ac07a8127029603348ab8a4f0862360430c883d1dc61d647ed86770a3614743e28ee52069017e191801301d6085410d801501e6017c5648a5d09fa1d3c13781790eae2b4c34e839b0bae0a5456a82e914724c4455d86e3250a29fc30e844506021f2456287ef25350c0621d86e30c3a01e49058f3b1ea90ba602f82150646004c3a7817915a629741cd85d7052a2b5434e8015159213f413780f301d60a9c5628e2723962aec4eb88a710a6411c09581c7159d0a9e00a8ac91c22492453f8ca5159d0a5634e829482f3005402f8ac909fa09bc52e8323002603ac10a81791472157c1808ac5054e29fc02d81b710ba221c4978987016e1ce4040853f010a2b1c54e810f1bee2b3c30085d124850a9e02f8301158a)) (q (ReplayFast.packedGroup 6 0x1a7407584fd05761c342f180a3055a0abc38285e509721fbc420878b0dc627547d382848bcb1d3c075821507fe10ec6d78b3501f22ada2f1c2bb0e1a026c38584730aea10ec6b0457594aa0b3c5854477971e294c2ad81c5059e049458488a901361c144f88ab5193a2e721aac2bb01a601ac0e684fd04de017c191801301e608cc0ac874f09a203ac10a870d16ca13542bc8a470bae0e6c16d9285052a2b8c5458b6706271b8c21d807902cd056619190d902b229dc5358a5b0d7a27fc6a6840b14e606841bd857506ae204431389d718e650520acd0d9008a1d3c075823109fa0854386832302b205dc35e89ff0b1e43f46a685170816148c28f81a103f6172c2e085bf06f60f4c85990ef1c021a6418b83ff0e160de40b78477029105de3a780eb16ca2aa45a4869d0bae0e6c8e581ad1795056686c80450e9e1344075821506261af44ff81771a9a145c1bd81a103d2172c09287bb1c023dfc454815913b22a5c1ab8a9286271d3c268821516ca2aa434e85d707360a545b3924916c215d40d785b684670c8c00980eb046201ac0e684fd04de0aec35d86c30ed229ac34c826d0af2291c1e48fc90abe0b3c12c8b6115fa08cc2e881c50e0a0e040928b6911521ffc3128d2884db08c435d87690d321ddc15d804521b2102c12a8aa906f60edc1e4821d164e2d2407c82cd035a2bf443587050aa6164c5b4890b100218942e890ca80bf0c8c066805e839b005456484ff16b608c402684d70455034e10a82bb06461374264869f00be064c27e826f0aae09b400980f309aa1d3c06981cd0ad6518c49789650e2a278c1cd839514d10736069874f01d61a7c26484dd042a1c341aa8a3314ee0c4c2e994631c3e24bc02c805b12ce259452c85fb0d8e41c40e643558e9e03ac2ab869f0992137410a870d0baa130c2d694750ae624bc28c851d0b42259438a835507362bbc838857e86ab13244f182b5015e294a069c5570992017c86c83550bc629a453b881301a5178e3a780eb0d3e132410a84c3125e259438a848f0bbf0e4c1cd8b54891f278c2d48b5486ab1d3c2ab84c900be08c434f821500d60c8c24783550ba6518c4978df312ca275438a89e322ba1e041bd8a650eb616e60898f6c891f132402f90d90e9e03ac2ab869f042a01ac2ea84c30b5a24bc6f9859312ca262c38a848f07362ad40b0862710e21972247c4c913c60ad4438816084db0aec34f84c900be064c27e826f09ba085419186bb002613543b480eb0e9e09b412993fd0e9e03ac2ab869f0992137410a870d0baa130c2d69475126a168423a848f06f60e4c75f882f16ad123e261892f18621d3c07584c9042a0ad419880af091e2912129c7690d7608c434f84c909ba1c341298fc9043a16842d68a3314e6173429f927f1c3e29e449780590dc63dbc4b345ad8baa2482136c2310d761da434c85570d3e132415d804521b2102c12a837b076e0f2410e826d0b460b342d48a6127ca024c382859319f229ec53981a1100217345ef45a98d3e13242ea8921056a388c2c981ad1561168e53493d90baa2eec261419389920854191801514da13fc06f852d10da2824493874f0baa136c07984e5125e37cc618896710ba229402c815703260e6c5b841578bf6037c10a8015066204941ff8157034205c4546457f94a61a0c54b4579948e0b8c5a4456b96aa0b8c529454b8576291c59382cf213a45e457e42338462013400d8019148e2c9c16782db075e2bf457182330d263db223ac6c90e9a258a1e6c04904620c8c00a83831652041c1e6839516950f361e382590d1e3db2134c0151592082635d8231079a40f20c9c2310d760c8c00a837b07260e0412c8b4b1652006c8d0412780b606fc6f8406b80d60c8c066c4d1002502c600a84ff16b6160c3c9406b864608ec00980eb0436082402f80cd02121c3400a86a10e9e049c98880a505c201ac1bd839101720dfc5708b4b0ed20a7459284fd169208e41ba8f4504de155c705831f28ce2a241f48475085e0164058406b8476049c17080a50646004c075874f0d424c4410d820900be0334084870d048e01ac2928ca71b32235446788d704d2016418b86c7126a335c6188c8913b213f4198826f07fe157c2a5901724ea15ac2f7804b135e30bc348868f004a02046c881a10266450c07a83d102da0de40c980a308ea05222b5c5791691152e1ff8aef16aa50ec2008b448a8f1abc95c45458bb6302a29fc74b24b5149601592188a2318ac61242998d420a62287c03b28d11436264878889c3155427045098bae4f12283c03b126514160e28f5689f72014744420f841e485a279c56d1f0513b62fb8ee2899b014c44544c3898a1ce225fc03b11b9075635381d489531ffc3e844998ace4ce224ac5d326c512362b084be88cf13148ab445d842a16a2220c39d18e910b61d088a288531a942d1404f8bae013a20bc5d51b91100e0d98c1a87eb173c74243578d3a0d5a1f7c55d0e5d0ef634f947a86df1314a31415b85ee056a1b5c039271d0d9e1cc939486c71aac641436182223b221a6c5cf22d10d0e2b39336866b17449a140bb839202ea190c04306410c5600a8b70812f11bc04b43038d664942174c5f71e490a962c88be884d3005427f8b7109ae2d2c134828f9e7a2d6a035c2150646004c3a780eb024e0b843508247119e30c419883ff11a6) (ReplayFast.packedGroup 6 0x13547e4869909a21d3c5b0834f033e07142e88a8b0f7610e403c85ff02ce1b8c5b340a1864602842ab80cd029229dc5348395102605564f1801282930334050855709ba14b427f832301be177c10a84c90d3e004c07984d50e9e130c2ea82b50b5a24bca3a81a10a321474618896702920cc40aa83ff02e22a5c54485811469052634f85ad21b216a424785930f5a2d42066c0a10aae14b427f80d30e1a0c8c0668a77042a132434f874700261d5c07590170ba624bc5e28935110a259c4da84750bf6477453c8a7b0876207c82d40cd8142155c26e852d09fe034c386832301be0854264869f019a004c07984d50e9e130c2ea85ad0ae624d42d0851d08ea19240a4839b14a6067c13f41498d3e132410a8557098624d423a8bc5136a37cc4ea88a501be17543a7892f12ce30c4a3a85730a5a13fc0698015056a0cbc0aa81210c2609fc4bb878723ba25ac1af8762819b08c419180cd06f60e6c1c0840b16661a3c2dc40cd860e0114050869f0992085406f855709ba14b427f8323019a436400980f309aa1d3c26185d5056a16b449794750342146428e859312ce30dc0aa8a92819b1a7c26484f30bb606840d784e919f237cc04889d5156a0d5c00940a181422d7c5358b6501d60e6c2eb80cd169205dc409929b21b2291a066c0a10a5a2d7c3a7821509a229ac5b285d707360a545b384d5064603cc34e80eb09fe034c38680cd148e067c9888a8b06262b8a066c32301e60c1c0ac40a18462034c191804d0d7a098c2f380a114e629dc2ad85bf0e8e1a7400986990dd60bbc1bd8395208a29a2050c2630bce033411385df0292098c2f380df0b960c645a88b8f0142293a18cc0df06aa1a745298b5505d62e1a113c52d04c6179c06680df0b961af427f80d30646102c00980f306f60f4c86c81591ce60bf437583190ab6089a18ccb51171e472457542278f5a38cc4dd89b5114e31c4092835710e1033613185e70632052419182310d7a0134822837b01be098c2f385cb01a6033434e8b8f044e294a066c32301a6013435e80df046241141bd80cd042a14b413185e70b9613fc1aa8b8f149e1d1c0cf801301e61d5c14a931115262e44575861d087a3c9c258905a86ab037c29682630b961af402684ff0462034c1aa8227838a3c644278227017a2044040808521ae2ad21aac32314a6145c2df874700261a6437582ee863314b427f8323060e004c079815885df20446af9274855b00545ae429f8aae157c52342099516440c55441d1808a33820e5c01503a1066e00a8a6e830f0c5427e8b7c8293156c2af8a4e826b1c2417740d385761c34191821501a6066c27e826f029201241048d310212004c3ab84d501d61d3c09a81410af22d948b183c70a963fa434e8b610b420e0c2e586d3139e0d5a0a0c4d1021234c4024870d0d3e155c0a094630ba624bc6f9885d12ce25944ea80590bf61b1c38a87810f1614ac3ad837b0b4217ac09c86670b91050634f84d1057608240248231022a15ac52983c703fa0b3c16d82590b9a14fc5848aef0d1a13a45cd82b1125e1b8c21d935b228104d6191801309a203ac0848d310576082410a924f026a2d9457e869d059a0b0c5a48ae3201607bc82b8bf100ee2d846a585cb01ea14fc28c851b08720ab45b34135814a01241188109004a020419180130e9e134407584fd04de045410a806b002a1a7c2ab82af28c6174c497892d1be624d42b9885d12ce259461f88eb179e262c4ea847500b217ec36387150e221e0429589e322ba030c1bd839518d203d40a5806f10ea21fc43e887b1186224c455896b12fa23d445f822301fa1d8c30982e50c4a50540e5845f030e0a7c09a83e102810abe084924f0026134415d820916120b341618b5515de402c1e381ef20ae058403b8cab1a96172c29f80f50a32146c5cd8439055b31048a0828507da49820a4c19b09fa09bc0698215057601ac191821b0212004c07584d10e9e08cc569826914720b3c16d82e3157a2aec5628237055a2b1c2f7804b135e30bc7f4916f0d1a0dec1d882b115822b0c0a483191ed61d0c02c8eab14fd0ab634e84d101d6085403594630ba624d470f847500b22ef456a42698d3a134408480431bfe2af416682c3158a2aec8058069159e2b542e7853e8467042415d85f11c7e08cc51c82cf05c62af456282370796465c7f4868d0032359c8468647244e36041a58c96846704240218cb71bfe4f74562419b81a6085415d806b002a2b2413484ff039a01245b8852d09921a7c3a383cd10da282449385d309b61394084892f1be62f444b289d50a9a12e2069c2bb00d60c8c06981cd09fa09bc02f8231002603cc1198159033628cc53b8a6b0abe0b3c02686bd13fe145c530825914e6172c2e085bf06f60d5c012869913ae026c3828c7327921df20cdc2bb01a601ac0e684fd04de017c191801301e608cc0ac87570e9e13440758231042a0d5402686bd13fe145c12c82550b9617042de85bf06f60874012869908ee1a7414a85e3208e04840d082ad07a6066c05182af06f20c5c19784cf120224140578e4d13b229143e98a4e83370d6434e84d109fa1c340b9809b01fe1c2c2ba889d0f9611f437189cb06f2066c3b1831f07ee292c1f39476855b08c415d825906f6427415645e38d3a22944548e4d13b212e638a822c855b0854268874f052a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b1c14e805e80a302840358015159213f456580d30e1a0c8c56980511472157c02f8159158e1aa40098757042a13443a785d306de073c0a480e50ae62f145628ad514fe2aec4da86e3169a47749df415980be02840358015159213f456580511472157c56980d3064617bc02580130eae04244d7821501d613443a78c2f0d3a4c44348868f1576009475680810c46055c5628813072a4bfc73f8db314fe2b3c36481e700f2162c68e863715aa35dc54e8ad7088a06c422a898c82af1a7419180130e9e134410a8109002a2b2427e8acb1fd20dec1d88ac102ae11746d983ff0fde201482d8ad482af1a7436386c915aa10ec3e387c90f4a1f7441b8ad7159e1d742544051814201ac5698015159213f456580d30646017c02180510aae1aa40098109042a086c268874f0ba60dbc0a48573178a37fc56a8abb136a2af403486f1158a204c3924051814201ac569805f0086005456484fd1596034c3868323158e17bc2c780130eae04244d7851717ea085410d874f0d361a4434785230a4237fc0128ead157a020404886230de203545628813072a01442ad8acf03e2355433b893b182e03d44218311088a067481a924b0f8d01463a784d101d6029400a92f700a226ec4da854310c223fc26c9273124a21dc03740d58212004c02180151592402c7f48acf06f6030e2ad82ee80bf017c050c0a10092030c06a818704de042471f854d17a1035606180d50396028402a82ad002a24e4409839502ae05642b889e3129d056600a942482af030c0508049047e09ba06ac0c301420154156869f099201241188323002a09bc1e3904509fa1aec3478b71094e1d1c594838301aa29242b88a0913c620448b18b6c81ab13f4024801503de0c1c04a8cf301aa2db42a985d9102240ba061c0a10a5a063c05080490462034c191821502ae13742ab84c90292030c009875709aa0424075874f004a02040ac816702ee0e54113417781a6028410a81570aae13240a480c30646004c3ab84dd09aa03ac3a7823100920424012808102b2059c1bd869f0a5a13fc5aa8b57148a405c19983831c164c443638b2515122b843ba911b06ea111430e831f07d61f1a0b3c55702ce05dc113c69f0992155c26e852d09fe1c345298b9b1c164c44a338a9715de0164222861d0dc61f1c82d852b0fde16841ae9035103a06c43d781451569059e0848b5513c61eb43fc8b510c0a2d620acc0a102120c8c00980c302ae085402480d31bfe05641bd8321044e0e540b342278aae2d5457d8b51202e1bc44088193978a26d471941598aae05640b381779026278a0b3c049021237fc86c869f099214b427f8b09156a1bc413a8aef018a2e3c2e681b50f5a35e20acc049021237fc26485570a5a13fc5aa8afb13c609d43d68ae116a203162c981f100ee0bf460b40c382ae1a7c26484dd042a14b427f80a1009208c43868323078e004c26a810922c603ac3a780251fd2172c93f892f12ca21744b386c700b217ec29585a1018a030c86c8cab1a1e03d410e843918820a1487d926081cb03946dd4157842a14b427f80a10092045411880d30e1a0c8c06f80130eae34c4084874f16ca2d2426a839502ae154c2ad829f08ae2d846ff85eb1aaa07c407a86191f5219bc12585c30c6e3b520abc8130d3a134429684ff0e1a36cc97b86c70d922b8c5b38157148e4bfc545861d00f211143e4852b0b4220743328b69045a334c8ec41578a5a13fc6ff807715fa1bc41778b610b26403a06fc215009208c4191842b078e41145b2869b0d1e04245af91630e8e129c3ab8fe901d613445b08b270b96156c408853f070636cc97b8b6719460bbc3638ae30bf61bb421d87c9103e2da2066ca5307062902050c06b06460054050826f141221b40cd84fd042a03ac268874f124e073407984db0d3e17542728193125e37cc49a8c3110ba259c45287b700b22b940ab82fb0726072a050c0d30e1a0c8c29684ff01421aec06680df14d208543b4801301e61b0c26a80eb09a21d3c53585570d3e052453c81591466475ca33931114b2016452f861d088a1b8c29585a10bd220bc8fd8ebf1cce37ec52d837b14ca29ec40088c082b308c435d87690d321bac534852d09fe1c3402290d902b229cc2f4816682b3205c2e689991af1037e06680a10d7614b427f823101a61c3419180df02b213742ab821509921a7c3b4801309aa1a643a784c30b5a1bac4978bc5186226d471987ef02ee16842f491fb1d7e399c1bd85a3056a124c19841778026130c6f988a50baa1aec86c840b06f60edc2d493d90241059e2c9882f0c2e19b42e286371bfe1c2a0acc0df019a028429684ff01a60c8c10a8769002603cc361874f16920e4c0ac8a47053e0bac0e18b610bd247ec5548085017a22244478d2b191233648ec93e282b30e4c36183230026037c35d80d321b2102c55483b7035a2c9c07c91c1114234ac6188919066249cc64083ff15163adc5b040cd81421aec29684ff04620c8c1e4840b208a01340668a6b14660854264869f00261354075874f04a64c4417d8a5e819b0c8c05086bb0792102c1189045009a14b427f80d30e1a033410a869f0ed2004c26a8fc90e9e16842d641498d3e1b243a6847512ca24d44d990c709c5033606f8323079208c435d904500364684026840b0a5a13fc5238b270ed22d7c10a838101e6) (ReplayFast.packedGroup 6 0x3ea47f18081023612bc5a68219160a2cbc55886f10555086634e88110ab6030c9d892f70de227e206ac2670d3a1d1c19181fd043613f4137812b00a200140038009004e1c3408480130eae37fc1348abd0de20354562839504ee030c55d8acf00ee164c0f883211aaa42bc06783d101ea00843ba8eeb0c323c7c38588430d321b8c22282190d89035610d801304d21a7480580d5159e172c408855b0a7e4bdc56a80691575099e09581fd15a6042413381030171099e27e826f00a2009c095810903fa08a42c785ef09ea1a440128091156a1a3c7568623010237fc58486f115a60b245fa85210a460c8c3ab89af00662e1c350821b0e1a0aac5998caf16aa09dc57782af121607c46aa893b1e1603d41338842855f156c3d681b50fc22e82155c22108b24e82153cf0b01ae03d4421831104cf111410cc287033a1f1c0b683f704d504ae27e81fd00a2009c191821b04de09d49ed87470d3a09fc2c7812b14ba004c10c83d714d2099c13b8a5f27ca01dc43586f1018629cc2f38f2b215e13bc348868f14b61484044845127420884532811306ee3bbc1ba848307ca0fa41434219864603cc009858f0d3a1d1c0288007004e053453082c90de2030c53992490bce29e479b821924d62962095c05109fa09bc19193db0b1e1a743a38005000e0024013802f002603cc2eb829515aa0a9c56291c92396204c55d89d5139e21ac4db8c31157a49cc71a8a7f0ab604ac567427f88460e6c52e427594ee00bc56940f1836a03c20fec1fd00a2009c27f80951ada094e125803109fe14b426682ac8497005453641fd849613f40288005000e002401383230462094c13781fd0e8e1a74132827f0aae042486c80130eae37fc2e9827506f60e541c1840b06422a9c57d8b250d1e2d443788c2d06ea204406d853f192a0c7c1f583e515122d5c3638d8a84eb092c12981fd0646014401384fd04ca09fc00985d3021237fc3ab826f0aae1a743a38005000e002414a8275102609dc3c58ca313aa273c2fd89b71c9a30c45d186c724e60cc45858ad915060ffc200807705fa078c0b682850f8e0fe457c427580a2001c0fe824b04a60c8c013826504fe004c2e980090e8e0a545ab82ab0fde1eb413a8b50855713f41378051004e094c0fe832304ca092c13f81091bfe2bec37880070026174c0048747052a2d5c3ab85570d3a0014386878b194632544e785fb0d8e1b346188ae10662031403b82fd07fe0a143e3905b108e09aa13fc69d0e8e13f41378051004e2d245af8109072a37fc57e86f1059a09dc57180c501862d82132c30703de0f1c5f88d0f21b203d410e80751c9610e428c851b096605b487d828483fb13f413782530462092c11d8051000a001c004802706462d9408490d9170e1a7c2ab87571bfe009455a874f055e2c2404086f103fa2d540a48451173609fc6d98e3525ee099436389b115de0dec1be88eb00ee0bf42058b3305361a3c616837504ba0c7c1f2828484ff1fbc3d68b8f04eb164c0f890b484cb114471a92f7136e2bbc48d80c5093e06d45c741fd8eae1a7c5c38109022a07f418381ef078e32ac2e68d0f01ea14fc10e80751c962e6c21c92610a32146c8a087c707e205b2129c24b09fa0144002800700120c8c129826f14ee29ac3a3869d0aae436400980f314b6174c13a8a69072a204c3c589d5139e26dc7268c3117461b1c366833114c2297c1ff840105e201dc142826514cd09d63a3816714b2036c539924914f218343648805083a279a129c24b09fa014400280070012009c191803104de2d7c86c84d501e62aa45b2874f0d3a0e6c2eb829516ce094c5a488132392472c0d6893115c627544eb85fb00ee1b8c4db88a70a56047c2a980f71c6a37fc57e4253a492059c5b08ca51515092e6988323002603cc27e826f0b1e014400280070012009c35e82310816098c4ff90fd06f6172c2e085bf0a46147c6ff86990dd6094c53b8a7314c21d3c34e855b05de092c1668a6884a713f411886bd0646004c13185bf0d321bac02880270b8237fc87e85210a3e148c2e5840b06f627fc86c80f304de163c002800700121d3c12583d304a61a7413a8b51160a0d1455842758d3a1d3c0288005000e002401383231022156c1ab8ca505de27544e782bb136e30c412a86e906621b9c10e83ff062e0a140b78fd106f1094e27e826f171e2c244388ab516aa156c3d683528497102c1bd82310eae0c1c0b38cdd04aa068425884ab043a416c125869d052a2e446528a98849713f41378b8f152e2e6c2ad880b1bb108fe5698395158908a6569803316c9089e0148a46839f4e945b241978bce011c2cc8c8682cf0114183807503d2337467c851921090566300833503764a520a4c6c9082504d60b780d385561f1a050c0471a0101ae114809f0269017e21d88310f890146069806b0e1a0c8c00a80a1159213f4565805102b213742ab801309aa017c10a821b01d613443a78e3f0d3e052456a8167158a065c51c80e528ce4c4453f80591576187422286e30a5650ec2d086650c6e12920cbc4d10212005456480431bfe2af43788177030f2b3c4178f1f1eb105de34f85570b9a205c0c9927e82cf01ac2ab814915aa1a7c00a8ac9196e0f2c4188a3901ca519c9888a7f00b22aec30e844503ca1b8c25b87c502da065c1d2415980a201ac00a80a11592)) (q (ReplayFast.packedGroup 6 0x27a2175c1ef20250b9e02483b500ca095c17f821c855714745de42a785760b4c5de8ae284cf20d401584fd04de423c2bd82bb05ee2b8c1238afd00ba099a150c2d1058a4fa214fcad7157a2b0454e87470d461bcc13e4299958e2bf45938ae315522da435282bd0de60aaa14bc37d072a2cca13fd33b16a909de568837f166109b62ed81c510be49fa133c8d5010e4a1a12eca3b081a2912129ca55083628ea125cabb28f229fa119c8a11862229446982d11b12080a113c02f05a64ab20e6c2d700ba37c20c3c591216d035602e841b252d03361d784e68163108c13f8ad280a341e471a4005800a033402880b109ae13fc29680d1044e037a058c005019a014406a80b1006604aa058d09909a602c206ac0d50646333c06640d5800a0144125802f02560144129800589fa033402880271fc203540c789370646033427e80d5031e086c71f86230be20424137801300a2001c004802718c632dc6ff80050066155c1198ac1158a2af434f837d089609dc0a48abb15aa01dc371818700a200cc00380090aae1a7c0a48ad504ee2aec37885cd102e324471a8a7f137626c4222893511d60a1c72b825d0a760a6a002c051004e13f406a81091bfe033465b85f10646318c0c7821b04de3f840098005000e00245938b49158e2bf43a7837f05be1a843788221089609dc6d18ae3119e233403b8c3112ca23ac19886c7140a0a5a06ac051004e03347f0936f09fa014401380cd1fc20c8c9ed82310ed21aec34c8013000a1c34205837b079203540188a690d3e09dc52f8077039a29cc2c98d371b6a007c6db870a839b01441918005019a009c27e8fe104de4f6c06a80310d76102c1e48a6906f6004c34f827714be436452d83b714ca11342ab80f3000e00242e689990c4e205c29f865d192229e44c5898514b237cc61f84451cae482c29d89d281ab13f435d840b07920edc1bd90d904621da434c86eb04de004c5358aa9164e2d2413681ad01f2113406a8b610bd2164c0ab87ef101a20045b38f1716d1055e24f891b123a26dc45d940d1c6503562e888172575033606680d500a2037c016802b0399037e00a8a48819b0354028802706461d5c1338109019a4e4406f802b15a62b1c2f7815706f60e547f48ac482af13f413780510646004c9c8802b158e009c2f785170d1e3ab431181090d22009404089af0d3a1d3c2af800302ae2b3c49d91fb15ae2a7405186ed0ff209f45608b19158a06c47c041578c461a7419180130e9e0144015800700060024013881106ae27544eb884f1c9a31cc05d86cd282a2b1455d80b302ad037e06a805109fa09bc1918013019a4e4410d826702121d5c013870d1472294c52386a107321d242f789af0a2e1a4434780251d5a188c06f8a4f0b1624ec8fd84ef14ae28dc05185230a421bb43fc827d14822c6452282df04ee0bac51d8a3503ce35dc42184450f8e50ec3d740df8e920e643508051000a001c00485cf1022156c1b1853f194a0a644ea8a55146a28ec4db844500f21b8c5d0828705120a8451e40cd84ce13f413783230eae035402880271a62073c066802d053e0e541c18b490a96037a14fc4fd1a6209bc028802d0646004c3a4869d053e135400280070012009c1538b610bd6458c2bc8b49102609dc0a48db315c62d9c363861705ce2a2c0f3844500f23cb40b6905b0f8e2c9c40e88c106ca1eba173c1bd081e27a2153c70d0c92173c4088357194a168465189d5151617ec72686c70d9a14ac03c8ae2819b014406a82671a62073c0848323054e0dec1ca80cd148a1dd427342a78646004c27e8d3104de291c2e987490d3a0a7c26a8051000a001c004829514aa0a9c5279163148a204c13b878b147627544e786e3136e30c471a833124e628f41ff8401146a0b9c69d8a42854f291c2e9870d0c9220441ab8ca50b42328c4ea8a350bf6393436386cd0a5601e451d426786461d5c06a8051000a001c001800902f2099c13f828f0052149452e428fa76a28e2133c05109fa09bc1ef82190d3a0c8c009874f01e600140038009004e08c44ff86bd04c607f42e585c10b7e20442ad853f004a1a643758c950d9a099c01492e914f2297c52c861d088a01e40b7817120b606240ff826989624112133c0511022156c3a7869d0012001c3758c950d9a1b1c0028a3314aa28ec1cd8931018632942fd82bb146a111403c83dc844f00b41564107a08a041c34784e68433089c53541fd94e600a4527417994ee00a452940d581aa00540fe8051025600bc01984d709fe0a3c125407380e611140b6412b802a2b2206ac4fd03fa01440028009004e1c34191812b022a09bc10d82670e8e1a7406a80330732042400987571bfe08640bc82690d8a2bf437880c316c2115c1e88eeb0e1639ca134c4fd04de03540288027025600cc0848dff0012001419181fd0436099c3a3839900261d5c10c81790d3a1c342c785ef135e2fd427a85230a421a4434780250b920244311826905e207c46aa893b054d0bc61cc869d09fa2d443238ab1102609dc57582eb15260bc45c884110d921172178c44507a90bae1cc8dfd260109a60bc83991022156c1b180c313ae1bc46398afb154206d4a0a4219821237fc34e900b02362d8457e814b8ab60b2437882ee8237402c0f781091bfe1a742c785ef17ea058c2858d4b195e35a429185210296) (ReplayFast.packedGroup 6 0x2d22098cff116562a4a086c32302ce1654009800504761adc02281fb1e5634fc26a8b490d462232060c00302ce0c8c00980eb14ee2d545c7821509a23fc47f78591107e05e45298a970af606dc9428aef0b4e485a001c131000602ae1c9839514ed000e19180130e9e0304098848709fa09bc086864902ce1d5c0cc8815000628cc0e4855d1f0e297435b823106b629ec8a9898918e20d343c282b90d461d6c5328a6b240648ac04080aa80070c8c00981c7000604d445491550b3e411a09ac4fd04de44840bf816b084e28e2001c4fd04de0c8c00980eb102a13440e382690a8a1d3c30a821501e61adc118835b0312009c00180290432145c51a8a5514ae16345fd85bf0dba187429192030d3228f43758453037619e41898a3b05fe111409a82848377189440a834d224227344828bcf06624e343eb4189838e13f41378323002603ac40a8615090e19240798e011efe1eec19983ff080201642fd816f02e207fc0a281891676013486b41998646004c3a784d1042a03040988487021a192407980eb14ee05e40e38e011efe08943dd83ff0802016454b85fb02de05c49a38b44818304c424384fd0646004c137810d0c92059c07581fb0162086c10a83d709a21d3c13a88150c2a030452e8a5902fe1a9403a890527620cc41018a7907fe297c36e81ba81830c8c009874f09fa09bc26880eb102a185410a821b0b2a03cc0e3826904e2009c00193db005e166c35a8a7f15aa148c28f852109ea1dfc7f190df0b8216fc56b8a9d02d22af404486f303321a5401280c104ee19e41898ce915750c4e20682bf181909de27e826f0c4a20541918215002603ac890827d120a2b049cd832e84e3071c19180130e9e134427e8215043603ac13790471c023dfc45483ff081a01640bf8271157509d619180130e9e13440b3864903f6085410d80b1026204340758a7704ea2b4c13b8597038e01d41198e0115de0ffc138c6e103770c14144413189fa0c8c009826f021a059c3ab80eb02620854268874f037602c410d831304e229a452e8a330d4a192c015855d2762387c7a68a7900b2017415d8bbd14bd09c61388029051d09c626884fd04de0894138816b068e09b43258ac6868f05ac51c8631148d09c626e8271084e1a94325427194721a9413841bb8646004c3a7813102ce03ac0dd831986320e6c1c18a69019a299218cc32314ee2d541c080cd166506ee27e823106b61adc00984d104de04340798757062606ec5348a3314f603342ae87fb14ca4ba415c8a5913aa0d146f98a6b07be0dba0ddc01309fa09bc3ab84d1062608c41ad86b7021a03cc18c80290062291452b82190ff648041a28a55146a06ec134431989fa08c41ad801309a209bc1128333068e291418c8b58868f13f4118835b0d6e09bc0098345019a0d1c09281c514ae291c3fd9138868f22944548df313b20dbc3e640cd822603321a2c3090b1a0134278904304aa147c290821d06e212c47934333946a2a6c18cc55d038a1fec4cd4313821a29dc0bc8b5514a608940e28a970f7617fc5cd86dd20c904c61918013021a19240b380eb0e9e07ec05880a6821b173c2e88a76814f134427e826f021a2cac5348ac516aa00bc352864f0262029c3ef4131805e2cac2ca86b5008e13c42918fe3154e06bc415410d89a209dc18c810d005e1a949d88312821b134400a8a5d158a043453f81bb026214c4742431989a20c0435293b1062608944a88a88862729a48738a78860329741128a7e84ef29dc13a8225152d07ee2ca80f30eae13f435b8231008a4364185840b04aa0d6c10e86470dc2403469b8ceb2502007c25888450d2607ec2e480d30bf1059e19180f30eae13f41378013000a29d45ca85d702ce09dc5c6830114a200a421681c315a2411c4ff88a516c637cc1b74301800a0c8c5c680130bae0e6c3a7821501d6118c18089ff0bce011c5688f37005e2acc0d68e0107fe103c75b8a948603175c26a8b6300620bf6351892084ef0c8c07984fd04de001453a81670026175c1cd874f09a203ac0e388150a8a18545b18a9504d22e5c13b8a5101a62b441a3817f115109de27e800504de0c8c00980eb09a2175c0e3881504d22e5c3a78615152a0e6c10a80290aba51547008c7715da0ffc200862724162d0c0a28ab281a7013411882630b82009435e90d921fa01d4927851f0a4205a40608255043a111414280d3241509a62ff87a882cf0c8c00985d7073600143a784d1042a03ac5a98167171a09a44ff8ad1005e1a9413b8a51250a313c54a88c703da016480e4277800a27fc56885e70b1607d4023814d1a9639a47858b0715da1fbc15e842884d313f4002826f06462e3400985d707361d3c268821501d613545b180310d4651d41b785ad00b224bc6f984630a3209cc4528a5115da40448388a9482cf0c8c00985d7073600143a784d101d6059c10d8ad1005e1a94112864f27622a545cb83011c222bb452881c5044d059e19180130bae0e6c27e800504de1d3c268821501d608c40b38a51005215740e28f7f044a140c1fa805900ba2a545b18b9715da3c4c35e804d0dc609a45a641678646004c00284d121b2059c5598a95035e180402780f701f22cc4066c775019908fe0028276817302e411f410786f600141918b95072a0e641c18b5315a22cc41188049020d0bc60e4880f0822))) (q (q (ReplayFast.packedGroup 6 0x13f4191821500261d24075826f09a205ac9d8813516922b145ab836f0aaa151c36e892f06a217ec618881b175e1f2209ac3230026134407584fd04de05ac9d885cf042a086c3a4813506de15544978df313c630c44b2827312ce1fbc19886c70bf60ffc3e4813f05da2bc209aca47158e2d9c2ae86dd106a099c5a6851d15160a9c9c14131816213f477d84d50646004c075826f20c608c45a48a4506b6085426885d30d4615644f18e1f16b20d443f8805916a23bfc5ab40b19df6135419180130e92042408a80eb000a010c0588215026204d40adc33f275104d600a876716a2131c2e986a311a104c62ca84fd1df609bc2e784d102d64ec40988b49158a2d5c2aa89e325f61b747ee41318b2a07bc18684791f9d02c627e8efb09aa09bc0099063046201dc5a4835b16a215541a8405580de000c0028b530162294402a802b005a2b446988b6280ab13f4002826f064602c4528801309a208543a48003022a03ac02a8b8d056e10c410d8ad117321a9408680c116c6174c2ac89e31c3e4bec3f8805905762ef45cb40c183e6042402589af0b163de42858f0b17ea10e403c84af1ea1015627e800504de0c8c0588a510026134410a8749000604243ab80eb0aba173c0608b63009617bc4d78055185e3fa410d8ad10d361a4434793b1004a3ab45cb80810c4603ec54a843d021a1b8c03c905b095e0a22086c3230026001426880eb15da11fc05540fb837e3f0a060c5cf0aba1344351836f13c6387c9d8892f0fde016c5cb8965152a1b1c5a640b18646004c00284d10e92000c3ab80eb00862e040f7900b04ca2c1c5c6821b15a21a949d88b9700d22bb415e80ab00662d8c2f789af02c6142c2c784ef1f5210f42908fbe815708541398eec80df13f4001810904de0c8c0098005172a2d5410a84d120c62b4c0378a5300563bec5b286a7015615645c78fef0bd616440f9883f01ea2a5c2bd81331c16056c24040ab89fa09bc1918003000a2e5477d8b6520c62b4c0378a530056086c00984d1042a15742e68fb725f624bc169857f05da2bba037c00506462e54001906300261344075859503de3bc47f890e7165640340488b8f1736142c54b8aef125217fc114820e800702c405580b10006059c1918757018203ec0378a73146604c4191801309fa134410a874901e603ac137810d0436297435282dd18320db497f88c7119e1b1c52c805900ba30c430c8a5f06620ffc208840102de0a1c53c8f3914cd043611889ff06b629ac53d855900f901be086806f00520a3c018813480df16440bc86b513fe179c7958f9f0036147c49d806f0386248a037c3230026134410a85d70e9203ac00a8e0121de14247bf840d08221004207861312ee25ec47b887b063601bc2168ad70eba4d7a0bcc2150b220c8c00985d70e9213540bc81c305fa291a0bcc4d50646004c26882150b22175c3a480eb09fa09bc8238e010a123dfc452840d082217ec02c8df30a563bfc1b786e113f5043619180130bae1d2424380f301d6293c0fe821509a2070c94285091c023dfc54985fb07fe100402c817102de4d1c5a040fb8646004c06087490162000c0b384fd04de03ec5398215262a1354535833f00ee4f541b7886f14b103ee0b385950646004c0608749016203ac2eb821501f64c5426a833f00ee05ac9ed84d50b5a2a2c36988a1193d01de2ca86b7046201141858255043a1b8403b866b201903ee191801302ce000c05880c10e92134410a80a501d607ec567802f0d4a03ec0d0900d15d60b4413988cf07c503ee352802f09a208542eb874901d600542848e011efe47cc208840f00de184c43f897c818302c40018167064603cc3ab801301d613f41378a77171e0854268874f0b2203040bc8a530386515457786e1021a1ad44ff85e71e5603ec10d8ad31f3e006c00e8b0905ba148c28f893b010e067c5ce8a9708a63b5c55a8c6d0d2617240c483ff08221004143816f131a2e6c5a283f90f7d06261988c332151043626a8b650ab21272060c32300261d3c10a8003171e29dc058816701d64c5426a8b65067e00c42ea8a970372103c70040b18646030418c80b08183000c0b38323002603ac0608749021a29a4539821509a23fc47f78591107e28cc52c857b03f2297c20c833112022194098c02b07be29744ff8a6a821b03040018167021a04c4014828f006207f409ac9ff043104c6191801301e613f41378131031206645628135148906662c883230026134410a85d70e9203ac7f7883f0af606640d090311e1617ec2dd89db120607e4129833083330c8c00984d1042a175c3a480eb1c023dfc4aa81f91469062627e826f159e293c09ac6a5016a04ba098c2150646004c3a480eb026a06840988b510b2227fc26a8b490d4616b2098c3090262164441f934f030d04c627e80cd04620d6c00984d10bae09bc5278b93165e4a143ae81310d46494c1b74135842a0c8c00985d70e9203ac27e826f208e380445289551be60dbc0988b5113fe2d22098c2310d6e04c47f789ff151504c6549834516c10436060800302ce043409893db005e4c5456741318646004c26882150b2a175c3a480eb026a06840988b51158a4c5435284d50b5a2d22098cff121ce3f3c0988b9100b218344ed413589fa0c8c13782150026175c3a480eb1c02411c4aa88a51be60dbc0988b51262a) (ReplayFast.packedGroup 6 0x49bc3ca846480130c8c001876909fa1aec1188007116601bc361801301d609bc0048a69169229142ac80a916a217a439d8d5b064a2b82054c4fd0646000c3b486bb0462001c459806f04de004c07582150d8600240b18a4509a229a45a485d5250a2a242ac874f01e619240e28e010f763dfc19283ff0bf60164570816f02e21b8417f81ff21f20a12037c83b0b560f241848973043a1b74847843b0a32147414284b5222e017a004c4fd0d86135411886bb04de165486c830b00ee102c0228255079208745348b49154e2d4437081af0a8a1fbc937400789fa000c361832301e6004c075826f000a29d45b1821509a21d3c01885d5000e2d4c0048a510386156494281251c021eec7bf8a95114a227c1ff84010bf601640b7884f1be630fc5a1813d028a459c6e78ab30152122429b8182801313f4002826f0646001c5a9801300061b0c5b185d500621d3c10a86bb01d643642058ab3076e06b459881251c0203e4226889f07fe1034208840f187e2bb45cb8a9502fa04f490540078646004c27e800504de000c3618b630baa00c43a784d1042a13543b482310d761a6407583c91f92102c5c685a114a207141a785450f763dfc3f785fb00b23c344b940038646000c003810700de1adc118800905ce0a5a037c00706f6000c08483230172040c5698383158201563ba8239094d00260018323000e041c35b906304620b9c13f40078006045402a806f01aa3bec0038009016e4e4405840b789fa0c8c10a84d500261d24075826f148e2b1c268816b00560b7402d8c1901562a2c46b8ae312d24ebc3b3400989fa3bec26a832300261d24084811501d609bc02185951bfe04b400484c70ba602c40b58033159e205430a80b714fe440c54e40098b2a13f41378ac715fa00243b3412d808604240ad400989a2173c40a861502be0822003c4fd0006035477d84d50646004c037874900aa121c3ab80eb04de1adc11882e706b603c40b38009000e04b42e986a3005a290452b844f0ffa1d746518e090bf60ffc208840f04ba295451a86e10f8e25a43d28a4f0c4a1f52096c167000e0c8c27e80f102120124118802506b61adc1738efb09aa004c3a4826f148e2c9c5b487fd025a2d842c88179081e06f474d9272825b173c0964167864613f40788109009208c4012835b0d6e0b9c77d84d500261d240758167042a13440588a4716c2164402d8179951618644b48d1d043a33dc051405b80b63d9a0b3c32300261d2427e826f0b9e02c45238b2716d204b60e4855d0572326489440f184620d6c35b80491df6135408484fd0b2a353c86c830b00ee0954323821d0dc24034940812d21790356191801300de1d2402a848709fa000c084875701d609bc002821501aa086c56880f1004e00cc0158b6314a217bc4d78c2f1bfe163c348868f160e2fd401282c50a4614840488ab308a2057c5c6893b03e235540c4867701ea0ffc2008843033a05b4a188b4282bf0b142e78cb502fe247a078c06f000a0c8c001805501aa2b44352821b0026134410a8749090e03ac0788a5105ba3064086836d118e233c363805918620cc4098c3ff080250ec5a140f180060424191800500aa01bc0588b63009617bc6178691004a1a3c06a8ad10d4a086c10a80130e92121c0758dff0122163c5838bf5058a148c2908247194e233c18b8c3124e60cc454a83ff0339035627e800504de0c8c10a80130e9204240758d3100922d8c2e986a3016200b45288dff21b22c1c5598451016e2e3423180c51aaa2bb407a840d057e18640c440b7902a15540788cd081631a8c19180130ba6134410a874901d613f41378005002a0dbc4978df3186209cc4b289d524e60d340af406f80aa000c191801301d600145ca874f1df602c40e7806f045102c627e826f0646000c0028b951df62d9426a80130e9e134410a8055021203ac0588a53016e2b4c35382dd0e5a4bfc0558b8f152e25a457740b789fa09bc19180b114a6000c0028b951df62d94009874f042a0154084875701d60124118835b004a020405b8b8f0b2203545cd86dd0c2e303c68e80a281ab0c8c0588a53000600145ca8efb09aa004c3a784d1042a0154075841101aa0cc4577890112d2219402d8a96816f2e742ac84d1039217343128803039a18cc73084e101f62bbc5cd85fb016e364454b86e105fe0164165844516121f1ca00828481630c8c0018005172a3bec5b280130e9e134410a805501d6010c2ca806f15a61a9c15080ab048e2bbc46783051c0e30c49398a9680df13f41378efb16ca135400984d1046201dc7c4835b171e2a5c5ce85cd1006185202ac00300de015477d80b10262058c831893682c72d240168a448263002401384fd1df60c8c0098749021209bc2ca8dff026204d40f78ef11fe20c34595900d1f9e020404880f50a5232ec5e087ef10520a64019829f27722b3a09acb4900662b12098c4fd1df61354137801320c608c486c80771f122d241ad8aa716a22a242e9855516b206a43fd8dd88163000c02a8efb09aa0c8c009806f0e921d5c0588131042a04d4268816b02ce058c5a441678646004c268874901d613f413785d306de24bc6f98c3110ba25944b389d50662016436385fb0f160ffc3dc852b0fde1f242c88b9082c73bec191801301d62d8452385eb0b2207cc41f857b1b262b8c06a8b66826b)) (q (ReplayFast.packedGroup 6 0x41e093807b00be0c8c0018007016e13f400486b3042a086c0798769002603ac1378a39158e2b3c268874f00b651542f682a3055220e48fd907f14fe2aec3cc851f020d049e03d805f0646000c00380b7001222cc00980eb024e131c0988a6114e629742be874f058a46940558a5e82630c8c0098127098e000c80a84d50012165403d805f000e02dc10a85d502621d3c35389208263405426a8acf067e469412541278006405426a80090b2a01ec02f88b30d660c8c00382150ed21ddc00980eb12162b1c57e88390bd20cfc8fd874f058a1e645458aa90eb2103c22881038c2e062203dc00309fa002445980070ed209bc191801300f6049c08184fd04de049c2aa83230026173403d805f0006001c05b80091166085407581c7080a1d3c2a28e01114a124442784170161049e03d864900be121c1918003000e02dc27e8009116608540798769002603ac13784d10e9e049c5358a61146617b47f082a30596016c0e481cd17ba006c1788a5914be147c2e48a79088a05bc0b8818b03fd049e191801309fa09bc0018007042a0024459807b0e9e134402f80b701e603ac2e881c7044a3dfc0928e010f76016445283ff080217ec42780b1024e291c9088afc824f192427e88b30ed209bc2f68fe1003600742e4918b0df2191c093801124222c32093ca350656290a058ca39157a15748e9407b80be0c8c0018007016e13f400488b30d66085400980eb04de165480a84d500f6131c2e685550e9e02c45308a5d01ab0b1497d40b189fa09bc2aa85cd098e24840e386a70a8a18cc40187b315a901ee001901509aa00242ca805f0646001c05b8215002603ac5358ac70ba2071c2cb84d10e9e1eec11982250bf62b8c68f8a8a80bf0c8c0018007016e002427e8215002603ac137805f01621d3c06a84d500f6049c2c8891714d22b1435385ac824f293c56780b514e5035605b88b30d66086c07987690bda163415182a917ba147c06a8b51107247ec73c8f0b0f320c3c0fb81078aee1d6206ac5ed17ba12f47f0801d00360aa4151858d1166086c48b8c930ef61b7c5278acf160a07e415d945f165d02c602f83230006001c05b84fd001222cc3b4826f002602c406a810394c228cc52e857d18fd03561918003000e02dc058805f09fa002445982150436004c075826f0e9e035456280b51489035626382250aaa173406a80b525f628f451a82bd05da28ea06aca390602071417693611efd02de0138fe127b502c6191801309fa09bc0018007042a0024459805f09a203ac05b8a6b14c229a45198a5d058e049c05840b780be000c27e80091166001c13783230026174405b8afb158a291490881c5111202e66958826816f0c8c00984fd04de001c00484d10e9e03ac11285d1043602c45238ac7151607142ae82ed044e2b8a058c003001220ec19180130e9e134445986b3000e03cc3b480eb0bda163415182a91d761e642bd8bc107661d6415d84ad1e260c0451a8a87150624241fe405f80120c8c00382150006004c2ca901509aa4f6c02f874f00f602c435385ad14d2245c53940b18eee2b1448b816080f72d2448b8b6080bf001c27e826f0646000c80a93db09aa00242ca86b3042a004c075805f0aaa1d3c0588a691eba404c8738b2b0df2068403d40b1898e16542d682250d4e29fc5958ac480bf001c1918003202a4f6c004801301d629ac5a484d10e9e2cac1128a8a801313f41918007042a086c001801301d609bc0028a7515a213443a7802f00122d4c02f8a5105ba016c0e19455016a37c454a8aed16c601647f082a9003602c45c687b51276162c30c8b9908aa04c40c440b1800613f4191800504de29d40038ad1002608543a7800916a6017c52880b516c617b407581c3005e134416e8df100b2016c54a80f30ed2192400885d105e22e643dd8b97187a17ec0ff816880bf00bc268877709fa09bc80a899109aa1754353892124fe0784231400989fa09bc191800514ea001c568802f0026134410a800301d6002452880b516c617b47f0801b003a1b7c598805f171a1ed441e81ab01f23b7c8e08dcd1529017e27e8003064600141378a75000e2b44009800914a202d45b182a9054600bc3a784d1042a086c07980eb0ba20714112855d1c021eec1138a9507fe17ec2ff8aed02de3d541438b9707f2017a004c4fd04de0c8c0028a75000e2b4401780130e9e134410a80f300061ddc0759015132213542ea86a7124249fc23185190a3a24bc1128273152a2bb40f4912c800f000c3b48323002603ac27e826f0d761b0c26a80071166002405480b1098e0f7c10a80b70172035441c85e90b221e643ac86dd0c2e3bfc8538e7900b2068415d8df081ab15645398b050baa070c04382cb1b5502e605b8323002603ac0018009000e02a405883df0e9e08543b486bb046222cc0378a33149e17542f491fb0e7628dc12e81ad1c0102de191801309fa09bc07580030012001c05480b1098e0f7c3a782150ed21aec11888b300de0d6c32485cd016e09340e184050a8a38044528491273902de5198a57038e200c2a240b1864613f4001800701520024118835b11661b0c137801314d608645238afd16d2085426881c328aa021c1658ae30e762d842ae8803263e02f2054c23106b61b0c26a86bb0ed213f42ca90d9061601dc20580450c8e095410e86e11a6e) (ReplayFast.packedGroup 6 0x2ac10f8033058a08f4469891b0329016e191801301ca131c00184ff002a00145b7852d01d60024084874f0042041c2e981cb021a02c42c286350bd643042e480df0eb600b410a805b01f6079c8e8866f0fde17ec650410d8646000c00984ff0a5a041c0e5802101ca00540028b6f0012043402f812706d6037a093c6fb0212010c04a8589220215441e885bd167a04e2086c1070042039400184ff002a0c8c002801316de002408480490d6e08c45e88d33012a037c016856f06a1041e010832300261d3c07284c7000613fc00a800516de1bec075800920c6180ca1b821500be02c406f802b0b9a15bc93880fb03ca1abc24a85471e9a24bc2fd82bb058e30c442e80ab06ce016411b912f013e2ee415883ff0cc103ee001801515190396001800909fe135c79e801516b503560258c028043000c18a40098646000c00a80050012004c27f876901d614b45b7819b0d6622cc37d918b0946087c01082310046085446f805f015602c401780d501be16247ae8551079e16f47a140d5858e449c05740b1800600545b640af8ba24662055c003002a2bfa02fc003025500261918003002a001400984d709fe2dbc29684490336000c27f852d01d600540028b7110da21a415687490bae08542688927133e1a8c01884db09ca24bc618896712ca09cc19887b90db5001e01785d70c9e4bd2001c005064613f4001800706f600241c8805f031e43b4568405f800e00241c98391090e0dec00183230026001453a8a5d25621b0c0548a7314d628cc2e6824c8013001c1bd80030ed20c8c02f86b3116643ac958824f00122b3c5a8807b846201ba004c00700060c8c127800914ba2b141c082431581002600184fd00be22cc3598009000e0dec3b4826f0646004c361823106b601bc5ac8afb02c62d245228a690c4a134404385cd0aaa0e040e280fb164a0c941598a89022608bc61686e105fe01e418f83e507d20a1202fc00706f6000c27e8323000a2d4c02f818f0ed608fa02fc00700060c8c002824f14ea2b441c080cd16610026003837b00061da4191853500121acc02f8ac5049e0dfc0bd405f9076439c4b940098646000c003837b0a6a00145a98ad1196e093a003c0030ed20c8c00980eb09fa09bc0028015000e17c414e818f09aa0854004805f00f602bc45980b1098e4e4406a874f0d4e039416e855900b602ac6cc824711aa233c466893519ae30c447584e3066214ec29c84110802364436d848b133e2364130829b160a0ba454140e58d6628f452782c5107207543cc80591dfe1d6206ac4fd0006001c0c7807b04de0c8c009829d042a002402f8005015e02c49c884c701d628e4567874f05d2016c53f40b196c2291c56382e905ba134401592ff151502be5688b6314a21ed4353803305ba156404281b1116101ee02f800909fa000c003829d09aa063c2f88109022a0c8c002804318c637fc03d812d015e2b3c4bf8b05165e2a4c9cc8033058a112c110840f034248ba03dc4fd000e04240218dff00be0014191801308c60024001818f042a0a7426a8ad116c62e3458384d10e9e1a9c0198f59058a366403a815280bf002400184fd000e38fc3118323031e085414e84d5002603ac137800500be01ec45980d5098e17342aa939101624bec16e833c816313f40018007031e017c1378323002603549c885550b9a131c00280eb053a135410a8e3f0c4601ec4598009043628e455e874f0392021c165805b039a18cc28a80b11cc237c453f8abb15aa13842fd80590dc2111440182870f8a44f456b40d5800613f4002826f0646004c0758007053a063c26a82151c7e188c02f807b116600245238ac715fa0b740e4855d0e9e00ac5d282f111122d9c5ec882d20d60ee41108b2680f72b445b1803300f5017e324800909fa0c8c0018007031e085471f829d0be20424009826f000a010c6ff805f0d661654057939903ae191c4108ced0eb22dea057c595008638fc27e807503c63f8c06786470042497202fcad116c62c1c26880330b9a155406a400989fa0c8c0018007031e085414e826f0026001402f84c7001202bc9c8810711663a7457d8ac5148a2d4435382c70ab20ba40728a88820f13f40018007031e0014191829d00be004c00480af2722086c2f8876915a22d4c5288b8d0e9e1a9c1e58d811fbe07cc41e91fb021a1d6407a834b096e01e43719035016b43ec14340af80060a7426a8323000a32dc5a9812d16a100261918013000a13f41378003000e0a7402f84c71c7e188c0c7821509aa03ac00493910b9a155403d88b31d3a2bec5628a45058e4bea03dc5550b9a19242638ad10b42294435392fb1c3e02bc425405f96c63a745a440098be204240098043196e318c6ff8135158a2d2440c86a7219a119a003c003064603cc003821b0012017c243807b024e04c453984fd04de0c8c03d800301e6001c10d800900be121c0938131159e293c00980b5020d04c645986b30ed213f441c85e90b224ac48fd8799079e028c3ac81130472128c01286dd0c2e40c402b8e7903ee0a8c18784451f3a116c09841078646004c27e826f01d6000c0038215001202dc02f807b024e041c3a784d111661acc10d80f30ed2293c5b0844100b617b47f082a305522bac5498bdd0036007428f85c923161be4323813104d610bc1954131850e0a0c22287292001)))) (q (q (q (ReplayFast.packedGroup 6 0xe8c6f988a5001616440148a3f221a0814588926715b500a6003805b0062002c0018ff11b7a2c448888a848023000c27e8b17000e298c02d84c9163e1a8c018927f125e1374005801309aa03840148b1b00ee004451f8b110ab2070c2864029800613f4118800b163e298c1ad8b23162e001c02d84c90d4600c493f8df3131619242aa912903f6071451f40118016164400380030d4613241848187107e225c2bd86c716422b6c39f821312c9001e005800309fa2c5c589858d0d6a035453180070bda0aa480a82a30f26004c07986c31e4628fc25e80e10ed222cc10d8abf016e007434c820d11d21be45918021163607140088df1162201746498ada8043245c098400780062c4c005858d01aa298c58f8007147e004c0108abf0d4a10b4325812e8043000c27e8b1f0016163406a8a630026175c070874509a203cc0038a3f00521ad458b823106b627fc5918b1b0c4a1fec2ae81c525d231dc54283a1068a2c42003c003163e002c2c680d514c61ad40238a25002612f43a280e10bae3cac0fd8b1b157e0e8c3528007014d002e00184fd162e2c74010802b162200bc58985570d3e002c5318051147e0b8c016801302121da402f8b1b237a3abc5518b23010a06c4400835c80bf132440b81c925cd014627e80030016298c0178b1309922c7434f8b170aae00ac58880210086333c55f82df0066004c08485f11bfe318c57a8b0f0de208841c2817719aa2c6c3f78d171eb1002e00184fd005e2c4c2648b1d0d3e2c5c2ab802b16220084018805b09d237cc5e28935114a262c44489b511aa0da455f8051147e0b8c0e194031ba6307c58d8b23001617a47c2882280b717540094051800613f40178b130062132458b8b1d0aae00ac58880210a6a0dec00980e121b20ad40d68aa2805f13f4001802b1622008458e8b170bda1ae48d8826314c62afc1b486a1005e0b7c46a88d719ae322480a8a3f0abe070c6e992a916462bd43b28237245100ae01084fd00062c7458b802b079646c458985570d3e13240288a3f005a016c10d8abf041a0b840098e0b021217c43b48a8503ca04ec06c946700b2017456d843900be2c6c6c091bd0c3213b43ac816d0dc602d202fc4fd0006014451f80210056016c55f820d163a0b8458b91b11626155c264869f005a0f2c2f880131c162a140f2813b01b2519c02e8adb00b238fc31184d50b9a14fc1488b210e7a1b8c7ea405b87961212028c021196e00ae01084fd00062c7458b8a6300562c4c2ab869f099200c4028821b157e083400980f301c217542619475125e24d446a805f1642016c51f8d3505c20e2c1208b0f043e044c36f405f8e96342a02dc0031c2201a4542806715b5014600184fd00562c4c0188b17163a155c01086bb04620f2429a8a3f0ed2004c7e486990baa130c58d8df3178a07144c58889279e2bd4382832d164500ae01084fd00062c7458b85ed04c62afc10686a1005e40547f08013147e006c00e84d101c20b8436f819f161e2a141c582d501962c6a010c4fd00062c7458b8b1f0042004c0158b111026014455f839f00b64614589405b89fa000c58e802b16222c7c0108051157e0b7c106801302121a7458b805b147e45242af8c191636235c49d8c891ba62c8a02dc4fd00062c74010804b0bde145c3478ead0c4604243488025135e2c7c0158b1100a22afc10d80130d3a2c5c2c78dff01222fd457a8aa30a4614841578b1b03e224ec6aa867701ae210c07a8311088a01cc0ce83f3050d0146409800309fa004c3a284d102121a7458b8d310462012458980250aae174c040819115b6014451f82e3289600b458d89e306ba17ac1bd89b880a3000c27e8b171a622c4c2ab810921b2493c0628aa315ea2c6c31381b500a100ae00184fd163a004c2688021163e1a7458b805b04362afc106802b1626155c2e9803302ca01561bd838d00aa2c3a015c00309fa083458f80130e8a13443ab802102121a7458b804b0bde3fa41bd805f147e00ac1708d99048e1b3446b8adb13b203041ab8b1a80bf17bc025874509a204240f7811b01b204ca02dc00309fa2c7c58e80130e8a13443ab80210d3a2c5c69882310092458c1e38b1309aa099458d85a10aae174c51f881125d200b4542836f0ae607946f98bc515b62fc44c589b505f601e406c82511f4608040a04021800613f458f8b1714c6004c3ab80f309a21d1407085d70042086c55f820d26120e8c01791f5052a2c440a8812502422c4c07b805b147e40440e281ab150a2c6c76b8aa280b7000c27e8b2100261d1434e8b17008e37fc9248af5023a2c6c37880c28043004c2eb800309fa1d1434e8b1700b62c441d091cb004227545898df30aae00c4261405b8026175c070800309fa1d14268869d162e0334587838f00422c4c2ab8031098615cc4f1892f15b61fbc4028967164217ec82f402180260384001874509a21a744ff8b1b06ae4ec465289d716422a1445380d3147e00a40574009808a358a002c5f100961afc617400380120dec1918003002a001427f8b6f0a5a016c0cd805f21da008202fc00309fe14b402d819b002a00145b78009072a0e640e5906300bd016e00a8003000a2dbc27f86fb00120e5c1cd805f004208c48c540098646000c00a80050012042427f852d16de1bec072805b0be23a7421b88b31c7e462c0e5821500be) (ReplayFast.packedGroup 6 0x278c4ea89d7007237cc6398a1509be418c29b85391456197405980c28177000c02085ef141a283c32481150eee02942e085f90062000c27e837b07460e3c1cd8a15143a286c1188995046a028c91540ab800628841d080030bce28a426e80011256214443c91450a02289c018804f0b7e288450681c3102a15743a284d9015628ac34e8f7b10ce0b8c8e48b7f194a030c0388541017502ae00191450bce28a42ae88150386172c35a92031432021c08691db142a08c4918869914621bac3128c27229900c601880030bce28a42df8a270bae1d148a2804f141a15740e280ab14561ad49018a19021a046c3c586a5142a08c4026830924624274518867d1439046e00187fb100e28c43bf8a2e821b000c0e2855d13aa275c4278c73242244a450a8a31046248c2055c0030bae1d1434e8811015613ec7bd8b7f13ae28bc6528c7314221974894843d0c4e14f45188a13018611cc40f81d324c9029e001804f141a289c3a284ff00b6135c224805f145628a434e80ab19321262018c003009e283451385d70e8a45141318a150d4a00d40538a290aba071491b85b7145e28ac41a877f0dba16342bd8a311782285c3fd8030814f000c0278a0d144e098c50a80350d4a162c0538a2b17ba3fbc41f8521142215ec81f9011142e0aec45282071b95029e001858b006a451451385d70e8a157c17080330fde3b7c7808a11142602145f0404f8006289c2eb8745008e043402091450b1e145c13184ef0d361ad450a84bd0a4628ac0278a21029a28640a58a291ffa491c50b8a2f040e0a52027c003228a289c2eb87452396204c8e482df18e2285c48c8db51432052c5148f37014e284a020c0030bde283c0278a2107420102027c003008e289c2e08dff143217bc50785e714521d140869145009e285435283a3029628ac5128b2b097a284406e80030e8a32949d88a2b21ce28ba027c0030bde283c2f38a29144e043411890fd0d7a0c1c02990d9005212f46a68a1d14260eec0d081e901f2286c5088601009d01060018047144e17046ff8a190bde283c2f38a290b96000449584dd09b204348a28777014a21244398815038e046c50a8041046243f435e90d902b20094291851f14262844040862711f628ac696830b03f609540a3833b07520d0450b816f143a0afc09e81808237000c2f38a29102a011c51385c11bfe28642e58745021a45148ed815f13ae284c639943526962842086c04709fe160c64385bd23d5041e0da8a12820b103c50840fb976609ba07ac2df0e8a204c01940f18e8a3e4a074c0e9066103ae40982df0065039e1038ec281cb1d1400185570d52174c51084c51026472c97789d480fb0e8403e40e18ed21aec34c40df8c52505206bc76f2211034e3a087f10f15032e1df87531fd9031e1c6822120d503162e88826800f001c4d891dc818306dc06e80bd11120e0482540b78c7e11b48a540b5898a15b42ea84c3056a37cc2d9919081631bec8c540af8c82041204cc6350b0e0262055c5dd2479029e2288e5281431a743fc878a80ff06b422a818480f71c0c86e40739316180481c9147212d01a60d485cf2725019e04a805080bf179c44184fe80bb16f4050405380a61af4965405b89fe14b402ac0031415014637d85890aa100ce350878b13ee275434292e080630aec10389f6802b014c0ae400d98ca38ca003c6ed1281000e00a8003000e003458a402d878600aa003c00d000d00ae118877280530c1c0228258802301246ac400b8d562044608400789fa000c005800709ba00443598769116613540148b1b107217a42c892b123f61e643ac86dd2062185c77f8bc10e6219b406386950b8a028c01281290492015a014c4fd0006004400588b315ea004c00384c9162e15542e68029147e00b4043802b1622072416580bd111213845e288031f6e2c8c55f802f84620d6a015c007000613f40148a3f005a004c2e68b170aaa004400588b315ea1da435984c91d3a298c03d8abf20e62f8c9084029800e004c2e6800309fa2c5c2aa8011001622cc57a86b3099202a455f820d0d4e00cc839892f1be622940148b110b2e0b145318f4d06f643aa014c0070006004400580a9157e00cc353820d0b2a004c3b484c91d3a1e6c531837b0f85004600184fd000e132426e800b162e2c7c351801100522c6c00984d50e8a04b451f8559005a405c497802b157e050c1068b1112ca3fbc3638a85030e0aec705402b800e000c27e80291636004400584dd09aa04b451f802d162e15640098b1f0d6e08c4831835b05ce01fc58840298022001c00184fd163e1a8c2648b170aaa1764014821b157e08340199073126a23540158a3f18322c440098055000613f400386a30992083458b85550bb200cc839892f0e8a2594363893511aa3064588800b048e278c10282bb0fde201c56d8bc105562c82015c00309fa2c5c0038555163e17642648029157e00cc8398df3125e0834351800b0b2a004c3a282171622439c595813f01ce2a12014c00309fa2c5c003855500222c7c00586b70462418c1738b11161e20541c48029147e00b40aa4029802203c40054011800e000c27e8b1f0d46132458b8a630062016c93f8df3114a004455f83a300522c6c2aa80130e8a038481589e30ca2151a014c00309fa083458b800700b61324351803124fe24d446a83e30576)) (q (ReplayFast.packedGroup 6 0x26d468240098006451427e8a21109221cc514823b144e00344ff8009144628ac26282310d3e155c04180cd145a03840c78a0f0baa02cc2e2863714621c2c8ec924f1376283449a803709d103362ab869f0ba6204c07880e502522752004c003144e08c427f89ff144613148a2835b0b2228c40048a1308aa03bc06685330a7228b43a285d30d461ff481684de8013000c118835b14621314004810f141a46f42ac8a2d0e8a174c35187fd0f16278c4e78027006e283c2f58d1d03b617ec099810381b2259a077c003144e08c41ad8a310d6e13fc4ff84d5144645140b9862b08aa033451687450ba61a8c3fe878b04fa275450e8df30eea0dbc90180271e3a028c01583a900ed033600184ff0b22289c35b87690bd2063c95888b310721cec50783c314321e6450b8a1b0eb21cf42068211057e038c08140b38006289c3b485e923f6284c11880e10dd61aec4ff8a231d2e03dc0898a1d089a02cc5158591256220e433683c318c21e62059c003035a1aec26285570106055c3f7880d1d7e28bc1e18617143619b40718593056a00dc506408380064fc203cc003000224ac5138231145213f4296863500b6135c02f84db0996288c0358a2d01c202c471f86eb0e0628ac5078a310d3e1b2c2b185d5100232a2006c0031452003427e852d0c6a135c02f8a2300d628b48c090f51c7e288450e8387141d0036001807906f6289c11884ff04de27fc51184c5001a28b48c080e10bd24ac435d818f14421bac3cf8a2b0f42283c1c9869f0aae1fbc41785d5070e286c5178a1d0d92044c66580271ee5003600184ff00f20dec118800d14420e541c483a114362874507810b1aba0dd42f58049026e04e40c68f1c801b000c27f89ff144609bc03c837b10ae2324118823b22c6283c1cd838f14362874111899508f6044c1b99183185a284c5188a1f1432111c31580890de6020c51585570ff2003416182cf142e3ff45064083800613fc4ff8a2304de1adc7f8811d1fde410c9b98a0d1422009c50b8061188501e600187750ed228745168389071e2884039d163141d01ae0018a2714521a8c2e98745098a09bc31a823110a2000449584db00d628ac2c286fb00ce1adc2a88a0d0d3239f400c94450eb6287426f8df313aa1e1c1bd838918a22882035c003144e09bc000892b09b6272c4288981145218d402a86a30ba61d1426286cb0ac6137c497892d1be62f144b28c3f13aa26d4100807301421e2c3c380f1146218b43f7875b0ec62884381806b086a33cc8b187ed1432284c5068a0f088e020c0d592aa80e7000c31a837b00e6283c1d0838f14422874679847b0eea044c8c18a0d14624ca450c4073846204242f580490b921a3c12b40118006289c2e98745098a1a7c2b6801100aa17f4365800110aa24ac44884db09be24bc6f98967239e25944c589d506860d5c08b814f065203b2008c003102215b43248a270ba61d1434f84dd09f214b402d807301662884066898b13aa0d5c3c0875b01de2f144da8079024a283c08490570022283203cc0030462204429b85390cba195438e81a10bf6180436386cd1422285c79380791ee2043407940ef8006289c2e984c506de137c01385370cba068408c8a0f02123132066c003144e02cc5108851121e20442b685d30e8a1ddc262869f1be626dc1b784df004e14dc29c871d0d8e1b343648685142e28bc6ac843b14361d5c0668a1d22ba0e0c4eb89cf18e630c432a85fb0b6618048a0833107b21082059c00309f2016c42488730c92289c26e8073102215b42e98745098a1a7c11d80b31be604a426f81c7239614dc93e40b3800620445138745131627549a59413069a03c45088a0f14360dec0778109009204da039c00309fa09bc5148811144e1d143bb8a230b9a131434f855b109221cc00089cb047617e405985c1022a0124510812913aa03c43c083890ec60dec03941298006131434f8df3136e0dbc26f803d0a720b8c71940738006156c513898b13aa01cc8a9834d142206d49d6412780061b0c13180ab145904960018a2704de28a42e881150ab608c426e84c509be37cc5e2898b13aa22240928a2d0bf21d141ab881106f60e3c3c08a1d0eb6265423d81131d8104960018a270ba2156c11880e107921aec0148a0d038a00dc9548a190e0a0cb4518411d800645142aa855914523fc450640db80060e843bb81150bf2288c2e59145144e170426a86a3098a1d1405d878b13aa31c46f9891906de143c50a90d9142606b40138003046237fc50c8451093e395415f8a2b142e1adc0a380768177000c2c987ef1012204c5179003145502ae00185ef141e02ec05540b3800619242e5884910e645143bb8a270b8216fc05d8a230bf2155435184c5022a02cc3a28a0d1702286406d878b13c627544eb803d1be631cc0a584df145614dc59586550c02284206dc0030086289c3a2914506f632ac06c811d142a418c86c82651456284c54780db14210476001837b195603640218a270e8a0e641c68a1b143a2a3c11c89951422284c08dc60103522772059c003228a155451380b306f6004450a80391f8a4acc6f98a1d131608e48ce89951462284c0d9914c8023000c513823120c601240128a2b0102043459f80111422285c300806105b62fca086c00306f6286c2538383143902ce00184c50d4645142aa87450f16) (ReplayFast.packedGroup 6 0x38406686eb13164a9467e40c98006289c01182df05c60b340648a14819b000c51384c5004637cc4db84bf09862e8c50a8037019328649278a0c8177000c51385d1102e0004495914504de015426d84d7099617f42b380d121ee288c4c5869f238502ce0018817144e00044958e3f0c4602cc8a2826f00aa136c26b8f3d099617f42b38a230cb61a7c2e68d2e8167000c5138e3f0c46205c296855b031e50548d88a151316288c16f86a11be626dc26285cd238d02be0018a270ed2008c0d080b31452205c0e381b5039207045078a13141a28442f88cf1015e02440219033142a09bc6ff802514360b7c350855b1432087c1058c591c6902ce00181a1144e1da401185e911be47ec07d826f142601cc0d681b1034e28545078a0d14220b7c35091b10b2601d4a0e86191b1a288c26a852b143628bc26285570d8e082c20940a98006289c2628023000224ac428826f00aa136c05888df1a8208c45148a31142a17f42e6944710061a9c69786548043000c5138005144613144598a190d6638fc2f8876909f214b402d818f142a0b1411080211452191c2e6855510420c0c3cc83c514361d641058ced25f6165401c8a0c8043000c4598a19058a001451182e925623d6450883c5141a286c01c840f245d003600180011396451442a80f7022a00340d680f9142a253c50e839d0eea08e403e8a2d0ec217a46db8a3108aa02a451592150d66164441c92b114321e641d682c50e7a286c3ac80f30436038c1058617206200840c481eb020902a616f80c880fb000c42a894f001a28541ce914500be1a94506804f1446135401d80bb0b6a14bc4f140238006006c2e081130212287450780b3145a1d141c785d700fa13fc13780231446098c0278031185e28545068a210d6a00d40758a2a8047000c0598a2d00fa09bc27f8109141e175c0878a130226287442885c7004602a450a800d145206bca2380110cfa03ba059c0030212283c0878a13022628742e085c70046006c07b91af1446033451480a9142a00348c080fb00f22882054c0030212283c2ea84c5000224ac0878a130226287407b838b007602a44f98a0d1be6229405940cd800646bc5118851035e033450a838b0ba21314a2384bf0076393a066c00301c21aec06687ef0f420f245108817100603be51592311461033600188510d86288ca2384c50dd61aec2e881af0216040c12b82590f3e080415d87290e7a28ac34f8e33192a26dc36580ef0199040e00188510d86288ca2385d1035e0dec1e18a1b0e9e040a085c00310a21b0c51194470d7617440d787990f421cf41bd83c31436040e07190cb091a03be3138054819b000c452898b0cba195c3f785b3023e0dec1c78ce7145902a6001810f1426171400f85d501ee02a46f988a5238204840d781ad034603645148a21142249ac07d807d267e28b2054c003000224ac26289f3142a033427f826f24fe0dbc34f8a2d145600b601680a8819b000c000892b09fa14b4028805b09b628ac2b18dce816706ac01b812280fb000c5138109141e043c5098113143a008c00f85c501ee0004495852d09b613f41c780a70bae288c351806b0df6019c2a88a0d0aa606ac01b941923d901ae0018a230d461d143bb84fd00b6132c2968a2b0ac6137c6f989d506ae02840358a310d8a34ca02fc003144e000449588510c9202cc06680fb09ae017c507852d1446136c03594450d4600dc8f68a151be60e8c452807d01ee043c8e081ab142501f60018a27019a283c05980fb0a5a192426b805f144601ac50a83a3006e2144a2286a3000224ac26d91ed1be622948088a11126a23544ea805b09961d1428380a500ae175c31a89cb01ca286492c80c7043e1d8c012807d01a615245108cc7145d039611b9176818f0b1c06340cd800617ac3248a27016603ec02d84d70a5a18d479e84cb0212172451188510eb61dd403585d3288a287450a838d1f6e304c34b40b38006289c03980cd016628aa039c0030c9200340398008819b000c32480cd141e039450a9163001103960019145019a283c77d8a230ab2174c26281090bd6164401c8fb71be62f144ea888901ca288441f8fef1e0215ec5088a13142e06947d240e58006174c3a2839f13c61b443fe875b1d5e28c2066c0030b221d144288879228a140400685d7142a1a9401a83a3019a288c2f386b509ea00c400d8a211276070c16e8a310ffa1e2c4fb89d513ae081c42788a7183e404403840cd8006003450a83a3006a1a942eb8591228a137426285591fea13546f988a5202228447f789691442285c10382168167000c5138a150d4a1d143bb91450e1a0b842af80b3141e175c01a83a301ea00cc51087f9006228c451186c50ede13147fa8f4d178a24d434289b511aa1c8492b86eb043e1a62059c003228a157c1708a270d4a042400384c50ba63edc5e289b523ba1814518400780060424000892b228a288c26c858b1962012c4d7893b1a3a1a440128a3114260204003400d8c920024001800d230228b2006c00310a225e48a285010c92289c3a285d7001a27fc51184c5016628342ac8037202e278c4978df30fde22948088a111fde07b430c8a2b1e16201428e8a2f0c26040c78940b3800627fc5118649001a164c0e88ffd03ea49242938075142e3c2c5178a110fde107c3068a0081071a746f98bc513aa))) (q (q (ReplayFast.packedGroup 6 0xf2038c00300e101ae37c86431052035a028c2f31a8d013e0018a12807f159c01f4019881e082c3a780e8802f000c296849b00a2288431185bd01510026001805514561b2c00c826f228a135c0688a230d4e000449584db0996173426f893511aa2f144da802310a226b44408081004a009c0048689002e1c9c39082410ffe0a4c37b401785c20b240464009800601542fe8019099609bc8a284d701a2288c35380011256136c2e684df178a28ac365893f00b2002c5108df3131624bc11d896712ca0364100820b040e286c50b83bf0866271c64780570dca005a002c00300aa00648a284d7000224ac26d826f00460204352804b004a00240028a21001628aa025c0030b9e1d1435280190996087c11c8237143a28641c6803f1456112451184df1be624d44ea88d5057249645188a0d0b1201ea01fc7450d4a204493a86cb0592339200cc0030ace003c51540098006020413780011256136c2e7801914621fec0118025004e1d143528009131626246f98c71202e1e2c51183a30096283a004c003010209bc000892b09b6173c00c8a310ff6008c012802700aa17f442888810cbe19540d081751426022c0478361038a02b450e8a0f00124acc511401980460094027807b1a660064275806a8063000c51480550bfa000449584db04de008c4288bd10462009c0228049009a28345078a23038a51142e88dcf1be6262c75a865f0c4600c451685f90ff617243b78a308063000c35d80b11a6628ac3ff8a308043000c8e08a26803738a4193400d8d4e0e441058f4c8013000c51380230516012c2f791af185e28b434d86910d1e1ad43a280251d5a28ac2a6826f01f61bc4004800701862884514805f1ec62832004c00306f60e7c8a18a2103b207bc0514005800600745108005145a00c45188019243500160018a27003a009c51086b3116602c490d8a1904de28c4229800514461314004800f0b9a200c0068a0d0596021c0e484e1017900360018027008a010c50a8a0f073a0b1423381c7177d00260018a271442001451184c509aa0074359921b146222cc50c8453016209bc07d87690036009c514800925623b4450a837b058a1a9c0068043067e283c50885d52692143a006c0031426288c0138855113221445068057288a06c408a802101fa1442002c003003a1acc90d8a311166286422980b104de03ec8c586eb0ed2289c00d8027000224ac26e8005008e01342f684d9141e283450a8e9703860b74043839d0c4630ac2ae8a291da2284c00689a68063000c01387fd010600fc02380af141a03ec02f8031145100fe0018a2309aa00fc514805f141a430402180fb141e0cfc03e81b91421020e0018a270e8a0004495869b0d6a1adc5118a15098a174c1cf902d13e5006600186b3145a289c35a868f0032008c0418a2900be18dc7578a0d00a2172450780fb01b63fc4510408380061f2c0138a270d6628b435a8a230ba6000449586b7142a13144f9893511aa37cc4ea87450d1e1a6c00c801d0046272c324800f23b6288402789e30f0e201c3b18a2f00e628640638a0d0086439c2fc8ffb09fd01ce17b908c809f000c1bd838d08f62872020c003144e173c01390171be627543a291db1442262c00e87fb13c64acc1bd83a3143a283c6f38043142628340d980de807f000c513800f004e405c6f989d5131624b45e7801d0d46173c3a2802310a2278401f837b243628c43fd87810eb61d7434c8a1d0dd61bec1bb837501f609bc223862522a21f5c32a8a2f0f4a1e9c2fd86010dba0f64508831f08861f1c3e28337106a1ca4510825b1f7a285201fc003144e003c01390171be6275400e86a30b9e1d144f187870ff61d6c8028a308063000c0078a270b1a035435a8a0f0156098c27a8a15004e1a941d192f500622882007c00310a2154c9789447141a288c51280470d6a135c7f084f5008228b2003c69d000e002c2b3855b00a9001e00184871452003c0038a15001201e427f400f8006017c5068813144e1a74064874500462124439885511f2154c007805b00aa01cc29885330aae285451185e71276013c0238a31141e00fc79b8cf51bfe26bc6aa8a1314320364228827d143a0eac50d820b194e16940c4400f800614042b181971445001e0018813144e1a7406487450046001c13780550c6a1b2c672822c800f000c02f8a0d1026289c34e80c9004613e402d800713c6174c01380f11bfe275490f8a18800f000c02f8a0d0d3a288c003804f141d002e0018a27001e288c0418a15015e09bc0598a2d073e1d14005814b046e2862059c003015e09bc07d8a270106285440b80c923623f8480a8a0f004e28342e8839d1eca4c7c4c594028017000c0078a23015e09bc5138083142a205c01180c9073e1d142e7800b01ea0bbc0a580270a7a286401294150136041a057c00309fa135c0688f3d145a283c1d080a6810708c4093804d09ae08ac27f400f800602d45078083142a08c4008800f1459020e00180b5141e289c2e684c5102e008c000892b019202cc0da81c91426283404880431bfe009450c8239143a0e140578a2d0e8a020c0a58cfe8167000c05a8a0f144e17342628817019202cc516839f1ef61d14041848d05de137c29c8054816b000c40b8a27038e02ec50a839d007602d205dc003038e289c2e68817019208c40088a2d0176) (ReplayFast.packedGroup 6 0x4c05687450416023c06d88f90bae038c04488fd1c560c5c18d89cf139a0de46188bcf088e11a4236833101ae000c1ed86f30c561f5a044c053074e004c00480ad0762036c07183b30156175c04788f9075e03a410587450d4a1d5c1bd81130eea08e427c805b06b21fbc04489cf18620cc419783ff062e0c6c1bc8409080e11840648e9301a902260048001139602ac3a284f900b61e1c3b180d30ff60324057807d249202ea029c1130eea019c11c800909f2016c29690e908f60dd47b68377063a111c07580d700061bcc0448053016a023405586a30142017c05d804500563ff40e883071a1e02cc06a805904020b0c36687f906921c7a050c0090a5a08e43ba811321d211ec1ba8f6d00ce0ddc223831d01d602240468053000601742e485f9020201247998f1c811b03843858cc10b55014e0298f332455022606b800900061bcc315808901d202842de808d015e03fc26e85ef0bda02ac35287fb0146000406d874512560e8c11684d9029627544a4800f016503fe00480af0b7a172c07480d709f2016c05a80ff020217c406f87f50ffe02cc87380c881bf00242aa86a70146036c262803b035e49fc5e380de8203002405780b50aaa172c2fc80ab008632ac3fd92fd01b2028c06684c50e8a046a07fc009016a03a429680bb1e660b1c01c8403004a1fec02b8e3f0155023600480e901ae022427c805b0a5a179c2f5808d01aa3ff479992088143002406b8089000614b42e4805d0c92002407484f900b614b404680d51ffa02ec799802500fa3314146883d00ae0ce46eb408d801213e402d80a10de6097c14d88f1011a32249588cc5016603461de80b481430af416380d51ffa02ea046c649001213e402d88ed18e2028c055807d0e8a02ec1908ff101b602cc2eb83a3014101e66e1906a80cf08e403380d106f60ebc1d883b3074e02ac009807904720d6407480db015a1dd42eb80e306f2023418b88951dba03fc48188a70242009c01a809b002e02ea07ec557001103c60da80de80d70dec1ab401b82e6006a027c06b009d0396a1a804e81a3265402740b7a1b2013a053d1bd009d027e8b7804e813b47bc027409ba1a6013a04ccfe3009d025e857804e812b3c2402740919da2013a03dc46f009d01e6088804e80cf11ac027405d82e6191a02ac643009d012e080804e807f026c027403183ba013a00bc091009d00268a284ff000b001400484d7097602d2004c055000a130400486490ac2028c2fe85cd006208c404a809d0a9e000405d804f01c224ac0d980ab09b61a8c00884df016637cc35b921b1316000c3fd865e801302bc002800900f202a2004ccf30176460403e4005800a025402d84d701d2017405a8009002e028c00080ab0166008c49580670b12430437f84db0b8602bc001804b001e01040124017812a005c05940098d42158c0048021014602a4011800b11be02ba010c0ab01520e7c00340098ac61a8436584c1012a002405786350132161c99f855100f61a5405180230156035c00180250ba60b243fc802718b9002604a80090042042402180e51972028c05580d701860e3401f405d80ba47aa010c5670146036c05583a310224b4a004c5670d421b2c8718cb7016a13040108009009d008626080a301b617f42e684bf007606bc6f98bc9114a18a400180b701860e2c07c80208013438c05a8cb70d421904087809713da3a5c2e580db01ae000c01d82c907f5001626b800901d202ec00286a10d4e1a941404005800a01f6055805f015d001602d8569014e02b406880b5098200e405180230bfa03f42e68001011e02ac4978df3178a24ac4488745000a0dac078896713aa222426d80a90166027c06b82c722b2419c03e409f813e08dc11a80730186000c1c682b881e313042b485d91f6e2f144da86cb05c23232068c05b0ad2112479e80a3016302ac05980db074600d45d640a780b60c8c10580130e9e0004055892b0732136c05880b51e7a029c06d40b18b9e132c2b4803906d6278ca2e8df501521fbc3fd82c70eb6000c8dc80d68013002402d80130996008c06880e9017602b404188df016a082c3a79445015e00e435380fd0b9a17f44978bc512ce259444480e30d96144c06d80b31c623a7405440639cba013a004c0d1016a03a405d86a700b6130401c8565001224bc27184db011a2492004c0a300b6040c01c86a70982008c04788df112202bc2e680fd1be62f1449a898b1112235400480a905ba002c07880b3019202c4359882d043e13dc122400980b61da405785fd020a018c066843f0a26016419180090192187c3a5896512ce080406c807d1eaa45940e28425009e3a5406b4009877e1da43a980cb106202cc7d88ae705c2036c348800922b1041673a8e310d961b5405480b301960322081c0d50d4e130436c8f8b040e25942d880a281fb173483940f78e8a476a07ac1df009d03c60e4880f226503be31e804e816f1c0c05b40ed90621d4c3d14003800628c2075c003143d03a60018a1481b7000c50740d78006286206ac003142d03360018a108193000c51740c38006287205dc003141902d60018a228167000c51540af800628a2056c003143502ae0018a2c8153000c51040a38006289a047c00310a90236001884c8117000c424400180060002041c00310a101b6001806c80fb000c076403d8006)) (q (ReplayFast.packedGroup 6 0x3426e80090146135429680fb001602ec6388321067e16740f8837b1eb2000c81880ab01921a8c069400d89ba002405184d50a5a03ec00580bb0b9a17542e980af01b602ac19f8f588017002427c805b01460064057855d001602a400980c3006600bc05a8efb01b617440e2800d01d200d401b80ab0ed2006c68c8889017202b201bc38b0ba2002433e86a5246e000c3bf80c88067002400580a90026030c00c80af0146008c27c805b016600cc074803701561d1400888110d3a02d41318d31009a16f406d89d5071e08b201bc009006603a411880b3003202bc2ae80a30a5a1b0c0c7804901c202d406d84c50d3e00dc0e2808909d22f1444492a901ae1c14196800280670024059800b0152004c0618019015e157405182e10d4200cc024803f01ae021c378822100a202d426280391f8a3f1c49a8685155901460048019015e1574000892b0146008c26e91b10bda46bc26c80db1d2e009c0e2934c809317442e680db236202d201fc23705c2002400580a9003202bc2ae80a30092000c37687ff1c66333401f40498ed200242ae870508e2452c34c80550d7202140d980b500722f947e2403f80120064057855d22b608dc11d8009001602a400c80af0aba028c052803f0136012406d8057257e336c033404985c200248d88095016a000c7e286ed032500ce00480b30d420b8400580a90026030c00c80af0aba028c05580b10e8a173c408838d00a60bbc019814b0a7a009c06b8f69013d00be0518009003202bc2e6800b0152004c061855d010621e427c800d01d200e47e28df3178a24d44c5888911aa006c05592b3018e1fec06b8003046e01cc0278081036601a41f780bd05a601c200dc009001602a400c80af11663a7406b921101b50036004800b0152004c0618019015e157405184f900b608c483186b706b6036c00181c5011219f4a2480ab01921da445980cb00dd002e0048019015e157405181c9001602d42e6801d003600bc05980db015a00343a780ab06d60e5435180e919a208c44eb835b18e6454c001400b80120064057855d009202cc005869d0d4202ac36180e88093002400c80af0392157405184f900b63bec06d85d10112454c001877f019217fc9ac402f80120064057855d0146008c052852d0b9a0074059801b01b60034055836b102a03a411886b7078201249b98ea900a2009406a82bb01023ccc03180cd0c0201845f9401b80120064057855d003a02cc05185cd0392020c43c80890036454c074802f0005007634f800a803700dc2e684c50aba13e41ce82dd0d4e3d34282826d040e222406e80711c6100360518009003202bc2e684c5001a02b40e4855d09f2016c2968e3f031e188c07480390d4e4ecc00585ff0c0202cc06485af019900360048019015e1574051852d003602d426285cd003a036c0c780e905ba00e4006401d8146002400c80af0b9a13140e4855d006e02241c980e322a60ad4136800301661a6c353921b046203a200dc0a30e9e002400c80af03921574041887909f21b0c8d885ed235e03a406d8027073a0b7410580c50ba2038c70082331c4a103c03840198012000449580a3004613e402d80a50c9201f405385e90ed236dc0428e970006188c02f80e9003202d426c91b1235e1ae406d8027003a06ac34c86eb003602a41ce82dd08aa30ac2af80b3256222cc06b80790442030c1d680f3043604c200dc0090c9201f42f48019016a46bc01384f900b646c406d805f01d2028c01180a7010a1da40098cc5122e20f406180ad01663b7c07c855f05c2030406640198012028c011864900fa029c27c805b011a036c00c807f034206c40d280a9019a20f47ef83cb1b02186471487590696429c25b851b0a3a006a00cc009011a036c02f80e90d4e00e42ac80a3098a008c324807d1b6e000c2f488871112223c6188bc517b232242718539003202cc1708e330e4247643f986850152032412380130796030c076837f01590066051800909f2016c74e92b1237e0ba4054837b015a0064066407f8012017c07480390ab2028c011864900fa029c042807e811b002402f80e90072156405184c50046192403e80a7010a06ac25f8bc5111201fe05e922505c2035c45980b280bf0024324807d0146008c2f48e970c4636dc00180a7010a017c00089cb09f2016c2968231031e46044ff80e10d76036c05480b50dd606ac22a808d117227bc03f80f901861d8473387ef0fb102362ea803700121564262884f1be6459c26182d701661cec06a4089931637cc42780a3001213e402d85d1038a157404480e904620234055876901c21b0c35d80b5098a00dc261916701661bf406b82cb058202a406a86c100dd02366f980a30012013405a803706dd013611880090aba26dc000892b0146008c26e82630d7a013426c85bf0d32009437580811292189c312803f0006035c37c80b3102248fa044c0090aba028c2e8898918e2262c4db8df3109e13e402d8115242200d47e280d7016a019c05587450d4a1f6c1d1878b016202a43f786fd05ee1ad47434067846e00242ae876911661ae4059869905c21bac3828e330ffe000a029c0a30e8a00242ae898918e2262c6f98013018613e402d8357057202cc0018efb0df220a483b80b51f8a03a2009c359001208e403387750226014c1bd83af07620ecc1d380e90156) (q (ReplayFast.packedGroup 6 0x415c73680e90d36000a003c009016a405400080db000e121c698802101d10026003869f228a155c00080db008613f40518109098a37fc06b8009015632dc0c780a901d2007416680af0b2607c4a0e90c3015a032410581488013028c26280070d3e45142ab800101b6029404588730ba61d1400180e9007a004480b80af125e37cc2c9827a8007028c3a287770002036c08480431bfe035c00391450042402c00980af01860e340a54001800e451400080a9001602bc004800d01ae02ac00180b50d3e028c00880e907461d140a5400b800e02940478ffd01aa253c01180030026492405a869f0186032407e84c50e96002c0559181014e03a407c803b0716244c073400b8baa004c061869f071e201465689e313aa00ec4db802c8013000400480a88007178427f90150156001c8a280470146000401180a9002637fc34e80c301ae0e3c00185e7015e156c408801919a600a2001c5e109fe451400380470146008c6ff80d70de2004c061901501561d1434e858f09de13d4131851f0d221a3c07480250b92052c00b8623015e18dc91080030fde09f2004c0090026030a004c00b04de024c17a8237211a000c312800d015613fc5c080db0bba0024059869d1022156c1c7875d193606840d7801b18f2027407480470d26010405a400d801202cc005826f0ab613fc047894f009232dc0099015211203a435080db018602d401d838b098637cc49a88a51316235419a80cd03d2003406b823705ea024c84680030ffe454406f80c900f620c47a9400d859248b2005c4fd000b14b400240098e1a002429684ff0056001e0598007015e4c5405a8595014a00540068ff101d2238c48c80a90002036c02185eb03e20a9480682f90192035406b82d1003d001e00780b28003002c05d80a3001213e402d80010166003c00a80af01d24c541ce80b509aa009c01785d5098a0cfc93f934901990006005800909f2016c05d80070156405400080fd0169001e1d080068003002c051800909f2016c00089cb004602ec3bb90150ed202d400e80af0bd202446db8e97035a000c311845500620b6416682df01aa035c9f780e88063200437691d9136226dc5e7891b0fb2127c1c38760805f005435380e8803f02ec00780af001214b427f8ff10152020c43c801501d213e400f80db073a00bc0d081b9201a01b406a82070dae3772017cff1015200bc06a91a5201a02ac07a8809196500be3d884151c7a385c24b87ef0fee030c228800301de398a00fc0bb001e02bc004852d09fe3fc4054808310f2165400a80e909f2010c2f581f1201a007c06a40278176003c05780090a5a13fc7f880a9010621e42ca801501d2003448c88e309f2009c01d80db0bd607c417c900d054a035c06a80c9058a007e10386d7082a09e402c806d012e033c0d38451003e434424b402d81d2005405980bb211202ac34e8307090e00bc118808311e6451401680d70126423400186ed23ba1fe417286cd0e3900b600a80b3211202ac34e802f005a00a2017d1450ab6155c05780bf016900b68a28811100a02bc0648ffd248e03542f380d0805345143788725174238d438e82bb059e0b0c07480a90d8e1b2405d80d5008a35640648ffd087602bc01480b5211200440554029846200b435e90fd0eae3534014851f278d00b680a802b801602ea00dc307008a33e200cc00f0166002429684ff202a02ac00c80e90146004c1ab838d0185006611886bd005201ac051400f801214b427f8595001e02ac3599015016a00342aa89890036006406490e7105a1b7467680a90e62000c34a9153038e06d406d80170086012c0124019801214b427f800f0156405405a801b001a26242aa8595003202a4407802b019a01d401685ff014500b632f90f7036a036c02180988057203c0e0860717da006e2e680a28033002429684ff001e02ac80a80b5001a26242aa8b2b05d6404c06680db034200c430385db26b9003e004852d09fe165400a80e90d4a028c00787450b9e006406488070bfe006c0548b2b00260334061838d0f16275c639915100d2013c001401b873e3f640d081c7038206d406d80cd002e42c200cc0090146173c3a2800f0a5a13fc2ca801501d2439c36e80a923b620544eb8c732696033430e80750a5613543bf80e501e2000a00ac6b70462002429684ff0146002c1ad80bb000600ac185802d0156006405a89ff002a353469880af03f6172c0d080db001e19f41d480c28033002429684ff001602ec01680ab0e8a011411886b706160954100802b06f6008c92780d706b6000c37980b70c56137435184d5003233ac3f7827d01860ea403b806503f500662e986a3098a1d1436386dd1c9a03244ea80d2801b00242968bc518e2002c05d80fb01461314000892b001a006400d80e9008a00ac11886b7061600b41bd8255015608043a286a312c21e2c36387ef19d5006e01d89f28033003400480a3098a008c29680fb001602ec06d80431bfe035c00c80af0aaa006c0558cb71c7e063c2f880a901d20b1401980c90e9617fc0178def12a500ce3598595105a33b436e873100ba1a5400b809a805f1d2c2ff895301b204dc09983c503421284056401b8012028c06d8019015e00340458873098a14b407d800b017631c45e2874528c61a8c01e80f70152439c00980c90186201c1c6878a8033) (ReplayFast.packedGroup 0 0x2b0002001427f40018002036c00480b5202a17bc05580070152))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok61210 : (runProg 6 (evenMask 217) (s61210,get4 s61210 0) p61210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut.1 cut.2.2.1 cut.2.2.2
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1747 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38] (by decide))
  have Z1907 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [37, 38] (by decide))
  have Z1923 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z5014 := (m.outerC [13, 26, 38] (by decide))
  have Z5070 := (m.outerC [13, 38, 41] (by decide))
  have Z5078 := (m.outerC [13, 38, 62] (by decide))
  have Z5453 := (m.outerC [21, 22, 61] (by decide))
  have Z5518 := (m.outerC [21, 35, 61] (by decide))
  have Z5530 := (m.outerC [21, 38, 41] (by decide))
  have Z5650 := (m.outerC [22, 38, 41] (by decide))
  have Z5924 := (m.outerC [28, 38, 41] (by decide))
  have Z6045 := (m.outerC [35, 38, 41] (by decide))
  have Z6050 := (m.outerC [35, 38, 55] (by decide))
  have Z6136 := (m.outerC [38, 41, 47] (by decide))
  have Z6142 := (m.outerC [38, 41, 62] (by decide))
  have Z6152 := (m.outerC [38, 47, 55] (by decide))
  have Z6256 := (m.outerC [1, 7] (by decide))
  have Z6257 := (m.outerC [1, 11] (by decide))
  have Z6258 := (m.outerC [1, 13] (by decide))
  have Z6259 := (m.outerC [1, 14] (by decide))
  have Z6260 := (m.outerC [1, 19] (by decide))
  have Z6261 := (m.outerC [1, 21] (by decide))
  have Z6262 := (m.outerC [1, 22] (by decide))
  have Z6263 := (m.outerC [1, 25] (by decide))
  have Z6264 := (m.outerC [1, 26] (by decide))
  have Z6265 := (m.outerC [1, 28] (by decide))
  have Z6266 := (m.outerC [1, 31] (by decide))
  have Z6267 := (m.outerC [1, 35] (by decide))
  have Z6269 := (m.outerC [1, 38] (by decide))
  have Z6270 := (m.outerC [1, 41] (by decide))
  have Z6272 := (m.outerC [1, 47] (by decide))
  have Z6275 := (m.outerC [1, 55] (by decide))
  have Z6276 := (m.outerC [1, 59] (by decide))
  have Z6277 := (m.outerC [1, 61] (by decide))
  have Z6278 := (m.outerC [1, 62] (by decide))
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
  have Z6331 := (m.outerC [11, 28] (by decide))
  have Z6332 := (m.outerC [11, 31] (by decide))
  have Z6333 := (m.outerC [11, 35] (by decide))
  have Z6334 := (m.outerC [11, 37] (by decide))
  have Z6335 := (m.outerC [11, 38] (by decide))
  have Z6336 := (m.outerC [11, 41] (by decide))
  have Z6338 := (m.outerC [11, 47] (by decide))
  have Z6341 := (m.outerC [11, 55] (by decide))
  have Z6342 := (m.outerC [11, 59] (by decide))
  have Z6343 := (m.outerC [11, 61] (by decide))
  have Z6344 := (m.outerC [11, 62] (by decide))
  have Z6345 := (m.outerC [13, 14] (by decide))
  have Z6346 := (m.outerC [13, 19] (by decide))
  have Z6347 := (m.outerC [13, 21] (by decide))
  have Z6348 := (m.outerC [13, 22] (by decide))
  have Z6349 := (m.outerC [13, 25] (by decide))
  have Z6350 := (m.outerC [13, 26] (by decide))
  have Z6352 := (m.outerC [13, 31] (by decide))
  have Z6353 := (m.outerC [13, 35] (by decide))
  have Z6354 := (m.outerC [13, 37] (by decide))
  have Z6355 := (m.outerC [13, 38] (by decide))
  have Z6356 := (m.outerC [13, 41] (by decide))
  have Z6358 := (m.outerC [13, 47] (by decide))
  have Z6361 := (m.outerC [13, 55] (by decide))
  have Z6362 := (m.outerC [13, 59] (by decide))
  have Z6363 := (m.outerC [13, 61] (by decide))
  have Z6364 := (m.outerC [13, 62] (by decide))
  have Z6365 := (m.outerC [14, 19] (by decide))
  have Z6366 := (m.outerC [14, 21] (by decide))
  have Z6367 := (m.outerC [14, 22] (by decide))
  have Z6368 := (m.outerC [14, 25] (by decide))
  have Z6369 := (m.outerC [14, 26] (by decide))
  have Z6371 := (m.outerC [14, 31] (by decide))
  have Z6372 := (m.outerC [14, 35] (by decide))
  have Z6373 := (m.outerC [14, 37] (by decide))
  have Z6374 := (m.outerC [14, 38] (by decide))
  have Z6375 := (m.outerC [14, 41] (by decide))
  have Z6377 := (m.outerC [14, 47] (by decide))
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
  have Z6398 := (m.outerC [19, 55] (by decide))
  have Z6399 := (m.outerC [19, 59] (by decide))
  have Z6400 := (m.outerC [19, 61] (by decide))
  have Z6401 := (m.outerC [19, 62] (by decide))
  have Z6402 := (m.outerC [21, 22] (by decide))
  have Z6403 := (m.outerC [21, 25] (by decide))
  have Z6404 := (m.outerC [21, 26] (by decide))
  have Z6405 := (m.outerC [21, 28] (by decide))
  have Z6406 := (m.outerC [21, 31] (by decide))
  have Z6407 := (m.outerC [21, 35] (by decide))
  have Z6408 := (m.outerC [21, 37] (by decide))
  have Z6409 := (m.outerC [21, 38] (by decide))
  have Z6410 := (m.outerC [21, 41] (by decide))
  have Z6412 := (m.outerC [21, 47] (by decide))
  have Z6415 := (m.outerC [21, 55] (by decide))
  have Z6416 := (m.outerC [21, 59] (by decide))
  have Z6417 := (m.outerC [21, 61] (by decide))
  have Z6418 := (m.outerC [21, 62] (by decide))
  have Z6419 := (m.outerC [22, 25] (by decide))
  have Z6420 := (m.outerC [22, 26] (by decide))
  have Z6421 := (m.outerC [22, 28] (by decide))
  have Z6422 := (m.outerC [22, 31] (by decide))
  have Z6423 := (m.outerC [22, 35] (by decide))
  have Z6424 := (m.outerC [22, 37] (by decide))
  have Z6425 := (m.outerC [22, 38] (by decide))
  have Z6426 := (m.outerC [22, 41] (by decide))
  have Z6428 := (m.outerC [22, 47] (by decide))
  have Z6431 := (m.outerC [22, 55] (by decide))
  have Z6432 := (m.outerC [22, 59] (by decide))
  have Z6433 := (m.outerC [22, 61] (by decide))
  have Z6434 := (m.outerC [22, 62] (by decide))
  have Z6435 := (m.outerC [25, 26] (by decide))
  have Z6437 := (m.outerC [25, 31] (by decide))
  have Z6438 := (m.outerC [25, 35] (by decide))
  have Z6439 := (m.outerC [25, 37] (by decide))
  have Z6440 := (m.outerC [25, 38] (by decide))
  have Z6441 := (m.outerC [25, 41] (by decide))
  have Z6443 := (m.outerC [25, 47] (by decide))
  have Z6446 := (m.outerC [25, 55] (by decide))
  have Z6447 := (m.outerC [25, 59] (by decide))
  have Z6448 := (m.outerC [25, 61] (by decide))
  have Z6449 := (m.outerC [25, 62] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6453 := (m.outerC [26, 37] (by decide))
  have Z6454 := (m.outerC [26, 38] (by decide))
  have Z6455 := (m.outerC [26, 41] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6462 := (m.outerC [26, 61] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6464 := (m.outerC [28, 31] (by decide))
  have Z6465 := (m.outerC [28, 35] (by decide))
  have Z6467 := (m.outerC [28, 38] (by decide))
  have Z6468 := (m.outerC [28, 41] (by decide))
  have Z6470 := (m.outerC [28, 47] (by decide))
  have Z6473 := (m.outerC [28, 55] (by decide))
  have Z6474 := (m.outerC [28, 59] (by decide))
  have Z6476 := (m.outerC [28, 62] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6478 := (m.outerC [31, 37] (by decide))
  have Z6479 := (m.outerC [31, 38] (by decide))
  have Z6480 := (m.outerC [31, 41] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6489 := (m.outerC [35, 37] (by decide))
  have Z6490 := (m.outerC [35, 38] (by decide))
  have Z6491 := (m.outerC [35, 41] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6498 := (m.outerC [35, 61] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
  have Z6501 := (m.outerC [37, 41] (by decide))
  have Z6503 := (m.outerC [37, 47] (by decide))
  have Z6506 := (m.outerC [37, 55] (by decide))
  have Z6507 := (m.outerC [37, 59] (by decide))
  have Z6508 := (m.outerC [37, 61] (by decide))
  have Z6509 := (m.outerC [37, 62] (by decide))
  have Z6510 := (m.outerC [38, 41] (by decide))
  have Z6512 := (m.outerC [38, 47] (by decide))
  have Z6515 := (m.outerC [38, 55] (by decide))
  have Z6516 := (m.outerC [38, 59] (by decide))
  have Z6517 := (m.outerC [38, 61] (by decide))
  have Z6518 := (m.outerC [38, 62] (by decide))
  have Z6520 := (m.outerC [41, 47] (by decide))
  have Z6523 := (m.outerC [41, 55] (by decide))
  have Z6524 := (m.outerC [41, 59] (by decide))
  have Z6525 := (m.outerC [41, 61] (by decide))
  have Z6526 := (m.outerC [41, 62] (by decide))
  have Z6536 := (m.outerC [47, 55] (by decide))
  have Z6537 := (m.outerC [47, 59] (by decide))
  have Z6538 := (m.outerC [47, 61] (by decide))
  have Z6539 := (m.outerC [47, 62] (by decide))
  have Z6549 := (m.outerC [55, 59] (by decide))
  have Z6550 := (m.outerC [55, 61] (by decide))
  have Z6551 := (m.outerC [55, 62] (by decide))
  have Z6552 := (m.outerC [59, 61] (by decide))
  have Z6553 := (m.outerC [59, 62] (by decide))
  have Z6554 := (m.outerC [61, 62] (by decide))
  intro h3 h5 h9 h45 h50 h53 h57 h67 h69 h73 h81 h106 h109 h115 h117 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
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
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u33 := Z3893
  have u97 := Z3894
  have u107 := (R (R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u106 106) u109 109) u121 121)
  have u43 := (R u107 Z2170 107)
  have u99 := (R u115 (R u107 (R u67 Z1830 67) 107) 115)
  have good : Claims4 f s61210 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3273,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z883,(R Z5924 u106 106),Z883,Z883⟩,Z1520,Z2342⟩,⟨⟨Z300,Z3385,Z300,Z300⟩,⟨Z1143,(R (R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1143,Z1143⟩,Z1620,(R u50 (R u49 Z2527 49) 50)⟩,⟨⟨(R u67 Z543 67),Z3568,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1241,(R (R (R (R (R (R (R (R (R (R (R (R Z6425 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1241,Z1241⟩,Z1924,Z2823⟩,⟨⟨Z747,Z3753,Z747,Z747⟩,⟨Z1416,(R (R (R (R (R (R (R (R (R (R (R (R Z6518 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1416,Z1416⟩,Z2062,Z3073⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3295,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z941,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6266 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z941,Z941⟩,Z1543,(R (R Z2380 u106 106) u109 109)⟩,⟨⟨Z346,Z3433,Z346,Z346⟩,⟨Z1177,(R (R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1177,Z1177⟩,Z1651,(R u50 Z2641 50)⟩,⟨⟨Z589,Z3620,Z589,Z589⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,(R u101 Z1956 101),Z2863⟩,⟨⟨Z777,Z3811,Z777,Z777⟩,Z1432,Z2081,Z3103⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3311,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1012,(R (R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1012,Z1012⟩,Z1563,(R u107 Z2426 107)⟩,⟨⟨Z387,Z3473,Z387,Z387⟩,⟨Z1204,(R (R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1204,Z1204⟩,(R u50 Z1743 50),Z2672⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),Z3670,(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,⟨Z1347,(R (R (R (R (R (R (R (R (R (R (R (R Z6470 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1347,Z1347⟩,(R u37 Z1993 37),Z2958⟩,⟨⟨Z793,Z3850,Z793,Z793⟩,Z1453,(R u107 (R u105 Z2200 105) 107),Z3206⟩⟩,⟨⟨⟨Z261,Z3332,Z261,Z261⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z1599,Z2464⟩,⟨⟨Z474,Z3528,Z474,Z474⟩,⟨Z1220,(R (R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1220,Z1220⟩,Z1859,Z2776⟩,⟨⟨Z697,Z3703,Z697,Z697⟩,⟨Z1377,(R (R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1377,Z1377⟩,Z2041,(R (R (R Z3023 u43 43) u51 51) u57 57)⟩,⟨⟨Z813,Z3869,Z813,Z813⟩,Z1486,(R Z2244 u43 43),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3277,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,(R Z6142 u106 106),Z897,Z897⟩,Z1526,Z2346⟩,⟨⟨Z320,Z3394,Z320,Z320⟩,⟨Z1147,(R (R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1147,Z1147⟩,Z1627,(R u50 (R u49 Z2531 49) 50)⟩,⟨⟨(R u107 (R u67 Z547 67) 107),Z3586,(R u107 (R u67 Z547 67) 107),(R u107 (R u67 Z547 67) 107)⟩,⟨Z1245,(R (R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1245,Z1245⟩,(R u37 Z1928 37),Z2833⟩,⟨⟨Z752,Z3760,Z752,Z752⟩,⟨Z1420,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6525 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1420,Z1420⟩,Z2066,Z3077⟩⟩,⟨⟨⟨Z152,Z3299,Z152,Z152⟩,⟨(R u67 Z968 67),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6272 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z968 67),(R u67 Z968 67)⟩,Z1550,Z2392⟩,⟨⟨Z356,Z3439,Z356,Z356⟩,⟨Z1184,(R (R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1184,Z1184⟩,Z1662,Z2645⟩,⟨⟨Z608,Z3647,Z608,Z608⟩,⟨Z1321,(R (R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1321,Z1321⟩,(R u101 Z1960 101),Z2875⟩,⟨⟨Z781,Z3818,Z781,Z781⟩,Z1441,(R u41 Z2119 41),Z3135⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3317,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1032,(R (R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1032,Z1032⟩,Z1574,Z2435⟩,⟨⟨Z397,Z3505,Z397,Z397⟩,⟨Z1208,(R (R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1208,Z1208⟩,(R u50 Z1747 50),(R u50 Z2745 50)⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z3679,(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,⟨Z1351,(R (R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1351,Z1351⟩,(R u101 Z2007 101),Z2962⟩,⟨⟨Z797,Z3856,Z797,Z797⟩,Z1457,(R u107 (R Z2221 u99 99) 107),Z3210⟩⟩,⟨⟨⟨Z265,Z3336,Z265,Z265⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1603,Z2471⟩,⟨⟨Z478,Z3534,Z478,Z478⟩,⟨Z1229,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6410 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1229,Z1229⟩,Z1863,(R (R Z2783 u114 114) u117 117)⟩,⟨⟨Z719,Z3710,Z719,Z719⟩,⟨Z1382,(R (R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1382,Z1382⟩,Z2045,(R u115 (R u107 Z3033 107) 115)⟩,⟨⟨Z817,Z3879,Z817,Z817⟩,Z1503,(R u107 Z2255 107),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3281,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u50 Z901 50),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6258 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u50 Z901 50),(R u50 Z901 50)⟩,Z1532,(R Z2351 u45 45)⟩,⟨⟨(R u67 Z331 67),Z3417,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1166,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6356 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1166,Z1166⟩,Z1640,(R u115 (R u113 Z2605 113) 115)⟩,⟨⟨(R u107 Z557 107),Z3603,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1249,(R (R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1249,Z1249⟩,(R u37 Z1933 37),Z2844⟩,⟨⟨Z760,Z3764,Z760,Z760⟩,⟨Z1424,(R (R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1424,Z1424⟩,Z2070,Z3095⟩⟩,⟨⟨⟨Z156,Z3303,Z156,Z156⟩,⟨(R u115 (R u67 Z972 67) 115),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6278 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 (R u67 Z972 67) 115),(R u115 (R u67 Z972 67) 115)⟩,Z1555,(R (R Z2405 u43 43) u45 45)⟩,⟨⟨Z368,Z3452,Z368,Z368⟩,⟨Z1196,(R (R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1196,Z1196⟩,Z1670,(R Z2653 u51 51)⟩,⟨⟨Z612,Z3654,Z612,Z612⟩,⟨Z1333,(R (R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1333,Z1333⟩,(R u37 Z1979 37),Z2887⟩,⟨⟨Z785,Z3826,Z785,Z785⟩,Z1445,(R u41 Z2123 41),Z3158⟩⟩,⟨⟨⟨Z185,Z3321,Z185,Z185⟩,⟨Z1036,(R (R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1036,Z1036⟩,Z1580,Z2451⟩,⟨⟨Z402,Z3510,Z402,Z402⟩,⟨Z1212,(R (R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1212,Z1212⟩,(R u50 Z1751 50),Z2749⟩,⟨⟨Z684,Z3686,Z684,Z684⟩,⟨Z1355,(R (R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1355,Z1355⟩,(R Z2028 u99 99),(R Z2969 u57 57)⟩,⟨⟨Z805,Z3860,Z805,Z805⟩,Z1461,Z2236,Z3232⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3341,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1111,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6336 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1111,Z1111⟩,Z1607,Z2484⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),Z3543,(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R Z507 u66 66) u73 73) u106 106)⟩,⟨Z1233,(R (R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1233,Z1233⟩,(R Z1886 u99 99),Z2797⟩,⟨⟨Z723,Z3725,Z723,Z723⟩,⟨Z1407,(R (R (R (R (R (R (R (R (R (R (R (R Z6507 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1407,Z1407⟩,Z2049,(R u115 Z3043 115)⟩,⟨⟨Z821,Z3886,Z821,Z821⟩,Z1508,(R u107 Z2259 107),Z3265⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3291,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6262 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z1536,Z2370⟩,⟨⟨Z336,Z3427,Z336,Z336⟩,⟨Z1171,(R (R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1171,Z1171⟩,Z1647,(R u115 (R Z2626 u99 99) 115)⟩,⟨⟨Z582,Z3616,Z582,Z582⟩,⟨Z1255,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6441 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1255,Z1255⟩,(R u101 Z1952 101),Z2857⟩,⟨⟨Z772,Z3782,Z772,Z772⟩,⟨Z1428,(R (R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1428,Z1428⟩,Z2074,Z3099⟩⟩,⟨⟨⟨Z160,Z3307,Z160,Z160⟩,⟨(R u115 (R u67 Z982 67) 115),(R (R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 (R u67 Z982 67) 115),(R u115 (R u67 Z982 67) 115)⟩,Z1559,(R u107 Z2415 107)⟩,⟨⟨Z376,Z3464,Z376,Z376⟩,⟨Z1200,(R (R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1200,Z1200⟩,Z1675,(R u115 Z2662 115)⟩,⟨⟨Z616,Z3661,Z616,Z616⟩,⟨Z1343,(R (R (R (R (R (R (R (R (R (R (R (R Z6464 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1343,Z1343⟩,(R u37 Z1989 37),Z2891⟩,⟨⟨Z789,Z3830,Z789,Z789⟩,Z1449,(R u41 Z2127 41),Z3178⟩⟩,⟨⟨⟨Z247,Z3327,Z247,Z247⟩,⟨Z1040,(R (R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1040,Z1040⟩,Z1589,Z2458⟩,⟨⟨Z459,Z3517,Z459,Z459⟩,⟨Z1216,(R (R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1216,Z1216⟩,(R (R (R (R Z1808 u3 3) u33 33) u43 43) u51 51),(R u50 Z2753 50)⟩,⟨⟨Z691,Z3696,Z691,Z691⟩,⟨Z1360,(R (R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1360,Z1360⟩,Z2037,(R (R (R Z2997 u106 106) u114 114) u121 121)⟩,⟨⟨Z809,Z3864,Z809,Z809⟩,Z1466,Z2240,Z3236⟩⟩,⟨⟨⟨Z293,Z3375,Z293,Z293⟩,⟨Z1121,(R (R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1121,Z1121⟩,Z1615,(R u50 (R u49 Z2523 49) 50)⟩,⟨⟨Z518,Z3559,Z518,Z518⟩,⟨Z1237,(R (R (R (R (R (R (R (R (R (R (R (R Z6421 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1237,Z1237⟩,(R u37 Z1892 37),(R u115 Z2818 115)⟩,⟨⟨Z736,Z3745,Z736,Z736⟩,⟨Z1412,(R (R (R (R (R (R (R (R (R (R (R (R Z6512 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1412,Z1412⟩,Z2053,Z3056⟩,⟨⟨Z825,Z5453,Z825,Z825⟩,Z1512,(R Z2275 u106 106),Z3269⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3274,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,(R Z6045 u106 106),Z894,Z894⟩,Z1521,Z2343⟩,⟨⟨Z308,Z3386,Z308,Z308⟩,⟨Z1144,(R (R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1144,Z1144⟩,Z1622,(R u50 (R u49 Z2528 49) 50)⟩,⟨⟨Z544,Z3569,Z544,Z544⟩,⟨Z1242,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6426 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1242,Z1242⟩,(R u37 Z1925 37),(R u115 Z2830 115)⟩,⟨⟨Z748,Z3756,Z748,Z748⟩,⟨Z1417,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6520 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1417,Z1417⟩,Z2063,Z3074⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3296,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6267 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z1544,Z2382⟩,⟨⟨(R Z350 u69 69),Z3434,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1178,(R (R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1178,Z1178⟩,Z1659,(R u50 Z2642 50)⟩,⟨⟨Z590,Z3642,Z590,Z590⟩,⟨Z1307,(R (R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1307,Z1307⟩,(R u101 Z1957 101),Z2864⟩,⟨⟨Z778,Z3813,Z778,Z778⟩,Z1433,Z2082,Z3104⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3312,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1013,(R (R (R (R (R (R (R (R (R (R (R (R Z6310 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1013,Z1013⟩,Z1564,(R u107 Z2427 107)⟩,⟨⟨Z388,Z3498,Z388,Z388⟩,⟨Z1205,(R (R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1205,Z1205⟩,Z1744,Z2674⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),Z3672,(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,⟨Z1348,(R (R (R (R (R (R (R (R (R (R (R (R Z6473 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1348,Z1348⟩,Z2002,Z2959⟩,⟨⟨Z794,Z3852,Z794,Z794⟩,Z1454,(R u107 (R u105 Z2208 105) 107),Z3207⟩⟩,⟨⟨⟨Z262,Z3333,Z262,Z262⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z1600,Z2465⟩,⟨⟨Z475,Z3530,Z475,Z475⟩,⟨Z1221,(R (R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1221,Z1221⟩,Z1860,Z2780⟩,⟨⟨Z702,Z3704,Z702,Z702⟩,⟨Z1379,(R (R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1379,Z1379⟩,Z2042,(R (R (R Z3025 u43 43) u51 51) u57 57)⟩,⟨⟨Z814,Z3874,Z814,Z814⟩,Z1492,(R Z2245 u43 43),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3278,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u50 Z898 50),Z6152,(R u50 Z898 50),(R u50 Z898 50)⟩,Z1528,Z2347⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3395,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1148,(R (R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1148,Z1148⟩,Z1628,(R u50 Z2548 50)⟩,⟨⟨(R u107 Z548 107),Z3591,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1246,(R (R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1246,Z1246⟩,(R u37 Z1929 37),(R Z2837 u117 117)⟩,⟨⟨Z754,Z3761,Z754,Z754⟩,⟨Z1421,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6526 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1421,Z1421⟩,Z2067,Z3078⟩⟩,⟨⟨⟨Z153,Z3300,Z153,Z153⟩,⟨(R u115 Z969 115),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6275 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 Z969 115),(R u115 Z969 115)⟩,Z1551,Z2402⟩,⟨⟨Z357,Z3441,Z357,Z357⟩,⟨Z1188,(R (R (R (R (R (R (R (R (R (R (R (R Z6373 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1188,Z1188⟩,Z1663,Z2646⟩,⟨⟨Z609,Z3651,Z609,Z609⟩,⟨Z1328,(R (R (R (R (R (R (R (R (R (R (R (R Z6454 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1328,Z1328⟩,Z1976,Z2881⟩,⟨⟨Z782,Z3820,Z782,Z782⟩,Z1442,(R u41 Z2120 41),(R (R (R Z3152 u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3318,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1033,(R (R (R (R (R (R (R (R (R (R (R (R Z6314 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1033,Z1033⟩,Z1577,Z2438⟩,⟨⟨Z398,Z3506,Z398,Z398⟩,⟨Z1209,(R (R (R (R (R (R (R (R (R (R (R (R Z6392 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1209,Z1209⟩,(R u50 Z1748 50),(R u50 Z2746 50)⟩,⟨⟨Z671,Z3680,Z671,Z671⟩,⟨Z1352,(R (R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1352,Z1352⟩,(R u101 Z2017 101),(R u50 Z2963 50)⟩,⟨⟨Z798,Z3857,Z798,Z798⟩,Z1458,Z2223,Z3211⟩⟩,⟨⟨⟨Z266,Z3337,Z266,Z266⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1604,Z2477⟩,⟨⟨Z479,Z3536,Z479,Z479⟩,⟨Z1230,(R (R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1230,Z1230⟩,Z1882,Z2787⟩,⟨⟨Z720,Z3712,Z720,Z720⟩,⟨Z1385,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6501 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1385,Z1385⟩,Z2046,(R u115 Z3034 115)⟩,⟨⟨Z818,Z3880,Z818,Z818⟩,Z1505,(R u107 Z2256 107),Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3282,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u50 Z902 50),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6259 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u50 Z902 50),(R u50 Z902 50)⟩,Z1533,(R Z2353 u45 45)⟩,⟨⟨(R u67 Z332 67),Z3422,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1167,(R (R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1167,Z1167⟩,Z1641,(R u115 (R u113 Z2612 113) 115)⟩,⟨⟨(R u107 (R u67 Z558 67) 107),Z3613,(R u107 (R u67 Z558 67) 107),(R u107 (R u67 Z558 67) 107)⟩,⟨Z1250,(R (R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1250,Z1250⟩,(R u37 Z1934 37),Z2854⟩,⟨⟨Z764,Z3776,Z764,Z764⟩,⟨Z1425,(R (R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1425,Z1425⟩,Z2071,Z3096⟩⟩,⟨⟨⟨Z157,Z3304,Z157,Z157⟩,⟨(R u67 Z979 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z979 67),(R u67 Z979 67)⟩,Z1556,(R (R Z2408 u43 43) u45 45)⟩,⟨⟨Z370,Z3455,Z370,Z370⟩,⟨Z1197,(R (R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1197,Z1197⟩,Z1672,(R u115 Z2659 115)⟩,⟨⟨Z613,Z3656,Z613,Z613⟩,⟨Z1335,(R (R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1335,Z1335⟩,(R u37 Z1980 37),Z2888⟩,⟨⟨Z786,Z3827,Z786,Z786⟩,Z1446,(R u41 Z2124 41),Z3172⟩⟩,⟨⟨⟨Z186,Z3322,Z186,Z186⟩,⟨Z1037,(R (R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1037,Z1037⟩,Z1581,Z2455⟩,⟨⟨Z403,Z3512,Z403,Z403⟩,⟨Z1213,(R (R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1213,Z1213⟩,(R (R (R Z1780 u66 66) u97 97) u114 114),Z2750⟩,⟨⟨Z685,Z3688,Z685,Z685⟩,⟨Z1356,(R (R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1356,Z1356⟩,Z2030,Z2985⟩,⟨⟨Z806,Z3861,Z806,Z806⟩,Z1462,Z2237,Z3233⟩⟩,⟨⟨⟨Z287,Z3351,Z287,Z287⟩,⟨Z1115,(R (R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1115,Z1115⟩,Z1608,Z2485⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z3547,(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,⟨Z1234,(R (R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1234,Z1234⟩,(R Z1887 u99 99),Z2807⟩,⟨⟨Z724,Z3726,Z724,Z724⟩,⟨Z1408,(R (R (R (R (R (R (R (R (R (R (R (R Z6508 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1408,Z1408⟩,Z2050,(R u107 Z3044 107)⟩,⟨⟨Z822,Z5014,Z822,Z822⟩,Z1509,Z2266,Z3266⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3292,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6263 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z1537,Z2371⟩,⟨⟨(R u67 Z343 67),Z3428,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1172,(R (R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1172,Z1172⟩,Z1648,Z2628⟩,⟨⟨Z586,Z3617,Z586,Z586⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u101 Z1953 101),Z2858⟩,⟨⟨Z773,Z3783,Z773,Z773⟩,⟨Z1429,(R (R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1429,Z1429⟩,Z2075,Z3100⟩⟩,⟨⟨⟨Z161,Z3308,Z161,Z161⟩,⟨Z989,(R (R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z989,Z989⟩,Z1560,Z2417⟩,⟨⟨Z377,Z3465,Z377,Z377⟩,⟨Z1201,(R (R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1201,Z1201⟩,Z1677,(R u115 Z2663 115)⟩,⟨⟨Z617,Z3663,Z617,Z617⟩,⟨Z1344,(R (R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1344,Z1344⟩,(R u37 Z1990 37),Z2892⟩,⟨⟨Z790,Z3831,Z790,Z790⟩,Z1450,Z2143,Z3184⟩⟩,⟨⟨⟨Z258,Z3328,Z258,Z258⟩,⟨Z1041,(R (R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1041,Z1041⟩,Z1590,Z2459⟩,⟨⟨Z470,Z3521,Z470,Z470⟩,⟨Z1217,(R (R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1217,Z1217⟩,(R (R (R (R Z1810 u3 3) u33 33) u43 43) u51 51),(R Z2758 u53 53)⟩,⟨⟨Z692,Z3697,Z692,Z692⟩,⟨Z1365,(R (R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1365,Z1365⟩,Z2038,Z2999⟩,⟨⟨Z810,Z3865,Z810,Z810⟩,Z1473,Z2241,Z3239⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3376,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1127,(R (R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1127,Z1127⟩,Z1616,(R u50 (R u49 Z2524 49) 50)⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),Z3560,(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,⟨Z1238,(R (R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1238,Z1238⟩,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),(R u115 Z2819 115)⟩,⟨⟨Z737,Z3746,Z737,Z737⟩,⟨Z1413,(R (R (R (R (R (R (R (R (R (R (R (R Z6515 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1413,Z1413⟩,Z2054,Z3063⟩,⟨⟨Z826,Z5518,Z826,Z826⟩,Z1514,Z2329,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3275,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,Z6050,Z895,Z895⟩,Z1522,Z2344⟩,⟨⟨Z309,Z3392,Z309,Z309⟩,⟨Z1145,(R (R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1145,Z1145⟩,Z1623,(R u50 (R u49 Z2529 49) 50)⟩,⟨⟨(R u107 Z545 107),Z3570,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1243,(R (R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1243,Z1243⟩,(R u37 Z1926 37),(R u115 Z2831 115)⟩,⟨⟨Z749,Z3758,Z749,Z749⟩,⟨Z1418,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6523 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1418,Z1418⟩,Z2064,Z3075⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3297,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6269 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z1547,Z2390⟩,⟨⟨Z353,Z3436,Z353,Z353⟩,⟨Z1182,(R (R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1182,Z1182⟩,Z1660,(R u50 Z2643 50)⟩,⟨⟨Z591,Z3644,Z591,Z591⟩,⟨Z1318,(R (R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1318,Z1318⟩,(R u101 Z1958 101),Z2865⟩,⟨⟨Z779,Z3814,Z779,Z779⟩,Z1436,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u43 43) u45 45) u57 57),Z3105⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3313,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1014,(R (R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1014,Z1014⟩,Z1565,Z2428⟩,⟨⟨Z389,Z3500,Z389,Z389⟩,⟨Z1206,(R (R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1206,Z1206⟩,(R u50 Z1745 50),(R Z2680 u114 114)⟩,⟨⟨Z647,Z3674,Z647,Z647⟩,⟨Z1349,(R (R (R (R (R (R (R (R (R (R (R (R Z6474 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1349,Z1349⟩,(R u101 Z2005 101),(R u50 Z2960 50)⟩,⟨⟨Z795,Z3853,Z795,Z795⟩,Z1455,(R u107 (R u105 Z2209 105) 107),Z3208⟩⟩,⟨⟨⟨Z263,Z3334,Z263,Z263⟩,⟨Z1070,(R (R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1070,Z1070⟩,Z1601,Z2469⟩,⟨⟨Z476,Z3531,Z476,Z476⟩,⟨Z1222,(R (R (R (R (R (R (R (R (R (R (R (R Z6408 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1222,Z1222⟩,Z1861,(R (R Z2781 u114 114) u117 117)⟩,⟨⟨Z704,Z3706,Z704,Z704⟩,⟨Z1380,(R (R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1380,Z1380⟩,Z2043,(R u115 Z3030 115)⟩,⟨⟨Z815,Z3875,Z815,Z815⟩,Z1493,(R Z2248 u43 43),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3279,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u50 Z899 50),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6256 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u50 Z899 50),(R u50 Z899 50)⟩,Z1530,Z2348⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3397,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1161,(R (R (R (R (R (R (R (R (R (R (R (R Z6354 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1161,Z1161⟩,Z1629,(R u115 (R u113 Z2602 113) 115)⟩,⟨⟨(R u67 Z555 67),Z3599,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1247,(R (R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1247,Z1247⟩,(R u37 Z1931 37),Z2840⟩,⟨⟨Z758,Z3762,Z758,Z758⟩,⟨Z1422,(R (R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1422,Z1422⟩,Z2068,Z3085⟩⟩,⟨⟨⟨Z154,Z3301,Z154,Z154⟩,⟨(R u67 Z970 67),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6276 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z970 67),(R u67 Z970 67)⟩,Z1552,(R (R Z2403 u43 43) u45 45)⟩,⟨⟨Z361,Z3445,Z361,Z361⟩,⟨Z1190,(R (R (R (R (R (R (R (R (R (R (R (R Z6374 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1190,Z1190⟩,Z1668,Z2647⟩,⟨⟨Z610,Z3652,Z610,Z610⟩,⟨Z1329,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6455 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1329,Z1329⟩,Z1977,Z2883⟩,⟨⟨Z783,Z3821,Z783,Z783⟩,Z1443,(R u41 Z2121 41),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3319,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1034,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6315 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1034,Z1034⟩,Z1578,Z2449⟩,⟨⟨Z400,Z3508,Z400,Z400⟩,⟨Z1210,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6393 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1210,Z1210⟩,Z1749,(R u50 Z2747 50)⟩,⟨⟨Z679,Z3683,Z679,Z679⟩,⟨Z1353,(R (R (R (R (R (R (R (R (R (R (R (R Z6479 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1353,Z1353⟩,(R u101 Z2018 101),(R u50 Z2964 50)⟩,⟨⟨Z800,Z3858,Z800,Z800⟩,Z1459,Z2234,Z3222⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3338,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1095,(R (R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1095,Z1095⟩,Z1605,Z2482⟩,⟨⟨(R Z480 u9 9),Z3539,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1231,(R (R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1231,Z1231⟩,(R Z1884 u99 99),Z2795⟩,⟨⟨Z721,Z3713,Z721,Z721⟩,⟨Z1393,(R (R (R (R (R (R (R (R (R (R (R (R Z6503 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1393,Z1393⟩,Z2047,(R u107 Z3035 107)⟩,⟨⟨Z819,Z3881,Z819,Z819⟩,Z1506,(R u107 Z2257 107),Z3262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3283,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u50 Z903 50),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6260 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u50 Z903 50),(R u50 Z903 50)⟩,Z1534,(R Z2354 u45 45)⟩,⟨⟨(R u67 Z333 67),Z3424,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1169,(R (R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1169,Z1169⟩,Z1645,(R u115 (R u113 Z2614 113) 115)⟩,⟨⟨Z565,Z3614,Z565,Z565⟩,⟨Z1252,(R (R (R (R (R (R (R (R (R (R (R (R Z6439 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1252,Z1252⟩,Z1950,Z2855⟩,⟨⟨Z765,Z3778,Z765,Z765⟩,⟨Z1426,(R (R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1426,Z1426⟩,Z2072,Z3097⟩⟩,⟨⟨⟨Z158,Z3305,Z158,Z158⟩,⟨(R u115 Z980 115),(R (R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 Z980 115),(R u115 Z980 115)⟩,Z1557,(R u107 Z2413 107)⟩,⟨⟨Z374,Z3456,Z374,Z374⟩,⟨Z1198,(R (R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1198,Z1198⟩,Z1673,(R u115 Z2660 115)⟩,⟨⟨Z614,Z3658,Z614,Z614⟩,⟨Z1341,(R (R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1341,Z1341⟩,(R u37 Z1981 37),Z2889⟩,⟨⟨Z787,Z3828,Z787,Z787⟩,Z1447,(R u41 Z2125 41),Z3173⟩⟩,⟨⟨⟨Z187,Z3323,Z187,Z187⟩,⟨Z1038,(R (R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1038,Z1038⟩,Z1582,Z2456⟩,⟨⟨Z404,Z3514,Z404,Z404⟩,⟨Z1214,(R (R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1214,Z1214⟩,(R (R (R (R Z1781 u66 66) u97 97) u106 106) u114 114),(R u50 Z2751 50)⟩,⟨⟨Z686,Z3689,Z686,Z686⟩,⟨Z1357,(R (R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1357,Z1357⟩,Z2035,(R (R (R Z2993 u106 106) u114 114) u121 121)⟩,⟨⟨Z807,Z3862,Z807,Z807⟩,Z1464,Z2238,Z3234⟩⟩,⟨⟨⟨Z288,Z3372,Z288,Z288⟩,⟨Z1117,(R (R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1117,Z1117⟩,Z1609,Z2486⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z3550,(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨Z1235,(R (R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1235,Z1235⟩,(R Z1888 u99 99),(R (R Z2809 u51 51) u53 53)⟩,⟨⟨Z733,Z3727,Z733,Z733⟩,⟨Z1410,(R (R (R (R (R (R (R (R (R (R (R (R Z6509 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1410,Z1410⟩,Z2051,(R u115 (R u107 Z3045 107) 115)⟩,⟨⟨Z823,(R Z5070 u106 106),Z823,Z823⟩,Z1510,Z2267,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3293,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6264 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z1538,Z2375⟩,⟨⟨(R u67 Z344 67),Z3430,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1173,(R (R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1173,Z1173⟩,Z1649,(R u50 Z2639 50)⟩,⟨⟨Z587,Z3618,Z587,Z587⟩,⟨Z1281,(R (R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1281,Z1281⟩,(R u101 Z1954 101),Z2861⟩,⟨⟨Z775,Z3793,Z775,Z775⟩,⟨Z1430,(R (R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1430,Z1430⟩,Z2076,Z3101⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3309,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1010,(R (R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1010,Z1010⟩,Z1561,Z2418⟩,⟨⟨Z378,Z3467,Z378,Z378⟩,⟨Z1202,(R (R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1202,Z1202⟩,Z1731,(R u115 Z2664 115)⟩,⟨⟨Z618,Z3665,Z618,Z618⟩,⟨Z1345,(R (R (R (R (R (R (R (R (R (R (R (R Z6467 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1345,Z1345⟩,(R u37 Z1991 37),Z2946⟩,⟨⟨Z791,Z3832,Z791,Z791⟩,Z1451,(R u107 (R u105 Z2197 105) 107),Z3190⟩⟩,⟨⟨⟨Z259,Z3330,Z259,Z259⟩,⟨Z1042,(R (R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1042,Z1042⟩,Z1591,Z2460⟩,⟨⟨Z472,Z3525,Z472,Z472⟩,⟨Z1218,(R (R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1218,Z1218⟩,Z1837,Z2774⟩,⟨⟨Z693,Z3699,Z693,Z693⟩,⟨Z1368,(R (R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1368,Z1368⟩,Z2039,Z3006⟩,⟨⟨Z811,Z3866,Z811,Z811⟩,Z1475,Z2242,Z3240⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3378,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1131,(R (R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1131,Z1131⟩,Z1617,(R u50 (R u49 Z2525 49) 50)⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u43 43),Z3564,(R (R (R Z536 u3 3) u9 9) u43 43),(R (R (R Z536 u3 3) u9 9) u43 43)⟩,⟨Z1239,(R (R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1239,Z1239⟩,(R u101 Z1908 101),(R u115 Z2820 115)⟩,⟨⟨Z745,Z3749,Z745,Z745⟩,⟨Z1414,(R (R (R (R (R (R (R (R (R (R (R (R Z6516 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1414,Z1414⟩,Z2056,Z3065⟩,⟨⟨Z827,(R Z5530 u106 106),Z827,Z827⟩,Z1517,Z2340,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3276,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u50 Z896 50),(R Z6136 u106 106),(R u50 Z896 50),(R u50 Z896 50)⟩,Z1524,Z2345⟩,⟨⟨Z310,Z3393,Z310,Z310⟩,⟨Z1146,(R (R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1146,Z1146⟩,Z1625,(R u50 (R u49 Z2530 49) 50)⟩,⟨⟨(R u67 Z546 67),Z3572,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1244,(R (R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1244,Z1244⟩,(R u37 Z1927 37),(R u115 Z2832 115)⟩,⟨⟨Z750,Z3759,Z750,Z750⟩,⟨Z1419,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6524 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1419,Z1419⟩,Z2065,Z3076⟩⟩,⟨⟨⟨Z141,Z3298,Z141,Z141⟩,⟨Z967,(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6270 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z967,Z967⟩,Z1548,Z2391⟩,⟨⟨Z355,Z3437,Z355,Z355⟩,⟨Z1183,(R (R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1183,Z1183⟩,Z1661,(R u50 Z2644 50)⟩,⟨⟨Z602,Z3645,Z602,Z602⟩,⟨Z1319,(R (R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1319,Z1319⟩,(R u101 Z1959 101),Z2866⟩,⟨⟨Z780,Z3816,Z780,Z780⟩,Z1440,(R u41 Z2118 41),(R (R (R Z3130 u45 45) u53 53) u57 57)⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3315,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1015,(R (R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1015,Z1015⟩,Z1572,(R Z2432 u109 109)⟩,⟨⟨Z393,Z3501,Z393,Z393⟩,⟨Z1207,(R (R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1207,Z1207⟩,Z1746,Z2734⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z3677,(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,⟨Z1350,(R (R (R (R (R (R (R (R (R (R (R (R Z6476 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1350,Z1350⟩,(R u101 Z2006 101),(R u50 Z2961 50)⟩,⟨⟨Z796,Z3854,Z796,Z796⟩,Z1456,(R u107 (R u105 Z2212 105) 107),Z3209⟩⟩,⟨⟨⟨Z264,Z3335,Z264,Z264⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,Z1602,Z2470⟩,⟨⟨Z477,Z3533,Z477,Z477⟩,⟨Z1228,(R (R (R (R (R (R (R (R (R (R (R (R Z6409 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1228,Z1228⟩,Z1862,(R (R Z2782 u114 114) u117 117)⟩,⟨⟨Z718,Z3708,Z718,Z718⟩,⟨Z1381,(R (R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1381,Z1381⟩,Z2044,(R u107 Z3031 107)⟩,⟨⟨Z816,Z3876,Z816,Z816⟩,Z1498,(R u107 Z2254 107),Z3251⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3280,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z900,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6257 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z900,Z900⟩,Z1531,Z2349⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3399,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1164,(R (R (R (R (R (R (R (R (R (R (R (R Z6355 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1164,Z1164⟩,Z1639,(R u115 (R u113 Z2603 113) 115)⟩,⟨⟨(R u107 (R u67 Z556 67) 107),Z3601,(R u107 (R u67 Z556 67) 107),(R u107 (R u67 Z556 67) 107)⟩,⟨Z1248,(R (R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1248,Z1248⟩,(R u37 Z1932 37),Z2842⟩,⟨⟨Z759,Z3763,Z759,Z759⟩,⟨Z1423,(R (R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1423,Z1423⟩,Z2069,Z3092⟩⟩,⟨⟨⟨Z155,Z3302,Z155,Z155⟩,⟨(R u115 Z971 115),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6277 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 Z971 115),(R u115 Z971 115)⟩,Z1553,(R (R Z2404 u43 43) u45 45)⟩,⟨⟨Z367,Z3447,Z367,Z367⟩,⟨Z1194,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6375 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1194,Z1194⟩,Z1669,Z2648⟩,⟨⟨Z611,Z3653,Z611,Z611⟩,⟨Z1331,(R (R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1331,Z1331⟩,(R u37 Z1978 37),Z2885⟩,⟨⟨Z784,Z3823,Z784,Z784⟩,Z1444,(R u41 Z2122 41),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z184,Z3320,Z184,Z184⟩,⟨Z1035,(R (R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1035,Z1035⟩,Z1579,Z2450⟩,⟨⟨Z401,Z3509,Z401,Z401⟩,⟨Z1211,(R (R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1211,Z1211⟩,(R u50 Z1750 50),Z2748⟩,⟨⟨Z682,Z3684,Z682,Z682⟩,⟨Z1354,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6480 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1354,Z1354⟩,(R u101 Z2019 101),(R u50 Z2966 50)⟩,⟨⟨Z804,Z3859,Z804,Z804⟩,Z1460,Z2235,Z3230⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3339,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1099,(R (R (R (R (R (R (R (R (R (R (R (R Z6335 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1099,Z1099⟩,Z1606,Z2483⟩,⟨⟨Z497,Z3540,Z497,Z497⟩,⟨Z1232,(R (R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1232,Z1232⟩,(R Z1885 u99 99),Z2796⟩,⟨⟨Z722,Z3715,Z722,Z722⟩,⟨Z1404,(R (R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1404,Z1404⟩,Z2048,(R u115 (R u107 Z3042 107) 115)⟩,⟨⟨Z820,Z3884,Z820,Z820⟩,Z1507,(R u107 Z2258 107),Z3264⟩⟩⟩,⟨⟨⟨⟨Z61,Z3284,Z61,Z61⟩,⟨Z920,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6261 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z920,Z920⟩,Z1535,Z2369⟩,⟨⟨Z334,Z3425,Z334,Z334⟩,⟨Z1170,(R (R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1170,Z1170⟩,Z1646,(R u115 (R u113 Z2616 113) 115)⟩,⟨⟨Z577,Z3615,Z577,Z577⟩,⟨Z1254,(R (R (R (R (R (R (R (R (R (R (R (R Z6440 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1254,Z1254⟩,(R u101 Z1951 101),Z2856⟩,⟨⟨Z766,Z3780,Z766,Z766⟩,⟨Z1427,(R (R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1427,Z1427⟩,Z2073,Z3098⟩⟩,⟨⟨⟨Z159,Z3306,Z159,Z159⟩,⟨(R u115 (R u67 Z981 67) 115),(R (R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 (R u67 Z981 67) 115),(R u115 (R u67 Z981 67) 115)⟩,Z1558,(R u107 Z2414 107)⟩,⟨⟨Z375,Z3460,Z375,Z375⟩,⟨Z1199,(R (R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1199,Z1199⟩,Z1674,(R u115 Z2661 115)⟩,⟨⟨Z615,Z3660,Z615,Z615⟩,⟨Z1342,(R (R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1342,Z1342⟩,(R u37 Z1988 37),Z2890⟩,⟨⟨Z788,Z3829,Z788,Z788⟩,Z1448,(R u41 Z2126 41),Z3174⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3325,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1039,(R (R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1039,Z1039⟩,Z1588,Z2457⟩,⟨⟨Z405,Z3515,Z405,Z405⟩,⟨Z1215,(R (R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1215,Z1215⟩,(R (R (R (R Z1782 u66 66) u97 97) u106 106) u114 114),(R u50 Z2752 50)⟩,⟨⟨Z687,Z3690,Z687,Z687⟩,⟨Z1359,(R (R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1359,Z1359⟩,Z2036,(R (R (R Z2996 u106 106) u114 114) u121 121)⟩,⟨⟨Z808,Z3863,Z808,Z808⟩,Z1465,Z2239,Z3235⟩⟩,⟨⟨⟨Z289,Z3373,Z289,Z289⟩,⟨Z1118,(R (R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1118,Z1118⟩,Z1611,Z2487⟩,⟨⟨Z512,Z3553,Z512,Z512⟩,⟨Z1236,(R (R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1236,Z1236⟩,Z1889,(R (R Z2813 u51 51) u53 53)⟩,⟨⟨Z735,Z3742,Z735,Z735⟩,⟨Z1411,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6510 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1411,Z1411⟩,Z2052,Z3052⟩,⟨⟨Z824,Z5078,Z824,Z824⟩,Z1511,Z2268,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3294,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z936,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6265 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,Z1539,(R (R Z2376 u106 106) u109 109)⟩,⟨⟨(R u67 Z345 67),Z3432,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1174,(R (R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1174,Z1174⟩,Z1650,(R u50 Z2640 50)⟩,⟨⟨Z588,Z3619,Z588,Z588⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,(R u101 Z1955 101),Z2862⟩,⟨⟨Z776,Z3810,Z776,Z776⟩,⟨Z1431,(R (R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1431,Z1431⟩,Z2077,Z3102⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3310,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1011,(R (R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1011,Z1011⟩,Z1562,(R u107 Z2425 107)⟩,⟨⟨Z379,Z3472,Z379,Z379⟩,⟨Z1203,(R (R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1203,Z1203⟩,Z1742,Z2671⟩,⟨⟨Z621,Z3666,Z621,Z621⟩,⟨Z1346,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6468 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1346,Z1346⟩,(R u37 Z1992 37),(R u50 Z2957 50)⟩,⟨⟨Z792,Z3842,Z792,Z792⟩,Z1452,(R u107 (R u105 Z2199 105) 107),Z3205⟩⟩,⟨⟨⟨Z260,Z3331,Z260,Z260⟩,⟨Z1044,(R (R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1044,Z1044⟩,Z1592,Z2461⟩,⟨⟨Z473,Z3527,Z473,Z473⟩,⟨Z1219,(R (R (R (R (R (R (R (R (R (R (R (R Z6405 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1219,Z1219⟩,Z1858,Z2775⟩,⟨⟨Z694,Z3701,Z694,Z694⟩,⟨Z1376,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6491 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1376,Z1376⟩,Z2040,(R (R (R Z3020 u43 43) u51 51) u57 57)⟩,⟨⟨Z812,Z3868,Z812,Z812⟩,Z1476,Z2243,Z3244⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3380,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1142,(R (R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1142,Z1142⟩,Z1618,(R u50 (R u49 Z2526 49) 50)⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),Z3566,(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,⟨Z1240,(R (R (R (R (R (R (R (R (R (R (R (R Z6424 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1240,Z1240⟩,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2821⟩,⟨⟨Z746,Z3750,Z746,Z746⟩,⟨Z1415,(R (R (R (R (R (R (R (R (R (R (R (R Z6517 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1415,Z1415⟩,Z2061,Z3067⟩,⟨⟨Z828,(R Z5650 u106 106),Z828,Z828⟩,Z1519,Z2341,Z3272⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p61210 ok61210)
