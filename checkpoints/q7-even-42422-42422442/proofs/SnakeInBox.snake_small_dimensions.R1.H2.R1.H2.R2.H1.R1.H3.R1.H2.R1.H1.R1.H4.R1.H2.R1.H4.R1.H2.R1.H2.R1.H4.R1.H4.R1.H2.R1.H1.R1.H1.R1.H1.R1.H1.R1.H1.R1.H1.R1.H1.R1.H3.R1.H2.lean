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
private def s30252 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131948912361476) (lf 286725) (lf 286725)) (lf 8707709976289488486564) (lf 1695949) (lf 9445854497302006923448)) (node (node (lf 43433863667727) (lf 1116976278524936216) (lf 43433863667727) (lf 43433863667727)) (lf 1378133375436873762) (lf 2023623) (lf 141303419248833)) (node (node (lf 155035032076315) (lf 927837185984806946) (lf 155035032076315) (lf 155035032076315)) (lf 136901614280873) (lf 1153045214564909216) (lf 3457327)) (node (node (lf 123708011454621) (lf 1117005965339246626) (lf 123708011454621) (lf 123708011454621)) (lf 69823216672815) (lf 62129856897071) (lf 3490145))) (node (node (node (lf 1237135) (lf 95660598902788) (lf 1237135) (lf 1237135)) (lf 7010555477762724118670) (lf 647239) (lf 115457138711704186634747966)) (node (node (lf 97317584773257) (lf 756691601501470750) (lf 97317584773257) (lf 97317584773257)) (lf 9002857885867424645268) (lf 16711885001) (lf 3383707)) (node (node (lf 121506840682637) (lf 1080962874132037666) (lf 121506840682637) (lf 121506840682637)) (lf 138001528610995) (lf 7986815079) (lf 3522871)) (node (node (lf 10773132750418941878306) (lf 138546787434530) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1581121) (lf 8657969201) (lf 3375473))) (node (node (node (lf 9740205152083120300036) (lf 756683904920076304) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 35737416605713) (lf 7583932489) (lf 70927023808577)) (node (node (lf 46732801122309) (lf 810740295393411106) (lf 46732801122309) (lf 46732801122309)) (lf 31339772813337) (lf 139103322218701) (lf 3424537)) (node (node (lf 35736342749213) (lf 102260219002914) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311901) (lf 66527500509225) (lf 3260743)) (node (lf 57728186064937) (lf 141300197695665) (lf 1675407239156768820) (lf 3187075))) (node (node (node (lf 42333143965709) (lf 702645107035439128) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849681) (lf 7852466261) (lf 141304359002305)) (node (node (lf 1253401) (lf 864785690750451746) (lf 1253401) (lf 1253401)) (lf 66524816023577) (lf 140202833862863) (lf 3408169)) (node (node (lf 53330676293657) (lf 1008916274136809506) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472861) (lf 62129722466349) (lf 3277139)) (node (lf 1342104577746755618) (lf 179227241070663) (lf 139654621749430) (lf 1144001175226662916)))) (node (node (node (node (lf 2483101701) (lf 9371729701549977747484) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488437388) (lf 761933) (lf 207816020156474)) (node (node (lf 13892722831) (lf 774704900767760412) (lf 13892722831) (lf 13892722831)) (lf 1482805) (lf 53332287332425) (lf 3227907)) (node (node (lf 85835946946058649289785356) (lf 1080959575597105186) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 136902151184537) (lf 1941737) (lf 3227955)) (node (node (lf 123708011454609) (lf 6845792290) (lf 123708011454609) (lf 123708011454609)) (lf 106115691405487) (lf 69826438291503) (lf 3228003))) (node (node (node (lf 1630375) (lf 112155286585348) (lf 1630375) (lf 1630375)) (lf 26941189365801) (lf 7449731087) (lf 141304358953199)) (node (node (lf 792721505079378056) (lf 900806791724810270) (lf 792721505079378056) (lf 792721505079378056)) (lf 93696104730989123407757334) (lf 136903761928345) (lf 3326221)) (node (node (lf 8117414157133615939724) (lf 900819985864507426) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1548349) (lf 7986798631) (lf 3506491)) (node (node (lf 12148088997) (lf 1144046255204073506) (lf 12148088997) (lf 12148088997)) (lf 96718788228421268288241696) (lf 141303419363505) (lf 3482023))) (node (node (node (lf 13490069641) (lf 819734300642787344) (lf 13490069641) (lf 13490069641)) (lf 62125695639569) (lf 7583932433) (lf 70926889590897)) (node (node (lf 12080873621) (lf 900812289282998306) (lf 12080873621) (lf 12080873621)) (lf 66524816023607) (lf 123160135041180) (lf 3162395)) (node (node (lf 53328528793625) (lf 918839882200645666) (lf 53328528793625) (lf 53328528793625)) (lf 68723570745373) (lf 16175145161) (lf 3457353)) (node (lf 89464347826474012186542088) (lf 9445602264933595545760) (lf 16712114357) (lf 3416479))) (node (node (node (lf 42334217674757) (lf 783709901133463576) (lf 42334217674757) (lf 42334217674757)) (lf 106114751766673) (lf 6241820693) (lf 141304358904033)) (node (node (lf 84628054252200188107210760) (lf 94563637493794) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107974297) (lf 14966972575) (lf 3522857)) (node (node (lf 106113677910173) (lf 1135017065582231586) (lf 106113677910173) (lf 106113677910173)) (lf 139100905906333) (lf 16980517101) (lf 3473749)) (node (lf 12483674283) (lf 1695943) (lf 113643749955258445950812216) (lf 95664357097476)))) (node (node (node (node (lf 2483200005) (lf 123152148201556) (lf 2483200005) (lf 2483200005)) (lf 91277957943850287122137102) (lf 7315496973) (lf 114852675792889672658288700)) (node (node (lf 11745353871) (lf 900805692213182492) (lf 11745353871) (lf 11745353871)) (lf 93091568025198314593337380) (lf 48933972287513) (lf 3424517)) (node (node (lf 85837127663781805736230924) (lf 819754091852234786) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33539064487979) (lf 2007277) (lf 3391797)) (node (node (lf 319523) (lf 139646433132578) (lf 319523) (lf 319523)) (lf 140200686117047) (lf 140203907735727) (lf 3424615))) (node (node (node (lf 22541129293829) (lf 6845382660) (lf 22541129293829) (lf 22541129293829)) (lf 35737416622121) (lf 1071978770998018190) (lf 9445881518900173848766)) (node (node (lf 29139004497941) (lf 1008893184392314910) (lf 29139004497941) (lf 29139004497941)) (lf 7010591510958326464662) (lf 68725987057749) (lf 3408145)) (node (node (lf 52229017165847) (lf 1008906378532012066) (lf 52229017165847) (lf 52229017165847)) (lf 68723570860085) (lf 66528037642343) (lf 3408193)) (node (lf 56628003282983) (lf 106115691389105) (lf 1153054011731837104) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 927820693310291984) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783085) (lf 7584096273) (lf 70926889394241)) (node (node (lf 10671562903) (lf 1008898681950502946) (lf 10671562903) (lf 10671562903)) (lf 35737953542185) (lf 53332689936415) (lf 3473693)) (node (node (lf 18143888220177) (lf 105559961894946) (lf 18143888220177) (lf 18143888220177)) (lf 103916399665325) (lf 15638012073) (lf 3195211)) (node (lf 6789194545579406164104) (lf 46734412161093) (lf 69827109511271) (lf 3539327))) (node (node (node (lf 112710479126669) (lf 864774695634092056) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607913) (lf 102762974726248130400518164) (lf 141304224751841)) (node (node (lf 6789122479188201341064) (lf 1116987273641295906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184567) (lf 8657838173) (lf 3375405)) (node (node (lf 106113677910161) (lf 112157031759906) (lf 106113677910161) (lf 106113677910161)) (lf 69823350956091) (lf 139104396091565) (lf 3244383)) (node (lf 59926672416781) (lf 1044953874296258756) (lf 141303956299961) (lf 105559961894916)))) (node (node (node (node (lf 1171593) (lf 85764188897284) (lf 1171593) (lf 1171593)) (lf 131404458762415) (lf 14832738445) (lf 9335178535360133824700)) (node (node (lf 1187857) (lf 1008892084880687132) (lf 1187857) (lf 1187857)) (lf 103915996995733) (lf 66526426767385) (lf 3490053)) (node (node (lf 121506572230797) (lf 927840484519739426) (lf 121506572230797) (lf 121506572230797)) (lf 94902964506261946789871642) (lf 2007205) (lf 3359031)) (node (node (lf 29140078370853) (lf 1135030259721961506) (lf 29140078370853) (lf 29140078370853)) (lf 105015642808479) (lf 139654084812974) (lf 3228009))) (node (node (node (lf 40134925950981) (lf 139646432722948) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446959) (lf 7584096335) (lf 70927023841377)) (node (node (lf 46732801155093) (lf 1134993975837736990) (lf 46732801155093) (lf 46732801155093)) (lf 9076653868811560468630) (lf 68725718556749) (lf 3227927)) (node (node (lf 8191210140627843072142) (lf 1135007169977434146) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738221977629) (lf 66527500754985) (lf 3522881)) (node (lf 12282306727) (lf 141300197728441) (lf 68727597867093) (lf 3449251))) (node (node (node (lf 15944059559941) (lf 1080943082922590224) (lf 15944059559941) (lf 15944059559941)) (lf 97318524493969) (lf 12396716473472877428752) (lf 70926084087873)) (node (node (lf 12282224791) (lf 1134999473395925026) (lf 12282224791) (lf 12282224791)) (lf 66524279119913) (lf 1576329145188204574) (lf 3326241)) (node (node (lf 53328528777233) (lf 1144019866924613666) (lf 53328528777233) (lf 53328528777233)) (lf 106115557138589) (lf 136904835670185) (lf 3178833)) (node (lf 8560118009301034123400) (lf 13758963909) (lf 17114800375) (lf 1116978477548142596))) (node (node (node (lf 112161730035853) (lf 83568521134104) (lf 112161730035853) (lf 112161730035853)) (lf 8855301943827497320616) (lf 1777815) (lf 141304224555201)) (node (node (lf 7969822190145161576584) (lf 819750793317302306) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288703145) (lf 1153045214564942040) (lf 3506477)) (node (node (lf 106113677893785) (lf 1144026463994478626) (lf 106113677893785) (lf 106113677893785)) (lf 35738356146207) (lf 15906480301) (lf 3375457)) (node (lf 90673421184014633310388236) (lf 1044953874296258696) (lf 9445854497302812360920) (lf 113256543404036))))) (node (node (node (node (node (lf 17314365444) (lf 136347495743492) (lf 17314365444) (lf 17314365444)) (lf 8707655931444491223180) (lf 1687756) (lf 9445854496202495295672)) (node (node (lf 1216014782356914191) (lf 1134990677302853656) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 102816619602099) (lf 2023575) (lf 9482770506747171569856)) (node (node (lf 102815008792731) (lf 95663149137954) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280857) (lf 1153045214430691488) (lf 3506479)) (node (node (lf 106113677861009) (lf 1135020364117164066) (lf 106113677861009) (lf 106113677861009)) (lf 69823216672799) (lf 69826572574767) (lf 3514795))) (node (node (node (lf 1368207) (lf 100059182284804) (lf 1368207) (lf 1368207)) (lf 8781442908838841073806) (lf 778319) (lf 115457138711704186634616894)) (node (node (lf 720655664502898824) (lf 783713199668346910) (lf 720655664502898824) (lf 720655664502898824)) (lf 34638307680279) (lf 14564270233) (lf 3178761)) (node (node (lf 121506572181645) (lf 1116991671687872546) (lf 121506572181645) (lf 121506572181645)) (lf 105015911211163) (lf 7047274535) (lf 3359035)) (node (node (lf 10773132750418740527108) (lf 139646433280034) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 70922862567473) (lf 111225898279995991999184944) (lf 3408241))) (node (node (node (lf 9740205152083657228297) (lf 774698303697993744) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 62126769446957) (lf 5167980561) (lf 70927023743073)) (node (node (lf 99516339658901) (lf 819747494782369826) (lf 99516339658901) (lf 99516339658901)) (lf 66524279136309) (lf 123709890863261) (lf 3473689)) (node (node (lf 53328528793629) (lf 1008908577555300386) (lf 53328528793629) (lf 53328528793629)) (lf 33538661785629) (lf 13282196226605860044872) (lf 3293511)) (node (lf 89462576903014139050622984) (lf 141300197695649) (lf 1675407238955171892) (lf 3219847))) (node (node (node (lf 42334217707533) (lf 711652306290196504) (lf 42334217707533) (lf 42334217707533)) (lf 106114751766697) (lf 5973385237) (lf 141304358969585)) (node (node (lf 84626873552489231146975240) (lf 900814488306286626) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524279021593) (lf 123710025097375) (lf 3424553)) (node (node (lf 53330676293649) (lf 109958008471586) (lf 53330676293649) (lf 53330676293649)) (lf 103915996946589) (lf 68726792233005) (lf 3293523)) (node (lf 1342104577880973346) (lf 13893181639) (lf 2039929) (lf 92365822164996)))) (node (node (node (node (lf 4630585349) (lf 927837187595681838) (lf 4630585349) (lf 4630585349)) (lf 91276186993368266130636814) (lf 893005) (lf 140204713140411)) (node (node (lf 96217938927759) (lf 783712100156719132) (lf 96217938927759) (lf 96217938927759)) (lf 64325524299827) (lf 66526963769429) (lf 3260675)) (node (node (lf 85837127537679366701088780) (lf 1116988373152940066) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 136901614182553) (lf 2007273) (lf 3277107)) (node (node (lf 8265006124671624773784) (lf 131948912214050) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115691405471) (lf 61029808201775) (lf 3260771))) (node (node (node (lf 891803995751956616) (lf 113254932430852) (lf 891803995751956616) (lf 891803995751956616)) (lf 35737416622125) (lf 16040714439) (lf 141304358887647)) (node (node (lf 792721505079361672) (lf 918821190502727710) (lf 792721505079361672) (lf 792721505079361672)) (lf 135802102669491) (lf 1117015867454455960) (lf 3244303)) (node (node (lf 8117414157133615890572) (lf 918834384642424866) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738222026797) (lf 6912794663) (lf 3326269)) (node (node (lf 12148121765) (lf 1135043453861691426) (lf 12148121765) (lf 12148121765)) (lf 96718788228421268288176160) (lf 141303419347121) (lf 3539313))) (node (node (node (lf 11342651529) (lf 864770297587580944) (lf 11342651529) (lf 11342651529)) (lf 62126769446929) (lf 7584096329) (lf 70926889590881)) (node (node (lf 1237015) (lf 918826688060915746) (lf 1237015) (lf 1237015)) (lf 31339772715033) (lf 138553297830044) (lf 3244315)) (node (node (lf 35736342749201) (lf 927847081589604386) (lf 35736342749201) (lf 35736342749201)) (lf 95509714830349899919687724) (lf 16175145129) (lf 3490121)) (node (lf 89464347826477860678582280) (lf 9445602264933595480224) (lf 16980549813) (lf 3359103))) (node (node (node (lf 42334217805837) (lf 810731499300339736) (lf 42334217805837) (lf 42334217805837)) (lf 132504104607917) (lf 7852433477) (lf 141304358904001)) (node (node (lf 84628054252200188107194376) (lf 1008900880973791266) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614297269) (lf 17114587295) (lf 3244331)) (node (node (lf 123705863954589) (lf 1144024264971190306) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 16175177933) (lf 3490133)) (node (lf 1417261) (lf 1646665) (lf 113643491687329514818043960) (lf 98962892029956)))) (node (node (node (node (lf 4630683653) (lf 131948912361556) (lf 4630683653) (lf 4630683653)) (lf 91277957943849737030778894) (lf 14832738501) (lf 114852675792886373586534460)) (node (node (lf 13892837519) (lf 918820090991099932) (lf 13892837519) (lf 13892837519)) (lf 93091568025198314593337364) (lf 66526426865689) (lf 3449251)) (node (node (lf 121506840682651) (lf 864790088797028386) (lf 121506840682651) (lf 121506840682651)) (lf 67624059232307) (lf 1941701) (lf 3424565)) (node (node (lf 352291) (lf 123152148201506) (lf 352291) (lf 352291)) (lf 106115691307167) (lf 132507191861423) (lf 3457383))) (node (node (node (lf 40133315338245) (lf 131948911804420) (lf 40133315338245) (lf 40133315338245)) (lf 26941189333009) (lf 6510207049) (lf 2105473)) (node (node (lf 46731190542357) (lf 86868263976990) (lf 46731190542357) (lf 46731190542357)) (lf 9076653869361651925158) (lf 53332555767837) (lf 3440913)) (node (node (lf 34636696870935) (lf 100062403674146) (lf 34636696870935) (lf 34636696870935)) (lf 33539064438813) (lf 62129454243913) (lf 3440961)) (node (lf 56628540153895) (lf 141300197744825) (lf 1153054011731804336) (lf 3375481))) (node (node (node (lf 110512261177481) (lf 79170474622992) (lf 110512261177481) (lf 110512261177481)) (lf 97318524526737) (lf 12396716473472877428808) (lf 70926621089889)) (node (node (lf 12282175639) (lf 92365822165026) (lf 12282175639) (lf 12282175639)) (lf 35737953542169) (lf 69825498701855) (lf 3490077)) (node (node (lf 35736342732825) (lf 1080969471201902626) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021045) (lf 136905372803273) (lf 3244363)) (node (lf 8560118009301034123428) (lf 42336097181701) (lf 69827109511223) (lf 79171682435076))) (node (node (node (lf 112711552868493) (lf 900803493189926936) (lf 112711552868493) (lf 112711552868493)) (lf 132503030800529) (lf 1827033) (lf 141304224751809)) (node (node (lf 7969714099905612644488) (lf 1135001672419213346) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107875993) (lf 106390194929471084095537184) (lf 3391789)) (node (node (lf 123705863954577) (lf 1080976068271767586) (lf 123705863954577) (lf 123705863954577)) (lf 35738356211759) (lf 132507057627309) (lf 3293535)) (node (lf 59927477723149) (lf 972888033719779464) (lf 136905775456441) (lf 109958008471556)))) (node (node (node (node (lf 1237129) (lf 86863700541444) (lf 1237129) (lf 1237129)) (lf 131403519221903) (lf 15906480269) (lf 9445872510601273245884)) (node (node (lf 82208726765350394861289480) (lf 85768752349212) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 9002857885867424759972) (lf 15101272265) (lf 3514795)) (node (node (lf 88521223348365) (lf 98961684070434) (lf 88521223348365) (lf 88521223348365)) (lf 94905178124558541550665754) (lf 1613989) (lf 3424567)) (node (node (lf 24741763391493) (lf 1144037459110920226) (lf 24741763391493) (lf 24741763391493)) (lf 140200551833775) (lf 139654017433774) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 684626310479413264) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605737) (lf 6510206993) (lf 70927023841345)) (node (node (lf 29139004465157) (lf 1144001175226695710) (lf 29139004465157) (lf 29139004465157)) (lf 1515577) (lf 51132995575837) (lf 3293463)) (node (node (lf 8191210140077751713934) (lf 1144014369366392866) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 68723839311925) (lf 57731273269289) (lf 3547567)) (node (lf 12282355879) (lf 106115557105825) (lf 68727597867061) (lf 3473785))) (node (node (node (lf 24740152582149) (lf 1116971880478425104) (lf 24740152582149) (lf 24740152582149)) (lf 132503030849705) (lf 2768980) (lf 141304359002361)) (node (node (lf 1302679) (lf 1144006672784883746) (lf 1302679) (lf 1302679)) (lf 66524279119897) (lf 15101321423) (lf 3178789)) (node (node (lf 53330676293661) (lf 918844280247222306) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472885) (lf 1117024664621220008) (lf 3211601)) (node (lf 8560118009301034107016) (lf 13691846853) (lf 140204444672183) (lf 819741997224148996))) (node (node (node (lf 1171471) (lf 1008889885857431576) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 1827015) (lf 141303956250849)) (node (node (lf 7969822190145161560200) (lf 864786790262095906) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288703129) (lf 1013431976714764448) (lf 3359023)) (node (node (lf 123705863938201) (lf 1008919572671741986) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956079) (lf 1957999) (lf 3408225)) (node (lf 90673421238059478307651596) (lf 1044953874296242312) (lf 9445854497302812360888) (lf 1080977167783411716))))) (node (node (node (node (node (lf 872488965) (lf 138546787434500) (lf 872488965) (lf 872488965)) (lf 8707709976289488486540) (lf 1679437) (lf 2056315)) (node (node (lf 10671497359) (lf 1143997876691812376) (lf 10671497359) (lf 10671497359)) (lf 12483723443) (lf 1108007568620961942) (lf 3162371)) (node (node (lf 12483526811) (lf 1008901980485435426) (lf 12483526811) (lf 12483526811)) (lf 106115288604825) (lf 843811) (lf 3522863)) (node (node (lf 123705863905425) (lf 1144027563506122786) (lf 123705863905425) (lf 123705863905425)) (lf 69823216607263) (lf 62129856700463) (lf 3539297))) (node (node (node (lf 1630351) (lf 105557411512324) (lf 1630351) (lf 1630351)) (lf 8781505959783715618958) (lf 909391) (lf 115457138711704186097745982)) (node (node (lf 792713258540826760) (lf 819741997224181790) (lf 792713258540826760) (lf 792713258540826760)) (lf 93694038668630720082395158) (lf 16711884953) (lf 3227913)) (node (node (lf 121508719730829) (lf 1135006070465789986) (lf 121508719730829) (lf 121508719730829)) (lf 138001528610987) (lf 7449927751) (lf 3440955)) (node (node (lf 99517413531813) (lf 1117024657037197346) (lf 99517413531813) (lf 99517413531813)) (lf 96716463925156082222497824) (lf 132507192107185) (lf 3441009))) (node (node (node (lf 10268844169) (lf 783705503086952464) (lf 10268844169) (lf 10268844169)) (lf 35737416572945) (lf 7584096333) (lf 70927023743041)) (node (node (lf 10470228117) (lf 837761893560287266) (lf 10470228117) (lf 10470228117)) (lf 35737953558569) (lf 139103322218653) (lf 3490073)) (node (node (lf 18144022437905) (lf 1080966172666970146) (lf 18144022437905) (lf 18144022437905)) (lf 68723570810925) (lf 13282160193960348811304) (lf 3375433)) (node (lf 89464347826477860678582308) (lf 7121298999747529801888) (lf 16980582645) (lf 3244411))) (node (node (node (lf 24740957888517) (lf 756688302966587416) (lf 24740957888517) (lf 24740957888517)) (lf 97318390276241) (lf 6241820741) (lf 141304358969569)) (node (node (lf 84628054252200188107210772) (lf 918828887084204066) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288719541) (lf 140202833862815) (lf 3457321)) (node (node (lf 87046201075363972919820304) (lf 1080973869248479266) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100905971885) (lf 1639378441600868428) (lf 3391829)) (node (lf 102816082665643) (lf 13893181639) (lf 113643749955258445950943320) (lf 927836086473162756)))) (node (node (node (node (lf 1409392645) (lf 927843784665448506) (lf 1409392645) (lf 1409392645)) (lf 91277957943850287122169894) (lf 630797) (lf 17047707834)) (node (node (lf 113810124972175) (lf 810733698323595292) (lf 113810124972175) (lf 113810124972175)) (lf 64324987412517) (lf 53332287332377) (lf 3391749)) (node (node (lf 85837127663781805736280084) (lf 1135002771930857506) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7084382990303170461848) (lf 1908933) (lf 3309875)) (node (node (lf 8265006124671490523280) (lf 136347495596066) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691372719) (lf 69826438094895) (lf 3309923))) (node (node (node (lf 1122313) (lf 5637423108) (lf 1122313) (lf 1122313)) (lf 26941189365777) (lf 16040845519) (lf 141304358887615)) (node (node (lf 1220629) (lf 927828389891686430) (lf 1220629) (lf 1220629)) (lf 135802505339063) (lf 1810525) (lf 3326223)) (node (node (lf 1302559) (lf 927841584031383586) (lf 1302559) (lf 1302559)) (lf 35738222026781) (lf 108203214782563847118569510) (lf 3350935)) (node (node (lf 1368103) (lf 1144050653250650146) (lf 1368103) (lf 1368103)) (lf 96718788228421268019740704) (lf 1153054011731837160) (lf 3178869))) (node (node (node (lf 13490135177) (lf 900799095143415824) (lf 13490135177) (lf 13490135177)) (lf 91882494649641645491191848) (lf 6510157841) (lf 70926889590849)) (node (node (lf 30238650343447) (lf 927833887449874466) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136297) (lf 1826911) (lf 3391773)) (node (node (lf 53328528793617) (lf 105558753935394) (lf 53328528793617) (lf 53328528793617)) (lf 106115557187765) (lf 16712016073) (lf 3539273)) (node (lf 89464347826477860678565896) (lf 9445602263833815416992) (lf 138555110105268) (lf 3383707))) (node (node (node (lf 9887797121270329483268) (lf 819738698689298456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030833297) (lf 5704818709) (lf 141304358772929)) (node (node (lf 101715631349897) (lf 94564845453346) (lf 101715631349897) (lf 101715631349897)) (lf 106115288719529) (lf 1144037465621381278) (lf 3260715)) (node (node (lf 88521357598865) (lf 112155823800354) (lf 88521357598865) (lf 88521357598865)) (lf 35738356244527) (lf 16175177901) (lf 3539285)) (node (lf 33538124898341) (lf 7047028745) (lf 113643749955258445145505848) (lf 100062403674116)))) (node (node (node (node (lf 4630814725) (lf 79167119032324) (lf 4630814725) (lf 4630814725)) (lf 105015240155303) (lf 15906480325) (lf 9445872513900345131228)) (node (node (lf 13892968591) (lf 927827290380058652) (lf 13892968591) (lf 13892968591)) (lf 93091568007182266614972436) (lf 53332287234073) (lf 3457285)) (node (node (lf 86322065875085) (lf 900818886352863266) (lf 86322065875085) (lf 86322065875085)) (lf 34638576115739) (lf 1941669) (lf 3473717)) (node (node (lf 417827) (lf 1080987063388209186) (lf 417827) (lf 417827)) (lf 140200686117023) (lf 140203773255855) (lf 3539303))) (node (node (node (lf 22541666164741) (lf 136347495186436) (lf 22541666164741) (lf 22541666164741)) (lf 62125695688745) (lf 7583948873) (lf 70927023841401)) (node (node (lf 29138736029701) (lf 1080950779503984670) (lf 29138736029701) (lf 29138736029701)) (lf 9076626847213796245654) (lf 53332555702301) (lf 3457297)) (node (node (lf 86441664369572614550765582) (lf 1080963973643681826) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723570860061) (lf 62129454243881) (lf 3473729)) (node (lf 56628540203047) (lf 106115691323553) (lf 1153054011597586608) (lf 3408249))) (node (node (node (lf 900812294652559497) (lf 1008885487810920464) (lf 900812294652559497) (lf 900812294652559497)) (lf 132503030849709) (lf 12396644405983100600336) (lf 70926621089857)) (node (node (lf 1253527) (lf 1080956277062172706) (lf 1253527) (lf 1253527)) (lf 66524816023605) (lf 69825364353055) (lf 3522845)) (node (node (lf 53328528777241) (lf 1116998268757737506) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021021) (lf 136905372803241) (lf 3293515)) (node (lf 8560081976655523119240) (lf 46734143692805) (lf 66528440279095) (lf 83569729011716))) (node (node (node (lf 112711552966797) (lf 918817891967844376) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607889) (lf 1777863) (lf 141304224686305)) (node (node (lf 7969822190145161576596) (lf 1144008871808172066) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297257) (lf 141302345490593) (lf 3440941)) (node (node (lf 123708011454623) (lf 1117004865827602466) (lf 123708011454623) (lf 123708011454623)) (lf 35738356211743) (lf 16980484301) (lf 3318163)) (node (lf 90671650296583557193433100) (lf 1044945627757707400) (lf 141303956283577) (lf 112157031759876)))) (node (node (node (node (lf 1368201) (lf 92361661366276) (lf 1368201) (lf 1368201)) (lf 131403384971431) (lf 1062970472097415308) (lf 2089087)) (node (node (lf 97316511015053) (lf 1080949679992356892) (lf 97316511015053) (lf 97316511015053)) (lf 9002839869819446395028) (lf 16711950553) (lf 3522821)) (node (node (lf 121506840682645) (lf 1008905279020367906) (lf 121506840682645) (lf 121506840682645)) (lf 105016045559963) (lf 1099008067021340836) (lf 3473719)) (node (node (lf 29139809902597) (lf 131948912361506) (lf 29139809902597) (lf 29139809902597)) (lf 140200551768223) (lf 1974385) (lf 3342701))) (node (node (node (lf 40134926016521) (lf 702640708988928016) (lf 40134926016521) (lf 40134926016521)) (lf 26941055115281) (lf 7583948817) (lf 70927023808625)) (node (node (lf 46731190509573) (lf 774711497837576226) (lf 46731190509573) (lf 46731190509573)) (lf 35737953558581) (lf 68725718556701) (lf 3375385)) (node (node (lf 1318945) (lf 900822184887795746) (lf 1318945) (lf 1318945)) (lf 35738221912093) (lf 66528037642281) (lf 3211591)) (node (lf 100067236446375) (lf 141300197728417) (lf 66528305913909) (lf 3506553))) (node (node (node (lf 42332338626565) (lf 1134986279256342544) (lf 42332338626565) (lf 42332338626565)) (lf 106114751783057) (lf 6241853525) (lf 141304359002353)) (node (node (lf 12282224791) (lf 783720896249823266) (lf 12282224791) (lf 12282224791)) (lf 35737953443865) (lf 17114603743) (lf 3260709)) (node (node (lf 35736342700049) (lf 927851479636181026) (lf 35736342700049) (lf 35736342700049)) (lf 106115557073053) (lf 1941613) (lf 3162451)) (node (lf 1400875) (lf 56630151028807) (lf 16712130743) (lf 86868263944196))) (node (node (node (lf 25840603766799) (lf 83569729093656) (lf 25840603766799) (lf 25840603766799)) (lf 32439284441139) (lf 2023647) (lf 141303956250817)) (node (node (lf 1269787) (lf 900815587817930786) (lf 1269787) (lf 1269787)) (lf 136902151184565) (lf 9445746397716005191840) (lf 3408175)) (node (node (lf 106113677893777) (lf 113256543404066) (lf 106113677893777) (lf 106113677893777)) (lf 69823350956063) (lf 69826572574823) (lf 3440993)) (node (lf 90673421238057828838834188) (lf 647245) (lf 9445854497302812229816) (lf 6845792260))))) (node (node (node (node (node (lf 1409359877) (lf 139646433280004) (lf 1409359877) (lf 1409359877)) (lf 8707709974640019669132) (lf 630853) (lf 69827377979451)) (node (node (lf 11745239183) (lf 756690501989842972) (lf 11745239183) (lf 11745239183)) (lf 12483739827) (lf 1777753) (lf 3195139)) (node (node (lf 12483543195) (lf 95664357097506) (lf 12483543195) (lf 12483543195)) (lf 136902151184553) (lf 23757373474) (lf 3178801)) (node (node (lf 123708011454617) (lf 123151745450018) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405495) (lf 69826438291535) (lf 3162467))) (node (node (node (lf 1368215) (lf 109955994894340) (lf 1368215) (lf 1368215)) (lf 1450033) (lf 647183) (lf 115457138711701987074490430)) (node (node (lf 792721505079378060) (lf 864777994168975390) (lf 792721505079378060) (lf 792721505079378060)) (lf 93696104730989123407855654) (lf 136904298930329) (lf 3178765)) (node (node (lf 8117288054694580748428) (lf 864791188308672546) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 138001260109995) (lf 7986798663) (lf 3473723)) (node (node (lf 11611218085) (lf 1135039055815114786) (lf 11611218085) (lf 11611218085)) (lf 96718788228421268288241712) (lf 132507192074417) (lf 3457393))) (node (node (node (lf 11342585993) (lf 810727101253828624) (lf 11342585993) (lf 11342585993)) (lf 62126769446953) (lf 6510190609) (lf 70927023611969)) (node (node (lf 12080840853) (lf 864783491727163426) (lf 12080840853) (lf 12080840853)) (lf 35737953558553) (lf 139103053652125) (lf 3522841)) (node (node (lf 35736342749209) (lf 900825483422728226) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810909) (lf 16712081641) (lf 3408201)) (node (lf 89464347790445215167578120) (lf 9445602264933595545776) (lf 139104933028021) (lf 3391869))) (node (node (node (lf 42333143932933) (lf 774702701744504856) (lf 42333143932933) (lf 42333143932933)) (lf 132503030833321) (lf 7852499029) (lf 141304358969537)) (node (node (lf 84628054252196339615170568) (lf 927836086473162786) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101717107974313) (lf 17114587343) (lf 3506473)) (node (node (lf 88521357631633) (lf 1117002666804314146) (lf 88521357631633) (lf 88521357631633)) (lf 139100905971869) (lf 1639371844329504812) (lf 3424597)) (node (lf 12483657899) (lf 1646791) (lf 113643749955258445950943288) (lf 94564845453316)))) (node (node (node (node (lf 2483134469) (lf 1135020364117360718) (lf 2483134469) (lf 2483134469)) (lf 91277957880799342247591950) (lf 6241755149) (lf 68727731888189)) (node (node (lf 113811198713999) (lf 864776894657347612) (lf 113811198713999) (lf 113811198713999)) (lf 93089501971846011145191444) (lf 66526426865737) (lf 3416479)) (node (node (lf 85837127663781805736280076) (lf 1144009971319816226) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9150449853405433594008) (lf 1908901) (lf 3375413)) (node (node (lf 303139) (lf 138546787287074) (lf 303139) (lf 303139)) (lf 106115691372703) (lf 140203907735759) (lf 3359079))) (node (node (node (lf 13745036271621) (lf 123151745040388) (lf 13745036271621) (lf 13745036271621)) (lf 62125695688749) (lf 16040714383) (lf 9445881521099733975230)) (node (node (lf 15944596496389) (lf 86867056017438) (lf 15944596496389) (lf 15944596496389)) (lf 135802102669479) (lf 53332555767885) (lf 3375377)) (node (node (lf 34636831121431) (lf 100061195714594) (lf 34636831121431) (lf 34636831121431)) (lf 33539064504365) (lf 1908841) (lf 3375425)) (node (node (lf 30239724216359) (lf 1144052852273938466) (lf 30239724216359) (lf 30239724216359)) (lf 96718788228420168508112928) (lf 1085498367919587504) (lf 3228021))) (node (node (node (lf 13490266249) (lf 918813493921333264) (lf 13490266249) (lf 13490266249)) (lf 97318524526761) (lf 7583899665) (lf 70926889525313)) (node (node (lf 152835740385303) (lf 92364614205474) (lf 152835740385303) (lf 152835740385303)) (lf 66524279136281) (lf 69825498701903) (lf 3440925)) (node (node (lf 53330676293663) (lf 1008911876090232866) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187757) (lf 16712016041) (lf 3162443)) (node (lf 101716705222821) (lf 1613893) (lf 2023543) (lf 3441023))) (node (node (node (lf 95118293082253) (lf 837753097467215896) (lf 95118293082253) (lf 95118293082253)) (lf 106114751733905) (lf 7852433429) (lf 141304224751857)) (node (node (lf 119309428072601) (lf 1080958476085461026) (lf 119309428072601) (lf 119309428072601)) (lf 106115288719513) (lf 1843297) (lf 3326251)) (node (node (lf 123705863954585) (lf 1008918473160097826) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244511) (lf 139104396091597) (lf 3162463)) (node (lf 33538393350181) (lf 99135754527523827993837576) (lf 113643749955257345633878072) (lf 102261426962436)))) (node (node (node (node (lf 78582687194285503361908741) (lf 83565165608964) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 131403519221927) (lf 13758931085) (lf 9445872513900345131196)) (node (node (lf 113811198828687) (lf 85767544389660) (lf 113811198828687) (lf 113811198828687)) (lf 93091568025198314593222676) (lf 66526963769369) (lf 3482023)) (node (node (lf 121506572230805) (lf 918833285130780706) (lf 121506572230805) (lf 121506572230805)) (lf 67623924949035) (lf 2007237) (lf 3506485)) (node (node (lf 1351717) (lf 1117015860944044066) (lf 1351717) (lf 1351717)) (lf 105015911243935) (lf 139654084813006) (lf 3178857))) (node (node (node (lf 40133852209157) (lf 138546786877444) (lf 40133852209157) (lf 40133852209157)) (lf 35737416622097) (lf 5302198289) (lf 70927023841393)) (node (node (lf 46730922074117) (lf 1116979577059819550) (lf 46730922074117) (lf 46730922074117)) (lf 9076653869361651826838) (lf 68725987057693) (lf 3490065)) (node (node (lf 8191075032088930599054) (lf 1116992771199516706) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738221977645) (lf 66527500755017) (lf 3506497)) (node (lf 11745435815) (lf 141300197744817) (lf 2007157) (lf 3424633))) (node (node (node (lf 1155085) (lf 79171682582544) (lf 1155085) (lf 1155085)) (lf 106114751783081) (lf 12396716463577138528272) (lf 70926620958785)) (node (node (lf 12282175639) (lf 1116985074618007586) (lf 12282175639) (lf 12282175639)) (lf 31339638497305) (lf 1576312652513787934) (lf 3359007)) (node (node (lf 35736342732817) (lf 1135012667535654946) (lf 35736342732817) (lf 35736342732817)) (lf 106115557138605) (lf 132506789159081) (lf 3342667)) (node (lf 8560118005452542083208) (lf 46734412128261) (lf 69826975162423) (lf 85768752300036))) (node (node (node (lf 112160656195725) (lf 927825091356803096) (lf 112160656195725) (lf 112160656195725)) (lf 7084346957107568115856) (lf 2023641) (lf 141304224686273)) (node (node (lf 7969822186296669536392) (lf 810743593928343586) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297241) (lf 141302345441441) (lf 3457325)) (node (node (lf 88521223381137) (lf 1135019264605519906) (lf 88521223381137) (lf 88521223381137)) (lf 69823350956087) (lf 16980484269) (lf 3342687)) (node (lf 90673421238059478307651620) (lf 8560262138234951729288) (lf 141303956054201) (lf 1008919572671741956)))) (node (node (node (node (lf 1630345) (lf 94560953057284) (lf 1630345) (lf 1630345)) (lf 131404458746027) (lf 1695823) (lf 115457138711704186634747998)) (node (node (lf 97317584773263) (lf 1116978477548191772) (lf 97317584773263) (lf 97317584773263)) (lf 9002857884217955877012) (lf 15101272217) (lf 3547567)) (node (node (lf 103914654638221) (lf 98962892029986) (lf 103914654638221) (lf 103914654638221)) (lf 105015911276715) (lf 7449944167) (lf 3506487)) (node (node (lf 29140078338053) (lf 136347495743522) (lf 29140078338053) (lf 29140078338053)) (lf 9371810785588751548590) (lf 8657969261) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 711647908243685392) (lf 40134926082057) (lf 40134926082057)) (lf 62125695672361) (lf 6510190665) (lf 70927023808609)) (node (node (lf 46732801187861) (lf 783718697226534946) (lf 46732801187861) (lf 46732801187861)) (lf 31339772813353) (lf 68725718491165) (lf 3408153)) (node (node (lf 18144022470681) (lf 918836583665713186) (lf 18144022470681) (lf 18144022470681)) (lf 68723839311917) (lf 62129453998121) (lf 3227975)) (node (lf 1384489) (lf 106115288670369) (lf 68727329169461) (lf 3539321))) (node (node (node (lf 24740957921293) (lf 1143993478645301264) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607919) (lf 5973385285) (lf 141304359002337)) (node (node (lf 1499287) (lf 810742494416699426) (lf 1499287) (lf 1499287)) (lf 66524816023593) (lf 15101321375) (lf 3375401)) (node (node (lf 53328528744465) (lf 109956800512034) (lf 53328528744465) (lf 53328528744465)) (lf 139101174472877) (lf 68727060930605) (lf 3227987)) (node (lf 32438747504683) (lf 179225630408775) (lf 17114783927) (lf 1134993975837704196))) (node (node (node (lf 43433863553039) (lf 1080947480969101336) (lf 43433863553039) (lf 43433863553039)) (lf 1378133375302656034) (lf 1826967) (lf 141303956119745)) (node (node (lf 32437673631771) (lf 918829986595848226) (lf 32437673631771) (lf 32437673631771)) (lf 101716973658265) (lf 1153045214564941984) (lf 3440943)) (node (node (lf 123705863938193) (lf 1080977167783411746) (lf 123705863938193) (lf 123705863938193)) (lf 34638307647519) (lf 62129856897103) (lf 3473761)) (node (lf 90673421238059478307602444) (lf 22146564172) (lf 9187586568371679461560) (lf 123152148201476))))))
set_option maxRecDepth 524288 in
private def p30252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x130c0bf812a96cb182c30b4b638a9216d25b0c49b16bf137424247138f721c4a5a5c1a716952d761c6838703d12d6e1bb82bd07512d6633d8b578a8e16d23a6c5770e992d56180804703b52d4e201840516a30ffc3a9875f8f621d7c22d439d89d60e7409c4b4f8652081a5a6c37307592d2e2a5826703b52d2602783e714412d1e200897e968b100444a492d880224b248cc40112312d0e19e811096830cac18c46dd8f3e1b7259fc5dd0c012cf62ee84a50c012cee13980a896730aa4108871b8e361ee437f4b378b26100a3c9c2a90a5a1e4c38e4b35898a1852599c23907592cc60db809504492cbe2cb8224965b0e4c0488138944b06d4167878f8a5a17b4512878e94eb29d42f64b2b94ea0a9a594c17d16012c9e4dc83ee964b195c2f64b23880e0fba3c9c7a90f252c862c48626963f02145514b1d8b3616ba58dc23b067e0eba58cc023014903c606180f0962f1f3c3134b1593ba07fa589c1cd162326dc07549d393a60e9202fc05f03e92c3e14887110bd12c363e3877a9617055425b84f28e9b0d7c104469f8d3e1d32584c06f15cd105620a85b493db005c4f6874693c327840884b0786e60e92582c35b07992c0e3888296960301bc0554aff93a60eba57ec26f01512bee0a08339075d279e4dc80ea8d1f279c0e6468d8d1e1a3400b4af98042006c0544a27820a04da3a4c7a90e9104a651380ea824f049c0948363018d2bde00b89ed0dc11b163c186c495eb005c4f686be93e327c43a44af38dca0732562c64506fa2b141d64af180e62b9a577c9ef0dc12bb60e6800f13f12bae0e58ae994e60842513c3ad13a7274c3604711944e1c42573c08704a60292508c199066e0a5a371ca110dc51f2638887c90dc11b3608886cd07512b962ea82c90bcd2b8e29c85d50366179c570c9f303951b963d486e48d271ccc34986e315bf072c00481c495bb0bdc56dc0d301f11a86350878f0a592b6633684e10a012b5e340850295ab06cc162837514052b4e260850295a30dd416483ac959f19c42628502959b131c30c47c78f921f1a565c9db0751280e50182a89593072c3e6c52d0dbe1f343c74ac78986140a562c62715871f2c3974a718dc629c40ff4ac193aa073255fc39304492af62b685ae957705c45484ab982e602a255bc0d3150d2ad61c38284956701c44fa4aaf8b5e16d4556c66b0b3513b6039827501550e461c884ec883701cc55644158836105455780a4956327d40548417155f00941fa4aad84d227d2555c08715530974054425784ae06dc0ec4aa78f7e17ba509c30b14252a962e48602954701c40514aa18a5217b2102c1e500ea081254fc9d503892a76261841c953701cc13280a495330cdc0fa4a9784e6076254ac6930d812a4e33b85b4952309d40544a8f81be1c02546c51b07e92a2e2b9841c95130c2c07b49eb93d617ba543c38d056d1bce37981f8950b164c2d94a838ce62a062e2860294f70cdc53d4a7f8c6616ca3d1c6330a011bce37987c90f4529f619e8a7b875e29e64ee81f48f6f1a4c3db4a778d02140253ac7b30e331f3438c42b3870e0a0c1594a738df61b7a3dbc7b70bdd29c63dc86f494cb096c5324a6f898213e2536c6690b3529ae0f282008ecb1a3c3b2847094ab0f6452a4a698372075a533c25914cb06dc0ea4a638bda1efe34f87be94c3127c07c4a5f898a186a52ec08904de296e0c480a894b30c2c07c4a5786f2082a369c3ad13d6179a34dc69b0da5295624d83fa94a709cc2da4a51819a17540728a4f8bda293636287830f79292e0c48a4984de02aa520c1851481291e3dc871a948b121c2424a438312290604780a88d6f1a6c35b434d85420a741a68286947f285c3d246af8df61aba51ec6570bdd28ee2a781da94731e9c39a4a378aa20fd23d3c7a90f4d1c0604381bb00551a5e34b87008df71f3437d4a3585ca0e461c882b68fa31a7c3e84a0983062822519c65706f20eb2518c6490b7217ba517c5ef145b11c4515c7b50f921d92514ca170ef9289e3e487b4869f0d3c0f447ab8d3e1eaa512c7cd0f65288651083f294470d5c1504a218a1a0fe250fc3750cb20eb250ec9bf0d7d171e26385c6939b0f9c4e64a1b88de17ba3c0c7830f0128661d689eb0bd9285e3dc87b6940f1c0450383ac94070eb44edca030e3103ee07d847901e11b364ed86cc942b0cec1d34a13830a03e24dbc9b70dc928463dc87a48b8f0d9c2e3861a941f05fc2814a0d87b20fd2505c38f056d0d5618280f8820f04ac0938355020d2826252830901f1281e3d487348daf1f3436b43e387c6281625083f094071f343974a018f921c424ffc54f13fb17242ff49fb8bfe14640eb49f9884e026a4fbc2df006207324fac0ab0032029a4f9c6e513e31ea43dd49ef8f921bca4f6c7c90d1927ae4e987b693d30d6c33b861693cf0fbc4f2c6e70e971e0c3a547858d3e1e124f1c65d0b591ad63d486b493c31b343e4877a93bf096c2d749dd8de6276e3e4873093b30d6c33b861a93af02bc07549d58dc6274e3dc873293a3013c1fa49cf808e0fd24e6c4a307e5272e34d87811393108c27949c782b60b7c1d749c58cea140a4e1c6b313831ee437149bf8f921b324dec3270c191c8e3e6872293771de43e5c7cd0f951bde34b86f693731d244dbc7a90d850e26112838903cd26d620f84029367090c4d8c4250b45) (ReplayFast.packedGroup 6 0x30ce3b586d1022130c610487e4985f25ec4be4c2d8352076a615c3e7009a2f425c3c547170d30a638287d11641306e2ec859a8bff014413984a50616306c0ed84830a3217fa613c1a90b9615a428e45ff861617fa3c1c5c50f0530962ee89fe9437286c0754215814602a409c8073042a09e2611c3d913993086022818315552bbe57781f48f130f9c1ec80490a9a1e2260fc0470a9e29a60d48a68983b069c533477585961dd2604c3611811305e29b84890da21b3c3a48a17182d306e2a382730616076c5d180f6983314dc24486c30d8e1d243df8c17947a2c942358c158a4e0fba609c025010e166c3158c118c52121258ec2750ad6152c0238a530b5e19ac2cd8b1d0786095a607c3e700922f42606c5d90bf1302e13a8b869813131c30d4c078a4e17b2502c3e707b22812602c1a90571300e2fd8c0188ee180a5ffc4710f7a17aa5fec49b0f5d2fee13a817d014d2fe60598bef17c11b563ae86d502212fde0cd8b818d1a2e025fac1890cfe140a5f9cbef01c92fc6348875881e305dc0784bef8eca1afa5f6c49f14152fae2498be097d301cc4fa4bb181aa061402280f901aa0614022830317612f9e2618a8a97bf05f45ef4be5806a03aa5d7c173175d2f8e042816701452afe06a8045141102460488abe97c302cc0754bdf80e22f7613a89f4951701d45454bdb80e22f5a2b7c56f17252f66252830301e92f5e13989f4978f19342f74bb1819203ca5ccc04701aa061417f80f8962717442f64adb84da16c2509c0690f87066c34647c181aa284a344c6890d9d156602785588f7319ec2a985ac8447006400e82228f6308f40e347af8a920fc23d4c49b00920f9c1f9479f80de0d8c10447998caa17ba3cac55700a60fea3c8cb990a051e362a483f48f170b74123816116251e2625083f68f0f1dac3ab4559894215641fb47838cde180a3bac1b303951cb624f8ada8e571cb439546d98e5a1b62356c72d0d591aa639686a88ddf1cb4377445b8eea116a34ec7750d391dce3ba87728d771dd435d47438eea1d0a3b3c79f0ecd000e3cf80028e831e7c3a046ed8f3e1bb23b1c7b10ec51a1e3d886868edf1ec43cc46a58f621a923b6c7b10f5d1ae63d886b88e131ec4384473f8f621cfa1ffc7c307fd1a163e186848ec31f043b047518f821d42348c7c10d210a163e082848e771f043b746c98f821b22296c73b0a591d7639d875c88e31e0c238468b8f061a2a3b5c7a917611da63dc87688eab1ee43aa46898f721a22296c7950a591da63c8852c8a0f1e3428347678f16141a3b1c7890a0d1d863c3850688e31dac238475d8eda11c23abc76908e11d563b3847088b71d8c22d47538ec2116a3a8c75d08b50ffe3a883fe8e9f1d5c1ff469d8eaa0ffa34cc75307fd1a463a783fe802f1a7400b468b8d32005a344c691002d000e34580028d0f1a2400146858d0e000a142c6850005093e12782848783061c1e0439185e20e42512c5d5144928ae2498a2a96e317645b84a33829e28ca50fc14f143d271e32b89c693ef09144fb4a0f82fe283a508c2d11421284e0288a12956301245584ab785de2ada5dfc045178d2d7e0c48bbe81af035c5af4b2984d22ca255dc08d1575290e12e8a4297a3152450649cd809a2732159c2e50565299e0238a6694bb011c52e49ff860227fa0d1c18f034506860c781a0945716f416d8bd1145617ba5eac0d517a92bd657a80ea97ab128c07c4bd392f6214234ac0170d2a1eea58ec56b15562c72415c97b10552f462de80b908e12f3e13181a703b52f364bd89809797074428781d892bb25ec4ae4a51859e29425e4c97b168f25f4298898092f7000428287f88fef1fdc000897a86bb0d7403a82088ff7100c3fd8001168d239e01180a88fcb1f9400088e6956b0adc55a82b4978f034c3804bc586d618cc1e543c1893e03e407982fb019201c450783c101552e762518b9c97871a045c94bc18cfa16ca5dfc68109fd10562a48414977b293c0744bb5804a008c5da4bbb871a0b941e24b4989362d225dcc5d115912ede26f80db16592ed654681d4976728fc2d14397872e09e2093c06f024d1a563d4869497631a5400b46c18d821ee43598b94975f137c04284fb0832028a505c4df14152eb62a581a714c92eae141829e975301c406a80f301f20bfc0644acd8c162b325d3c0d705e603e25cec54917392e9633d8ac6974706a40644aeb86f22baa4fdc2f513f52cfe17a8b3e974306e40154b9f8a96096c53285150b692e761f383f882570d84263812a9737171428e4a0f8986283c5ccc47309fd2e5e39a83a4894f129c27c434f84060d3c104434d8b920d3206ec4df02ea03745b74b95881a026a5c9c54b0b692a9e55386c69723137c0ba8500971f0b941c683c6971b13042b7841c9717130c0b584fe9713173c2424a0b898605ac27d43918bba12145058390970f19f42da4b858bb22e0e2e285f896eb177c5b04a2789be05d45ba81390716289a5c0c6e103992d7e2ef8b5e96ff0c2433e85470c012df624f818716f719b426e850096f313ac1ca4b7789d605c41cac39502712dd624d84c309be13ea5b9c17302712dc626e849d09092b0e1bb86410ba6188e1d68ac30c452dbe1c7813896db137c09c4b6b835615b42a382b98b921472142c2b704420ae417381e505092da624e860096bf127c5af4b6780e2)) (q (ReplayFast.packedGroup 6 0x151c280825f187e16b25fec3e717f931764bd8391169225744a58c5b18af09c462b4aa7893a19fc183854f0a0211f4300485197a625ec43b8c5d10a209144664851844e20ac5a980b7072225ec5a4895d092230bc428815d0482092c3f2897f0af2069c2a58b5917261a244c086330cea0aec29b898301d616e45534c5d844e20ac5a9897b10ee02dc1c88c5d119a21444a5823d04921f944bf85790d022d345ac87910b6a2d144c084ad098215240a8849305c6260c4ae8beb0b720f545f74c5d844e25ec1c88b4912ba21444a58c5718b7113c3fd4c59897a044262bc56b1785313e627820a98ab15ac629c2671725314626f8136989f29cc0e54c4d93aa0e9a625c6c30d8e1b943df8aa1039531260bf8ab2988f14ac1f74c4588da0fba621c49d0cf62d64620c5010b5a096c61fc4dd0b3530de1b583ca986309c45c94c1985fa2a9260bc0d5008a0f021aac04b06a9301e0c4841a970b17442f247a987b21ea25bfc68103121e4420c8bdc969b1a0426181810f212a7e29c82df03622a7c51940298a9201141398bb5014a02a40bb80791696069c07781d500520fe2556caad0b5d2d1e0d48b549687066c50986e103850e461c8840295e70d040884a5986162d2a51bc0f901ee05e406447f7894a151c5c3867d16fe097c60d85ac8f130aec34446b9833a1daa1fbc3d9094615441fb439192f60e4457944f1894a29621c8c82b12f61ae45a98c2f12f620ac1c8894b0fee058405b848d09e21fec32c8a37089625741f383d90f1201244c08b4707e60fd417084790aa203ac5a688cc872325ec1c88af390ee13c43fd87f71846112c4ae4a3789e21fec3fb845117a50e46415897b07221ae60168037006a257446683e707b228da1c8c82b16a602dc3fb848d080a30bc34c86b90e7e13c43fd897b168625741ef83e707b20e444c08b470ca62bcc5e9804907ea0fcc2a88479119a0b8c5a680eb01ce04f40a48aab019e24042c08a24969b1b0c36386e50f7e17b42ea8529125a072c380823512012bce27887fb08a21fda2acc00f15e50e465a98b4312ba0f641f3882b016e1fdc2468c2f09e21fec4bd84a10f1215342ac8bd307ee23340af801b003a14d41248391125a0b2c588877496871fdc278844b0ff50c9e19381e896370f9c1ec855113a11a260ed801d03a513c63fb897b09e204f43448877185625742268bd3008a2c6c4a5815b029e225458f88ac96372f7c13a8c35168a02140a188ac946b12c4367c5b90ec91a264bd815f02c205545e9894b17be2252278cb530fee20ac4bd8a35181e257424483d5185e2c6c43b8c070d9e13c434489810cae192c4a5898304ea2c740c18c2d119a2f7448c803900ae06742de87868d1318cc2b5897b094a151c60586890b5a252c13086510b362e144c146cf92f62d4c6038045181e25741ea84890ad62d344c08537182e00e400288cd163a09cc2a58bdb14a6252c5a284b30daa260c61e865d036e2d0c4c281d90d9e174415d8a1716491b562dc83410da9305e5a98c0f12ba14dc244897b1832233460b822704ea09844a5890105be06c46184c1796a625ec607895d1832233429b8045091230ec5a284b3182616f42dc8919130630b44a582df182e2d0c48081b1046230c60e586e70dd21d2c3df83ef0a4e2c925a1c08715e202943f28057168530b60c182fb0cee2c1260cc045091209cc2a58bdb168a12cc60985bd12320bfc6164c138a6e1d943a387b507de149c2f24b4d92f62d4c603804501aa303c4ae83d50ad612942a38c0b1296306446680390a761a24113826104da24043f281b10336071c37389c10d161ccc032889502ee03e456e82bb169a24b2344cb53181e25744bd8c19119a00e42a3856b1816252c252804501aa0f5461d85b50b5e2d143378663182612cc4c1859b014a0d0457880570fca04440cd86889833151c5ed85fe980f01145a980d5000e02f4060846f186e225448c898117be03c45ed8c3b12960aec17488cd044e195c571892c96372d4c51a8c0f12ba0f54244856b12f602dc01b8b1b0c6613c460389810a6e195c325863f1296260c4c28bdf04ea2c745a285b50b622334287850b0b220b8c48080eb17f206c436185bd0dca24640e589d906b608a420c8c30980f15ac2a38c0b0b6a294c4a58227187d2c6e5a98c0f12ba00dc05b83d5091225ec58d89810a6e30644a58b1d119a0b8c07586c30d8e1d243df8c0707dd306624482e1183203aa58dcb53181e257401b80b7091215ac4bd85471816252c58d822704e630fe13088cd120214ec16e81b101d626dc0e54b1b96a625ec2a3856b1816252c607895d006e02dc1ea84890b6a16bc3378663130626142cd84b1010e30fc46682dd01d61afc3638a950eca1e1439985bf09e62c6c48c84cd09a61f9445680730356080c06d89f5043e07940b38105027530fe043804714ca02940cb81a900ae1e1c2df8918987b16d42d7865d0b3530ee0bb8ab297b705dc5ed4c3983361daa51acb5312f630bc5e9844d12ba0f9c1ec8bd10a92274461583f1005a006c00e88cd10ee121c2508477016e2604171853901d61b0c36386e50f7e28d44a58245164a14a40e54a358a7215ac4bd8a350c6616d4113826b039a066c3f24a3596a617b42f785d50ba216f44968985146a246261bc4a5015a030407b8303123130d602281830151) (ReplayFast.packedGroup 6 0x100c1c8810b0f522574248882b016e25ec34a894b101e0f540108057083201c40398791112a1f943198153067a202c4c082e115fe03aa405c4030f2218cc5a98047016e12745d784fb115a11f44ff891905a6067c57d868d0e6100865a9810b008e100c1c887a912ba124441580b712f61a544a5880f17a61fec1ea89f50146099412c8025004202143f288ad028e260c4c08bc90caa0b8407586c30d8e2a543a487bf0e660fbc2f683ad0a4e0de44054983915a051c2a78b7112fa14cc456898512020de4322857d154e19c44c1833f0abe0eac51c85a2954f15f424e84030a022cfc266892d058e175c562480f97a61fec0858403044e090c4fa80730fc91a565a98bd30ff620ac201839102161ea44ae83d512f6305c20d88770fca02dc2488bf1101e23340238aa704de239c524898117922f2c02b841905760be43c889190c6616f40cf86950bdd203e5a98491016e0f54201853f03362ff44c082e31702073403286e50dce22543dd874b141e0fbc3198679101d2ff60cd8b53016e100c24e8bf518c6130c4968895059601945c04bf1847e08bc4668047155624025e9c3910216100c2ce8405013213bc22ccbf108b1203e2f685ef0a4e16e44074b45893a19ec2a38b59143216b4130859a8737177c1cd86309433137433485008da717441be86d28f5f11ec3d74413893e0c241a5c67f0e55042e1c8810b093e25ec2018bd3184625741a588cd082604f40c3816f02f6252c62d8245105600cc5a983d508060e444bd8c2f0a7622b45a280bd00b22ff44c082df091e1b544c184c10cea13e426e89850c8217441be8a1897fb20ac02c8b53017a0e44201856b048a25ec33d854716b2304c3688bd917fa260a609c82b12f61ad43b5809b033601f43f2825512012ff626085c509f211f42fc4bd986823162209c97b1056100c1a588cd0722308c4ae841318b51fde0618bd88e57140423e8c5e882700cc201849f0fee252c209814b02ae1ae64568a0b1129104e2018851048a00cc5a983d512fa14ec4c1841313020b7c247864d0b7217bc3dd86e50e921caa209cba50a8e2d1420980bd00b212f41a085c90222246435c86d090a3130433a87908fef100c2b58b5307aa2df45a686810fee1e444c084ad0982123c4be8b45130a260c05e86350b72304a1a5c4031846257462d8b5312f620ac1c8834b030e252c0bd813d0096100c611895d07aa035424f856b0a9621444c0848f168a02f402c86d51306130433a84f90b5a2e7c61f46d5897a1b524bfc6b701352146185867b01ee180c2e480c88697012c20183911846257406a849f12f613c4079835501f22e9c4c082ff125a246406484c312960d2c4bf885109f6052c26f88ac90a30e442018b530b7a25ec4288ac70c6619a4617853713062614572833b142e1ccc5ad410b821620ac4bd8bd3005e21da085c10b08052cbe24982e301d521462a585690cea31045c944138cf617e423e8500821720ac1c8897b16a621dc05b8bd3082604f4617810b0ff62cbc4a5824b10a2233416e8c4a90a3042c42887fa965f2d4c08587fb027a20ac1c8897b02ea06044568b4500b2214446685350492113c4ae83e709360f645108c610032006c00e898105c62fac36186b50dca026c3ba81cd00fa24b40cd890116ea0e343f28251165d21461c88b490697113c4ae410b827a2d4c415839112f6042c1a588cd05ba09143ac8c6512b91d6605b849117ca1b0c372874917f90d2e1c8856b10562d4c05b897b169225741ea849110a22604170853701d61b0c35f86c70e9226fc3df83ef0a4e17ac2f685b708ce16f42dc86331232260c62a84c10c361f94194836700b604445a2410b872215ac2ce840516a620ac3488759027a13bc4bd894b02ea060462b88ad168a2334085834b13020b8c5f586c30dca1d242298bfd87aa124429d872b988e072a1a5c681093a2d642a3825f077e16b460d8600821720ac02c8b5312f60e444a58c57119a1a042b584050e9e1cac05b8227046608f45ac85b50b6224044c0852f0a92164424982e317d625744c286c30d7e1b1c1ea85d10ed626fc3df85eb033a119c2dc810b022203fc1a5485196a6152c24e8b590cf6096c2d68b3f0b3624b426e85d9058e13e42fc80eb095a16dc5f7441397a620ac5a9897b10ee02dc1c8885117fa05746178c43119a0b7420987fb189714d4227895d07ce0f646308981092619546258be498c312742a683f0882710145a9882b0d221d6405b839109de25ec2ce84131302124c29c8be50d861b943a481cb039a14ac00a83ef08a5104e1c8882b12f62d4c24e85470cf62e943c88501168a12b4209847b08fa1ebc2fc895d0b6e3182621c15d10562d4c05b839112f62d244ae83d50922316c2b58c43130214dc17080eb0d861b1c3a487bf07de149c2f686330c9a1e44260898298cb0f9c24d83d90f5d310e2a58c4298bb17742424bfd90562d4c4bd8877016e0e4462e88cd185e252c5fe87fb0a6a31944ae83e709360f641f88a210a9a006400d8981144e124c17188ad028a2f9436186c70dca1efc3ba81cb125a14a45ba85ed0c7a2612632cbfd18b5318e24e867f05e2177462fc6010bfb142c2fe4bfd96a620ac1c8897b0ad61a045a68791168a12b420984c102a2260c62f898105c616e46308bfd12b931861ea849117f1317e340849d170e))) (q (q (ReplayFast.packedGroup 6 0x43f888010faa1f5c3ef8c130fce15b45ac8803093215042828191031e00040e486e70d8a2f843fe4c1380da015c11d8bf180d61aa43ce836e8823141400087f283ef2fc403680570a0a064c0c7800117a61fc440089f5044e09b43fa87e70dc227bc0fb8329067e0cdc40287eb0cea10442e585690c352ff6200856b16892fc602480570a0a000400c87f3024e20045e9c435004210045e6c40d06dd0d2e24e834a979313045114ba98312049a53ac4db08611e7637a86f113821bec53a46a98326063c19e81f68d4f064c0c88379041a15ec2c1843109c21f82348c65505c20eb22b3c40106dd104626084c506de01ac3eb406d80da10441b7805703e3141400087f103122f7420d87e7101219e4260879080db104404c800103e201b435386a90f3a1a442b34aff808e2a5a348c69106de2bae28280010f5210d43f949d3832606444e941f386820eba0f8c41106de015c0f881f30dca1a5c53a4aa7810a05cc0514a97810e09640524a578326064452b4a758fea1004000882b0a0a064c0c887d9014602940c28173147e1f544038a550fc609643f48a5786f202041054a558a0a06440c780010386071401f852f14aa1fca3fac191031e00b402387df03861f6a3ecc50503260644000807b010e02143f48a57100d0dbe28280010fe907ce39a81f103e6015c1b7850500021f7c3ec8a750146021c042880706f21fa23ecc7df05761f6453ac185147f0aec28280010faa0b8416982dd058e200c3f587e3183e1fb23ecc7d90146021440347df8a0a000402380450fb60b743ea47db8a0a00043f147d98fb218cc1d581470a0a00043ea849f008a035407c47d98a0a00043c884c3098218bc3eb8141075618ec32687e109ba140424e88028faf141400087d68c5f1414000880486df1cd40f881f300020dbc1d383a50c6604f43c884c31476127c28084df09ba2ec440387e1028219043ec436f8e6a07c40f987db027a0ebc319817306d6201c1bc837d06ea0dbc3f084dd0a0a00043ef87e90fde18bc31885910c1620223efc5050002177c3f647db83e207cc02b87db147e1f7c3f04a3f8cd2197c404c505000220142af88008fbf0dac1be8807010a028c00d8b6c8fb71cd43c884c309821f6c1d7836b0fbe021406d8b6c8fbf141400087df0fc21374280849d1006193440248078a0a00043ee47df8c760df43ef47e18a0a000440347db800228ec24f850109be137423f8045014603cc07c808701920ba43ed814106f20df440447db8fb60ddc3f04a3b8a0a00043ea81530fad28e624e8bf48e23124c3884a23893a19c428149ff8322065416489830ba629d22b0c193031e15840fc49d38b0a083a388c5bd0bde1c444c2c18f032a02e414a43f980920fe24c1c3770727174c1534097812e0e4c09c498180fe06440c9820e8d2b08d434a436186c20d7c03c409181222cb4272859692ff09d42b58b8692fb06cc0e4495d893a2e924a5c1ab144524b62f68919947e168a387c7230e1d24063728749039a00541f748cd868a07f20d2c2f9034a288a456c97f0dcd2256150829f05ca0a1a376c6ed0e1521de2a58a96901f011c57e410b8a8e042a406c3670c35202e1fd801f07e115e61338bad18aa29b42d7435d8af2098c0d3835c8ff702d416d80ea8fcb06a434447b783720b9c0eb46ef8a9609cc27f80a90cd2008c04381d50b3614542d7459f8b7228ba1c8c307147507ee340826b0ada2d8a0f1c49d021719ec301402182160e440108185031204f4415897b16a6100c4a588770f52257401b8c2f0f6e078c46682dd0eb1078e3db8403080a2d4c415874f0dde008409e897b02160e440c288770f522574248818912962f4c3fd803702e622b40bf88951016078c3f2857900e609940d382090652203a0f1cbe1152a1ccc36186f7067a0194406836f06f2078c0fd859f075d202e4bd810b072200840c2840310ee06244a582bb05a6202a407c047014a008c0438bcb12020aec1bc880d93a62f823dbcbd30ff60e44085840312f600840c4894b048e090c11c88cd0fca1edc480480b858e0b8448c892d183e2f323dbc04715e11b8e023854b034e029401181d48d7301a45fb46958a6a06c42c081cb0dc6168e20585a2824f09d40534021821620ac1c8897b16a6100c3d4895d17a61fec010802d0012001c01b803910ee233424f80d5182e1f045d48b9901f2252c4c08bc913ea246415d848f0caa09942de87e5024e17ba010cb5317a61fec41584030722042c3d4895d07aa25ec34a894b101e008424f80d5008a03cc07c8baf015a0aec45686b9119a14fc3db87e503362e0402b89f50146021c13c47b7880601cc57880a300f625f4480858103622baa35cc02116a6042c0228391093e035407c82bb01e602b44bd882b0d2a252c5e987fb08061ea44ae87c117522e644c08bc913ea2464247865504ca16f43f285ef033e049e19b8b0280432d4c4bd882b0d2a252c4078bd30ff6100c1c8810b0f5225741ea887709220084466853f05ba1ae424e847908e6260432a880b028e054c4568895010a130c09c836b024e04dc3f281030336073437386e913821d2c3df873307de17b41d3852706562032093c57900e627d41298127083a040c28d81e9040e0ca41b183a712321ccc2de87b68d73100c4c1814702a61ae24c1c2dd10171d644be402196a6) (ReplayFast.packedGroup 6 0x10040fc840b06dd287e28280010c66196432388010fc215a45b247ab8b061f6c09e850500021fa403681930322063c0fa86f50dee270439a87ab075e0e940e1863306f20db41bd88070fde1f840b9816702da1ffc3ea86590ca2195c01f8801100a200c3f985690b8a182c63a861507b213223d5c6f70e6a1bc437d85830fb6141400087e9147e0b7c0c2816d1496200c3ff87dd0c661944323865914ae20143f088010ff215a42c785470b59160e09e850500021fa402387ab0fe2160c3f68a1f100229e453d8a7f147e1f940c282650ffe1f9c32c8a4a94f706e4023850500020ca453d87e7034e09945e581d505ce14243f58209067201bc3eb4a7f827a000428287ab0fe2160c3f68a79143e20043f483af074a19641bc87ff02e6201a53dc50500020ca419b833f06561fac53d880494f3287c03685050326063c00087350dee29e413287e703f207d4519880906520cac3f58a7b8b961fbc0d482e705060a6a53cc7350d2e1f6437b80010a0a287c40081b9008e01b45e582e70fd628cc3f381a71536075463d836e9467064c0c78a98943f06e4023806d0a0a064c0c780010a9609cc43b87e503aa0b9c28a81a70fd62e4c3f3863314f5160e00085050f561fc409e87e9032206541b9858302fe059c0bb87ff0fba1f5451f80cd054a1c643978a33143e200c400854704e629fa2c1c0010a0a1eac3f880470fd201b40c9818f0fae323c4008583147e1f940c282650ffe1f9c32c8a4b067a29e22c1c0010a0a323c40087d70fd21eac3f8813d0b061f540c2816d0ffe1f7432c8a070ff2322e200844506dd160e28280010fd20dcc0c981910d221cd434b87d9041608343fc857b0b060fa464546918a0a00041d28691067a1f9a647c50500021fa43d587f106e6011c09e8191032a152c13987e514fe0a9464787ff157206143ee80cd0fa9323e28280010fd21eac3f88373008e09cc3f2813d0a961ff43eb806d191e201c0b687d50166324c319865119222e4a649c50500020eb462c87370af61a6c2d78bd9192315a44024c8f89de06440ca8047000214143d587f104e61f943f48373027a152c53f812d031617fc40186571306316450387e10af61fe42738089191b0fa42184a7f8326064438e87190d2e1cbc10683ad0af629fa3d5c047027a141400087e90312060c0be817104de1ffc3ea87d70fba1c1450687ed019a0dfc6468bcb0f56008c40080a5169601e42008b1c991b14140c8819500020aec17c82a50fd61c7c05886c501c91eae28280010fd2011c1378a0d0fda0dfc06687050fae06440ca8c8d10060b3c3d54c8d8722146c1fd844b08212c6613780470a9630c428a856b0ada075403c8b188fcb141400082bb179606e43f682c9057a200c3f5854f0fc9159e25a8566991731043f04ab9810a2ae2530c18514c132260388be2990f136c280420b832606441058429041932160c9818f0ac607e2077c0ef0909320e39a83ae9903134c0a484f289c3138427f4c7f893a042a63ec1930322063c11481c70dc227bc20581f898f715446374c798472274a63bc49d0cca180263ac04907f531ce37d89d3884e274a638c04918df110420843fb8a9a0fea636c191031e00b402380490fb6104429f81c6962306440c7803f16220722504c0d5141131ae34b821298d3191c1bd8c5898cf2f843a840f181a603c262fc08704c2029262dc231140d31062738430940f0de45038a56979b091c5e646a98322063c12381c480db01b428280010ffe1aa4620880087f712841fd4c5983260644503820c9897141400080d5094a200c16f82c90fc62e843f64c4787d2100a621c47515b9310628280010872103461fc5670ff130be2a683f8982715ec52a4bfd8a0a000424487fc89531414000852f0a7e14f43f9880307b212a41fd4bcd8322063c29f81c494ab02241f28a2108e610c2354cbcd0002141403687ff080220ac60786a894971414000813d02da05dc3ee87d706f20cf41d54a0d85da06e45e547ab854a1c7c36280e50f3b02cc3fe47058a0a000424687fc8d5310cc20846a78a0a0004044897b17ba0d2e21c880083ef1414000852f0a7e28343f9406d80ae1414000806d03ee1a9c03d8089010e100c4bd87e90d521fc40c48a4b17ba02ac3ed8801044e274c37f89c10e0a1f5452a82bb05c60d2c4014705982e100a354c5050002021c3f486a9044e08e4118822b10021f8c37187e68d5314140008aa70fba021c3f483790112100c3ec879d0dfe1a5c4e087350e0a27d409e818502fe1f5451f87d714aa0eb435487e30c661f9c62a869110011c163ec87050f561bfc4e08505000202244bd8403004a06440c7809f182620045fe827317a2200c3ed8411183f0b7c60dc5410389304e28280010fbe26c421a852f0fe62fc624d8ae787b2202a3efc50500021954327880317922012353c5050002015c0fb8aa70fba06440c780a50146089c09e8189030a05fc3f887d50fae28fc5f887e715ce099413687e90fb620041bc86910e6a1b9434b81c314aa00fc20187f307ca1a9a348c50500020e9434883ad06520d041968339100618cc32288050fde1fac2e487df0fc12fc602b81f7014605fc3eb80010a0a06243f880a5044e01b45f84bd38cf2131427f47df8c1615dc30b41f7808e1f6c024841103ee06245e980a102fe061409e802d0a0a)) (q (ReplayFast.packedGroup 6 0x1bbc19e880703ea1bc437d820b06d60dcc1bd87ed0fc203642758138870f18ac3ed8567080225ec2b5850500021fa40368193031e01ec012808517a21f74208838704ea09b43f887e714ae1bbc37f86fd0fae27044f78b6503ea28cc401833f0fd6201433785c6870f18ac3ed8567080225ec2b583850a0a00043f4806d032606444fa807300e21f9c3eb86ef0fe225fc401854114960cce28281930322063c00086ff0dfa27044f781c503ea0aec166832906660f143f683870fdd1bbe0c9818f14ae0cf437e89ef03e918ae2b3840112f615ac1c2850500021fa4023854b04e62c745eb8a530b5e02a43f884190c66166c31580850fca1bbc3ee87ff029e281a2b3c3850a0a000420180890ace1f8c0238b3a8acf100c1b785050002159c3ea8b570ffe0fb45fec04507ca2f062518a2096cb06440c78c1e96af100c04483850a0a00042b387d5008a028c054826d00f21f9c54887f106de01b40c8818f155a2b6c20886f513822d5c3c8867b183e200a5abc12301aa28ee24f80f28acf100c044836f070a141400087e900da064c0c8818f0ace1ffc556841116ae28ec3f882750d02049c5b287e700f22f042ae850903f216cc378857b085a1bec5af820d024a30da5e0c03f0b6a14bc63e4b658806022400085050ace1ffc1c2836f155a10445ab8a3b0fe2049c34082750fd2064c0c8818f0ada01bc5c385b50b62200c297857b085a0b8c0e28b5f0dbe1bec265820d06c230da51dc03f01c20e14036850500020b743fa86e70dc21b144f78adb0fce15b41368b5913ea200c03787d714762fac3fe4adb8a0a064c0c7800103f207d45198c850aba0ca419e87eb100a2b6c3eb4b578806000428285670ffe2ab4208803f01120dbc1c2806d032606440c78a910152028c3f8826d05ba1f9c03c81c30dc227bc0fc81f5146632142ae83290fd6201456dc5cb0cea297a556c04915330f9453fc49b1441159e2018089070a141400087e9143e1fcc02487ab152215ec2c787f10ace1f8250fc43f06dd1eae0248a548b0709d45e0456782c20b7463443ed887e10421c2c5050002160c3ed83ed0fe206240c1817d02e21ffc3ea87d70fba1c141c282bb05c60b2c16b88030fda1fac2e487ab1002151c2b3897f0cfa302c2fd86f906de15a42ed8781096a18bc3f0863919011eae282800107da1fc40c487ff0f561fe621c897a8f57141400083ed0fe2062464587fe882b0f9451043858a0a00041f687f103061f542c187db0322063c3d581c5038600b401f87f3070a200429e880307f612841ec8c4714410e1600085050b061f6c1f687f103061f540c8818f0f56070c01f87f3005a071429781890ffe1c140b887dd02fa1f5c09e87e9032609d420a840114aa0f943fc836f0af61e343f084b50a260e1426985b5041a18cc381878109e5105613a84030ad62ab420a47ab8a0a00041f687f103121ffc0b887dd0fd2064c0c886df0df61eac4008275143e100c4bd856b0102292e105820f070a15ec3f0866b0b61287e282800107da1fc40b887dd03121ffc3f48193032210041b7843f0fe6012452a857b0b1e08341c287e08f5710e464580208e531fcc393c54d09420f941fc456780da14140c9818f0002151c605855d0ada07e43f343ed8b061f6c09e850500021fa43d587e71496159c3938379100e05cc0b387ff0fae0fb43728735075e271c3198a990cb2200c400826d16ad0fb628280010fd21c9c1bd87e10ace160c3ed8191031e1fd40e283ed0fe61fe420183d9181e0fec39488008ff314140008a5507ca163c510880109421ca629e88028e4f159c525813d0a0a00043f4819303220e9439a86e50d2e1fd41f6820b041a287c3f945679496000428287ab0fce160c3ed813d0fd201b40c98195057628fc16f82c505a206140b6817710061fb43f587ff0fba1f5c0d585c906f229ec3f780ff06321c9c39486970d36082c08785670ff129ee14183510535292e00085050f561f9c2c187db0652292c15d8a3f05be0b14168817710061fb43f587d703561724196829b05061fba525c0010a0a1eac3f38adb149629ec39a8a7f0fe52b6e194850500021fa41b9837906da1fb440387ef02ce05b43eb833906821fac40281ab0b960a0c062829e94ff000428287ab0fce04f41d68b650c662a64400826d16c529ee5258735000214143d587e70b061f6c09e87e9032606441f686df0df629ec53f820d075a15ec3198a9916ca2b6c4004b65827a0eb428280010cb21ffc0bf81850fae1a443ea4a998a0a00042b685771002193c3174a7f865204f428280010fd20dcc1bc836d0fda201c3f7817302ce05b43ff87d70faa2ff419c834116221fac40280ad0356172c5d54a7b800214143d587e70b061f6c09e87e90a5e150429f8803100215b413685b50c66198c1d68a7986f61f82525c5830fb606440c786e50d2e1fd40e2852f14960fb42084a4b8fb20ca400085050f561f9c2c18a4b100e059c0b687d706720cb43f587ef14f20d043174a79835615dc2e5851d07b2100c06283e501b60a7c01582830379292e28280010fd2064c0c8837914ae083450fcc130ff10fb60c8818f0b061f6c0e183ed03891eae09e850500021fa40368193031e1eac194833d066e0cfc19587d70fd620143f7817f02ce05dc2e587ff0fba28fc1bc8a1f075a281c39a87f90dee) (ReplayFast.packedGroup 6 0x3c43f180290c86191c40083490fe103c6014863301560274113850500021fa41188229046a1fc43f388010ada16c45c3858f100618fc3f0402981561004012809d044e141400087e9005208c411482350fe21f9c400856d170e30d440187d501e21ffc50f87050fe601242a487ab07ca0fd455d8b290b6a163c1e787fd0fba1f5c33b87e1096602cc317812d990228d43bd40f18a0a000404e87e9005208c43f882351002089c11487e70ada2e1c4018025186a1f5417180ab080206440c781890d02296c5b181270b6216d4016841100de10b42c7852f039212645af87e10dd21efc3fe84cb0bda1c441b085d30fd60f3417287ec805302ac012809d044e141400087e9032206543f1804701e220042a580a9014a04f41a487f104561f943f3856d034e01bc5c985af03aa1f5c2c781b90fc21fb41bd80290ffe19ec33a88030c5e260c1a08aca8053000428287e301e22004055840106de04b401483ec825b02ac200836f004a027411380010a0a1f8c02380f1100202943f483490fe208ac3f3806f09de152c2b685af0b1e1f841bd81a703aa06e43f6857b0fca02a420f8099032606440ca87d503161c14096834f1006260c4ff871d0d2e084c041843f0d561dbc2a2434f8a0a000407888010a96027411380470fd20d243f8822b0fce069c0ea8027015615b42d7842d08562e4c5a585f70be212121a4c025013a089c02380a5015202ac13cc40102fa2c6403c83c3169503c602380ab08020dbc0008505004a027411387e904721fc452d81068157009404e82270a0a0004201897b01561fc407887e3008e2c74054820b900207c60c489d281e30004282840301561fc404e82270fd208a411a87e7100215b4039834f0a1e2aba012c09d0a0a00043f4808900320094201897b01561fc407887db045208d43f3880109da2f440c4841108661ffa078c0010a0a022420180ab0fe202143ee897b0046006403d809d044e1fa40c98191141a2c7439387ed10021c741bf858518d502ae04e82270a0a00043f48239045608c440087e70fc601cc371409d8a0a00043f4806d01e202743ed80ab0fae082c0f88089010a1f644bd87dd0d2e0de437781410e6a0eac3f38c5b06720cb415d82df058a1fac3f788030fda17240d58a7a841703c40008505069220041c286330cb219543ff88030fbe1274643840283e3027407883a1000214141a48801070a07c43f98049014602a413c807308060dbc556810683e303c40008505069220043f481f10dbe1bec63c8441187d07c604e87db000214141a488010a7e03c41c286a90fea2d9451f82c510061fb456e8c43189502ae000850503e21ffc1a4880101560dbc20087f883e300042828349100202ac1b7840115d625ea055c09d01e20e840008505069220041c28405080631c404480a3015201bc13c409d813a0dbc0008505069220040558107888a1ffa055c09d06de000428283491002100c5568c6e813b011c07883850a0a00043f4806d080225ec04e80a90156021403980710fba1f9c37787d6813b10044bd80f106920e1428280010fd201b40c9818f04ca1f9c0f880850fb202743ee86fd0dde27bc3eb8a3303f207d43f5855d10120ca42e584c7020e186c06186330faa28fc0a38a0683e310044bd804701e2000428283850fd201b40c9818f014601c43eb86ef067a201c0fa86f10df6082c1b583730fda06e406c802b08f604e2078c3850a0a00043f881f1078a01c407887e3008e2922078c3c5080225ec0008505069220043f484eb0a0a00040788803078a1fc41a4880118da159c3f983d907f503c60f880010a0a0d244008191031e14f43538c6d01e11a9e0008505069220043f483c5080225ec275cc730dbd0f160008505069220041b78c7106de100c0f880010a0a1fc41a48801070a01b40c8818f078a1f6c27587e70ac21bd44e086a7100614f4078c1c505760b3417182d90fda1f5407887ea8d4f141400085670e5113ae1348b00878b100c04480010a0a1fc41c2880e83ef11dc2fd41f1800214143f8834910020e140f884eb080507c600085050fe20f1437e89ef070a01b40c9818f141207dc134809d0fce1a9c0fc81f10ffd2826000850506922004200897b078a1bfc4e08c6d0dfa27bc3eb838500da064c0c780a904d21f9c0fc81f51012157419483430fd6172c05184190c3619e44e9c4390ffd07de000850506922004200897b03ee0cce21a841083ef141400087e9078a1bfc5238019004602143ee87270fb600943eb834910020e140368ab1083607dc2a687e70666200a393c505032206540008a0d17961fb415d830506fe1f5406682a48c57022440745c780921c9c1fd83d90805159e00085050692200429f8191031e071c016803f14121f521e2c0010a0a0d244008385078a008420084eb86de31bc0448401009202a4051826900f10f160008505069220044e987e8870f172c30d4349870a141400087e900da064c0c8818f0ace10044bd862b0fb60e1c016804908220f143f8827512fe2f7c20d88030fae1f9c2a08333038e082c370836b13de07d41948349079619dc40243c58a0a00041c3801b0032159c200897b070a1fa43fa86df0df6295c105880706d60dec09c84eb0fc10e1e2b3840112f60e1428280010fd201b40c9818f070e02a4051827504da01c43f887e70fae)))) (q (q (q (ReplayFast.packedGroup 6 0x122c3fe4333809a2f52112c04b141908862e5880c84170d4414341fd807a10420fcc56301e107d62a38b9a83e3064c0c78241067e07d2078c193031e03c20f3c5bb0521041e0e487c9052103c603181f881630dec106409d8ad22a4a02fc193031e0cf402f4091936e070a036c329178900962338a3c803f007c012806d0a0a064c0c780011002021c04887d5008a02c4113825d04b2094c3f887db0fce041c201897b0952079c3ff818501461f7c0388419013a1f5c404833d144607d440186f5138203c20f3c10712f6000400f85050695041e0008505004a02c412987e704b21f6c12e87f1044e02443ea801f100201b420081e706de158437a89c103e102c605880010a0a02443ea8045004a041c5788402820f000400f8505100210041b7802501221f540228a41020d07c635482c50fda0fa45df41e78a0a000404887d5008a007c400853f03f903c629e82df0d5102c60008505003e200404887d5008a009404380b112f602a40c289d28163100405280a902ee01e2048c025000214140708091057628fc3f8825d03ce1f6c16582e30fda200c0dd80b10036177454340b1804a021c282800101220aec0708a3f0fe209740f387db05961fb40dd838d044a007c171880305ae1fac11080b10b2e1004078836e8163176c33382b301620f1a078c0010a0a009404380e1012228fc3f880f10ffe007c222880083cf00940238127836e2f2a048c505000202441b7801f1002041c01280010a0a07c43f18259010e011c054813d152e049c3f8809103ce1fb400f88010322065455c817f0fba01e41ba80cd034e0a94533871f0e4214bc2a785510d8a1efc40184110caa12642f780e508de1ff20f8c0010a0a02441b7801f100231c40008505024e1fc4048836f080607c4000801f0a0a20041238025010e01b405482530fce158437a89c1179a1aa40fec7f30a7a0f9440184a1144107c60008505024e1fc400f8801048e02441b7813d03e2201c0b9810683e3000428281270fe202441b781e70fda007c400802500da06440ca8375019a0a9438e87190dee1cbc2b086910fce2c243eb412781220dbc2828001003e2004083809108060dbc2828001003e20040128c711485024601280870002007c2828801080207f412e83490fae07c420c820b1556203c57c8049003a1f6c208844b0ffe28e404888030fba04fc093420b83fa10044bd85050002007c10541f183fa10044bd85050002007c40081f1066600921a4c02504ba05f455941fd83fa141400087f106921f8c0128087008e0964054813d0002007c282880100da064c0c78a97153601c43f387d7048629f21a4c1fd080225ec282800103ce1fb400f8801004a01b40c98191031e065412384350fe601241ec8af118ea1f9c401853d0d52027437086df0aba20244f7871903ea28cc4c1832906560cf43f587e10fde1f5c2e58acc866709744fa41fd880225ec000801f0a0a20041998025010e000400f8505100201241ec8c751006195432987f101e21ffa0f3c001003e141440081e7080225ec57589d283cf100c01280010a0a079c3f9804907ca2a3a0f3c36f0002007c2828441100103c6012825d14b502fe2de898481630d5c0f3409d8326063c12186f31365007e00f854b008e0094130859d0a0a063c0ca8001010e2a5c0db8a6701522f2c0d48515034e04f415d87eb172616bc3f38633078616442c987f10fc2100c4bd8337080a01c43eb809d06fa0ea43998713051e02fc3fe409d866e04f403685050326063c0ca8001100e05cc0b687ff0faa1c1426780b1051e1c5438b87130dee1a6c3c0873303fa042458583a90aca0dc43cd86c90201007e3ed8025010e09842828001013a1fc400f87ff01e21fcc02480a50692100c2c98a5486930124012806d0a0a064c0c7800115e2105c03887e718ea1f5c11d833d100607d44ee89c681e30004282801f0ffe287c0008505003e1ffc200843312f5007e0008505013a1fc4012808704c203c42c980290cf6200c16f83490152007c53a4349804a021c2828001027a05fc0c284f50fae1f54218812707ca1fca078c0010a0a02743f8802504c2100c2b58b5910060b7c078813d02fe06143eb87d5024e088e63287f28317126c40541278a0a00042a084990f3a2c42078c0010a0a02743f882df004a021c130806d032606440c780a913ea00b4024807100e610443eb87e70a820cf411d8aef039102762828001013a100c0788b7f0ffd03c604e84030a0a00044bd8433181e1fca04ec5050002009413084010b260dbc01486810ffe02742b685af0a920fb204ec0010a0a0094130859300521a043ff8401010e02740be80a9003a02ae1c48222813b0dbc012808704c214140008079014a10fc02487f2805316c428485b2804b141400087e9013a089c01280ab080200a431980f10ffe062c40083490fb608c411487f10fce06242b681270b6a16c4037850f0a1610b45af84cb06c20c9610083cb0c2e0c940f44349800214140c5880101e21ffc01486330156027411387e914ba2e4c3f8856d04561f9a0c5c0010a0a03c43ff80ab013a1fa411c82350fe229743f140f180520274113850500021fa407887e3008e062c4008239045e194c3f887e71006069c1c8418b83161f84000850501e21f8c014863301560274113854b0b1e16ca0c5c0010a0a) (ReplayFast.packedGroup 6 0x164c2c786890fd21f8417687ed07020e4a068c01f000214143e980b1138206440c781c3005a00f420a87f280bf02c44e085050322063c00083c500be1f9c2b681fd01a216d42d6822704ce1f6c0f884030856080c40182a516ca070c3f9802d14fd080e1e281fd01a207c4201849d044507c6000850500be1f9c2b681fd01a216d413383710fb503460fe83c5003e000428287d30162270433d880303e2100c5f8841101a21f6c1228b6481a3080c1e286750c5e07f40f8840301a21f5c1a08505000219a43f08195032219ec40180b1148e0a944c187ed00be1f9c2b68713031e099c0d386890a3a0b9c2db856484070f1433a862f03fa07c420180d10fae0d0428280010cd21f840ca81910cf6200c0588a47054a260c3f6805f0fce1c4c0c7851b0ffa0dc42dc87e30522099c3f582e70d1107f600f80010a0a1f4c2a5818b048a1f6a0f8c50500020f1433d8803003e1f4c05889c10322063c15281f10fb609145b281c30fe600b454c41f18a0a00041e286690fc206540c8867b100602c452382a513061fb4319805f0fce15b400f87d309d6099c0d387e90d1216bc11b837b05e615ec3ea815d18b103462828001078a19ec40186690fc219d4317863300be1f9c2b680b1142e291c0c881950802130c03a8a8b0a3614341ec87fd054a10441b885b9091e260c3f185e90fda099c2e781b901be07542d782030032166c10f824e80bf0f1400f80010a0a1f4c120818b01a2017c3eb81fd06de10042b5897b03e2015c54e83d90ac107c600f80010a0a1f4c120818b01a2017c3eb83c503fa0dbc261856b03e107f6120806315b507c651981f10fd6201433a82208317007c00085050fa6152c0fe87da81a3062c37b87350de21c8c37d801f000214143e9824101a2100c4bd837109c61f8c2fb8567172503460c586f70e6a1bc439186fb003e000428287d304820f1406885f7071a16b22fbc01f000214143e98241078a18cc33a867b0c5e200c19f82a5075d13ae2c989de89c7007c00085050fa60f1409e8157029605743eb88070faa034420183fb8986165a068c5050002007c3e9815d0faa052c40380d102ae1f5c09e8193032a138c0498139026e0dac07e810316821fba0c5c01f000214143e983c50a12144c2b5836f031613aa093c25b024d0f1600085050ffe0fec1e2836e8bb7152c1ec83e713a10dc600f80010a0a1f4c05889c10322063c12281fd06e2070c01e803b0fe630ac3ea41fd816227040c8818f0a5e15240fe81c687f7141400087ff003e0e4622387d286e3141400082bb05be0b1416e82d110061fb43ea87eb0bba12944fe42bd89420d42152c50500020aec16f82e105aa0b243f187d50fd61fb40258a68844702c452385050322065400082230fc20a942e785dd0fda0ddc15382bb057a0dc2152c0b10e2614140c78195000218042fc82bb0b6e17242e287eb0c5e0cec148422387d202c4523850503220654000858f09ce176424286010c62032c06f82bb06d60a943f640b1803e141400087d304460dbc05884ea871b164c3f48193032215ec2c78a79041903c62c987e88163088c1b780010a0a007c3e983910446100c1f280010a0a0e1440080f10fe2007c3e986ff0326064424d8a210032013c3ed84db048a10c42bd858f0b261f8405887e884470004282838510020e343ff83fb0445165e26f849f09f516161cc8b6c8acf096c2d687e90af626021f6c50500020fb21c6c01f000214141c6456585221faa2b0c43708210e4622387fe81e3000428283851002007c3e980f10d021ffc1c880010a0a0e1440080f10d021ffc1e2c01f071b0f143e941078a0a06440c7819500020ca41ab835f0fd618bc16c85bb020d03c60008505070a2004078840112f60e342a48411003e10dc3e9453f8a0a063c0ca80010e9a0824317832906ae1fac16c81e687f7007c00085050fa6100421b897a87db123c3fe438d871a1f6c1fd80010a0a0e14400801f0fa61bfc2d6853f0b6903c62828001070a200400f87d301e215241f6841081e30dbc1c687db07f6000428283851002007c3e986f50b6a089c13580f10fcd151601d87d48a7f15ec113825f13021fa21fdc0010a0a0e14400856907f618ba27ac42f005513ae221841081e3102c07844a988761ffa1fdc0010a0a0e14400801f0fa61bd42b6856b0fce0dbc11e81f887db110c1b743c5880210ec4bd4391888e0dba1c6c0010a0a0e14400818f032a09c41c887e7078a0e243ff83ed0c6619dc33e866b0c5e200c3f08349071a28343f685d307f60aec17c87eb0b760d1458743fb8a0a00041c2880104e20f141c487ff07da19f44018349071a28343f6854b0d1206a43f582570fd20b0c1d5438d803e0004282838d0fa50fb60008505070a200461883c5800214141c887e7070a2004138854b003e1f4c37a8193031e157428a85690ad61a24317836f05f2018c46687ea872300042828385100209c42a5856d034e098c344880305760be417687eb0fda0e243ff839106921fa461883ab8322065431986770cd618bc3f085bb0702174c59585e88723007c00085050fa60e14400854b034e15b41c487ff14ca0e36027844d08210e261388bc284c7153c0d3830704c61a221c2c01f000214143e98449087a30fa1b8caa50fd50d460278a20869f01dc3a6434b824201da1a4c5050002)) (q (ReplayFast.packedGroup 6 0x22d240fc00112ed20560008998901f000449c480d800226aa404c001131d201e00089a6900b000449b48038002235a400c001135d1ffe000893a8ffb000441c47f9800226423fac00113591fce00089a28fe300044ac47ef8002243a3f6c00112f11fae000885e8fd300044d447e7800221fa3f2c00112691f8e00089a48fc300044ca47df800220ca3eec00112551f6e00089728fb3000449247d7800221aa3eac00111bd1f4e00089108f57000448d479d8002248a3cdc001123d1dee00089168edf00044904729800223a2393c00111791c8e00088668e3f0004421471d8002237238dc001103d1c4600088f08e0f000447647058002239237cc00111dd1bd600088968de7000444646f180022262377c00110c11b26000889a8d53000444946a7800220f2348c001113d19ce000889c8ccf0004436465b800221a232cc0011101190e000887a8c63000443a462f800221c2308c0011075180600089088bef000447c4567800223ea2b2c00110b1158600088488aa7000440a45458002238a29fc00112c91416000887289d700044ad44e58002257a271c001122912d60008966895300044b544178002224220ac0011251104600088a887db000442643e38002209a1e3c00111f90f160008946877300044b043b3800224721d5c00113350e5600088ea8727000449843918002262a1c6c00110f10e260008986870f000449743858002214a1b8c00112ad0dbe0008948869300044a643478002244a198c00110490bc600088c6854b000449342918002254a12bc00111b5093e00088ce849b000446542258002230a111c0011081087e00088d28427000446a420f80022542102c0011311080e000899e83fb00044b841f9800224ca0fbc001133907c6000882283d305fc0f3c06f014d07060008211042608ac0f041958b7219343b28a2f0f6a064e29085e8832303a423180e2831f0dec2c482108317154c1f1416988d617ba087c9c3038502ae00c80aa820f083438d82a681b305d4272839481a30254015405f8a9e017c33981f681630d6c1c34075830e035424f835480c719c4540405f8a9e0c1c541401f8b8a176432d85f880030004282801f070a200201ec20704a207a200fc01f000214143e980b1142e27040c8818f00be1fc4031852f0a12143c2a4854b0a8e062c20887db1006089c11e823307da00f43f387e90392041c15d82e3059a08043ea87ed16ba06ec1e38ab70c6619dc3fe85cf0bca16e431740638002141402f87f100ea200c33e80630fc609c405fc307017e1a22031c0010a0a017c3f880751006018c11380d1003e000428287d3016227040c8818f05760c242a281c281a31414000805f0fe2018c12f8075100619f400f87d301a216b406c840112f6166c2548505000201d440185d918ed0366000850500be1fc403a88030cfa03442d68403085a03643ff849d0a0213e454180f18302132a06cc36f003e0004282839081a30004282805f0fe201d4401867d0329018e000850500be1fc403a88030cfa007c3e98193032216d401480d1013a15b42b580f10af61fa431787e708060dbc217842d0b1e018c0fc87e10df21bc434d86fb041e083403e836b0702201c3f680d902720bc409d813d02d205d41e380fd0fae1ffc19484b5021d06562888c02817f146460140758002141402f87f100ea1f8c138809d0c5e02fc05887130a0a063c0ca80010d1206a40d387eb0fce16ec1a2829105b60b0c3ea82250fd901d603a801f000214143e980b1138206440c781fd0fe605643ea803b05c6070a0acc04d173903462da80290ad62cda05fc0b10e26141400082bb060a0be43ea87eb017e1ff203ac0010a0a03443ff834900be1fc400f87d301621c4c0c78195044e03c42da86770c5e07c43f48075047a1f8c0ac82bb05f21fac1a281e682b302c43898505031e0654000868904ae06a402587eb0faa0d142dd82db052101d611380f10b5e141400080d10ffe0d242da81f10fd2164c4bd840300be1fc433587e10cee18bc31980b1142e1f9c1018159040a07042dd87eb06ae06ac03a41c18bca07042f442058a0a00042e785d30fda037c0dd8a8682b318cc05887130a0a063c0ca800105760ee403a81ab0fd616ec148834706621f5c10287ee80eb0d2400f80010a0a1f4c05887130a7e080420b807503ca14743eb87ef0b6e056425b83350c0e272458686108407000428287e7003e1f4c11380f10b5e1fa42c9840300be1fc42ce80b1152a1f8c12681b7175a0d740d3870703a600b402587d705761f540ac8c6683e3089c000850500be1fc400f87d3046608b43f187e7034e1a2415d82ed05f21fb41d587ea81e3089c000850500be1fc400f87d30a2a15b42b587e7080608f411687e30fd21a242c98b31076600a2068c0010a0a017c3f8801f0fa61a0406882270b6a00a42b6856b0fce100c11680f081a30004282805f0fe2007c3e980b11382034415d81f10fb60b8c16687d50fda061c06981fd0fe6126c02680f883fb06440c78541007a071a0f8c2710712145434440d18002141402f87f10d0202c452389c1032206540fe840301a2126c20881f10322063c60d41fd8002141402f87f1003e1f4c05889c10322063c5f88c5708221f6c01e81c281a30004282805f0fe21a040588a470322065406881f18fc609c41c480290a2a) (ReplayFast.packedGroup 6 0xe42000c82d0f5600045a98403040a03841c683c106920b4461184e50a760f7401c80d5008a06742198389093e061407980c900e2312426180a3044e13ec04381cd09ba22c437487f90b1606c42e8852c8783308c27280d5008a0f0437543f38a8217aa070c82d0002038406382050f562d4c20183f309ca14841c885df06922dfc37545df96a6100c3d58521072215ac1f984e50a7600d416b81bf033a177c0e68227046208ec458872900e627d409e843307122d6443e84990ff613c43198641005216443fc45df96a6177c375c4330711177e3708a010dce1b141d084030ad61eac05a80e10f260a5c2db85df10fa12643fd85bb027a214440445df8a8e127433d8b59021616b42fc8261061a177c2cd452196a6100c0e083f3806a0b5c0ce83e700921ea41ec8bd112120fcc1c483f5072221f424386530a5e13c43fd813d029205544138b1f0de913c636186c70dca1efc2f683158a4223120dbc1b1036d034e17b80d3008a2b7418a80f6836f162c1bc82310a5a1ce41d340018f5606dc000824e88b712942788a89062b05dc064400196a6100c1c6800104e60e4461181c1886a1392000cb530806011c00081c111cd0a06465838880032d4c201828106921eac00081c1830a0e2461188ca80032d4c3af86eb0ea603540238403015213c403d8085010e21f441388b105aa0de418a82f3070e116c47588cd0e6a1ccc0008697148e17542c581b5038209f415348eb8cae190432a83890ff20e4424f8a1891cb0ce405d8296919b0b5447583a907220ce45ed86f488b7100c0a08c3b0de90c560238bca8503011c1378183060a239c5e541b781c2031c5a9882d016a06dc466824f008e0d2416988e512161fe422d870d1636139401b891101d61afc54a89bf14021ccc21a83910a9615ac13985af121e166c62f8a6515e2015c03881970e521bd419b810907522d6c1478315050124465a982050b0e2c6c272804712160b4c243849509320e2443e8793175e209c1be84d5121e0ea439b872f0d8a1f2c0718627019a173c1c388f7837223da487c6330c8a204c1c8490d89ca242443e490b82a6051c37a8c89104d23965a98b1b09ca23941c48435072215ac1398669172523965a98b1b119710cc27248138ad620461398b928f270ca419c8b670de9194607180eb019629121bfc665181908be19d8651075106de41680b5049e011c137822f06fe2394054813d031209bc023840316a62c745068793104e0e1c1c888b1071206dc5e5830710fa14c44654793902610e4408437f845e021c458422f84de011c201890b00f6008c0428b1d141a2f2c15d83070f2607540d38b53104e0e1c43e820507221ca4066837f036a17542c5822f16711e4e5a9852f0aa2209c1c3887d040a1394066837f036a17542c583dd0f25242e5a98403008e09bc054818907122c7421c8390881f09a40f4410d8212103c0864909894230ba483c1bd005524161b982371405240e1bb8647140523fe091820681a3035402581b701a123f613a8c3491f708a40ef8c4e91f306dc0438047005523de2a789fa91eb136c479c593012a3232214c07b0af610a46468b5291e3012451048ef8d861b9446948ed8ad22e4a475c655166523a60c280f28adf19742b748e582e22bf2471c551139d238602788c891bf09243ba438b871604e246ec1ab0a3913f633c84c509f9236e26d8a7681a30fa406848d9893e05bc50c48d786e606d410842af87d2022426d802b055e121246acae10bd9234e0d8853b0395234626f80db0909233e0c288b69057100441548cd936a2d4a02fc5c5060e017a465c4970ca62942464c0df1741231e31e8b12918b14a40e4439987322dca461c5f90a2216b2460c49d18b922fe32a82c90bd9187e30f87690f9d22f62fd88bb8a2216d245cc04717410e5e2a8804f03ad041609c8137015204141c5839682531904170837b02510bee06a8bd501e60bec06448b789b6127c280479989b612740bf85008ecf0b843cc40f18a0203c427c400180021d9a3b0c0010ec1000e00080028d0b0004342428580020a123b1c0010ec51a1e00086868a0f000428341e18002078245ac00111e922ce00088f291130004444488b8002222a458c001120522be000890c9157000447b484580022112423c001108d2176000885c915300044b448a7800224f2452c00111fd213e000884e914700044b6485580022152450c0011209227e000896e913b0004460489b8002236244cc0011191225e00088d0910f00044434893800222fa447c001111d212e000884a912300044a7488d80022382442c0011109220e000888290cb000443248818002242a42dc00110b521fe000899690fb00044c6487b8002255243cc00112e921d6000887c90e7000448348578002215a438c001132521be000896290db00044d0481980022062410c001104120b6000882c902f000440b4829800220a240ec001103920d60008834906f000441b4831800220c2417c001105d09fe000827e85030004140486b80022502434c001127d219e000886e90c7000446248618002250a42fc0011289216600088b29037000440d48538002218a426c0011141212600088a49087000445d4841800222c241fc001115520f6000883e9077000445148398002229a419c001116d209e00088ae904b000445c48238002))) (q (q (ReplayFast.packedGroup 6 0xcbe31f85d30bd10c6e05c82db17e50a3e0cf832f051e1c3c18d42fb809a0bea360c4010d9502d62f785e7090e2e22000c001016a1b041c283910d97112445146c188022d4c1c2843d0721184e21b83848b67228c221838488170f9c53f43f786e60a9a1f2c04b07ed036604980d887a715dc3388a5e845b012c52c40bf84e219f405f40fb80960c1407d41d99176180a08bc2ef045903d602581b905e6076205dc13d09fd02d63d580f5000220b405d890f040a100c11388a3070a01741a48271049e067401885b304be22c40d883e5038604f4370840b071a02d40af868d022e0f4c272440b888e102a2ffc4e916f216ee2428139071e17821f2c271049e00c411383e50362043a2d9c2bb05b20b5c15f887d071a08b41c343e584e2093c018822707ca111c1c48b9502ea01f441343e58886111c27281178712126c46d410185ae03aa05dc20501ea089c000882d0b66093c487840307d226d40ce8b51070a040447886e707ca111c05a80bb07120e3408b86f48b6700044878403136a0fa45a88385088e0e2422184e5094f013c53f44078bc212121f2c05d080e1a2a16ac5dd11ed0a5605d805905290ab62a38b3c845b151c33e8b3c81eb000441680f505aa1eac1c2834907fa2d4c25383e507d6152408087530e820f7c156887d0a920f940ff809d040a1fe440485d10c6a16ec1168681071212fc1c68571809a2f0225fc2db02be2432116c2050a920f942d985b50af6164c289856d116227344e88729071a093c11682db036214e456442ad8cfa0ab40c544a788861392205c3fd16a60e241b6c681030e22da16ac91311450ab628985b483ff163c3358028826719ec25340f59226000441687ab136a2d441c280f5021b111c1c44101805e00cc080838d09461392080c02d0066288427240f5880603d44da8b5100ba23d426d88b1046e17fc37a80bb067204041c6849f021a132c40484f909f612fc319867b02de044443e8827137e0b543988afa821b0ce405d84db00ba19d427c84ad022207fc36841018bfe1bd419c80bb11ea22c411b80f50ebe1b2c5a882d3005e0ab440481ff0d861b4439a80e3021a0e94099836d020107fe33a805d0dee110c20584e503fe2d8c2b887288bff23d4458823709b603d45a88117071a02d4169802f055a202433a84c509fe13e40b58487104e03ac03e86c0855b00bc16980b511ea22c426d84ef01ea1d7c3b88b5100ba0fa419d82ad0ff210a633485fe855b08dc31d837b075e1cd439b872f0d6a1b143e5809b0ca201f421485cf09ae189a08bc8f51162136c07a849f02f622dc50c84fb0c6619d433d87f9095a202443e837b067616ec16a83a90e621f1c205861281eb0fa41d0813d02ba055c0a58163071a1bd4413838901aa127c27488d90126165c09b88f511a204e408b810301ea0ab41cf49138002243a006c3af0e6a1ccc35a8713052e001c00689f887f704f40ae815702960e3437a83fb104d2436017890c922317442c3837d0c82189a487c40116a60e1421b843b09ca31941c4490d892e1fec52685e892170aec03184ca91e30b440e18523039907fe0cf81fe91d715b412a85ae91d3016c12089f8919b15a433785b4918b09cc2d741ff866e07fa460c67b10251e2e3dd87178e920fba314cb15075d17fe2c780288beb164c2efc26d1579148626d88c0892b18a42f043c18b3218b43c84295852a1a2c38b42c1830a28ea000c00108021e2c1f583db105a228c1e980890782093c02383e911920e1c3d588c50722152c13980a50152015c09e85210bbe0b041c681770bfd0b0605a82c1006e1a3457a86bf092a038c1c480cd1572209a2efc54b032e067c0ed87290ada14742fa8b928a43011c13980a9027a029402b854b07a60e1c3d5887d0586177c1c680b5006e126457a8197033e14842b687288bbf06142ef48c58f160004200844111451e4e293852b05511e2e00080890782093c02383e911920e1c3a98741083e13941ef8551121223c44718a8d10fa121c239849b0946144c1028a67191a0e241c688b10af614841c885310ca62892290c273172602a40ed83c3061d0f061028001105a1eac0ce840111460fa43c983c1072214841a4844109ca01244788a7f090e128c1c4838d016a00d43c5452187d210040448793033a228c22084e5009224244788a7f10fa121c239847709460e2416c838d0ca602d401a869509e21944458813d15510f06416800107d21e4c3d5819d0802228c0448521069223f41c680b505ae00d41e081c90dce1b1446284e507a61a2c02b806717f61bd2462c08911fa0e341f48049121223c4548887d090e04f43fd452180020fa43c983c10a411e4e29c853b12190f0620088a307d206cc0d883871162037c38088f500920f02290c001105a1eac168819d0ebe1aac044841f013214842438473191a164c2c788b10ff208c41bd81c50dce1b7c37286c50df61cd40c780830dd60e2424f849d071a21f401a81470ff51bae323814f07591486000882d0f560b440ce840111460fa447884e500720f4c0e486e10a42177e21f83888a430b440ce84011146022447a88b1046214845c08a1300ce1ca437a852d84da07a2290c0ad016a0e3402280d511d10f061c480e1887e1392000cb53080603841c68c2309ca0004219838d10fa129461184e5071206145d88435174a) (ReplayFast.packedGroup 6 0x1b9c37486c50e961efc5198819030221dc46d8837093616e41f183d114110d8647a8821036214e426d8275031202245af842913ea296c3fe802d0ba20c9441b84cb0c6a01bc46a82290e350c963408569013a21dc1b0850f0a160c9403c46878d0e20bc41487df18ca2dfc1f1842b886e154a029c54b00a628843ca842b0a2623123d7c68109362d8c04e85130f5e03c24c3c1610cae14dc50f47c985ba195c50d445b8a72195c0b080250d8e03ac4c3845a833306643e48a10948b0c2c4934a41830a2d1251fc8070b7217aa51ec2290e5128ee42589eb10b928e62dc85bd0fb128d629c8587177128ce0a88bea9447130405841f38c9e054c0f94a1f85c205a250ec15b0966272250dc53913f5282629b8c150bd511a624685d10bda1ef43628781165e11a4279445b8a72116a503c1b311a927de29d81b111a6235429389f693ab0eb44ea877493ff097c54249fb9232072a312c7cb0c491e2e2ec86650bf213e42e284ca88db1244362874b188a03aa0b4c49308da1b0c363874902d111b624980eb08b611b43c549b99372277a4fbc48f0dce1ba43a581698f7e05a41f749d389b6274a1cdc59507350da61b483d293e708c446949ef8b7218d45c249d38d02151c24e89d30a011cee39d86da92cb19f42a385c9183211dc4b249eb8b722f1a288c2751242151c33e851093c7172463f49df82a62f824eec4db093a19ec46689db89f21e6426549d78fe208c43f749cd82aa2f8245ec4db093a2732288c8bd0a2230024e9c0f10f060efc46649cf85a60b1c2718c250829007e00f88a8939b19fc0c48500811b02345bb49c785760b5c4e3879c915b14e411988ac929f253c454446f89261b9c37486c50f7e03ac074846f01962e242f549cb8926072c46a86e70dd2173c36287bf090a064c065846f01cd271e150835906b6132c07883bd09f527162628220938705740b0885492331b9c37486c50f7e116a2bec5310afa24641cc498f84c2263a0ecc4a50a8e19f40ec4133826626ca357cb950d5e063a4d9c67b116d04ce26d817b099604ca461c5470bb2163c33188c2935f19ec46749ad8bda16e42e88800935717443f849a9911a08c438e49a785d21052396c2ef0e5924b62928527125916062de84e2820316042d140b9817204023abc5bf01721d5a030c4b902ba02cc0308af2934b164c2a488ea93470b8c24b85390ba22ef2270c18909c126862168028933f18fc2f6499d8a3a15dc403499b8d2e235a3d0c42f00511a8635087a10b45071653881c4915b22b40e541d184de0742270c66d09c126660728a1d0221265e2d48430932b173c5644993848e0f12047c08f0861264611f8394931f164c014498d832e07d22d2c5a508610ebe0a9833d075d262e4c5862f05c60bc24c5c2e105be21924c4c6570ca60a424c3c7bd08d2272a4c2c19f0f0d260e2de819d0ae52606256896a8c6f18dc313497d82f62e923e6c7750366175c3e6495f8062257a007c03505be09140ae8be5001e1b0a4bdc49d098219c427c847d16d1249e2a7849d0cf615ac2fe85ad1726176449349798c66064a49cc153127125de16f85bd12eb0674472497385ba1d624b8c19d12df0afc4be496d833e016c34641db8a96076a4b5c0b7006e0f543b84969853a0a6c1ac80c492cf26e459749658cfa151c2fd43158f761b9c18a45fd8bfa2da24b1c7490ead25860bd84ca92bf066c47489c313ed256e19b855692a7130433c895292b3062433c8ad292af0d142ab4955936e06424a9c1890f211c561a1893e8ae714e436186c70dca1efc18ac3150bd502be0aa80ae854706cc29c81c885271b0c38a873501c603ac1d282a308c20a4a2aac57304ce155433d85b492a302dc2498be4804b122c32b87850f7e00944e4494f8b72064a4a6c031048a0ebc39a800f8d6a1b944fc800f13ed25261b2861a928f0f54499494580b2055c4fc494382a6275a4a0c57f0baa06cc0e286df08421a82494c19b00ca054c494845f123524ee120805b005e05740cd80b7127524fe0328c32927b019448d493b93f21ac4359868d152a117c075493980ca2bd249bc0bd170124d62dc80b492670f7429b83ee9263127c0c28a18874f27ac1d3492f8482052c1d2492b88ce064a2abc0c1033e16f45818192896f155c4e740af80ca12dc05789e1161523c64f98ade8f931f244784929806a02bc5c0492784b6166a492c19d11e1248e3728ade9243151c605491f8982271248ec4cd09e5246e05b8be50d7e26fc01a833d033604442328af4922f08ac58341db860a09c40ed46e384ce1b8a369c6410da5116e2498a1a863716f418d42ad85ee0ab2028c05108b513c629c84f0855f037c1574915809e2ed2489c4a51761240601c89008eb300fc3ac48bd8a8e22f2487c231153d24361648ac2918f0b3457140bf8a9e02fa375c37d0dd50e6629888c68117022c1cc40ab803a02aa47bc2c91305104e0c3841291c3122c51a48d9893e2e623e0c49f0f811b462a586d0919b151c466417582ea2eda468c3e711c113f60c084fc8b2f05bc2cb41f58ad207d245dc54f180921de0c08bd28f8f09d461641bb83762ada343c6870d311eae251804d01e517be1d689db054d074602381d08327064c2f7477197de03aa3afc04710ed1c3e0aa89d6865f125c167832e8def122c59246d184e20272365c56913c5)) (q (ReplayFast.packedGroup 6 0x1b943df86d1044e2bb2368c5b5013a18cc49a88148cd700bc24980b7080615ac01083b9113204243408b4d05c62cbc02c80c50d86260c35a84e313f2089c11e82330b6a15141e3850f0a160d5c5358894876f100c2b5813d02a2051408483e707b215245e88c6507e2006c00c884108e62de409c8b2d0b3616bc1db85ac82130ee45a68416818f100c0108109018e184460784330a09031e01084030212031c42b8c0f0b7710cc43740c78042100c084848b018e262c21985bb07ce2f44607802d0446116c42545bb891622641e2803508b5031e05b8021080604242b580c705f216ec11183ed006a0b8c29c8b2f080a152436187eb0dca19ac2da822704d60734351c19b0e3d16ee05b848b080615ac0108c0f17be09d40958899018a12cc01a82e3165e1014363898309521e14271866b139216d4325850f0a1622a44f4835b096f182c44a42f988660082063c02108060424245856b027a05240aa80c70256088c41e83ed006a0b8c29c80db07ce0f642a48bd107e200642398b79165a1fac422859b0ba218fc0d885af044e2352095cc0f17be105a063c155027a02dc24584030ad600841ea8037128e1d1c34f88e105f2088c353885d098e19dc11080c7108e04ac0ce8057002d0be65ef8bdd0836221c02b87c3111104262b582f90c86219443a861118ca14e45bf8505131618bc1ea848f007224cc3a38749137e28043dd89eb1106130433a8851141e04f40b986ef10a602f44bb87d70b96186c194835306ca219c39180ff00ca042217cc0b709260be410f887110ae00d41718c6510de0f542a084b7165e1b0c2108716896f2dfc1078493027a051c0a9885110b21b2443684df01b6021462485b90c9a04e4113826d06d61c1c195c33f074d0be617c898b06560f4425b83ed18ca215225bc493016e15ac60783b911320f1401a8539165e1b1c4c187bf09c627ac45484c10cea172c507861b082e0d942a28469847624a21e8c493016e00dc4f3894686570be4249813d0656088c42a884b006a14e4632885107da21744a389f113d50cae09e8493181e0f441dc8899078a214429c814702a622a420884170b72193426f80db010a314462481390206089c136836b114e151419583a687a304f42498037128e1d1c3a4874b0f761b9c1e888971122054c378807113ea089c13088d311410f4629b849310a20f443c886330cd226b40c943d1806e0f5424980b7095a10643b289f50b72089c130889b11a622ba17cc493016e0be409e83d10446215401a8b2f18ca1b0c1f68749128d0f4624980b7181e2dfc1dc88970072259c4a342f9892602dc17c822310aa00d4632868110a21e441f6885d095a0f544a383618b72258a17cc493016e303c5bf8bdd08360ee444b8057072a0f5401c894701d3066c4f64003800620b2059c27105f21a22020ca6714a629b4462400386c21f7c41a8831102e02cc1e884010b76205c23483e90802124c2a581bf050a000c414855306621a8c385804704e6022417081610cae02a446481f10baa10fc1f18041096e2a342898a670d1207544628821061e06b42bd858f06e60a243fe8687139a03a440c80cd02ce206a343c6bd152a1c643e5873311ee18841d4831304fd11a636882710802124c4148553106e12bc023864b0b722aec50681ff103607c43fe832f145232021e8c02108d20f4420140b381661a1c1f4882f094e0f8c200844310511a1e0108403105e319421b83e2816702cc417855309ef136c1f484010a96011c1398089085202a405288c902fe01e42f081a70ada314c0ea84f7004e1212059c6870a96100c2b5882f0aa60cc4529804704e60b8431986750cd2231455c8c49106e1ff42cd881b103212f462f814706fa02cc1a080570d991a1e343882f14ba154a343c40318ae20ba1b0c36110591a162c78c4087fb04f4072438f809229fa1b0c83510620d841c783fd103a1f7c01083e9106214e440b82e309261a1419886870e7a195c2a9808913be00b401f83e307be15241fc847908e600ac21881ad0af6163c3c785d10ff9277e0448161080220a41f4843f07c601242a483f908f211cc01588f3035a2084236c2310f910ff640b8493083e100c3ef881d0662262c22d802d007e0f8c1f38bd0871f20c440b8493071e008440e87df07fa00ec1f4853905c61004414882f0662136c47a824502ba20840d881cb08de126c232c44307c50ff61f4853905c61a1441783310aa61cf426d88f5011220842188231036215ec2c787fd0c82174446a878f007e0f7a1c7c817083e20bc198840313161f7c40e8c6507c610ac20f840318ca0f8c1ee803f0a72124c1c7816908da18cc32686e70f7a283c41b88190166277c36186bf0e9226fc49983cf08ca11ac5c683f300ae14a408883a303950e3e63283e3007e124c09e815310a2206441b8c490c9a089c13089f710410d86418881706c20ff4010881d05c61f7c343838e8f2b06c44564687804210042ddc4471051101e27485ba871f0fa420084ef0926207441485530a7212bc13a808903fe1ff42e8863f0bda1ef43c08c81103613a40b88abb01b604e4024838f0956101a1fec7df07fa11a621d8552880b14e417184cf0c7e11a21fec3fd10520f46607843307c50d862498687080a0ff4010882f0fbe207426d88f505c614e441081b106c2154c01d82330396) (q (ReplayFast.packedGroup 6 0xa406e887103fa21bc1eb805d093607ec46d8707027a066c57a40dd87d203741dc8549085e2284055c593134a097c47980ab08e62882217c401113e01741eb853905c600bc24980b7036208cc0e58b810dce1ba40cd86c50f7e0e54073856d04d6032c368842d0b5d037629c82e3005e026424980b707d2100447a83f3085e11640d881cb0dce1b1459780e7027a051406588db09360154208802b01ba06f222cc8a5078e0f5c02e81fb1702066c38e442f844e08cc1e385490f5d0fce171802f080201ec00c809314fe104427583c7028a01743ca4029813210041f5805500520f8622181fc8053100401482e58886227a014c2e307d2100447a868100520f843ac813d028a236c23c802b037a037417243e1880208cc1b0c443114900a6200842f012600a41138759028a0b96221883e819f124c00180b7018e0fa420082e51316033c10f822305e2225c1268089071e136c47a83d70d0a2264218889304ae00dc29b857b06f619042e885ed0f7a1ecc36287cb1286188420488870c0a0654238889b0b6e15a433a8b34819f0fa4067836110e2215c1c7886e86c300d424983e90a720f8442a83b9112202240248a210d0a11e423983ab005623cc32085d1035a0d8445043e18a7200d424983e909b623d41f083ed10962114205849b036208c400c89cb0d0a19043f543e191ea14e41f48089071e1a141e284a9078e19042e881b106c308c446a40cf806a124c05b83e9083e15041b088710a0e215c10788f50e861aec044887307c21a1411889010fe604a436187bb0c82051c07385ed0ba6033a1b0c03509260d8442a884b11ea2114118875913ee04f40a986330c9a1e4435384c510b90d862a083d5006a124c05b83e9080202241b0889f11221a141d586410ba217b43de87b50d8a284c5978943072a04f437881e784da079a1b0c08908020fac1ed854107aa00d424980b707d2107c26d88f50862163c1b082270b4a169c2d48759027a1e44256881b111613141f983ef0a56149c56f8bff0dce16dc28e81970d16103422c43f3806a1d243a586c30dce234c1f9481b87aa124c05b85b9145a0d3a1b0c3d5006a124c05b840106c22cbc3ac86c30d7e1b1c4c183cb0e921efc509840d1036282457a888b0b6e065c2b48675115622cc0bf80c50f8626a2459c0a70f22131406287c300f122ae1a3823111550d862a083d5006a124c05b8401027a029c1b083ef0a4e206c44585690cea16d43c8850f0a1612b42628bff018a01e42de87c3068e054c379488b86e2200445788898462219e32089f6903715041ea803509260fbc293852b016e16e41a78bff0f76102437283cb03950d8602b83d5006a124c05b84010e8e1d243a5868d0d861eec3738197033a0d3c1b085690cea16d43c8850b098a031403c83f30f86234c11883468f870d9410086a3853e0c9c30b43f38ace250c44543cb914a08c41b7436186e227cc457434f8a8216e44f589ab07e50b962498003016e031c1f4841f08020b9410f88710a0e215c0fe803509b623d41c7818916be1d0c044827507ae21bc05384ad07c215041928b2306c221b2172c493016e031c1f4840105ca088c44b824d011209d426d88f5071e1a040c48b5f17520f5c0ff8899095a0c9412b85370996226c2e881250b720f3415d8bfe85cb02dc0638401006a0b8c29c82e5069e213c42a83ed07ae07ec2a487af0e3e089c35c434f8926100413a834f027a06240be889f07721bc41eb854909762fe404e85b910290d3e13a81ff0112124c05b8401014e2a4402484eb077212a41eb84db11ea2d7c2e88325095a2ffc190c5b911510b9629c82e3006a124c05b80c708020f541728b2f0eb21b0c3638983044e1b943a487bf07de282429585270b6e16e40e485ed032e066c3198029085a10bc2c9832110aa217438f8877069d0c862008321076620541ca8569076f27643a6806f09910c860c483b717510b961ea83eb0a720b8c01a80b7018e0fa4200813d0642213c42a8055081a102447a868111b611e4172822704d61a8c5c042e58a720b8c24980b703fe00a43f5842f0ba200ac5ff81bd0b7a16e4423885d05ca2c12190c13d07d2022413a8af9014e0c8447a83b6864307fc09e83d507d614e41718493016e100444f84ab0756102420385d110822ffc09f85b70b7a16e437883b3102a0d642b4809d0cee27644f483cb0a1e048c3068321053d0ede02b827503fe0f5417180350926100426d832516be132c256806f0f86206c37087470f6a234c5048229076d206e01a8493016e1a343b2819b076d1f0e29c82e3092602dc3f788af0ba216e45ff43b78b7222ca063c0210806031c32c8803076e21fc3e1843b10b51f0e1db887f181e10cc25a43b7806a080c63284b507aa12441ee853b07de1d243a586c30dce0edc3c7c43710b50ede63284b5006a080c5bf887b05ba250c3488c49044e09844698880818f0084063843b018e008420183b70c86319421b8504876f031c0108403076e21c4632843710dd0ede24980b7018e008420183b7131619ac38b873d112e319444c473d8a72003a38bc89118ca0f12335c02f0926251c1e88749027a05740a887bb1122223c42884c306e21e442dc8978876f031c01780b7080615ac0108437076e19ac1f383d90a922f4463283f10036225c23982e30a722cbc36186c70d6a) (ReplayFast.packedGroup 6 0xa0a096c4010c622194096898b054604b4317865710ea14e4200863109160fa40448685110a17442f687bb0dca1d2419c80110392073429581b104762c8c32d8723134a141219cc48b10ea14e444285d10bda1ed431884af07ae13bc1dd8a2f1426220c2db85bd0e4615a43eb826d03560d94100879f018a132414f89bd0c3104b62008631025a0a8e2238610850721d4245809d03fe220c442864b0b7223842e887b50bc904b643a84010c620fa40448685110a174431f812d05760b6416687d70cce0a0c21f8504850709d4044854900921e345468a910a26145c4b4817d0b6a0a0c06283bd112904b613a88750a72122c2f687bb0f6a1b9409680c1002202f43eb81c905461bbc0d8866702fa0d645dd865a825b09d431884af07ae21d429c848b09de0eec5ff8a13110616f439185690cee1f5c0d5879f01631324058409b8052000c0638401013609340968447044504b60638401049a12bc1eb821f016e122c1f480890d0a095c2e8863f076e00b40028037113215243c68a21151a144c28b847908e600ac4798431037a224c2bd812d13160bc40b0819506f6226c19c8457044e09b42d483ad0e4e1cbc4ad87cb113a18841b386050c2d115e1bd80a9014a047c090816700de186442687270c0a134c11586228673031444386cd065a0ca419c886317562272096c63f0802093425783d7016e122c13a812c876f031c1f480890d0a095c31f821f0ba2100412684af07ae02dc24584ef076e262c178843f02c2065444c80eb0ee2226c0248a210d7a1b1c54a85b70ad211cc3e587850e6623cc2188c81112615ec426812906f6089c31083a9015218141948167099218621dbc0c707d2022434282570c7e100412684af07ae02dc2458275076a22642a48049025b027455d889b025a21321dac401087e093204dc003016e100401a82e30136057c59786c30d7e1b1c37287bf076e14e422683b506c2115c1b783c50ace0f5c4d28a131119115e29c82450dee14a456f43b7888e07f21dac0b7006a057c59786c30dca0b8c29c844d06c2111c055c3e9080213ac05588a486c306c411981ca8137000c01a80b709160fa404d83b706c2215c437820f0112012451081610d0a11cc3f988f310e608c40944361876e0b8c01a80b70a720d841eb83b508ae212c0b08b2f0d7e1b1c50987bf0e3e1bdc4d2852908da211222bc54907ae14e41718035016e122c1f4808900921e3451086850a2611e4239802b11e606b422b822704da2b7c37386e10d8a284c59781611119115e29c82e3006a02dc2da80a90c6604f450d8b2f0d8e1efc2f685d113ad0ed629c83b705c600d405b83e907da0f1404481610d0a2cbc25486c70ba20ed21dbc40104be00d405b8401076e10fc1b743b78a820b8c0b08987165e149c36383b58f7e1bda04dc2e3000600d405b848b07d2100404d83b510ae07f4437808904ea01241eb84af0a922a4404e813d10da16e43b843b585c600d405b848b0a720d841eb84af0776115c1db83ed11520ed433b898e88af089c13a826b0d721c7a1dbc549076e10be04e885c876b14e4171803509160fb41e383b504ea06c40e581ff0dd212a43df83e18ba2267a1ddc48b0c96167a1dbc549013a0b8c01a80b7011201243c68a8d1522144c28b813d02fa16d45978771018a0ef41e189830b720a843ec43b5844e14e417180b7091613bc20083ed078e08a40ff8545095215b42e8863f17fe28ac2db85b909c622a40d583b686c3107c1ff875b08ad026e00184ef08020fac255809b04bf10fc0fe409b8a820d8412f809a86c30f541718035016e10041b0822704ea09ac42788450e3e033c46943618a82026e21f82e3006a02dc24583e90802213c04481ff0fda174431f85ed0f7a1b1459780e7027a05240658407107d00a600180c707d21004014886510ea18c4321853909b623d432d81b10136262c317823115be1ba43df83610c2200c422185050816126c00d8019090a1a142e788850c82235423080b486c323d432d823110ea06c429c83e901120e3c3428505110a123c01c85d10c82235204dc40110ea23d432d81b10c620f5c29c809b0c2200c42218505093607ec46d87230302066c37787b1052b02f4067ca130dc1026e340840110ea23d432d81b109b614e41f48089071e06245af8ba904ea1a14282832509960494442848f0072220c20783cd0ba218d439182bb04522352014c003019e00bc24980b7018e0fa4200802913160a541788897049a057447a805d01d6224c361823702521ad412b809b00f61a1214ac02f016e100414a836110e2227c1dc88910a720f5c02e815d048a2e04597819b0d860e5437289a515be06c44504361805e124c05b83e911ea0ac41b0886f041e21cc205815d003204a434287f286c323d415884db005e124c05b83e90a720fcc34283610362072c37386c5165e04f40ae87f1078a174424d87a311a90d8629c802f092602dc2b387ef02ba19042e88a4f165d0ac612282330acd0a5620083e1052a23d4172429586c208cc3ac815d08860dba014c003019e00bc06383e9080200a444b824d09b60f5c21788990a92102c24d81fb0f5e007400d801911b6202c24287270d0a06041da83bb077e146c28b85e1018a221c15882a104f622740cf82db0b7a0a52217c40101bb110c1264029805e124c05b840105c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22434287f90ba201841c484970c7e17b43de86c50e1e1bd40be8a9100920382030c20507d2022434287f90ba209d420082e3006a14e426d88f5071e06245d48b5f1162139419281b1093220242658635081e28f446a40158042100c0308349002a0e2421984e5181e055200acc6509ca184c171803518ca139424c820500020a243a887ad002a250c37a808d01d602b40098b671266283c62483290e9218cc1138c82802b1b0c3a48933002a15cc278864d0b8502361028c6509ca0f741718035028e054c41386f509be2e2c6248669044e09843fc8a35036222c2030c02100c20e24046815588760e12046c4030042303c4654061880600846328b7f0c261392014c06107d21004014800303ee084c3f187e70fb614e401a82e3016e0234148821d0fc226240b081551232111c59785650d8e01243df8a210dee11e429485d515be1f9411887010c0108763f18493016e084c171803503ee14e426d821d0aca05741228b2f0eb21b0c363853f0dca1efc2058361039600643008529191a16542f686410fd1087626d84010fb60f5c3f18493016e084c171803503ee0fa4044838f191a0f6c29f855b043a2cbc3ac86bf0476102420687650d1a1be40ca85b7032e267210ec493016e0b8c01a81f70a7204f40a38153104619cc06d813901361e44319862d0b321fa410c85d113ea07a42f680570df230e43dd409b83ee12b42628195100d02360018061080200a43ed87e30fce084c04d87e102aa02340bac4470ac902363f087e7016e10043ed83d703ee14e417184af0776201c249803507d202240248a2108f211cc0158c8d035a023459787710d861afc4c185b70dca284c3b781c903961be41ab8197044e15dc5948201018a132410e88950c32182c2cc408d827a0524054882304ba02342cc41558fb610fc29f409b88021f6c1eb87e3092602dc10982e3006a07dc29c83e909b6026c2b2805d088614fc205849b003600642428c8d0b9e05545978af508de1b1c4c1819b06c21efc3b786f90c0217b41ab82510b2a18cc5c785e082ab04f40a28ad9080e208a04dc4010fb60f5c3f18493016e084c171803503ee0fa41c783db0a7e156c04d8b2f0d861afc36389830e92284c3df876f0df228240d585b70b72267204dc3e909b6022421884010fb60f5c24980b705c607dc29c809b0b321fa40ba85d1104604fc3398877100e16e425c8bfe8137062420087db07ae124c05b803509c22b642568479011a208c09f8673098a103c40386f90b7201a40cd878680c300a40018021080607dc10987e30fce14e401a82e3016e124c030829108b61cf43f085650f5214fc1ee894707a21d240a381530f76208c33989eb09be2e2c62488070c66197c11385ed0fd214a451a40618fce01842b2809b024b10ec3f0409b892602dc171803503ee14e421b853f07ce102c24d801b00322b9c51385091046051459786c713061efc3b7809b0fd217442f686330c6a288c403409b893613743368b6109f2173c2608a3e80c31f9c24980b705c600d40fb853900c21f8404d853f07ce0f6402483f50a1e142428582830d7e260c3b782a311c2201c1ad8125080a1fa43308c090c2e031425b41258292055409242a3802a11ac2b94283892602dc1718035165e1c3c0a481258ce63224411409b892607dc4a383d10e9204f40a487bb1046036c0428b7907c21fa2030c1f70a721ea44a981890a7e201c20d89470b721be43a4874b03360c52014c0030052031c1f4840110f2196440183d7016e00d4030887f091a026c43d82dd02c22f9409286bf152a216c509873301121c4434287f50c8e10fc25a89a5110207ee118812d86f60eb204dc40110f221fc04d844710b50496200844710f1026e200887910fe12bc32c848d006a0fa404482750d0a1fd404d854900921e3404e8abb152202942898517101a20cc09e817d0b6a18e464080c500f20f0c3c2894b0d8e02e43ce409b90fe100443c843f0969018632c8803006a02dc063840110f20f5c10183e909b623d444081b1013621ec118812510b6057422184b50a92102c24d801b0032202c24286850862144c28d85170bc21fd42bd837b025a117403082770b5214040fd816b106601f435741fb90f2216c02e865902ba08c416e8203036200d406280770d2207ec37e8731041a0e940ee8b4e83f726fc3468111033a0ca43ce82a105560a7a030c20307ae00d416e8443096a01740ae8231036202dc5b186330cea0eb440687350e6e1cc434b876b0d36284c106819d00c21c440ee879d0d220d8c100412d90f2216c02e815d04620b7410181b1006a2f9457a86c3152a066c34b87330e2208341d683a503ba18cc19482070a020d2c27c412584620b7401a80b7080221e41eb820301120e3c25a875911a6054c3708691142614b4388409b91ea220426d8659006a02dc200887907ae0fa404d885b024a110c25a85490936236c40581810a36145c06289c6824b08cc10181b1006a02dc1eb8443096a07ec5a1871081371a044408203080202241c7818916be2ea413a84b500ae0c9429d84cb081e049438883cd033608a415d8b80805300a42458003018e0fa4200809b10ca21d4318853907ae04b40168007007200c428286110a922884044847908e61a1401588f3110a06b432d85d10c7e0a0c4c5862f0bda08c4478428384ea) (ReplayFast.packedGroup 6 0x16bc3658093044e045436387390ca20eb4017884506f220f208ac7bf032616e4155410d81c2094410e804f0a9610041f48a8d14ca1e342898517079e270c24980b7083e043401787eb10aa213c42285d1095e0dec2c48195022a089c13383ad0e3e1cdc399872f12b61e0450b87cb190217b4310883d0a460c4c04988d10ac1045642e80e10b120dec2e883e9009e28842398479151a124c05b81d5122a1a240d681b9061e1584144812901ca033441e83150c421f3c3e58a470e5e23dc1d683a904f608ac194829f0e3e08240628115023604da18ac83d0512107c2008605062608ac38f83650412186403b8121023204da189c58906f60eb42f787350d2e063c1068083062e1aac384827e82531af454a86870e321f2c399870911ee18841d487c506261822086c251043a013c2a583e9151a29944e18493016e04341138325062a1fac0948844864b124c1d58129114104362498251138602dc07586c70f7e064c2de86c3043a013c2a5840107d22a34532878d0a260f3c0df841f03aa16bc0d681b90af6072408683150fd6213c4228561081a04a41bd876b04561a1c0d086dd0e150c562498401088e1fb4452823702510aae200881510ba111c40f421d9386100410e86570772227c2218854843b005424980b701d61b1c3df840107b6152c10e83210326309c2c04251816e152c1f4840111ea129c00a8251044e0aac33a85690b5a163c18a8325064219043f584430fd90c9626d813d02ba054c27f84c50d4d0c8629b849301d605a4363852714c50c5624983c709520fb40ae81288557124c05b8401062a0874326885d0886207a128c42904a2087433a88ec843b005424980b708020c541ea821d02ba213c155885c843b14dc24980eb02d21b1c29387bf04390c5620084eb11520f5c155c4b90329094631986410c9a2e4c2b48800843b17b42f48537064103861f4840103fa215c2238871094e0236221886e80a7124c05b800507d210042a5804704e6022427b868501520294464813d00ae09e40708013011a014c4e88a8d08e6144c28b8a670d1207546468811061e06b42bd86330d060a0c3cf81210236047c30c829f0c0a09ec10e8707041e1fcc0fc88730ba60c9210ec11b023e0a7c13d8167027a124c0e482ab067208743bc87b30326119c12887210fa20c54640862106f620ea18ac8b50fde1ffc1b98314843b1c643e5821d11ee18841bd85f686730eac1c988a1072a0c961bb8315845617ba155c36f11221fc41528567107212bc1c08c8113761882141c0c5099201e41b28619040209764de829e84a3059c08d811f053e09ec10e8c8111ee212210ec7ef07ee1ffa0e4c5d50ba21ffa086c6bd0f961c641d58393114217441bb82a916421a1c06684d70ee61c32046c54b07b613ac43783c507720f5c2578657032a22a461384e3061e256c5a585448027178405b83e90802152c1f583d5006e0f6c2558af5032e1a240ea830f004e309c24286831341001601084030bb6004c32c8505000a10dc308400590ea14dc2478403008e09cc58e88130c5e00143a487bb011a0aec164875f0372199a002c875091e0f544a38005000e10cc3218c49157219d437788531106050436a408d902618cc139887513d617b444185d10ade2212009c4030bb6008405b8013011a12d443d83d509221e3c08682bb058e1d7c0dc8804821b09cc01b84030ad6152c219887f008231240cb81a70d2224e4388408d8806176c046810d02ab21bc21b8856821b176c08682e1109610dc1e2410d802a124c05b810d07da0f140ae80eb0d861b1c35a87bf11d215140e483b90cae05520e4cc550c6619d44a7410d8926251c3a487bb021a10cc3358854821b0f4409e8537092613bc428866b1475023624980b701c20234437820f07aa00dc086843310e1043613984030ad6152c0208c49032e069c36489390e0d038615d82e1059e1d7c0dc82a4811b038420188130c6609cc24980b70ad6152c08683b9078a0554005808d187a22a42588194811b204c31980470a96299c5d681a9011905560b0849301d61b1c21187850f7e24ac279410d808e124c05b83d5006e251c1e8869f027a239c4fa81d500ae065c00b40e18806204c319856b0a9623141398047092613bc02086690352069c2cd8127010e0aec054813d07a21c5c046c4e312b61512009c4030042315c58e8013096a21fc226885a8027315c009805b8b7621c2009c493002a09c405b854b0026023415d82db0d12065c0d481a7108e138c3ea83d5128e016c4f6408d98ae0f441dc806188760fb200ac02f006e0fb2009c49304e202dc2a5801302be0fb41ea89470e8e238421740138926315c05b854b077221541ea894702a21d1c378835d072a016c4b6868d0766065c0594011800600a443e838d0722093c03080150802228c1a4808d07d20b8c01a82050a72022434287f90ba219040708389092e058459289a30f761ef406586e50e921b140758013002207240d6852b00560fbc02484e481c30fa404486850ff2190410285d105c600d429c88f5071e22c427281b10462126446a4061871a093c1c880150802228c030808d870a04343a98741002a100445183e9083e0b8c01a82050a72136c47a88b1036208cc22184e507be0fcc205849b191a006c242857b1329018620088a307d20b8c01a82050a72)) (q (ReplayFast.packedGroup 6 0x29413c813d07d223242a5840100a624244ee88cd168e10040fc820f10ea07f4438886f10da1e6c16384af01dd014e0098017017e21d402982028027005c05f82730a960fa42008013090e0fe407089dd01f6141424683b881f71244244864281c3099c1854013802e02fc0238273011202a4052827900ae04f41f486851192152c2008013121227744668b4701c213ac44f881f0ef60dbc31884b105a603be2df896a81c3152c1398b47080223344ee83d701c20f142828415115212a41dc80b7058e0ddc25c84e3045e16fc238873681c30f5c13988cd080227742a5843f1122190c40a8393016e00dc25c82c712d62bd42df819716aa0eca009c0e1002e02fc0238273011202a4052827900ae04f41f486851192152c200887b09ee1fd4402887f0cb2175c1638013096a1e3454685170a26299c34481d51022220418781ad0d060a0c3cf81670e2220cc11580cd1205038600b80bf0802178c07080530c6102fe1f480890d0a011c13980a5119202a42008177017e01e411685e081c3005c0238273011202a40528279027a0fa434288c90a9610042f184f70bc202fc029862f0cce190c442843f0a0a1e3454685170a26299c34488110cb60c3c34182830f3e04840b3811f0e46214c30c822b09a6181448640bf808e09cc04480a50152152c1f4840101aa05dc03c85df169610b407740178a9610040708271013a02fc00b81fd10ae21b410183d700ba12e42dc80fb10ea02dc01784930f0e1d940cb86bf01661e6c0cf87fb0e0e057c2b68c530d0221c207dc0bf040609c42a5809d10da16e420081fd097201741eb804b02b2076c4378197035200cc24780fb0f0d005e07080bf04e2152c04e83e9080205e400b830b058602cc344821d05da064c423856107da184442d884f10ba16f425383d7097207fc42a87650fd61ed4197419384e2152c04e80bf06160b0c34482ed01660fa4200819309d618c443c881f0ef6129c2dc87dd113e175432584be86170fa4243830506a212d2182c3e90926122c32184a70a09064e1eb80bf04e2152c04e83e9058602cc344821d0576064c32c84b5101a1e7401784a7097216fc43f815f0ee1064e138854b013a02fc1618689057602cc10e83d707d20c1425c85b90eca1ed40c986330c6a16d4289804f03fe12a2182c2710a961a2417680b3013a0fa444188a90fb2203c25385bd0baa07fc40a88010c7e12fa161c54b07d2146c0d381a90a2a16d4319804f0a0a12d4454854509c60d1416d8556809f013c3c641939472064a00bc17901c202fc138854b013a10041ea82670586184442d884f10ba02dc01b84b90b721d943ae87470f6a103450480170f110b0e05f826708020fac1ed83d504e2152c04e8033088618c443c881f016e14dc2dc82c301661a242e6877b05760bb428e87dd0ada175438285eb12da1ed2161c0b700660f5420081a703521c143bd896d05b61d1c3da8a0884cf123c2488658802f065c0d48017043b02dc06087d682f3038405f82710a96027406a804b060a05640ed80f5179e06a428a8a370b6a121c319821d04ce110c25a8545082a22a40bc84e284cf216c38f856110ba05e4423421d880221e438287dd103e1dec0bcc2c312ad03ee05680bd018203ec0bc86f281c303840ac854b0802099c252830b0f0604cc10e426781c2099c02580d50a960fa426d849f090a0a342f081b905e62e9c0eb80f702f62e8a146c49f09b61004334858f143213e4365896084cf03840ac831283a71004096c44d113d045622383b881c31004070810d022a141430884430c6104560868401022a07f40468856822b0434200812d022a0aec2a582d3058e099c0e9828b093a19ec63f8b3f0b921f4a145c443087e21520e9c401021a0f6c2a587dd03a61dea133c401021a0f6c2a5841509c6074e0dc85dd0352172445d81d30b5617ea096c10d080204b408ac84b022a0dba0e7c49d09b619ec280412d821a005420083db0a960c4c24e88f50cf6230c59f826708be12441f683c7095210540da85d7025a18ec45481f500c6073c466412d880213ac02e83c709b6127433d8501027a13e446180b707b604b44828735019a1dac208819702d607d426542678626127426d867b09f212b4280813d0a962cfc4618015016e100407586bd0e32099c1f6884f108a1fac2b083d512d610341bd81b50bae0a9c2db8af502160a34180884684cf02dc0758a950e661af438c85e3083e100418a826712d6110c3ee87ed0d3222941bb81b50bae0a9c31d876d046e0e9414585c084cf02dc20083db09d612a41eb805d0c76099a18ac401025a110c3ee87ed114a0ddc11b83ac825b0f1c254823702590c4e200821d843a0fb415ec855055710fc427421d843a0942133c8a9131a2bd2128c401113e110c1dc421d88021134094c44709d504361f482bc81c3038430884010c620fa40868643094e110c282410d8802111c31840e18802038443c885b021a111c43f410d880221e41f484a7088612d2070c40101c20aec16782db05c20a941a3884b06de06e40d48397022903861f4840101c2212c1b7810d1122129c08ac44307890436200844706dd0386070854b07d2094410e804f0f1a144c08686330cae19042d6858f075504360708251043a013c2a583e9151a2994510847708e61e3428989c3092602dc086858f0d0a) (ReplayFast.packedGroup 6 0x1f444c824d05e22194250818b144200bc0ae88c30a36145c289801b04ae02e4223889711ea136c33d81cf02162d8c3dc85211126121427c82bb04ee15ec112830d06f6173c0f581b505120454094816b0322033442640b9844e08dc2d78593112501f604880b50b3a005c20f80ab00fa0ffc3ad845280fb004c2ce8017002202d404880ab023e151c05c80cf022e00c41f4840107ae017408188f509b619ec0e788c309f2044c0c58a7f0a36145c289801b021617e45b187b90a420aec2e782770af60c340f58289022a0d8c0b583d302420474103829f03ba09ec099813b0362058c1bd820d0e061bfc35b8a47172a0a9c03e884882c71ffc4218375025203340c8413b915e1fbc2fb863b03660ddc2f741338ace1fc4152883903620e0409680cd0d7a0642089c0b70a8e10041ed83c5078e0b740d880d7032e066c0ce854509c615b415c410380ba004c2ce8017002202d404880ab023e151c05c80cf022e02dc01883e911220ee416e818b1442230c28d85170a26006400d83ab020618cc3378815022622844d2839503360cfc2b18628822718cc02e83d700620fa40d8837b0b12035c1d6819b033a1cd439b839507661ad434b869b172a08345ec807d03ba1bc4420836309d2265c10041038b3a004446183ab11220b742a384010b6a16b430185f90af610b42c985cf0bba228413b8393061a06c41bd81eb051204a40c880cd1082040c0c68363025a1cbc1d6863b102a088430b812102260474306820702760c7c14f412d86c61bec38c820d054e077413d820702360a7a081c139026e0e7c1918103063a01dc10341298d861af454a86970e321ccc10682a7074a0c440f086ed04fd047e250849d0771045e2ce80110a8e0fa4200862f0c86141424e88f509b6318433d81cf1186196c28d85170a2613e42da86030bf222140d8837b04ee0aec2e785dd0cce0c3408a8363023a131414f888304f618ec2f74115899601dc06283650d46081a06bc68b0dce070a067c13d039e22440ae86428157004c2ce80110a8e02e401884010156111c31884eb06de02dc24684a105ba230c07587ed152a191c39983ad0dd60dec41f88a509d223ca05cc2b1048a08f42c988eb111902ae0af81630c5d024605a80130b3a005c0088547080219f4031821d0122088c42783ed0c22211c01a83d703160b5c0ce89ff0a2621145c381b1044e09ac0e180cf0e3d0246009859d0022018c10e867d0802274c2a380910c86227c44b83b300760f5c02e82d7033a27fc34588a10dce06c411981c28123004c2008091088e0932048c0130b3a004406b8063080200c4223863101561dec24681b104660b5c0ce8091017103b610e850509c6037616b819d15e9035e33e8547027a057c0a6850510a612840c580db09d2024c09c85170a26180c1d88b86816b004c2ce801700220fac05a80d70446212c30882dd0626127447a84db0cf621142808231027a1d6206bc0b5002e004c20080dd0802110c318836f05ba05741228758816b004c2ce8017002210044e982bd00261674008840113a61134172406385fa259200bc01307d2100406a8159002e121c230806309d60fb444c805d0062035c1e28129077223d405a84b50a8e03b205ac8f5078e06c426d83e90a720b7c1b086e90f7e02d43198641022a140206bc15901ad018e00b846308be121c200815907b6004c2478489022e047c111884f1096216c42a80390a76151c47a89b3026621140bd81f500c608c435381970576019c5c0411f8802004c08f80dd0a8e00cc200815907b614ec221889f06de26cc099824502f607d403186a9032e0aec02c8b80823f10042218878822f005c244848f090e004c200836d10fe227c44b88550a8e0c2408b805d0a762a0c0ec896507262054113826b076606cc1ca819d057e158c1a281c4802f056406a801307d2100400b84a50a8e047c1f68129077223d4076c67b136604cc29081bd0ad2018c2d680ed09e904a62008128823f005c2a384a5080205641ed801307aa047c0968223109e212c01c853b02ce215447a89b3026621140bd81f500c608c435381970576019c49b416788020aaa096c013080203742268033023e0f5400b8547094a10040ac83db0a76110c44f836f136604cc122817b03ea018c35481970576016449b411f87aa005c2a384a502b20354009840106120db433e8c1903b2180c51b826b0b6e00b408f8223109e2154423871f095e03040ce80690f0d047e226825081c3100425784b1103d005e0ac80d500260fa4200801709d612d41f6889900ba14e401880e1078a0b7c1228447077223d426d849f078e12140d885cf11aa18cc32088b7022b12a409e868500f622b2070c159002e0fb406bc40109d60db408a401780260fa420083d5002e093442788790a7200c4070836f05be09140e988f5114a0d844fb86e70dbe19043a586fb0fda0fbc06b86850a4a1f7403d88d681c310041b6812c802f005c1b6828a80a713a45b7401787aa004c1f480530a5e10fc00b84430446216c42a82df007223d4422823113ee234c32086e70dbe1fac3a586fb0d0a035c1f7807b0ac2149446b4053802610fc00b84430446216c42a82df007223d4146884511121faa00bc4431095004e1f4854b002e02fc0098053090e0fe443a849110dd014e0098017017e011c13980890152))) (q (q (ReplayFast.packedGroup 6 0x2424046403b80fa0fa400b890900260f8c45e806a802f004c200882900fa004c2a98017021a119200bc013106201f42008553088e20bc24e88c30ffa23d4410858901220cc41bd82370cf6136c27c81cf050a1b6c2a383e9103a06c400b80dd102e00ec22183e318c229fc28d85170a26006c63f85f916b214842e7827703e20c340f58115051204b40d186df0385024603e80130802274c223882e80fb004c200882900261674001807d017e033c4178159011b10fc1f1407d8026100441480130b3a000c0ac84650aa501ae21f882e802f004c0ac84648027004c00b806b011a21bc03e821e811b0fa42ce81591212004203ec07d00d6005c00984010b3a07f443880cf002221d44e989dd0cf6073c248820f04da1e6409e80dd0e0e1b24034891a80fb01ac200825e80d7005c00983e908021674046801112120f6c035889910ca0f5405b803700fa225c26d89d313ba127433d81cf05e209b427c8799027a1c9c256888709960cf40fa8197127d01f6009801707d216740468011121201ac1da889880d7005c1f480130b3a023400889090802024428284eb006a0f5c03e83b911ea274c4ee867b044e09b43cc81130a8a01ac20b407d802e0fa4009859d011a00444848401012213ac1eb8505006a02dc1ed8547091a027405383c505ba03ac35f8a130a8a10342b6807d01d9029e048809d002e0fa4009859d011a00444848505091a100427583d7006a2484031856d01da01a42a2409d802e0fa4009859d011a00444848505016e022434284a90a8e04f40b08149078a104413a89210a22018c06d84e9071604dc0298139013a15b415d84e3114e03f420a836b1152151413e8607051d0246009859d011a00442008091014e227c31888f513a6073c1e5836f027a03743ac40a78122004c2ce808d0022151c00b8401014e02e406e80e10eb2089c11d823113ba0e542fa88a081c30234009859d0022024405380b901ba00e429d83d5002e100432188f513ba19ec32d822704da1e640d88adf0e460a5437740dd85760b74168864313c61f5a05cc0b90122004c2ce808d0022151c00b84010c5e224426d89dd093a19ec11384f90f32242c3ac40b98122004c2ce808d0022151c00b88bd0b06248428886430b2615b415d88a1072a08a43ac40a7812200e429d83d5002616740468011002e022409e81cf0c8602dc053889105ba051c0a988410de213a447988a1036208c456f86e11426079c1ca40a7811a0244009859d0022073c32180b701f600e41ea8547002e022413a8063013a029c1d9881500ae067425c876b0ead0246009859d011a00442a38017080210fc318809101720dbc16e8759079608ec2c985df0e0902e6200808d0c621224009859d0022151c00b82750a22018c04e82bb0ef60384077881e8123107c21f874f0d5a10040468631007214ec009859d0022005c0448099027a05840a4836f107e020c490851101b613a4596838b027215b415d88a510d20dac38281b111f5023600b801308020564067808d1132093421f8896811b004c00b80cf0122056404483e90d0a023425484b5077214e42e880b8819f022406a83e9008a00ac47a80b5037902e600b808911fa05641e283e90d0a12a40098091096a190416f840109d60354022802b035a12bc24586f70f761ef4372878115be089c11880a9078e04f448e88f2811b004c00b8091008a02242008039011a033c05c889f030a02a2048c08901aa0fa4022802b080212942a3809102ee034c0de859318be177c03c40d3894a0bdc2ee89fd01a5033e04680390a760f5400b808901aa0fa4022802b035a23f43428013080202e405280a900ae04f40bb818502da1bc403c889110fe0eac42084bb017a15b424782df0c8217441be8a2f0d9a23542de8329065a08c41d98861114206ac53540b9811203541f48045005623f4342822704c206f405a889110fe0eac450848f05be219a05ac04501aa127c1578a60811b00e429d83d5002e022406a83e9008a00ac47e868500261004244843f06de1fb4323808d10f21294048813d02ee05b4354883f0966134c1be84f30efe1de43a487cb07de1494055c5270c4d024602280a915ba09840de408d802e022447e8401087e0dbc1f486850fda191c24480390a760f5406a8045005606b416f85d1164a23543dd87b307961d243e58bbf11e60fbc3ee84cd0a4a0ddc313407d8b92237200bc08d002e004c1f484010b3a087c10781fd0ec2215c018824507ae01743cb807d002221d42f18547016e0b740488871093a23d426d867b039e230c43984f90fe60dec221886f0a86062c5108b810a36145c289801b033606742fc87b90a421c1c3cd85cf0af607e408a81af025a1b7c0e54091888602aa03ec01700fa215a046c017002610042ce821f03fa215c01883d700ba01f4008887513a6018c05b88710f3612340af80dc80fb10040fe81590119005e00983e90802167400b8011016a024403e822310960fb4308803505ba12840c58a211186146c28b851300361fac05c885511ea136c33d81cf02162d8c3dc8521108a121427c813d044e09dc2bd8561061a06c41bd85cf03d60a2408a812902d60644066883c817302dc16e8401109e0f5c01a8161091a191c07586bf152a284c399871f134a07ec422407d812202d4009859d002e00442a383e90802) (ReplayFast.packedGroup 6 0x3fc0228c0f01da00ec25a83b90a720b7c0c28931093e21442548baf01c222a201dc06b00260084201801d003e031c01280ff008a0f5401c853b00b2061443f803b0de20b7c5788c5f017a040e1ca805717ed016601c801300420f74201801d003e031c01280ff008a03541d080e9007624c424f8a6110a22ebc15d8059106622043fa81b10102234c539818e81ff011411d8231012206144508af1072901ae00980c7003e05dc03540ed804a004c00f80c7008a100c607801d027a01ac07683b9082e127c0a08baf082103b6009801f0806031c022813d01d2008400e809100d6009406a83a107ba00ec498849f14c221445d782bb00b21a440a0883281d3021c13080a88123089c11d823113ea02a403980870e3901ae009801f018e01142018c0f003a00840388c3b17c6317c051822700f601ac25a8411078e14e416f858b03620de45748ade80d7007c0098403018e30ec1368227008a01c462f802501aa00741d0802107ba00e401d8931093e298442880f3057602b406180590e2220343ce85bf0331016629d8039091e240444587bb069d00ee01c887f1142123c16f88d313ca251a012c013003e100c60780210b76004c201801f181e00742b5802100b200ec21984b5082e195c245853905be2874012877d0dd2285c37b89eb0a5217444548adf0952089c118865d0b6216441e3403b8026007c06380450806303c00e802100e230ec01d8c5f04da10cc25a83c70a8a066c48740598026007c2018c0f003a00840ad814f007610cc20b403b8026007c06380450806303c00e807118762f8c62f82271066104441d865709160b7c01c89f6803f004c2018021007602740748013080600ec04e8091003a0084035805502aa004c201809d0ad6007c1f6861110aa0b7424e867b16b2089c3ac813d02a62b1c353401f8026100c04e85470ad60084122803101da03fc07e849d0cf62d642d684370a0a105c05b82dd00b2251449d86b10a8a26fc12a8bd9003e166a07fc15702ba1bba076c2450026100c04e85470ad603b407e849d0cf62d6426185ad09f2137423d847f0b36086c10b802a81fb0ee44b9864281db004c201813d02ba2574321406b8026100c01d809d0042055401d84a50026100c04e8547012200742b5802101da0fb442a806b07ba14ec4be867b16b21a9c15685ad044e15842bd81b3058a2b240e585cf0dc22da42fc8a01060616dc4ba884681db12940098403013a151c0108245006203741dc897d00c2105c02c8945017a1ac435989bf13822f6407688a909c60c0c4bd40fb894a004c2018ba50fee0eca076c031048a249201dc0130042031c0ac81550026031c0ac8021007603a61118437113100ee00980c702b2024400e84030ad6008401d83ed096a0ee412280310a720b7c030895f0a8a03a420b8059128a02f435889bf14022f644bb88a909c6130433a85cb129103a624f801302b2100c0bd84c310a228642cb88a90952038620885b90da501860ab814b082e2fb4208403b8026031c048801d080600841ea806b0a76037442d8855091e0b7c499849f0e8a1d243e587bb13d6217426086750b2e13e441e84cd09ba24443f5402380c2008200ec013080615ac00e802301d20bc4448871700720f54070867b16b2283c136803b111e223437380bd0336019434540e18026100c010802301d21c5c1ea820f05e214ec01c8891003a031c43d8185093e123c07089f1126503a6011801308060074607802117be25fc5bf86f1018e21fc43883b9112e02f40c18045091e14dc1ee83d5007213b45ee83ef072a015c07440238026100c00e8c0f0042008c21983c48077004c1078403181e0f1429d8039044e0984136856700762232036c0f301f20c0c06440238026100c607802112fe09d40638c3501aa30840c1804500f6008c04284ed17ba015c03e812b096a226443783c70822151425980bd091614e42c581b109a2050c0cd822900da2b7c0e382bb059a0b6400580f9082a138c23b82b505661f1c15b827b114e22a41b5833503be03fc18c85b90eaa1c92036c6e70dbe1a6c3c086fb022213cc0368210803b004c201856b01220074111884b10ae21545a68c650d021a9c1f680ed00c612746318b590826211c5c88561044e184441e82bf01df04fc3ac40ed802600842018c6507da01ac1ea8b4d0d4e02f442b80c710b6127c0c3848f1266214456b874710ba12b4367401d8122004c2018021003a10dc38b40e18026083c201885114320dc44f787f0803b004c201856b0042007404e806301c203741dc889910de0424271850518c62d64018815100b2067416b8415044e27e40d9810e81c3004c201809d082603741dc401d8026100c01080c701aa056406e84b507722264437853916fa1a0424f818714ee21442548b91099a11f445485870ba2104431a842101c2105439682ef0376007455a83c7056606c445386070c3d03860d983830ed22c5a06ec013017310dc01040918026100c0108091013a0182053c43b004102762a38a048123004c01080c702b20186030807d80260be2035c0330072088a01dc1b10336071a00bc6b50525004e0098401105201f41f480171212004c418840107c600ec198806b105e23d44d789dd0cf6073c4108817044e09cc3cc813d0922207440c80dd007e02364778be080d7004c00b83e900fa)) (q (ReplayFast.packedGroup 6 0x213a002c5951919000e002859d002e000c0068013080602741f14017801a00140ac83e2801b00140098403106215ac03e882f001a19ec5ac8227002e0cc406e8553118229045a28a0f04c2207440b813d1032208401f82dd0922023200bc01308060084002800d12fe10aa006c013000a01f4417883108061674001883501aa123c29b80dd0aa601145bf818512622984198805b01d221443fe82bb0e36208441b864106f608ac2dc832a800b004c01084030ad600742a585db001a2c744098273118a011c3198017003e001446088cd0cc6166c57f8a6701d2049c02b8071032e04f415d8023078a141420b8545077222a4254848d067a133c057402387aa10cc32180b7006e124457a401f8026100c00e800d002e204c319804704e62c742ed854b004203545ed801f0046151425a83c5082e02f419e8065004a0ee446c80c90581009624584b302b6278450e4023802600742a5800d04e6035400f840317b6005c4098633008e2c7403e802f05760bfc064802305820e5443f83b3091e256c4384023803a004c2a5800d08062c7413988130c66005c06a801f00fa00bc17f82bb17b600944478023111a0d1c24783430aad00be06a801f01ea011c5308689112221c41c9839510fe06a424782c912b60eca00fcb4700a1005e03986e2801b004c201801d0bb615ac010801f00760034002805907da0ee428289270aaa2d6405b802f02ba0aec18082f50a8a089c47484e3082a0cdc00b4059803a004c00680050076007c20185db0a9615ac1ea80dd0c22215405b80150922249c2aa849d0cf62d6415d83010e3e16b412d8847033e166c49c84dd0d4e130c27c400d8076007c0098403003a176c03683ed0772003452284b4801b004c0108403003a176c02580590a8a0904030807f05760bcc17f841509c603042de819f066e003414b86330e262e7c3998917078d01fe0098021080600742ed804b00b21514120849f10de03542a5812701f203dc1e3817b02de01fc2c584170192104419e81a906f2075c0d681b90422105434b82c90e6a24ba036c01f003a004c20180dd10aa01b4522885a80db004c06e8403003a012c00f885500b21c7c42b803b091e14dc03682bb05e60bfc2b088470baa03042de819f066e2c0c2f5406d891e004c06e8403003a012c00f885500b21c7c24f83d501aa00ec2b580f901ee04f40bd80ad0d4e032403286d510ba130433a85cb09f2185430d84dd06a6183202cc54b0ad615e201dc01f0026008401d84370026100c00e85db0e2e315c1dc403b803e007400984031096315c42a4025803a004c201820f18ae21c2011c01d0026100c43d8c5710fd007e00e80130806176c011401d8026100c2b5801f181e00942a3801d113200ec44b849d0cf62d645a28a410b5a098409e88650b3612442ec84dd0bfa17e427c82bb0b6e260201dc0130806007c60780210076007601280130806007c607801d0ad60164036886f10ea0b7424880c710e22d645a2817f04da04f4364893d0e0d031e0098403003e303c01085bb00db016401280130806007c607801d0ad601b406383b90a0a2d645a2817f016e00d416e822704c209b409e8417078e151403281b1033624f422f80d6818f01b402c80250a8e004c201801f181e00742b5802107aa0f7401c853b018e034c09e80fd093a19ec5ac817f0b5a0984136859b0bb213742fe85f909f20aec2e484ad0eb21f5c37787230182067438a40d3818e00e41ea8059004a004c201801f003a15ac5a2805b0c860e5416e849103361a3a063c03907aa016401280130806007c00e856b044e08ec5ac83950c86016c05b82dd092204f45938be480db016401280130806007c607801d00fa141405b803505ba12340b08be50d861b1c372878500da089c130826d078e15140d8819b038501b62a38013080615ac01088cd0b6a22a431984b11391016e1368be880b300940098403003e303c2b580211482016c00984030ad6007c0128a41181e01641dc80130042100c00e801f00b203fc012854701a615ac01c853b00da04f40c2816d072621040d982c506ea2b7c36f86e50df61cd41d684250c6602042da8261114101b600980210806007400f805901fe00942a380d3008a129406a856b168a01b407d80e9072601c40ce82d1114206cc5f181c30b16210436f86fb0101016600980250a8e007c06980450806303c00e802100fa10540d982c500b204f40b681770822105c1ba80bd018e038439a87370dca1a5c34d8adf0a3e02041e3826118be233402b8bd91151020604088d681c3004c201856b075a0e94319833d0b6a09b42a240c7847608c4048c54515e20f1a02cc0130042151c0698403181e105416281b3008a129406a806d0fee024407480711876138c1e38be3014609b42c58373082201ec2a28211029e0cdc34b8b96804b004c201801f181e007401080c701aa0114012821f10062264247853700b2225c0c28931093e298442880e904ae2ebc15d889b112619042e8837b109a27ac26a87b300d71f2c5904059802600842018c0f007710cc44c40258026007c063804501aa100c607801d0042009407f803b040621bc438848f0a820b7c1ea81851262127c42880e90fe62ebc079886d10e619041bd8859015a16e44f5858d09aa28bc1d387b30c1e189201dc0130806007400f80c7004a) (ReplayFast.packedGroup 6 0x100407cc43d004103762008435004102ae06e80aa81c310f41f640dd9846305c200802101ba038407bc43507d903862008021182e308c21e80dd8006159421b853e8157100401080030fc2024e611804d886a0ee201ec017012600f41b780030522224420183e9088203f41e2403d88060fa401e80ab009a297425380e101b903b622784ea81c3100c52e83e90163129c06c404d807a02ac298804d0806227c32183d7016e124c0588089008e09bc50683930baa0b3c57e80a502fa05c437880c500f2210425d80cd17fe0c6c2db81a5076502c601e889f012e02aa026c075009a060c44f80030fc2025e2248854809b000c03a87e101f602c201ec04d002214c407683d7007a025c0c0818900ee0314070840b005a112411186110d4e0b8c05b84930976019c57a8bf901f202340cb819b0b6e2174423871f12960efc3a640ed8a62100c1f4824d113e18c417184db016e00d424980eb0d861b1c37287bf14620e6440f87ed0cf203b4427838f09d61d642d0832081db00d4201836111be22941cd87dc812f0134008853108060fa41eb803d09b6025c044838f191a03dc44c850505c602dc01a849301d61afc363898314261efc271854514620e640d58269081e22a425480c50cf215dc2e585950f85025e201804d002200f426d83d70a62038424d84fb0a0212b433c8097016e124c224822310ba0b8c07c40e1809a0364008403d87ae14c444b80d30c8602dc01a849312a21afc363898314261efc1d98395073228c40d583570756205433085cb0aee186c30b84c90c162254091803d0e990136001804d0306061c42a87e1017b112444f404d880603b407080bd0a62013406e80e101b102f620180ed01c2000c3ed80c7017903b600187e1113e14c402680ac8127100c00b809311220dbc001829107d203b407ec38f0892212a076c09306de000c14884410789024e09e840307d2005c04980ab01da129c44f84490c56215207dc0d509460d52076c13d080618ac05580d901bb13ac227884e81b3110406e40b180ea227c056c441077102ae20183e900061f843ed8a5d094e02f2049c13d08060fa400b80ab018e14c4026809301120e3c024889f112e190c06980a901460f5c05b8035044e09a40814093827a031c298804d0806024c26d849b0162140427d8679095a0364056884f0c62051441f40d9844621940a2884c815b0f5c04b80b709260b8c07c885d028a209204bc4490c21024e09e840310aa227c44b864301a600c40a2884101b613a4049809716f222841d5863d0d29013620183e901aa2ff4251804d0f560ccc17d8a7f015a030c15d8855113e225c1d983d700ba00c4124819d1701031e00187e100520306026840a8157100c00b80c10112031c29880ab113213ac1dc83d709b603846468505016e124c17180d9115212e407c40d989b604f4001867910ee140420b8479027e036420840ab802e100c06080c70a62022404c841f07aa123c07680f501ee1d3c126889f0c621b6426d80b705c632342bd80fb103e192451880f90f761ef43d984ad097a1d2436287cb09c205941f780e70fda04bc09880aa81f7100c26d813d000619e443b85010d5211e409f883f01b3036404b859881f316e43248a2e81ef110406340f5807200dc43240ed88060384220889e81c30fa404480d5008a00ac05a8a430379031e04480030fc200a426d88cf008a19b46468a430b31030606080c709d6037622483ec81a7225c1718642818f03040638441109d031e22780c180061f6c05ec565007f110c29f4017802e000c0fb803f00c310e4010403f800600fc0fb4033886a12d200bc0170066100c0108b1b0872018203ec4350789014e1f383e4806700cc029406d800611143f1405380061f8c200844510f100ce200801700a601b405e807d0ca614c424583e9080201fc0448047119203040b8844500650306315807e806718c43ee883f016e294200ac0150c2200cc28240bd80da005c029840100fa04f4315813d07d2000c05e80db09d2024c5bc80970b3210c205ec0bd0c22052441e40bd829a057c42940b187d2036c04985fe80db005c029848b07d2100400182910fb61f9c1eb84af00da02c42b28089008e09bc46487e5087e2bf4052853f02fa05c447180c500f2208c28b81a5019a0c6c3b740b180061004057c4470fb502362de82db0ee101b600187e7027a057c315856480a71004029807d009601b403fc401001b1144006407d888a0dba029c04b00060a44029806d8112060c57e40538802000c0ba87da802f005c02984390021019606d83e70092106c5108473010a028c038810480c3000c011405988761592029c0170872107c201800300a3308c011c4330a7d005e0108401002e0044011803a807f100401dc44503f9008e00b80110042100400f8023002e0044010840109de00ec1b788790c62122c32980b7006a0b8c01783210d7e1b1c4c182a309e213ac22888e10f7e1dec0cd884f103e0e6438280490fda15dc5948661016100be05b82e317c9008e00b8021004600ec09e83e908020dbc275863102be0524427883f0112012406d84e9005d00ee00b8445002100be0298b2d120d009601880350c21008e00b844b0021007e222824c802f008400b83e90ae21004001853f003b111427540178042004e2008003089610fc3ed400d888a)))) (q (q (q (ReplayFast.packedGroup 6 0xc01e802d00161a643ed889f109e1cfc35286550a62122c04488c90fba004c27583df008615445108a8d08e6299c64688a50af62892009c00308961f6a005c03d005a0074002840307d2005c009800b0caa14c400f830500fe111442a864301160ee2005c0170806001400e803d0026001c005802d07d2107c1d080030fc2159429f8989091612bc044855117fa288446483f5151a1f9c23c84730fca145c2898a6705c205840158c8d0baa18040ca81ad0af616641b988070c3a01bc50183ad019a1cd439b86970f020844279808309b21ab43bb406f8006299c300840307d2022446480170742089c1158689014a1be4187806f06ca132406282010c320c9c14f40138882000c00987e0807b0074002840307d2005c001803d0fb6227c42785310916011c04488c90fba0b242ea8b250f7a1b1400984eb17fa2884318847308ee02dc0b08650807b0074002840307d2005c01e86550a62110403f801f060a111442a86430772011c045c08914420b84464847908e624b41c9802b191a17540d6857b0d41007e00f8445077101fe1218239088a21541ca88a10772154460e407d8472040201fc0cb11f100f61eb81bf08060fa420f83a100061f842b28989091612bc023808911921f9416485d5002614fc2a88bfd14421f9c546847908e611dc05b8161011a299c0158c8d0ca218040d685990d861af43638a95081a0dcc30e876b0e321e1439983a9055213cc1d681ef019a136439d81a0803b001420183e9003a129c001803d01da1f6a01ec44907d2129c001803e803b00742248451113d007e1f4804b1781007600180af0fc1001620183e9003a00f403e8005049a088c1c784411131001603e8403003a136c1f48005005a00d401c8a7f017a0fb406a849f011202d4467801f0909001601e8017048e0b7c03e8655003a100c1f4807f0926022c002884f071e13aa002c4db07d21a542be808f071e102c42287eb00320012047c4db07d20fb41e384a90b2a023a045c493048e0b7c29886550806136c3ac89f7088204f40a3884f114a20fc04480db073a022c0e48a070fb901fe00b82df00fa00f432a801d08060fa403f80bd018202e434a84ea817b14141c786108173136c1f480d5093e030424283ed078e02d44678495011d01fe01e8017048e0b7c03e86550806007426d83e9091e27dc2208631109e229406a849f016a233c0478495090901f603e824d089200f203ec017007a092c298865505be00c403e80b70926057407589fb0d8e14a4531407d807a00742248631018203b201ec403003a136c27783e9000600a43ed80c701aa127c29f84850886159404480b5119e007e24a8c8c803b100c1f48017007a195400e849305c2007c44f8897048e00d42be86950756228427380950b2a10c200fc0b700fa00d400f407d82c20b8424985310caa03ac22286c7049a1efc1238aa10f91007601e840300fa007444f864310aa2ff4056401d8172100c225807f17fa007203ec03d00fa02f205cc4450c6101f6228803d8806000c3f080290fb6111c2b28bfd002614fa019c44910ad005e0198017000607dc438803d10ae01f420087a9004202ae21a886e80fb00cc00b8871007a215c00181f7080607f41f4838f088221ba01ec003006607dc3b1803d087a1a6201ec003089207da019c017007a21fc00187e300fa100401080ab10b61ea401940ab80061f8c07d807d90f2100c1f480030fc6014c032c85b071e110425a405390f2000c22487e2807b005c01e80531122000c14884010042019442587a900f9019600180fb0521014e200806500a602ac5a480d3017203dc29880fd016e03e408183ed008e09bc4a98ab9141a22a420884150c922942081c40100422d2421a80f681f3014c0558401169203e407b40fd88022d2407b80fd004103de01080030fce14fc1e882bb059e0b6c3f2876f037206a421b81d10ac9034e24784930a0902e60328053015602e45a480d301ee040c1f6804704de312455c8417027e1042081c0dd017103de2008021169203f2069c4010042014c055843d0173000c3f380b90aca011c1378c49157219cc09f882281732d24001853f080202e2055c0ab16360ee2055c4010042000c21a87e080a71004010800300ea014c02687e080cb100401080650156004406980f7091e124c28283e7071e10f430840f78802008407b83e7071e041424d8ae70a12102c01683e7071e14c407d861105c600bc36389830f7e211c1cc8a310fd621743368a2281ef100401080f70312040a084c035113103de07b8105887a088a07bc43d0c220fb417183d081a714c4055889701a6190c4a8803509261b0c36389830dca1efc1d9839914620eac40a85750cc2172c1ad8c090c2e03143058895032e06ac4c881cc80cb02ac008806501f603dc24784930a0a18441f3838e81ef03ec20080210afe04f407b83e7071e126c205861104462dec0168019003602dc17187eb144e174431e8399107a1ef43d984d50d8a1f2c313812f01cd03de07d8401004204f407b810392a6106c08184351131040e2bf853101fa0b8c21a88a90a8a1924518855f047e2eca07ec4350a09019629880ab027a000c44b80d30c8600d424980dd07720f9c1ec80fb10aa01240328aab10820fd4450813f0a1208d40d886f1039601c4374841d0f7e131c518881481f7) (ReplayFast.packedGroup 6 0xa64143850903020f2418f88ff0a0500a60028413001d007e0ce82bf01ad00760018403000a003c45e85650cfe136c24e87db07d2089c00b8213047a1be4221850101e214fc0c0857706be15341f880770a36082200bc54f060e180c28c8688801f000c3ed840307d21f840028003087e111c29f89090ac9002e00b840307d220a4005844107c6111400e4005800a003c00bc017105e20ac0058435087a0f8c3d48552802f20ac21c800a801f001420183e91052002c00783e3002e0076417838f0892154a00bc829088a002a007c00510521104005c0030fbd001600280070406005c00584010042003c10f801d10e22d24055400f88020084003853d003a21c421a886f18461ea443a8857016e124c007401d8026001a005c40307d200140fe8007001621c400e886f071e00ca00ec005000e11040fe400b800a00ec003c00303ed0016003800b10fe000c3f180050802008400e84b50f5210f442d401d800e000c3f180dd0009002e00180070fc6004c0024007800a10040108017000e002c5a4801d0caa14c42bf801f01a600a4282843d07da011c016802f142e1ccc210803d082a28941e3808704b202a455c813d15a2104201ec01d0a622d2401484010042007c282865501a60b8421e83ed008e00b401787bb0f4e26c42ae8a170e6606e401e82650a8a256c2af84e3115206a417384c103ae143420e8071075e105a01ec1b9008e2d246248ab91796105c20882e715f6138a017c04705c214c45a480430ece0e6451884150b7a12a445481b901be138c26e84c10cbe0b9c27f84f9179611d404f88b8805b090c11c80908053100401084350039007e2008021003a15fc29886551692035424f804b003e1184247843d07da0b040c288d9174e032420a8c4900e22b94113825901461eec1e3807b1335007e02580d5003a19545a48401004210f421a83ed0582236453080c909c60aec624895b04ca151200ecb4908020084001853f003a1f9c17083d102ba051c0a98565104619cc0238071154d00765a480030a7e123c200802101aa012c21b856505822364530876f01920aec5078c490c6609944ad86f88017001c00284010042005c005801d091e124c00f80d307ce10f405e401f803a123c23084870a621954200802101aa030444c82df048e10f41f6804505820614530801f0012250420a82e90192130c03884fb0146133426e807b010e12a41e385d106f606c4614818e803f03044638029082a1ba417487bf0192179c26185d109f61374254401d8a62100401083a1003a262c21e801f086a00f41f3840b0f5202f401680190036088c01f87bb0f7a1b9436281cb0eea00bc0d88561027a051c4228585107900fe02183990ac22dd43f5403d8802008432a8531003a10f400f84350742262c282889907da00d401e87bb0f7a1b9436281cd0396250c0cd81b1082e15141e38253189100f601a8401004214c421a8399146217b425488a90a521374260865f0176286a00fc3a1131614c432a84010042089c12382430472088c432872711261ea46248af11132221c01683dd02a605a200ec5310802008406a849f018210f400e843511320fb416f804505820614530801f0f761b9456f81b3036210541e382e9010e2a8c0644029839a072c0ce81b3134e138a00fc531073228c425488a90cbe2b4a00ec247048608e4111872711260114578400b800e13bc00284010042005c00180290426031c24f82df0a7214fc2478039128e1d243a587bb0dce27ac40384c1086e15940c280ff0a062b7c3198aa0800f001400384010042002c0098b1b0099004e20080608017100401080030fc210cc58d853e800f001400b800b002610040108007003a00d421c8642800f0e84009898b0802008432a8007003a091c21a843910aa0ee4321804907ce288423c8473003e021c04288a1108206c40a38a1a803f0e84001802b035a286c09e8147042a210200ec439112d004e20080210872024a005c0050802008400187e100a200a2003c43d00060492002c00308060fa400287e310f2001c43f8065000a014a003c00500da21e2002c40307d2107c00b8003000a007400584db094e007c32a8531000e1d3c42784eb0d5a011c044848f191a23242bd80130fba18c416485d5117e02dc01b83210f7604f40a386970152020c113825911ae2292003c01f0a62195420183e9094e136c01f802d000e00f4069801501123234464857b088202f420a82e10baa22fc3dd87bd0f4e1b1403e85a3078e089c47c80a901960ff201ec40307d2129c26d800300ae00f41f640578882007a01fc5310caa0fa425384db000611041f6804701122324646841500260b242ea8305017a22fc05b87bb0f7a1e9c362807d01ce00fc1e340438a62175445f403d8112004c646401f88060fa425384db00061f6c2b2853f07ae011c044848f191a23243f282c900261f9c05b803d006e02dc29b83d7081210342ea82c90112136c646857b091e000c00f832101d619043618a950fd22bd404686970e921ccc2ca83ef0c0214ac1b98129041a07b41d2403d808e000c09e814702a602a4411867304b2036c09c809b0781007e05b82c9091e000c1138ab901520294411813d02fe015c06683210ce60e8c20489988027136c1f480d501a2127c4678c110b31002e00e8005037e100c1f4841f002e)) (q (ReplayFast.packedGroup 6 0xe0c2eb863680530014006800f093a007400a8025800614fc20080e10041008e00a8005001a003c24e801d1132000c29f8033049208fc1f68c070a8900762a68ae6802b00342008021086a0074007801b000a1274006800304260a4401180150fce0b743ac814702a6208c5058672802b003c002849d001a000c06a80451226061453082c1175e2b74507801501862b3c15d88230fca18cc372876f100e0dd439a8a14804700e429d800f001a100401083dd07aa13bc001822701fe31243f3867309220b744dc83ee803b00342008021086a003c00d8189001a001424e8bf5083227d4113867f003a0aec5c88a0f157e000c10987e70ce603bc411401b801a100401084350035007624e872a803700342008021000610dc2b24019800a153c11c8243078e30742a24013800a153c00182bb058e0b4c3f28a690edd003e00c8005001e171c006840100420134009800c8033001400785c7001a1004010800300461f8200ac045000a129406a80030b8e14fc01c853b02ee1fdc56e876f12e21f92007c00f002a003420080210872215200ac00f01f60032007c00d0802008400180590fc10036002800308060fa4007800d093a136c00a8019094e13ac1ea853300361f74012884f117a022400e836f191a18c405b803709220b1c01480cb01b6039c41f86c30d7a0dd43a487190f260fba014cb7111f21662012c015080600341f48019094e13ac227800e80370fa406f85208033100c20f801507fe1d6c00684db000a1274277800f07d2000c1268029004a0dbc00c884f08aa022400e84310c620b743ac813d028e054c28084fb107e00bc3544019801e003400a824d005214d4201841f0d321cfc26d83e9000a113c01884eb07be030420586310032006c218852116e215ec3ee87cd0fd900960078015049a14d4201800d09b6001424e88bd18c619fc2098b91109e1f742808631004a20fc16588df027a03344aa4029880600141248247109e22f41b740158806003426d8005093a0fa40018015011210c401485c50ce21e6401d854f0f1617e42cc848311f100ee0068015000a127420184db005219c4280813d003a1e6406285c507d224241ed88bd01320f5c007801f0076110420680bd11320f1420b8033016e0b742348b810a8a065c0ce85770a3a138c1b282a105d617cc20a8651136e1dd201dc0f5021202f2019c993113100a6201800d09b60fa400a80890862001400180290cca1664019825911f22bfc2a78af914ce05fc0d380788067100c00684db07d2005404484310006001401486650b3218cc24e801d0af622f4484809907ae003c00f8441081a02f444c88a9078a02dc01a824705ba168c5c087a703361cd42a281f304a607a420b402989b612744ed401d89b60fa406a801d09090056006800f08060fa40588014802f19fc00b401587ae00340078005005200543088223016e00d429a80331096091c16e803b10ba171401e8b8100d2019c38f83690d4d00f600286710b8a065c0cd819d0e3e211c2bb89c506ca01dc062861b040e0a8414f811503ca0bac143403b802a00cc425800f0c9e100c00a800f044600a430880350066212c16e8695108a02541238535001a136c1f4800501b210c4205857b0036168c29087a50ac227043ba4033801e005411185350052184401a80b707ae100c00684db000a1274631867f0ac200ec27e80c50d4e00cc0338847033a2bdc4b7403b801a001433f840309b61274078403385fa3064287834c805b0f1432284a88053003c00680c101b1007e299853511310056224800e801b003c20183e9000a007c44f8015001a003a00fc00f08060fa40028029001e007c04b4029921202b400fc445001d0056484844b09d5003e20183e9000a000c3ed83d7002a0a44007849d09b600a43f380b7003e084c2a784a70a7e00dc24884430aca0224023843111921f94163802d081a102457a896b032e16dc533837f0b3100b6002849d000604f40a3815309f6028c41186730232036c628401f8006100c3ed80150522003c01487e709b6001424e83e905ba00b400f85651212022429f84310eb204f40a3815309f614044118673005f199406d8c510272166408c821913e9007e20180030fb60054148800f00521f9c01682dd006a02dc26d8005093a0f5c1f4809900ba05743ac853f0a9a102c00d83f10a422dc4242851b0a2e144c3f287e90b9e06cc1bb801f01ae1dbc0cd86f9005e00cc07180cd104605ac03b80c5007617c427c84cb06ca185c12e820680770a7410582a08067000c3f386bd152a1c6439982a9054e0e94066827b0652208c14f816b018900be2e784fb0a0218cc33885f10bde132c13d8363053500b616e8035016e0f5c1f480050006089c122823b0462159437c8601121202240f4853f0ce6124425d80671286054c35f8af5137e065c5ec8111100e0ca419685770402079442f402989b6001424e83e90006035406084850a7e00742218564803b035402288cf0be2298200ac0030fb60f5c20183e9000a003c45e849d0cfe159402e801d0426153c253830700be098c03a8c190c0614fc00a88070df21f9c3b7821d0b6e124425c8984803b007400187db0806001400788bd0aca017463187e50cfe12741eb8031036600a43f380b70596007c06b876f032e066c17e85c9069a25a460c86f9018a) (ReplayFast.packedGroup 5 0xc20084471145006600188b0802f000c2724015883e000c0ac80bf000e0e12007c003000206a415d82e105920e3402581d70372004a006c0030722003c00a83850b8e0a040018015070a171c0064015800600544da8389013a11342724015800600142238b508027000c1c3400f80060e4400881590502000c0ac800d800a1394001843f16a1001e00384e4801710dc272400980060d22003c44316a100161c480038016000c002800910de171c42b84a10a9a001c573844903f9002600180070a0e10d4220869c80070014001800d08020084007849d003a00542a780130a7e15fc00b83c5003e008c3e08047003214145d782d5016e006c2088415028e03341ba83ad0e6a1cdc39986970d8a1c4c04080e503220f1c230800904b22d1c62484e311ca105a011c005001a003c24e801d0026009200fc005001a003c24e801d0026005c1e280030a7e00542a78633005a193c2ec8b831151006e002800d001e127400e8013002e0f144e78014802f0014006800f093a007400180130a7e00542008021002e0382009c00d0802008421a8005001e127400a801b008e0b5400b800d175e1f04200802100061f9c41182910fca02dc01b84910026051c0668375003e03aa00bc26f002d007e35e86d7084e108c09a4015800a0034007849d003a000c00a853f1132007c011802f078a00a40188505016e00d416e803b0c6619c433288a9095200cc09e817f02e6105c20881f3097a0d041be87350ab21b32019c03d001e0054002800d093a007401984fb0986105a01ec005001a003c24e801d002a00ec33284a90c6600bc1e288990062141416e8023000614fc00f8401004215fc26684df0822051c1be8ac5075a14a4349403b801e0014006849d003a005401783c5000614fc01d802d0c9e137453788a880770054002800d001e127400e8029141e105c0198173082200bc1e280310a0a054c44c82dd006a008c001853f003e00ec2fe803d09c60bac20a837513a900f60ce8ac115f500ee00a8005001a003c24e801d005200cc0b98411005e0f14018850502a6008c44c85cf0bba10540668ad4806700340148005001e127400e8015005e0f1444c80310a0a0b74001853f003e11a42a2807300462f244fa88a904a607cc1e387350362248a018c00f00520014006849d003a005401783c50046000c29f801f113203540228913030a03cc5d78add14c2283c0618acf0822105415d863309c622a40d983750676313456f402f80460014006800f093a007400a80030a7e007c20080210afe2264631867f082a104c2828029006a1dd44ac81890dbe2e444548b7b0a021f2c20884a9099a))) (q (q (ReplayFast.packedGroup 4 0x173c15d87350e5e1b941b088d30386147c00b81970316144c5ac8277025a0452007c003049e0e44006801110fa056424f8539001e008420184e507ba005400482df00360e144988185008a1fe402d891f175e03a42e886410e52202441388b1067e06da00dc01500120b7c29c80030722003400083fb12be1ca400d85170b962024326894d06822f9c37a401b800600540048539072200341fd895f0e520b7c2b5800100362534319864d101213044a4401b8006000400a80090a720e4400683fb12be1ca40d5824505be056427283dd00720ca400d87f9146a06cc1c382e914f60a8443580c3065a1bd200dc00d093e000c1c8866909ba286427c817b09821bd41a08808802b000c1c8815909ca00345bf8612801f000c008800d0722056420080cf0b66005a006c003072200341028005000600042a581a9001e1724180868904e60e1460185ab1176029c200810d07b5003e001800f0042100c2ed88ca801f000c43e80010a9606a405980090cae003c20083e9002a0e340b0801b070a09cc0238a670112075405480a50f6e006434281ad004e004c2f085d506e6007400b804f0a2e144c408868305060d9c3cf811b053e09ec2f7822b0e51007600183e901121a1443e838d092e002432b83eb0a6e12ac59284850f661fe4266806a8037) (ReplayFast.packedGroup 3 0xe1c3fc856b013a161c5ac84e5044e14ec1ee87cc8013000c1c8800d001e19ec24e80010b92151c2fc847d0a02120c240860305d6100447a81bd001202244ee80a100550026001824f00020e4400780630012100400688f5003208c433d849d0b92151c30182eb00260dcc0d981bd0bf211f4280813d09f2120c24085cf06060aec00883a5065200540c5851b0a262d643dc82770af60454090811d040e0a7c0ee827b020d0056200800300020f6c02a8b6b005609dc3d0401180060e1412780010722003c03180090802003447a8019046219ec24e85c90a8e180c175801306e606cc181838d006a17e423e84f90a02)) (q (ReplayFast.packedGroup 2 0x241c8800d000e152c00180010b920c040f140078006000400481a90722152c0068007070a13dc201856b0081001e00480030722001c01084030bb6002a003c0090006003420f83e9094e001a004c003040a000c1c8800d0002093c00785470b92127433d86030bf20c0c17585d9071a00d400480210806) (q (ReplayFast.packedGroup 1 0x8421e8000800f0014003800307d20e3c00b841f000211045a8400780060e1400186c100010016002800100c200040028003083e11145a840018006) (ReplayFast.packedGroup 0 0x80031059000600280010006001c010840300120e143d481c08013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30252 : (runProg 6 (evenMask 217) (s30252,get4 s30252 0) p30252).2 = 0 := by rfl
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
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1806 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3995 := (m.outerC [1, 7, 50] (by decide))
  have Z4016 := (m.outerC [1, 11, 50] (by decide))
  have Z4036 := (m.outerC [1, 13, 50] (by decide))
  have Z4038 := (m.outerC [1, 13, 59] (by decide))
  have Z4045 := (m.outerC [1, 14, 26] (by decide))
  have Z4055 := (m.outerC [1, 14, 50] (by decide))
  have Z4058 := (m.outerC [1, 14, 61] (by decide))
  have Z4059 := (m.outerC [1, 14, 62] (by decide))
  have Z4073 := (m.outerC [1, 19, 50] (by decide))
  have Z4085 := (m.outerC [1, 21, 38] (by decide))
  have Z4090 := (m.outerC [1, 21, 50] (by decide))
  have Z4106 := (m.outerC [1, 22, 50] (by decide))
  have Z4121 := (m.outerC [1, 25, 50] (by decide))
  have Z4135 := (m.outerC [1, 26, 50] (by decide))
  have Z4148 := (m.outerC [1, 28, 50] (by decide))
  have Z4160 := (m.outerC [1, 31, 50] (by decide))
  have Z4171 := (m.outerC [1, 35, 50] (by decide))
  have Z4181 := (m.outerC [1, 37, 50] (by decide))
  have Z4188 := (m.outerC [1, 38, 47] (by decide))
  have Z4190 := (m.outerC [1, 38, 50] (by decide))
  have Z4191 := (m.outerC [1, 38, 55] (by decide))
  have Z4198 := (m.outerC [1, 41, 50] (by decide))
  have Z4211 := (m.outerC [1, 47, 50] (by decide))
  have Z4221 := (m.outerC [1, 50, 55] (by decide))
  have Z4222 := (m.outerC [1, 50, 59] (by decide))
  have Z4223 := (m.outerC [1, 50, 61] (by decide))
  have Z4224 := (m.outerC [1, 50, 62] (by decide))
  have Z4994 := (m.outerC [13, 22, 62] (by decide))
  have Z5654 := (m.outerC [22, 38, 50] (by decide))
  have Z5928 := (m.outerC [28, 38, 50] (by decide))
  have Z6163 := (m.outerC [38, 50, 61] (by decide))
  have Z6179 := (m.outerC [41, 47, 50] (by decide))
  have Z6189 := (m.outerC [41, 50, 55] (by decide))
  have Z6256 := (m.outerC [1, 7] (by decide))
  have Z6257 := (m.outerC [1, 11] (by decide))
  have Z6258 := (m.outerC [1, 13] (by decide))
  have Z6259 := (m.outerC [1, 14] (by decide))
  have Z6260 := (m.outerC [1, 19] (by decide))
  have Z6261 := (m.outerC [1, 21] (by decide))
  have Z6262 := (m.outerC [1, 22] (by decide))
  have Z6264 := (m.outerC [1, 26] (by decide))
  have Z6266 := (m.outerC [1, 31] (by decide))
  have Z6267 := (m.outerC [1, 35] (by decide))
  have Z6268 := (m.outerC [1, 37] (by decide))
  have Z6269 := (m.outerC [1, 38] (by decide))
  have Z6270 := (m.outerC [1, 41] (by decide))
  have Z6272 := (m.outerC [1, 47] (by decide))
  have Z6274 := (m.outerC [1, 50] (by decide))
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
  have Z6331 := (m.outerC [11, 28] (by decide))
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
  have Z6346 := (m.outerC [13, 19] (by decide))
  have Z6347 := (m.outerC [13, 21] (by decide))
  have Z6348 := (m.outerC [13, 22] (by decide))
  have Z6349 := (m.outerC [13, 25] (by decide))
  have Z6352 := (m.outerC [13, 31] (by decide))
  have Z6353 := (m.outerC [13, 35] (by decide))
  have Z6354 := (m.outerC [13, 37] (by decide))
  have Z6355 := (m.outerC [13, 38] (by decide))
  have Z6356 := (m.outerC [13, 41] (by decide))
  have Z6358 := (m.outerC [13, 47] (by decide))
  have Z6360 := (m.outerC [13, 50] (by decide))
  have Z6361 := (m.outerC [13, 55] (by decide))
  have Z6362 := (m.outerC [13, 59] (by decide))
  have Z6365 := (m.outerC [14, 19] (by decide))
  have Z6367 := (m.outerC [14, 22] (by decide))
  have Z6369 := (m.outerC [14, 26] (by decide))
  have Z6371 := (m.outerC [14, 31] (by decide))
  have Z6372 := (m.outerC [14, 35] (by decide))
  have Z6373 := (m.outerC [14, 37] (by decide))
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
  have Z6403 := (m.outerC [21, 25] (by decide))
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
  have Z6433 := (m.outerC [22, 61] (by decide))
  have Z6434 := (m.outerC [22, 62] (by decide))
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
  have Z6466 := (m.outerC [28, 37] (by decide))
  have Z6468 := (m.outerC [28, 41] (by decide))
  have Z6470 := (m.outerC [28, 47] (by decide))
  have Z6473 := (m.outerC [28, 55] (by decide))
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
  have Z6501 := (m.outerC [37, 41] (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u37 := Z1890
  have u101 := Z1891
  have u104 := (R u40 Z2030 40)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u107 := (R (R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u106 106) u109 109) u121 121)
  have u43 := (R u107 Z2170 107)
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u50 := (R u114 Z2522 114)
  have good : Claims4 f s30252 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4221 u66 66) u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1143,(R u101 Z1908 101),Z3103⟩,⟨⟨Z320,(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z320,Z320⟩,(R (R Z1280 u9 9) u57 57),(R u107 (R u105 Z2210 105) 107),Z3310⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R Z6425 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,Z1454,(R Z2486 u104 104),Z3540⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R Z6516 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z819,Z819⟩,Z1590,Z2794,Z3762⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6262 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1195,(R u40 (R u37 Z1978 37) 40),Z3233⟩,⟨⟨Z396,(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z396,Z396⟩,Z1359,(R u107 Z2257 107),Z3341⟩,⟨⟨Z712,(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z712,Z712⟩,Z1505,(R u49 Z2577 49),Z3579⟩,⟨⟨(R Z905 u50 50),(R (R (R (R (R (R (R (R (R (R (R (R Z6547 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R Z905 u50 50),(R Z905 u50 50)⟩,Z1625,(R u40 Z2860 40),Z3826⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1215,(R u40 Z2042 40),Z3271⟩,⟨⟨Z479,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z479,Z479⟩,Z1416,Z2369,Z3434⟩,⟨⟨Z780,(R (R (R (R (R (R (R (R (R (R (R (R Z6468 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z780,Z780⟩,Z1535,Z2648,Z3647⟩,⟨Z1007,Z1669,(R (R Z2968 u50 50) u57 57),Z3866⟩⟩,⟨⟨⟨Z262,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z262,Z262⟩,Z1237,(R u41 Z2120 41),Z3294⟩,⟨⟨Z565,(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z565,Z565⟩,Z1432,Z2416,Z3509⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z796,Z796⟩,Z1561,Z2750,Z3703⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R (R Z1810 u3 3) u33 33) u43 43),(R (R Z3047 u115 115) u121 121),(R Z4059 u66 66)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4994,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1147,(R u40 (R u37 Z1926 37) 40),(R (R (R Z3130 u45 45) u53 53) u57 57)⟩,⟨⟨(R u67 Z333 67),(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z333 67),(R u67 Z333 67)⟩,Z1307,Z2234,Z3321⟩,⟨⟨Z692,(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z692,Z692⟩,Z1458,(R u114 (R u113 Z2549 113) 114),Z3557⟩,⟨⟨Z823,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6522 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),Z823,Z823⟩,Z1600,Z2805,Z3769⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6268 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1202,(R u37 Z1993 37),Z3242⟩,⟨⟨(R Z404 u104 104),(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1385,Z2269,Z3380⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z721,Z721⟩,Z1519,(R u49 Z2590 49),Z3595⟩,⟨⟨(R u114 Z924 114),(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z924 114),(R u114 Z924 114)⟩,Z1648,Z2875,Z3830⟩⟩,⟨⟨⟨(R u67 Z174 67),(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z174 67),(R u67 Z174 67)⟩,Z1220,(R u40 Z2046 40),Z3275⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,Z1420,(R (R Z2377 u106 106) u109 109),Z3441⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z784,Z784⟩,Z1539,(R u114 Z2666 114),Z3656⟩,⟨Z1013,Z1674,(R u114 Z2987 114),Z3875⟩⟩,⟨⟨⟨Z266,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z266,Z266⟩,Z1241,(R u41 Z2124 41),Z3298⟩,⟨⟨Z590,(R (R (R (R (R (R (R (R (R (R (R (R Z6410 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z590,Z590⟩,Z1442,(R u107 Z2426 107),Z3515⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z806,Z806⟩,Z1565,(R u114 Z2771 114),Z3712⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u107 (R u67 Z1828 67) 107),Z3075,(R (R Z4106 u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z6179 u106 106) u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1173,(R u37 Z1934 37),Z3181⟩,⟨⟨(R u67 Z343 67),(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z343 67),(R u67 Z343 67)⟩,Z1329,Z2238,Z3332⟩,⟨⟨Z697,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z697,Z697⟩,Z1471,(R u114 (R u113 Z2553 113) 114),Z3564⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R (R (R (R (R (R (R (R (R Z6526 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1605,Z2822,Z3787⟩⟩,⟨⟨⟨Z153,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6274 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z153,Z153⟩,Z1206,(R Z2028 u104 104),Z3262⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z471,Z471⟩,Z1407,Z2341,Z3393⟩,⟨⟨Z731,(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z731,Z731⟩,Z1526,Z2633,Z3615⟩,⟨Z943,Z1656,(R Z2890 u104 104),Z3854⟩⟩,⟨⟨⟨Z184,(R (R (R (R (R (R (R (R (R (R (R Z6314 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z184,Z184⟩,Z1229,(R u40 Z2050 40),Z3280⟩,⟨⟨(R u67 Z543 67),(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z543 67),(R u67 Z543 67)⟩,Z1424,Z2391,Z3455⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R (R Z6484 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z788,Z788⟩,Z1550,(R u114 Z2670 114),Z3663⟩,⟨Z1036,Z1742,Z3004,Z3886⟩⟩,⟨⟨⟨Z288,(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z288,Z288⟩,Z1245,Z2143,Z3302⟩,⟨⟨Z612,(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z612,Z612⟩,Z1446,(R u40 Z2449 40),Z3527⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R (R Z6505 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z811,Z811⟩,Z1576,Z2775,Z3753⟩,⟨Z1111,(R Z1884 u104 104),Z3085,(R (R Z4160 u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6258 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1183,(R u101 Z1959 101),Z3209⟩,⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z353,Z353⟩,Z1339,Z2243,Z3336⟩,⟨⟨Z706,(R (R (R (R (R (R (R (R (R (R (R Z6440 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z706,Z706⟩,Z1487,(R u114 (R u113 Z2557 113) 114),Z3572⟩,⟨⟨Z894,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z894,Z894⟩,Z1615,(R (R Z2835 u115 115) u117 117),Z3795⟩⟩,⟨⟨⟨Z157,(R (R (R (R (R (R (R (R (R (R (R (R Z6278 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z157,Z157⟩,Z1210,(R u40 Z2038 40),Z3267⟩,⟨⟨Z475,(R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z475,Z475⟩,Z1412,Z2346,Z3425⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z775,Z775⟩,Z1531,Z2637,Z3619⟩,⟨(R u67 Z970 67),Z1664,Z2958,Z3861⟩⟩,⟨⟨⟨Z258,(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z258,Z258⟩,Z1233,(R u40 Z2054 40),Z3284⟩,⟨⟨(R u67 Z555 67),(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z555 67),(R u67 Z555 67)⟩,Z1428,(R (R Z2408 u43 43) u45 45),Z3475⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z792,Z792⟩,Z1557,Z2674,Z3689⟩,⟨Z1040,(R u114 Z1769 114),(R u107 Z3031 107),(R Z4038 u66 66)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R (R Z6336 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1249,(R u107 (R u105 Z2200 105) 107),Z3306⟩,⟨⟨Z616,(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z616,Z616⟩,Z1450,(R Z2482 u104 104),Z3533⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R Z6509 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z815,Z815⟩,Z1580,(R u114 Z2779 114),Z3758⟩,⟨Z1118,(R Z1888 u104 104),Z3099,(R (R Z4190 u66 66) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R Z4222 u66 66) u115 115),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,Z1144,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z3104⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,Z1281,(R u107 (R u105 Z2212 105) 107),Z3313⟩,⟨⟨Z647,(R (R (R (R (R (R (R (R (R (R (R (R Z6426 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z647,Z647⟩,Z1455,(R Z2487 u104 104),Z3542⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R Z6517 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z820,Z820⟩,Z1591,Z2796,Z3763⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6264 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1197,(R u40 (R u37 Z1979 37) 40),Z3234⟩,⟨⟨(R Z401 u104 104),(R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1372,(R u107 Z2258 107),Z3351⟩,⟨⟨Z715,(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z715,Z715⟩,Z1506,(R u49 Z2579 49),Z3589⟩,⟨⟨(R Z908 u50 50),(R (R (R (R (R (R (R (R (R (R (R (R Z6548 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R Z908 u50 50),(R Z908 u50 50)⟩,Z1640,Z2862,Z3827⟩⟩,⟨⟨⟨(R Z166 u3 3),(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z166 u3 3),(R Z166 u3 3)⟩,Z1216,(R u40 Z2043 40),Z3272⟩,⟨⟨Z497,(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z497,Z497⟩,Z1417,Z2370,Z3436⟩,⟨⟨Z781,(R (R (R (R (R (R (R (R (R (R (R Z6470 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z781,Z781⟩,Z1536,(R Z2649 u50 50),Z3649⟩,⟨Z1010,Z1670,(R (R Z2971 u50 50) u57 57),Z3868⟩⟩,⟨⟨⟨Z263,(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z263,Z263⟩,Z1238,(R u41 Z2121 41),Z3295⟩,⟨⟨Z586,(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z586,Z586⟩,Z1433,Z2417,Z3510⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R (R Z6495 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z797,Z797⟩,Z1562,Z2754,Z3704⟩,⟨(R (R Z1068 u5 5) u53 53),(R u107 Z1815 107),Z3052,(R (R Z4073 u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5654 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1169,(R u40 (R u37 Z1927 37) 40),Z3135⟩,⟨⟨Z334,(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z334,Z334⟩,Z1314,Z2235,Z3323⟩,⟨⟨Z693,(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z693,Z693⟩,Z1459,(R u114 (R u113 Z2550 113) 114),Z3559⟩,⟨⟨Z826,(R (R (R (R (R (R (R (R (R (R (R (R Z6523 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z826,Z826⟩,Z1601,Z2806,Z3771⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6269 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z139 67),(R u67 Z139 67)⟩,Z1203,(R u101 Z2015 101),Z3245⟩,⟨⟨(R Z405 u104 104),(R (R (R (R (R (R (R (R (R (R (R Z6373 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1390,(R Z2275 u106 106),Z3385⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,Z1521,(R u49 Z2591 49),Z3604⟩,⟨⟨(R u114 Z927 114),(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z927 114),(R u114 Z927 114)⟩,Z1649,Z2881,Z3832⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z175 67),(R u67 Z175 67)⟩,Z1221,(R u40 Z2047 40),Z3276⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z512,Z512⟩,Z1421,(R (R Z2380 u106 106) u109 109),Z3445⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R Z6479 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z785,Z785⟩,Z1541,(R u114 Z2667 114),Z3658⟩,⟨Z1014,Z1675,(R u114 Z2990 114),Z3880⟩⟩,⟨⟨⟨Z267,(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z267,Z267⟩,Z1242,(R u41 Z2125 41),Z3299⟩,⟨⟨Z591,(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z591,Z591⟩,Z1443,(R u107 Z2427 107),Z3521⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z807,Z807⟩,Z1572,(R u114 Z2772 114),Z3713⟩,⟨Z1095,Z1837,Z3076,(R (R Z4121 u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6189 u106 106) u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1174,(R u101 Z1955 101),Z3184⟩,⟨⟨(R u67 Z344 67),(R (R (R (R (R (R (R (R (R (R (R Z6354 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z344 67),(R u67 Z344 67)⟩,Z1330,Z2239,Z3333⟩,⟨⟨Z701,(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z701,Z701⟩,Z1473,(R u114 (R u113 Z2554 113) 114),Z3566⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R (R (R (R (R (R (R (R (R Z6535 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1606,Z2823,Z3789⟩⟩,⟨⟨⟨Z154,(R (R (R (R (R (R (R (R (R (R (R (R Z6275 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z154,Z154⟩,Z1207,(R u40 Z2035 40),Z3264⟩,⟨⟨Z472,(R (R (R (R (R (R (R (R (R (R (R (R Z6379 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z472,Z472⟩,Z1408,Z2342,Z3394⟩,⟨⟨Z736,(R (R (R (R (R (R (R (R (R (R (R (R Z6459 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z736,Z736⟩,Z1527,Z2634,Z3616⟩,⟨Z945,Z1658,(R Z2891 u104 104),Z3858⟩⟩,⟨⟨⟨Z186,(R (R (R (R (R (R (R (R (R (R (R (R Z6315 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z186,Z186⟩,Z1230,(R u40 Z2051 40),Z3281⟩,⟨⟨(R u67 Z546 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6397 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u67 Z546 67),(R u67 Z546 67)⟩,Z1425,Z2392,Z3456⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z789,Z789⟩,Z1552,Z2671,Z3665⟩,⟨Z1037,Z1744,Z3006,(R (R Z3995 u66 66) u115 115)⟩⟩,⟨⟨⟨Z289,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z289,Z289⟩,Z1246,(R u107 (R u105 Z2197 105) 107),Z3303⟩,⟨⟨Z613,(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z613,Z613⟩,Z1447,Z2458,Z3528⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z812,Z812⟩,Z1577,Z2776,Z3755⟩,⟨Z1115,(R Z1885 u104 104),Z3087,(R (R Z4171 u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6259 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1184,(R u101 Z1960 101),Z3210⟩,⟨⟨Z374,(R (R (R (R (R (R (R (R (R (R (R (R Z6360 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z374,Z374⟩,Z1355,(R u107 Z2254 107),Z3337⟩,⟨⟨Z708,(R (R (R (R (R (R (R (R (R (R (R (R Z6441 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z708,Z708⟩,Z1489,(R u114 (R u113 Z2558 113) 114),Z3575⟩,⟨⟨Z895,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z895,Z895⟩,Z1616,(R (R Z2839 u115 115) u117 117),Z3810⟩⟩,⟨⟨⟨Z158,(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z158,Z158⟩,Z1212,(R u40 Z2039 40),Z3268⟩,⟨⟨Z476,(R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z476,Z476⟩,Z1413,Z2347,Z3428⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z776,Z776⟩,Z1532,Z2638,Z3620⟩,⟨(R u67 Z979 67),Z1665,Z2959,Z3862⟩⟩,⟨⟨⟨Z259,(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z259,Z259⟩,Z1234,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u43 43) u45 45) u57 57),Z3291⟩,⟨⟨(R u107 (R u67 Z556 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z556 67) 107),(R u107 (R u67 Z556 67) 107)⟩,Z1429,(R u107 Z2413 107),Z3488⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z793,Z793⟩,Z1558,(R Z2679 u115 115),Z3690⟩,⟨Z1041,(R (R (R Z1779 u66 66) u97 97) u106 106),Z3032,(R Z4045 u66 66)⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z300,Z300⟩,Z1254,(R u107 (R u105 Z2207 105) 107),Z3307⟩,⟨⟨Z617,(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z617,Z617⟩,Z1451,(R Z2483 u104 104),Z3536⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R Z6512 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z816,Z816⟩,Z1581,Z2787,Z3759⟩,⟨Z1119,(R Z1889 u104 104),Z3100,(R Z4191 u66 66)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4223 u66 66) u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1145,Z1924,Z3105⟩,⟨⟨(R u67 Z331 67),(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z331 67),(R u67 Z331 67)⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u107 Z2221 107),Z3317⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1456,(R u49 Z2498 49),Z3543⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R Z6518 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,Z1592,Z2797,Z3764⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6266 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1199,(R u40 (R u37 Z1980 37) 40),Z3235⟩,⟨⟨(R Z402 u104 104),(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z402 u104 104),(R Z402 u104 104)⟩,Z1381,(R u107 Z2259 107),Z3353⟩,⟨⟨Z717,(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z717,Z717⟩,Z1507,(R u49 Z2587 49),Z3593⟩,⟨⟨Z920,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z920,Z920⟩,Z1646,Z2870,Z3828⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z172 67),(R u67 Z172 67)⟩,Z1218,(R u40 Z2044 40),Z3273⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R Z507 u66 66) u73 73) u106 106)⟩,Z1418,Z2371,Z3437⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R Z6473 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z782,Z782⟩,Z1537,(R Z2651 u50 50),Z3652⟩,⟨Z1011,Z1672,(R u114 Z2983 114),Z3869⟩⟩,⟨⟨⟨Z264,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z264,Z264⟩,Z1239,(R u41 Z2122 41),Z3296⟩,⟨⟨Z588,(R (R (R (R (R (R (R (R (R (R (R Z6408 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z588,Z588⟩,Z1440,Z2418,Z3512⟩,⟨⟨Z801,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z801,Z801⟩,Z1563,(R (R Z2755 u50 50) u53 53),Z3708⟩,⟨Z1070,(R u67 Z1817 67),Z3073,(R Z4085 u66 66)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5928 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1170,(R u40 (R u37 Z1928 37) 40),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨⟨Z335,(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z335,Z335⟩,Z1316,Z2236,Z3330⟩,⟨⟨Z694,(R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z694,Z694⟩,Z1460,(R u114 (R u113 Z2551 113) 114),Z3560⟩,⟨⟨Z829,(R (R (R (R (R (R (R (R (R (R (R (R Z6524 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z829,Z829⟩,Z1603,Z2807,Z3773⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6270 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z141,Z141⟩,Z1204,(R u101 Z2017 101),Z3246⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R Z6374 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,Z1393,Z2329,Z3390⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R Z6454 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z724,Z724⟩,Z1522,Z2600,Z3613⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,Z1650,(R Z2887 u104 104),Z3842⟩⟩,⟨⟨⟨(R u67 Z176 67),(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z176 67),(R u67 Z176 67)⟩,Z1223,(R u40 Z2048 40),Z3277⟩,⟨⟨Z518,(R (R (R (R (R (R (R (R (R (R (R Z6392 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z518,Z518⟩,Z1422,Z2382,Z3452⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R (R Z6480 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z786,Z786⟩,Z1546,(R u114 Z2668 114),Z3660⟩,⟨Z1015,Z1677,(R (R Z2995 u106 106) u121 121),Z3881⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1243,(R u41 Z2126 41),Z3300⟩,⟨⟨Z608,(R (R (R (R (R (R (R (R (R (R (R (R Z6414 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z608,Z608⟩,Z1444,(R Z2432 u109 109),Z3522⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R (R Z6501 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z808,Z808⟩,Z1574,(R u114 Z2773 114),Z3715⟩,⟨Z1100,(R u40 Z1856 40),Z3077,(R (R Z4135 u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R (R (R (R (R (R (R (R (R (R Z6256 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1179,(R u101 Z1956 101),Z3205⟩,⟨⟨(R u67 Z345 67),(R (R (R (R (R (R (R (R (R (R (R Z6355 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z345 67),(R u67 Z345 67)⟩,Z1331,Z2241,Z3334⟩,⟨⟨Z702,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z702,Z702⟩,Z1478,(R u114 (R u113 Z2555 113) 114),Z3568⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1608,Z2833,Z3792⟩⟩,⟨⟨⟨Z155,(R (R (R (R (R (R (R (R (R (R (R (R Z6276 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z155,Z155⟩,Z1208,(R u40 Z2036 40),Z3265⟩,⟨⟨Z473,(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z473,Z473⟩,Z1410,Z2344,Z3395⟩,⟨⟨Z749,(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z749,Z749⟩,Z1529,Z2635,Z3617⟩,⟨Z954,Z1659,(R Z2892 u104 104),Z3859⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1231,(R u40 Z2052 40),Z3282⟩,⟨⟨(R u107 (R u67 Z547 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z547 67) 107),(R u107 (R u67 Z547 67) 107)⟩,Z1426,Z2402,Z3458⟩,⟨⟨Z790,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z790,Z790⟩,Z1555,Z2672,Z3668⟩,⟨Z1038,Z1746,Z3008,(R (R Z4016 u66 66) u115 115)⟩⟩,⟨⟨⟨Z293,(R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z293,Z293⟩,Z1247,(R u107 (R u105 Z2198 105) 107),Z3304⟩,⟨⟨Z614,(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z614,Z614⟩,Z1448,Z2471,Z3530⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R Z6507 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z813,Z813⟩,Z1578,(R u114 Z2777 114),Z3756⟩,⟨Z1116,(R Z1886 u104 104),Z3091,(R (R Z4181 u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6260 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1187,(R Z1976 u104 104),Z3211⟩,⟨⟨Z382,(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z382,Z382⟩,Z1357,(R u107 Z2255 107),Z3338⟩,⟨⟨Z710,(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z710,Z710⟩,Z1495,(R u114 Z2574 114),Z3577⟩,⟨⟨Z897,(R (R (R (R (R (R (R (R (R (R (R (R Z6545 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z897,Z897⟩,Z1618,Z2840,Z3817⟩⟩,⟨⟨⟨Z160,(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z160,Z160⟩,Z1213,(R u40 Z2040 40),Z3269⟩,⟨⟨Z477,(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z477,Z477⟩,Z1414,Z2348,Z3432⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z777,Z777⟩,Z1533,Z2646,Z3644⟩,⟨(R (R Z984 u81 81) u115 115),Z1667,Z2962,Z3863⟩⟩,⟨⟨⟨Z260,(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z260,Z260⟩,Z1235,(R u41 Z2118 41),Z3292⟩,⟨⟨(R u107 Z557 107),(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1430,(R u107 Z2414 107),Z3493⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z794,Z794⟩,Z1559,Z2734,Z3697⟩,⟨Z1042,Z1790,(R u107 Z3035 107),(R (R Z4055 u66 66) u115 115)⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R (R Z6340 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z308,Z308⟩,Z1255,(R u107 (R u105 Z2208 105) 107),Z3308⟩,⟨⟨Z618,(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z618,Z618⟩,Z1452,Z2484,Z3538⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R (R Z6514 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z817,Z817⟩,Z1582,Z2792,Z3760⟩,⟨Z1120,(R u37 Z1892 37),Z3101,(R (R (R Z4198 u66 66) u106 106) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4224 u66 66) u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1146,(R u40 (R u37 Z1925 37) 40),Z3109⟩,⟨⟨(R u67 Z332 67),(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z332 67),(R u67 Z332 67)⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z2223,Z3319⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (R Z6430 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1457,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u53 53) u57 57),Z3545⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R (R Z6520 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z822,Z822⟩,Z1599,Z2804,Z3765⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6267 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1201,(R u40 (R u37 Z1981 37) 40),Z3236⟩,⟨⟨(R Z403 u104 104),(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z403 u104 104),(R Z403 u104 104)⟩,Z1382,Z2268,Z3372⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z719,Z719⟩,Z1510,(R u49 Z2589 49),Z3594⟩,⟨⟨(R u114 Z922 114),(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z922 114),(R u114 Z922 114)⟩,Z1647,Z2873,Z3829⟩⟩,⟨⟨⟨(R u67 Z173 67),(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z173 67),(R u67 Z173 67)⟩,Z1219,(R u40 Z2045 40),Z3274⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,Z1419,Z2375,Z3439⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z783,Z783⟩,Z1538,(R u114 Z2665 114),Z3653⟩,⟨Z1012,Z1673,Z2985,Z3874⟩⟩,⟨⟨⟨Z265,(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z265,Z265⟩,Z1240,(R u41 Z2123 41),Z3297⟩,⟨⟨Z589,(R (R (R (R (R (R (R (R (R (R (R Z6409 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z589,Z589⟩,Z1441,(R u107 Z2425 107),Z3514⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z805,Z805⟩,Z1564,(R (R Z2757 u50 50) u53 53),Z3710⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R u107 (R u67 Z1819 67) 107),Z3074,(R (R Z4090 u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6163 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1171,(R u37 Z1933 37),Z3168⟩,⟨⟨Z336,(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z336,Z336⟩,Z1328,Z2237,Z3331⟩,⟨⟨Z695,(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z695,Z695⟩,Z1462,(R u114 (R u113 Z2552 113) 114),Z3563⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R (R (R (R (R (R (R (R (R Z6525 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1604,Z2821,Z3784⟩⟩,⟨⟨⟨Z152,(R (R (R (R (R (R (R (R (R (R (R (R Z6272 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z152,Z152⟩,Z1205,(R u101 Z2019 101),Z3260⟩,⟨⟨Z470,(R (R (R (R (R (R (R (R (R (R (R (R Z6375 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z470,Z470⟩,Z1395,Z2340,Z3392⟩,⟨⟨Z730,(R (R (R (R (R (R (R (R (R (R (R (R Z6455 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z730,Z730⟩,Z1524,Z2628,Z3614⟩,⟨⟨Z941,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z941,Z941⟩,Z1651,(R Z2889 u104 104),Z3845⟩⟩,⟨⟨⟨(R u67 Z177 67),(R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z177 67),(R u67 Z177 67)⟩,Z1228,(R u40 Z2049 40),Z3279⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R (R Z6393 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,Z1423,Z2390,Z3454⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z787,Z787⟩,Z1547,(R u114 Z2669 114),Z3661⟩,⟨Z1026,Z1731,Z2999,Z3883⟩⟩,⟨⟨⟨Z287,(R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z287,Z287⟩,Z1244,(R u41 Z2127 41),Z3301⟩,⟨⟨Z610,(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z610,Z610⟩,Z1445,Z2435,Z3525⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R Z6503 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z810,Z810⟩,Z1575,Z2774,Z3750⟩,⟨Z1106,Z1861,Z3078,(R (R Z4148 u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨Z61,(R (R (R (R (R (R (R (R (R (R (R (R Z6257 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z61,Z61⟩,Z1181,(R u101 Z1957 101),Z3206⟩,⟨⟨Z346,(R (R (R (R (R (R (R (R (R (R (R (R Z6356 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z346,Z346⟩,Z1333,Z2242,Z3335⟩,⟨⟨Z704,(R (R (R (R (R (R (R (R (R (R (R Z6439 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z704,Z704⟩,Z1484,(R u114 (R u113 Z2556 113) 114),Z3569⟩,⟨⟨Z883,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z883,Z883⟩,Z1612,(R (R Z2834 u115 115) u117 117),Z3793⟩⟩,⟨⟨⟨Z156,(R (R (R (R (R (R (R (R (R (R (R (R Z6277 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z156,Z156⟩,Z1209,(R u40 Z2037 40),Z3266⟩,⟨⟨Z474,(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z474,Z474⟩,Z1411,Z2345,Z3397⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z772,Z772⟩,Z1530,Z2636,Z3618⟩,⟨(R u67 Z968 67),Z1660,Z2946,Z3860⟩⟩,⟨⟨⟨Z247,(R (R (R (R (R (R (R (R (R (R (R (R Z6319 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z247,Z247⟩,Z1232,(R u40 Z2053 40),Z3283⟩,⟨⟨(R u107 Z548 107),(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1427,(R (R Z2404 u43 43) u45 45),Z3460⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z791,Z791⟩,Z1556,Z2673,Z3670⟩,⟨Z1039,Z1749,Z3017,(R (R Z4036 u66 66) u115 115)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R Z6335 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1248,(R u107 (R u105 Z2199 105) 107),Z3305⟩,⟨⟨Z615,(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z615,Z615⟩,Z1449,Z2480,Z3531⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R Z6508 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z814,Z814⟩,Z1579,(R u114 Z2778 114),Z3757⟩,⟨Z1117,Z1887,Z3097,(R Z4188 u66 66)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6261 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1189,Z1977,Z3232⟩,⟨⟨Z387,(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z387,Z387⟩,Z1358,(R u107 Z2256 107),Z3339⟩,⟨⟨Z711,(R (R (R (R (R (R (R (R (R (R (R (R Z6445 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z711,Z711⟩,Z1503,(R u49 Z2576 49),Z3578⟩,⟨⟨Z900,(R (R (R (R (R (R (R (R (R (R (R (R Z6546 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z900,Z900⟩,Z1620,(R u40 Z2854 40),Z3823⟩⟩,⟨⟨⟨Z161,(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z161,Z161⟩,Z1214,(R u40 Z2041 40),Z3270⟩,⟨⟨Z478,(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z478,Z478⟩,Z1415,Z2349,Z3433⟩,⟨⟨Z778,(R (R (R (R (R (R (R (R (R (R (R Z6466 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z778,Z778⟩,Z1534,Z2647,Z3645⟩,⟨Z989,Z1668,Z2965,Z3864⟩⟩,⟨⟨⟨Z261,(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z261,Z261⟩,Z1236,(R u41 Z2119 41),Z3293⟩,⟨⟨(R u107 (R u67 Z558 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z558 67) 107),(R u107 (R u67 Z558 67) 107)⟩,Z1431,(R u107 Z2415 107),Z3508⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R (R Z6491 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z795,Z795⟩,Z1560,Z2749,Z3701⟩,⟨Z1044,(R (R (R Z1806 u3 3) u33 33) u43 43),(R u107 Z3044 107),(R Z4058 u66 66)⟩⟩,⟨⟨⟨Z310,(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z310,Z310⟩,(R (R Z1279 u9 9) u57 57),(R u107 (R u105 Z2209 105) 107),Z3309⟩,⟨⟨Z621,(R (R (R (R (R (R (R (R (R (R (R Z6424 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z621,Z621⟩,Z1453,(R Z2485 u104 104),Z3539⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R Z6515 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,Z1589,Z2793,Z3761⟩,⟨Z1121,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),Z3102,(R (R Z4211 u66 66) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30252 ok30252)
