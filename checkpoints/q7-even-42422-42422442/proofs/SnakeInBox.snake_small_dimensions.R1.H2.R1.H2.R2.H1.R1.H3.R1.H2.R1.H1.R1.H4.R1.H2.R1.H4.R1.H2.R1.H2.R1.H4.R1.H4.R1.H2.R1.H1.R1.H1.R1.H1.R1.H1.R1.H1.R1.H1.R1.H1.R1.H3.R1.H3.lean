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
private def s28562 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1116978477548142596) (lf 286725) (lf 286725)) (lf 8560118009301034107016) (lf 46734412128261) (lf 9445818464107210014896)) (node (node (lf 1171471) (lf 900814488306286626) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 1071978771065200782) (lf 70927023808609)) (node (lf 1499287) (lf 66524816023605) (lf 53332287234073) (lf 3375385)) (node (lf 53330676293657) (lf 139101174472877) (lf 1958121) (lf 3195211))) (node (node (node (lf 1368207) (lf 15033171972) (lf 1368207) (lf 1368207)) (lf 130303739076749) (lf 99135754527527676485861384) (lf 69827109511223)) (node (node (lf 1187857) (lf 1080969471201902626) (lf 1187857) (lf 1187857)) (lf 8855301943827497320616) (lf 62127843385361) (lf 141304359002353)) (node (lf 32437673631771) (lf 101717107875993) (lf 68725987057741) (lf 3506473)) (node (lf 123705863938193) (lf 34638576148511) (lf 16175145129) (lf 3293533))) (node (node (node (lf 11342585993) (lf 900799095143415824) (lf 11342585993) (lf 11342585993)) (lf 131403519221903) (lf 7315628109) (lf 113643491687329514818043960)) (node (node (lf 7674566190327676371080) (lf 1080987063388209186) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103915996881045) (lf 123709085524113) (lf 141303956250817)) (node (lf 52228882882575) (lf 94902964506261946789871642) (lf 53332689936415) (lf 3473717)) (node (lf 29139809902597) (lf 105015911309487) (lf 139104127393965) (lf 3244397))) (node (node (node (lf 42334217707533) (lf 864776894657347612) (lf 42334217707533) (lf 42334217707533)) (lf 62125695688721) (lf 6376005711) (lf 2072701)) (node (lf 99516339658901) (lf 9076626847213796245654) (lf 102762974726248130400518164) (lf 3227913)) (node (lf 35736342749213) (lf 68723839311925) (lf 106389051217826615441096736) (lf 3440961)) (node (lf 1433767) (lf 106115691421857) (lf 17114718383) (lf 3408249)))) (node (node (node (node (lf 4630585349) (lf 1144001175226662916) (lf 4630585349) (lf 4630585349)) (lf 12483674283) (lf 1638597) (lf 9445818463007429755056)) (node (node (lf 43433863667727) (lf 11677319202) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849681) (lf 44535523123217) (lf 70927023611969)) (node (lf 84628054252200188107210772) (lf 35737953443865) (lf 16711950553) (lf 3490073)) (node (lf 106113677910173) (lf 139100905906333) (lf 1958055) (lf 3440973))) (node (node (node (lf 13745036271621) (lf 17046683652) (lf 13745036271621) (lf 13745036271621)) (lf 8707709976289488486540) (lf 1044953874296242312) (lf 17114800375)) (node (node (lf 82209907429036952849072140) (lf 918844280247222306) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12483723443) (lf 132505178595529) (lf 141304358969569)) (node (lf 12483543195) (lf 106115288703129) (lf 51132995575837) (lf 3440941)) (node (lf 123708011454617) (lf 69823216672799) (lf 136905372803241) (lf 3440993))) (node (node (node (lf 13490266249) (lf 711652306290196504) (lf 13490266249) (lf 13490266249)) (lf 8781505959783715618958) (lf 14027432133) (lf 141303956054201)) (node (node (lf 7674638256168252833928) (lf 16643981346) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9002857885867424759956) (lf 8855446076609772716176) (lf 9482770506747171569856)) (node (lf 86441664369572614550765582) (lf 138001528610987) (lf 17114603743) (lf 3408183)) (node (lf 12080971941) (lf 140200551833775) (lf 1957999) (lf 3375473))) (node (node (node (lf 42334217805837) (lf 900806791724810270) (lf 42334217805837) (lf 42334217805837)) (lf 35737416605713) (lf 7449731143) (lf 115457138711704186097745982)) (node (lf 1237015) (lf 35737953558581) (lf 2023647) (lf 3326221)) (node (lf 53328528793625) (lf 33538661785629) (lf 106390194929469984315408416) (lf 3227973)) (node (lf 89464347826477860678582308) (lf 106115288670369) (lf 70926084186217) (lf 3506553)))) (node (node (node (node (lf 2483200005) (lf 12080021508) (lf 2483200005) (lf 2483200005)) (lf 90671650296583557193433100) (lf 1646665) (lf 66528305913909)) (node (node (lf 11745239183) (lf 1008906378532012066) (lf 11745239183) (lf 11745239183)) (lf 106114751766673) (lf 53331750395977) (lf 70926889525345)) (node (lf 119309428072601) (lf 94298575369917379513745432) (lf 16711884953) (lf 3473695)) (node (lf 123705863954585) (lf 69823350956091) (lf 66528037642313) (lf 3178833))) (node (node (node (lf 40133852209157) (lf 105564659515436) (lf 40133852209157) (lf 40133852209157)) (lf 61026049777679) (lf 1695949) (lf 2089207)) (node (node (lf 97317584773263) (lf 1080973869248479266) (lf 97317584773263) (lf 97317584773263)) (lf 93091568025198314593337380) (lf 132505178595473) (lf 141304358772929)) (node (lf 51129237020685) (lf 136901614280857) (lf 139103322218701) (lf 3359023)) (node (lf 8265006124671624773776) (lf 106115691405471) (lf 68727060930637) (lf 3539297))) (node (node (node (lf 110512261243017) (lf 864774695634092056) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622125) (lf 14832738501) (lf 9187586568371679461560)) (node (lf 46731190542357) (lf 93694038668630720082395158) (lf 7852466261) (lf 3416479)) (node (lf 122608365609119) (lf 35738222026805) (lf 140202833862815) (lf 3522871)) (node (lf 1324087980348203042) (lf 9371810785588751483038) (lf 69826438094895) (lf 3482023))) (node (node (node (lf 9887797121271134814221) (lf 819747494782369826) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 62126769446953) (lf 7449731087) (lf 9445881521099734106334)) (node (lf 10671562903) (lf 35737953558569) (lf 1777753) (lf 3408145)) (node (lf 18143888220177) (lf 106115557187765) (lf 141302345441441) (lf 3260743)) (node (lf 89464347826477860678565896) (lf 9445602264933595545776) (lf 111225898279995991998988336) (lf 3416479)))) (node (node (node (node (lf 1171593) (lf 13422362628) (lf 1171593) (lf 1171593)) (lf 103915460059301) (lf 99135164195684672269221896) (lf 16913465589)) (node (node (lf 13892837519) (lf 12482723874) (lf 13892837519) (lf 13892837519)) (lf 132504104607913) (lf 53331750395921) (lf 70926621089857)) (node (lf 7969822186296669536392) (lf 136901614297269) (lf 1810525) (lf 3375401)) (node (lf 88521223381137) (lf 35738356146207) (lf 1621361844068098120) (lf 3391829))) (node (node (node (lf 40134926016521) (lf 278532) (lf 40134926016521) (lf 40134926016521)) (lf 91277957943850287122137102) (lf 7315529805) (lf 70926621139049)) (node (node (lf 114910844559501) (lf 1080976068271767586) (lf 114910844559501) (lf 114910844559501)) (lf 134702322573477) (lf 132506252353741) (lf 141304224686305)) (node (lf 8117414157133615939724) (lf 136901614182553) (lf 123160135041180) (lf 3506479)) (node (lf 417827) (lf 140200686117047) (lf 1639378441399271468) (lf 3260771))) (node (node (node (lf 24740152582149) (lf 10200825880) (lf 24740152582149) (lf 24740152582149)) (lf 26941189333009) (lf 15906480269) (lf 69827377979451)) (node (lf 29139004465157) (lf 93696104730988573316399126) (lf 6241820693) (lf 3482023)) (node (lf 8191210140627843072142) (lf 68723570860085) (lf 140202699514015) (lf 3277117)) (node (lf 12282306727) (lf 96718788228421268288241696) (lf 16175194287) (lf 3162487))) (node (node (node (lf 112711552966797) (lf 1008898681950502946) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783085) (lf 14027448463) (lf 70927023841393)) (node (lf 1253527) (lf 66524279136297) (lf 66526426865737) (lf 3522833)) (node (lf 53328528777233) (lf 106115557138605) (lf 9445746397716005126304) (lf 3457353)) (node (lf 8560118009301034123428) (lf 1613893) (lf 141303419347121) (lf 3539327))))) (node (node (node (node (node (lf 872488965) (lf 819741997224148996) (lf 872488965) (lf 872488965)) (lf 1400875) (lf 1459212463857270853) (lf 8892402629997261095088)) (node (node (lf 25840603766799) (lf 11543085090) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 1712209) (lf 70927023808577)) (node (lf 1253401) (lf 31339638497305) (lf 66526963769369) (lf 3408153)) (node (lf 53330676293649) (lf 139101174472861) (lf 2023657) (lf 3244363))) (node (node (node (lf 1368215) (lf 16107044868) (lf 1368215) (lf 1368215)) (lf 6936768500368374268044) (lf 1044953874766045380) (lf 205617131094135)) (node (node (lf 82208726765350394861289480) (lf 1116998268757737506) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 8855301943827497320592) (lf 62128917192721) (lf 141304359002337)) (node (lf 155035032059931) (lf 136901614297257) (lf 53332555702301) (lf 3522857)) (node (lf 123708011454621) (lf 34638576082975) (lf 16712016073) (lf 3318163))) (node (node (node (lf 13490069641) (lf 918813493921333264) (lf 13490069641) (lf 13490069641)) (lf 7010555477762724118670) (lf 6241755149) (lf 113643749955258445145505848)) (node (node (lf 7674638247921714299016) (lf 1117015860944044066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 134702322458773) (lf 132505178546321) (lf 141303956119745)) (node (lf 86440483642843358226989070) (lf 94905178124558541550665770) (lf 69825498701855) (lf 3506485)) (node (lf 29140078338053) (lf 105015911243935) (lf 138554573168844) (lf 3342701))) (node (node (node (lf 24740957888517) (lf 10469261340) (lf 24740957888517) (lf 24740957888517)) (lf 35737416605737) (lf 7449747535) (lf 9445872513899808129212)) (node (lf 10470228117) (lf 9076653869361651826838) (lf 1827033) (lf 3178765)) (node (lf 53328528793629) (lf 35738221912093) (lf 106390194929471084095537184) (lf 3473729)) (node (lf 1499303) (lf 106115691389105) (lf 16040714415) (lf 3424633)))) (node (node (node (node (lf 1409392645) (lf 11274616836) (lf 1409392645) (lf 1409392645)) (lf 1417261) (lf 1671365) (lf 2007157)) (node (node (lf 1216014782356914191) (lf 12080021538) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 106114751766697) (lf 62128917192783) (lf 70926889590897)) (node (lf 84628054252196339615170568) (lf 66524816023593) (lf 15101272217) (lf 3522841)) (node (lf 123705863954589) (lf 1564735) (lf 2023591) (lf 3457357))) (node (node (node (lf 22541129293829) (lf 112159850332176) (lf 22541129293829) (lf 22541129293829)) (lf 8707709974640019669132) (lf 1044953874766045320) (lf 2040055)) (node (node (lf 82209907429036952849072136) (lf 927851479636181026) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12483739827) (lf 114912858284177) (lf 141304358969537)) (node (lf 1286173) (lf 136902151184565) (lf 68725718556701) (lf 3457325)) (node (lf 123708011454609) (lf 69823216607263) (lf 136904835670185) (lf 3473761))) (node (node (node (lf 92919001391241) (lf 756688302966587416) (lf 92919001391241) (lf 92919001391241)) (lf 8781505959233624260750) (lf 14832771277) (lf 9445854497302812360920)) (node (node (lf 1220629) (lf 16912449570) (lf 1220629) (lf 1220629)) (lf 9002839869819446395028) (lf 2768980) (lf 9482770506746634698944)) (node (lf 105014166282391) (lf 138001260109979) (lf 15101321375) (lf 3424567)) (node (lf 12081004709) (lf 140200551833759) (lf 69826572574799) (lf 3408241))) (node (node (node (lf 9887652997286160605188) (lf 1008893184392314910) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 62126769446957) (lf 5302181903) (lf 115457138711701987074490430)) (node (lf 30238650343447) (lf 31339772813353) (lf 1826967) (lf 3211535)) (node (lf 35736342749201) (lf 68723570810909) (lf 123710025212065) (lf 3260741)) (node (lf 89464347790445215167578120) (lf 141300197695665) (lf 111225898279995991999184976) (lf 3539321)))) (node (node (node (node (lf 4630683653) (lf 12214255620) (lf 4630683653) (lf 4630683653)) (lf 90673421238059478307651620) (lf 57729259987013) (lf 68727329169461)) (node (node (lf 13892722831) (lf 12214255650) (lf 13892722831) (lf 13892722831)) (lf 132504104607917) (lf 62127843418185) (lf 70926889525313)) (node (lf 6789122479188201341064) (lf 106115288719541) (lf 136904298930329) (lf 3490079)) (node (lf 106113677910161) (lf 35738356211759) (lf 66528037642281) (lf 3162451))) (node (node (node (lf 40134925950981) (lf 105564793733166) (lf 40134925950981) (lf 40134925950981)) (lf 91276186993368266130636814) (lf 1687756) (lf 17114783927)) (node (node (lf 114909770817679) (lf 1117002666804314146) (lf 114909770817679) (lf 114909770817679)) (lf 93091568007182266614972436) (lf 123709085556937) (lf 141304224751857)) (node (lf 51131384569869) (lf 106115288604825) (lf 123709890863261) (lf 3408175)) (node (lf 303139) (lf 140200686117051) (lf 68727060930605) (lf 3162467))) (node (node (node (lf 900812294652559497) (lf 900803493189926936) (lf 900812294652559497) (lf 900812294652559497)) (lf 26941189365777) (lf 15906480325) (lf 9445854497302006923448)) (node (lf 29138736029701) (lf 93696104730989123407855654) (lf 5973385237) (lf 3424517)) (node (lf 7010483411371519295630) (lf 35738222026797) (lf 17114587343) (lf 3178809)) (node (lf 11745435815) (lf 1581121) (lf 1648386740367253582) (lf 3506545))) (node (node (node (lf 95118293082253) (lf 864783491727163426) (lf 95118293082253) (lf 95118293082253)) (lf 62125695639569) (lf 100949364644900102929432590) (lf 9445881518900173848766)) (node (lf 100615985504407) (lf 35737953558553) (lf 53332287332425) (lf 3440913)) (node (lf 35736342732825) (lf 106115557187757) (lf 9445746397716005191888) (lf 3293511)) (node (lf 101716705222793) (lf 9445602264933595545760) (lf 111225898279995991730552880) (lf 3359103)))) (node (node (node (node (lf 1237129) (lf 13690830852) (lf 1237129) (lf 1237129)) (lf 95119232770189) (lf 99135754491495030974873608) (lf 16645005492)) (node (node (lf 13892968591) (lf 900825483422728226) (lf 13892968591) (lf 13892968591)) (lf 132503030800529) (lf 62127843418129) (lf 70926620958785)) (node (lf 7969822190145161576584) (lf 106115288719529) (lf 53332555767885) (lf 3408169)) (node (lf 106113677893785) (lf 69823350956079) (lf 1621361844068098088) (lf 3424597))) (node (node (node (lf 40134926082057) (lf 684626310479413264) (lf 40134926082057) (lf 40134926082057)) (lf 91277957943849737030778894) (lf 5436448781) (lf 113643749955258445950943320)) (node (node (lf 114910844559497) (lf 13825064994) (lf 114910844559497) (lf 114910844559497)) (lf 103916265447589) (lf 123709085556881) (lf 141304224686273)) (node (lf 8117414155484147122316) (lf 7084382990303170461848) (lf 138553499295900) (lf 3522863)) (node (lf 1351717) (lf 106115691307167) (lf 139104396091597) (lf 3309923))) (node (node (node (lf 42332338626565) (lf 1080947480969101336) (lf 42332338626565) (lf 42332338626565)) (lf 62125695688745) (lf 8707854109071898083468) (lf 140204713140411)) (node (lf 46731190509573) (lf 105015777091735) (lf 7852433477) (lf 3514795)) (node (lf 1318945) (lf 33539064438813) (lf 1144037465621381278) (lf 3350935)) (node (lf 1384615) (lf 96718788228421268288176160) (lf 140203907735759) (lf 3252619))) (node (node (node (lf 94568470151309) (lf 11274616866) (lf 94568470151309) (lf 94568470151309)) (lf 97318524526737) (lf 16040845519) (lf 70927023841377)) (node (lf 12282175639) (lf 66524279136281) (lf 48933972287513) (lf 3211543)) (node (lf 53330676293661) (lf 106115557138589) (lf 9445746397715736690848) (lf 3490121)) (node (lf 8560081976655523119240) (lf 46734412161093) (lf 141303419314385) (lf 9663807492))))) (node (node (node (node (node (lf 1409359877) (lf 10603446276) (lf 1409359877) (lf 1409359877)) (lf 102816082665643) (lf 1459212463857246212) (lf 9445818464107209818288)) (node (node (lf 43432789811215) (lf 900815587817930786) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783057) (lf 53331750412361) (lf 70927023743073)) (node (lf 84626873552489231146975240) (lf 66524279119913) (lf 66526426767385) (lf 3424537)) (node (lf 88521357631641) (lf 103915996946589) (lf 1908903) (lf 3293515))) (node (node (node (lf 91269532598408) (lf 16643981316) (lf 91269532598408) (lf 91269532598408)) (lf 8707709976289488486564) (lf 972891882211803272) (lf 205617131085878)) (node (node (lf 82209907356971112272592904) (lf 1135012667535654946) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 32439284441139) (lf 101553901350691461164236816) (lf 141304359002305)) (node (lf 102815008792731) (lf 136901614297241) (lf 68725987057693) (lf 3375405)) (node (lf 106113677861009) (lf 34638307647519) (lf 16712016041) (lf 3375457))) (node (node (node (lf 11342651529) (lf 1008885487810920464) (lf 11342651529) (lf 11342651529)) (lf 8781505959783715651750) (lf 7315496973) (lf 113643749955257345633878072)) (node (node (lf 7674638256168252850316) (lf 1144037459110920226) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 6936804533563976614036) (lf 132506252353681) (lf 141303419248833)) (node (lf 86441664369572614550798358) (lf 105015911276715) (lf 69825364353055) (lf 3522869)) (node (lf 10773132750418941878306) (lf 140200551866543) (lf 138554573168812) (lf 3285391))) (node (node (node (lf 42333143932933) (lf 756691601501470750) (lf 42333143932933) (lf 42333143932933)) (lf 26941055115281) (lf 5436465167) (lf 9335178535360133824700)) (node (lf 12080840853) (lf 9076653868811560468630) (lf 2023641) (lf 3244301)) (node (lf 18144022437905) (lf 68723839311917) (lf 106390194929471084095471648) (lf 3506497)) (node (lf 1384489) (lf 106115691323553) (lf 1144046262788145326) (lf 3449251)))) (node (node (node (node (lf 2483134469) (lf 11543085060) (lf 2483134469) (lf 2483134469)) (lf 59926672416781) (lf 21878079559) (lf 68727597867093)) (node (node (lf 1216014783430770703) (lf 864791188308672546) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 97318390276241) (lf 53331750412305) (lf 70926889590881)) (node (lf 84628054252200188107210760) (lf 66524816023577) (lf 16711885001) (lf 3162395)) (node (lf 88521357598865) (lf 35738356244527) (lf 135255904026790) (lf 3359055))) (node (node (node (lf 40133315338245) (lf 9371729701549977747484) (lf 40133315338245) (lf 40133315338245)) (lf 8707709976289488437388) (lf 647245) (lf 16712130743)) (node (node (lf 82209907429036952849055752) (lf 1008916274136809506) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1482805) (lf 132506252353743) (lf 141304358904033)) (node (lf 33537051025421) (lf 101716973658265) (lf 12839492374438441746460) (lf 3506477)) (node (lf 7084274890716363292816) (lf 106115691405495) (lf 1117024664621220008) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 783709901133463576) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 15906513101) (lf 9445854497302812360888)) (node (node (lf 15944596496389) (lf 17046683682) (lf 15944596496389) (lf 15944596496389)) (lf 9002857885867424645268) (lf 6241853525) (lf 9482770504547611443392)) (node (lf 105014166282383) (lf 138001260044443) (lf 140202833862863) (lf 3473719)) (node (lf 1368103) (lf 140200551768223) (lf 69826572574767) (lf 3441009))) (node (node (node (lf 9887797112474236461060) (lf 10603479070) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62125695672337) (lf 7449862223) (lf 141304358953151)) (node (lf 152834129723415) (lf 31339772813337) (lf 2023575) (lf 3260687)) (node (lf 53328528793617) (lf 68723570745373) (lf 141302345490593) (lf 3293509)) (node (lf 89464347826474012186542088) (lf 141300197695649) (lf 111225898279995991999184944) (lf 3187075)))) (node (node (node (node (lf 4630814725) (lf 12482723844) (lf 4630814725) (lf 4630814725)) (lf 90673421184014633310388236) (lf 57730333745223) (lf 1675407239156768820)) (node (node (lf 113811198713999) (lf 1080963973643681826) (lf 113811198713999) (lf 113811198713999)) (lf 132503030833297) (lf 44535388905489) (lf 70926889394241)) (node (lf 7969714099905612644488) (lf 101717107974313) (lf 136903761928345) (lf 3178789)) (node (lf 123705863954577) (lf 35738356211743) (lf 62129453998121) (lf 3227987))) (node (node (node (lf 22541666230281) (lf 123158993305676) (lf 22541666230281) (lf 22541666230281)) (lf 91277957943850287122169894) (lf 1679437) (lf 2023607)) (node (node (lf 114910844559503) (lf 1144024264971190306) (lf 114910844559503) (lf 114910844559503)) (lf 93091568025198314593222676) (lf 132505178579145) (lf 141304224751841)) (node (lf 6936696433977169445004) (lf 136902151184553) (lf 139103322218653) (lf 3440943)) (node (lf 319523) (lf 106115691372719) (lf 62129722466349) (lf 3195235))) (node (node (node (lf 1155085) (lf 918817891967844376) (lf 1155085) (lf 1155085)) (lf 62125695688749) (lf 13758931085) (lf 9445854496202495295672)) (node (lf 46730922074117) (lf 93696104703966975552176150) (lf 6241820741) (lf 3449251)) (node (lf 8191075032088930599054) (lf 35738222026781) (lf 14966972575) (lf 3391803)) (node (lf 11745435815) (lf 96716463925156082222497824) (lf 17114734831) (lf 3539313))) (node (node (node (lf 112710479126669) (lf 900812289282998306) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446929) (lf 14966989007) (lf 2105473)) (node (lf 10671562903) (lf 66524816023607) (lf 66526963769429) (lf 3457297)) (node (lf 53328528777241) (lf 106115557187741) (lf 8302034753247350751392) (lf 3408201)) (node (lf 128105521160329) (lf 9445602264933595480224) (lf 111225898279994892218925104) (lf 3383707)))) (node (node (node (node (lf 1368201) (lf 13825064964) (lf 1368201) (lf 1368201)) (lf 130303739125925) (lf 99135754527523827993837576) (lf 16913440948)) (node (node (lf 113811198828687) (lf 1008911876090232866) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607889) (lf 62128917192777) (lf 70926084087873)) (node (lf 7969822190145161560200) (lf 106115288719513) (lf 68725987057749) (lf 3424553)) (node (lf 123705863938201) (lf 69823350956063) (lf 16712081641) (lf 3473749))) (node (node (node (lf 9740205152083120300036) (lf 756683904920076304) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 105015240155279) (lf 7315497029) (lf 113643749955258445950943288)) (node (node (lf 114910844690577) (lf 688162) (lf 114910844690577) (lf 114910844690577)) (lf 134702859493557) (lf 132505178579089) (lf 141304224555201)) (node (lf 8117414157133615890572) (lf 9150449853405433594024) (lf 1826911) (lf 3391797)) (node (lf 29140078370853) (lf 140200686117039) (lf 139104396091565) (lf 3178857))) (node (node (node (lf 24740957921293) (lf 1116976278524936216) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622097) (lf 1695823) (lf 16913490106)) (node (lf 46732801187861) (lf 7010591510958326464662) (lf 5704818709) (lf 3522821)) (node (lf 18144022470681) (lf 35738221977645) (lf 1843297) (lf 3375425)) (node (lf 12282355879) (lf 96718788228421268019740704) (lf 132507191861423) (lf 3342711))) (node (node (node (lf 112160656195725) (lf 1080956277062172706) (lf 112160656195725) (lf 112160656195725)) (lf 132503030849709) (lf 14966972559) (lf 70927023841345)) (node (lf 12282224791) (lf 35737953542185) (lf 66526426865689) (lf 3277079)) (node (lf 35736342700049) (lf 139101174472885) (lf 9445746396616225063072) (lf 3539273)) (node (lf 8560118005452542083208) (lf 42336097181701) (lf 132506789224625) (lf 10200743940))))) (node (node (node (node (node (lf 2483101701) (lf 1134993975837704196) (lf 2483101701) (lf 2483101701)) (lf 12483657899) (lf 13691846853) (lf 9445818464106941382832)) (node (node (lf 43433863553039) (lf 1008901980485435426) (lf 43433863553039) (lf 43433863553039)) (lf 132504104607919) (lf 62127843434569) (lf 70927023743041)) (node (lf 84628054144109948558278664) (lf 66524279119897) (lf 15101272265) (lf 3473689)) (node (lf 88521357631633) (lf 139100905971869) (lf 2023663) (lf 3391821))) (node (node (node (lf 1122313) (lf 16912449540) (lf 1122313) (lf 1122313)) (lf 8707655931444491223180) (lf 1044949476249731208) (lf 17114800375)) (node (node (lf 82209907429028706310520840) (lf 1144019866924613666) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 102816619602099) (lf 123709085573321) (lf 141304358969585)) (node (lf 12483526811) (lf 106115288703145) (lf 68725718556749) (lf 3391789)) (node (lf 123705863905425) (lf 69823216672815) (lf 15638012073) (lf 3408225))) (node (node (node (lf 13490135177) (lf 9663954960) (lf 13490135177) (lf 13490135177)) (lf 8781442908838841073806) (lf 100344827939109294114897932) (lf 141303956185273)) (node (node (lf 7674638256168252850312) (lf 16107044898) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9002857885867424759972) (lf 8855446076609906933904) (lf 9482770506747171700928)) (node (lf 86441664369572614550798350) (lf 105015911211163) (lf 15101321423) (lf 3359031)) (node (lf 99517413531813) (lf 105015642808479) (lf 138554371571884) (lf 3309935))) (node (node (node (lf 42334217674757) (lf 864777994168975390) (lf 42334217674757) (lf 42334217674757)) (lf 62125695672361) (lf 6375989319) (lf 9445872510601273245884)) (node (lf 12080873621) (lf 1515577) (lf 1777815) (lf 3293453)) (node (lf 35736342749209) (lf 68723839311901) (lf 106390194929471083827036192) (lf 3522881)) (node (lf 89462576903014139050622984) (lf 141300197744817) (lf 1974385) (lf 3473785)))) (node (node (node (node (lf 4630618117) (lf 11677319172) (lf 4630618117) (lf 4630618117)) (lf 59927477723149) (lf 21878128711) (lf 68727597867061)) (node (node (lf 10671497359) (lf 900819985864507426) (lf 10671497359) (lf 10671497359)) (lf 132503030833321) (lf 62127843434513) (lf 70926889590849)) (node (lf 84628054252200188107194376) (lf 66524279021593) (lf 14564270233) (lf 3359007)) (node (lf 106113677910169) (lf 35738356244511) (lf 1908841) (lf 3457359))) (node (node (node (lf 22541666164741) (lf 95669054717996) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 22146564172) (lf 16712130743)) (node (node (lf 114908697059469) (lf 13422362658) (lf 114908697059469) (lf 114908697059469)) (lf 93089501971846011145191444) (lf 123709085573265) (lf 141304358904001)) (node (lf 51129237069837) (lf 136901614280873) (lf 12839492372788570325020) (lf 3522861)) (node (lf 8265006124671624773784) (lf 106115691405487) (lf 1941613) (lf 3514795))) (node (node (node (lf 110512261177481) (lf 819738698689298456) (lf 110512261177481) (lf 110512261177481)) (lf 26941189365801) (lf 14027432077) (lf 9445854497302812229816)) (node (node (lf 29139004497941) (lf 1117024657037197346) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 5973385285) (lf 3391749)) (node (lf 122606352326799) (lf 1548349) (lf 123710025097375) (lf 3506487)) (node (lf 30239724216359) (lf 9371810785588751548574) (lf 62129856700463) (lf 3457393))) (node (node (node (lf 9887797121270329483268) (lf 1116979577059819550) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416572945) (lf 6375989263) (lf 141304358756543)) (node (lf 152835740385303) (lf 66524279136309) (lf 135254830153878) (lf 3375377)) (node (lf 53330676293663) (lf 95509714830349899919622172) (lf 141302345474209) (lf 3211591)) (node (lf 89464347826477860678582280) (lf 7121298999747529801888) (lf 111225344864161882050265136) (lf 3219847)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12885426180) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 90673421238057828838834188) (lf 99135754527527676485877828) (lf 139104933028021)) (node (node (lf 11745353871) (lf 1116992771199516706) (lf 11745353871) (lf 11745353871)) (lf 106114751733905) (lf 62128917192781) (lf 70926621089889)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 1117015867454455960) (lf 3211559)) (node (lf 123708011454623) (lf 69823350956087) (lf 66527500509225) (lf 3277139))) (node (node (node (lf 40133852274697) (lf 138552156323916) (lf 40133852274697) (lf 40133852274697)) (lf 91277957880799342247591950) (lf 6241787981) (lf 2039929)) (node (node (lf 88520417976457) (lf 13690830882) (lf 88520417976457) (lf 88520417976457)) (lf 99517816152213) (lf 114912724066449) (lf 141304224751809)) (node (lf 8117288054694580748428) (lf 136902151184537) (lf 139103053652125) (lf 3457327)) (node (lf 352291) (lf 106115691372703) (lf 1639371844329504812) (lf 3228003))) (node (node (node (lf 15944059559941) (lf 1008889885857431576) (lf 15944059559941) (lf 15944059559941)) (lf 35737416622121) (lf 14832738445) (lf 2056315)) (node (lf 46732801155093) (lf 93696104730989123407757334) (lf 7852499029) (lf 3457285)) (node (lf 8191210140627843104918) (lf 68723839311931) (lf 17114587295) (lf 3244349)) (node (lf 12282306727) (lf 96718788228421268288241712) (lf 16175194319) (lf 3178869))) (node (node (node (lf 112711552868493) (lf 918826688060915746) (lf 112711552868493) (lf 112711552868493)) (lf 97318524526761) (lf 16040730831) (lf 70927023841401)) (node (lf 12282175639) (lf 31339772715033) (lf 53332287332377) (lf 3490065)) (node (lf 35736342732817) (lf 139100906021021) (lf 9445746397716005191840) (lf 3424585)) (node (lf 6789194545579406164104) (lf 9445602263833815416992) (lf 141303419363505) (lf 3441023)))) (node (node (node (node (lf 1237135) (lf 688132) (lf 1237135) (lf 1237135)) (lf 130303739125901) (lf 99135754527527676485877768) (lf 2023543)) (node (node (lf 927837191354318991) (lf 12885426210) (lf 927837191354318991) (lf 927837191354318991)) (lf 7084346957107568115856) (lf 53331750363153) (lf 141304359002361)) (node (lf 1269787) (lf 136902151184567) (lf 53332555767837) (lf 3457321)) (node (lf 106113677893777) (lf 34638576148527) (lf 16175145161) (lf 3244381))) (node (node (node (lf 10268844169) (lf 864770297587580944) (lf 10268844169) (lf 10268844169)) (lf 131404458762415) (lf 5167947789) (lf 113643749955258445950812216)) (node (node (lf 6493974569610265067656) (lf 15033172002) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 134702591025317) (lf 132506252353737) (lf 141303956250849)) (node (lf 1302559) (lf 67624059232283) (lf 69825498701903) (lf 3424565)) (node (lf 24741763391493) (lf 140200686117023) (lf 132507057627309) (lf 3178861))) (node (node (node (lf 42333143965709) (lf 1143997876691812376) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446959) (lf 5436465223) (lf 17047707834)) (node (lf 46732801122309) (lf 9076653869361651925158) (lf 7852433429) (lf 3547567)) (node (lf 18144022470673) (lf 35738221977629) (lf 106390194929471084095537232) (lf 3408193)) (node (lf 12282355879) (lf 96718788228420168508112928) (lf 17114718415) (lf 3375481))) (node (node (node (lf 112161730035853) (lf 1116985074618007586) (lf 112161730035853) (lf 112161730035853)) (lf 106114751783081) (lf 16040714383) (lf 70927023808625)) (node (lf 1302679) (lf 35737953542169) (lf 66526963769417) (lf 3326231)) (node (lf 53328528744465) (lf 106115557073053) (lf 2900002) (lf 3162443)) (node (lf 8560118009301034123400) (lf 46734143692805) (lf 9445818464107210014928) (lf 10469212164))))))
set_option maxRecDepth 524288 in
private def p28562 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23ae08780ad0e0b23ac3824a39956a043a3c5ca390c111b6622386d90f152afe2108915802e24543ba4abd8e8e1c0255dc7a70ad12ae625684b908652ade2e48480956b236c2104ab38126031a558c37d07ed2abe2a78480955b01cc0644aab83562aa614b80c6954f024c2194aa5856a2a8e49e87028da3236c08746cf8da21b3c00b4aa1803e006c0634a9f824e05523bcc7d10ef1261e4c3810e953b245c4974a9b8dbe1c2a54cc0fd12a92a5e2058422952b05f40864a93813a0922548c7af0e11296625c8a58951f0dfc1fa4a8d8d0e172c2f94a8b84c2020c0554a89802e2454381492192421de2543c6d90e0e043252bc687073a295c1ee4a8580ee29fa541c91d0e3508e64f38238930f0f7447c87048e7b261c39e4a81888e1bc43f88786938b1eb44e2883294ff024413d80c294eb29d40f841bd837a0d7415a495d92ba1c7253ec6b50c9d29ee20d8a7992be17ca53bc073017d29d639e87f10e3529ce49181ee8e3f1f4438f46d58daa1c74003c1ef000e07a2538c32514df03dc08d4a6d935617ca535c6b10a9a15ea534c4390be5299e361864e94cb114421240038152000c05546f78d6a14d42be46db8dee07c436d872094c71b0c19b864e94c312cc253843294bf1d2c3f287f694bb23b40564a5b89662966299857c94af19ac3f9c7f30eb9295625584b7086512be25784bb0865294e212897d08aa0302528c3bb0491293e2d2833503fd293619781c70401292e3f387cf0be5292607b89fc948f0b8449b8a45875a0aa2521c075124d290603b8a3f853a12f40644a3d933a156a51dc077146528e625b8453084d28de25b8927146b11542134a338522249a518c091050a25cc22780c6945f09fc516c1d303fd28ae4ef8644945311242144a278c5213ba512c0e10361288e102807904512886299845a943f01dc14680c2943b18c42c64a1b86ba084250cc29b03fd285e36a8704942b0e2c1244a13921e159a508c29d0962031a1a2c3450555283e0e981f6941b04044d04a0b8bae180a504c5bf08b5281e19c8118940b0a3c0fd4a038a662562500c533027927fe2c281f693fb0ed417149fb936608ca4fcc62d0b1927de0ce811c93eb14f4240470f8e1e1fd43d249f3842a27c62fa87278e4e1f2e3f887ca92030d8c1ef8901042127be39882328fbf1f7c3a3c7f50e8d27b61d689eb854e0b7a4f4c23713cf267c38c47318e621fd439249e185062782389c6db0e251e66368879909c12796063844f017d278e14089e183a607ea4efc6df0fd52776285811a93b7024c14b89d9835612bc06349d78672046a4eac3990465274e2dd890a93a30a6c30449cf8c8a26242b449cd8e121ebc3f449cb8356272614b80c8938f1bdc4e2c7af0fa526164c283d8938312bc0d389c093871f943a549c1812a031a4dfc0a9137b1b6c37b49bb8faa17ca4dcc645136f25a43e649b5846e26ce4cf86ee8fc71bcc37a86d50db21f8c3d589a293631a6c32249af8be61f3c3b149ad8ad217d44d5c7ab0f9f1f443e749a9864607642d281fc934f02542f18480934b169c21549a389ea1a5c2b484d70c89268604881dd00491cde36c8736933f1fd4398499d87720b8a3fcc6df0ff1266e1198711028d26660f18024929706944a549978d360e641ee499583520c7408d49938d1618343224991834a044a4c5c49d0d2e262c2b3498f8a3e1f8632284e10fc21fc43cc498d8a86159a4c5c643131325a43d449878fe21f821b9c3730411261636f876693071a5c2fa49818dbe1cea4bfc5f50fab1b7c3ea497d881610924bdc37905990b5e16b86db0e9d25e64b486f292ef13d434b86110c8925d61ca869d07b925ce0488285017d25c626f86448e231cdc3e8871092df15a44b6c76512d71ebc3d649698fca1f8a4a3c737128e0f724b3c0bf08f203224b2c329023b0474273811292c717cc4b0c7310fea1f2246cc8d90e3d257e3bb895d8fca1f324adc3870c2e199a402c001100925660d084bb0af9255e14c81fe92ab0edc17149538666046a4a8c5a7129f102c213494d875e09e4102824486ef1ac42a48576826f04f409b83770251252e28883370235252637a89478fa21d8a4a2c7f50e1d250e286842286eb04dc09e83750251250610d8206927f05ec1af83d9056a1d7c49ec7f10e7924ee2d58939885210ac224840a926f075c1714935815624ce23986ef12631fd43c640a587fa016c21088ed014924be0518465015924b60d1813c9257159c47980aa92530c2c01581f0924f032400c80c4924b23ec1ef49238e3e24863e887e6923f09c4469491d8fe21c9a48dc059123302b448bc0170de224563f886ce922707640ff49118e421dee3d7877a921f1b7c3d8490d91ce02aa485c5d50d4217fa484c7d10de9241e27f8485084124162d085d90506180a481c3db12031c9c3f8875e91ff033408748fd87ba23ee38e88f98fca1d8247bc041084d23d6287842491e71bd43e887aa91e3158c230856891df02ac20d88ed8eee23ae3f286f291d3167c21148e78de623963f2871c8fe71fd43f9472b8db21caa471c7050fca1ea2470c4210f52237e3f287768c0b18242c0860491bb170411648db8ef223663e8870691af092446ac3af040d234e2fa84630bd92346146822904120244012483384be20c62e785f2905f20c4135825f105d20c641982551061) (q (ReplayFast.packedGroup 6 0x1b4e369801690db201443648d180822342597c277165d2a6e18c8a9a972706a45c94b47811e2d1a5b3c31916cd28f618f8a3c945b09dc5164521892e14824c5c59113152cf63148b3c94cb112c532499782de265a4bac16f12e924a6137892892b306844ac404b8b42012a0dec2fd037928de0218a3694930c745244b9d85162e725cac03f17292d6625c8b5895db0c9c5764b4f86522d3a569c29115a52b860c78ae09757129c55741d98646076257bc5a115ed23d602388f493db0c4c4f649e38082278a4edc04113b507460da81d0838b06cc0e2493b8a1a24ea5d4c0f917492e9e1dc85e495132a2408741538776054a5d2c50f02351ebe3d785689747258411a4ba189ce10a2382c70501551e6e270844717421e6a4dac777084122ae57d88aa8f9726d40554787888e17d43e5878697431f943c44b9f83ae2da44aa809e973b071c1bc822c97370b8c5ccca4505c12b564b585688eef2b543bb49ff93fe08025cbc1e100492e5607b89a0972712ec285811b022a0ca4073807512b20fac0644b918a1e2db25c7c6c516b52e362d885f4971702040604b898d82181a3c5c4bd0b3e1e2a5c3c0ab11e615824d2c507134929de13c8a768e3b2e1405380158de61f9438e877703e200542104b85801a003c5c1c1f1170324442104b7f8a9603fc56f4a77866a169451648ed8026002c4764709851a29da16bc2d70e111b5e36b801696fb078c31682e2950f194432986b30c391bd654386f4929325241ef4b7b881610a25bcc7550ebd115e25d854b011e15d422b80c096af152c5ab4b778b7e24125bac54916a92dce07d832102352dc63b383dc96df141c259842a96db167c5b64a598d7e29625b6c4b508552a6e2d2862f0ca204045b347b18f622a6c0874b6b862a0b8a5b4c1d700492d9e4d482b903b12d961478b188fe30e0c29b813c8eab1fc43aa4b638a62170422d49598a6625645b0c4e30af12d7e38f87aa86e7089c1b9822c96bb18b44fe40a3815610ec0514b5b8b4218225acc5310b76116a5a1c0e90c3e13ba0c5c18b16852d5e299818b0ae928f631784ef12aa28f25aac57b160a15da5a9c6c10c112a7e2a58197168605641d88a9e96a31c6c0f847f387ba1fcc3344aed85162bb2598c3370d82167432943778a1606a4358854916620dda5a7c19b01c2045a5a6c55716912d2e358850714b7068c52d4b49877e05625a3c1930976152c493815902aa01d45a2c3b1024d2d0e28384b30a66152c2ba4b418bca16324adc5bb12b52cfe284854b09dd2cf62a4850909dd2cee2d08b39853207e259bc3b702b12cd602a89269667152c0ac4b31889615ea597c2e304860b9418a820505512cb62848652965716844c04b298a1a194a58ec50b16392c9e37987e50eee1062592c55102b12c8e24f856096430c6c1714b1f8a0e2c762a484ee8e7f1f9439f4b1b86fe04e258cc5a1162f076c0ff4b1584c217342f94b13876a0eb41044b11866e2bca587c62b09dd2a0654080ac961b1afc2ce860896171a740c185f5161311140564b078a1e011c2154b05889610ca4c5c4ff13152c0e21787830f2b1f6c3ca84ca941f09dc5074b01894202b24d2c0490966269257fc02d0942015c476c8ed01592bf6476800291f308f421880b111f122ee21888ba95f7000440e4a5d94ba107a4e8c4bd13a12be6246818301512bde14185d915eb1804226860695df108448881ea95db071c0fc41d98c5a0764170404b83b6012c50c48ed91da10824c0c63503c61632052c495005a029247cc14d013d226657682e7113e226400081b5036e2bdc0ed88f9103a204c31a8101126e1634170838b0b9217542ec8829101e2bbc4648af50c9a194c3fe84f10a12143417f8821103220440c084850d1214fc15c898095df040444f82e7061a0c043fe8aef102126060fc8567049a1ec44c0823495ef226400085d703b623e42c6863510252bbe02282a7004a07f41e8814d056e044a47cc2e705e60bd43fe8af31191226657788c905ce2bd43fe82f305fe20e4449888b0c56076406a81010c9a194c17182e10c16185c27885090a1a0e2c15382b9119622fc457889903f2060434a851d07fe0d5c12684e107b623e43cd4af585ce2bce288862b0ca52bc6317865295df0b9c18682f506021ff444981d90c6a03ec17082e3008a222c2c681ff03fa009415b85d90bae0a6c04f814d02252bb657688c910f60c2c44f4aed85ce18ac44f86530a221ff4184887b901621ea464c8c910b30004412480b8002202a3fec85900021ff244fc89f102f000440b4ac986a22b22575c3dd1292000a3c7c4730ec61f443c74aaf81322aba3a5c74b0fca1cd2574c185159d2a4e2ee8a9295cf074c04b82488f5f23cc05647ad8f5e1eb42b34ae582ce0f72571c1d301360922570c0f115bf0eec56ec09702b11f7e3ef864295b711dc2194ad980ea10ca56bc7df05a52b563f287a90ad12b4e0cf8aac91b7236c20e49ad9222107a290c5b10a4226b253cca79083d2b461ce83dc81e703cc0894a4d851a2932567c0e1022524c623989310f4912a625a84a908652b362b3896d07b926160bd835f130925764ae81f0930b159c4c287b0959723640874ac98eba0f623f5c9ab0be11d1625884bd08651b7e3f582b10dbe1d12563c9b70bd52b1602e8210958705d429285628efb1b7c3be4ac184e6) (ReplayFast.packedGroup 6 0x20242a4857b09ca19cc4028399105300042f0880e900f19f41ce8806901300044144803895e0004641850b16aa152c2a484eb007e030408a811b0122039c18b880302c20e641ce882c9007200c1cb8808990700043fe81730ffd3206257850918051cf627e873c98ff142435a857c8fbf06d40dc82f518ca18843ef4bd5836e06d45ea4c7d88be10724d1c7210e4625ac4ef89a298f706dc0d985b5042931e623d858c849709241258279040d31de352866698eb279c0f44c738b9e08da4f9c26d036e06cc2da806113e51b7e36f864492270c6c489473d8c22191439e8c7089631abc2ea8af50c0e12c42194c71836606e406b82b298db28a4636843298df18ac2868c6d89de11d42154c6b808631a6514842b095610ca633c541029131961cb862105a5027604e83bb02b11f2e04385cf036a06dc3e54c63810e06d40db823698c313d434b856887070e0c1c0807e98af169c62b499581ee265262fc5bb0d76181262ec3bd0bc2092262dc31f076e03f45be4bf9897a2fe262bc29718ad316614b83350b4a2c5e0208b1697ff12f45ff4c57946e10ca62ac31b03ae2a62629c4b30845310662081fc98a326ac2b34c4f8532168457a4c4d8b4a189c3294c4b83120fba496c37f125931261de8248970b0ccc0228c3e802b2e1400a80ac988f09940f8497b864e071c4bd4c2d81ee046250cc5a114312aa60208aa891db1ae433346ed8dda1bf2474c0e918591b6e36d80ac896b12d447447ef82fa0c3428288ed021e2f9c383800f0fdd26be4d783de988b034c183810e988707f40ff8c418516072a470c8e10ac130fe14c8b18987b18343f044bf8b3e12fc3044c3b808a07fa534ca690bd930e62a486ad0af530de2d8868b0f0d30d60708bba986712e42988c318d721eea617c4fd061e043a616c081004930ae31784ee985326f40554c278342290a612ca1712d225c216bc16507520b5c0824c2381f2308a11ec23d0049308e01f8b9292a701144a94bf18d8a12e45f84c218d8a12e429981a30f752c6e0398b1a955b06645564c1f86722d9260ec11b0232066c07349d78a22275a60dc97f0e45257e210895f0bdd0806100801d03f1306628e860d0f312ac60d283290d762ac249fc611127d305e0cc8a42977306645dc4c158e6e1eaa609c03f034a031a608c08304b202aa5f0cbe109c1303e28e860d157530363d8856681eb03d45a64c0b877e0fca540c0610b6a2a024b8c971021d302608784df0c7d27a64f481ee980f00fc0d28a30939f13d426a84db139d2d06314864a95f71a6c27a84d909be15a44c489b08cab19342728654917722ec21949b7853a067c06240d181a22ff45e749438b46250a45dcafb1175191e0d380f90a1600fc08d862b17f62d8459e84090a66256403a8a590dee191c22d89270182171413d8021168118f64db863c96a31b3c5a84c058b7e0a4c302434d8cc60d340944c0383561b0c2be4c01813e0092567c199159d248e49181f097ff0a740ed85a100822f5c4ab81fb039629042df83ed0c092ff63cc870296af142c5ab4bfb80862f6a5fccbc7053a11645a94bf789fa2f3a5b1c07716c52fd603b892696c303e40d3803f023603e40d3803f06622d82504c53314112fce3628bf183560a745e384590c092f0e2848bc297df17643014bed839607ea5f5c59d03b62744020829b163216fc0fd832f03952f260cf8bc897af0a741938bd696a716745a94be9805e043a5f3c031061a28e25f2c59d0c99298e285862b14c52f8e25a859f13a52f863bc842097bf038407c8bba88af065422b4bdd811e061c0604bdb8a1a168c5144bd981f200fc4a54bd780822c625eac3930465294604b8a5097a7025c0124bd181fe2cfa5e7c0d1021d2f360ed802497970d341044bc980ea2f1e25e829d124d2f1633d8aba8b371ef42cd4bc3866a1b0c3294bc182fa016413488ea941301e45044bb980ea2ee25dfc4bb12b12ef635e84b9053216ec5ad4a4596fa29140ec4bbb8a220cc408b4bb9897a0a6c4934bb7884224844d84bb58a3e2aee3cc8aba829f076c07c8045004a18ac28885a506722c3c0ff858d023609040a780b1013d2ece18589b092cb066c4b24bb181f2144458783310a7a045c0ad8560945328a42154baf88a2112c47a4bad8d1e19125b0c0e7022914562d180470a2a10a2585c04101f2069c537c32d02351fd603381bf0d9d1fbe48480ac8fdb006400e82468fcb12fc47447db8a6a0e2409d47d981d6042a3e8c0f90049130628384c1008610923e2c6990c891eee5b0857c8987167c26184268f73060c13780ac8f6f023c5a646d78dae13822d5c50d0b5610a23dac15b02351ece13a8b0a8f47139421447a18a1629ba3adca910ef6042c26e84208dd31d6c37446ff8eb61bfa3c1c7a30f051db63d1876c8dcf1e8c37347738f461dca3cec7a30f411e4e3e287928ed71f143b546ed8f8a1bb23b8c7c50ee11e363ed878c8ed31f6c3b446e18fb61b823c4c7ef0f1110be3f7842e8f0b1fb43c247818fda1e0236ec7ed0db91e5e3f687d88e1b1fb438646d78fa21b5a369c7e50da511ce3fa84728aff1eec2bf47938f7215fa3c6c7b70afd1e263da857e8f0b1ecc2bf44e18f3a1382265c79709951e063c984ca88e71e3423944478f12111a217c781085d1e0e3c2842e8eff1e0c21746dd8efe10ba00bc6dd002d))) (q (q (ReplayFast.packedGroup 6 0x93449380c30356010440b825710150e3e257800108662fcc40b838f049a094412b8927101a202c2df804116b6168406185710ada180c00f85ed8b0e13ba1c7c4af08662fcc40b80010bda1a3c1c7880d052a16fc49386050cea1ae464088268d1f1ca439288e5133e32221c7c4af036e06cc0008213071e0d94356882703421a3a2f6c4af08662fcc40b8001103a06dc0d9808f100a0e6441687330e6e24743b185ed124e0a544068213071e0d9435688270d1f14cc61845ed895e00040ad81a7034202c43fe86ad071e20342df8605161a19d45aa8824871f06dc0d98363042504b62578055000225fc40b8b8b14660654402812d0e32267c1c7809301222074416880e871f04b438f87630e32267c38d891d1466065440281a10d5a069c3fe815b00aa12bc4bf8817171600042f68827041e1a3c219856b00d220345d28c8b101e202c0f08731061220541aa838e974b06dc0da8399046a29ae2e485cd0902153440447318bc609ec53f82050fd91a3e0008431117620b4645880f10160784184838f069e0d8c1aa880d102a09ec2e0820504510e3e0db81b30002084c1ea880d07160e3c13d8243040a2052096ca3303421ab40d387fd00aa12bc4bf88171716083c0db81b3000204b4535880d00d20d8c2b582130e623222096ca33032a20140d086ad034e1ff40ad8055095e25fc40b8b8b000217b4413820f036e06cc0408093012210cc407853119120e6439c87330e6e1c4c48e8763174a216428486b50ae614f40a3812d04260f5440685c10d1d2e9634c8b55861a0f72519c055095e25fc40b8b8b000217b4413820f1466201c0608093086620742988c8918fe1cec41287d50d32234c2c78591174928ce02a84af12fe205c5c581b7036a1c644cf8a33101601046458b550182201404089d494671c8c3ea8055095e25fc40b8b8b000217b4413820f146619d435a88250b26247c2fa881d0876321e218856a94671c843bd8055095e00042f688270f7614c4219856b0816024c21d843f0a8e1304060857b1032009c2788595084125fe00085ed104e12bc02a81ab0d7a249c148880d0f7614c429a856b00d21ab22f6c4af00aa00042f6880d12fe205c0d58a3292ff00042f6880d041e12bc02a8693171625fc21888bb190e201c6448a7f0e76203c3ea85cf11a617c42c784871749321e2578b8b00021c64391899f0faa323c46980410086202c2ca881892ff01542578b8b0d2600042f6880d041e10cc2b580930876320449380c1051a010c403880b10321c8c2ca897e9903056c0d381a10ffa1ab41b38a6b0e3e1d8c1ed880307bd2e2e138825f192129ae257880701860a34643880a8bdb083c2578055036e06cc2f6881704d60d9410987290e4a23944cf8807191210cc2b5809300d203040d086ac8bdb083c2578055036a06cc00081ab124e093414b880b0bda10cc2b58093087610fc0608027008620642ca81eb0e421c8c3bd87d5084217d4278867914d620222f6c4af0356249c14b880b00020a14407824d036e06d40d984311176173c6498c810f76209433a85930bda1f343e488e5133e07ac11b80271715324e0db81b50366000429984510d5a1304611836d10321ff4109803b0b2a1ca447281ea841f12bc00085af088a15ac107881703560f5c2db8a3b104e208c2d9880c8b6f0a74362860487af1af429887ba841f11142d7805501420004107806f0dc61ba43e185b70b720f5c138825f192532560208b32992712bc648c80b191701040008b33101d0f5e36e856b000220343498001103e0f5c64487210e462a443ea8c8f00320104021803f0ffe202c40c87fd0b2a121c27d88331916203a647c4af000229fc5aa880f105a20121ebc4af00021cd439b88e50ec6201c53f8b55101e20141cc8c8d0812116c29986ad06ce1a3c1eb4c8d836a06cc0008b6f17b626942c7882510160c2c0f44c8b895e29fc13d8027018a056c0d08bcf0d5931ce0db81b518e5083e222856b00aa0834107871f0e6e322621884af000222ec4038b55100a20b440780911666030440581a70ffa321e1848c85836a06cc00081e703d200ec2c78ba59032141c2154b55811e06540604b3381220a04061482d836e06d440dc399011208ca403c1b50366009c02087ff03ce202a2b5c0011035083e3b1820d041e16bc02a856b0d1f12bc00087ff0d1e200c0608091011e20141cc880e90070b9c0d38195100a1ff41ce830d0612202442c880b0d521424626468f8ffe0b9c000868f02b6069c1ed86750ffa0c3418482f310b2202c40985090b4a2bc2347c4af0d1e0304400c08f10091ffe020803f10160c243fe468f895e1a3c33a83db02c2059c356853308b61ff401f80c1003e2e94204468f80021eec29985310d461ab40b083db0cfa1a3c40485490af6142441246ad80021ffa351c001104d15ae2188763041a083c25780010ad60f5c1ea867502b61eec2998c830a162d542a5854916c2201440481610d0620022b5c763041a083c02a86a302b60f7c33a8195071616bc257880507320e74404856b08b615242b98507081115ae2b58631105219ca351c20d041e015440186a3100e2022351c0010d5a1a8c41385b31045201e1c584af073a201404780c100362cca401c4310ec612bc3dd85330a62200c1ef838b095e201c04780ff1665201e1c58001100e) (ReplayFast.packedGroup 6 0x2074404880f0d121fe21aac0010b1e16744d8882486831d141e981b5036600040f381ed049a095c131858f0b2e249c407880d10b2061c2ec8249048e181c2c682050d4e18b41e7412b825a00044108123007e1ff40c0804310321404020880b0ffe007400c8027025e208c3a283d300aa02840da81b302560d541a0880d052a249c49284330ad6175c64c84810f561c7c0f38257035e0544549880e924b000440681810a0206d40d9843500de16fc37187690e42079c0f682570b1e2fbc407476995222f3c3c043418ffe098c1b18925100d048e000812f10461d14096882100aa329c091817b06aa0d04402808f01860304126829505360634406880b0ffa01a41b183090ad60f7c2188765103a25ac478870d8a3e207a1aac0010d361a543448859104e20242ce890b0b7616f42b5806910190d060008055025e208c3a28947101e0e640968821024605ec0db81b90e1a0b9c3b4880b04ae0c2c17e82f10612216440888130ffa078c07b862d05c20a9c40a835502420f6c5bc83408ed3076c50c470d8002015409788230e8a251c4078399027e04b4410812302f604ac65383d30e1a202c0ed829b0b42286406480c3035e024c1968111103a20442158cb9103212144c2470d8732000412b87f907ba20743b2843112d632642b541238002015409788230e8a251c407812d10421ab4091880b04ae2f744028acf02de1c343b4840510392b3e00082e705fa0bc4184881110261ff407b8ace928f024414480c28ff3095c20247698e1a048c40586ad025a00044108ca7025e208c3a280550862024c2b580c3018232641268289030e0664487880f100a1ff43b3839906120f72386c12d0002208409788230e8a1a6c34a868910b2209c404859d0baa242c2dd8433012619a62a98480867f270c16841238d5a000409788230e8a04b441080550142076c14d85a11432322c06480c305ce056c0c3808101262014219881d0a8210d403686e30e1a048c33a869b17d62162091c399036e06d4000840504a220342df86030b92175411d88090e721cec39b87130ff21d8c0a3866907b20cfc09144058732251c416412f825a00044108055014204bc0ad818102f605bc3fe8805007e023c0788ca7017e0304126848314aa20642028c9d10151016356869d0b2a327c65687210e461dec3ea85f30bea25ac2028445190d10160008433103a10d403686e50ed2101264fc00105ce0bf45748810825f04b400088210d3a06dc0dc8c9f05ce1ffc6538ca5101609c4184830b05fa0bc43fe88591022204c0f180f70c5a2df41708acf07160a9c356881506aa0f6c3b2875f12d61d5464c83410ad604bc21888f11039329609680011042327c3ff8ca705ce1a740db81b503b6329420b81ff0502203c65788590f5a00940748cb11966163465a85df103a122c65c85670f561cdc4168235100a0e4c07e88129973150465bcc9d100932d634e85e7036e06d440485e5073610c411a856b0e7225ac64c4cb3836e06d40dc80010c3e189c316880910260e6c11a874b05b132c62e485cd0b1a189c40447ad8002024c3d6881c995f000464f82e70ffe076c0968821082e07fc140880f03fa0a340e5880d194a329c34e830d05ea1ff440980f7159e1ab4034856b0862207401287ad891602040478c73100a1ce42a087ac882f1ffc0ed8ca505ce1a740db81b50002163c2c185a70b4a2064412849d061a0bd43fe8813172a03dc5b48937101e0204049838b0466105c40e4ca585ce0004126826b162e07dc40685a5038e20941808810993f04b40008821194a1ff401f8ca7193d32b61388c8e995706d40d9827103d132a6218881c994f13c4000881f09e613d440c885918d3168c6344ca5825a00044108ca509ee207a652c12d0002208464fca0d193d328e1408248994317844044a0d921e1d9c3d489c30f561c7c0da81b9000231ac405804103b632744028a0d04be203c048802501d20404409839505a1283634e800107ba25d41cc8813141a203a635c1b50366000413881e9191e163c2c9881918d6143442c4c9f825a0004410869d193215ac218881d0916159c2a08805193a202c1388c910b2a164c40c8bfb10b1327604780411937076c64b4c998876110c2b44c9781fe0092649c1b7036a251c11a481b836e06d412f881a882f2584419440588d211b420b855f09aa1012648c48b036a06cc0f487210e4625ac3ea856708da17ca647c1b5036616540f44c898d3625bc4cb4c81982a08ea5a0c511168130c60b48685100a2d344044ba58b2a06d40d9825b03d61c8438c877b133e107c2358c72971716540da81b304b607ac39087190ef6267c21f856b086222ec0448c7281eb31cc2f980890d0a201407a880895df00ec5774b8194261c2a5aacc2308652bd62cb81e88def142437b4a338d7a25fe29a8578887f10ec21f84208ed71f542f744cb8002107c20d84fb080a1dac26548d9881e1dc4265456f970207b2157c73f055d083e2b7845a825b12bc02a81b5036600040968823041e322c407880b03c202442ec82890492249c061838b02b606ac0d381a1004e010c40b87fd0d5a20643ff85710866207c20484fb16b22f3c4138707142e0d9c38f876107b207b433a858f15e90e3e46c81ec841f01541078001025a208c1c78731812612bc347c5d70ae3151c240456d895e)) (q (ReplayFast.packedGroup 6 0x44108055007a1ff40d2803f12e6203c036880b170a076c14b833318b227244118967017e27fc58b882509061a5c219881d160a007c2c7844d0b9e044c07a8255101a071c073837f16360fbc114834711a103d64b18bea80db000401e87fd007e01ac40b8055034a25cc40781b5036601b440c8a550bd2249c0608825049a0a744118beb0b2631d2036c001007a1ff401f806b102e01540d28973101e04b4410806d049a0a74411849d0b2a323c38c8723133e1f545f585eb0ad610c440e85cf01e917ae01f806b102e04b40008821088a17d434b8859071f03e44a5406d8002249c4b380bf0e8a2074040882304b631cc4f38c8e807b01ac40b812d0002208402a81b5036601b440682910f16208c3c08ca7007a024c4b380c302b6295440c85eb101600ec2ca838f025517ae000878100aa01ac40b806d101a0a4401e80930186295440c8967033e1ab40ad84310ad604b44108ca70f16208c0ed8c59004a209407486970b2232643d4806f942e25a408486450196033c305897b102100f6096800110421e04653805500d6205c036880d0f16208c14880a10866207421a848b00de1b8c37286e90f2e1b843e18aa70ed2202c0ed8c591972209434b85670f561ea43e78a1712d200f440c85911316191431289c912e611344078b9d0b9e17aa312c5910f9e10d4000880d0522064c4028625089a02cc5ce812f0bd720442f5860f0b71189639b81b7036a030c64580810b9e08ec1d583a50c4900f640580a10002104462b803d02551da61488aa700021e2c411848b194e2fb40cf86ad0ed2206452a85e914fe209440786970b26096c6484769836a06cc01d85950ed21c840f64bed800228ec4b98a55101e2f5e40c8ac380762e92553c15b02d220044f2478180020154096882100d6205c036880d0f16208c05081b50366009c02080430032006c40588190a0212742ca81ed0e422a443bd896b087e108420f856b00de10c4371881d08ce1e0426e84d5021e157c0ad8c308f170a440da81b300021d14493815b0266202c106802700862064280812b0e0e1c7c0f6858f0b2e21645a986c10b7e181c2eb8432841b0a443a28927033e1ab40c98805036e06d40008ca714fe030c4078081012610cc40e8c0518be150433a86af104e202456183ab0ba23202099c74500822ffc55380c280db01ac40b8001041601b4405804103b60a5c098882317ae16845f64131800201ac40b8c59104a04b44108041194e0a5c02a8697026201a4061413180020244047880f100a09540b487ac80d30004035881718b2209452a88190b22120c09688210d2e0104653829703b6015405f815b033e1ab4034856b086222ec65c85670f561f3c09785f3041a17aa097c0010b92173c2e5880f18922022036c06b102e04b4000882100aa01b40ad817502d21ab4402808f0246208c133812f0906295440c85010076165464787210e461dec3ea843f083e15ac218881d174a11a440785f303c20a145288685194104be0358817025a00044108055036a06cc0608927004e010c14281e71032203c3908501093a16545d2877b087e2fba036c06b102e01540db81b5000204bc4c2806d0076206452a81330102024c048881d101e04c463982371046174414e859f09622022098c001025e01b401d881914aa17a44128133012610cc02a898500d6205c0da81b30e721cd44b588e5026207a45e38593104517a628685a3085504c6097800100da00ec40c8a550266023c402812d1042024c40e8541086601544c28ca700d6205c0cf80b10d5a04c44118c5f0f16209c33a8ac28263023c402812d00022084049881d0a82024440781b7036a06cc5f5848b0f5a1cd4399856111ca2474098413380aa261409680011042329c0358817036e06d40d980c301820a741428193033e208c40788050d5a01a42b58431103a122c2e78541011208dc39c87350e6625ac472891d0ace1584098c1e90bd204cc109406d80aa04bc4c2812d00022084653806b102e06d40d981e70e421c64548877b12d6267c087812b12e6203c09884830e8a2954411881917d601b45d2806917df321c40e4131800201ac40b805512e6203c098882317d60302095c001033e04ac3564beb800202040498c73103904c609680011042329c035881700aa06dc0da829d128e249c061880f0326067c0408093100a1ab411b881d0a8204c4549c4630ac126160008267049e208c4078745128d04be0358817036a06cc000802700862064097872103ce07b41268267049e163c2cb8823101e21643a285d9171104be09680011042010c40c85010032009c548877b12d6043c036812b979e207a036c06b102e04b4000882100aa0284356806d0ad610fc2ca882302471d144db406b825a00044108055014204bc41187450246009c02080430032007401f87ff101620643fe8501030204ac35683410e422a443bd896b021e01ac4068263124a01b4219856b090210ec221853d0ac101b60008431086a207403684850dc61e0426c84dd0ac2119c20c4925800217242ea85d91012203c34481878736324a035c1230ffe00fc3fe812d0002208402188190a0206040138055025e208c00c801d0082202c09586ad06821c84548810f021a1c8c4ef87450142082c14a806b124e1b8c0c3880501d61e0440984df06aa26042eb85d50bb2) (ReplayFast.packedGroup 6 0x10160db81b500020e643fc84050476202c12682510e721cd40ed81fb101a25ac39f81c70ac6204426b8c708c7300040a288190086120c2b584971046188e2cf894e828b0004248848517dd05060008ca7008600fc40c85010ff904fe000881f027e329c2798043103104fe0008145102604040f1813f100a0e6440f81b7036a06cc3118025004e010401f87ff10161ff412b81e70e421c64548896b133e0434087823309b205042b0462380020514409813f100a0e640db81b50102024c219881d0a8210bc2b387ab0e6e20b411d881b04ae17244118b2b101510be000869d10461d145534145827e20141cc8001103e06cc0a2824d04be094412b8823101a202c3a285a10082076c50c81fb194e0b9c0e38811085e1ff45568c1f0d5a209406e869b127d10be0da81b901d6035c167c2d1157a04220a2c13f100a0e64000881f036e06d40dc81450ffa0bcc27b80eb05a21d343a787470e6e2a444b5875d105a2f5411a810912ea207404085c909b2208c2b0874513e9051609f88050732000401f80f9194e051439c896b059e202c0ed8025012620740a78cb9104a1a6c2b342cf8e6e1d8c399891d0e6a239401e81b7036a06cc00082f103d231ac1ee858f104619d434a8745124a17fc41385af0b7a0854406414581f20e64000881f105a2f5440e8081086200942b581db0a36202c1788c8910b21444587853d0aa61584404890f0d122dc209fc001103e04fc0478c9d01fe202c12b8ad5059e204c1c986fd192e162c2c4842f0ffa188c4f7881d0aaa120427787450a22208c0a288248c4706d40d981b90e6a1cdc47289c30ec607a416882d307ba18e407686890c461bfc3ee442f811e000437e8c970b0a1624167881307262b5464e880b04ae06d40d9842f0e6a1cdc472876318d6079c1ee882300761d1440c8aa7129d10be1c98257027e000440f80a117aa27bc045881d0dd6155421784810e8a2954411881907f61f0a37ec001059e204c1c98ad5193a202c12b881f036e06d40dc80270086007401f880710321ff4390871909e62a443bd899f0e8e043c11a82d309ba172430f84210b1e1632167c00115aa32744058257011e04fc40f82cf03c6325c0138043007e201c40c87fd0e421c642798a910ef625ac4cf810f021a136426e80ef0ac2106437e87810ee2103a56acc9d1016023c00087ff05e2325c0f188129597204c17987fc882f0b9c20b8b1688831c84391896b0faa15a422085f4954f000434a86890d36209c40488590b7616744854a878bbe153424043d783560f5a392c5cf036e06cc10a87250e5e267c3ea8c7308ca17ba4f7c1b7036a08cc238823493931cb4392896b133e1e042af49bb88d6132a4cdc1b7036a06cc12781eb0e421c6c3bd891d042a10e421e8420931706042b44985995a16544dd872292e7121c27d8ac28e4f1c9c2f849618be62584639494b98f6125c2918ad50e5923465c081088f8706d40d985950a022bba3cbc1b7036a2e8c2f84781836e06d4236846f046d1da60db81b50e421c644b5899f046e119423785608e1f06d40d9803b159607b2371caa3021d1b861c98c9287c316740efc62b0a222a1a079c32101e505162c989a3195504ce0b181210263150c05a870f028904b60ef89fc816b1a144c6406b87da181a034c745053a317a01ec12d00aa06dc0da8001104201ac40b803d05ce01a402080430032007400d803f101620643fe8501061e0bdc18188591026204462d862d16fa0b8440289ed13fa0e2c1dc8b1302d2205440788090dc6150c4118745053a048c2ce86c1124e1ab42c6864d07c204842eb82b9044620744068089049e266a034c03d05ce01ac40b812d0002208402a81b7036a06cc03488230e8a0a740998947124e030c405880f034a067c0408093003e1ff43568433061e0bdc1068c5f10b2204c406882716a62df44c2836d0b5e0e2c4f7821280d300f4173806b102e04b4000882100aa01a405a88250dc21ff418783071016204414b89ff026217aa370c001104a1a5c2f382e7034a25cc370811b09ca143c40c849d0b221ba440585ad05f2204c0f1898105c6009423f8ba68dd300044b9880f03b60a5c012896701ea173c40e46e1834a000400f80f7017e204c14b82f9101502d609680011042329c01e806b102e316440586e1050a203c05a8a5510321b8c372c38f0ff91b8e00082f70076204c5c58c5b100902d605a800100d6205c3708285101e3164405812d1042329c02a80c1032606943718804816b000403588170dc20a144078c59101604b44108ca7011e007c05a88050bd21ba2370c06b102e3164405812d0002208465380550dc20244047801f101e2014372892714aa1ba640c8b8b0076252c3fe46e5811e20140008091101e01ac40b8c59101604b44108ca7034a02cc371c7fd0bd2206401d8b8a8dc301ac40b8c59101604b40008821194e00f41738055017e030c0c981a514aa20143fe881905ee00ec5c58813101e078c3704069800200f4173806b102e0154034885918b2202c12d880f03c225cc0d287fd05ee204c370c62d0c4b04044fe4069849a00f4173806b102e0154000806d017e030c0d287fd061e0c1c405881113fe01a42f5c1c7101901b612682e700020244010801f101e095412d880d10162c5c4ff8583038e20441778b9b102500f60358817025a)))) (q (q (q (ReplayFast.packedGroup 6 0x3b605d8001103a03b442c824f10320e6652a85e8849f000440e80ed10b2122c0a080bb0116205c56186e481db173c24580bb036a06cc2c986970be61f343e488e5133e07a4173830f0ffa022c40b81a517d631cc4f7808907162014078811b09c6056205dc08b102e00f40db81b5036600040138043103203b414e82910176208c406859503d61c6c48e8c7b042a15ac2d98431104e20741eb8487174a050441040ed807e1ff4000804310320064013808b102e00f40da81b301da208c2ca81eb0e421c6c38c87230ef624744cf87d5049e208425781ab073210cc40e8435090e26ec6394399836e06d400084310ad6124c63d880d14d617bc11a8a690b620e2c33a882707020fd2127c1b50366009c0008043103203b4411859503d61c843bd8141093a2e94210881d086215ac091c3fb103d03b601f87fd0002010c40c801d0032009c04588170e8a093c41080ed073210c42eb84810ad6181c30183730d76171c356807302450e66045881701da12c44048001049e20840a08745007e1ff400d8027036a06cc219881d1792317c2e886ad104e05d4292867b0ed223c40f387ab05ce0c3c17b873710b2204c4f7838b16f903b600080431032093c410814502821d1401f87fd004e022c40b81b7036a06cc2c7858103d61c8438c8a910ef6267c076841f124e0e6440e846b08d208da1ccc1410e8a00fc3fe80010086206400e8019004e00f421884810ad60dcc4cd86ad00e62032127c7450032022c40b8bf30d1e10ca036c677104d01ae000880f0116205c126806d00d6202c127825b101a208c3a28c130ffa04ac0138043003a206405b8a3b124e10cc2b580730bae1ab4240864706e714f40da81b3000205040a281750a4615843d5871f0572163c2ce81ed061e209215cc4e90b1902de00d801d000206ac05b88210f160b9c181830f05ee204442c881306f21b043168b7d0b3a19341708b130572088a095c74518261ff401e8001018e030c569815b035601dc3568821086615ac31c81410bae148c240853d0ac21eac3d48a1701da180c2d786d9103e253c1fd881881db00040ad859d0b3e209440c830f007604aa035c08b102e00040ed806b193a201415783a50202204a035ccb703b60104126808b102e0004076843306e6208c3a28a190b4228442eb806a86e703b4000808b102e10cc4ed88210c7205042b5804103b6009462c8825049a095434b880d06e61c2435681630a4615a43d489c30ac603e410687fc86e705040008c59104a01040ad81a5033e1ff435685230ad21ea44e18563041b0004173830713fe06560e3881081db01040ed802501d209340458817036e06d4000843113ca03b45ff881d02b6208441180890a82173c0a48711047501b61268001101e022c40b81b7036a02040498019011e008400f8433103a20140768821028206544068077041a2f1c51d882314aa113412d85cf10320dcc40581c718b22044412869700da1644157823b0e6a25a43228611103d0abe00082ae841b024c2198001032a203403b808f100a207407688210a82050400f8021003202040458817036e06d40ad81a50ffa0834411825b0916173c4058c59104a1a5c2b387ab0e6e08ec157c38b07560e944048221902618cc59041958116205c0008255049e208c5ff880a81db022c40b8001095e2fcc0d5882314760954406408b836e06d40d981b90002022c41084af032a03b4126825f04a2095c411880d101601040ed8a190b420b9c0fd81c7102208840408093086601dc2df80c90c0606840d385c90d5a1ff411d835f019e0abc39a422181da095c405824d03b60104000825f104616840fd8251101a022c41084af0ada287c1108a0b086506561cc8801032903b607687ff05ce000404588210dda007c37e87fd061a0c2417982ff10b2202c40988110dff142454d46fd834e2772376c0ed0dda1ffc37080248ddb00040ed81e310160bc440946e18002040407c8aca8c8f151c41043678bbe20220cac001011620841c5839307320e6c4098805101203f40ca8b24827f06d40dc800101d203dc23240ed8002022c41084af01da20141cc813f0e6a1cdc47289c30ec6201c2b186e1004a024c2198c8d1032102437688130c8e1ff40b383dd07aa19d44ac86ad06c60d9c4068b63104d191e21984af036a06cc00081a70a16191c5b9882515ea202a376c433095e06d40dc800105a20b4c075861f0ffa2c74323880918ca2092370c807095e06d40dc800103b6078c2c5880b102632143fe850b163a13bc404854718ca10cc32388588ac706d40dc800101d20404232c2d1102504fe1cc81b7036a00044168233046a207404085c90ae103b6000808b104212bc0db81b5011e06542a580ff02b20e2c0768719133e27bc11a8ab7103903b664e880b01fe152c04784af100e321464b87fd0b16142c277408b814206d40d98001027e056c0b7817b0302201435687fd011e00fc07884651032327456a8c971016078c12b881301161c640f48c6b0b2e208c42c87450a222c3c060855515b1022e1c981b50372267c3a38bd513de0b4404586ed01d9119601f8a55004a1016060858500ea253a09fc141000204fc24181451032010c2f488250d3618e4218881d0916118423184651046167c261881f160e11543fe830d080a20140478c970186078c12686e11025) (ReplayFast.packedGroup 6 0x31c10d81a100fd085e0358281008200041738217162e20842d289c1104a0c343fe421f80d60a0402080b70002208c048803d036e06cc21889e5103a056c243821f143e2ccc406807504d61ab41b182110e5a1cac4b58763059e0f7c1ed88031041087e05b8001104610c440e848700d60244020828113ca056c25788211972159c506821780d60a0405b8001082e208a0a8c00107ba25d41c5839d1026202418a863313d504ae3088c70812b082c03580950bc60934133826b1016205c0ea8ca311aa091a05bc0b70e8a01ac48280411666116421984b1134d030e0db81b304c6240205bc06b05121d1401e81b70366000440580910bb2078412382490716054405b8817025627940618a8502b6116403a880d0c0a1ab4131867506c6240c108412b80d60a242ec809103c2091c1248151016e205c3a28001004e010c01f87ff10321ff410b812b02b6290c641421780d60a242ec809103c2091c1248151016e205c01e81b7036600042d785bb0b7e209c406836504c6085c5418806825706d40d980010c0a180c33a858f0b3a07b441287210e46141454889df0ac502de035809105121d1460983af0ffa081c09580b71475054603585d901220a240f08249048e1d1400084330ad6269c232881902a2205c60983af089a1ff41038027016e249c039821f0d5a16dc1b9882082a3000423288190e8a10cc03589a70bb2024414481e104920f4c29180c50186056c0a88027007e1ffc3fe8571104206bc0a083410e421c8c54889df06aa043a291c00108ca20643a2843300d6269c2ec8091051207841248247007a06d40dc84b1004e00fc3ff87fd0a4619d433788090a4a1c8438d87190e462a4448e874713be14e4301858f0b3a20942828c6510260f1c40281670ac725c440f4539836e06cc00085af043e203413182148a4b06d40d9800103ce07b4131858f101a087c3014355800213a440f8c7909be0d52291c1b7036a06cc00086050c0e16bc10f858f101a07b41318a83042912c604881e109d60092232c7450086188a21ec50708450fd646b87ec86930d2410443838d022022106cb4502b103d6148807312cd03b62c88982817703ac16840b3990e22ea057c50b0229022e14e8b8880df06dc0d98a1a80d700f4000880f0116205c03580bb0082076c62c8297104a03b42418745095e29544118821103216440a08697015e056c0d2819f032602cc3fe86ad100a0094074806f0ad610c440e80890b9e2582037c6970002148c4a58569101a1ea4106806e815f000404588170176316441280ed0e8a208c25788210d2e050452a88190b22120c14b81db008200f405789e5017e15ac01280f50d5a1c244068c7b0b6a27c207ac0e90ad6148c07a817502c61ff4078880481eb15ac0da81b9000214842b488270f561ea41c187cf138617cc2e688090d4a0fdc1fa82e706360e2c23240af8906010400f80af0dd103b6000808b102e02ec62c8825052e076c01e81b7036603b45548aa1124e024c0478433103a315c4028bff00ea01dc40c82af10461ab4406848713de16442e7873301ea247433a8211069e0da41fb8327102103b6000808b102e02ec62c882502b606ac0d2819f032620843fe86ad100a0504076858f0b0216842d3882310321a5c24e87ad059e1eac3e785f30b9e173440e866910110b3e0a080010e1a15a2076c297008206d40dc8001162e244c17383271026204407583a5019e0b3a05dc08b102e000440580bb01da208c3a2829d087a20840a0844d08622f2462f881d0d5a209c292856302b6064c29c88050b1e12c440483ab0cf627bc60a88f08ac700040458817101602ec0768823087a20842268bc90d5a1d1414e8c5f104e1494218881d028200f40db81b314822f1c5fc880d08aa20941b684c30d1a084440c8145139114e6000808b102e202c05d80ed104610f4410844d17921ab43a2829d18be209c2928431103a05040ad81a503261ff440283d70a821c843b4896b1525113614e87450866024c063812b0186067c03f443d853a1d145f981ab02472acc21940ed901602ec00080ed104212bc1cc8123087a2064243849317dd10f605d84af0732022c40b81ab036a06cc00085070bd21094412843d03d20f5c17382f90ffa0e3c08d443d8116205c01e80010e361c6448e899f17d6031c060829108aa203463d856a873300042ca85930731048e0458817035612bc05d803d0002048c2b58431147620745aa880d0ffa1c942d988270d7a14c42be84f10a0e2f5a1ebc1b5036600040f581e900760c3c1ccc8190bd22162091c4af0116205c01e8001086a10cc04989d914d60a444068c7b0b6a1dac39740ed901602ec0458817036a06cc000814101da10c4049856b0c72048c41285930d2e0e641eb81e905f2204c4cc830f01ee1ff21ebc03d00021c6c220891d02b631ec063829110190e66000880b0246209434b859301da10c431c856b0bce06d40d98a5508ee20642d683990ffa00ec3e181eb087a306a1ccc0010246209434b859301da10c431c856b0282157405d808b102e00f40da81b3034a260440f88130a360fec17c8c370f0e07a441385af0b6a1c8c40687d513be0a441c085f30c8a259c2e6860b00e6202429c8c76871f03dc409424f877e19ca091c001017603b41cc8819086218e42b5808b102e0e3c3fe81230f85)) (q (ReplayFast.packedGroup 6 0x135c4d8403d8b260c2c655403b816e01ac01e800101220784411807f101600ec021803f10321ff405d88170ffe09c4656871b0e3e24743b180c3086615ac05f85e318f6204c406827b04920e2c1e483c7101220143438ae4818702ec40b807f101602dc00088230076010c40c87ff195a1c8c3ea87210ef609c42ca803f0ffa006c0138431086a20742438a8d099620242348985085e1a644108b3d10b102fe05d881700fe202c05b8001104600ec02188190ffe32b438c87470e362474138803f0ffa006c03581e1012200f40da81b9086615ac2f1849318f6203413d824907160b4416980eb0c3e20142c685ad103e2cfc1fd87c3104102ee03f880b016e0004411803b008620642ca803f0ffa006c013806b03c202440da81b303720a1403781ed0e321d1c05f84330bc62944124880507160ed405d8812817f06cc01d802700fe202c05b80011046010c40c8595036a01ac0f0801b007e1ff403781ed0e3624f4390896b0ef602441428c5d101210c421a881d090e132c233881f09f61d6c21084db09aa31c440880b9102603ac4028b4710421a142af40b9876a0c4c04ac63505c501be00082e705ee0c3c4098b5d10b100ee03f880b016e0004411806b03c202440da81b3012a01bc40b828518ba202405c8821028202fc2418a55103216540618433103a28c4603853f02b61ff42b3803b0f561c7c0f682f7102603d60808024818702fc241800100d602440378817017220840a081e1050a317440480b71046178c0128a510492091c074880507160ebc40a8207018603d409986ac81870004037881700d602440f082850bc609241d7881507162944402802501d202fc24180b91042050462e8809016e208c0ad819f0262048435640bf80d602440f080bf04d610ca05fc06f102e01ac1428091018e064c402815b00fe202c05b800110460e6405c88210282078462e8809012a10c4542881d101a04bc245826714da02d205cc0bf00d501be04a807f101601ac01e800100de2084257821702b6052c0d081a70bc61ab43fe843306122a14061880c80df01fc40580b70002208c138809500d605040378399042e056c16d806f00fe202c05b800110460e64138821f00d501be0a0806f101201fc40580b70002208c138809500d6078404881b50366120c52a88190b2a02e400087230faa2a3440e84310ad611040b780bd992e2012037c07f101602dc000882304e201ac0da81b3059e295440c859500de1ca447280b983d632ac01d821a80df0004035809103c2178405b882300fe202c16784af1042295440c8341049209ec40680b9017a1654138803d036e06cc0378c7b04220b64408856b069e0d8c0c0844b0d5a1ff4070813c868309c400083c9079a204c40282f112ea23ec65642cf80d6178403f880b016e00044118271012a0e6410b815b029620840a082cf05b71c6c48e82d9101a2a142b5863908810b660a0807f101602dc000882304e2025401e81b7036631ec108856b06c610c4356881d159e3242167c39904e2000465583d705ce0bc418587fd102621641e480f716f9085e03f880b016e0004411839904e201ac04880c7018209ec40682170e52239410fccab07ae086e17887fd172a204a10bc07f101602dc000882304e200f40db81b318f608442b5836300ea1ab20a5c07f101602dc000882304e2025403581e1012200f40ad81a1034e1ab43fe8309190a030c38f880d0ec609ec50a83dc812b01fc40580b70002208c0358091007a06dc0d986750296216404a881704e21a7434986871042209c40484af0a122a1c2198a850a62280c4068c7f0d5a0d8c0d382110ffa1ca418488e51909025605b8001104601ac0f08091050a31744048685012a20820a5c0b70002208c03580910d321a5c40b8821017f0a1404ac4af0356031a03fc0b70002208c0358091008201fc40b8c59104a025434b8821095e2aaa04ac0b70002208c04a881900fe205c62c88250b2201ac02080bf145e0b9c19983270ffa0426408873d103d02fe084800100fe205c62c8825029601ac140804103c202440da81b90b020094124824714a203a41c583b5077a0ebc402881310122504103862114fe02fc16c8483095e056c3a7882112d62632084c0b70002208c04a881900fe205c62c88250b2201ac140804103c202444f189ff0b020b9c199832704921ff440883bd1012207c33f873c80ff052c0358281008202dc000882303c202440da81b900fe278c4ff858f0b02169417380250492209407482db07161a6440982d10fbe1d3c3a888091522277c1e68645100a03e440f87fd09be059c084407f8296000404a8819008202dc411806b00fe19d434c869d0d261a1c42c8821104e202428485a50c4e192c257861716660b3c03b81ca8297000404a881900d60a040208091194e208425780c7034e1ff427d881e812b01040358a550b4e254451a8b3280ff01ac1408041016e000441181e1012206d40dc821f086615ac2f18ae309260094123838b01d2085c03f8821012a02fc0ad814b043620241e483c51026205410382d1038e1d1c5648810843720140ad8001104202dc4118a0d0169025605b8001104601ac01e821b128220341e183c5012a31ec40288090e5a05bc4b580b4859f01ac04881e108660104135c02509d6269a03fc06b0502010404884af1666) (ReplayFast.packedGroup 6 0x64407881b303720004285881f0e860454308880f019627bc159893d0e651b360c38001102220740a887fd008a076c21983d30cb600ec40681cb06ba07ec0fe83390642216440985630482056c0b58177100a1ab429984470e862ae4151456380020e2c1cb839507262024402880f01e215440c88adc848306d40dc83d50ec61d8439b89c313de1c2463286cc830f10cc0a887fd00020cb43b5856303b601142e48711103a07f40ff86e9038e203437288210c7220143ad818707ba324c3b0880f1386090409f80248dcb0f4c32d803b0dca0a8c12087d08ee30e54402476b8b4a21642d385a10b0616142c781510ffa0cb432d8001008a207441188190dd209d424786990c12203c3a188050eb60f743b387610faa243c4e18a8d0be604fc404846d0ed22c74410476989fe159a3a1c0f117a5158e0a887fd065a10cc32d800103b6011440e81fd03fe071c126880d0dd21d0c3ad880501e22ba435680bb06c60174396872b137a1d8c1ef8563049a196c0008af9010e1a74407828310451d6e1c58001073a0e5440488130c6603dc49b474382a21ff419680450dd200040ed81fd038e20340ff824d030e0f743b089c30e121cbe4c08812830f05443fe832d008a1ba4126865b0002061c1ea87630ec21cac39b89c3017627bc09f86ad101e038414181131046067434e88208e1306d40dc82d30c3e1632374c65b000205ac0c188050ac718e4410418780020d8c1b286ad104e03840c389f71041061e29b867500021a7434d882312b621620a8c65b02a205f400081870b1e16942d085a7104a208c40c850504ea1a64250843f12121de41c880ab083e15ac2358ca8887f196c0be80010e0e1f9c2b1439192121de421f80ac830f076c32d815102fa00043748187100a0e4440987090b1a1724392871110120e7464983dd101e1d8c2f185d9121220744118085091e02aa386c249101d0e460c388050cb605440be81b503720004075839507220b42384c6e90cb605440be82db10121c944c042db80020b6a0c3c6e903b6196c0a8817d00021c24409858d0e4a20240c382db8d121c3441041878e22172400082db103a178c0c347118cb6000413a825d1046176440742db8b92000416d8187830e203a386c6750d0621641918b2c85b7172407e81db0cb600042ec8097078e2cbc41182db126e2034343848f00920c8c18a8819104a20442c8835d135d1c2637481db0cb6054400080ff103e163438484f109ee13bc2a588208e13196c0be872510121c24386810e8e131c4432d81b5037200043808a170e8e1d8463287088e1b1c44000881f0cb605f426c84df0e1a1cbc31088210e7b2cfc42c472f8cb605f400086e50d12208c13a84a307ba25b44c547258cb600042ef88290baa207412e8823091e1f2a386c711036a06e438682d28e230e4c1cb86cc8e1b172432d80010e9a1cdc38688090bbe20a440e825d18c51c363a3875d0ea2277c32d8001072e1bb4384c859167e20843728689104609d41ee46ed8d0618fa374c65b02a205f40da81b90002187c16e88130c5618c440f8825101213f43418c650e9e1d4454889df18110e463a78a91152a0414269881e85bb161c4c041f3800218b4412863310121a0c2c381db07be0f741c58391073620544078097049209dc012880d03e60d7416e82a71021196e01d80010ff505460138001006e076c40c85a702a210cc4a8847908ee0094276858c82a3169c0ed817d000210c440e881f16de2f6c5148821104a13c427384e5091a1a6c012858d0b921b94411827502a2204430d812b0e821d0c39f87cf12d61d842f88c6107be16bc28c865a8dcb000449285d904ba203a0a8c48d04ea05443b187650e6e25ac0ab8567105214fc404415183b600041ee838b071a20540a88805012e203c1c98b6b10250e361c683910d9b20a4404465b869e0f4c000836106a2209c40a86670cca196c366453b8c220c044d8445b8a76116a371c2610f951b6624484190d4711ac055468f8e7e285c06b83030a7219be268810e8c8f06a407c850b12a518e60c880f113b9188e0db81b501062752304c1570b9e258a222cc99088a1eac3e780ec8bdf09b41fd851b1501171e61487388b6f02142a0892a81671ce439d896b0faa15a42b385f30a3611b405945718c220bbc322456d877e1a940c483f2896309cc0da81b30b2a12c2292c17f0a4914e61818c708a4b00d40554523836a06cc2cb84b1807207aa232c087083202ac23486ef133e318a226c48d09b2137420c846708d62e1a223c54b0a1615d2220c5d118c510be34483c4828314740a04417836606e406b861307af1b8c15943cd88fe00921e2c53f0acd0f0e0da81b90cea1aec35786a31012183c1d3862115ae18fa1ccc29915722e3a1b9c47101550db604280aa86ab126c24780b28683011c5d44313871606dc0da8233046a020c2e68805077e202216dc0fd16d10b665738804859f196c104427b83462802135c93d0565055e0438c72824b04940ab421f836e06cc02e836d0421086e01c80ac842b244410a42178a520fec22342158842106c27c88d8826706dc0d9813282971ea4379817f193202b20a0c53f0cf6157a09ec4b9144104ce03082148263182423b8600818714fc3408566817f018463d40bb836e06cc1b18ac4816f147c0bc8c6080ff1a2c307864480d7))) (q (q (ReplayFast.packedGroup 6 0x205c1028221102609fc0ed8a51100a08bc0a88809043207fc0fd8333064e1ff40e581870241086632d8131102e09fc0ed820514a22014042835500020884409807f0b4e206410c83330ffa059407580370a0a1bd405542198002169c40c858f0262205c13f820503b6294440282211026054440483bd048a196c1aa807f036606e40fb82d9129a071c10c881510220fc433a86a50d62209c410860f06b213fc36f42d9800220340e5820706e20fbc1f8815b0cea1a943588827104216cc2a088d313561da2110c27f03b60c6c48983b50b0624dc00f824882a30ea40a842058262205c13f822f03b606d40dc80010b0220a40ff81fb122620241998335064e204c3fe88591022072c310820505a60b540c380e917a62012102c00102871d2449e814880ff076c0008143100a01fc4078097192d01fe098881703b609340a18805043a07fc19a885900020814409865b036e06d40dc8261104601fc2e485d70baa22ec4048087074e1884169874b047501fe000865b04c2208c098881703b609340a18805043a07fc19a8859032a2bb44088205102601fc3fe82210866091e04c8c96844304c440b80010b7e313c1cc83c30a06208210ec24d03b6196c00085810b4229444118261101d08160ed831b1226160c54c41438262205c0ca824d03b6196c00081430716061c409831b122630fc2c18581104624dc130801f0e19061e00083a107520e9440a8809101e20a44a64143849a04c440b865b0002050c0c3831b122630fc2c0882304c2203c1da8ae2830f050c0988817032a01fc3fe81b50372000440980eb05a21d243a8893d13be061a0cac1db0cb60004406826d04a6208c40785a112ae278419381ca830f0004409807f0ffa09340ed8131102e196c0c3882304c2203c53b85e3013621640128c5d101213b433f8621103e163427e858f0c85061e03f87fd03b604c440b80010b42255c5768335102221640a4c12b103d050e03f87fd0cb6059412681db0262205c0da81b9000210cc45d80850286208c2d0895703f6244c1938813039603ac2df82d107321d3c410871318cd050e03f87fd049a076c09888170cb600041368261101a203c53b8859024220240a888130636244c1da85830b02092400f812c8243000440781db0262205c62e83bd1052007c4a688150442196c0428165036a06e400080eb05a21d3c38981490286150409088210d5a068c3588a8e80ff09340ed8131102e196c0008b850666208c0ff81f706aa09b4130858f0b0616042d285a7101a203c42c8819038e29244a68a511022204c40a880507421f4404d88bb02a220241de824504320fbc1f8815b035219d43528821104e150427f8769131201fa0a8c1b5037219fc2e585450c4219ac52f82d28263196c00083d302a21ff40c381db008a06c4402875b032a0ce4196832110b2204416c824d04ea09a412e87111046203440785a1013627841238ae30b1a087410281310cda0f3a16cc65b036220140b5800105b20f541ee835f06c219d434c869b0d061ab44138823104220240ce85350a9a2ae42bc42d98362201432d80010ec61d8439b89c30c4604fc4078283813600920cac1510ffa061c0ed8045036220143ad865b00021ba412081950d5a0a0c41182d90c46203c04d87d085b3000439a873713861d8c09f83dd004a1a4c34e869908f2209c4108859033a1bda141c1510ffa011412086e9030e076c0d888050eb610c42b5865b00022c645b28283101a203c030862303e61cd401289c3027d090632d8001049a09d458c8822832b05443fe818703b601140d888050eb61ba4218856b0cb6017c0f98025027e1d1c3ae874d0e6e1cac00080bb0c460f54406880f06be065450741f3886215ac32d80010102026c23c880f12a2097431188190e7212544df41b181e2026401240fb823a03ec0d8850b023103ce0c280f2812b03ec04a4187830e10cc0a887fd0cb600040ed8045103a20441208821030612340f9824d04ea09a412e87111046203440785a115ee1d0c60f8b770cea0c8442c84a91026206427f82d90e121d3c3a3896b0eba0f141ec880906c21a8441342d987160e5416c41f38cb6000412088210306061c40e81510ffa01140ed843306a21b9440780870eca1d0c411869d18e6173c3668737192620143b1838b072603c440981f3126d1d9632d818302a21ff4000833906422164409839317aa267c3ae869b07b91d0e0fe8b6503951b960a887fd008a076c000874310462bdc33a86e48e8705443fe804503b61a74372c6cd0e862012366c65b091a060c0a887fd000215043ad83dd0eca25ac2b38565099a207a1a8c65b091a060c0a887fd008a076c000858f0b4a16842d388591046206434d84ff0c12203c3a188050a821d6c5664241800220740a887fd008a076c219865b06a209042c785830b4a168442c8823091e1a64304880f0e8620140b5875b07ba1d8c3b087cf13862a3409f8b1d10110d4632d800104ea09a412e8823101a203c55c8b768483061c0008811103a1b34372800102a21ff432d880502d61d6c3b58813030e204440e804503b610cc01d814f01f2009442c809f048209dc1a7836106be0d4441386ad102a1704511476b808a076c01d832101ee28b4600475b80021d6c1ca832110251b960a887fd008a076c000863906720c8442c88130ac6) (ReplayFast.packedGroup 6 0x12440c80450ffa04c440b8027043e208c32d8355049e04242d288590a0a07d42c085830b1e076c00c801b0292202403681b503720b444078a5115c604b4402838b102603ac31082d3157a0432168c1491012196c1308121162a20143e481970a9e0b440ac424f8cb60004126827f0516203c40687cb046e20744de8431015a01842b541098262205c0ed807f004e006400d80010092206410f88230cb60d540a4880900da0424127858708f6178c5e1880f10b209840908591100a2c540cb81590f920b464cf8312849f0424098881703b601fc0138019003600040248819043e208c32d83550292202402287fd036a163430f824f101e1fb45288ae3100a2c4c1d78813040e03ac57682d71022035c40f424f8cb604c4000807f004e012440c821f10460d5400d801903b6205c1308121100a065c2a7815907160edc1898813049e1cd2084c131102e076c03f80270032006c00080491032087c411865b06aa0524404806d117604bc08482d105ab1b8c40742d18b1a187c00c80010fda2944124880507162c4c2a2866b10261fdc127c9c30e1104262198435026222ec40b81db00fe009c00c801b0002012440c821f1046196c1aa806d008a1ff42c38bc310b21644122826d101a2bb40844247863604b2122c65b0be61f4c3bd89bd0d46132a10fc8170cb600042d0829915720e6436286070bb2175c2ea880f086622ec40485bf010e122440682530b8e1102036c817000219d410f88230b420a6455c86070b0e175c2ea8bc30866202442c8bbd00d9087e40b865b06aa052440482198cfe21642d281878c562f0a0a4c001017a2014090880f04fe3172090c65b036e06d4130808315160abc4fd40bd832e15445a4407f83b604c440b865b000201fc090880f017a163c2c185810b4a16842d38859104620641aa8149043e20140c387fd006e08643e586750d2e19fc40e88211012153c127421f8292196c0988001017a168441183550b4e20642d288590b1e0484407807f03b6205c0db81b501060914410821f0c122074218856b0c8e1ff4282803701560e443778707133e043411980e9055d091632d80010d2e13fc304881d086215ac12284450151091600087e3103d087e0008121101e196c0418149026202f42d0882306aa169c40c85a510b216042c1807f102e19d433f8809043e1ff401b87cb01562074377854d133e0c4c339421f8262191c40b41498262205c10f81491009087e32d8131000202f42d0882306aa169442c85810b06163c090880f00fe076c40b81870ffa05fc41082190cea19fc4048551049d086632d80010c12091c40e41878cb60d540ed881700020ccc31c81b1104222ec34b86088293196c000816502da087c3fe40bd80020484407807f03b604c440b865b017a0a641458823101a0d5411b896b02921ff419981fd0396061c402821902da087e32388208433196c11b896b030e201404189bd0152017410c86ac830f196c000818f01e218e4574811b10421ab4288881f0a3e05e46308858829301fc0008121101e04c440b80bd0532208c145880d02ae1d340c381db0cb605240b882d10d59055e32d80010e561cdc10f414980fe0004090880f0262205c05e829910460a2c4068237137a061c32d835503b6091445d808702ae052439a86ad13860b462c6861f0e5e04960da81b900020b4c16a838b074a0e7c1d380e9100a205440485570249091611b89bd0cb606d40dc8001086215ac2c68061017e187c05487290102020c4e18025100a03a407e82d5102508de32d80010e5a1ce410fc0bf02ae2fba0c3c0010262205c05e828b101a0a644118121101e01fc0ed865b007606dc0da85c90b0e061c409831b1532201404182370e66247405f856b086204045cf41878b0e196c0988001102e02f414c882306aa0a2c4068121101e01fc0a187390e6a1ccc4b589bd0e7e247405f856b086222ec2f2818710b20cd45e186ab10423134288850d0ffa20640bf80370f95061e0008121101e196c0988817017a0a2c4068299104601fc05f856b086222ec043835503b606dc0d981870ffa0ccc0fe81cb04321ab402e821f042202a4413834f06b6056c352881507660fca10cc19b040b038408e418780020484407865b026210c445d8087102e02f414c882306aa0a2c406807f103e04ac408832702921ab41bd818702b605fc0b28821100a1ac460541878002207c27e8431101e076c32d803b0f9600dc40c89a514522084273869711e2009428e809f0ada209a0a4c17100ba02a2092c189024902f60008121101e01fc0ed8131102e293c0ff891310b20ccc19388130ffa204405e81430e6a1cfc0a441438b92196c0db81b5000208d463183a706ce207205ec1db0262205c000891310260484407807f0cb608140c38143010602f20c3c20503b607ec098881703fe0c9c0e580011226204c0c380bc840b076c09888170002244c4098121101e01fc040858d02860e9c3188808828706dc0da87090e9608ca090c1db0262205c0da81b9000209fc1028a51100a08844098a4f10b2048441185a112ae2e144f083270ffa20440e580eb030e050c16841218262205c0ed827f149e216400082050442204c0da81b902422074571809b077a009440480e90cfe188416a875113be13b42c6858f0b4e190c40c85050fa21ff2090c0010262)) (q (ReplayFast.packedGroup 6 0x204c32d806d05ce30fc411835503ca0ab40978859017e1ff418880f70ea60464089850f02b606a40cd818f1032208435688050b221a5c02e89f3023e1b7205fc8170cb602fc0b2880518aa160c16e40bf8cb6000403682e7102e30fc411835503b602fc45d80f5103200dc12786e303fe203c2c0822081eb02fc40b806d05ce00ec2d38a2f020218d45cf40bf902e0654000880d0cb601b41738c3f10460d540ed84310ad602fc030872d137a02a404080f4825f03cc40b800100fe204c32d806d05ce30fc411835503b600ec2d28c5b149e18b40988a2f100a1ff40b2824f006e040440c8c6f173d01fe32d80f3000201b41738817187e208c1aa81db02661ff417d82ed10b220442d28a4f01f628bc0c3824d101a203c410817f049e00dc40c85e90b5632c422484330ad604bc03f41338cb603cc000806d05ce205c61f882306aa03e408c81130a1e14440ad81a90336063c40c885910421ab4402859105de1a5c40880fb101a065402e89f30ad610c445d811f810a150405488f30ed103ee14581c713fd03ce03682e7000203ec42c80f310260bcc3fe85110dc20462079c06d05ce076c07d88590b4a07f432d80f30d5a05dc12080010c5a04c43fe82ff023e204433a81c7101a02ec1b1872b0ec60f6c1c582df054e16341c68814826301b41738511185903ee07983d300da0b9c000830d05ea1ff440980f7022603ec000806d061a1ff417a881301ee076c03682e7004a053404a40fb807603ea02fc06d061a1ff400082f5102603dc32d817703b610c44cc856b0362017c0f9880481e701b4173824103b606dc0da800101e610cc2b5813110b20c3417a87fd10261ba40d880f7100a046408980250eb613c40ce8081013607cc410880f0876110c34d8569182a08ca098c0f30866076c2d280fd024b18ac2c640fd80da0b9c0ed81fd03fe0f4c01d80010bae11fc2f180250546071c40882ff05d20e3c3fe40f3800210c407981250cea03f440c85e9089216aa092c11f029e1ff208fc5a500da0b9c00082f305fe204c408862d0c9a1b845b340fd81e60004218881d00da0b9c120865b023e1ff40be82f305fe204c40880fd0dfe208207ec65b006e122403682e7000214042db880501fa2df41e583c71012203c1e28c150881047e218814f01e70004218881d00da0b9c120865b10b20c3418082f50ffa204440980f70dd203cc08c8113100a13c4287819d010a1d6c40c8821028a1a6c2a085670f561e944878909128a1d9c054814707b6015408f834f027614dc413861906ca17ac1664109989e18042b585af0265033e33886730766197203fc0bf0b6a1c9a036c131102e196c00081db00fe009c00c804500921ff440c806d104205fc28081091046168414c80cf101e17643f6824904320e2c589810d10261c043a38708819f000408488230b4201fc0248819008a1ff403688210a02196c24f81db019e207421885d70ad616343188809024a1d3c39783a70e11049632d817f0c6220244b581250d0218ac42c4125800215a428d881e819f000408488230b42196c03f80450ffa01b4410817f0092206424f802703b604c440b842d010e15ac067881115da203412980ab0dde267c2208c63101217243578c4e819f10b42b580010212208c2d0807f0092206402287fd00da2084280802703b604c440b8125189e163433a86c10d5e1aec30f88591012209c067860f0fd218fa092c65b010e0004084882300da208403f8049103201143fe801b004e076c0988817036e06d42e485870baa2024067873904760abc1d3880518aa204a067c53f085a140432d817f093e2a444b5810f0ace2c8c06b80cf0cf614bc3ca879e8213196c03f80450ffa0004036882102fe012440c849f004e049445d82d50262049445d881700fe009c32d80450ffa0004036882102fe012440c849f049e140400c81db18ba202434283c50f561ea43bc8a17021e043410c8581103e035c226881104da042210cc019000229443f68249100a2c4c0a8c0eb10250496098881700fe009c32d80450ffa0004036882102fe012440c849f049e140400c81db036a06e40978125101e31742f1880914a21fb4571880507162c4c05a88130f5203ac19f412f8d2e1a1442c88090b4a189c2ef858c824b04c440b81db00fe009c00d865b008a1ff4000806d104205fc0248819093e048440282610bce00ec21884c90ad6140400c814b142e043c218856b0cb605fc24f80010aaa207c24080d70bde1604408810995da2032036c07f008a1ff400d80190262205c32d800100da056c0b881650d5a201405e88090212203c097854f02b20edc40981491046098418987351386049430f86210e7905262d0829915721b142eb8606825f0004098881700fe01143fe865b00da05c43568433025e3084411412f8cb6000403f8049103204c445d84890212203c40b8019003601143fe806d02ca201405e880902e21ab40ed85e704c2179422087350e76270c3ea812f04322c52097c0010b1e16442c688590c3e18b40928812821304c440b807f003601143fe865b00da0594402815b0a962b7a036c00100fe012440c80450ffa006c00c802703b604c440b865b00da087c41183550292202412781090b1e160c2d281f510b20b4421988bb086a04bc1228261043a203c402812d02a2204a168c00100fe) (ReplayFast.packedGroup 6 0x20641aa84b10e421c6c3bd893d01ea1ff440f805d1016196c01c853909f6136c21040f58a220cdc07c8c1c81e70174405865b04e60d5400086750d6e1aac2f985f5104e20242e585b117dd01b603687fd0a2202fe19b862b0ca602ee32886b70c3902a619b800100ba202c32d827307c2208a036c05d1016196c000806d04e60964411880f0bb20492036c0011022017440583030cb600d40da81b303ce1c6c49e862b00da05fc054406d8002204402e880b060606d40d9865b006a079c315809510321c6c49e806d0153208428486c300bf017c325406d80ba202c32d8035036a06cc18181e70e4226f4051808100d902562f4850d085216342248ada80db2a4402e880b0606196c01a850100da043203fc0ab11d20432036c0e90049017e000805e80c30174405865b036a06cc00080350606079c38d893d0c56193402fc60b18e2207a02ec06d05ce076c02f8817012a21642d2805d01e63104527405d800202a4409809510b2169402f881700ba203c0ed865b030e2bb4410880d04a601fc3fe817f0176009c024881900c21bbc4cf8143024902ee32d8001012a216402f88170b4a061c410807f0ffa05fc0ed806d05ce30fc527882306aa093c01b893b103101fe04a88590b4a01fc0ed806d05ce011428880f503f902a604a885900be205c03f81db022626a4527828b039602fc15b87fd01ee076204ac05f102e000402e880f00fe01b4173865b103e025440982fb05de1ff44088b85008a0384323882301f61ab4410835504c2203427a869702f2147c0ab87ab0ad1025602f881700020174407807f03b601b4173865b020218d4170893707720eb440482a9056e2cec411835504c20c4c2e6867f0e761f542f9858f023e07f202fc00100ba203c03f81db00da0b9c32d803b017602a412e80fd10b20c3418082f50ffa204440986e901ee0384356805f012a10cc40e8025071623e44f7809f16e62ea43d08739079613c440c882112d62024244869b078903f60008121102601b417381db017616940fe807f020226040ec80fd056e053c072412180da0b9c0ed80bb0b4a07f403f800105e60ba43fe88110a2203d6161813280bb01fc0ed806d05ce000402e8817017602a413b80f503fa072c161812110b204c440982f30ffa1444099c62b0ca104c6090885900fe01b417381db00ba205c05d80f503fa02a413b81cb056e1b840ec412180fe01b417381db00ba205c05d80f503fa02a413b81cb056e000418682f50ffa204c07b863505c103d602e8817015202ec0ed806d05ce00042c185a510b20c3417a87fd102603dc11e8936815302ec03f81db00da0b9c00081ff13fe160c2d28859061a0c0417a87fd1022204c07b82b705c101760ed806d05ce000413f805d104630fc2ec80f480bb09fc03f81db00da0b9c32d800106aa04845288805026228bc1108a4f0b4e204c42c881905f60bbc3fe881101c203ec40f86ad101a065407c864709f2057c02e80251042020404d86970a3e02a445d88f311e104c613f81db01eb03d409741218cb60d5413f807f03b601b417380010b0e16042f181ff023e080445d80270036011407a80f310260b0c3fe880d05f609b442c8bc30ca2193441084f10cea05fc07185b709c62014084c18915bd01fe0ed806d05ce196c000807f004e006402280490ffa206407a880d0176205c079812110260bec42c85a5030e208424f817f0a020424407827f18ba202409785e30bb222ec411826d0d0a16dc1e288050f560eec4848243015a081c02e837118961ab2097c01907e9042632d807f008a1ff400080bb102e01b4090881305f621642d28187104205fc07a880d00922064013825300c21bbc37889bd133e247411b814310460a643608108824301fc05d8817008a1ff400d802703b6196c000863518aa091c08f8805101e16840b2882306aa0482030c65b04a600040518087103a10c42b5849500c202b2051c65b0002028a08fc0bb102e000407a880d0092206402287fd0036009c0ed806d05ce196c0db81b50b1a315449b82470b9220141c5880f02ca094c11a80830e7226f4051c0ab014612245f741138176205c00080f5101a012440c80450ffa006c01381db00da0b9c32d81b7036a169462d862d16fa061c402858d048e0e2c41081650b92203c24f8253046a020c2e340bb800203d440680450ffa006c01381db00da0b9c32d81b7036606e4186817d05e60bfc1348859102620442d2862d03b22df4153858d0716205439283531012197c16d83db0ec61d7c39587550176084410983430d5a01842d786590ad6209c30b8537070e199207ac0010092206402287fd0036009c0ed806d05ce196c0db81b501ea205c186817d05e60bfc42c8813102216943168b7d038e16341c581f90b921c4411f8725051e203c40488230bca08d416d84a108621ce43cb856b137a2c2207ac0450ffa006c01381db00da0b9c32d800101e6071c5768b3b0b061694411885906aa0bec4098c55048e20144078165024103ce02287fd003601b4173800110220bb41838813148a216203fc1db00da0b9c00080f3102e01fc40980f5051603ec0ff8a4f1022160c42c83070ffa03dc52340f5800201fc40980f3102e076c03682e701ea20440e581fd13fe26a42c18859060e1ff407b811307ca24da07ac0f3102e0654000880d00fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196c0bf80350c3e18c41c18c08819f167c254805d1016196c000824d04de099412c8817101a203c0f085d90b1a180c10c84e50b7e2dea05ec05d1016196c0da81b300021c1c380871f0e8e079c126826f04ca096440b880d101e07842ec894d1302294440a8813100a0e8438440a98a1e011c07e409589b61912036cb5f03cd01862ea80ce80bf000407a882101ba017c030881100da216428880471032006c00e802700ba202c32d81b50366207c3158b0f167e14f42a38805103a122404280bd0b1e1654054858d012a208c0f385c90bb2205c390871908e6203c0b5877b082a104c23240f581ba017c0308001102201b442c8511008e206400e802700ba202c32d849f103e18ac05e858f0b2a02a42c680951046205c0c18924817b017440581b5036607b4390871b0ef624f405e40dd80c20004408805f00da216400d801d00ba202c17382eb05fa204c40b80d78c5a02ee5cc8b7c81530184000881100be01b442c805d1016196c13780a9102d01b600080471032009c02e880b0cb606d40d983050b2e07b4390871b0ef624f40368821093e02f440f406d836601744058305036a009c00080471032165c0f6872313be1c6c49e87210ef60074036881f00ba202c2cb83050cb6000430884f9017a190425084890c3e208c40e85d70b1901b60d9805d10160c140da80270002011c40c859703da1c6c49e87210ef6006c32d8583103e142c05e84ef0912151c40e405f80c2006c0008811004e017401d87fd00a602ec283805f10b201b42c180d680db017c42c850700da035e32d8001103e13bc07a854b02ca2012036ca61087a2164283800101ae114440f84e900da03d206bca61081610f202fca610a0e168c02f894280db056c2ba405f80ba202c181865b036a06cc000862b103e102c59f8453100a059402f806d0e821c7c0f3824d04e62c34411405f81ae017440583030002105c08788270e061ad449e805e81770004408805d10161ff4181803b00c2014c00d801d004e196c0d981b9104205fc05d88590b4614343158b0f103e14f463c84f70d1e035c40e87a9021e12342b0870309ae09aa05dc65b0ffa0004410817f102203d440f406180ba202c32d800100c221644088133104202ec2c785970b26206441184a90856143c3fe881f02fe03d205dc05d10160c1432d81b50366000405d81ed03d200d401c82730ffa2064411859f022502ee02e880b060a196c0d981b900021c8438d87230ef624f44ef881f0c2213d409580bb17660acc3fe88170196037407c86ad0336045428788190072127c210414d83c618cc07b831d133904ce030885900022044099882700ba202c182865b036a06cc000881f028e053441181570e821c7c0f6803500721ff440c850b01f9055e000881f028e0534411860f00ba202c18281b3037202ec158813f06d60d8421986ad1842205a0a6c60f00ba202c182865b036a06cc139868b03d21c6c391893d13be01b4322414780ba202c000858f0b2e20640a2c50714c210aa099c05d1016018442c800110220c14099861b027e10cc0a2858f0b2e2dbc40c414580ba202c1828133027e10cc2988001103a207c308865b036a06cc0dc81431032141c08f80fd08a6208c13981e90e361c8c49e89df00da0ac4322834f0cea199a0a1c05d1016196c0da81b3007213e4244856e827f0174405865b036a06cc000843108ba15ac205811f1032165c01c8495042a07b2099c05d10160c1432d81b5036600041fc811f1032165c01c81ed0e3624f440f80bb80ba202c18281b30372184405d411f8a0e047a098c489092a2fba08fca61084903f62cf80fc8227143c07ec4a9085503d602e880b060a196c01a812b01ae2a8c61740bd80ba202c32d8039036606e4036842109b602ee26e82b2812b0cdc05d8b1080db06cc0dc811e80c30004408806d004600840f181e10b1616242c28813101e018440b80950ffa144419b8c1c812b205c02e880b0cb6096417581b50366000401a81e70e4226f404a838b074a0e9c40288090d5602f433988210ab222ec043848d0a4902560da81b300ba202c175865b04b200d40f38719133e1c8454881b7000227bc119881d0106201459f8c6f103e208440c80d709f605fc087406180ba202c32d800100da078440782591022078c40982eb0b0a162c01181b503660f4c1c980950ffa0cec0be803500c2079c33a88fc812b0e4c02e880b0cb609640da81b30002144404a88190072079c38c899f0c4627bc402881d0aaa2c3a04ac51118d901b6000881100ba202c32d806d102e0bf413780f50ffa144407e80391032168c2f484290226025425484490e8e189c316882308661d74404881303620e5c343880502d60f7208fc4d309a20aca07ec00101fa204c19286e9023d03f602e880b05fa06d40d9865b04de079c38c874702421c844de81b9000204c4169861f01fa05ac0c18805167e2082098c65b0002158c4108183023d048600080f701e204fc3b88812823f017440582fd036a06cc32d826f03ce1c844de80fc822700042d180950b0e189c316880910260e5c38440fd8a22000407c8025161e020423e80a308662f6c40c40f580ba202c32d806d102e09bc000881105fa06d40d9817d006a079c390871b152224f440f853901ae19ba036c00110220174405865b00da163c2ce85a31046) (ReplayFast.packedGroup 6 0x20e02e880b0cb6000403d880f04b201bc3fe82e7006a206401c805f010602ac05980a302b605b40af88210d5a03842858116816702ac000807b101e196c041805d101609641738035103206dc0da86ef0de6267c47282330a460e2c1d2885916fa204a055c06f012f03e43fe407b80de1ff4173805f00ba202c32d800100f62014055815b02d6057c40b86ad0172038440982f910b2144408e801b169d01ee03787fd012e205c570854b00f5025e03787fd01e20b9c02e880b00020bc4185881310b20f1c5be407b812e01bc3fe80f105ce00d402f805d101600ec0008ae1031e0eec0a980b910260be442c8511169e049c1b8840907de0fcc2aa828704f21adc21984c700f6171422d40ab800200d440c865b0166208424f80aa816701bc3fe805d1016196c0008035103200e405988170172204c17c88590a2203e431584ef1662151c411881d04e612c40428721137a028a05cc1e100de1ff402f80f7017102ce03787fd05ce017c02e880b00020bc4185881310b203dc288862d16fa0e2c1e483c1101220540598357104e185c53e40b380ba202c32d826f00be06dc0dc80010166185c41386590cfa0d0c5bc83da81670174405865b04de000401a8819007206d40d986510c9e163c33a81eb11f60f6a055c05d10160004059881305f22164315806f0ffa017440582f910b21444178881705ce196c0008035103200e402f8b31104609cc25885950e421c8c4de87d5015603cc042864f103a185c218881f104e15ac27986910a4102ce2ae81e100de1ff4173805f00ba202c07b80b3102e0c2c42c85110c5a2df41e48809019e1944329858d0c2e176436540cf80ba202c32d826f000200d440c8039036a06cc2c7859d03d6208c390872312d626f43ea80b50f662a342798b02816703dc0f080b900bd01be00080351032017c02e880b0cb600ec081830f06120bdc0298859102e204c0f18c5b0c5a27b4402881502ca02cc410849f01ea203c037801f019d03d602e880b0cb6000401a8819007206dc0da825901060e8c4fd8c10819f196c00080351032127c0f1805d101600e411783b50496172441485e30bb22024219881d10461a1421a82730b2a0912059c62d18b6078c02f803b0a12040427780250172151c04f403580ba202c00080b314c2141c01a88590b4617a402387fd019e0b9c18482f7102e204c3618af0819f033c0598a61006a21642f480470ffa006c01385a30a0e017c32d800101ea20743158b3f100a0594042803d10461afc05e865300fe043207ac0b314c200d442c89430862102a067c0b314c200d442c85e9008e1ff44a185a30a0e01744058001103e102c31584d30862207406782e70612194c3618816819f196c0598a61006a21642f4801b0c562cfc4028085008e1ff40b280270b46141c02f8001007a208c35f80bd0ca6041403fc31902a100f602e880b0cb606d40d98273091e24340f340358166141c530805d1016196c00080cf00fe09bc01a803d0ffa011c0548147023e10ac4118cab07f2160c38c87230e8e1f54090813f163e044a01ec00109fa207a01ac05d1016196c03f826f019e02cc2838a61036a06cc00080351046167c054842b0ffa009c00e817d03ce1c8438c87231522267c4ef810f01ea163430f86311012207c26f86ec806b01fc067805d1016164c34c803d0e46277c32286430c3e00d43fe807f019e0174405803d0e321d1c09080470e461f542c9865b04de02cc000881f09b62c7409f8113901220742478a8c806b0174405803d0e3e1a642c9865b006a10fa03fc0cf00be0174405865b036a06cc000881702261ff401a807f0032007400d8133025a207c40284fd02ae208c13983550b2607a43908a91137a043460880eb101e02e440941578002207c02e880b0cb6044c3fe80350166141c2cf87e5017a102c5e78c210d5904ce03f801b0032205c08987fd0cb60594402812d8166141c2a58a9f09de10cc2c38baa80ff0174405865b102e044c3fe8035019e02cc2838a61036a06cc0008147023e10ac0f685850b3e1c844118a91137a09cc1aa881f12fa13f4228807f02b605942ba854b100901fe02e880b0cb600d403f41138166017c07ec047065206a45d440cf8166141c02e880b00020c3c18582f90ffa205c4098047132902ce02e880b0cb60004410881f019e1ff405480f9104609cc25180fd10b213d42c98697022604ac173830b05f2205c059881303c618d409682e30626203a095c05d1016164c32d84a304e606d40d989a303d1044e06787fd008e0004410805f0cb6056c0c18ba90652205a07ec0cf01bb1ff428780470b462f6c5bd40cf8002208440f805d1016196c0da81b3006a05fc27b80dd10b2168c286862b0256044c41180bd01fa043400e80cf0b1a079c4f380f4825718ac02e880b00020c2417b88171026078c0808a3d18f22c3a089c65b09460174405827309ee05fc01a81b50366079c3908a9112d6043c08684d901d2158429e8b0e81bb196c0bf805d101600d4000881f036a0c3c06e88230b2609cc25189a303dd037602e880b061e000440f84f70cb605fc01a81b5036612a42cf80bd021e043426c80cf03ce1c8438c872312d6267c4ef80dd01ea163400e8427129e10c4229881d0bfe19d447840f58cb600042e485d90bae203c631881c81bb0174405830f09ee)) (q (ReplayFast.packedGroup 6 0x253a16ac50918550b4e362859d0a120b4c3158653065618742988c5f07d231fa169c5090b3a1b14315864a85a31a0c186839b130d0b362e5867f0be50b0e21884ab12f90ade18687c485631a5c26f84d90c8a2624630400180021e4a157c0010f110aa60008784854700043c64287800215fa13fc00110c509e6000888884d7000445e424f8002232a124c0011115091e00088ae848b00044214243800222da120c001117d08fe0008844847b0004443423b800221d211bc00110f108d600088608467000441f422f80022272110c00110bd087e000884a843b000446142198002228a10ac0011071084e0008848842300044324207800221aa0fcc00110cd07ce000886e83d3000444b41e7800221fa0dcc001114d06de00088cc836b000446341b38002224a0cac001108d0626000885a830f000444a41858002233a0abc0011181054e00088b882a3000444141478002213a0a1c001109904fe000885c8267000442b413180022152096c00110a104ae000883a824f00044404121800222c208fc00110a5047600088a8822f00044594113800222d2084c001111d03d6000886881e7000442040f180022212067c0011135031600088ac817b000446240b380022242051c0011149020e000887280ff0004446407b80022282037c00110ed017e000887080bb000441e403d800221f201dc1a100e6031201ac49900b61ee2000c0010cb601744058035103200e40378083007603a407c80ff103e1ff440284fb02ca03c4086858f0b2a02f4411403b800200d440c807b0076216427c881e807701ec01d806f00ba202c32d8001006a206401c805f161e18ac40f84fb09e61ff44108547167e2074402808500fe208c079803c80ff017c198859d0d7e2bca03dc03b00fe1ff403d8859161e14f406780a30165033e000881f0c56017c198808300de0174405865b006a206401c81b50366163c2ca8af3104619d43598b310d7e209c40b88210a3a09bc036c06d0abd028e01d807b10b22c3c29e8001103e18ac03f87fd010601bc02e880b0cb600d440c8039036a06cc0f687210ef626f421083fb0ad610c440e846b019e208459f880501ea00f4051882304de2cc440b40f580f6216403f87fd00be196c079c15b02be2eec07086ac819f000440f808300ba202c32d8035103200e40d9806f036a07b4390877b084213544b5805f1762158407081790d5902ce041806f00ba202c32d8001006a206401c81b5036626b40f6407b81060174405865b000200d440c80390b2e06cc03781b503da1c843bd8421083e01ec39189df12d601fc3fe803b00be207c1fd84d509b615ac32084310c3e207423380b3104215845d98179102e2d3c35640b380022c7440486830cfe19dc40b8823104e06a4619407f810601bc02e880b0cb6000401a8819007206d40d9807f02fe05944108805017221642cb81ed0e42152c3bd80b3084102e63158b3e80ff00ec041806f00ba202c32d8001006a206401c805f036a06cc078858f0b2e165442c8823161e18ac05e881f0a7a043c08684d900fe20842b087ab0e3e079c137881706561b04329407f8c5600ec02f80010d7e2cfc329807f1009020e0008035103204c432d403b80de000401a881900ba202c32d803b09e2020c402881f019e1ff4029816501e6208428488590b2e1c3c07884dd091202e2079c65b019e1ff40b284e509e201bc02e880b000200d440c80390aba127c28b80f101e6163c2ca854301ea208c2b380bd0f56043448480eb1822204c40785d91301033e000881f09c61394278806f00ba202c32d8035103200e40da81b30a22142c42c88210b2e127c0b681ed02561c84411877b137a108460889cf101e19d434d86810bb2205c40483bd0ce5020e04187fd019e03cc000805d101600d440c84f10cb61424410849f02fe03c42ca88230b1e01bc01c81b50366139427180bd103e043c5e784d90d5a03d42b487ab0e3e079c1378259102e042440740f580be000433a867b0d12209c40b861706561932079c00100ba202c01a881909e2196c2848821093e05fc07885951046163c0378039036e06d40d988090c4e1a9c2ea84e3017a03cc40f858d0ce6043c0f0838b101e09640f387210e321dec4cf8419089a08d42e9840f0ee61f1a079c06f00ba202c32d8001006a206401c80bd103e137408740f180de0174405865b000200d440c8039036a06cc0f6870f0e421dec21084dd103d033e02e803b006a020c02987fd09e201bc0008819101621642cb84e3103e145c0598143017304fc40e40b38002207c037803510320174405865b07f613742b5870f0862056c0be8171103a205c3568adf1842203c4b98822810713c4037805d1016196c0008035103200e402f81b50366144428588591042165c24f81ed0e421dec210807b0cea1a6c3468681102e209c404818f06fa0efc19483f280f706cc02e880b00de06d432d8001006a206401c859703da1c8c4ef864509b6207a037c05d10160004173806f0ffa020c40280f100f6144442c830b05f2205c40981e30c6a255203dc05f05ce01bc3fe8083100a03c405586ad00ba202c32d800100f6203c12c8035103200e4059854b0aae15544108809103a05e422080871366028a059c06f0ffa020c40280f100ba202c0008b0f09de216431a82f9102502ae0708185022d) (ReplayFast.packedGroup 6 0x1b8e27d8a888dc3039c05745d38de61be446f85d2851312f414a8bf48123024414480c6847308e400341eb8e0e1de436c4115822a046c19880e683a306fc02c826503d607c405382f903a11b7e016803300b91b760c1849f0c5d1b564bc80a68d9b03540bf8aba8c5f0c2c2cb862e8d97125427d88ea876b1254200802b006a13cc593424b82fe060c096421b80b2086a0eec3b503ba092a35dc555166d1ace12e82d08c5f1a6c31746ad851e0802355c25705a11aa627a868d1879190e08586430c4203ba0c9c1930f6d19a61ff85970841176e2ed86688d4b1ec44c543df86c20f7a351c30512ed1a8629e8b4285631a5c158469382e22fda347c1710e0a2fda33ec59504e217ca33dc779083107be0bd851f11e10256185809503dd19de186864e8c5f19dc4e7862e8cef13cc4e789b4867f188419f42b1856211f2327c69b0302193a04ac4f90e421c8c3bd89df012a1072339c1a307ed19c63068bac8cdf05d45e7409d8aaa02722a8c7210e462a444ef855085b306a416c407f85de01fa336c51b18c119ae34e8218868b2c4c1a2465b8b3a196a333c0810901197e24b86911719197633f8b148cb71d14045465989ee060437986f9142e243c08784d91315193e57d847c8bd71afc2f54645833a2962320ca7b099e29e22bac02f061609bc0be8be90aea1c1a31fc50700862db2162c379038e0b12031c17300c518f646d856c8c730bf40f8457981b615e2319c085072a2baa102c199040918be26b85448c5b1f4c4b589bd0c4f159c237800289c3147c270462382f20e8206cc0d90d9d0e0e31383828c1f16a459c46098b462ca2303c0d500620ffc26345d3921e174c20c4601833e0fda23ec503021e11f438584d7145504362b387a9142e043400288d0889b1b045f24037806e140450b88df089a043a2ffc5c90be517d601984f917c117be3bc84e08bd716743158b2c8bd309b402c81c312311776014826d00b223aa2e9c4670acd173630583a181b62ed2028c0510741171e4738928815b24a400680ac8b6f238c47841d583aa16da2e2c6a9189916de027828103fd16d634b84f50c8916ae34b84f5131d162e29886bd0af515fe152836e8af712ec2bd457d89fa1474346847c8af706ac3dd457980ae245c2b745778daa1f32035c4f50d36243c4ef806b11e10ece1d9871a8aeb242438f892f001a24a22b7c05702ee24ba2b6c17311fd15ae0b38be88ad312dc1ad43df8d2a14744b783de80c7018c544420f841e2742262c50b098a069c61c40cd805e03345a845638c3a192a2b0caa5021d04d61bf819f026915661c088dc8437099410d455786362e7a22dc16f08b5105e015841686d716541b5444d89a611322a9c50517cd154627e89708a9b00b438e454589fe2eda21ec17f08790e9e24e83a6856313d4158414b8932052a2a1c48d0b6d14e63468c0e8a6f14445b0453580522f02297c0471721107e018841e8a4b10c44a74035805600d2097c01d025d03b624e80ec8a4713d460c45218a162c2a256c04314c90d9603a8364832f065c5bf409b895a026a1a8c1a306a113b625d8c2681f70c9c07d44478bbe28720c8c191088d137e0d18a3289bb0a7455844db81c225920e8c08703a1135628780470229132e56385708993187432642d389720b4a0fbc04103ed131e5fe810e8963010450c447d8ad230943d444658d02188431f445b89ea3222224c4350865111602485a7127110f6251843c8743143c21f83a0888300b4580443f808a143c2d38a28856729d4159443d8d2e0f62215c275005212842c887ee83af075c523441f81a614040874417838209bc48c4415808a075c19081fe863b078418e441382fe034c48c43fb87fa108218fc62f063e2e6a1fac4e5003a16321eac30702fe0f5216cc50b05b10fce499800287d323cc00143e59212000a1eac02907a90eb628083ac87b716743608b1080c31abc03043d98a0630321eac503188a273431f427d84fa180a1e7c05904d224ba1e5c29b0c0505760ae8c4485ab151c16a43c98f520f1e50b8be8871703e41c540af834e02ba170c74505c10ede02080f9076d0f1607c8bcc878729544a842d794aa0b5a1b5c27109260f0c0f842d788620b5c271836a80770a5401d43c39222106a1e0c091172d0ece49e83b0817703dc31681e301750c9619280f7007e29c41d98118877b0a340e543b78a22275c50383b38332039a1d8c35f01b20ad21d7cc7d08410eb6018848518190ea614d8b5a874f0604280869d18190e96284864a8747023c64d43a18b4e2dea1cfca5506b50dd60d5853300ea0dd21cdc5190af90e6600f84ee872f14340218c688723024c240438f86c21a4c1ef4283807e26420e9c0f9008a074c141438d8baa04921c5c511161d0e1e14e8c128073096401c81ee87071a9c329437183a6024402080248137151c2ee809b09010dae021897c86cf10c454b4365833e1fc20aac18d02a90d8e0d0892686b7169c47b43598baa16842c643578f060a1a1aac3b102b10d4e31e85f486a31af429a857685b3151c16c43438072304219fca730c850c762ec81248627123412c80870a4904ee03c853702750c4612d883085eb07842ec858c85c3076c2eb802509d6120216fc54b01fe13ba16ec553144d0b6e0808b6885b31b14256857a824b167409242d7812612ac02184810b02))) (q (q (ReplayFast.packedGroup 6 0x2872118c87b03a3102c21985930b2e066e0da80cd048d0036006826a82a71a0c5684141861e140c005407984e62e0a006c00d1191005655c8a08801b00340ca40118876110c2fa400d802a01e443d800d0ffa091c27e8011028222ec1208431029903362eb84a90b3e14941fa8422801b00ac3fe8247113e0c3c06a84fd0282090406681b5029a10c445d848f03221bc4007800d02a506460a6818f82e2059413f818b10d9054e0a684311176123c139802b16a207c402b872304fe1f545a582cd036d053628384330816151c2538423084a160c00d84ee819b141c25487e50d8a0fe42058a5b180a09fc0a88057037e0994066414189fa035418782a3005612640bf857d08fa1ba4158824f0d021c1c0da81b70e3e12a42cf890b0c5a16f40a84079802a01e443d40ad894210442ae817f0d2e145c083863b0d421da203cc6ef00f1023624484a1092a22ec218815280f313e415782a30ffa1bec24f830f01aa19a43bc877b0e0e1c84617810b02fa05fc0b280ef113e0904436819704f2073c01c401584d601e40468015015a2322070c0e1033a1352056c431117610d407c887b032a0aa40da87bf06e6123c34c84d70482091c2598baf160e06442c1886d163e05ac0db85cb015900560468079002a2322076c16b0c6500562978431117621ec0ca824700560c2c244826f0dba13e4334801504821de40ad8c330fce19c4127408d81da10cc205821700f22324219845d10f6090c0ca82af048e06d4015830b092a09bc3b786eb09f21a6400a854d081e19040b5809504620232076c4330816085c03c88c90866175c43d81950546091c015826f06161b7424f84f9048215342a38ab90ccd026627a84e080f3026421888bb10f6232444f8195065200ac03c81b504e603b412380fd068209040ad818f09ea1a5c2a1886c81db09cc21888bb091e0abc38b82a90f7e00ac21a83ff09f210843bc88df0ef61f9c37987cd0e420b340e881b706ee053412081b301da0be433e4079886222ec157871700562324297824707fe13e424484210ef2237c3bd87ab0de61c840e8815106f216fc149807904fe036c02b8385037608b4227860518be1b14357824f048205040db407986f20ca4070819b00f21fc41f782290c320d1416440998866102c10b80f910f6232444f832905b2091c1ff809906f609fa10bc0f90a1e011c47a8b7b08f2161401240998e3a036c219803309f2090c2948195036a125413985f50cd2149c57f860b0eea1de446f824f02b6057c36787ab06fa21b40dd82170132153c35d835505560b1a10bc217032a09040da8439016d0dee43d88c905b210cc22e80f909b62d3c013801d008e13c4272850b048e16b420e84470b1a237c2f187cd048606541208279036e06d424a869716290b6621982d90152091c1bd807d04fe0ffc38e80db09f200cc219845d083a1dd446f86cf037606fc0a88379052608b42d785bd042e20d42918836842f085c248824086f7175c19480f909b60dec0cd8b4f003a006427284e30b1a12042fe85fb07ed1c7602b80651055107620e8719881e0abc3b74713806224541d74385891200b455f42cb838e0e1416546d382ea147c263400b805607c43908a91091a05fc36d800b17d1005e00b86d30efa1bcc20d846b014d134e5c184d316a11c461268006870b0b1c1c280e28b530cbc2d485c68e1f012449d46ad892e1a74352460186f61802339c37b0ce5171e0e386ac809b143c026897c802300bc137817d0aea002c00885c7125d17c60be84a100b21c3c2f844a384ea060c251456d8ada108200ac03300291c3e4e384408def1244242877e893f1254244877e806b060c24f826f006624243bc80350f721dfc00786d88adb1de4383856c83bb25340ee43878e8a024c1c34499891a12643bf462d805606fc6234501915610c408e44ff82fe18b215bc42112420ada251c4ff005a128c34b859108d214022b3c50b008a03e4537453781f2069c61a8536815b00ac13985f30fa61f344de88e5015914062458a790be6119c628447182fe00ac139848b0b2a1404316846988d211c452e800f11dd0fee01784970b2a14041fd4565861e0ac2266c565099a159a326c4f70c991a9628d818109ee1a9226cc4d90f5d189e184817d01aa00ac13a84a309ee1a744758be90cb2016c38586f70efd0e9e0c083a7021e1c1c3bc841908ce103a0a5c14b0832103c2e986d882971de446f87ab0de6052c313877e8e1b121c24987828e1312740c08a388d3f128413880330b2a0ffc279869d08421de446f87ab0de6189c01a87828c9b1a4428e817f0e0118a6314869f0c991c1627b851d0b661fac4c5419381fe064a16ac10105a90f7634383dc8e0300a43d746ff895e2a12372c18117d119f64c985b889af09c42c9830b0d3213e424380330cd21de446f877b0fce1f343908993123e07c40df85b886e7122c27a82710b260c2c34c86e50056060c31686f906e511b624584f50b260c2c34c83ff0066241c2a2877911be135c3d587cd0abe11b433e46f7921e189e0c1862687cb0f9438346f58dde08ec017811e8d631ac45ba45b18dbe08ec01580f28a4f149c30685b10f351bc6139830f11d51a2e306868b0fc11bbe0198031043d1bb606a830f005e11f2316c48b04e618b42f946e981aa0c3c5f446a98a3a1aa2372c18300d5) (ReplayFast.packedGroup 6 0x21b40cb80ff169a09e432e81b680fb0034193810303b62bb407d828b06f2163c2c1801b00fa02cc10e407d86f20a2c0e38327017a068c07182c512f6186435e83f1068a089411185c100f902f61bc828b038e0c9c1f783f70d7a18641658345044a088c22c85c2816700a404683ff09f6108446f87cd0de61de438380d502ae02f408782fb016627f454c823d1516081a05ec15b02ca0fbc1fb8207077e0eec33a80bd162a08f208cc015007200340bc8247001a04bc1ff88c904821ff444f8119036a13e42b382750b1e056c0ce8aff04fd04be00681c707fe232415182410ffa13e424f850b065a011407c87b5025d05e612086470ff9005601c8409001a05e41298247002a227c27d80d511920a8c0a8830d093e14d200ac5a103ca171c173820b09f60ffc01480d5055a0aa4120889f0e2a05f40e28a8900ae016c13f80150485094e1238327187e00642d081db04a6120c24488bb0bae0ae4240425387fe0a64193802901aa090405b86c502e219cc13f4179801a00e40bc8253048e168408cc02d07fe076c15182410ffa227c0a8849f0a160cb402280f900b209a408d81fd0232056c0dd80cb1231094e2d085c704370cb43fe4179970a1ff201cc039001904be01681db065a011407c802503fa27fc040858f049a2bf206ec63106b100e646482af0546091c27a86fb093e0ffc016802300721ff406a80db113e02dc0da86970b22108423e877905f61c1c3d581070cda1da407785410efd02de19381db0b422cec57680b70376246c0a840db89ea0c3434d86a5021e0f643bf870708ce19ea05bc24d0b42076c1938c3f15da054412982790bb204ba01cc023005a0ffc151849f09ea076c02280f9004a020401c81b50b22108405287790efe1eac25180b7113e136c13f4039808a0cb401184f503b616845c28b1916ca07f444f824d02a206ec34d805909b22462011c17f02f2060c3fe827f113e011426d400d84d621ec0ca800d0072036c2c7862b0046143449c801d0036011c2c68b0f08f622ec06e821b0ff9037600680390556008e06d80ab00461ff406a831d0546091c12082bd04f2127c27d85eb02ca0d0c17383c70de5036e0ca858f0c56036c2868939003a006c2c68b0f08f60374155817f09ee035445d848d0a1a2c3c29e855d0c560a8c0da8627113e0cac51e8609036619d417b83c909990aae20886370bce05b615487bd0b310376286858f02d9036e2c780ab00461ff40bf84f701aa0a8c123849f07fe018444f8265006a1c1a030c62b06561b0422686530c16185c271824f00c214745e281b68157091c2ca81b48047008c0558246807300e443d40a384ba0fa42174039801a00e406d81950a1a168c49c801b161e18ac00e858d08f622ec06e80a3043706d4139848f043614342d1893900362c3c315801d0b1a11ec45d853d0b92009c20882af057a1dbc042840d1269028e06e850d0b4624e400d8b0f0c5600742c6847b1176172427b81b509fe19d4348869d0c12192c1958617014505b649c80470ff9036e06d819482bf0cac53340db807200340b684311176036c0af821b00560a8c12381b5057a127c1ff84fb075e09cc04288df0591086e0b282bc82bf10c445d8435091a05fc27b802b0552091c0da87bf07fe0ebc139847111be11a434886f312be086c2dc40db82da10c445d8039001a0aac0af82c6802f036c02b8016858f18ac15182470ffa06d412082bd093e03e41398b1d010a06dc00185cb0df21f5454685f3113e19e45318617049d057e155815f001909f6235841a82bf056c15e815f04f90aae01c800d05560b1a164c6f300050b1e14382470ffa06d434f83ff09e603e4288827315fe227c5a7827e855700340ad817904fb1ff45ef827e82db00e4006816d05560af40b2824709f609f215ec62b04822f4443642ab89ee05fc13ec43308ba00ac15782a3048e090c0da876f093e016c139840f14b905b6219802b08ba0abc15182470ffa06d43b7849f07fe03e4288838b081e08c416e8555083609040db886d0ef213cc0b687ab0169099606a830909ee1b92101c17d02ca08bc16f81f88073003401c827d17b6007409285c900361434587853d096a11542298027095202a4208843111760c742ce862b032a0abc13c87fd04ca1dbc043840d0556090435f82d30bd612fc325889906320afc14f82bd036608ac0e7820313d10aae0bf848d07e509f60068039086222ec18e8195054609e4123802b093e096404383ff01561ff427d84210a9a237c17386f30bd60c4c12040ab87fe0a8c24f859d0c5603e4288833107162bcc32883830bd6156c33a860b048202ac279862304fd08c62848547161d008e2eb8125003a008c288833107160f6c08c81e10bd6155451241e18a2230d408a40398866175c09281cd0b3a260422e8153063a065415782a304f2091c0d9802b0ede127c1ff840f08361dec390803905e20bdc44f819187b61ff2006c00d04d5054e219840b0199003600681531191062e2ec827c82a708c443d84311176163c2c98597032a06d4123802b0a5e12a43fe84fd061e0784120850716de064425a801b0dd2114c3838a1712121d84132892f00ae09fc0c58c2110da227c1498153036d0a4e3188b1e84cb093412c86030bb209e20f0c4fd02fe123437487070e1624244878313018609e40db81e10bb2)) (q (ReplayFast.packedGroup 6 0x10c04a88c910f61a5c376815b014605d4047827f080a325a039c6970cd5014603980e300c20034123889f0ffa0e5c02180f900a20d0410288c9078221ec0c6827f04f20c2c138886d0a3e116a039c06100e502d61488a3b024501ce006824700e61ff204ac2970b4e2c5a039c1a506810186071809500c213cc1ff82af113e1dbc03982e7065e0cc437787fd01aa0e9a039c0e3012a227c34e82af0ede018431584f307fe104401c800d016a163c055807310f61ff40ed8041149a0e8c58b80d5006216340a8824d05020e9c2e482f30e0a06cc127810103b22df41538b670c520f4205ac0e3012a227c34e806109e60ffc00680b50ffa0354018870908420c2417988df10f606cc3e680410b4a293408089a1130220bc2ff40b580c2025407784f307fe003401f838b0046081429e887b016a09fa077c00d02b602f401f80f903c1038e01c81b4816b00cc28f88e0812b00340308bd918b21bbc19584f307fe104401c82af036a1ff443d86fb01aa02ac21087790e0e1eac04a8107021e03a417b81b301de02d45be409589e60ffc006806117b231643778039082221ec055842111be1f343bc87ab0eea1ff406a82a90fae06d41518637055a056c051819301fe06dc34280950f32157c30a853d0a7e2b7c3bf827904b6197a04ac039036a00345ec80a3032606dc34287fd02ea09fc62c887b05460cac28d851d0efe093c18886b704f20a14300406180c2025401c81b51192227c3fe8591061a00c432740db838e0a340fb4061801a00fc07c83c1012a01842798039036a232444f82790b221a5c06d887b03b60cb40128205012609fc45d89c503dd036e019862e8197150445d409581960c9c006804103b60a5c0ff85830b1e0e8c04a806109e60ffc01c81b511921ff443680310562108417d877903661eac08082e3016b0ee405a81b6819702543778061007206d446487fd10f616442b2409580c2003401f80f9034a0ca426d83c1050602540ed829701f600944ff81ff01260b042c788bb07ee19d401c81b5119209fc13c81510a3e09542e78a6d18c10256006803f09b601842798039036a232443d827f0d2e00cc334851f0eed01860308095017b227c0c087fc812b0184006809500820e8c051c7fd013305a4436409580c21bbc2798039001a0abc0da88c90ffa21ec37d85910d2e0c3c06a81690cd221b43bc81930e0e1f9c32181b680c300e4030800d007e03e41e082af036a232413c889f0ede164434b825f02f605bc13f886d040a023c196802510f60734019846d081e0252030c00d007e03e40ad832909b6046c271806104fe058c4364061811e08340aa4039807200343a282af048e1dbc1cb80430152054c20688c909861ff421884f507f2115406a88bb128e09e4030889f0d36060429c824f17c60c340db85d1085e14fc3d283d908e600bc040808910f6326c43640618072091c05487fd01aa054c0068043098611541fc8397119213d451f806902b614e412740398072022c030887a81171674006829b065e2c5a030c061113e0ffc27980390b3a01cc3fe8181055e1dbc006874500660994383870b0ef2243c20c840f08ce10b421784cd048606dc34a808793a6093a039c62b001a00fc07c851106622bcc0f082050ca219d40ad85cd04fd018601c800d0e8a167404585d708662fe40ad8bd909e60ffc3fe80d500c100e61ff800d11920a8c01c887b03b612c4193832d113e1ff40c080d50062036a01cc4f3001a1d142cb80330cd21dd43bc877b0e0e1c8401c889f061618bc132815b02de1ff4436803f011e325c06381cd0e2100e6383803309e60ffc0068745053a00e43fe80d5061e1ba4337815b04fe249c5e4807304861fd40a84039801a00fc07c832909b61374141827f049e032c3068098801b00341354015934a0532006c195001a00e400a407d8046076c2d2862b0b1a0c7406e85d7028622ec043807c8073008c0ed85a50c5616342e4870f065e091c3fe83ff09f600e444f80a3048217ac59681b50cea1ad413a824f016e05442d985f0816f0cbc28485c50bd6076c2d2862b0b1a071c0fe8201003609dc11885e48147008c3fe817d0e1e091c01682a3093e0abc3b780a3036a09d434e814a8147008c3fe817d0e1e091c01682a3093e076c2d2862b0b1a16a406e85d702a206dc45d805904d21a242e9892e8073008c3fe80d50e1e091c01683ff0546127c2d2862b065e076c5768bc302a2090402c817f016e06d4136864d049e185c35b86548047076c2d2862b0b1a011407c83cd029d00560ca800d002a169c02489390a0e00e412080510b4e012449c81db09ca1634273802508fe22ec01187fd0102123405140b3805207f40fd82e7049a0f9408740a382fe00a446481b5113e09d434c830d0cb2000a011c1db0b4e012449c84e50b1a139c012847f1176020428384f100a2037417a802300f902360e38a04804700a406a88c9048209e444f81b700461aca03ec133028604b41108183091a028a01cc00d03b600542d38049127213942c684e7004a11fc28384f100a20c9c5768c3f145e155c3fe80d511920a8c1208151036a06cc24c802305f6177200ac015023200e412388c9113e10ac0da40398232005401c824700fa2324120808d09f60ffc0148151036a016413685910842237c37987cd0882029c0ad81650102) (ReplayFast.packedGroup 6 0x1ce00382870e1a0a8c37b8061007600343fe803f012100e60198668800f00e401d800680c7003402181448077090401d858f001a2324083862b072e0af428480d5048e13ec018806310f603fc020832f0b8a227c54d8b17165a06dc0b381b3049a19d41ce82f3130d018e01d8107001a23241cb824709f6090428482bd0c5612bc2c785950156018435f80ef113e192c0b3860b0c2e181c12785190a561eec0d0827e8077003412084af0b1e00ec43d808b03b601041d1801501aa13f4436824707fe00c42c881b500c20a6c258808d113e07ec173815102ce06ec0318a8904fe01541b1403b801a164c2cb81d1036a18fc1234007812a01cc044800700760034464887b0c560e5c19785090b4a02dc0ed82470ca22c5c2c6815107fe13ec0188617049a172412785b312bd03fe00688c918b221ea044c09501aa01cc0448007001a21ec44f804107460054436824702ce0ffc2a94095800e01cc045c00d0ffa148443d4089800e01cc04484fd01aa0034257887b00820a5c193809513b6272c4ff8247117601540dd83ff0e250226044800c800f03fc045802f01aa001c01c800d1192227c1cb82bd0612091c0b383ff09f62ad45f440ff800e00344648397011600bc06a800d00e612bc00388c9048e18ac2848c0307fe13ec0af85190842182c2f740b98cae1fca045c039020e001e01d800d000e01cc04580b9048e010c0a68507086210d422b88bb01c70c3c27e802f055221b444f87bf04e21a640b386e90aa21c1c38581f10f9e277c0df867d11a502e6045800d00e612bc003830f0356091c021814d0a0e130405a843116de162c25686b114a611542c185850af6007c4938675049a0fac1f382e30076054412781b7036618342d9862106a5022e0068073000e0c3c27e802f00760ffc210877905521f9c3df8993049e022c21984491176162c26b889e8117001c27e802f07fe108446f87cd001a01cc257803b0a8e024c4d3848104f217242ef825b0be619fc0db40078ffa003405c80e3011601cc00680f90dfa0c5c17383c10a1600ec44f8247000e09c414982c30e4606dc45d87d51519038e021803f023d02e60458073007600341ff803309f210843bd87210ffa00fc07c86fd07820b9c18b8007913e06cc13c8271000d022e006807301131ff401f80f906521bf2039c039048100ee0da8089007600e407180ff00e608ec045811680e700e401d808901c601cc06380d5001a0ffc27d803108421de438380b9021a076c04583a3096208640f982e702ce043a086c0d503ce18ac2f5850906320b7c08640b981aa003400d804103ce17ac18c80b9021b0b9c02f87d90421038e11b808b043902260da8039048203fc12380390076031c27e80d5001a02241ff803108421dd43bc870701c6076c02085a1053612c40fd82e70376043c367815b1669038e01d887a818f003407187fd018e21ea071c041007e087a063c32d018d00ee01c800d021a00ec06d80e301fe091a01dc03900e600ec08680ef005e03541ff84fb0842227c4648779057a1c1c2b5410d80720434120824701fe06d2086c03b061e13f401780d500e6003401c808907fe19a40da889f04821de42a9856d0fce056c0b3827f0ce221b4127854b0d7225fa01dc0390076041e00682410ffa14dc464403b807601cc01c809081ff003431f814c8123003404481b5113e09043fe830b034e142c26280f90152024408d81b7048e09e418b8683006613e412b81b3039e0cfa077c2e70612086411785eb00f5032e5c18be9049a032a01dc03b01de0034021801b004e01cc01c81b5113e090412388c906120ffc27d856d0d7e08c4284827f140610ca01dc0ef061e13f400680430032009c0398039011206d444f8241048e0ffc2b6827f007605440df8263170503be006803f0ff9038e0c283970241036e10e83970189032e0ad8926818f03e437e82370096055a044c4af0e8a055a039c03900c300340da824100a31d145f88433009b175c2a38390807301342c7805101c600e41738061001a0abc123889f0ede0e5c52a80430a4a253c213840d00d6232445d845510f632541d1827910da097c2e78997011215043c7404d818e13dc0718051007201341978073062a003402083a3065a0b9c0308247017a21b40d98a550b4e03ac29280cb0219031e01c821b009b018400680db009a21ea003c1cf000d0136071805100e600e4173889f119201343fe802f0c9d01360718051113e09c40068061048e010c52a803905ce03e418b804d078206cc218827911760c440e7857680a3038c01c832b064e014443d806b8b262322028c06b001a01440218a5500720ca4193832b01c6232443d86970dda056c051808f01fe294c06384e307c60562035c03906521ff2028c061048d00e6030800d01b600e403080e300d603bc2c78051001a0abc123889f11921dbc52a80430a4a253c2138939061a164c20688bb08aa139c43d8c9503b60e8c58b8279004a21b412685cf010215043c7899681df0034077839718b202ac11d40ef801a091c46480950b2621ea035c061001a01ac06dc397048d01ae07180ef00e601440818061001a091c44f80bd11922954021830d0dda21ec0ed83a30b4e075406d886d0a4a09e441788bb132e01ac3b340fb8c6204040f1899c81df014408180e300c20034123839714aa)))) (q (q (q (ReplayFast.packedGroup 6 0x10b445d80970482151c249840100220f4c04984af090202e42c085870a120b5419d86530ca21ad430e40978022025c17e887a81732324308808c812f1bbc13580df00221ab43fe405d84ea2462008c42d1176025c21a8011004e102c02e81db048e02de2d380b8812f00440168195002200c402e842d1176009c04980971799017606a805d085a22ec21a840b002200ac014823b042e087a02ec0d5085a22ec21a840b002202dc02e80f3005e085c08340b781aa10b405b88ba81ab0044033c03310f500e617785b48023001c1248011086a102c21688bb019a091c0088039113e10b445d80510bae16840ed8125088e09ac5c28149032a1ff4032c495080213ec46481b704821844340851b0d990146049804105c100e60088051113e09ac200842d1176038406f805b0d9e1dd421a840b019a091c43d8495085a09ac20080650322232427c803880cb13ec38c841880a3004444f842d117610d420580cd048e065421688bb0bae09ac049874500a21204274887b085a22ec1c380d501c202d43fe842d1176035404980df0bae100427d80650d9e2a243ba815b142200742c6858f084210dc24886d70c220872032c42d11761d14049805500ca26dc13f4011800e0924008842d117610d4205889f036a019c12385a7009225445d084791799019e135842d117604840ca811b1192184424d805b03b6037c200859109f210842938775049e019c3cc81510a3614a41458381048209fc2a386bd03460d4426f83f709ca139c23b8479179a07d42c6411b8936016c21688bb03b609ac315870f0046169412387fd088e16345e184fb036e178c1208685023609e2090c26b01be100421688bb086a102c0498041073e31644ed8bcd05b6091c464824101f206cc2c8861109f2146c34b87fd05da1f8208dc51b02fe098438041198b4e012405cc9510f4602e204ec42d117610d43878087043900460038249013a10b445d84350022016c135840b0802037c07081b510f60abc10b86cf09361dbc1238775081e165420d40bd83c62e6a008c09d085a22ec21a826b0816100406f80e1036a21ec44f82af032a085c5ec876f048e2324035840f092618440088915083502760038249013a016c070810b04d606d443d87fd048e100406f849b015209cc48c806b017a0594315850d0482043616f886c8217016c1fe81b510f61ff42ca80a8813b001c124842d1176027407f4107885a22ec08f82d70255027621688bb01c202741358401036a21ec3fe81950482124c2ca830309f6151c2578b83134e096c13c409d800e092421688bb013a03fe0ca80b785ae091a04ec42d11760384003826b01be1004072849109e606d443d889f0ffa06541fd859506061dd43bc877b17061fd436780b70e0e1c8412d815100aa09fc08581ed04f2067c09a80e9039a02742f1894d025103f619a860e81df0aa42cd40e381ee2e6a070c1c110f503660f189f881ab175c32d40c781a600a40bf85e8817b02f4014802b043d02f643d81c108261ff205cc4770b1902de03280d880cf070c03386ce80f3070403c40b5860a0c0c09f40a981a6070413980a88157164412340a986062d42051c1c100561b6a050c04103b60282048c1c1012102860fe83bd03fd02560c082ff083d02461388638811b16440188505056d022e01680310255021e02484a712a101ce125808b00e605f4043408b82d6059409640878892175c0bf8165045e018c0fc40738892175c099821300c72ae45574007800e09aa030c34705c9013624e803b8916125c45d843105ae047200ac5230f4e23c2006c0930a8e013424081890b1200fc3e84007800e120c0068061048e0e5c02182d7119210cc00a887b00c6163c01d806b084e2c1c27a81b507f211543fe894701aa00bc13c8073113e02f413282570e060b442918087036d01ce00a887b001a018412383971192001c24182d70866018c2c78b070ffa0c3c01780d50086109c1fc806b036a00ec27a8bc900d209fc127860d0da50056003800d00c2091c16b88bb08c611842198043072e120c0ed83a3002a0d6c21f85a710da0904229845108aa028c2458c95036a09e414d80dd096202341d481fb036e0b9c19381510cea1b2415d82bf0756227c12880b90cc9018e0068061048e0b5c45d844908660e5c4648043000e120c039848b0482018c26085070b06114422a82df01161ff4017830f01c606ac2bd858b016a249c33a824f02a209342d981bf12ba234a045c061048e001c00682d71176122c12080630b06141c16f886d0866130422a846308c20e5c464848301f2069c07e8341163a0384493889f05ce0c5c0db827f049a06cc310816114ad01ce0068061048e0b5c2248433072e232402182a90f22001c24180a1036a129405484c309ea1ff41fc845501aa00bc18789470d5209e4127806917c6227c05e86ab036d018614382a3000e120c006841107fe1bdc3868409048200ec03081b5113e013421988bb08be022413f807310f6031c0ed84fb006212c4173863c80e7003420884090546001c37b8241050e1c340da8483009a10cc044827f1176117c030889f00760ffc0198073020e13ec077863c80e700cc006841108120a8c00386f704820a1c38681b509060134219808904fe22ec22f8061113e00ec1ff84f9061618f4039408980ea13b409e85f9177d) (ReplayFast.packedGroup 6 0x161c5cd4043866607fc2c18b9a807716940ed83391875008e219845d002700341ab4001801a00041fc800f050e1db43c1845d0866004c3fe803b1192008c12384030a1e011c21484250b0a03e424184b3096e009412081950102027413986d48077004c3fe800107f21454032402380460002009c00d050e1e0c22e84330eda0004007801307f2070418180650822100c267807100d6232401d819504e6123c0a080a3031e090201dc411001a0a1c3c1845d086612dc0218427084a161428384e70482009401d808f01320ac2038c5a3128614346298483096e09040ca817f15810196000824700470ffc1354011801a10cc08e84ab128500060f281c1001a004407c800104d60a1c151889f0f061f041388065091e008c03588c901220dcc26b87230482091c3ea829300e1008e00682870f060194247845d086607940e080110002227c138826b0716015c011824701221a7c39182410faa1524038ca8d036d01960f281c10022000444f82fd04e20a1c373826b01be00340ca80b900d623240488b510c221c6c032893d037a01c205cc00d050e1e0c0f2801101f200fc1e082790b9e117421982ad0382000444f82fd04e2144402b83250046091c0d98091090e073c1c9872104721dec13e40a98b2e17d201bc17f006d013e02783c2814b13e4334409d8b261a8a04dc4f50a75021627b866e80f3144c3224061842e047202bc04717b5007625b8baf01f2066460b834102720a8419e812900c208aa000c0f904d60034000806b002e0a1c12188c90f06184400e819504e6123c0f887230faa277c16685b5036e0ddc120401d801a090c1358c07184609e4120825b12461a8a00bc2ad05ce0bac18281e90c6a02f2000c3d3055a09ac06f800d17b2144419b80bf0176163c2d18287000206540d982470f061c343ac827305d6134c03c801703e2016426884f30e360acc120893d054a298c15a836f0cc21872008c87b055a039413580df01c200340088273050e090c3fe87830606015c13f801d00d62324054809b09fa015402c82410aea0544299892d113d015e02b817115390076315800d050e1e0c247830300021d643b98243054609cc135827f013a163c2ca8023081a14345ed806d003a006c2c68b0f0b9214f4052889f02fa189c1f98241010a0432052c50d04fe003412182ad04d60c7c0d980a50172031c12086c314b502e61e9827f001a090c06f815106fe029c13d8240814f13dc0bf84c707ae158428e857e814b182c309864b0d6e093a04ec62b001a0a1c3c1848f0606090c139826b0152026c0f8805500b2090439081510a1214cc16f89bd125a21b4101836c813713dc0054063855a0bf418182eb00c604b2043c50d0b460d9c214847500362c3a008c2ad01ca09ac06f800d010e01ac05a8287032a090c46487fd0dce1e0c30884fd002201942d5889f0482162c127852b0d15004627e800d0486065406f827f00ea004412384b700862f744368097113e024434c81670aa1025e006824306ca0dd412786a90481004600684870e2600445c1408784d6037c0068287032a090c3fe86e70f060e5c1818023048e121c27d83af0e262e0c3bc805504ce1c1c03880cb0cde12ec120406d889e11544a1406587660242031c14700bb04040f1831e80b713dc369405185fa0c1410c40238b2a091a008c26700e100360038249085a22ec21a840b00a2085c123805101f210b445d800d03b601140128093002200b40ca4011885a22ec028800d008a03e40ed80250126020401181d304d61004008828704f223240ca877304ba13e402d8495081e2c9c053400d80ce10b445d80e100ba014413580df08020044143887b036a1dcc17e85d7081e00340ca805b092a0ed420b824102d6018c436400d885a22ec0da85d701f2040c1358011012600fc3a280250bb60f040068481039a06dc13c82410a7a1a2412b84910a3613cc036405d80a203e421688bb00ba076c022802303620094040809304d600440ca88c910da13e42c8816b01490176033842d01c209ac2008011050e21ec3b982fd081e0daa028c42d117610d4205805d03b601440328119023d01960288065085a22ec21a840b0335019602880650052025a032c01105fe014402e826b01be1ab4032808700b605f413a849b11d613f404e8246810f10b445d843501e6021c11f4065802209ac356842d117610d4205809300820e7c1d182db179a031407a810901d213ac2578167072a269c240810501e2177c50b825f02261d841ee405180ba1ff421688bb03b609ac06f801105fe00c405c805100b605f4365825d04f206d418e809b01ba0192028c0b9085a22ec0da8051032902e613584fb0062004417f80df085a100424982870ee6103c20c87790e0e043c0be816700e7065464e886c80bb1ff4039842d1176038413580df080210d4205801105fe017405c805b02fa00a43678a890e0613f427b810501d203541188117019a061206ac42d117610d420580c5019a055a02ec0e104d6037c20080110172016c0be80290936017205cc073012f10b407f88ba80e7038413580df080200441e986ef012e016c24a810b00e6105c10f82ff0dc5025e37780970ffa10b445d80b9032a1cc40da40b9832a004417f826b01be10b445d8093048206d424886a50e8a176c34481b6812f1ff40ca800704d6)) (q (ReplayFast.packedGroup 6 0x16fc14a822c809f013c18382ef025a00340a3404f855a04fc10c82ed03d20036080800c802b0054218826b1176007c02487fd11920a8c44f800f032a12640bf8c450e0e1c2c4848779121e030c0db85d50d5e18c4627887b0626029413c82470b3e0bd200fc4f509ee04fa00cc4bd01ca186c21885a103b6010464e829b014207ec06e81cb0ab616fc1448a1f13a20f2c00f83ed0d92161c0d784ef0032145a00ac04904d6037c21888bb0ffa232444f84f7060e01a45e4824f04fe1a340ba803b00120052024c0010369006602481db088a139c01285a7193a15a403a837108a2114c09b80b103f6072c1c48229003204ea00ac51d0029003631a800c80570004015404d80a20132014c2e700020ab40c28301060a0bbc03d803d030e076c022802880870114190841503fa0a3c0e5402784d209740a8802704f100e6174830103d100be03f8218805700f41758186804f16fc0c5401d84d2016454e401184ba09e2006c31b03ad001605a808103cd0006013800500020044205843308ba021c01c800c8023009c002800100560044019801c80230e5c2038010805700ac15683b7000900ae0138001008600bc00e8001009e009e00284310056053c00080670002009c0028bdb048d00ae0008027000a2f6c12380310ff90016030800500020034016802b00e10036006824480c301840358001005621ea030c061000210fc035806f805a091a035c00503290186002800f000100e601680388053310c07b858303ad003e3fe802903290016007800d000a000400e802f0066102c219806100850076006806e801f10c445d8085000a000401385e7055a09ac46486110c36072443d80f900d60c1401983c1048e09e425b850f175e23d412d85cf160e1154229800f0b0a160c12082df163e069c5c980af0f76032407386c705420e24115801d0cca04e41a58208810b00140398000810302d4183821e80e71ff4017887a800b001400080270866024c1e2804f808600c4219845d009e00e2021c00d0261001621888bb010201cc000802704d6091c46480f909f2121c0558611078209e42e78005113e0c0434c89b91065001615187c101f2076c00080050012009c156800d0c8e0a5c1998043048227fc0d9869703960bbc265820b0d5216e2040c7fd00e60004018824680e710fc3fe843103b6169c135844509ca16342e48001004e139c0128081134a327445d8411050e232443682410ee615040b486970916103449884cc809b079c18080828077147c04281750b6d006e1af8177129215ba00ccbcb0cc9004e1c086b70cc5003e245803a8003003c000887a801f004c007845d029e1174219800f003209ac4648611087e03e412380ab090e0ffc27c83af0ef2237c3f387cd059a06dc3188b1d0482026c34b85b5113e15c417380fb0365003e00987fd0036003c026848701a6169422e843303b600642f3828704d6227c3b983ff09f60bfc31583a70b1a090428482df10da059c0878707142e24243bc87610db20e3c0ca824f008212ec35a85310ae613ac2a483c10bc9013600780478e1e091a00dc7fd001e006402382ad066a076c2d28c430036035c050826b032a06cc1ff84fb0c560bb45e18241006e05fc37981eb083d011e156833503b616946218049048d003e3fe8047001e121c13588c9113e18441ff808c808f1ff4069800f08ba10cc156828704d623243ce8611060e039402680470329003e12387fd088a141c00780d3003209ac464889f04820c1c34c848b030219641ec846f0a82000c039400f855a076c2d3804918860c6c17383d301a611742198019054609ac46481b30eae184427e89a51452039412084e7091600940408047032a05fc059868f11d617740dd800f014d011e14b804680771a5c52585b4807300342804019849a0004156801910f6008c21888bb03b6011401d826b1192184421f80f9048e0ffc2c884f9075e1de43f3808f032a09d444f86470071023e126803b119210fc123859101f2184402281db055a0dc413c825f113e308c01cc043048200e40d94019849a0004156887b0ffa034c00c8023086222ec0ed828704d623243ce8611060e0394023819504c209e402682470092169c4d28a290482139421e858d0a7e17840db404d89fa00341ff8591075e1dd43bc87990e0e1eac3f38693015a264c2964047860e034c000887b193a21b402382470b4e269451b824102b6013434b854107b1011e436830709fa184406983ff090e16440468421113e1de404b870702ba09fa00cc7fd01a6000443d82ad0b4a008c21888bb03b618ac00c858d008e0654130827504f2227c2f08335178618940db8241036605fc29f868505da0eb2023c023086222ec13584fb090e0ffc143877303b616941268041014207ec17383350396227c12f83a704f21bfc1204019855a09ac06f81db000201c421888bb049a1694387862b023e1634047804701e60cd45e1848f04c207fc06280f1003213dc0bf85e105da043c089870b0d0a14fc509408f83b61694315858d0c6e09340208c9d014207ec07a82e706460cd40e58109019e03ac12f816701e22a142f084830976044c06d86870a7e13dc4684071801a01bc219811d03b6012420580b680cb0bfc1838218808f03cc13a80ce8033076c024801b003203cc084826104da0c6c078812703ba) (ReplayFast.packedGroup 5 0xebc0be86d08023011c001400983b6037438784090b4a18ac21884bd193a0a6c00f80a10082156c0fd81cb0b7e287c1d486490731001615680030c5616940ed8049063a227c36080fd066a0a6426481cb0b76317c1c0844b089e08a41f883490025000e1568003000a00a400885a103b60024021803880230014173800301f20ab4026801703ce0bbc02f863503c6038a004c003055a001401485a1170a076c021802e800b000c21888bb04d6001446480490a5e00240708011048e0ffc27c86df032a21ec244826f0b2e2e0a008c4310a5e1024156826b0c2222ec007824707fe21ec1208597006612142a2400f807e03e400840098006012429782ad11920014004800f00de0652007c4310a5e0ab40ed85a100860374004800f117606541208247036606dc24484b90d06009c00d80ed04fe2d5c436400f84d6184421888bb09ea0a8c0ca81b3036e12640c184651312030a004c1db01ba1684022852f081203e421884bd0096327414d801f03f6156c0e585bf05120f2c08885ec800b000c46480490a5e0014004800f170a16c2007c0cf005a08ca004c0090a5e0ab41358611001e019c123400f886214bc20488bb04d62e140ed8c9d003e2ee406780dd03f208bc11a84f9090a06e40b18681074100162188003009214bc13588c90c22037c45d800f000a00c444f81950482091c43d84890a1612e40d486c507fe0e6c054403188620ab407081c904d6037c45d84f50546227c0ca824710f612641ff8597070a2e0c354805500b20934127855902a1003e13580df000a003c00a401181121b82007c52f113e091c43d806907fe165c354824e800b2e1444f4003800a0044002800300920ab430d88c900621ff412084b904d613f430880df086222ec007819502fa31143838703121224f41e781510b7e00ec070856107620d3c1b0827f049e14cc476403b82fa16840ed8905004e037413c82d1036d00c63fe804904d623243088005000613f400c401f897a16840ed8041053607ec0e585bf00ee083c144401984d6037c120863f0812091c044803107fe09fc0b9835f01a2158429581c3049e054403b8b58800b0ab400c804f000900663fe88c90006012400c826b0c2213f413580df113e003c0ca8241184212e4362827f180a05c40a881c306d2158200cc0490006005644f8bf10481004617f8301027d000e00c801507a6012413580df086222ec3fe88c90546003c0ca80650302184434d849907aa19dc32c83d90c3e163c23782f50022000a00cc431055a01242ae801901c2072445d8005002a09ac00f80df0ffa232403981810c221a6c2b0803b069e0d7413f815100ea))) (q (q (ReplayFast.packedGroup 4 0x5e21880030016053c43d40158006002c02b82468027157421882ad0006002c1c5851101f2000401f81b50b3a12f40098115031a156c35389d30c3a2d02009c4bd007e0e2c218807503322f74060855b00420e32008c0010006002c0da83db113d002e156800b0006039400881c9009200541e9801304820c742ce862b08621afc28484b90bd60b7c325833b013e187408081e301b200942dd85311866014c58681ad00da0a7c1c487db069a08ac11383890bee158a009c7fd04d6004c27d800b002a000c024859d0c560064120860b0d7e0e92005c7fd086222ec005826b002e000c0088049063a006a005c017000600442188049063a038431b826b117600040054017886222ec009848504d613cc02484bd002a000c18e859d00221ff443d82790302025412b83df0e16093c48789d3085e06da00ac0030092005444f82d3048100563fe80030022005c00a843100920c7413588bb0037065443d827904b20c4c01b86f2802f09ac00084311176000c31b801101c2012418e801500171ff40ca887b02da09e427b82590015005602480150022000c5fd86f5009209ac06f801307fe1ff444f80691792093c13f861300b5004e0018bfb048d00460018637055a09ac06f8431117600040f28049000a002400883ff01161ff4077819509f6) (ReplayFast.packedGroup 3 0x47c09584f300f9001600582e700060ab4006859d03be002c00182ad00c6001410f808305da017402f400d80160b9c0018431055a000403d800d029e02ec015400d8016000c156800100c6062401e82ed001a061a005c00304d610c445d80010016015c0a780e10022004c00781b5048e0ffc36f8017032a090413780790af209fa007c0130006002c02b8409055a012400782408027005c21880030016053c00988bb055a09ac00a86df090a13cc1ff800101be03841c5853d036a0c7400881c90546065401a826f03061eac2bc8a9d07be00742668b23085e09fc02a824f02a219d428c81b70b760e2411582cf0cc5)) (q (ReplayFast.packedGroup 1 0x1c124802300020ab4218800300160b9c00282fd0012053c1f0803c8013002c00282ff05fa0f4c1738003055a09ac0008189043e17ac38780090266) (ReplayFast.packedGroup 0 0x42a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28562 : (runProg 6 (evenMask 217) (s28562,get4 s28562 0) p28562).2 = 0 := by rfl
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
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1845 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38] (by decide))
  have Z1907 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [37, 38] (by decide))
  have Z1923 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3994 := (m.outerC [1, 7, 49] (by decide))
  have Z4015 := (m.outerC [1, 11, 49] (by decide))
  have Z4035 := (m.outerC [1, 13, 49] (by decide))
  have Z4038 := (m.outerC [1, 13, 59] (by decide))
  have Z4045 := (m.outerC [1, 14, 26] (by decide))
  have Z4054 := (m.outerC [1, 14, 49] (by decide))
  have Z4058 := (m.outerC [1, 14, 61] (by decide))
  have Z4059 := (m.outerC [1, 14, 62] (by decide))
  have Z4072 := (m.outerC [1, 19, 49] (by decide))
  have Z4089 := (m.outerC [1, 21, 49] (by decide))
  have Z4105 := (m.outerC [1, 22, 49] (by decide))
  have Z4120 := (m.outerC [1, 25, 49] (by decide))
  have Z4134 := (m.outerC [1, 26, 49] (by decide))
  have Z4147 := (m.outerC [1, 28, 49] (by decide))
  have Z4159 := (m.outerC [1, 31, 49] (by decide))
  have Z4170 := (m.outerC [1, 35, 49] (by decide))
  have Z4180 := (m.outerC [1, 37, 49] (by decide))
  have Z4189 := (m.outerC [1, 38, 49] (by decide))
  have Z4197 := (m.outerC [1, 41, 49] (by decide))
  have Z4210 := (m.outerC [1, 47, 49] (by decide))
  have Z4217 := (m.outerC [1, 49, 55] (by decide))
  have Z4218 := (m.outerC [1, 49, 59] (by decide))
  have Z4219 := (m.outerC [1, 49, 61] (by decide))
  have Z4220 := (m.outerC [1, 49, 62] (by decide))
  have Z4664 := (m.outerC [7, 37, 49] (by decide))
  have Z4994 := (m.outerC [13, 22, 62] (by decide))
  have Z5449 := (m.outerC [21, 22, 49] (by decide))
  have Z5503 := (m.outerC [21, 31, 49] (by decide))
  have Z5623 := (m.outerC [22, 31, 49] (by decide))
  have Z6114 := (m.outerC [37, 47, 49] (by decide))
  have Z6123 := (m.outerC [37, 49, 61] (by decide))
  have Z6273 := (m.outerC [1, 49] (by decide))
  have Z6302 := (m.outerC [7, 11] (by decide))
  have Z6305 := (m.outerC [7, 19] (by decide))
  have Z6311 := (m.outerC [7, 31] (by decide))
  have Z6312 := (m.outerC [7, 35] (by decide))
  have Z6313 := (m.outerC [7, 37] (by decide))
  have Z6317 := (m.outerC [7, 47] (by decide))
  have Z6318 := (m.outerC [7, 49] (by decide))
  have Z6325 := (m.outerC [11, 14] (by decide))
  have Z6326 := (m.outerC [11, 19] (by decide))
  have Z6328 := (m.outerC [11, 22] (by decide))
  have Z6330 := (m.outerC [11, 26] (by decide))
  have Z6332 := (m.outerC [11, 31] (by decide))
  have Z6333 := (m.outerC [11, 35] (by decide))
  have Z6334 := (m.outerC [11, 37] (by decide))
  have Z6338 := (m.outerC [11, 47] (by decide))
  have Z6339 := (m.outerC [11, 49] (by decide))
  have Z6341 := (m.outerC [11, 55] (by decide))
  have Z6342 := (m.outerC [11, 59] (by decide))
  have Z6344 := (m.outerC [11, 62] (by decide))
  have Z6352 := (m.outerC [13, 31] (by decide))
  have Z6359 := (m.outerC [13, 49] (by decide))
  have Z6365 := (m.outerC [14, 19] (by decide))
  have Z6371 := (m.outerC [14, 31] (by decide))
  have Z6372 := (m.outerC [14, 35] (by decide))
  have Z6377 := (m.outerC [14, 47] (by decide))
  have Z6378 := (m.outerC [14, 49] (by decide))
  have Z6381 := (m.outerC [14, 59] (by decide))
  have Z6387 := (m.outerC [19, 26] (by decide))
  have Z6389 := (m.outerC [19, 31] (by decide))
  have Z6390 := (m.outerC [19, 35] (by decide))
  have Z6391 := (m.outerC [19, 37] (by decide))
  have Z6395 := (m.outerC [19, 47] (by decide))
  have Z6396 := (m.outerC [19, 49] (by decide))
  have Z6398 := (m.outerC [19, 55] (by decide))
  have Z6399 := (m.outerC [19, 59] (by decide))
  have Z6407 := (m.outerC [21, 35] (by decide))
  have Z6413 := (m.outerC [21, 49] (by decide))
  have Z6423 := (m.outerC [22, 35] (by decide))
  have Z6428 := (m.outerC [22, 47] (by decide))
  have Z6429 := (m.outerC [22, 49] (by decide))
  have Z6444 := (m.outerC [25, 49] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6458 := (m.outerC [26, 49] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6471 := (m.outerC [28, 49] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6483 := (m.outerC [31, 49] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6489 := (m.outerC [35, 37] (by decide))
  have Z6490 := (m.outerC [35, 38] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6494 := (m.outerC [35, 49] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
  have Z6504 := (m.outerC [37, 49] (by decide))
  have Z6506 := (m.outerC [37, 55] (by decide))
  have Z6513 := (m.outerC [38, 49] (by decide))
  have Z6521 := (m.outerC [41, 49] (by decide))
  have Z6534 := (m.outerC [47, 49] (by decide))
  have Z6536 := (m.outerC [47, 55] (by decide))
  have Z6537 := (m.outerC [47, 59] (by decide))
  have Z6539 := (m.outerC [47, 62] (by decide))
  have Z6541 := (m.outerC [49, 55] (by decide))
  have Z6542 := (m.outerC [49, 59] (by decide))
  have Z6543 := (m.outerC [49, 61] (by decide))
  have Z6544 := (m.outerC [49, 62] (by decide))
  have Z6549 := (m.outerC [55, 59] (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u51 := (R u115 Z2575 115)
  have u33 := Z3893
  have u97 := Z3894
  have u107 := (R (R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u106 106) u109 109) u121 121)
  have u43 := (R u107 Z2170 107)
  have u99 := (R u115 (R u107 (R u67 Z1830 67) 107) 115)
  have good : Claims4 f s28562 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4038 u66 66),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1041,Z1749,Z2888⟩,⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z300,Z300⟩,Z1233,(R Z2028 u99 99),Z3270⟩,⟨(R u107 (R u67 Z558 67) 107),Z1426,Z2241,Z3432⟩,⟨Z796,Z1560,(R u115 (R u113 Z2602 113) 115),Z3663⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R (R Z4210 u50 50) u66 66) u114 114),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1140,Z1863,Z3006⟩,⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z353,Z353⟩,Z1249,Z2049,Z3292⟩,⟨Z621,Z1447,Z2343,Z3514⟩,⟨Z818,Z1584,(R u115 Z2661 115),Z3747⟩⟩,⟨⟨⟨(R u67 Z173 67),(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z173 67),(R u67 Z173 67)⟩,Z1184,(R u37 Z1932 37),Z3076⟩,⟨⟨Z401,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z401,Z401⟩,Z1350,Z2074,Z3308⟩,⟨Z742,Z1487,Z2391,Z3568⟩,⟨Z897,Z1609,Z2780,Z3813⟩⟩,⟨⟨⟨Z263,(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z263,Z263⟩,Z1211,(R u37 Z1979 37),Z3158⟩,⟨Z497,Z1410,Z2143,Z3353⟩,⟨Z780,Z1532,Z2457,Z3616⟩,⟨(R u115 (R u67 Z981 67) 115),Z1654,(R u115 Z2831 115),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4059 u66 66),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R Z1781 u66 66) u97 97) u106 106) u114 114),Z2892⟩,⟨⟨Z320,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6429 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z320,Z320⟩,Z1237,Z2037,Z3274⟩,⟨Z588,Z1430,(R u107 Z2255 107),Z3437⟩,⟨Z806,Z1565,(R u115 (R u113 Z2614 113) 115),Z3674⟩⟩,⟨⟨⟨Z152,(R (R (R Z4220 u50 50) u66 66) u114 114),Z152,Z152⟩,Z1145,(R Z1887 u99 99),(R u107 Z3031 107)⟩,⟨⟨Z377,(R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z377,Z377⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),Z2062,Z3296⟩,⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z1451,Z2347,Z3530⟩,⟨Z822,Z1591,Z2672,Z3760⟩⟩,⟨⟨⟨(R u67 Z177 67),(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z177 67),(R u67 Z177 67)⟩,Z1199,(R u101 Z1951 101),Z3097⟩,⟨⟨Z405,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6542 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z405,Z405⟩,Z1356,Z2082,Z3313⟩,⟨Z749,Z1507,(R u107 Z2414 107),Z3574⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z1616,Z2787,Z3826⟩⟩,⟨⟨⟨Z267,(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z267,Z267⟩,Z1215,(R u37 Z1989 37),Z3235⟩,⟨Z512,Z1414,(R u107 (R u105 Z2208 105) 107),Z3380⟩,⟨Z784,Z1536,Z2461,Z3635⟩,⟨Z1011,Z1668,Z2851,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z4120 u50 50) u66 66) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1116,Z1837,Z2962⟩,⟨⟨(R u67 Z332 67),(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z332 67),(R u67 Z332 67)⟩,Z1241,Z2041,Z3278⟩,⟨Z610,Z1434,(R u107 Z2259 107),Z3464⟩,⟨Z810,Z1576,Z2645,Z3689⟩⟩,⟨⟨⟨Z156,(R (R Z5503 u50 50) u114 114),Z156,Z156⟩,Z1167,(R u101 Z1908 101),(R u115 (R u107 Z3042 107) 115)⟩,⟨⟨Z387,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z387,Z387⟩,Z1329,Z2066,Z3300⟩,⟨Z689,Z1455,Z2369,Z3536⟩,⟨Z827,Z1601,Z2748,Z3764⟩⟩,⟨⟨⟨Z187,(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z187,Z187⟩,Z1203,(R u101 Z1955 101),Z3102⟩,⟨Z472,Z1381,(R u41 Z2120 41),Z3331⟩,⟨Z760,Z1520,Z2418,Z3579⟩,⟨(R (R Z962 u3 3) u51 51),Z1622,Z2807,Z3830⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1219,(R u37 Z1993 37),Z3258⟩,⟨(R u67 Z543 67),Z1418,Z2223,Z3393⟩,⟨Z788,Z1546,Z2480,Z3647⟩,⟨Z1015,Z1673,Z2864,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R (R Z4170 u50 50) u66 66) u114 114),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1126,Z1859,(R (R (R Z2993 u106 106) u114 114) u121 121)⟩,⟨⟨(R u67 Z344 67),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6471 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u67 Z344 67),(R u67 Z344 67)⟩,Z1245,Z2045,Z3282⟩,⟨Z615,Z1443,Z2329,Z3508⟩,⟨Z814,Z1580,(R (R Z2649 u50 50) u51 51),Z3708⟩⟩,⟨⟨⟨Z160,(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6273 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z160,Z160⟩,Z1173,(R u37 Z1927 37),Z3057⟩,⟨⟨Z395,(R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z395,Z395⟩,Z1342,Z2070,Z3304⟩,⟨Z721,Z1459,(R (R Z2377 u106 106) u109 109),Z3542⟩,⟨(R u49 (R u1 Z850 1) 49),Z1605,(R (R Z2759 u50 50) u53 53),Z3771⟩⟩,⟨⟨⟨Z259,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6339 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z259,Z259⟩,Z1207,(R u101 Z1960 101),Z3109⟩,⟨Z476,Z1386,(R u41 Z2124 41),Z3335⟩,⟨Z775,Z1526,Z2428,Z3602⟩,⟨(R u115 Z971 115),Z1648,(R u115 Z2820 115),Z3850⟩⟩,⟨⟨⟨Z293,(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z293,Z293⟩,Z1229,(R u101 Z2007 101),Z3266⟩,⟨(R u107 (R u67 Z547 67) 107),Z1422,Z2237,Z3399⟩,⟨Z792,Z1556,Z2485,Z3656⟩,⟨Z1037,Z1731,Z2881,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z4045 u66 66),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1042,(R (R Z1752 u33 33) u50 50),Z2889⟩,⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6413 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z308,Z308⟩,Z1234,Z2030,Z3271⟩,⟨Z565,Z1427,Z2242,Z3433⟩,⟨Z797,Z1561,(R u115 (R u113 Z2603 113) 115),Z3665⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R (R Z4217 u50 50) u66 66) u114 114),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1142,(R Z1884 u99 99),(R (R (R Z3020 u43 43) u51 51) u57 57)⟩,⟨⟨Z374,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z374,Z374⟩,Z1251,Z2050,Z3293⟩,⟨(R (R (R Z643 u5 5) u9 9) u45 45),Z1448,Z2344,Z3515⟩,⟨Z819,Z1586,(R u115 Z2662 115),Z3756⟩⟩,⟨⟨⟨(R u67 Z174 67),(R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z174 67),(R u67 Z174 67)⟩,Z1195,(R u37 Z1933 37),Z3077⟩,⟨⟨Z402,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z402,Z402⟩,Z1353,Z2075,Z3309⟩,⟨Z745,Z1488,Z2392,Z3569⟩,⟨Z900,Z1612,(R (R Z2781 u114 114) u117 117),Z3817⟩⟩,⟨⟨⟨Z264,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6359 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z264,Z264⟩,Z1212,(R u37 Z1980 37),Z3208⟩,⟨(R (R (R Z507 u66 66) u73 73) u106 106),Z1411,(R u107 (R u105 Z2197 105) 107),Z3372⟩,⟨Z781,Z1533,Z2458,Z3617⟩,⟨(R u115 (R u67 Z982 67) 115),Z1656,(R u115 Z2832 115),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z4072 u50 50) u66 66) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1095,(R (R (R (R Z1782 u66 66) u97 97) u106 106) u114 114),Z2946⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6444 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,Z1238,Z2038,Z3275⟩,⟨Z589,Z1431,(R u107 Z2256 107),Z3439⟩,⟨Z807,Z1572,(R u115 (R u113 Z2616 113) 115),Z3675⟩⟩,⟨⟨⟨Z153,(R (R Z4664 u50 50) u114 114),Z153,Z153⟩,Z1146,(R Z1888 u99 99),(R u115 (R u107 Z3033 107) 115)⟩,⟨⟨Z378,(R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z378,Z378⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z2063,Z3297⟩,⟨Z671,Z1452,Z2348,Z3531⟩,⟨Z823,Z1592,Z2674,Z3761⟩⟩,⟨⟨⟨Z184,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z184,Z184⟩,Z1200,(R u101 Z1952 101),Z3099⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6543 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z459,Z459⟩,Z1357,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u43 43) u45 45) u57 57),Z3314⟩,⟨Z756,Z1511,(R u107 Z2415 107),Z3575⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z1617,Z2795,Z3827⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1216,(R u37 Z1990 37),Z3236⟩,⟨Z518,Z1415,(R u107 (R u105 Z2209 105) 107),Z3384⟩,⟨Z785,Z1538,Z2465,Z3637⟩,⟨Z1012,Z1669,Z2861,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z4134 u50 50) u66 66) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1117,Z1840,Z2965⟩,⟨⟨(R u67 Z333 67),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6458 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u67 Z333 67),(R u67 Z333 67)⟩,Z1242,Z2042,Z3279⟩,⟨Z612,Z1440,Z2268,Z3465⟩,⟨Z811,Z1577,Z2646,Z3697⟩⟩,⟨⟨⟨Z157,(R (R Z5623 u50 50) u114 114),Z157,Z157⟩,Z1169,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),(R u115 Z3043 115)⟩,⟨⟨Z388,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z388,Z388⟩,Z1331,Z2067,Z3301⟩,⟨Z691,Z1456,Z2370,Z3538⟩,⟨(R u49 (R u1 Z840 1) 49),Z1602,Z2749,Z3765⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1204,(R u101 Z1956 101),Z3103⟩,⟨Z473,Z1382,(R u41 Z2121 41),Z3332⟩,⟨Z771,Z1521,(R u107 Z2425 107),Z3581⟩,⟨(R u67 Z968 67),Z1625,(R (R Z2808 u51 51) u53 53),Z3831⟩⟩,⟨⟨⟨Z287,(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z287,Z287⟩,Z1220,Z2002,Z3262⟩,⟨Z544,Z1419,Z2234,Z3394⟩,⟨Z789,Z1547,Z2482,Z3649⟩,⟨Z1032,Z1674,Z2865,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R (R Z4180 u50 50) u66 66) u114 114),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1127,Z1860,(R (R (R Z2996 u106 106) u114 114) u121 121)⟩,⟨⟨(R u67 Z345 67),(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z345 67),(R u67 Z345 67)⟩,Z1246,Z2046,Z3283⟩,⟨Z616,Z1444,Z2340,Z3509⟩,⟨Z815,Z1581,(R (R Z2650 u50 50) u51 51),Z3710⟩⟩,⟨⟨⟨Z161,(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z161,Z161⟩,Z1174,(R u37 Z1928 37),Z3073⟩,⟨⟨Z398,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6513 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z398,Z398⟩,Z1344,Z2071,Z3305⟩,⟨Z722,Z1460,(R (R Z2378 u106 106) u109 109),Z3543⟩,⟨Z883,Z1606,Z2774,Z3773⟩⟩,⟨⟨⟨Z260,(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z260,Z260⟩,Z1208,Z1976,Z3135⟩,⟨Z477,Z1392,(R u41 Z2125 41),Z3337⟩,⟨Z777,Z1527,(R Z2432 u109 109),Z3613⟩,⟨(R u115 (R u67 Z972 67) 115),Z1649,Z2821,Z3854⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6396 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1230,(R u101 Z2017 101),Z3267⟩,⟨(R u107 Z548 107),Z1423,Z2238,Z3424⟩,⟨Z793,Z1557,Z2486,Z3658⟩,⟨Z1038,Z1742,Z2883,(R (R (R Z3994 u50 50) u66 66) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z4054 u50 50) u66 66) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1070,(R (R Z1756 u33 33) u50 50),Z2890⟩,⟨⟨Z309,(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z309,Z309⟩,Z1235,Z2035,Z3272⟩,⟨Z586,Z1428,Z2243,Z3434⟩,⟨Z804,Z1562,(R u115 (R u113 Z2605 113) 115),Z3668⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),(R (R (R Z4218 u50 50) u66 66) u114 114),(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,Z1143,(R Z1885 u99 99),(R (R (R Z3025 u43 43) u51 51) u57 57)⟩,⟨⟨Z375,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z375,Z375⟩,Z1255,Z2056,Z3294⟩,⟨Z647,Z1449,Z2345,Z3527⟩,⟨Z820,Z1589,(R u115 Z2663 115),Z3758⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z175 67),(R u67 Z175 67)⟩,Z1196,(R u37 Z1934 37),Z3078⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z403,Z403⟩,Z1354,Z2076,Z3310⟩,⟨Z747,Z1503,Z2402,Z3570⟩,⟨(R Z905 u50 50),Z1613,(R (R Z2782 u114 114) u117 117),Z3823⟩⟩,⟨⟨⟨Z265,(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z265,Z265⟩,Z1213,(R u37 Z1981 37),Z3209⟩,⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z1412,(R u107 (R u105 Z2199 105) 107),Z3375⟩,⟨Z782,Z1534,Z2459,Z3618⟩,⟨Z989,Z1659,(R Z2837 u117 117),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z4089 u50 50) u66 66) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1111,(R (R (R (R Z1808 u3 3) u33 33) u43 43) u51 51),Z2958⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1239,Z2039,Z3276⟩,⟨Z590,Z1432,(R u107 Z2257 107),Z3441⟩,⟨Z808,Z1574,(R u115 (R Z2626 u99 99) 115),Z3680⟩⟩,⟨⟨⟨Z154,Z4994,Z154,Z154⟩,Z1147,(R u37 Z1892 37),(R u115 Z3034 115)⟩,⟨⟨Z379,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z379,Z379⟩,Z1307,Z2064,Z3298⟩,⟨Z679,Z1453,(R Z2353 u45 45),Z3533⟩,⟨Z824,Z1599,(R Z2680 u114 114),Z3762⟩⟩,⟨⟨⟨Z185,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z185,Z185⟩,Z1201,(R u101 Z1953 101),Z3100⟩,⟨⟨Z470,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6544 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z470,Z470⟩,Z1359,(R u41 Z2118 41),Z3315⟩,⟨Z758,Z1512,Z2416,Z3577⟩,⟨Z936,Z1618,Z2796,Z3828⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6378 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1217,(R u37 Z1991 37),Z3244⟩,⟨(R (R (R Z534 u3 3) u9 9) u43 43),Z1416,(R u107 (R u105 Z2212 105) 107),Z3386⟩,⟨Z786,Z1539,Z2471,Z3639⟩,⟨Z1013,Z1670,Z2862,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z4147 u50 50) u66 66) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1118,Z1845,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z336,(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z336,Z336⟩,Z1243,Z2043,Z3280⟩,⟨Z613,Z1441,Z2269,Z3488⟩,⟨Z812,Z1578,Z2647,Z3701⟩⟩,⟨⟨⟨Z158,(R (R Z6114 u50 50) u114 114),Z158,Z158⟩,Z1170,Z1924,(R u115 (R u107 Z3045 107) 115)⟩,⟨⟨Z389,(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z389,Z389⟩,Z1333,Z2068,Z3302⟩,⟨Z718,Z1457,Z2371,Z3539⟩,⟨(R u49 (R u1 Z846 1) 49),Z1603,Z2750,Z3767⟩⟩,⟨⟨⟨Z247,(R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z247,Z247⟩,Z1205,(R u101 Z1957 101),Z3104⟩,⟨Z474,Z1384,(R u41 Z2122 41),Z3333⟩,⟨Z772,Z1522,(R u107 Z2426 107),Z3591⟩,⟨(R u115 Z969 115),Z1646,(R u115 Z2818 115),Z3832⟩⟩,⟨⟨⟨Z288,(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z288,Z288⟩,Z1221,(R u101 Z2005 101),Z3264⟩,⟨(R u107 Z545 107),Z1420,Z2235,Z3395⟩,⟨Z790,Z1548,Z2483,Z3653⟩,⟨Z1035,Z1675,Z2866,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R (R Z4189 u50 50) u66 66) u114 114),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1128,Z1861,(R (R (R Z2997 u106 106) u114 114) u121 121)⟩,⟨⟨Z346,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z346,Z346⟩,Z1247,Z2047,Z3284⟩,⟨Z617,Z1445,Z2341,Z3510⟩,⟨Z816,Z1582,(R u115 Z2659 115),Z3712⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1182,(R u37 Z1930 37),Z3074⟩,⟨⟨Z399,(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6521 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u114 114) u117 117) u121 121),Z399,Z399⟩,Z1346,Z2072,Z3306⟩,⟨Z723,Z1461,Z2382,Z3564⟩,⟨Z894,Z1607,Z2775,Z3793⟩⟩,⟨⟨⟨Z261,(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z261,Z261⟩,Z1209,Z1977,(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨Z478,Z1407,(R u41 Z2126 41),Z3338⟩,⟨Z778,Z1530,Z2435,Z3614⟩,⟨(R u67 Z979 67),Z1650,Z2823,Z3857⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1231,(R u101 Z2018 101),Z3268⟩,⟨(R u67 Z555 67),Z1424,Z2239,Z3427⟩,⟨Z794,Z1558,Z2487,Z3660⟩,⟨Z1039,Z1744,Z2885,(R (R (R Z4015 u50 50) u66 66) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R Z4058 u66 66),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1780 u66 66) u97 97) u114 114),Z2891⟩,⟨⟨Z310,(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z310,Z310⟩,Z1236,Z2036,Z3273⟩,⟨Z587,Z1429,(R u107 Z2254 107),Z3436⟩,⟨Z805,Z1564,(R u115 (R u113 Z2612 113) 115),Z3672⟩⟩,⟨⟨⟨Z141,(R (R (R Z4219 u50 50) u66 66) u114 114),Z141,Z141⟩,Z1144,(R Z1886 u99 99),(R u115 Z3030 115)⟩,⟨⟨Z376,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z376,Z376⟩,Z1281,Z2061,Z3295⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1450,Z2346,Z3528⟩,⟨Z821,Z1590,(R u115 Z2664 115),Z3759⟩⟩,⟨⟨⟨(R u67 Z176 67),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6318 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u67 Z176 67),(R u67 Z176 67)⟩,Z1197,Z1950,Z3096⟩,⟨⟨Z404,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6541 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z404,Z404⟩,Z1355,Z2081,Z3312⟩,⟨Z748,Z1506,(R u107 Z2413 107),Z3572⟩,⟨Z920,Z1615,(R (R Z2785 u114 114) u117 117),Z3824⟩⟩,⟨⟨⟨Z266,(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z266,Z266⟩,Z1214,(R u37 Z1988 37),Z3210⟩,⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1413,(R u107 (R u105 Z2200 105) 107),Z3378⟩,⟨Z783,Z1535,Z2460,Z3619⟩,⟨Z1010,Z1660,Z2840,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z4105 u50 50) u66 66) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1115,(R (R (R (R Z1810 u3 3) u33 33) u43 43) u51 51),Z2959⟩,⟨⟨(R u67 Z331 67),(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z331 67),(R u67 Z331 67)⟩,Z1240,Z2040,Z3277⟩,⟨Z591,Z1433,(R u107 Z2258 107),Z3460⟩,⟨Z809,Z1575,Z2628,Z3684⟩⟩,⟨⟨⟨Z155,(R (R Z5449 u50 50) u114 114),Z155,Z155⟩,Z1148,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),(R u107 Z3035 107)⟩,⟨⟨Z383,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6494 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z383,Z383⟩,Z1328,Z2065,Z3299⟩,⟨Z680,Z1454,(R Z2354 u45 45),Z3534⟩,⟨Z826,Z1600,Z2734,Z3763⟩⟩,⟨⟨⟨Z186,(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z186,Z186⟩,Z1202,(R u101 Z1954 101),Z3101⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z471,Z471⟩,Z1360,(R u41 Z2119 41),Z3330⟩,⟨Z759,Z1519,Z2417,Z3578⟩,⟨Z941,Z1621,Z2797,Z3829⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1218,(R u37 Z1992 37),Z3247⟩,⟨(R (R (R Z538 u3 3) u9 9) u43 43),Z1417,(R u107 (R Z2221 u99 99) 107),Z3392⟩,⟨Z787,Z1543,Z2477,Z3644⟩,⟨Z1014,Z1672,Z2863,Z3868⟩⟩⟩,⟨⟨⟨⟨Z61,(R (R (R Z4159 u50 50) u66 66) u114 114),Z61,Z61⟩,Z1120,Z1858,Z2985⟩,⟨⟨(R u67 Z343 67),(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z343 67),(R u67 Z343 67)⟩,Z1244,Z2044,Z3281⟩,⟨Z614,Z1442,(R Z2275 u106 106),Z3500⟩,⟨Z813,Z1579,Z2648,Z3703⟩⟩,⟨⟨⟨Z159,(R (R Z6123 u50 50) u114 114),Z159,Z159⟩,Z1171,(R u37 Z1926 37),Z3052⟩,⟨⟨Z390,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6504 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z390,Z390⟩,Z1341,Z2069,Z3303⟩,⟨Z719,Z1458,Z2375,Z3540⟩,⟨(R u49 (R u1 Z849 1) 49),Z1604,(R (R Z2757 u50 50) u53 53),Z3769⟩⟩,⟨⟨⟨Z258,(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z258,Z258⟩,Z1206,(R u101 Z1959 101),Z3105⟩,⟨Z475,Z1385,(R u41 Z2123 41),Z3334⟩,⟨Z773,Z1523,(R u107 Z2427 107),Z3601⟩,⟨(R u67 Z970 67),Z1647,(R u115 Z2819 115),Z3842⟩⟩,⟨⟨⟨Z289,(R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z289,Z289⟩,Z1228,(R u101 Z2006 101),Z3265⟩,⟨(R u67 Z546 67),Z1421,Z2236,Z3397⟩,⟨Z791,Z1555,Z2484,Z3654⟩,⟨Z1036,Z1677,Z2875,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R (R (R Z4197 u50 50) u66 66) u106 106) u114 114),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1131,Z1862,Z2999⟩,⟨⟨(R Z350 u69 69),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6483 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1248,Z2048,Z3291⟩,⟨Z618,Z1446,Z2342,Z3512⟩,⟨Z817,Z1583,(R u115 Z2660 115),Z3745⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z172 67),(R u67 Z172 67)⟩,Z1183,(R u37 Z1931 37),Z3075⟩,⟨⟨Z400,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6534 u5 5) u9 9) u45 45) u50 50) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z400,Z400⟩,Z1348,Z2073,Z3307⟩,⟨Z724,Z1476,Z2390,Z3566⟩,⟨Z895,Z1608,Z2776,Z3810⟩⟩,⟨⟨⟨Z262,(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z262,Z262⟩,Z1210,(R u37 Z1978 37),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨Z479,Z1408,(R u41 Z2127 41),Z3339⟩,⟨Z779,Z1531,Z2456,Z3615⟩,⟨(R u115 Z980 115),Z1651,(R u115 Z2830 115),Z3858⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1232,(R u101 Z2019 101),Z3269⟩,⟨(R u107 (R u67 Z556 67) 107),Z1425,Z2240,Z3430⟩,⟨Z795,Z1559,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z3661⟩,⟨Z1040,Z1746,Z2887,(R (R (R Z4035 u50 50) u66 66) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28562 ok28562)
