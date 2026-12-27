import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37682 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 109955994894340) (lf 286725) (lf 286725)) (lf 1342104577746755618) (lf 46734412128261) (lf 9445881521099733975230)) (node (node (lf 114909770817679) (lf 819741997224181790) (lf 114909770817679) (lf 114909770817679)) (lf 132503030849705) (lf 68725987057749) (lf 3211535)) (node (node (lf 85837127537679366701088780) (lf 100060658843682) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 136902151184565) (lf 16712081641) (lf 3506487)) (node (lf 88521357598865) (lf 35738356211743) (lf 16712114357) (lf 3195245))) (node (node (node (lf 10268844169) (lf 819734300642787344) (lf 10268844169) (lf 10268844169)) (lf 8707709974640019669132) (lf 2703436) (lf 70926889590849)) (node (node (lf 29138736029701) (lf 837761893560287266) (lf 29138736029701) (lf 29138736029701)) (lf 8855234388183685070992) (lf 192422991355934) (lf 3375385)) (node (node (lf 121508719730837) (lf 105558217064482) (lf 121508719730837) (lf 121508719730837)) (lf 105015911276715) (lf 1639378441600868396) (lf 3260743)) (node (lf 7084274890716363292816) (lf 106115691372719) (lf 1693423836756623476) (lf 3252619))) (node (node (node (lf 42334217707533) (lf 783709901133463576) (lf 42334217707533) (lf 42334217707533)) (lf 8781442908838841073806) (lf 14027399313) (lf 141304358904001)) (node (node (lf 12282175639) (lf 94563637493794) (lf 12282175639) (lf 12282175639)) (lf 6936804533563976614036) (lf 1585337444088922144) (lf 3375401)) (node (node (lf 52231030431759) (lf 123151745384482) (lf 52231030431759) (lf 52231030431759)) (lf 35738221977645) (lf 139654084812974) (lf 3490125)) (node (lf 12148088997) (lf 70922862567473) (lf 9445854497302006923448) (lf 79171682435076))) (node (node (node (lf 96217938927759) (lf 783712100156719132) (lf 96217938927759) (lf 96217938927759)) (lf 26941055115281) (lf 1827033) (lf 3195139)) (node (node (lf 101715631349897) (lf 1116988373152940066) (lf 101715631349897) (lf 101715631349897)) (lf 7010591510958326464662) (lf 1908933) (lf 3457327)) (node (node (lf 53330676293663) (lf 1144037459110920226) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138605) (lf 141303419117745) (lf 3375457)) (node (lf 1333091880732508196) (lf 106115557105825) (lf 9445872513900345000124) (lf 136347495743492)))) (node (node (node (node (lf 4630618117) (lf 6845382660) (lf 4630618117) (lf 4630618117)) (lf 1417261) (lf 1646665) (lf 70927023841401)) (node (node (lf 114909770817673) (lf 86866519146526) (lf 114909770817673) (lf 114909770817673)) (lf 106114751766697) (lf 68725987057693) (lf 3375377)) (node (node (lf 88521223397525) (lf 1080963973643681826) (lf 88521223397525) (lf 88521223397525)) (lf 106115288604825) (lf 16712016041) (lf 3440955)) (node (lf 123705863954577) (lf 69823350956063) (lf 69827109511271) (lf 3162479))) (node (node (node (lf 13490135177) (lf 79169937752080) (lf 13490135177) (lf 13490135177)) (lf 91276186993368266130636814) (lf 7315628109) (lf 70926621089889)) (node (node (lf 46731190509573) (lf 92364614205474) (lf 46731190509573) (lf 46731190509573)) (lf 32439284441139) (lf 17114603743) (lf 3490073)) (node (node (lf 8117414157133615939724) (lf 1080969471201902626) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 138001528610987) (lf 16980484269) (lf 3408201)) (node (lf 319523) (lf 140200686117039) (lf 206716776947828) (lf 3449251))) (node (node (node (lf 42334217805837) (lf 900803493189926936) (lf 42334217805837) (lf 42334217805837)) (lf 1450033) (lf 132506252353737) (lf 141304224751809)) (node (node (lf 1302679) (lf 1116987273641295906) (lf 1302679) (lf 1302679)) (lf 9002857884217955877012) (lf 141302345441489) (lf 3506473)) (node (node (lf 8191210140627843072142) (lf 138546787221538) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723839311917) (lf 13577380161132323242032) (lf 3277139)) (node (lf 30239724216359) (lf 96718788228421268288176160) (lf 140204713140411) (lf 92365822164996))) (node (node (node (lf 1302671) (lf 85767007518748) (lf 1302671) (lf 1302671)) (lf 62125695672337) (lf 2023575) (lf 3391749)) (node (node (lf 7969822190145161576596) (lf 864790088797028386) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719541) (lf 1941669) (lf 3211569)) (node (node (lf 35736342732817) (lf 139646433280034) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472877) (lf 9445818464107209818288) (lf 3490145)) (node (lf 97318121824421) (lf 141300197695649) (lf 2089087) (lf 100061195894838)))) (node (node (node (node (lf 9592613182896179609605) (lf 139646432722948) (lf 9592613182896179609605) (lf 9592613182896179609605)) (lf 90673421238057828838834188) (lf 180324806475844) (lf 70927023808625)) (node (node (lf 7674638247921714299016) (lf 1080950779503984670) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607917) (lf 68725718491165) (lf 3490065)) (node (node (lf 121506572230797) (lf 864793387331960866) (lf 121506572230797) (lf 121506572230797)) (lf 7084382990303170461848) (lf 132506789159081) (lf 3408193)) (node (lf 123705863938201) (lf 34638307647519) (lf 17114800375) (lf 3441009))) (node (node (node (lf 110512261243017) (lf 1080943082922590224) (lf 110512261243017) (lf 110512261243017)) (lf 97318524510375) (lf 1827025) (lf 141304359002361)) (node (node (lf 12080840853) (lf 1116985074618007586) (lf 12080840853) (lf 12080840853)) (lf 12483723443) (lf 1826975) (lf 3440925)) (node (node (lf 34636831121431) (lf 109956263641122) (lf 34636831121431) (lf 34636831121431)) (lf 9224227824150620029098) (lf 62129856897071) (lf 3539273)) (node (lf 29140078370853) (lf 140200551866527) (lf 136905775456441) (lf 3187075))) (node (node (node (lf 11544002701) (lf 83569729093656) (lf 11544002701) (lf 11544002701)) (lf 62125695688749) (lf 2768980) (lf 141303956250849)) (node (node (lf 1261025489527685140) (lf 819750793317302306) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11437260579116744491030) (lf 9445746397716005191840) (lf 3391789)) (node (node (lf 18144022470673) (lf 131948912214050) (lf 18144022470673) (lf 18144022470673)) (lf 68723570810909) (lf 1657395039200706608) (lf 3424597)) (node (lf 11745435815) (lf 106115691389105) (lf 2072701) (lf 100062403674116))) (node (node (node (lf 26939175854093) (lf 1080949679992356892) (lf 26939175854093) (lf 26939175854093)) (lf 62126769446929) (lf 15101272217) (lf 3457285)) (node (node (lf 1269787) (lf 1008905279020367906) (lf 1269787) (lf 1269787)) (lf 106115288719529) (lf 1099008067021340836) (lf 3391797)) (node (node (lf 53328528744465) (lf 1135043453861691426) (lf 53328528744465) (lf 53328528744465)) (lf 139100905971869) (lf 68727597867093) (lf 3228003)) (node (lf 6789194545579406164104) (lf 9445602264933595545760) (lf 115457138711704186634747966) (lf 85764188897284)))) (node (node (node (node (lf 1237135) (lf 756683904920076304) (lf 1237135) (lf 1237135)) (lf 6936768500368374268044) (lf 972891882211803272) (lf 70927023743041)) (node (node (lf 1220629) (lf 774711497837576226) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 16913244316) (lf 3227927)) (node (node (lf 103914654638221) (lf 1008908577555300386) (lf 103914654638221) (lf 103914654638221)) (lf 94902964506261946789871642) (lf 68727060930637) (lf 3522881)) (node (lf 106113677861009) (lf 106115691405495) (lf 139654621749430) (lf 3539313))) (node (node (node (lf 24740152582149) (lf 702645107035439128) (lf 24740152582149) (lf 24740152582149)) (lf 105015105904807) (lf 1958031) (lf 141304358969585)) (node (node (lf 152834129723415) (lf 810742494416699426) (lf 152834129723415) (lf 152834129723415)) (lf 11363716799950764785700) (lf 1585337444088922204) (lf 3359007)) (node (node (lf 52228882915343) (lf 1080973869248479266) (lf 52228882915343) (lf 52228882915343)) (lf 35738222026781) (lf 17114734831) (lf 3342667)) (node (lf 10773132750418941878306) (lf 140200551768223) (lf 9445854497302812360920) (lf 3359103))) (node (node (node (lf 148437157003279) (lf 1143997876691812376) (lf 148437157003279) (lf 148437157003279)) (lf 35737416622097) (lf 7852433477) (lf 9482770506747171700960)) (node (node (lf 153933775577110) (lf 95663149137954) (lf 153933775577110) (lf 153933775577110)) (lf 93696104730988573316399126) (lf 843811) (lf 3522861)) (node (node (lf 35736342749209) (lf 123152148201506) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 141303419363505) (lf 3211615)) (node (lf 1384489) (lf 141300197744817) (lf 139105067049149) (lf 6845726724))) (node (node (node (lf 1225005488064806924) (lf 756691601501470750) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 97318524526737) (lf 136904298930329) (lf 3522821)) (node (node (lf 12483526811) (lf 1135006070465789986) (lf 12483526811) (lf 12483526811)) (lf 136901614297257) (lf 7986798663) (lf 3359031)) (node (lf 88521357631641) (lf 35738356244527) (lf 1675407239156768820) (lf 3359079)) (node (lf 8560118009301034123400) (lf 1613893) (lf 141304358953199) (lf 95660598902788))))) (node (node (node (node (node (lf 17314365444) (lf 5100552196) (lf 17314365444) (lf 17314365444)) (lf 102816082665643) (lf 1638597) (lf 9445881521099197104318)) (node (node (lf 114908697043081) (lf 837756396002099230) (lf 114908697043081) (lf 114908697043081)) (lf 106114751783057) (lf 53332555767837) (lf 3244303)) (node (node (lf 85837127663781805736280084) (lf 100061195714594) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101716973658265) (lf 16175145161) (lf 3522871)) (node (lf 106113677910169) (lf 69823350956087) (lf 16980549813) (lf 3244397))) (node (node (node (lf 11342585993) (lf 837748699420704784) (lf 11342585993) (lf 11342585993)) (lf 8707709976289488437388) (lf 6241755205) (lf 70926889525345)) (node (node (lf 46730922074117) (lf 864783491727163426) (lf 46730922074117) (lf 46730922074117)) (lf 8855301943827497320592) (lf 1843423) (lf 3408153)) (node (node (lf 6936696433977169445004) (lf 105558753935394) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015911276699) (lf 1639378441399271468) (lf 3293511)) (node (lf 8265006124671624773784) (lf 106115691372703) (lf 1693423836756623476) (lf 3375481))) (node (node (node (lf 24740957888517) (lf 810731499300339736) (lf 24740957888517) (lf 24740957888517)) (lf 8781505959783715651726) (lf 16175079633) (lf 141304358772929)) (node (node (lf 1253527) (lf 1008900880973791266) (lf 1253527) (lf 1253527)) (lf 9002857885867424759972) (lf 1585337444088905760) (lf 3408169)) (node (node (lf 86441664369572614550798358) (lf 6845726754) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221977629) (lf 1974385) (lf 3539277)) (node (lf 12148121765) (lf 11806208975238779502624) (lf 9445854496202495295672) (lf 83569729011716))) (node (node (node (lf 10671497359) (lf 810733698323595292) (lf 10671497359) (lf 10671497359)) (lf 62125695672361) (lf 2023641) (lf 3227907)) (node (node (lf 119309428072601) (lf 1135002771930857506) (lf 119309428072601) (lf 119309428072601)) (lf 9076626847213796245654) (lf 1908901) (lf 3506479)) (node (node (lf 18143888220177) (lf 131948912361506) (lf 18143888220177) (lf 18143888220177)) (lf 106115557138589) (lf 9445818464107210014928) (lf 3408225)) (node (lf 162730472685604) (lf 141300197728417) (lf 9445872513899808129212) (lf 138546787434500)))) (node (node (node (node (lf 2483200005) (lf 131948911804420) (lf 2483200005) (lf 2483200005)) (lf 90671650296583557193433100) (lf 180324806475844) (lf 70927023841393)) (node (node (lf 114910844690577) (lf 86867056017438) (lf 114910844690577) (lf 114910844690577)) (lf 97318390276241) (lf 68725718556749) (lf 3408145)) (node (node (lf 121506840682651) (lf 1116992771199516706) (lf 121506840682651) (lf 121506840682651)) (lf 136902151184553) (lf 15638012073) (lf 3326269)) (node (lf 123708011454623) (lf 34638576148511) (lf 69827109511223) (lf 3285391))) (node (node (node (lf 13490266249) (lf 79170474622992) (lf 13490266249) (lf 13490266249)) (lf 91277957943850287122169894) (lf 6241755149) (lf 70926621089857)) (node (node (lf 46732801122309) (lf 1008898681950502946) (lf 46732801122309) (lf 46732801122309)) (lf 1378133375302656034) (lf 15101321375) (lf 3522841)) (node (node (lf 8117414157133615890572) (lf 1116998268757737506) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 138001528610971) (lf 138554573168812) (lf 3424585)) (node (lf 352291) (lf 140200686117023) (lf 136905775554745) (lf 3473785))) (node (node (node (lf 95118293082253) (lf 83567984263192) (lf 95118293082253) (lf 95118293082253)) (lf 26941189365801) (lf 132505178546321) (lf 141304224686305)) (node (node (lf 12282224791) (lf 1135001672419213346) (lf 12282224791) (lf 12282224791)) (lf 9002857885867424645268) (lf 141302345441441) (lf 3522857)) (node (node (lf 8191210140077751713934) (lf 139646433067042) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 68723839311901) (lf 1657386792662171696) (lf 3293523)) (node (lf 56628003282983) (lf 11806492703664705503264) (lf 17047716091) (lf 94564845453316))) (node (node (node (lf 1433743) (lf 85767544389660) (lf 1433743) (lf 1433743)) (lf 35737416572945) (lf 135254830153878) (lf 3416479)) (node (node (lf 7969822186296669536392) (lf 900818886352863266) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974313) (lf 2007237) (lf 3277107)) (node (node (lf 53328528777233) (lf 1117024657037197346) (lf 53328528777233) (lf 53328528777233)) (lf 139101174472861) (lf 9445818464106941382832) (lf 3514795)) (node (lf 101716705222823) (lf 141300197630113) (lf 69827243663455) (lf 1144052852273938516)))) (node (node (node (node (lf 1171593) (lf 684626310479413264) (lf 1171593) (lf 1171593)) (lf 90673421238059478307602444) (lf 22012305478) (lf 70927023808609)) (node (node (lf 7674638256168252850316) (lf 1116979577059819550) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833297) (lf 139103322218653) (lf 3522833)) (node (node (lf 88521223348365) (lf 900822184887795746) (lf 88521223348365) (lf 88521223348365)) (lf 9150449853405433594008) (lf 136904835670185) (lf 3440961)) (node (lf 106113677893777) (lf 69823216672815) (lf 140204444672183) (lf 3457393))) (node (node (node (lf 900812294652559497) (lf 1116971880478425104) (lf 900812294652559497) (lf 900812294652559497)) (lf 131403519221931) (lf 1958097) (lf 141304359002353)) (node (node (lf 12080873621) (lf 1134999473395925026) (lf 12080873621) (lf 12080873621)) (lf 12483739827) (lf 17114587295) (lf 3473693)) (node (node (lf 52229017165847) (lf 109956800512034) (lf 52229017165847) (lf 52229017165847)) (lf 1548349) (lf 69826572574767) (lf 3195211)) (node (lf 24741763391493) (lf 105015642808479) (lf 141303956283577) (lf 3219847))) (node (node (node (lf 1171471) (lf 1080947480969101336) (lf 1171471) (lf 1171471)) (lf 35737416622121) (lf 6241820741) (lf 141303956250817)) (node (node (lf 1261025489527685140) (lf 864786790262095906) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11437512784544503578662) (lf 9445746397716005126304) (lf 3440941)) (node (node (lf 35736342749213) (lf 136347495596066) (lf 35736342749213) (lf 35736342749213)) (lf 95509714830349899919687724) (lf 132507192107185) (lf 3473749)) (node (lf 12282306727) (lf 106115691389089) (lf 114852675792889672658419804) (lf 102261426962436))) (node (node (node (lf 26940249612303) (lf 1116978477548191772) (lf 26940249612303) (lf 26940249612303)) (lf 91882494649641645491191824) (lf 16711885001) (lf 3482023)) (node (node (lf 32437673631771) (lf 98962892029986) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719513) (lf 7986864231) (lf 3424565)) (node (node (lf 53330676293657) (lf 1144050653250650146) (lf 53330676293657) (lf 53330676293657)) (lf 139100905906333) (lf 68727597867061) (lf 3260771)) (node (lf 8560118009301034123428) (lf 9445602264933595480224) (lf 115457138711704186634616894) (lf 86863700541444)))) (node (node (node (node (lf 1368207) (lf 774698303697993744) (lf 1368207) (lf 1368207)) (lf 8707709976289488486564) (lf 1044949476249731208) (lf 70927023611969)) (node (node (lf 15944596496389) (lf 783718697226534946) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607889) (lf 1826911) (lf 3277079)) (node (node (lf 121506840682637) (lf 1080966172666970146) (lf 121506840682637) (lf 121506840682637)) (lf 94905178124558541550665754) (lf 68727060930605) (lf 3547567)) (node (lf 123705863905425) (lf 106115691405487) (lf 2039929) (lf 3178869))) (node (node (node (lf 42332338626565) (lf 711652306290196504) (lf 42332338626565) (lf 42332338626565)) (lf 131403384971431) (lf 130856783577230) (lf 141304358969569)) (node (node (lf 152835740385303) (lf 864785690750451746) (lf 152835740385303) (lf 152835740385303)) (lf 11363716796102272647188) (lf 1585320401457348640) (lf 3326241)) (node (node (lf 34636696838159) (lf 1117002666804314146) (lf 34636696838159) (lf 34636696838159)) (lf 33539064504365) (lf 140203907735727) (lf 3391821)) (node (lf 10773132750418740527108) (lf 9371810785588751548590) (lf 9445854497302812360888) (lf 3383707))) (node (node (node (lf 10671497359) (lf 711654505313452060) (lf 10671497359) (lf 10671497359)) (lf 62126769446959) (lf 5704818709) (lf 9482770506747171569856)) (node (node (lf 153933775577108) (lf 1008901980485435426) (lf 153933775577108) (lf 153933775577108)) (lf 135802505339063) (lf 23757373474) (lf 3359023)) (node (node (lf 53328528793625) (lf 1080987063388209186) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665325) (lf 141303419347121) (lf 3244383)) (node (lf 26940786663461) (lf 106115557171377) (lf 141304224653501) (lf 6845792260))) (node (node (node (lf 10035244966473436872716) (lf 774706000279388190) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 132503030849709) (lf 1117015867454455960) (lf 3547567)) (node (node (lf 12483543195) (lf 1144013269854748706) (lf 12483543195) (lf 12483543195)) (lf 136901614297241) (lf 7986798631) (lf 3408183)) (node (lf 88521357631633) (lf 35738356244511) (lf 1675407238955171892) (lf 3424615)) (node (lf 8560118009301034107016) (lf 46734412161093) (lf 141304358953151) (lf 98959536439300))))) (node (node (node (node (node (lf 1409392645) (lf 5637423108) (lf 1409392645) (lf 1409392645)) (lf 12483657899) (lf 21878079559) (lf 9445881518900173848766)) (node (node (lf 114909770817677) (lf 864777994168975390) (lf 114909770817677) (lf 114909770817677)) (lf 132504104607919) (lf 68725987057741) (lf 3260687)) (node (node (lf 85837127663781805736280076) (lf 1008906378532012066) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136901614280873) (lf 16175145129) (lf 3359035)) (node (lf 123705863954585) (lf 35738356146207) (lf 138555110105268) (lf 3260781))) (node (node (node (lf 13490069641) (lf 864770297587580944) (lf 13490069641) (lf 13490069641)) (lf 1433647) (lf 7315497029) (lf 70926889525313)) (node (node (lf 46732801155093) (lf 900812289282998306) (lf 46732801155093) (lf 46732801155093)) (lf 8855301943827497287824) (lf 17114603743) (lf 3424537)) (node (node (lf 8117288054694580748428) (lf 1008911876090232866) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 138001528610995) (lf 16980517101) (lf 3342663)) (node (lf 8265006124671490523280) (lf 140200686117047) (lf 206716307161204) (lf 3408249))) (node (node (node (lf 42333143932933) (lf 819738698689298456) (lf 42333143932933) (lf 42333143932933)) (lf 8781505959783715618958) (lf 15101206673) (lf 141304224751857)) (node (node (lf 12282175639) (lf 94564845453346) (lf 12282175639) (lf 12282175639)) (lf 9002857885867424759956) (lf 123709890961617) (lf 3424553)) (node (node (lf 8191075032088930599054) (lf 131948912148514) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723839311925) (lf 70926084186161) (lf 3195219)) (node (lf 98967590600869) (lf 11806492703664705601584) (lf 2056315) (lf 85768752300036))) (node (node (node (lf 11745239183) (lf 864776894657347612) (lf 11745239183) (lf 11745239183)) (lf 35737416605713) (lf 1777815) (lf 3260675)) (node (node (lf 6789122479188201341064) (lf 1144009971319816226) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653869361651826838) (lf 2007277) (lf 3522863)) (node (node (lf 35736342732825) (lf 136347495743522) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472885) (lf 9445818464107210014896) (lf 3440993)) (node (lf 162730942472230) (lf 106115288670369) (lf 9335178535360133824700) (lf 139646433280004)))) (node (node (node (node (lf 4630683653) (lf 136347495186436) (lf 4630683653) (lf 4630683653)) (lf 90673421238059478307651620) (lf 180324806475844) (lf 70927023841377)) (node (node (lf 6493974569610265067656) (lf 1008893184392314910) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833321) (lf 51132995575837) (lf 3440913)) (node (node (lf 86322065875085) (lf 1135007169977434146) (lf 86322065875085) (lf 86322065875085)) (lf 136902151184537) (lf 136905372803273) (lf 3350935)) (node (lf 88521223381137) (lf 69823216705591) (lf 66528440279095) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 1008885487810920464) (lf 92919001391241) (lf 92919001391241)) (lf 91277957880799342247591950) (lf 7315496973) (lf 70926620958785)) (node (node (lf 99516339658901) (lf 92365822165026) (lf 99516339658901) (lf 99516339658901)) (lf 102816619602099) (lf 140202833862815) (lf 3244315)) (node (node (lf 1302559) (lf 1135012667535654946) (lf 1302559) (lf 1302559)) (lf 138001260109995) (lf 1957999) (lf 3457353)) (node (lf 417827) (lf 105015911243935) (lf 141303956300009) (lf 3506553))) (node (node (node (lf 10470162573) (lf 83568521134104) (lf 10470162573) (lf 10470162573)) (lf 35737416622125) (lf 132506252353681) (lf 141304224686273)) (node (node (lf 1499287) (lf 1144008871808172066) (lf 1499287) (lf 1499287)) (lf 1499191) (lf 9445746397716005191888) (lf 3260715)) (node (node (lf 1318945) (lf 123151745450018) (lf 1318945) (lf 1318945)) (lf 33538661785629) (lf 13577380161132323242032) (lf 3342675)) (node (lf 56628540153895) (lf 11806492703664571285536) (lf 16913490106) (lf 95664357097476))) (node (node (node (lf 11745353871) (lf 1008892084880687132) (lf 11745353871) (lf 11745353871)) (lf 62126769446953) (lf 15101272265) (lf 3424517)) (node (node (lf 7969822190145161576584) (lf 98961147199522) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974297) (lf 2007205) (lf 3309875)) (node (node (lf 53330676293661) (lf 1135039055815114786) (lf 53330676293661) (lf 53330676293661)) (lf 103915996946589) (lf 9445818463007429755056) (lf 3539297)) (node (lf 101716705222821) (lf 7121298999747529801888) (lf 69826975227999) (lf 79167119032324)))) (node (node (node (node (lf 1237129) (lf 702640708988928016) (lf 1237129) (lf 1237129)) (lf 103915460059277) (lf 22012305476) (lf 70927023808577)) (node (node (lf 7674638256168252850312) (lf 1134993975837736990) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751733905) (lf 16913268957) (lf 3162391)) (node (node (lf 103914654638229) (lf 102259682132002) (lf 103914654638229) (lf 103914654638229)) (lf 33539064487979) (lf 1117024664621220008) (lf 3473729)) (node (lf 123705863938193) (lf 69823216672799) (lf 16712130743) (lf 3482023))) (node (node (node (lf 1155085) (lf 1134986279256342544) (lf 1155085) (lf 1155085)) (lf 105015240155303) (lf 1712271) (lf 141304359002337)) (node (node (lf 1237015) (lf 1144006672784883746) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 17114587295) (lf 3490077)) (node (node (lf 34636696870935) (lf 1008916274136809506) (lf 34636696870935) (lf 34636696870935)) (lf 35738222026805) (lf 69826438291503) (lf 3244363)) (node (lf 29139809902597) (lf 140200551833775) (lf 136905641107641) (lf 3416479))) (node (node (node (lf 25840603766799) (lf 1116976278524936216) (lf 25840603766799) (lf 25840603766799)) (lf 26941189333009) (lf 7852499029) (lf 141303956119745)) (node (node (lf 1261025489527685140) (lf 900815587817930786) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11437512784544503578646) (lf 9445746397715736690848) (lf 3457325)) (node (node (lf 53328528793629) (lf 138546787287074) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187765) (lf 141303419363561) (lf 3490133)) (node (lf 12282355879) (lf 141300197744825) (lf 114852675792886373586534460) (lf 105559961894916))) (node (node (node (lf 10035244966473436872716) (lf 1134992876326109212) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 97318524526761) (lf 14564270233) (lf 3490053)) (node (node (lf 155035032076315) (lf 1080962874132037666) (lf 155035032076315) (lf 155035032076315)) (lf 136902151184567) (lf 7449927751) (lf 3473717)) (node (node (lf 53330676293649) (lf 1144052852273938466) (lf 53330676293649) (lf 53330676293649)) (lf 1564735) (lf 66528305913909) (lf 3309923)) (node (lf 8560081976655523119240) (lf 9445602264933327044768) (lf 115457138711701987074490430) (lf 92361661366276)))) (node (node (node (node (lf 1368215) (lf 783705503086952464) (lf 1368215) (lf 1368215)) (lf 8707655931444491223180) (lf 1044953874296242312) (lf 70926889590897)) (node (node (lf 29139004497941) (lf 810740295393411106) (lf 29139004497941) (lf 29139004497941)) (lf 7084346957107568115856) (lf 69825498701855) (lf 3293463)) (node (node (lf 103914386137229) (lf 1116994970222805026) (lf 103914386137229) (lf 103914386137229)) (lf 94905178124557991190806554) (lf 62129722466349) (lf 3162439)) (node (lf 123708011454617) (lf 106115691405471) (lf 70926621139061) (lf 3309941))) (node (node (node (lf 24740957921293) (lf 756688302966587416) (lf 24740957921293) (lf 24740957921293)) (lf 131404458746027) (lf 15101206729) (lf 141304358969537)) (node (node (lf 10671562903) (lf 900814488306286626) (lf 10671562903) (lf 10671562903)) (lf 11363716799950764670996) (lf 12987084341976450695200) (lf 3178789)) (node (node (lf 52228882882575) (lf 1135017065582231586) (lf 52228882882575) (lf 52228882882575)) (lf 33539064504349) (lf 16175194287) (lf 3440973)) (node (lf 99517413531813) (lf 1581121) (lf 9445854497302812229816) (lf 3506559))) (node (node (node (lf 11745239183) (lf 756690501989842972) (lf 11745239183) (lf 11745239183)) (lf 62125695688721) (lf 7852433429) (lf 9482770506746634698944)) (node (node (lf 101715631349911) (lf 95664357097506) (lf 101715631349911) (lf 101715631349911)) (lf 135802102669479) (lf 1941737) (lf 3408175)) (node (node (lf 35736342749201) (lf 1117015860944044066) (lf 35736342749201) (lf 35736342749201)) (lf 139100906021037) (lf 132507057660081) (lf 3293535)) (node (lf 1333091880732508196) (lf 106115557171361) (lf 9445872513900345131228) (lf 123152148201476))) (node (node (node (lf 1225005489071464462) (lf 783713199668346910) (lf 1225005489071464462) (lf 1225005489071464462)) (lf 106114751783081) (lf 1810525) (lf 3383707)) (node (node (lf 1286173) (lf 864791188308672546) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 6912794663) (lf 3424567)) (node (lf 106113677910173) (lf 69823350956091) (lf 16980582645) (lf 3457383)) (node (lf 1400875) (lf 42336097181701) (lf 141304358887615) (lf 100059182284804))))) (node (node (node (node (node (lf 2483134469) (lf 123151745040388) (lf 2483134469) (lf 2483134469)) (lf 12483674283) (lf 21878325319) (lf 2105473)) (node (node (lf 97317584773257) (lf 900806791724810270) (lf 97317584773257) (lf 97317584773257)) (lf 132503030849681) (lf 53332555702301) (lf 3326223)) (node (node (lf 85837127663781805736230924) (lf 100062403674146) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 136901614280857) (lf 16712016073) (lf 3391803)) (node (lf 106113677910161) (lf 69823350956079) (lf 2023543) (lf 3309933))) (node (node (node (lf 11342651529) (lf 900799095143415824) (lf 11342651529) (lf 11342651529)) (lf 61027123585039) (lf 5167947789) (lf 70926889394241)) (node (node (lf 29139004465157) (lf 92364077334562) (lf 29139004465157) (lf 29139004465157)) (lf 1466419) (lf 15101321375) (lf 3473689)) (node (node (lf 8117414157133615939732) (lf 105559961894946) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 16175177901) (lf 3375433)) (node (lf 303139) (lf 106115691307167) (lf 206716776947830) (lf 3424633))) (node (node (node (lf 42334217674757) (lf 864774695634092056) (lf 42334217674757) (lf 42334217674757)) (lf 8781505959233624260750) (lf 16174948497) (lf 141304224751841)) (node (node (lf 12282224791) (lf 1080958476085461026) (lf 12282224791) (lf 12282224791)) (lf 9002839869819446395028) (lf 141302345474257) (lf 3457321)) (node (node (lf 8191210140627843104910) (lf 136347495530530) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738221912093) (lf 1657395039200723052) (lf 3227987)) (node (lf 1368103) (lf 11806492703664705601568) (lf 69827377979451) (lf 86868263944196))) (node (node (node (lf 11745353871) (lf 900805692213182492) (lf 11745353871) (lf 11745353871)) (lf 62126769446957) (lf 2023647) (lf 3326211)) (node (node (lf 7969714099905612644488) (lf 819754091852234786) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653868811560468630) (lf 1941701) (lf 3178801)) (node (node (lf 53328528777241) (lf 138546787434530) (lf 53328528777241) (lf 53328528777241)) (lf 106115557073053) (lf 8892402629997261095088) (lf 3473761)) (node (lf 162730942472228) (lf 141300197695665) (lf 9445872510601273245884) (lf 95663149383726)))) (node (node (node (node (lf 4630814725) (lf 138546786877444) (lf 4630814725) (lf 4630814725)) (lf 90673421184014633310388236) (lf 180324806475844) (lf 70927023841345)) (node (node (lf 7674566190327676371080) (lf 86868263976990) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 68725718556701) (lf 3457297)) (node (node (lf 121506572230805) (lf 1144014369366392866) (lf 121506572230805) (lf 121506572230805)) (lf 136901614182553) (lf 136905372803241) (lf 3375425)) (node (lf 106113677893785) (lf 34638576082975) (lf 69826975162423) (lf 3408241))) (node (node (node (lf 110512261177481) (lf 79171682582544) (lf 110512261177481) (lf 110512261177481)) (lf 91277957943850287122137102) (lf 12249124504285601103884) (lf 70926084087873)) (node (node (lf 10470228117) (lf 1080956277062172706) (lf 10470228117) (lf 10470228117)) (lf 12215287987) (lf 2089183) (lf 3391773)) (node (node (lf 18144022421519) (lf 1144019866924613666) (lf 18144022421519) (lf 18144022421519)) (lf 138001260109979) (lf 69826572574823) (lf 3490121)) (node (lf 1351717) (lf 140200551866543) (lf 141303956299961) (lf 3539321))) (node (node (node (lf 11543904397) (lf 1008889885857431576) (lf 11543904397) (lf 11543904397)) (lf 26941189365777) (lf 1080987069898621072) (lf 141304224555201)) (node (node (lf 1253401) (lf 810743593928343586) (lf 1253401) (lf 1253401)) (lf 65425170161687) (lf 8302034753247350751392) (lf 3375405)) (node (node (lf 18144022470681) (lf 6845792290) (lf 18144022470681) (lf 18144022470681)) (lf 68723570810925) (lf 1657395039200722992) (lf 3391829)) (node (lf 56628540203047) (lf 106115691421873) (lf 17047707834) (lf 98962892029956))) (node (node (node (lf 1187857) (lf 85768752349212) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 16711950553) (lf 3449251)) (node (node (lf 7969822190145161560200) (lf 98961684070434) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297269) (lf 1613989) (lf 3375413)) (node (node (lf 35736342700049) (lf 1144046255204073506) (lf 35736342700049) (lf 35736342700049)) (lf 139100905971885) (lf 2007157) (lf 3162467)) (node (lf 128105521160329) (lf 9445602264933595545776) (lf 115457138711704186634747998) (lf 83565165608964)))) (node (node (node (node (lf 1368201) (lf 711647908243685392) (lf 1368201) (lf 1368201)) (lf 130304812916909) (lf 1044953874766045380) (lf 70927023743073)) (node (node (lf 7674638256168252833928) (lf 1144001175226695710) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 15034196124) (lf 3211543)) (node (node (lf 121506840682645) (lf 102260219002914) (lf 121506840682645) (lf 121506840682645)) (lf 67624059232307) (lf 1941613) (lf 3506497)) (node (lf 123708011454621) (lf 69823216607263) (lf 17114783927) (lf 3506545))) (node (node (node (lf 15944059559941) (lf 1143993478645301264) (lf 15944059559941) (lf 15944059559941)) (lf 131404458762415) (lf 1958111) (lf 141304359002305)) (node (node (lf 30238650343447) (lf 783720896249823266) (lf 30238650343447) (lf 30238650343447)) (lf 11363464594523139899412) (lf 1843297) (lf 3522845)) (node (node (lf 52228882915351) (lf 109958008471586) (lf 52228882915351) (lf 52228882915351)) (lf 35738222026797) (lf 1648386740367253550) (lf 3293515)) (node (lf 29140078338053) (lf 140200551833759) (lf 141303956054201) (lf 3441021))) (node (node (node (lf 148436083146767) (lf 1134990677302853656) (lf 148436083146767) (lf 148436083146767)) (lf 62125695688745) (lf 6241820693) (lf 141303419248833)) (node (node (lf 153933305790484) (lf 95662612267042) (lf 153933305790484) (lf 153933305790484)) (lf 11437512784544503480342) (lf 9445746396616225063072) (lf 3506477)) (node (node (lf 18144022437905) (lf 139646433132578) (lf 18144022437905) (lf 18144022437905)) (lf 106115557187757) (lf 132507192074417) (lf 3539285)) (node (lf 100067236446375) (lf 106115691323553) (lf 139105067245789) (lf 109958008471556))) (node (node (node (lf 1224996691971784716) (lf 1144000075715067932) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 106114751783085) (lf 16711884953) (lf 3514795)) (node (node (lf 102815008792731) (lf 1116991671687872546) (lf 102815008792731) (lf 102815008792731)) (lf 101717107875993) (lf 7449927719) (lf 3506485)) (node (lf 87046201075363972919820304) (lf 35738356244535) (lf 68727329169461) (lf 3342691)) (node (lf 8560118005452542083208) (lf 9445602263833815416992) (lf 141304358985951) (lf 94560953057284)))) (node (node (node (node (lf 91269532598408) (lf 810727101253828624) (lf 91269532598408) (lf 91269532598408)) (lf 8707709976289488486540) (lf 1044953874766045320) (lf 70926889590881)) (node (node (lf 46731190542357) (lf 819747494782369826) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827497320616) (lf 192420978090014) (lf 3326231)) (node (node (lf 121506572181645) (lf 900825483422728226) (lf 121506572181645) (lf 121506572181645)) (lf 105016045559963) (lf 68726792233005) (lf 3227975)) (node (lf 123708011454609) (lf 140200686117051) (lf 1693423836756623476) (lf 3342709))) (node (node (node (lf 42333143965709) (lf 774702701744504856) (lf 42333143965709) (lf 42333143965709)) (lf 7010555477762724118670) (lf 16174948553) (lf 141304358904033)) (node (node (lf 10671562903) (lf 94563100622882) (lf 10671562903) (lf 10671562903)) (lf 103915996995733) (lf 12987084341976450695200) (lf 3326245)) (node (node (lf 52231030431767) (lf 1144024264971190306) (lf 52231030431767) (lf 52231030431767)) (lf 68723570860085) (lf 17114718383) (lf 3457357)) (node (lf 11611218085) (lf 70922862583869) (lf 9187586568371679461560) (lf 3539327))) (node (node (node (lf 1187983) (lf 774704900767760412) (lf 1187983) (lf 1187983)) (lf 35737416605737) (lf 12544308438262509764628) (lf 3162371)) (node (node (lf 101715094446217) (lf 1080959575597105186) (lf 101715094446217) (lf 101715094446217)) (lf 135802505322663) (lf 2007273) (lf 3440943)) (node (node (lf 53328528793617) (lf 1135030259721961506) (lf 53328528793617) (lf 53328528793617)) (lf 139100906021021) (lf 132506789224625) (lf 3318163)) (node (lf 1333091880732508196) (lf 141300197728441) (lf 9445872513900345131196) (lf 131948912361476))) (node (node (node (lf 1225005489071464460) (lf 810734797835223070) (lf 1225005489071464460) (lf 1225005489071464460)) (lf 97318524493969) (lf 53332555767885) (lf 3162383)) (node (node (lf 85835946946058649289785356) (lf 900819985864507426) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115288703129) (lf 13208400242012120989734) (lf 3473719)) (node (lf 123705863954589) (lf 35738356211759) (lf 139104933028021) (lf 3178861)) (node (lf 32438747504683) (lf 46734143692805) (lf 9445881521099734106334) (lf 105557411512324))))))
set_option maxRecDepth 524288 in
private def p37682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26964d2807e96b7096c1e54b5983a201ac1224b57817a2d561d3806c942f073c3bcc4ff0b4e285c3bc4b5386d6178254bca970b4d2d4654b82d2969f1ea43b284c2812f064c04b4b4d850602524bfc00b001e035c4bf84108f7718b42d346f98f761be24e6c5350be91e4e3c989cd0b4d2d2e28c848514b1295e52b84c2969313dc0f04b4795fe104a1e4c34907912d161a483cc9687006c0484b41815a039252dc55114b60f1250fc16d0686287a59fc9ef03cd287e50f84c0941b1da412c8a0c943f287c3b64b3d9366084a59dc1e7167325f406d4b37890e130a59aca630a8d2cce01e820a96630ae437885a28f771eec393473186d2088a33dc67b0e612cbe0258b009337036c03f899b0d492cb659180da8e7f1d9c339c42f0ce61cfa4e3c011138e1ca2595c1c7003d2ca654a86a0964f1d8c2614b258a5a10ea591c97f08292c86255843a80db01b40a442bd8de20af204bc04b012d26ae4d583cc963f0a5404a415382a60d0c1e64b1d92fe036a335c9c103cd19a633586690021006600c801501292c6e07c81448e5b1e543964a25944a036a58cc011138e1b0a58bc67b0d552c560b780d896270e0c16b4b1185da03a2354c76b0d512c3e26b843109a12c3612e805500f92c2e00889c70d452c0e2178b030e512c264e6872c8663080c1984b0783a20902512c3cb135726ac35246f1944a1bc2582c42f0d162c0e3da873a9603017413c809093df27bc3624aff93e2153a57ec04b01192bee37887b50d851abe08386af078d2be63d785a095ef273c0f246c78f2a1b1a577c2fb018203b2337c66f15dd2bd624e84bf15e7295c2a7467d8cfa1de427f4af18c8612a426a49f38a5e153a3dcc9f30f712bbe36281e495db0e041e546918c8e124c26b46778d22079c33b86c895d702f40bc80e695d3277c1e349f993f20b5a573c4ff0a9e27cc3bc4ae583ca2b8e27f86c10f761de2570c99d00fd2b7e4c6870e95bb0e9c1224adb8a4e159a56cc10d03ae08d44fd4ad7830e2aea56ac18901292b4e3d58a550a9d2b461cc82b0959f09f4566c1d103f127de18789f6959716442354ac98b02170a563c4fb0b4d2b161a0820a958714e421d4ac1853207e255fc66f0d492af6326856c95770a6c22380949573086c19082b2956f07440f84ab5819a293a559c4ef08352ac62b7859e955f0c3c0754aad8a2e088a555c3a105c92aa629e856a954f1924552c57d0b852a8e1a08a989543181c2b546b98d721eec3b04a9f8c0e135254ec5510da31b4454dc7b50f1d2a661e689b304151e9e33787a6952f1e8c54ac7bb0df12a4e36d86c08f4f1e9c2d44a8d85022a32548c20304351d3e335874f08bd2a3e13f8a8d83a207d2545c5310a9d2a262d387af8cf61eba543c47101d92a1624985e69507017c14a8a81833e111404a4a7f861e03b253ec385045127164e285a08d6b19dc35a4a7b8b52289c2614a79816e163406a8a778b4e29d6354876b0f5929ce348876b0f2d287e50f83c694e314e4292856294d711140cd8a6a94df1ea437e4a6d888a067c535c065012929a603d8a678cee1a42532c2cb058e0d54159471d8f621c72531c9fd0f21298636d868894bf18b42d44a5d8a1207ea52dca550e292966261855114af1d9c52ac7950f25294e3148a51898611542d44a4f80ba075400f46e18ce61b8236dc7bb0db529360cc82f301c91efe33d87be941b28341e54a4b83322792524c62d148f0e141e54a458c3a290e2b885a8948306640724a3f8c5228a42604a3d8c5228e651c85a709e613e451dc54f13e2102a51cc7a70f5619bc33987910e5a28de2a78a3589ea102a519c5a91463117c517c7a50f6a1d3a516c49d098128ae2618a298b4e289e4fe8764944b1ed43d24a2386ae081a510c2030485287e33d87188aff15fc1654a1d8c52154250dc5510f3319ec3cc4a178f761e8a20cca17083128661b082ca942f138420f4a1593fa1a32509c629142315d42d44a0f870218bc1e54a0d8cee1c5a505c9930d45282623684ce940f0174141808c940b16342d34a0388ba16a2500c4c30e2e27fe3b5876893fb1ea43d349e38dc2278c1e549fb811a10d404b49f98796277e4ef86f893630bfc077c0ef08ca0392357c9b10d5d27de0cd80ec93eb1b6c4f9c7bb0f1925f64be86c693e31cac4f7c7a90f2127b61b8857f0bcd27ae18480ec93d3190c25284d093cf070416549e588ee0c34076468f8d1e278e3ca871493c311cc20b49df8f761c3a4eec7b50de1276e28489d98b0216fa4ebc5bf09da07da4eac3fd007610544ce807693a7065c09549d1812e004c04949cf8d8e27363ca87aa93971ed436849c980fe004434589c78f6a19a24e2c9ab0f4d270e1b2864d0bbd270620889bf8d921cbe3b5872e937b19ec3b649bb851a06f411149b98c66158a4dbc7950d1d26d6140856693671b444d8c7b50e2126be1b2864d0bcd26b604d80da93571ea438949a98056106a4d3c0230835269634787950ecd268e33b8769098526860b683cc933f103c4cec72b13371ea4346499983c2265e34689958f521b124c9c7b50d5d264619685ce9317262c26147058f761c124c7c761131b1eec3dc46d58ce61b524c5c6a50f521d924c4c415130f1d944c2c7a90e55260e1b782229303035c4bfc72d12fb1e54353497b848225e6122839b040925de19b81ff0419) (ReplayFast.packedGroup 6 0x289c52f4c5f83822ea262ec99703c9316e2dd84630b85316622f87ad0b49315e14d81930125315604f8c4b187d314e30e85d298a306cc5e3c669178d313e62580d4989b02bc1654c4b8e9e1a8a624c72d0829311e1d283f0988b016c0bd808e9887030c0108a4a98830dfc1144add80ce2b7261fc09f01b530f612a807c987700d43344c3982de00e4132899a986f11dc18380e8961310545848a5e986b120c593c74f164d26c60c789b0986718842d44125824e04941b9804e9863008c061819b060603b2617c5890b4d30b614985689857011c0d9866893ef030c4fb44c78bbe131c2f24c29936e01fa5eac02b0a252e0e22486510a1a158a59dc37f183d1ece009801704811ec613081e08f53112428184168f4302dc06b479580960db411144d797aa135a225c5030896106a3c5c12502460dc424a478982ea09ac03f47858cce1cda3c0c367043d1df6136817316751dee33887448a2711cc289841c8eef053426147758c8a170a3b9c27117051dc630b89f28edf07340f2475f817e0512386c5970c09000e38680028e171c3438546bf8e1a1afa35dc70d0d751a1e38686868d3f1c3434f47418ebe1d0233cc75f0cf11d763af875c8d3b1d7c34e47238ebe1c8a3a8c78b0ea119963c586648ed71e2c3c246858f161a12390c78b0e411b363c586cc8e9b1e843a646638f42198a34cc7a10d311c7e3d0871e8e731ecc39c44218f661082330c7b30cc11d5e3d987808e971ec43a5465f8f62197a3a4c7b10f1119fe3d8867e8d2b1ec434a471b8e361d22399c71b0e65117e3b5845e885f1dac217466d8ed619b227fc79509fd19c63ca86708eab1ea43aa47438f521d0a333c7a90ccd13fe3be84fe8eab1dec27f44db8eee136a3a9c77509b51d463b984da8e9b1dc426d474b8ede136a22fc75508bd1d263ab845e8e8b1d4c22f47438ea2117a228c74d08a11d063a584508e7b1d2422847398e8a1142217c741085d1cde39e842e8e671d0c21744218e66108239ac739084119e639b84208ceb1cd421040118cf20042336c6750021199e33680108007199c00146658cca000a331c6630005198633080028cbf197c001423f84ea08fa50bc58d142d2b3613a8acc976316445d84a4982c22922507c161141d268631689a0983b09ac0f349f7805a27da4bbc24d12ed2d3e1448b4e981f0084607444d833e11325fcc27717f12da617e8b68972b030c5ca4bc185fe2f025ccc0c51731025e147809696af060c5ab4b21887a2c8256bc06315ad29b61418a6c951f008c5474a8380462a0a4edc30513b506ee0d381ba8373069c0dc4a2f8aea307451785a8984f030c6124b0b9616036a612c47501d9308e23f89a5934a130a4fac9f504553086232841c982f117c2178c170ea1307e02a8a60983b15d4052845e8e571cac20a4c1b851206fc0fd4c15982a151a60cc1f109c607e254dc1711659262e4c580da8e7710bc2a88a9b0e75305e3d4873c95ff2bfc20a4c158f2e304e397841498230ffc51e4b4f837a2b461b0822285cb18f42ff42e385ca2b44171472b969e1caa607c0c1149d30361f383d10c09302e02a807a98130e841f64c078cae2f3a602c5190aa1300e329856a889b195c22684d2980329dc06c47b98bea1ee42a64bff87420ba41f64bfd8ece12fa5fdc03f00fd2fe61ab820304312e962c48ba497ef0eac0a346c597e601e434687a90d8a1cac0f38bf5801e10525f9c00700122fc60f38bef937e10525f6c4a717d703245aa4be9801a00145b34be785162bf2338c67100212f9621285508d4b1a943d4868d00f92f8e214810697c30ab41644bdf80c205225eec0c505ee03b258bc1c101651db63b68b1701b5275e17c89d697b7074c00f4bd98d4e036a5ebc44d01251ed62be84f08e0f1ed43834bd588c2134a5e9c0bf03062efa511c4790999087610e8a2304452f465e8807694cb160453240cb894e062c0658bae97a3109c2064bcf8a0a15b25e6c27706c22f2e17483a107dd1ef62c3846a8ed3129c0bf84d08bdf1da43de85ee9793194c2b64b9b8b2e2e6a58dc149073a2c6a3dec76b0f792f1e36181e6978b001c0f34b998b2e2e625e1c00b03cd2da61448b689783063c05680e8977f12cc5dc4bbd850a09125ddc4b3030e2ee61d58148976f0e7407c4bb5831205225d9c71507952ec6252846f08d52b7e1c186150b1617ce1e58adf0be52ebe1d18148975b195c2694bab8386149c2808ba98b0213c25d3c3a104892e9629786110f271e4c2a7423f85ca08fc17382eb04060ac25d1c46f0b812e8623985c0973f13dc0f24b9988e22e625cec5c90bbd2e6e2368b99894a11aa5cbc3b702911bce3d486f2972b11d42354b9388f213425c8c36702512dd60df8b74971f0e9c1f64b8d84ba14cc2a74b8b87420e641034b89960a01fa5c3c651170b14042b647318a521cc25c1c62f02ea2e062a8842d00fd14ee31c853b0ac92dfe182802303f52df61b282ca96f7108439a87478f421d1c2284b7989660ee40a44a6180fa29841174ab784ea2ada5bbc37f07952dd6282828d03f52dce01b8b6796ce01fa5b8c48309852b86570841296df0cdc18c4b6d961210525b5c415137e07825b4c1bd03e52d9e4ce841496cb1ed439d842e96c716545b0c4770b812c860348b2096bf0a6404a46fd8dfa1ea436f4b4182f22d025aec4290971)) (q (ReplayFast.packedGroup 6 0x946a98d730fb206a40d38d7c8113017c01a8d5f004600946a98d731ada02246bf8092811302242134d6d8352069c6b744278046354c0128d731602000426c87dd029a061c3e38d6d0f9a1f64213842b1a26126c24e843b1ae314fc3f24d6d8352069c12b8d6c9abf017c00084d9006a35c4048808f051e064c6af87ca9ae3000426c805f006a35c43e18199011a0a546a98d8116021f740d481a70fb210b40ef86cb0f32154431487e1018627926b8cd811ae2360c6a94d7180be000426c8035052a02340a6818703261f1c3e28d710f9a36243e88d8b85e2074c60c4d8989b206a40d68001016e0e446c3c2d10e021aa46c2c0d5013e1f6a6c1c1a9034e11043ec8d73084e2daa6c0c05f1602000426c87dd006a0924048808d029a061c0cc81930f8e1f0c3e284890f9a35c46a98d7f8352069c22087d91ae635f62138d689af726fc0f14d7183a230641e984330489122612484d9035206b4000822504a2095c3e587c9037e31dc52e8d510fc2187c24484c30eca29bc10e84dd03ea074c3e880b707220b42580c05f1601356e4ca8d56960313640008035088a35c46ad87c70122023c124814d033e06543ea87c51af61f2c580828b05261f346a987df070a358438a8d778d8e355a6b0c4d900020f0c6b083cb06660d2c19c83430fc2181c30c87e30fa61f3c2c08d770fc935ee01a8d71088a023c0ca8d5e8d2311bc3484d798c9e124c2694d778b9214a42ef4d718046354c6b881950336053426c80010f861f1426c81a9034e00040f186c90d5235d661f87da9ae7136400087d69ae300940118445006a13640d481a7000227446a987d71adf09246b6c1e10d921cbc3ec8d6b884e10526b4cbef03c5359e0cf8bd69acb128c21d4d638a5a14cc21d84a90fc9358631583ca9abf1f6402487c49abb008c6ac4d5b80b606240474d5980ba09fc0484d578352069c0ef4d558352069c01181dd1aa529f626c81ab03520004029805d00b61f3453e8d4c8fb3136400087d89aa7136400087c88f8b136400087c49aa3136400087e29a9f136400087e30a361f7a6a6c4d900021f1a3f2c4d900021f926a5c4d900021f0c0b287c4952f06a40d68d3d0b162a5a620c1ab035231026a4c6c90d9627fc3d78a529a8f06ac0d3851d041d3516122824704ee0812378c5750b521bc46a1c1a7035a029415d4d4188d610c420f4d3f804a110420f4d3d8706162c1694d3b82e2035269cc629098533f612b8cfc9a6f0dac1b480509a6b14c4699c1cb15c934c632a830d07ed34be33787909a5b07340f14bf7895a2fda50cc1c3143134ae38286ee9a531b1c39681e7001e1042693cbf315c108461a78210837b0bf40de8a1894d329a43644d2585960b2417482b28d9b1b3437540dd81ba007a560c505158134060118b1e8d37140468046858d0a1a6a691c3710bcd348659f854e8cef19dc03f4be997d2347e5f9899a9a3b261c25c4d1b82de2fa406d8b2d0d4e00246144d198e4a1a7c05d4d178142036a68ac1711a27262425d4d1183a60bac0fb4d0f8ae228ca52ec30b14b934365cf854e9a171a3403c4d09814605bc5964d07891633da682c6570522149c224c503089215b2681c46f1a0319442e14cff808e314267ec1cb0a6233ee0f289ef93de153a5ebc29b17ad26ae4d580da99f3165c1da8604894b129431f84d499ef146430e873a99eb14643c24ced88e20c3432a8ced09a933661a58cd899e702b461b4cf187fe2fcc5b34cef8f22153a676c4670b8133ae05b80d099d314645b24ce78146036c35386c70e5a0ffc66981e499cb15bc3a74ce386d2179a670c46f0a0e105a66fc59508d53376237865505ea16542e0c5c10b7b137c2de4cdb82c630fa66cc48f020d28ee2978a3a95272a4c1144cd78a9e13cc2d34cd5894e0512549ca9303c9334e27e841099a30dd41f94ccf852e2f3a666c4f50a95332e1808ac893d7009c4f54cc9808e099c28e873a9723012c5c84cc78612142c60d4cc58e661b62661c5830bc933060e08b7e8bab1d0c3db85d4997f14740d98784997706cc6158cba997b14743394cbb8d86078265cc507154d32de1878b748e7f130c28f873e996b03b4075818f016532ce184829703e532c61b78220995f18bc13889a494ff11dc53f4cad84ae153a50dca1b0d9532ae5398b0c99530cb41034ca7882a27c42a541f383f6005c0f94ca5890215c43a74ca38e9e1ca43d2841109f2167a650c18100b6052264fc1b30ce132760df81f49937101c00f8725038e1a1c116822b070a015a64cc0210332025261ec0551879325e6248744992b0ffc5964c938ce21acc08349e78b06279a648c4810ae22c9a528c0db0d5626f43d78a50991f0ffc646c0a31659322e35580da979314045e44c898a6231f628e854a9843141c2348c7d184131fe285847518fe07ea636c02d053211dc1878c6d03f611a42768c80990f07042c1852509e13216020851d1711320e4db8a550ee5320618785be8eeb15f43ba4c7f89de07040598c2101d531f627585be98f711cc2dc4c7989861d9455f89fd18e931de0df873098eb280c06d4c7381b611742d14c7187f61052637c1bf151d31b62808299061e07ec58b80ea98d713e42084c698bf211aa53dc45308b229ea633c5910b71319614d8bc898c71d9c3b2872d13fa102c27c85a698c318b422b845d0986) (ReplayFast.packedGroup 6 0x14b43038b4317c21f7c2238c2c97c305341e584d9000218bc3ee819503461f125a1c4d90002149c29487df0c4a3542594c333029a136400087cd06fe0e141bc87d11a9a1f4c0bd81810f8a1f0c1a1834b1a921f3c3f180990386160c5f04ac5870e1f92560c0811aae354a550c0811aee354a16cc14d09b200043e682d906660d1c1a08349066e1f143e787e30fa606540bd85830fba1f1c6d684d90002181c317861b0fbe1f942928b9c85b302046a98089035606a40d3820b025b1b4c4ca81dc8103136400082d90faa04b43e8808103a6008c26c800106662b043e581bf051630640fa82eb09ba1f3c1118343013b012c3e24081829a020400084d905b21f5409687d1013a2a843ef87cd079a0f0c31783850fba06246a64ac189b20004199834106920cdc3e78ac10fc50276550808909b206ac0d380010e2a1b5404e828b0f96083c1058aa31a9e0ccc19b87cf1583160c3e981c105d60ab4161409d8e2a1b8453e87170d6a295436a800109b22a843ef81d30046022460c809105f20bdc17587e10f861f3c3158aa30f96012c3ec87c50aa202741a18be2954706ac0d38ac49543074c011808909b206ac0d380010a0a0a6456081f505d613a40df87cf179e1f2c3038aa2825b000426c82d90faa02040a687cd035206b41bf812d032a05ec0c687dd0f8e1f0c05b82d1152a1c3c5248a0f0fc21f7c2808299154104b600084d9025a1f7c3e282d90faa02040a684d900021f341bf81ab0352068c38a86e114fa08ac29685331b01068e26c8001078635841a387ca825b136400087cd05b21f541bf8081004605340d481ad0a0a0a6455082d1025a1f7456a819b0f8e02dc3e1412d89b200043e682d90faa0dfc14c814d010214143ed87c5011204b46a681810f86027c59486070c4e068c5e74b2989b200041e58a1b0e2e14b435a856719b2068e29287e2825b12dc0d481ad0002136416c87d505321f341bf814d01021414550812d034631b43f0862d1a7a286c3f2852d095e017c21d4aa1835606a437f8a950dc21c3c11583cb0a5a2a8216cc14d09b200040cc8193030e1f0c16c87c68df713640d481ad00020bf416887cf0e02027435480d485b3136400087cd00460a546c587d1072202dc3e281a9035a361a042c2950046141466784e90a4e07d40288b428103008c26c80010f9a02240d581a9034e06b42238445011602143ef87dd0102181c31786230c52185c3ea87e30fc21f940cc8193030e31dc2be8a5d061614243e187c50f8e1f2c2dd81c10b0e164c3e787d1069a02dc1c882d90416272c37d40818002136422287dd0102008c0a687cd16521f546d68d4d02f61f146d2837f1b631f446d7c1d3018e007a6d2c3cb1b4a1c5a6d6c4d900020e141e5871713fe36ae3ec8da98fb6369e23f84c29653000426c80810116008c0a687cd035206b40cc8193030e1f0c3e287c71652007c0e987d1016e0e44168800109b211143ee87011b4b27fc2618da3890e1f62594c4d900021f1c3e1801d18320bc417e87d10f9e0e4459487da9b0328043f24c418f8a012c6c04ad580b62b52543c19b150d1a161bf81a9035a1b6c54a8c4105a2015c34280b89b4304f425d4b29835206b405b80a505a22ca406a4d9f8d921b2c4ff8799098610a42a84d9d817e29fa6cdc4a90875366625184d49b2f14042b54d958356069c28f820e81c7038c2354d93893a056c25e4d918952134a6c7c46f0d3536360d581a9034e092c0f086c90d861cbc4e5820f084a10526c4c173098527be4f7820c9b07160c27849a39a8e121c4d186d696d706a40d38b6a93eb06ac0d489f50a9935260d481a71672078a35ccd490419050e24e8a2d0d72050a516c617145936062238c569adf186c1c38a1a960301741438090940312bc21d42358eca29bc168420d8352069c13681de81bb10ac2614089960200d426c80010fba02243ea820d0fbe18bc11a80dd0f8605cc6b7825b04da099c3e687c90f9607440118d59037e07d426e82230666280211fc1d109b200043b289bd13fa1c642d383c70b0e0dd41bd83771a9a1f44063823e940310cc5ac87d906ea10ac50083c69adf2c0400084d90fba03743e180890faa05cc6b74d7f8f9e35f637887da943706ac0d489e393c608aa06ec2351602000426c87dd041a1f7c04487d50c5e00d4010805f13f61f640a6842d0856130c3b38a5501ba15424bbc1bf061e07ca06ec4d90002096c13687cd0f92074406e8c18846b13640008d7d0f8600841248b010fba02243ea820d0fbe18bc01a81a71afe05340b681610f8a353402d80bd011e10c43ec81450292007c21680f706ea08d43e987cd12ee1f2c1458d531367286c6ab4977866e25dc4d983c49aff000426c87d9085610b41248b010fba02243ea820d0fbe18bc52c4d7d8002136404487d516021f740b982491adf08343ef862f0fb210b42158a58884f017c220841908c210ea106c00109b202243ea8b010fba00d4223842700be0244047824905260a64143814d0f96354c10687cc964b18b45008a48841b06a40d381dd0d921b0c36089ff13961b6c10643bf8afa11dc633420d835606a40d387d9085a10ac10684c309760efc24d8b25045535b629c87e49abf13640d481a70002078c36486a90e5e036c20a845b0fb5022600084d9006a017c04487df088e0a6c04884278046))) (q (q (ReplayFast.packedGroup 6 0x69c22281df0d821b2c36d879914fa358c2a7429f811e0254025829e8d2307e400084d9025a1f7c040862f0c4a18ac3ee87e30fc211143484aa183f2000426c812d0fbe02045508c2d16be18bc312862b0fba1f8c34887e096bf1f6400084d9025a1f7c04480810046017c5508be70f96351c36b89ff19a21f7464d8b5e99a330b43ec800109b204b43ef80890102008c02f8aa117ce1f2c6a386d90f3214743e68d630a99326e00084d9025a1f7c3ec80890102008c02f8aa117ce1f2c6a386d90f321474616808f03f21f340b081730a9a35343e18533017a1f9425a8a1d028a1f84086830f01c930b63ec800109b204b43ef80890102008c02f8aa117ce1f2c6a386d90f321b5c4ff851d03f211143ee862f143a1f845af816102e635346ce87c296bf13640008da8958717242f04aa180be008c0fc800109b204b43ef80810f9a1f1455087cb0516025422284310fba18bc0b68da506be0dd41bf8d4d0fa2031c0a44aa18f8a017c3ec802303f2000426c812d0fbe0204044820900a2023c22287dd0c5e05b44d146dd818e1f420fcc7d903f2008c0128d53158635ca0fcc7d903f2000426c87d5025a1f7c04080890dba354c4f687cb1a7e351a4f6c28f009627ea36ec05f0fb207e400084d90faa04b43ef80810f9a022414a8a8317ce1f743e58d470a3a1b643cc8a1d0fc22974185850909da1b742a685330fca18f462d46e588c616ea36ec4d90002181c31183f706d61f8a0fcc00109b21f5409687df01021f3404487c515421b8c36f86dd0dca27fc4ca89cb0f3235543ec805f1a8e1f2c1478a81012a1f74218848713da1f240fc87e10c52153c261853302ce05543f287c31a9a02f45dc4aa189b2000404089ed0f9207e43f08295004604b43ef87d900be2a0c4fd8d010fba0144218862915420c2417e8d7f0f852a860df84d900021f340d581a91836306426e801d15420fb410d8375040e08ac1cf85330fc92a863e284d900020da41ab8d5101f22d2c0a281550f8d07e614a802314ba0c2c28481bf03f2006c028808c93db136400089ed0fc22a8456187d893db1f1400084d9025a1f7c04087cd0352069c02f87d90b2635cc4f6802103c21f0c36486cb0e5e1e646af841502ce10943ee854b165311146b149ed8fb2000426c812d0fbe02042c98d7300be1f143e6808913da0a3c54087dd0c522ca428c87e306d22d7c2a785330fca18dc1f983ab0f8e355c0aa8d9e96bf356c3c84b29890e136400082d90e7527b63ec800109b204b43ef808101121f2c0288d470a3a023c36c84450f3228743ee459380be00942208095011e0a3c02843378b06179a173c59305cd04b6223808109b2000402f812d0f92008c5af412d80be1f64223808109b200043e6806f19a21f0c0108abb012a023c3ea829300a227b46b9812d023e0cda1afc1611b590cde26c80010fb6030c1fd8b2901cd04b626c800119a21f0c4f68d73025a1f7402f8081088e00840478095052601443e58abb0faa022419b835e9653030c26c81ab08c210ec6ab852d0d921b0439786db1936102a4f6c021088e177623a841886bf1f6426c800116521f8461689ed0dae0d7c6a8851f05b210ba1afc5010a4a15f42b185e706be17724f6c4d90356069c000820f1546365428b87cf13da1f8a594c4d90356069c0008d570d861b2c4e587af041e082c6ca8a5f0a2e0ccc3f1856f0bcd0cde00084d9025a1f7402f8081088e33443e18021011e025414980510f962aec3ea87d9011206ac0d38d3f04162a8c6ca8333066e1f3c3f187d3015a191409387e101ee1f1c0b08b289a7f356c369412d80be020422384d9000233443e18021012a0a4c3e58abb0faa1f6404481a9034e04b46b04cd18fb2111c26c80010f9a022469f87dd1a9e35cc6688d8d0f95334602f800109b234fc3ee80810fb2111c6b78d4b0faa2f5c32b829b0f9a06ac0d481a70a4e012c2b4852d086e077c22686c10db612641158d3719a1352e06784470102022426c80011aaa1b2436186a9139635843e5829313a2012c3e28d4b1ae9358626c81ab034e0004107820b1546365428b8333068e1f3c3f18d610f8935be223800109b234fc3ee805f0fb2020404481ab0352069c55d8095011e1f5414987cb00a2077436189cb041e082c5518d950a2e0ccc3e787e31ac3160c3258a849a9f009423684189a7f017c04084d900021f3462087d7004a352455d852d0a721f5469f87e49883017c3ec84d900021f340448d5f1b1a05cc0b387cb18821f526a4c025084d300e14d8c029a7f05cc6b74c2d8fb213640008be388fe1f6a1afc35f0a72173a5c2c0251687357c6b94b2980be020426c80010f9a2aec3ea862d1b592b0e26c800115832dac16cc3fb0fb502060408d530352069c0ef84d900020b643ea819f0fba053436489ff15821f8459487df088e136400082d90faa064c3e2819f0fba053402f87d9090e130c25d861309362b0c3f24b298c52367c3ec4ac189b2000416c87d503321f0c0408d53029a357c550c7d71343141c2398d3e85b3053426c80010f9a0b643e58b2915420e146a6818902f61f743e28ac10d8e1c541e689a10c0e2d0c31787e10fbe111c1498b8495432ca40a683c315421c525f0c2ad06b60b0a594caa10e2a000426c82d90f9602046a9814d0f9a06ac0d48ac10d821b6c594822b0796) (ReplayFast.packedGroup 6 0x174044809504f21f2c1e9cd470da6265410641a3800213641ca87d5013a1f7c13687d9029a164c0d18d4d031205ec3ee87c50c5e121c6c487670d8e08320d1c00109b20e543ea87d90ad21f4404e87df010202240d481ad070202dc16886ff152a1b543878d4703461f2c59787c4872b1f6426c80010ad21f4404e87df084e1f74348814d0326061c3e287c7090e02dc1ca8d531abe164c3eb8025083211cc3f0862909861d9455f8d84872b136400085690fa21a440c387c7016e064c3e2814d01020a0c02e802303a230641e986fb048a0e546b846918002136421387dd01020a0c04e87df0d221f2401181d118320bf418587cf0fc218a46be46918002136421387dd01020a0c02e8691012a10c4219859302b635345aa801d15b91a4600084d9084e1f740408283004a005c00a8d731abe056c6a68b55086e2b72213c7d909b2000404081a9034e29b454180251aa6109c6b945b78356069c1338a988b2711045a145698102075400084d90ad21f2404e87df04fe008c6c587d518320be43f0862b05d635fa2b4c081000213642b487d7004a2ad22b4c7d9000213640d481a7084f078c364872f05b30b6420a434b81020a0c54041f98aea350a04ec09d0a0a02041438447151e13a404fc53d0acd02766a9808109b2000404e87d7004a14f4213409d83f2053400084d9013e1f7404e87d501020174143844706961f0c0108181031a02443e387c509b200043ec80510a7a121c29380850ace181c27184c3137a1c642b483c706660ce4244821a8ad31364000837506f6090c244c2030fa50d2e0fc814d1abd07e600084d9013a1f5404f87dd088e020402e8287012a00843e181731709027e040805d088e14f46b2409d89b200040408287088e017464c87c30a7a021432b87dd013e149c2b385031ae6357c0a68167013a274204fc00109b2111c04082870a7a021432b87dd00ba32643e1809f0326025400b80e592f21eca04fc08100ba0a1c22384d900021f1402881670122357c01287d6810b15a426e856a8103136400087cd0102092402f809f0c0e02143ee844501ca1f7c0fc8d5304a6092c3ea87cb033e149c5eb856d0ad2012c27184df086e113424c8d37053f086c1f985df0652081a0fcc00109b203943ef80850fba111404f8607010209243e68a83179e1f54293824d0f95039600084d9010a1f7404087cd04b6095c3ea8a830f91021604f80810492136400087cd01ca1f2401180850fbe096c12886290faa1f2c3f081bf14b9021604287e50002136407287c9013e181c0408249088e141429c856a810b000426c80e50f92027c30b861b0fbe02143ea40e5813e181c040824909b200043e682530496095c3ea87cb0fbe149c2238569179214e43f086130fc9027e02f80810492136400087cd01ca094c12582570faa1f2c3ef8527088e2f2464c87e10f8607e43ee8c410fae00942818d4908362b5c04b856d0a720fe43ed87c70f8a19343f28483013e35446c98ca50ec507e626c800101021f3407282530faa095c3ef84470492092c3e5852717921f8402f8c990f8606a40d3819f0cae2f5c2b4804b086e14e40f1844d0fca1b2c3d787db0932169c3788d370b161f3c1fb82e90fa1039602f80810492136400087cd035206b43e4802301ca1f7c2238505012a02440a680850faa09343e58527037e012c5e7856703ea1f1429c81d30fca1f441c381f90fba194432587e11aa234f41a58ae883f3000426c87c901ca1f7c04287d50f9a14142238081049209343e585270ace14e43f2838700be008c048804b0f8a2dd404a81f903020c0c3e387cf093a287a0fcc7d900be0204124800109b21f2401180e50fbe111c04887cd010a1f5412687cb00961f1424385050a4e159c29c87e5037e07d40e987d1035206b43e181f90fc234f438089ff1b1107e626c800101ca1f7c28280810492008c3e680850faa09343e581bf03ea007422385270ace10dc5e78b750b6e16bc235408580be02041248023088e024404a8193010a01441f48b7481cb008c02f80810492136400087cd04b609443ea87cb15021f740fc804b0f8a03940a6816702aa34043e18d4d086202f458d4235976e0522072c7d900021364011805f010209243e6825b0faa2a043ee82510f9607e402587c5090e06fc52e87e11b161f4411a85931ae6130c3b2876313fa0a7c1848c1b03e2137426f801d01ca02643ed849701660fec65283610fc60fb410d82c30bca0c94103429f89b200043e185a90ade1f6c05786f1037a1f3a11ac4d900021f340d481ad0332061c3e187c7016e0e4411a84c283f3000426c805f010209243e6825b0faa2a043ee808d029a06640c981870f861f1424487c6825b357c3e140818102017c14f408183f2000426c812d0fbe0204303862f0c561f743f0844508de366214fc6910d961e6400084d9025a1f7c14f854e8d232a846a9800109b204b43ef820d03f10a7e00084d9025a1f7c3e687d9053e1f140fc868516521f72342c16d1b3d0a7e5508d5303f2000426c812d0fbe02043e6806f0d2229f43ee829f00be10c43ec89ef1aae0d7c29986c11b3e35343f2817301921a140a483b70fa10a7e3ec8aa103f20ef4096808100be0a7c00084d9025a1f7c3488aa11aa600944d98d73084a2daa53ec6911542354c0fc800109b204b43ef87cd0352)) (q (ReplayFast.packedGroup 6 0x25e400084d900ce1f541b4852901021f0436f837704521f3413b839b07520fdc2e785e30bbe13b41ccc73106f7046c026422986ea06ac0d48229045601542998d4d07561f921bbc9790002136403387d506d202043e0868d07de0fc413b814d0f9a1f64173c07f161a00fc6a6817d0f890ac61cc83a50b9d091e14480271b1508362f385e50c6e173a063c2070435019e4bc85290102000426c87c10e26019c303862b0c3218bc3f087e50fba0834199836f06ba0dcc15887d30f8a05a41e1837506f60de41bb8d4d0f9a1f440ea80c705cd08362be871309b200042f385df048e124c2e487c50fa60ce45d883c3019a0ddc3e8406792f2020400084d90f821c4c346820d00ce091c1e287c517f61f621c2c37f070a1f446d78d4c86fb11f400084d90eca0df21e2c24708fa000426c876509260df626187dc848f020400084d90f8205a40ba87c509261f72106c33306e60f340b487c480cf25e4294871301021364000820d079a0f2c03387c506860ce43e787d30386160c2f285c90fca0e1c3e6820302130134110406786ea25e429484d90002091c3e9837b066a0de41be83771a9a1f3c3e687e50fa2160c38383c500ce031c2f285f7029604240a4424792f214a400084d90eca091c2e485e30c6218d43f087dd0fb634e423f87d8848f0dd426c80010fca0e1c1c183890f9a1f446a680670406075406380f7048e10dc0a543c592f214a4040800109b21f043c8868d0386160c38382cb059217941e282eb055a0bbc6a985cf0fc218d43ee87730d722dea1e2c4d900021f4434282b2841b25e42948081000213643e087130e1206ac0d6814d02d205740ba816f0f8a35343ee87c3017a08343b181270fa603c403484ab02920dd41e2831d066a171466187ce841b136400080810f8205bc3e181750fba05746a681690f8a05340d481a7035a026405687cf0fb6129c23884d10c8e18d43f087e50aea0aec37a86ef0d8e2a541068d3d0f921f440138bdc92f3020400084d90f821b4c3e581a30fb11ece0ea82448ec705340ae812701ee3532383c5831a451c060ae87c68dff1f1c0af8a2c8da30dac0cb85e307e60e6c1d485ce8d0b0e0c2e487e48b27142c20e435b86b60aca2b4c51f041d109e0d481a70a06077c5f78d72828f03dc0a343d38a021ed21cac48d07f61cda1acc61d0aa10d3624284c2869712a41d4853f0c05083e0d581a7041d0cf63b2868d02e2037403f42438ae60ae2120c1e315f60ae2107c041041d08fe1c3822a8473149432682158ada10cc2b242058a4e088a0d1c0411a8d04de0d581a7068e2cca01ec1ab034e00f41a6820a820b161c169409d92fa0772044c48302d634e2040c00109b2020408282790f9609fc6a982830faa092404e87df01120f4c3ec410589b200040d187c30042020402e809d0fbe06ac0d481ad020a1f54102821504da1f240e88c19061e0c0c17b87e10f9e1f443158a6b0d221f7454b87e50a7e2d641dc83af0f8e1f4c0b08335078e08fc3898711098229bc38382d1026e0c6210ac239042a354c00084d9020a1f5404e820d0fbd08e600084d90102068c3e1802114d61f74102809d0fbe1f6408287d50c5e01743428d9f0f8a053457e4215840a000404e84d90fbe1f6404081a30f86008453587dd020a1f54317805d03a23064187830305ee1f843e787d10d222a5c3f2853f16b20ee41d787c70fa6058419a823f14b610a426142058002136408287d503461f0c010809d0fbe020404487cb04ce29ac3ec87dd0a3a351c3178a9c820b136400081a30f860084040805d013a1f7c044819919320d2c3ec8a070fba10cc08287cb00a2147410a820504862c1c1d48d530fca098c30b85510da2351a10ac39b06b22d641f98d530c0e098c4d9410589b200040d187c30102017464c8433020a1f4c0a1c39b1441041626c800103461f0c040805d193210c45ab87c700420d2c3ee819913da1f140aa8c0f0fa210cc04e87df020a0904121801d07521f9424e8a4b0fc2162c51f410589b200040d187c30332020401089ed0f8a017464c843116ae1f1c0798c0f0fa20e2c1a587dd02aa1f642438a07035606b410a81050fca0ea41f683f305fe181c3e784c3067a1d8c3838318820b136400081a30f86020402e8c9908622d5c3e380f3181e1f441c5802106961f740aa87d9090e066404e87df011228b40a18763016a264c00f810504720cf41f682ff0f9d068e040805d0002027426c87df035206b42b487d10fb20e543ea81a30f92008c13f81d10d221bec1688701084e11143ee862f0b25109e0d484d9000215a43e881ad01020e543ea81a30f9209fc348805d0046074437d82d1152a1c3c38089ff0fb202743ef8d59012a053421387dd0c5e36241e5848704ce1f1402587ca8df702d400f469186ea0e0c6b88b588b27136400089ff17c63622213c081000213640d187c904fe01740118095029a35641ca87d50ad21f4404e87df035206b456a81950f8e01441c080b7037e0b4454787010e06142435487af0fc218ac2d480d508ba1f6a0d1c00109b20e543ea87d90102017404e87df04da164c0d180251aaa35cc36486cb0e5e1e6420a84251366152c30c862f0a5a1f946cd87dc8347164c00084d9072a1f543ec81a3084d164e00084d9072a1f54222859302e61f72213c001013a13643ef826d0102) (q (ReplayFast.packedGroup 6 0x15cc32087e50b96181c0d381ad059a162c1e282af0b461f343d289dd05720d3c19f87cb06621f4a0f7c00109b2019c3ef81a7035a0a5c17387cb042207bc3ee84a90c0e193432986411aa21f843f285ed1b161f442c5868505fa1f3c2b9834f16611a1626c800100ce1f7c14b821103de1f7425486070c9a354432987e10bda362c3e8850503e607043e78acf078a1f322f6c081000213643e08765004e1f0c0b884c3090a12045bd44a98002136403387df04220a5c28282148423000426c82e70f96019c3ef82970a0a02043e086d30356069c28b84e90a4a07cc6a887d905fa010410887ce878b06a40d686070c9a19046a887e50ae60e4c2c58b510b450b9e040800109b21f0403387df0a0a06fc65987c30a4e07bc3ee8171052e1d941be86070c9a130c1738d5086fb000426c8067042a1f7a0f7c2970886301a033c081000213643e0806704e209a413787d50f961f240f783578a121bba0f7c00109b202043e0806704d21f2c13787c904ba1f340e882710faa09243f0837d0fba0f1400981ef0c221f941d4853f048907be26c80010fc206fc1ab87c303a207bc5b48d7e83df136400087e1037e0d5c3e184dd09be07bc3ed84a90de21f3a254c3610586286410d80af0406065c60482b2878b136400081bf06ae1f0c0e881f518320bf43e78d7d09ba020426c80010c3a1f8c398868500990d5e184835686fb000426c80810f82019c13787c904ba1f3413487cb04e21f54124862906fa05340b5817102be1f143e18d4d06ce0c245c7437d800213643b28daa85cf12143ec406780ce35443ec85190f22000426c82e70faa18942a842e785ce181c2f642e785ce053400084d90fb2019c6a885190bda182c311861d0fca1f743f083c509520df426a84330deb164430246ef837e0c2c14481f28ba7181c2a84357804e2ada1a5c1bf04ea0f3403f8333006a088a173c0671aa2020400084d90f821e44369834b0fb2068c28c87cb0ba61f741be85ed0c0e182c30e87e50fc20f142548c670a9614b430286030b6217341ab82e68bdb019c6a887d90a321e442a845d7805610622e9c0671aa21f643b283db8c460d321a5c0671aa20d2c3f2860b0ade020400084d90f821edc3c886d30fb61f640d1851909161f2c2a685d30a5a14cc2e387cd0fa601ac0a1c27702850dde26184810fb50d2e00084d900ce35443b287d90696181c321834d0fb90d2e3ec83c50ade000426c80671aa20f6c3ee834b06ee0b9a1edc5190f6e1e443b28623090a12fc2e9854d09361714296860285cf000426c86d301021f040d187cb0d1a0fbc1f8827705ce1f321e2c081000213643e086df04520ea43e643778002136436980810f821f640d187cb0d1a0d9c377434b8c86000426c86d301021f043ec81a30f9613b4272806706ee0d5c1b383db0b9a01341a5821c86ef020400084d90f82019c6a887d90a320df432184a90da6068c3e584ed09ca15bc3db8377032e2c3c26a847d086610f43ed8d7307f61cdc01a822307a2303430185ab0b8a314c3f0437d80ce35443c884d9000211bc1ac87e086ef1f64040800109b21f0434686ee80cf020400084d912f214a403387d506d20ddc1e287e50c6e1f641be87dd0bda1bd42f384ed0bae0f940cb804d0e611bd6040800109b21f0434684930ddf2fec3e245ed8c6e0da42948081000213643e0814d0bae179c2ef84930b921f1407c81511a9a01a45fb45d78fb214a4040800109b215bc27685830f9e1f6c2eb847108da1f0c6b98d4307f6312437a45d7895218dc1b489e909aa124c2eb8433009a180c1e8822286fb1f64040800109b21f0403383c50fca1f543b2837d0afa1f6c3f0847f0bda34e21bec00109b2019c3ea80810f820f143f2837d0bdb05340b8815f0f86353405e8069177d0df600084d900ce0f143f289790a521f541b486370bbe17242f3847d06ee0df41448277040e1bbc11084e31aa61d9404084d9000234e43f0830d0bda164463d80328ddf020400084d90f821a3401a807e86fb020400084d90f82019c1e287e512f214a43ea83690c6e177c2e485e706ee1b7c1be87cd040e08a410f839986f60fca1bec52906d218dc2ef85c90bce02041d4853f00d60fcc5ac8d45002e0e646a984b709b200042f687e10c520df22f6c4ef09c61364000830d0f86357c3eb847308390f161bb89790002136403387d506d214a404087c10eca1a341e287e10afa192418685e70f8611f42f687dd0c2e05c426145ed89261f143ec803f02c601fa1e2c5e912f2000426c80670faa0da42948081078a1f3413b85ed0fba193c342804d0446087c27686d184061ae62e785de8d0b193c2fbc4930da117b600084d900ce1f544bc83c50f9a09dc308837706d202043e087910eca17dc2f687c906121a143e183f302e20e9c51687c68bdb18440d481a703be153c2a886cb0f5e169c2f68b5d0fb11a1600084d900ce1f541bb83e707aa1d942fb897901021f043468c77061200d43e18171098228b403d849b1a9a014c0648148878b184400084d901021f043c88b8c86ef25e400084d900ce1f541b480810f821e443b283770c0e193c31b87dd0fca0f142fb83ed04ee2e343e645f7829a28b42618d4d02fa368c3e243c58102000426c87c100ce1f541bb864f0fba18dc3f287650dbe08a43e683a70dfd0e6e0148c2686ef) (ReplayFast.packedGroup 6 0x1f7423887c302de110c0f787130da61a341e6807f0ad20ccc01a89bb0f9509060ba862d1b4d08fe00084d9045a1f2410881c508061f6c10787d9007a1f5403387df0eca11bc1e984770fba35443e1847f0c4e3622116c1c51ae6020400084d90f8200f43ea826b15821f62108c7d90002136401e87d501021f0436981c1037e1f3c3e5826500822a8a107c7d90002136401e87d500ce1f7c04087c10da6149c29287cb1aa209942b441ef8002136401e87d500ce1f7c30386150c421f9453887e2838b1f6400084d9007a1f5404087c10eca07143ee817503de11cc3f0862d1b5107be00084d90fb207143ee80670fbe10fc281803d0faa1d9420b841909ce00a43ed87c308fe3624303861b1ada158a0e2c00109b2019c3ef843f007a1f5404087c10dbe06ac0d4846d0832004c0158d53094609ac21d852d0a7214f43f2823f0f9904b62538471099d00f600084d9007a04b43ee403d8fb200f4270821103de354c173800109b2019c3ef80810f821b7c36981ab0352069c22186570ac6085429685390a7a092414887e50f9a1f2c115804106ea0e5c1058d4d0666062c1f8412d8fb200f427084eb042207bc6a982e70002136403387df01021f0436f86d3035606a40d384b7025a1f8c326823904920a4414287cb0f9a010410583330bce100c24b843f0ac614b429c822b0fca0dd41cb83f102fa3532096c7d9007a13840f78d5305ce000426c80670fbe02043e08765090a071410a86070c8212e426187e5093a05340b88d4d0f8602f409641c58002136403387df01021f043698249052215a43e5412d80d207bc6a98081000213643e087090dbe06ac0d481ad09362d540a481450f9a0dd41ce83ab01e2095411587d30fca17ac18e403d8002136403387df01021f043b2803d0c0e193432b8d510fba04b43eb8503087e1f64242841b098600a40b887c2825b04b4040800109b21f0403387df007a195c3ee83310fc207bc6a986410fca19346a8860704221d9436f86d3035606a43ec820f090a1f2c25c84c30522071424d849d029a0fb46a68375074e01a43e6843b04aa14b4115412d8102000426c87c100ce1f7c01e86570fba0cc43f081ef1aa619043f2864d1aa2181c10887650e121b4c0d581ad0ac21f641078431086a12143e584b90986071424e814d02e20fb46a687c306ea0e743af87d301e2171c18e403d89b2000419887e103de354c03387df01021f04369803d087e35cc0968291045904b60f78d530002136403387df087e35cc04087c10da604b4116c20f0f9504b60f78d5305ce08440e283f7025a088c271837c825b053404084d9000201340c7812c838b13640d481a7035a0004199836106d21f3c6a88573048100f626c8001042207bc6a982e700ce1f7c04087c10dbe1b4c0d581a9034e1f641bb85630ada14b429e824905221f343e5822d045601542b4804106ea35343f1820b038a0ccc2c183f10f9e05f401e4377842207bc6a982e70002136403387df01021f0436f86d3035606a427185031ae6083c3e58291010a14b429e87cd043a0954116822b00aa01341ba8d4d02fa0d9c1f641c589b2000410881ef1aa60b9c03387df01021f0436981c509c6140c6b9820f0f960a441b4873107ee0dec2f3420f8fb206a40d38261041e1ec42128bee838b1f6410881ef1aa60b9c00084d900ce1f7c04087c10dbe1a340d581a90ac615b4278852d0a7a092414881c50f9a1f2c1b2822b00820dd41f8814d00fd0cc610881ef1aa60b9c00084d900ce1f7c04087c10da6140432983311792092414887cb0fb215a43f1857d0dca2a9a198c00109b2019c3ef86530a0208440f78d5305ce02043e086d30d1a06ac0d384430fba1f6410a824905221f2c2b480410fc601fc105857d029a057c19983f11a9a177c1ce83ab0b9d08460f78d5304220b9e00084d900ce1f7c29283311aa108461bb87d909b2000417387e10602019c3ef8501042207bc04087c10da6085412482910f9607142b487e308060f4a1bbc4d900020b9c3f082f50fa2019c3ef850104221b7c0d581a908e610fc20b84e7042a158c12482850a5a14e43e687e5072608aa19fc439003d0b9e10881ef1aa6000426c81a9034e0b9c3f1833f03c61b24397800109b2019c3ef85250fb2085428182d91ae500f601e87c4867f000426c80670fbe0b9c3f18525042207bc6a9824907a20f9414882850f961f340d481a703ba1b24397800109b2019c3ef80810f821b7c369868d03561f641078041084a01e4213841500a601543eb8d4d087e158c2968539086e08ac3f2814907261b72173c21103de354c00084d900ce1f7c04087c10da60cfc124829105ce1f2a19fc4d90352069c000833f03c61b2c3d78a430fb50cc600084d900ce1f7c04087c10da6149c198433f8002136403387df0c12187c3f287dd08860abe29c80848423084400084d900ce1f7c32987e10c821f943268d5107be0f9c30381ef1aa602043e086d305d21f4415783318f960984173c5690fb10abe2c5800109b2019c3ef85270386086c15785a30ae21f6a157c081000213643e081a9034e06b43d587a30d8e2a540ee82d304aa0e3424487cc8423000426c80670fbe195c3ee864d1aa20f7c1ea860701021f0410887d105e61f0c0b8800109b21d941bb42118002136403387df0c9a354432987e10f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x426c81370f92019c3ef80810f820d5c52e87cb0492082a0d3c3290002136409b87c90056142c03387df01021f0420e87d908320fe42738435087a1f6c3ee847f03561f9410587cb034e1f540ba862f06621f8469c8767137a26dc38c834b07960e143e643318b22276a194c00109b204dc3e481c10056142c03387df01021f04124827103f60bf43ea41ab89b2000409b87c90056142c20e87db0fb2106421e87dd08fe0fe403387df01021f040d587cb0417068c28e8041198906ae00084d9026e1f240158419087a1f7403387df0c2e142c3ec80810f8206ac0d481a70faa05d41058acd0f9a14cc1c3822b13ea1b8c216824394ce01fa105c00109b204dc3e4803d14de06a40d6830505d61f8469e87d0834f0bf460d41378002136403387df01021f0413781368277088413b820680cf00f44ca81a9034e019c282824280cf000426c80670faa082c3f0865302761f2414b82cf86160b3c0f9413b807a26540d481a702760c7612481dc8633065c24c413b8002136403387d504161f8432980810f8200f44ca81a9034e0774130813a85cf149c10a42cf89da316a105c03d132a06a40d3820b0487078c6a9420b8002136403387d5052e082c11c87e28417083c01e86f309b2069c0d6800103e607040df87cf04161f2a11fc53d010908b62928abc841f00f437984d900020c2417e87c30f9e07e43ed420b869e090a0e2c1d51555019e00084d9038a1f2c293820b00ce110c116856d051a083c6a9422d845a082e040800109b21f04282820b04d6354a116c4d9000202043e0803d132a08b426c800100ce18fc3f281ad035219443f0803d14de34f43e88607038a1f2c293844301021f0415c828d037e1f340f9856704b20e1c17b852d0f8605bc50d41c580ce020400084d90f82099410581c50fb209940208d608417141409b8d52838b071436a87150d9e1c1436d8081000213643e0826500ce110c10582cf047e158a167c081000213643e0826500ce181c3258b451aa10ae629e89b48417136400080810f8205bc3e1815d1a9a02f40b487c5029a06ac0d684ab00d205240a2837501e203dc5b787d2838b1b3c3828081000213643e0826500ce06ac0d685251aa21f641a48041038a05340b4815d02de1f146a687c3017a12ac0348149028a0dd407880f706321f4a0e2c6d714ce020400084d900fe1f02033c0670fb104de6ad803c80cf136400087db007a261403385030389019e040800109b21f0401e89950352069c0338d5304d60772033c0670c0e136400087db0fba11fc04087c102ea04dc3f086390c8a1f946a881ef0806130c3b389bd136e1b5438c820b0102000426c87c1049209943e58527037e13c42d981f28417020400084d90f8215a41e587cb070e149c1a587cc83df11cc15c413780ce181c040800109b21f043ee87db02ea09043b389bd136e1b543708719041604dc3eb843f00560ae45598461151a1f340f78a49087601a46a6420b800213643ee859b0fb602043e08175007a27f455f824904ca09643e587cd0a4e06fc29e8a8d0ace0054015802708621f0c23d846b0b0e31ca033c081000213643e087dd0fb605d4033862d04821d9c4de89b70daa1c64105820f0f920ae46b981370492099409dc2150a4e1f2a09bc4d900021f6c1fd80810f8200f44fe8985157e0f2c09b87c3081a31cc06c807d080e0b3c09d8d18826f0f2c1ba83cd007a29bc26c81a9035a0004061813705ee0c0c3e887cf1a7a2bb41a187e51a9a1f14257806902f2052215cc43f0bad083e040800109b21f0401e8995041d082e040800109b21f04033803d132a1184231820b045b354c107c26b1aad082e040800109b21f043ee87db04821d9c37086d50b36082c23d843f005626a455984e7151a08542b187cd049207ba105c03d14de1bcc26c81a9034e06b4000813705ee0c0c3e887cf1a7a15d415c87e506660d141a083350a721f8c3e587d30bfe1814292828d037e0ca410d4137804e020400084d90f8206ac0d38b750f96099409b85690082082c1a087c50fc60ccc3e780ad13cd019e26c80010fb600f44c287e100ce11cc0e2cc711ae5019e01e8a6f09b206a40d6800100ce1f940e285870b2a1f441c182d2838b00f437984d9034e06b400085b90ade16042be87cf1aa20d1415c4067807a29bc26c81a9035a000429c84af0b2211ac30280b5019a0dd416887d0807b020426c80010eca1f0403387df007a1f543ec81c50fb6083c3ee8175045a11fc12087e509861f842c886070c4e14042dc857d0fc5083e00084d9007a1f5403387df01021f0434684430946083c173843b00a601a4380807c85cf000426c803d0faa019c3ef86df047f14f40f787cc841f083c00084d9007a1f5403387df01021f04124825904d61f343e4853d0a0a159a116c00109b200f43ea80810f8205d43ec87650c3636a20f7c1ab035214b429c8ac5045507160f78081000213643e0803d0faa1d943ec87db047e1f8412087dd08e21f0c0b780670fbe08b43e48505041e1a3403f81c50082192c3e58211851a08520f7c00109b2019c3ef876501021f0401e87d50fb21f6c11f87e104821f74221822d0f921414107824904b2159c29e87cc838b000426c80670fbe08b43e48505041e0714201821109e208fc2c28d510fc200f43ea876501021f043ec87db0482) (ReplayFast.packedGroup 6 0x21960008864904b000441249038002249245dc00111752166000885890af000442b483d800220f2470c00111c120ce0008832920300044ae48ff8002254a47ec001125523ee000894690a3000442848dd80022372417c001105d23e6000895891ef000449b48f58002259a3f8c0010fe11fe600087f8900b000440247ef80021fba401c00110051fee00087fa8feb00043fa480d80022032407c001101d20260008808900f000440342ab80020aaa479c001122d23c6000891491df000448e48ed80022442450c001114123ae00089189047000441148e98002246a447c001111d1fce00087f29077000441d4879800221e2440c0011101225e0008896911b0004446487b800221ea444c0011111220e0008882902f000440b487d800221f242dc00110b521fe000887e910b000444248938002224a445c0011115225600088949123000444848e780022522472c00112bd237e000890c91ab00044b848d380022552468c00112d92326000890a9163000445848c7800225d2462c00111f5230e000890e9023000440848c18002255a45fc00112e522f600089689173000449748b78002239245ac001129520de0008836915f00044b748538002214a456c001121122a6000896a914f00044ad480b8002202a451c0011201227e00089449133000447c48438002210a443c001117121de00088e690e700044774871800223da437c00111e521b600088ec90d7000447a486980022302433c001113120fe000883e9037000440d4863800222da3fbc0010fed215600088c8909f0004462484d800222fa425c001118d2126000886a908f00044314845800221da420c00110d920e6000883890630004437482b800221a240ac0011029209e000887290430004438481980022112409c0011081200600088548fff000442747fd8002212a3f6c001108d1f9600088128fc7000446f47e1800223423efc00111a51f7600088308fb7000441047d980021fb23ebc00111791f5600089388fa7000442447d1800224c23e7c00112651f3600088ea8f97000449d47c9800224fa3e3c00110cd1f1600088fe8f87000444347c18002209a3dbc00110011d8e00088d48e13000448f4705800224d2380c00111e11bfe00089608dfb000446146fb80022412379c00112a11bc6000884c8ddf00044a646dd8002240a36cc00110551b5e000892c8dab000449046d38002248a367c00111d11a4600087fe8d0b000445145ed800223f22f5c0011251175e00088b48b97000445445b78002229a2b4c001113d158600088188a1f0004456450d800222ba270c001124d1366000894e896b00044b244ad8002250a255c001120d12a60008962891300043fe4427832a0f9e025809287bf15c43108a3287ab00ec3c443c58a1e18e42c8830f16c10eae30c847f093a058425f4397870e14d4117438d88261cb44c287ab0f22335a1c2c62f1b120df6641876686ef14344f0435f875218121a5c0ad02f203a219bc62316950cd622c85a8844f05d4113432986c20a441fb40e58026039217cc3710bc90bae2ff8605073e173216cc22b0dfa0b4a168c18b095a2ee20bec0ad01dd051e0be8146845302f4034801e844f18b41e5420f936e1cb46b5807e841715d452f41f98a1204dc32486e483d70d9419b41a9833a030c23889ea834f191c55241a3808201fa09bc50906162a9a033c57d007b164431885b880031f6400084d900ce35cc01e898505b104160e8808180d6007a033c1a700021364082846d0fba04dc3e4802b0a16019c3ef80810f821f640f587cd04ba07e43ea8c1b0f96068c02086d714ce06b46a68069035236c20d6c15f181506a626c80010fb207ac3e680670fbe04dc3e4802b0a16069c0fc87d518361f2c28e810508da1f7423987e10c5202043e0825d03461b643cc854d0a661f9436786db045200f453784b5035205340b88149017a1f0a0d4c51d04ba068c36c87990a9a1b3c36d82290dae299c02081a9035a268c03d87c5044e05f416880b5029107e600084d900ce1f7c04087c10fb207ac3e6825d020a11b43ee84730fc218a409b87c9005605d41af8d4d00d236bc3e8837f07961c5c4ff82410fb507ae0d3800109b2041423687dd00ce1f7c23987e10c5204dc3e4802b0a1602043e081d1159e2b340fb87d50f9607040ba80410b6e0d043e741a780021364082846d0fba019c3ef84730fc218a409b87c901021f0410787d504e205d40d387cf05d61f443ed87d904821d9c4de86d50e32068c1e587cb06fe1f3413a8690834f1364000810508e61f8401e86f308ea1f6c0fc87c2820b000426c81370f9200ac28580670fbe00f44fe81a70f9e1f6c20c841d0fb210c421e83f90fba11fc08287e10aea18a43a180a50f862e540d5c5870b45041626c80010fb604dc3e4802b0a161f6420c843d0fba11fc20e84ef07f200f453781a9035a06ac3ea81eb03f607d417c801d03a21f446a087cd06fe04120f5c00109b202043e080670fbe1f6c09b87c90056142c3ec8419087a1f7423f841d07f213bc0d587d504e2082c3e58435034e1f3c01e8abf04ea1f34194830f03d61f0c05286fb1a750ca600084d900ce1f7c09b87c90056142c20c843d0fba1f6420e83f909de1f6c23f81ab0faa18bc04087c102ea09c427581f70b7e074c2c887d10fca0e0c2998a1a8357)) (q (ReplayFast.packedGroup 6 0x30c23884b1128e01a4096814512d624e40a4810f01ee03a416d83ba949b001403f4a4b9a2e29d42d14213836e084a524c52704f6159a520c26b0ced28fe29286450ad928b614c856684270d041094a258f561cb42084a218d4e035a50dcb3d0799285e284830f03f5259e29e891d85262b6a3c6c4a312391bde2fc85988b6715042fe84d685770aec33686f683bf017c402873d16f6077c2e5802312561b744b383fd0b66111c22286f30dde1e3447f862916da000650280008f1b20142d984450dde259c0ef85cb10e619ac37880a116f60ff401184150e521cb435380db029a05cc369829514ba27ec0d78c3a8cd7008c06189f88b67259c2048403100a2dec1fe805f03be172c011892b10e61e3437985050532024404a84d9006a053433585b3142e1bc40c68c6c942f028458545b38a0a06bc0db81fb10d2149c27885b3179d19ae0118299012a053404880350a0a0ff443988ff142e1bc40508b0b035e06dc335852710d1285e0a68979031a066c36988490dde121c31689c198c6130a3c6c967100a017c0ef85cb004624ac36e84510d3e21cc4e086f1136a030c46c89f9003e23fc0e384d90b1a14c409786d303323402097c62b06fe096c2a787910f1a295453786db0e2a0b5c11783cb025e02e24e0cb7b07fa028402f89c109b127d627c84fd05ad2706011892b0dba1d1c341806f082a1c9c39686db0d4e036c06b814d016a02dc58f809512e2015c369824911b214c44a2496780be077c2e5802312561b7439e87210f9e1014220850b1342259c4ab8ab311fe1184236847509ce1364547843b0dde2364296866b0de618a450b466b85322f3c04a81fb07d20c4a0efc1df09b10ed6136866a83bf201443981b516f6077c37983b50da627044fa87cf004a259c4b984750dde1bc4050877c93eb09b40da83fd17e12706136844508821bbc3e7862f07fa24b60f386c90d961cbc3cc8a36876b06d45bd805f076a111422084310dde1f3c1fe892d0de20084061801f038e35a2496c1b501421054394872d0cd21a9c5f980db01ae095c0a6815b016a23645aa888a876b06d45bd83b50f9e00944d0896712e623fc23a86ef0de218a40508cfd13ea036c46c814d16990ed60da81d907fa0ed437880210186066464c801f011e092414181d7006a293404c8bc6876b0ff40da80a1076a1b240f381e3049213f420787290cd200d402289d1032621221dac3fd1825077e4028873036a2dec02f844703be1b4c4bc86f1014227041da81e30d921aa449687cf07fa19b401a804518ae2122496c44700be25e437880251576053468b41df888e201443981b503be27041dac44716f6017c0e381cd039613f427d86dd11b20334527828712d614f41228025010a1bbc21d8375076a1f3c303849b118217d44c6892c83bf20144398447036a1d1c341805f00de286c230843b0a7a14e446c88c104a60e1c0ef86c90d821b1c35486db0e2a0e5c02b8a1f0dde11c437881591a2d287e30d81610795286e4028873088e06d45bd89670f9e0ff46b44a078526109a4e0cb7b00be14b427b84f5087611844b387cf07fa27040f149f58d4e1aac36387af124e169a060c2fb0182008457789f501d527e623b8a7f155e27d60c680b293df0aa4169496d83a625b24f4c299179d10ae1a28627078d06c614784268207092c0d881dc81ff03fc215810293cf13e420949e18042290223cc65108f127760eb801e934706644d149d78706186c4fc49bb823e08824dac0c3004e04124d9c30905120fb24d1c021051e27ea4bec27d183125e614d8c9892eb09540f244798886061423c84d492e711b421e841883ff092c0ff8a9292e3074402e8023003d25be303821492db14244eb496b894625a629e806b0875259e012841892cb1a9c363893e92c726dc3968bd092c314945e7495f82e212ea4aec1810289256e3158b5a92b3092404249578a16269a4aac02b1255254e137876e92a3110404a494f873a05224a6c1c309e1252e327849309a12496251892492930c340ce847901d1251e2388185088612924a2c37f039e08ba4a1c05f0946007c16e846a92832bdc2d3493f83960792259c4b308d524f64db8a5517010fbe1b78277075218dc17f83ee9277141429382b89273129c064846a926f131c49ac3250565108e26180dd08462d9a499c19b088a2432498c4af159524be18680e8925b1d8439384b9084610320fcc57d061607e2495c0cd17b524a63088c2e924f13ec0f149258cae110c26a492389622d5a490c3b31769247e2dc84e50ac524762378cde923718ac2d3491989ca085248bc02317b52456285802b03ed244e30a8387144924462208418921f030c61380e705fe02ca486c4a308e21352485c4a308de065422284d48633135418c84cc8ea311cc283841c800300043a8474b80021d2a26dc00109b5199600086648cc30004330465f8002197a001c00100051d36000874c8cc70004331475380021d4a100c0010401233600088cc919700044654875800221d242fc00110bd2186000886091b3000446c48e38002238a467c001119d2076000881c903f000440f4835800220d2484c0011279241e000891291af000446b4829800220a2416c0011059236e00088da920b00044a0489d80022272459c0011165229600088a491570004455485d8002217244dc0011135) (q (ReplayFast.packedGroup 6 0xadc695831a800303d43798001100a077c36c803701fa02cc43980a701fe0b7c3698a4704ba09bc06f4a4796f60ff452d814d033a01fc4e486ef148e06dc0da862910d2172c1ab88fe94b703bc2e58a23836a2f1a16fc80503be21cc00080fd01fe288c16f824904de172c01386d30f9e0c2463f4a2381fa053436987cf08ea243e014890e85bf0b7c3468995100a077c439800101fe030c36987cf08ea00a465a83090b960f360da81e685bf0004402803700fd03fe1a186d9006e05a413880c3149603fc1e6400181ea20140ef88730002030c4248b7b0db21bcc369803b04e2292c16f847108ea1bbc3e7817507fa291c03f42df8da60b7c3e7802914450b7e06186d314961cf439087470d0609c401d83fd148e01fc03c82df02ba009c02c85cb036a33f420383b4949718ac317861911fe1bbc5d888c085bf1d1c34186d3018601fc03c814d02ea057402980e70dde222c02c801f09461d7c07b81491272089408782df161e17ec1dd4a4789b2290634987990d1a261451b4a2384e200ec20c843d0dde05d4317807f0d261e642a88429137a130a06fca4111b1000640281df10e603d451180b3031e0264061800111fe11dc18689eb0736172c0da86d90de62dec3e7803b04de0ff45e34001831e030c04c86d90de62dec01d80df07361f3c1fe800113d6172c123c1b504de2f1a000c73d08e2105437787290e5a18a433487ab036e06d400088690b96091c36e40df8076026418480df0b9606d413781e7178e1b2c21283fd0f3215443e789730c521bba511ca231092063c07785cb036a2dec1fe86d90de609bc5f8492f88ee24ba520c9b50b95288e06187cf109211d4014818f01cd272e1bf82d285a301a416844b3819212ca48cc5290c8e2a1233ec2711a35199e0138cb6859f0a5c32982ce850319f434440f581ea201443981df16f610d42198443087e0a0436c87cf07fa00ec33386d30dde05d448c89470b9626d401388d91256096436e89c90d1e06dc47f8cb710d1251e0da826b139124660ba800b123229042e5491982ea26d446c825916cd199e26c87cf07fa00ec37786670132002c0538849031e105439786c91232172c077c027061203ba48cc1e703c6092412a81c7039a23645d386dc8ccf13641fe86670b9606d433686690d921ca466981e28ccf141414b8cb3047206bc0df88d30cce21a4242851f0e6d1a3e0ba825906fe01fc347822688a30e0c30d8bb285ab0ff416a42818dde1f3c1fe86d90de2028454d42439232170a109c2f308a103d643980f503be201410984d904922dec36c803b0da60a5c2e581b5050a23640e5828103ba053436486c30e5e299c4a389cb14461bc405081710cd2090c1fe87ce944711d44cc49cb829a24943778171035a1bc403c888b0186014c4e2c4b1177e26ae2358149074616624a3c14d0ca6251c18686f102e21bbc2378924928f14044a389998f9e26261fe8414928f11cc1bb84eb0b850a0614b85cb04920a040e58998850300ec124807e84871bbc2368924842703d412481df100a084c2e581b516f61b644a381e704861b22109c0f503be2014282828d050209245bd86d911b221a44a3803b0426068a4b6c02b12e5084e1a0868b136e272c38a821307860f3428b83870c0e230429c85629277166423542438076090a479c477004e1ab62ca896c8ae7029c01b82ba85c7165417a82e28ad714045b144518a02194c5b142d596da169207ac1df100a03d45bd88730db21b4c16a84090a061cf4390840508a223fc2818379045a136446088d30b1218242b9856b0cae1bbc35286f10bbb00a42ee46a582e2292a2b5c4d90a0615ac2b6852d0a7a139c29388d9135221a42e5824f1a65114632986a506ed0b5601d87cf07fa0b5437884510dde05c434fc3fd09cb2c8c68b44518142195c20a87290cd206dc0da88690b96149c66742d585aa1bbc32b819d12190b5606787cf07fa1394356814d02be222c06184b100d22efc0a483a3073a114446083750dba23cc34f858b055202e416a86f90829139647f85010ca611dc186856d09ca170a356c03b07fa1ab44b488d916ce095412785cb10d20c240138b748d5b126c25788c10c26262426046a589ce15b21bcc5390c8202121a2c47112490b6e3288a2281eb077c40280f510e5054e16d80e881eb2dec36c803b128e03d4377815311b2096403f8747136e1c5434989bd06f209644a3875b068a13042508491870e0f2a1bcc6070c3618b446088ff0a72365a1a2c9b70e2a0964523415396f6251c01d806b0a7a10ec25784b11182222c1c4815300fe26dc38a8a1e82a709ac13285cb127621a207fcc290e2903d64a38b7b007625ac25188d904b20d1442480a7068603d4378847101fe126446984cd099e12443038185020e222c4c9871102a503fe1a180a7094600ec32584cd08fa041c35286b281eb0d144248343014e25ac46c8259128e1d1c3568b7b0d4a1a9c359871501a203fc1e1813506f203d2352c03b18510d164b588d904b2128c4a389c50de202841a288d30c96124c269817f1116036c02a86a4868b02844b588d9128e0d144d588c1055f18fc15749ab84b2183c4d549c592d623642518947018611c40c8890d08d61294303864b0ca2161c46088d311fe0e1c1a28573138a0f1a4a3c3bd029a05bc0b4815d02ea1bc4424888b0dde) (ReplayFast.packedGroup 6 0x224a038c07300e20adc676c52116c91c361d2870c868b06741a2491f923e338a1dfc6070c36189c3e483bf1211338e22186511219337e313872a923f110c251819109320b6a31cc5010b2214e431c891e99a7194449947a78f4e1d92668c5891171331e1378b66998b15d42d28cc389f607922c9c4750b2532de1868309116132ce2c685750b49326e32a8c9a995f160c18d4ca187f6146430e8571193b3054279859e99370c3423b85bd08d2252257cc57503ca33ec36584f315f128de26187670e5a295451b4c9984da324e1fd862b1471324627a84f90f2532162ba87cc990711fc5934c7d82c2128263bc30302f90ece23f8d3880db0ecc0364bfb82d22fea59bc16d166d31863b3876514aa27f46304c73814a036a194c2ff065131b62bb80a50e89319e4a084f319f531962978cfa95631e5c3d685510a9e145c2798ab109e13186136854f09e61eea5fbc56f17ed108e0ba89e70845317e292821498bb14f421f8503149130062c48c0086bf14fc1af4c07888a067c6034c578a6633ea629c60b0a9d313e21b80849897184c2d34c4989e214a44684c41893612e261dc261117530d65d088b097cb1a4c520879917c930c612e87de985b209412d881c875f0ebc2e64c298a3214744654c0d8ade3032613c51d10c530163118c04984314a46714c1988720212609c53104ae2b9a534ca6903c930360d784f0981718445c64c098a3222ca603c6431b21300e62e807e97ef145c2784a0b81aa282c0834bf18ab210ea572c58715c92566396872f0f561b242d381e50c0e25625f6c26718f90196222806497c709b4384406580ca10ea5ebc447180514de12b8d3489ff14dc27f4bd18c5209bc49e433d8c5209bc2d389fd067919661fb83ed0cb20e7c1d48206978b06bc1e94bb982ce2cda5dbc53f077218122a9c55d0aa610ea5dac07f14e615425d9c43f0a06106a5d3c79d0af52e8e31686290bd52e86455862d0d092e766308a509723318c6c44b8f836e1dea5c2c60b18292e062ba81b5160d2dbe0b78d1e95c71dbc0e6858f15c52dae3d5859e96d306bc334417d831a05f21e4c45516110d2e13283c8817f02fc1a545d5890217525b1c1b7007219a25abc58316ad07ee28281fa96c3141c5d04b5f81460ffc2594b5d852a064c1fb4b5b858e0b0c1b180ae96b3141c23985be96af0d941624b518ca614042dd4b4d86ca0b0a529c7970f2227fc4fe8a531009279e3b387650e5a27f44f387ba8b7b16f45d149c7938e10525a5c72d0e892d160c884989687141c6654b3d816e0b5a59ac269007206dc4e44b3384d200e44cd4341815230d215ec34105792cc6240872a965f05cc5964b29874a0fd2592caed0ecd298e53185a8964710540e68d7a96370d3c15e4b118902187c63c4b078d4e1aac36387af124e169257dc2630a452bde4e78d2d08b22c624e7c58d1a5a273c2d24aed84d626dc3638bc50f112ba605180da95bb01fc0038c1c8b6b16d42784adb82ca26b2567c16f159b028c4cd40438086324a4d3c0a9178d0af605581b70aea0af42d445118a22269a562c99b001619da51dc61914752b0628c8abd96ca1e3c2a34ab584da3432556c52f168e2a962a784fd1a5d2a8e2808c6488a72d9c22989a482470d9c0c981229543126c25e4a9d835e2ab254dc0a301b61a8c4c983470366041c2298b0a83f70c2414b81fa9533098403f40f58c5a03d24fcc161164902862ba80a08ad70bec2b5402d805a27e24a1c0cd12852a5e0ba8cae9527187c6484a1f84d23212167c509059d24861c48a1e80c3018449040e5802e0392542c19d19d92a062328c2094fb11c461849f788e227da16fc50505bd28fe2808a3e8317062c5f6496b888625aa4a5c197129502f605e8ca086ef10fc1bb4147873a051a4f6c19313d904b60c2812c87a714941e94a758a12317a538c1971af1297e0ce8d3094b70a2463b4a4783262e42018c031198d26c605689b0941b14642428b6481ff074407f49df88ea00a407349b98796277c1694873937e07923dccb3514211d1e0b7815d1075107e2818475087e00a420f469f82ca03420f8c02303e1084628282108967312c06d434d82ce26b2062c0c516210cee3198b9c86370bfc5be42df852e08e215bc61f06990a0629289b883bf184c2c585a281ff09d40fa40f582ea09041bf8a0c81430294627400180021bc40ef88050db22dec01d80f510e6028407f86d305be161c379846308ce11a43a3875b050205340b8816302ae1bbc24f884911160b445f6894b00d2052446088d911a60dd4299825d0a32182c3dc428180760adc2e5869f0e7a1c8423484630b0e1f3c202802b0a16107c21a801f09b2071c0e888d904ba14c4140807e85bf20145bd887301ea077c36c803b014203fc36986f305be222c0648069096211ac18d899b01921cf4390814d02e22efc5aa86ef11822364237846d0a6623fc3e78611174a101c5a3431b8962032437986d90076028407f86d304ba0c6c46c814d16a90b7e0ef88050db22dec07a86f310e600ec0508157056e172c19d80b5002a007406886a7136e01fc124826910d20b7c2858c9c8677201443981df0db22dec07a8157007602844cd831b8db21bcc15b85cb04ba23640e8808100560b7e34f87ce856f00ec0da826f0ced03fe0b786f301fb09c44cd40df8b2212ca053c1b70676)))) (q (q (ReplayFast.packedGroup 6 0x1692288c2df01461e9c47c8753105e12b4251896b088626ac0cf844d0e46017c14d840111ee024c23e8407053e104c28888f48f4f028c3d38561115616dc223805f0536128c4b5819f089a359c200837908fa0a7c2eb88b30b1215c462c47a781461e9c5168829105a1f042008d050f52206c1248cfe945b0a6c516814d033e064c482870510821004281848d18aa08e42b888e4945b0a6c223837900be028c0498abb004a1f4438287c90802128c4b5844d0b120a7c23e8c590ae224223d3c0a307fe1e9c5964a27935e1cc402584968f4f05341ff80a3082a1ca43d38829105a30ac251896b0886195c40d8bad0a4e0a4423e8215192e138c2b8821d053e20d23d3c0a307fe105439686a701ae02d433d814d0812111c02f829b012600d400881af036a06cc513896b0f4d289e14d844706f2053423d87010dfa24ec29387951a7622323d3c29b088e0ffc251844d053e11f424c8c97009615c446546eb87fe10522b6c68517422e72116c56d045a181c52188e48ccb24fc46d45118ae22d2a16fc2df10090e8e14b82fd03e50b7e1d1880b101a20243f78c750a220b7c0b886910c5a2e7216fc2df02e2200c407861f0ae21e9c15b45118fde289c282866510061f6434886eb00460a64223805f02e618b404a892b091216345c887b70a222acc2738a8f03e607d451687f90626071c296853906fe0ad440883171ab603643f880b702f61fca18bc6a1157e2a544c687131a7a17c41e3831705552e4623f83fb1721289e16f829710061f64407847f0046111c30f857115ae362c1bc87f3091220440ef8a271b2531d66e3880712d6333c4b686910ff205bc12c87b710060fec1078b670d4e1eac0208c750fee181c6e4c5270421333e2218505052e0b7c3d48657055e333c27481f305fa200c40787b710221fec245860907f628ba6e3c8070fb2132e22184a30a0a008c14c805f055e0254048892b032a01442cc81bf0a4e08440fa84cb003a11aa1d1c3a31009370e29c8a00935700944b943a3901a0e8c6e189aa9b6f094c6db4dc38fde365434849ab90121fbc3fa880b1356200c4038691094625ac135816f0ff2072c0f286c90f7a1cbc2368c710f6d26ae40386910fb2128c4b5844300be1fe421d8253039614e440886150b1225021d1c8090fde370c3fa880b13560e8a68ac1cb14d126ae40487ef02e212dc33088030eb211fc63c86070c26204429c84af135610fc23d87b70f7a0fec6388d871a2a1cb43fc84a10d4e33e406c80b7091126ae4b4843b0ff201a44cbc9970fe524ee25889aa874712dc40187d908fe0a6c223805f06f220442c486130b4e1eb44ff8d930fe612c40c38ad70192052401283a308f624ea6e2c6c91b0d370e401880710161fd4251896b08861fe40e58dc30fb209540f286c90d961aa439787af19b61fc40cb8a71124a203c23685710f6e0fec6354dc392d61fe40e5844309460a6c0cf844d055e27444088589053e203c24c86090096250412587f6853f195c292823914e234dc27184df053e0142017c02f12211ea632b846d0892139c3d44dc18c522c9a6dfc30b1b6536f634a877e9b771db46c44db982e618b419a4db78c5a28926dac62918cd36ce2c8863d0b8136c60af888e9b5f15d440f4bdf830e2f7a6d6c5d70c321a126d5c24b10d136a62b885751131298e531854e9b4b09bc6334da384da153a635cc6b0b493676137807894f729ec51e4d9b839a25021e4c60514f60f226ccc4af0b2218f41af4d97871a13f46334d91839624fc4a084f91b21348e3468693132a1e6455a4aa9850a2aa2512cd2303c9181653d872a8bff110c25185390c7e0a0451284630c0a17fc1d885cc944b110c25185390c7e129414084cd02fe126222dc5910c7616e4266857d09310cd622d86a70d561cb419a445b81b631d422d8a249b2b18b40b98b9c9b231b24365872f066b1ebc19a8410946b28d42a344258d4e1aac3968a550f5e35442d3842518d5352e25184431a95363629f8cf89b0f072c4ba4d8584ae10544df893e9b0315f46bfc37312312e463168b909afb11fc317817318f135e6129893e9aef0adc4694d758a4e25ba6a5c6570a0211bc6a584d496a3194c28085811996118c5a842e785ce20fa1acc51906b11bd645f88c919f223821d7c4a30b2218ec29f85b90dea17fc2be83ae9ae7124c36b4d718a5e2302619c571186535be44988bf02b612746894d6d8e5a31b26b4c62d1aa53596251846f0ca228fc6b1c4cd121612626b0c8b904a622da6afc46f0caa14242e14d5b82ce30fa6acc8db111a02d46abc4b116a932b62988cac9aab14bc60a4d5387f611fc0b9872a8f6b1ed44654d518b4e13cc2a34d49894611bc2228d489a9f147441f4d4d8a720baa6a5c3190eea0f9451f4d498caa067c26a4d4784c2095442a8c5d11c1019e2eb80671165350e41b806710692eee31e86f480c7018c5dd4a6984aa29a269fc8d918ba21a269dc14f108134d60b883b294e729cc2a74d3386ca12623dec6c90d961aa43d780db01b2117405a87bd0b4934c60f289410d921b2c2c386a90f5e11ac2d480b508ba035a697c4930e0d34ae0b781731059348e36486cb0d521ebc63a4d1f8a5e2b4c494423f850e08fa641c3fb1905108e316826b084530f60c2806c932f072c61e899712e9090e23b85010ca6090a68cc8e11246) (ReplayFast.packedGroup 6 0x36c0b988ba92b3028c10a80950c0e053451280db0d561ebc2d385891ac109ce33280a30f821c24223805f02e6370c06d87c90d56162413949259b2a1b52332c6651b2a1382332c3ff01461994412844700be10546e1872d11721eac374466582e636e406d84f90d5609ce3d787ba810b0b7c051808504e620bc25688f700be0a6c012840108fe140c55d8239029a23d4166c571096509ce0518273080211fc37387a90cca1f0448482cd088e193411f47a984920a6c1488cff103519962818665047220d2166c7c10ec60b34223829b039607941bc86cb0f921ebc374c58918951b9e30f8d0e8ccb140c11c843f0146017c012844b15662aec27384eb029a064c10a80db096602bc1f183e9170215c41658898859b092405184b70f821d8c223824b06f21f5c3e485270b12184c62c8a2f0ade15c43e689090386289a139c8290fa2017c14d8503004a08e455d88e7029a2c42042c2df014612dc20483ff08f602143a9882f095a1a74223829b08fe0de420a88bd0e5a184c35387670f56169c06b8d93146102161ff83bd01460b341128285010a11fc20a8c970e521cb4397857118561a9c36480db01ae056c332827317e61dbc5b280bb1b7a1482332c3ff014630ac37386e90d2a1d5c05d85211646001c5b242cd87fe028c166824905360a44414881d1036144449f42cd87fe028c042847f082a325c394872d0ae230ac35380db069a035c0a6815b016a0b342238435138a205a166c0b50e5e1b2439483790cca072c0f1800716ca14843bf869501760b342c6859912b210dc2354665903a218c430804b13a102160518829088e017c1bc88b50b12184c2d387ad0d52036c06b814d02b602d449d888880eb0b7c03a883d10a21ff43ff8401094625ac2218813039602143f6825303ca1b2439784150fa625cc2368015002611ac6e1858710b218544a0408590a225ac40981cb0ffa100404287e5045a1f4c2368d05124a20fc0cb81b310721ec42b9c0a90a2330ac361422d90a210041eb408590a225ac40981cb0886128c02f819f089a359c14d8dc3053e126442c885703621624304883f0496250203ac2df0a22028c042822d0d0a22ac2db816f12d6110c01d80db11361a9c12c8913136e175c03a80531b8508b6051822d0ae623e448287051206100401d816f04d62f1c06d81b30d4e1bf43638c5d0cc915ce051896b08860b842b988f709c223744b9816f0026244c6e188bc8ae725ac17084430946028c10e8dc30ae6072c0f286c90d52036c0a6816f11721c242c4846d153e25022b9c0a30fbe22dc0b786150b1229dc06d42e184d609543ef422d8ae60b844b5822d120515ce11684e085c30ffc17083d797de361a170c7df045b09ac68d408585be14440518085115616dc2518443080208b4452850312e611b468287a9002e00540098925082e11ac4338dc3032e0f5c1f083e509de13ac2cc80af10ba0b8416582a7113a06dc2ba8572845b25ac03784090066105439686a7045925d602a89d4845b036c06b8157016a21e4034897e810b028c042822d11f212b447b8401007611b46828925109e05343d3c1b3161508b63d38705087e140c11688db01cb14f462e828512d203942308418845b241401d84010146072c12a81e5178e1b2c0d987af0dfa149c148822c8f4f01bc051896b043a1e9c4ba81cb03ca1b2435480db01ae05340ab80b5124a11b401987c312ff007c06581d692eb235c3b18401007634145e381b310c51e9e12482550f521d8a10ec053002601a44b987c30fa21d8c0ab803b1a29021603780a308120ffc019808511f21d4c256896b0e461a7401d88dd080e105412a8d270e5e2f1c0ab86c912fe25d40e480ba810b0ffc0518085082a1cb439786a70d92036c06b8d87029a055c6ac408587fe128c4b584430cae02146e1821d19ce053449284650873007c0e38bef03c9087632b844300de09241308255116e218c2c48527082a085439684e30f5608742d3804d0c1229c4471408580a610e404282490d89144616f85110f4e143c2b08685115616dc223805f135610046e188a50bae185464ac58916972db42d347a78f4e2d2c47c882f135623da5a5cc95105a1c14481844700be00944888dc308ca118437f801f12d218542c481c71696236a64ac4a312d6110c64a87c1104a20744b9846d0396094c0098d311b86185441b4c95888625ac02f89ab1b861c243e487630c2a16245d6c1cb1697094c4a047a781461e9c47c8753105e13844b584430e461a7402f88dd080e370c1298d29117a244c35387ab0c2a056406b85a71463162c05d47a78f4e20b4412896b088620741298ce71b2205340b286070c42135c40a849310691e9e1ff80a3088e017c3d389051206370c37f86150b12169c3d687a50d5230ac06d8adb0dfa053442083e785260f9a3d3c05f088e0ffc251896b087614e45d682490ab2339c0a684d708fa1e9c6688493082a1cb439786a70d9224fc5a547a787fe028c2b88a310f4d2eb60518c95088e05340498bad0dd5334636b88c711c6333e1298c758c2a36425d6c03507fe028c394872d0e5e19a435387ab0d9206bc0da87a7145a1494325821509ae137c24980af00a22d2c5ce893f04a61b3a5cec36f04362e461648ca90bbd2d2e3ef8adb10c1290e46b82530da928b636b8d7911c51e9e2b88c3319a2)) (q (ReplayFast.packedGroup 6 0x23042c480970dde184c2d387ab0f5a1cb4354834d1092064c55d80251331025e26c844700be370c46085890536128c4b5819f1ace113446c829f0396234c24c8609036236ac4a0407580ea0b7c4548853012e17ac2fe8d95114d17f6051850d113e17f43ee816f007609ac4cd45fd8946227c20088a90146143402f8445135610ec3ea8b2d014612a40a6815902ca224441080c902920dec26b86070bfa150445782370b12274421385a7006a212c64f87aa86f711f424983df11a1025e16f8075113e10044548853014614341bd88a708fe1b9c468871b012e1f7401d8171161612cc528899b035e06d40d9856f0c0e184c124825510d6212c45787310fc60d84294804d0752179c08d83f2812f229c42980a3113e1004254847f0dce234402f8441004a24442328461003e10ec0e3871d01b612cc35386a3170215bc3638c2b10d6078c0f2884b06c206bc1248529012e086c0578497047634942f285c90a811c760a6815b012a224414180630a811c6e45480a3113e1004286847f0dce234420187d50a2a105464b87290ade15d4615886b1096070c2d1c52909e10dee44f84011152028c28684a909460dec3ee803b0b461f5421e897308da0054009846b0876161c38d80db16161ef43558b810366361c3d7886b10961f8c2d3836104ee14fc3038bcb0b311c6e0a6815715e224ec44845a3895210541eb872d0fc61a9c0c580db02ae22421bdc89f080222a4051850d095226ac20187d50a2a0dec06d86a70d461aac5c0872d18561ebc435884b18d6070c2b7857118910dee22284a300be10ec44f8401014612a41bd8541115e062c2c48891029e208453888d10ae2122c62c437b833e111444f84010146301c578847d08ca018c448814f1042124c0d888d1109615c402381b30ef502160078459160d01d616f807511f62004458840101460214480837b11fa05cc06d85a30d462afc4198c2b0e26111c02f88551b8622fc30d8d530f963174470870d84a612421bdc90110020dec41985a391f600ec0b880a301b6266c3538d470e5a1bac3e5437b91f6240423f88010802111c02f829b1b8622fc04f8503004a112c11c8ad71576024427384eb11aa224c0a68193042a18346c980af00a20fa44de8a190d5631cc438409f80be240440087cb08f635bc0c380c91275021640088b1014623ec20084b5094625ac22188e1010a23f404f883307ae1f2c281897308da004c20b8dc30876139c27788bf0a5a0e1c47d8833007605bc12984b50396036c58586a7157e06cc370871310aa08ac1e583c303fa181c199822109aa0dec266409f84a6110c05188fb080212d402f89ab0f96339c49f81650d86209c6158a0710a902164b588e10946200405188fb080202144198255096a072c051840107ae1f2c6828cbb10a90216470844300be067c2268d67053600d414f8499036221540d9824b178d01d603a82df010a1ff441e809f0fda168c3f28665964a09022d1c09f0fda18b4428844700be370c42c85890b4e1eac363872d0b46002c0f181e709fa072c12f8413102620fc62e87d28b47214442c85890b4e1e943fe847f080212dc3738a331856215c2b78575107e1494421829303860dbc10d8795015e125c16489910bc90b3629c84af0c821c32116c5890c26167a04fc7fd059a1f9401d847f08022144116800b08ba273c40c80cd0ada1f4c21f8503013e092433b814d02be20ec2588069175d027e3fe885104720de442b88590c3e16242d187ab0d8e19cc6c38517013e204a2b6c6eb05aa1cbc3648926845b1ff401d847f08021b9c42b822d0fa6140c11c824905222f1c27fc1b3107d08b629287fd007611fc20084b70dd6325c11687290ade15d44098c2b0cd2210c29e806b050a20fc0d78365135e050c3988497023e3492166c851088e017c6e188590b12184c14d88510b4e1eac3d286c7059a02ac00580a91086078c6968839039620640c9836317fe204a166c29b0ffa11fc20084b70dce316461588570aea20fc292864d1086070c3ca849703d5021603a84b705be0214166856102e215b40b880a30b6e100454988b30b6e00ec0b880a301b6266c35382490e5a08e4375850311490f1e2e285de859b017c2238dc30bae184c28785890b6e11fc20080a3096e0b34342827302e60f7c45280db096622cc01289110d421aac55f856f0a4a11844c689bd0e2625a421d8d93113614b443c8913070e09242f883c7012a1714199817b092e1792166c05f088e370c2eb829b00be16dc23f84010a1e028c13988a50a06009411c8abb1166053416642738c263252042c2df014602140b880db0d4e1a8c35589b70d8e1cb44de87af09fe1bac1398d870cca1b5438487df0802317461588ba8ccb09ac66187ba89ff1d2c256877f080211fc01d8c2b00fe01c403b4273814605c406d86ab137a1a9c39686c7136e1a8c3758d8701ca100415b847f007630ac38d8a510e6601fc58586130b3a14840ed877f0e3a1d2420284fe81cb1f4421f80e511ad021616f80a3010a1994139882f11ee1384223805f004a24440b98dc308c222f44b488dd04a6244a139c0a3124a10041398959104a05cc06d86a30d5630ac3d7881b0f76317427d8db710392566281843f0802028c02f8025089624446e184e708ca118400f8969038e2564124829303ca1b2436186a91856) (q (ReplayFast.packedGroup 6 0x23e41a5c62d02ea308a173c28d136a107c01380c30a0a0b9c23b830f11e6199c1e28a7f155e1dd40a68099123e0d2c1ff85e9105a20a440d8837106a11fc023860d0e7d17a61ff84d3120a22d4473860d16610d2e3e087d10e0a1d8c3eb87c50f922424200803b08fe0dfc306851f06961ccc38c42e7851a0b9c17bc02701861414251847108d60a042cc81d305ee2f740fb80eb03222c5a140c4710946110c31f8539094a13341408b4485cf0a3420f82e707fe26d401380c3019e1b9c419882d105218b423f8c63166e12e42618815093605340b08817045201a40a48145038e074c1ba80f70fb60eec2c685e90f7612843d1875b152a1a6405c82d68dcf107c20189b5004e030c282821d007631c4393872d130a2a543b387ab0d1a0c5c12c807f17f601e40a6817502ba21040298901111a2f6c00f84b10292051437d81c718660dd407b858d05a623944758c8705521c0218bc8db0482238210ec8fb043a2412173c9b5004e1f043e887050f961d8c23f825901ea27e43e287c303a608a2146c505051a07bc18b87d30fca1ff43f683ff00760b9c3ff846f088625ac25186511026135412c85ff829a2d9a173c7fd02ea11fc5b3872b0492099430382e689a700ec5b3841504921ca45b481f2862f07bc0518317104a1b543848401082a1cb435380db029a05c4481849188de110c251865109a90c5e0f782af12d60abc221846f0946194426a814d0c72028c06d86a70e5a0c5c37587c0862f028c06d8abf0e261a9c39684910dd6028c20187d10f92100401d860f062d124637587630f92096424842af9a56028c06d86a70e5a0abc3e08c7110510abe05180db0d5626f4353872d08060ae437582af0fa2189c200803b062f24245e28b0a857324146388704855f1bac6d387d0851b0a343f288010fda1ff401d840110a2141415787ff12d625b440987d304b210545b3872d0e8e1eac2ff88590c2a30ba157c7fd10a21414316847f02ea09043b38c63136e19cc3e98517087e0ae4409825901ea01ec40c805312a90a3614688fd106605bc47d803b0146036c61c899b0d4e215412c872d11c231c462e87ca851b0af40518505051a209436a840100760abc481844312da128c38489890e5a1a9c3d58cdb01b621940a68157110a17fc45c85890b4e181c3048d7309a50abe36a817108fe2a4c63c899b0dae181c1248c5e851b0af4282828d055e00ac21f8bb309ce0c5c303862d0c2a158c29c86fe862f0af414682af0a0a10fc69580a3062e14e41408c8b137a1ebc2d484550ae21b9a18bc2bd051a0abc0158505087e2acc5468d2b0146036c35589bd062e092438e8703106e244c40e471d8dfe244c46d4317851a34ac05180db0d561ebc2d484550aea26f4157802b0a0a10fc5598a8d1766139c0fa8567038e074c29684c3062d1c0e12088b511ae096448946e789862392157cd2b0146036c353872d055e18b4382898912090abe05180db0d561ebc20185050dce0cd42d48c8719090a360518505088625ac4b682af04920a34381864b0a4a158c29c871d0e42036c19a86a70c2a26dc41b88b503462332390c4a3029a05bc0b284d30926205238ec7630f921f040b789128e07028c38186e70c42346c41a42af88860abc2fe86e70c962582373c0a30e060ffc19a816f10521b9c41a433581b60cd435584f915111c0e3e8890908021b9e24583de8bfb181c30a8621179e149446344598aea116420a87cc857b028c25684e1105e1d4c200816f0e46036c20386a70d561cb44de824111f225b420688f6805f028c28280230532111c02f84cb1b860254048892b029a00d41e4844d057a00bc4d48ab308c2139c2758a8f03e607d421d89e90626071c29686070cb61c6c3ca811b022604642f282c90b8a0a9c2fe884f09c222f425588dd0b161cf22fec11302320b24153817b029a140c38e87490bfa1d843d185a908aa1b9c38187bf0e42364c2f8838710f91c8646688b711860dfc39045fd952a26342fe8d3d0be20e1c3f047498dfe1bec46d86fd0e7b0e0c390c24d13711c7636a8903117217b43ef888508fe0e4c6c9898f0be11c6e057849700a20dbc2f2821b0ddb264416446e782f6044c08c82c9054e17f46c98d3d110117f645b89cb1185140e2c6858911850c5e350898d152a1bfc37d88db0b120e0c16b89cd062e02dc24f875d0dd90af628284030fa21c24382840108fe18b41ef8909190e1f3418982bd16ea1f5a226c5990146141420483ff080611ec58581af03e607d4189801d190e11ac32d8c4e879314140c980510a4e08441f48c1a843b05d431683c8812f0b7c03a88ff0de21bcc2e5809716f61b4c10e86d902de00ec1358ac4843b1364223805f1b8623042c48615043a1bbc0b987bb18021eac3d680b50d8e1cb435480db001a002c0f181c709fa007c20880250f9d0876223805f1b86230430a84d90b1225ac5d688d8812f1bc42e586f30e7a2dec3b580970db200ec10e86ef02e211343e785030bfa002c33b826104aa34fa2fecb7b02e200ec06d899b0d5609244de82391aed11360b886f300020ff420a89d517d21ca439682610ece21a403882b70a4e11f44698583135d087639e872116f61364251896b088623640e582551b0e1b2439789890f9e101410e897308da0a7e21d801508d614b4572409796f61364223805f1b86) (ReplayFast.packedGroup 6 0x1a1414b896b05c104b61ef81ed005e0534225812d02a71584419882d088625ac486881d0c0e094c6c8412d829a0ffc061815d02d21054396872f0f561b2422f89011126209c22184a308e20a040968069127205240a28599021e054a22fc02f08be06ac61988e512d628b20d5c8ab10f222cc23889390c4215c40d5445f8a4a0854303864b0c6630bc37f444b87fe030c48188fd0886128c238844d121a105423586d70c0e1cb42c3857116d50f7e0f6802f08fe0f7c1e4844b078b0f1425b83ff04d630d4395444b87fe00bc412868504c21cac6ba88ba87bf0ffc20f8403005e068c1ef8175085615842928b09082a15bc2ba845d0e5213c440f8c2b0386206a1efc1a3029a11fc25b81ed07fe107c20180c3005e209434282110076057c37588850e5212c4034814916ca145c10a83df02f6196c1dc82e087bf11fc1ff803b0dd61ca45b285170e5a1eac2c1863309e222e40d7822d08ba0a320f6c3ff005e09240f683df052e15844128833105a25ac140881d18ea20da1efc41f03da112c1ff8403018600bc0a6845f094611c4486844d099e156c2ac847d093210ec00980e7013202b42c2821109e206bc146883307be20d222fc02f115620b448182b902ba1cbc44686c9096225a46c388da889b128c238864b09a9112e1248403005e110c2ae88ab1206240415c872d0e5e1eac3648c33198a079c4728701035e360a0f6c249005e0f240d181ed02f610ae1ff8175106a15c4584417b88fe0ffc36b8571192e002c0bd41ed805e09241e4841f080614940f643c988fe0ffc14b8825078b20cc189c62d0c090a5e01d8b6683db0ffc0d181ed042205d440f85751611084641286850d9e02ac0fdc1b5051907b6124858309e206bc0bd41a3906605d447e417b87fe05ec0ba856117e62c2422e8bc682f720943428119851a11742b6402f8232068c0718023088e0a6402f8095029a141401789a11aca28fc6608851095a23e447b88f510de11fc0f4402f8232068c0718851005e12d208cc1a301c6008c223829900be025404883c9006a05346e1892b0a0a04644d08d65147e33040bd87d1120a239c43687fd090207a62bb8b5e82f7141414c8cc1088e28fc6b2840102f61c243e987c512121f2438280a30706122c3e6842b0aee117c38b417b8802111c14c8a3f1aca14140bd87ff11ca028c2458b5f161615dc0d78b7f0e0105ee200844708fe105439587290c0e2d9428b89e8823304640d180e30046111c14c805f012a02441e48035029a370c495850511fa132c45f88c9120220042c7844d0f96112c55984eb09ce2a3c0f981f513d2238418981c70cb61c6c3ca817b10aa224c12680b713ad04660d180e30b36046401787fc81c7111c02f8dc300460a64048892b012a063407180510cce166208cc4010346008c223829900be025404883c9029a370c49585050b36132c2cc80e3005e1fb440c87ff10b217f423f89c10fa6112c55984eb09ce2a3c0f989e910260c4c32d871b0f2a046c0bd8119107e20ec2f2824d093a171456f40e3888e008c14c805f0122025428280c3031a014448e8b75086e038a0efc5050c8a15f429283d3042a07b43728774834714140d1829704720b3c0ef84ad105e23d425a84010076122c2b881e910a2028c3bd874f035e1a8c1d1886f036e345c42781710a4e084432b88f883d30b3c25a82970a0a08e447a8571095a122c01d8401004e07ec0d781c103d21dea0efc1a3059e0a5c2828239078a1a6431f83a303e617a417886a5103e1f6c3e08833105220d42ba843f12da10042458379105a1d3c41b87a503bd1a9614b850504720b3c31f81f305e20e8c38e87d10ffa23ec473886d12da15c445189050b1a187c352471d88020b3c14b8505047218fc1d185e90e3a20043e588d510e225b42458577120205c4259471d852e141411c82cf0c7e0e8c2f4803b08021c7424585710e9e1d0c3d286e70c0e085428b87368e3b0a5c28281f305e20e8c11c88571212226446f843f12da15d42c6837911ca231c30986a48c7f141427781bf038213a410a86070c7e1c0e0158bb28dcf36a42d44699878a068c16782970a0a08e41ff86990fca20cc41488350146122c2b8874f0dcd1a66167840908060ffc14b850504721a643fe88fb11ce028c2b88703074607cc2c2886d05e213c445185270b1a21342d28b630f491c0e05183ff037e0704426886d16c61b9e39487a518d51a6601d840908060ffc16782970a0a08e463887290cf600441d1858509e2145c2938b6508ae122c14688cb036e2262008c1af038200442f4c0a30156210a1e2c1a3059e0a5c2828239004e0c2420f81fb183606bc0e084e9042a181c0f483c50bd20a3431fc7cb0fae242458d87cc8bd320cc40d88351636207a1e2c8fb109a239c58d886c851b0ffc01d80110cf631c20f4c099015202ac077818f108d068e282828d0186009c20f81a3104a1b543848401007607a423b830f14fe2abc0a6809909a507a620f87090daa138420180270a0a0bdc47e8903082a11fc394872d130a2d943d5868d0a2e0b9c0af88850452074c2f6858d0a0a169c2d286070ade08540f484f085cf01fc395824912dd068e14689b5083e009c06182e7095a20bc3a988f711ba100401d872304b2101c1e2866714fe213c0a6840f133a068a1e2c9b511ba096425682f7096a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140401786eb0e52261434682250b6e1a1401d847f02ea0aee5b2851705cd089637589850d1a087411286d504d62fcc3c442258dd626143468729043a0ffc038850108ee107c201802f007611fc1ea8b650422145c2c0830709e21dd40e186d70a3e22ea10ec3ff00e2140423b841f018600bc18683450ca6332c55382430b860924148856f043a1584414882d103e206c23f80ab036a011c3bd421d87fe087415c87010dfa1ca40558b62843b0ffc375872d040a1d1404c80050bfe24ba102c47f0902239a038c41f018600bc03887d10f961f04452803b040a1c24135834b0e0a110c4b584a308e21d8c23581cb0b0e25043038615121a1f240a68dc300a629a2102c41f00e21f0401788a50f961f4401d83450e0a11fc09681a30f920b343e281cd180614e425786410f82092412a826106f21d8c3eb84350752149c0a186030aca173427184df06d21cc41cc85e6834716243098a2a825b030c0a6815f0f8612c45aa80690ec62f4c0a081cb04aa140c3e48613128101c601783ff00e216dc41488fb025a1b54135821d088625ac46b8d871b221b2436086150e5e1b6c45a84111732370c27a88a300a62512096c02f0b6e030c1a289050dd62614397868d0d9204b46c388d70a7a01ac49188890346050c42681db80722a620d1c6eb0e5e1b246c388d700d62614346872d0f561d9c3938a9511e204e445181cd0b1a34b41c585a5000e0b5c22a8da100ed04e61d081d51a8904b60a6815f111212c45aa8d8711ad01c61ff841f005e04b41a28071115620b4480803b05721ca44c289930d1a04e40a6818f052e2a64026884104921bf424680a9051a041c0d78333040904e620f8345005e22ac15c872f0d922614346872d0f56030c09c86fb039a16342d381e51a5a181c13081b50dfa0ca43804139827201e40298141111a015446d853d074207545de414189622eba09cc24904aa236c08cc53d00d6031e1d087b280e304b41a283ff005e11fc0d180710ac220cc39584150c3e184c394872d0e5e20d441b87ab0d92149416687db0b1a34b42d281af036a15bc40f82bb092e26ba038c47f07fe00bc01d82970dd61cac393872d130a181c54a87670d1a12ec03b849b00e222c412a88e11a3214f424e813d028222fc37a835f039a161c16b407180761bac4c2868d00ee014c23f872d0ece12ec3938a9507fe1cac14b8249005e184c03885d70a720b345e9856910f2163402a813d0282226c1d48245038e0b5a038c47f07fe1cac309861f0dd62614346803b0e522d9428b82e709be138c03b872d0ece12ec4c982970492150c12a826100e21dfc33f80590272076c0c78119001606d40808847018e21d442283ef10bd076e01d86eb130a1a3403b847f0e5a1d9c25d83ff052e09542a1872904c201c43bf867f00b204e40a0813d0e56184c30f8727152a264c124811903b6002c0da8c970b3a0b5c112831b02020f2218dc2ff05e621da112c8df059a231a063c86110c6238c45b83670676031a0d1c12d07fe00bc0d184e309be08942b08833082a1ca4396872f0f561b24140881702aa205415d89271a5a169c3ed8613059a20da15dc00b036a329440f8835015a0c6a140c06917a61ba441b422589ba138c0a680c3005e057c0b586eb0e5e1b2415d88b11a32224c4138225039609542588069129e0a040f08207036621541b3821a85771bac39687ab00760ffc23f872916ca137427180c3005e054c1e2824904aa098415d806900d621f215dc3df0a7a248c42d887b06ce050c44182bb07da0fdc1d483a10c0e140c2d342bb85fe0bcc43f8881015606d42ba82a905750f7e43e886110c612c44a78367018d0f16375872f0d92261434687290a860f1403c43c98c9a0fdc1b58365108d0f161ff8d8703ce01640d9800b0d0232943ab8520834711fc09683ff034620cc20a872d0ece1eac1e28249047220d42b8861f045a12e42cf88370936161c3208d4c878b0ffc0178561082a1cbc3648729083e100c23f83ff03ce2fcc0d5c17b0a2e2d920d1c47f07fe107c201802f0076057c37587290e5e2d943648517034622c468c81cb04aa07840d7800b19ca13c20d1c03b07fe11fc375872916ca145c39687ab083e100c0178153023205ee1ff81af001613c42b78c9682a721e40348bd30dd2175a096c3ff005e05ec0d1812d08be1584419882d088625ac40e82531b2224fc30a86c90d8220dc39786db1b862e6420880530fb613d44a2412d82f6068c096802f029a054c0a6815d035624044498443094601a421d8555121906ae1ff84150e5e1b2439687ab0e5200ec0178543035609ac60e86c51866361c0f281b300b213ec34085a50eae115467641ab915606ac221844c8347112c0a681ec82f704b426f84e3005e11fc0bd83c9078a00bc09684e309be05ec1e4824908fe13741ff882511fa1a1410882610e5622ec30f86130dae22e41b7833b07be088c056804c82f70ffc061814d034605ec0ba816d02c210ac40a8817096201a40a28b0901ee15d440f8371015a0f7a0bdc14d01862094342821102be05ac4428865096201a40a280ad01ee0f7c1b8836d187605ea1efc2cb05920bb4159428180d212c42ab855f087504b601783df025a07b422f8561106620b44b58281103a333c41b445f87fe00bc14b826b04b222ac4b5889a83db0ffc01788251206) (ReplayFast.packedGroup 6 0x13ac2738015106e052c416896b09461944248869b08922e0c3c6881d08d613340a68249053a14b43ed831103960e1c2c38209056a0cfc100817f01b202dc40b414b814620a420081730c36036c3518abf18561c4c40d8c5d0e1a2072084c09d01c200bc2a18071012e140408488a50b6e1a1441e8473087e0ddc20c803b02de18e427784eb09ce00542eb814b034a22ac4b584a30ca2124434d844917061e3444d846b099a0a74296856906220e1c2c38209039e0ad419f820102fe036405b8878834b05bc23f861b1349052e12482590ace14f444d4109813a0384017854300e2025c28082bb03f60b841cc81090fa2241436a843f06ee25cc4b584a30ca2124431c84ef09d6139c00a88d7099a22d434d84490f1a072c29a8387053a0c44530833f00aa05fc4444109805e150c038809701c202740fd83990a020aec170838b080200ec084844312d6128c32884910c721334085837712e613bc27584e7002a1a6c2dc844917061e342c3829d0a5a0c4410482b5067e0db40bf89190236045c11082c903fa0a9c0a581a503960c541c3822b0dc61b7c5338a6f00fa0b4c02a8880862b230c44b8381040202dc06c41a591c622dc3f0860f039a0e0c4dc414b8fbe22e42f6888503960e4c15580b70d420362085c0a30a02100c3b181cb05ce06bc0d981b50fae1f342938ba8821300ec017854300e2025c070809d03f60e6428082bb05c20e2c05189030e0a10fc1bb84190c7213bc27584e70026005437f81090c0e1914472810b11b6317437e81b30692147c50d410b8c0e00ec20081cb070e14d417383cb036606d438a87170dfa1c044db86e10d6a01f41158cd900aa07f4420888d06da12c45f8821a8213150c04b86390dfe240c28082150ac6170c2dc852d086e14f42c3859511b60a7437d831103960e1c10482b50402036405b888d021206941b682ab0e1e0f2c30788e50e0e177c08d810b022e173c110814b06420b22155c36d0db62a5411582d303fa0a9c1108113059104260a4814507760c9c07b831f0211080635386a1157e1b8454a871304560b4c1e1831504021b34155439988e611bc382438b8a86025c28087ed0ffe1f4c237844312d6128c6708651092218e440984ef09d6139c26682150b8616e442c81cb070e0a742c3859510320c4419f836d022e124c1648857054e183c4dc433f89320134057836f17220882173c66d0d920772170c14d0922240c0b787fe83f700bc2a180970a020aec07281fb0ffa1f4436a80a308e610fc31c80db116a2afc30d8713079624841c3888911ae12c44b441fb805e150c04b8501057600ec072847f159a07ea15dc2e104d6098429e8709117610fc52441fb81ca1fb43e9826b08e610fc4d286390c362162072c17102ea1fb204ec0e1005e150c03880970a02194c0f685e9013a158441487c1103e100421f8377036a2aa4273881d1792072c124829103ba144440d409d805e150c04b81ed0bd2194c6a58501013a1c1448288ab0e0210fc200803b036a2aa433688db0d92072c12a81dc813b00bc2a1809703da17a40fd809d114a16dc41e843f06ee00ec2738bc90492266a04ec02f0a86025c0fd81ed05761ff4072886d039609540da809d18e50aee200803b03da17a4157843f06ee139c5e482490522266c27f89c8855f17a43e987cd050b06d458541fb8ca614040a6817102be1f4c41d8473087e0ddc06484b100d2052427584e70b860f445e440e1805e150c0388097081203840fd8561104a1f94157846f088625ac2518651103a1354129821d829a339a0fdc0e100e200bc0fd82850b6e1a1410e883c850b0a143fe86d502de09ac673428587fe00bc2a18097050a11bc221896b0946194417084d5029a0a5a142c9030ffe08760b7845e83f70384204802f0a8601c404b84b703f61a14157883c83f712dc204850103f61ff415786d483f71bac4c2868d0e520ffc01d847f07aa2d943f6851702e20b9a070c3ff005e150c03880970a02352c0f685e901c21584414882d0fca207c23f84150f521cb411c8c6d106903860178543012e07b42f48d4b01c2241445581fb0e0107b61808b5081c300bc2a1809707fe14043758729130a1a3407085b7107a00ec23f817105750386375872f0d922614346872d0d4e1ca4329850101c21ff4051817101b503861ff803b08fe2d9428b821505ce0a141488171102620fc0e581b30f6101c620f80c3005e01c423b850103da1f443e088a500760874384826b07161c14221896b0ca2338c48f878d03ae14940d3856301c20cfa1c5c7d108fe05d41df89a4843b107c3e884010a0211dc18683450ca6332c55385c30e0a1f34102856f015606d43bd41ed80e2107c201802f07fe08740f68561105220941bc882d12d6338c48f881d03220f4c1298815035e01144d34379905211dc061847f082a1c9c54a82250e56344c30d849b159620da112c477018605340b68161102a205c258806902920514235837501ee161c2ca88230fb6073416982a9103e0c1c05f41ed843a01c4017822503da16dc34288ab08be053467141ed844a08741ff8071083e100c0f689050daa338c48f826b03220f4c41581af006e269a0f6c225043a0ffc03884150e5e1b241bc845f03d90de623b80c3029a338c481826b02ba2234258846b06771654194c76f0df5089610e83ff00e2)) (q (ReplayFast.packedGroup 6 0x3622024c043095a0ffc3a98723080e103439786c90e5a1d9c23f807100be111c6e188bd005e150c25a80750c261ddc084404380e2111c01785430296025c4d084030092229441e83ff0146029c45584a31a963594237865109221a1414984cd12160534433847d10ba12641a383d3035e010a053c02f00e2150c0a5809713420124452883d07fe017c2238dc30bae16dc23f84150e521cb435380a70e560b6c30d8684814f16dc23f8447029a05cc1008684809301c401785430296025c4d0844703d21f4c3e88401014e1c144b58d650ca20924149890b02161f5c02487c6814f01c401785430296025c4d081e90fa210043e980a300be111c6e187c90806140405380f10e12186c06d86a30d5630ac4de87d701ba149c07082ae81e307a40538071005e150c0a5809713421f442008447154607b429382af008e1f5a053c071005e150c0a5809713421f4c051805f088e370c3e48501029a05cc0ad87090f860a6c55181ed019212c44a781450282052411c85270f9a241c07887c506ea24243eb82a90b8e029a0f4c02f0a86052c04b81e903fe24143fe896b1a961244521821c83ff07a401785430296025c2808071088e07fc12582bb19ce092412f82531aca1bf44b388da8577052c0178543012e07a41ff8071088e1ffc4b58d650ca2204c12482931216072c0f2883f0ae620e2125c24b03d200bc2a1814b012e01c422387ed120635941248ce6849707a401785430296025c2808071088e35245eb8aa30ffe14f429388db0dfa092c67341ff83d20ffc01785430296025c038805f088e053424887ff014607fc481815902ca223442084b112d2236c0e5825303ca1b0c61583e70df907fe0a581e9005e150c04b84910ffe028c1ff850100e2017c223829b03da08e4049870111ca00d40da848b0ce231b20f4c02f0a86052c04b850100e2111c15d87fd03fe07a436a8ce71486097c29e891d109907a60a587fd005e150c04b850100e20a6c0f6823910da08140f488e683ff0aec39a868702961ff40178543012e01c402f844700de05340b9815b0daa222402b8aa3019212c45aa894f0292149c46b88f106ea21340e581fe85770ffc0a5807100be111c6e1847f082a1cb4353876705760b84261861b15d22162170c2bb07fe105439786c900e200bc2a1814b012e26842018501088e05cc0b0883b096225a440981cb04a607840d981b5107e210c29380e085770ffc20a872d0ece1a9c394847f00e200bc2a1814b012e2684201850100be111c6e182bb09860b6c3f688b9014631cc3068c2b0d9e1b5c45d852501c10b6e01785430296025c038805f088e2a8c0f682010a2e17a40c98b6501b6011441c42bb87fe1054394847f005e150c0a5809700e2017c223814d04021fb40518167185621941f388ba84030a6c55180930a2e00d45b2414b80e2017c2238dc3005e107c4bc80c1056e052c45288b11742175c1ff8c94829700bc03882b70182107c02f84471b86052c3e487cb0e0a162410042b780be030c010801f12d607ec0eb420180e2111c02f8979083e1c246e187c9005e03043e586150fa2030c010801f038e11fc3dd87ab0f5a1b1c4ff81e50492094c04a8763029a2a844b4414b805e01c4060802100be111c0a582bb056e24140cd80948183017c0618021003e111c23b85010402063406081d70a7a2c0448e8050818311dc17d859513b2030215dc14b07fe01c402f80c30042007c0e3844712f2370c01782b70122025401a814d031a066c0c0884100a2240c48086ff111a123405485270c2a16241c48a330d5e25042ba83330672094c38088eb11b6070c54842b780be030c010801f088e25e46e18249050e075c0fd890312021bfc63a88da83f70084061847112862a1a0a5c3ff00e2017c0618021003e111c4bc8dc3005e052c36a88b50c3607ec47d8477040205340c6818110562224241849d071212f43b387610e5a263420884f5047f13e42fa420180420254577828703ad07ee038844700be25e40a586d51b8622d430d83ff0186008400f81c70b121eec4a087ab0f46290c396898d181e25a420888a3093613d41c185f482970ffc038805f0186008400f844712f2370c017847f082a1cbc3648109029a1cac303823f03ae15ac0a583130c3622fa0a5c8fd0c2622e2084c07100be030c010801f038e111c04a824903c903862c0894c80e30384038802f0a1e1384256882f04d600ec0848acf10a1042603887530e46101c3a68783105e12b401d8401005e143c07084e104d6150c20f88f7021212d40a588f9088625ac2518ce3123e28fc16d814d0ba20a7423e8b89041214820a5c401133e0f52084c4ad083e23dc3a98723080e00ec135834b1a4e34a447c814d0f56110c619844d11e90386038802f0a86143c256882f080200ec070809710a2352c0f680a311f221bc0b8828481c31d4c3918407095a00ec200802f0a1e150c20f834511ee23e423f840d0e522d9428b80e1096a140432981ed042a21bc14880ab16c6213a070c4ad08021d4c3918407081a2614346872d0ece1c9c54a803b08fe1ca45b2874d0f06027415b8a990a41027606180cf0ea61a740a6815f111e02e42588b5500d205040a488dd17a612ac1ba81c9117a162c16b4071805e150c038809701c202740848561104a1f043f28473087e0ddc20c863909de) (q (ReplayFast.packedGroup 6 0xb1601787d50fa21f2c3e081538c5211fc01d826f134904b6061802f029a04b428685b7114a22c43428629080211fc4ef839b01320bfc5198575113904b609682bb02a61f2a15dc02108ea24420a9c0210186017c00f81c7029a00bc3ea87090c52054c3e181550f8e26c44f687cd0fae098c57c4153924605040eb412d829a030c15d81530c5204b423a802913be0e6c20c8099086210d45ca801f038e161c2d387ab0d8e07941378829104a100423f82ff1b5e28ca0a9c14d018620cc47e87cb02be11d4449806902a504b6384812d0f810aee0a680c3005e17ac3ea87dd08ea00a40af8419112210d40a9cbd3127501ce017840907fe14540398153057614342db88b108fe18a439542bb87fe00bc14d841503321cb42f586d511fa1d9c1d94153881200bc28a814d0536054c34242ab805e14345b2874f0a2e14742b7857510ce13c40e1889c82a700bc2048515029a0a6c45885b700420ffc20a872d0f56054c0aa885d136227b444e8867015606dc02389c685370084061805f003e071c1ff84150e5e1b240538035000e0c744fd40a78e52102420183ff1af606bc005828111f611fc0538b64850306d400581b3035e102420183ff194a0a04426886d11ce14a46c1428187fe11fc0d542438a2e05ea039c409005e12dc22780730fba15844148825106618a4638847f0e5a26143b387ab0f2212e41408cad0936205c40e849d00d620dc0edc53f087501ce204802f096e113c03980778dd62614346872d0ece00bc03b805303b614342db83b31161076e37589850d1a1cb43b3802f03b6090c137827b1152227c23f84bb0986126c309843b0a7e22ba121c6eb130a1e4439483ff005e0a5c5b3889f0cf223ec0028a1d0f0e32942914077805e01f403b803b113e09bc2db40738dd626143c8872f081200bc25b844f080614541ff815f0486014c039829b0bd61b5447e8ba304222ac450e851d038622ea14dc02f051a2f4c4498a3d11210a36017824b0962248c143c5410875092e01788970ee22242121c6eb130a1a3401782430bd61b54342803b1b39090e0af86eb0e5e1b2439687ab0496090a13dc02f04de09543f1424b805e361c362826f0fc6248c448424382a622c211cc1c1060607ca116c1cd13dd0876660802c842b0ffc684421396c61ca2100c0a3165d040e41f8103102507fe4c689cc83d31bf401a8c5080bb0174143809483bf339c41c41dd82d205bc41c41bb8e0a339c3ff41a584d60f320d1cae90fc9052e0ba81730fc9042e2408cde8213039c07683070165040e0e581b303c101061808b5a805f00bc401810b0082111c01788090206201c4b58cd31aca194424887f90fde092414c890b029a1fd43f88965187d040e01781030d22042c02089a10f6e0fec20185010296038c14c81df0fde330440787fb0aee0294084414b805e040c3488041088e017c6e188110c36042c4d087b70182354c3f74103821601044d0802f0f6e0fec2238d49188607b414d88070fde1fec51f847f18e235b44074041805e200c085802f0fb2040c348814b100e110c4b584a308de194424887f9099a053412c847d034607bc6e484030f6e1fdc0ef83fb0082203c28f8b88834700bc404810b0fb2052c403846f088618e4408896b0ff214d40818691070e096432884a3099a124432f86bd0a021fd40e581a3034a1edc670897309de13ac27380151b1e16e45c3878d0b0e0a74244831104120cfc15a82ab03761b040ee41a587f60f5a0d1c10b005e20240a58807092205344b587f9094611e44cb414b805e040c348810b08fe05d40a587f503de100c3db81df07f6337c407414b805e052c3f781030d2205d423f810b04d6068c3db843f08e618e4408861b034a362402089bd0fee1c6462e83cb070e1fe20d1c02f1012040c348814b0fde09ac0ba810b0a020fec6a98b6707ae186c31380410ff2204440787f704f6149429d414b805e040c348847f0216030c20f84770f6e0fec0ba8d130e56126c30d846b0b222042081c10b005e20241678d4b03da1fd440387fb08fe052c3f7817118e61a9c35586c70e5a26f4638895f0f6e126c21f837712d2139c3fc8bc90396040c14887f6829700bc404810b059e1fd420f8213061a1edc244824318e207341248872821700bc401802f0a860b7c08580210186017c00f81c71012038c15b8807088e370c4bc806f08fe198c406869110221a0c31685890346169c0a681610f56025402b86e104920a1c1cb87f8821700bc401802f0a860b7c20f88090fb21edc40683fb02161a440a587f505ee201c23f862d02ea27020a5c02f10120fec2118807082a25ac3978dc50ff1042e017841f0f6e0d14403810b068a00bc2b785750ae21fec40782ff06ca193429285e70bbe125c0c780ad07e20b141588934821700bc40483fb082a1cb43d5822d10220b34244858d0b490426245862702e62c9a078c401052d037614681af08021054394803b00e2029e5fb874e80e31004024cb030829010e2b78b5a805f00bc0388043014e23dc024850e814f150c20f89a1012d0126024804300e2111c0178543095a23e415b809710a2352c6b2865109221384149890b029a213c4188047153501261ff804300e2111c01784ad0ea611fc3918407081a1ca43968767009214040608851014630ac42782930a4e2f2410a84e10c0e) (ReplayFast.packedGroup 6 0x9745b9438987fe0e2446b43c98c520c7c1e487d10f9a100423f85751b810f2631483ff077e20a4444825d078b290458643bf87fe0e2623f872a863f235c3b188cf0aea320a086c24f0c5226d4013814d07121b543ef840108fe14c4086882500be0eec45d81bf05162f9c4fd809510ca00d42188155110a02f43af80f9063e0c9c10d851715790eee0238396821b093c4da83890fbe14c436a847f0802053431480c302be05ac01d825d110a21941cb873b19ee153c25880690ebe22ec28b86d70f2e03dc0df83730e5e081c37582210e1204344ef4389829a26d401380c3061203bc4f58c25013211841c4805f052a245c4fd8035071e2f9c4d883910fa21d8c20083ba87230ffc1c883bb109a094451e43bb8c5211fc1cb88870aea28ca1cbc51d04a21cea1c8c8d710c6233c23f851d0aea305a1c7c30900a202cc0df8c1b06c226cc26f84dd15720b0a1c4c4b7005e113c1c3838907171f040af87c2871318a41ff83891052205c23f8155102a26c440f857519450e260af86eb10fa2614298825d19dd0e1e0348bd3050d093e4da8027018600bc2f5889f0fc60c24200847f070e093c02f829503322c7c4f0891713f610c404c88ad07122a4c2c6889111a20e4469b83f70c0e18dc26188af0ec212740ff424f870e00bc44f8401061226d43f18027096e1f741c5818f092e013441080a91526234452d884b049e0a5c3ea8c7f0b260f841f584eb09ce179a1c5c02f0fba0c244da87e3113e009c06189eb184a11843ea844f13aa014c02a843b11222f4c2a04387805e227c23f84010612009c061814d01de27ac04c8461070e1f7402f829513f60e244488155104226c408e886b07ee15d43038a3287131d7c4a7810d01f10e1e01780c3029a30943ea815f02d61bac44888210e522d043a7857510d508ee0aa8838813f088c433407380e6025c04f850f04760d2625684b50692214211dc14d09c212d4428862902e2056c417888f00be0324258814116aa018c25588dd117a072412b8c56813f01cc04b809f047622c441e85b7069311fc3148c788477027c0398097047623ec3fe8629068f028c528423b80e6025c04f840108fe0d1c02f823b100223f405183490f960094220891108ca1184231801f0876071c296898b0c0e185c31188bf11aa018c29f889311c2075c12b83a50c021724477838f070e064c413804501e6040435986b10d6e1b8455f89bd045e3684069438780be009422080a312a2023c14780350f4e21521a4c0a308fe100401784090e5631c428a84030c461ca439688d518561d3c35388550ade31cc294894d10e108ee02f847f08020ecc31487670eca295455f89fd195a2ba450987ed1026210c141872b0fa600942208911012a02442328461032600d400f843b00a219cc11d81c306c2145c10d434785ba2004419832d81460c7601d82e184de266a16ec3b30ece1d9455f8ae917a21f9204fc073029a027c16e88a50d0a20f40b8815b0ac20b8443c4315829a1b543e887fd02e2056c414888905c3017c01280c909620c4a16ec09f029a01cc04b82dd00be0b8440088fd0f96056c012891111261194230831382822d544ee42e18c52017c0a682e106261c22170c62900be05341708313804a1104488809508ca092417dc01f038e319a170c629029a1f4c0ad8cfd0f8607543b142dd82a60b7416fc0e510490b76314814d025a1f940ad8cfd102e20740eac0c91aad04b6314815f02e220ec2588cfd0139027e0a68073096e102423d809f0d0a20f40b8815b0ac221e402f80c900c624ea04fc073012e0ffc20a87290e5a26143d58791013e19e447d87fd0f0e18a40518ca5147a2bec6a8409f80e6025c096802f081214541ff84b708fe075440088fd02b6027c44980c900c5075631483ff082a1cbc36489850f221cb43d587290b4e3544493842d050104b60a9812d105205c43fe4153900205c4419412d88fe0ffc20a89850f221cb43b386a7029a18a425c8cad0936027441287e5103a028c0ad80d700d609cc40b80b5177e20da04ec14d02be03940b8883b17d6204a039c0730a1e027409688f7057600bc25484ad096a054c417412d805e12a425684b50dd6261c1d9409d8186053404e88f708ea00a415d839b083210c421a8b95003e0b740eb859916f2029e6d8882e813b143c01784090a2a027401080c300be007c0e384ad09c21bac0538035008e268c427409d89c212d441786eb0df20272039c02f00e604b40ea850d0b6e2294458862908fe11d40148d3908321d9421889fd172a0b3e2c385a683ab01cc096802f03aa0aec3ea87d10f9618a423f8d390ece1d9452a89fd195a1d8c6078a050f890756039812d018600bc16284750052106421a801f038e075445488fb106600ec1378c02859b0acc196822083ab01cc09682c50052030c23a8419086a007c0e3802f03aa227c166882883ab00a423a841908622e542c380c3086a007c017840108fe0b3c16f85eb031e075216fc62905b728a41d941d588fe100401787dd104200ec0548a9311a2075430988af0b2e075c4568af7036606d442583ef10d507560178a9311a22694593827b04c215d40ea884b10d60fbc2cc42cf8052030c23a8419086a007c0e38431172a161c01789df0736026462c8575059e17ac4128ba31b490b3e01782ff103e21ac166c26f1b69)))) (q (q (ReplayFast.packedGroup 6 0x128c0a681d312961f0c0a887c6873f01cc201802f0a2a05341ff839f079a158441487e5105a31c405187290e5a30ac6c287ab10362074650892904ee20d441b864f06d20ea41f943cd87fe0f3439a85b70ffa1a1c13781571b0a016436243cd87fe10544c287910e5a1eac65083a501ba11542468429014e181c1e6854b049209bc134825d115622cc42e889b10ce14a42fb43cd89e616921e4c85906be204a1d2c03b0146115c05485e90ffe215c03888390c9e145c697439f87fe01cc201802f0a2a05341cf8829105a128c23884150e5a26143d58ca1106a193c4a58b0f102a11f4121c04501520e5412189c6873f0ffc0398403005e14540a68415130a1a341cf803b072e0bcc3038053086a367448688aa873f0ffc20a872f0d921cb43d580c3029a16dc482826f198a11c443681d3178222240a8882a85e70ffc20a872d0f560e5c303839f05e60c6c06e847d08aa0eec2d2858d0df50c6e22e80ab0b4a163418d439f872e184430383ff082a1cb43d58ca1130a1e44017839f01ba11f421483a50a9614b41dd844f14021bfa1ddc471161d0e96124826f04d20fdc459836910cd0e7e1ff84150e5a1eac650803b0186026422b80ab01d201c4238851d11ca1c0437e81c3195d0e5e1ff84150e5a1eac0538a0301b9029e20a872d0f5611542148c9c80e7100c0178515029a229c03a889f0fba1f5425180c308e2074c44881511042252c5e088d110d6122c05580dc808701cc02184b509c2029c3a98723005e12a4256840708fe34e43b387650e5a2afc20988f700560e5c417805f057611044958851163e12ac051818701aa02dc4474397880200bc254803b0ce61474427803115d22142053c7530e4600bc2548629029a19e4203840108fe029c02f8023052a24ac0468b1f006a110447b84130e521cb45b28a0d0f56147447a8a11109e21bc4f682fd0b0628641c780ae814f053425b802f105e029c0b880c909622d540e98851070e11d4227435183a225f204ec02f10a6056c4484089805e214c0b887dc808701cc25b804311f623f423f8089013a200405183971066017c0118295125623241cf87cb0a1611045598b1f12ae02440f98193030e13ac273803507d20bf41ee8497104e224c43885e7016e23541a88a0a873f028c01788a911f611fc20084150e561cb430b86a7117e034c05a80b700c6224a1cbc0a3005e22a423f84010076287c42a81bf02a61f2c285802b01fe238412e899a82a700ec23f8401082a03c439587290a8a2d9204ec089005e22a447d847f080207640618027136a32dc470815300be0a540cc8917013a27820a9c02f115223ec23f8401106600ec12e8153031e060c0268893035a1a2c5b28a0d0a3a235452d885482a7076465b80c308023094086c2970f95022625b814d011220040a9815b00be008c58f8893088211ec0e94089829a00bc45488fb08fe10040ec80c3004e26d465b80ef13d6238461284610112017c14a8917013b27ec1c7811d17ce2d7442a86070775022625b802f1066113c0af83871125010e0398089021a18a4021809d0daa0e7c3f6409d8c52027402f802312560e940c383cd032602bc25b8497030e017c011892b052a18a41d9876513fa0e5c28584410836024455984eb09ce01440f981bd07d20f742f386e6872f10041e4847f08020e5a1d2c09d00be008c4958629096e2c7c220847b03a60e941e6c7fd114622240518a78874b008c02f8b1f088224ac3148401074a0f260518c8d0f8a29e43e143a588fe1004011805f163e11041cbc9c10fa502763148347013a00ac1cb4347868e1ff21cbc62908fe0ecc3b3876513fa0e5c1cfc47f18f10e5e20087e5007619cc28e883f0512362c5028818813b11fc20086290e560d1c3e94043821a18a40398089029a010c36a87ed05be100423f816702b6017c0118865110a2f9c06488bb12e2011c1cb87de8087053425b804300be008c14a8b1f13f624ac2198441006a11ec0e9809d1112056c3fe409d80460534314840108fe02740b3815b10b622045f3858d10f6169c65e87aa813b11fc011814d052a20ec0aa883917ce20fc1cb881303a225ea021c14d0c520e4406484b100d205045df894f0a060acc04e88290fca100423f80a3145e207c62c82fd0382010a04ec62902e2027442c825d1a3d0e461c887e502b6205a1c8c15f02e220ea0e9c0c900d22712086c073011200bc2f5810d005e214c051889f08fe100454988d1165a1f5463c86070c2622bc1c4886b05fa07041b28583049e0b2c48a8b4d015e045c0e98ac305650e262ba84b2849f0bf40e0858307e22d341d2839f056504360178853096e05340b8815b0fba224402f8023163e0324031844108f624ea044c9b5049e18a408680890daa1f7c200847f076614c43b38a550a9e097441282bb13821c2218fc2c319521792044c629136a009c06183090112017c14a82bb0332278448b89fb013200d41c7804b13620c7c1c887d10fae100423f839681130f240c78629136a0e241e688d7105220ac298825d15e602221e6c3090c52009c23f83b30ece29541e685310a9e092412e8c7f0f810f36200881d0ec600ec0188c270ce50f2601789b5018627ac23084b70612009c612844f070e03bc04c8629079226c41c487d10f821d8c1d9825d0a622bca1c4c62907fe0e241df88291056) (ReplayFast.packedGroup 6 0x6640ce818f105a229c48288ab092e0134420803b080209bc24680a91a0e287c5c489c911ca1bf428b81af036a1cc438083eb03d501ce0178073073e03dc0bb85150806051c2db87d1105209bc678414788e20e7c2518401028e22943e0826f0076341c484864f12960eec3e3847d01522e244e48517035e06d427885830f99051e238839f0946051c638872d130a1eac65088350c9e252c1dd881508fa090a0a3c2f300a6275207bc0730946030c238846b0b0e0e7c017889f02661f74200851508061f5420a872d0f5603dc06e84550b4903de04c831b01d101ce01788a7120a22ac0bb84010a2a100c38281ab105a00ec6634071808600bc0a68073120617ac36a84a30802051c4b68709047e1fb420a89850f2201c4412805f0046111404a843b04920a2c296854b0a3a22ea038c02f0bd6100420a872d0f56328436b89850f221ca405184a3029a00ec0ab8163110a2194064806919aa052407b8493049e181c31a80a7145e173c038874f0d9e145c2b782f8849f032401785eb125222e41db8b790bda1f7c2c6853104ba16942a585750a2e34bc367423f805e17ac20084a30186009c4da847108d6039c07687df0b0e026418185310d9e15d462c847d085208fc1dd4147808601cc48184a3005e17ac0a68685028e26ac21e846d12e6209426a8013002a09bc303843b08d617e468f88b8828f01cc34286d5080200bc2f580431206128c0a6851508061c2420a872d0d4e1eac65086d7023a1fb40518d8501ae24a43ef80b5117201ac5bc86350a7e33e444280b70bd90476481811d094600bc2f58471099e0eec2228607072e209208ec02f0bd6100420a872d0f56328436b898508fa124c121886480e705340218073028e04744b681290ffe093c416805f08823402127c14d02ae223406484b100d22d545df88db0dfe09745d24129818611d44f5411d828e0534077811d00be2a0c01189050ffe1c1423d892b0802028c0e986fb082a223405b8980823b05340a380ef023a128c09484210fa220a43fe875907fe055c24f841511121c9c06482d100d205045aa8149131a140c45a88d706ea18444e641298946053420081290f821f4c01d815702c61f0c3e380c916aa04943b1890904ba341a094c14d18e21cb44c287ab0f223284178831302520494026881514b601141ca851d10350496327836b0926049427684e90bcd04a663889850f221cb43d58ca1029a0bc4189867b0802128c01d815702c6004409481d31296216a094c3cd08ca1314494812510b60b4442241258c9e0dac09482fd016204944e9804f051214a41f985f70bc6086c19582068253193c1b583f707e20a2402789d3025202c42c182c3049e178419185ce879b193c251802f14e2135442d846505a201a45aa82868627128c0a6883502ae225406482d116aa231c60588e285e31e443f288570076193c0f4836b06260fdc17882fd103232cc4214313849209f41448813191220fa0f4c04d1072296c6a78394823b05343ff847b105a074c0ab888c81df030c0d48027136a0c2407789eb120a236c230853103d2017c14a8917011a0e3c025811d13621bf45ae87010a3a08fe30387b883d31c1446d802f105a113c01d825d070e31c4446898500aa342a0a3c14d005e229c44f8a83094606a44b684010fba214c3ea815702c6105444888210e5a0324168806902822d540e981470f5622bc2a085030b9e10ec26484c50b4e1694304856f16a62342039c14d008601cc0998177047e017c4d580250882241445587ff012a023c20080a304920a3c0f4423f829a04cc0bb823f094610f423681d309aa133c327847d079a0c4c41487fd02ae22221e6c561107a055c43c43138802091c05183dd106a055c44a424788021f9442b803b04de341a11fc14d105a22ac3ff8157111a0324258806916aa2efc46d86ff0c2233f20bbc0c3057611d401489df121e25cc04c80ad105a24144558701080200ec1234133805e229c03a8131805225ca039c04300e6017c18981310fa21c1420084a3088a0e7c21d87d3014604cc484848b07b904ce251814d005e193c53884d50f8e11940a783df0f8504c602180730626017c0378403005e14540a683ff079a0f4c39a89050ffa1aec2518445014610ec29683e111ce187452283dd0f561eb43d1847d091e1cb4354898d180e05dc20880d7116a04c4099823e87c3128c0a6802f0c9e29c426a882b08ca053c44483df85a22d542a043dd8ae2187451943d38626017c017851507a6128c222843b07fe0f7423e80a70c0e135a1eecc710e5a1eac650872909460ffc1ee88b3107a29c4051885d008a0aaa1eecc710e5a1eac650898509460ffc1ee8a710486361449488610a7e2112121c3ff04850f761ff8d851252238c29f88c687a70ffc45587ff08f6028c20a81d31b0a1cb444688db0d4e1eac06b8ca1125202dc47286ff0df612bc31b8d8c879b0e7c0d58904873f017c0618021003e07ec53681d68357017c0618021003e071c1ff88ab18e21ca439687ab194223940d58457091a30ac42089ed0df906ae39786c90e520ffc1cf81e1000e06aa1cfc2630dfa14a40bd8d7a8627017c01788a700ea128c49984450042190c21d8a6d0a8101ce0a68073073e22943e887050f8209bc200803b0946341c48483cd08ca11c43e9803302ae1f0c0348312879b)) (q (ReplayFast.packedGroup 6 0x100423f82bb0e5622920bbc62b04da29ec0bb811d0ffa0aec3e8411d8c5604720bbc62b1052047663083b2810b18ac0a68161010a20f43f2883b19fa09b402f80c91026347c5bc8858810b05840b6814d0c5602142db856110ba100423f805f00420aec66488a510ce2d2c02584f909e602341248b46810b030c1368c11023a017c0108085003d047613687c1102e00a408681c7045101de00880430c5609c403b890511561ffc0618c9919fa1c1446d8029010202160e3810c80ef01bc021801102ea01dc3fe82dd107901de0618043002205d4138806f00ee021423a8029083210d400f81c7021a16dc01d834a821b18ac6334085858a229203bc01102ea01bc0178409089e01da021c011077a00bc45380750a1a227c5d1840108fe19943ee82bb0a2a1f544e0814d053500460218011096a138404288f90352214405184db0d7e1d4c391802f095207642568a830802101c4b6882f11ee00ec4c481770e521cb447a86690d4e04345708d1704d206e2086ca83105e06a4428814d02c6049441840f7847a14a40e1821a81df128c06483de810b004402188f909c2143c042882f033e111401784a9096a1d4c39184ad00be0e7c20084071356214428a88f70806028c20987290e5a30ac3d5884f148a0a3c0d888f513a220c42948035091a05ec3344085802212d402188f90e9a138404288510cea028c01784a904de100401d899b02ee2f1c0b188f5036606d4418864f109e21bc249852903d502160178011095209bc02188f909c211c4098819d11ee1bac4c28791005e004425484b50ea61c8c02188f909c212b425181d300760d64203888f15c223d40a8894b10610046021801111fa240447d8401010a06a44b688010f96028c20a872d130a1a9c3c880db005e22a4541883303522004251814d02ae058c449882701920b445aa8125117e238446a860b1719021647d8401010a03bc41989ab073e1f2c646880081df021401788a9116223ec20084a3007609bc03f868b0d1a1a4c4ca8799014210f44b9813100260054400843b0146254c29689c9185623242a781b510aa2e6c3038871179a1502050c8fb116200bc454826f08020432042c8b111f61004017814d010a20cc02f89ab088a0e7c28a84030f96200420a80a30e5226146158855051e06c44e88827006a12341ca89c70e9e145c6064085829a23ec20084a3010a20040ab889301922d540e988e108da0f5c3e5408591f600ec01788a9029a100425180c308e2074c4498151104e2f044a5887111aa02ac0da848b19e901ce011835080e31bec3d0888c8023010c038801112061b54039896d0e1202140de87ec810b25b438489b5047e1f7c0c2819b110a25d44124073808601c400886d5005e17ac481868500e61fb40518ae90d4e1cb4638870913560c744124073808601c4008802f0daa240c098851508061c2408e86eb03222614432848d04850046039808501de02844b680110ffa323c3e84011950625b420080f7032e02bc0d587e50f8220540518c71091a01140bb87290cf61d3c1c48835002215bc40f82fd16f906ae0268401007606ac0518177037a0a2448441ab807610043e98839082a02a40bb898503d2215a07bca8312da03dc051824703561f02123c0f701461004541896d007605dc1238909024a0134144c7c714b61234127ca1f0fad091e07b81bd81462c744c440f788022a0c4b687d3082a1cb44c287ab19420bc2050c073010a24143ff8401014603dc02f8023052a362c37d858d048e2c7c0488193030e21040578051111a123405b8c59014215bc0de8700848f028c220870503572c7463840f780e602143ff8905080203bc416803b01ee068e051850b00562c2c599899b035e1bf412e80ff11b505de245817681ef1ffc0518b1d057103be042802f114e227c429896d0802028c06ecb2d0fa902160d489b511b602140c78183111a06644828841091a100401788a7105a00ec12e8d0711ca013452d80550dfa01f428e8b04810b00bc0d488a7025203ba039c073012e021420080f70356065c0cf804d015e037421e846d034615843f28815014612340228b0b18aa0f741c481af036615bc41a881f103628641f28730834700ec0cf8197009a128c200824701460b8442e848d0712287c0d1889d10ce193c2c181c30a521cc42668277067d091e01d80af080220f40a3883904de1234054807f1392287c34581af036a20fc3a788430e6215bc1f28a18810b16dc48287fd0946028c06d86a70d560214363872d0f5e291449488e7116a193c1238829135610543e842479b0e254c46b8d8d114506ae0398097080203dc25181ab00be26ac222843b08060f4c45287d30146036c35186ab170230ac3d787cd0fae291449481c3051e06c448487c9015e193c29485830a7e2e720d5c073012e03dc251840101ba10f423684cf09aa11f432781470146068c1ee88348347028c200803b05c222cc0bbc5710a32305a0a3c24710790376039809701ee00bc28a840301ba22943e0832d0fa504ee01d8acc81bb31c439686a70f5632840d1840100760e9414b8cc701ba0924134825d11661234433889b0c9e14a42fb885c81ef100445587ff01462ba435186ab170230ac3d787010dfa24a452281c306c21bfc47286370b0614a42f385df092e1724692811f02761cc2039c02f00e6) (q (ReplayFast.packedGroup 6 0x1cbc6384061802200bc4548271034a21c405f82ed03ca07344644057808623ec200802f11520044317847f1992215402b81bf00c220046a981731b121f2c4de850b00561c6407f88e104b60e14419805f12562ddc464406180ae010c00888fb080200bc454862f08fe332442a8027136a2384030883300be068c3cb89ff09862cdc0a68be7104d018601780431152015c4da88e10022096c01380c311f618bc23f817501e21f2c23a8419086a2f6c464837f098626f438c83ca80af00bc02188a911f611fc008862f00ae200405181731b75015e0218057106622c401788a911f611fc008862f08020aec28a87cb053605343954057805e010c4548011116209b447d847f0c5e00ec0ba89a480870044017804300c201ec251896d03d218ac0d5873510521f443438023088a017c21d892b0a5a029c45187fd0b1a246c05183350f5605340ac86e1012a015c124827f128a235a0d5c1e90c5625b4251802f047a1f04011844500be24ac21d87c5014e16340bd891b01461eac3d68a550d52068c06b81ab0ec508f631584a318e21cb44c286a70f561e440d1823d047e008c222805f125610ec296854f049202540a682431032028c19a42438b1a246a11fc62b103a1f9403580a3066a035c494814d02b202d441b8b79102d08f6251802f136a2074222805f014e10ea0f4c96d094600bc44f87dd0faa1004222805f0876029c42980a3037a1114011802f029a05640b280951122208413f80c902920dec2d940a78946030c4da8471126631a42a0407b80c2010c00880a7120a20a4011805f1256228c2c687bb0f5a1aa403d87d105761ff40edc0a302ef05cc06d407b87fe01ea053c061008600440bb80a703b608f405381db0c5608fc285802b03d220b402f8441122224ac232846119221bec00f843b0b1a071c2968ae683d318ac200847f199236543f2883f03d2017c0df828b0a6224ac0fa854f1032071c3c8858d19221d5211fc7051b2a1f4a11ec0110c56009c0cd85310a9e1e5c3c889ff13fa08f401380c3002218ac2858475059e350211ec62b08021c143e0847f07662cdc02f8cc9029a1f1c5f387d683b7099c12d819b03d2365441686fd11b6076c38241e98fca1f4c409883f03b7142c637419b936a1d8c15d881c814f18ac20080a718e2332439689850d4e1d9c3c8819b0347096c545419b8802066c0d180a3165a35a406b8d2b11b606ae05a897083471f943ff883f0046017c3958b37029a2f9c41c419b804e26d446d881d10c61cac59b805f029a2f9c430417788020ef401788a70fba2e8c011805f125622b42c6807b0faa0aec42980a302e6294203dcb6d0f7501d65ee892b029a014c03d4061808601844b68011005e01d444f87d10c5609c41ff867d082a1ff44c289b50f222a2c46b407592da004401d80750c5609c403b8177159e1f4a0bbc03b12da128c0618027136a11c423587630b0e14c42a787970f221cbc53389fd00fe0534076830308b2168203bc271192501d6200896d002200bc3ea8415130a1a3403a8d0910a501d6017803b0802128c00880c3004e26d4238846b0fc6096403f8bfb00f205340ae882100a6039c5ee8891013216640a4837b0bf60eea030c04300220184315827100ea01dc33a89050fa21c7c0ba8405068e00ac28580c3136a11d46a088d70832161c2988147886a2cac573407784e2100401d834b0e0a01dc3ff816f034501de285862b0186009c4da84750832236c6a084350a62161c00f81c719222b9a03ac01100860184138862b07fe19f420a8a410e5a26143b387ab0f22153c27985310b3e115403a890502ea34e203ac0110ee60c5c4da87fe80c30ef401788a7113e2e8c0ba840108fe00ec4d2872b04ca09643ea884b0fc6142c01581bf01fd010e008802f0086128c03a807700c216dc2b0844500be26ac21d8515114a100c2968445080218ac0538c71182a33243948985085a219c3c882ab0a9e02a4124842710b9018603a801104da01dc3158043028e01842518cfd1a3e01944d5843d12e6207441b801303b5019625187c10ec61f2429f806480c309b431584a319ce364464c814d02b220a446b888900be03245bc80610a06366c4514147802201dc03a862b0086051c0bd8cfd02ed05ee3e989ab0fc905de25180c308e204c423587c10ec607ec49986f700c9051e03a801104da01dc31580430946364464c87fd1052235c061847103f624cc03281338dee11aa03bc0770b6e00ec03a801104e204cc567883c826701dc2db8075002218ac021802f026214544528403072d01de008807504e218ac03b80a302de036c51286ab09f62a2203bc01100ea09c43158043094601dc3fe80c308e204c423587d10b0e250427e838c80ef0044138862b007633f464c80771a4601fa03bc06f094600440a6815d00ee051c3e981dd092610f450440778946030c238813108d61d8c3e1806b187a2de42cc40758086128c25b8011005e01d4286889f0266030c23887d508d601dc3ee8085888a017c0fd89330dee10ea03bc4a3018611c42358587080200bc1358415052e1cb40a681690f56208461985a711a2181c24983ba80870044021862b00ee0214455826d021a13dc27d8792810b028c0b9862b14a101de021801100ee021448288ab0ffe20b415d8c990e090216008862b010a05dc2db883d0ac2) (ReplayFast.packedGroup 6 0x3340a681410139029e01788a708fe01bc01d80f510a602240538607134903d601d802f114e11fc0088477061a36cc45780f501e201fc3ea86930a0e0e6c4de8aa703062344448849d0c1a12fa07ac011061a01bc01788a7029a057c1cd88910143113c03bc4b112460e1a031c249005e227c200801100c6214c05180770c0e029c3ee89a100be1f5463887290e5a30ac353884b01b60d3406b814d013a208405a84b10282253c5aa80a0814f028c2008011005e00ec0b880a70faa141c2398ccb050a21aa053c171037901de01788530146092423f8401002201dc3ee89a100be1f54638872b0e5205340b3809d1856208406484b10282253c5aa884b01430d9c02588ad040e2c8c0d7821880ef05c44c54063849200bc44f8011188611dc18687dd1b6609ec13088af1246212c448815f093a018c303860d11a22a9c294836909c60fdc111818f0099018e017801118861f7401d830d08ee030c23f8401097e1cac3b387d50ce6141c014839b0a2e107465a818f09de00c60268ad0802300444048011101a0044031803080af09b402b84f70219018e03a802f1006018c3fa80a1100e128c4b687b707f601dc3ec844500be008c21d892b014e12243f7858d0486324c3d587a304921cb454a8ad508161fcc27e8381167901de03a896d00ee1eda050c0750c5602843ec8d7d0fde26d415d87f90f6e096c1fd8a38814301d41be824080c7198c3ad880300ea32643db8063100e128c4b9843d002610ec296805680c709b4315847f023a318468f8c7d097100c6008807510061a4403180a10f6e25b4015880708fe18a401887ef01ea0ecc69a814d0fb20a5402f895081eb01d43b3876514aa27f42d384f30b1a153c24482491b1500c63db802b00ea04a415d8593006205343ec83f901e902860318011100601d41fd80a103522a0c3f787d9082a1cb43d58ca1101e039c3f8804d091a058c52d80f5943e1fda073c19702490286008807510060fec2048063100e11fc31480a10fde11ec4e0814d02b6074c3f940a180ea201c314880307f6030c1848027136a1fe429880a10fb20a5402f819913c230546c5808d0a3a0e3c4f687f681431fe403a862908fe1024017806f04ba113c2a7879713fe0ecc25c815f09360e1c3f940638022000c39280750fea02843db840500c6201c251843d08da25cc4d58013002a1f6421d846b04de161c5d28537102214fc3fc4063900601d431480e70fde03d43ec805f0882009420c846508c2007c21d81c70a5a1de42c4881100c614fc3f987f902b6294c65640f58c5211fc0968c7881cf01d431480c3057611d401480430fb210642c38435003e071c60987f912461fcc0af82da814300443fa880300ea00bc20483fb0806145405084a301ea1f64137841501ce1cbc30386110d9220443b784890b2e0d7c1eb87f881eb128c3fa8075088a017c21d8d85082a1fe4396853f0f5624a440840e787f609bc20a89850e5e1e443648ab10a9e06bc5a440a1802201d440183fb0cc61d6c403847f0c5202843f78c630c0a09cc25c815b0941028600880750c520fec51c80750c5211fc1fd826f04c6095c3ec87f70ff200844f689230fe21fcc0aa89c080eb00bc405404388ea00a45ca84310831004602184db0d7e1d4c3918011096a0214315802f095a100420380a103b201d447c84a312da23dc20987290e5a26143d5879101ce20bc222805f087614b40538a1117da151c42881b9085a028c33440e7810a25b447b867d10a2030c238846b0b0e246a03ac7530e46101c25680850c5611fc07388f70a1600ac03a882f00be0aec220892b10a22acc25581731b122a3c4de88dd0e320dfc4ad40758ea61c8c20380e711ee00ac04283bd00de00ec1388241057a1d9c42889b7136a11d403a88dd01ea12aa073c08508fe18ac209872d0ece1eac1208b371b12082c417883110a221bc0118c768143010c25680850022143c05088f901ce23dc09889ab10a220bc051816f0639039e02180850022143c13684b50ea61c8c20384ad080218ac01784091a522fcc2018515076a1eac68381af036616a447a884f0ade168a050c0430a1e12b404284b50022199441780a111ee0aec4288173069102860218085095a12d4008850f04da1d4c3918407080200bc204841317e614541da82810e51021601784a880c30a2c3eb405784da18ac569862b158e0432021c011005e010c45488fb00ae2404251806110020214419844500be26ac21d87cb0a5a31c439689850d4e1e445f68855014222c4145842715b6209a050c02f008622a402b8901010a20cc4d587cb11f631c439786c9130a1e4422284a300be10ec296801104da368c49f861911c214fc45f4085808601844008057120223ec01788a9002209c401d816f01e201fc3e5868d0d2625b44b989950f3222c400a876f156a232430c8b9b117d018602180571202128c061847108d60184042883280c300bc02188a900ae240409887cb11f6030c251801104e200ec03089b511c214c4050807f0d122f9436d86070c32189445f88d5173223244a2805300aa224c0c28cd502920eec1d8849301f1028601384a3018611c42358011029a05a40ae8bdd01ce209c449859900d233540a485fb021e0eea030c04300ae240409887cb11f611c400888b1014205a40ae88271126018405fc6c900f7))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2040c063080211fc0ad8123093612bc25880810c2e225a091c15b029a018c12b82630492004423581230b2a16440bf887b112e22041b3804b0c2e14bc5918a9d18290496031803108021ffc092847f093612bc040861710b103ee0a6806304ae118409280fb0246236c4208b55029e2232091c14d02ce056c4308b5510b503ee2308125029a047402f803100c6095c13182490022055437e88db00962d544e88433028603ec0918a470162125409c82b3060216040e18b4c82ab028c230814d00be018c20084150e52095c131824902b605540bf887b112e0d9c02586170a5e305428b842d16d2088a0bfc05f00c6095c131824916aa253c43188b7040e0d9c02586170a5e087c28b8c1482ab118c23080110c7a2efc1af887c824b053408e805f00c600c4200825704c609243ff883f102611fc5aa883b02aa20e44f6804b002e274421982450752216430b849d0101047601880630802095c1378011105a207423f81090e56344c3038617093620dc2c8835e821305340ea839080631004031826304de09b41248011018611dc0188903104a22ec23f89a100be00843848415130a03740a6818d0e5621942a2804507290376046804b021100c6008847701861004031825704c609bc1248c43061a20b440d881d1b6611fc4918837102e185c24e80810f8200a43a8839b196a13bc273818f0061020668e841480c700bc44f840100c617ac04084a301ba214c051811d0a1a25b43ea8125025a1f7402f8023165a1114008846f005e05340ac8165099e023c44888210222032466a412d82de03c2092c02f01ba214c00885090146092409287dd00be008c2228cc1012a24ac0488ad510d605340ca88ad006a224441080b7091a0d0c505411d805e227c03185eb0102037442984a3002211bc08e812d0fba268402f84450faa10ec673814d02b2059426784d51122208431d80c919aa05242a08111046e2742096c02f113e018c2f5808101ba214c08e80a309460044237840100de00ec0b78ce70faa141c4b9843d002a105c3c68bb108d613bc27584e7115a22bc2c381cd07060434173886b0366212c09681e901a202dc448817f009a02bc10585af099a12641b785df0dda0882105c2c706b60b2a0f4c02f10a61a8455f8a950e260b5c16983c3016e0a9c1998891059205fc057412d8b0e133c26a86070c8e16bc4dc8499054e0db4161411d81461004017824904d6097c12987dd10961f8c02f8445084e2084246804515b605943518b0b132606bc66c810711a20ccc19c85290436080c47440dd89460044237802f01861e345d8846b115a22bc1c181bd0fba03742868027136a047453f87e3029a06140e78535183e224206ec02f0022030c3c688ad02621f5406e812c837b030c01089330b5e2a1a096c1cd017f02fc0f240dd805e092413582530fba1f8c0108a6a810300bc03185eb113e100400888a70102143409681bd10a6028c0b981e90fba268406e41e982e604ea0dec011005e227c03185eb114e02042868509018611dc1878027136a03b40de87dd043a017c016808b13b60cc40edc467050d06f601780630bd6227c45380810a1a004447988ad136a1f8c1bf81cf018611dc013830f01da05345578401025a142403780f10faa144c02184ef09d6139c2c881f30b8622bc151865d0a6a298402a8891035705e424b804d01660dbc16182cd0bc904b60088509005e092408e885302e604943ee89a119821f54272886a824b09240088509005e096413287e3109607440df81f5005608543ea411d84920044284802f018626d410e87e304b21f72040c011005e020408e8853014605cc67380db0faa1a9c4d08aed0fb904760408401002200bc061811d0fba268402f802108721f5208ec081002200bc0ba83d501e226dc3ea8715008616542c888ad115e186c044c383079502062008011005e09ac3ee89a10faa1054394872d0e5e1a9c3b386c90102076c4294081932600bc008826b0fba094c3f1825f1096092423f8401018611dc0108081038e078c0d7800b000e06d45b2886b0a2e0c1c3ca80ed1042053459b83c1020d018e017889f080200440318d4908de19543ee803b01121434284830b03f20d5c0d48ccb0b862344425886b0bd215bc2458b8e81130224017889f0022018c6a487dd00763374456865508de10040e6811d10a6028c08682e710d606bc0d983010b0229945ad8ccb109602bc15f82b309ba065c1f8832113762c3a08ec02f0022018c66e88ad039a35243ee8089113e00ec32a846f0802030c64d819d17620264587810d10d603d465d884a821b06d417340f5950a0c340ce865508de160467981c319960d8424c84dd07e2131c16183250b9d0226017801100c619542378249013a0224286409d8a120c2c2e184ed03e50226124802f113e00440318d490fba00ec66e88ad0caa11bc200827b04c2062c42588910112214c0518157016e0344353872d0ce210540da87d5168621aa044c65514be06741b4836709322c3a031c02f113e100400888a708fe018c2868509061607e41ab88d11096011c28f87330e6e1a4c04e81f304920a5413e87dd0fc606b444880a7011201fa053c0c908ee060c4f5409d805e070443580ab0aee1d0a031c02f113e229c0088063014e1f744d08c4300be1f544298c710e5e1b243b788ad19ce) (ReplayFast.packedGroup 6 0x1dc445c411d8fda2164317852f1b45040e0318401082a26143c88c050e5e1b24038809300be0534257810302e6056c3b788850bda03245cb4103895e00442c887ed10ae18bc0b081a30c6220ec5db88128127052c16f407180c6100400880c308ee24c403889a100be008400f81c703ca1b24365872f0f32105438487c90c5e27ca038c01108ee030c0a68071012600a41cd89df08320c1c04c8435003e071c0f286c30d822a540818011044a2092081c401007605d433481b50d9d024e38481750f8101c620081d9002201c41bc882480e3030c0a6801102ea05ac1088cf310c9005e0188011002e241403880930ffa040c4d0810799ce1f42081c0930ffa028c03180111052040c3e8850708e6041c17a80db11461a9c3638952820f018c0088aa71b66081447388b50c4614bc57984c28207018c1ff8bf3198d024e0318011018611dc621830d1b6620a445a86170a5e153c3cb879114ce265403f8007006e078441581c7039a2f0417188a280e3005c48283bd03b2018c04987fd062a01c41ff8d8511ad024e0a68905002200bc621830d10520e6c0af844f00ee222200bc0310022005c0a189a1188606ec00881431886268400b803100c611fc04987d3014604743e48591095e18f41af876301e7072c59c81e48127018c23f80110286310c00b840100621cac689833718e2181c30b872f0d92024c6738138812700440a18c4318e21cbc364872d0d4e1ca400b84010062024c42c88c701461dbc639857d1856230c46288cd06de070c5f085290d71024e03180110286310c638872f0d921cb435387291326126c00b8401077a00c42cd859106be04940c984970206028c3b78c7318561d3c069856f0af2024c3cd879f008a041c34a870b02020d4c07980ba8207004442b81030afa3082092cc710e5e1b2439686a70e4e1b6c39484010022166c09280a30ede31cc615874f01a615e43cd8695017604f409f815510c61f841478b2882ab072c298822e8287005c200803100c600440a1882d007601fc346899502aa1ffc05180f112a6272438283990df606d428382f50b2a2764380415580c6050c4168017006200ec03f86930f321a344ca801108ee0c346d986ff0a5e153c303833b0b81050e00b803100c6004423f814303aa055404087c1014604742838473066e350a0aac06308fe1004008803b143e2e2403f85170a321a343498995137a08640aa847304161f5c48482af0c7a07a42be8a1903d6045c05742198076004418081390bd2266a105c01108e6130c30b87c883d3004431e859116c21f5c484895306d2311c3e241d58286005c01880f119ce1f920a1c0170062018c0088477061a36cc0918143030605540c7c47f106e205c30b817f8a5e2bd20aac47f080200ec5c4807f0a321a4c3cc8771002236cc3e48cb9118d050e008830d08ee36cc23f802f0736113c03b87c10f921f0c30b849d127a2ff2091c47f080203c43958617106d005e200803100c600440a681231342310c02f81430ffe1c1405184150e5226143978c2b0f221b2437e876f051e1bec17a80cd0b2a0504446814f108227b41b3801707ee2aac3038cad11b5050e091805f0022310c4d0806f029a018c0a1808101f6056c3e180c9177e1f2430b8cfc8287018c091805f029a100401884150e52261439787910d9230140a180a302ce056c3b78c2b02fe03246ab815482ff0044125885b10f62254440863d06d60a3c17a83f682ab018c0648141177e1f8446186171959050e0088c43029a215c3248125050604e41fa83f7074e0dac11d883a8273004417a81e5039a2062092c011188624fc4094123829a100401880110246050c0518139105a00ec0ab888d019212c4034894f02820acc0928bc70b0206bc0204139829a018c1c8810902e203240348bbf103a04e441b41438246053401880630ffe0e4408480c900d22efc40988590273072c298861719f5048e0a68031002200bc186839b089e01dc09c8123071504e6061814d002224bc04c8401105a223401d8151024a33cc420412594461c02091c0630022030c0a689e500260c3423b8db3080210544c28791051a057c3b888368063018c008826d04de095c01886d5120a20a446b89a118861f443fe83ff082a028c39686a701b601c60a6815b03aa2222018c06304de09b40088401006201c448188250fda2684051870918e21c9c3968985152a1a9c3c880db00c609b4008826f104a2684384805f04ae1f7c13188bb049205340b3815b10ca221406484b1029201b45bc8375075a17b445c88ed1646163c30b852f045a06bc2a386cf0a2e1e52038c03100c6095c137801100e2020405180fb02462684382876308fe04746cc87c88247018c1378257006201c407d808101460044416881d08fe04746cc8836823b185c4c540fb810200440a680fb13421c143b1815b03aa1f0a07dc82d02122072040c0110fa626843f24071806210040318257082a1cb4353807115d20202049c0af10be2864423408180c6100400887ff08fe1cac68986070c2e126c42c8591079101c608e8063080200c420a872d0d4e098c03880b5002a032404080a301ad02063ff883f107627b411d4071829a047402f80630802105439686a704ae098c12480fb024a020437e88db00e210c42588093111a012c69d4071814600442358b550b2a)) (q (ReplayFast.packedGroup 6 0x100c02f814d08fe10046608095011a17a4218803501622d943948c708163004428484010a2e03e40fa801d016103e60d789c6816314240f984f1016216ac23540eb823a1f4a058c5090b6a07ca041c42f16ca1e5c3948a3480e31a140b9883c80c3053401880630802005c008808300c2268402f80710a1207e4011829514ba330404681af0bd200d405880bd88fe10043e989090f9a14643398c6c816310044e34071829a1004452883d02b6105443c898501922efc3c887710bad01860a68011005e0e44084806100e203242588069129e2efc0a281490a8214240fc835701f20f641e7843b092a013c095844f016211cc6654083829a005c0318011049201c403789a100be020c284830b06ae008c0f98cc1011a06bc2f48035138e03ec12887d6813f164431e82ea8107005c124807100be00444d0814d00c600bc452883d02ce056c42e8879019212c44a78141177e355c10385d70a82075c44d86170a5e10ec00f8251182a020c43385170f0101c60a68011005e0e4408480c9096201a45df85410876113c283806106162f5427781f280c315840b8883c8063018c23f8401002e00440618477126201c4018809f01ca037405e89a1114a1c240928cc900c102f6031840100e200c40088477018624c400b809f01ca037401780eb0f8220942b08837017a141c0148043061e26d44798aaf033601b428982a30b0e1f6c1bf84ef09d6139c2e1865d027a05e408a8117102e179424e85c50be503ae031840100e200c40088477018624c400b809f01ca037401781230a0e00a402187510832161c2ca84ef09d6139c21a801f038e04e4075830f136a2abc0368a170b860a8c32e813d022605e408a81170bca08842e281fd028614bc0a583ab093a17ba0a5c88110fa0e0c4f14143918622dc44b8531167504f624b80b3028e0dbc18f40eb88fe1004031801108ee030c498801700e200c404f80e501ba048c2838029008616543a884ef09d6139c20c8435003e071c09c8cc9007600bc2eb81d710ce14bc09e80ed01d6170c32e81430462051c08981150441051e0268cb10165050e09f8113022a088a09fc04d130602ca09ec0110b2a15a41c1858708020c1c2d783cb13722274388870f055228344c688a1116617c41ae83c68273004423b80c31262005c031802f0d0a22e42f6830f136a2abc0368a170a5e170c3ef82a30cba0e4c530805503562212091c01108ee030c498801700c600bc45287090f92113c4da88f30a5e1d8c2a087c5039e0dfc530805300aa10ec25887c281bb11fc51b409f802211dc06180630802166c65b8c43013e0374283802907362a9c65a8ccb07d608e42b088b300761464506878f0ba503760088477018600bc20188a503f20d5c013852b14ea32d204fc011188611dc06189310246018a018c01108ee030c498806308fe100400b814d00da175c30b80310d0a33240ba816110ce158443c805f004208a406e8aef04f2075a018c14d0022166c0184071802211dc0618931002e018c1248071013e039409c813b017a268409288a4817b11fc2008825199202f209dc27104ba1a144da87de8273018c0088477018624c404f80e5077d0496284821c817b00442b0881b0a1225da04fc249002211dc061893100c6166c65b8c43017a0efc092850700520e6c65a89b10ea208e4665804d09de139c2b083e304d2027a092c011114a1f041ab82690fad02f600886070c2e02742eb4071802e00442cd814d00e200c665b839b006101c600880c3029a01b412484771262018c23f840101ca1a14664827102da219c2b0885d00be008457e406d804e29fa018c14d002211dc061802f13d6310c2b0844f02be01dc43c401780c600440ec8031002e01b436a89050c5e01c405e87fd01461df467380db000e1f4435389a1136e1e2441440bd8cea1c7c0318011018611dc49888b50a5e02f43e884050052010c20c8587028d02f61ff8afe80e300440a6817502e605b40b088290ffa20ac444805f0042030c23b8aeb096202f44ae822915de2b62036c0170062018c008840100e2240c03681250ffe028c6738705134220b401d807f128e1a343498701132a1e643b78ab50df6181c2ca82ef16c10496036801700e2240c01880630022030c23b89310dfe14bc30c854f0f2e299c0928705134220b401d807e80f701ec3cb406d802e01c448184010062018c008814d02721ffc69581591342223438280c9096210546c2872f11b61b2403683288273053400b8071120600c40318011018611dc49886ff0a5e18642a78791132a049438289a1073620b418381a50e010496031801700e2240c00880c308ee24c437f8619006214bc2008aa5147501c600b8031002201c409281390276268409e870882770494038813b027b018c317847f027a0204051898a827b018c23f803b152d04ee412813b0fd904e60188017024a01c4031847f08021cac3178ce70fd90496038806308fe100400880c308ee24c4072872b024a268402f80210f92007c29781c719f50496200806308fe01c400880c308ee24c4072872b0206049441b818f0f8214bc03480290a9e007c3c881c70cdd04960318d2307a9040e41288b9007614bc539807e81cb185c31788b880e3004403880e50126040c4d08081023b05cc384410380e2018c2008415130a1e44081811d02e6) (q (ReplayFast.packedGroup 6 0x9bc03f8d230205024e0338063002e00440618bb10f1a024c41280a78fb620dc13680a68127053403180170262100c251801108de030c235878d080200ec137809301c202f42be8647161e11f4249873b0166145c054c0e90b6213c40d78bc7015202ac42340e18916146439d40bd91be22640e680ab0219024e01d814d00ce018c00b8131018610040088cf301161cec03d848d0f8d022e061814d002230dc67983070b022ec4237802f0a2e14740458647034e138c049813f028e0dbc36882a4812722ec0b4885e811700440618cf30262100c251846f08d6126404585ad172501ee03d85508117004428b80e11851019e008801701862ec43c68401094611bc0318c9b033a2a141868655161e11f40188a5f07e20924075849919e6022c03380f500762e240728c0880cf022c00880c3002e06742378655161e128c3c68c9b150a0c3401883f101d612646798a5f049211f403181311762019c2b088a500762f9403f406780c6019c01d80bc80cf1004031873b0a32019a045c011002e11bc25180c30f1a326c542830d033a1954587803107e203ac0318bb1012603d404585d70c1622ca07ac8370c1620d2075c57d1296069c05984e309ba24dc5a6408b8076005c0088c9b033a11bc32a8b0f0062297c124847d0132030c200806301ca32fc04540e58132004400b8bb10f1a100403180670a32182c3c281b51189024e00b8011193606742378655161e00c452f824901862ec43c680630126158405ec7db106e029e0e68c648127005c0088c9b033a11bc32a8b0f0062297c124847d01861e3420084a300c600ec39d85190a3a022c0598067129622ca045c011193606742378655161e00c452f80c3176200bc07a8bc10542217c0c5815110f5019e04c80170946004423780b31296237c44c81cd02190186124840118e203ec4c2851d0f22153c2978531119a09dc45b4031824234cc05940178022005c01889050b6e01844d087d107fe019c36a802d04021ff2016c02300be004401780c308ee26d40168a7f024a24c44ed808b03b5019e0188905002201844d087d100c60ffc00b85b700460c2c0fc835706a2239c42688d70c46146c2988c1480c3004400b80310b6e142433c8787120a018c41480610ffa028c0b880670daa18bc13880930fa211cc5ea802b083213bc21a895511462ccc06d884d157e03fc3898b7711ad024e138862f07fe1bac229810b130a00e43c885230aa1019e0b8801103f20d5c10288e7109a188c01c82691349018601880631052004400b85b70a1200bc0618477061e009c4da88f3155e01b449888d71146053445a85410a62073c12e839314c2014c02a88890962029c0334031802e018c0088401006222ac03087ff0146024c48180bd1342017c0118705082a1cb44c286a70f222b6c06b80db108202d40a6897117ce236c37e853117d902f60188093120601843ff80a300c620b4695803b01f9024e01880610ffe028c00b88ab080200441ab86fd008e024c41689a100460a5438280f914b9024e0188011002e22ac1ab86fd008e07e4472848b00c630a403087ff0146142420082690e6e10bc3c289850f2e06dc20a85510e020e643038cca80c3004400b803111561424031802f018611dc4da88f300da24c446d86fb0a8214c40e7806100be00b410e89db0103022c038c467087501864da88db002223cc37d80c308ee24c437f839300c2240c12d802f0a8201b40a68027155e0c3c284882d14c2014c02a888d0962019e0bc843b0166113c2c0823903822f542e182a309ce04f432e40618022030c036814d1886029c416888d04ba307a018c40100c60044018806100ce268403880810c5e1fb464687088103019c0318017006200444d080710126008c284840300de018423f8401017a1c240408cc901461f5c59384c3037e03fc2b7876709e21d8c52a851704b6154205ec061077d024e342883d114a18bc6a9407180ce01840188401002e004403885090616008c14a8a5d09da024c30385bb08c60272049c011002e100423f80630062018403380710a120a5466081f906ae30a44d08093010602f2049c47f0802011c39587d680e300444d0883d191a2292033c0610062005c031801100ce01c428480930c0e188c31780e5104a1b5c2c881530afa31ec07540938022018c00b803100ce01c4030847f08021cac075847317aa00ac27784eb083210d44aa8109012614642168114823b0dcc36d898d045617c40fe85c50442046c2f241158022142426189bd0e32269441288350fb600f4044883682130044284847f049207d40e88109185a0e1461841098fda09c43f240eb88fe1f0438483850fa501c623f85610d0a0e1441e406780c200c4031847f002e00440338509061607e41ab8071011a11cc5ea802b09de13ac52e85c3049230a4303809388fe2962046c401049e1f02038c02f0022018c00b803100c2019c1ab81f90a560c2c284847f080210242018a750e5617a431184d31069019e23f80110ac220f40a988a50a0e11cc03884c307b6185c033407181461db2030c03100c611fc20080170022018404989a1080601c4075808d04920a2c08480fb0c5e22ec023804882130044284840100c6145c21680b114ea17a407c40fb8e7615444f88d6a8163004428b85190a3a1ed2046c0110126268407580230a12) (ReplayFast.packedGroup 6 0x1ad439786a908de006432384cd08fa13540c4814d121601246a4806f080210540bd87090f861f1c05183cb0d3e04d408040358022005c23784a3008e111400c864709aa05340248d4913421004031803517c6229201ac035191a20f201ac26d191a1fb200cc0170946011c02f84450876004401780830c76150401a827f12e235742848019151e06540df8050806b018c00880471342005c22280830c0e128c02f843b0a5a352420080350a9e1e5c3c8872f132a019c0268007082a079c45240358802018401a804c8107128c2378d62806b09242228035008a27440ca885d04da2192030c8b304da1b5a026c48b1581012625180c3037a11aa023c4010022005c2378063008e14244b6840300921f04030857d026e00f40268825106e206c29786190a3a3052030c063002e011c4b680490f82100441a848b0a32020c03088250c4a03ea045c0c300d9018602488350916005c023896d0f82018c008846f1b7e01ec07a80608107018c00b896d0f820044284846f049201ec4128c2d0c4a0ebc6aa883680f7195404e404980c6005c023896d08060044284840108de00ec02485d10afa04dc0d3803d060a0c3c2f480f9009a01ec03f89c90d2606bc3cc80b10aa20a5c053407b84e209a445d404d837e168a024c03b00c6005c023896d08020134024807b010603f407480e08107005c07c80f1121101ee024804d0076018c00b804712da100400880c3176201b40a680fd00fe02a452089088093013401d8063002e011c4b6840104e21b5c384848b0a320122026c03b00c6005c023896d0802004423783570caa36fc614809d049201343cb855100f611f4245848d161e065c43a407b807610045b287290116019e20a8908809b299c217807f08fa053458740478802005c031801100ce01ec3f285610146020c412826d011a20d42be804d178e011c022881b1afe2052026c0110c8e15f40d781b3036a206c40f85291a5e0dbc02680af0bce088416582c9067e080c17782b2811b01ec2b08083104a018c136840109161464312873b0aa2001c59f408380f6158403387e50146100400b84a3002211bc66e86550fb6020c4a580af102a0394022881f036a2c64696408380f6158400b801119ba1f6c32a8401094611bc03188350632122c28c843d08661f0404f8b2301ea001c041407b80ce1004008801708de018c01d807b107a0234342816f04e204b407e807f114a22cc4db85070afa191c38a85b9007a16542eb8dad07960e0c2b4408d80ce01ec41e80a300c600ec2008017094600442378655011a15f44a5804d10ba12340b18a1f10ce14a41b485df015603c44e488a5035e141c21e8731154e0f9426a40ab802211bc124825d0446087c44d84e304060ebc2e7408d802e004432a8401094611bc03188b30632122c28c843d16ca2294394841480f7018c01d8067002e09bc03d80bd0206174407c807f0d1a1a4c4ca8799021604240468429173e152a046c5d101f2181c01d8401002211bc0178a1f1712145c046804d034203243c68bb1014e02ac283843d1642069c20b8541062213bc1b7822304660882046c0110afa128c2378493099a179c21e837301190426031803b002e040c2e880f90211042e031826f0076005c08185d101f201fc3468abf0c0e128c008846f09aa10f40858ae90fa5042e01d81098802331a081c06304de00ec20080e900fe1a3455f80fd15d2215a07ec48b0a322e22074c60700c600ec200801709460044237814d01d2135424585190c4a10f40498708817b019c03d860700c609bc01d8401002e128c008846f19ba040c03f868d132a02f44a580af01ca17a44e481b50ede21da05ec01700223374303806304de00ec20084a308de0c6407e843d0866065c04f80af01ca02f4245808a8207005c0088cdd00ce01ec303806304de00ec20084a308de053407e894b015e03942f48bc7036a211c0b1884281fb181c008801708de2c3c23e84a309aa10cc21e8cdd00c609bc200809f0116242446f8415137e254a045c03b0802146430580930f9101ee031826f0076100400b80e100f6022c07cc01108de05340748647161e124c0ee886502c61fb2074c85702de1b5a03dc06304de00ec03d808b80fe1a3434989950f32343203dc01700221954031840104de00ec07084a308de053426a8b0f087a10cc23e873b0a2e147403d808b0fa624240b1894b0f8d022e00b801100c609bc251846f0116252c074852f15fd03a642c8163108903961808ccb09c62992045caad118d01ee00b80110caa128c23780630b22027c6d982e517760d7c4a583d10b9217640268cfd040e087c4314067802e018c00880c31762019c03d8dad0116209430c88368117018c00b81310022030c5d8806700f6029c01d84010116331a055c8bb0c322332054c6d70c32231a045c06304de005c098801101862ec4033807b014e00ec303840108de05340458b0f08fa024a053c7090c321f22045c07b0c0e004400b846f029a2c3c031826f0076019c09884030946030c235878d0802145c28c808b017a15f424980b30151024e5b287290f1e3334207407b80c6005c033801101862ec43c6807b104a029c2b0407b80c6005c09880670802004401d8093114a04ec3428be500f603845fd851d116621746c08866812700ec031801700ce00440618bb10126)))) (q (q (ReplayFast.packedGroup 6 0x30c098802911f212b46a0862f02ea0f544988595136e22f425587150111015600b8011006a23dc4d0882f010a0154287896d03f20d5c5ea88f9095a23d4102884f18520fe401d862304d21cea02ac017002200d447b89a1105e11cc283808504de015442880a300b6195466584ad10de100401d843d094606d426a814d1391016e00b88f900b6005c256405b802e004401a88f7134220bc02a885102e2028c18e808480ab005c008803511ee2684417808504de11cc28380c3061a00a42568aa701da100401d88f5029a03f201ac3ff002e1d4c391806309c201942878055004600d442880a300de23e40368445002211bc00b814d02b2059444788310192129c02d8c4519aa0444267406f82e601b606d86a70e5a101c206403580aa005c032850f00c61d2c3cd83ff0022166c017847713ee022c3358035066223e40a6818d056a181c32e88310ba215e41a04055802e021403184e10e9a20bc138805510a2028c0b7806b933600ec33a4055802e018c2708085105e09c43a980650a1e1c8c1ff8011018611dc187802711e62abc04584ab0132053403582b5166a02cc427819102f206fc55b88f9111e237450780550cf2101c4b1871480d7004400b850f01160534061802708ee2abc04c830f09c2021441782710a12136c35f802f10de070411c80ad03ee20c40e880370546272410481b880cb005c032882f010a0ffc03184e100d621440518b2f11f2111413687530d3a10545f987290e5a1cbc33486a70d9206cc06d8adb01ae0794427814d02b220c405d81c90096237413c89d080d7005c032882f002211dc035804911f101ae00b8065105e008400884770186021403184e104da0ffc31784150e5a1cbc3b386c903ce06d4437830702fa03b40a68b711061019600b808500c61384136806510a2028c5b740658186005c042806309c209b41ff8011082a2fcc4c2872f0d1a1b2403f81e7029a05a40da883119e621ba031c3ff002e021400880631886214405180650a1e142418581f906ae0a540f988f5109e3304276851b10de357c2bb834f11f2188c2ea4065802e0044031806b00da005c00880631886214405187530d3a0ffc20a872d0e5e1a9c36480db01ae07940ad80650176072446e406d802e0214008806304ae2374032806b9a9223e2032c063002e0044621885101460ffc20a872d0d4e036c06b814d02b602d46ab888e80c70ffc00b8085002220bc031850f0a1207e41ab801911ea213c428803904d2146c051806511f211bc32a807b1b7e332c13e88bd10de23743058b630a661e3c2a640658c4612040b889a480c7005c417808507fe0044137806300ca337432a806b10a2028c20a86c517e61cb40298bc713361a9c0da814d02ae058c06b886f111e20c405a80e519aa043c3b4406b8022195466e8017010a1d4c39183ff061a2a1464d819d08622c3c23e8031095a101c1f8803b081e03ac3948ce911e9019e24c803101d60fc2032c017105e018c042826f07fe1024008802f11f2113c20a872d130a1cbc3b387910d92019445e8db30602079c0da886e80cb005c3a980850c2e153c5c6852d11ba19e4035847f188210ea031c01707fe00442378477082a23e4428872d014605c45ec4045837e0a2c0f940358a1211dc1878ac90cd500661858509018611dc013808b196a08e41f58cca802f0044017801708de128c00c803512da1f441ff804d114601144148d4900be111402486d508761ff40518047016a032406b88890d4e1a841c080618e5a2a544fa8410808f2ec44b88540808b006400b803512da1f4402280470daa08543fe404d819a1e32023c0630032011436a8271002e00d44b687d107fe004406189b5176201b446b88b5029a061430c83c51111011600c8017006a25b43e883ff0022142423781a906ae1954665884d10da17a41098414806b00642db8011002e11bc02286d5006a20a44d080490fa21ff41ff84150146011c39680b5144100d60318017003200d40238015018603244b987fd0e8e041a023c063002e006401a80110f1a2ec445188b5039a14bc30c8cfa808b018c00b80190b6e00d4251801108de352466e86551052228c0e680450012001c01b81e110561b24365819712961cbc3cc84d511ce10f421987d1013e103c45a84f518a5011600c85b7002e004466e88a3039a3524414865500c600d4251846f008a1ff44a986c914ce01fc03c814d02ae014c26a8889087a03240c5803313b901160088cdd0caa128c23780c30262326c0ce8a85061a1f4404c8b0f07fe0434018886d07e22f040758498806b0044137826d1052352436a4019802e128c008846f005e011c02f8445087600642be8647121600d4284845b0b7215042348970806b005c0238445002211bc25180190c8e13540a6890b0092268401a804d008a1f1c0ef885c809b00d400b804700de00444d0846f0092018c22284a30032191c26a814d1a920134030817b114a1c24051861901e60192030c017008e00442378049009a00d403184a3088a006432384cd08fa13540a6890b015e352420080930a2e147403080a3082a1cb435380d319ce02d45d88dac80c30044323857d08de1fb441f861910b216445d8803d0b7a0334271831106de0b242ef85c90565013603180170946011c02f8445087614b400889a1006a153c52a87150f2e) (ReplayFast.packedGroup 6 0x7041d1802f0c5a00b43788173007a1b64223829900462a3c02f81f5012a0244688805d1b86071c00e80510b3216341bf806300b21c0c27584e713d2196c38d83710f2a044c16482a71372093443440638006111c02f8dc311fe00bc316840908f61eec23587a31182126c0ff403d8006000428281c1074600bc01686f102e600f402c802b151a017412c8d1100a20dfc11387150e2e26dc3548061949a036a02ec00311b1016600187ce807b000c01686f1000214140e083a3005e18b4204840313ce321c6c48b7b090a234a016c003000214140e083a3005e107c11c80e3049200f436c400b8006136400186f3005a000c2e580590db22684223800103da030402f8017005e1bc46e187cf02e6000c39c8b7b11821a5c1fe861b082a1cb439786a70ece1b2406d80d90982002c24e81e3039a02ea02cc00300b21bc400081ed002e00bc0b9826b17d21f3c5bd843f08e6016c1ea863900a226dc22888c080b7000c00085810b2a0bbc5ac4059800600040f685810a0211dc18385bf0b2a000c00b802f00a2073413581e50d92299c02ac3d516f5014600186dc805b000c379809711fe000c2e5802d088e107c02f801712f200bc02880550f9d014601080c300be007c001844700020174047809503ae0a4c176817d00a10156001818d009f212431689e7166e2dea016c003083e1b64016826b007f000c00b803d82ea00c43e7402d8006107c01787cf0006005c016858d006a187c5bd800300020ad416a8741174d00be00186d2805b000c00b86d9005a00bc0184035839a16342d387ab0d8e1cb45fa81e280632dec1fe8296805f000c1248255005e1f9c08c87e8805f000c4ea86dd11b2014c29e80c6805b000c00082ff018605340b58849136202b45e083630026118401682910aa6013c3c5812b092a19345ab858313860fc419782b1056500b6001800106c60fdc1f6864d092a049c095804f0a4e070c10d82c1064e2e2c159401780061bba00ac6a70d5629543d78cd680230ac41f84003802e202400b8803002e198c341802d000601d4008802f002a201c237896d094601343db848907f600c43488035007a1f6402f84450876011c05a84690192276c3f987fb02b20e0405280d50d4e0184350403d87f605bc5b38c71041e10b44c286a7194e1a3406c853100fa02dc02c4031802e000c00a880712da1edc03a83fb002211bc0fc8dbf101e204428c852f1709005601680110006142400b807508fe00c4348862f02e636243b389bd14aa1c6401a8551002a14743db87f708e600ac0df80ff0d5a1fe45bb8488806b0044284801700ea09c412d82670fb21fe463787f68063005c03a847f005a0044001850903f2203c28c8623006215443cb8a5513fe130c0b887d913420a5466087b70ff60fec6364031802e00441ab87f7061601d413482510fb201cc3fc402d802e200c00b801100061fbc00c869101160c3c23b80c30a1201d401689310fb220441388619006225b40d381910f6e203c3f883fb007e0382018c017000600443f788f3091211dc06189311022163c00c869100ea18644da87f906fe073c298802d0fb209c4045814d004e2abc1878509005e201c23f80150f6e2f541fc84ef09d6139c50f85c30fee197409e8179023a1fcc3b083aa802b0fec06e4003802e200c00b8031100e005401a807504da00440268489039a02fc01a8017002200c4403804d09120734251846f00061c9400a807504da1edc2028973087a004c14f4031802e198c00a8035006201d4136862f02e619d423f8d9f1b121d9c52a8ab48063015400b8075002a00d413680110fde030c23b8931102214bc30c854f0f2e1e444ff899500620eac403804d0ede1222018c01700ea00443f78477018624c4408852f002a00d413686190a9e1e4453786610d2e1fcc05c84b108d6161c2ca8489039a2c4a00ac0350062015400b807500221a440018725007a201c66e84a31a9212243ec826f12a61b243978c710f6e10144b9843d0026005421d8bb10a5a2b8c408403d802e01d4008806300b6181c30b86231022203c2c884af06be15f401e87f90a0e1edc1fd8d8480b7019400b807508fe004402d87b713421f640b884c3127a1d9a02dc01700ea11fc1fd84150e56261402d8791195a1fe2031c01700ea11fc00884730f6e0fec20a872d0ece018c6c287f880cb005c03a847f002209bc12b87d90ff226843db83fb082a1cb4353876700c6016c2618c730c2e1fec40883011b65016e00b815b00b603243f94063802e01d4232846108c6016c26186070c2e0d7c408405b802e05340ad8d570fe500d600b87f4806300d4008846f002e01d425186910fde030c621804d0caa2a1464d819d061a2ec43ec84891726204413781cd006214bc1f880eb101e182c67d4035806a015600b8802806b005c03a80110d221fbc40380c308ee310c23f89310fb22044137852f0c2e153c3cb89ff0986005c0088c430fb20c34403802f029a057c1cd80a10fe5005e01a8017010a004447b850708e62684417805509c209c402d850f12da2f5401588f9095a0fe427784eb0c5e05d401d847f01c21cec47a851d007a213c45e80ff11ba295c5c6405b802e004401a88f7134220bc042805509c21d3402d885102de028c138806a80b7005c008803511ee2684417808500aa138413884730a0e)) (q (ReplayFast.packedGroup 6 0x62404d8ceb0059004e2a7800a8013000c4d5805900be128c222843b0016150c47f80090de2004c303862b0c3a00bc0cf80ef005a00945388849029e26b435386c7005234a427e81e48053000c000836500160924131825707e6003c07b805c804b000c4694013800623fc0058025000626ac02c88ff00be128c222843b00121bc4296800b0a86067c077802d0026212404d814f01b610945bd4013888a002c0d8800f0366098c690400f800621a2004c4a308e2030c49981fb0265001e006800b0006172c36c826f000e0134028800900261bc44a9800f0d921aa453380608027181c026800b0006030c0098a4b005d004e0018001060e11bc2518a8512922f040ce806709a10026026805108de002c137800300121bc44a986c90d8e1aa438a800f002600bc1e58381070600b406f88c0802711bc00180010b020c0432a80e518b6026405784e301a2065c1b18041016e0fc4159839d0059003e026846f0946000c000814d02ae058c0b7802d109200bc064806919aa1954072810f09a10026005826f000604c402c800f0012004603f803b16f500260018001060e030c23784a3029a33cc0768849002605a40a8802f005a08d466a40078006172c36c800d0946002c00088ff00121bc400386070c5600bc008846d087a008418c858312960d9442480af006e002c1378003000201fc33b868d035e26541648d2512a60ab402840118016000c47f800d0b961b64003862b005e0024378826f00b200cc5f4815700421b14016846500a6062c4bf4007800623fc00486f10016128c008805912e610f4009843b0a5a001c017816f04de153c3cb879114ce265456e40078006002c47f80090de2004402c89730026128c21e843b0a5a001a010c14d02ae074c0164007801609bc2a78cfb0f2e1e440e68a67132a01440f380cb000e00b40ab807e802309bc6cb4009800623fc005826f001218ac308802f00221a344ca876f00a22e644604009801604c402c847104de128c0078011005e008403f8009000e24b2010c003018611ac005826f000205340ae8169005a21240348149015a03140288599039a0ee467d853100b900460618471000600045e0819d03a62124016803702a201fa007c26f0d1a1a4c52089950f32003c5a4854e801b000c26c80030b96000c00688ff0016005c01086f1002200bc136862f02e600a436c89a100b22dec1fe8d9f17862cba014c173001609b40018be900b22dec02d83d500a21a344ca89528023000c37880010b020c0401486d91342016401a800b00060004180858116f60ff420a89850e5e1e443648c050ede234c028864906ca316c27184dd0afe07ac2ef80af022e004201ac00b00060924131825700ba21a4001800106c2070c50c82c3015e064c02583ed17f20e84159402980060004180800b04de00a402c84730a0e016c6d98ccb00a2181c01e402982e2002c137800300610086001800d11fe002c00b800108ee030c183893100521b640108c4301da05f4017814d03022124136862f005a002c0018b7b1182121c0bf40298006003447f8477018624c4005801704de00a4017862f006a016402d8051007b07346b88cfa806b002c317826f0006007c02a40298016005c0618477000600045e08849092e05ac01b807f0d261e640148d710a9d00a600180010c0e188c30b8ccb0fd613740f5401f8016000c5f28b7a801b002c00b80030052017c00f86f1001a009602b802e801b002c012844100b2003401e825700b900960058629006a00f402c80250832119417d403d8c52365a01ac00b0c52000c124825700ba003402c802508320254232814d0326061c5278849005a014404d8a78801b002c3148003000200d402880cd05d207141d0858708ce2f7c2d3802d0f561eb40ad872d0d52105400680da803f017c005862901860aec0108059003e00d40e38051181e017429882570a9e1e5c3c8872f132a105400781e08053002c00b86290006000415a86d904de00f43788029005e00fc57680430f561d045bd85870b421e741ea857b0d261e641ac403d801609bc314800318ce2dec27d833c8053002c00b80030db209bc2a1800101860bfc01e8435089e11d4014839b1782007c0a68849038e00dc601403d8016150c0018077005a057c01885dd00b100b6001888a8017000c01686f3001600f42828003000216041828d02807b000c01686f3001600f426586d8807b000c01e86f1005a000c37980010a0a07041d1802f001625ac4b6805d00b2096468d403d805a000c37982f7001500b600184d900061bcc0058443005a194423780010b0214042dc846709aa11a42e182ef12d6075c01e805f1aca021c00f403d8006172c00086f3005a07b4017800b12d60174129865108de160428085c305de01441bf81cd03ae110c2dc846709aa053426684690b0e0c1c01e83c30666018c1bb84ef09ce2e1c5c1829d0a5a0cfc08d811704420b240fe82a705b1018e0018001080600cc5d5801f053a306201ec0030db2172c379800b12d6017438a86c71b0d00b600185cb012e030c00584710de6110c000896b09460d1415b802f00ba11ac36c82531b0e1b245bd8a6700762fec03f8849029a02b425280c50b31002e00186f30016136400b8003000214140e0802d0b020c140f98c5b0ab629d40f78402805b000c47f80010a0a) (q (ReplayFast.packedGroup 5 0xc36c8007000a142400081c1060a07cc124858118b6181c0058543001200bc0ba800d00b211cc015805b15022d6448a833100a204142c381c70cba0174151836f06fe0b0c15389b8801b00240178175000e001428480030002070418281f30492160462d8607003e0042004c00b000e001428480030002070418281f30492160462d860703f20d5c00c8025001e1bc401c851b02e22ed2002c00309b2000c47f80050006001c0008009002e29f43788023088a002c2a184a31506017c21d802f125614b431580510b1a246c3d587ad14aa1aa456d8849032a2f9c04a800f049209fc2a485410a2e146c01286351a5d00260058629000e008c00180010382017c49580510b1a0024017800d0de2090c3d587ad14aa27fc5bd8bb903463624424805d085209fc547855109ba099c3ca800e801b001c011805f125601442c68009005e000c0008303057605f402780588013001c011805f1256002c31480030002070417e829503e207cc0e384df00122d6c15382b30b4e0d543d182cb152a02bc169819306ea0fb2004c295000600040e082fd03e20074011805f125606644f089b1071e27ea002c0030db2001447f8001000e0704005896d00b20024378867d005e0bf4006861d004a039c2c183651899003600188ff000a0024003896d00b2002c378867d005e0034018800311fe0014004800712da016400586f10cfa00bc006800105fa128c0e0814d0042055c232802d031601a4065894f00ba0acc2988b5b0ade298a006c0070006000417e81c100160924134825d03e6003c02e84df09ba0d8450c821b16b62d3c057820302260acc5c583ec8013001c0058003000211c401380c303520c0c4da80ed005e01740a681850c5609c4298802d1956153a002c017000623fc00486f102e2002c3148001000e0704006802f0cfa09c402c8015162a142c01580db016a3444082800500a21a3c02e400d802e000c47f80090de205c400586290002001c0e082fd001a00c402c850b0056344460d8051001e163401c85a7142a01fa006c0070006000417e81c10016150c124826904ba07cc007805d09be13741b08a1904362d3c05782030226047c10686588013000c00080070606033c0058629038226d402e853104ba153c3cb8a67001200bc0ba803100fa016439c80530086245434b89550b0e071c09780508013002c00389b500ba097431485310a9e1e5c5338003004e00044d8884902d600dc01881ad00b200b40c18128800f000c26c800b0006172c00684a3000e111402f843b0a5a0024237804d1a920124028802f0de209b43b786c90d961aa43cc80130c0e242c26a8849029a) (ReplayFast.packedGroup 3 0x2000c40240018006000400381c1000a14241828009004607dc00e801b0016150c0068017088a11bc023807113b500360018001000e07040028509060a002401181f7003607cc14a802f008a2a3c4d082490b02316c303800b0a86100c53a85170a56154431885db0f2e150416586a9013200340bb86f0801b022c23b80811901002600184d90006001c002850900020c142c08c5b001211bc6af864713b600bc2c3859512da001c0028509000600040e0830503e609242c08c5b0c0e002c2a18051080629d428b852b0aa209d410b879100ba0b0c537837f039e0a9c1694009802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37682 : (runProg 6 (evenMask 217) (s37682,get4 s37682 0) p37682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1806 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1907 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [37, 38] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3995 := (m.outerC [1, 7, 50] (by decide))
  have Z4016 := (m.outerC [1, 11, 50] (by decide))
  have Z4036 := (m.outerC [1, 13, 50] (by decide))
  have Z4055 := (m.outerC [1, 14, 50] (by decide))
  have Z4073 := (m.outerC [1, 19, 50] (by decide))
  have Z4090 := (m.outerC [1, 21, 50] (by decide))
  have Z4106 := (m.outerC [1, 22, 50] (by decide))
  have Z4121 := (m.outerC [1, 25, 50] (by decide))
  have Z4135 := (m.outerC [1, 26, 50] (by decide))
  have Z4148 := (m.outerC [1, 28, 50] (by decide))
  have Z4160 := (m.outerC [1, 31, 50] (by decide))
  have Z4171 := (m.outerC [1, 35, 50] (by decide))
  have Z4181 := (m.outerC [1, 37, 50] (by decide))
  have Z4198 := (m.outerC [1, 41, 50] (by decide))
  have Z4211 := (m.outerC [1, 47, 50] (by decide))
  have Z4221 := (m.outerC [1, 50, 55] (by decide))
  have Z4222 := (m.outerC [1, 50, 59] (by decide))
  have Z4223 := (m.outerC [1, 50, 61] (by decide))
  have Z4224 := (m.outerC [1, 50, 62] (by decide))
  have Z5641 := (m.outerC [22, 37, 41] (by decide))
  have Z5837 := (m.outerC [26, 37, 41] (by decide))
  have Z6198 := (m.outerC [41, 61, 62] (by decide))
  have Z6256 := (m.outerC [1, 7] (by decide))
  have Z6257 := (m.outerC [1, 11] (by decide))
  have Z6258 := (m.outerC [1, 13] (by decide))
  have Z6259 := (m.outerC [1, 14] (by decide))
  have Z6260 := (m.outerC [1, 19] (by decide))
  have Z6261 := (m.outerC [1, 21] (by decide))
  have Z6262 := (m.outerC [1, 22] (by decide))
  have Z6263 := (m.outerC [1, 25] (by decide))
  have Z6264 := (m.outerC [1, 26] (by decide))
  have Z6266 := (m.outerC [1, 31] (by decide))
  have Z6267 := (m.outerC [1, 35] (by decide))
  have Z6268 := (m.outerC [1, 37] (by decide))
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
  have Z6310 := (m.outerC [7, 28] (by decide))
  have Z6311 := (m.outerC [7, 31] (by decide))
  have Z6312 := (m.outerC [7, 35] (by decide))
  have Z6313 := (m.outerC [7, 37] (by decide))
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
  have Z6348 := (m.outerC [13, 22] (by decide))
  have Z6349 := (m.outerC [13, 25] (by decide))
  have Z6352 := (m.outerC [13, 31] (by decide))
  have Z6353 := (m.outerC [13, 35] (by decide))
  have Z6354 := (m.outerC [13, 37] (by decide))
  have Z6356 := (m.outerC [13, 41] (by decide))
  have Z6358 := (m.outerC [13, 47] (by decide))
  have Z6360 := (m.outerC [13, 50] (by decide))
  have Z6361 := (m.outerC [13, 55] (by decide))
  have Z6362 := (m.outerC [13, 59] (by decide))
  have Z6363 := (m.outerC [13, 61] (by decide))
  have Z6364 := (m.outerC [13, 62] (by decide))
  have Z6365 := (m.outerC [14, 19] (by decide))
  have Z6366 := (m.outerC [14, 21] (by decide))
  have Z6367 := (m.outerC [14, 22] (by decide))
  have Z6368 := (m.outerC [14, 25] (by decide))
  have Z6369 := (m.outerC [14, 26] (by decide))
  have Z6370 := (m.outerC [14, 28] (by decide))
  have Z6371 := (m.outerC [14, 31] (by decide))
  have Z6372 := (m.outerC [14, 35] (by decide))
  have Z6373 := (m.outerC [14, 37] (by decide))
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
  have Z6441 := (m.outerC [25, 41] (by decide))
  have Z6443 := (m.outerC [25, 47] (by decide))
  have Z6445 := (m.outerC [25, 50] (by decide))
  have Z6446 := (m.outerC [25, 55] (by decide))
  have Z6447 := (m.outerC [25, 59] (by decide))
  have Z6448 := (m.outerC [25, 61] (by decide))
  have Z6449 := (m.outerC [25, 62] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6453 := (m.outerC [26, 37] (by decide))
  have Z6455 := (m.outerC [26, 41] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6459 := (m.outerC [26, 50] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6462 := (m.outerC [26, 61] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6464 := (m.outerC [28, 31] (by decide))
  have Z6465 := (m.outerC [28, 35] (by decide))
  have Z6466 := (m.outerC [28, 37] (by decide))
  have Z6468 := (m.outerC [28, 41] (by decide))
  have Z6470 := (m.outerC [28, 47] (by decide))
  have Z6473 := (m.outerC [28, 55] (by decide))
  have Z6474 := (m.outerC [28, 59] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6478 := (m.outerC [31, 37] (by decide))
  have Z6480 := (m.outerC [31, 41] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6484 := (m.outerC [31, 50] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6489 := (m.outerC [35, 37] (by decide))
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
  intro h3 h4 h5 h9 h28 h40 h44 h45 h52 h53 h57 h67 h69 h73 h81 h103 h106 h109 h115 h117 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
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
  have u102 := (R u103 (R u101 Z1908 101) 103)
  have u39 := (R u103 Z1977 103)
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
  have u99 := (R u107 (R u103 (R u67 Z1828 67) 103) 107)
  have good : Claims4 f s37682 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R (R (R (R (R (R (R (R (R Z6267 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1067 u5 5) u53 53),Z1749,Z3260⟩,⟨⟨Z388,(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z388,Z388⟩,Z1234,Z2341,Z3384⟩,⟨⟨Z693,(R (R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z693,Z693⟩,Z1452,(R u114 Z2665 114),Z3578⟩,⟨Z808,Z1578,(R u114 Z2987 114),Z3811⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z172 67),(R u67 Z172 67)⟩,Z1146,(R (R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u39 39) u45 45) u53 53),Z3277⟩,⟨⟨Z473,(R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z473,Z473⟩,Z1250,(R (R (R Z2408 u39 39) u43 43) u45 45),Z3432⟩,⟨⟨Z716,(R (R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z716,Z716⟩,Z1503,(R (R Z2756 u50 50) u53 53),Z3647⟩,⟨Z824,Z1603,(R (R Z3074 u28 28) u52 52),Z3854⟩⟩,⟨⟨⟨Z263,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z263,Z263⟩,Z1197,(R u103 Z2063 103),Z3299⟩,⟨⟨(R u67 Z546 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6410 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u67 Z546 67),(R u67 Z546 67)⟩,Z1354,(R (R Z2460 u40 40) u44 44),Z3508⟩,⟨⟨Z744,(R (R (R (R (R (R (R (R (R (R (R (R Z6503 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z744,Z744⟩,Z1530,(R (R Z2835 u115 115) u117 117),Z3677⟩,⟨(R u114 Z924 114),Z1640,Z3103,(R (R Z3995 u66 66) u115 115)⟩⟩,⟨⟨⟨Z334,(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z334,Z334⟩,Z1213,(R u107 (R u105 Z2197 105) 107),Z3319⟩,⟨⟨Z608,(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z608,Z608⟩,Z1407,(R u114 (R u113 Z2551 113) 114),Z3540⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z787,Z787⟩,Z1556,Z2886,Z3758⟩,⟨(R (R Z1012 u4 4) u52 52),Z1665,Z3207,(R (R Z4222 u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6274 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1095,Z1837,Z3265⟩,⟨⟨Z397,(R (R (R (R (R (R (R (R (R (R (R (R Z6373 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z397,Z397⟩,Z1238,Z2345,Z3392⟩,⟨⟨Z698,(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z698,Z698⟩,Z1456,(R u114 Z2669 114),Z3593⟩,⟨Z812,Z1582,Z3004,Z3818⟩⟩,⟨⟨⟨(R u67 Z176 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),(R u67 Z176 67),(R u67 Z176 67)⟩,Z1169,(R u37 Z1932 37),Z3281⟩,⟨⟨Z477,(R (R (R (R (R (R (R (R (R (R (R (R Z6393 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z477,Z477⟩,Z1255,(R u103 Z2416 103),Z3437⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z721,Z721⟩,Z1507,(R u114 Z2778 114),Z3653⟩,⟨(R u49 (R u1 Z846 1) 49),Z1607,(R (R (R Z3078 u28 28) u44 44) u52 52),Z3861⟩⟩,⟨⟨⟨Z267,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z267,Z267⟩,Z1201,Z2073,Z3303⟩,⟨⟨(R u107 (R u67 Z556 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z556 67) 107),(R u107 (R u67 Z556 67) 107)⟩,Z1358,Z2478,Z3514⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R (R Z6508 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z775,Z775⟩,Z1534,(R Z2862 u52 52),Z3703⟩,⟨Z941,Z1649,Z3135,(R (R Z4073 u66 66) u115 115)⟩⟩,⟨⟨⟨(R u103 (R u67 Z344 67) 103),(R (R (R (R (R (R (R (R (R (R (R (R Z6354 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),(R u103 (R u67 Z344 67) 103),(R u103 (R u67 Z344 67) 103)⟩,Z1217,(R u107 (R u105 Z2212 105) 107),Z3330⟩,⟨⟨Z614,(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z614,Z614⟩,Z1440,(R u114 (R u113 Z2555 113) 114),Z3546⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R (R Z6548 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z791,Z791⟩,Z1560,Z2890,Z3762⟩,⟨Z1016,Z1670,Z3211,(R (R Z5837 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u4 4),(R (R (R (R (R (R (R (R (R (R (R (R Z6278 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z61 u4 4),(R Z61 u4 4)⟩,Z1120,(R (R (R Z1861 u4 4) u44 44) u52 52),Z3269⟩,⟨⟨Z402,(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z402,Z402⟩,Z1242,Z2349,Z3397⟩,⟨⟨Z706,(R (R (R (R (R (R (R (R (R (R (R Z6464 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z706,Z706⟩,Z1460,Z2673,Z3615⟩,⟨Z816,Z1589,(R u107 Z3031 107),Z3828⟩⟩,⟨⟨⟨Z187,(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z187,Z187⟩,Z1175,(R u103 (R u101 Z2005 101) 103),Z3291⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u107 (R u103 Z2426 103) 107),Z3454⟩,⟨⟨Z730,(R (R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z730,Z730⟩,Z1514,Z2794,Z3660⟩,⟨Z894,Z1614,Z3087,Z3866⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R (R (R (R (R (R (R (R (R (R Z6340 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,Z1205,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u43 43) u45 45) u57 57),Z3307⟩,⟨⟨(R (R Z586 u4 4) u28 28),(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z586 u4 4) u28 28),(R (R Z586 u4 4) u28 28)⟩,(R Z1381 u28 28),Z2484,Z3528⟩,⟨⟨Z779,(R (R (R (R (R (R (R (R (R (R (R (R Z6523 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z779,Z779⟩,Z1538,(R (R Z2866 u40 40) u52 52),Z3710⟩,⟨(R u67 Z968 67),Z1656,Z3158,(R (R Z4135 u66 66) u115 115)⟩⟩,⟨⟨⟨Z356,(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z356,Z356⟩,Z1221,(R u107 Z2256 107),Z3334⟩,⟨⟨Z618,(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z618,Z618⟩,Z1444,(R u114 Z2574 114),Z3564⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z795,Z795⟩,Z1564,Z2958,Z3769⟩,⟨Z1036,Z1674,Z3233,(R (R (R (R (R (R (R (R (R (R (R (R Z6258 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1142,(R Z1885 u99 99),Z3273⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,Z1246,(R (R (R Z2380 u102 102) u106 106) u109 109),Z3425⟩,⟨⟨Z711,(R (R (R (R (R (R (R (R (R (R (R Z6470 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z711,Z711⟩,Z1487,Z2748,Z3619⟩,⟨Z820,Z1599,(R (R Z3047 u115 115) u121 121),Z3832⟩⟩,⟨⟨⟨Z259,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z259,Z259⟩,Z1185,(R u103 (R u101 Z2019 101) 103),Z3295⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,(R Z1329 u28 28),(R (R Z2456 u40 40) u44 44),Z3460⟩,⟨⟨Z739,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z739,Z739⟩,Z1522,(R u103 Z2821 103),Z3670⟩,⟨(R Z905 u50 50),Z1618,Z3099,Z3880⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u39 39),(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z326 u3 3) u5 5) u39 39),(R (R (R Z326 u3 3) u5 5) u39 39)⟩,Z1209,(R u41 Z2125 41),Z3311⟩,⟨⟨(R (R (R Z590 u4 4) u28 28) u44 44),(R (R (R (R (R (R (R (R (R (R (R (R Z6426 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z590 u4 4) u28 28) u44 44),(R (R (R Z590 u4 4) u28 28) u44 44)⟩,Z1386,(R u49 Z2498 49),Z3534⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R (R Z6535 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z783,Z783⟩,Z1548,Z2875,Z3752⟩,⟨Z989,Z1660,Z3194,(R (R (R Z4181 u66 66) u102 102) u115 115)⟩⟩,⟨⟨⟨(R (R Z376 u4 4) u40 40),(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,Z1230,Z2268,Z3338⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1448,(R u49 Z2589 49),Z3572⟩,⟨Z804,Z1574,(R (R Z2968 u50 50) u57 57),Z3784⟩,⟨Z1040,Z1731,Z3242,(R (R (R (R (R (R (R (R (R (R (R (R Z6262 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6268 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,Z1070,(R (R (R (R Z1779 u66 66) u97 97) u102 102) u106 106),Z3261⟩,⟨⟨Z392,(R (R (R (R (R (R (R (R (R (R (R Z6370 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z392,Z392⟩,Z1235,Z2342,Z3385⟩,⟨⟨Z694,(R (R (R (R (R (R (R (R (R (R (R (R Z6455 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z694,Z694⟩,Z1453,(R u114 Z2666 114),Z3579⟩,⟨Z809,Z1579,(R u114 Z2990 114),Z3813⟩⟩,⟨⟨⟨(R u67 Z173 67),(R (R (R (R (R (R (R (R (R (R (R Z6310 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z173 67),(R u67 Z173 67)⟩,Z1147,(R u37 Z1929 37),Z3278⟩,⟨⟨Z474,(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z474,Z474⟩,Z1251,(R u107 (R u103 Z2413 103) 107),Z3433⟩,⟨⟨Z718,(R (R (R (R (R (R (R (R (R (R (R (R Z6480 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z718,Z718⟩,Z1504,(R (R Z2759 u50 50) u53 53),Z3649⟩,⟨Z826,Z1604,(R (R Z3075 u28 28) u44 44),Z3858⟩⟩,⟨⟨⟨Z264,(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z264,Z264⟩,Z1198,(R u103 Z2064 103),Z3300⟩,⟨⟨(R u107 (R u67 Z547 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z547 67) 107),(R u107 (R u67 Z547 67) 107)⟩,Z1355,(R (R Z2461 u40 40) u44 44),Z3509⟩,⟨⟨Z747,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6505 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u115 115) u117 117) u121 121),Z747,Z747⟩,Z1531,Z2840,Z3679⟩,⟨(R u114 Z927 114),(R Z1646 u28 28),Z3104,(R (R Z4016 u66 66) u115 115)⟩⟩,⟨⟨⟨(R u103 Z335 103),(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1214,(R u107 (R u105 Z2199 105) 107),Z3321⟩,⟨⟨Z610,(R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z610,Z610⟩,Z1410,(R u114 (R u113 Z2552 113) 114),Z3542⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R (R Z6545 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z788,Z788⟩,Z1557,Z2887,Z3759⟩,⟨(R (R (R Z1013 u4 4) u28 28) u52 52),Z1667,Z3208,(R (R Z4223 u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R (R (R (R (R (R (R (R (R (R Z6275 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1116,(R (R (R Z1858 u40 40) u44 44) u52 52),Z3266⟩,⟨⟨Z399,(R (R (R (R (R (R (R (R (R (R (R (R Z6375 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z399,Z399⟩,Z1239,Z2346,Z3393⟩,⟨⟨Z701,(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z701,Z701⟩,Z1457,(R u114 Z2670 114),Z3604⟩,⟨Z813,Z1584,Z3006,Z3823⟩⟩,⟨⟨⟨(R u67 Z177 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6315 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u67 Z177 67),(R u67 Z177 67)⟩,Z1170,(R u37 Z1933 37),Z3282⟩,⟨⟨Z479,(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z479,Z479⟩,(R (R Z1279 u9 9) u57 57),(R u103 Z2417 103),Z3439⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,Z1508,(R (R Z2784 u102 102) u117 117),Z3654⟩,⟨(R u49 (R u1 Z849 1) 49),Z1608,Z3082,Z3862⟩⟩,⟨⟨⟨Z287,(R (R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z287,Z287⟩,Z1202,Z2075,Z3304⟩,⟨⟨(R u107 Z557 107),(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1359,Z2480,Z3515⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R (R Z6509 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z776,Z776⟩,Z1535,(R (R Z2863 u40 40) u52 52),Z3704⟩,⟨Z943,(R Z1650 u28 28),(R (R (R Z3152 u109 109) u117 117) u121 121),(R (R Z4090 u66 66) u115 115)⟩⟩,⟨⟨⟨(R u103 (R u67 Z345 67) 103),(R (R (R (R (R (R (R (R (R (R (R (R Z6356 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u103 (R u67 Z345 67) 103),(R u103 (R u67 Z345 67) 103)⟩,Z1218,(R u107 (R Z2221 u99 99) 107),Z3331⟩,⟨⟨Z615,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z615,Z615⟩,Z1441,(R u114 (R u113 Z2556 113) 114),Z3559⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z792,Z792⟩,Z1561,Z2891,Z3763⟩,⟨Z1020,Z1671,Z3225,(R Z6198 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1121,(R (R (R (R Z1862 u4 4) u40 40) u44 44) u52 52),Z3270⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z403,Z403⟩,Z1243,Z2371,Z3399⟩,⟨⟨Z708,(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z708,Z708⟩,Z1462,Z2674,Z3616⟩,⟨Z817,Z1590,Z3032,Z3829⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1178,(R u103 (R u101 Z2006 101) 103),Z3292⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u107 Z2427 107),Z3455⟩,⟨⟨Z731,(R (R (R (R (R (R (R (R (R (R (R (R Z6491 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z731,Z731⟩,Z1519,Z2796,Z3663⟩,⟨Z895,Z1615,Z3091,Z3868⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z300,Z300⟩,Z1206,(R u41 Z2122 41),Z3308⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,(R Z1382 u28 28),Z2485,Z3530⟩,⟨⟨Z780,(R (R (R (R (R (R (R (R (R (R (R (R Z6524 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z780,Z780⟩,Z1541,Z2870,Z3712⟩,⟨(R u67 Z970 67),Z1657,Z3179,(R (R Z4148 u66 66) u115 115)⟩⟩,⟨⟨⟨Z361,(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z361,Z361⟩,Z1225,(R u107 Z2257 107),Z3335⟩,⟨⟨Z621,(R (R (R (R (R (R (R (R (R (R (R (R Z6445 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z621,Z621⟩,Z1445,(R u49 Z2586 49),Z3566⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z796,Z796⟩,Z1565,Z2959,Z3771⟩,⟨Z1037,Z1675,Z3234,(R (R (R (R (R (R (R (R (R (R (R (R Z6259 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1143,(R Z1886 u99 99),Z3274⟩,⟨⟨Z470,(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z470,Z470⟩,Z1247,Z2382,Z3427⟩,⟨⟨Z712,(R (R (R (R (R (R (R (R (R (R (R Z6473 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z712,Z712⟩,Z1489,Z2749,Z3620⟩,⟨Z821,Z1600,Z3052,Z3842⟩⟩,⟨⟨⟨Z260,(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z260,Z260⟩,Z1187,(R u103 (R Z2028 u99 99) 103),Z3296⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,(R Z1331 u28 28),(R (R Z2457 u40 40) u44 44),Z3475⟩,⟨⟨Z741,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z741,Z741⟩,Z1524,Z2822,Z3672⟩,⟨(R Z908 u50 50),Z1620,Z3100,Z3881⟩⟩,⟨⟨⟨(R u67 Z331 67),(R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z331 67),(R u67 Z331 67)⟩,Z1210,(R u41 Z2126 41),Z3313⟩,⟨⟨(R (R (R Z591 u4 4) u28 28) u44 44),(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z591 u4 4) u28 28) u44 44),(R (R (R Z591 u4 4) u28 28) u44 44)⟩,Z1393,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u53 53) u57 57),Z3536⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z784,Z784⟩,Z1550,Z2881,Z3753⟩,⟨Z990,Z1662,Z3199,(R (R (R Z4198 u66 66) u106 106) u115 115)⟩⟩,⟨⟨⟨(R Z377 u40 40),(R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z377 u40 40),(R Z377 u40 40)⟩,Z1231,(R Z2275 u106 106),Z3339⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1449,(R u49 Z2590 49),Z3574⟩,⟨Z805,Z1575,(R (R Z2971 u50 50) u57 57),Z3787⟩,⟨Z1041,Z1742,Z3244,(R (R (R (R (R (R (R (R (R (R (R (R Z6263 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z40 1),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6270 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R Z1806 u3 3) u33 33) u39 39) u43 43),Z3262⟩,⟨⟨Z394,(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z394,Z394⟩,Z1236,Z2343,Z3386⟩,⟨⟨Z695,(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z695,Z695⟩,Z1454,(R u114 Z2667 114),Z3589⟩,⟨Z810,Z1580,(R (R Z2995 u106 106) u121 121),Z3814⟩⟩,⟨⟨⟨(R u67 Z174 67),(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z174 67),(R u67 Z174 67)⟩,Z1148,(R u37 Z1930 37),Z3279⟩,⟨⟨Z475,(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z475,Z475⟩,Z1252,(R u107 Z2414 107),Z3434⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z719,Z719⟩,Z1505,(R u114 Z2771 114),Z3651⟩,⟨Z829,Z1605,(R (R (R Z3076 u28 28) u44 44) u52 52),Z3859⟩⟩,⟨⟨⟨Z265,(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z265,Z265⟩,Z1199,(R u103 Z2065 103),Z3301⟩,⟨⟨(R u107 Z548 107),(R (R (R (R (R (R (R (R (R (R (R (R Z6414 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1356,Z2472,Z3510⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z772,Z772⟩,Z1532,Z2855,Z3699⟩,⟨(R (R Z930 u66 66) u81 81),(R Z1647 u28 28),Z3105,(R (R Z4036 u66 66) u115 115)⟩⟩,⟨⟨⟨(R u103 Z336 103),(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1215,(R u107 (R u105 Z2200 105) 107),Z3323⟩,⟨⟨Z612,(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z612,Z612⟩,Z1411,(R u114 (R u113 Z2553 113) 114),Z3543⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R (R Z6546 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z789,Z789⟩,Z1558,Z2888,Z3760⟩,⟨(R (R (R Z1014 u4 4) u28 28) u52 52),Z1668,Z3209,(R (R Z4224 u66 66) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R (R (R (R (R (R (R (R (R (R Z6276 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1117,(R (R (R Z1859 u4 4) u40 40) u44 44),Z3267⟩,⟨⟨Z400,(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z400,Z400⟩,Z1240,Z2347,Z3394⟩,⟨⟨Z702,(R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z702,Z702⟩,Z1458,Z2671,Z3613⟩,⟨Z814,Z1585,Z3008,Z3826⟩⟩,⟨⟨⟨Z184,(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z184,Z184⟩,Z1171,(R u37 Z1934 37),Z3283⟩,⟨⟨Z497,(R (R (R (R (R (R (R (R (R (R (R (R Z6397 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z497,Z497⟩,Z1281,Z2418,Z3445⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z724,Z724⟩,Z1510,Z2787,Z3656⟩,⟨(R u49 (R u1 Z850 1) 49),Z1612,Z3083,Z3863⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R (R (R (R (R (R (R (R (R (R Z6336 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,Z1203,Z2076,Z3305⟩,⟨⟨(R u107 (R u67 Z558 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z558 67) 107),(R u107 (R u67 Z558 67) 107)⟩,Z1360,Z2482,Z3522⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R (R Z6520 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z777,Z777⟩,Z1536,(R Z2864 u40 40),Z3706⟩,⟨Z945,(R Z1651 u28 28),(R (R (R Z3156 u109 109) u117 117) u121 121),(R (R Z4106 u66 66) u115 115)⟩⟩,⟨⟨⟨(R u103 Z346 103),(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1219,(R u107 Z2254 107),Z3332⟩,⟨⟨Z616,(R (R (R (R (R (R (R (R (R (R (R (R Z6439 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z616,Z616⟩,Z1442,(R u114 (R u113 Z2557 113) 114),Z3560⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z793,Z793⟩,Z1562,Z2892,Z3764⟩,⟨Z1026,Z1672,Z3228,(R (R (R (R (R (R (R (R (R (R (R (R Z6256 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1129,(R (R (R (R Z1863 u4 4) u40 40) u44 44) u52 52),Z3271⟩,⟨⟨Z404,(R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z404,Z404⟩,Z1244,(R (R (R Z2376 u102 102) u106 106) u109 109),Z3422⟩,⟨⟨Z709,(R (R (R (R (R (R (R (R (R (R (R (R Z6466 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z709,Z709⟩,Z1471,(R Z2679 u115 115),Z3617⟩,⟨Z818,Z1591,(R u107 Z3035 107),Z3830⟩⟩,⟨⟨⟨Z247,(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z247,Z247⟩,Z1179,(R u103 (R u101 Z2007 101) 103),Z3293⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z512,Z512⟩,Z1307,(R u103 Z2428 103),Z3456⟩,⟨⟨Z736,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z736,Z736⟩,Z1520,Z2805,Z3665⟩,⟨Z897,Z1616,Z3094,Z3875⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z308,Z308⟩,Z1207,(R u41 Z2123 41),Z3309⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z1383 u28 28),Z2486,Z3531⟩,⟨⟨Z781,(R (R (R (R (R (R (R (R (R (R (R (R Z6525 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z781,Z781⟩,Z1546,Z2871,Z3713⟩,⟨(R u67 Z979 67),Z1658,Z3184,(R (R Z4160 u66 66) u115 115)⟩⟩,⟨⟨⟨(R Z374 u4 4),(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z374 u4 4),(R Z374 u4 4)⟩,Z1228,(R u107 Z2258 107),Z3336⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,Z1446,(R u49 Z2587 49),Z3568⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z797,Z797⟩,Z1572,Z2962,Z3773⟩,⟨Z1038,Z1676,Z3236,(R (R (R (R (R (R (R (R (R (R (R (R Z6260 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1144,(R Z1887 u99 99),Z3275⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z471,Z471⟩,Z1248,Z2392,Z3428⟩,⟨⟨Z714,(R (R (R (R (R (R (R (R (R (R (R Z6474 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z714,Z714⟩,Z1492,Z2750,Z3642⟩,⟨Z822,Z1601,Z3053,Z3848⟩⟩,⟨⟨⟨Z261,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z261,Z261⟩,Z1189,(R u103 Z2061 103),Z3297⟩,⟨⟨(R u67 Z543 67),(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z543 67),(R u67 Z543 67)⟩,(R Z1333 u28 28),(R Z2458 u44 44),Z3488⟩,⟨⟨Z742,(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z742,Z742⟩,Z1525,(R u103 Z2823 103),Z3674⟩,⟨Z920,Z1625,Z3101,Z3885⟩⟩,⟨⟨⟨(R u67 Z332 67),(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z332 67),(R u67 Z332 67)⟩,Z1211,(R u41 Z2127 41),Z3314⟩,⟨⟨Z597,(R (R (R (R (R (R (R (R (R (R (R (R Z6430 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z597,Z597⟩,Z1395,(R u114 (R u113 Z2549 113) 114),Z3538⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z785,Z785⟩,Z1554,Z2882,Z3755⟩,⟨(R (R Z1010 u4 4) u28 28),Z1663,Z3205,(R (R Z4211 u66 66) u115 115)⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u40 40),(R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,Z1232,Z2329,Z3341⟩,⟨⟨Z671,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z671,Z671⟩,Z1450,(R u49 Z2591 49),Z3575⟩,⟨Z806,Z1576,(R u114 Z2983 114),Z3789⟩,⟨Z1042,Z1744,Z3246,(R (R (R (R (R (R (R (R (R (R (R (R Z6264 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),(R (R (R (R (R (R (R (R (R (R (R (R Z6272 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R Z1810 u3 3) u33 33) u39 39) u43 43),Z3264⟩,⟨⟨Z396,(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z396,Z396⟩,Z1237,Z2344,Z3390⟩,⟨⟨Z697,(R (R (R (R (R (R (R (R (R (R (R (R Z6459 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z697,Z697⟩,Z1455,(R u114 Z2668 114),Z3591⟩,⟨Z811,Z1581,Z2999,Z3816⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z175 67),(R u67 Z175 67)⟩,Z1168,(R u37 Z1931 37),Z3280⟩,⟨⟨Z476,(R (R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z476,Z476⟩,Z1254,(R u107 Z2415 107),Z3436⟩,⟨⟨Z720,(R (R (R (R (R (R (R (R (R (R (R (R Z6484 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z720,Z720⟩,Z1506,(R u114 Z2773 114),Z3652⟩,⟨(R u49 (R u1 Z840 1) 49),Z1606,(R (R (R Z3077 u28 28) u44 44) u52 52),Z3860⟩⟩,⟨⟨⟨Z266,(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z266,Z266⟩,Z1200,(R u103 Z2066 103),Z3302⟩,⟨⟨(R u67 Z555 67),(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z555 67),(R u67 Z555 67)⟩,Z1357,Z2475,Z3512⟩,⟨⟨Z774,(R (R (R (R (R (R (R (R (R (R (R (R Z6507 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z774,Z774⟩,Z1533,(R (R Z2861 u40 40) u52 52),Z3701⟩,⟨Z936,(R Z1648 u28 28),Z3109,(R (R Z4055 u66 66) u115 115)⟩⟩,⟨⟨⟨(R u67 Z343 67),(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z343 67),(R u67 Z343 67)⟩,Z1216,(R u107 (R u105 Z2208 105) 107),Z3327⟩,⟨⟨Z613,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z613,Z613⟩,Z1412,(R u114 (R u113 Z2554 113) 114),Z3545⟩,⟨⟨Z790,(R (R (R (R (R (R (R (R (R (R (R (R Z6547 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z790,Z790⟩,Z1559,Z2889,Z3761⟩,⟨(R (R (R Z1015 u4 4) u28 28) u52 52),Z1669,Z3210,(R (R Z5641 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R (R (R (R (R (R (R (R (R (R Z6277 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1118,(R (R (R Z1860 u4 4) u40 40) u52 52),Z3268⟩,⟨⟨Z401,(R (R (R (R (R (R (R (R (R (R (R (R Z6379 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z401,Z401⟩,Z1241,Z2348,Z3395⟩,⟨⟨Z704,(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z704,Z704⟩,Z1459,Z2672,Z3614⟩,⟨Z815,Z1586,Z3017,Z3827⟩⟩,⟨⟨⟨Z186,(R (R (R (R (R (R (R (R (R (R (R (R Z6319 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z186,Z186⟩,Z1173,(R Z1950 u40 40),Z3284⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R Z507 u66 66) u73 73) u106 106)⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u107 (R u103 Z2425 103) 107),Z3452⟩,⟨⟨Z729,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z729,Z729⟩,Z1511,Z2792,Z3658⟩,⟨Z883,Z1613,Z3085,Z3864⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,Z1204,(R Z2082 u102 102),Z3306⟩,⟨⟨Z565,(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z565,Z565⟩,Z1379,Z2483,Z3527⟩,⟨⟨Z778,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6522 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),Z778,Z778⟩,Z1537,(R (R Z2865 u40 40) u52 52),Z3708⟩,⟨Z954,Z1653,(R (R (R Z3157 u109 109) u117 117) u121 121),(R (R Z4121 u66 66) u115 115)⟩⟩,⟨⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R (R Z6360 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z353,Z353⟩,Z1220,(R u107 Z2255 107),Z3333⟩,⟨⟨Z617,(R (R (R (R (R (R (R (R (R (R (R (R Z6441 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z617,Z617⟩,Z1443,(R u114 (R u113 Z2558 113) 114),Z3563⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z794,Z794⟩,Z1563,Z2946,Z3765⟩,⟨Z1035,Z1673,Z3232,(R (R (R (R (R (R (R (R (R (R (R (R Z6257 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1136,(R Z1884 u99 99),Z3272⟩,⟨⟨Z405,(R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z405,Z405⟩,Z1245,(R (R (R Z2377 u102 102) u106 106) u109 109),Z3424⟩,⟨⟨Z710,(R (R (R (R (R (R (R (R (R (R (R (R Z6468 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z710,Z710⟩,Z1473,Z2734,Z3618⟩,⟨Z819,Z1592,(R u107 Z3044 107),Z3831⟩⟩,⟨⟨⟨Z258,(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z258,Z258⟩,Z1183,(R u103 (R u101 Z2017 101) 103),Z3294⟩,⟨⟨Z518,(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z518,Z518⟩,(R Z1328 u28 28),Z2435,Z3458⟩,⟨⟨Z737,(R (R (R (R (R (R (R (R (R (R (R (R Z6495 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z737,Z737⟩,Z1521,(R (R Z2811 u39 39) u53 53),Z3668⟩,⟨Z900,Z1617,Z3097,Z3876⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u39 39),(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z322 u3 3) u5 5) u39 39),(R (R (R Z322 u3 3) u5 5) u39 39)⟩,Z1208,(R u41 Z2124 41),Z3310⟩,⟨⟨(R (R (R Z589 u4 4) u28 28) u44 44),(R (R (R (R (R (R (R (R (R (R (R (R Z6424 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),(R (R (R Z589 u4 4) u28 28) u44 44),(R (R (R Z589 u4 4) u28 28) u44 44)⟩,(R Z1385 u28 28),Z2487,Z3533⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R (R Z6526 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z782,Z782⟩,Z1547,Z2873,Z3715⟩,⟨(R (R Z984 u81 81) u115 115),Z1659,Z3190,(R (R Z4171 u66 66) u115 115)⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u40 40),(R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,Z1229,(R u107 Z2259 107),Z3337⟩,⟨⟨Z647,(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z647,Z647⟩,Z1447,(R u49 Z2588 49),Z3569⟩,⟨Z801,Z1573,Z2965,Z3774⟩,⟨Z1039,Z1677,Z3240,(R (R (R (R (R (R (R (R (R (R (R (R Z6261 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,Z1145,(R Z1888 u99 99),Z3276⟩,⟨⟨Z472,(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z472,Z472⟩,Z1249,(R (R (R Z2404 u39 39) u43 43) u45 45),Z3430⟩,⟨⟨Z715,(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z715,Z715⟩,Z1495,Z2754,Z3645⟩,⟨Z823,Z1602,(R (R Z3073 u44 44) u52 52),Z3849⟩⟩,⟨⟨⟨Z262,(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z262,Z262⟩,Z1195,(R u103 Z2062 103),Z3298⟩,⟨⟨(R u107 Z545 107),(R (R (R (R (R (R (R (R (R (R (R (R Z6408 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1339,(R Z2459 u40 40),Z3496⟩,⟨⟨Z743,(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z743,Z743⟩,Z1526,(R u103 Z2833 103),Z3675⟩,⟨(R u114 Z922 114),Z1629,Z3102,Z3886⟩⟩,⟨⟨⟨(R u103 (R u67 Z333 67) 103),(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u103 (R u67 Z333 67) 103),(R u103 (R u67 Z333 67) 103)⟩,Z1212,(R Z2143 u44 44),Z3317⟩,⟨⟨Z605,(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z605,Z605⟩,Z1404,(R u114 (R u113 Z2550 113) 114),Z3539⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z786,Z786⟩,Z1555,Z2885,Z3756⟩,⟨(R (R Z1011 u28 28) u52 52),Z1664,Z3206,(R (R Z4221 u66 66) u115 115)⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u40 40),(R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,Z1233,Z2340,Z3382⟩,⟨⟨Z692,(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z692,Z692⟩,Z1451,(R Z2600 u52 52),Z3577⟩,⟨Z807,Z1577,Z2985,Z3810⟩,⟨Z1044,Z1746,Z3258,(R (R (R (R (R (R (R (R (R (R (R (R Z6266 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37682 ok37682)
