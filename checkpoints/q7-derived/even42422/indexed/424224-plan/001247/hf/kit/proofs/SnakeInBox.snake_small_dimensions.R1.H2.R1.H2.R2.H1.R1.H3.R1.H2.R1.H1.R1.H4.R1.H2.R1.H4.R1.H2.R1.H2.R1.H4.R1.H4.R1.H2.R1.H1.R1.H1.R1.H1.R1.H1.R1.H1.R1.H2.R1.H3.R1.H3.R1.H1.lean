import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s24500 : Store4 := (node (node (node (node (node (node (lf 72329) (lf 11976546212880) (lf 72329) (lf 72329)) (lf 8386960926004366) (lf 29663817) (lf 128635)) (node (node (lf 23529857679) (lf 17488603052146) (lf 23529857679) (lf 23529857679)) (lf 5588619561984091174) (lf 13042495001) (lf 34560406209)) (node (lf 7612489329617032) (lf 8740170269) (lf 6345578553394896928) (lf 220469)) (node (lf 30249665181) (lf 5769115597495361568) (lf 6633810031208865840) (lf 218023))) (node (node (node (lf 19983) (lf 17338278667292) (lf 19983) (lf 19983)) (lf 15179471401) (lf 32405562057) (lf 8918858818762940)) (node (lf 7330465535302796) (lf 8739122729) (lf 33479307991) (lf 222127)) (node (lf 5155429569598860302) (lf 34007775917) (lf 122535) (lf 222127)) (node (lf 14438951) (lf 55939781) (lf 16808995381) (lf 212349))) (node (node (node (lf 9808654857) (lf 13767279153198) (lf 9808654857) (lf 9808654857)) (lf 32397157039) (lf 24422933) (lf 17347443321)) (node (lf 55917205) (lf 5624718383880622104) (lf 16802691669) (lf 206103)) (node (lf 4437324305) (lf 8471211551) (lf 63296169) (lf 197971)) (node (lf 24876765863) (lf 5912387942937561096) (lf 13167217500269622) (lf 28495095836))) (node (node (node (lf 41230989) (lf 17069305291848) (lf 41230989) (lf 41230989)) (lf 48851123) (lf 24948247) (lf 17345864289)) (node (lf 28904865431) (lf 33468803737) (lf 33342047) (lf 216361)) (node (lf 5191526742227955728) (lf 34276212383) (lf 33885903532) (lf 220075)) (node (lf 14641550885) (lf 121565) (lf 16267915833) (lf 28771396666)))) (node (node (node (node (lf 76429) (lf 15412520075280) (lf 76429) (lf 76429)) (lf 6589012521) (lf 29663761) (lf 66713274)) (node (lf 74257) (lf 5588619561848556566) (lf 13042494025) (lf 34559353569)) (node (lf 7926987291) (lf 16794286621) (lf 7931769028452512) (lf 217399)) (node (lf 30249665169) (lf 25952608929) (lf 9023792654438608) (lf 205175))) (node (node (node (lf 36391) (lf 12392084301864) (lf 36391) (lf 36391)) (lf 8737018385) (lf 44629) (lf 6886012574028586046)) (node (lf 7121154581) (lf 16255315497) (lf 33477209753) (lf 216327)) (node (lf 29972840079) (lf 34006719133) (lf 16936996015270) (lf 209221)) (node (lf 48059047) (lf 101959) (lf 33484548789) (lf 219517))) (node (node (node (lf 44380809) (lf 13768084459572) (lf 44380809) (lf 44380809)) (lf 32392960681) (lf 6128983214411515924) (lf 17347441265)) (node (lf 77335) (lf 33468804789) (lf 59095765) (lf 217369)) (node (lf 13027786257) (lf 17062194735) (lf 33483510473) (lf 214359)) (node (lf 8175442375036068) (lf 7614145052117128) (lf 34290921143) (lf 28498241576))) (node (node (node (lf 45431437) (lf 17483234337876) (lf 45431437) (lf 45431437)) (lf 5552520258781471764) (lf 56995527) (lf 34560932601)) (node (lf 78361) (lf 33468797593) (lf 24948255) (lf 212269)) (node (lf 30241275549) (lf 34275686063) (lf 29679151) (lf 204131)) (node (lf 5408123594653059084) (lf 41543) (lf 6777679273082794040) (lf 28775066696)))) (node (node (node (node (lf 101013) (lf 13764326363160) (lf 101013) (lf 101013)) (lf 8737021481) (lf 15192072721) (lf 6849983639570135100)) (node (lf 4902734447180520460) (lf 8668024526163094) (lf 11967697433) (lf 9059872261914816)) (node (lf 12489864725) (lf 16793229853) (lf 9022690721636512) (lf 212283)) (node (lf 39205230629) (lf 9020487664496816) (lf 9023792653377712) (lf 215971))) (node (node (node (lf 10756617) (lf 44098600) (lf 10756617) (lf 10756617)) (lf 23802501801) (lf 110293) (lf 6885977045520137278)) (node (lf 18977863514133) (lf 16257413685) (lf 33477208777) (lf 211217)) (node (lf 7821947101064334) (lf 8740697631) (lf 15194165801) (lf 218441)) (node (lf 14105727527) (lf 44615) (lf 33350330548) (lf 215423))) (node (node (node (lf 27022140041) (lf 47768630) (lf 27022140041) (lf 27022140041)) (lf 32397157033) (lf 64338645) (lf 17347437121)) (node (lf 11691373079) (lf 24878338713) (lf 59095709) (lf 217375)) (node (lf 13027785241) (lf 25954186927) (lf 17074703667368) (lf 205145)) (node (lf 8175442375035016) (lf 8177645701662856) (lf 66973399) (lf 28499814446))) (node (node (node (lf 8719) (lf 17484844950624) (lf 8719) (lf 8719)) (lf 32931932851) (lf 64863959) (lf 34560930545)) (node (lf 5047130009783248904) (lf 16525325875) (lf 34284617375) (lf 216367)) (node (lf 25946308241) (lf 34275683999) (lf 63299247) (lf 207213)) (node (lf 8315629705185420) (lf 48711) (lf 34559355577) (lf 33878505556)))) (node (node (node (node (lf 11785) (lf 11565839962140) (lf 11785) (lf 11785)) (lf 15183667759) (lf 54891153) (lf 34022996669)) (node (lf 23798817417) (lf 8739122741) (lf 16265818649) (lf 213919)) (node (lf 7753502233798796) (lf 25953659565) (lf 119495) (lf 215361)) (node (lf 47536805) (lf 9020487395008672) (lf 63091) (lf 199555))) (node (node (node (lf 19157513) (lf 14591644444716) (lf 19157513) (lf 19157513)) (lf 25950510761) (lf 23374405) (lf 9024756338244798)) (node (lf 47526549) (lf 8739115545) (lf 33479307929) (lf 218385)) (node (lf 4437326361) (lf 8740691487) (lf 24754071572520) (lf 216399)) (node (lf 5335924987307509768) (lf 14116233801) (lf 17077431863) (lf 28491950096))) (node (node (node (lf 35981899789) (lf 14595402541128) (lf 35981899789) (lf 35981899789)) (lf 8457467243092112) (lf 110167) (lf 17346916929)) (node (lf 9787172571328535) (lf 25952610969) (lf 34015128221) (lf 208167)) (node (lf 8732815889) (lf 25954184863) (lf 66446061) (lf 213345)) (node (lf 25144679083) (lf 107149) (lf 17488097946806) (lf 28769823796))) (node (node (node (lf 12336655) (lf 66649202) (lf 12336655) (lf 12336655)) (lf 32931932837) (lf 8670640305179798) (lf 34560926401)) (node (lf 5047131659991001096) (lf 33738290859) (lf 115297) (lf 212277)) (node (lf 25946307225) (lf 5769115597764849712) (lf 15195755089) (lf 211313)) (node (lf 5444221935647476750) (lf 56847) (lf 9024343486083256) (lf 33342156886))))) (node (node (node (node (node (lf 76425) (lf 12388863076368) (lf 76425) (lf 76425)) (lf 8386960926002318) (lf 21271057) (lf 25992905942074)) (node (lf 41492623) (lf 5588619561984091158) (lf 16263720521) (lf 34560402145)) (node (lf 7612490269928584) (lf 16794286645) (lf 6345578553393848352) (lf 210231)) (node (lf 25946305169) (lf 25954185889) (lf 6633810030940430384) (lf 219505))) (node (node (node (lf 36367) (lf 17475718145052) (lf 36367) (lf 36367)) (lf 8737020433) (lf 32401363601) (lf 9024618093459644)) (node (lf 7330465535302792) (lf 8739122713) (lf 30255984281) (lf 210183)) (node (lf 21650812559) (lf 34007775901) (lf 126663) (lf 198981)) (node (lf 14442023) (lf 103109) (lf 16271059509) (lf 213919))) (node (node (node (lf 40182409) (lf 45671470) (lf 40182409) (lf 40182409)) (lf 32392961681) (lf 30714437) (lf 17347443313)) (node (lf 28635904661) (lf 25952612021) (lf 13043542557) (lf 211225)) (node (lf 8732818969) (lf 17062196791) (lf 65393353) (lf 205139)) (node (lf 24876765861) (lf 5912387943877872648) (lf 13167629817130038) (lf 28763532316))) (node (node (node (lf 45431437) (lf 17344184247368) (lf 45431437) (lf 45431437)) (lf 92725) (lf 31239703) (lf 17345864257)) (node (lf 24469123223) (lf 25952604825) (lf 25476639) (lf 219433)) (node (lf 21650815641) (lf 25684700847) (lf 122479) (lf 221537)) (node (lf 14641547789) (lf 113293) (lf 6777925770117435480) (lf 28504533056)))) (node (node (node (node (lf 84621) (lf 37807120) (lf 84621) (lf 84621)) (lf 8737021485) (lf 15192072777) (lf 16809515581)) (node (lf 4901607445747996680) (lf 6697699689188502) (lf 16265818709) (lf 34559353537)) (node (lf 25140476571) (lf 8201198109) (lf 9022690991124640) (lf 219447)) (node (lf 7894515137982608) (lf 34544644785) (lf 9023792654438576) (lf 211321))) (node (node (node (lf 9223120956693512) (lf 12529523256360) (lf 9223120956693512) (lf 9223120956693512)) (lf 15183667753) (lf 58965) (lf 6886012574028577854)) (node (lf 11416121877) (lf 16255315481) (lf 30255983305) (lf 218375)) (node (lf 29972313751) (lf 8879681321920684) (lf 119401) (lf 211273)) (node (lf 48062119) (lf 22843975) (lf 34021419701) (lf 210303))) (node (node (node (lf 52769417) (lf 47244340) (lf 52769417) (lf 52769417)) (lf 32397157037) (lf 58045141) (lf 17347441249)) (node (lf 8139287) (lf 25952612009) (lf 34016180949) (lf 218393)) (node (lf 13036175903) (lf 17062194719) (lf 33483510441) (lf 217431)) (node (lf 8174891678910600) (lf 8177095005538440) (lf 65400535) (lf 28766678056))) (node (node (node (lf 73231) (lf 56157270) (lf 73231) (lf 73231)) (lf 5552519983500118036) (lf 64860887) (lf 34560932593)) (node (lf 7659074071) (lf 6768137019150488) (lf 33340959) (lf 216365)) (node (lf 21650813585) (lf 34275686047) (lf 33349167) (lf 207203)) (node (lf 31855040165) (lf 48721) (lf 6777925770114281528) (lf 30120394836)))) (node (node (node (node (lf 101029) (lf 14588960090136) (lf 101029) (lf 101029)) (lf 6589010449) (lf 11829658509414416) (lf 6849983639568037948)) (node (lf 4902734447180520456) (lf 8668436978551958) (lf 16263719449) (lf 9059872259817664)) (node (lf 8195947029) (lf 25953662645) (lf 181362) (lf 209815)) (node (lf 24338846373) (lf 9020487664496800) (lf 9023792384942256) (lf 217465))) (node (node (node (lf 19145225) (lf 16515252936744) (lf 19145225) (lf 19145225)) (lf 25950510765) (lf 109780) (lf 9024756340350174)) (node (lf 41235093) (lf 7664325145) (lf 29181186713) (lf 213265)) (node (lf 7824008820896918) (lf 8740695599) (lf 16267907625) (lf 221513)) (node (lf 5334235587691431944) (lf 56464071) (lf 33887201460) (lf 217471))) (node (node (node (lf 13766483845257) (lf 17479207806006) (lf 13766483845257) (lf 13766483845257)) (lf 32392958609) (lf 64334533) (lf 17347428929)) (node (lf 14433815) (lf 33468804777) (lf 34016180893) (lf 218399)) (node (lf 8732817937) (lf 25954186911) (lf 121453) (lf 206173)) (node (lf 87595) (lf 107205) (lf 66973367) (lf 28768250926))) (node (node (node (lf 6316368399) (lf 62973040) (lf 6316368399) (lf 6316368399)) (lf 32932981427) (lf 58568343) (lf 34560930529)) (node (lf 5047131659991002132) (lf 5660817756472759322) (lf 34284088991) (lf 219439)) (node (lf 30241275537) (lf 34275679903) (lf 34288819887) (lf 197999)) (node (lf 8316454742348940) (lf 56903) (lf 34559341241) (lf 34146942036)))) (node (node (node (node (lf 19977) (lf 11978156825628) (lf 19977) (lf 19977)) (lf 15179472401) (lf 63292113) (lf 34560404205)) (node (lf 6203464102779016) (lf 7664855593) (lf 16263713305) (lf 215971)) (node (lf 7753502637238412) (lf 25953659549) (lf 119463) (lf 217409)) (node (lf 24204365989) (lf 100933) (lf 58931) (lf 201607))) (node (node (node (lf 5509489161) (lf 45147180) (lf 5509489161) (lf 5509489161)) (lf 23802499729) (lf 23374357) (lf 9024755801373886)) (node (lf 55915157) (lf 16257413673) (lf 8741146622267544) (lf 220433)) (node (lf 4437326353) (lf 17062723119) (lf 24755145314344) (lf 218447)) (node (lf 5335924988247821320) (lf 5912387943877872708) (lf 16271584823) (lf 28760386576))) (node (node (node (lf 41230989) (lf 15420036268104) (lf 41230989) (lf 41230989)) (lf 21043475933235) (lf 23375431) (lf 17346912865)) (node (lf 24603603607) (lf 33470902965) (lf 66435741) (lf 211241)) (node (lf 13027783185) (lf 34276212407) (lf 34020383405) (lf 215393)) (node (lf 48847019) (lf 113349) (lf 127609) (lf 28501911606))) (node (node (node (lf 15887) (lf 17074674001008) (lf 15887) (lf 15887)) (lf 32931932821) (lf 111193) (lf 34560918209)) (node (lf 6484940155332744) (lf 33737762475) (lf 6345578553394901072) (lf 214325)) (node (lf 30241274521) (lf 5769115597764849696) (lf 6633810031209926704) (lf 213361)) (node (lf 5444222897855679502) (lf 11759152057584654) (lf 8777846451450040) (lf 33879029846))))) (node (node (node (node (node (lf 84617) (lf 13763252621328) (lf 84617) (lf 84617)) (lf 8386960790473870) (lf 29672017) (lf 34291971771)) (node (lf 45686927) (lf 5588619149531696150) (lf 11968221721) (lf 34560402113)) (node (lf 7612490269927560) (lf 8740166173) (lf 6345578553125412896) (lf 213303)) (node (lf 30241272465) (lf 25954181793) (lf 34557254377) (lf 221553))) (node (node (node (lf 19991) (lf 41477150) (lf 19991) (lf 19991)) (lf 15183667757) (lf 32405562001) (lf 130687)) (node (lf 7330465535301768) (lf 16257413687) (lf 33477209801) (lf 211867)) (node (lf 29972840087) (lf 34006723245) (lf 126631) (lf 204101)) (node (lf 20210785996839) (lf 55939781) (lf 34022484693) (lf 215421))) (node (node (node (lf 44376713) (lf 16516058243118) (lf 44376713) (lf 44376713)) (lf 25950509737) (lf 22317589) (lf 17347443297)) (node (lf 55929493) (lf 24878344873) (lf 16802691613) (lf 213273)) (node (lf 13027786265) (lf 17062196767) (lf 65393321) (lf 212309)) (node (lf 24876765833) (lf 5912387943877871624) (lf 66974455) (lf 28495620126))) (node (node (node (lf 80525) (lf 17481623725128) (lf 80525) (lf 80525)) (lf 7126927893) (lf 6165082517614136342) (lf 17345856065)) (node (lf 28764090519) (lf 33470902953) (lf 17071128095) (lf 220457)) (node (lf 21650815633) (lf 25684700831) (lf 33350255) (lf 197987)) (node (lf 14645746189) (lf 121485) (lf 6777925770117435448) (lf 28772969536)))) (node (node (node (node (lf 101005) (lf 16512031711248) (lf 101005) (lf 101005)) (lf 6589012497) (lf 13040390673) (lf 6849983639570143324)) (node (lf 4902733345654839304) (lf 8668436978558118) (lf 13042493977) (lf 34559345345)) (node (lf 48838811) (lf 16793233965) (lf 9022690991120544) (lf 220471)) (node (lf 84517) (lf 34544644769) (lf 8495820645179568) (lf 213369))) (node (node (node (lf 70153) (lf 13766473846824) (lf 70153) (lf 70153)) (lf 15179469329) (lf 58967) (lf 6886012574026480702)) (node (lf 11422413333) (lf 8739121705) (lf 33479307989) (lf 220423)) (node (lf 29972313743) (lf 97855) (lf 16270021193) (lf 214345)) (node (lf 24473325735) (lf 37447) (lf 33888004820) (lf 211867))) (node (node (node (lf 52777609) (lf 16516863549492) (lf 52777609) (lf 52777609)) (lf 32392960657) (lf 64336597) (lf 17347441217)) (node (lf 14430743) (lf 25952611993) (lf 30257031837) (lf 220441)) (node (lf 4436800017) (lf 17062190623) (lf 32407655081) (lf 218455)) (node (lf 8175441434724488) (lf 8177644761352328) (lf 65400503) (lf 28499290156))) (node (node (node (lf 8135183) (lf 58778720) (lf 8135183) (lf 8135183)) (lf 5552520258378024980) (lf 56995479) (lf 34560932577)) (node (lf 11960336921) (lf 8738943295645864) (lf 34284617431) (lf 210223)) (node (lf 25946308249) (lf 25683648159) (lf 25168269336110) (lf 209251)) (node (lf 31859237549) (lf 56913) (lf 6777925769845846072) (lf 32267886676)))) (node (node (node (node (lf 13491068016776) (lf 39904280) (lf 13491068016776) (lf 13491068016776)) (lf 15179472425) (lf 59089609) (lf 6849983638762731580)) (node (lf 4902734447180519432) (lf 8668436843023510) (lf 16265818697) (lf 9059734283993280)) (node (lf 6625678181607564) (lf 25953662637) (lf 122601) (lf 211265)) (node (lf 45437605) (lf 9020487664492704) (lf 60019) (lf 219513))) (node (node (node (lf 10760713) (lf 17477328757800) (lf 10760713) (lf 10760713)) (lf 23802501777) (lf 109141) (lf 9024756340350142)) (node (lf 24334643861) (lf 16255314473) (lf 33477208729) (lf 215313)) (node (lf 7824008820894862) (lf 8740695583) (lf 24755147166280) (lf 210255)) (node (lf 5335924988247821348) (lf 56201415) (lf 126583) (lf 219519))) (node (node (node (lf 72205) (lf 48817210) (lf 72205) (lf 72205)) (lf 32397157009) (lf 64334485) (lf 17346916977)) (node (lf 22822423) (lf 33468804761) (lf 66435797) (lf 205089)) (node (lf 13027785233) (lf 34276212411) (lf 16806894125) (lf 207763)) (node (lf 7931189803) (lf 113361) (lf 34290380471) (lf 25817022516))) (node (node (node (lf 8135183) (lf 65073266) (lf 8135183) (lf 8135183)) (lf 32930883221) (lf 64859847) (lf 34560930497)) (node (lf 5047131659050690568) (lf 25416263339) (lf 34150137502) (lf 220463)) (node (lf 30249665183) (lf 98881) (lf 66969263) (lf 201071)) (node (lf 8316454742345868) (lf 56927) (lf 9024343486091480) (lf 30120919126)))) (node (node (node (node (lf 36361) (lf 13764863234076) (lf 36361) (lf 36361)) (lf 8737020457) (lf 59089553) (lf 9024618900863164)) (node (lf 7329364009621640) (lf 7664855577) (lf 6201181820950194200) (lf 218023)) (node (lf 81439) (lf 34007775925) (lf 126703) (lf 219457)) (node (lf 85543) (lf 84971589) (lf 125557) (lf 205179))) (node (node (node (lf 9804456457) (lf 16515789807660) (lf 9804456457) (lf 9804456457)) (lf 32392961705) (lf 24422981) (lf 8989227831901374)) (node (lf 28635902613) (lf 16257413657) (lf 8741146621743256) (lf 198933)) (node (lf 8732818973) (lf 17062723103) (lf 65397481) (lf 221519)) (node (lf 5335924988247820296) (lf 5911824443228325896) (lf 17076891191) (lf 28494047256))) (node (node (node (lf 45425293) (lf 52487240) (lf 45425293) (lf 45425293)) (lf 21043475934259) (lf 31240791) (lf 17346912833)) (node (lf 28898570903) (lf 24877814425) (lf 114271) (lf 213289)) (node (lf 13036175897) (lf 25954180767) (lf 63298221) (lf 217441)) (node (lf 48848043) (lf 121541) (lf 16271600233) (lf 28770348086))) (node (node (node (lf 24079) (lf 17349552956528) (lf 24079) (lf 24079)) (lf 8597930794895508) (lf 13042495049) (lf 34560406257)) (node (lf 7610840062175368) (lf 96829) (lf 6344487631432228896) (lf 217397)) (node (lf 25946307217) (lf 5769115597764845600) (lf 6633282059200667696) (lf 215409)) (node (lf 8386960926004390) (lf 107089) (lf 9024343482937528) (lf 34147466326))))) (node (node (node (node (node (lf 101001) (lf 14587886348304) (lf 101001) (lf 101001)) (lf 90673) (lf 25469457) (lf 66188986)) (node (lf 45694095) (lf 5588619561984085014) (lf 16263720473) (lf 34560393921)) (node (lf 79387) (lf 16794286637) (lf 9022690991124688) (lf 214327)) (node (lf 30249665177) (lf 34544646841) (lf 34557254321) (lf 201079))) (node (node (node (lf 36375) (lf 11842328483880) (lf 36375) (lf 36375)) (lf 15179471377) (lf 16522794078352) (lf 6886012574028586078)) (node (lf 76309) (lf 7664849433) (lf 29181711001) (lf 214279)) (node (lf 25677872783) (lf 34006723229) (lf 102055) (lf 206149)) (node (lf 45961895) (lf 109253) (lf 34022484661) (lf 217469))) (node (node (node (lf 52765321) (lf 17478134064174) (lf 52765321) (lf 52765321)) (lf 23801975441) (lf 30714389) (lf 17347443265)) (node (lf 14592729231509) (lf 24878344857) (lf 23931045324828) (lf 214297)) (node (lf 8732818961) (lf 8470158879) (lf 61182633) (lf 210263)) (node (lf 6486041818646664) (lf 8177645701663940) (lf 34290921175) (lf 28764056606))) (node (node (node (lf 88717) (lf 16521158516820) (lf 88717) (lf 88717)) (lf 5552520258781471780) (lf 58569431) (lf 17343758913)) (node (lf 28770385047) (lf 33470902937) (lf 33341015) (lf 208171)) (node (lf 25946308253) (lf 34275686071) (lf 17075330607) (lf 200035)) (node (lf 5408123594653062180) (lf 16247379036300) (lf 6777925770117427256) (lf 28506630216)))) (node (node (node (node (lf 84629) (lf 17336668054544) (lf 84629) (lf 84629)) (lf 15179472429) (lf 15187874321) (lf 6849983639570143292)) (node (lf 4902734445166467080) (lf 8668436978558102) (lf 16263719497) (lf 34557248193)) (node (lf 48839835) (lf 16793233949) (lf 9022690990071968) (lf 208185)) (node (lf 7125357093) (lf 34544640673) (lf 9023792654426288) (lf 214393))) (node (node (node (lf 6562313) (lf 14591107573800) (lf 6562313) (lf 6562313)) (lf 15183667729) (lf 45395520596) (lf 6886012573489609790)) (node (lf 18977857220629) (lf 8739121689) (lf 30255983257) (lf 208141)) (node (lf 29972311695) (lf 8740697655) (lf 16270021161) (lf 216393)) (node (lf 86569) (lf 22843975) (lf 33888004788) (lf 213375))) (node (node (node (lf 22722978441) (lf 13768352895030) (lf 22722978441) (lf 22722978441)) (lf 25950507665) (lf 56994453) (lf 17347437153)) (node (lf 22819351) (lf 33470902967) (lf 66437853) (lf 210207)) (node (lf 8732817945) (lf 25954186935) (lf 33481396905) (lf 221527)) (node (lf 8175442375036040) (lf 8177645701663880) (lf 33485074103) (lf 28767726636))) (node (node (node (lf 12329487) (lf 16522769129568) (lf 12329487) (lf 12329487)) (lf 5552520258781464596) (lf 58568391) (lf 34560932545)) (node (lf 5046004109876406280) (lf 8471209515) (lf 30257557151) (lf 213295)) (node (lf 30241275545) (lf 34275684015) (lf 66970351) (lf 199017)) (node (lf 8316454742348964) (lf 41487) (lf 34559356601) (lf 33341632596)))) (node (node (node (node (lf 7689) (lf 16513105453080) (lf 7689) (lf 7689)) (lf 8737021457) (lf 63283913) (lf 34023009005)) (node (lf 23798817423) (lf 94777) (lf 13042487833) (lf 209815)) (node (lf 7751578088450188) (lf 25953662621) (lf 126697) (lf 213313)) (node (lf 47534757) (lf 9020487663444128) (lf 61043) (lf 221561))) (node (node (node (lf 19149321) (lf 11980304309292) (lf 19149321) (lf 19149321)) (lf 32392961709) (lf 24425045) (lf 9024756340341950)) (node (lf 28629611157) (lf 16255314457) (lf 33479307977) (lf 216337)) (node (lf 82465) (lf 17062723127) (lf 24755147166248) (lf 215375)) (node (lf 5335924437551695880) (lf 102985) (lf 17077431895) (lf 221567))) (node (node (node (lf 6047408653) (lf 50390080) (lf 6047408653) (lf 6047408653)) (lf 6767586187497616) (lf 8600134121523348) (lf 17346916961)) (node (lf 22834711) (lf 25952610985) (lf 58043037) (lf 208165)) (node (lf 13036175901) (lf 25954184879) (lf 48887814700) (lf 211297)) (node (lf 40012110891) (lf 121553) (lf 64859831) (lf 28501387316))) (node (node (node (lf 12329487) (lf 66123890) (lf 12329487) (lf 12329487)) (lf 32932983477) (lf 56462999) (lf 34560926433)) (node (lf 5047131659991002120) (lf 33738290867) (lf 34149870750) (lf 208179)) (node (lf 21650289297) (lf 5766898775895334944) (lf 123505) (lf 205711)) (node (lf 89647) (lf 48655) (lf 9024343486091448) (lf 32268410966)))) (node (node (node (node (lf 11791) (lf 40952860) (lf 11791) (lf 11791)) (lf 6588486161) (lf 63283857) (lf 9024618898766012)) (node (lf 7330463521249416) (lf 16255315509) (lf 30255984329) (lf 220075)) (node (lf 5155427507879029774) (lf 25953655453) (lf 122567) (lf 220481)) (node (lf 12341799) (lf 84977733) (lf 16808995413) (lf 211325))) (node (node (node (lf 9808650761) (lf 17477865628716) (lf 9808650761) (lf 9808650761)) (lf 25950510737) (lf 30718549) (lf 131713)) (node (lf 47528597) (lf 16255308313) (lf 113245) (lf 208149)) (node (lf 13027786269) (lf 8471211567) (lf 63296201) (lf 206161)) (node (lf 23800925861) (lf 5912387393181747208) (lf 13167629952672822) (lf 28762483736))) (node (node (node (lf 74381) (lf 16519547904072) (lf 74381) (lf 74381)) (lf 25146780339) (lf 31243863) (lf 17346904641)) (node (lf 28904862359) (lf 33468803753) (lf 25476695) (lf 214313)) (node (lf 13036175889) (lf 34276212399) (lf 66443949) (lf 218465)) (node (lf 88621) (lf 101005) (lf 17345867369) (lf 28502960186))) (node (node (node (lf 12336655) (lf 17486992434288) (lf 12336655) (lf 12336655)) (lf 93751) (lf 16265818711) (lf 34560406241)) (node (lf 7612490269928596) (lf 8740170285) (lf 6345578553394901024) (lf 219445)) (node (lf 30241274513) (lf 5769115597763797024) (lf 6633810031209914416) (lf 216433)) (node (lf 8385998717799566) (lf 25469513) (lf 9024343214502072) (lf 11564229349392))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43a546f21a88651b3cade31d8c661b38c0d3a3c8ca3a389fd3a6ce9a23253971a493954c1c8ca2818e8f4c18e8d51ac2964c28a054e5c8ca31793963a4511344481ed519d1aa14054633c88eb6282545f0dd91861e14e6739987f548bd22e1e1538315686024e0545b18386f9515c1b607d545310e860e1c0544f2c192ae1bc544b11d944949ec2ae180927a281544b040813549ed27a3b15447022813d45ad16a07b54434ef8375137c60205484dd50fd24a1c0543b44e8c5550dcc2a50cd3a63ac4d8f037812534dcd3636381ed50bc2a226289fd50ac0e201987f61e18e6739a8f5a3954da709b82090f4c2aa18580ae36983d1350cd42399542704a914b4528d8d508ce06361530b4c28241507ceb2282541b0cb83a1505c2aa02b91d14adc6661bb4d9f4ad8241352c0b6052475f1d7878134fcd863658d4a34f8d9e3ca824222f8bcd137c4de50281e5504c47e0408145503c4de502d1e636252e702192e5501d1b21e14e5f3c08e5d3a7c8ca3508e9d500cd423664f1f34d8f1e2f153ff03881254fec2b207b51932db89ce4648bcd4fdca9a02687a14fccec2365537720d93754fbca1e1ea8a154facca22b28b01051c14200081454f9cbc646cd1b239753e33448be94e3c782015938e39553df2c092ce04953db2788ff94f5c31a0e5516b45a8d8d3d0c30e4864e2f38b8f414f4d1363c553cf37c83794f2c31e17f84dd4f1c77e48bd22e2c04df337c8f4636e53c334e83f54efcf02370523b19b8ff93d5d23a3d553bb3478a214edd13635853b319a93994ebc66a15286fd35ccd720de8d3e37153ab35993a73d18f414e2d38a0d94d4735180554e8cb064aa8a014e7c242477d1de049539b47c850d383ce0e4e5cf223d853934e283754e3cf5a351538b3718d570158d3e355538701591da04953831c08dbe0dd537f0ca83a14dec82a4ddc9a2288537344d8e294dbce0636d536b07d889e08153673c98efe2c053631a784c14d7c4aa20f81494d6cf2e2f653571e987994d4cba6294534f26887cd4d2c4a60e7534734d8d8d48dd2f648d53434608a054c5c0be0c193154cfcaba1f3533b17482014cdcac6294533300783a14cbc9a248a532b2d288ad4c9c97e4c8caa61f3531f06f8201466d19a2f6438f28d838d4c6c6ae149531704e814a11f810d4c4d20a1bf530f29083954c2cd9e4c1cf5a3ab530323f8a0546acf16381cf5a3814db31a784be1464d2f34b8db13a2c87a2824da746a812134ccd3e369489334c8e8a22452ff05187b204d4f2f3508f2d4bec94648452f725492f325a88654bbc5d2081517b2ac91794bac4a62c952e702f830a20e814947dd1f61bd52e32f6928628252df05980294b6c64608d52d702f883a0c492d312781494b3cd723b08f0549ed27a1bd52cb3c88e0d4b1cd3e35c52c33c28b014afcc7e1bf52bb4918ef94add20636152b33328bd94abcefe38d52ab3ae8eff3c08efd378c5a60d48a8a0e64d3b34e8de1376cf5a37652a71ad85254a8c30616681f53dbcd423db52970c192954a7c306483529b33286721bf529716682054a4ccaa2cf8bd94a2c816330928a281528f2728a054a2cbd64a1d2463ad52833d08f463c643bb18a83b949fc93e2558865100c3b2100527b3508e3d49dc94e259886549cc5b2082526f0d68a5149acb063c2cd423c2526718c84f9498c792497ca321e8525b2458cc22d18bd9495c66a33386fd494c9462578865493c88e2f6524b38e8ebf3b08ebd491cf223c751f31bf91f2381524316c923f08288da07d523705e923548ecf5a3bc5237170820948cc78a2c1922f3968f223be522b0bf883a28852272788a15488c4a20e7521f1ac8525486c5c608152171a884660ec83f9484ccf62768a15483c9521738205482cd6e3c08e35481cf5a3675203256894221951ff252896221951fb0158116476d1da35151f736791f33d68e2947bc28208f421f08b823618b821d47acb8a2a18bf9479cf4637c51e304987f63588f5a39a51df36791db3d68d61475c83a264895a28851d3046914e1e151cf0c08235472c99225588ad471c9be20391c3281916204951bf25980961e851bb0cb808a00a51b737091b33c08f2546bc4562bd464b2af864946acd66374cf4637451a73a388c9468c3520e7519f1528b762f5519b45a8f1d465cbd6464c8ca3c58f5a3a3518f0d48399462c34e0e551873718e633b08e61460cd423b1517f0de9143450812545ecade3358b1145dcf0235b51732a08ae211e8b1938bcf4638b516f18e8d0a3114dbf36f916b3c88e31459c126282916335b8f023ae515f27f87d6282515b38c8701455cd06288436b0da80360de5153049877e453ce5a452cf2235a514729f878d450cd6a44fcf2236f513b3ab91373d68f55375cd3a37551330e58a422c6512f3638f223ad512b0b5810d449c78a448ceb6447cf22396511b2c98a2a2c7464b033833219283e9445cabe0fa51133978f02364510f1128af72c187da2bd510b10c91072b48b01) (ReplayFast.packedGroup 6 0x59fc9924ee567b05b863d59dc2ce26b863d59cc19e07b566f10f8379499c5ae0c9926559accc2281566703089ae1f356632af8c45597ca7a2b794a1596cb4a311534b2a09349595cb5622b563329e96314eec8364ee565328382ea27b4f573d58b0135ccd7204a556326b816e22b463f18f9561449c92a3309125593cb9a2fd564b05b82093d5cf5631356473af85fe38e8701590c63608d563f34584a217294a228e963b2fe889a2fb563735a811d58ccd122ff554f12a954d58bcbaa1b78c7558ac9da33b8a1d589c8362678d063b54dbf36f86f1588c88a1e0561f4d192465804b271288b25586c0da3515617347883626883023b5526b49a8379584c5d20e652ef25492ed49ad26a3724c271838c25039c0e61098125451c9822cf91453b1cec62814dc315c8456370560f00c81e5582c5d22fd56075758201580d24e07c52e3245887a22192e157fccca24588822238a0a4a192b157ecbee2358bfd57dc76624f8ee53b2ca863b24c1b3d48c1957cd2ba2f255ef2ae849644651b72f691b60de48932248d8955cd25255c55eb0239555579c92655155e32b78a514cfd2024cf551729e9515449d12627d55df20b8a7e45e555747f8a863d6554705581f1507c83204e4a6f3b78a6d4cfc5ca3468bf9034c0d24cf522b20e92294d5cd0e20d84a22ac8b25490c78a46c92b1451c89250751230bc92413d6d3565554f3716e923d3ccccb22f64ecf2a28ecd3c8c5c22548bf13c0c8423448a922c44eef0a081253b9c8424514edb3318bd93b5d5462884ed329f88461e54c2b1838c293b3c5d25204ecb47f878d3b0d1221de48eb23588ea1e64eab25181be0814e271ad89da2ea8c75387ce263874daf3898dad35fce2635f4d5f3898d5d37bce2637b4dcf3898dcd39fceaa39f4e4f3aa8e4d360ceaa3604ea73aa8ea53a4ceee3a44e4b3bb8e493a1cf363a14e833cc8e8139dcf3239d4e6b3cc8ee5390ce4239a4e9b3b08e991fdcec21fd4e733c08e7139ecf2239e4d4f3c88d4d356cf5a3564d473d68d45289ceda2894e973b58a253a4ced22894e873b38a253a0ceca28948cb3a588c939ece92232485f3a1885d39dce8221747f739d87f539cce721fd4e6f39b87f539ace7a1fd4d5b39a87f5015cd5a0154d4f3538055370c06a370516720691651b3cba61b3528b296928953ecb8e53e54932a094914a6c2964a652570a5925548ac2fe48a53cb15693c9549c83654954b70bb94b5544c1be544548b1699489529ca8252954130b8941136cc58636c52d702292d5301cb323014b7f2cb8b7d2e0cb2e2e04b872cb8b85472c74247251bf1d291bd576c94e08155d723688ee1e655d307c914b45281254a0d28230755cf4a08bcd572ca4a0e75333171933248f4e5b3968789571c0d20fa546325f87cd4d8c5264d88521396d462396438f0e383a1570cbfa56fcd022d955bb014837556dc34214d837556cc342154837556bc866569883a251931606e952a1c5820556ac0be4d755a720e80be05255a305f8235567cd162c8559b0138785506c5ae506559711c95930d3839d563c7c2283542750981ed562c0ae0455587347883628651870de91861e24d533c08d5201551f747d8241560c356294557f009839955eccfa2d9518f162918d55dd20a1c05573277951d55bc10209a556b06f85a2081556724f882a55555630348235557cd124dd555b1638172080540301283753b1cec650081f151fc5a651f4d97033832a00a4d6f38d8e3a3c08ec235b8d96049803e4fe4c5b19d8c59555c7461e8555319189b608d554f2128141552caba0ee4f4706581ed388cf46388522b268922a551c8ce28655430dd80521e1553f0bd9375542c1ba0b6950953fc1ba53f553b03681250eec3e20ee83e9476d1da01555371b6852554cc0420dd4dc33ae8ec63c08e423708d9a0dd804a07b552f049803e07b4b272a08b2554ac9de0ba8a1d549c99e2ac87cd548c9a20b48a19477d1de08f55070b49505547c9a20b48a11546c9de0b48a15545cd162c955132ea94dd316c6fe4dc8c59543c5ce53bcd1629e8bf9484c9460c38cf627694ee484550b27995094dec3024de550b1b08269541c93e20a89a22778a11540c2e609a54ff48089de23c54fb276920223c54f72a084a20e454f3277826953bc7aa28749eb27a88f153ad2022fe54e72528bf9537c94653754e31698525537c9da23c4df73c88df5536c97228554d710d8ace2c054d31739481533c5aa52554cb3448a7a2c951a73d691a544ac13e44a8149531c86625394c31d1878d52fcb4e18e84f94a2c92a4a254bb27986e609a54b7021816607e54b32ca8b2e2f148b71e288b61df54af3398c7552ac78a00e87751e9c7b21e980294bac83e4ba54a711e8ae2528cb161eb8b21527c39e526c00a0e454972e68bf9524c4a60e78a422c8548f1298b21522cb9a0d48521521c94e0258201459c42e03782be0199165520cb9651d547f2e78bf950ac75a50a547b2e794772548bf951cc856)) (q (ReplayFast.packedGroup 6 0x636cf8a2798fe5635c26e28658d315981f12e7cb9e167936151eca7a51e53d32f593d231346c71b184c14b2d2ca39b58cf29e8d1653457db33c97d93b1c9323b158cb13391e635958c71f287c208b566b23f9669630c46e2c653030af89be4c058bf1298b1962ec2e2043813d62dc1e24d18e6d62ccf26397878162bca8625b878d62aca8a17483a15c8c30a5c858a732982961bf485f3a4885d5b5ca662f4527b19a92791e2d6d61e252874a18a051bdc60632f86f5628c4120c783655e2c05e0ad890259c46a71a99789627c76226f91a5626c60632e870160bd82e38d589726f880e4c1539b199842e4e658933558e15623c2be23f8cca471588b3c993be00e5887109807e0dd588325c8a1d61fc0f261ec34635158772dd8552465587346c8bd1477cce22fe4ee303a845a01f91dd2abc73e2ab8e4e3b8586f2db8c9a465586b3518d85619cd923618e5e46987d61e14eef0368eed2eacbaa1b88525618ccc22f6585f0be955147dc60e47d585b15e829e07b5857243967156ec05e240880e452967100ec03a56e5853317984f1fd8f69612cf062c0584712792fd610ca8e60fc0a21e5583b2f288ba2f658372b78a822945833155850960bd176049582b1a9826957cd5f22c1582735488c9048c44e04855e32e895e1608cae237a40ef203842603b8075607c4561509255606c42a44154435108e113dbc33e10a837537aca7a2e58a51318cdea3db8c61605c80601f8785604c07a24d8785540c6da540552f4fc92c654b57ff1b897755b6c81e01987850eec32a12283b9594c8563e456333478a7a48096325948bfa16d97fe2188b6626796aa1c496d95ffd2023478866264967e28387120ba965e27b56534808d1e28e8b8a2e58b1221987c2594967d58cd20229e8d1e2fa963228e97fe2e5871259f8865603caca3248b01099cc7a0998216303546b329867a51a580b3388ae652854632c08b061fa8aa651889f557ac76657a580749d80961e6580328b94a15ffca2e2c84edb15e8ed950dd42e188898a50d57fb2e38c755fdcd4e39b56bb00880061e4488f330888e2208bda4a196b94e8c2ae33393a151dca963388b8e174947521dc1ee21d81dd47ec19601791f95fccd1247557ef0c396255fac88a07c57e705a82c607f576318d97615f8c8862f657530b197515dfc2be5df57df18c84961cc422b0b382295f6cade1aa57d706d921d4b6cd1a266c99a0c08a2126cc9b24b652a716692a55f4c1765f3c95e22b57cb17394d256fd5be2fd432712283260e357c705c923d5f0c76655557bf0cb918d5eec32e024918d5edc09250657b33178f6e37a57af17197ab0c396f11aacc6631d86aa30357a717296395e8c32a12285c6024838d5e7d2ca35a549b165949a46856bf11c96bd53dd22200294f55e6ccf25a557972a28b964cf542350881ed5e4c5965bf578f1aa8725048c0ae048578b0b397515e1c2de5bc57832d584f95cdc1be5cd570b5c287015dfccca1bf56572678172257874e595577b24a8a05538c35253852af4ab87015ddccee31d57733268bcd5dbc34e29451cf26880ca473576b2d185624ac57675d98205483d20e5d9c00607f57630b38235470c0ea27191c15d7c66e14040770ad8076049543350c8c215d6d24a1c05757277894628454f31b694f15d0cca6304540b2609741311d40a1354c432608a09304c9c228146a334389a61a8469f1a786b63044c3f3118c423378c111a8c6460c08c3e1ca86a21af8c115d4c216099574f0a996e504ac07e04a499726588ad5d2c99a22b57472628a0137ccdf213357432708c8a27d534f20d934d5cfc9c23258a054dbd36e142573b21f92b1161c6ae16197372eb85255ccc2d6512572f0b894495c9cb5222b43b718c83b50ffd7260ff572b1b684055c9c4061a883b55c8c94607e559f12a959d5c7c6c231d40ff03f89d2090524b4928a054bbc1ba4bb51eb47f91e95c6ccbe15c82ba51449ff272828a27f57170ae8a095c4c18200a52c34b08dc94d0d342079570f0218149502d40a07c51330ca8aba44c570b38c970737d84cd4c7c9524c7545716894555c0d1be259874a28c87914a5c1be25492954d4c3564d456ff0d593194a3cc9e4a356fb12a96a94d0d3423664afb2008ad22be56f72ae96e15bcc95e05d82095bbc99e5b6554f0c4954d5bacd1e44656e718487015b8c74e26487cd462c47646256df04f96c204356db4808cfe288464f19395a15b5c7d21e040c70ca80c600a462f264882a2558a2108ac62e08580ca08a56d32e98c755b3c49e0cb838d468c59646856cb06f95595b1ca4e28c83955b0c2e656956bf565834e52656bb2458cc2282564326b96415adce5e1e156b32ff8a2e2fc56af0c48d1a47556ab2ac8d0a44656a71af8aea101522733d922554cc0623c18efa4b1913e54c811d5a8d3a630752ab4aa8a055a7c1b607f569b2d08bc55a5c4a22a094a15a4ca8a2e28bf95a3cebe280568b2ff8bfa2298a461e356874a18bcd5a0c30e) (ReplayFast.packedGroup 6 0x5f15a4705c85c248f4f3705c8f355b2c54a15899125b2991554ec28e54e5a431568542645991205c931d004c1fa0048139634c15a634561b01781965865a3f05481dd47bc0da06591ed68ec9322f34f470a28f4568dd52e371570b17f970968cc08e20c813d4f3c1520c793cd686c1820be9a194dbd36e56d52af4ab8b0568bc5762f25a2b6278e555a6ccae5a6545f01c945d5d2c1825d25a270ac9425688ce365d35a1f2058cb6110922d686c0b626c5a170ce8395684c6e631d4b933348b922fb41170458701683c0e21178125682c91a0ae8d6a35d934646081f22209715681d86a21d4ec33338ec1672d9ca48b55ff57f9359363c812363521f070921d680c94620a87461d980961e459ff0d5973566fcd1266f59fb20e893e1d9992167dc2f655759f34f1887248b534f032934d559ca8e55958af2a584a60e4496f2a1896e20a8d122fe8a3a2918f021ee98ad656cb4a65658db0c298d9657c99265a995e2c392e55a2ca865a2437b1568379490c87e490539f0bc939d516c44651659ef007931d483c2da06e920d67ac87a457539f05980ca55440eb03a867a4e759e726b863666551df2e291dd678c30602182095dec9c65de494b2528a9e2fe54e72a194e566ed18266e87791ccc2fa1cc59df0d494f5570cb962188a8625295c2677561f3458a4353d8a425a5535b24c81f25878d9a21f9359677ca862528bf5670c63605f84f9020c08267059db2b79695675c49e46859d33458a7a2fb516f2d5916d5e0c18a5e056fb20f96f9673c49e022838d53dca8253d578318e9781672c7ea281591b1fb8a052a4c09a64649631d0882e2588a921e359272a1883264959c717f855e1c059272589925670c7fe1e158673af92c66198a0166fca7a2e594e9363c43636352c34b083754e8c9c64e859bb1f88a0566dd12e45759b333996913b0c90a26f82ba1ff8ec2281595f212995d669c30602195a9343c99e343883a66955070c09505473c63647359af042826966acaea29459a70c48ed5668c08e20c991959bc31e59b599f5018bd15c4c0ca5c4599b03082ee08d5997032823552dc1ba52d59931239939663c0ce126994565fc7461d9997d662c94a1d9882e530598720e8aba12694c95cec91633291823cb973a457532b26a93294c0c80e4c0598346c8775555c76602695554aed2ba2bd597f20a98ad65ec8326105977264883a65759732f8994d45ac67645a583f25189a20bd816628488e607e55f71d195f5559c09a559519b251884a0c2962945ad19a1bc45f745a8701177c5f630343af17783ad2a6ca9a60f553f494953d65bc74225988ad65ac83e02f87cd659c97622b59632a09179657c30a4948a212ffc5c22ff595b33f8bfd4dcd3721be59572d788ad541c9a2541821d654c8e65d952f702192f5653d20226488ad4bdc5ce4bd81760c1820949cc17249c55af02195ad4c5c0864c5554b02f972d46ec18a1d380be46e540f1259549445d40e07c46431909115652c3fa30385f21ca594720f970d650cc7e5d352df03292dd455c99e4555133124913164fc4a664ec08a052593711d810d64cccc62968bd564bccb25d3592b480972706297255ddcae65dd55832ba95815bdc8365bd520b05d809200a41174828115649c08e1e859231d1808e1e4591f3028d29646c7661e558ff1d99805636c0865bc58671fb81254adc4164ad526325592610e8c5c612883a104ac43e04a541f02f808e5075463202946142ccfce42c50cf3f690cd403d91a40349ff0a289fd3b8c81e3b856032499601597cd12597524324a924135bc05e35b560702496053b1c2b63b1547b16a94791d5c75661955bb0ad95b9223c916223552f017952d47ec28247e57cb2e597c9470c80e47051332a091315b7c83a5b7514732b9145137c29e13758a723898fd409d8ea4095303332930151ac9ca51a520f254920d5a2c9625a25333024933150ac80650a40d320e80d161fc862636585f19e98a5600c1a661f4eef0178eed5ffca3a600550304095015f5c9e25ff45870d585855b3c5ae5b3567b0bc96795bdc0ce5bd52fb0c392f92eac1c22ea57af030985d5d5c59a5f5432716b83255ccc2de5d5570302497ad5a0c09e5cc531f16a931d489c2ea489495f2579681448c0965c04e2733d8e2505ac16a4484fcf2158fcd646c8563dc59172158fad3f6c8563f64f9b2158f99644c8563ed44b72cd84b512ecb3612e590f0d58aea102590b0218029034c2fe268849a034800e56959072478bda46c94a946fc82e46f59032e986e206d852614a858e130414720f814558cc83658c58ff21888ce2fe8bea16d8b65543cb7a1a4850d4bcd8ce4bc950d4c2cb9a560489322481f127fc9ca27f81964c24d3734d8eb5526c35252658fb24c855663b58f702485d248f561f282961e3ad58f3338969163bcc962dc8bcd63ac8563de56070e880260079605639c34e118839508cc21608c4ec72088ec5638c2be28058df19985014f3d3ce1354ec73308ec5))) (q (q (ReplayFast.packedGroup 6 0xae90ad6dfd0160ad90296ded02a0a8903d6ddc46e6025b732b8848252854732d194716dbcb8a5f6557b2e58862254948255e8bf56dad0ae58c90d9461ca66461528733287fe4a192b16d9ca7e20b94c56a5c8363479a965ba55cf5738c1d4a0ccca2d086064a09a6d6d7cab22d29b5d6d8cd1265d5b5f33e9b5b2fa8a3a2c45b5741d90866d4caba594563f2a0963d5bac8365ba41a324381a22dd91a56d3c85a26e89be27490da41289920ba95856d2c41a4785aff2d28d026d05aeb0a596694a1c2964a159b726199e60a899b56accc52313869626e8f8e0ba8a1560eca5a24a8cc24d994b14aed2ba60e46c71b18521101c6ae10140eb27580e966ec7fe66e5a432189a415b2c8625b25867203986535bc2b235b4f573278f55045c44604555470559545683c812683408324b8081581c94e58157cb25497c9470c29247051472459145137c55e1375a873279afd53cc1c253c5a6b24a9ae9698c54e6ac525b297925967dc05e6a159cb15e99c95dac9165da59e72469a61061c186679595f1d3995d662ca7a662556f1ae956d3aac30e3aa59932129a693cdc0923cd57131d39711656c0ba66451df29e91dd649c74264959232569959643c97267d577f20c99212a6c8462a656cf1b7990d455c836455569f02296cd3e5c85a3e550733e690711eec7ba1eb8ec91efc7b21ef8ec9224c91a224567b26b96793ddc85a3dd56132a296114e6c5aa5a7524b33282be23f842e4e686665df88c24925b47344895a2fa4a6f3a08a6d69bcb4269b564b0bc96496d0c5ce25a96b14dac3064da479f2a7879d05bc16e0bb82090dec4560de5b3f19e8c5535cc45215d8d716cec302087564f164964d6cdcb5225685b634696b148ecb9a2e2923a3ee4b8f2d38b8d4a1c9c64a1512720591251b4c9422e58ce62768aea52b8c6628386d22678c0d6ccca5e51c5b2f2eb921d6cad1625d05b270aa81216c8ccfa57e574732d97456c7ce823b78a695f7cd165f758c335a8d7649191822f3973e32b8fe65778fe1594cae2630505f594905d55cc8620a9828e3e095723e25b1b21387cd224c2a226188911ccc6361cc57cf3d48c21590cc8a30440c303082fa061964105ec17a5f343b718983b56c1caaa6c147e32b487e14aac2e62778a1d1f8c80a48b8b021f892a950cc61250c8a013d5c80a2b289c23d5591b202845a6465a9b19d8c51612ccce0af93dd075c06a03888121169a9a07598494f7c8124f75b1715f888d4f7c0e2018845a4f758830c298816c4c296271886f280886e281591b01d82b66464b8f2e38cd22fb5b0f11699f15cec2be5ce59bb35a8d7644799b96c2c9d63565ae72619ae5396c5762998cca39653d332093d16c1c60e3075b031d6892e29880816bfc9c22b28c4d6acc19a6ac5aeb0af845215d9ae968ecd6e1c059cb3329a39370c2ba333892e01b875a2028a62370845667253e74f987856bec75a1e14c470548c456bdca6615f999d6bcd1620485aef10394616baca666a253ff20393fd6b9c9c627e594702f99456b8c6061c05adf17b8c0d496c56a4965adb24689c6065828a078888227e5ad727180f6356556f0b8956d611c08a611488f330888d6b4c7f23515acf02f883202381496b2c45a6a65ac760b98996b0cd6a4d1911e07c888a1de487321c96d96afc2b2011593727799356aec86215d857a59498ea02489465b2587324d98716adc1a66acc3421425aaf25f9aab1848c21635c0aa1ec98d6474540724d8a5a20094063b6586b61a81e96a9caca27594296a8c40e0495a9f17e8c1d473c17e47355e70a695e55b9c29a45295e5075d2c635581d6049560f32e96e5551d5460a7960d5b9c29e5b95a9b20480624b05a971f08ed561cd8726045a932b283422df5a8f33a97a504ac0ae04a5a5f29884562c057eb02f80860b5883e1218149045c2a6045570f0658d51580c57a58055ff0ab898645752e30c2970d3d0c0923d0407f116881e01f811d21cc8721df524315e95fd396ce5a4b892415a8ceb64d1892201b97ea6974ddf5a88ddd38bce2e3075a8b2068045696c06a0dd8dc64fc9a5a4d658b315c9a0a01d554301982be332881a4b88e5a21f9905396c9124b88e59011c0725508d6a0498046010945d550c072447913e550411718280ae04557e367c80524b0562307088f14d6c9224fc8e6258881f1223c88e4d6560324996023648d9a39797e1580c92607c960222298b157fccca0ae95fd6a1c1960a08875372c91e3718dca39897e33cb97e21e05a83453953969fc19a4db5a7b0699a773548e121435a732cf9a6f32b8bd93cccb3e3cc5a5f248806e6975a6b02d82fe64f55470a79545699c1ee44b9715698c2a25515a5f3ae8eb639793461de9a5b0138875695ccea5fe5a3701a9a360dd5a5309b8701693c1ba0b1976536fc5fe10e855a0cf98a219d8dbd119c33e1088375101c466101536f0d08b2e2cd85364db5a4b4ef95b53aac59a3aa4cdf337971d5f1c59a06f976516cc30602185b2) (ReplayFast.packedGroup 6 0x3880624f781262b18aca35a8fe649188d6125426722c885e2cc8b2e2ca845a2978812038806208e8cc23d5987e3f98ba21c582664f781262b48d6a3e8913e49195b22f2991214b83562ea42672e8811209b82be0ad82aa3f18f7a3e086c206e950a0998aea042471733087160af82b60aa8fc63de939e3e047171168a5e20480e201893de0498ac635a8cde491849768b8fc5039c8562198f8a5be8f7204180e6103848212884963e88f923e6833e01887163f38a7e1d1882e1e3876657d8fe65308fd632588f6470471721596fa3dc806203d875a2018a661c58e56447961a35a8f7a047939e02b8f811c5c8565be8f72201875a1e1981224a8f7a5fb8fd5039c8565be8f722ac8d0a03d87165aa8fd61fe882e1ec89c60a490b21d6892a01980e61e18a562999b725288f923e883ba2b19b4a3e640e70a488563958e5e4479ad63ae8d6a2b1973e5a58b163f98f9228d80e65ea8fa13e2dc2a3e3886241288563e25c2b2169049564c47a5645c2347f94c1704c0661d682b6020914e4ff45df0fe85de14a594b02284a652996dd5ffc5d266f57db024820a007838d5bac30e128933158ac30e5f155df0439629553c1760bc89ae032821d1e3cba21d9882e29f954e233878d553d5de5f646bf20f831234796ea5539a961f0810e5ff95862b889ee2c886be31a8a366525c0311f9acd6ffca8a4cf58ff1d18a8e63f5bd757a99262195a67066806e24b9a654d7c0be127808a20f935e2a0813e04394a61c696bd65ec7461d999790ffc34e11c85c65e896be28a83fd6eec8324484c371d380be65d883a26496e25f48c362b05bab49d87665df5b0f0af845e33391c5660c5d266c595b25a816d2f5c90620099822f5417b2d481795eac4825a9407b0a0807a07b412b09d81295c7c33a294562b20e813925ec97a218897505bc5d205b560b2129ba9571c56670054fb01c9bd5513c8363448a211d0c74220a92613b6c17625a939922ac5ce5ea474b1d2808e49848a722988aa00a497325c96092adc45633380620af984a1fa886d194c652124832a2ad95c536fc802296885636f88862cf90ae33190ee1d6806e58092424f182b20a790da70990167078cda48a4dbf01b88563b690ad36ac57e3db48d733d89da0ba971e23593ed1c5c8365aa47074848ba227692024fb82ea1c58c76389870607194ea28c94f91c5cba228a8a3e6ff94f90b0cba26ee401309b894627793ee06e97666c3871621590ae36f801204482a6707816607e80927044013680885642e8dbe70688023a48daa09b894627793ee06e97666c3871642b840e14b8c7e08e89f207490160b0883a0048a12040899e42190ee2b4861258a906216885d265690a243a90761998a5a2aa944d58ac0725f84dbf09b894627793ee06e97666c3871621590ae68090ba31f883658a951e43c9c1e0a9901602197ea129849a07e9086418907605c807236f90956c3c26e25189de4fb88564b99b0e347883654790ae70782a64055b0f09b894627781ba70592e64fb9a027089b0d6b2c3426b25b0f31f885642e906270690ae4849c262988072215875a2009b0e4055c272158aca43c5c2309b894627781ba70592e67045c1f215903d705c09207e801e5b188f228b8a4a0e55c1309b894606e976614b89de4fb8c7e680885670482a642e90620198452706881e5f88ac640f8ad22b2908670590f15f8ca625f85c1b21590e5705cba233686e60995c132159015588cbae5885c0f0ca98e5702c93e29f94c1701cba25c75c030a69a3d674c5b62d399d16ffc8da2fe859e0715bfb1539a356fdc19a017855607b401b00680021e55bf32a3809a5ef5bef49d809605982f20825beb0b693316f9c57e3d1560717196056f8c5c602481f56f7d27602581f96f6c5ce4835bd70cf8d45634c91a634486f203886e45893fd210c8424fd5bd3210809624f8a1e23788e65ae81f9691c30a691588320282962719ad63ab886d56fcce627698814a5c0864a54a9f2a791fe21895be252511700c91156f3c91a5c55ae7244827e6b95bcb00d83f56b9c7fe6b95bb32759bb11b1c1be0d586c65cd5bc72548a7a16a955a55e586324c98616f0c2ca35248e31af8cf231c88e231a5723059808606f97215dbca825db5bbf01480361e05bbb2768c796edc2fa02d81356ecc28619e8241493c9263c98d9249381e96ebc08605982ee48f401302180116eac2e605059d735d93fd028c0a22a399d56e9c0e201981256e8c80a606587b03e98796c2caca6c25b072b7948d5e3ccea5e3548f2a0948d265cb56265513b6a1913a30453672cc8b2a6c14edb200893633194062968eda1f993656a6cad66a65b9f2b18ae231486763e95b9b20d8a7a6d79b463fd8b8a3238ff96e5c5922fb5b9326e89c23fe8ade3388c756e3d07659d903d2ffcb5229e896a2ff564f6df80c26de519f2d4964d1e2d19e1e2516f2ac89aa45b5b5710f84266d55b8b06480e96e1c0ea43c51b33af82aa5d1519f46c919d6e0d02a)) (q (ReplayFast.packedGroup 6 0x2ca8b2e3f38b162f2924638c8f16381845609e867a1008fe509ec86622c885e3ea86fe644828e0a1827a4038f7a5c88f81100c6723e882c321989da22c885e2cb8b2a2e8865a2ba97760b08c764338c7e3368cf63f88c0e3f19aba3f38bca3c693a64d990720ec84023e2866a64483565b383fa11a8105100c86622c885e2ca8b2e6ae8fce2f28f1a4e9936641c83b2196937610083fa040834e4c7537721988b22178b2a2cb9aba3f38bca3c693a64d99072118846a4c7cf9247cc1da3dc4fcf21988b22178a5e2968f925598fcd456cb9652b504b47c8fa90dfca8a2198b960df904a31f8bfa53a88d23f58cce3298fda60d8fe5412c866103801e0cb99160ca8f9a17f8b360c68b2a1338df638c904a63a86f21c082b20ae900e3f5847648099b23e886763f9504b3b398f631f9a513d6cf8e433809221988b22178b2e3d68fde17498aa2548ece2a2801e0ca832e5f6820231f839e4c78f9a645826e06481ba0ce8fb611285324ec8f893d6cf8e433809221988b22178cc63d6838e007832a0cb914248f8f9a6458df609b844a17f85624564f5b3e390ce331886622c885e2cb8b2a14b85a216e8fb66458f5a0ca91423e68e0237d844a17f8f2e38c86f21c08bce19a866e09b88f63e2987e06e9c153d6cf8e433809221988b221796c64128fce2a392763d6504b5b185a23ed852e3318bb62cb8b2a2cd86ea2968ed62f28fa23c5834e381839628b8a2a3ea865a19a865e19b8f8a61f8fbe3f981ba31d8c7a537991d3eacb2e2cd850601285013e3c09221988b22178b2e2cd8a824558f8e42c8faa4128fde3c68f164798e06450838e0e5852e168833a0d38fb66378fa1450cb2a2cd831a0ca832e3e6991617f85621334f8f45590b23e38fd62a0886622c885e103849211e84a63e68fa23dc80de0af8066206812635a91764918e364508fde17489523b398f233e8c7e3f98fe219d9459450c0922cb8b2a2198cca24a8bce14b856215291423eb918e644515721987666d94f8f21995663e390b1450c40e0248b2a2cd831a007832e0df923e645826e17f85621338df638c86ee4ad865a5cd9911412cf8e3f5809221988b22178b2e2ca8faa3f78cca24a8bce14b85620e3832e3eb4fab2a0809217498aa0cb95793e3cf8e21997fe3f78a8222c885e024849211e84a63e68fa23dc80de01988b22179aba20d983e3e0811632c8c9a3f8917a3f94f8f21988b221797fe3f79aba02492e620d91323dc983e3e680660388f820458c7e32c911a2ac8fe13b5c52e17485a23f78fb62968cc60d186665198bc9337c30e17197d9318c75a20080f62b289d6239ce723d98c4d1a6c86622c885e2cc8b2e4948cde6f490b201c91564fb88364dd8fe226e89da2398ed63e08fe65d9897e1f0911a1038f8e2778b123e28ac62b880f63e8833e1a68c620fd4f8f21988b22178b322cb8b2a2958a7a3f78b163208bca3c98f1a4ef93a656c8c22644861e184859a1638fa9337c30e3f1830a3dc92522199a0204a90b123accc63248fc64848fe5176c9de0b793ee27781ba0b7802242c8a6201c976622c885e2cb8b3631f85da17385c216a8cde3f199163ed8e121159a49008c7660259bde23c802228b88e9176cfde0b781ba5d9852e277835e22c885e2cb8b2a01c8a622f281da3c9900e4ef80863db81fa3e88172040956e53c85d9337c5ce3f1852e16a8ce63ed8fe60d0975d04ac45220180e201c886620d812a3588d6a45d8e0644d913e4918e363378f8a27781ba0b7951e5d991564fb8f8214b99423f84cdf21988b22178b322cb8cde31f8cee3f989d66cf4cdf20d807221988b22178b2e2ca8cde3f78b162998bca56c8c9a6448fe654489da1b38a3245e4cdf21988b22178b2e2cd8a7a66f94ce14b9ab63ed412b20d88b2217812a3f1845255c812504ac836347961654a95ee3e08f8a04a8f992c5c86622c885e6ae857e1548fc63de9912235d25258a4717099886622c885e0768fda2cb8b2a018880e1c58fc61258fe623590b21d68a6624a93e5235c80e2cb8b2a29f882e1d994c253188f663a82b615f96865cf471720388b22178b2e2ca80e201882be1149a6a15d81263f398c229f882e1d988f653044972b789e633c9c05099c86622c885e0768fda08e8c7e0998fd63328c963f1987e3f98ade701426731f88b221781da3f689de57d883642c95222018a663e082663f98c9a3208fc63f882ea589426703880622b78ba223597d63f18fb611482a645095b1076c1120998fd6277871626781da31f8cc63248fc63f986c270192260ba8aea23699ad076c2663f58716277845a297881222c885e2cb8b2a01884960768efa603981a2c08fe63e88ac62e88cda68447171168a5e20488b22178b2e2ca80623f88caa12581da38c8efa6068b023e88ac61c5980e3f947173f889de22c885e1b988d60b08fc63039aba0ac974e3de8f8206e9751076c26e2cb8b2a44f924656c8bc62f29a2e64488f60768fc65f18f79125c45a2978812) (ReplayFast.packedGroup 6 0x15c9a5e4f192c23bd8efe1cf833e4e98e363948fa24d9960e357950202c95323dc41d709b82e64f78f7101ec03a3e4886622c885e2cb8b323188f8a2b2875a04a98ea298800e3f792020d0807a0758fc64038d1a20e952904ac03a3e4886622c885e2cc8b2e0038fde48085da09e403b0038fde2198a8a22c8b962178b2e2cc812a31f8d123398cfe4338fe600e89722d98f360b7827b3188f8900ec00e3f7803a21988b2217812a34490ce3398fe62b28cfe3f88c7e2cc8b2e2e58a8a4808fc663a827a3e2807a644835216981c20b095361498f823e8865a0a7861210c93726a6407b2cc8b2e151807a3ea8e0e31442c30b48b9616981c22fd948a2d984e613a89a2665427b22c885e2cc8b2e318412b0038fde00e886622c885e2e58a8a4808fc63b3947e53a8bea63a8fb614b85be2d9806e0668fae01e8faa38593f234c92c602e8f82269951a3e2828604a89ba03d824104aca1628382fe3dc883668390cd02ec29e68f407b196866a199866e3e88fe661f8aea456403b5e58865003c86622c885e2ca8b2e00390ce296807a3f1803a02e8e123c9812a3ed827a2f48faa2f289361968c7e32a8c923de8fe23f9830e1718ba227692fa31b8c321c9427b155853e3de8fae02492520c3927104ac03a01e8fc600390ce1c28e2502ec75a39782c200e807a3f1827a3e880ba23d893604a8f7a127870a3d08f723ed8192037834635442c301e8fc601b80663de900e0c395ad09ec03a01e8fc611c80ba04ac8f624d8cde3de40bb00e807a3f1800e4338a5a5b692d6403403b00390ce2968f922c5807204a8f264ef8f6e3e8827a00e80b909ecf9200390ce04a8f16381807a3f1886622c885e2cb8b36103845a389900e3ed831269895ae3de412b3e48b1600390ce296886622c885e2cb8b2a5b58bca24d88ea3de40bb01c807a3f1800e4338a5a21988b221793be39795b264488d638998ea11f89365b68f7101ec00e4338a5a21988b22178b2e2ca9aba3318bca3c993be01e8f9201c845609e8f6e56c8f8a3e8991227781c254091f101ec00e433886622c885e2ca875a01e8f5a63a806e501407b00390ce296886622c885e2ca8b2e6ae8cc62f28f263bf88024428fa24918e3245d840e11884766038b062c08f9a3dc8fe61fc80660b0811e0f286f1003c86622c885e0038f922a0807a63a8c463dc80ba3f182b26ae89362cb8b2a20d880604a8f2a54b844610b90726d48fa104acbce5dc8cb23f999623f840bb21988b2217800e3e48a8201e98ea24d8c463dc806634784a25268fb6066855620d94a658595ee6a588063e88f823e6826e02b841a509407b3e396ea3f1400f0038f7a494869a3478fc601e812a3dc407b299886622c885e2ca8b2e2c5800e3de869a31f8bca3ca93f23c993be3478fc601c884a3aa808602e400f01c8a662c5886622c885e2cb8b2a2cd89365b58f263ca8f164ef800e4fc8e063f19a62644807a4038eaa485c3126a5407b01c807a4b88fa20d58ae216180d2645921659b8f994b8c33e621407b06481c201e8f89034c3561ab8bae14a8586130400f2c5886622c885e2cb8b2a24d96d63ca93f24ef8072299800e3dc93fa1149401003cb1621988b22178b2e2ca89365b58f1a4e98f2a4fc93be01c8a662cc884a3aa80ba00380024b8837610e907254980d22ae8fe23e087ce32c9aad4b8c04a0cf81ee3e8826e0a181463f3c1023e240bb01c8a662c5886622c885e02e92e663a89363f340bb01c886622c885e4ef837610e907202e92e204f96c21d698ea035970e3e24fcf01281ee09b95a53aac40e12183760cf8fa1311c86622c885e02284a66648f824b58fc63e398ea01b89362a0886622c885e3118fb62cb8b366ae8f8e63a819a6168d863628e06479850a4509a15311c86622c885e2ca8b360d491a20e783963f1852e168858a0c698ea645829e3114e2721988b221788d663a893601b8e264038eaa3e4808a1004eab296886622c885e2cb8b2a2c5875a200999d389ca5a21988b221788d663a8b2e2ca881e3898f922c5845a24d987262296d5389ca5a22c885e0d4859611a949a6cb98ea28a8f8a24d8e266a98fe51c2c86622c885e11a98ea0d4859653d90ce2eb921e3e284721278fa23dc80f20a0805e3aa8ad22048d8e42c8d6235a875a6c2911e6b58fe63f58cf61c18fde2969811100c86622c885e11a98ea165949a0e38a8a0cb8fde645856e100446b16583522eb809206f97364d8832e3cd870a0e344030d485962198bae4878f8a1008fa203c94f643388b22178b322cb8ad211a8fd620289c63aa90b21d69ad61fd8d863da9a863f986b65cd98ea01b892e3d14eab1658a8e02686731d1839a575832e4d8446b0d4859653d90ce21988b22178b2e2ca95665e592d642c8fde3dc8a5a1d6880261c8f7a0248ea9100c35216588662eb921e3e288b22178b2e2ca86ae5e496be5cd81922958a8e2a298ea42c8fde01b89362f48f2a4fc807a3d1900e4b58fd509ec86622c885e)))) (q (q (q (ReplayFast.packedGroup 6 0x5bf8fa21099c11099cf723f5881a16d8b9601888b2217845a0998fe232d83ca3de895248397c653481be3e2826e28d96fe03692a63e881263f992ce53543cb1169c11099cb962d38f2270498e9071c1d63f7886622c885e00395ea42c81c614b826663a8572159854e3f18fae64483ca3e884ea002800200184e613c90ce52f846113cc00e3f5886657a90b224b8b9622c885e2ca8a7a12a99d21cc8fe2629883e5038f826db95163e68fe62a98c8a2709435139c1d63f781c614b886622c885e09998ea15c8fc61598fae15399120f28fa257a90b20038d02345846243343cb0038fd621995ea42c892e2e588b22178b322cb847e0d586ae1619b2e1468db223688ee3e28fbe0f298220a28fe24338cb620584e633a8fe64a389ca1a29439139d6b2139872113ac86622c885e071826663a854e64485663eb85723f1800e3f581d63f795ea42c892e14b8b963e884ea13c90ce1188d022d3863a57e8a366cb85263e2865a1ad869e03c8fe630e8c9e25f89fd118c42a3f5892e01c8b322cb8fe2118826e0a282a23e28f821ac86361c98cea3d58fe513cc4aa02f883e62e95a913ac92e01c8b9622c885e23681c23e2828a0f28fe211894ee3f6446310a8cb61f843cb3408b4e5ac426707181d63f7886622c885e0219a423f185b24a58fae14d8fb5071c8660758fde57a90b201c8b9622c885e0038fd60718fc60998f7a25480860f2991216a81be6eb82066f1955a3e0826e4338fae1b184563338fa20cf93810f2c2663de81c63f1886622c885e2cb8b360d083ca36d8e063ea850a19a866619b81923e28fa23f982d604094b90f2c1c63f188660758fde57a90b201c88b221784660dd8fa2103845610e8fda41c8a7a2b88aba20f8b19099c8660758fde57a90b20038fd624b826509eda620669421099c00e3f581c63f182ba01a81d63f7886622c885e1ff875a37080823f68e5e3988a7a3ae8dc65d084663aa8fe66028fa1071c8660758fde2e588b22178b2e2cd800e3f595ea02f81c642c87fe1d6827a1e18e563978e623818d923718266644859e4a598ea3d18f8a070921e5bf833a3e8945e0dc8f6e104831a0b0cfda503907109ec75a23d892e3de85ce48380860c18f8a4a797c603d81923ed834262482670d09a621428f7a06480864a741db0d58405075c86622c885e0758fda2cb8b2a0038fd609990b21d9874629f915620b94c266898ea23d8f7215f87162f48f8a3ca93f2076426721988b221781d63f68b2e2ca800e3f587fe24a80721d687866678e5e15f856a15d8f263de8fae3f18bc616c8cae3dc8fe209980e5075c86622c885e0038fd6075852e15f855215a85763de99123eb8fc606f817216c85865218f723e890b2207845a2b49839075c00e3f58cc221988b22178b2e2ca8bca3c98f2a3978efe3af81d61c59ba2202900e3e88102071827a42c892a6be427b02f87661d188325df9a3223d9aed071c86601c806a07141d721988b22178b2a2cb800e3f58cc22f28f2a3af8f2645d81d5076c93201a8f45075cf8a0038fd6271880a01e900e02f81d609b82960a2827e3f18f7a3e0931605987aa08741d70038fd6330886622c885e2cb8a064a28932071d0b26ea8f7901ec45a01882924ff400f00390b201e803a1d1882a3f78866559927e22c876668095f667e8f9221794c21e498ea4338f722c58b2a2cb8a5628b8a2a016845a076881223c8f8a0718eee35a8d7644f92463c28f6e2f2980e3e88c7e58b8fe504ada623ed407b00390b220a803a3f78866559927e22c876668089de27695f667e8f92530885e63a8f8a3f990ce3dc8a563248aca0a093dd00ed97e219400f0038fde00e8f9201c886622c885e01e8fda344869a63a812a27789da2378f8a3f996321d6819603d8fc66ec8da2354833a0cf98223e8412b0038fde21988b2217807a3f68d124808b9629e8bea66f812a20d93ee4038a0e02f899e1f087b62d9911a13d84f204c802904ac12a3f9803a3e488660038fde22c885e01e8fda66f852e344920220d96324fb88062838fc609b899e26884526e98fe23e091763239a2104ac86622c885e0038fde01e8fda344920229e8ade20d958e2c4407b00e8f92219800e3f7920204a8f7a1768f8a01e8fe62768ce60758f72036845a2078a6222c807227c92124fb875a3f1826e54e915235a873e4478e4a6058ea224e41d70c293ed04ac00e3f7807a3f98ce600e8f9221989da29888b2217920201c87064fb875a2008fc609b845615c812a6e9900e0b9883a3e286d206580f63e8833e4e4412b15c8b2e2cd8d6235a8e0644f9a6211999123e88aea58b407b00e8f9221988b2217800e3f7920201c807a31f8ca23218fc63f88d0e3dc881e116899e1d68aca038812a63a81d64fb826e0ba91e22758f89075c9ba27791e20a08f8904ac30e1739952536407b00e8f9221988b2217812a63a8a622cc8b2e0038fde48080721d688023188aca3e289de01e991207081d64fb8d1a33f8fc63f88456) (ReplayFast.packedGroup 6 0x2e595ea42c80722988fda4bc8d1612a98ea0659b7252880f627187fe1d68fa22b1833e5fd4317039900e22c885e0718a562998a5e42c8fda1d98846023812b1d18795039c26608e88b22178b2e2ca81d63f181c60038fd6018812a3f78a6629790b23f6915663a893215f9be63668f2e2f38cae0398fe104ac8b221781d63f181c62958316534812a63a431722c885e2cc8b2e0758fc60038fd633a8d163f990ce6a193b6139412b22c885e2e58b2e2cd81d63f181c60038fd60c590ce29884e642c8d625398e0616781290c5c26606580da01881d63f181c6295800e3f5998a6dc90b23e8875a0cf91da03b42670718f8a0c590ce29890b22978fde57a8f7247f876622c885e2cc8b2e2cd81d63f18a560038fd61d1980609984e50c5c1d63f184963f988b221781c6295800e3f589c209e8f7220380e21c58fde2e58d166629b7242c8fa21d68ad64bc8d5a63a8d6203b427b1258fe60038fd627088b22178b322cb84aa20f82e25be94120519ace3f88fa203590b23228ad61ff875a23941d70718a560038fd621988b22178b2a2cb81d63f78a66297857642c8fda45598ea24c806a6728f2a4fc8f463e287461c599a240341d721988b2217827a3f681d62cb81c6295800e66280f642c80721d683163ed8342150866a69e43171d68fd61ff807227180f60a588b2217831628f88d223788ee10898ea15c892e0658f4651a8d863f994fa338962e3e844232e588b22178b322cb85aa6f184ea0218f663dc91761149ba50c5c75a3f587fe03d823a2e583163de895253381be33889e90c5c07215c892e0658f4651a8d923f98d520ce95e109ec00e3f581d60a5823a21988b221786ea0718a56298845633390b21d991fe57a94c23dc87fa018953a3588d6a35d92064d191825f087be1ea89c6001809663898ea0c5857206581de47b8222083822e3e041d70038fd621981c607590ce29890b257a8f720af806247f87663e288b22178b322cb8b365f09a0e025826735898ea38191366989a86644987e58841d73e288662e588b221781c6295835e0038fd60758fe661f8ade33897fa319865a1b886d61b98fb60d68c0e3e885423ea8dea1088e121d9917645e90b220f80723dc82be4ff41d721988b22178b322cb800e3f58ca60998fa2075900e57a90b26a689c21ff875a03e8ad661341d70998fa2108800e3f5886622c885e0718a5601881d613c98e9099c00e3f58ca621988b221781c6295826663a806a09e8f7211484f30038fd60ae886666290b220393fe24b9b2909ecae221988b22178b2a0038fd657a848604090b2051892e0b28f8220f94a22708b1a33e8aa62ae8fe250d8f99099c8660718a560038fd645590b201c81d65fa900d075cca60af84524ff8d6645d93a638d81d614b85aa1bf866e3ed41d72548b9622c885e2cc8b2a55e9a4e2fd8f822d38fe22629aa9071c00e3f5886622c885e2cb8b320758fde2e581c63dc80620998fc60af845209e8f7a25493fe3588d6a35d913644f8f0a46084f213d8fda1618ca66a689c23158fa2196866e64485aa67f45873e28fe661f91de2b78ce214b97fa11986e63e844f73e281ba20384520af8cce3d5910a6128fe661f8fa22b187ea1b98c7631e8cd23038fe25d497463e044f30718f720038fd621981d63f782663f1827a3de880e22c885e01882be11493fe45d8e3635d8f0a2cc8b2e13c8cce6078f5644299123f98fa216a86de67f44f30038fd621981d63f781c63dc82663f1827a3de89c620388b22178b9601882be11489524ff917638d8d6a44f911e35891362cc8b2e3f68a7a66290b21d6877e6b5873e3918e6a13a852e119985e2b644eb4778bfa3f98c7e6cf427b0718f720998fc6114800e3f582be018827a37192c64ff427b0038fd621988b221781c63dc82663f182be114857213a8d922cd8b2e018827a64481d63f784660dd8fa20ce804a4fe892e42c87662a1930a6088ac661290cd13ac06245d93fd09ec3425109a61099c1c63dc88660758fde22c885e09e84ea3f68a7a09984266dc8fa1099c27a0998fae21988b221781d63f78b9613a8fda4bc98ea159800e3f581c63dc82b629e806269f991216794e62fe90b223d9a8913ac27a0998fae0718f7201881d63f7886622c885e11684ea173859e63a9a7e3ed44eb0718f72116827a0998fae01888660758fde2e588b2217800e3f594e642c84f23de920e13a8f8a3ed81a64db44f3208845a0ad892e159804513ad4d206f8a362e744e70388822116807601e8f7a0f2dbda3e2427b0718f720758fde21988b22178b322cb800e3f58cea3458fe6433845a3d542670758fde16d81c63dc80622198b9622c885e0038fd653990b220682663ed834209e90ce11683ca3de920e3e280da0a481a60498d62118c75a35143cb0d0881a0ad892e6fe427b01888662e58b2e2cd8a7a4bc8bfa63a88f60ad854e09e42670718f720038fd621981d63f785b62e594e642c88b221782663f68a7a4bc8bfa63a88da)) (q (ReplayFast.packedGroup 6 0x69805214f8fae0cb8f365a7816a0e3826e3dc8f8211c882203681223e88d620d1868e3818511014c8660398f920718f7a11a8fb600980423f78136433800e3f58cc20758f8a06985c602488b22178b2e2ca8b362f28f163818faa142868e00d80523e895962a390b224a881666741d711a8fb622c885e5e88f9a2cb8b2a2cd81ba0b684226f88f362f2814e0598fae3c68f82479861613441c72198136433800e3f580423f78cc200988b22178b2e2ca8b360398f9224c8bc63ca8f164fc8e060718fb6066855604680363d1834607b8f8a3e882b60a8900e3e0808a02d972d071c86622c885e2ca8b2e0108fde04d90ce0038fd6330802624c8bc63c98e5e0398f921c282661008a8e02290b23dc875a5b6411b0669831010c86622c885e2cb8b360398f922e585ca2a284625af826663a8fa23ed819a0d181d6144850a1a3869214e81c63e28fe63eb804233a811a53990b1075c8660398f922a285ca5af8fa222c885e11898ea04d90ce0038fd63848e1645d81d609e82c2403892e57a90b1075c8660398f922a282663ed85ca5af8fa20d188b2217846263a819a0038fd60a282b63e2900e01095ea07542c338593f2384917621980e63e48a8a0998fb622c885e11898ea06685ca5af8fa204d90ce0038fd609e900e5a795ea3eb90b214e806e07b427b037805e10d882204941370398f9204d8fde079c5ca58741370398f922198a820998fb622c885e04d98ea06680262cb8b2a2cd800e3f5855624c8bd23ca8f164fc8e0614280363d181ee3e282b609e900d04dc0e63e488662a082663ed84a200988b22178b2e2ca8b360038fd602485c66fa98ce455959650692223e28fde42c8fa23eb833a069892a1a3853e2f491aa144402721988b22178b2e2cd80e63e48a560998fb604d8f8a06982c23f780263de809217195963e883461a3851238291e60be8fda12881e650683150beca560998fb604d8f8a069886622c885e2cb8b360398f920098f7a17180925658fa20d1868e1448e1234e917603c97a23e682c23f78a5a10790b20fd96066fb8af21278f823dc827604841e722c885e5e88f9a0248b2a2cd84a20e89332506831a0bc8fae13386163e040270b08fde04d8f8a29582663ed886622c885e2cb8b2a0038fd615589320098f463618d9a3818f2e3ea98fa2f3868e1a08fe632b8cc23e88fbe3f88fda2ba8c0a23840270398f9200985ae3eb82c23f7800e3f5893229582663ed855604d8f8a0a281a621988b22178b2e2ca8b3600d805e01b850a40390b23858e1a12793f23cb81e62f381523308f823f680b60be884664e40270b08fde0038fd624c8a560998fb615581363e2828a069886622c885e2cb8b2a2cd80e63e496be3e883461428e1638693f23cb9bf607b8bce403805a01b8cc212799ce0e790b23f680262938a990b0ca5621988b221780e63e484620b098e9118c5ca02494825f2941a1c78f350b0ca560998fb621980e63e485ca5af8fa20d181363e281a622c885e2cb8b361a3851203c8e1634c800e3f5828a090c9c6090413729582663ed886622c885e0398f92010813614b96be3e884e610898ea155853a0668fde3eb8b965a78f72046805e42c876647f809a252879e50687fa1c784e9046c19a01b800e3f588660398f925a78f72206832e3e888b221784623588126046843610680aa0b044630d1846113ac8660398f925a78f720d188b22178b2e2cd84ea0498d62381851219f86923ef8fe6189978d13ac8660398f925a78f7222c885e10d841a3f697de41c442314b920e0b68421139c52e21980e63e4826e0718f7a48384233cd8fde0c5c53e3eb41c70398f920038fd614e82b63eb969e403413729580420998fb621988b22178b2e2cd80e63e481c65af8fa20d181363f7920e63a819a1428e1238591760c581d707590b10c5c8662e580e63e4800e3f5876647f95ea2a78f720ad805e026879e50687fa6a841d701b875a355413729582663ed886622c885e0398f920038fd604d8e1a3cb81d623d89323de809206e82da486413729582663ed88660398f9207196be3e8834622c885e2cb8b363ea850a1a481920668fe63de849602482da43395da04d41c729582663ed886622c885e2cb8b360398f920038fd617185ca63a8fde24c819a0758f2a3c593f2381850a00d834607b8fa20ad8472071900d075cb2e2ca98ee2f38fe633084963f641c721982e209e9ace433813729690b1010c86622c885e0398f920038fd604d852e17185ca01098ea24c8fdd04dc0d60398f925af8fa2037900e127808a0b8813600599cd010c02e010803e03582663ed886622c885e2cb8b360398f920038fd614281d63858fe64fc950a63a81ee0ad81c5099c0e63e4870a52641d700b804200f80d621988b22178b2e2ca8b360398f920038fd61428e1638693f23cb98ee3f785ca5af920e3e898ea03781ee071d00e0a8849e0229bb63e040e721981d63f181c6295800e3f588b22178266039900e0c58fde) (ReplayFast.packedGroup 6 0x36c76264990ba5ab92f6436902a26f88fa067806e1de8e563978d424698eba2da80da41885ca2a2849e2fe949a33a90a22de90f1036d92642e92f640a806e3a48f122ed80da0159a9235640db64990ba29892f640a806e5ab90da1d380d603d80fa1fc8f8a42182e211f92fe001932a43b8cb6687942e6e340b73dd9015010c2da3e2402715c95b9003c00e3f580e63e480263f1886622c885e03c99120d480b603681d63f78a8a169813663a81c6378809a42c892e01041c7002837e0e741370398f92009886622c885e03c99120758fde16980b603683523f180920718f59010c0e63e4802621988b221780f264481d63f785a604d8f8a0d48bae3f1800e3f580423f68f8e63a819603d87fe51a8fe663c88d260d40430398f92009886622c885e03c99120758fde1698a8a04d8f8a02d80da0d48bae3f1800e3f58cce010881603d89c61d68a063ae918239c8e3e2b186fe294865a23b8525075c1363e280b6036802621988b22178b2a3f180e63e4800e3f581d62958a8e09090b1075c02607590ce04d8f8a02d80da21988b22178b2a3f1800e3f5823242c8a5a090c92a4a142330398f9221988b221780f264483521d9809a08c8f7a168957e601423300981d6433804204d8f8a02d80da0398f9221988b221780f264483522cb8b2a3f1800e3f589326728f2a3c692464fc91e638c8f46450929a01783963e8847640341d70038fd60098fc633281363e280b603680e63e4886622c885e03c99120d48bae2cc8b2e2ca8a823e398ea06599ca3ca8f164fc913601482c21d990b104dc0b603680e63e4802621988b221780f264483522eb8b322cb8b2a3f1800e3f581c204d98ea07585a61628fde3eb8cca24c99ca3ca8f164fc8ebe44d82420998fda0b0876628f88de42c87fe457806e5cf897e07c8fe605381521b88f8214a8c7a03284c217b82310b0ca5260d8ae23f99a9a3e8426709080263f1886622c885e0398f9203c991207585a63f78b2a04d98ea2cb800e3f599ca3c691e6450924638c8f2a4fc8f263979176332858a3eb80b60368352010870217f907209990b20268396639848e3e8827a3dc426724c806e29680522059599090c0e63e4886622c885e03c991207585a63f7813602d80da2cb800e3f58a8e28c8a8242c897a433928a26e9621075c02621988b2217813663a80f264481c20398f920d48bae2cc8b2e2ca8fc60038fd62ea953614985223f98fa219686ca32984c20cb81d63f799ca0908f15075c0b603680e63e4802621988b221780f264483523f1800e3f58a8a3788392026808a10390b23dc86fe24b881a35b413721988b221780f264480e63e485a204d40b70098fc60038fd60a580b63e240db14b80e63e4802621988b221780f264483522eb8b322cb8fc60038fd607598ea15e855e3f78fae2a2832e3788392016809a022840e42c8f7224b881a0368f8a0708baa54d8fe63e88ca60378126358824344d9a99036c196036946a3f98b8e3f88cbe47041d70398f9221988b221780f2644835202481d667b9611075c52e04d8f8a0038fd60098fc60398f923e390ce333809221988b22178b2e2ca8fde5b288f649d90b229688162f18f2a3af977904dc00e3f580263f180e63e48f8e4338cce21988b221780f264483525cd865a2eb81be14880922cc8b2e2ca86da2ea86ca3e88fe61308ace0cb955a3148de246388f63d88fde2958f1d03cc0262198fc60398f9203c8f8a02d813615285321518fde3eb8f7a254817202481ba4ce40b7009886622c885e2cb8b2a2cd8fc60398f920038fd609b82be0ae82ae4038f7a3e080b63e381ba6eb81665a090ce6f78fa23b590b104dc02621988b22178b2e2ca8b363f1800e3f581d663a819a04d8fde24c99ca3ca8f164fc8e0607b8036046413721988b221781d663a819a0398f920038fd60908faa38593f204d424300980e63e48a8a2198b9622c885e07598ea06680f23e28fc60038fd6196866e199865e3f9987e3e88fbe2ba8c7a0d38c762948c0a31f8ce21d98fe243390b2202804201b892e69985f625f898a17e86063e08fae032817e08c41d703c802621988b22178fc60398f920038fd60248f8e3d690ce1038cce412865a19b86661978fe661f8fa23ef8ba22ba8c7a0d38c763028d2a17481c70df961103cc02621988b22178b2e2ca8fc60398f920038fd60a5866a03c8faa0718e1a3818fde3cb8e2a33299ca4eb8f7a1038f5903cc0263f1866a069800e3f5829621988b22178b2e2cd80e63e4854a14c85463f78fae3de832e02496120ce834e1448fa238580f234c8241071c0263f1866a069800e3f5829621988b221780e63e48faa3858e064fc8e2a0718f8e3d690ce1039255071c86622c885e0398f920038fd663a8137014955642c405301b892e07b40430098fc60398f9210c845e1128fa240390720229c0d009c0e63e4800e3f5886622c885e2cd8b2e009813643380423f78cc20718f7a02485c65e8846a3e68fb60758f8a))) (q (q (ReplayFast.packedGroup 5 0x3fa892e0ae82163fe80c636291e6087971200a814f3e1814e18084d1087cb2a2168b360c6832a13385fe3e740c72e281ee3d1819206680c63e242172cc8b2e44e40f321891ba3ec808a2a299263f4806e1d685ca12780f25af949a0e78cea3e98fba0ce8ffa03e8692066853a69d41d721899262168fd201b875a2cc8b2e2cd81d60858f962a2808a0878fca5ab85ca03c8fea5af8cea24b8fa63fe877a2b380fa2708e65087c86246e8fb26498fd201b875a1da855e02e8fea24b82ba1de8e5639791363649a8607b8f463fe81920668f8a2e280c73ee86e253840bb21891ba3ec855e0228a8a6498fd201b80be1d3895a20e96e20878fba066823238593f202e8f8606080c64ca8ac108cc506142866e48e86660ce8ffa66a8fa5087c5a637899220ca8ac1085c8626498fd201b81d21d680be298877e395911e38191363be9a626068fba3e981de3f28dc246b8fea2a9883a5b841df0d58b9a21896ae167847e5bf8fea0729a8604096a63fe41d721899262168fd201b81d22cb8b361d38c7e0718f96298877e3958e5e3988e063648dc66988fba2e681d63f296ae1678fea3278cb63fe8ff61ad8b4a2e48a3628a85261468c7631a81ca0928c0a1c9863a13041d731f88623338cba11585723fa8ff60dd895a475932a012826e05381dd071cc7e2188a8a02280f23f28cce3288fea3fe895a2e28bea32e8b4a3fd40f3172849e57297a5036c00e6498bb62178e963a490ba1d88e4e3c4873e03688f6480896a22690da40a819e01b877a3958e5e6278d922da8ec242b80f231f8c9e32d8b7e43b9a1a6de81ee14b854e2fb8a8a41840f3003885e64990ba1d88e96393873e0369202436896a40a806e3b090ae23d877a3978eba350819e26f889e2258ea602f8a0627d826e6de82a2263821e59d90762aa80f241885ca2a2849e02298460e780d604dc33a01540f3298844248c40db1d8992642e80da42b80f2418845601c8a621df8e5e4478e623648efa37193ea43c813640a85722428dc259c90da09b8ce6475413764990ba298807202f874e05d80864ca802a43b831a32e837a46b90962aa833241d40f303690ae3a48f121d8992642e80be2ed874e21891ba02280e640a8176174995a636820a4ce932a40f90da09b82d606490ee26289be23e8cce5d18f8a0738e8e3ab80f66c284fe2df40e742590ae1d8874e067806e242855e1de8e5e36480ba59c81ea40f826e0a1814e26b80c608d822e3e2932a0858655) (ReplayFast.packedGroup 3 0xcc95620b5897e3e78f863e28aaa4e840bb181837a1568df1020c00e2189926036885a3f4875a2cc8b2e2cd81d201b81d602e8f9629880c63f296ae3fa8082395911e3988dda38191363be8dc66988fba0778fa60cf842a03e8ad260683f22be836e32d83c22ab40c721899262168fd202e8f96298806e02f874e3708fea256883a26496e25c98fb20318f8606082fe665932e631932a2848ce62b089ee09683da05040c72a985721158b2a2168b360a786024f392ae3e78cba2af8ff502ec862649885a3f4806e2cb8b2a2cd876a02f874e46e808a0718fb203c8fca15780ba)) (q (ReplayFast.packedGroup 2 0x65c997502ec862649885a3f48b322ca8b360318f9601c80b9031c8624bd8fca25a874e05d932a3fd8cba02f808600a85d205b832a0828f863e7826e0b5898a2aa8c263e28f52271968d02ec74e02f8176021802a0c6886225a932a3fd92f63f299263f48a6211580ba3ec8b5248d9726) (ReplayFast.packedGroup 0 0x20c00e1d38862036885a0208f7e05d808602e8fea0c296f2)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,108628),(4,7931279788255777),(6,15970888682637),(8,4006811095183471254),(9,896236630533468332558),(14,33479305417),(16,25946305054),(17,491939214681880987451409),(20,5047449490793968150),(21,15134095467617288),(29,2510507408733730251278),(30,9577927538916881),(31,4903897250654329868),(32,8777420815771728),(40,13838566904465),(45,56172560),(48,14663200094865),(52,7577927870668438),(57,41442452619305151235063360468856113177),(58,600479585714349490577928),(59,9576821316399633),(63,5155183281007771158),(69,1181764530041637837832),(70,5588728963255520281),(72,2510795638902516621838),(74,15970888682632),(77,15140765551827976),(81,16585058230926),(83,745710332844216108728740402),(90,7577927192752776),(94,4493516859505732249),(97,14663200096413),(104,7444210364764941849),(118,8387168023960206),(121,33483489961),(135,2844659626145348874293),(138,13287999486612),(140,196794652059152701835131678909462),(158,4903898900731015697),(201,13287197856392),(218,10421728492671524),(227,12668050425992),(235,20486873177131),(237,25953659563),(238,8316798071296652),(242,17140057190942),(244,261586785411816273783038478),(255,13286391493262),(257,4294230028267637902),(280,4493762806377960089),(281,5335925607798428168),(282,14800639578777),(293,17555869500063),(301,41085855795),(302,41085856819),(311,1071498713975145902614),(364,14800639046289),(375,610486200316618926561512598),(381,309901178673857531306322952),(395,17622440972960),(399,7753847980243604),(400,8914932665239692),(402,34004623533),(403,8916788758788748),(404,17418419524253),(412,595889078927108588630789256),(424,4565961822544420509),(425,7824218603207318),(426,4620675383698242753),(431,2328639153098431472268),(435,9024756607466679),(436,8989156287815855),(445,2953734268966408317472),(449,9024756200615617),(464,30254928520),(466,15490525270673),(469,2593896906614018157576),(471,5912387944817395720),(482,310057376984797263564140040),(483,8988605186148545),(489,28094572680),(494,33482445510),(495,33473006733),(509,15101667406023694),(528,8494924599494825),(535,29928532),(539,1182342330551413776904),(540,1549980323915032207827464),(541,5047026106874735624),(547,293094636740389195214762504),(548,548690712720716555626504),(553,16864903239816),(554,8776399171433096),(557,5912387875158394888),(562,7642263195391659030),(565,15490789764761),(569,605636479971940987079694),(599,16591648817817),(600,17143552119494),(603,17143555265208),(604,4494257383144772249),(606,17072551989400),(613,4565574178665753236),(614,4619617374197351069),(620,4565150378528942220),(649,209010),(656,17624583205033),(667,8261667443240),(676,8177576982186153),(685,2039292883483513361),(701,12956660216680496),(713,9023792378643113),(735,25718027251254),(736,25717221665846),(737,25718026972214),(739,4602590408401055925),(740,4602590410016125111),(746,8986814314269855),(757,310057506562964839338641464),(767,9024342806850201),(769,50767394362),(772,6345580615380803616),(774,7714674768025278556),(778,3507191623046518571565),(781,8459739817128593),(783,4566244057063717050),(784,3248937204706228609056),(790,310085877600953651263725088),(792,2310319824112488991),(835,17416283062929),(843,209703),(844,219935),(845,6362182751183186952),(847,178263658765750844515810220452878),(848,221001),(849,14535961142107144),(850,7330465538450056),(851,14817436118817800),(852,14958173607173128),(853,15098911095528456),(854,14538717452602382),(855,209677),(859,2962290510123279331857),(860,293051913503102592335747080),(863,209685),(864,207639),(867,9577920825664008),(869,13492281485448),(871,5065357577051450382),(873,7612489329086497),(874,2732301848115851571720),(875,209701),(879,1986488017523348627481),(880,3982509650235929),(882,1403725620440247356125192),(883,209707),(884,213805),(885,217901),(886,211759),(887,5462874954340030524),(888,17135755937928),(891,209715),(893,215861),(897,211767),(903,209721),(904,213819),(907,5787134127510706236),(912,15172036150201358),(915,207685),(918,572302545558450313904136),(919,217929),(920,219977),(923,14785008057224206),(924,14960929917668366),(925,52240624724),(926,7588219999863213078),(927,207697),(928,199282),(929,201330),(930,3248936218924930861600),(932,205426),(933,206962),(934,7732335187939068950),(935,7768363984958032918),(943,220001),(944,534523649477793817047560),(945,572450336175229708018184),(946,17139119787204),(947,17625662706329),(948,8493272914797192),(950,8775570502532761),(952,534495726031587896732689),(953,8494924599495876),(955,9575653216891409),(959,217969),(960,8777502049813193),(962,221041),(971,221049),(972,3470243950138762756664),(973,14799025291417),(977,5047450521585857032),(981,2292129228191220272),(987,5336244947206820360),(994,80926),(997,28766692904),(1011,23526186526),(1027,28491950096),(1033,28494047256),(1047,28498241576),(1068,28506630216),(1075,32267886676),(1089,6633810030397251631),(1090,6633810030397260335),(1091,6633810030940422701),(1092,5929837186955619336),(1093,280886912814082275051580948),(1094,17624594489520),(1095,215881),(1096,28643005081),(1097,572450462384192737282056),(1098,3753199317222234248),(1099,181017),(1100,16589356618376),(1101,211839),(1103,215849),(1105,1155104665562497695764),(1106,5064864033765858312),(1107,168721),(1108,251835034368034866154707976),(1109,32402150041),(1111,12393708111573024),(1112,181009),(1113,1182342260392192138769),(1114,158763964664842972644251820079),(1115,17418430022325),(1116,16593123892905),(1117,217873),(1118,17557486948560),(1119,251834877173442669734796296),(1120,221025),(1121,292976355784443220677904392),(1122,8174822958899848),(1123,8175374326646920),(1124,605636461885660962779158),(1125,310057506400483479630934038),(1126,8988606531973777),(1127,8776880615681717),(1128,8176061791687304),(1129,7444104811787357206),(1131,6633810030940422697),(1132,3959082386136856803857),(1133,310057487953526095423490056),(1134,28635910801),(1135,16592588346009),(1136,2309261947070849544),(1137,605359165226301541063688),(1138,16797807252116),(1139,30249675421),(1140,251872877917614544046790664),(1142,9610149049670664),(1144,520328753705214961523720),(1145,213813),(1146,17626476942008),(1149,158759000986519770752079375374),(1150,646502072848092503052),(1151,65385161),(1152,65389273),(1153,211743),(1154,7507762998227596),(1157,8494924463169681),(1159,4439119960934796447),(1161,8987506349539999),(1162,17622441474705),(1163,310019653681432569763618824),(1166,8777911106044479),(1167,7577305897838728),(1168,1117904932640416608776),(1169,215929),(1170,150076510120385714030605257745),(1171,2003466163764690004749320),(1172,59093657),(1174,6777678926930274857),(1175,7614145052379272),(1176,7931148938610824),(1177,8598273987531412),(1178,310019635234405368446863368),(1179,4439931883431222440),(1181,56988313),(1182,158691301353083484957482171933),(1184,302808701591804741159252021),(1185,572478132499888432508959),(1188,3470243950759386327608),(1192,3483228186673750664),(1194,4619617374465769105),(1195,310019635234405988536705056),(1196,3470171716624073130552),(1197,2952652102614654933536),(1198,605581031477270846140464),(1199,5773654381763256352),(1200,310019653681149442156416008),(1202,10949911499541518),(1204,3753797108889884808),(1205,30249669265),(1206,4493516584630977181),(1207,13491070382728),(1209,30245204625),(1210,9023792384922257),(1211,4493161503968277128),(1212,17144230544025),(1216,12393227073913361),(1217,310043145429866935758635030),(1218,8777295076093615),(1219,8425031514540168),(1220,4922438867818143776),(1222,4438345286137236630),(1224,15146253621357),(1225,14319994591837),(1226,8918786335148180),(1227,17622441736849),(1229,16936181779567),(1230,4493196687398480008),(1231,8777844838990505),(1232,309943947955240559853186068),(1233,215833),(1234,8492100783514248),(1235,16593128360093),(1236,8988401308626607),(1237,17418433168041),(1238,2026855985640061049778696),(1239,16587342298257),(1240,4438345286138547350),(1241,6849983638629810733),(1242,3843870131291234952),(1243,1062563220472335707144),(1246,9022690180825757),(1247,8175442376086152),(1249,378435820702488026422280),(1250,331083028771242920909832),(1251,491939088476361591364616),(1252,491772760759011932380168),(1253,158763950442223149342263107094),(1254,4493197650413040276),(1255,34007759513),(1257,213885),(1258,195345),(1262,8494925140296352),(1263,217897),(1264,7659993914521963534),(1266,5552520601974100500),(1267,143852766069848125283293737480),(1268,307658581427764560989302840),(1269,8174891678896165),(1270,7931836927638614),(1271,2309826416371580945),(1272,4494257384354595544),(1274,6633774846025171504),(1275,17622443339936),(1276,219929),(1277,8494305050462377),(1278,2584131728224009331208),(1279,9576821448253960),(1281,1118121667546507915784),(1282,6345545293569763920),(1285,128980712002122559220074421256),(1287,27019780750),(1290,3877440394924561),(1291,3248937204707034675737),(1292,158759133683805109171976945693),(1295,6363590748308267040),(1297,7330466743262348),(1298,3158476914537339016),(1299,8777500300783776),(1300,2953789297323547054624),(1301,3302592102615296136),(1302,2953789297324352356369),(1303,491939214682844135707174),(1304,456414002296564523381851205680),(1306,1173118747067010526222),(1307,109653),(1308,33316710965),(1309,8989158435279513),(1310,9024342807375513),(1315,9023792647066257),(1316,4620179770492396168),(1317,9024341599678647),(1318,15968870686889),(1319,15967660888742),(1320,17624595026096),(1321,34423004841),(1322,11547632702886468),(1324,13238136268968024),(1325,7614620440539793),(1328,15971964261062),(1330,8777501778485424),(1331,9024341599678105),(1333,3396511228766306983441),(1337,9024343478473400),(1338,9024343482942136),(1342,7442519860260908046),(1343,4494256075185929881),(1345,4060818143192623244),(1347,2861536224931741453334),(1353,17418433169548),(1355,3958414689484041892369),(1357,4438028556992855702),(1358,4902735617562780168),(1359,17624591579801),(1360,1117904932639477100561),(1361,5047133657293142553),(1362,6802632446124680),(1363,14663194065561),(1364,8914930513553548),(1365,33476678313),(1366,7612424369024136),(1367,8777500299706525),(1369,30255452841),(1370,3898687316436267656),(1373,4922438867549708320),(1376,8988951064440495),(1377,8494925409780384),(1378,2509623470652618185736),(1380,8495401334035080),(1381,8176061925642888),(1383,4494081048963023505),(1384,7753505456601740),(1385,15485546603144),(1387,7931078195098257),(1388,5336526422049575432),(1389,5335924920201269768),(1390,1750461550531191310),(1391,4602448019361706641),(1392,8775710366068916),(1393,2583500377995821457928),(1395,310076433066994232190859320),(1396,213149250945457119270542344),(1397,8177576041328264),(1399,4059372761737664648),(1400,8988607471520934),(1401,2584726907062801670664),(1402,33476678289),(1403,17624587141805),(1404,310057506617326141488263216),(1405,32405565129),(1407,6345578552587747869),(1408,310057376930261280256700936),(1410,4349398640511753356),(1413,16591649342109),(1414,14535961144472081),(1416,7825802919505567),(1417,17418433179296),(1420,33483506369),(1421,7568865424569800712),(1422,9024343482935992),(1423,17143552115369),(1424,6345545293569761312),(1425,3258158462858552171040),(1426,3898617636899336840),(1427,3843869924989125153),(1428,8495682663046829),(1429,17416282532505),(1430,4620604807448734396),(1431,17556950074032),(1432,9024618089248941),(1433,8318177030257297),(1434,3248810681705002999840),(1435,2731993594327019561480),(1438,14663197997721),(1439,8494924602639008),(1440,6168900087915148),(1442,9024339047453368),(1443,7732687238625009696),(1444,9024756198240425),(1445,17624595006121),(1446,3470243951102986072117),(1447,25951556241),(1448,6362078852845420569),(1449,8985301409942670),(1451,17141404631697),(1453,7659784599297625096),(1454,14871377054869),(1455,15968870948521),(1456,15485546341000),(1457,13698842577032),(1459,17548074374286),(1460,9024754723421367),(1462,5912705703812041745),(1463,7928601739860104),(1464,16248051441804),(1465,292962188378044291120110600),(1467,17419506917536),(1468,7931145706615432),(1469,32405564077),(1470,34020360849),(1472,15490521322137),(1473,7588147290352935972),(1474,310033404863214873809799200),(1476,28631448200),(1477,3248936219200211419673),(1478,5769012244070552089),(1479,16936996015143),(1481,8776055981967541),(1482,4293877703508573838),(1484,7931630916288153),(1485,7577721443798169),(1486,3977456755955967750161),(1488,6345543368214348320),(1489,3248882739299039068189),(1490,8600477718907037),(1491,2953789297323547834897),(1492,4005894371725882006),(1493,8668642998304409),(1494,309943947955241182094712864),(1496,3969970715506321548),(1497,14868145058454),(1498,6777678308454990389),(1499,8671948923559593),(1503,29043821713),(1504,8916309339368100),(1505,7931145706353288),(1506,9858301665751569),(1510,17555875529385),(1511,159505),(1512,25949459097),(1515,17411972868241),(1516,5462875091240533054),(1517,8176061523251865),(1518,15967527981721),(1519,15967527981704),(1520,33476678280),(1522,4493762806377965721),(1523,7714674768025270332),(1524,8600478255777945),(1525,4602343568848547487),(1526,7612492421611673),(1528,310019653338877039782941192),(1529,3897596462119596694),(1530,16584923755153),(1532,8777500298920081),(1533,1016267097079153171464),(1534,4620675176461872830),(1536,14535963430370824),(1537,15969948371097),(1539,6633775396995244080),(1540,3027449434990085419537),(1541,5912387942937547281),(1542,6633810030397251113),(1545,558107830283007159704584),(1546,4005999924976888974),(1547,5785439974145137672),(1551,7931286366007944),(1552,7332188635878033),(1554,2039504472362996241),(1556,605636407631770579139598),(1557,5048294877796774408),(1558,2584727013234393230344),(1560,3470171717243490299929),(1561,3959135866032647840264),(1562,416214896680152228437000),(1563,307639525453690542984818710),(1564,293118359379192374253072913),(1565,310057377092919801331601942),(1566,14535963430366216),(1568,1182631124707128672799),(1571,1117778478628432256008),(1572,10947155189046280),(1573,605553018206531612584977),(1574,2953734831915555643424),(1575,14539267613175318),(1576,2731128797233131310088),(1578,8773026003890824),(1579,4494077329644538001),(1580,158691258777727347689041173512),(1581,136401098682861771517424835592),(1583,4349860170331935377),(1586,4922016310949602340),(1587,17143552639641),(1588,2584294561294028124680),(1589,83219635784365814341877482249264136),(1599,28909589145),(1600,8984821310766745),(1601,605581031159027724486712),(1602,6907427497779852),(1603,17143555242649),(1606,1664784068989660485136913),(1608,8918788485786296),(1609,33476154001),(1610,8776400116222133),(1611,2953735113390531033617),(1612,3470171787610080707128),(1613,4061100578097668751),(1615,8493750049383052),(1617,16585058235025),(1618,9023790891999884),(1619,8777706457368724),(1620,7860987287912601),(1621,2328765079551661402260),(1623,16591648797329),(1624,17557486936233),(1625,600781533956724311412781204),(1626,16593127049361),(1627,8600133715702420),(1629,17622440948369),(1630,28909589137),(1631,33479306953),(1632,8989156288058009),(1633,17143555250833),(1634,33483501257),(1635,16584655581841),(1636,16591637265041),(1637,15143559838356),(1638,7753502233536657),(1639,293118359379474330672459784),(1641,32397144721),(1644,8989156288065705),(1645,1182342119446254203400),(1646,2520289828011789795336),(1647,17143555272376),(1648,8598274392279197),(1649,2953787185435514257433),(1650,6777679273080947225),(1651,13287599458449),(1653,15135952238289416),(1654,17626474840745),(1655,16587346243241),(1656,7613111966443665),(1657,5047450315426902536),(1658,6345578552587749920),(1660,310019653681327016647352328),(1661,9857472864727569),(1662,30255452817),(1664,30255452825),(1665,402047797232024732310536),(1666,1290388391836963898929672),(1667,9577923241583112),(1673,213149334100483589261236232),(1674,11583780357713430),(1675,3470297994300126954025),(1676,13836275227788),(1677,251872877610596334498230801),(1678,309901317114651366068859409),(1681,4493516511602090632),(1685,4602448913656283838),(1686,491911417866295835115545),(1687,3396510735975716258345),(1688,10915271640896025),(1690,4263984626946577),(1691,3470243950139971498037),(1692,3470243950139971512888),(1693,557885999888015071648776),(1695,1062563220472335708680),(1696,5929556332603253256),(1697,13449173917033057),(1699,4602449464753750697),(1701,8494924463169696),(1702,6886012574028562991),(1703,6852130092830222444),(1705,2291811603406142993),(1708,63553856432028892814726580771204148279),(1711,251872877917440275621622289),(1712,660489851190428348633330184),(1713,155016100535753926914137660424),(1714,1182631125184268751377),(1715,27023982737),(1716,14538782939819016),(1717,14538717855255583),(1718,3251674407291529736712),(1719,33888762547),(1720,2953789297323549155360),(1721,12391576192171549),(1722,1663391069032961535935007),(1724,3257888773887753462286),(1725,293118359090961998097429000),(1727,17419503764121),(1728,11548252384285209),(1729,9024755122393745),(1730,7444422775727996430),(1731,1043991539032076327944),(1732,6345578552183783967),(1733,293094636740389193201496584),(1734,2217868583337911722124),(1735,8261667443272),(1736,4566420531508784824),(1737,2510796239443768648206),(1740,17057624402473),(1741,17141404631733),(1742,4060993510599633036),(1744,9024343209509529),(1745,4494257384354595541),(1747,16590032911959),(1749,4349647124074615313),(1750,2365677428243603501264),(1751,4566420324138199760),(1752,8777500298916497),(1754,17143526113344),(1756,17624593433263),(1757,8989158439739053),(1758,10740669399585),(1759,10464717750817),(1760,13214570562081),(1761,614673405185668664853537288),(1762,714250150604164766114312),(1764,2301059673375340019286),(1765,4620463864878821045),(1766,603199542483420628031679553),(1767,924759624753458706699037761),(1769,9575656576794641),(1770,28909580945),(1771,14799424795281),(1772,5156590859900431374),(1773,6802699551317128),(1774,28641145489),(1775,11547632701048871),(1776,7330465404232328),(1778,5444222897855667209),(1779,3248936219199808766489),(1781,65376913),(1784,6802218919734420),(1785,2584727331475902181896),(1788,27025828521),(1789,5048294946382033425),(1791,17144226349737),(1792,13838564802705),(1794,8494924467114694),(1795,15966452142728),(1796,1876915352053756433),(1798,62971989),(1799,40938012),(1800,17142342849222),(1801,34120982101)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24500,get4 s24500 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24500 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x388b2e09b82b60aa82923df8f863e281764bc896a1738bfe46f94ce08a81fe2e28fb23f48fba3f081923fe875a14d868669d407f003886201f90e62168fed01fc00e1d3886202080b603880ba2178e961d88e4e1cf80c6018845a01f90da02c884e42e8a6223e9c124549b0e40a82aa42b9afe40f967a26b80ca2b087cd02cc86202d845a01891fe2a180b242b80da6df82aa02585ce592903d036c9be1d880e204991e235a8aca4d190f22e28cea2fe852e173978a40a40b347f845a01880e21d382be6c38126240917640a8e3605d91224ca87aa43b9726425855a626407f1168062038874e25689925c9909601f90ba1d08006025932a40a90ee067856602c90ae0ac9ac502cc742025902a20a895a1d389925c9909601880e234692da18b903e09b914a571407f256874e2649726425845a0188a2635787620388a6222d9152395911e398826e35a8dc601f95b64288b9a02c90ae346859e2fc94ea4fb8b4a28d8a2a26e8d5a2b48aca42190f21ab8c6a1c99ade14640b315682a659b80b1031c00e3a58e4e1cf885e1d3906203190ae11780da436895a264972642580f205090ba05380e640a817617496f25e1820266c826e3e281926e140e742590ae067890a039855e02a9a25053c45e1d38006024932a40a90ee06782b2242855e32e860617d4143026874103cc05a019874242e40db003885e3a58e4e1cf80c642b845e4188e823b78a2635f8dee0388bb61d38cce0af80da016806601790ba29d902a47f912205d85d21ea87a6082932a22b8d965c9831a43b8b3a41d90961818aaa0f4910e4ab903e0578efa3bf85320b18df638d8f8a136945a19884b9036c2be333845e4188e823b780e22ed874e6c3812623d88fa2408d7642e8a7640a8f0a0258af605d8d964ca90762aa90ed031d0622a28e823b787620388bb617296be03c908643c8ad22738d5a39b8ef239580c64368c9e5358a7601988fa1de40c71728a8a5af90861d880e25c0933e40a8b9a067805e428834635340bb21880b60388b362168b2e2cc80ba3df805e0318f962a280da3f285ca5af8fa610d81423d98f5e45d8e220498eee047826e0ad829a3e280aa3fa8f862648182665863e08b822a17e8f9e0838fc20ea85e5050c8622a280f23fe85ca5af8fa62b49a863fa895a2648d1a648933e3fd8b9a3219ab23ee40f32e29a8d036c86202d805e2cc8b2e2ca885a11782b26838d62359917644d91e638d81423ec855e0368fea3339a861c080f23fe414321880b60ac805e683917638d8d664e98d6244d845e2a2874e0cb85be0628b5213e994e17e8fea3339a861c086fa3fe854648e8fba2fd918e2e491fe22580023fd884e4c88c1d031c86202d885a3df805e2cc8b2e2cd845a0318fca0ac9a0e15c8d62359917638191364798e366988fba0368fea3708cce6a18fd21c08ffa47f8a8603c919e3ec40f317e886262685fe3fd8f9e2d28cd226a9661036cb2a2168b361d3886225689925c98fb26268ff62d2932a5d2814d031c86202d845a2168f7e0178b322cb8b3603880c63fa895a6cd8d1a3ec85660368fd21d68a6269f8fba2e6859e53a8a3628a936206481ca4e486b20ba833e14693ee1c98fa613085ea0978409036cd1a264895a21880b6038874e20a862e3b2968a283826e0ba87121d48a4e16789ee0498f8a04196a63ee8d626008fa5031c45a03880763588d6a38191364479a626a19b023ee8ffa3f4859e33a91e902ecb322cb885a21880b61d3817625a932a3fd80ba3fa8cb6031805a00080960248fd22138f96298845a3d58ffa2e280da3f285ce33a9b422fe88a228a87ce1aa8aa62b089ba2bd967a3c191b23e140db0af9a0e6128d761fa8f0a46091ae4c98a01031c85a218896a1d381764ca8ff602d80ba3fa8cb62ca8b360318f96018845a0368f9e033802a0c683323ec80f23f282be683860615698c903cc96a2cc8b2a2168862173964a0828f8609b898a18798665f340db32d896a2cc8b2a21688622aa80da3f285ce592820a3e1826e262986630640db32d82be68393aa4d940c72168ff63fa8cb602d80e22a285d24ce820a09b8d963e7844e2aa80c60489ba63e18fd20bc92de0b198063f2831a04181ce293860e4d994ce0e78f4e34984b237596ce0e983cd031ccb62cc8b2e2168d6235991364e99a864d98ffa3f28cea5a440bb216886225a874e05d932a3fd8b322cb899205e8fb202e830e0b78fca3e28cba03187423f4806631880da3fe99823e540c701680920368f9502ec862216874e264817a3ec8176653896a4ca8ff602e805a00080960248fd23e58a6211680c65d981924db8fba2e6939a3e280da3f28d1a6ce94ce4fb8f8628d8a2a26e89ee09d8ee21ad82121468c6a1c985ee3f040db1168cba181855a0a3957654e40c7216852e17385aa2f88fca3ee93ee32e83424db92c20698aca4f68f8902ec862216874e264817a3ec896a05d874222a96f207e8fd23f285aa1748192019845e3ee8f96298936d) (ReplayFast.packedGroup 6 0x17d416f1d38862057902a01b805e42e80b620b984228f948d057c05a0d48a8221885a246f934a42e806602d40bb02e806a01c814f40a80ff42e80db20b912102ec762218807e02d808240a819e24398563648e5e354877a0cf90ba4218a7e2b88486528408320f80be1d3995e05d808644890da00a90ba23f831a461407f1d8988e04990da35a88364d1911e615902a44890ba2418779009c00e2188bb601f8aee29e80822178e963a08e4e3b7873e00980ba2b89b7252994a242b9062103848611b80b641d80e201880fe4288b9a4c280da58e876a425852e16a876e0c7902a29a82b245f40ff020802602e94a6418886229e8ae2528848602d8062038840e6dc90ae1d88aee2ed81ae05383424e48d4e0159b1e35a8d421de812623d88fa09b82a6436955e40f40bb1d8808229e874e42180fa02e90da6da895a26488365bd8a22283992a6d7907609b89ba42590ee105860e03190a206b866605392b638d8e3a39c8d322b580fe43c89e23e240c703e87622e694ce58e902a14b85a606790620cf831e01a938902ec08242180fa1d88a7a26f80ba0318b9a58e85a616a906240a833e067890201a9825031c9be020908629e90a2057963e42b814e03980c65288a4a0e09639053c54614c814d057c08242890620d680c61538536053d02a2ff9095031c08242190a20d181ae26f80fa1d880e60318b8a43c8ad64b2950d039c34606b80fa1d88ac62b78e4243c8e1a54340c742180fa29e88625288a5210380e61da80b646f95ba40a40bb26f808242180fa1d88a7a2188b6a231963a14b80ba4288b7a43c8ade528840e03980b656e902a46f85d203140e729e886264984a6031c76a49b40bb03e8e923c48bb613f85a616a8b7e418902a2b5833e01a97f5009c7620208c7e3448d1633890da42b90f226f802642180fa2b586761fd8d5a3da8eae31788ba2318b7a51a97424288f8a09b8eda6e040270208d1243689be33890f23458c7e1d88a7a2188ae202e9062009876a031930a2de90a1009cd1642b8d124368a7a2189bd646f80b640a80e21148025031c7621da90ba4c2807223e90a21de81ae68a40bb29e834e11e949e17485a640a9b82428819e2408b7a4c14083218885a2cb8b320208f9658f8fca02e8c7e3448cfa3388fea3fd8ffa27080e6031814e23980d603e80e23e980b611e80be20f9445053c8623388ffa29e874e2b18ad63e9834e11e949e2f98be22f788ae294801e00196c5031c8621d4875a2588fd102ec86221680823e5963e3f28b322cb8a7a1d394a63e980fa02e80b610b80b220b88361ec8fd23fa80660af812635891360538ffa2e28ade03194a1053cca66a640b321688625298fa658f8fca29e8b3202e80b610b80fa2ca874e02c94a22c484922a98ab21f28f9e3fd860e0318b9a2e2923a3ee8ffa0d18ad63238dde0fd40c758e83860e2802a229889e2fa40b303e885a1d3886228f8a3a3b2963a3f4852e17485a61d680663df8fba0d1819a02c40bb5298fa602f883e02284a64ba9132523993e04f94925b78ab23e78ac628e8ade09b810e093852e3fa8ff61058ffa6e48cbe31640832cb885a29e8862020992620f8fd21d68072031814e04c8fca669959e6dc80ba3df8ade3e98fba1538ffa0cf80fa1a4819a69d414f22888961f09b5904cc0be0d7885a1d3886265a8ab22ae8ff60538cbe3238fea3fe895a5fc9b9a597992a04c8336229414f21688622ac8ff62ae8f9e1838aa6649876a0d78b322ca8a7a3078f3e44d814e3fe8b8a2b7963a29494a214b8486029835a1648fb1053cb322cb885a6e79a9a52884863e940c70208b322ca885a1d3886231f8d123458cfa3388fea3f28ff63fe89c20318fb2039996a5c98aa62ae896a3e78f7e1838e2e5c640e72cc8b2a216886225f89ae3e182ae50c40c720f8b322ca885a1d388621568606029996a599897e3e18c220ab968e3d440a72cc8b2a2168b362a98aba3078f9e3d2831e5c14083216874e21880b603880620208fca11480a631f8d1233e8ce23fa8ff63fe82be270812635d91764608e36280974225f88f65c98fb21569ae1029c85a29e88620318fba2e6963a16a88622168a7a0318fba2e680da3ec84520188b2a2cd8f7e15c82b20498d6647980a613584ce05485fa17f86063e18f9e3fd89ae2ae9659029c35e29e874e218831a0c78f9e0338aba0398bea47f889e0298029039c74e22888a61f3882e02940db2d49b95031c4520188b2e2168b3621880c63df82b2698979e04940c7150834211480622cb8b2a2168b3629e874e218817625a8bfe4ca8fb23fd860603181263588d6638191e614084ce19b86660c78ffa3e99b763e740c70af82a63fa990e3e140b32cb885a2cd989208c408301880e22cb885a2cd8a7a2188d166dc8fa60cf842602081263588e0602e8fba6988f7e2ff80b23ec853614240bb2e6859e58e40b3064886205d896a17394ce07f8fba0b681a63e24083216886229e8d166dc8fa60cf96323fa8062)) (q (ReplayFast.packedGroup 6 0x3e580023e7826e15f843e5b881262a98d6645d93a638d8c1e51486223f2937a3e1407f216874e2188c7e01f88f624d89323f48fea20b874a21087425bd8d1e34180b63e5805a3e78fca3fd80e20ac844615f982e514407f31f8b322cb8b2a216874e218807e3fa89925bd8d1e3418f9e3f28ff6183857a2f38f1a4e98c1e2a9996a4d380b63e180e2017811501fcc7e2cc8b2a216874e21880323ca8f1a4fc8ebe4e9807e26e89c22718ffa3e28ade33c8cd63f28ff615e82ba5c5897e2628f8606080e602d9bf654b8fba103842e1118ba61b88fa63e78c7a0d583fa0ec8c0d039d96a0b280bb2a99a9e665407f31f874e2188a0627d826e0ae82b60a8897e3f280b63e1996a34281826658aa66a78ff500ccb2e2ca885a6728bce3f2852e155857e3ee99de3e5402f2bb802600388622178e963a090ea1d88e4e3b7873e01f8c7e039814600b80322318b6e43c8cf233b8cd642b90da43b80ba40a9b8215e8a063ad93464918052615978a01a80b64188a7246e9a6e42540bb1d3886203690ba02e8eba397877a057807241840bb31f816e281403300b90ea05180e61d8874e21880ba064819e06a803240a8f8a05d80da42e877a3978eba3c980f2436899249497d234182de07f858e2d740f331f8a0627d826e05b897e42b8d0a1669be243b81f6418898a0008a6640f97625a6909502ec02e43a81460398c7e1d8874e21888ca39e8e5e3ad80ba03c90da4c1816e05390ad03cc86220d995e44880b642e80f21de416f09b8c7e0af89f602d897e6518b0e65a414f09b81762188d1e33c99a616690da43c80b603882920aa8e723e2903e2b586b206d818608a9086130835614540bb039876243a814639e8eb631f874e218902a02e826e0538d1e34290da27d9b7e5939b7a25f84aa2d781826b39965053d02a051876221890ae6e0857a0a782b2436919640f80b620d99921d2906229990b902ec14603987624698d8639e8eb63a68e3a31f8e823b78aee28190da5bd8d1e341907642b90ee15e9452465985601b8a7100bd0ea05180e631f8e823b787622bb886242881ae2dd808202e88ca4698e9e4658d8600b876e20b912229c902a0d0806a07b805609b80d6038941e02d402f39790862b88e863ba90ea2bb876a42e8a661de906200b976e39c8bb23128ad9051c906243814d02ec0822dd81ae039834602e90ae199850e384814638540e726f89ce039414703e8b7606b876239c8e9a2b588fe039d0f233b90d902ecb7606b8c7e1d88d1e6d38cf243690f223f8ad64e54083154854a155853e41890ae40a90962a084a25ed407f0038e96393873e217876200990ea218807e428814605b80b6020818a421820e42b9b4e02e852e1548a4241840bb0d187620399696528906205e81cd020c86205b80b6051840e0719086529848241890ae154806202080b9071c40e1d8834608390ae128906215481d6071882e42e420f0d18b7606b8762152924a19990da03c9a75071c3462dd81ae2898dee1d88552075806242e9a76355912219f8dc6385902a0d9811a243986a13284b505bc862051876220f81c6103848612a84a642190ae418834615d80ba075816e44890b9071c83e2dd87624468ab243b818a42181c62b18ade43c89ce1a48c8261441c70d1883e4468aba41d948e52890621548412073418b06b8ae252994a24188a5629f834242e890601c938d051cb7606b80d600b80f603e80e23e2908602d8ae252984865fa80be05190625289a3240a826e1548a5642e890e1d5985501fc00e218807e03580f603e80e23e2908602d8ae20d584865ca407f0038e96393873e00990ea217886201f81c6418857615f856a42b902a4259b4e25799a645b818a43680b643b88fe32b8062471826e0aa818640f41c714b8a8229090ae15e856240a97ba425407f0038e96393873e00990ea217807e42b81c641881df12880fd071c00e218885e00990ea3a58e4e1cf807e42b9b4e0628a2635f876207190860cf81ce07590ba20b912257b902a41d819e243806a61a982635193920158b6a2db8bba3618db63cf8bbe39090f207b98a22b1917a1ad8c6a0588b1243b8c020898aa630741d72418a6651741cf2958a7e42e890651741c73a18eea1d88aee0fb9b722958a7e42e890601c945e1e0804a3958e5e2328d5a2db8ad9062ce863ba87622bb840e03f906205e90866dc83562958a2e29f90ba24180721e08e563568ada2db91a6064819e4c6859a40a417b104842641d80b620f95ed03fca82526407f218807e103817a02d883e4468aba41d843a10580fd05ec45210b80ff41894a6421407f01f816e020815e418807203f408305b826e218817a02d80be20f808264f906105ed88e0a990da54f903d05bc26e1ba8762218902a6e0819e24382b20a1829e43680b63e2903e26488361d28a1a278999242e89ba43c9062299986d01fc86202e9062529816e01f80b602f883e12991ba02291325b7912a4259076436902a17f88fe332819e) (ReplayFast.packedGroup 6 0x3e597023fa8cc2171809205d830612791ba678936a6b38fb223d8fd214f8a5a3ee94b206d8f2a3e2954e3af89c63e1827e28140ab21890d601f8f965c08fea33097a23e785c605d8b2e2ca8b3602a80b646e99ce6788fb20c688f62258bce3c691e613385fa185999a3e140ab21890d601f8f965e88f9e5c08fea171809205d8b2e2ca874e03880aa2958a5a5658fd23e989666018ad2592820a1d48f8609b82da0488f8a6b58d6102ac44e3308bca57c8f262aa91763fd939e6c98f8501fc8624358b2e2ca8a5e01f80b6038845a01880aa02e8bca57c8f2645d93be3bf811e0da837656c8f6e6038b020f1833a3ee8fa63fe8ac63e78ba6076975604140bb02a886201f80b6018845a0388a5e31f8c9232a8cc23fe8ff63fa89aa4e792520c396564fb8f86489862e3ec89ba3e281063f482761d681264788d6a2b18ad244f8fa60dd95b259b833a3ee84063e740ab218856a3ec80aa32a8cc23fd96563fa40ab218856a3ec807e02d8a5e05d90d602a8eba3c994b202e826e0c382f24f78fea3e187ea24a8a025d18fd225f8ff62d5996d02ec8f621885523ee856a3ec852e29781764358b322cb818608297663e1800a02581b65e08fd23e2892a31882763fa8ffa4f78cf62e986b62b1872631a862630340ab21885523ee856a3ec807e02d806211680e229791763bf8126603981a09b8ffa3e981862e983563e1975609d8f8901fca5e05d88624358b2e2ca874e02f80860c1802a0c6807e02a852e67888f649d94b23f48f261d680725ad40ab2f28f264ef8e5e0da840e5699ace3fa8fd224a875a01c878501fc86231f8cc265d8fe900cc17621890d62cb8b2a3fb874e33180323e58a5e115857668b8f2645d93be3bf836a60693ea0c68fa63fe807e02d80be642407f15d845629780620dd9a0e54e95b20ce82a60af8f8a3ee8f863fa86e606d89e25d4990100cc8623fb8cc605d90d61d380923658f9e112807e2958a8e3f4875a02e80b6038803201985623ec832e482971202a87c63e1811e0a98d6647493a623d936622b8b563fd40bb218807e2a38fd21d381760248d9643591ba30d8fb23fa8562053407f1d381760248d962188fee435816e00c80b630d8fea05e9bba3f44033218874e05d80923658f9e1128cc64358b2a2cd80320198fd244881421e98fea0c6832e0af970a3ec403303888621d381760248d963e78cc64358b2e2ca8b360458f864b7831a0cb8fb217f84ce37e8e0245d8f2e6838bca0af8a5a3fa81423f4402f009800e1d3886200b885a3fc80323df81760368fd20518f962a080923658f9e0628fea257883665780ba3f280b63e180e2019844601f812645d8e3605b811664b8c9a3fd99623fe418b218885a00c8f7e0248a820368fd21d68b322cb817a3f299a617180b629095960388c7e33c8fa63fe8ad627088e505ec0922168862053816f15285623ee97be3ec414f332892a21688621d381760248d963e78b2e2ca8bce3c98f1a45d91e605380b6111815f0af9ba5053c85a1d3886202f91ba482821e3ec4147218885a3fc80323df80da3f4875a2cb8b2a01c8a660538fca15d814666780b624a995e3fa414f2998b2e2ca885a218895e3fa892a1e1999e397856a3c98fb252c916e32b8ff5051c0e22188ff20368fd2299807269a85763fa96f63e780ba3e1807e04580ae35c8cb20c78ff65958fb102ec9921d397d2494883605d886203282f6665822e54f95262848cee2d789ee09584ee5f9407f21882a60aa8fca2578fe900ccb2e2ca885a218807e00c80ba3fd8cb232b8c823f28fea3fe899220d96f62b78f9e5a58f960398fd229f89566dc94c226692263e987523e18f8a0cf80fe1d280b503fc0e210f80ae47e40e701a875a24d9af502ec03201f8b2e2ca885a1d388622ac89aa039996a00680b63f4805e1d69af63e580ba3fa88364d599623f28c9a3fe40bb3328c963f299da3fe403301f8b2e2ca885a1d3886202e8ab226a996a02d80e201780e60068fd21d69af63e594a63e9814620d8fea00c82b63c98f2a45d93f26e99bf6103842e3ee80fe3f2414701787ce2c980ce0328fca3e78f8615e8115006c82e29f8b121f38a3e00640e7218893624c8fd23fa882e1d080025b840bb216886202e80b620f80e624d89323f480f31d28fe9039c86202e80b620f80be01f8b2e2ca885a0398fea1d28fd21d6806e6bd994a3e540e721880ba02d885a3fd8b322ca874e00c8f2a3c68ebe4e980f20a8828a3e18f8a26b80e503cc74e2188a0628289c625f898a3e28f86039c18203940bb21688623fd807e03880f202e8fea00c82b63ca93f23af9bf628196423ee89ba1b38ff902ec85a21896f63e780ba3f2857a0ac860e1119a3902ec86202e852e15f8a423e540bb21688625bd8f9e2648b322cb8b2a1d38bce3ca8f1a4e9814609b829a59f8f8622780ba4d341474fc885a54b9bf6103843e3ee80fe3e540f30178b322ca885a1d3886223d893624c8fd23fa882e21087425bd862e))) (q (q (ReplayFast.packedGroup 6 0xa993e42590ee465831a09b871a2d09a6e1868b6e42b8f1a49192824798e3230184ce17886f500bc85a1f587de1f487fa1d388621db890620088061ff876a43980b643680be65795265b8902a43b819e00b90622a084a602291ba66492d65b7909640f90ae0d38b424f584dd00bc85a40a806e0678906299875e3958e5e0688d4653e91a6428833a4218b6a2db8ae2045848643c8b0a5f586de31a81ca17740270038862009802e00c885a1d88e9643990ea393873e00d876a42e890629694aa3958e5e4478e623508efa37180764188aa201c80e602880aa3e2902a15f8f6e421811626e88be1fb89ce2f5805643c8c7e0d086e62ba96d2428411721688ca0688b6a2db90a256090f1039c762216803e06b88c235690a22b18ad22b290864d490f102ac17601c8f262968906216874e21880a23e280aa26e89be22f90da26492525f482de2ce8a1631f8bc502ac07229689061d8885a2328b6a2dd90a206d80aa50a80b602192a242b8cc669740ab2b187f204d8a51028c76203d89d201588ca356833a2da933501dc03221690ea439803642e890629694aa4478efa3978eba395874e218807640a81760248d9641d80e602880aa42b8066331910a11280b64218b0202f8c361fa96824369aea3e240e7024885a06a81ae2308f8a428945609b82de59a90d902ac85a1d381760248d9641d835e2418a5a52a911e3be8e5e3ae8e562898d2e1d880a242b8cc6442878a112834a6b4922d028c09205d885a5c090da26f989e59a8b7609b90a25158f8a553827e40f40770d7885a43a803642e890629694aa4478efa35a8e5e3648d423958a2634b8762218819e01b8076436899202a889e03990ae4b580b6038805602889ba27487ea2738f8a43c82ea1b08cf628698d61eb811610d8d8e48b829a32a903e26c90ed045ccf60ce835e2898d2e421834a11c8aea6fd872a0fe8c720a685f240f86a230340e7331857a4fe910a07b80b6421826e0a180be02280bb5128f8902ac99201b819e2418762216874e21880aa42b94066168b3a5d2903d02ac06e067835e2168a2634b87624b580b6038805602889d22738f8a48990f1028ca5a2418762068942a2b4834901dc85a00d90ba01b81d243a890629694aa3978eba1d8874e21889f226f8ec259a897644990ae6df9b7a25f964e06097ae655403721690ea1d8874e218803602d80be0238832036926244888f6225889e436902a1f3802a26f8cc206780764188d960cb9076425856e02a80a242b9b8217f943e59a40a3023885a02892d2428826e2dd930502accc2023885a103844a05290ae09b80a24c18b7642840770c68aa6067885a15f806a297987649a9196428840e115844210a8b6e42b907642190f20f583561ab8aea0fe403721690ea1d380e200d902a05d912202589661e9882a1ea831a436996e23f8cc22ce80764188a5e116806246d91c614b8da501dc85a43a8cc226f80e2365832e41d90962d7844e01d90ae4c082be158964501dc85a171939e082903e09b9af259a40370388762216819e243805e00d9062050809a2a390da3309b0e0ad989642b91c62dd840e46890a100dc05e06780e21d8885a1d3857e297845a4e495ba0cf834243690864288992255874220a800200196e222b8aa62ce92ba31f8c923318caa43c90ae43b86b62e98aea30b8c6900cc74e21890d63fb8ff22cd8b2a2cb80323df803602a8f9615f806a0398a5e3f480da02d845a01d89323fa89921d0882a02e800200196e231f8cc632a8a223f28ff60c08abe2658f863e793ce3ec407711680e221880e63f48a5e15f8bd23c98f2a45d8efe01d952e6038fea09b82b23fe862e33d8fc9036c08e5df883249740bb297874e21889921d0882a000808e1f380b62a9845a57c40ab21890d62cb8b2a1d380aa3f4814201f809a2a38fea1e8893233088322f380b63c98f2a01782b645d93f26838d8e6fd8fca3e98fba165959502ac8624358b2e2ca875a01b8936296999e1e1940602a40372188f7e4358b2e2ca8ff223d80363fa89563f4875a01b80e6296999e1e194063e580ab14b856e3978fca3ec8f260cb94b25e08caa3fd403723d88623df90d62cb8b2a3fc874e27c8cc225d807e2f38f263ca91763bf93f23af80363e5806a297991a6069be602d8fa63e280be20c8102518840e68c403723d8cc221890d62ca8b2e01f8bce3c58e063c691e63ca93f2227874e0268a8e3658f9e02a8fb200d8fba02e80b611382b654b40bb02680be028802a0878fc900dd0d62cb8b36046819a00d834607b8f463e982b60ae8f8a02d954a3f240ab21891ba0cb80b646382b66fd8fb901fc55615f856e3ee8f966fc8fb100cc8623fb90d61d3817600c8fca01f8f96024970217197a23fa80aa02e80b60368f8626b80ca592939e49d8ac26c640db5e88f9e11380e233085c602482aa0488d6a35d92463c29182036820a0b68f8a04189c60ff8a063e98bc244140db23d927652c8a5a3f440bb02a8862435807e) (ReplayFast.packedGroup 6 0xebc24a42643a709290010e8c24a421439f09290890e4c24a41f438b09290690e1c24a43c438309290c90dfc24a438437b09290fd0dac24a4344367092906d0d6c24a413434b09290750cdc24a41e4333092903d0c7c24a407431709290410c0c24a44042fb09290c50bdc24a43b42f309290f90bac24a6d542e709290a50b8c24a41542df09290a10b6c24a42742d709290190b4c24a40142cf0929b810b2c24a6df42c7092902d0b0c24a41942ab09290510a9c24a42f429b092909109fc24a43d427b09290dd09ac24a4254267092885d098c24a3a1425f0928e81096c24a28942570928e75094c24a3a5424f1918c3d092c85600342476f08f8908ec23a57742431258f8908dd6223e242334aa8f8908bd5363e2422b5fa8f89089d21e3e2421f2ea8f89085d82a3e2421353f8f89083d7623e2420b5d58f8907fc6a63e241f75cc8f89075d2ee3e241cf5a08f89072d6c23e241c70918f89070c6ba3e241bb0b28f8906dc2ea3e241af0708f8906ac6b23e241a30988f89067c2523e2418b2798f89043c23a043410708e8105061c26a3e241831b98f8905ec2e23e241770b48f8905bc6c23e240370228035053ca82564414b3458a7a6dc414712880ce2ae832a0ee83ea529870e5af41430ad827904cc30e25199524fb412b02f883e4d782e264f412312a9215047c5c266f41031038101046c82e039411752d8f89004c0123e2410301c892215c9a5a01291126ef40ff2778f8903cc0be02292e60c2973211d95dd039c7662a3809a04a40df0b38f89036c1ba3e240c72459a6d030ca966c840b70bf8d49005c3de00583e502cc30a3cd40ab01a85720ae9bce44b8875029c0ce021883e126965244a40a3476953901fcf8a121810258240772b79799015ca5e01a8da900dc48e4df40270af802500cc2de3e2402f01c8a661194027037842e049401b0b58f89003c00e218874e00987fa00b90d62ca8b2e2cc80323fc80563f491223df807e0288fee01d8f9e0068fca00d80b620382b23fa81421d08f9600095265b88ff62a9860e32c8e2e51440371d3886203688f6225996a2a98ab200d8ff501dc8620288fee0158fd21fe874e5bd80ce2ae8fea1f3880e22580da02d401b21880a23fb80563f4874e02980b62038fea26487423478002006952601d40a721880a23fb80563f487fa1d380be03696fa22580761f340a321880563f487fa204880a03c80b501dc7c20ef88621fe80563f491223df80323fc90d61f687d61f787d23fd8ac229f80760288c7e32b8c826dc8fea3fe8fa625581421d292262668f9602d8f8a3e1833e03f40a329f87c22a9886243591223df807e2cc8b2e2ca874e3078f4e3d28f3e45d924644d8bce31388f624c8ffa03687a24fd8fea33c80b60168f964ee899a10f826e5628f8501dc86218686223ec8f8647380c23fa880e02d405721880323fc90d62cc8b2e2ca87da1f587fa1d3880220187fe3fb80b63fa80be65789925bd95265b88f7e3e78ff62a9893600d8fca4b584aa0c495861af8f962788a6615f93d23fe4037183857a32c95cd00cc86243587fa00c8fd220088061ff8fee02d8fea5ab89923448fca02c81323e5403321890d62ca8b361fe874e47f9bd62a18eca44887a202d8a3e001809a204880e4ca8f963fb8fea3fd896e264992a34496325bd8f0214b85d63ec8a0e5288fca3e78aa60c7861a10384ae13380a637e8c8e3758ffa0f389e20e981065b3402f009800e218885a00b80321ff880e42e9bd602d403321680324398a7a1f787d21fe874e21890da256899264a90966da8d125138a0e00d876a42e880602d9b624cb82e640a903e27b819e01b855e24281522e28ade5c7986900dc85a00c90e66da874e436899264a90965bd907617f895a513826e58c8d1229e8bb63a08ede3a58e7e2898dce1fe876e258968a44881421d0801a29a8826291852e17590620168aa66d59b4659b831e0318b3a36e93be37491e638d83ce13383ae1bb4033218881220080b664990b900bc00e2168e96393873e00987fa21890ea00b90ba00c90e6204880a02d874a4364033003885a00990ea3a58e4e1cf802e00c90621fe90ba448902a243819e39f87d61f787d21d388622bb8a7e00d90da20989922558742000800654991ca43b8b5e3b9885a40a806a15f890e0678a3e0158c7e32c8c825288a2228390ae43c826e278848207b8f8a4218d860cf9619015ca462938b3a216902a243819e46490f233b8a22283826e27881ee3e281ca3618d3e068865a428852a138852500dc00e00987fa448902a418806a15f87d61d3886220380b602f808e0368896227996a00a8ab22ae833643b907632b80360a88d3650b4037131800e218802620380b601a8a2635f903e05880c207a90ae4d18e325c6403321687fa42e912240a890e0678e823b78e923ce87d61f4874e218835e050809a2a390da1e88796202880e225889e2938a3e4398a7202d996a365934a52380be46e8aa62ac907614b8c7e)) (q (ReplayFast.packedGroup 6 0x3809603b84d22e5876657a8a8647f955613c87fa00294e6135852e16d8222016804e0f7814a3278385013c91a0e284020b882aa2708c9e0ad819a0569341002c4d21d984f21ea87fa5f0800655595ea02580ee003805a31f800a058838a10089c22b280e20ad886e013844e104835a037863d058c3de052c2b6116886e050c9c20e1400b3408c7e134876613c87fa5f0800a1ee87be57a891a016823e0de82d60bc89c20ad940a21b8eb6103843e4d1833663483e20fa83b60eb4097088800e0f2805a13483a20f683c61d995ea2a191fe55583de0b283e6050843635a934613382de135823631f89ba21b405300383c204c83d60f0807a01480960e8814a70640ef07084d20628aea695409713487fe0f0807a0258922014875a01680fa0ee82420e189c22b58e723908d5a3ae8d76395940a1e182f60f396fa03b83dd025c3ca0f140530f283c60a084d2200875a0168b9624b80960788a626c08e563978e623768d923ae8dc606a82de066854e0d0987a351805207a83761fb826e0a8840e089816222089f631f8c9e1cb81c205b8481058c4d222c82560584227056800d06ac4d208981ae06a851e0ce835609e825a09a83a236b84be03e842a2b483be0fc836e0ea832109ec5663db83a1078c1e20f980961348b960b781e7134835208941e3025828224b875a016819a00383e62a296be0e8987a3588d86050841e14083dd025c5ca0f9859e0b782826c08e5e36485b624b805a066800e107826901ec3c204c81e202583da0f183d607984d2633886209e83121d6800e24483e60f78a62605914e01e427b17384d201683b26eb8a5600387fe1d689121e18e5e3ae9ae6707409713497c202583c5079c4d221884e9078c4d221880f60f0813201681e20f589c60a281e608f880a09e90b210285122a285ca45d96be108810e0508ad20fb804e127808a6ed846d09ec4d2218813207883d6202805a2e5876657a97c22a191fe55587be1ee800a417840214491763bb840e113836a0d6423f08f84d20a995560b0423f134998a345840a1728a41088c4d20ee998a0f641e70f0813207883d6016875a24b87fe08881e61448e5e0f38785079c4d2218905e07990cd088c00e04c81e20f587fe1d689c603d805a1448e720f98ad22a285ca5af83a1078c1e209e84d201688b20a082661ff892e1d6819603d851245d8e5e35487860f783623bb41e304c83d6078827a1d680f6016892e1ff89c600385123978e721e18ac60ee8a5620f959d078c27a06584d203d805a22c88020a0892e271828a6c08e5639792063648eba144823e3d181e227e82561598222058cd7a058428304c83d509ec27a6f583d909ec4d20a0827a0fb998a0b5427b09e805a1348862203846242c82a61448a7a34591766dc80ee10844631348862203805a2e587665f08a8666291fe1ef87ba00290ce14491763bb840e10f83360dac3ea190863213b8b661c38be909ec13209e84d10a0c13201683de20480f60a0845a049917609cc00e14483d504cc4d265f83da1349202346846258c8b966ff870601681320f182720f9875a0da89220ee83de0e18a626a9436b134886203d900e433836a204845a0a08aca27591e1118c4d206d80fe4fb4273134997e0f684d258c886209c831370690cd09cc4d21d68d1a20e92020c48a1e26e805a04c87060f1823206580f648a880200383327098922055827262d413334684d21738131016c4d201697c20f6846201c83e5118c51613488622a284620f14517134805a5f0806e0f642770d08275144cd923ae9ad9143c74613487662eb894e60181be16680965568a364d8450b04181ae03445072d69265008c26e04482920b280da2538021031c0c60bd45035a7826913fc3c615f83e513ec2de15483e513dc15a15b81e913cca867084417019805e10544ef57084d10f2c3ca13444430d0854e06683760dc81ea110815a0c844eb2a284610ecc4d221885b25f240170ec862a00543a703e80e20e944e7139882e20f83ed139c2a620c82d5138c0fa53e44db61e8481013c91a261815627e8eba3ad8e724d1804e07844d7167949512cc7fe1d680e20199415106cad61a4841a27084b1134d46e00344cf066854e21d44cb01793fd130cd1208c44bb06983424e444b7271829220389f912cc3462dc97b20fd421b066834619988766818d921f993c1085d6a25d041a3068821608644af24a92b112accc644241d70a08d9e67d409f006809e075427706982764e1449734480fe00c93ed060cce20608ae606297f9023c08e1d987463b4441f056853a07a427b09e998a107424b2a3809a2eb83521658671020c24a02044930929035120c24a423447f092904511bc24a40e44230929081107c24a42d44170929021104c24a40c440b0929059101c24a43044030928ffd0fec24a40443ef09290090f9c24a41843df09290150f6c24a42e43d709290d90f4c24a42b43cf0928a6d0f1c24a40a43c309290e90efc24a42a43bb09290e5) (ReplayFast.packedGroup 6 0xf083c6296806e4904077003804200d80760f59c1a00384d21ff85a20d4973619681be2eb875a33383c201e83a208b86de709988101eca5a1d6800e03e843212a8ad23bc99f23769bc901dc3d6003804200d9c1a00387fe2448cce0f082de296854a55083de02f807622184ae4a18f260738efe44283a101dc00e0f084d21ff89121d687766418e5e51c887e3ae826a457826e3cd404300083d100dc0020f583d2003807670684d255583da000800e2448a8a0f7808a00d87ea2b483a20d3918a11d832e0ca949e09a834a14b85d217f82ce010403700084d22a2808200389121d68cce202988202783c60b3806e01e8de638e80960e880fa02b80360ce83520fd86660b740af03e800e14b85a608682dd00dc08a00d839a0d2832e6718269025c0be022800e0d3847602e949e06e852e66d8331020c08a10c844a0e8834a0ca918901ec9123988ebe67a877901dc00e706880e0af800e1178cce01d89120199ba635d99ba4608e8901dc4d255583d9001c00e21a8b962a28ece0018971016c3320ab83d5015c5be2e34053022832e3cd85ba04b838d010c80a333844a5d640230549116137401702280be123832a46296dd002c0be02284a65b7400733f8b65000c4d200088b2099400300083e6001812a0f7800601d81de0b783860388006128800a01085560668016008869627581d5005c0160f5404300580060148a4234783d5008c4d206d9a95005c00604a83de001812a2a080165af83a62908c7e01d8146077800a0d282de0e1841a0e84017005800604a804201d8022014c5c60f140431ff880e0fb4023074800a2458006077812a005802231f82de0f682ca01080825a840430b28c120e14023005800604a80425a594a62b183a60088d920f6875a0508e71010c1d2105806e0fb4023001812a29085ae14b81de0b7800a245819a10781ee0ad82d1001c006706401700184d2005811a706401700083e5001c0020f980420028bb61348862005969e0cb85ae001800e00883de0d2805e24980e2204844e5b99c1e03291ce05f99c20f58b5a33089b6470820d005c02201480560028a5a204875a6048e5e3c98d920748016017804213488b2003826209a84f63c38b4606698722f68c922e14057008805201788120028bb613488622d88042003825209a83da3938b4605687661d195662a3809a2a4873a0f5879a57587aa1eb88920ad8ec62339c1e45189c607f824e0bd405301484d20f7997a0f6405300881d2010800a1d68a5a200806e00587863978f26003826a0f78b464b598620f5402313483c602485c600883de6738306007923d008c00a00384d201383da2478a5a1d685c6008846a0b7811201996da0418e560ff98020e84043000800a13483e6010826a15b853e0f1846a0b7404300084d20f9800e002969e00183de0d280420f180920138f3605a83da0c38332296891e12c83d5010c4d200083e65a783de001834a1138812003852e002855624982de2eb81e60928eee0f68d6a1d68a5a44796d9001c00a2ed84d22188326010800614140431228649005c00a13488622478015008c4d201080da5d988ce0249be20078166673838e0688472042401724d9025000c35e002800e00083da1d6891e299807200883d61ff87863978f260059c1a496826a01583de1168051015cf2636484d20f5800e00280be16c83c613f8272679929205e9c1e0bd817e554401700083da1d6800a299800e247807200883d61ff87863978f260d7801666996fa13f9a720bd401713483de014840e109843e0e8834a2b88aba005805614281d9015c05210f834a033840e00083da1d6800a299800e247807200883d61ff87863988dc63978f260968dae0d782de13e83420dc831a0c88642031405303884d200083da1d6800a299800e247807200883d61ff87863988dc64478d6a350825236088b27049ba656c83c60a482de06c8bae04d8209008c4d200083da01c800a299800e247875a0089c1a0488d1e20d96160f795ee0cc80e220198160d2911e10f80ae58d4023134886200083da01c800a299800e247875a20087863988dc600888d60c382de56b95b211683dd008c4d200083da1d6800a299800e247807220087863988dc63978f26364825a36b835e0f184fe11080564a482de0e882f634383de57999f670780fe06b81fe0344003003835e00284d21d9874600883d668099fa57d882a24f83c613f83de70696ba1e4806a038881211680025b9950670740231d1800e00284d2218802270691560238a7e20b878e0f183de0b282ea0e1806a32589c221b4023002800e24584d233080521fa9c260169baa0f7806211691c221b818a008405b0148ad20e8800a2ed800e6cc880a0f1806a6c5826e70082c9014c00a3308bb60039b32202835e01483c613f806a6c5826e0b29c026b383a2103833e4b040530028bb600384d26cc835e1439baa0b784fa6b283dd013d8fe134400b0f0813201e80520f5800a2bb8221002c3ca0f183da)))) (q (q (ReplayFast.packedGroup 6 0x62b82fa52783ee260840e20384ca4589715005c06601082ba003891a002852e134806e1ff80160d4801a3ae85125d0821e0e1401b001800a14b8a82005835252784a6103806601082ba45d84ca0f74017019804200285460b7400b00683c600a800a0f580760bd400b007800a01082b20148446001883600591722ae8349005c01e00280420ac805210b83a1002c04e0018016529800a0f74017001804e20d802a0108a8231f8cee0f782f60e1808a02f84a664f813e00581ca09b80d60d28196275867a47d404f0138c7e0f5801e01b800e248802a01080061ff82ba01d99b65a8831e0c59b12022883e1298245013c01e00389220108006013805e02f883e64f826e0f587fe085404f00a800601580760fe804e0df4077007800e24880421ff82ba5a88035015c0060c78302013c83e6c1403732f8c4100ac01a01583de007806600a806e003892201080060ac8052103844610b803631f8cfa3418cd60f599b6013406700683c5015c0062ac8a824ba8d06019402b007801a010800e2488056019802a01782b208583d5017c0420fe82ba01740670018ab2134811a2a0808a02f883e129993e04f98be4ba9172043819e0718a3e28e8cfa25e88f1017c01e0038922010802a08583f9015c01e0018ab21348a8220d9626341826e4ba911a10383de014c06e00389221d688066b09ba500cc5be00184d22d380c1009c04213480060468a823328ca632f84060e080560be401f134800604683d9006c4d2001811a0f680920108006006883644c805e0148042017801a009801e0a384d22018066001809220d913260f8a8254e917638d807a01d949e14b85a200c407b134805e2018066010801a009801e54e917638d828e001809220d913260f89465f6956a14b80330b7808219a92be529401f134894600188360248a8207d803203687c207e8b1a007930d009c00e134805e2018066038801a0098006024883644c983e2518042103847a042807a14b85a2025808203f801203681864fb81261968c7e4c440832018066038875a010828e0209539025c07a168852e001847a10384d2017880601980e2024801a20d913260f875a09b80320498083358917638d82de0698d46010866a0d186ee124860a0d9407b001847a10384d2017880601980e200689461d680920108a8201e839a007923e080826e00c819223b81be04980ea5788d6213682e501ec4d2017880601980e200689461d68092010833a01d820606480a203640770d4833a017880601980e2006875a09b80320498d6235181a60b7405f00683de009c00612992e5006c01a0f783d6024804200380062a080660af80260e18ca6270886e10b84460e89c0e0d2402701083d60af800e244801a00a809213480062a094760f08cca009916645783a23ae834e11e91760e59ba60ca80531118349009c0420af80660038912001898221e82f666e8cd600994a60e8404f000800611f8d22194839100dc0062a094a65288ade120402b20187fe0fe401b02484d200180be20f84a6651912a04f801a0bb94a6053805231f852e168802a1ff83d500ac04200383d60cc826a0b789122719279001c00200183d1008c28e0044007000800e13480365599c1a0f6875a00183c23318a5a00883c636f806e580840e11782860f7808a0724023008840e11792e60f740231348946024800e55983da00183c22968cc6247880200883de02f883a01380b203c92e60c2833209a899e11d848e08e860215882f60d280122aa92ad008c75a134800e03880665b6911e35a953a0048125001c4d255983da2008a8a250802a00880923b380066918f3605c8ce60f7826e00c933a0e180666e2402b11780820f7402300384d255983da0f1806e248805e2508a8a200807609a815a00883de03882b2574402300384d209a95660f683c601b89221d6886a02280be005804e0d2833206385fe551829e3648e5e1de8736221802a0c6802101dc00e13495660f6806e01789422a28b96200832e16f94ea66c8c7e33f9c260e182f601d83de022804e4628de20cc83a20b7829e03e821901dc00e13495660f6806e248875a03882b24788d6e1c089d65d385fa0cc89a20328176568405f13489422a28b962ed800e55983da1d682623c3880221a885214b94ea66c8bf631f8cfe70983862d982f60cb805e0f1806e15182de2e08352463949e022840e0f780e20ac91e204989d63588d7645d81ae08b91363c28e3614983a22bf865a6a68c161be405f003886a1348b962a2852e53a8cfe2508bf62d9832e13199b20e18bb60968e1e55983da0d781d20249a463cd858262a83de09b8032069840e01980e9013c0ca26884d2022883a0bf80b604e993628440370108036134800e01d83d601e82a609f809a2a380e60138cca1fe84e60b182be038805e15e9a0a00981260e7840e111834e0e5832a0cd407b00384d22028cce0f683c265e804e0f782ca0f1845e01784ca15e9a0901dc3d601d800e01080361ff83ba) (ReplayFast.packedGroup 6 0xe001800251b886a0f4800a00483c26cc8a660ee83da57d808e45583d60f783c63328062038845220398b1004c00a003886a004803a0f68016201877200683dd005c002003886a004803a0f683d200583c6248801a00982b20f740170018012003946e002886a00e83da29883ba344875a01c9202295801e125990e533801603d83320b780220f740270008006004800e51b800a21a803a0f68a620ee99be14b8d121d680724808a560f4801a0f780e2114812635a9346447877a22281f20f1849664394ce0cc82de008c276001401b0008006004800e51b800a21a803a0f68a620ee99be14b8d1220d875a48083d208c922a03d833200583c6551819636184e248183a26ec86d20e140170018012003946e2e59202002886a00e83da29883ba00a8836047830a5bb8b65004c002001800a00383d20f580120f79bd60f680721d68a621ff89120ee883e00680163ae80260088e5e0e180fa03d803e1de8ca60e8822a21e80aa0f1401b000800e51b83d600483de0f482ce0a5801a0164023000800600380120f7800a6f583da29883ba20f89121ff875a01c8a560f48eba3ac8e5e4e9877a221887a00983862708ca639c8ac62b583a21218b222c68cfa2a98aba00882f5009c002001800e00483de6f583da1ff80721d689123ae8e5e1de887a2218eb24e9800a29883ba20f8a560f48ce22b7917a5288b120bd849a2a98cbe008cc2a0d24017000800a295800e0f480365d0802d004c002001800e51b8b962ed800a0f48062038845220382be4ff8d6235a8d76376911e46080120f6875a29889121de83ba00d974221e82f60e184b627e8cfa2b7818a0608c761fa83a2196833e0fd40130008006203800e51b83d211480e2018800a295825e3b7876e1d1876629a980633398b20f1400b0008006003946e0f4886a00480160f7800a0f0803a66283d62ad83b9002c002001800e51b83d200583de1148062004876615d80220f5882a6809c0a0f183ba0ac892633188126839a3645d8009008c006000800e0f4857600583de11480620af973a67540170008006004800e51b83d26f599fa6ea808e0f083d60f183ba15d82ce01a880a2234013000800600383d20f680120f1857224880220f780260f080160f587fe0b38dc25a883ba00d974229e883e00bc2f645e8385005c002001800e51b80260f083d20f680120f1892200883de15c875a01c883a00583ba115880251787860cf911e0e88efa1b493ea0e140170008006003946e0f483da00483c624880220f7883a00983c24808b9615c875a01c99be00a8d1200599862ce922a03d8286065834a0cc935a681815637f83424f282de1648269009c002001800e51b83d20f680120f1892200883de02f80260f5883a00c88020ee802e31f8c9a32c922a0e182f60cc8ade2ac95260a78b1e1cd810100bc002001800e0f6803220083ba0f480120f1892200883de02f80260f585721d680725808dca0a1802e01f83a100cc002001800e51b83da0f480120f1892200883de02f80260f585721d680721e18e5e3648f265518f3270782f648a82fe5898c7e33683ba70984565f84023001857211488066af40130008006003946e0f683d200483c215d891e00c83de1148806550804600883d500cc006000800e247946e0f4857602f808600983d620e830a4b9983e04e840e0cc803220083ba663919a58984860d283860bd83a21828c9a2cf916900cc00200180d6103800e24783d215d875a01c82623c388521e1945e3958e5e0cf83423c983a21218fce0ee9b0a2e19931009c002001800e24783d215d875a01c89f21ff8e5a1e1826e0168e5e3c98f325da82f609a89b619340130008006003946e0f6875a01c83d2254804200487fe24487863978eba00983ba3338ab66c495fe00c83dd009c00200187fe01c875a00389121e18e62371911e35a8e5e3ae83d2007802605783dd009c002001800e51b8b9625483d220f80260bd8ab233e8b122fe8ae214b84660e8402700089f2003946e0f48cbe00d9b120458059007c00200183d2114843a0f7834a2ae80a5004c006003946e2e589520f6875a01c886a0f58012344811e20d99be51e849600a852e0b780f62d9801e12e40130008006003946e0f483da0ee83d601c875a115880200983de21c911e35a80126e940430008006003946e25483d229e80422e58a320f583da0ee821201c875a115880200983de6a08871009c002001800e51b83d2115807220e830a56f96ee0e182f63238025010c002001800e51b83d20f683ba01c875a1ff89121e18cce2ad8e5e0f78eba6c495fe00cc116707402b29e93e1009c75a2008aca67c401354e8011007cab210394c9001c0060f9401b2548115005c942130400b012924d001c042002806615e83c2005800a14b800613499be0f5401700280420198546157857a14b800e13480060468a8224682ba00584060a682da0cb80320098352)) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  intro h3 h5 h9 h39 h45 h50 h53 h73 h81 h102 h103 h109 h115 h117 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u2 := (R u3 (R u1 (zu 0 0 [1,2] (by decide)) 1) 3)
  have u17 := (R u3 (R u1 (zu 0 0 [2,16] (by decide)) 1) 3)
  have u67 := (R u3 (m.sepC 2 (by decide)) 3)
  have u37 := (m.pinC 36 0 (by decide))
  have u101 := (m.pinC 36 1 (by decide))
  have u38 := (R u39 (R u37 (zu 36 0 [37,38] (by decide)) 37) 39)
  have u69 := (R u102 (R u101 (zu 36 1 [37,4] (by decide)) 101) 102)
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u114 := (R u115 (R u113 (zu 48 1 [49,50] (by decide)) 113) 115)
  have u51 := (R u115 (m.sepC 50 (by decide)) 115)
  have u33 := (m.missC 0 (by decide))
  have u97 := (m.missC 1 (by decide))
  have u66 := (R (R (R (R (R (R u65 (zl 0 1 [1,2,4,8,16,32] (by decide)) 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have bk1 := C4Bank424224421x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk37 := C4Bank424224421x37 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u37 (@R f) m.upC
  have bk41 := C4Bank424224421x41 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u41 (@R f) m.upC
  have bk65 := C4Bank424224421x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk101 := C4Bank424224421x101 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u101 (@R f) m.upC
  have bk105 := C4Bank424224421x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have bk113 := C4Bank424224421x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24500 := ⟨⟨⟨⟨⟨⟨(R u66 bk65.1.1.2.2.2 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,22] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.1.2.2.2 66),(R u66 bk65.1.1.2.2.2 66)⟩,(zl 22 1 [23,20,30,6,54] (by decide)),(R u39 (zu 39 0 [38,35,55] (by decide)) 39),(m.sepC 60 (by decide))⟩,⟨⟨Z334,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [61,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z334,Z334⟩,(zl 26 0 [27,24,30,18,58] (by decide)),(zu 43 0 [42,47,11] (by decide)),(zu 63 1 [61,59,31] (by decide))⟩,⟨(zl 11 1 [10,9,3,27,43] (by decide)),(zu 29 0 [31,25,13] (by decide)),(zl 47 0 [46,45,39,63,15] (by decide)),(zb 25 5 (by decide))⟩,⟨(zu 15 1 [13,31,47] (by decide)),(zl 31 0 [29,27,23,15,63] (by decide)),(zl 55 0 [54,51,63,39,23] (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨⟨(R u3 bk1.2.2.1.2.1 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.1.2.1 3),(R u3 bk1.2.2.1.2.1 3)⟩,(zu 23 0 [21,19,55] (by decide)),(zu 39 1 [35,47,55] (by decide)),(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨(zl 7 1 [6,5,15,23,39] (by decide)),(zu 27 0 [26,31,19] (by decide)),(zu 43 1 [42,47,59] (by decide)),(m.conC 11 (by decide))⟩,⟨(zl 14 0 [15,10,6,30,46] (by decide)),(zu 29 1 [31,21,61] (by decide)),(R u115 bk113.2.1.2.1 115),(m.conC 11 (by decide))⟩,⟨(R u3 (zu 18 0 [19,26,2] (by decide)) 3),(R u102 (zu 33 1 [35,37,41] (by decide)) 102),(zu 57 0 [59,61,25] (by decide)),(zb 61 1 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z161,Z161⟩,(zu 23 1 [22,31,55] (by decide)),bk41.1.2.2.1.2,(zu 63 0 [62,61,59] (by decide))⟩,⟨(R u66 (zu 9 1 [13,1,41] (by decide)) 66),(zl 27 0 [26,25,19,11,59] (by decide)),(zu 45 0 [47,41,61] (by decide)),(zb 10 4 (by decide))⟩,⟨(zu 15 0 [14,11,7] (by decide)),(zu 30 0 [28,26,14] (by decide)),(R u115 (zu 51 1 [50,55,19] (by decide)) 115),(zb 40 0 (by decide))⟩,⟨(zu 19 1 [18,23,27] (by decide)),(zl 35 0 [34,33,43,51,3] (by decide)),(R (zl 58 0 [59,56,50,42,26] (by decide)) u51 51),(R (R (m.outerC [13,41,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u102 Z288 102),(R u102 Z288 102)⟩,(R (R (R (zl 24 1 [25,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),bk41.2.1.1.2.1,(zu 63 0 [59,55,47] (by decide))⟩,⟨(zu 10 1 [14,26,42] (by decide)),(zu 27 1 [25,11,59] (by decide)),(R u39 (zu 46 0 [47,38,62] (by decide)) 39),(zb 19 3 (by decide))⟩,⟨(zl 15 0 [14,13,11,7,47] (by decide)),(zu 30 1 [31,14,62] (by decide)),(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u114 114) u117 117),(m.conC 10 (by decide))⟩,⟨(zu 21 0 [20,17,53] (by decide)),(R u102 bk101.1.2.2.2.1 102),(zu 59 0 [51,43,27] (by decide)),(R (R (m.outerC [28,42,49] (by decide)) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.1.2.2.2.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.2.2.2.1 66),(R u66 bk65.1.2.2.2.1 66)⟩,(zu 23 0 [22,21,19] (by decide)),(R u39 (zu 39 0 [38,55,7] (by decide)) 39),(R (R (R (zl 60 1 [62,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨(m.sepC 7 (by decide)),(zl 26 0 [24,30,18,10,58] (by decide)),(zu 43 0 [41,47,35] (by decide)),(zu 63 1 [59,55,47] (by decide))⟩,⟨(zu 12 0 [13,14,28] (by decide)),(zu 29 0 [31,13,61] (by decide)),(zl 47 1 [46,45,43,39,15] (by decide)),(zb 26 3 (by decide))⟩,⟨(zu 15 1 [7,31,47] (by decide)),(zu 31 1 [27,23,15] (by decide)),(zl 55 1 [54,53,51,63,39] (by decide)),(zb 58 3 (by decide))⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.2.2 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,25] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.1.2.2.2 3),(R u3 bk1.2.1.2.2.2 3)⟩,(zu 23 0 [19,31,7] (by decide)),bk41.1.1.1.1,(zl 62 0 [63,60,58,54,30] (by decide))⟩,⟨(zu 9 0 [11,13,25] (by decide)),(zu 27 0 [26,19,59] (by decide)),(zu 43 1 [42,59,11] (by decide)),(zb 2 3 (by decide))⟩,⟨(zu 14 1 [15,6,46] (by decide)),(zu 29 1 [21,13,61] (by decide)),(R u115 (zl 50 1 [51,54,58,34,18] (by decide)) 115),(zb 33 5 (by decide))⟩,⟨(R u115 (zu 18 1 [19,26,50] (by decide)) 115),(m.sepC 34 (by decide)),(zu 57 1 [59,41,25] (by decide)),(zb 61 4 (by decide))⟩⟩,⟨⟨⟨(R u66 Z181 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z181 66),(R u66 Z181 66)⟩,(zu 23 1 [21,19,55] (by decide)),(zl 41 0 [43,45,33,57,9] (by decide)),(zu 63 0 [62,59,55] (by decide))⟩,⟨(m.sepC 10 (by decide)),(zu 27 1 [26,25,59] (by decide)),(R u102 (zu 45 1 [47,41,37] (by decide)) 102),(zb 11 3 (by decide))⟩,⟨(zu 15 0 [14,7,47] (by decide)),(zu 30 0 [26,22,62] (by decide)),(zu 51 1 [55,59,35] (by decide)),(zb 42 2 (by decide))⟩,⟨(zl 19 1 [18,17,23,27,51] (by decide)),(zl 35 1 [34,33,39,43,3] (by decide)),(zu 58 1 [59,62,26] (by decide)),(R (R (m.outerC [19,41,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u102 Z293 102),(R u102 Z293 102)⟩,(zl 25 0 [24,27,29,9,57] (by decide)),bk105.2.2.2.1,(zu 63 1 [62,61,59] (by decide))⟩,⟨(m.sepC 11 (by decide)),(zu 27 1 [19,11,59] (by decide)),(R u39 (zu 46 0 [42,38,14] (by decide)) 39),(zb 21 1 (by decide))⟩,⟨(zu 15 1 [14,13,47] (by decide)),(zu 30 1 [28,22,62] (by decide)),(R u39 (zu 54 0 [55,38,22] (by decide)) 39),(zb 48 3 (by decide))⟩,⟨(zl 21 0 [23,17,29,5,53] (by decide)),(R u39 bk37.2.2.1.2.2 39),(zl 59 0 [58,57,51,43,27] (by decide)),(R (R (m.outerC [35,42,49] (by decide)) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.2.1.1.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.2.1.1.1 66),(R u66 bk65.2.1.1.1 66)⟩,(zu 23 0 [22,19,31] (by decide)),(zu 39 0 [47,55,7] (by decide)),(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨(zl 7 0 [6,5,15,23,39] (by decide)),(zl 26 1 [27,24,18,10,58] (by decide)),(zu 43 0 [41,35,11] (by decide)),(zl 63 1 [62,61,59,47,31] (by decide))⟩,⟨(zu 13 0 [12,9,45] (by decide)),(zu 29 0 [21,13,61] (by decide)),(zl 47 1 [45,43,39,63,15] (by decide)),(zb 28 1 (by decide))⟩,⟨(R (R (R (zl 17 0 [16,21,25,1,49] (by decide)) u2 2) u17 17) u50 50),(zl 31 1 [30,29,27,23,63] (by decide)),(zl 55 1 [54,51,63,39,23] (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨⟨(R u3 Z147 3),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,49] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u3 Z147 3),(R u3 Z147 3)⟩,(zu 23 1 [22,21,19] (by decide)),bk105.1.1.1.1,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨(R (R (zl 9 0 [8,13,1,25,41] (by decide)) u2 2) u9 9),(zu 27 0 [25,31,59] (by decide)),(zu 43 1 [41,35,59] (by decide)),(zb 7 0 (by decide))⟩,⟨(zl 14 1 [15,12,10,6,46] (by decide)),(zu 30 0 [31,28,14] (by decide)),(zu 51 0 [55,35,19] (by decide)),(zb 35 4 (by decide))⟩,⟨(zu 19 0 [18,23,51] (by decide)),(R u39 (R u3 (zu 34 0 [38,42,2] (by decide)) 3) 39),(R (R (zl 57 1 [56,59,49,41,25] (by decide)) u114 114) u121 121),(zb 62 2 (by decide))⟩⟩,⟨⟨⟨Z186,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,49] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z186,Z186⟩,(zu 23 1 [19,31,55] (by decide)),bk105.1.2.2.2.1,(zu 63 0 [62,55,31] (by decide))⟩,⟨(zu 10 0 [11,26,42] (by decide)),(zu 27 1 [26,19,11] (by decide)),(R u102 (zu 45 1 [47,37,13] (by decide)) 102),(zb 14 3 (by decide))⟩,⟨(zu 15 0 [13,11,47] (by decide)),(zu 30 1 [31,28,22] (by decide)),(R (zl 51 1 [49,55,59,35,19] (by decide)) u114 114),(zb 43 3 (by decide))⟩,⟨(zl 19 1 [17,23,27,3,51] (by decide)),(zl 35 1 [33,39,43,51,3] (by decide)),(R u115 (zu 58 1 [62,50,42] (by decide)) 115),(R (R (m.outerC [22,41,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u39 (R u3 Z307 3) 39),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u39 (R u3 Z307 3) 39),(R u39 (R u3 Z307 3) 39)⟩,(zu 25 1 [24,27,57] (by decide)),bk105.2.2.1.1,(zu 63 1 [62,59,55] (by decide))⟩,⟨(zl 11 0 [10,9,15,3,43] (by decide)),(zu 28 0 [30,24,60] (by decide)),(zu 46 1 [47,62,14] (by decide)),(zb 22 3 (by decide))⟩,⟨(zu 15 1 [14,7,31] (by decide)),(zu 30 1 [26,14,62] (by decide)),(R u115 (zu 54 1 [55,50,22] (by decide)) 115),(zb 53 4 (by decide))⟩,⟨(zl 21 1 [20,23,17,5,53] (by decide)),(R u39 bk37.2.1.1.2 39),(zu 59 1 [57,63,27] (by decide)),(R (R (m.outerC [41,49,61] (by decide)) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.1.1 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,19] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.2.1.1 3),(R u3 bk1.2.2.2.1.1 3)⟩,(zu 23 0 [22,31,55] (by decide)),(R u102 (zu 39 1 [37,35,7] (by decide)) 102),(zu 61 1 [60,45,29] (by decide))⟩,⟨(zu 7 1 [3,15,23] (by decide)),(zu 27 0 [26,25,31] (by decide)),(zu 43 0 [47,59,11] (by decide)),(m.conC 7 (by decide))⟩,⟨(zl 13 1 [12,9,5,29,45] (by decide)),(zu 29 1 [31,25,21] (by decide)),(R u115 bk113.2.2.2.1 115),(zb 31 2 (by decide))⟩,⟨(R u66 (zu 17 1 [21,25,1] (by decide)) 66),(zl 31 1 [29,27,23,15,63] (by decide)),(R u49 bk41.2.2.2.2.2 49),(m.conC 0 (by decide))⟩⟩,⟨⟨⟨(R u3 Z151 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z151 3),(R u3 Z151 3)⟩,(zu 23 1 [22,19,31] (by decide)),bk41.1.1.2.2.1,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨(R u66 (zu 9 1 [11,1,25] (by decide)) 66),(zu 27 0 [31,19,11] (by decide)),(zu 43 1 [47,59,11] (by decide)),(zb 7 4 (by decide))⟩,⟨(zu 15 0 [14,13,11] (by decide)),(zu 30 0 [31,22,14] (by decide)),(R (R (zl 51 0 [50,49,55,35,19] (by decide)) u50 50) u51 51),(zb 38 3 (by decide))⟩,⟨(zl 19 0 [18,17,27,3,51] (by decide)),(zu 35 0 [39,43,51] (by decide)),(zu 58 0 [59,62,26] (by decide)),(R (R (m.outerC [7,41,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,(zl 23 1 [22,21,31,7,55] (by decide)),(m.sepC 42 (by decide)),(zu 63 0 [61,59,31] (by decide))⟩,⟨(R (zl 10 0 [11,8,14,26,42] (by decide)) u9 9),(zu 27 1 [25,31,11] (by decide)),(zu 45 1 [41,61,13] (by decide)),(zb 18 5 (by decide))⟩,⟨(zu 15 0 [11,7,31] (by decide)),(zu 30 1 [31,26,14] (by decide)),(R u102 (zu 53 1 [55,61,37] (by decide)) 102),(zb 47 1 (by decide))⟩,⟨(zu 20 1 [21,22,28] (by decide)),(R u102 bk101.1.2.2.1 102),(R (zl 58 1 [59,56,62,42,26] (by decide)) u121 121),(R (R (m.outerC [25,42,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u3 Z317 3),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [49,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u3 Z317 3),(R u3 Z317 3)⟩,(zu 25 1 [27,17,57] (by decide)),(zl 42 1 [43,46,34,58,10] (by decide)),(zu 63 1 [62,55,31] (by decide))⟩,⟨(zl 11 0 [9,15,3,27,43] (by decide)),(zu 28 1 [29,20,60] (by decide)),(m.sepC 47 (by decide)),(zb 25 1 (by decide))⟩,⟨(zu 15 1 [13,11,31] (by decide)),(zl 31 0 [30,29,27,23,63] (by decide)),(zu 55 0 [54,51,39] (by decide)),(zb 55 0 (by decide))⟩,⟨(zl 22 0 [23,20,18,6,54] (by decide)),(R u39 bk37.2.2.1.2.1 39),(zl 59 1 [58,57,63,43,27] (by decide)),(R (R (m.outerC [42,49,59] (by decide)) u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 bk65.1.2.1.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,25] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.2.1.1 66),(R u66 bk65.1.2.1.1 66)⟩,(zl 22 1 [23,18,30,6,54] (by decide)),(R u39 (zu 39 0 [38,35,7] (by decide)) 39),(R (R (zl 60 0 [62,56,52,44,28] (by decide)) u45 45) u53 53)⟩,⟨(R (R (R (zl 6 1 [7,4,2,14,38] (by decide)) u67 67) u69 69) u103 103),(zl 26 0 [27,24,30,10,58] (by decide)),(zu 43 0 [42,35,59] (by decide)),(zu 63 1 [61,55,47] (by decide))⟩,⟨(zl 11 1 [10,15,3,27,43] (by decide)),(zu 29 0 [31,25,61] (by decide)),(zl 47 0 [46,43,39,63,15] (by decide)),(zb 26 0 (by decide))⟩,⟨(zu 15 1 [11,7,31] (by decide)),(zu 31 1 [30,27,15] (by decide)),(zl 55 0 [53,51,63,39,23] (by decide)),(zb 55 4 (by decide))⟩⟩,⟨⟨⟨(R u3 bk1.2.2.1.2.2 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.1.2.2 3),(R u3 bk1.2.2.1.2.2 3)⟩,(zu 23 0 [21,31,7] (by decide)),(zu 39 1 [35,55,7] (by decide)),(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨(zl 7 1 [6,3,15,23,39] (by decide)),(zu 27 0 [26,31,11] (by decide)),(zu 43 1 [42,47,11] (by decide)),(zb 2 0 (by decide))⟩,⟨(zu 14 1 [15,10,6] (by decide)),(zu 29 1 [31,13,61] (by decide)),(R u115 bk113.2.2.1.2.1 115),(zb 33 0 (by decide))⟩,⟨(R u3 (zu 18 0 [22,26,2] (by decide)) 3),(R u102 (R u66 (zu 33 1 [35,37,1] (by decide)) 66) 102),(zu 57 0 [59,41,25] (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨⟨(R u66 Z178 66),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,49] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u66 Z178 66),(R u66 Z178 66)⟩,(zu 23 1 [22,7,55] (by decide)),bk41.1.1.1.2.2,(zu 63 0 [62,61,55] (by decide))⟩,⟨(zu 9 1 [13,25,41] (by decide)),(zu 27 1 [26,25,31] (by decide)),(zu 45 0 [47,41,13] (by decide)),(zb 11 0 (by decide))⟩,⟨(zu 15 0 [14,11,31] (by decide)),(zu 30 0 [28,26,62] (by decide)),(R u115 (zu 51 1 [50,59,35] (by decide)) 115),(zb 40 3 (by decide))⟩,⟨(zu 19 1 [17,23,27] (by decide)),(zl 35 0 [34,39,43,51,3] (by decide)),(R (zl 58 0 [56,62,50,42,26] (by decide)) u51 51),(R (R (m.outerC [13,42,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z290 66),(R u66 Z290 66)⟩,(m.sepC 25 (by decide)),bk41.2.1.2.2.1,(zu 63 0 [59,55,31] (by decide))⟩,⟨(R (R (zl 10 1 [11,8,14,2,26] (by decide)) u67 67) u73 73),(zu 27 1 [31,19,11] (by decide)),(R u39 (zu 46 0 [47,38,14] (by decide)) 39),(zb 19 4 (by decide))⟩,⟨(zu 15 1 [14,13,11] (by decide)),(zu 30 1 [28,26,22] (by decide)),(m.sepC 54 (by decide)),(zb 47 5 (by decide))⟩,⟨(zu 21 0 [17,5,53] (by decide)),(R u102 bk101.1.2.2.2.2 102),(zl 59 0 [58,57,63,51,43] (by decide)),(R (R (m.outerC [31,41,49] (by decide)) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.1.2.1.2 66),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,49] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u66 bk65.1.2.1.2 66),(R u66 bk65.1.2.1.2 66)⟩,(zu 23 0 [22,21,31] (by decide)),(zu 39 0 [35,47,55] (by decide)),(zu 61 0 [60,53,29] (by decide))⟩,⟨(zl 7 0 [6,5,3,15,23] (by decide)),(zl 26 1 [27,24,30,18,10] (by decide)),(zu 43 0 [41,47,59] (by decide)),(zu 63 1 [59,55,31] (by decide))⟩,⟨(zu 12 1 [13,14,28] (by decide)),(zu 29 0 [25,21,13] (by decide)),(zl 47 1 [46,45,43,63,15] (by decide)),(zb 26 4 (by decide))⟩,⟨(zl 15 1 [14,11,7,31,47] (by decide)),(zu 31 1 [27,23,63] (by decide)),(zl 55 1 [54,53,51,63,23] (by decide)),(zb 59 0 (by decide))⟩⟩,⟨⟨⟨(R u3 Z113 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z113 3),(R u3 Z113 3)⟩,(zu 23 0 [19,31,55] (by decide)),bk41.1.1.1.2.1,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨(zu 9 0 [11,13,41] (by decide)),(zu 27 0 [26,11,59] (by decide)),(zu 43 1 [41,47,35] (by decide)),(zb 2 4 (by decide))⟩,⟨(zu 14 1 [12,10,46] (by decide)),(zl 29 1 [28,31,25,21,61] (by decide)),(m.sepC 51 (by decide)),(zb 35 0 (by decide))⟩,⟨(R u115 (zu 18 1 [22,26,50] (by decide)) 115),(R u39 (zu 34 0 [35,38,42] (by decide)) 39),(zu 57 1 [61,41,25] (by decide)),(zb 62 0 (by decide))⟩⟩,⟨⟨⟨(R u66 Z182 66),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,49] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u66 Z182 66),(R u66 Z182 66)⟩,(zu 23 1 [21,31,55] (by decide)),bk105.1.1.2.2.2,(zu 63 0 [62,59,47] (by decide))⟩,⟨(R u3 (zu 10 0 [11,14,2] (by decide)) 3),(zu 27 1 [26,31,19] (by decide)),(zu 45 1 [47,41,61] (by decide)),(zb 11 4 (by decide))⟩,⟨(zu 15 0 [14,31,47] (by decide)),(zu 30 0 [26,14,62] (by decide)),(zu 51 1 [55,59,19] (by decide)),(zb 42 3 (by decide))⟩,⟨(zl 19 1 [18,17,23,3,51] (by decide)),(zl 35 1 [34,33,39,51,3] (by decide)),(R u115 (zu 58 1 [59,50,42] (by decide)) 115),(R (R (m.outerC [19,42,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [42,49] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z300,Z300⟩,(zl 25 0 [24,27,17,9,57] (by decide)),bk105.2.2.2.2.2,(zu 63 1 [62,61,55] (by decide))⟩,⟨(zu 11 0 [10,15,27] (by decide)),(zl 27 1 [26,25,31,19,11] (by decide)),(R u39 (zu 46 0 [38,62,14] (by decide)) 39),(zb 21 3 (by decide))⟩,⟨(zu 15 1 [14,11,7] (by decide)),(zu 30 1 [28,14,62] (by decide)),(R u39 (zu 54 0 [62,38,22] (by decide)) 39),(zb 48 4 (by decide))⟩,⟨(zu 21 1 [20,17,53] (by decide)),(R u39 bk37.2.2.2.1 39),(zl 59 0 [58,63,51,43,27] (by decide)),(R (R (m.outerC [41,47,49] (by decide)) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.1.1.1.2 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.1.1.2 66),(R u66 bk65.1.1.1.2 66)⟩,(zu 23 0 [22,19,7] (by decide)),(R (zl 39 0 [37,35,47,55,7] (by decide)) u38 38),(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨(zl 7 0 [6,3,15,23,39] (by decide)),(zl 26 1 [27,30,18,10,58] (by decide)),(zu 43 0 [41,59,11] (by decide)),(zl 63 1 [62,61,55,47,31] (by decide))⟩,⟨(zu 13 0 [15,9,29] (by decide)),(zu 29 1 [28,31,25] (by decide)),(R (R (R (R u49 (R (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u17 17) u33 33) 49) u50 50) u51 51) u53 53),(m.conC 5 (by decide))⟩,⟨(zu 17 1 [19,21,25] (by decide)),(zl 31 1 [30,29,27,15,63] (by decide)),(zl 55 1 [53,51,63,39,23] (by decide)),(zb 59 3 (by decide))⟩⟩,⟨⟨⟨(R u3 Z148 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z148 3),(R u3 Z148 3)⟩,(zu 23 1 [22,21,31] (by decide)),(R (R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u109 109) u121 121),(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨(R u66 (zu 9 1 [11,13,1] (by decide)) 66),(zu 27 0 [25,19,11] (by decide)),(zu 43 1 [41,35,11] (by decide)),(zb 7 1 (by decide))⟩,⟨(zl 14 1 [15,12,10,30,46] (by decide)),(zu 30 0 [31,26,22] (by decide)),(zu 51 0 [59,35,19] (by decide)),(zb 35 5 (by decide))⟩,⟨(zl 19 0 [18,17,23,27,3] (by decide)),(R u115 (zu 34 1 [35,42,50] (by decide)) 115),(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u114 114) u121 121),(zb 62 3 (by decide))⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z192 u67 67),(R Z192 u67 67)⟩,(zu 23 1 [19,7,55] (by decide)),bk105.1.1.1.2,(zu 63 0 [62,47,31] (by decide))⟩,⟨(R u3 (zu 10 0 [14,2,26] (by decide)) 3),(zu 27 1 [26,19,59] (by decide)),(zu 45 1 [47,61,13] (by decide)),(zb 14 4 (by decide))⟩,⟨(zu 15 0 [13,7,31] (by decide)),(zu 30 1 [31,28,14] (by decide)),(m.sepC 53 (by decide)),(zb 45 4 (by decide))⟩,⟨(m.sepC 20 (by decide)),(R u102 bk101.1.1.2.2.2 102),(R u115 (zu 58 1 [62,50,26] (by decide)) 115),(R (R (m.outerC [22,42,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [49,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z308,Z308⟩,(zu 25 1 [24,29,57] (by decide)),bk105.2.1.2.2.1,(zu 63 1 [62,59,47] (by decide))⟩,⟨(zl 11 0 [10,9,15,27,43] (by decide)),(zl 28 0 [29,24,20,12,60] (by decide)),(zu 46 1 [42,62,14] (by decide)),(zb 22 4 (by decide))⟩,⟨(zu 15 1 [14,7,47] (by decide)),(zu 30 1 [22,14,62] (by decide)),(zu 54 1 [55,62,22] (by decide)),(zb 54 0 (by decide))⟩,⟨(zl 21 1 [20,23,29,5,53] (by decide)),(R u39 bk37.2.1.2.1 39),(zu 59 1 [63,43,27] (by decide)),(R (R (m.outerC [41,49,62] (by decide)) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.1.2 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,22] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.2.1.2 3),(R u3 bk1.2.2.2.1.2 3)⟩,(zu 23 0 [22,7,55] (by decide)),(R u102 (zu 39 1 [37,47,55] (by decide)) 102),(zu 61 1 [63,57,53] (by decide))⟩,⟨(zl 7 1 [6,5,3,15,23] (by decide)),(zu 27 0 [26,25,19] (by decide)),(zu 43 0 [35,59,11] (by decide)),(m.conC 8 (by decide))⟩,⟨(zl 13 1 [15,9,5,29,45] (by decide)),(zu 29 1 [31,25,13] (by decide)),(R u115 bk113.2.2.1.2.2 115),(zb 31 3 (by decide))⟩,⟨(R (R (zl 17 1 [16,19,21,25,49] (by decide)) u81 81) u114 114),(m.sepC 33 (by decide)),(R u49 bk41.2.2.2.1.1 49),(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z158,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,49] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z158,Z158⟩,(zu 23 1 [22,19,7] (by decide)),bk41.1.2.1.2.1,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨(R u66 (zu 9 1 [11,1,41] (by decide)) 66),(zu 27 0 [31,19,59] (by decide)),(zl 43 1 [42,47,35,59,11] (by decide)),(zb 7 5 (by decide))⟩,⟨(zu 15 0 [14,13,7] (by decide)),(zu 30 0 [31,22,62] (by decide)),(R (R (zl 51 0 [50,49,59,35,19] (by decide)) u50 50) u51 51),(zb 38 4 (by decide))⟩,⟨(zl 19 0 [18,23,27,3,51] (by decide)),(zl 35 0 [34,33,39,43,51] (by decide)),(zu 58 0 [59,42,26] (by decide)),(R (R (m.outerC [7,42,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u66 Z284 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z284 66),(R u66 Z284 66)⟩,(R (R (zl 24 0 [25,28,16,8,56] (by decide)) u9 9) u17 17),bk41.2.2.1.1,(zu 63 0 [61,55,47] (by decide))⟩,⟨(zu 10 1 [11,14,26] (by decide)),(zu 27 1 [25,31,59] (by decide)),(R u102 (zu 45 1 [37,61,13] (by decide)) 102),(zb 19 0 (by decide))⟩,⟨(zu 15 0 [11,7,47] (by decide)),(zu 30 1 [31,26,62] (by decide)),(zu 53 1 [55,61,21] (by decide)),(zb 47 2 (by decide))⟩,⟨(R (R (R (zl 20 1 [21,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(R u102 bk101.1.1.1.2 102),(m.sepC 59 (by decide)),(R (R (m.outerC [26,41,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u39 (R u3 Z318 3) 39),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u39 (R u3 Z318 3) 39),(R u39 (R u3 Z318 3) 39)⟩,(zu 25 1 [27,9,57] (by decide)),(m.sepC 43 (by decide)),(zu 63 1 [62,47,31] (by decide))⟩,⟨(zl 11 1 [10,9,15,3,27] (by decide)),(zu 28 1 [24,20,60] (by decide)),(zl 47 0 [46,45,43,39,63] (by decide)),(zb 25 2 (by decide))⟩,⟨(zu 15 1 [13,11,47] (by decide)),(zl 31 0 [30,29,27,15,63] (by decide)),(zl 55 0 [54,53,51,63,23] (by decide)),(zb 55 1 (by decide))⟩,⟨(zl 22 0 [23,18,30,6,54] (by decide)),(R u39 (zl 38 0 [39,34,46,54,6] (by decide)) 39),(zl 59 1 [58,57,51,43,27] (by decide)),(R (R (m.outerC [42,49,61] (by decide)) u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 bk65.1.1.2.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.1.2.1 66),(R u66 bk65.1.1.2.1 66)⟩,(zl 22 1 [20,18,30,6,54] (by decide)),(R u39 (zu 39 0 [38,47,55] (by decide)) 39),(zu 60 1 [61,62,28] (by decide))⟩,⟨(R (R (R (zl 6 1 [7,4,2,22,38] (by decide)) u67 67) u69 69) u103 103),(zl 26 0 [27,24,18,10,58] (by decide)),(zu 43 0 [42,35,11] (by decide)),(zu 63 1 [61,55,31] (by decide))⟩,⟨(zl 11 1 [9,15,3,27,43] (by decide)),(zu 29 0 [31,21,13] (by decide)),(zl 47 0 [45,43,39,63,15] (by decide)),(zb 26 1 (by decide))⟩,⟨(zu 15 1 [11,7,47] (by decide)),(zu 31 1 [30,23,15] (by decide)),(zu 55 1 [53,51,63] (by decide)),(zb 55 5 (by decide))⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.1 3),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,49] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u3 bk1.2.1.2.1 3),(R u3 bk1.2.1.2.1 3)⟩,(zu 23 0 [21,31,55] (by decide)),(zu 39 1 [47,55,7] (by decide)),(m.sepC 62 (by decide))⟩,⟨(zl 7 1 [5,3,15,23,39] (by decide)),(zu 27 0 [26,31,59] (by decide)),(zu 43 1 [42,35,59] (by decide)),(m.conC 6 (by decide))⟩,⟨(zu 14 1 [15,10,46] (by decide)),(zu 29 1 [25,21,61] (by decide)),(R u115 bk113.2.2.1.1 115),(zb 33 3 (by decide))⟩,⟨(R (R (zl 18 0 [19,16,22,26,50] (by decide)) u17 17) u51 51),(R u66 (zu 33 1 [35,41,1] (by decide)) 66),(zu 57 1 [59,61,41] (by decide)),(zb 61 2 (by decide))⟩⟩,⟨⟨⟨(R u66 Z179 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z179 66),(R u66 Z179 66)⟩,(zu 23 1 [21,19,31] (by decide)),bk41.1.1.2.1,(zu 63 0 [62,61,47] (by decide))⟩,⟨(R u66 (zu 9 1 [1,25,41] (by decide)) 66),(zu 27 1 [26,25,19] (by decide)),(zu 45 0 [47,61,13] (by decide)),(zb 11 1 (by decide))⟩,⟨(zu 15 0 [14,11,47] (by decide)),(zu 30 0 [28,14,62] (by decide)),(R u115 (zu 51 1 [50,59,19] (by decide)) 115),(zb 41 1 (by decide))⟩,⟨(zu 19 1 [23,27,3] (by decide)),(zl 35 0 [33,39,43,51,3] (by decide)),(R u115 (zu 58 1 [59,62,50] (by decide)) 115),(R (R (m.outerC [14,41,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u102 (R u66 Z291 66) 102),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u102 (R u66 Z291 66) 102),(R u102 (R u66 Z291 66) 102)⟩,(zu 25 0 [24,17,9] (by decide)),(zl 42 0 [43,46,34,58,10] (by decide)),(zu 63 0 [59,47,31] (by decide))⟩,⟨(R (R (zl 10 1 [11,8,14,2,42] (by decide)) u67 67) u73 73),(zu 27 1 [31,19,59] (by decide)),(zu 46 0 [47,62,14] (by decide)),(zb 19 5 (by decide))⟩,⟨(zu 15 1 [14,13,7] (by decide)),(zu 30 1 [28,26,14] (by decide)),(R u39 (zu 54 0 [55,62,38] (by decide)) 39),(zb 48 0 (by decide))⟩,⟨(zu 21 0 [29,5,53] (by decide)),(R u102 bk101.2.1.1.1 102),(zl 59 0 [58,57,63,51,27] (by decide)),(R (R (m.outerC [31,42,49] (by decide)) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.1.2.2.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.2.2.1 66),(R u66 bk65.1.2.2.1 66)⟩,(zu 23 0 [22,21,7] (by decide)),(zu 39 0 [35,47,7] (by decide)),(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨(zl 7 0 [6,5,3,15,39] (by decide)),(zl 26 1 [27,24,30,18,58] (by decide)),(zu 43 0 [41,47,11] (by decide)),(zu 63 1 [59,47,31] (by decide))⟩,⟨(R (R (R (zl 12 1 [13,8,4,28,44] (by decide)) u69 69) u73 73) u109 109),(zu 29 0 [25,21,61] (by decide)),(zl 47 1 [46,45,39,63,15] (by decide)),(zb 26 5 (by decide))⟩,⟨(m.sepC 17 (by decide)),(zu 31 1 [27,15,63] (by decide)),(zl 55 1 [54,53,51,39,23] (by decide)),(zb 59 1 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z141,Z141⟩,(zu 23 0 [19,7,55] (by decide)),(R u41 (zu 40 0 [42,56] (by decide)) 41),(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨(zu 9 0 [11,25,41] (by decide)),(zu 27 0 [25,31,19] (by decide)),(zu 43 1 [41,47,59] (by decide)),(zb 2 5 (by decide))⟩,⟨(zu 14 1 [12,6,46] (by decide)),(m.sepC 30 (by decide)),(zu 51 0 [55,59,35] (by decide)),(zb 35 2 (by decide))⟩,⟨(R (R (zl 18 1 [19,16,22,26,2] (by decide)) u67 67) u81 81),(R u39 (R u3 (zu 34 0 [35,38,2] (by decide)) 3) 39),(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u114 114) u121 121),(m.conC 6 (by decide))⟩⟩,⟨⟨⟨(R u66 Z183 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z183 66),(R u66 Z183 66)⟩,(zu 23 1 [21,7,55] (by decide)),bk105.1.2.1.1,(zu 63 0 [62,59,31] (by decide))⟩,⟨(R u3 (zu 10 0 [11,2,26] (by decide)) 3),(zu 27 1 [26,31,11] (by decide)),(zu 45 1 [47,41,13] (by decide)),(zb 11 5 (by decide))⟩,⟨(zu 15 0 [13,11,7] (by decide)),(zu 30 0 [22,14,62] (by decide)),(zu 51 1 [55,35,19] (by decide)),(zb 42 4 (by decide))⟩,⟨(zl 19 1 [18,17,27,3,51] (by decide)),(zl 35 1 [34,33,43,51,3] (by decide)),(R u115 (zu 58 1 [59,50,26] (by decide)) 115),(R (R (m.outerC [21,41,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u3 Z305 3),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,49] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u3 Z305 3),(R u3 Z305 3)⟩,(zl 25 0 [24,29,17,9,57] (by decide)),bk105.2.2.1.2.2,(zu 63 1 [62,61,47] (by decide))⟩,⟨(zu 11 0 [15,27,43] (by decide)),(zl 27 1 [26,25,31,19,59] (by decide)),(zu 46 1 [47,42,62] (by decide)),(zb 22 0 (by decide))⟩,⟨(zu 15 1 [14,11,31] (by decide)),(zu 30 1 [26,22,14] (by decide)),(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u51 51) u53 53),(zb 48 5 (by decide))⟩,⟨(zu 21 1 [23,29,53] (by decide)),(R u39 bk37.2.2.2.2.1 39),(zl 59 0 [57,63,51,43,27] (by decide)),(R (R (m.outerC [41,49,55] (by decide)) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,49] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u66 Z87 66),(R u66 Z87 66)⟩,(zu 23 0 [22,19,55] (by decide)),(R u102 (zu 39 1 [37,35,47] (by decide)) 102),(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨(zl 7 0 [5,3,15,23,39] (by decide)),(zl 26 1 [24,30,18,10,58] (by decide)),(zu 43 0 [47,35,59] (by decide)),(zl 63 1 [61,59,55,47,31] (by decide))⟩,⟨(zl 13 1 [12,15,9,5,29] (by decide)),(zu 29 1 [28,31,21] (by decide)),(R u115 bk113.2.2.2.2.1 115),(zb 31 0 (by decide))⟩,⟨(R u66 (zu 17 1 [19,21,1] (by decide)) 66),(zl 31 1 [30,29,23,15,63] (by decide)),(R u49 bk41.2.2.2.1.2 49),(zb 59 4 (by decide))⟩⟩,⟨⟨⟨(R u3 Z149 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z149 3),(R u3 Z149 3)⟩,(zu 23 1 [22,21,7] (by decide)),(m.sepC 41 (by decide)),(zl 62 1 [63,60,58,54,30] (by decide))⟩,⟨(zu 9 1 [11,13,25] (by decide)),(zu 27 0 [25,19,59] (by decide)),(zu 43 1 [41,59,11] (by decide)),(zb 7 2 (by decide))⟩,⟨(zl 14 1 [15,10,6,30,46] (by decide)),(zu 30 0 [31,26,14] (by decide)),(R (R (zl 51 0 [50,49,55,59,35] (by decide)) u50 50) u51 51),(zb 38 0 (by decide))⟩,⟨(zl 19 0 [18,17,23,27,51] (by decide)),(R (R (R (zl 34 1 [35,32,38,42,2] (by decide)) u67 67) u97 97) u103 103),(m.sepC 58 (by decide)),(zb 62 4 (by decide))⟩⟩,⟨⟨⟨Z247,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,49] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z247,Z247⟩,(zu 23 1 [31,7,55] (by decide)),bk105.2.1.1.1,(zu 63 0 [61,59,55] (by decide))⟩,⟨(R u3 (zu 10 0 [14,2,42] (by decide)) 3),(zu 27 1 [26,11,59] (by decide)),(R u102 (zu 45 1 [41,37,61] (by decide)) 102),(zb 15 3 (by decide))⟩,⟨(zu 15 0 [13,7,47] (by decide)),(zu 30 1 [31,28,62] (by decide)),(zu 53 0 [55,61,21] (by decide)),(m.conC 4 (by decide))⟩,⟨(zu 20 0 [21,22,28] (by decide)),(R u102 bk101.1.2.1.1 102),(zu 58 1 [62,42,26] (by decide)),(R (R (m.outerC [25,31,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u39 Z309 39),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [49,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u39 Z309 39),(R u39 Z309 39)⟩,(zu 25 1 [24,9,57] (by decide)),bk105.2.1.2.1,(zu 63 1 [62,59,31] (by decide))⟩,⟨(zl 11 0 [10,9,3,27,43] (by decide)),(zu 28 1 [29,24,20] (by decide)),(R (R (zl 46 1 [47,44,38,62,14] (by decide)) u103 103) u109 109),(zb 22 5 (by decide))⟩,⟨(zu 15 1 [14,31,47] (by decide)),(m.sepC 31 (by decide)),(R u115 (zu 54 1 [50,62,22] (by decide)) 115),(zb 54 1 (by decide))⟩,⟨(zl 21 1 [23,17,29,5,53] (by decide)),(R u39 bk37.2.1.2.2.2 39),(zl 59 1 [58,57,63,51,43] (by decide)),(R (R (m.outerC [42,47,49] (by decide)) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.2.1 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.2.2.1 3),(R u3 bk1.2.2.2.2.1 3)⟩,(zu 23 0 [21,19,31] (by decide)),(R u102 (zu 39 1 [37,47,7] (by decide)) 102),(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨(zl 7 1 [6,5,3,15,39] (by decide)),(zu 27 0 [26,25,11] (by decide)),(zl 43 0 [42,41,47,59,11] (by decide)),(m.conC 9 (by decide))⟩,⟨(m.sepC 14 (by decide)),(zu 29 1 [31,25,61] (by decide)),(R u115 bk113.2.1.2.2.2 115),(zb 31 4 (by decide))⟩,⟨(m.sepC 18 (by decide)),(R (R (R (R (zl 33 0 [32,35,37,49,1] (by decide)) u2 2) u33 33) u38 38) u50 50),(m.sepC 57 (by decide)),(zb 60 3 (by decide))⟩⟩,⟨⟨⟨Z159,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z159,Z159⟩,(zu 23 1 [22,19,55] (by decide)),bk41.1.2.1.2.2,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨(zu 9 1 [11,25,41] (by decide)),(zu 27 0 [31,11,59] (by decide)),(zl 43 1 [41,47,35,59,11] (by decide)),(zb 9 0 (by decide))⟩,⟨(zu 15 0 [14,13,31] (by decide)),(zu 30 0 [31,14,62] (by decide)),(R u115 (zu 51 1 [50,55,59] (by decide)) 115),(zb 38 5 (by decide))⟩,⟨(zl 19 0 [17,23,27,3,51] (by decide)),(zl 35 0 [34,33,39,43,3] (by decide)),(zu 58 0 [62,42,26] (by decide)),(R (R (m.outerC [11,41,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u66 Z285 66),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,49] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u66 Z285 66),(R u66 Z285 66)⟩,(R (R (zl 24 0 [26,28,16,8,56] (by decide)) u9 9) u17 17),bk41.2.2.1.2.2,(zu 63 0 [61,55,31] (by decide))⟩,⟨(zu 10 1 [11,14,42] (by decide)),(zu 27 1 [25,19,11] (by decide)),(m.sepC 46 (by decide)),(zb 19 1 (by decide))⟩,⟨(zu 15 0 [11,31,47] (by decide)),(zu 30 1 [31,22,14] (by decide)),(R u102 (zu 53 1 [55,37,21] (by decide)) 102),(zb 47 3 (by decide))⟩,⟨(R (R (R (zl 20 1 [22,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(R u102 bk101.1.1.2.1 102),(zu 59 0 [58,57,51] (by decide)),(R (R (m.outerC [26,42,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u39 (R u3 Z319 3) 39),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u39 (R u3 Z319 3) 39),(R u39 (R u3 Z319 3) 39)⟩,(zl 25 1 [27,29,17,9,57] (by decide)),(zu 43 0 [42,47,35] (by decide)),(zu 63 1 [61,59,55] (by decide))⟩,⟨(zl 11 1 [10,9,15,3,43] (by decide)),(m.sepC 29 (by decide)),(zl 47 0 [46,45,43,39,15] (by decide)),(zb 25 3 (by decide))⟩,⟨(zu 15 1 [13,7,31] (by decide)),(zl 31 0 [30,29,23,15,63] (by decide)),(zl 55 0 [54,53,51,39,23] (by decide)),(zb 55 2 (by decide))⟩,⟨(zl 22 1 [23,20,18,30,54] (by decide)),(m.sepC 39 (by decide)),(zl 59 1 [58,63,51,43,27] (by decide)),(R (R (m.outerC [42,49,62] (by decide)) u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 bk65.1.1.2.2.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.1.2.2.1 66),(R u66 bk65.1.1.2.2.1 66)⟩,(m.sepC 23 (by decide)),(R u39 (zu 39 0 [38,47,7] (by decide)) 39),(R (R (R (zl 60 1 [61,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨(R (R (R (zl 6 1 [4,2,14,22,38] (by decide)) u67 67) u69 69) u103 103),(zl 26 0 [27,30,18,10,58] (by decide)),(zu 43 0 [42,59,11] (by decide)),(zu 63 1 [61,47,31] (by decide))⟩,⟨(m.sepC 12 (by decide)),(zu 29 0 [31,21,61] (by decide)),(zl 47 1 [46,45,43,39,63] (by decide)),(zb 26 2 (by decide))⟩,⟨(zu 15 1 [11,31,47] (by decide)),(zu 31 1 [29,27,63] (by decide)),(zu 55 1 [53,63,23] (by decide)),(zb 58 1 (by decide))⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.2.1 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,21] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.1.2.2.1 3),(R u3 bk1.2.1.2.2.1 3)⟩,(zu 23 0 [21,7,55] (by decide)),(R (zl 39 1 [38,35,47,55,7] (by decide)) u103 103),(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨(m.sepC 9 (by decide)),(zu 27 0 [26,19,11] (by decide)),(zu 43 1 [42,35,11] (by decide)),(zb 2 2 (by decide))⟩,⟨(zu 14 1 [15,6,30] (by decide)),(zu 29 1 [25,13,61] (by decide)),(R u115 bk113.2.1.1.2 115),(zb 33 4 (by decide))⟩,⟨(R u115 (zu 18 1 [19,22,50] (by decide)) 115),(R u102 (R u66 (zu 33 1 [37,41,1] (by decide)) 66) 102),(zu 57 1 [59,61,25] (by decide)),(zb 61 3 (by decide))⟩⟩,⟨⟨⟨(R u66 Z180 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z180 66),(R u66 Z180 66)⟩,(zu 23 1 [21,19,7] (by decide)),bk41.1.2.2.2.1,(zu 63 0 [62,61,31] (by decide))⟩,⟨(R (zl 9 1 [8,11,13,25,41] (by decide)) u73 73),(zu 27 1 [26,25,11] (by decide)),(R (R (zl 45 0 [44,41,37,61,13] (by decide)) u38 38) u45 45),(zb 11 2 (by decide))⟩,⟨(zu 15 0 [14,7,31] (by decide)),(zu 30 0 [26,22,14] (by decide)),(R u115 (zu 51 1 [50,35,19] (by decide)) 115),(zb 42 0 (by decide))⟩,⟨(zl 19 1 [18,17,23,27,3] (by decide)),(zl 35 1 [34,33,39,43,51] (by decide)),(zu 58 1 [59,62,42] (by decide)),(R (R (m.outerC [14,42,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u102 (R u66 Z292 66) 102),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u102 (R u66 Z292 66) 102),(R u102 (R u66 Z292 66) 102)⟩,(zl 25 0 [24,27,29,17,57] (by decide)),bk105.2.2.2.2.1,(zu 63 0 [55,47,31] (by decide))⟩,⟨(R (R (zl 10 1 [8,14,2,26,42] (by decide)) u67 67) u73 73),(zu 27 1 [31,11,59] (by decide)),(R u39 (zu 46 0 [42,38,62] (by decide)) 39),(zb 20 5 (by decide))⟩,⟨(zu 15 1 [14,13,31] (by decide)),(zu 30 1 [28,26,62] (by decide)),(zu 54 0 [55,62,22] (by decide)),(zb 48 1 (by decide))⟩,⟨(zl 21 0 [20,23,17,29,53] (by decide)),(R u102 (zl 37 1 [39,33,45,53,5] (by decide)) 102),(zl 59 0 [58,57,63,43,27] (by decide)),(R (R (m.outerC [35,41,49] (by decide)) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.1.2.2.2.2 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.2.2.2.2 66),(R u66 bk65.1.2.2.2.2 66)⟩,(zu 23 0 [22,21,55] (by decide)),(zu 39 0 [35,55,7] (by decide)),(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨(zl 7 0 [6,5,3,23,39] (by decide)),(zl 26 1 [27,24,30,10,58] (by decide)),(zu 43 0 [41,35,59] (by decide)),(zu 63 1 [55,47,31] (by decide))⟩,⟨(R (R (R (zl 12 1 [14,8,4,28,44] (by decide)) u69 69) u73 73) u109 109),(zu 29 0 [25,13,61] (by decide)),(zl 47 1 [46,43,39,63,15] (by decide)),(zb 27 5 (by decide))⟩,⟨(zu 17 0 [19,21,25] (by decide)),(zu 31 1 [23,15,63] (by decide)),(zl 55 1 [54,53,63,39,23] (by decide)),(zb 59 2 (by decide))⟩⟩,⟨⟨⟨(R u3 Z146 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z146 3),(R u3 Z146 3)⟩,(zu 23 0 [31,7,55] (by decide)),(R (R u41 (R (R (zl 40 0 [41,42,44,32,56,8] (by decide)) u9 9) u33 33) 41) u45 45),(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨(R (R (zl 9 0 [8,11,13,1,41] (by decide)) u2 2) u9 9),(zu 27 0 [25,31,11] (by decide)),(zu 43 1 [41,47,11] (by decide)),(zb 5 5 (by decide))⟩,⟨(zu 14 1 [10,6,46] (by decide)),(zu 30 0 [31,28,26] (by decide)),(zu 51 0 [55,59,19] (by decide)),(zb 35 3 (by decide))⟩,⟨(m.sepC 19 (by decide)),(R u3 (zu 34 0 [35,42,2] (by decide)) 3),(R (R (zl 57 1 [56,59,61,49,25] (by decide)) u114 114) u121 121),(zb 62 1 (by decide))⟩⟩,⟨⟨⟨Z184,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z184,Z184⟩,(zu 23 1 [19,31,7] (by decide)),bk105.1.2.1.2,(zu 63 0 [62,55,47] (by decide))⟩,⟨(R u3 (zu 10 0 [11,2,42] (by decide)) 3),(zu 27 1 [26,31,59] (by decide)),(R u102 (zu 45 1 [47,37,61] (by decide)) 102),(zb 14 0 (by decide))⟩,⟨(zu 15 0 [13,11,31] (by decide)),(zu 30 1 [31,28,26] (by decide)),(zu 51 1 [59,35,19] (by decide)),(zb 42 5 (by decide))⟩,⟨(zl 19 1 [18,23,27,3,51] (by decide)),(zl 35 1 [34,39,43,51,3] (by decide)),(zu 58 1 [59,42,26] (by decide)),(R (R (m.outerC [21,42,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u3 Z306 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z306 3),(R u3 Z306 3)⟩,(zl 25 0 [27,29,17,9,57] (by decide)),bk105.2.1.2.2.2,(zu 63 1 [62,61,31] (by decide))⟩,⟨(zl 11 0 [10,9,15,3,27] (by decide)),(zu 28 0 [30,24,20] (by decide)),(zu 46 1 [47,42,14] (by decide)),(zb 22 1 (by decide))⟩,⟨(zu 15 1 [14,11,47] (by decide)),(zu 30 1 [26,22,62] (by decide)),(R u115 (zu 54 1 [55,50,62] (by decide)) 115),(zb 51 0 (by decide))⟩,⟨(zl 21 1 [20,23,17,29,53] (by decide)),(R u39 bk37.2.2.2.2.2 39),(zu 59 1 [58,63,27] (by decide)),(R (R (m.outerC [41,49,59] (by decide)) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.2.2 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.2.2.2 3),(R u3 bk1.2.2.2.2.2 3)⟩,(zu 23 0 [22,31,7] (by decide)),(R u102 (zu 39 1 [37,35,55] (by decide)) 102),(zu 61 1 [60,57,53] (by decide))⟩,⟨(zu 7 1 [6,15,23] (by decide)),(m.sepC 27 (by decide)),(zu 43 0 [47,35,11] (by decide)),(m.conC 5 (by decide))⟩,⟨(zl 13 1 [12,15,9,5,45] (by decide)),(zu 29 1 [28,31,13] (by decide)),(R u115 bk113.2.2.2.2.2 115),(zb 31 1 (by decide))⟩,⟨(R u66 (zu 17 1 [19,25,1] (by decide)) 66),(zl 31 1 [30,27,23,15,63] (by decide)),(R u49 bk41.2.2.2.2.1 49),(zb 59 5 (by decide))⟩⟩,⟨⟨⟨(R u3 Z150 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,22] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z150 3),(R u3 Z150 3)⟩,(zu 23 1 [22,21,55] (by decide)),bk41.1.1.2.2.2,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨(zu 9 1 [11,13,41] (by decide)),(zu 27 0 [25,11,59] (by decide)),(zu 43 1 [47,35,59] (by decide)),(zb 7 3 (by decide))⟩,⟨(m.sepC 15 (by decide)),(zu 30 0 [31,26,62] (by decide)),(R (R (zl 51 0 [50,49,55,59,19] (by decide)) u50 50) u51 51),(zb 38 2 (by decide))⟩,⟨(zl 19 0 [18,17,23,3,51] (by decide)),(m.sepC 35 (by decide)),(zu 58 0 [59,62,42] (by decide)),(zb 62 5 (by decide))⟩⟩,⟨⟨⟨Z261,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,49] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z261,Z261⟩,(zl 23 1 [22,21,19,31,7] (by decide)),(zl 41 1 [43,45,33,57,9] (by decide)),(zu 63 0 [61,59,47] (by decide))⟩,⟨(R u3 (zu 10 0 [2,26,42] (by decide)) 3),(zu 27 1 [25,31,19] (by decide)),(R u102 (zu 45 1 [41,37,13] (by decide)) 102),(zb 17 5 (by decide))⟩,⟨(zu 15 0 [13,31,47] (by decide)),(zu 30 1 [31,26,22] (by decide)),(R (R (R (zl 53 0 [52,49,61,37,21] (by decide)) u38 38) u50 50) u53 53),(zb 47 0 (by decide))⟩,⟨(R (R (R (zl 20 0 [22,16,28,4,52] (by decide)) u5 5) u17 17) u53 53),(R u102 bk101.1.2.1.2 102),(R u115 (zu 58 1 [50,42,26] (by decide)) 115),(R (R (m.outerC [25,41,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u39 Z310 39),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [49,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u39 Z310 39),(R u39 Z310 39)⟩,(zu 25 1 [27,29,57] (by decide)),bk105.2.1.1.2,(zu 63 1 [62,55,47] (by decide))⟩,⟨(zl 11 0 [10,15,3,27,43] (by decide)),(zu 28 1 [29,24,60] (by decide)),(R (R (zl 46 1 [44,42,38,62,14] (by decide)) u103 103) u109 109),(zb 24 5 (by decide))⟩,⟨(zu 15 1 [13,11,7] (by decide)),(zl 31 0 [30,29,27,23,15] (by decide)),(m.sepC 55 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.sepC 22 (by decide)),(R u39 bk37.2.2.1.1 39),(zl 59 1 [58,57,63,51,27] (by decide)),(R (R (m.outerC [42,49,55] (by decide)) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.1.1 3),(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,49] (by decide)) u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u3 bk1.2.2.1.1 3),(R u3 bk1.2.2.1.1 3)⟩,(zu 23 0 [21,19,7] (by decide)),(R u102 (zu 39 1 [37,55,7] (by decide)) 102),(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨(zl 7 1 [6,5,3,23,39] (by decide)),(zu 27 0 [26,25,59] (by decide)),(zu 43 1 [42,47,35] (by decide)),(m.conC 10 (by decide))⟩,⟨(zl 14 0 [15,12,10,6,46] (by decide)),(zu 29 1 [31,21,13] (by decide)),(R u115 bk113.2.1.2.2.1 115),(zb 31 5 (by decide))⟩,⟨(R u3 (zu 18 0 [19,22,2] (by decide)) 3),(R (R (R (R (zl 33 0 [32,37,41,49,1] (by decide)) u2 2) u33 33) u38 38) u50 50),(zu 57 0 [59,61,41] (by decide)),(zb 61 0 (by decide))⟩⟩,⟨⟨⟨Z160,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z160,Z160⟩,(zu 23 1 [22,31,7] (by decide)),bk41.1.2.2.1.1,(m.sepC 63 (by decide))⟩,⟨(R u66 (zu 9 1 [13,1,25] (by decide)) 66),(zu 27 0 [19,11,59] (by decide)),(m.sepC 45 (by decide)),(zb 9 5 (by decide))⟩,⟨(zu 15 0 [14,13,47] (by decide)),(zu 30 0 [28,26,22] (by decide)),(R u115 (zu 51 1 [50,55,35] (by decide)) 115),(zb 39 4 (by decide))⟩,⟨(zu 19 1 [18,17,23] (by decide)),(zl 35 0 [34,33,39,51,3] (by decide)),(R (zl 58 0 [59,56,62,50,26] (by decide)) u51 51),(R (R (m.outerC [11,42,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u102 (R u66 Z286 66) 102),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u102 (R u66 Z286 66) 102),(R u102 (R u66 Z286 66) 102)⟩,(zu 24 1 [25,26,28] (by decide)),bk41.2.1.2.1,(zu 63 0 [61,47,31] (by decide))⟩,⟨(zu 10 1 [11,26,42] (by decide)),(zu 27 1 [25,19,59] (by decide)),(R u39 (zu 46 0 [47,42,38] (by decide)) 39),(zb 19 2 (by decide))⟩,⟨(zu 15 0 [7,31,47] (by decide)),(zu 30 1 [31,22,62] (by decide)),(R u102 (zu 53 1 [61,37,21] (by decide)) 102),(zb 47 4 (by decide))⟩,⟨(m.sepC 21 (by decide)),(R u102 bk101.1.1.2.2.1 102),(zu 59 0 [58,63,51] (by decide)),(R (R (m.outerC [28,41,49] (by decide)) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u39 Z320 39),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u39 Z320 39),(R u39 Z320 39)⟩,(m.sepC 26 (by decide)),(zu 43 0 [42,47,59] (by decide)),(zu 63 1 [61,59,47] (by decide))⟩,⟨(zl 11 1 [10,9,15,27,43] (by decide)),(zu 29 0 [31,25,21] (by decide)),(zl 47 0 [46,45,43,63,15] (by decide)),(zb 25 4 (by decide))⟩,⟨(zu 15 1 [13,7,47] (by decide)),(zl 31 0 [30,27,23,15,63] (by decide)),(zl 55 0 [54,53,63,39,23] (by decide)),(zb 55 3 (by decide))⟩,⟨(zl 22 1 [23,20,18,6,54] (by decide)),(R u39 (zu 39 0 [38,35,47] (by decide)) 39),(zl 59 1 [57,63,51,43,27] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,19] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
