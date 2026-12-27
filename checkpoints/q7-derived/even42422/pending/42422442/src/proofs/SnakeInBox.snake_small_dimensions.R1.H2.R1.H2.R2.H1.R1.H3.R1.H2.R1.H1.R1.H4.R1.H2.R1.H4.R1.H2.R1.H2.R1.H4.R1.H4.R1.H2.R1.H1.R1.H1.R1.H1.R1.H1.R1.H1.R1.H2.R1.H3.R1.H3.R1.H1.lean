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
private def s24500 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 783705507650453520) (lf 1155209) (lf 1155209)) (lf 8781505959783715651726) (lf 7583965257) (lf 2056315)) (node (node (lf 96217938927759) (lf 1144052852273938546) (lf 96217938927759) (lf 96217938927759)) (lf 93696104730989123407855654) (lf 53332287348761) (lf 141304224751809)) (node (lf 7969822186296669536392) (lf 35738221977629) (lf 106390194929471084095471648) (lf 3522869)) (node (lf 123708011454621) (lf 96718788228420168508112928) (lf 111225898279995991730552880) (lf 3482023))) (node (node (node (lf 319503) (lf 1134992876326764572) (lf 319503) (lf 319503)) (lf 62125695672361) (lf 132506252353737) (lf 9335178535360133824700)) (node (lf 7674638256168252850316) (lf 35737953558569) (lf 136904298930391) (lf 3547567)) (node (lf 86441664369572614550765582) (lf 139101174472877) (lf 1958055) (lf 3547567)) (node (lf 3691323431) (lf 14295834821) (lf 68727597867061) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 900815590636716078) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607919) (lf 6241820693) (lf 70927023841401)) (node (lf 14295474325) (lf 94300641405253634983526424) (lf 68725987057749) (lf 3293463)) (node (lf 18144022437905) (lf 34638576148511) (lf 16175145129) (lf 3162451)) (node (lf 101716705222823) (lf 99135754527523827993837576) (lf 13798705064518622036022) (lf 116558702215196))) (node (node (node (lf 10537279629) (lf 1117002666804658248) (lf 10537279629) (lf 10537279629)) (lf 12483723443) (lf 6376054807) (lf 70926621089889)) (node (lf 118209782210711) (lf 136901614280857) (lf 8523620447) (lf 3457321)) (node (lf 87046200935750735069642768) (lf 140200686117023) (lf 138554573168812) (lf 3514795)) (node (lf 59926403964965) (lf 1941725) (lf 66527500640313) (lf 117660227125306)))) (node (node (node (node (lf 1220749) (lf 1008885489019387920) (lf 1220749) (lf 1220749)) (lf 26941189365801) (lf 7583965201) (lf 17047707834)) (node (lf 1187857) (lf 93696104730988573316399126) (lf 53332287332425) (lf 141303956250849)) (node (lf 32437673631771) (lf 68723839311901) (lf 8302034753247350751392) (lf 3473719)) (node (lf 123708011454609) (lf 106115288670369) (lf 9445818464107210014928) (lf 3277175))) (node (node (node (lf 581671) (lf 810740299554258984) (lf 581671) (lf 581671)) (lf 35737416572945) (lf 712789) (lf 115457138711704186634747966)) (node (lf 29139004497941) (lf 66524279136297) (lf 136903762043033) (lf 3457287)) (node (lf 122606352326799) (lf 139100905906333) (lf 1108016365787725990) (lf 3342661)) (node (lf 12282306727) (lf 1630279) (lf 136905641074869) (lf 3506557))) (node (node (node (lf 11342651529) (lf 900818889171599412) (lf 11342651529) (lf 11342651529)) (lf 132503030833321) (lf 102762974726248130400518164) (lf 70927023808625)) (node (lf 1237015) (lf 136901614297269) (lf 15101305045) (lf 3473689)) (node (lf 53328528793617) (lf 69823216672815) (lf 136905372803273) (lf 3424599)) (node (lf 8560118009301034123428) (lf 7969930299079227113608) (lf 140204444672183) (lf 116559507521576))) (node (node (node (lf 11611119757) (lf 1144030862041301076) (lf 11611119757) (lf 11611119757)) (lf 93091568025198314593337364) (lf 14564384967) (lf 141304359002361)) (node (lf 1253401) (lf 136901614182553) (lf 6376054815) (lf 3391789)) (node (lf 123705863954589) (lf 140200551866543) (lf 7584210991) (lf 3260771)) (node (lf 90673421238059478307602444) (lf 663623) (lf 113643491687329514818043960) (lf 117661166649416)))) (node (node (node (node (lf 1613973) (lf 900803496008810520) (lf 1613973) (lf 1613973)) (lf 35737416622121) (lf 62128917192721) (lf 114852675792889672658288700)) (node (lf 82209907429036952849072140) (lf 9076626847213796245654) (lf 48933972287513) (lf 9482770506747171569856)) (node (lf 51129237069845) (lf 68723570745373) (lf 9445746396616225063072) (lf 3391803)) (node (lf 160532187676709) (lf 9445602264933595545776) (lf 9445818464106941382832) (lf 3449251))) (node (node (node (lf 2751602697) (lf 11275223080) (lf 2751602697) (lf 2751602697)) (lf 97318524526761) (lf 1761493) (lf 115457101795695841518534718)) (node (lf 1243039680132513813) (lf 66524816023605) (lf 136903762026697) (lf 3375377)) (node (lf 8191075032088930599054) (lf 35738356244511) (lf 62129453998121) (lf 3490121)) (node (lf 57727649128487) (lf 712775) (lf 136355885252788) (lf 3441023))) (node (node (node (lf 110512261177481) (lf 12214747190) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607913) (lf 16443482325) (lf 70927023743041)) (node (lf 47832447000599) (lf 101717107875993) (lf 15101304989) (lf 3473695)) (node (lf 53328528777241) (lf 106115691405487) (lf 1117024664621220008) (lf 3277145)) (node (lf 8560118009301034107016) (lf 8560262142083443753096) (lf 17114783959) (lf 116559910174766))) (node (node (node (lf 139279) (lf 1144037459111067744) (lf 139279) (lf 139279)) (lf 134702591025331) (lf 16577716439) (lf 141304358969585)) (node (lf 84628054144109948558278664) (lf 67624193450035) (lf 140202833862815) (lf 3457327)) (node (lf 106113677910161) (lf 140200551833759) (lf 16175194287) (lf 3309933)) (node (lf 8707655931444491223180) (lf 778311) (lf 141303956283577) (lf 138552693194836)))) (node (node (node (node (lf 188425) (lf 756690506955948060) (lf 188425) (lf 188425)) (lf 62126769446959) (lf 14027399313) (lf 139105067049149)) (node (lf 97317584773257) (lf 35737953558581) (lf 66526963769369) (lf 3416479)) (node (lf 8117414155484147122316) (lf 106115557138605) (lf 1908935) (lf 3440961)) (node (lf 12148121765) (lf 9445602263833815416992) (lf 1007731) (lf 3187075))) (node (node (node (lf 4899282953) (lf 954857686653632556) (lf 4899282953) (lf 4899282953)) (lf 106114751783081) (lf 5973385285) (lf 9445881521099197104318)) (node (lf 12147957909) (lf 35737953443865) (lf 136904298930329) (lf 3490065)) (node (lf 18144022470681) (lf 35738356146207) (lf 1621357445551554600) (lf 3457359)) (node (lf 89464347826474012186542088) (lf 57730333810761) (lf 69827109511223) (lf 116557896908816))) (node (node (node (lf 147337511141389) (lf 954873079816421448) (lf 147337511141389) (lf 147337511141389)) (lf 8855301943827497320592) (lf 1761367) (lf 70926889590849)) (node (lf 10256777044239291973655) (lf 106115288703129) (lf 139103053717661) (lf 3326247)) (node (lf 35736342700049) (lf 106115691372703) (lf 16980517101) (lf 3408225)) (node (lf 102816082665643) (lf 1712269) (lf 1144050661371592886) (lf 117659824472116))) (node (node (node (lf 3154370575) (lf 17046683762) (lf 3154370575) (lf 3154370575)) (lf 134702591025317) (lf 9076798002144061472918) (lf 141304358904001)) (node (lf 84628054252200188107194376) (lf 138001394393259) (lf 1843297) (lf 3391797)) (node (lf 106113677893785) (lf 96718788228421268288241712) (lf 62129856913489) (lf 3375473)) (node (lf 91277957880799342247591950) (lf 909327) (lf 9445854497302812229816) (lf 136353804124246))))) (node (node (node (node (node (lf 1220745) (lf 810727105414725648) (lf 1220745) (lf 1220745)) (lf 8781505959783715618958) (lf 5436416017) (lf 1702429936633921594)) (node (lf 10604380303) (lf 93696104730989123407855638) (lf 66526426882121) (lf 141304224686305)) (node (lf 7969822190145161576584) (lf 68723839311925) (lf 106390194929471083827036192) (lf 3359031)) (node (lf 106113677861009) (lf 106115691389089) (lf 111225898279994892218925104) (lf 3506545))) (node (node (node (lf 581647) (lf 1144000075715723292) (lf 581647) (lf 581647)) (lf 35737416605713) (lf 132505178546321) (lf 9445872510601273245884)) (node (lf 7674638256168252850312) (lf 35737953558553) (lf 123709622509721) (lf 3358983)) (node (lf 88521357582479) (lf 139101174472861) (lf 2023623) (lf 3178821)) (node (lf 3691372583) (lf 1646789) (lf 66528305913909) (lf 3416479))) (node (node (node (lf 10268844169) (lf 11677876270) (lf 10268844169) (lf 10268844169)) (lf 132503030849681) (lf 7852433477) (lf 70927023841393)) (node (lf 117110136348821) (lf 106115288719541) (lf 53332555767837) (lf 3375385)) (node (lf 35736342749209) (lf 69823216705591) (lf 16712016073) (lf 3277139)) (node (lf 101716705222821) (lf 99135754527527676485877768) (lf 13798732086116386258998) (lf 117658213859356))) (node (node (node (lf 11611119757) (lf 1135017065582575688) (lf 11611119757) (lf 11611119757)) (lf 1482805) (lf 7986667543) (lf 70926621089857)) (node (lf 100066162573463) (lf 106115288604825) (lf 6510338079) (lf 3506473)) (node (lf 88521357631641) (lf 105015911309487) (lf 1957999) (lf 3539297)) (node (lf 59926403915789) (lf 1810573) (lf 113643749955258445950943320) (lf 116561118134336)))) (node (node (node (node (lf 1351821) (lf 9664610320) (lf 1351821) (lf 1351821)) (lf 35737416622125) (lf 62128917192777) (lf 68727732019261)) (node (lf 82208726765350394861289480) (lf 7010591510958326464662) (lf 66526963769429) (lf 141303956250817)) (node (lf 102815008792731) (lf 33538661785629) (lf 9445746397716005191840) (lf 3506487)) (node (lf 8265006124671624741008) (lf 141300197695665) (lf 9445818464107210014896) (lf 3375481))) (node (node (node (lf 9666409167489918418952) (lf 819747498809016360) (lf 9666409167489918418952) (lf 9666409167489918418952)) (lf 62126769446953) (lf 942165) (lf 115457138711704186634616894)) (node (lf 46731190542357) (lf 66524279136281) (lf 123709622493385) (lf 3490055)) (node (lf 122606218076311) (lf 9298023808194401697964) (lf 1908841) (lf 3375433)) (node (lf 12282355879) (lf 5839069255) (lf 139104664330421) (lf 3359103))) (node (node (node (lf 13490135177) (lf 12080529460) (lf 13490135177) (lf 13490135177)) (lf 132504104607917) (lf 14832836821) (lf 70927023808609)) (node (lf 2080579607) (lf 106115288719529) (lf 139103322218709) (lf 3490073)) (node (lf 53330676293663) (lf 69823216672799) (lf 136905372803241) (lf 3473751)) (node (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 16712130775) (lf 117659019165736))) (node (node (node (lf 1171471) (lf 14362230870) (lf 1171471) (lf 1171471)) (lf 93091568007182266614972436) (lf 16577667287) (lf 141304359002353)) (node (lf 31338296188951) (lf 7084382990303170461848) (lf 8523603999) (lf 3457325)) (node (lf 88521357598865) (lf 140200551866527) (lf 8523735087) (lf 3309923)) (node (lf 130303739125925) (lf 778321) (lf 113643749955258445145505848) (lf 123159530176596)))) (node (node (node (node (lf 1613989) (lf 954846691537354776) (lf 1613989) (lf 1613989)) (lf 26941189333009) (lf 12396716473473078722576) (lf 114852675792889672121417788)) (node (lf 82209907429036952849072136) (lf 9076653869361651826838) (lf 66526426865689) (lf 9482770506746634698944)) (node (lf 33537319477269) (lf 106115557187765) (lf 2900082) (lf 3350935)) (node (lf 99517413531813) (lf 9445602264933595545760) (lf 9445818463007429755056) (lf 3473785))) (node (node (node (lf 4899086345) (lf 1080956277196980264) (lf 4899086345) (lf 4899086345)) (lf 106114751783085) (lf 1753300) (lf 9445881521099734106334)) (node (lf 10537345173) (lf 31339638497305) (lf 119311307448473) (lf 3408145)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 66527500509225) (lf 3539273)) (node (lf 89462576903014139050622984) (lf 14430052551) (lf 138554908508340) (lf 3473791))) (node (node (node (lf 900812294652559497) (lf 1144014369366884406) (lf 900812294652559497) (lf 900812294652559497)) (lf 132503030800529) (lf 16443416773) (lf 70927023611969)) (node (lf 3691241495) (lf 136901614297257) (lf 139103322218653) (lf 3490079)) (node (lf 35736342732817) (lf 106115691405471) (lf 1941613) (lf 3293533)) (node (lf 1400875) (lf 1712325) (lf 17114783927) (lf 117659421818926))) (node (node (node (lf 25840603766799) (lf 16107061360) (lf 25840603766799) (lf 25840603766799)) (lf 134702859460787) (lf 14967038103) (lf 141304358969569)) (node (lf 84628054252200188107210772) (lf 94905178115550791936065562) (lf 140202699579551) (lf 3506479)) (node (lf 123705863954577) (lf 140200551768223) (lf 140203907735727) (lf 3162479)) (node (lf 8707709976289488486540) (lf 909383) (lf 141303956054201) (lf 139652204838996)))) (node (node (node (node (lf 319497) (lf 783712104720220188) (lf 319497) (lf 319497)) (lf 62125695688721) (lf 16175079633) (lf 141304224719085)) (node (lf 6493974569610265067656) (lf 31339772813353) (lf 66526426767385) (lf 3449251)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 1908903) (lf 3473729)) (node (lf 98967590600869) (lf 1613893) (lf 942131) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 11543658540) (lf 22541666230281) (lf 22541666230281)) (lf 97318524493969) (lf 5973385237) (lf 9445881518900173848766)) (node (lf 14295441557) (lf 66524816023593) (lf 9150593986187843141784) (lf 3522833)) (node (lf 18144022470673) (lf 69823350956079) (lf 1621361843598065704) (lf 3490127)) (node (lf 89464347826477860678582280) (lf 99135754527527676485877828) (lf 66528440148023) (lf 117657408552976))) (node (node (node (lf 10537279629) (lf 1008916275344965704) (lf 10537279629) (lf 10537279629)) (lf 1378164162030895155) (lf 5973401671) (lf 70926889525345)) (node (lf 100615985504407) (lf 136902151184565) (lf 16980353181) (lf 3375401)) (node (lf 53328528744465) (lf 140200686117047) (lf 139104396091565) (lf 3440993)) (node (lf 12483657899) (lf 1810629) (lf 2039929) (lf 116560447045686))) (node (node (node (lf 253967) (lf 1117024657037213808) (lf 253967) (lf 253967)) (lf 134702591025301) (lf 1777753) (lf 141304358772929)) (node (lf 6789122479188201341064) (lf 138001260109995) (lf 106390194929471084095537232) (lf 3424565)) (node (lf 123705863938201) (lf 96718788228421268288241696) (lf 111225898279995991999184944) (lf 3408241)) (node (lf 91277957943850287122137102) (lf 12322920488879407022094) (lf 9187586568371679461560) (lf 138552827412566))))) (node (node (node (node (node (lf 1351817) (lf 900799097962299408) (lf 1351817) (lf 1351817)) (lf 8781505959233624260750) (lf 7584096337) (lf 140204713140411)) (node (lf 11678122127) (lf 93696104703966975552176150) (lf 48934106505241) (lf 141304224686273)) (node (lf 7969822190145161560200) (lf 35738221912093) (lf 106390194929469984315408416) (lf 3408183)) (node (lf 123705863905425) (lf 106115691323553) (lf 141303419347177) (lf 3539313))) (node (node (node (lf 319511) (lf 10604134430) (lf 319511) (lf 319511)) (lf 62126769446957) (lf 132506252353681) (lf 2089087)) (node (lf 7674638256168252833928) (lf 66524816023607) (lf 136903762043081) (lf 3383707)) (node (lf 122606352326807) (lf 139100905971885) (lf 2023591) (lf 3260741)) (node (lf 1324087980348211239) (lf 14295834821) (lf 139104933028053) (lf 3441021))) (node (node (node (lf 11342585993) (lf 1080959575731863598) (lf 11342585993) (lf 11342585993)) (lf 106114751766697) (lf 5704818709) (lf 70927023841377)) (node (lf 14295670933) (lf 101717107974313) (lf 68725987057693) (lf 3408153)) (node (lf 53328528793625) (lf 69823216705567) (lf 16712016041) (lf 3391829)) (node (lf 101716705222793) (lf 99135754527527676485861384) (lf 17114800375) (lf 116558836432926))) (node (node (node (lf 1286285) (lf 1144024264971534408) (lf 1286285) (lf 1286285)) (lf 29140480991253) (lf 103367511432038939215052822) (lf 70926620958785)) (node (lf 117658348617879) (lf 136902151184553) (lf 69825498701855) (lf 3522857)) (node (lf 88521357631633) (lf 105015911309471) (lf 8523751535) (lf 3162467)) (node (lf 59927477723149) (lf 1941645) (lf 113643749955258445950943288) (lf 117660629778496)))) (node (node (node (node (lf 1613965) (lf 1080943083057446928) (lf 1613965) (lf 1613965)) (lf 26941189365777) (lf 53331750363153) (lf 114852675792889672658419804)) (node (lf 82209907356971112272592904) (lf 9076653869361651925158) (lf 53332287332377) (lf 141303956119745)) (node (lf 12483526811) (lf 68723570810925) (lf 9445746397716005126304) (lf 3522871)) (node (lf 1351717) (lf 141300197695649) (lf 8892402629997261095088) (lf 3408249))) (node (node (node (lf 1122313) (lf 900812292101832744) (lf 1122313) (lf 1122313)) (lf 62125695639569) (lf 942167) (lf 115457138711704186097745982)) (node (lf 46732801155093) (lf 35737953542185) (lf 136904298930389) (lf 3522823)) (node (lf 122606218076303) (lf 1564735) (lf 66528037642313) (lf 3424585)) (node (lf 100067236446375) (lf 598087) (lf 138555110105300) (lf 3383707))) (node (node (node (lf 13490266249) (lf 1080962874266746932) (lf 13490266249) (lf 13490266249)) (lf 132503030833297) (lf 16443449557) (lf 70927023808577)) (node (lf 3691192343) (lf 106115288719513) (lf 123709890928797) (lf 3522841)) (node (lf 18143888220177) (lf 69823216607263) (lf 132506789159081) (lf 3490135)) (node (lf 8560118005452542083208) (lf 8560262138234951729288) (lf 16712130743) (lf 116559775957036))) (node (node (node (lf 2080514063) (lf 15033319520) (lf 2080514063) (lf 2080514063)) (lf 93091568025196665124454420) (lf 14564384919) (lf 141304359002337)) (node (lf 48932092911641) (lf 9150449853405433594024) (lf 140202833862871) (lf 3359023)) (node (lf 106113677910169) (lf 105015642808479) (lf 1648386740367253550) (lf 3342691)) (node (lf 130304812916909) (lf 909393) (lf 113643749955257345633878072) (lf 131955623329876)))) (node (node (node (node (lf 882795696851353736) (lf 10201481240) (lf 882795696851353736) (lf 882795696851353736)) (lf 62125695688745) (lf 15101206729) (lf 114852675792886373586534460)) (node (lf 82209907429036952849055752) (lf 9076653868811560468630) (lf 66526963769417) (lf 9482761497348356702400)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 1958121) (lf 3375425)) (node (lf 11611218085) (lf 9445602264933595480224) (lf 958579) (lf 3506553))) (node (node (node (lf 2751668233) (lf 1144006672785489960) (lf 2751668233) (lf 2751668233)) (lf 97318524526737) (lf 1744981) (lf 9445881521099734106302)) (node (lf 99516339658901) (lf 66524279119913) (lf 136903762026649) (lf 3440913)) (node (lf 8191210140627843072142) (lf 35738356211743) (lf 1621361844068098120) (lf 3359055)) (node (lf 89464347826477860678582308) (lf 14362935495) (lf 2023543) (lf 3506559))) (node (node (node (lf 1155085) (lf 12483182650) (lf 1155085) (lf 1155085)) (lf 132504104607889) (lf 16443416725) (lf 70926889590897)) (node (lf 5838725143) (lf 136901614297241) (lf 16980353237) (lf 3277089)) (node (lf 53328528777233) (lf 140200686117051) (lf 68727060930605) (lf 3318163)) (node (lf 32438747504683) (lf 1810641) (lf 140204310192311) (lf 105565196386356))) (node (node (node (lf 2080514063) (lf 16643981426) (lf 2080514063) (lf 2080514063)) (lf 134702322573461) (lf 16577650887) (lf 141304358969537)) (node (lf 84628054252196339615170568) (lf 103916399648939) (lf 139653010940062) (lf 3522863)) (node (lf 123708011454623) (lf 1581121) (lf 17114718383) (lf 3211631)) (node (lf 8707709976289488437388) (lf 909407) (lf 9445854497302812360920) (lf 123159664394326)))) (node (node (node (node (lf 581641) (lf 900805695032066076) (lf 581641) (lf 581641)) (lf 35737416605737) (lf 15101206673) (lf 9445872513900345000124)) (node (lf 7674566190327676371080) (lf 31339772813337) (lf 103972048137830297584173080) (lf 3482023)) (node (lf 1302559) (lf 139101174472885) (lf 2023663) (lf 3506497)) (node (lf 1368103) (lf 21743861829) (lf 2007157) (lf 3277179))) (node (node (node (lf 40133852274697) (lf 1080958476220235820) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849705) (lf 6241820741) (lf 9408965512754617893054)) (node (lf 117110136316053) (lf 66524816023577) (lf 9150593986187708924056) (lf 3178773)) (node (lf 35736342749213) (lf 69823350956063) (lf 16712081641) (lf 3539279)) (node (lf 89464347826477860678565896) (lf 99135164195684672269221896) (lf 69826975031351) (lf 116558433779736))) (node (node (node (lf 11611021453) (lf 13422706760) (lf 11611021453) (lf 11611021453)) (lf 1378164162030911539) (lf 7986683991) (lf 70926889525313)) (node (lf 118208171548823) (lf 101716973658265) (lf 1826911) (lf 3408169)) (node (lf 53330676293657) (lf 106115691307167) (lf 16175177901) (lf 3473761)) (node (lf 12483674283) (lf 1941701) (lf 66528440393833) (lf 117659958689846))) (node (node (node (lf 385039) (lf 1135039055815131248) (lf 385039) (lf 385039)) (lf 9002857885867424645268) (lf 53332287348809) (lf 141304224751857)) (node (lf 7969714099905612644488) (lf 1548349) (lf 106389051217826615441096736) (lf 3473717)) (node (lf 106113677893777) (lf 96718788228421268288176160) (lf 111225344864161882050265136) (lf 3441009)) (node (lf 8781505959783715651750) (lf 1712209) (lf 9445854497302006923448) (lf 139652339056726))))) (node (node (node (node (node (lf 1613961) (lf 954842293490843664) (lf 1613961) (lf 1613961)) (lf 1450033) (lf 6510223377) (lf 16913490106)) (node (lf 11678236815) (lf 93696104730989123407757334) (lf 66526426882073) (lf 141304224555201)) (node (lf 1269787) (lf 68723839311917) (lf 9445746397716005191888) (lf 3424567)) (node (lf 123708011454617) (lf 141300197728441) (lf 141303419347121) (lf 3211639))) (node (node (node (lf 581655) (lf 774711502535229480) (lf 581655) (lf 581655)) (lf 62125695672337) (lf 1080987069898621072) (lf 115457138711704186634747998)) (node (lf 1220629) (lf 31339772715033) (lf 119311441666201) (lf 3424519)) (node (lf 105014166282383) (lf 139100905971869) (lf 1630375) (lf 3293509)) (node (lf 11745435815) (lf 1745093) (lf 139104933028021) (lf 3473789))) (node (node (node (lf 13490069641) (lf 1144009971320373294) (lf 13490069641) (lf 13490069641)) (lf 97318390276241) (lf 7852433429) (lf 70927023841345)) (node (lf 954862087519273109) (lf 101717107974297) (lf 1567320846287667228) (lf 3424537)) (node (lf 35736342749201) (lf 34638307647519) (lf 15638012073) (lf 3359063)) (node (lf 6789194545579406164104) (lf 8560262142083443769540) (lf 140204444672215) (lf 117658348077086))) (node (node (node (lf 1417357) (lf 1080980466452791380) (lf 1417357) (lf 1417357)) (lf 93091568025198314593337380) (lf 14967054551) (lf 70926084087873)) (node (lf 117659959279767) (lf 136902151184537) (lf 8523604055) (lf 3326251)) (node (lf 106113677910173) (lf 140200551866551) (lf 69826572574767) (lf 3195235)) (node (lf 90673421238059478307651620) (lf 1062970472298741900) (lf 113643749955258445950812216) (lf 116561655005256)))) (node (node (node (node (lf 1351829) (lf 1134986279256997904) (lf 1351829) (lf 1351829)) (lf 62125695688749) (lf 62127843385361) (lf 114852675792889672658419772)) (node (lf 82209907429028706310520840) (lf 9076653869361651925142) (lf 66526426865737) (lf 141303419248833)) (node (lf 12483543195) (lf 68723570810909) (lf 9445746397715736690848) (lf 3326265)) (node (lf 29140078370853) (lf 141300197630113) (lf 9445818464107209818288) (lf 3424633))) (node (node (node (lf 1677860873) (lf 954855487630377000) (lf 1677860873) (lf 1677860873)) (lf 62126769446929) (lf 185825116209236) (lf 115457138711701987074490430)) (node (lf 1243039678521868309) (lf 35737953542169) (lf 123709622493337) (lf 3326221)) (node (lf 122606218043535) (lf 35738356244535) (lf 66528037642281) (lf 3457353)) (node (lf 1384489) (lf 5839069255) (lf 138555110105268) (lf 3408255))) (node (node (node (lf 92919001391241) (lf 900819988683227190) (lf 92919001391241) (lf 92919001391241)) (lf 106114751733905) (lf 14564368533) (lf 70927023743073)) (node (lf 5838675991) (lf 136902151184567) (lf 16980386013) (lf 3359007)) (node (lf 35736342732825) (lf 106115691405495) (lf 136904835670185) (lf 3539287)) (node (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 136905775308983) (lf 117659287601196))) (node (node (node (lf 3154255887) (lf 1080987063522558048) (lf 3154255887) (lf 3154255887)) (lf 93091568025198314593222676) (lf 14967038151) (lf 141304359002305)) (node (lf 84626873552489231146975240) (lf 34638576115755) (lf 123710025162911) (lf 3408175)) (node (lf 123705863954585) (lf 140200551833775) (lf 17114734831) (lf 3178857)) (node (lf 8707709976289488486564) (lf 663567) (lf 141303956299961) (lf 136353669906516)))) (node (node (node (node (lf 122889) (lf 1080947481103958040) (lf 122889) (lf 122889)) (lf 35737416622097) (lf 16174948553) (lf 139105067245805)) (node (lf 97317584773263) (lf 1515577) (lf 53332287234073) (lf 3350935)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 2023657) (lf 3408193)) (node (lf 12148088997) (lf 9445602264933327044768) (lf 974963) (lf 3539321))) (node (node (node (lf 4899151881) (lf 783720900813242412) (lf 4899151881) (lf 4899151881)) (lf 132503030849709) (lf 6241853525) (lf 9445881521099733975230)) (node (lf 117108525703317) (lf 66524279119897) (lf 136904298930377) (lf 3457297)) (node (lf 1318945) (lf 69823350956087) (lf 1621361844068098088) (lf 3440975)) (node (lf 89464347790445215167578120) (lf 1646665) (lf 69827109511255) (lf 3539327))) (node (node (node (lf 24740957921293) (lf 12885835840) (lf 24740957921293) (lf 24740957921293)) (lf 7084346957107568115856) (lf 9003002018649834291348) (lf 70926889590881)) (node (lf 5838921751) (lf 106115288703145) (lf 14832803997) (lf 3326245)) (node (lf 53330676293661) (lf 106115691372719) (lf 200119438647340) (lf 3375457)) (node (lf 163831125229611) (lf 1941713) (lf 16577650871) (lf 116560312827956))) (node (node (node (lf 3154255887) (lf 16912449650) (lf 3154255887) (lf 3154255887)) (lf 134702859493557) (lf 14430036119) (lf 141304358904033)) (node (lf 84628054252200188107210760) (lf 138001394393267) (lf 139652943757470) (lf 3326259)) (node (lf 88521223381137) (lf 96716463925156082222497824) (lf 1974385) (lf 3285391)) (node (lf 1433647) (lf 778255) (lf 9445854497302812360888) (lf 131955757547606)))) (node (node (node (node (lf 188431) (lf 10469916700) (lf 188431) (lf 188431)) (lf 26941055115281) (lf 16174948497) (lf 9445872513899808129212)) (node (lf 7674638247921714299016) (lf 66524279136309) (lf 123709622509769) (lf 3514795)) (node (lf 86441664234464075638292494) (lf 106115557073053) (lf 1958087) (lf 3522881)) (node (lf 3154452519) (lf 21743960133) (lf 68727597867093) (lf 3375485))) (node (node (node (lf 40134926016521) (lf 1144008871808745516) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783057) (lf 7852499029) (lf 2105473)) (node (lf 12147990677) (lf 66524279021593) (lf 1810525) (lf 3326229)) (node (lf 53328528793629) (lf 34638576148527) (lf 16175145161) (lf 3293521)) (node (lf 97318121824421) (lf 99135754491495030974873608) (lf 13798732086666477846582) (lf 117657945423896))) (node (node (node (lf 1187981) (lf 1080973869383024712) (lf 1187981) (lf 1187981)) (lf 102816619602099) (lf 7986733143) (lf 70926889394241)) (node (lf 118209782161559) (lf 136901614280873) (lf 6510338135) (lf 3424553)) (node (lf 53330676293649) (lf 140200686117039) (lf 16980484269) (lf 3490145)) (node (lf 1417261) (lf 1613965) (lf 70926621139049) (lf 116560715481146))) (node (node (node (lf 3154370575) (lf 1144046255204089968) (lf 3154370575) (lf 3154370575)) (lf 1499191) (lf 66526963769431) (lf 141304224751841)) (node (lf 7969822190145161576596) (lf 35738221977645) (lf 106390194929471084095537184) (lf 3506485)) (node (lf 123705863938193) (lf 96718788228421268019740704) (lf 111225898279995991998988336) (lf 3457393)) (node (lf 8781442908838841073806) (lf 6510223433) (lf 9445854496202495295672) (lf 756683909886181392))))))
set_option maxRecDepth 524288 in
private def p24500 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21d251bc43508650d9e2b7863b0c660d9c303474788ca1d1c27f474d8e9a11924e5c3491395260e23285030e8f260c3a34a358296261428149cb88ca18bc4e587489113222407b4a3391aa0a02518c7910eb61412517c1bb11860f0a399c73307f5245e48b83c293830ab418089c0945b0c1c1be4a2b81b603ea514c21d060e0e02513c58312ae0de2512c23b144924f60ab8301127a140a512c081013524f649e87629447011404f48b5916a03da510c9df037509be18080a904dd287e4928380943b22743154a1b8c2a28664e987588d8f01bc049469b8d361b1c07b4a1782a2131427f4a1580e200cc1fd83c30e671cd43d6872a8da704dc08241e982aa0c2c02b86d303d11a86350873294270254452c8a50d8d284638186c2930b26140904a0f8eb21412506c19703a1282e0aa805711d1256e19983768d9f256c09046a580b602921d7c3af07811a7e36186cb0d4a1a7c36787950242117c2f3426f84de28140794a09847e02040514a0784de281647986c492e7010c4b94a0391b20f0a397c7810e5d1d3e23286a10e9d280635086cc8f1f1a6c3c785e293ff01c404949fd82b203da464c5b709ce23242f349fb8a9a01341e849f98ec21b2a4ddc41b137527de28783d50a1527d632885650b01028e0508001014527ce2f188d991b21cba4f8c6890be9271e1e0802b138e1caa4f7c58112ce024a4f6c4f10ff927ae0c681ca916b22d436347a1830e243238bc7170f4127a644d878a93cf1be40de49e5831e0bfc13749e3877e245e48b85808df31be43d186dc93c31a740fd49df8f021b8248ec3370ff91eae48e87aa93bb1a3c28849db91361ac24ecc3351399275e19a82a506fd1ae635c81bd0d3e1b8a4eac6b313a71e8c3d049c5938a06ca351c6a3005527462c189550a01273e09088ef91de024a4e6c8f9050d1c1e38389cb8f221ec24e4c9c50375271e3d686a2938b1b8c355c02b0d3e1aaa4e1c02b11da024a4e0c3810dbe06ea4dfc19503a126f620a89bb89a214424dcc89b0e2926de38186da936b03ec227810293671e4c3bf858093630d3c13049af84aa107c05249ad8f2e17b24d5c3d3079926a62e98528934f13441f349a584a6073a4d1c69b0d8d246e4bd891a93432304281498b80be060c4c5499f8aba0f9a4cec2e90201266e2b185289333003c0e8499789a224524cac5a508ad264e25f89918aa60f9a4c7c0df0201233646685ec838f146c0e3498d86ae0a4a4c5c09d014a08fc0434989920a0dfa4c3c5210395261636789838f5a1d5a4c0c47f0a0523563c587038f5a1c0a36cc34f04be0a3234bc6970db11d1621e85048da7235404846998d3e1b4a224c6990e8a11224bfc0a307b2026a3cbc6a10f2d25f6251890892f712a44bcc4b5086525de1748102917b156445e497584a6164a4b9c05f030a107405248fb91f60dea4b8c5ed128614124b7c0b3002925b6191811a92d7017c20e818912d3093c05249678d721d843c1493d927a0dea4b2c7910e0d258e34f86b892c31e142c0495f8c7e0dfa4aec9230ef9256e48186c292b319942f649578efe1c6a4aac75d0eff1e043bf46f185a606a42a281cc8d3b1a7437846ed8f5a1bb24a9c35b052525460c182cd01f51ede35087b69297060c4a5494f8306241a4a6c66506720dfa4a5c2cd0205252632a859f0bd925162058661128a140a4a3c4e50a0525162f5894392461d6a4a0c7a10f461e320eec31503b924fe24f84ab086508060ec8200927b1a8438f493b894e12cc219493985b2041249bc1ad0a5124d62c187858d421e12499c31904f924c61e4892f8a320f42496c48b0cc2168c2f6492b866a199c1bf4929894612bc2194927888e17b2492c71d0ebf1d843af49238f221e3a47cc37f11f21c0a490c2d9123f041423680fa923702f448d491d8f5a1de248dc2e1020924661e28583122f1cb43c8877c922b05fc20e8510922713c4285491184a2073a487c35905252436171810292170d4411981d903f9242633d84ed0a15241e25482e70205241635b87810e35240e3d686ce920312b4250843291ff1294258843291fb00ac04588ed91da1a8a47dc6cf11f31eb438a48f78282047a087c11702360c5c08748f58b8a150c2fe48f38f461be2478c09307f61ac43d6873491df1b3c476c7ad0d6123ae20e84c9095a1442474c08d114e0f0a473c1810235239626484ab08ad238e26f840711c3140c458809291bf12cc02583d091bb065c022801491b71b8446cc7810f25235e115857a864b157c19248d58d661ba63d186e891a71d1c23248d18352073a467c2a50b7617aa466c8b50f1d232e2f588c988ca1e2c3d68746918f06a40e648c5834e072a461c6e30e631d8439848c18d421d8a45fc1bd1143228404948bd8ade19ac2c448bb8f021ada45cc5410ae208f42c647178f461c5a45bc31d0d0a188a36fc6df116b1e4438c48b381261414458c6b70f021d72457c4ff07d61412456c719070122ae3418510836b06d400d81bc9153024c1df88a78e5a22963c886b4914714fc1e348a18d6a227e3c886de913b1d5c44dc7ad0f551bae34e86ea9133072c290858c912f1b1c3c8875a912b05ac0434893878a22463ad888f8f221cb2446c5930a2a163a192c06703320c940fa488b8abe07d2444c72f0f021b22443c2250af7160c1f6857a910b0864441c5690b01) (q (ReplayFast.packedGroup 6 0x2cfe26489dc967b02dc18f4b3b82ce135c18f4b39819e03da59bc21f037924ce16b819312652cd633085029667018426b83e69663157c3114b2f8a7a15bc5284b2d8b4a188a4d2c54113492cae2d58456963314f458c49dd88362772594c50702ea13da3d5c7ab0b011ae635c80949563135c05b8456863f0c7c5584893892a19844494b278b9a17ea592c0b702091eae3d5862696471d7c17f871d07012c8618d811a963f1a2c12882e514a2147458ec5fd089a17da58dc6b5011d2c6634485fe954f09545534b178baa0dbc31d4b1589da19dc2874b138836133c341876a8dbf1b7c1bc4b11888a0f02587c9a312462c022c9c2510b252c3603686a296171a3c20d84d103021daa49ac93503792c2617481cc92ef12a44bb4935926a1b92309c3070c2501ce03982130125228e260859f11451d8e3b185028dc30ae411586e0960f00640794b0585d217ea581caeb02012c0649380f892e3122c21e844312e12bfe332848b0882111c282894312b12bf62fb846b0bfd2bee1d9849f0ee51d962a187648c1b1ea43064af992ba179257bc55d0496223246dc5ed11b606f2224c4490d892ae64948ab895eb011c5554af389262a8a578c56f0a51267e480899e951714f45454893912613ea577c4170a7e22f2555c8ff0a861eb2551c0ab01f1283e20c809c8a6f1dbc29b499f85ca1a342fe406980d2267a48ac41d122926ae343841b04a215642c94921878a23644ac48a38892283a448c17912411eb64d58aaa8f370b7448f47998cb217b23b3c5450ecd1e4617084a90bf11e0621086890a9216223bbc14101251dce21088a28edb198c2f6476b954614423b4c53f08460f2a30ac3070c291d9e1748a408ecb23fc1e3476191220ef223ac46b08ea0f323aac4a301be040a389c35b09da175431d470f8e261c3a36bc7130dad1afe38986be8d5f1c4c35746f78e261bda373c7130dcd1cfe3aa873e8e4f1d5439346c18eaa1b023a9c7550ea51d263bb87488e4b1ddc39247438f361d0a3a0c7990e811cee3cc873a8e6b1e643b947218e421cd23a6c7610e990fee3b083fa8e731e0439c473d8f221cf2353c7910d4d1ab63d686ac8d471eb435145138eda144a3a5c76b0a251d263b485128e871d9c28947418eca144a232c74b08c91cf63a48464885f1d0c217473b8e8210ba1fdc73b07f51ce639c83fa8e6f1cdc1fd47358e7a0fea356c73507f500ae356802a8d4f1a9c01546e1806a1b82459c40d11650d9e2e98366928b14b44a24a7d8b8e29f2524c541149125360a5894c9257052c495491582fe24524f2c2ad13c92a4e20d8a9294b705dc52d4a8981be2a22522c2d31489294e2a08a52941305c450446d985861b624b5c04512d5180e2cc86028b7f165c2df45c18b2e17022e1c5970b8523961d088e491bf0e9446f4aed894e040a575c46d08ee0f32574c0f9114b229404949419282183a573c9410bcd2b9629281ce93330b8c4cc891e8e5b1cb41e24ae380d207d2518c4bf07cd26c614989b105211cb6518872c838f071c0e84ae18bfa2b7e34085b295bb00a40dd4adb83420a6c0dd4ad983420aa40dd4ad788662b4c20e84a31316037454a838b02052b5602f89ae95a7107402f80a495a302fc08d4acf8d161642566c0270785283616b8a0c959708e4564c1a7039d2b1e1f085069427284c07b4ac580ae022a561c68f08361432461c1bd11860f12354c7810d5200aa47dc8fb02412b060d58528957f004c0e64abd8cfa16ca463c2c5118d2aee4828380957313bc5474ab7810204d255ac0df05a2040a559c49f082a2aaa558c06902352abe34489ba955b0b1c05c8100940300940dd47638ec6280407c4a3f85a628fa365c067032a005235bc71b0e3a1e043b086b70d96024c00f89fc8c5b0cec3164aab87460f42554c32309b6046a553c42501412a962ae81dc8f47032c07b47118f461c4248ac4d1122a2a8e233850c954306ec01483c2953f05ec4dd4a8581ba05b45424a7f81ba29fa54ec06d012507760f881dd03e923b6476802a95370db41494a99804206ea370c75d0ec61e0439086e10d9a06ec01280f6952f024c00f80f68b2715042c94a9589de05d42874a93899e15641f34a9189a205a428648ef91de047a541c16915052a3e26881690a112a3627781690a152a2e345859295131754537462d86fe26e43164a8785ce29de345853d0bf9242625181870cf613b453b8908950b13cc54249bd830226f2542c36102692a0e24f841509a213bc2844a8182e604d253fc90109de11e253ec4ed120211e253dc54104a2072253cc4ef026929de1ea850e89eb13d423c4a75920217f2539c4a50bf929be2518a6e94e30b4c1494a6f89da11e237dc7910df529b625c850a94d7086c2b3858094d30b9c5204a6785aa292a532c6890a7a164a469c7ad11a5225604f88950149298e21984a714c30e8c1e34a5f8b4e0c7413e4945892a251252ec4f306e604d252dc043016603f252cc5950b2e178a22dc3c508b60efa52bc6730c7529561e2801d07750f4e1ec83d3002925d620f897494a708f42b88a518b160f5c2c84a4f839e293600281c8949717342fe4a4984a6073c2908590948f094c2c84a458b9a06a41484a43894e012c08048b3842e01bc0af8033116529062e58a3a947f173c2fe4a15875a285251ec5cf147712a42fe4a398856) (ReplayFast.packedGroup 6 0x31b63e284f30fe531ae09b850c98d30acc07c45cf8b9e0b3c4d84a3d8a7a28f24f4c5eb13d2189a1b1c36304c125964b2873698cf14f43458a6897db19e45f6476389321d8a632c26711e61aca631c3e507c2045a59ac47f1669318611b858c9303057c26f898098bf094c2c64c5d82e2021c04f4c5b81e2268c39b4c598f261cbc1e04c578a8612dc1e34c558a8a0ba40e84b91830a2e42629c65302960dfa217c749085d2dae29985e8927b0cd449e43c596d60f124a1c9430a050dee181865f06f53146104818f03652f16017815b09022ce21a9c3531789313e1d884df11a53136181865d0701305e60b871a9897137c2038982939b0ccc10b89cc98931aac3854c4782be11fc33288e2988b1e4c4ef801c9887084c01f81ba988312e42874c3f80f230f60d186a2987716ec15488ca987323642f448ef8ce217f23b8c075045a00fc4774557873e155c3938770986f16dc32688ca986b1a8c3614c338d921b0c39788d307d60f0a3bbc06d0eed17562ea8371052530c633085ec985f05f455448fb860e23ea616c2bd029e03da615c48716712b760178481080e229459c401d803a2b72614c62f184f0fec3da4c258f061602611c24f12fd30862a38c1f80a20f2a60ec5e508ba17b260dc56f0a8214a260cc2ab0509305e45d8092982b0d4c09a4af995f2160a609c6a908c90246113809095e317445784c118ae21bd203bc407042601dc01d4c0f84560a844954c0d842a220a510ca210e111ede0cf821503751bd629e85cb0a5118c637a87b70c61302e201803f0785302601e849b07852a061b68a80952f27e44b18a9697ff0dc45dd4b6d881e00cc1e141dd832a09140ee4b2988561f2258cc68f0a7a240458c8b290bfa0b6c5ff84310b66133c5aa838916d92ffe480868f0866132459f8507071205d459784f696532404347851d0b8a172c2c4843307c22ca459f4b19920214f434785f5163214745ff85cb07122cfc2194c078aca19242c041338c7a04cc0858606946b194c19e8a34980b19c42b98a50946316042c183f50aa628c427d4af587662bd2601c93b00960f32600c51714a12ffe28b85908edb0af43b64a1b942e0c442628a1a97fb171c31d4bfb8d4e1cda5aec01100060f22223c661088e11042f6894316b927460ab866713a128ee2a586710b8e0ba451d443b81ee10ec07748fd819600bc47e4bf98d1223aa5fbc18716252fd622280f897e702d40b180fe97630c6c5d84bf1888617b25d4c16317512efe0af8bbe97df0c641258398822b059c08a4bed8ade0d525f5c0db121d25b634684cd899a060428844d989b225b24a9c2cd12a52fa605d8be7895e115a5f2c2e714d22b7e56f85fa832709140c981c697c702e448f4be187662aaa5efc197118d2f760cb8049118d2f6e0248a0c97b318bc3db86f497af0b8c5eac18716f10d56319863b06aa181a5e9c2e516392f460ca824505c601240e34bcf92ca1ad2526c2cb149a23425afc23916bd29ee488800514f52f3633c8b4a979715142e5899e9423284407b4bc985962dfa5e3c3550725024602b8090978b059c5d44bc382de2de25e0c5ab04f92e6e06f8b9a970b2e141c04bbf8cca0dfa595c4cf017212bc1d38b2a977b12542814a71835229c24abc95707012eee33b863a977319342f34bb7834e14a2473c4d100ca239a5dac5a3056225625d9cbb30205241e4838bb3800603fa5d8c1670235238603a84e311c12ebe19b82808077056c01d8092943328643084bad924a0e025d5c4ef0946142253cc36d14f12e863298608940b13045d04623940a09aa310c4c10a091826270850286a31a1c2698350869f0d3c1ad86088c3f188c310866f0c110d4619181810c3e0e541a8835f0c112ea60858132974f054c5b94095807e0252265c4cb08ad2e9626684569747131428046f98df2099a5d0c4e10c8a13ea4d3c41b134d2e7e270864b0a0526de4db8284973b10fc4ac42c386ae0b0c5cdc5d705252e660b58a24972f05c45124b938b52115a0edc31903b507fe5c981fe972b0db41014b9384060d440ed4b91894603f2567c255159d2e3e1b0863a80ff01fc2748120924b2494281497781ba25da47ac8ff11e92e3632f82b902ba28a227fc4e5028a13fa5c5c15d0a092e26060801492c3258437249a1934203ca5c3c0430149281650280f8913306542ae8898970b1c645c1c6fb04cd263e254898e94570b445154b8191be12cc1d285190791252e06f84a9129526a60d589a896ff06ac4c649478c9e251a5bec25516a926864d086cc8afb10042b4857c96f715745b84b79895e02ec0824b77899e2db2553c189154d2dd6347888c96e70c241c04b71874e13241f348c5847623125b7c09f16c2021a5b6c9010cfe1442193c32715a12dae1f483c080c706540318014862f132420a84ab0a21045618b810b00ca04525b4c5d30c752d9e1278197038d234616588d096cb037c5564b638a4e14640e54b6182e62b4a5afcacb034e29325aec48b0cc21412590c4d716412d6e39783c296b317fc28b85f896af062434688ea96ab1564342888c96a70d7c2ba8202922719ec4894a9980621e0c3be8963113e2a640474b5193a6183a4aac9550a052d3e06d80fe969b16842f14b4b84a215045284b498a8a17142fe4b478ebe14025a2c5ff0bfa114c29183c69687250c2f34b41830e))) (q (ReplayFast.packedGroup 6 0x2f8a691c0b905c2247a3cdc0b90f352d9615282b119122d946454a9d828e2a72690c2ad0542322c64480b9131d002607e8009013931a60568c68961b00bc0658b0c9a3f02a407748f780da032c47b4d1d8932179a3d1c1450f45346e54b86e2970b0bfc5c24d19808e106404f49e78152063c4f34d0d818205f468649b7936e2b6a4abc9570b05345e15d85e49a2b313c3954b4d8cae2d32517c039145d2e960608ba49a2705645094d118e362e9a687c40b0cb6088448b4d0d80b61362685c19d039534261b9863a8b9319a42e485f68117022c1c04d0780e208bc0494d05891a057435a86bb1346230407c84411715340e61a843a8ec3199c3b04ce599ca245a57fcaff13591b1e20486c6921f03844874d01894610541d183b300960f2267fc1ab1735337e3448cde99fb107424f83b3192133ee0bd8aae99f3278c21c8916934f01944d34ab38a8e2aca62bc54b04a6072225bc543096e105434485fd0a3a148c3c083dd18ad32b62d28cac98db06146364caf899232d4657858712e52d162a18b44837b0ab40de4921887e24824e7c179139d28b61118a2c99ef003c4c7490782da03744834cf5887a22ba4e7c0b300ca2aa203ac075067a273a679c4d70636332a477c5c511dd33c60c1804302092ef62718bbc894b12942a785fc94e7150c5394cdd918233741de439982fa0e62677c1a914f52b862e584310a8612945708cee961f1a2c290ca7b0a422d2a4d6c49901f22c3c366843f135933be2a184a50bf5338618d80bf04f901060208ce099db15bc5a54ceb849e2342674c68b0a7a17da45bc5ab116d2f060628bc096fb107c5be4ce7849e01140e34a7b8a8229ea5e0c31d178133961fa8502991b0fdc2814549809a3232258c3a1082e12c42a483c69927150c20c8c9299c70bfc1578380992712c46494ce187fe0f0a619c75f12c630cc2804cdf8a7a172c53a46c784361b1a4b0c9610375274627189d099bb0fc42814cdb912e22ba66cc67316911d8624284df02ba0ffc3b08502995f10946574cd38306010c56a4687899e1a1c20e8cd29507060454148e78636239a66bc085026933562ba852899a706243b54cd1808e10646464b37831e2cda667ca030bd12e260328b88999b01840bb811a9997019408d4a5b81ba296a664c2471939331e033824d194532fe1d183b3197d331625283b3082e2982661c41d0aba09345324b9d891619944608797173a22ba4cac4d5132926062038980998323641dd4aab87660134555495d92ba15ea65fc41518ad32f620c8c209977132420e8cae997317c465348b5867622d260fc4a309a205ec059850908e603f257dc3a315f52ace0268ab2919b128c2128185162922d6466837885f722d41c042ef85f6181a0ebc2ef03ad15362a68c1e953f24a454f4cb7874212cc22b4cb5883e017c1f34cb38976115a658c541117932be0c289290a2117fe17085fe995b19fc2ff49b993720df2655c5af08ad2a0e2688a83021d32a62398bb292f7010c4bd4ca79202132422b497b85ce25ec05d8183020924e605c893895af010c56b498b8086262a552c05f172d237606283a700be2372503c24b1549222e50380f886430c844454ca583fa181c17c83949947107c5c34ca18c7e2e9a4b7c06512dd22ae26788aa9133092444c4c9f84a6327602280a4993708ec0434c998cc614b42f54c978cb22e9a64ac901172703145c94bbb8ae62eea560c57515812dee20d8b7a920b02ec0248014811724140454c93808e0f42648c3a3008e0f22647c6050d2932361d983ca98ff0ecc6014c6d80862de2619c3f70125256e105895a926312ac49841d185c609440e84095843e0252507c05f008e283a518c405146121663f3885890cf1fb44334807991a201a27fc14509fd1dc620787709603124c5804b2f8d122cba490c49512411ade01786b696070124581476382b61d8a51ec2d514790eae1d58c3295bb056c56e44478916111a54bc02f152d23f60a088fc97cb172c5f248e1880e238244cc54111312dbe20e8b6e9147195c451426f829e09ba629c47118fd204e63a8812930319944c04a3589ca28d2483c4a9120d2d162588b44933301244cc4a1588062852034c41d00d130fe2188c6c985f0cf46294c0181a630fa3bbc02f0eed2ffe28e8c00950302045404beb89e22ffa161c1ab05852d9e16b8b66967b05e459e4b7b80ce2dea4bec18712f9175607085d497af01846174bab859a2faa0c9c2d703252e660b78baa970301245eb4b41809e2e624c7c2d5131d244e0ba8912895f12bc5a0489180962e02389c67b0e2502d605a88908fcf10ac3f34c8d88561ee2645c42b0fad1fb621587ec8f9b10ac3e64c8988561f6a12dc59b04b509762cd825c990f06ac2ba8204990b010c00a406982fe13441268069000e2b4a641c48f0bda236452a48df882e237a640c5d306e2036c1498295058e0982051c41f01452c6620d8b1898ff10c423385fd0bea0b6c2d94a878b7a0d24143497998ce25e454349858b9a2b02224c44901f113fe27284ff0196261234dc69b0eb529360d48a4c98fb12641558c7698f70124174891e961f1414587875a98f319c45a44c778c9616e42f34c7588561ef2581c1d10026003c5814c73834e08c40e54119821604623b1c4110ec531c60af850098df0ccc14049e793ce09aa3b1c6610ec5) (q (ReplayFast.packedGroup 6 0x57442b4dbf9016056c40a4dbd902a054440f4dbb846e30126dcc5710482294251cc5a3147136de2e28bec957b172c21884a914822af42fd4db590ae2c6443648c38a66230a4a1c66507fe250c4ac4db38a7e105c5314d4b88361a3c6a58b7495cf2b9c30749418cca168418189411a6d36be2ac85a51b5d36c63448cba9b5f19f46d6c5f50a3a16226d5c83b108636a62ae8b28963f150458f4b7588362dd2068c48701a216ec4694da7885a137426f84e910da209426481751585369610688f09aff16943408da09aeb052c59a49438296250a66dc4c319e6054466d4d598c52189c1a584dd0f8e05d42854c1d8a5a125433089b314b125764ae8c1c86c70d8c148420386ae080a03ac4eb00e933761ff8cdc9a4310c46904b6588622d92619c40718651ade0ac86b68f57193c3d5408b8446022a551c0ab1545341e2048d068083125c0204b03894e2c0a5f2c4a917c923860a488e09147122c451426f855e09ba6a1c64f1afd29e60708a789a6b12546ba4d31854e3562496c52f125933ee0178d4299cb0af46724bb589162ed2679c48d1a61030e0618cf2995f0e9c6574cc58a7a331255bc35d156d1d560c387549993109469a479b80921e6a5c4c3a7171132b602e8cc891df14f44774c938742324a648c4ad1959321e25c8cfa977f1064648454d884615325b3c36f190d22ae20d88aa969f01145b347cb885a1f2a41cc7cd10710f761ee83d70ec90f7e1ec83df0ec911262468448967b135c59e47bb885a1eea584c5451611273616a8b4e924b19940af847f042e27341998bbf08c224926d1c689095a17d229bc7410a6d34de2d08d36964b05e45924da185ce12d45ac49b5830626d21e7c54f079d02de05b8177020906f611581bc9b3f0cf431546b984520aec35c4d9d8302043a593c2c9164d366e2d484ad05b61a345ac491d8b9a171448e87dc8b8f169c2e3494389c6250a449c40b11250da625085cb0ce613b42ba8a570c66141c1b484cf0c0d36662978a389b2f175c4874d9591622e826c9c1550121364633e8afc9747196c5d14d8f8e821dbc29a4bef8d162fba630c6b50d76248c46085e7173e195c3f98aef0fe12ca62b88c60905f2ca44174ab98862054c0a387c115721f126c6c42707cd11260a884c308910e6618d839897cf1ea43084b218c8a1822030c06102fa030c59040bd817a2f9a0edc31303b5360e2aa8d8287e315a41f8495582e613bc28743f1880a245c2c083f112a928661848a190a011eae202856509c21eaa646c405045a32326a6c33b0c513096333815f13dd03ae01a8071081208b46a680eb184927be20489ee9b170afc22349ef80e200c411689ee988306146204d898296138c21bc501086e140a646c03b02b632322e3c5c70cd217da6c3c22d19f12e760af8b9c99bb1ad435d888f19b9361627586ac9ae7130c6b9472d857614cc332872c93d319044f44d83860e183a6c0c3ad092e14c40204d7f89c215943134d59819a35626bac15f04520aec6ba4d1d8d6e0e02672c6651a391b860ae8667092e00dc1d684050a621b841158ce493e727cc1e14d7d875a0f0a311c0a90c4535ee29982bf199d35e645880909aef081c5184d758a6635124ffc40713fd35ce27184fc9947017c6514d7186060e026b7c2f70c0d24b615a892c9adb123427180cb028a03c422084fc9ad7138c03d86ac956f05c455b4c23808a308a223c661088d35a61fc86a29acf017c20c8047014935961168d4c9ac7305c6264d618d6a268c44780f9088a0ef221cc43916d9357e0ac8022993713bc64d4d5d88620aec15e8b2918ea01242518b649873126c61c4d5b81a635660d082849aaf12fc6aac3090c2131ae02a83d918d623a2501c49b0a5a1004501876c986b30d407a4d538aca13ac50a4d51840e024a6a7c2fd0c1d239e05f88e695e705345794b73829a229457940eb92c61aac0758092960f19745b94aa39546053c5834b73829e2dca6a6c409006225826a5c3e10ed530e661c8c089a9315940d085be9a8f19d45e9409580ae0252697c531045616025fac05f008605ac20f82430149022e0a9808a970f032c3544b01857a2c0257fc157098622ba4b8c185170d1e8602487a0807f08b4207803f011d10e621c83be92430af457f472d8e5a25c44904b518eb6268c248803717ea34ba377cb510ddd1c5e38b860e9a8b10340114d2d806a06ec37189f91a5a26b262cc2b91a0a00ea550c03302be199420689710e5a10fc641472d891225c4396402380722a8435a8093004600845174aa18072223c44f8aa081170c1402b808a97e333e401489609623038423c49ad892227e43988b1101f1111e22389ac9603124c58086c90d9a1cbc5f84b01892603e4580844518b12bfe332815d15fd350e065814108751b9624786e30dca1cc45f8c79717e20f026a0c8a7153934fe06689b69a7b034c69dc6a90e120a1a69cc59f1a6f195c2f647998b3e1e62697c491006e34ba69ac05b02fe327a551c14f154534ce07b8897171534c60a88aa29a5f1d743ad872f13460ef4696c027087534ae33a8bfc9a3700d468d81ba9a5304dc1c04d2781ba058c5d946df85fe0874156819f18a20cec36f4233833e08440dd42038466080a4dbc1a10b2e166c14d89b69a4b277c56d4755859a1d52337c66f171d2f8e16680df17650b660c1804305b2) (ReplayFast.packedGroup 6 0x1c401889ef0126158c2b286b50fe6248c235824a8267116421785990b2e1654116852f081201c4018811d0cc21eac61f87f30ba20e2c09989ef012615a435a87d1113e248c56c85e519120a5c0d585d482671744044813702be056c0aa87e30f7a1f041b080dd150a04cc2ba8084871719841c5815f02b605543f187bd139e1f021c5c22d0a5e1024038803113de024c2b186b50cde248c125cd170fc501ce21584330f8a2df43dc808300e6081c120825104961f443e487cd033e00c41c587e70a7e0e8c20b83c707662bec3f98a610fd6192c23d88e0871710ac5be87b9006201ec1d684030a660e2c395888f161a1ad43de808f139e015c3e0438b88562df43dc8403075a0f0c60484950f7a2fdc3f5407388562df43dc85590d0a01ec1c58b550fd60ff420b83d909c6052442c83ad092a00cc03983c30a5614cc6dc8a510f921f440ee85631b4a1f32039c14908561cac397888f1ad61d7435a8563173e2d2c2c587f30f92146c0398bd50fa11f1670a87c70862209421587c49c2b10b44124ac9847a2b22708c8ff14c1382601983ad02b6010445389fe85df07f41778294994b01141298a5316dd2ffe1748cde97db0124082800f038d2dd60c3825113312c560c38be295df021c58a4aa7817605e426b8065021d0f1e2e883b3082e14fc5538467078d2a9e5778bec86bf107c0c4868f16ea2a9c6a583e1010e2ffc561857109ee16441af86350a363292700c23f1acd37fe2a2899e98ff0e8c2a38c7e9bd72bd464984329a67033401b84971a6526be02f824f008a107c4d78541013e021c529838d16bd32f61d183b3197907fe0d3823905c62f445af851503fd377620c88908c370e9c02f8cbb083a13245b88be90c3615826eac93b07662efa6c3c15f045e199c4714cc185d23362656c4b5016d17ae2418401198217aa05ec5a901792f561208b52807b050401e80f6812b04ec04a4b8f833a14a258ac41d013912f625e8431097502de17480b6960b10946ea4ae38566380253ec0391bd5289e20d86890a210e861d0841512611db605d84b5139911561738bd4874b0e94023893088a7114c22a8014897312e4582455b8456199c018815f184a0fd421b4329865209240ca855b15c51b7e200852d08561b7c221859f10ae198c43b83ad006e2c0449089e302b2053c4368e131016383c33689148dbf00dc215876d10ad1b5615f87b688d719ec2768175171e11ac4fb438b88362d521c1c9090ba213b448089f702ea0e2c31d87130706038c53a851914f90e2e2e885150a3e37fc53e41618ba23772004c137094613bc4fb80dd1766361c1c5842b10ae1b7c004808902a6383c05980fd00923822004cd010856217436f8e0d08021d2436a8137094613bc4fb80dd1766361c1c58857040e0a5c31f811d09f203a44058161083a00242848081099e210c43b856906122c5441882d105d232b4428887510760ccc2968555144d2c5601c8bf08dbf04dc25184ef13ee03745d98d87071610ac42b8d0110ba18fc20d8b15151e21e470781531016010c5fa8253049a03f44218831107602e401c86df1095361e09b84a309de27dc21589731b0e1a3c20d8a8f10ae383c0a9880a9b0f04dc25184ef01ba382c4b989f71a0238446c34d65834235926c3c63f085621744188e0d10ae24247098531007210ac1d684011b0e202a709c42b0aca21e2708c137094613bc06e8e0b12e63822707c42b103d382e02480fd001e2d8c23c85170a4a072a704c137094603745d9829709de27dc31f8d01085638240a9885d106200cc1148e0d081e2fc42b1881f0ad215944218e0b10f12fc62988bf09c1b10ac4394e0b8ba219b41b981329c1310ac4054b118bae2c42703c19518e5381624f853f14c1380e2e88b8e9c03053468f4ce985b6169c6744dff88da17f416780e29bfb0a9c68d4dfb819a00bc15580f6801b003400083ca9bf3151c0268bde9bef24ec02580b302f204126fac16d133137ce15f87a296070b8c5814df185c6012407d4def9276012c07e4ded85ce241a6f5c19f0d4531a62468c68886f101c21b88b113fd108621089fa9bd31084025849f0a1e11bc2398b5d01f9348e0c28d22988310140a584e31ad61d5c21b4adf8ce613b4620494b8086252a2a7c54f11fe10c456f84a4911700644454de7891a2e2a6b9c489027e35ca6f2c01b03f535ce1ff8d729bb313ac6ec436381be06ac1b18b9a9bc712a429e82d5155a2af2618c499186137860b286a488e30d7c33c863908e218d25c8c0b30086037c5c84bb78a822eda6efc02900360f026eec4ed0c79376e0be805b013537660a1833d0241249e24987930d92249c07a4dd7808602cc0bb891e8013010c0044dd582e60282675c6bb13fd0146028854719d5374e0388033012537462028c0c987b01f461e4d858aca36126c1c56f148d2f1e33a8bc6948f150452344cb8b56132a44ecd43113a18224d9c5990b2a360a3b6c4010936198c501852d0eda0fcc4d94d4d8ad635326e7c5630ae218a419d87d29b9b106c29e8daf1b461fec2e286470ff9372e16485f69b93137427087fd0ade19c431d4dc790762cec40f45ff8b5214f425a85fe964f36fc0308dbc919f16a459343c5919e0f1245bc55909aa22da6d5c21f042636aa6e2c0c900e9370e03a887891b31d7c0aa8ba2919f23644674dc1902a)))) (q (q (ReplayFast.packedGroup 6 0x16542cb87e70b16179449187190f161c0c115813d067a08043f9413d8866116421787d506fe32240a38143027a201c3de8b910f81080619c87d102c310cc2768459085e165c2ca85d1065a15d45dd81610c76219c31f866d0cf61fc430387e31aba1f9c2f2878d13a626cc41c81d904021f1419a8c8903562d9c0fe8235010508062198459085e16542cb8d5d0fce17943c689d3136620e40ec832d137608040fe8081034e263a4ddc43308b210bc2ca85971aba1f9c2f2878d13a626cc41c8231046a263e3e488f981da1ee23f3c43308b210bc297852d0f922acc3f348ad8b96295a412c8f90fa906fe2a284330b9606fc412863f0bfa29d423487eb0cce194c3f68c1b0fe520962198207001e065c64581950f9a0bfc2cd818d0b2a099c37d8719104a31d41bc838102b2057440387eb0476240466c87d106761fca412c76718f618fc69447ad8f8e219c024843308b210bc2cb87ad0fde0ba462a84a90ece15140078195032e2fb4080863f039e263c3e68c8b026e032406e819d0fb6089414c89d90f891eb63e38867009210cc22c842f0cc61eb40e3800f032a065c450891f0f9a322c37d8137044a0bfc15888ac8f5b1f1c43386630866116421785970b2a0a5c16882dd0fb6322c3d6819511421f3438086fb044a0bfc3cb871906f20e042f38335066e04dc23d87c5187e037470547ad8f8e219c024843308b210bc5b188250fce151c49d87ac904b2d8c16887db052e198c2ed85970b2a166c1ba852d0ed617943e8878b034e1c0c0e585170a2a1f541968335065e0cdc3e28c3f0fbe1fcc06e863b0c7a29bc64747d58b2e166c141802505011f1e024843308b210bc2cb859b0a8222ac3e388590faa20943f7878d0f1623cc38188a1038e072c14b82d1033a069c3ed8c6f0fa122862ca859b031a06540cb87cd19160bfc15882668f8f22ac42c87c70fd615042198459085e081c124823d04a61f343e887b900de057c019840d01261ad445d89230e3622843f782e909521d9c63c867d0c7e1fcc3f8833b1459228602485970b2a10cc33284950bce0a5c15882a511421f5c4638c88915710cc1d98db28f8f10cc55987c710b1228610380490b2a166c0c6800f032e06fc48f8c8b026e0bfc15882670df61c641bb895b065a2e6c64448258f8e1fac024843308b210bc2cb85950faa1fbc33284950bce0a5c15881c7032e1f5a3eac54100920ba462a819715791f1e3e3843317fe1fbc2a08459085e0124124823d04a61f343e887b900de00cc22c842f1aba106c60f87c10116196432687f1117a1fca3e3c43308b210bc5ff87ef1aba01244b9841b11321ee460f87cd006601c43e0808b0c7e196444685590fe11dae14b82e905a21fbc3ed852d0cc6068c1998a330bc919be0c382e317d918c61d6840100f6159427584738e721ecc313434d8866116421785990b2e24a43378de910b200e445589f7083626ec3f884dd09da11cc3b587c10fe62ecc25f83e1111a081c3e384ef0b121f142b1857100f61f440cf834d0c6207ea3e3c43308b210bc2cc85970b2a14ac29e87ef0b1619042f287930f1a277c4e98ad90c2232241878309059a0b1c3ea466f830e1f8c0c287b9125210cc680809510b111d633186490fc624243f942ed89de05bc4fb84ef01ba05bc00888590a6200e45d98459085e165c2cd863f05da0b9c17082d50cde1f8c64587db0e1208ac69240118766012c6f784790022145c23a42ed8fde05bc06e8bb3052e13bc0d78459085e165c2ca80390a6217940768793100e277c02187b701fa1f4405c8081156e29e4176466f85ce1f8c14b82d50ce61f6c3f981a1175d0256114840300e200e4219841b012a1ac435a88bb0e06226c44f89230e3619bc3e284ef01ba05bc5478bb3115627dc3e0829719421fc2337c43308b210bc2cc85970cde18fc33b87f309d6367a337c41b007210cc22c842f0b2e165433787ef0b1614cc2f28ad90c9a32243f98a8909da0d9c28c88bc8cdf10cc22c842f0b2e166c29e8cdf14ce0a5c6ad87da812b106c22c842f012a1f8c1148ab90125025620d868f16162a5457b87c10f8a02543e6458b886611642178d5d057e0aa43f187bd191211ae4948b14871704cc2198459085e03b43f685970b2a00c4203838b0fc6092c3f9846b10b20eb4299849513e511ae20385970b2a14fc20b83b314c2298c23d8c7502b60afc5a18b9e8717101c22c842f0b2e1654038803102be08a469a82bb01261f9c630853f082e0ecc23d8a60849715bc27986791c0504ce2198459085e03b43f6811d0c7e04cc3f586650c961f8c61f87f30ade380a099c63f08b210bc07687ed09de2bec20d88591522100c29987c102661fcc32686410fc61fc40ba8b12826701c4018856f0ba211ac5f587e30fb608a40a988a115b103b604481330fd613bc1c584cf01da18fc33186490fc61fcc1b08e03122605d42ba846d19ad03b609987eb071613bc116852f0812116421785970b2a00c412580ed0efa301c60685810fe61f442b185d10cda34221c5c22d0a5e102422c842f0b2e165401887f10caa092c07687190efa30342c087d10ac60e2c60387f287171fc42778459085e0dcc23581610fc6181c6ae8159174e1ef43e080dd175103b609b85970b2a227c4918ad90bc6179468b8c8908f603b43f18be30f79092e116852f0812) (q (ReplayFast.packedGroup 6 0xae469789e312c21dec3bf839f033e274c38d87290fa226cc58386af1502016454c87b881d704dc0b989ef0f7100f600e87c90866116421785970b3218c43e28565075a025463a8531000e1fbc48081a1007a03ac3f188070d1a107454a4095803a1f242198459085e16642cb80070fde2404176813c803b001c3f784330a8a11642e5842f0b2e166404a863f0d1219cc33f88670fe6007425c85b30f3605bc09ec6310f89007600387ef003a10cc22c842f012a1a2443386730fe6159433f87f10c7e16642cb85cb0a8a24043f18c75027a1f1401e8c8903520b4c070816115360a4c3e087d1065a053c18482191372353201ec5990b2e0a8c01e87d50e0e18a20b0c1690b960b4c07085fb148a16cc139827509a2332a09ec459085e16642cb8630812b001c3f7801d0866116421785cb0a8a24043f18767147e29d42fa8c750fb60a5c16f85b3006e03343eb803d0faa1c2c4fc869912c601743e084d3151a1f140a1809509ba01ec09040958a16141c0bf87b90836341c433405d829e347a01ec32d066a0ccc19b87d10fe630fc2ba88ac803b2f2c21940078866116421785950b2e001c433852d007a1f8c00e805d0e121e4c04a87db027a17a43ea85e509360cb431f86550c921ef43f887f3030e0b8c2e884ed12fa18dc30c8392827b0aac14f87bd0fae012449481871271025600e803d0fc6001c43383850e2501761d6872f02c2007401e87e3027a1f4402e847b093602543de824f070a1e843dc87db019201bc0d186a882c300f43f1803700661ef4403818715ad04f600e803d0fc608e402e809588f6126c33787bc80bb007401e87e3000e219c2968b6d12d6201a00ec00710ce14b43e4858b007202543c989df0f6e1f4409e801d00b904f63e4800710ce02543c58703007a1f8c2198459085e165c2cd8207045a1c4c40387db031234c456b87bc812b1f242c5800710ce14b42198459085e165c2ca8b6b0bca126c23a87bc80bb00e401e87e3000e219c296843308b210bc4ef872f15b23224235871318ea08fc24d8b6d0f7100f600388670a5a10cc22c842f0b2e16546ae86630bca1e4c4ef803d0f9200e4115813d0f6e2b643e287d1191213bc0708a8111f100f60038867086611642178595075a00f43d68c75006e280a01ec00710ce14b42198459085e16542cb8d5d0cc617943c9877f080222143e889230e3222ec10382310476301c2c185810f9a1ee43f983f90066058404781e506f1001e2198459085e001c3e48541007a31d431187b900ba1f8c0ac8d5d0936165c2ca841b080602543ca8a970446085c41c8da90fa102562f38bb90cb21fcc65887f080bb10cc22c842f000e1f242a0803d18ea126c31187b900661a3c1288a4d0fb60334155841b14a62c2c57b8d4b08061f443e087cd026e015c1068a12807b1f1c5ba87e2800f001c3de8929069a1a3c3f1803d012a1ee201ec5330866116421785950b2e162c00387bd069a18fc2f2879513f21e4c4ef868f0fc600e4212875500860172003c0390a66162c2198459085e165c2ca859b09362dac3c987950f16277c00389f90e061f8c6988c89007a201c3aa890b8312352a01ec039007a25c43e881ab0ae20b0c0348c8b12162cdc3e64971833e310a01ec0c901c200f43e2406983560d5c2eb829505860982003c58b0866116421785970b2a126c5b5879513f2277c01c8533000e1ee44fe82291401001e2c5843308b210bc2cb859509362dac3c689d30f2a27e44ef80390a661664212875500ba001c00089710376087441c8a9300d215743f887c107ce19646ab4971804a067c07b87d1026e050c05187e781021f1202ec0390a66162c2198459085e01744b98c7509361f9a02ec0390866116421789df0376087441c805d12e2027c5b083ad18ea01ac5c387c48fcf009407b813715a51d5610382430376067c3e8462388661164217804504a633243e0896b0fc61f1c63a8037093615042198459085e188c3ed85970b3635743e38c75019a30b436186c50e0623cc14288a11a15188e2198459085e16542cd81a911a2073c0e587e3052e0b44162818d18ea322c0a786228e2710cc22c842f08d631d424d80370e26201c3aa87c9008a08023aac52d0866116421785970b2a162c1d68401199d1c4e296843308b210bc2358c750b2e165420787130f92162c116849b187231145b547138a5a116421781a9059608d45268d9718ea14543e2849b0e26354c3f9438588661164217823518ea06a41658a7b10ce175c48787c50472093c3e887b900f2050401787550ad2102436388590d621ad41d68d85111e35ac3f987eb0cf60e0c3f7852d181108062198459085e08d463a82cb149a071c2a281970fde322c15b8200846b0b2c0d485d70092037c5cd89b1032e1e6c1c281c6840306a416584330bae243c3e282010fa201e453d886708b210bc2cc85970ad208d43f5840509c61d5442c83ad1ad60fec36187b51a861fcc1ad8b9b18ea00dc24b87a28eab0b2c2a3804d06730e8c0e68aeb032e26c211ac1a9059629ec433843308b210bc2cb859515662f2c4b588590fde1ee429683ad080230e43de80490ea908060d482cb0866175c48787c508b210bc2cb859506ae2f245af8b9b019214ac2a3854518ea21643f78037093617a43ca89f9007a1e8c403896b0fd504f62198459085e) (ReplayFast.packedGroup 6 0x2dfc3e882131c1104ce3dc87eb081a0b6c2e5803108b210bc11681330fe2196c0f287bd0952241c5f18a6901be1f1409b851b16fe01b44a987d101261fcc4b38a6a83cb08b470441338b96169c3c88e0918e9038e07587ef08661164217800715ea21640718297026631d415c82b3054e1f8c3eb8c8903ca1f4413a80050002000c139827910ce297c1184279800e1fac2198af510b2125c2e58459085e165429e825519d20e643f88c53083e281c3e08db715161f343f985530c8a138450d427381d61fbc071829708661164217813318ea0ae43f182b30fae0a9c64481e50fa22bd442c80070d021a2c118886683cb001c3f5843315ea216424b85cb08b210bc2cc8597047e06ac1ab82c31b2e0a3436c846d08ee1f143ef81e5182205143f888670cb6102c13986750fe6251c2728345143909ce5ac8273072109d62198459085e038c0998c75054e322415987d705721f8c00387eb01d61fbc57a8859092e0a5c2e587d104ea09e443382310d02169c18e8afd0a36365c14987c5065a0d6c1a780790fe6187432784bf09fd08c610a87eb092e00e42cc85970fe208c409b814502a21f143e0835906360e4c33a87ab0fe509e612a805f083e317456a4275892e00e42e58459085e11b407087c5028a07943f8823114ee1fb2118c2150cb60fc20f2c6810b4e2d62099c0e301d61fbc2198459085e010c69087e305b2252c3eb829b0fb5038e21980eb0fde2bd442c80390b96116421780070fd6038c3f181330f7a12a402181e519120b5406f8dd70206378c55687c1026e219c3eb83630456199c3e8819f1381079609987bd01c61f8c2198459085e165c2cd81a103ca1b6c38187d5050a0cd4199833701921f143e887f302d6020452e41e581c61f8c21980eb0fde2bd442c803908b210bc11981bb0fa2081c115821d0fda20e429e85710aba107c2c64133886603ac3f78af510b2001c3f58497026504f669880cd142104ce00387eb01c61f8c0ae803501d61fbc2198459085e0ffc1d686e100821fb439787310a7a1d743718ba104661d543f98c050fa1038e21980eb0fde172c22c842f0b2e166c00387eb15ea017c071885907fe0eb409e83c30e561cbc39887030d921b8c0998c89059e252c63a87a30f8a03844878b7f033a1f4451781b90f6e08240c681618fda281c41c413d875a11ec24b87bd05ce241c02181830f8a253c5f1807b01921f6c0d08c490267068469882850f7a0324021894e81db06ac10140eb8866116421780eb0fda165c2ca80070fd604cc42c83b3074614fc455841714c2334463a847b0f720afc1c585e90f8a1e544fc80ec826710cc22c842f01d61fb42cb8595000e1fac1ff849500720eb41e18ccf0e5e0afc15a82bb0f261ef43eb87e30bc60b6432b87b90fe204cc03940eb8866116421780070fd603ac14b82bf05520ad415d87bd19121f5c3f180df01720b641618a430f721f4442c840f045a15a460e40eb800e1fac330843308b210bc2cb85950bca1e4c3ca872f0efe1d7c075838b1ba2101440387d10102038c09e8859092a35f209ec05f07660e8c20c8bbf1a3211ec6bb40e3886600e401a80e281d710cc22c842f0b2a165c00387eb0cc217943ca875f0f2622ec07540ed893200d43d140eb8f8a001c3f584e3080a00f4403805f01d604dc0a58145027e1f8c3de87c1131602cc1ea810e81d7001c3f586610866116421785970a06251424c80e390b237543de403d845a00c40a489fe800f001c42c803d003a0e8c20a87ef08662acc49f84590766340457d8cfd0f9210bc53083c918ea219c3dc858b0b2a165c29585170a2a00b411680ed081211e43e280e30eee1ad435d889f12461e143db85e5180e1f4431f8b170fe5025669887da807b001c42c8415003a1fbc2198ab3127e11641d98d0109de13b457d8cfd0f9229842178c750f8a1fcc43387b90a5619242b2814113dd007665f8432800f001c3f7801d0f9200e42198459085e00f43f68689069a31d404a84ef09da11bc3e287f316320eb4065807b0fc6376436886a9033a067c60887d0812b001c3f7843308b210bc01e87ed0d1224042e5853d0bea337c04a841b13ee201c283805f099e0f841ed85b3111a09ec13c80990029025604a87f3003a1f2421980070fde1164217803d0fda337c14b86891202106c58c89f70806141c3f18137099e13441148dd30fe21f0445d86471a2102562198459085e001c3f7803d0fda1a24480853d0ade106c5638588807b00743e48433000e1fbc48080950f7a0bb43e2803d0fe613b433980eb0f7201b4116840f0a62116401c84f9121227dc1d687e3026e2a7445486b5073e223c3928c0b0ea21272075c18513ed025600387ef007a1fcc339801d0f9210cc276853108b210bc4808039070627dc1d684010fc604dc11582b9012a374c4038173083a1f141b480cb00f61f440cf89c8812b0ae42cb859b0d621ad4381889f1a6208cc64487d10aea2c5a01ec01d0f9210cc22c842f000e1fbc4808039007a18fc32886430fc61fc434387b9081e08b426783ad0aca01c404a8c7501d627dc09b817511e213ac3e240eb89ba13bc47881410f8902560c382e7195229b201ec01d0f9210cc22c842f012a31d429885990b2e001c3f7890100720eb420086310aca1f14277803d1912038407589f70d1a19fc3f187f10456))) (q (q (ReplayFast.packedGroup 6 0x172c57a8859007214c43f689790d16095463a80cb1b72294403d84e307fe0eb43e88563033e2fea0c5c073100e116421780e30a5614cc29788590fda0ecc2118047012b0e8c1e540738266047422c842f0b2e165407587e301c6001c3f58031012a1fbc299852f10b21fb44558c7509320afc6f986cd0f2e179c32b80730fe1025622c842f01d61f8c071852b031629a404a8c748317116421785990b2e03ac3f180070fd619d434587f310ce350c4ed8272812b116421785cb0b2e166c07587e301c6001c3f5818b10ce14c413988590d6229cc38182cf0129062e09980cb00da00c407587e301c614ac00387eb198a36e442c87d1075a067c47680768267038c3e2818b10ce14c442c852f0fde2bd43dc88ff0766116421785990b2e166c07587e30a56001c3f583a3180604cc139418b81d61f8c12587f308b210bc071852b000e1fac270813d0f72101c038838b0fde172c3458cc51b7221643e883ad0ad625e43568c750d6201da09ec24b0fe6001c3f584e108b210bc2cc859704aa107c0b88b7d1412028c6b387f10fa201ac42c86450ad60ffc1d6847281d7038c29580070fd610cc22c842f0b2a165c07587ef0a6614bc15d88590fda22ac63a8499006a33943ca89f90f461f141d1838b19a2201a075c43308b210bc09e87ed01d6165c071852b000e331403d885900720eb40c587db03420a8419a8d3c83170eb43f583ff0072138c03d814b08b210bc0c5851f08d211bc23b821118ea0ae424b80cb0f4628d436187f314fa19c458b87d08423172c22c842f0b32165c16a8de304ea010c3d987b9117608a46e9418b875a1fac1ff807b023a172c0c587bd0952299c06f867109e9062e01c82b9092e032c3d18a350d921fcc354819d15e104f600387eb01d6052c08e843308b210bc1ba80e30a5614c4115866710b20ecc47f8af514c21ee41fe8031153a1ac435a86bb1206268c4608be107be0f542718003009631c463a818b0572032c07788f70222041c08b87c081d7001c3f5843301c603ac433853110b22bd43dc815f006223fc1d987c508b210bc2cc85970b362f84683804b02671ac463a8703113634c46a18c89187e2c42075c7c50866172c22c842f01c614ac0d780070fd603ac3f98c3f0ade19c45fe8633065a0dc41b583730fb606b430387d105421f5437a82110e120ecc45d88bd10b2107c01c87b902be27fa075c43308b210bc2cc8597000e1fac32981330fa203ac4038af510b2353427083ff075a01f42b58c2681d704cc3e88211000e1fac2198459085e038c295803101d609e463a4133800e1fac329843308b210bc071852b026631d401a813d0f7208a413cc0070fd605742198cc510b2101c4ff84971b2904f62b8843308b210bc2ca80070fd62bd4121808110b2028c24b81650f82107c52884e10b1a19f42a9855d0fe2286c3e641338866038c29580070fd622ac42c803901d62fd440340eb8ca6057c11489ff0d6622ec4e9871b01d60a5c16a837f066e1f6a075c4a90b96116421785990b2a2af469385fb0f82169c3f884c51aa9038e00387eb0866116421785970b3203ac3f785cb01c61ee401881330fc6057c114813d0f7a12a44ff86b10d6a1aec44d889f0f0a230413c827b0fda0b0c3298d4d09c218ac3e8832d066e322416a8cfe85871f143f98c3f11de15bc338829717fa08cc1b987d084f71f1406e84070452057c33387ab110a30943f98c3f0fa2158c1fa83730c7618f433486070fe22ea45d187c084f3038c3dc80070fd610cc07587ef02661f8c09e87bd080e1164217803102be08a44ff88bb0e361aec3c285990b2e09e43338c0f0f56221464487f30fa20b541b78cfe84f3001c3f5843301d61fbc07187b902661f8c09e87bd09c6101c22c842f0b9600c40af8229095227fc45d871b0d6a227c44786b1113616642cb87ed0a7a331442c83ad077e35ac1cf87230e6a09d414b8233185e15b213ac8ef0bfa1fcc31f8d9e827b038c3dc81330fc608a400387eb02be00c409e86e312c627fa09ec0070fd610cc22c842f01c61ee409987e302be08a415c82750d92166c2cb8031027a322407587ef046606ec3e8819d004a27f424b88590766150c4c28c110ac630944334275806222ec4ff413d83422884698413381c61ee421980eb0fde1164217813d04ea1fb429e8133042636e43e84133827a04cc3eb843308b210bc07587ef0b9609d43f6897918ea0acc00387eb01c61ee40ad853d006234fc64482cf14e617f442c847b1a8909d609e81330fae038c3dc803101d61fbc2198459085e08b413a82e7059e31d469f87da84eb038c3dc822d027a04cc3eb8031086603ac3f785cb08b210bc00387eb14e6216413c87bd120e09d43e287db01a626da13cc411045a056c24b82b3004509d653480df0a36173a139c071082208b401d803d0f7a07966f687c4827b038c3dc80eb0fde10cc22c842f0b32165c00387eb0cea1a2c3f98867045a1eaa099c0eb0fde0b6c07187b9006210cc2e58459085e001c3f58a7310b2103409987db034204f4433822d03ca1ef448387c500da052406980930d6208c61d686a283cb0684206815b092e37f209ec0310866172c2cb859b0a7a25e42fe8c7508f6056c153813c8267038c3dc80070fd610cc07587ef05b6172c539885908b210bc09987ed0a7a25e42fe8c7508da) (ReplayFast.packedGroup 6 0x34c014829f0fae065c3cd8b4f016a071c09b87b90f8208e4208806d01221f4435881a3068e1c0c1444029886601cc3e480e30f7a08d43ed801300421fbc04d8867000e1fac33080eb0f8a034c171804908b210bc2cb85950b3617943c587030faa0a141a3801b00521f44565854710b212542058cce81d708d43ed8459085e2f443e685970b2a166c06e816d042237c43cd85e5014e02cc3eb878d0f8223cc185826881c710cc04d8867000e1fac01087ef0cc2004c22c842f0b2e16542cd80730f9212642f187950f1627e438180e30fb60334155808d00361e8c0d180f70f8a1f440ad8151100e1f04022805b172d038e2198459085e16542cb80210fde026c43380070fd6198400984990bc61e4c39780730f920e1409982010a8e011442c87b9075a2db2046c0cd183100862198459085e165c2cd80730f92172c172854504622d7c0998c750fa21f6c06681a301d60a24142834706920a7407187c50fe61f5c0108675011a29cc42c40eb886601cc3e4854505ca2d7c3e88459085e08c463a809b10ce001c3f587090e1622ec075813d02c2201c24b8af510b103ae21980730f92151409987db05ca2d7c3e881a308b210bc1188c75019a001c3f5814502b61f14403802115ea03aa0b0c70b13f21c2445d843300e61f242a281330fb61164217823118ea03341728b5f0fa2026c43380070fd604f44038b4f15ea1f5c42c829d006e03da09ec06f005e086c2088092813701cc3e4809b0fde03ce1728b0e813701cc3e484330a8204cc3ed8459085e026c63a80cd0026165c2ca859b000e1fac15584990bd21e543c589f90e060a1400d87a301ee1f140ad813d100d026e03987c90866150409987db04a2004c22c842f0b2e16542cd80070fd601241718df518ce22ac5658a0d12221f143f788590fa21f5c0ce80d3092a0d1c14f85e911aa0a22009c43308b210bc2cb859b00e61f2429581330fb6026c3e280d302c21fbc00987bd00920b8c56587d103460d1c144870511e605f43f6825101e628340c5417d8a5604cc3ed809b0f8a034c2198459085e165c2cd80730f92004c3de82e300922b2c3e881a3068e0a24384869d117601e45e887cd02c21fbc296820f10b207ec5818df70af2093c3e087b902760242079c459085e2f443e680490b2a166c12881d1133228340c681790fae099c18587c0802705843f7809b0f8a14ac09987db0866116421785970b2a001c3f582ab0932004c3d186c30d9a1c0c3cb87d518fa179c1a383410fe6195c33087d10fbe1fc43f685750c0a11c2009c0730f92004c16b87d702c21fbc00387eb093214ac09987db0556026c3e2814501a610cc22c842f0b2e16542cd801b005e00dc142880710b21c2c386824f13f21e5c07985e7015219843e087ed00b605f42118c9c802705843f780070fd6126429581330fb60aac04d87c5028a034c2198459085e165c2ca859b00e61f245af87d103460a14385870d13f21e5c6fd80f70bce201c01680370cc2093c67381cf10b21fb400985270a990586295843308b210bc03987c90462058463a423185ca01245208be5141a0e3c3cd41618a5604cc3ed843300e61f241728b5f0fa2068c04d87c501a6116421785970b360d1c14480790e161a6400387eb028a04862718120813714ac09987db0866116421780730f92008404d829716be1f44139821118ea0aac14e80cd0fde1f5c2e58b4f0f7202340178859076623fc02684a5079e28341fe838f04e902360668037000e1fac21980730f922d3c3dc840d032e1f4422c842f04621ac4049808d0436083402a81608463068c1184275886601cc3e48b4f0f72068c22c842f0b2e166c13a80930d621c0c144833f06921f7c3f98313178d09d621980730f922d3c3dc8459085e086c10687ed17de20e2108c297120e05b41084273852e10cc03987c9026e038c3de890704231e6c3f7818b853e1f5a071c0730f92001c3f5829d02b61f5c5a78806813714ac01081330fb610cc22c842f0b2e166c03987c901c62d7c3e881a301361fbc4838c75019a0a14384870b1176062c075c0eb10b1062e21985cb00e61f2400387eb076623fc57a854f0f72056c017804d079e28341fe8d5081d700dc1d686aa813714ac09987db0866116421780730f92001c3f5809b0e1a1e5c075847b09321ef402480dd02da243204dc52b02661f6c21980730f92038c5af87d10346116421785970b361f541428349019203343f987bd049601240b6886715da026a071c52b02661f6c2198459085e165c2cd80730f92001c3f582e305ca31d43f78499019a03ac3ca878b13f21c0c142801b034603dc3e8815b0472038c40340eb8b2e165463b85e70fe6198412587ec81c710cc0b8813d1ace219c04dc52d10b100862198459085e01cc3e480070fd6026c14b82e305ca008463a84990fdd026e03580730f922d7c3e8806f100e093c02281710136002c6734021802e008400f806b02661f6c2198459085e165c2cd80730f92001c3f5828501d61c2c3f989f9150a31d407b815b01c504ce03987c9070a2932075c0170042007c035843308b210bc2cb85950b3601cc3e480070fd60a14385870d13f21e5c63b87ef05ca2d7c48387d118ea01bc07b80e3900e054412780451bb61f02039c43301d61f8c071852b000e1fac22c842f026601cc403818b0fde)) (q (ReplayFast.packedGroup 6 0x1b61d88c9310ba2d5c4bd886d102a137c23e80cf006e0ef4395872f0d42234c3ae85b500da20c41728545049e17f4526867510a216f443c406d992621744bd8815006e1d243c485db00da00ac6a486ac80db324c42e853112f6205401b8b5710da0e9c035807b00fa0fe43e2884302e208fc4bf8003132a21dc32d8d0f142e371a02dc7bb101500860b687c480270ae456e4007800e1fac03987c900261f8c2198459085e01e464481a900b601b407587ef0a8a0b4c04d8c7501c61bc40268859092e0082071c005037e073a04dc0730f92004c2198459085e01e464480eb0fde0b4c02d806d03521f8c02480e30f59008603987c9002610cc22c842f00f2322407587ef05a6026c3e281a90bae1f8c00387eb00421fb43e38c75019601ec1ff8a350fe631e42348c1a804301cc3e48013086611642178079191203ac3f782d30a8a026c3e2805b00da06a42eb87e3000e1fac3338021081601ec27183ad0a061d7446087390e3e158c1bf8529065a11dc14940eb81361f1402d806d002610cc22c842f0b2a1f8c03987c9000e1fac075852b0a8e048442c40eb802603ac433809b0f8a016c036843308b210bc2ca87e3000e1fac08c88590a5a048624a8942823301cc3e4843308b210bc03c8c8903520ecc02681190f7a0b4455f8c028233004c07588670042026c3e2805b00da01cc3e4843308b210bc03c8c890352165c2ca87e3000e1fac24c8ce50f2a1e3449189f911e61c643d188a1129a00bc0e587d10476201a075c0070fd6004c3f1866501361f1402d806d00e61f242198459085e01e464481a90bae16642cb85950a821f1c63a80cb19ca1e543c589f9113600a40b083b310b1026e02d806d00e61f24009843308b210bc03c8c890352175c2cc85970b2a1f8c00387eb01c2026c63a80eb05a60b143f787d70cca126467287950f1627e43af889b024204cc3f681610766147c237885907fe22bc01b8b9f097e03e43f980a701520dc43e082950c7a019413082f7023105862948c1b0ae21fcc6a687d08267048400987e30866116421780730f9201e464480eb05a61fbc2ca809b18ea165c00387eb19ca1e3447988a112461c643ca89f90f261cbc45d8665058a1f5c02d806d035200841c082ff107204cc42c804d039631cc12387d1027a1ee2099c499006e14b4014840b1599048603987c9086611642178079191203ac16987ef0136016c0368597000e1fac2a385190a82216425e8867128a137458840eb802610cc22c842f013631d403c8c8901c201cc3e481a90bae16642cb85950fc6001c3f585d515360a4c14887f30fa20cb41b2865304c2065c07587ef19ca04843c540eb80b601b403987c9002610cc22c842f00f232240d487e3000e1fac2a286f103920134022820710b21ee41bf8497081a1ada04dc43308b210bc03c8c8900e61f24168809a80b7004c3f180070fd6052c02d87c480db0a5c03987c9002610cc22c842f00f232240d485d70b32165c3f180070fd603ac63a82bd055e1fbc3eb8545032e1bc40e4802d009a011410388590f72125c206806d0f8a03842ea8a9b0fe61f44329806f01261ac4090c89b1a9901b6065806d146a1fcc2e387f10cbe2382075c0730f9210cc22c842f00f232240d4804901d633dc58440eb852e026c3e280070fd6004c3f180730f921f1c4338667009210cc22c842f0b2e16543f78b6508f624ec42c852d0816178c3ca875f1779026e00387eb00261f8c03987c90f8e219c333843308b210bc03c8c8903522e6c19685d701be0a4402485990b2e16541b685d506ca1f443f982610ace065c55686290de2231c23d87b10fde14ac3c74079802610cc3f180730f9201e43e2805b01360a9414c82a30fde1f5c3de84a90172012406e899c80b7004c2198459085e165c2ca859b0fc601cc3e480070fd604dc0af815d02ae201c3de87c100b61f1c06e8dd701662d044338def0fa21dac42c409b802610cc22c842f0b2e16542cd87e3000e1fac0758c75019a026c3f7849919ca1e543c589f90e0603dc00d808c813710cc22c842f01d631d406680730f92001c3f581210faa1c2c4fc809a8243004c03987c90a8a10cc2e58459085e03ac63a80cd00f21f143f180070fd60cb419b8333065e1fcc61f87d10fbe15d431e81a70c7614a4302863f0ce20ecc3f8886710b210140108037092e34cc17d84bf098a0bf418187c10fae019405f811881d701e4009843308b210bc3f180730f92001c3f580490f8e1eb443382070cce2094196833706660cbc3f98c3f0fa21f7c2e885750c7a069c31d86050d2a0ba4071c1bf161101e6009843308b210bc2cb85950fc601cc3e480070fd6052c19a80790faa038c38687030fde1e5c38a866519ca275c3de82070f5901e600987e3066a034c00387eb029610cc22c842f0b2e166c03987c9054a0a6415187ef0fae1ef40cb8049161206740d382890fa21c2c03c86990241038e00987e3066a034c00387eb029610cc22c842f00e61f243ea870b0e0627e438a80e30f8e1eb443382071255038e2198459085e01cc3e480070fd631d404dc02915562162014c037092e03da010c0130fc601cc3e48219045e08943e8880710720114703401380e61f2400387eb08661164217859b0b2e004c04d886700421fbc33080e30f7a01241718bd1046a1f343ed80eb0f8a) (ReplayFast.packedGroup 6 0x12d44ca87fb00ba1fd432d8063005a000402580490fd2109c3e58531045a1eac3fe85c500da1f9417386751b4217f4228851507ce0d542a9856109ba15ec59e878311b21f0a036c15f1a0e309435d83f50f0a230446b89930a01018e2168431096a0e9c05d89950ff6016c02e87f50cb616542cd80630f9600c4116806d0f9e019c00a818d03321f6403c87e502be341c18182ad18c901e625a85990b2a10b421882e7164a04143e18137098a0c3c6198be680db196c25a85990b2a10b4218855500da1f941738b25020a1f0c09b84c518661832036c65b02be341c4ea89b280c710b43fd87f50cb6016c038854505d2267408281370d961f3c113855500c602446e987c30fd205e44b7816318061f940c6808301ce149c18389b314ce073c3d3869304b21bac5b381d303cd018e32d85990b2e10b435886b31136274c6a189b30ffa1f9433a8b4880bb10b421884b5074e02ec4ca87fb0b32165c26480bd0fb201740c3816f0fca1f1432e806307421fa4019863100da1ff466087ca80c700b4024806d0f950176218842d074e132405e87d90176329c25a89950ff601740168001009601243f487cb0a6208b40318bb3019226dc3ee85cd139a1f1403687e50d1a367453389f70f86146c28a84dd09ee04ec3b8835b02120a3431a839305ee1f82036c22d0cba0c0c156814715762a72031c42d052e0b9c16a85f10fca1f744fb865d034226dc4b080d30aca27b43e2405d886210b41d384c9017a1f6425a80bb074211545bc80fd0fd21f9416a82e9019200cc11787dd0f9614c44db4041800e0e9c218806d085a01043df80bb008601743fa818516f232e465d405d8862324c21687e90b3216542cd80630f9600e402e4063886225ec3f284b5074e02ec4ca87fb0cba017c021801505d202dc0ca81050f861f3c09b816b098a155430987c50f52138c5a3405d874e017c05d8043002a063421884b5132a1fec4bd87e519261fa4298822b00ba1f642d4891b17260664558816b097e1f3c3e187c50aaa274202ec303037a0ab437c4041800e10c4649806d085a1fa41d685990b2e166c074803701d601743e5853100c61f945ab87f500821cac44787310dda1c0c44d877d0dc634c43ee80ef0fa6067c10a807d0ad230340fc857d036e196c0f0855680c710c4649842d0fd201743e58531006e017c1d386e10fea12b420e84c916e22e4c3ec80630f8603040bf8ccb132e318c4ca85090ce6158427b812d03da0282031c553057208ac2ca842d0b36053c18089e712ae1f3c32e855f0ff501762188c93085a1fa401b85970b2a166c1da805f074e237402280e30fb201e43f282af00ba1fd424b815d02161ff403186c511e6043c5c48015014f1f0c053830104d1043e2ca842d0b3606340ca826705fe1f3a031c5c501ee1e8c06480cd00c61f12085c5990b2e227203cc43111ba1f64022854519261fa401b83ad05ca093c03c8b5f149a073c33a87d30fba06743fe807d0692033414e8d3a81d710c4649842d0fd200dc1d685990b2e166c075810b0f961514022810f0fca2d5c17280790fea2d7c33a84970fa61ff41de856700fa1384399410f886223743ec8c930fd200dc1d683b5055e01743fa849702ba0ef4395872f11361b246a180f70f461ff406480cd0f8a1714031c7dd06e229c202ec43111ba1f6415780450a8a324c3f4803700be0e9c256841d16e2043c3ee80cd02321c2c4fc805d0f86030403189950ac104661418285066e2474199819d0ffa33543e9410f85a61bc464881950ac1042e2188c930fd200dc07483ad00be14c41df872b111e1c0c44d877d1a6230343ee87d301de1f9437088d70fea154c20e8b7081df06ac2e6843116ae0b3c11f8b7f0fea03946a1808116a61ff2075c431192610b43f4803701d2165c2cd83a70c7e038c3e58531077e1cac39787310e061b243718d310fba173407587e516ae0b3c3fa864f0cb61ff43fd835b0b4a172428d851505260a3431d863501ca04943028393063a0982075c63f0862199c32e822b05721fd43fd81bb095a23ac4ca8025026e029c07740e38c7e10c42a2804500f21f9433386510fea1ff425685c50bea19742d287fa80f30b941278ae517a501b60038c930bb610bc3a5874910ba0ec43938789073e01b423d8901096a11344368815019e00dc1de872b0e5e313c36485b50ec2215c03c863f0c9e196c2df88771a1a36f407b8297054e17dc2a2883080f3001c2178c9310ba0ec43a58727073e01b4480886d096a205401b876110ae11ec1de872f0eba1a8406784df089e112c3a9805f0a0613ec09b8dbd02a2131c0878b3b1076155403c883105ca151412780451846073c035809b833a00aa03cc53104422462036c3b119262174036885700f220c411580390a620efc397888f0e621b243be86e313ea21e404d8815057212143708b3910da04dc33988ea8137324c42e85310072017c1d380bb0086265400a8877031a19740de88d7109615540cc883a80f301b442b87490f120ec4649885d00be176c1d3843111ba0114039881501760ba46568c6d020a26744ca881f10da04dc0b580c910ee131426f847d0cce2e8c3e280e70e8e1d5c03d8d8504fe16fa039c84b10ae0ec41d380cf006e121415783bd0e5e1b2402e8b3901ea207c09b8143014e135c031811b022e1f144ca810b0655))))) (q (q (q (ReplayFast.packedGroup 6 0x183c3cf889b014e1ff42e2856f163a14a452882970486014c0d682c90fb1029e2cc8597085a373c6a68a5104861f4a031c0410b32165421683a7086218fc344868b0cfa19c43fa87e50ff61ff427080630fb201cc65a8b930aa6157425a87cf0f7e0c1c38b8b8c80e716642ca842d086212fc26b87c302ae2862031c41f0b32165421683a708620ab41818053196a2ccc25f87c30c22055c5a387a880a716642ca842d0b36154c2ae860f0f9e1e940c78b82808310b41d3843100b601c401880410fca08a4029863f0d1219f433887f50ff61ff40af84e101261aec45d88c10e3614045d084bf08f62e4c3ec82ad1ae1014e216853d0862018c3ee85cd163a0b54218842d0a7a018c3ee85cd00da1f6411480310b2a166c3df82b902b2024c35988f300a609ac13380a905fa0bfc18187c30f9e1fec26b855d1659014e0d7853d074e10c40c6818f0f9e019c2ae80730bea23fc2278053002901ce1d3845108a60f9c20b805280db16a46e54063845200c42cb842d0b3610c403187bf02b234c45e7809280c70a840d082290062165c2ca842d0b3614f41d38431017612d42ff89950fb21fec181806301261ac4359870311e60a0413383370666063c3fe87d31b761f3a031c15f02a61fd464387c280b3165c216859b18920462020c03100e2165c216859b0a7a10c43458db90fa6067c109804101261ac4381805d0fba34c43df85ff00b21f6414d828480bb17341678b1c80b3032421880bb096a0b9c53380ff0fba05b406987c4808310b4218853d0d1636e43e9819f16321fd401880710b2e04dc0ad815502921efc3e187c5017625e425a82e70bfe237c533811501fe17143ec87e90fba1f8406487fd075a0a6c1a18d3a807f001c218803f10e610b43fb403f800e0e9c218804100b601c402e842f0e960ec4393839f00c600c4116803f10da0164213885d0a6211f470488a91b0e20540aa88571afe207c59e84d700ca15841f340598862016c116803111fe150c02c885700da36fc0aa804b05ce2c9440f406d89be0ec4038809311e21ad42b289a310f2171433a85fd052e0b9c5e2881480b323fc116803100e20e9c0af8d870126120445d88150e3602ec448899507aa21dc5c9884b055a313201fc22d006201c41d384ad09922e4c425803f10ba0e84001804b132a205443b80cf0566016442b81591ac501661d0804b102a105425683a709922e4c425803100e21a344b68317103e04dc4528ae2807f12b41d384c91726212c11680310a261abc1d880710a62116c454872b111e1cc409b86b50dc600fc56d88510b9a016442b868d059e17e453a89f70b4a146c28a84dd0d5a15a42b2884310f20d5c31a83931ade0a3202cc2ad02a62cdc02c4063800e1d2c393839f085e0e9c418806310ae08bc036886d095a13245c9884b00f2028442e80a700e6205405d82e916f22f0c0808cd9026e1f140648dc280e7212c42b80cf090a01cc15780551a25029e11783a7000601244ca881510ee033c0ac8485055e197418182fa814301341d04079805a00cc1d0885c80db001c217874b0e4e0e7c0318857045e20c43a0876f0a261afc37b80710bb60e9c333815f00da00b4019802f10ba14ec40a88ff112202ec17483d507a604144ca84570d962e4c0c688770b3a20ec42583030aaa07a44438957103e02bc3be877f0532058c37d871b0f8a09b4516833104b901b60af8667045e20c43a0876f00e2176c1d38d87012611ec23e84810d76217429d88150f0a012c2bd80bb0d96265441d855510ed018e41885450e821dbc1d880710bb60b945af8079108621e42b484e70d5a1cdc3bc872b00c621b43278a6b0a7600cc23e83bc80c70b942a28b5f10860ec40388b81133e20542e680cf005e21440d186a680bb10c402d80710b3610b42cb859900ba1efc01780630f96151403687e505ca2d7c3e9821b01421ecc3d788bb0e22024c3bb808f026e056c0a687c500aa1fd43e184c90182332c18f8117022a0bf43e781070fc2075417940a18862151403c87fd05ca2d7c3e985691a861fd425684c90d1a32444cf87fb0b9a190c6ac87dc80f317146a3406d8862016c01785990b2e1654216822f02b2341c35886b31176226c479871b01421f64157806d0fea199c6a1838100f21ff2050c43100b605640178d0711761c6c35989d30d62226c1178545074e065c16f80c50b5209f465382fd0fea199c6a1838106fa1ff4151891d0fba17ec46385c911fe112c00087fb084e264430740638862016c21687bf005e16642cb859b045a018c3f281591a0e0ae435886b311761c0c44d88f30e3634c43ee806d0fea1b843338d430fd20e043fe88ff0a8601e446787d880f30bf42188c4d05fe1fec3e785a50cd21354598406d8b2a10b42cd83a7086212b42648b930fb231343fd85a5132a2e9405340638862016c116842d0f7e00bc2cc85970b3601c403187f5095a366c34687d9056601b43f483ad0a6234fc3ee85cd059e29d428d85151362032407289c906b205d40cf828d13ee0e4c3e9826105ea04bc102406d8d1a1324256843100b601c41d38415062e1d945a28507026e05d41c483a90a4e0b3c27b80930f8a020c5a987dd0d6230043e94063845a01c401d86b10d6a1c0c44d888f1a62350c6c087dd0ffa1fa4167867511e901762cc8597085a10c402d83a70176) (q (ReplayFast.packedGroup 6 0x205409b82a90a56217424383ab185500fe0038431007e01ac03d807d00e21f14421805b0ae206ac1218b94807f001c3a58727073e004c43a842f086200fc071883105760afc15a8857102a212c6d384af19a622dc062886d00b621dc23f86570062238c09b81550186207a071c2970a82148442b82bd056220545ee884a807f001c3a58727073e004c43a842f007e215c071883101df094403f40e3800e10c4217801310ea1d2c393839f007e215c6d380c50a261afc1d880e31086067c07380eb10ba105c4488af7102a20ec0678487006a30d460986a3139200ac2da85b70bba1b0c36d879f0bbe1c8443c80f718a2158c45e835b0c6a02c42c488770c02044c2a9860e81d7120c2998a2e81cf14ac29f885d090628ba071c7430eea0ec42bb81f71b7214ac29f885d090600e451783c1004a1cac39784650d5a16dc2b640c58e861dd41d88577040e01fc41880bd108636e40d5852b0a2e14fc42e848300720f0439586ad0ada16dc46980c9019e26341668814817b0824109883b00b6107c57b407f8a82293201fc431007e081c05e805b083e22342ae883b043a082c03f40bd8452085c03fc83114a6210a01fc03f016e01040578831007201fa020c0b7026e10c405e805b00be107c0208c9f106102f6623815310da2a7c40f40b7826e0dd41d88431102a3704067848702b2050c0a7886d00b61f1440f84c908360e9428684f11992217426e8879106214cc61b403f886201744188a53016e00fc02d805f083e094c46e804511322dbc44a884b107621b440a82ff08fe199406782fa816f0e9c21880af102a00dc017885d00b6105c610851f148d02be01681a90a8210c416888df134a2174019805a80bb017401a8039014f205403fc85d00db105c448405d876210c401f805b00822054067848718561b2439786a9077a067c42e88430a7e15c41218a508083107c02f83a7195e02ec021889110da005442e847f031a230a01fc3b1188e024c43686b50836268c4478c2b102a224442e84830779004e00384310bb600fc2bb853d008210bc3a587410e4e1dbc1cf801300ba15c46dc8a5314a2215c4188207048608dc02d883b00e200c403f88510b9a26140368b1d076a212c14b82d5076e063c40a853502b222fa03fc041002601745298831086214f42b88a510486016c0188071040e36e442b83b10aee176c06b80a703422724353802b1b1e1ad435083bd012611ec23e813702a621b4557881e80bb0ec4020853d074e210c03e805d10da36d425684c908362dec2888507192a36bc41d813709ba212c43b820b060e018c42880d70666029c4ad871b0e3a1ce434c856b00fe21e427887c480c701f41d885cd14ce2c7440a829705a6033c418819f031e00d44e2405d8082210c03e83b10a7a137c02e80630b9a2c7416982d5106220540cf80cf090200d4609406389be0104421853d10a202bc58f8857014e01cc0318a510a4a070458e40a785460a6405340af8082214441881ad00c60a9c14d80a7902a17fc42540638082210c42881a301ae137c03e83b100e6018c2e288790ad6259454340738346035c03e83b10ac615bc39088790e1a2a1a031c84300fa14f42188a510a52081c03983b500b6237c56e881480bb137c020884300fa0ec429e84310b6a118c58e829700ba21442de88790ade2944103807300b62b7440a88df05d2018a039c53d0862324c1298063876a24da02ec07d0e921e242ed827f05a60b542df8831102a15ac0cf803517f5004e1d880410c7e1a24345867110da215c43c84df0026210c03e856b06760fec35687b50eae18bc22e84630b7a28d45d088510f8a04dc3b68dc080270104344886d09be19c443c868b0c7e0ec429e84310ae201744188013076a018c4c285bd10a1004e34588570d1221b429e84311bd6237c02d881500e208a4009406387620ed442e8985007211f442883bd01ae345202ec53d034e08f452782e905a620546e08851019e12042de8982808310c421685970b3201043e58b1f0fca017431f86890cfa19c43fa87fb0ffa13840398063014e11cc035807d00e21f4c02d823d00be107c51140a7886219c43fe853d074e158c2b587d3034e08f452785f30be217bc22b8529001e000c5b1406388620ea41d684b10fd10176218842d00821f2c58f87e50b32165c29e83a714a61f4c03e805d00b6085c02c841708360f643f487f50066057c04986b11136029c3fe85c50ade018c52840a78ca6353202cc42d0862294c3e98b1f0fca14f42cc805d00b6085c03e8595074e016452885890492154c2ac83e50f9e1fec18380630b9a171448e87dd0ffa068c2b586470dde07ea031cb1d0386071400a8453089e17d202cc07d085a0e9c218851f0a3a1d9458e87e9052e0ba416983ad00661efc3ee81a3019a016202eca530fa6017c20f804504a625d444c8a47193e027c5248b6f0ab21f3c2b1851d0ade04dc0438127052e1fd43fd820b0ffa372432f862c8083165c216853d08620104649841f0fd20eb401c8063014e02643f28cd3159e36e402e87bf0ade1f4c3ee82a70ffa067c03e8349019a34ea053c45108960f846d6409980be06bc21683a7086232d42ac855d0ff6029c32f86470fea1ff42568bf91b9a2cbc64a80990336114a053c42d086215643fd855d0f9e0c1c2a98c93076a06bc2cc85950a7a) (ReplayFast.packedGroup 6 0x5543f284af0fe900662cb8595085a10c401f801900ba1fec32c86570c821f943fa87fd0992106c5bd856f0f9e2d2c3e580730fd214fc2558db914c2133448987d307521f0c3e2819f00fe0e9402d407f80e2087c02b88fc80e700d41d6849b1af5017600c803f0b2e165421683a70862156426a8073196a003402d87e9005e0eb46bd87cb00ba1fd420d89ab19621f9432687fc80bb199432587e519da1ff200cc03f0b2e165421683a7086201742ac84d5196a016c038802f00e600343f483ad1af61f2c52987d30146106c3fa801902b61e4c3ca88bb13f2374c6fd8207042e1f7403f87e4814700bc1f3859300ce01943f287cf0f860af4045400d882e14fc2c483e70a3e0032039c431093612643f487f5082e0e840008b7080bb10b4218805d00b6107c039849b09321fa403cc3a50fe901ce218805d00b6107c02f803f0b2e165421680730fea0e943f483ad006e35ec65287ca80e710c402e805b085a1fec2cc8595074e00643ca878d0ebe274c03c8151028a1f0c3e284d700e501e61d384310a06141427184bf098a1f143e18073818201ca02ec42d08621fec01f807100f201743fa801902b61e544fc875f1bf6140c59087dd09ba0d9c3fe405d885a10c45bd87cf00ba1f9415e8159060e088c68e405d8862017414b82bf0a421f2a02ec42d08622dec3e784c90b32165c2ca83a70bce1e543c689d3014604dc0a68b3f0f86113c02e89a6814727e42168a971bf6081c10f87dd00fe1f2a03cc02f0b32165421683a7086211ec24d84990fd21fd420b842107422dec18b87cb00021f3c09b82bf043e2dc404985530d6622ec4e9871b0c1e28a418887e5137a1f0a01fc42d074e10c431f803f08f6126c24c87e90fea105c1d2842107422dec347868300b61f2c01687cf0fca1fec038815904460afc60b8a28807f18fc2cc85970b2a10b41d38431007e1fd42648b7b0d1e1a0c3e787e50ff60c1c15e85e70f1a274c3078553196a269c02d87c300e200bc045403f8c7e16642ca842d074e10c400c87950f1a27e43af89d3007e137427084e30ffa1f142b786790cd61f943fd82bd02ba2e2c25f84c50f860304039805b1bf62a5c3ee8207042e088c2e983710fa61f3c31e81ab03fa07643034073996a059402ec5531a9e332a01fc63f074e10c428184fb026e05740ad8151097e1f9402d87c3196a1a140608ccb0aa6353c3fd40198b2e16542168ce50bce1f9414b82ab057e1f7467787ca802f15dc0098007086210bc3a5874110ea0ec4393876f073e00fc31f80730146005c00c84630b6e21e433c86770cd6215c436887700ba20546e082bd0a061d6c4d18923005230ac5e2803500b620c429c88dd1a6e212a02ec3a7086201b442e805d0eba1cbc1de80af007220c202ec63f016e140a00cc01710ea028c03983b1074e10c402e80c9019e035400c88150f8a02ec036885d077a1cbc3ae879300f221b4264892917d21a0c0b780ff058e16ba03cc63f0a0613ec09b80b7097e215c34282cd1be221dc07d8831098a0004299881f17622d34425405d802e21d405180730c7e0ec41d3843108ca1cf4397875b00ba01e44368983016e029c42b40798862106c657889100b6217403c83bc816f04dc31f815f09f6016c25f8ca30b0e32d2053c137017610c4347867919a60b34436887900b601c40a481550e721f1440f856b06b2036c0618115108609840d5828a80bb01cc1d8887501461cf43ad863f074e10c440a805d026e029c347868510da13ec6df8b271b7a12fc12a85af0182359c65940a7902a028c1d8843110ae370415e814f02b221b4465881f00b6106c66483a5106214cc42e405d814601cc1d888d30d861cf43ad874d0e3a18fc3a0876f0aee140c4368b7b0d1e1a0c41d885710ee0af451488cb185600dc29c401790ea028c039863f0e821dbc1d885770862214406b85bb0082017423288d30e9e232c3618017076e105c4488539102a068401a80f7005604dc0358071141e016a00bc72f108615c43a1877510ea15dc1da885d0a660ef44188017176e1ce42ec86250ad9028e2418487014d017602085bb01ae01cc0d1805d10ae0ccc143870901461c2a039c4df09ce01ca051c07d0b76035c1d887390e9a15ac23f807390f219dc436405d8b76035c31f83b10d1e369c33c886d10f211fc2b589ca80830aa415282ab053e20c442b8815109615041288bda807f001c3a58727073e10bc1d8801310ea10c401f8851014602dc02d8041018a210c08388571b4e017414b82a90a4220c202ec1a3076201cc5a58a51106202f40734041886202dc02d80a3040e038c4218a53048220c442b82a90062010402e40e3840e0ec40d1810710ae094441882a901d6038c20b885c820f068c2dd80d707620a94492833310da01e469d40e3834616ec06b85130dee0ec415480eb0062217469d86ab11220cfc371870b102a06cc0468487186a099412d40b78862028c1d8841f01c6081c121825504a6210c42b883103460aec02e80eb016e224442e40e3883e16ec1d8888d0ab221dc062884301c6158c2b7887909ce0d243208c2881c7068c20f888d0aba20ec5238a5110620aa410480e6818b035c2b88a5314a220c4295853f034221742418039138d028e2dd80d700d6005c03d807d00e21f14421805b0ae2294c1218bf500be028c4188a511a32))) (q (ReplayFast.packedGroup 6 0xc5b8863f0cc6195428887e50ff606042af84cb0f861f3c4f387d8807708b4038843100e61fa429782bf0bd21e4c3ca88bb0efe00ec54b8c070fea04dc0ac87fd062e19ec3f2406d808e2efc20c892e80bb14bc1d3843109920e8420a8001008e0f9c02d8553045a2be202ac43110d6165c2ca83a700aa1fa4050803f009a151c3fa83d10932198420c85e700b61e4c3ca802f02b622ec4fc8d070d8e37ec3f287d30fba0b2c5654055886221ac2cb8595075a00dc24d852d199e0f0c5018054803710c43df886b0b2e16543fc847b00361fd425587e9075a00dc039852d199e0f0c50187cb00ab0a5c15b872f0fca1f643c9819714b22f0432a87fa803711ec21887bf10d6165c2ca87f9074e13e433084bb007e179c3c9879511761dfc4fc875f00361f2c01a852f191a30346f9805b0fa61f1402f8419010228c41038d18803711ec330843110d616542cb803f0bce1e2c381878d11e61e544fc844f074e01342a386cb0f9e01543ec801b0fba017402d822702b62a5a02ec04d00be014400a810f0fc9006e43585970b360234066801b034603dc3d187d302b605743e2805b154a1f9202ac43111ba065c02d88c702b637ec3ee403f85560afc15b87dd0f9637e43ec401988621fdc43583a7017600643f2803f0f9601245c082e317a21fd402a805d00b601b43e184d700ca2c944e7893b0ac23632036cbd10f9e089c038866105c601240aa80910d6a1aec4918785118201b4082816d0f8a020c27181ff0a061f4c2f0888280db11ec49d8a590a5a1fa202ec055086221ac01f87cb17021fd433082e3009202ec0c1824f11ba33c44da8d670fb211ec3f4829f0a5a1f7452c80db0f2a1f14553875f09c61f0c09f850280ab10c4435803f0f962e043fa866117a21f3c17180bb0b2e16542cd805500b623746738cf10fb2063423d844b0bce1e34479826705fa0c2c66687c280ab10c4435803f0f962f443e78b810fea0b8c02480bb0b2e16541d3807100aa14ac2968acb0fd21f4c2598c030ad22c9408283a90f8604dc0b680910f8a35ac3584055844e19842f28af90f26155445d87fb139e364c3e1403f886221ac2cb85950a5e00fc02d8071045a00c402a805d0bca2be43c988bb13be1dfc04781b503762b643db8c070b02078c0ce87dd0fa61ff42b187cf0ba603b45d5808280bb0154218803f00b600c411680710a5e18fc32486550cc21ff43fd87f509aa273c4948187165627dc3e18913062e1f6426e87c501061fa409d83ad012623c435a85630ad2227c3e981bb15b22cdc0ce87dd04061f3a02ac431056a1f6402a86550cc21fec59587f480ab10c415a87d9007e016c29780bb10d601543ae879314b2017409b818702f227bc3fa87c307ea12542808ba30fd212fc3fd85ab196d017623d843105521f7415a87d9052e14bc05d886b0b32165c061810517661f0c002804b01b62f043f487c5092a18c409d87f50ffa27bc33d85d306b6158c1c986350626181a02ac43105521f7415a87d9007e016c018822d00e214bc45d877f0126301c60681370ffa1f4c06185d303561f0c5d5813b0f8900fe29780bb086221ac2cb8595074e017c0218183002a063401f8055052e33c423d893b14b21fa43c983ad00722d6a02ac5e50f26277c39781b5040e2b4c6b387f50fd212541d68039078500fe218863f0cc232ec3fa4019817610c443585970b2a1fdc1d3866300321f2c297822b0576345c3c988bb13be1dfc0da8c0d13ea06343e987fd007e016c02f8c84807f0aec115852f006206ec6838a9d15b206740a9815f0f8a1f743e187f506e6036c2788ba91901006621887f70cc602ec43583a700921b2c3e78225007e14ac2a387e9075a017402d8071003200cc15887d9032e24145c4805507c61f0c04781530d6623a44e9847b1366115c2d587fa80bb10c401f85470fd20e9c05d80490d9621ac46e861b0fb21fd415880a6807f0e9c05d80490d9610c43fb886b016e006402d861b0fea02f46ee87e8803310c41d380bb00921b2c3e782250cc621ac2ca859b003200cc3f4889101420f4c3fa818d032e057c5c287d8803301c421883a70176012436587cf0cc621ac2cb85950b36022c3e1896f031a065c3ec82ff04ce1bf438088bb0f2e341c2f2815f0a5a1fd405087e8802f004c00383a70862005c21687f900321efc05d806d0fd2028c3e5854100921b2c3e780c50fea12bc20d8caf00ba1f9402d87c300e200cc111803f012622ec38d80b70116325c32687fb19621ff2062c431085a00643df80490a8201b43f483ad0b32165c05e87e519a60b8c02d8521159601c431f86790fa61ff42b584e108e502f6024842d0862029c05bc2a505621f745ef87d8814f199424a842d08620e9c05d80490d961f3c2cb85950bce1e4c3c688bb11e6029c02d8223015f057c6e940a7885a0e9c218805f11ba241408787d8814710c421687f900321efc03687e9075a165c2ca80390a66029c3f282bb0146333c02d8495195e1fd2053c5330b2e16542168431095e1fd424a83c3199e1cbc15a87930fb2296445b86570ff5028e03884310ff201b43f48533007234d415d87f516f61f3c02e87c3007e022c02b86b90cb2063c3fd8b2b0fb1017626483a717d224a420d80bb086201940bd8ccb022e2a7c54985090cee16bc27b812b04ee2fca01fc43102a6) (q (ReplayFast.packedGroup 6 0x21746f5805a803310b400c88730a7a0fbc1f483fd074e10c443684ad099232544258db50d12289c283801b076a2174201805b1b62265c0b98815103e13dc0678037055e121405485c50ade2e3c61a401b885a00644398db5074e21b42648c9510962dec41d82ff095a289c09b8b190d1214f42ed87410ede1d2c39f85130dce0ff41db84b1168a224405083a1001a14d42098523052e0bac418802d0aa636ac6d18b37031e018c2ce86dd13be1ba4479871b03ce099c0eb8376803310c4204840100b6324c42e4017800e10b43a58727073e004c1fe843110ea005c42e801910e61024202805b074a21b200cc007085a004c43a874b0e4e0e7c00b801910620ff442e8891102a121c067873f07d60fbc1f483a7086215dc29f801b10da104c26484ab074200040018a9311ca21dc2d78773085a205401a82bf090e033c28f802b0c7e19643208a510a22141c42b8879026e13c412080f70f8a210c361819f161900ae29185270b3a10b440a8487019e232443c86770a22141c09b84f101ee1f1407286c30d3e03441968851052a09c4149401b800e004c1fe8891102a20c401a82bf07d60e9c218840700b6017c023806d0896113c65a80150ab215740cd88771076195c00d81510d36285a00dc263000e10c4009840700b600d428986bf103e02c403080f510ae268c38c8b8c803310b41fe885d1122205424380cf0e821dbc3a4879d07d60fa41d38431035e0284026854710da0f441e58405080e112c22785270a3e21cc29c805b196a1b2c4d28a4700be23742a9855910760a5c31f8015193e212c43b88cb031a04dc1c685a11a6e0c342db88570f1a248c4a088f30e32180c13382f106f5005e21683eb07de0fa41fe83a708620edc241840108060ffc1da887300b621b402f8caf15262dc440a8877019e005c418854104a6011446e8cc912d62dbc425881f10ae069c2d089eb04dd005e2168815006e033c2418533075e1cac39780d10d4629f44698851033a210c2da85b70ae2022c12188790b0a2fac1b7863501ca0bba009c0070862004c00b8019085a0ec43a5887310ea1c9c1cf801b076a2174241852d14aa1cac397888f0e621a843be86e3007620c42a8803900e6014402a87c5102a0afc3db88430116137422f83f709ce17ac01588790c7e06841b9857516d22142045c42d08ca03442da85b710a22b0443c4073876210b400f80d708c21ab442885630ad2159442189a910f1015605d80390f2614b4241842d074e10c402887c500aa137426f845f10da13244948be902de1674285863f0bc5015601c852d09060ec421684650b6a16ec42880db00aa285402d804312a2215c3318d2e80ab158c1fc809b0a5101461d8807b09d200ac23286ad033a16d44cd403b803210b443a887300362174241852d14aa223c3be872f0eba1cac1d384310076205405d80490d9620ec039805100aa215c0198663110a089402d88430b02017c30d83f5168221b46ba87c480e7012421680d501ae11843e28851145604dc0b78b3510d9015621683a701760124365883b035e120c2968a55111e1df4397875d0e56144c34b83b100a2215c3318885078a08940d28d69122d014602480bb085a2e0443684df189e2cd42dd813710a228ac3e28aa7027e207a01dc1af085a21d400d885d090614b452a888f0efa1ad439786c90d421cac2898697076210c40678037007621b42648055089e01cc42b896b00b601c4015805109ba13a41fa84e70f8a21e40ba83610cf6143463583d70116086c3638917029a195440f84d910ed022e33d819d035e144c34b8843034a08e42ba8dfb072a07f431c814d05f2207c1a8860680e7198c15e89fd110a03dc02d8843026e050c02f804500bb28943e24055899200dc0678483076210b41d3843100aa215c5018c2d0b3a2e9440f4055806e033c0d7842d0a261a5c1d8896b00b601c4015805109d2139c3e2891310f1014629684830762034450a8569034900ee216801b10ba00dc0748875090614b452a872f0eba0ec41d3843109f2137c3b08b350976224c42b8dbf1b7a12fc59380c117ae32aa00dc42d10ea0ec41d384310036016c02f8047083201b4498889108f6112c227886d102a0f9c00a84df0cc2033c01d88310d96065c41d884b056e015402888571b820bfc50f8b3480a3011c216805112d2214409b85bb130501563308047085a081c11280a510ae04dc02889830b76214201dc18d0aa6033c21682bf006a14bc61d893511962144103822b044208542db88571076210c43c81eb03560d5c2ba81fc803710b443a83a700e2006c40a80bb1122012c25983d3082a0f540c6886d196e11fc330859d007620c4297822d0062236c47182970da500ee21688750cc2137c03886cb032e20ec42585af044e00ec42b898102be0ac4591403b885a0b8c4e78105103e04dc6bc8b34803701c41d8842d019e121c017801b10620284026854710da19846c3815b1896215c47185bb040e2344428401b805e033c03883b1085a0e9c15f852f045a272456e819f034221b44218851099212ac1d084150002000c5b884570aa616744ae863f0c92198c32a887910ae21dc1ad85d30aea185c31a4019874e10c443587f70ff2166c2ca859700321efc00d80550f960afc01a80730a5e1fa4036805b045a00ec24c87f509920e8420a805d0002) (ReplayFast.packedGroup 6 0x151411881e2851709a40168be1006e07b209dc1a102750a26364875d1ad90a1e1d182690766175c2538c0301be0b340258aad0a3626c2142c08301ae01a2141c5ad1265004609b80890292059403684a70021018e031817a85032d3c09a427f83c60afc0f9427d82de0aa40f9427b815a0adc07a42798a863842105c033005e082a13bcae104d107960f282688443068415380cd037606e407a8221015a064213ac54504610766134843105b22f92005c1d9062a002a0e9c07d00e2074a139c273082e107c0fb427382a610640b5427180fa29f2136cc3d0481009e24684c3015613f43ae875b0e72268c01380f084d70b3c525425987fe0eb40388033141508362b58349041a138412c4269946e001a133c0cd054e10ea132c02f13fd0986344811884bb034c0d089c884b7138c0a4840709f909660d185b917b207ea086c0cd03460ccc21d8d030d920fcc4f0410b96a22e82068c0d10216043212bc49512b10956331888481d705043678cfa809f003402780ea8277034c09d89c284971a2403f801913ed030633880c10ae603145fe4047808e0ecc1d18768841f02b414e80f4827b04f4662820e824b151c02685d703520b2c19c4041824a0102124c125103509060928846847f04944114237824a2072108c1251081083e092885a841704944084209824a2062102c1251059080e0928860840304943ff41fd824a20220fbc125100907ce092883083df049440541ed824a21720f5c12510d907a6092885683cf049429b41e3824a20520f0c12510e9077e092885483bb049443941d7824a21320e9c125100107460928842839f049442241c9824a20fa0e2c1251069070e09288788383049443241bf824a21c20dec12510fd06d609288688367049441b41ad824a209a0d2c1251075066e092883c8333049440f418f824a203a0c5c12510410606092888082fb0494431417b824a21da0bcc12510f905d60928daa82e704944294171824a20aa0b7c12510a105b6092884e82d704944064169824a200a0b3c1251b8105960928dbe82c7049440b4161824a20ca0aac1251051054e092885e829b0494424413f824a21ea09ec12510dd04d6092884a826704942174131824a1d0a097c1250e8104b609285128257049439d4129824a1d2a093c3230c3d04962158006824737843e2411d823a2bba090c24b0f89046e58887c4823325543e2411795361f1208acbf50f89044e48787c4821f17543e2410b982a1f12084ca7f0f89041e5d887c4820b2eac3e240ff86a61f1207dcb990f8903ae4bb87c481cf2d043e240e596c21f12071c1230f8903861ae87c481bb05943e240db82ea1f1206bc0e10f8903561ac87c481a304c43e240cf82521f12062c4f30f89021e08e80868107047404140c3826a1f12060c3730f8902f60b887c4817705a43e240b786c21f1200dc0450035029e2a08ac8814b1a2c29e8db881470944033855d032a07740fa8a53070e2d7a050c15b027902660c384a3195227da04ac05f083e26bc0b88c9e81230954485408f85c2337a040c2070101023620b80728117296c3e2400980121f12040c03909220ae469680251112377a03fc4ef0f8901e602f804512e606145cc823b15dd01ce1d98547009a0252037c1670f8901b606e87c480c7122c69b40618a96364202dc17f0d49002e0f7800b03e501660c2879a80ab00d415c815d1bce225c21d405380ce010c20f824d16522252028c8ed153900fe3e2824301022c1201dc56f179900ae29780350da9006e12389be8027057c009401982de1f1200bc0390a6608ca009c06f042e024a006c16b0f89001e0038431074e004c1fe801710d616542cb859900321fe401587e911221efc01f80510fee00ec3e7800d0fca006c02d840702b21fd405083a10f9600045498b710ff6154c18386590e2e28a200dc3a7086201b423d844b196a154c2ac801b0ff500ee21880510fee00ac3f483fd074e2dec033855d0fea0f9c203844b00da016a006c43100a21fdc01587e9074e014c02d84070fea13241d0868f00020034549803a80a710c402887f700561fa41fe83a700be01b45be844b00760f9a028c43100561fa41fe8409080a01e402d403b87c2077c21883fd00561fa444887bf00321fe443583ed07d60fbc1f487fb0ac214fc01d80510c7e195c3208db90fea1ff43e984ab01420e9448984cd0f96016c3e287c3033e01fa028c53f07c2154c218886b11221efc01f85990b2e16541d3860f0f4e1e943cf88bb1246226c2f3862708f612643fe806d07a227ec3fa867900b600b43e589dd099a087c09b8ac50f8500ee218830d06221f643e188e700c21fd4203805a805710c400c87f910d616642cb859507da0fac1fe83a70802100c1ff87f700b61fd402f8caf09922dec5498b710f7e1f3c3fd85530936006c3f2896b04aa0624561835f0f9613c429982bf13d21ff200dc307057a19645734019886221ac1fe80190fd2100420183ff0fee016c3fa8b5709921a243f2805901321f2a00cc43110d616542cd83fd074e23fc6f585430eca22441e8805b0a3e000c0268409080e26543e587f70fea1fec25b84c9192a1a2458c8b7b0f020a5c17587d90a0e29443f287cf0aa6063c186820704ae099c02986fd0c8e1bac3fe81e709e2074c0418b66802f004c0038431085a005c00c83ff080e)))) (q (q (ReplayFast.packedGroup 6 0x334c5be827f1a7205ea005c26903de00a41038213043e07440d285710aba002c015828501d900ae014821f034a019c103800103da0eb40028533000e123c01c801103d60ffc1e187310dc61cbc3c9812d0dae06bc0b7827d034206e40c681910642018a014c07104d200040f683ad000a14cc003848f007200440f583ff07861cc4371888f0d6a1a8409486c108b238246e98ad903c605240b780d90bae026c082401184d200040f68039000a14cc003848f075a004470680910d1e106c58581ef15ee0664038840318160694447821f00ae2c6a008c269086200040f68039000a14cc003848f075a10041e187310dc60044235818702de2b5c56c822d03dd0046134800103da0eb40028533000e123c01c840107861cc4371872f0f261b2409686d7035e078c13f8221005625240b781d102f61a1c0f78af319f6383c03f80d701fe01a2000c007035e001413483b3074600440f58d0119fa2bec20a849f03c609fc0f78e0d16ba0f2401a8071081208b40008b731506383a008c3a3000e001413484310022383445580470a7e105c1e381e303de05940ba81c3006a192c270843680230014003848b04d2198401483f51c2600b46ea81ef006208b44708437018a0042016c0290ad2074400285db000e366420281e3006a362c09b8e0102c900a600286610bb6001c6cc8405035e00a40f1827f006a362c09b81651c02359c0e88207033e2582014c0050bb6001c1348d99035e0a1c6ea816f04fa35940f7402798fe09a2002c1e1013200f401481eb000a15dc088400583ca078c0f68007009601dc13485cb07662bd42a188ff155609e41fe800514e609ac14b82db022200b401381ef014a193c0e14027891a0714100817102aa1384327815b019a02b44d0400584d20ecc13c83d507fa2f840018aab15ea012c03b8007005a18fc00280b1038a0804270856500e2056c21b8027044e08240d6806f063d02c60f780a582b608b421b80a189c2070a002c6810c7e09a41d9827907fa2f8400283dd07be2bd4246802d023e06f40b5817909c2056c50284370eb6081c10f89a3033631a40f881f503b6075a025c111000e0794016826903a207b40f183b315ea150c47f8aab03de05940f980a104361ad44d1826702de09ac08d863f09ba10da014c00703c202640f581e1007a00a402581d1014a383203bc0e104d203142ba8d2a809709a41ff81e1007a012c2488029075a00b403e81dd0242070c270856b0e721c84356875d0d761cac50283c302f6079c5be807703dd012e0f281e2805307940f1814104d210041d6802d0b96125c02580f10a623604395872f0e621bb4364875d0dc603540b780cd054e068461e86a3005203d40dd83f7026e054410381130162110427d863f0c9e0e5c07080b7048102c61348459025602c2089c0ad000d0356134811301ae0354147819d035604f4096813503a21b5c12f807d042a15a40ef81f9036e07540c8413d85661edc0e840f181e207cc02582690b9605bc079c2690352044a078c04b0282125c1d6802d019a001c0f9854516be074461e86b10d860284107828103dd012e17281f3059e05bc0a08d810e5e1b2416d8497005a0334003820f026900f60f0809901e2012c0f681e303d603cc1348c67086204f40c483ad000e12240f981ef0a62302c453803c827b0b9c134802d03b2375c295800707fe0eb424483c30e5e1d746b98e0e809709a45f0804b03c503ce134843104e903c6134843100f6078404c802d01e207ac271814501e6047c202813d10b20814144854505ca22ec5af8211010e02842b481f7004e093c0228ddb046d04f61348431013203c40f58405005a172c1d98af517c2150c47f8aab07be0f74002882f04020a2445d8777040e089c0da81ac823f047c13481531556058208fc269198a1a2c10282e50a41044613481dd198a07b2079c1e1013203c40f5802d075a125c1ff811101e60a2439781e7078503ce1348431105e03cc4334111800e026407881eb07fe0eb4271807b005a0a2439c81f30ad215141728b5f03a103c6078813d04d200b422c814102660ffc24b83ad019601ec14488bb0e5e1aa41e181ef03621dda078c09903d603c409e83ad00f600b424b83ff09c6001c144872f0e720f0c2b181dd0a56107c56740f1827a032c134807b005a11642008141092e138c0a28d810e561cbc48186c90eba0a2408f87a301e213f409582b3022202c635e80b0828302640f5413d827a37ac0f6413d84d2050409e81f7198a05aa09ec13d005a09a42188407046221640a982890a7a1a2c45d8db900ee0842118c2690862101c01685cb07662f842a18cc511fe0f7c1ee800510ce0a2445d8777040e087c0cd81b583ea0c8418c82770b660e1c2fa413d813204f41344141813200b40f7840900f605041168093117604e6003828903d502661348cbf03da09a4480868d04622c642e58dff070600b404c81e3027207cc1d681b5092207740f781c30a62354a0dac269086201ec4038867036a102411681410aca13ac478423184d2036c03f89f6827309a465f81ed04d22c64218813903133834433413984d20eb4346841d1202062428784dd005a02641c181e30232032c03d89150802001c0cc8e13092202ac09c8c5a81331a3413482e7013100b6134802d17c207b4118803903e508c614582690862) (q (ReplayFast.packedGroup 6 0x694004855512ad00461d68269000e01c40198b6d111e1ad454e80090125000e1348ab303da10042a284a1002a004402487670006348c3cd80b90ce607bc09b8019133a070c0198dc4802b08bc02081ee8023001c1348ab303da078c01b8491005e12842a28401007604d4056801103de01c40ac8ae88023001c1348135156607b40f1803709220eb421a804500be002c01381a50332031c17f8aa3029e1b2439783bd0736110c00a818d002100ee0038269156607b401b802f094215142e58401032e0b7c53a8cd90c7e19fc70981c302f600ec0f78045004e2314378819903a205bc0a7807d021900ee0038269156607b401b8491075a01c40ac88f10d6e0e042758ba705fa0664268806501762b42017c269094215142e585db000e2acc0f683ad02621e1c200843508520a5c53a8cd90bf618fc33f8e13038616cc0bd8197005e078c01b82a302de17040d488c7149e011410381ef00e20564478809309d61ac435d88bb01ae045c44d87850e360a4c0e8857f065a3534305837c805f001c21a82690b96151414b8a750cfe12842fd85b3032e098c66c81c30bb604b43878ab303da06bc07480491a461e6c1608c5503de04dc00c80d3040e00cc03a402780ca13441348045083a05fc02d809d1936142200dc021003609a4003803b03d600f40a9813f009a151c03980270cca0ff4139816302be01c401782bd1a0a004c04981cf040e088c0d381cb032a066a01ec00704d2101433381ed03c232f401381ef02ca078c117802f04ca0af4682403b83d600ec003802100360ffc0ee81e103c614b401b89208077001c010801b007607ac706800704d20ffc16881a917360cb406f85d7075a199c0f0803d03a2045c1b78e13188100f629683ad000e01f410c82550ad21de467c86ed1bc900ee0f580070042006c706800707fe122433381e102de14b41528aa103de017c01d844304ae250c3c980e70efe22140e8403b800e078413483ff09120eb41dd8c830e5e28e421f875d026a22bc09b879a804300040f4401b800207ac0f48007007638341348aab03da000400384890a8a07bc022801b07ea15a40e881a7118a08ec0cb8195149e04d40d2829705d20bfc0b380208037000413485450082001c24483ad0cce1014620804f03c6059c01b803d0de61c7402581d100fa015c00d819d035207ec199816e80af01f4003829705a604340b7401b808a006c0e681a5032e338c09a404b80be011400381a70476017452780dd052e336c0cc4041808a086411281d1034a0654462403d89121cc43af8cf5077900ee0038e0d080e057c003822f0cce00ec24480331ba61aec66e88c10e8900ee1348aab03d9000e00384350b9615143b38003097100b60cc815703d500ae16f85c6805301140cb879b05ba025c0e34021880a199c1128bac802302a4445826e8017011402f8247032a23145b7400580be01141298b6e800719fc2d9400184d2000422c8132800300040f98003012a07bc001803b01de05bc0e18071000609440028021055603340058011069613ac075400b801607aa010c00b000600a4290868f03d5004613480db1a95002e001809503de000c04a854100162d7c0e985210c7e00ec05180ef000a06940b781c3041a0742005c00b00060254010803b002200a617181e280430ffc20381f6802303a4002848b000603bc04a800b002218fc0b781ed02ca00840208b508043059430481c28023002c001809500422d2c529856303a6004436481ed075a028439c402181d2082c01b81f68023000c04a852105ae0a5c077816f000a122c066820f01ee056c0b4400380063832005c00304d2002c0468e0c801700040f94003800207cc01080050bb609a4218800b169e065c16b8003000e00440f781a5005e124c0388409044e2dcc707806511ce02fc67081eb0b5a198426d88e1020d002e0088029005600142968409075a302439787930d9203a4005802f004209a422c8007026204d413d87870b46033461c85ed0c92170a015c011005200bc20480050bb609a421885b10042001c094813503da1c9c2d180ad07660e8c5598547009a15241ce81eb079a2bac1ea83d70892056c3b184671c1e228c27180ff024e05ea014c02904d207bc65e81ec805300440748021000a0eb42968401006e002c1e1872f0f26001c09a81ef0b4625ac61881ea802309a40f1804905c600440f78ce70306003c48f4011800a001c134802703da123c29683ad05c6004411a816f011200cc5b680830e5607fc60081d080430004002826903e6008409a82b7053e078c11a816e8043000413481f3000e00145a7800303de069401081e30092009c3cd80b503da061c0cc852d091e09640f5402184d200040f98b4f03de000c0d282270812001c14b80050556124c0b785d701e604943bb81ed0d6a0eb4296888f16d9000e00285db04d210c40c9802100060a0a010c2450649002e00282690862123c005401184d200840368bb308ce01246f8800f0166339c0e380d104720212005c49b102500060d78005000e00040f683ad091e14cc01c801103d60ffc1e1872f0f26002c706892d026a00ac0f7822d005100ae3c986c904d207ac003800500be0b640f1827f027233cc4a480bd1c1e05ec05f8aa8801700040f683ad000a14cc003848f007200440f583ff07861cbc3c981af0016) (ReplayFast.packedGroup 6 0x66000800300d6081c003848f03d20aec1d6803902621e1c21483c3145e1cac397819f03421e4c0e882430fce07746c285c31931004e0008003000e123c0f482bb075a00e427c83ff0e5a0f0c09b802d0e5e1e4c3cc8bb502f604d426d8326801300040018007146e07b41d6803903d212a4010800907fe12241e1872f0eba004c0ee86670ab6362457f801903dd004e000800307fe00e41d6800709120f0c39886e3111e1ad4397875d03d2003c00980af03dd004e0008003000e28dc2e584a903d2107c009817b0ab219f42c485fd0ae20a5c11981d08027000427c8007146e07a432f801b1b12022c016400f8002000c0f48229043a07bc0d2855d00a500260018007146e172c25481ed075a00e421a81eb00121a24047841b19be28f41258015052e05bc03d85b3001e0972004c0010006001c51b81e903da07740f58039075a08ac200801303de10e444786b50012374a010c0010006001c51b84a903d214f401085cb0a3207ac0f681dd021200e41d6822b0802004c0f78d410871004e0008003000e28dc0f4822b007210740c28adf16ee070c0bd8647002500860008003000e28dc0f481ed03ba00e41d683ff09120f0c333855b0e5e07bc3ae8d8915fe00660458e0e802b14f44f84013875a10042b28cf880132a74004400f8ab2081c5324003800607ca006c4a90115002e2508260800b009449340038042001401982bd03c2002c0028297000609a466f81ea80170014010803305460abc15e8297000e09a4001808d0a8212340ae800b040605340b681970032004c0d48c5702fa293c0fb84c1040e101c13288b11715002e019802102ba001c2468005052e09a401b83ff001606a4006875d05122e8408781c2801b000c00282970a82002c0d48a4f04a6081c019802102ba22ec13281ee801700cc0108005054605ba002c00d03c6005400281eb007605ea002c00f000a00840ac80290446000c20d800b117215740d2400b801e001401081590052085c0e84005804e000c0058a53000a07ba005c003004e106c00a80210a8218fc33b81ef02f6070c022805f04a6327c04f800b01ca04dc03581a5019613ac19e88fa804f009c31f81eb001e00dc0038491002a008400183ff02ba00ec66d8b51031e062c6c48045083e094c0914027801e001c24880210006009c017805f083e327c09b81eb07fe042a013c015000600ac01d81fd004e06fa01dc00f000e124401083ff02ba2d4400d402b8006063c0c08027883e360a00dc65f0c410056006802b03de003c0198015006e001c24880210006056401482070446085c00d863f0cfa1a0c33581eb19b6009a019c00d03c500ae00185590a8225d43418032802b003c0068021000e12440158033002a00bc0ac810b03d500be01081fd02ba00ba019c0030ab209a40468541008a017c20f8253193e027c62f89751172021c06780e30a3e147433e84bd08f100be00780070922008400a810b03f900ae00780030ab209a42a0841b16261a0c09b8975111a081c0f78029806e001c24883ad080635846e9401985be000c13485a700c1004e0108269000602342a086650ca6197c10181c1005605f2007c269000602340f6400d84d2000c04681ed00920084001800d083622640178029004200bc0068013001e051c13484030066000c024841b1132307c2a08a9d11761c6c01e803b149e0a5c1688018807b09a40178403006600840068013001e2a7445d871b028e000c024841b1132307c2518bed156a0a5c00cc16f00820cd44af8a52801f09a42518003083601242a080fb003201b41f080fd0b1a003c4c34013800e09a40178403006601c400680130006012420d8899183e128c0108207047a021401e829705a2012c020807f001201b406189f701260cb431f89888083100c0198071075a00840a380411539012e01e82d1052e000c11e820704d200bc201803300e20124006841b1132307c1d681370032024c020c6b111761c6c0b780d30d46008419a81a306ee092418281b2807b000c11e820704d200bc201803300e2003425183ad009200842a0803d039a003c48f8101026e0064064847701be024c03a8af10d6209b40b9403d84d200bc201803300e2003425183ad009200840ce803b02060324028806c807706a40ce802f080600cc038800d075a04dc00c80930d621a8c069816e805f00340f780138006094c4b9400d801a07bc0f580490042001c00185410066057c00981c30ca6138421b82170446074470381a4802700840f5815f000e12240068015009209a40018541147607843328013116622bc0e8875d034e08f445d81cb1ba60654014c2230349004e010815f0066001c2448003098210f40bd8cdd0cd6004c52981d0804f0004001823f0d220ca40e4401b800615045298a510ade090200ac40307fe07f2006c04904d2000c02f841f04a6328c44a809f001a05dc52980a7005218fc14b82d1002a0ffc0f540158042001c0f58199026a05bc24484e31279000e000800303d100460a3800880070004003826900362acc70681ed075a000c0f086630a5a00440f186df006e2c04103822f028607bc02280e480230044103822f12e607ba008c269094601240038ab303da000c0f0852d0cc6123c200801103de017c20e802700b201e44b98185033204d4267823b048e047418082b102f6))) (q (q (ReplayFast.packedGroup 5 0x4439781c300fa01ec00f83bd0ca6074408a843d00aa078a006c001000e28dc0f5800903de07a40b3814b001a00b2008c0010006001c00481ef000a37ac0f6853103ba107c24483ff075a00e429581e90eba1d6439789d3077a110c21e80130386138432987390ac615ac0e882430b22163433e85530aba00440bd40138002000c003800903de37ac0f683ff00720eb4244875d0e5e0ef421e84430eb2274c002853103ba107c29581e90ce215bc45e8a510b1205ec12685530cbe004630a81a480170004002852b000e07a400d8ba1002d00260008003000e28dc2e585db000a07a401880710452101c0af89ff0d621ad435d86ed111e230400481ed075a14c424483bd03ba006c5d0843d02f6070c12d84fd0cfa15bc06280c10c760fd40e8832d033e07ea004c0010006101c0038a3703d208a40388031000a14ac097876f076e0e8c1d985351806199c62c81e2800b00040018007146e07a421a8009001607bc00281e1003a33140f5855b03b900160008003000e28dc0f4800b03de08a4018800907660aec00881eb082a340470281e303ba056424986630812341c68d88bb000900460018001000e07a415d800b03de08a4018815f173a33aa005c001000600240038a3703d237ac67e8dd5008e07840f581e303ba0aec0b38035080a111a004c0010006001c0f481ed0012078c15c8491002207bc00981e1001607ac1ff81670dc22d440ee801b174214f420f801782f622f40e1400b8002000c0038a37002607840f481ed0012078c248801103de0ae41d68039083a002c0ee822b080228bc1e1819f111e07443be836913ea070a005c0010006001c51b81e903da00240f18491002207bc20e801303c224042e582b9075a00e466f80150d12002c661859d122a01ec0a180cb034a06644d68d0301561bfc0d089e502de0b2409a40138002000c0038a3703d207b400481e3092200440f7805f002607ac20e80190802077400b863f0c9a196448a81c302f606642b785591526053c2c7839b0101005e0008003000e07b400c840103ba07a400481e3092200440f7805f002607ac15c83ad00722c043728143002e00fc0e840198002000c0038a3703da07a400481e3092200440f7805f002607ac15c83ad00720f0c39786c90f262a8c3cc8e0f02f624540bf8b130c7e19b40ee8e1304562fc2008c003057208a42018d5e801300040018007146e07b40f4800903c20aec247801903de08a42018aa1004600440f5401980060004003848f146e07a415d805f0086004c0f5841d030a25cc60f809d040e066400c840103ba331c4668b13048606940e1817b03a20c14326859f1169) (ReplayFast.packedGroup 3 0xe4480852b001e092c6438a67001601ec0cc816f002207ba009c001000600240038a37000a10d400e81ed0a62077466f82970d120eb401c89010a5607a400681ef00e208a404986b51346223c1de844501f2078c1258c8714ce06640b780118276000a006c001000600240038a37000a10d400e81ed0a62077466f82970d12106c1d6890103d2046448a807b0332002c0f18aa301961b0c138890303a237641b481c28017000c0048007146e172c4808005086a00740f6853103ba005420d808f030a2ddc2d940098002000c002800703d207ac00481ef1bd607b401c83ad0a620ffc24481dd083e0034005875d0026)) (q (ReplayFast.packedGroup 2 0xc0008a37086a07a4002800903c2366429981dd03da2bec02388ab03d607bc0f18665006201c4114840718b100260028007086a002400e81ed0016100c1dc800d03dd002e0008007086a002400e81ed03d2002c0f18491001a004c0ac81ee8017000c0048007146e001421a801d03da14c40ee8689075a) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24500 : (runProg 6 (evenMask 217) (s24500,get4 s24500 0) p24500).2 = 0 := by rfl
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1832 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38] (by decide))
  have Z1912 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2088 := (m.upC 40 0 [41, 56] (by decide))
  have Z2092 := (m.upC 40 0 [42, 56] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z4681 := (m.outerC [7, 41, 49] (by decide))
  have Z4688 := (m.outerC [7, 42, 49] (by decide))
  have Z4891 := (m.outerC [11, 41, 49] (by decide))
  have Z4898 := (m.outerC [11, 42, 49] (by decide))
  have Z5081 := (m.outerC [13, 41, 49] (by decide))
  have Z5088 := (m.outerC [13, 42, 49] (by decide))
  have Z5252 := (m.outerC [14, 41, 49] (by decide))
  have Z5259 := (m.outerC [14, 42, 49] (by decide))
  have Z5405 := (m.outerC [19, 41, 49] (by decide))
  have Z5412 := (m.outerC [19, 42, 49] (by decide))
  have Z5541 := (m.outerC [21, 41, 49] (by decide))
  have Z5548 := (m.outerC [21, 42, 49] (by decide))
  have Z5661 := (m.outerC [22, 41, 49] (by decide))
  have Z5668 := (m.outerC [22, 42, 49] (by decide))
  have Z5728 := (m.outerC [25, 31, 49] (by decide))
  have Z5766 := (m.outerC [25, 41, 49] (by decide))
  have Z5773 := (m.outerC [25, 42, 49] (by decide))
  have Z5857 := (m.outerC [26, 41, 49] (by decide))
  have Z5864 := (m.outerC [26, 42, 49] (by decide))
  have Z5935 := (m.outerC [28, 41, 49] (by decide))
  have Z5942 := (m.outerC [28, 42, 49] (by decide))
  have Z6001 := (m.outerC [31, 41, 49] (by decide))
  have Z6008 := (m.outerC [31, 42, 49] (by decide))
  have Z6056 := (m.outerC [35, 41, 49] (by decide))
  have Z6063 := (m.outerC [35, 42, 49] (by decide))
  have Z6178 := (m.outerC [41, 47, 49] (by decide))
  have Z6185 := (m.outerC [41, 49, 55] (by decide))
  have Z6186 := (m.outerC [41, 49, 59] (by decide))
  have Z6187 := (m.outerC [41, 49, 61] (by decide))
  have Z6188 := (m.outerC [41, 49, 62] (by decide))
  have Z6199 := (m.outerC [42, 47, 49] (by decide))
  have Z6206 := (m.outerC [42, 49, 55] (by decide))
  have Z6207 := (m.outerC [42, 49, 59] (by decide))
  have Z6208 := (m.outerC [42, 49, 61] (by decide))
  have Z6209 := (m.outerC [42, 49, 62] (by decide))
  have Z6305 := (m.outerC [7, 19] (by decide))
  have Z6307 := (m.outerC [7, 22] (by decide))
  have Z6308 := (m.outerC [7, 25] (by decide))
  have Z6312 := (m.outerC [7, 35] (by decide))
  have Z6315 := (m.outerC [7, 41] (by decide))
  have Z6317 := (m.outerC [7, 47] (by decide))
  have Z6318 := (m.outerC [7, 49] (by decide))
  have Z6320 := (m.outerC [7, 55] (by decide))
  have Z6322 := (m.outerC [7, 61] (by decide))
  have Z6333 := (m.outerC [11, 35] (by decide))
  have Z6336 := (m.outerC [11, 41] (by decide))
  have Z6339 := (m.outerC [11, 49] (by decide))
  have Z6341 := (m.outerC [11, 55] (by decide))
  have Z6346 := (m.outerC [13, 19] (by decide))
  have Z6348 := (m.outerC [13, 22] (by decide))
  have Z6353 := (m.outerC [13, 35] (by decide))
  have Z6359 := (m.outerC [13, 49] (by decide))
  have Z6363 := (m.outerC [13, 61] (by decide))
  have Z6364 := (m.outerC [13, 62] (by decide))
  have Z6378 := (m.outerC [14, 49] (by decide))
  have Z6384 := (m.outerC [19, 21] (by decide))
  have Z6386 := (m.outerC [19, 25] (by decide))
  have Z6387 := (m.outerC [19, 26] (by decide))
  have Z6390 := (m.outerC [19, 35] (by decide))
  have Z6393 := (m.outerC [19, 41] (by decide))
  have Z6396 := (m.outerC [19, 49] (by decide))
  have Z6398 := (m.outerC [19, 55] (by decide))
  have Z6401 := (m.outerC [19, 62] (by decide))
  have Z6402 := (m.outerC [21, 22] (by decide))
  have Z6410 := (m.outerC [21, 41] (by decide))
  have Z6413 := (m.outerC [21, 49] (by decide))
  have Z6415 := (m.outerC [21, 55] (by decide))
  have Z6418 := (m.outerC [21, 62] (by decide))
  have Z6423 := (m.outerC [22, 35] (by decide))
  have Z6429 := (m.outerC [22, 49] (by decide))
  have Z6431 := (m.outerC [22, 55] (by decide))
  have Z6434 := (m.outerC [22, 62] (by decide))
  have Z6438 := (m.outerC [25, 35] (by decide))
  have Z6444 := (m.outerC [25, 49] (by decide))
  have Z6446 := (m.outerC [25, 55] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6458 := (m.outerC [26, 49] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6471 := (m.outerC [28, 49] (by decide))
  have Z6483 := (m.outerC [31, 49] (by decide))
  have Z6491 := (m.outerC [35, 41] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6494 := (m.outerC [35, 49] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6498 := (m.outerC [35, 61] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
  have Z6523 := (m.outerC [41, 55] (by decide))
  have Z6526 := (m.outerC [41, 62] (by decide))
  have Z6528 := (m.outerC [42, 49] (by decide))
  have Z6534 := (m.outerC [47, 49] (by decide))
  have Z6536 := (m.outerC [47, 55] (by decide))
  have Z6539 := (m.outerC [47, 62] (by decide))
  have Z6541 := (m.outerC [49, 55] (by decide))
  have Z6542 := (m.outerC [49, 59] (by decide))
  have Z6543 := (m.outerC [49, 61] (by decide))
  have Z6544 := (m.outerC [49, 62] (by decide))
  have Z6549 := (m.outerC [55, 59] (by decide))
  have Z6550 := (m.outerC [55, 61] (by decide))
  have Z6551 := (m.outerC [55, 62] (by decide))
  have Z6554 := (m.outerC [61, 62] (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u37 := Z1890
  have u101 := Z1891
  have u38 := (R u39 (R u37 Z1892 37) 39)
  have u69 := (R u102 (R u101 Z1912 101) 102)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u51 := (R u115 Z2575 115)
  have u33 := Z3893
  have u97 := Z3894
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have good : Claims4 f s24500 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1198,(R u39 Z2036 39),Z3105⟩,⟨⟨Z334,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z334,Z334⟩,Z1382,Z2230,Z3303⟩,⟨Z615,Z1531,Z2459,Z3570⟩,⟨Z819,Z1651,Z2865,Z3830⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,Z1214,Z2073,Z3209⟩,⟨Z403,Z1418,Z2255,Z3339⟩,⟨Z749,Z1560,(R u115 (R u113 Z2614 113) 115),Z3620⟩,⟨(R u3 Z944 3),(R u102 Z1768 102),Z2959,Z3874⟩⟩,⟨⟨⟨Z161,(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z161,Z161⟩,Z1236,(R u41 Z2124 41),Z3265⟩,⟨(R u66 Z503 66),Z1437,Z2341,Z3428⟩,⟨Z782,Z1584,(R u115 Z2661 115),Z3697⟩,⟨Z1020,Z1861,(R Z3023 u51 51),(R (R Z5081 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u102 Z288 102),(R u102 Z288 102)⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u41 Z2183 41),Z3281⟩,⟨Z557,Z1455,(R u39 Z2390 39),Z3512⟩,⟨Z799,Z1608,(R (R Z2782 u114 114) u117 117),Z3763⟩,⟨Z1102,(R u102 (R u101 Z1958 101) 102),Z3072,(R (R Z5942 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1202,(R u39 Z2040 39),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨Z353,Z1386,Z2234,Z3307⟩,⟨Z621,Z1535,Z2483,Z3577⟩,⟨Z823,Z1668,Z2887,Z3855⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,Z1218,(R u41 Z2085 41),Z3233⟩,⟨Z471,Z1422,Z2259,Z3345⟩,⟨Z759,Z1565,(R u115 Z2626 115),Z3641⟩,⟨(R u115 Z971 115),Z1784,Z2988,Z3878⟩⟩,⟨⟨⟨(R u66 Z181 66),(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z181 66),(R u66 Z181 66)⟩,Z1240,Z2143,Z3269⟩,⟨Z512,Z1443,(R u102 Z2366 102),Z3436⟩,⟨Z786,Z1590,Z2671,Z3719⟩,⟨Z1037,Z1885,Z3032,(R (R Z5405 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R (R (R (R (R (R (R (R (R (R Z6526 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u102 Z293 102),(R u102 Z293 102)⟩,Z1330,(R u105 Z2198 105),Z3291⟩,⟨Z565,Z1459,(R u39 Z2400 39),Z3528⟩,⟨Z807,Z1613,(R u39 Z2797 39),Z3771⟩,⟨Z1121,(R u39 (R u37 Z1978 37) 39),Z3076,(R (R Z6063 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1206,Z2050,Z3181⟩,⟨Z377,Z1410,Z2238,Z3313⟩,⟨Z678,Z1539,Z2487,Z3591⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z1673,Z2891,Z3861⟩⟩,⟨⟨⟨(R u3 Z147 3),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6396 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u3 Z147 3),(R u3 Z147 3)⟩,Z1228,(R u105 Z2101 105),Z3237⟩,⟨(R (R Z484 u2 2) u9 9),Z1426,Z2263,Z3392⟩,⟨Z772,Z1575,Z2647,Z3658⟩,⟨Z996,(R u39 (R u3 Z1802 3) 39),(R (R Z2996 u114 114) u121 121),Z3883⟩⟩,⟨⟨⟨Z186,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6458 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z186,Z186⟩,Z1245,(R u105 Z2149 105),Z3273⟩,⟨Z522,Z1447,(R u102 Z2370 102),Z3464⟩,⟨Z790,Z1600,(R Z2680 u114 114),Z3729⟩,⟨Z1041,Z1889,(R u115 Z3042 115),(R (R Z5661 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u39 (R u3 Z307 3) 39),(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u39 (R u3 Z307 3) 39),(R u39 (R u3 Z307 3) 39)⟩,Z1337,(R u105 Z2208 105),Z3295⟩,⟨Z587,Z1479,Z2418,Z3540⟩,⟨Z811,Z1617,(R u115 Z2820 115),Z3816⟩,⟨Z1144,(R u39 (R u37 Z1988 37) 39),Z3091,(R (R Z6187 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,Z1210,(R u102 Z2069 102),Z3194⟩,⟨Z396,Z1414,Z2242,Z3331⟩,⟨Z722,Z1556,(R u115 (R u113 Z2604 113) 115),Z3616⟩,⟨(R u66 Z926 66),Z1677,(R u49 (R u41 Z2910 41) 49),Z3866⟩⟩,⟨⟨⟨(R u3 Z151 3),(R (R (R (R (R (R (R (R (R (R (R Z6410 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z151 3),(R u3 Z151 3)⟩,Z1232,(R u41 Z2119 41),Z3261⟩,⟨(R u66 Z499 66),Z1430,Z2268,Z3397⟩,⟨Z778,Z1580,(R (R Z2651 u50 50) u51 51),Z3684⟩,⟨Z1013,Z1854,Z3006,(R (R Z4681 u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R (R (R (R (R (R (R (R (R Z6491 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,Z1251,Z2170,Z3277⟩,⟨(R Z535 u9 9),Z1451,Z2374,Z3506⟩,⟨Z794,Z1604,(R u102 Z2774 102),Z3759⟩,⟨Z1070,(R u102 (R u101 Z1954 101) 102),(R Z3048 u121 121),(R (R Z5773 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u3 Z317 3),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6544 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u3 Z317 3),(R u3 Z317 3)⟩,Z1348,Z2221,Z3299⟩,⟨Z591,Z1501,Z2435,Z3564⟩,⟨Z815,Z1647,Z2846,Z3826⟩,⟨Z1171,(R u39 (R u37 Z1993 37) 39),Z3101,(R (R Z6207 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1199,(R u39 Z2037 39),(R (R Z3131 u45 45) u53 53)⟩,⟨(R (R (R Z348 u67 67) u69 69) u103 103),Z1383,Z2231,Z3304⟩,⟨Z616,Z1532,Z2460,Z3572⟩,⟨Z820,Z1657,Z2866,Z3831⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,Z1215,Z2075,Z3210⟩,⟨Z404,Z1419,Z2256,Z3340⟩,⟨Z755,Z1561,(R u115 (R u113 Z2615 113) 115),Z3632⟩,⟨(R u3 Z953 3),(R u102 (R u66 Z1770 66) 102),Z2962,Z3875⟩⟩,⟨⟨⟨(R u66 Z178 66),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6429 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u66 Z178 66),(R u66 Z178 66)⟩,Z1237,(R u41 Z2125 41),Z3266⟩,⟨Z504,Z1440,Z2342,Z3432⟩,⟨Z783,Z1585,(R u115 Z2662 115),Z3703⟩,⟨Z1026,Z1862,(R Z3025 u51 51),(R (R Z5088 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z290 66),(R u66 Z290 66)⟩,Z1307,(R u41 Z2186 41),Z3282⟩,⟨(R (R Z559 u67 67) u73 73),Z1456,(R u39 Z2391 39),Z3514⟩,⟨Z804,Z1609,Z2787,Z3764⟩,⟨Z1114,(R u102 (R u101 Z1959 101) 102),Z3073,(R (R Z6001 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6318 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1203,Z2047,Z3167⟩,⟨Z374,Z1407,Z2235,Z3308⟩,⟨Z647,Z1536,Z2484,Z3578⟩,⟨Z828,Z1669,Z2888,Z3858⟩⟩,⟨⟨⟨(R u3 Z113 3),(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z113 3),(R u3 Z113 3)⟩,Z1219,(R u41 Z2088 41),Z3234⟩,⟨Z472,Z1423,Z2260,Z3347⟩,⟨Z763,Z1567,Z2628,Z3652⟩,⟨(R u115 Z980 115),(R u39 Z1789 39),Z2991,Z3880⟩⟩,⟨⟨⟨(R u66 Z182 66),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6444 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u66 Z182 66),(R u66 Z182 66)⟩,Z1242,(R u105 Z2144 105),Z3270⟩,⟨(R u3 Z517 3),Z1444,Z2367,Z3437⟩,⟨Z787,Z1591,Z2672,Z3721⟩,⟨Z1038,Z1886,(R u115 Z3033 115),(R (R Z5412 u50 50) u114 114)⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6528 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z300,Z300⟩,Z1331,(R u105 Z2199 105),Z3292⟩,⟨Z571,Z1460,(R u39 Z2402 39),Z3531⟩,⟨Z808,Z1614,(R u39 Z2807 39),Z3773⟩,⟨Z1128,(R u39 (R u37 Z1979 37) 39),Z3077,(R (R Z6178 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6336 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1207,(R Z2056 u38 38),Z3182⟩,⟨Z378,Z1411,Z2239,Z3314⟩,⟨Z683,Z1546,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z3613⟩,⟨Z920,Z1674,Z2892,Z3862⟩⟩,⟨⟨⟨(R u3 Z148 3),(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z148 3),(R u3 Z148 3)⟩,Z1229,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3258⟩,⟨(R u66 Z496 66),Z1427,Z2264,Z3393⟩,⟨Z773,Z1577,Z2648,Z3660⟩,⟨Z1010,(R u115 Z1818 115),(R (R Z2997 u114 114) u121 121),Z3884⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z192 u67 67),(R Z192 u67 67)⟩,Z1246,(R u105 Z2151 105),Z3274⟩,⟨(R u3 Z529 3),Z1448,Z2371,Z3465⟩,⟨Z791,Z1601,Z2734,Z3747⟩,⟨Z1042,(R u102 (R u101 Z1951 101) 102),(R u115 Z3043 115),(R (R Z5668 u50 50) u114 114)⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6541 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z308,Z308⟩,Z1340,(R u105 Z2209 105),Z3296⟩,⟨Z588,Z1491,Z2427,Z3542⟩,⟨Z812,Z1618,Z2822,Z3818⟩,⟨Z1145,(R u39 (R u37 Z1989 37) 39),Z3097,(R (R Z6188 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,Z1211,(R u102 Z2070 102),Z3195⟩,⟨Z400,Z1415,Z2243,Z3333⟩,⟨Z723,Z1557,(R u115 (R u113 Z2605 113) 115),Z3617⟩,⟨(R (R Z931 u81 81) u114 114),Z1731,(R u49 (R u41 Z2913 41) 49),Z3868⟩⟩,⟨⟨⟨Z158,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6413 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z158,Z158⟩,Z1233,(R u41 Z2121 41),Z3262⟩,⟨(R u66 Z500 66),Z1431,Z2274,Z3399⟩,⟨Z779,Z1581,(R (R Z2652 u50 50) u51 51),Z3686⟩,⟨Z1014,Z1858,Z3009,(R (R Z4688 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u66 Z284 66),(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z284 66),(R u66 Z284 66)⟩,(R (R Z1279 u9 9) u17 17),(R u41 Z2172 41),Z3278⟩,⟨Z544,Z1452,(R u102 Z2375 102),Z3508⟩,⟨Z795,Z1605,Z2775,Z3760⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R u102 (R u101 Z1955 101) 102),Z3052,(R (R Z5857 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u39 (R u3 Z318 3) 39),(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u39 (R u3 Z318 3) 39),(R u39 (R u3 Z318 3) 39)⟩,Z1349,Z2223,Z3300⟩,⟨Z612,Z1510,Z2456,Z3566⟩,⟨Z816,Z1648,Z2862,Z3827⟩,⟨Z1173,(R u39 Z2002 39),Z3102,(R (R Z6208 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1200,(R u39 Z2038 39),Z3135⟩,⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z1384,Z2232,Z3305⟩,⟨Z617,Z1533,Z2461,Z3574⟩,⟨Z821,Z1659,Z2877,Z3832⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6378 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,Z1216,Z2076,Z3211⟩,⟨Z405,Z1420,Z2257,Z3341⟩,⟨Z757,Z1563,(R u115 (R u113 Z2616 113) 115),Z3637⟩,⟨(R (R Z958 u17 17) u51 51),(R u66 Z1772 66),Z2984,Z3876⟩⟩,⟨⟨⟨(R u66 Z179 66),(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z179 66),(R u66 Z179 66)⟩,Z1238,(R u41 Z2126 41),Z3267⟩,⟨(R u66 Z505 66),Z1441,Z2345,Z3433⟩,⟨Z784,Z1588,(R u115 Z2663 115),Z3708⟩,⟨Z1032,Z1863,(R u115 Z3030 115),(R (R Z5252 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u102 (R u66 Z291 66) 102),(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u102 (R u66 Z291 66) 102),(R u102 (R u66 Z291 66) 102)⟩,Z1315,Z2195,Z3283⟩,⟨(R (R Z560 u67 67) u73 73),Z1457,Z2392,Z3515⟩,⟨Z805,Z1610,(R u39 Z2795 39),Z3765⟩,⟨Z1115,(R u102 (R u101 Z1960 101) 102),Z3074,(R (R Z6008 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1204,Z2048,Z3179⟩,⟨Z375,Z1408,Z2236,Z3309⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1537,Z2485,Z3579⟩,⟨Z883,Z1670,Z2889,Z3859⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z141,Z141⟩,Z1220,(R u41 Z2092 41),Z3235⟩,⟨Z475,Z1424,Z2261,Z3349⟩,⟨Z765,Z1572,Z2645,Z3654⟩,⟨(R (R Z983 u67 67) u81 81),(R u39 (R u3 Z1791 3) 39),(R (R Z2993 u114 114) u121 121),Z3881⟩⟩,⟨⟨⟨(R u66 Z183 66),(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z183 66),(R u66 Z183 66)⟩,Z1243,(R u105 Z2146 105),Z3271⟩,⟨(R u3 Z520 3),Z1445,Z2368,Z3439⟩,⟨Z788,Z1592,Z2673,Z3722⟩,⟨Z1039,Z1887,(R u115 Z3034 115),(R (R Z5541 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u3 Z305 3),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6534 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u3 Z305 3),(R u3 Z305 3)⟩,Z1332,(R u105 Z2200 105),Z3293⟩,⟨Z584,Z1461,Z2414,Z3536⟩,⟨Z809,Z1615,(R (R Z2809 u51 51) u53 53),Z3774⟩,⟨Z1136,(R u39 (R u37 Z1980 37) 39),Z3078,(R (R Z6185 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6339 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u66 Z87 66),(R u66 Z87 66)⟩,Z1208,(R u102 Z2067 102),Z3184⟩,⟨Z379,Z1412,Z2240,Z3316⟩,⟨Z718,Z1547,(R u115 (R u113 Z2602 113) 115),Z3614⟩,⟨(R u66 Z921 66),Z1675,(R u49 (R u41 Z2901 41) 49),Z3863⟩⟩,⟨⟨⟨(R u3 Z149 3),(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z149 3),(R u3 Z149 3)⟩,Z1230,Z2117,Z3259⟩,⟨Z497,Z1428,Z2265,Z3394⟩,⟨Z775,Z1578,(R (R Z2649 u50 50) u51 51),Z3680⟩,⟨Z1011,(R (R (R Z1832 u67 67) u97 97) u103 103),Z2999,Z3885⟩⟩,⟨⟨⟨Z247,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6471 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z247,Z247⟩,Z1247,(R u105 Z2153 105),Z3275⟩,⟨(R u3 Z530 3),Z1449,(R u102 Z2372 102),Z3472⟩,⟨Z792,Z1602,Z2749,Z3756⟩,⟨Z1044,(R u102 (R u101 Z1952 101) 102),Z3044,(R (R Z5728 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u39 Z309 39),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6542 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u39 Z309 39),(R u39 Z309 39)⟩,Z1343,(R u105 Z2210 105),Z3297⟩,⟨Z589,Z1497,(R (R Z2432 u103 103) u109 109),Z3543⟩,⟨Z813,Z1625,(R u115 Z2831 115),Z3820⟩,⟨Z1147,(R u39 (R u37 Z1991 37) 39),Z3099,(R (R Z6199 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,Z1212,(R u102 Z2071 102),Z3207⟩,⟨Z401,Z1416,Z2246,Z3335⟩,⟨Z724,Z1558,(R u115 (R u113 Z2612 113) 115),Z3618⟩,⟨Z936,(R (R (R (R Z1754 u2 2) u33 33) u38 38) u50 50),Z2946,Z3870⟩⟩,⟨⟨⟨Z159,(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z159,Z159⟩,Z1234,(R u41 Z2122 41),Z3263⟩,⟨Z501,Z1432,Z2275,Z3412⟩,⟨Z780,Z1582,(R u115 Z2659 115),Z3688⟩,⟨Z1015,Z1859,Z3018,(R (R Z4891 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u66 Z285 66),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6494 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u66 Z285 66),(R u66 Z285 66)⟩,(R (R Z1280 u9 9) u17 17),(R u41 Z2173 41),Z3279⟩,⟨Z545,Z1453,Z2382,Z3509⟩,⟨Z796,Z1606,(R u102 Z2776 102),Z3761⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u102 (R u101 Z1956 101) 102),Z3054,(R (R Z5864 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u39 (R u3 Z319 3) 39),(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u39 (R u3 Z319 3) 39),(R u39 (R u3 Z319 3) 39)⟩,Z1359,Z2228,Z3301⟩,⟨Z613,Z1519,Z2457,Z3568⟩,⟨Z817,Z1649,Z2863,Z3828⟩,⟨Z1196,Z2030,Z3103,(R (R Z6209 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6315 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1201,(R u39 Z2039 39),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z1385,Z2233,Z3306⟩,⟨Z618,Z1534,Z2482,Z3575⟩,⟨Z822,Z1664,Z2881,Z3852⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,Z1217,(R Z2081 u103 103),Z3232⟩,⟨Z459,Z1421,Z2258,Z3343⟩,⟨Z758,Z1564,(R u115 (R u113 Z2617 113) 115),Z3639⟩,⟨(R u115 Z969 115),(R u102 (R u66 Z1775 66) 102),Z2985,Z3877⟩⟩,⟨⟨⟨(R u66 Z180 66),(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z180 66),(R u66 Z180 66)⟩,Z1239,(R u41 Z2127 41),Z3268⟩,⟨(R Z508 u73 73),Z1442,(R (R Z2354 u38 38) u45 45),Z3434⟩,⟨Z785,Z1589,(R u115 Z2664 115),Z3716⟩,⟨Z1036,Z1884,Z3031,(R (R Z5259 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u102 (R u66 Z292 66) 102),(R (R (R (R (R (R (R (R (R (R (R Z6523 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u102 (R u66 Z292 66) 102),(R u102 (R u66 Z292 66) 102)⟩,Z1329,(R u105 Z2197 105),Z3284⟩,⟨(R (R Z564 u67 67) u73 73),Z1458,(R u39 Z2399 39),Z3525⟩,⟨Z806,Z1611,Z2796,Z3767⟩,⟨Z1117,(R u102 Z1976 102),Z3075,(R (R Z6056 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1205,Z2049,Z3180⟩,⟨Z376,Z1409,Z2237,Z3310⟩,⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z1538,Z2486,Z3587⟩,⟨Z894,Z1671,Z2890,Z3860⟩⟩,⟨⟨⟨(R u3 Z146 3),(R (R (R (R (R (R (R (R (R (R (R Z6393 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z146 3),(R u3 Z146 3)⟩,Z1221,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45),Z3236⟩,⟨(R (R Z481 u2 2) u9 9),Z1425,Z2262,Z3380⟩,⟨Z768,Z1573,Z2646,Z3656⟩,⟨Z989,(R u3 Z1793 3),(R (R Z2994 u114 114) u121 121),Z3882⟩⟩,⟨⟨⟨Z184,(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z184,Z184⟩,Z1244,(R u105 Z2147 105),Z3272⟩,⟨(R u3 Z521 3),Z1446,(R u102 Z2369 102),Z3460⟩,⟨Z789,Z1599,Z2674,Z3724⟩,⟨Z1040,Z1888,Z3035,(R (R Z5548 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u3 Z306 3),(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z306 3),(R u3 Z306 3)⟩,Z1333,(R u105 Z2207 105),Z3294⟩,⟨Z586,Z1477,Z2415,Z3538⟩,⟨Z810,Z1616,(R u115 Z2818 115),Z3793⟩,⟨Z1143,(R u39 (R u37 Z1981 37) 39),Z3085,(R (R Z6186 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,Z1209,(R u102 Z2068 102),Z3189⟩,⟨Z387,Z1413,Z2241,Z3328⟩,⟨Z719,Z1548,(R u115 (R u113 Z2603 113) 115),Z3615⟩,⟨(R u66 Z923 66),Z1676,(R u49 (R u41 Z2907 41) 49),Z3864⟩⟩,⟨⟨⟨(R u3 Z150 3),(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z150 3),(R u3 Z150 3)⟩,Z1231,(R u41 Z2118 41),Z3260⟩,⟨Z498,Z1429,Z2266,Z3395⟩,⟨Z777,Z1579,(R (R Z2650 u50 50) u51 51),Z3683⟩,⟨Z1012,Z1837,Z3005,Z3886⟩⟩,⟨⟨⟨Z261,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6483 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z261,Z261⟩,Z1248,Z2169,Z3276⟩,⟨(R u3 Z532 3),Z1450,(R u102 Z2373 102),Z3496⟩,⟨Z793,Z1603,(R (R (R Z2759 u38 38) u50 50) u53 53),Z3758⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u102 (R u101 Z1953 101) 102),(R u115 Z3045 115),(R (R Z5766 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u39 Z310 39),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6543 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1346,(R u105 Z2211 105),Z3298⟩,⟨Z590,Z1499,(R (R Z2434 u103 103) u109 109),Z3561⟩,⟨Z814,Z1646,Z2840,Z3823⟩,⟨Z1148,(R u39 (R u37 Z1992 37) 39),Z3100,(R (R Z6206 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6359 u5 5) u9 9) u17 17) u45 45) u50 50) u53 53) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,Z1213,(R u102 Z2072 102),Z3208⟩,⟨Z402,Z1417,Z2254,Z3337⟩,⟨Z746,Z1559,(R u115 (R u113 Z2613 113) 115),Z3619⟩,⟨(R u3 Z942 3),(R (R (R (R Z1756 u2 2) u33 33) u38 38) u50 50),Z2958,Z3873⟩⟩,⟨⟨⟨Z160,(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z160,Z160⟩,Z1235,(R u41 Z2123 41),Z3264⟩,⟨(R u66 Z502 66),Z1433,Z2329,Z3420⟩,⟨Z781,Z1583,(R u115 Z2660 115),Z3694⟩,⟨Z1016,Z1860,(R Z3021 u51 51),(R (R Z4898 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u102 (R u66 Z286 66) 102),(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u102 (R u66 Z286 66) 102),(R u102 (R u66 Z286 66) 102)⟩,Z1281,(R u41 Z2182 41),Z3280⟩,⟨Z548,Z1454,(R u39 Z2387 39),Z3510⟩,⟨Z797,Z1607,(R u102 Z2780 102),Z3762⟩,⟨Z1095,(R u102 (R u101 Z1957 101) 102),Z3057,(R (R Z5935 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u39 Z320 39),(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u39 Z320 39),(R u39 Z320 39)⟩,Z1360,Z2229,Z3302⟩,⟨Z614,Z1530,Z2458,Z3569⟩,⟨Z818,Z1650,Z2864,Z3829⟩,⟨Z1197,(R u39 Z2035 39),Z3104,(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24500 ok24500)
