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
private def s66592 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3522823) (lf 1155209) (lf 1155209)) (node (lf 11745435815) (lf 105564793733166) (lf 11745435815) (lf 11745435815)) (lf 69823350956063) (lf 106389051217826615441096736)) (node (node (lf 3154255887) (lf 3375425) (lf 3154255887) (lf 3154255887)) (node (lf 35737416622121) (lf 138554572243056) (lf 35737416622121) (lf 35737416622121)) (lf 14295834821) (lf 1639378441600868396)) (node (node (lf 31338296188951) (lf 3457393) (lf 31338296188951) (lf 31338296188951)) (lf 9002857885867424645268) (lf 132506252353737) (lf 140204444672215)) (node (node (lf 8191210140627843072142) (lf 116558433779736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 94905178124558541550665770) (lf 66526963769369) (lf 115457138711704186097745982))) (node (node (node (lf 319503) (lf 3408153) (lf 319503) (lf 319503)) (node (lf 101716705222823) (lf 136351522422836) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372703) (lf 860229)) (node (node (lf 82209907429036952849055752) (lf 3359055) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318524526761) (lf 99135754527527676485877768) (lf 139654084812974)) (node (node (lf 7969822190145161576596) (lf 3506553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558581) (lf 6241820693) (lf 113643749955258445950943320)) (node (node (lf 35736342732817) (lf 117658213859356) (lf 35736342732817) (lf 35736342732817)) (lf 9224227824150619963546) (lf 136904298930377) (lf 70927023808577))) (node (node (node (lf 40134926082057) (lf 3408169) (lf 40134926082057) (lf 40134926082057)) (node (lf 12483657899) (lf 131953878499386) (lf 12483657899) (lf 12483657899)) (lf 1581121) (lf 2023623)) (node (node (lf 1243039678521868309) (lf 3473751) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 106114751733905) (lf 1941725) (lf 9445818464107210014928)) (node (node (lf 51131384602653) (lf 3539327) (lf 51131384602653) (lf 51131384602653)) (lf 35737953443865) (lf 7986683991) (lf 9445854496202495295672)) (node (node (lf 123708011454623) (lf 131951999451166) (lf 123708011454623) (lf 123708011454623)) (lf 68723570745373) (lf 16980386013) (lf 141304359002353))) (node (node (node (lf 10537279629) (lf 3506479) (lf 10537279629) (lf 10537279629)) (node (lf 1433647) (lf 139651399532616) (lf 1433647) (lf 1433647)) (lf 106115557171377) (lf 16712081641)) (node (node (lf 5838675991) (lf 3514795) (lf 5838675991) (lf 5838675991)) (lf 93089501971846011145191444) (lf 6510223433) (lf 139104933028053)) (node (node (lf 122606352326807) (lf 117657408552976) (lf 122606352326807) (lf 122606352326807)) (lf 136902151184565) (lf 9076798002144061472918) (lf 139105067245757)) (node (node (lf 29140078370853) (lf 138549740404776) (lf 29140078370853) (lf 29140078370853)) (lf 103915996946589) (lf 6376054815) (lf 141303956250817)))) (node (node (node (node (lf 1220749) (lf 3326221) (lf 1220749) (lf 1220749)) (node (lf 1384489) (lf 123156980039726) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 106390194929469984315408416)) (node (node (lf 3154370575) (lf 3506497) (lf 3154370575) (lf 3154370575)) (node (lf 62126769446959) (lf 139654889193596) (lf 62126769446959) (lf 62126769446959)) (lf 1630279) (lf 16980484269)) (node (node (lf 84626873552489231146975240) (lf 3162487) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 65424633258007) (lf 1080987069898621072) (lf 136905775308983)) (node (node (lf 18144022470673) (lf 136349643374616) (lf 18144022470673) (lf 18144022470673)) (lf 138001394393267) (lf 123709622509769) (lf 9445881521099734106302))) (node (node (node (lf 581671) (lf 3522841) (lf 581671) (lf 581671)) (node (lf 8560118009301034123428) (lf 109963377180726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117023) (lf 892965)) (node (node (lf 114910844690577) (lf 3490127) (lf 114910844690577) (lf 114910844690577)) (lf 106114751783081) (lf 7969930299079227113608) (lf 111225898279995991999184976)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 102762974726248130400518164) (lf 113643749955258445145505848)) (node (node (lf 53328528744465) (lf 138548935098396) (lf 53328528744465) (lf 53328528744465)) (lf 35738222026781) (lf 9150593986187708924056) (lf 70926889590897))) (node (node (node (lf 11342651529) (lf 3522857) (lf 11342651529) (lf 11342651529)) (node (lf 90673421238059478307602444) (lf 117660629778496) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 35738222010417) (lf 1908841)) (node (node (lf 117108525703317) (lf 3211609) (lf 117108525703317) (lf 117108525703317)) (lf 7084346957107568115856) (lf 663623) (lf 9445818464106941382832)) (node (node (lf 8117288054694580748428) (lf 83572547584016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288719541) (lf 7986667591) (lf 207816154374202)) (node (node (lf 106113677893777) (lf 94569274638376) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472891) (lf 14832803997) (lf 141304358969569))) (node (node (node (lf 10537279629) (lf 3391797) (lf 10537279629) (lf 10537279629)) (node (lf 105015240155279) (lf 138552693194836) (lf 105015240155279) (lf 105015240155279)) (lf 141300197695665) (lf 16712016041)) (node (node (lf 47832447049751) (lf 3506533) (lf 47832447049751) (lf 47832447049751)) (lf 93091568025198314593222676) (lf 6510223377) (lf 138555110105300)) (node (node (lf 87421577519247) (lf 138548129792016) (lf 87421577519247) (lf 87421577519247)) (lf 106115288604825) (lf 53332287348761) (lf 9445872513900345131228)) (node (node (lf 99517413531813) (lf 100067101294636) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 140202833862871) (lf 9482770506747171569856)))) (node (node (node (node (lf 1613973) (lf 3457297) (lf 1613973) (lf 1613973)) (node (lf 31339370061861) (lf 139649654702126) (lf 31339370061861) (lf 31339370061861)) (lf 69823216607263) (lf 9445746397716005191888)) (node (node (lf 95668115996815) (lf 3227973) (lf 95668115996815) (lf 95668115996815)) (lf 62125695672361) (lf 712775) (lf 69826572574767)) (node (node (lf 84628054252200188107210760) (lf 3277175) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107859607) (lf 1753300) (lf 16577650871)) (node (node (lf 35736342749209) (lf 92369446043676) (lf 35736342749209) (lf 35736342749209)) (lf 105015911276715) (lf 119311441666201) (lf 9408965512754617893054))) (node (node (node (lf 2751602697) (lf 3440927) (lf 2751602697) (lf 2751602697)) (node (lf 8560118009301034107016) (lf 131953610063926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866543) (lf 13134604257418583506980)) (node (node (lf 7674638256168252850316) (lf 3227987) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607919) (lf 8560262142083443753096) (lf 111225898279995991730552880)) (node (node (lf 12483526811) (lf 3441021) (lf 12483526811) (lf 12483526811)) (lf 66524279136297) (lf 14564368533) (lf 141303956283577)) (node (node (lf 88521357631633) (lf 95668115193886) (lf 88521357631633) (lf 88521357631633)) (lf 35738221977629) (lf 68725987057693) (lf 70926889525313))) (node (node (node (lf 110511187435657) (lf 3391789) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812916909) (lf 138551351017536) (lf 130304812916909) (lf 130304812916909)) (lf 96718788228421268288241696) (lf 8121032777)) (node (node (lf 12147990677) (lf 3244383) (lf 12147990677) (lf 12147990677)) (lf 1466419) (lf 778311) (lf 68727597867093)) (node (node (lf 1302559) (lf 94567664025616) (lf 1302559) (lf 1302559)) (lf 106115288719529) (lf 14564384967) (lf 17047707834)) (node (node (lf 123705863905425) (lf 102265856147496) (lf 123705863905425) (lf 123705863905425)) (lf 139100906021037) (lf 1826911) (lf 141304358772929))) (node (node (node (lf 1417357) (lf 3522869) (lf 1417357) (lf 1417357)) (node (lf 8781505959783715651726) (lf 136353804124246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9445602264933595545776) (lf 132506789159081)) (node (node (lf 118208171548823) (lf 3162479) (lf 118208171548823) (lf 118208171548823)) (lf 134702322573477) (lf 62127843385361) (lf 2023543)) (node (node (lf 105014031999119) (lf 92369177608216) (lf 105014031999119) (lf 105014031999119)) (lf 7084382990303170461848) (lf 53332287332425) (lf 2089087)) (node (node (lf 98967590600869) (lf 117659287601196) (lf 98967590600869) (lf 98967590600869)) (lf 35738356244527) (lf 139653010940118) (lf 3482023)))) (node (node (node (node (lf 188425) (lf 3326229) (lf 188425) (lf 188425)) (node (lf 89464347790445215167578120) (lf 116560312827956) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691405487) (lf 9445746397715736690848)) (node (node (lf 82209907356971112272592904) (lf 3424585) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 35737416572945) (lf 99135754527527676485877828) (lf 17114734831)) (node (node (lf 101715631349909) (lf 3408249) (lf 101715631349909) (lf 101715631349909)) (lf 9076626847213796245654) (lf 7852466261) (lf 66528440393785)) (node (node (lf 53330676293663) (lf 100066027552796) (lf 53330676293663) (lf 53330676293663)) (lf 138001260109979) (lf 123709622493337) (lf 70927023841377))) (node (node (node (lf 4899282953) (lf 3162407) (lf 4899282953) (lf 4899282953)) (node (lf 163831125213227) (lf 105565599039546) (lf 163831125213227) (lf 163831125213227)) (lf 140200551833759) (lf 1908903)) (node (node (lf 29139004497941) (lf 3473749) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 1712269) (lf 141303419347177)) (node (node (lf 15944730714125) (lf 3359103) (lf 15944730714125) (lf 15944730714125)) (lf 66524816023605) (lf 9003002018649834291348) (lf 9445854497302812360888)) (node (node (lf 106113677910169) (lf 109961766567966) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311901) (lf 1567320846287667228) (lf 70926620958785))) (node (node (node (lf 1155085) (lf 3522861) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 123158724870216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 106115691389105) (lf 66528037642281)) (node (node (lf 1237015) (lf 3408225) (lf 1237015) (lf 1237015)) (lf 12215287987) (lf 778255) (lf 66528305913909)) (node (node (lf 86441664369572614550765582) (lf 102264245534736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136901614297257) (lf 16577716439) (lf 114852675792889672658288700)) (node (node (lf 8265006124671624773784) (lf 117659019165736) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 139101174472885) (lf 8523620447) (lf 141304224686305))) (node (node (node (lf 3154255887) (lf 3391803) (lf 3154255887) (lf 3154255887)) (node (lf 26941189365801) (lf 136354475212896) (lf 26941189365801) (lf 26941189365801)) (lf 9445602263833815416992) (lf 8389533805)) (node (node (lf 117658348617879) (lf 3285391) (lf 117658348617879) (lf 117658348617879)) (lf 9002857885867424759972) (lf 14027399313) (lf 69826975031351)) (node (node (lf 7010483411371519295630) (lf 100065759117336) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 34638576115755) (lf 48933972287513) (lf 70927023726655)) (node (node (lf 3691323431) (lf 138550008840236) (lf 3691323431) (lf 3691323431)) (lf 35738356211743) (lf 70925010329693) (lf 3383707))))) (node (node (node (node (node (lf 1220745) (lf 3178765) (lf 1220745) (lf 1220745)) (node (lf 12282306727) (lf 109962840309806) (lf 12282306727) (lf 12282306727)) (lf 34638576148527) (lf 106390194929471084095537184)) (node (node (lf 3154370575) (lf 3408193) (lf 3154370575) (lf 3154370575)) (node (lf 26941189333009) (lf 139654083887216) (lf 26941189333009) (lf 26941189333009)) (lf 1646789) (lf 16980517101)) (node (node (lf 48932092846103) (lf 3482023) (lf 48932092846103) (lf 48932092846103)) (lf 1499191) (lf 123709085524113) (lf 140204444672183)) (node (node (lf 8191210140077751713934) (lf 117657945423896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 94905178124558541550600218) (lf 66526426767385) (lf 115457138711701987074490430))) (node (node (node (lf 581647) (lf 3424537) (lf 581647) (lf 581647)) (node (lf 101716705222821) (lf 138550545711156) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117047) (lf 860197)) (node (node (lf 97317584773263) (lf 3408207) (lf 97317584773263) (lf 97317584773263)) (lf 106114751783085) (lf 99135754527527676485861384) (lf 1974385)) (node (node (lf 7969822186296669536392) (lf 3539321) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772813353) (lf 7852433477) (lf 113643749955258445950943288)) (node (node (lf 53328528777233) (lf 123155772080156) (lf 53328528777233) (lf 53328528777233)) (lf 9224227823600260169882) (lf 136904298930329) (lf 70927023743073))) (node (node (node (lf 10268844169) (lf 3424553) (lf 10268844169) (lf 10268844169)) (node (lf 12483674283) (lf 136351925076026) (lf 12483674283) (lf 12483674283)) (lf 35738356260921) (lf 2023591)) (node (node (lf 1243039680132513813) (lf 3490135) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 132504104607913) (lf 1810573) (lf 9445818464107210014896)) (node (node (lf 51129237020685) (lf 3277185) (lf 51129237020685) (lf 51129237020685)) (lf 66524816023593) (lf 5973401623) (lf 2056315)) (node (node (lf 88521223381137) (lf 136350046027806) (lf 88521223381137) (lf 88521223381137)) (lf 106115557187765) (lf 15101304989) (lf 141304359002337))) (node (node (node (lf 11611021453) (lf 3522863) (lf 11611021453) (lf 11611021453)) (node (lf 34637904994343) (lf 123159530176596) (lf 34637904994343) (lf 34637904994343)) (lf 141300197728441) (lf 16175145161)) (node (node (lf 47832447000599) (lf 3539297) (lf 47832447000599) (lf 47832447000599)) (lf 93091568025198314593337380) (lf 7583965257) (lf 139104933028021)) (node (node (lf 105014166282383) (lf 123154966773776) (lf 105014166282383) (lf 105014166282383)) (lf 101716973658265) (lf 1777753) (lf 141304224719085)) (node (node (lf 3020234789) (lf 139649252048936) (lf 3020234789) (lf 3020234789)) (lf 139100905971885) (lf 69825364418591) (lf 141303956119745)))) (node (node (node (node (lf 1351821) (lf 3375377) (lf 1351821) (lf 1351821)) (node (lf 26940786663461) (lf 131953073193006) (lf 26940786663461) (lf 26940786663461)) (lf 34638307647519) (lf 141302345490593)) (node (node (lf 96217938927759) (lf 3522881) (lf 96217938927759) (lf 96217938927759)) (lf 62125695688721) (lf 5839069255) (lf 138554573168812)) (node (node (lf 84628054144109948558278664) (lf 3211639) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93694038668630720082395158) (lf 712789) (lf 17114783959)) (node (node (lf 35736342749213) (lf 138548666662936) (lf 35736342749213) (lf 35736342749213)) (lf 103916399583387) (lf 136904298930391) (lf 9445881521099733975230))) (node (node (node (lf 9666409167489918418952) (lf 3326235) (lf 9666409167489918418952) (lf 9666409167489918418952)) (node (lf 8560081976655523119240) (lf 116560447045686) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015911309487) (lf 958533)) (node (node (lf 6493974569610265067656) (lf 3539279) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 8560226109437932765320) (lf 111225898279995991999184944)) (node (node (lf 32437673631771) (lf 3375485) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558553) (lf 14832836821) (lf 113643749955257345633878072)) (node (node (lf 53330676293657) (lf 139648446742556) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311931) (lf 1810525) (lf 70926889590881))) (node (node (node (lf 13490135177) (lf 3162411) (lf 13490135177) (lf 13490135177)) (node (lf 130304812884139) (lf 123158187999296) (lf 130304812884139) (lf 130304812884139)) (lf 70922862534705) (lf 8121098345)) (node (node (lf 12147957909) (lf 3178845) (lf 12147957909) (lf 12147957909)) (lf 8855234388183685070992) (lf 778321) (lf 9445818463007429755056)) (node (node (lf 8117414157133615939724) (lf 85771570872336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 101717107974313) (lf 7986667543) (lf 140204713140411)) (node (node (lf 123705863938193) (lf 95668786282536) (lf 123705863938193) (lf 123705863938193)) (lf 103916399665325) (lf 139103053717661) (lf 141304358969537))) (node (node (node (lf 11611021453) (lf 3424565) (lf 11611021453) (lf 11611021453)) (node (lf 7010555477762724118670) (lf 139652204838996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 141300197695649) (lf 15638012073)) (node (node (lf 5838921751) (lf 3178857) (lf 5838921751) (lf 5838921751)) (lf 101716973740181) (lf 7583965201) (lf 138555110105268)) (node (node (lf 105014032031895) (lf 139647641436176) (lf 105014032031895) (lf 105014032031895)) (lf 136902151184553) (lf 66526426882121) (lf 9445872513899808129212)) (node (node (lf 11611218085) (lf 105564659515436) (lf 11611218085) (lf 11611218085)) (lf 9298023808193998979228) (lf 123710025162911) (lf 9482770506746634698944)))) (node (node (node (node (lf 1613989) (lf 3490065) (lf 1613989) (lf 1613989)) (node (lf 57728186064937) (lf 100067638165556) (lf 57728186064937) (lf 57728186064937)) (lf 96114251527134608856891438) (lf 8302034753247350751392)) (node (node (lf 11678236815) (lf 3260741) (lf 11678236815) (lf 11678236815)) (lf 35737416605713) (lf 14430052551) (lf 7584210991)) (node (node (lf 84628054252200188107194376) (lf 3309943) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 7010591510958326464662) (lf 1744981) (lf 1144050661371592886)) (node (node (lf 53328528793625) (lf 94568469331996) (lf 53328528793625) (lf 53328528793625)) (lf 138001528610995) (lf 136903762043033) (lf 2105473))) (node (node (node (lf 4899086345) (lf 3473695) (lf 4899086345) (lf 4899086345)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (lf 140200551866527) (lf 1958121)) (node (node (lf 7674638256168252850312) (lf 3277139) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849681) (lf 1712325) (lf 111225898279994892218925104)) (node (node (lf 12483543195) (lf 3473789) (lf 12483543195) (lf 12483543195)) (lf 66524279136281) (lf 16443482325) (lf 141303956185305)) (node (node (lf 106113677910173) (lf 98966650126366) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311925) (lf 68725718556701) (lf 70926889394241))) (node (node (node (lf 110512261177481) (lf 3440941) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812884133) (lf 139650862661696) (lf 130304812884133) (lf 130304812884133)) (lf 96718788228421268288176160) (lf 8121032745)) (node (node (lf 14295474325) (lf 3293535) (lf 14295474325) (lf 14295474325)) (lf 32439284441139) (lf 909383) (lf 68727597867061)) (node (node (lf 86440483642843358226989070) (lf 95667175669776) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115288719513) (lf 16577667287) (lf 2072701)) (node (node (lf 123708011454617) (lf 105564391079976) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 6510338135) (lf 141304224751857))) (node (node (node (lf 11611119757) (lf 3359031) (lf 11611119757) (lf 11611119757)) (node (lf 8781505959783715618958) (lf 138552827412566) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9445602264933595545760) (lf 136904835670185)) (node (node (lf 118209782161559) (lf 3211631) (lf 118209782161559) (lf 118209782161559)) (lf 103916265447589) (lf 62128917192721) (lf 69827109511255)) (node (node (lf 122606218043535) (lf 94568200896536) (lf 122606218043535) (lf 122606218043535)) (lf 9150449853405433594024) (lf 66526963769429) (lf 70927023792239)) (node (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 123160269340830) (lf 3514795)))) (node (node (node (node (lf 319497) (lf 3162391) (lf 319497) (lf 319497)) (node (lf 89464347826474012186542088) (lf 117659824472116) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405471) (lf 9445746396616225063072)) (node (node (lf 82209907429028706310520840) (lf 3457353) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62126769446953) (lf 99135164195684672269221896) (lf 16175194287)) (node (node (lf 119309428072601) (lf 3424633) (lf 119309428072601) (lf 119309428072601)) (lf 9076653869361651826838) (lf 5973385237) (lf 70926621139001)) (node (node (lf 18143888220177) (lf 105563585773596) (lf 18143888220177) (lf 18143888220177)) (lf 138001260044443) (lf 136903762026697) (lf 70927023841345))) (node (node (node (lf 22541666230281) (lf 3211559) (lf 22541666230281) (lf 22541666230281)) (node (lf 163831125229611) (lf 109963645616186) (lf 163831125229611) (lf 163831125229611)) (lf 140200551768223) (lf 2023663)) (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766673) (lf 1810629) (lf 132507057856689)) (node (node (lf 51129237069845) (lf 3383707) (lf 51129237069845) (lf 51129237069845)) (lf 31339638497305) (lf 1761367) (lf 9445854497302812229816)) (node (node (lf 123705863954585) (lf 116558836432926) (lf 123705863954585) (lf 123705863954585)) (lf 33538661785629) (lf 15101305045) (lf 70926084087873))) (node (node (node (lf 24740957921293) (lf 3359023) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486540) (lf 131954818023496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 106115691389089) (lf 62129453998121)) (node (node (lf 2080579607) (lf 3440993) (lf 2080579607) (lf 2080579607)) (lf 12483723443) (lf 909327) (lf 8389566549)) (node (node (lf 88521357615247) (lf 105562780467216) (lf 88521357615247) (lf 88521357615247)) (lf 136901614297241) (lf 14967038103) (lf 114852565098911132447113276)) (node (node (lf 8265006124671624741008) (lf 123156577386536) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557073053) (lf 6510338079) (lf 141304224686273))) (node (node (node (lf 139279) (lf 3211583) (lf 139279) (lf 139279)) (node (lf 35737416622125) (lf 138553498501216) (lf 35737416622125) (lf 35737416622125)) (lf 1613893) (lf 7584194605)) (node (node (lf 117659959230615) (lf 3375473) (lf 117659959230615) (lf 117659959230615)) (lf 9002857885867424759956) (lf 16175079633) (lf 1684415537923153974)) (node (node (lf 8191075032088930599054) (lf 102264782405656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 67624193450035) (lf 66526426865689) (lf 69827243728991)) (node (node (lf 3691372583) (lf 139649520484396) (lf 3691372583) (lf 3691372583)) (lf 69823350956087) (lf 53332690018337) (lf 3424519))))) (node (node (node (node (node (lf 1351817) (lf 3195149) (lf 1351817) (lf 1351817)) (node (lf 12282355879) (lf 116559910174766) (lf 12282355879) (lf 12282355879)) (lf 34638576148511) (lf 106390194929471084095471648)) (node (node (lf 253967) (lf 3440961) (lf 253967) (lf 253967)) (node (lf 62125695688745) (lf 138555109113976) (lf 62125695688745) (lf 62125695688745)) (lf 14295834821) (lf 139104396091565)) (node (node (lf 31338296188949) (lf 3506545) (lf 31338296188949) (lf 31338296188949)) (lf 65424767508519) (lf 132505178546321) (lf 16712130775)) (node (node (lf 1318945) (lf 123155503644696) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 103972048137830297584173128) (lf 141304358887615))) (node (node (node (lf 319511) (lf 3473689) (lf 319511) (lf 319511)) (node (lf 128105521160357) (lf 139650057355316) (lf 128105521160357) (lf 128105521160357)) (lf 106115691307167) (lf 958573)) (node (node (lf 97317584773257) (lf 3440975) (lf 97317584773257) (lf 97317584773257)) (lf 97318524526737) (lf 119310502125705) (lf 70926084202545)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813337) (lf 5704818709) (lf 113643749955258445950812216)) (node (node (lf 53330676293661) (lf 131951865233436) (lf 53330676293661) (lf 53330676293661)) (lf 1548349) (lf 136903761928345) (lf 70927023743041))) (node (node (node (lf 11342585993) (lf 3457321) (lf 11342585993) (lf 11342585993)) (node (lf 1417261) (lf 109964048269376) (lf 1417261) (lf 1417261)) (lf 35738356228145) (lf 1630375)) (node (node (lf 10537345173) (lf 3539287) (lf 10537345173) (lf 10537345173)) (lf 132503030800529) (lf 1941645) (lf 8892402629997261095088)) (node (node (lf 85837127663781805736230924) (lf 6641611587432091074604) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 66524816023577) (lf 7986733143) (lf 69827377979451)) (node (node (lf 106113677893785) (lf 138549069316126) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187757) (lf 139103322218653) (lf 141304359002305))) (node (node (node (lf 1187981) (lf 3162419) (lf 1187981) (lf 1187981)) (node (lf 91277957880799342247591950) (lf 131955623329876) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 141300197728433) (lf 16175145129)) (node (node (lf 3691241495) (lf 3391845) (lf 3691241495) (lf 3691241495)) (lf 93091568025198314593337364) (lf 5436416017) (lf 136905641074869)) (node (node (lf 122606352326799) (lf 131951059927056) (lf 122606352326799) (lf 122606352326799)) (lf 136901614280873) (lf 53332287348809) (lf 141304224719037)) (node (node (lf 3557105701) (lf 95669054717996) (lf 3557105701) (lf 3557105701)) (lf 139100905971869) (lf 8523603999) (lf 141303419248833)))) (node (node (node (node (lf 1613965) (lf 3408145) (lf 1613965) (lf 1613965)) (node (lf 31339370061863) (lf 136351119769646) (lf 31339370061863) (lf 31339370061863)) (lf 69823216672815) (lf 141302345441441)) (node (node (lf 10604380303) (lf 3547567) (lf 10604380303) (lf 10604380303)) (lf 35737416605737) (lf 598087) (lf 1957999)) (node (node (lf 84628054252200188107210772) (lf 3228023) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104730989123407855654) (lf 22683500628) (lf 17114783927)) (node (node (lf 53328528793629) (lf 139648178307096) (lf 53328528793629) (lf 53328528793629)) (lf 138001394393259) (lf 123709622509721) (lf 9445881521099197104318))) (node (node (node (lf 1122313) (lf 3391773) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 117659958689846) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309471) (lf 958501)) (node (node (lf 7674566190327676371080) (lf 3162451) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849705) (lf 8560262138234951729288) (lf 111225344864161882050265136)) (node (node (lf 155035032059931) (lf 3391869) (lf 155035032059931) (lf 155035032059931)) (lf 66524816023607) (lf 14564368581) (lf 141303956299961)) (node (node (lf 53330676293649) (lf 92369580261406) (lf 53330676293649) (lf 53330676293649)) (lf 33539064504365) (lf 68725987057749) (lf 70926889590849))) (node (node (node (lf 13490266249) (lf 3260715) (lf 13490266249) (lf 13490266249)) (node (lf 103915728511141) (lf 131954281152576) (lf 103915728511141) (lf 103915728511141)) (lf 96716463925156082222497824) (lf 7584161865)) (node (node (lf 14295441557) (lf 3195229) (lf 14295441557) (lf 14295441557)) (lf 8855301943827497320592) (lf 909393) (lf 2007157)) (node (node (lf 8117414155484147122316) (lf 86871082516496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 101717107974297) (lf 103367511432038939215052822) (lf 17047716091)) (node (node (lf 123708011454621) (lf 98967321215016) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665309) (lf 16980353181) (lf 141304358904033))) (node (node (node (lf 11611119757) (lf 3473717) (lf 11611119757) (lf 11611119757)) (node (lf 8781505959783715651750) (lf 123159664394326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 141300197630113) (lf 136905372803273)) (node (node (lf 10256777044239291973655) (lf 3178861) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 134702591025331) (lf 62128917192777) (lf 136355885252788)) (node (node (lf 122606218076311) (lf 85772107743256) (lf 122606218076311) (lf 122606218076311)) (lf 136902151184537) (lf 48934106505241) (lf 9335178535360133824700)) (node (node (lf 12148088997) (lf 109962706092076) (lf 12148088997) (lf 12148088997)) (lf 1564735) (lf 140202833862815) (lf 3416479)))) (node (node (node (node (lf 882795696851353736) (lf 3522833) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 89462576903014139050622984) (lf 105565196386356) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 96114251527134608588390430) (lf 9445746397716005191840)) (node (node (lf 1187857) (lf 3375433) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 14362935495) (lf 8523735087)) (node (node (lf 88520954929289) (lf 3342711) (lf 88520954929289) (lf 88520954929289)) (lf 9076653869361651925158) (lf 6241853525) (lf 2039929)) (node (node (lf 35736342749201) (lf 95667980976156) (lf 35736342749201) (lf 35736342749201)) (lf 102816351084699) (lf 123709622493385) (lf 70927023841401))) (node (node (node (lf 2751668233) (lf 3490079) (lf 2751668233) (lf 2751668233)) (node (lf 32438747504683) (lf 138550679928886) (lf 32438747504683) (lf 32438747504683)) (lf 105015642808479) (lf 2023657)) (node (node (lf 7674638256168252833928) (lf 3342675) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766697) (lf 1810641) (lf 132507192107185)) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (lf 35737953542185) (lf 16443416773) (lf 141303956185273)) (node (node (lf 123705863954589) (lf 100066161770526) (lf 123705863954589) (lf 123705863954589)) (lf 35738221912093) (lf 1567305453124878364) (lf 70926621089889))) (node (node (node (lf 110512261243017) (lf 3457325) (lf 110512261243017) (lf 110512261243017)) (node (lf 6936768500368374268044) (lf 116561655005256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 96718788228421268019740704) (lf 7047028777)) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (lf 168229171806259) (lf 581647) (lf 8121131093)) (node (node (lf 86441664234464075638292494) (lf 98965710602256) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 136902151184567) (lf 14564384919) (lf 114852675792889672658419804)) (node (node (lf 123708011454609) (lf 109962437656616) (lf 123708011454609) (lf 123708011454609)) (lf 106115557138605) (lf 69825498701911) (lf 141304224751841))) (node (node (node (lf 1171471) (lf 3424567) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 139652339056726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9445602264933595480224) (lf 1117024664621220008)) (node (node (lf 118209782210711) (lf 3244399) (lf 118209782210711) (lf 118209782210711)) (lf 134702859493557) (lf 15101206729) (lf 69827109511223)) (node (node (lf 122608365592727) (lf 95667712540696) (lf 122608365592727) (lf 122608365592727)) (lf 9150449853405433594008) (lf 53332287332377) (lf 70927023792223)) (node (node (lf 30239724216359) (lf 131952938975276) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 139652943757470) (lf 3547567)))) (node (node (node (node (lf 581641) (lf 3211543) (lf 581641) (lf 581641)) (node (lf 89464347826477860678582280) (lf 123157382692916) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117051) (lf 893033)) (node (node (lf 82209907429036952849072140) (lf 3490121) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695639569) (lf 99135754491495030974873608) (lf 140203907735727)) (node (node (lf 6789122479188201341064) (lf 3449251) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653868811560468630) (lf 6241820741) (lf 70926621122617)) (node (node (lf 35736342732825) (lf 109961632350236) (lf 35736342732825) (lf 35736342732825)) (lf 7010609527555859234970) (lf 119311307448473) (lf 70927023808625))) (node (node (node (lf 40133852274697) (lf 3260711) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816082665643) (lf 117660227125306) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588751548574) (lf 1958087)) (node (node (lf 46732801155093) (lf 3359063) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 1941701) (lf 141303419347121)) (node (node (lf 51129237069837) (lf 3441023) (lf 51129237069837) (lf 51129237069837)) (lf 66524279119913) (lf 6376071255) (lf 9187586568371679461560)) (node (node (lf 106113677910161) (lf 117658348077086) (lf 106113677910161) (lf 106113677910161)) (lf 68723570810925) (lf 139103322218709) (lf 116061638510497148659695712))) (node (node (node (lf 147336437301261) (lf 3440943) (lf 147336437301261) (lf 147336437301261)) (node (lf 8707709974640019669132) (lf 136352864600136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 106115691323553) (lf 66527500509225)) (node (node (lf 47830836387863) (lf 3473761) (lf 47830836387863) (lf 47830836387863)) (lf 12483739827) (lf 12322920488879407022094) (lf 8389566517)) (node (node (lf 122606352326811) (lf 109960827043856) (lf 122606352326811) (lf 122606352326811)) (lf 106115288703145) (lf 16577650887) (lf 114852675792886373586534460)) (node (node (lf 8265006124671490523280) (lf 131952670539816) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139101174472877) (lf 69825498701855) (lf 141304224555201))) (node (node (node (lf 25840603766799) (lf 3326271) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189365777) (lf 139653010145376) (lf 26941189365777) (lf 26941189365777)) (lf 5704851525) (lf 68727060930605)) (node (node (lf 117659959279767) (lf 3408241) (lf 117659959279767) (lf 117659959279767)) (lf 9002839869819446395028) (lf 15101206673) (lf 1684415537855774774)) (node (node (lf 8191210140627843104918) (lf 105563317338136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 67623924949035) (lf 66526963769417) (lf 69826975227967)) (node (node (lf 1324087980348211239) (lf 98967723868206) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 35738356146207) (lf 53332555800609) (lf 3457287))))) (node (node (node (node (node (lf 1613961) (lf 3260685) (lf 1613961) (lf 1613961)) (node (lf 100067236446375) (lf 117659421818926) (lf 100067236446375) (lf 100067236446375)) (lf 69823216705583) (lf 106390194929471083827036192)) (node (node (lf 385039) (lf 3473729) (lf 385039) (lf 385039)) (node (lf 35737416622097) (lf 139654620758136) (lf 35737416622097) (lf 35737416622097)) (lf 1745093) (lf 16175177901)) (node (node (lf 48932092911641) (lf 3539313) (lf 48932092911641) (lf 48932092911641)) (lf 65424767508503) (lf 132506252353681) (lf 16712130743)) (node (node (lf 18144022470681) (lf 131951596797976) (lf 18144022470681) (lf 18144022470681)) (lf 103916399648923) (lf 103972048137830297584173080) (lf 9445881521099734106334))) (node (node (node (lf 581655) (lf 3490073) (lf 581655) (lf 581655)) (node (lf 6789194545579406164104) (lf 105565330604086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117039) (lf 892997)) (node (node (lf 114910844559497) (lf 3457359) (lf 114910844559497) (lf 114910844559497)) (lf 132503030849709) (lf 8560262142083443769540) (lf 70926084186161)) (node (node (lf 7969822190145161560200) (lf 3195259) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136309) (lf 7852433429) (lf 113643491687329514818043960)) (node (node (lf 35736342700049) (lf 136349911810076) (lf 35736342700049) (lf 35736342700049)) (lf 35738222026805) (lf 9150593986187843141784) (lf 70927023611969))) (node (node (node (lf 13490069641) (lf 3506473) (lf 13490069641) (lf 13490069641)) (node (lf 90673421238059478307651620) (lf 116561118134336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 70922862583857) (lf 1108016365787725990)) (node (node (lf 99516339658901) (lf 3178841) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607889) (lf 1062970472298741900) (lf 9445818464107209818288)) (node (node (lf 6936696433977169445004) (lf 9372080995515052818484) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 66524279021593) (lf 6376054807) (lf 207816154382459)) (node (node (lf 123705863938201) (lf 139648580960286) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187741) (lf 16980353237) (lf 141304358969585))) (node (node (node (lf 95118293082253) (lf 3195187) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122137102) (lf 136353669906516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 106115288670369) (lf 16712016073)) (node (node (lf 5838725143) (lf 3457381) (lf 5838725143) (lf 5838725143)) (lf 93091568007182266614972436) (lf 7584096337) (lf 139104664330421)) (node (node (lf 122608365609119) (lf 136349106503696) (lf 122608365609119) (lf 122608365609119)) (lf 136901614280857) (lf 66526963769431) (lf 139104664527037)) (node (node (lf 3557138469) (lf 98967589650476) (lf 3557138469) (lf 3557138469)) (lf 139100905906333) (lf 12913288357932668993566) (lf 9482770506747171700928)))) (node (node (node (node (lf 1351829) (lf 3440913) (lf 1351829) (lf 1351829)) (node (lf 57727649128487) (lf 138550143057966) (lf 57727649128487) (lf 57727649128487)) (lf 69823216672799) (lf 141302345375905)) (node (node (lf 11678122127) (lf 3195205) (lf 11678122127) (lf 11678122127)) (lf 26941055115281) (lf 5839069255) (lf 8523751535)) (node (node (lf 84628054252196339615170568) (lf 3252619) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93696104730989123407757334) (lf 1761493) (lf 140204310192311)) (node (node (lf 18144022437905) (lf 86871887822876) (lf 18144022437905) (lf 18144022437905)) (lf 138001394393243) (lf 136903762043081) (lf 9445881518900173848766))) (node (node (node (lf 1677860873) (lf 3359007) (lf 1677860873) (lf 1677860873)) (node (lf 8560118009301034123400) (lf 123157516910646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866551) (lf 565285)) (node (node (lf 7674638247921714299016) (lf 3195219) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783057) (lf 8560262142083443769480) (lf 111225898279995991998988336)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (lf 31339772715033) (lf 16443449557) (lf 141303956283625)) (node (node (lf 88521357631641) (lf 94568603549726) (lf 88521357631641) (lf 88521357631641)) (lf 35738221977645) (lf 53332555767837) (lf 70926889525345))) (node (node (node (lf 92919001391241) (lf 3326251) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304007577765) (lf 136352327729216) (lf 130304007577765) (lf 130304007577765)) (lf 96718788228421268288241712) (lf 7584161833)) (node (node (lf 117110136316053) (lf 3211615) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827363070096) (lf 663567) (lf 8389599349)) (node (node (lf 8117414157133615890572) (lf 92368640737296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136901614297269) (lf 14967054551) (lf 16913490106)) (node (node (lf 106113677861009) (lf 100066832859176) (lf 106113677861009) (lf 106113677861009)) (lf 103916399599773) (lf 1135030266232471708) (lf 141304358904001))) (node (node (node (lf 1286285) (lf 3506485) (lf 1286285) (lf 1286285)) (node (lf 8781442908838841073806) (lf 131955757547606) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 7121298999747529801888) (lf 136905372803241)) (node (node (lf 100615985504407) (lf 3195245) (lf 100615985504407) (lf 100615985504407)) (lf 103915996995749) (lf 53331750363153) (lf 138554908508340)) (node (node (lf 122606218076303) (lf 86871619387416) (lf 122606218076303) (lf 122606218076303)) (lf 136901614182553) (lf 66526426882073) (lf 9445872510601273245884)) (node (node (lf 12148121765) (lf 116559775957036) (lf 12148121765) (lf 12148121765)) (lf 35738356244535) (lf 140202699579551) (lf 3449251)))) (node (node (node (node (lf 122889) (lf 3178773) (lf 122889) (lf 122889)) (node (lf 89464347826477860678582308) (lf 109963242962996) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691405495) (lf 9445746397716005126304)) (node (node (lf 82208726765350394861289480) (lf 3408201) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 62125695672337) (lf 1646665) (lf 1648386740367253550)) (node (node (lf 101715631349911) (lf 3375481) (lf 101715631349911) (lf 101715631349911)) (lf 9076653869361651925142) (lf 5973385285) (lf 70926621139061)) (node (node (lf 53328528793617) (lf 98966515908636) (lf 53328528793617) (lf 53328528793617)) (lf 138001260109995) (lf 136904298930389) (lf 70927023841393))) (node (node (node (lf 4899151881) (lf 3522847) (lf 4899151881) (lf 4899151881)) (node (lf 163830319906859) (lf 139650191573046) (lf 163830319906859) (lf 163830319906859)) (lf 140200551833775) (lf 1908935)) (node (node (lf 1220629) (lf 3391829) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 1941713) (lf 141303419363505)) (node (node (lf 51129505521691) (lf 3539325) (lf 51129505521691) (lf 51129505521691)) (lf 35737953542169) (lf 16443416725) (lf 9445854497302812360920)) (node (node (lf 88521357598865) (lf 105563719991326) (lf 88521357598865) (lf 88521357598865)) (lf 68723839311917) (lf 1567320846489067548) (lf 70926621089857))) (node (node (node (lf 900812294652559497) (lf 3506477) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8707709976289488486564) (lf 117661166649416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 96718788228420168508112928) (lf 66528037642313)) (node (node (lf 14295670933) (lf 3375457) (lf 14295670933) (lf 14295670933)) (lf 102816619602099) (lf 909407) (lf 8121131061)) (node (node (lf 86441664369572614550798358) (lf 100065222246416) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 101717107875993) (lf 14967038151) (lf 114852675792889672658419772)) (node (node (lf 7084274890716363292816) (lf 116559507521576) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138589) (lf 53332690001951) (lf 141304224751809))) (node (node (node (lf 2080514063) (lf 3473719) (lf 2080514063) (lf 2080514063)) (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (lf 9445602264933327044768) (lf 1941613)) (node (node (lf 100066162573463) (lf 3260783) (lf 100066162573463) (lf 100066162573463)) (lf 6936804533563976614036) (lf 16174948553) (lf 66528440148023)) (node (node (lf 122608365592719) (lf 98966247473176) (lf 122608365592719) (lf 122608365592719)) (lf 9150449853405299277976) (lf 66526426865737) (lf 70927023726687)) (node (node (lf 3154452519) (lf 136350985551916) (lf 3154452519) (lf 3154452519)) (lf 35738356211759) (lf 1843297) (lf 3358983)))) (node (node (node (node (lf 188431) (lf 3375385) (lf 188431) (lf 188431)) (node (lf 89464347826477860678565896) (lf 131953475846196) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691372719) (lf 958569)) (node (node (lf 82209907429036952849072136) (lf 3539273) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446929) (lf 99135754527523827993837576) (lf 17114718383)) (node (node (lf 7969714099905612644488) (lf 3473785) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 7852499029) (lf 70926620893241)) (node (node (lf 53328528777241) (lf 116558702215196) (lf 53328528777241) (lf 53328528777241)) (lf 9224227824150620029098) (lf 136903762026649) (lf 70927023808609))) (node (node (node (lf 40134926016521) (lf 3375401) (lf 40134926016521) (lf 40134926016521)) (node (lf 11678351531) (lf 123157785346106) (lf 11678351531) (lf 11678351531)) (lf 9371810785588751483038) (lf 1958055)) (node (node (lf 46732801187861) (lf 3424599) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833297) (lf 1613965) (lf 141303419117745)) (node (node (lf 18143888187405) (lf 3506559) (lf 18143888187405) (lf 18143888187405)) (lf 66524279119897) (lf 5973401671) (lf 9445854497302006923448)) (node (node (lf 123705863954577) (lf 123155906297886) (lf 123705863954577) (lf 123705863954577)) (lf 68723570810909) (lf 123709890928797) (lf 141304359002361))) (node (node (node (lf 147337511141389) (lf 3457327) (lf 147337511141389) (lf 147337511141389)) (node (lf 8707709976289488437388) (lf 138551887888456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 141300197744801) (lf 13282196226605859799080)) (node (node (lf 3691192343) (lf 3490145) (lf 3691192343) (lf 3691192343)) (lf 1482805) (lf 1712209) (lf 7852433461)) (node (node (lf 88521357582479) (lf 116557896908816) (lf 88521357582479) (lf 88521357582479)) (lf 106115288703129) (lf 14430036119) (lf 139105067245805)) (node (node (lf 1351717) (lf 136350717116456) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 8523604055) (lf 141303956250849))) (node (node (node (lf 2080514063) (lf 3350935) (lf 2080514063) (lf 2080514063)) (node (lf 62125695688749) (lf 136355548954736) (lf 62125695688749) (lf 62125695688749)) (lf 178126521434181) (lf 8389500973)) (node (node (lf 1253401) (lf 3441009) (lf 1253401) (lf 1253401)) (lf 9002857884217955877012) (lf 16174948497) (lf 17114800375)) (node (node (lf 8191210140627843104910) (lf 109961363914776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 94902964506261946789871642) (lf 53332287234073) (lf 115457138711704186634747998)) (node (node (lf 100617059377319) (lf 100067235512366) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956079) (lf 106390194929471084095537232) (lf 3490055))))))
set_option maxRecDepth 524288 in
private def p66592 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ff62c98bfb8b3e14425fcc36f02492fde2f4861097eb2f440864bf38d062b7a5f8c2c50d952fbe03281d109fa02d25f6cb3508a12fae3958bab0c112fa6062801497cf0f7c0a74be58e522f8e41388e112412f8603284fd03aa2f7e16080b497bb204c470890497b71fcc4094bd986020bf41e182dc97af241c3584bd58f2611525e9c91b11fd2f465a0881e979f207c0864bcd8f721caa5e5c6b117932f144434bc791ba2f16481890097870d64101866904592f061ed825e90bf1fc442f485b9276216a5dfc42306352ef60e78353023925063fa89409773073c5dc4bbb839e2d225dcc35302492ede3d486d10e552ed61ec87c508e12eb627687b5175a181a5d9c4230f1d2ec62d78baf8e5614a448c892f116d2eb63948bab9236236a5d4c75d0e562e9e4968ba5925e24625d1c3d90edd2e861e28242973f16242ca8510973b08f41384b9b8dc60c025ccc7b50d652e5e2c8859d0a212e561af81269727159c3da8af49723081c3234b8f8d66241e3fa8906971b0f541804b8b89522e2631b84b0970f15cc3da86d90e552e1641a844d0fe622225aec6830b9a2d725c1c58d0b3214425c0c5270e552dfe3048b7d91122dee47088de9237247448d4b4390be2d0c22a4b7986be2dde0938555023920b656b882c96eb0ecc2274b6f819e2dba5b9c85b16e324ec47d4b6f86ce049a5b6c1f901be2dae10d8b69821e2a6654c884496cf11f4278864d16cb128c5b1c6b316c322645afc91d11fd2d761f286e30edd2d6e0e584fd0c352d660da8b578bda18525aac2c3045d2d4e210831a96a30da40924b4f88320a8c11e826c969b1f442f48614969701b41f082549693164c1b68124968f166408f4b4590222d0e4818886968324ec4174b3f8c5e086a59ec5970b16144259dc58f0b36144259cc02b012e2c8e59187f6966f03a41fc815908aa2cd6417893b11012cce0c78154966305240a783c702652cbe37f86670e7d2cb64418b2b925e21a2594c09f09ba202c593c93b11412c964178b239276202a590c4fd0b76165c30d4b1f9592026258ec0991592128258dc097099e028258cc1cd029d2c5e2dd85950a712c562e984e91627181c54e809e9623167402584b0961f07b40228014961b2b3c22b439987321442585c8451613240c48f4b0785362a4a552c68915492c1614980a104922c0e4068851925e2142580c8bd0a992bfe379872895fb080c1174afb8dee1ca257ccacd12352bde19686f701d62bd63948af38a9a245c578c93b11792bbe101822c95db08041154aeb804a006410d4ae9908e2a5e470889c87332a5c1cc4ae78c0a2b963fa88e295c70ae40f4825e95c32b0404f4adf8d321f043604add9206204256dc6650d360ab43624ad990a22b5e497888295ab0f643ed876e959f210c566c91d11092aae04f8609153b204448188dc8d7f180c265860887331b5428786d70c3e18b436786cd14ca286453486831556291c35f895f00ca13fc1cc899f1576275c1a18ad3153a0ed41468acd155217044218a630fde06944428456959b1b5428786d714321b3c53486830d7e257c27f8abb13ae1b34316861f1556291c5698a9d051a01941cc899f076a2b3c5668a5495a71a0c15f8aa495770b1455d4acd891a1b5428786cd0c5a187c36b8a190d9e29a45558a470c560d0c01c8aa91086211c3f787f3110a227422b849f030a06942b18a63158b1f6430d43998d0603442e683990026131a554c2170036087a35fc6d50a1e1b34316861f0dae28643678a691556291c341862500f61afc5528a9d05262aa44cf81a1076a016c12488510fda203404e84e509d2295453185c1159d2aa636a850f0d9a18b430f86d714321b3c5348aab148e1a0c5528a9d052618ac068806f0b9a0f940a78acf1552061452a87d909ca2b3453146bf8daa143c3678a690d061b5c50c86cd158a267c068806f0b9a0f941cc876f00261afc2634ac584ee01ec36a850f0d9a18b430f86d714321b3c5348aab148e1a0c31581a1158a2b3c52a848d00661394568c09f15921272567c4930cc613dc24184ab0002131a566c07b091a00cc2be84991597027c564c899158f24744074ac584ee01ec28785ab0b8212d425d8a6309d22b1430488dd0fe2204404e809f00b600c454e82b913ad2b1628785630afa29542498ac38cc6129a555c50f0d060f643ed8aab05620b0c3b78277058e28144eb85c10b9a257c0fb808714c6267c01884e90346027c10c8ac1901e2afe48e8842957b24bc416439987ca1dbc3b682ff029a1f041cc8750927324ec49c48558fe2215255dc66503da011455cc22b0c7e1b1255bc603156b208c48e88da956706dc0494ab189462abe46d8aad923a2262555c3d90fb62aa6341876f096a2a9e36586330d8d2a960388aa383de2a861f1825e952f1b5436b861f0c4a1b3c54b4a9f8d12097a54dc89b1533240c4124a97952609dc2878a19152e0a6c14e8291148e257c54e83d500ca2a6c0f7825e952f143c50c8a9304ee275c0f68a97052e2a7454d80711532097a54bc50f1432275c0f68a9304ee2a5c4af8a9504fe01145238a0506ba08041134a97953a2a6c54b4a9d8a1e27ba54dc50f0d1229a254bca971533143c50c83e314d12a5e287895f1516275a54ac29515271acc26686aa95230aac1364a8f85122a3634986b095170adc0f5806304bd) (ReplayFast.packedGroup 6 0x17ac2b04dab8bd22cf42b04da98cca0b0c1144ae38d0e2b8a6d3c421030136963f286169b4717ac0c04da187aa0b6a6cfc7931975367625a86189b372cf439f4d998cc2365e2c7873e9b1716346c54d9580d2170c0e5814e9b2713bc3004d918846363e1a8831a9b1b16246c5c5e90ac121ae48e886a9b13168c30a4d87883e105c1214d8586da058a6c1c35b1aad36063ef86610d952c0649d8b00956702bc55980b49aff14442c88d7d8906129a614c5d5185135ee3e3869d0d8535e61ec8300975b15f45d64d778a7614426bac5ef087606026b9c0431ae3031408f4d6f8c0a14f4304453f8a7e12726b6c665057208c26b5c2db063935a63db8c7c84d31f243c7409184d2028c0484d678946007424c4d65897212cc00a4bf189fe2fc26b1c4e9035a02726b0c2ad0d36357e36184b70d9135761178d5b800a08a26acc6430459355e383873e9aab0b14117863f0d91354e16286c89aa31c1c10183189a9f0f340a64c818c62320444b4d4d8ae606b45894d4b809e3102555c28700f206b40198aaa969707bc5a54d49848609720b1c7051a8502460b180909a8f1c2439f4c05891a30126a2c7091a87164c39f4d418a26144269fc6990f1e1e1c217c42f0e9d22f62a688bd0c05230e461854c90eb1f3c3c4485d861e099c43a891d10b934f60d7890091bf238446f8606982b153430388bd982a22f269dc199105e181a638c54d0f0631c445f4d398f3a1aa25b8c081051613745b886b09a5b153426e8d2d117d34de54d81109a63064406e8d309a6b247446d86089a6707246754d3182222bc62a68af1103d34be10e8ae909412e965d284dc9a5b24744524c8d991a1282632c33507623192695c3b708a534a6077811c9a4f0a341db845698a70adc6294901818e0472074c3f901d205623f8c7f112021aca692c67b075e1acc5e4844e8ff30aac3fc4b2789ba2c9c46b48738d262a3c357c61d0d5d1fe604580aa861b02dc086430b874e0b4c22788810ff221cc185854b06192b6656c82489a472b340884d21978e1aba674c3b1017233a268fc6f71a3b1ca430f87249a2f194c68b4d1b997e2f4c3544d198d5218943904d178dae0cf43954d1585220862689c75d18f62362688ccdd021d343e03c809e9a1b067c2d886029a17005c010821a9a1300d40884c0580f600cc26e84a1174b228449d889491cb068c1dd805b180a092244fcba511c91fd63fa889e958f0ba4318886d11cf240c4734823958e208a683c799162920be41781589a0b23643044d0383da08c2680c1a319ff016c58e4cfd87620ba267dc3f7089933e65e8815899ef044467ac01702b133ce03080b499e30f6423c4cef843618bc676c48f093d33ae03380b499d30ba4673ccdb021933963258ce38cf62a52670cb0b0435337e157808b016533761748cdb9656208266cc8ff0d59335e54d811297df010c5f74cd596121282669c903113533463298cd0918b15343fa88c49837306c3594923924604443fa882899a31b5c3934ccf80f6027a666c3990e551c7638e86b2995332a40884ccb834e0442664c6f30bbe2bcc3924cc78d0e097a662c34d024119c6338804d0961330e470882698bf13ec62f4cc18de632fe3678720997b174465dc619096a185265cc7a50d1e1ac265bc1e5043d32d62508621093502ce058800101652c26584889a99672ba410f4cb18fbe1cda657c825022131b60158c6d112932b6315875c99571b7464b4ca99532087a653c06101592d4601a8b50994b20940844b5196a2087a651c6b119432f7404f4c099812099a566cacd1045327e3ae892d08ad2d4654c810895af074c5a8492d95ae24b264ec35701f9326e39187831272245a64ccc130eb9325e3598631190223f264ac1e119270ebc174484396be210a648c185023d323e24e8c8d96c21ac2434c869125e2102416c145105a1142645c85f04cd3226585821c990f240c4224c858fca186a641c21f0c622104640c92f11c931fe2e0861a98fb0fe419684549027187c10f47f39026087c3f988469827304c4964c7b925e24b263cc4dd0d562dc65b888a08fef1fdc0154c778f9217b430c4c758d662f1c3024c7380ee2c960ac8b25013d31c648e893c98df31ac10e4c6d92761fda635c84718d300ac3f987fe98cf00ac591809e98cb115c567821c98c707ac1184c6189ea317e2e1861a98bb24e44404c039086300c1244c5b959e087a62cc11d0a62049262bc72918ab1514303452d8a5a12aa629c36503d208c2628c6ff0c8d313e48f8bc50d61313620b82da98970b1c27f80b498932ffc3954c47896612b2622c70d0c8d310e2e184c698830b1411747ef8fde208a5b7cbfd16dd30fe5728606987b1e4c303439187220b7261dc5390a8a1b343904c2180ca073c6104c398d0e131a61bc36f024530d634686469867003c1184c318b862d6a617c6e10a7130b62d58677098d30ae079812298532a743034c27855e11da57ccaf90e55309631c82269847107c18d4c21815a02d415780928fdb1fb433c8c1f91ca18c260ecb4508a9306e312872a983307ac1154c178c7e08aa417c82f182b24ec46b4c13925e23f2608c5670c0d303e417893b107d303620b82d70629302e1328c0990b620fa603c51d0c113016581809c9807247442948358fe620d245bc7ed116e14a2600c0b3097202aa5ffc7f51245)) (q (ReplayFast.packedGroup 6 0x2fe62c98bf8971f2e3c4244eb989462d843564eb78b5a1b4445b4cf18fb633c275aca9904393ace1ca831c9d630f74120407d80fa0a0c04f4eaf87ce097a422c34105362112756c01902193aae05e81128a0b141402980ae9d530dbc39e4ea78e1e2efa752c3d504a93a8e5c081129817302c10e4beb8ae62faa74fc3df1d3d2fae28e852317d53a8638087369d3f17343b74e9d8f7215cc29085270c123a6e5d58bcc9d332b0410e4e978e72154c3a04e95892616244934e8381763a0c73548f18cce23c2749c7a90ea93a465e987229d1f1a1c15e8aa69d1b3a0c086490183862402745c72b1d132c2c10f4e878d0617342634e858cfe18c2741c8b710413a060238e729cff15ec7354e7d8d32191a73dc28f1905399e59e8e6696072c0c04b4e79956217fa73bc4f70cc62fca73ac80f013d39ce59d8667188d39c629081129cdf087c31486b29cdb0f7c1eb86ee9cd702ec0894d398cb234e2734c4f90159399e1b587e30e7d01ce0398c3896b713f45ad4e658fba13ec1618e638d063732730c6790d51397e5e386a89a0b22dc6824ded86862f325bcc1c516f1311e6238dec9cbb0d8c5bb4e5b8f5a1caa47bc66911ed387e575810e9bbf0d9c2c9873a983f31ec3ae4ac3853a1ab249dc5010fbe19b4360492f851e0862494c18f013d249e2808ac2924b019c1f0825e923b1edc39547698ed61da41f286ec921f377c30d490d863e1cfa484c6630a0a12aa481c2ad0d36080413748f9876e1d7247bc36f02c523c659d84a691df1fbc08948e9967619cc256455d8aa6157425648d58b1a03cc092487f884617a4387878e90fb21fc43e481990fe2062404c87f101120ae43f882a909f21fc42748d391aa234a470c8f911ed224e47c8892907b23e441e484d91f22132456c90f11592336487890c9123243c44848ab925222aa461c929124d223e494888e900b24a440248c1925223ba433c92910cd22fe49488cc9153249445448bb924a2422450c92511e120e649288389037249440d4865924a2192425c9251095223644688a091732384461452991c214a226ec8e109b9229e48188a69167247445947fb923a1fea45ac92f183d200649d88008fef24ec3fb463191d218c22a6c8c10a9922ce45f854c8a5322ec29448b1917214a2286c8b50a1922be459850c915b22c428648ab915e1432454c8ad0a19137645484dc914f229c26e48a5914a1372451c8a309b9228645584dc9003228426e402b900200aa3fdc7fb005536f606d8e1e956f037455b4845806a21121f7c0191b790c2e1f7830a955713bc5554d3f8e1a34fa5b8c4eb16e12db601a8b6c9bb316346ec4bad8cae2eb26d5c7011b5535563328d5490e70a244394b5b83962d6a64ac3351929389e0ea8e269c330a8c70c4dc389f6370a6b9c1c31ae534ce15d8d329aa30d646a84d618cca358266fc1bd19bd30361a48c0c97c301145f04b1789022c5a588c4851621396620f826c9caf2ddc2c88e530022157c2544e55884a05e2729c591024939462aa855f095934d6411809e98670da46198b7696bf34d4251489991322d7c3544e499c921aa2727c1eb04b1393665086b29c970e1416d489b91ba240c44d8d669c93241454b84a29c8f0f6c722c07304bd390e2d584c6989b0c6c62683189c83065c30348e791ce18c269acd351131309661282309c7f1cfc71ec7d70ddd38ee014821c9c7307e4191821c9c6f07e4198821c9c6b144471784fd0b1a30840788dc708d2049257dc33115f538ce23484590f1d2a2e1ed8a8a9c6301946254e2f89fa019405a4e2d87ae38ae068814e9c531f843644e278fca141c30b4d0386ba340a712c2a91c4708041174e218216151c3004e1f831e01dc0888823013138760bf817b084203ea70dc41102b138661e2823d04a9385e1ef84749c2b1f94709c4fb0c2d384610f8ae90945383e33c86b2913b1b3c64147ff843a211c47087ff113a00ac2a184a09c1b2dcc1334e0b9592026a3fec9030ffa00aa5f6cbed02b12ade2b485d7156e0442704c2050c8d227e44f86309c0f1b3c3954e058222152c3944e038baa181a700c7d30ddd2bbe1a58aee9bff044c2a181089bfb17ac6dd4dfb811606026fcc0f306ae04926fbc58909ea37b26fac073029d317e3ef8c5e966b2cd42294df3869a37c606581229a8f0d646a3482780e207ac00a4811910e222448188e11022209c04f801f199537be2e08bf69bdb120c2584deb892612a26f4c3df0b9a053a6f3c507016137963438ba09bc70e3c3a74de181b6044243cc92f10f12d6e2e18b5b1bbf153c30b4ddd843a00a42504ddb838e317a6dac0f1037236d26ecc1d30242156c65d4dd78b4618426eac077013d2e8612c8ba104bd2c8e591802a9ba717ac0e080f51b4d374621a831a91c71c1c611484591ba238c481888d108a20a410e80250221373e04f801f0221373633286ca9b97036c5e8c15517a204426e4cc491051371e2f581c10c31371627784a0926f223449b4dc38b821a0c2634dc18b8606d430b4dbf8de215826dec027003e2b2c2504db1836a36c2403c8f9100d36ee2e181b50c2536e61fc8c7298bb107c168831c8f03115462e87809b6f0db43f086610e7d36762c681d3169b1f442f48d9d169936d62f78db298c307346304db3885206026d8c58909ea170c2f586129b5f06fc0c04dad967a) (ReplayFast.packedGroup 6 0x41d61b681d30fc6048429b873aa0e70d4c5df50718a821c8a837c0cd20db166429c4e3d86da361471e873ca0d71214256506991ba1822833c2b503d23092832c0cb16ed418e2498e72a0c307b4577494183da012457748638f062504431505f86d241760e98f8498330ad460c505b8bd210763c3878f083a1d3a82cc36b1dc1415e0f582b506d20124612505582be02326adc3511ab63d821c0c2a90701414e15a81eb045136a65aa80051b514146385878ea09f1f3c799504d8cd21c14733504b86a23e926d9c1c10bda36ca824c41d08e5411e0cd904580b60272803c1b3200d410e05c819b0219400e0d99002a08306a4303503f83763e1281ec6e7060140ee1508c24a07306bc6944fe981e63fa27d7cfaf08ad40de3dc8454a06b17040658599090e3bf2819c57d0c0d40c615c8d5e97932f2422b502f8f9a1e3a7ecc2ad1fb140b61008646a057174c45c4b198b8601bc58c46d98db20ce45e644d589ca126c26a809ea05340a40924b49969240a60018120a04f06cc0a750258e021efc39b4b718d262dc2589c07f0bb62c4a811c6d9064e1caa810c197203f176c303501d872a0b6a80dc4b50edd40660d4803b013d084e39082130e492df65be8456a02f13a42e990158de63052809c5eb0b1a184a6d1c4351b4540463d3900aa01f16b47fe4cdb99b60b9a806c5ad0c11402e2ec8606973b0a8c5ce500986d2049a20bc41708461d423b6c76f0eda1f143a85007825e05f2802c1a11ef1400e097817ea00316f429c4fff8b6218127fec5d91ff71e642ff4c4389f6310a7fcc7450eb13fde1ed814e9feb17643cf86069fe716bc0d18f5a9fe31ea4369872a9fdf147c5e64b9d88322e727f6c5b10c113fae20f83491fd31c4418d4fe7836e1fe27f2c1bd0ff13f8e37285389e6b3cd42374fe187aa09027efc74f0f113f5e7eb826e9fbb16c43004fdb840a3f6621a82729faf09cc20c82409733195c5cc4fd58b1a047a714c2c71c513f4e5bd86029fa30b5c1e582f89f9f10a43c74fcd81723ee2044c0890bc205627e5c19101ba05627e4c6830cc22b7a5becb7d0c0d2fe60788bf89f8f06f40494fc58f660d040d58d269f8717740c986029f832cf476e4fbf835618227dec0d300292f5e5eb88489f77109c23b4fb99f2604327dbc3af048d3ed60e78fb3808602d266dccdb02252ae60f5868715713ec63c98ee09f5f221443582e29f5b2c2c6f64c2b8b2630aa7d5c3af08ad34a61ab8d289f532c442ce84850c6e12a25dcc0f30b262ee27d3c59f024d3ce646d85251e713e961028c229f4720a40864fa1858e3d2a7cfc84704353e7615582729f37181c26b86b09f331d2c1d04ea18b263a827cbc3d508dd3e56574821a9f2730fc4144f91910e114a7c7c7dd0b8a185a7c6c4d30d593e2e2718f898d261ab27c3c6871eed3e162cc80cd024d3e0e2e08f6e9f031d2c3c44f7f8d0a2a9a6f3c1d51bcd3df63f28aa69ef702242f084dc9ef30ee422b4f77890e16ec2634f75890e14427b9c44f089a1e4c0c2890e95db0aac5764f71815e0eb40494f6f967a1f5430d4e2b87ca38aa7b6c4c9093d0f1e2dd84f50b2a186a0a3c3c7025e01bc0a34f6b84e609d415182409ed316f459e86109ecf0b047b2c1ed18493d8e0658b0e9ec30d4457e4f5f81e637ca7aec6450c6e08aa1d6c1bf1c5d0e0671282011ab508d616983ad046a0e027adc5730f6a18227aac56903263d527acc6cf0c613d5e6438bc51cdd3b962e48ee49eab03740884f538e8218d439d4f518c9e0a447a7c1e315513d360ea87e316413c467888f0e9e971a0c3ed8aa69e9303745e84f47884e1a7c139477f8baa1bcc3bf4f4581ba04327a1cb3b06d608bc3228643095a14d439e4c858a0232125abc7d116ad3d0660f88408a7f195429f8f2a9e7f03242df81489e7b2f1c3034f3b81de048279cc7ef02153cde36987209e6b0e141204f33858619946af4f318c7a1b02797c6690dfe1cfa796c0cf02453cae32a84a29e531f8433087070e713c9e1ed8b1895832b045544f258e821cfc29a8641094d3c8e0918f21837203f278fc80f157e085610e862304293c7621382729d97171c7654f1b83a63c662dd8efa9e2f03247784f15836617247784f138c561c9a788cf091051315662a8d1c9e1f03840884f0d956a3432785c28f043d315e5568cd311b6247c62b4f0995ca2ffc62b4b8d86ba07a45c64f078f6a181a768ced1108d0bfe18082ff06920b72581cb0304913c166898d6e9e0701a42e484c69e031a243b74eff8cc21a646af4c418cca310277ec6e70a713b763308edc9df713ec6424ef98c2207042fa47f38cf22e3a050c7f301413bde2cf8ef58b92032429c4ef3990e24ba778c3db1be939e62be87b51cf13bbe383873c9ddb19fc6414bcb9796115a775c599038e3ba606481269dcf0f1c1ef874e9dcb0f5c0a74ab195621802771c7e105860dac6af863b1dc31cfc76fc52f0e713b763ef87409bcf0b1c6f34edb8f863b6638784370f1d3b5e2f487cd0c313b56490872a9da713ec2e087d9121d3b465ed80969d9f128c766cb090e553b2e1ee876e96e7099c5b986ac99b31fec66c4ec98a4a127a763c7ef12363a8a762c3a507da11d2761c2c31b993b0603b87f69d7f1f9427d85c3039a243a675c1c319d5216649b8858971f2e3c10f4ebd86de08b275dc3e304b9))) (q (q (ReplayFast.packedGroup 6 0x334619e8cd0a1830a4486050a58c7642926d7c08b1b5d425e2f690c2a0eb1f8c84b488d80fe22327ecc5a320e92e662768b9883ff07fc7ec4feb840a3faa7b3c35d1ecd3c5e0e28f169f0f01c47c34ecb8d123b2a75bc5731d6d395e0258e56a0ff16548b9470f81ea1c3a833c0692215417e1a9907ea0070d74833441b8836400a809c1bb20253f9e024905e9f53013c7f34c2b86b630aa7c7c1cd1f1d2d5e0e08b569e37166478d4b7980963ea243fc7d110fd031e0638b78a337081434f8274a333072c2e182bf00e6001c7174ba98ca219fc5d44ecf8ca211f436a8ecea32f15dc3958b091acd46561ea825704be08f400482fea32713dc58851918e1a10e4077831b063a0d3416d518f89fe02ca8c6c73f0e7214bc3774edd89f63b728c5c50f0a9e1cfc39b83610ddd462637c840d061d36de8af8bfb1b6d461e3838e08a30b0d0414082149087193c0f190c1108608628c1c341033a0422752c1ef1d49460621187c5056a11c28bfc61d0c4a2f328bec6530daa1c9a7e1c5dd1f86036c417517b83c618844974d5b8406356a8bcc581066645c28bbc04906de2dda662c0f319893b1e3048ec711b50c4618880faa2eb034c0308014a2e716f42808ac4a2e31e7c37a8724a2df1994362863d0c7e12ac009822aa2db0804150822aa2d70e5c3c851698c9a12728b3c1ad0c0936fe39587230ac636fa723c2bd1c8d45964308266a2c70cec08947098e120d546264d458cc235126ebc7df1bad458621582daa2bf19843f08d84a1031f3c8404e478d0e391a783c5671e0d457615890aea2b70cdc0d38dfea2b30a9c3624c11835a174c6084e9b835a13a42e985670f723a6c30351578c0e2abc65a51558dfe454e0df85f4a2a30b14362514f8be61e3a8a6c1bd012602ba7a2c69510012bc6329872681bb15a406e8af11e89452e48f8cd3093d452633385a1094d2b6656c8456846319a41b782309fab07447ea5147864e1b5c39550f989ce43e27c4c67b1f1141c636b8653067a41c468b51459eda128a8a1c2c51b9945065d58606a05715a4815513f83be086a89ec1d50b8644ee0348b3085cb00bc0d485691e1d0b86170862d05c9401e20d9006883312442e98b00873b0f1411e8419073944e61d987b108ad44de62b84a0a1cf439c22651358ba63052899c5d309d230527cfcc691f3d44c60d685670f722c52897c0750fed44b61a98312a2570a0c894c03f0439449e2d186188107020c892c1fb0fed448e37b833115e94486669854ca23f2c24393511d8f8e1cfa88dc29b1971446637987a115e9445e3fb881ea22b209440f8cd31602132c25051138f722bca494c077125144460d486008e1f1c3c21c831a82af1b5c0ab510f86d61f2c23b510d8f6a1caa885c1c91bd144261db8beca20f0d140ce8110a20b0d14881c56f1e1d44063fb90ff907e086287ec02f0ad213a469a8f0e9c77007471d50fb8de22bd2579c6f701d60cb45798d1c927f0ffc3c184dd127d43e63dd869310e643de40088fa9cc713fc3e08e62a1eb06f4879c2c1180143c604285e121b139560de808b1ca943be3358053095543b60178ccaa1d71c8c2a0872aa1d31a643328646a1cf221c6438214a1cb345c0f28e88a1c707d410e50e18836060286fc36d03a6168c09050dd8be205f286dc6f921b31ff42a65045852e411286bc03f00f90e9e1d3844ca1ab103413350d38c521ab2644cc890e5139f63858e7ca1a3194425150cf8f263a3a866c687154d31f6274828301024062546c2851519055e0f282e682a731f41fc8889106a055c26c8152a19707dc142821ca1931f1c84f41838302060c0d981309a3719e468d50c789ca00fc25050c5807a160c2504f9d83fe0aac7ce826f015e10ac03182409b5f10d46d74dcf99862f6c6e750c3887240ba860c64f0cf61ab2696c6f91a591abe35786b0a17f192c3798af4a17b13c401984a0a1772c045e750a383d60ad45d04edd8fca198459e8edd21461cfc1b090bb0a1e1bbc2e08f4b08ce3dba85dcb3d0fca14442dd8f190c22119c0e08eff0be9428e59e87e50c761bfc38286c10a22130477c8f189dbb2cf433087e50e6e3b7431d90a30e0a119c78c8510a1731a3c3ce86b0a16f1e9434786af19713d160c98f44a16b1e440be812f0e9d42ce13a8273047a0b3a858c7a7080234ea857c7c70d3a357a856c6b10d66135c33b8e430bfd3a062498e80a157018c854c0430155429e5cb804b0959429631a8d5ea14718d43644ee783923b9c23a491d868a2472689cd0d078216c468950a186661bdc5798d1e99ef180c46d88d70fde2d0467b509f8e021e3a84ec7fb1149004600880030951149e3da85270a421cac5d58f5a80cf072c03380b098eb06943dd8c7487270e5c1c98274a13719bc3e387011a870dbc6a150998222146c0844fcb8bc23f2a59cc0db005e2ce284bc5a106aa1c0c39f488d89d2176c4464cf5803233d284ac1a70212146c66550938e060c52848c7df1641423e04387f6a11b1eec4228fbe9b5b1c146d6508b8a4a044a844c0c7035e0482813c3d7204d421e2a581108a47148c3955037835a40da842c3d5057a11e26a4c2d71a91420e1ea81ef0601216642c8246828f06cc0a350818d32107283fc0ef16a541f614e86b297cf16fc0e6861a8b97172c5f3507b8dfe1cda83cc5d10ac141de37085bd20dd) (ReplayFast.packedGroup 6 0x30925a4c1b901e22d2295fc0c500de37a295ec5af11614aee48286ae964b01fc2008b24a573174c245856522ad4ade3728bd8a56b19ec14b8a92a55f17249574cc787aa331a959c1ed17b14ac60cb9032a55f0f5c91952ad8d36461a88ec6ff22394a1694288dca55718ac56852a9978a2a4a953c91f21d54a960e7929f8086049a939c05b0141365e3338d969c7f2b94939849a8b1f1c1428786670b1e38fc94f52a38fc24a866d4863f1e6531262c081131d8e20a428f8c48a53f199c2c7873ca53b0f5c0688300a5370e2416d528180824a0294cc6991e653d861608f60a52f1f8433087389fbb067c7ee4ad58dce2b5294acbc71e0d40f606b903c9f4313fc7d0529383520202948c66b07014a3e1608045184936a63328da8a07b0f6481e4d7981ae07b46bc528d89ae181a945c4d90c0d4a2602691a0a50f120427b859b0cda129a941c66725054a165e286aea50713e42cd91aea5031384250527f99a622c293ec58b1a8d49ee1988ecea4f319843828d9aa4ef19ec64b52758516343a90fc421243d2f5e5eb821ca4e713443035271952e241c24e84d30d6149be45b88d89a0b1b6c2d68d04a4db2ad435f50418ba64102935c3331a3d421e8438d1c810313ac14586930102027c5ee86aea4d315bc07183331246347a92dc04f24b5499e39e81b70e0e03f267dc32119f5499646e88db178a246c8bf8b06a4bb080492e52638faa3d4a930c7df0a023c9292fc7c91e5d4976029925b855608ba8f5c50723d549662108472a4af166c3338740a4ab1ed42b9872aa4a713ec3f28e8e97631ed42b98bb080a32e5c0285251839e010c718524f8b821f74923524d83aa13f43ee8c7ea48f13f49234b1987ae2c62925ca99213149262bd85ad0f563b1a923c1d5121d36fe287882510522f145ff83991b7d491602384f92341490e1578474a22b15b488a4f0b9676199c83541e183c23c2a920c2c3247f13dc7a55115a22a043a91ec4e5247733543934fbd80de3ef291ccbab0d7d2bc63678af0a46f01a40e1814ea46b15cc682523380de053a918cbe3123948be3298dec814f121c06b806b03de00542e38689154a029c2635175808a45d2900c64b240148b68bf8a92a45703c46b95229856e4702913c071057e472a5fbc4f517ed1b2e34382b90cde13ec3ef86caa417120c249920aa44b1a6c13952238b1e124c27b8d7ca44315f4250403b80761604665521f81ea05e290ec4fd0d0e0afc6c04fef8ae61ee45728bff1fde1afa90dc57109c23caa90cc29b08ae3d5c443476f8d121704371876e985f171c617521787c2053a3b7c3e30edd485632684a2a427174c27381ab1e0d484631782e8a41f1b3c766516f89ee45ba608c4e9182139ce249804d1ce548062bd87b7052a19ec36a9201152548365e98a92a41713d48a4520989f243ba903c5bb09fa47aa902c56d2315480e14a8bc91529014624084f900a148065e9891ca3ff1f7c5ad4b7f8f6616b45bf8456a3fb16342e181c7018a184c2ad811e9d2b120c74a51fb8cfe22d27b6c6511eda43426fbc04d1bed47e62c6850703a23b5a57ccaf9089d47de14981950899348e6918456a3eb034c29c4379872e1d3a11dc3790475376e5c18ddaa3e72a6c65a405180a212a28f8c4810b3a14e28f7c4ff00ca131a8f6c66517e547ae0e88b830c3547a61b38740a3cf03540a651e58ad2330c5bd91e38356181c2a38110a3c30c7c09351df8dd614e2868c57708fa4342659c041067611f40f286551966010479551dd8ab640a25fec04317f9476e3eb86e11d95383e3d78e0ea3b32cf42dd85389bb30db43f18dd897fb0db45fe80cd039e049a5cac0cb172938d60218e349843010c6104b678cf22d9a7f2c0651fc9475e06b848700ca2c3a6f2c2bd1bc9475605e8cdd99ba044a54fc3dd153d474e136874f071a11d28e8c0bf0dbe15c423e8d04a39f199461951cd97d62eba8e5c4ff1f652fa60378be8a39311f401f8f2a958b170456251c78d9e43aa8e2c31f02212ae615c8ab8a3870b148e0c045016946fe2dd8612a37b1f2438183590e7d46ee1558092a373012409351b78f5a40128dacb3d1fc7035c7f1469d8d3a40ba8d9c69f1c113e1e27d8f86a36303340248014968b2d1404b51af808e12c28d6c56509da181a8d5c3b70b5a1d725aec7d316b946a615990aea34f0acc8d2c661215d468e24180470951468624984aaa33f120c8cec493214d46660218f848b7b16f47b74cfb84f633ea5c5c5951715465610082a90cd20dac1144e6980ca011c734518b8caa32cc65a50ad89ce42b267bc0db19ed2ea63678ba89f87064c7e150bf8f3a42fa846c1ab211939be3278e6e9d4715ec7514eff8fbe3bfa408c02f1021439619e90e49a8b0d6c6a251158916445287ec1a921f9149e2b985269b9f00bc6e750f181ce43c2850c56f21412ce60c78b389c7b1c1471e4b1389d22c4a55cc66515713dc627e8f709eaf193c7ab4f098ace3c2262bc56718ad33a60ce8ce89d9f15dc767518183de46528b9c5592315210e1488842a2df01348b740dd8bae0372608c7b9182142c62ee90b09f3b01147ce4b498b262d227a1c6671e853c962cd8f249b7b00bc6de4c33809230ca55bc193156d0c2e190830a980b13946024b6d865e2db2885c4fd2331430e1a89180810703940414929805e24a20abc33d02ad)) (q (ReplayFast.packedGroup 6 0xd9c7e0542384f20862a10c5e51001507e191821aa80f16bca03541d8aee15e44c4541b830a3fd2a0ccb091cb5505e0129094a82b12342bf865b25014e9e0d6829906864e9a408c81108ad4c160d587bb0afe00dc24684e70cb6211414d9304a82702e466d54118cba0d1c91d52358f6a48d2a07cadd208950360cc8606a81709dc8565409805e25c23aac5ad0da21d525afc347035219742778c490a422d7a9d3c65d274d333e2748ccea80f176c30051cb80ca472aa02c7b30766115a5bfc3b316fd500e03890a2a66f176c9fd9336a8030e243a74b87867a2e1a9ffc5af0c014ff62ba85db01b6064c08585210c014fee2ed93f9810a20026fdc1bd1bf543ce02290f28a4f1ed42934caf99a6009465753f7830a4fca9fac79f0df94fce13b93f180ca13e402380b4882f105c23853ef910e44e29e9c29d27a54fb65968d26a7d7203c3f78aad0226149424d53a9a75242f29f4c1a700454f9e1ad88d4a37717ac8dd511f8b06447a9f2c0df0f2a1bf29f1c3c50e9d33562c1865709c6335448e53e18d1e179460253df8d1a30129eec1a1013d1d563aa872a9633034458c53918af64e445f18e5aa7b7066c73f53d98aae004269ac19b1a6a39fa7bcc7b11ef13ab69c8819d1d593de60ce8f78a7af01646e153d5870e0c729e9c4eb00622f5a9e8c4c1121d4f3e03785caa23f447c86253cd804240629e5c1a916294f2619f8ff0a78f1f2c82c53c5837a11da9e1c19b02154f0601084dca77f00dc01c8970a77b019402181b709fe0acc05a53bb8ba22ca29dcc4e30d623234482853d09b94ede6698cec968b06845a253b58176042a9d9c03325d94ec61a28522a75f06942d786bea75b07447d94ad780922b5a9d5c29d09e200fc04d53a98a2e127297ec34525f94e261d78af8a117236c3f78579006e422c9c4492d88ae24b43ab53a789de008a9bbd37704394e962008beca70f0a9c12f4ec9806a3b2275ac341006a037c0fc8eb49d9308744238cc3270e3b229d1c341261640629d0c025198642625f5c033035a1ee42778beb16be147c8cb539f8b1a074c6624b5f8ae22fac5af4ddd874a097a011c0391bba203c04f8023004234ba6eec039155a2afc6ee533f8b664cfa5a2c3b500b62d125d3d2ed00522f5a3aacba70ea94e7607a8560a73706a49bd4ec98af2330c54b8ec902254e660cf85af1eb5452e0d492489d471ed40d485278a4e3122291c57b1d4620944148cd30a453a8e2bd81131d4614948a552fd8f7206ac97e539781b6063c84c452397fe148c24f430f8ffa21dc1874b9b87ca2e6a1f7c03307de04429cac7ab0e55396e3688e5aa71315e401b9388a72701840e591c2a7230674735538f833e39aa9c6c0df0fed4e2e05e88b6a713237446d8cd30fde126c9c3c02721314e1613b8476a7070a2c42e53818d1a1ab29bfc429213d4df63e5909ea6f700d49a5821c953300d410e8a9926993a6601a807905063a6480c5379883e3daa9bbc8471092330c5ff8ea2a67f1b4499f5375832e02629b9c793232d4dc607881af205147363dc85731d3a47329b7c1f7050208729b6c2a304e54dae1a988d4a6d31f147e7536786a603cc8145365839e010c832c35f20c94d8e1938726a6c302dc5bb535f80da0f9c0a7535d81960d9c5bb4e5d819639729adc59306b603cc0904dd5832a37529acc11f001202b28b1c0bd22c50e466c383909d8300bc06d8ec0a6af1ab45ee8928a6ab0694304535381720422599c07701b62cca9a8c57f1a5d4d3e378878ea69b064c6f0534b9b9e211a9a4cdcf12414d1e1db8c9ea68b011c27c80aea6871b4c3ae531781a6072498b534196c212725e4cbc90d654cfe1dc8c9ea67b016c582533b8f263c2279bc7ab1e6d34be01c8d2ea6730c8c637533791ae17fa99ac56509314cce2cf8538a22f07e488b53318fee23ea997c7a90d514cb66018216a6570aa478e5329853a31ba993ca9b1995430e1ee90c2a64b1e8c7014dc5891e37123bfc79f0efd4c8e233827297cb2f9478753218b623c1298fc0b90dee0372980c5ab26014c762b48f10a63707dc10c53198f9611d298bc0610b950e6e1cd874ea62b1d3c3c8531388721e3a988c4f3053e02725a2cb4508ad4c3e0d482e51e1220a275ac2991d6a332a986c07b053e027a985c5750356203c40a87ef15ca044c2908fbea613445c84c5307920a005c26e5305a51a3232981c0371e1d4c06366853898af315c6b352ff868a0d0c4b852fd9d3a312293ac4eb24e94bee20f92f98c6609ca97bc0f516a54bd62c684f50906124c979c04b095149e63ef9278a5e313f42c4849323454bbe0e38c5e959b11545669098a5db323c28b8c8c9bef19ac6fb40558ce601522acc58b0b821f5430885591b354bae33782c50451015602a822ca5d3075415d8478a5cf0f540f482f6a293138c76745a18cce168427a87df0e7e18ec320893b097a4522902c1e506764812972c66907014b8e15a92e183d601c454f52df8cf21ea4549529f83a24a7a902c041240946660e89198a5bb18ac87551eb8b7647bc8f586bd17dd3c963338f24a5b743ac7ab891ea5b319e458352d7866a087a96ac3ed04e94b4e48f8720a5a3195470852cf853a027a95fc1c5257d4b3634786fca59716bc8e852c9884e2ed2963c6e9060134ae1498d2aa58b03c484452c381e206dc81452c183d6) (q (ReplayFast.packedGroup 6 0xf8c780448b8aca174c2458c148e730d943348738a9d71ebc95c4df587c237d2a74d1e312a5539e3ce892ca4cb19643da92649cf3135c73c54e5835a06a44be54e385524b22a70c9071c1d537e33d8b8ea0631a6481854dd8d360ac46af47ed8db61fb268cc693297124b6325868f0de63462369c6d312593b7e37f87c71dbe44729e2c2c727893806382850f0b26058c700873ca9b74c2c04f51718ae606b4274917117563fd2a3ec7b909c251f45e64d7f8cc613dc6bf54d985d22cb47b953d189f61f949e88f7ca9af0ebc13d8ad8a9ab15cc2ba8988a9a71a0c37087d329a31cdc31d86c0a99f1944395492d876624b2a66c1891639532e2bf81a919ae4512409c82116562094643828d10263252a64c68722b1531e245856d09ca47cc8ad4ee38cca3b8a7bec4fb1ef9038e2b780e30dee2c02a19c455110e22245e2883528661abaa62c6e10fae524283dc7bf20f5530e27382850d2652daa3ec19928f953062dc85fea97f42cc16d486590ca0b52a5ec45722720ec42dc52d98c9e1ec496c54bb8b5e4b7c0cf926c995719e4655531988760f6c0d982a326313da6370907b1ed1483632684e30ae21eec9069144a973139ca5b536d8f260202906caad11fe1aba8a9d20d21d53da63ea84fd1642454c7b44f8d8c9a19e436e936d116a2a5c47e8f8d093952de3da8c4f24a9455639b91550c2152d627184eb12b951062bf87bb03565102a59c7b516e152c61e28130a95f13ac2e987b5034640caa56c7931d9551ce5bd9436a2c3458418c536d8cf21b7431851e3883e4db25f1cbe321d52c962f28b249e5715a48f14cf7832633da020c0411e5538fe2708e3e8eab1eac3aa533f8f5a4cfa74cc1f71d31398e1628e62a56313bc958521588fa48529c8c34527212d161498b449d5b02ec7564b5f807a2d7a986c4eb261937162b28dc480770d1c01d50418ad24102940c57f2501486e23e921aa573138495c50e58ca64392659c579196538f62c98e3c9627065c5894ce9866e33a29a1c7ad26854e9e325947280ff13a403f4e218c9a3882701c5671c054e5e23e8f6c9b4703d46d1538f8afa4e9a5c3c659170d3fce2798ff2a6ff00bc9cb53118f964dfa36cc5730db14b7e2ba938ea55f06b4988526b8ade49aa06ac0d5255d498632592dea3d7121c8f552238cc2488a336c66d24c1460615191809fcb01147f24d8d892636326fdc4251bf54dae0e9936aa727141c9c94e5d809239727dec4871f794976335925ca453018c914511d8cc24472941c48125054bbe2d192eea34713e48d1519b886e466a562c4fb15893d9e0228f6699371bd42078c9aa90315dca40489f8c96227aa55c57919ae485225ec4bd096e23c2a54c5c1030a186a44fc679113e2eda25fc4b9097e23c2a53c3390f6e43aa78bc5c91e2d52961e78132a94713ac0d687bb2571528603582bb153d527e15d825ea93b1e847674ebd8cd23af2a4dc7bb0b0d3cee1ad8f3aa9331f7c2cb8736a6870ecc9a154978da64e52774c1c51dd152561aa94938e0e3132a48c36d0b3e3d4aa47c1cf18b14ac62eb92b080ab0dbc02a46738ce612ba064c0c90386049a655c7b119554b5e14d92d6a91b15ac68e548ba5fe277a843c3450f6e421a0f4c35d03d20f5415a825505f20e461c8846e81430a641a180a0995319542b68ca8a9131bc43235487839a2cc2777c34f1ddd1c7644b8aad116a23fc38e54858dca165ca424e038f3e380aa42c3610fc63d4aa41c9211a3952063299480a8ff138c3dd81990bb651faa40c4e328e951fe90d8aaf286d34863718d20a8fb176c8a04e7989da39e2a3dc58b0e0a1f242f4869f04d21e1c30884310b821d3aa3cc7b9120e2ffc1cc922ea8ef08cc12e443f86360c6416b843ea8eb1b542518ecf1c22225c35388b4a8e71b5492a4aa18d122a82a29c5af28a551c638892f6a8df1b547fa88db123645e2a36c65325f951ae37194698fa63a5a90ac5792429519e0d494658f6a0202a31c64d14fd518638590e89fff1ebc7ff545f920e1aba8acc69b22b136363858d8c97ef17045cf8bf6a8bb1f3c747545b91ce2ffc33b94598e561e4c55354578aa6191aa2ac70b1b154dd6200818b08a94af62b992bc80ff01fc9ba526f8b5e49bc9d74e218cf609fc7c542f985f214dc17b43c38f5e067c2d884e70d662f14710439f87860b5c1cf4f2d8b3e0d9c7964bd98a5e2f62a29c67b18e93cae2bc849f09923caa7b6c5771ed9471e3d691c68797096412f83cb0485514602c82489c4315a441288dd1c412a860f4806b056e2a82a27c5ed1b8151361f6831a9dcb1e64805406980d2072406a8ee4a0db0abc60040cf819e41b22dfc5bf16b1512e30c852b0c2d5126139826f08560902974c3d525d13f861e18fe0a88f0f5c23742fb85ae0beaa22c39108e12d0e5a182669b0f361c2375443837e17ac30c544189ce323435884d11e794a2e273829d251550fe2878a62a87b1eec0d68ca389d6328aa1dc3470a4d328e03d8031053a328a893c1d1224d50e60cc85db286f181428a8606a86b15ec48e528ba03206a49455433899e50c626581589a431c043df87388cfb15d42d6867d1a423efaa17cee70f1550b63a582a1048550ae1af8f96a8531384558409d906a025c04e84cb19e9509e0d68feea21f06f4214910e9c7f203c40a8aad1c7d4d860c29360a84b) (ReplayFast.packedGroup 6 0x9dc0c2858d01e240a418f85eb19761e4c97a95912b2e00c43788561091242d432787f2974f00e45d347e7830a16340789029063e17ac65d879325ea2fbcacd87e70fca3b4c27d87df1b76567eacf95a192ba29140d0899cab3f4f4c4a7896912ce00e432a86db0aee56667669396a7a700cc2728ecf149e06844d347e7830a16342f580f12b362fbc814831f19761e4c97a87e72766259452d8a4d006613943f18ecf14fd4ecea5a87930b1a4f4c4ae89d5148a193c018829d1b3a4d9c9d98f5714c228a436a891f0dea1c8a9e9c79327a6253c4ad80390fc645244b353d3891a193423e87930066452424e8aad152e23fc42393b313a60a7473753b38f2616346ce93670fc62a1c51989df0d1e07e49e947e7830a16342f580f12b362fbc814831f19764bd4ac89597034256742e180c500de48cc08f8149005a04bc2c685eb1b76137c07886f10ac2122465d831f2b221e4c3f390b5863e296c4ee847d0caa3b3c14c849d14fe2a5c1ad8367108e28c471c8a1e8fcf16342f58dbb09be03c42b0848919760c7cac88793053e1f9c4ea8ecf0c9a56649d947e7853e0e942c685eb1b76137c07885610c7a1914220831f19761e4c7ab9593110e113c1f68181011e09b412083e7216a1f9aacec31f0f2626944c8899d053e13c4ac980311d9e269aacdc049023e003c7ae85610c6a190c1155597830a16340789029063e17ac65d92f52b220684acb4ba78cb62e9aacbd597053e0a644ee55978b1a03c4814831f0bd632ec3c99597134a296c4ee85c3018a01bc272848d006611f476786552466052424e8a7f074a04bc66987c91482221c54183f5089d565e18f858d0bd632ec3c984eb2b2e275424680330c9a4524976959993be1a3c3e489e2ab2f13ac18f858d0bd632ec3c980f10c9e00c47ab891f2b26565452e89a7091a4ecc347868d0d262a1c506870b0f8610ec85a55958daa1c8aac9c793063e13ac0188f57110e03c41ad8dad0faa1f241b384892b2628a450b8a5f14c20fec5ba55938062193c275847d276612743478aad151223fc96c55918f26253c4ae896500721954246829b09c6452497689670d1e1f244b5558f88fa25bc2bc924f17c227149df86db24fe32d2a4ec34529394e76388939cab1b1774a1b558b80925626332958783d645b2ac0c5892b0156162789214ab0716246be55818cc635f2355c28b0d221aaaabfc70b1f9d55f60cd9352aaf71e7493d46d18da21e54395490d81b215544868110aaf3155439f835501ed4dee197937aaaef0dac1c0557581be00bc199811083eb0cc40fa8214a4b30d4c92c400d801a00042554f1f9e3e025aab9c66b009a4182ab8cb97009603140e28126aadf0d1c9a6556d86d2012408e556b972e55a6025811e96930db45a4556783ee1fda8b1c57522c555962749437153a333aab0c7bb035a13a42ed943711ba235c56e8b4119ea4c32755c1ad066e15d40178eaa9f230a7c3d295611f212dd63cd8b74aac7123424e85170941558656e807b261a1a3c00e88a69d23192c3db86f51d2242daaafc5010ce1557648b8720aab7037c2bc87f72ab3225465a555789d600cc24692eca83f07e4a0f555583a24d72380c7010bd209a2aa9c367257955461b792bcaa9f139c0cc85db27f6235ca1b51278f9217a48934bb980862ee2aa6c0352a91552e00c8cdca68f16b433f9346aa93078c273864f29bd551e26b85feaa8b15d47df51ab8db646aaaa1c31f213155063e48786a80f15c40c684e1280d54fe2f29360a0d311f42768579242a52ac669852120d14586079820522c23fa2a9ec5930cc20d6c6f98e00a21b1604886553b990e2aa2a9cc625171d54dea94821aaa6b06c46795533806a4aa2936c0bb033e16bc936810caa63018c752552f840643a2a96c665205954ae27690d0aa5300a400d849eaa4f194423e8d66aa4b1ee49d78ab52a470d1475655218c961e743954061839201840555361832210040ac4b818af6247c4128b81021d4af602180c503862dda7adc8dd0b5e4af49b08f5a86e70bcc1b9551f831a547a653c0430386329a9ffc57327fd4d660219358aa3f15cca03551d86ae352aa8dc1bf016154661018d90963f2c7c868542383c6508aa8bc2832a0d545640a8cceaa2707dc1418f1f199d544655793aeaa1f13842ec8ba52a1b15c42708cb49b93036c6e490989f470a7c85b4e9d8aea192c74e8fef1f453d8626b943680a7014c3358f60aa171e8c34886aeaa130394a7d550780f600cc04f55058d2a021c4005503920a23fc26e9501957e00a410c54ff89ce2a32954c64f0e563a2c48f8629255153f6197864f006a432a706ce0d0d5d44960439124a9f700e40fc8c6d22d153e644a94218d1e5082a18c4e3232d208e84a882326191da634c8d528b8b4264412881f19a62d04a188cb48a5b17143b444af8a5a12ba9cac6cf272941263e590489aa719946a950018dce4002749c6790d9e3a4a627c4e30b061edc66a8657123a134c62754f78f8e1e3a702c8471092330c5ff8e0495c70e9457154f5967a53ca8f4c6e50cc2167c8f44f298dca3ca28fdc6cf23f553ce37286611ddd509637294249983262c660898c98b70a3462d8d26a91b15b4412891f0222152ca464fc18dca0d947e054f18f663432744c7ad0d9e194c74490ea95ab1a0c2e38ad4a9df10041dc8f90a9db))))) (q (q (q (ReplayFast.packedGroup 6 0x573627e81d10c25550619d957c8e0703bc099442f8e065504217826898ab159c62a55cb891e159489095c9891e00cc65a55c7807207dc0f28218aacf00e4ab350718ca607948388b0b1551571633f8f04ab871eacad855c18d1a357aadfca9b2b6956f68208ab505c956ee01b92b8a90715a48159482ab730d1c2b384e70ba606ac9328f06ab6f0cec7a855b5806e32d2ad9c6dd1e0956c62d885fea67307e499c55af89f61f7c30d55ad8d9e3352240c48109ea2e2aad5c68f1cc13c4e3288b01112a245c7899144ab531bc43c855a786de049aad2c299068215b49f455a38c0e2f1c67155a18bbe4462acfc0870d262004acec8fb0d514cee03d84e9035243f4172827710524cec361518583ee461262acae517fe3152979c485172e4bcaacdc485008e2e2aacbc5031715529e36b94a68a6b14d429b8014ab2707b481e5335891e193499a4f598ca63d62601cf510522300aac8c1e71169168e2d18ea8aa8f067474155378072210444b9536a8c71a3c65153d385361b549dac7b725514ece9a181e70cf632029a1c64d09c6359a9a0c039272d485e05f82e8a16b1edc14d92a89d77170c90b4a99865e2a62742c29b0f7600c40d6943d09ae5592722c1e5283d36ae36d8c4f83c63a12609d5470d512dd61f382b903d61a147224aa18daa00dc27186570aee313c90a8cd3155a209448f88ff24c229445508a270666037c88691490222043c5258793030a02f405d85c1121e28544cd84b91c552a862719215155a23fc93086572172203c66988dd104a15dc5288a53182603d42f7843916ea1e4c550914896eb1c445298b750f1e1e2c1308f8b1c4218fc3a5867713d60c7412182db00e207bc75d4c13936e304c06d93fd12b6292c27e85c10f86243c5ad8185191f4ed44cd4b7594a6280434f8a011db2294a550c0370daa313c1998347067e12342bb84e30cae128455688ff24c211f485c880f19a6247c44a850b191e1c845b284db0d261bf433d8911107a07f43fb81012a0e294450a89d313d62a844ad4acf8cae507424684e3159e2dd401b84a1155a203c609895b0daa313a609c9292a0e069c4db4b7589c6123432b8975129225f423e869300661edc6474acf89c6123432b941d16ea00dc2508cd3155a209446e880f11fe42e46098acf138e24a44b54c13806e304c4a693fd12c5304e4949507035226fa5bac4e3091a195ca0e896f12ea2524a9393e10d2622544c693fb130a2b3e609941d159e36ac4a4803316e936aea0e8c13159e00dc5bac5e90fa21c2c211878b10fe18fc319868d0cae123427184a125da2ab454b87a9101e23fc42386ad16ea061465d8555063a0c6c18f834906a20b6c3a58a0f219627825bac4e316ea541c1a890530cf62542609c989141a259c4e1847d0c9a00dc0c7848d09c6021c5684b758cae4efc24684e309422ab454b880f108e2dd44a98949129e2ebe1a390ca96eb138c93a9507053a272a567c657091a138c5678b75129a254c4ab8949010a07ec01b955a96eb123403d8033217a22545ba896f136a26c45d3c1fb2ab52dd60c78975010625e2567c657091a138c567896f12ea252423e8085051600cc5684acf89c6123432b8577006e128444a8cd3155a20944078acf129a254c0418956959f55d493a89fe90d3367438585e9167a32ec0e088690f1e21fc22d80f71b3618dc6d548698e1618cc31e95791b551fce18f89b709ca0db476789c28fcf06540d0898e88d316340c285eb01e24bd465d879320520c7c3f3827708d21fcc3098dbb0b56170485a804326b2047c04580b70196304c5d786df10d227545228a5f03ca0ecc174886d10e2321c49b8aa90c3a1d72434c6df063e1e4c23e8acf26821b7c5278a8513be0ecc0f2865505d221a45544acf863e1e4c3ef835b0f922e9c5408a83149a27745188a0b07fe00e432a8e39159e2dd25d3c47d09c619349a189e115121a3c5d353438dbe19e45498c9711fa079463d899113a60ec43ae4baf8f26285c50a8a23139a27f423e86db007219540fb8baf042a288442487df120e4b6450f4c1384ee0c7c1b782c52452304c50b8a1f1446288423e84e30c9a1b6c8cb4c13a766296c5228a5f14ba19e49308c1326854ece9d9865128c54ece23e86df175e29fc5278a8513ee138c655c1e719552ebe2bb8baea16b16342f581850fe6184c2d58dbb197603c481487e708d20c7c3c992f52b4211f485a80491cba0dbc08f93d3016e25544b386df268315dc3288baea16b16342f581850fe6184c2e08dbb197603c481487e708d20c7c3c992f52b3e1f7c85a9591034256723f9c1850b1a17ac65d80f120521f9c2348277063e4bd426f84fb096a13f43f993411cba032c16793b32b2206846fa959ca6830c7c3c98a17142a255450f847d091a00cc3269149191e288434787c906de564c4f147f389fa12cc27d84df030a16342f58cbb01e240a43f3846904ee0c7c3c992f50dbe1fccacd89dd13aa253cacb86790c9a11f4246803326822a4aacdc31f00920dbc1118be92b424f4c23e896512ce19348cb55978f2627544a789e100663b3c3ea89de8fe713f425a84fb030a16342f58cbb01e240a43f3846904ee0c7c97a820903ca0b3c9d995910fe60684ace80c526be00c418f8a5f150211f4a40959315094ece27e84fb216b4ecc52647f3841213f427d84df0fce) (ReplayFast.packedGroup 6 0x137448d86f10d1a529c323866913853d963268cd3155a237448f88ff1c4226c47b289b70f76338a7b2c50f137a15942e984e30c9a30840e78bfd096a44ec4e1898f29ce1ed439089c70bfe1bc434f84270b621e3c3e289c496c7143c4de856509c6193433d933516c6225c6698aad136e22d448f88ff17fa38844e189b123f6539c36b82af138a271c4d9842706be2ed2640c063135e14444dd90e7137211f47ba89bf0ae23d944db925126ca27044d9864d0cf64d0c36f81e719013dd64dd851121ce26e423e848d00c626bc032804309fa2fbc0e880ad01260acc15589c1135a1934271867b03c600e424e88970fda22d44e286d51f06270a7b2c9bb0a22439c4dc847d00c626bc032857116c6270427f8ca7131e3d943dc87a70f66270c4e38fc913893d962d781a50ae213842468043275e474446e89b319a65434a938039138626b41b782c51ec9329e02181c3194e02d4159809296c7138432682950cf61eec228cb632685018e032806309be12d427e84b309fe13e44df89c1137212342288511137611f42b8934319a62a5c46e891f108e3dd44db87bb275e263c0e180c5246e52940a44f758c9a415c9b281cf135a26cc01c8b8703ca507c4e189b50b264d9a228c64d0086143c06689bd002a15940ef81ef03d626cc4d68039196a334c54b891f108e4b5c4db8bfd13861ed468b406380c6010ca1481c303a2073c0c289b7137e263c7ba850f090e03345bc89bd002a26e4248856503be07bc0f584e1136626b41d883350072462c228844725713dd603180432852070c4c781d1137e073c4db81850a2226ec2d790e7137213847ba89ad03d60adc55c8c250462270418f89c30c9a1b548e650e7972e124c8d14f758caa00e47ba847d091a01c4afe896f0086439ca86849d137e137c0e89428a1cf3dd4afe896f0086195401c8071112e334c595891f242e26cc0f780cb1aca50a40c281d121ce15c44df5429815a02d41528092a42f0ec40f286df242d439e7ba90e71386396c9e989c515a62702873cf7521ce143c74089bb1372123432a847d2bfa25bc02183670b2655544df85af243615c4a1487f509b2032c6158123136a03640fc802aabfb11f432a8579008245ae54d8eaca1cf14444de848725061b9405380d7137247644e289bf0f664ae27bac07106820cd41a1832912de26cc4e189b50086032c0f78c2b1eea0052228c07121ce270427f8687057e2a9c3c98451110e217c669916b0d8a456434689b103ee021c1408266a2d7198433189c313724e5c4dd850f1eee26f495c89bea1cf0a6c327844d21ce221c0fb8c87178a26c455492d9054a07944e28aa513653e460248511019a26f4248848700f60a7caf984eb137219ac5bc8b970902429c6b289bf0be61914320863d03be07b40f581ad0ba61eec87c89b3135e26c41d7867b1f2208cc1208fb710ae215426e88870d1e115c22989c7063e0c841f689b522d60c527c8c1eb135e07b44d983af09d6012428880cd012a0234137827504460fb40918f9101fa10dc4e355f1875e203456e8851110e3edcaf88452abf701342888481137e26f403d8095005e15a4afc89c12bde13dc55c89aeabf306b414f87bb162957ce2758033091a57cc4de95f912de069c2b6930d159232d2afcc033137a528c4df85110c9a1234275807b053e2e0c64e8185261a2b4440a8627120e2a4c85b87b7138e270cafac36f24bd327602480cd023e32747c255f38c9a123401984eb00f60a7c28789bb08fa2b440c287e7035a069c4df896f17060124062812722ee0c7c4e187b7229157be4a6829300f602340d3802f2bde027c406880f102a2b7442887ef155a2afc57288872be626b4afa89b9091a56d42bc856d2bef26ec28789bcabeb120c33184f70ce24a245cf8b3b137a26fc60889c2abe70d040f18215230a2aa40f9802503f226c4329861d213204444da869b138626ec2b194f313660ebc7db844d2be308cc96a55ef929a0a4c122808d005e03fc22084df09d213944df89b91d2a2e7c24186630a2226f407c86710962249c2dd89ad00021914320863d0682078c6e189c51d12270c7f1866d0fbe0dc43088d5f0bea0b24af6c437233657ae3c4831d2bd30e5c12055e580f60d140d3802f15ba321c98689c12bca26bc1498ccf013e26fc26f84e513722e7c2418671135a078c3298aa8abcb00bc0d38add261a270466986872bca09dc14c8287135a26c48b78adb1372137caf3c48d1969579603d8ccf013e26fc2728f8713723a5428845fd8bfa27144d7867f0f6626cc29d85110b62263c06985d3092216ac0218fbd03e257444e186eb0ace2bcc19c91f1136a26e41ab82030ca2310490189c08bfb27144d7867f0f6626cc36e853b0a2216c44c780d30ba612442d585fd035606b44b7894d00863ef40f895d113861bac579833923e226d44dc83570406194462089c12bc70a548a955d18b3e574289dc0d322752e965d2916899fb02dc67e55e18caa0cd40f28e10819f1b9406750ff83ee00e4ab390fe95ff1e8457f55df85623d1a01ec18f007a04420fac28303e944868908cb4abbb16cc5d44c1b8c96334c556891f11fe306aaedc29f0d5d574e0d495d2aa7318b4a9c55d98cca13ec5f955d789fa02b22d4c5a90a1e169aaeac2af1fad574e01e92b8aba30dbc064551b8a0e546aae7c29d2409)) (q (ReplayFast.packedGroup 6 0x241c85b89c725b227143df880f157e193c737821f1ea21dbaa2fc29f12de00bc0d384eb1a9a4c344e1880f102a2afc483945f135a193c1a092d91cde087c7a889c50f261dbe3dd81e5135e26fc3b789b2a9db1b8ca76545f92de00bc6a689c32be626e473995fa9f2326dcaf98f9113724676241866b233931164e0850f188a26b47c88fe7136d31162dd8487138213ac03d8095011a00c414e864f188a270c0679077136627140f286792b2226dc1b6945eab230cd43d88b8ea8bf121c2dd80cf1366079428789bd092203345c187e321be074c1e38cbb01b203f44dc85f521fe1c1c6c18423136218e431984730f12466c1c68f6a988b270432780310412143c4de8491019a2e0c275807b0e2a517c6a689b703a604847c280d901fa012c4dc8675092a15ac85e889519a62ab43fb9567123e23fc0f989b129ce271c34f8c44aa9b2d8c8f589c0a8bf0c7c28789bd092200c4a2f89c11e363e1c27d89b7135e2de414c81e313721394a46c56b2315517e03d80310922194c14e8d4d136e0d7c1a989b3136a233607593388a4f1ed42c0864b0a4e233296dc0470a22124c4dd86d50ca6320424192f1234625bc48489bf0ac600d44e084e70f6a54cc9fb85269e7b3a04941851095173d9c4d9804500ca2f844df92fb13822d8c2738f3d25b625bc4dc898f0c9a123401b857f039232d45ef8897096a12dc89d8a8b137626bc36f847d269319ecac852fb80ca0b0402284ff1896199405780931ac211ac1c052db97c226fc7b389b316c6139c4b7819f01723cf44dc848d006e15fc65a8cd3104a042c08980d901be0c7c19f89b513861c1c1018c4c9e7b2d8c4b78be1137e011424192090cd6124c3228c190a223cf44d752139362561c4d751d1936e270c80b8511137a192c02291d7090e2d8c4d98d4d12de529c01b892113722decacb9213137d41f62e98f06a02f270c4db8b631a9a25bc01b8035137226b4788c483092648226a6cf11129a405c4de8d4d12de0d140d3856f1e1e57944124d4d9a9a26fc80b85110b76121c4de8f11129a0a7c27587b70c963e4483789ad0d9a0d0c96d50179e2225342758d4d137e1edc325850f13761b547b6896f25ea26e4af98ecf068626b27b6c29f068a069c2bd934928693c466a689bf0f6e2d8c4b783451e2226f428792f1137645244dc4f1196c625bc1a28d4d137e13f403287b70a7612442b785112b3626e42718cb519a6306ca468277053606148e089ac9a9b1edc32584e70fe625345b1896f0b024bf40d58345119b26ec2878f1113791fce03d87f3136e0a7c6a691312bed1fce04a808d0f6a192c3f989bb0a1e26f424885d30ace2dc44d888cd135a0aa41008e971e8e25bc4e380e10352405a74bc20105520da482b83810c663f5a466c7f31376143c4de856700f61ed414e90e5162a26cc0c281a301aa263a3f9c07b0f6a139c325850b137a23344b787f31d2e15545cb898f137203140e292bf08fa3db4ab689c5155a26b433c88ff20f9233604a808d09ce192c0d494650a4e26c418f8347066626b44da83810552080497d47f38f6a139c28789bb1902253403d8d4d136e3a5c466898f0abe124c0e290290fe626e26a6c07b0f6a139c14f81ad261a353473cc81509ae517a466c5730f6a139c36a864b1d2e263c03780c5038a4afc59889c50b5612d425d8679119a26e423e8e791c913a5e7f981a311ba2b7404f9045053a23464d79057135923366be84a90cd6012c4d6896f068e0a7495446a78f261ed43ce87a9137e271c4e285e90b821a9c4dc84f5173e1842353c50f13761ed44df879d138e36744b7857b0f522714927894d09d601ec3c985e90e16474436a853b0c96123423e90c5180a334c55685e7104a247c40788d1119a1a9c4d98b19131e066c568904504ee2a944d746a78af60cfc05e8727021e037c37e45f98f26143c4dd8705240e365c4dc847d0c9a138c24e889519a656dc4e286a7135a23dc334904d12de3a5c1c089bf0af21b3437189b113661a4c05e88010bf222c2353c7050f26481c6cb89b909c6193428789bb08fa127444a885b112e1a9c4d986e31bbe55344b789b501be53eaadbc7930f5e1e5c4df8869138d55363828f531d2e155431c8fa5063626c41f6869303ee0a1413346a78c9a143c4dd847d05be1b7c0f288b5283e1a9c4da8cb32b8e25bc8b089b0a40f0dac1b08355135a26cc4da864f1c891c06275809f101e2afc556880b012a0234594868d0d1e1a4c4e389b10dfe109c8e892070a1e1c042ab854f137626fca8689b90cce2cbc7398647063e26b40f98214a40f109c37f87890a2226f42f994851366481c4b794c506da3f640e9874f08e603f4a52c38d2335481e07087f703e63d1c99582a3135a56dc4d751d18d1a1a4c3c7842713613cf628789bd0ba60384248928313861ed485089b51e7a26dc02989ad05220d1caa64f3d8f6a192c2b485d309ce338c0d58f3c96c71a8c0318c811eca26fc5b189b91eeb13e45bc4f65890e019490384fd0b763ddc83787630d152d8e640850f092e1254271864d00ca010c24380cd002a077c4de849100c626bc2fb85650be62d8c3158f65094200e400b8019135a475c4d98f75136e073cab68369058243cc07e80931ab6080c20f86350c66473618a8a911c97392c2374f758ba61eec87c8ce31362241447f82011172) (ReplayFast.packedGroup 6 0x158c59d8b97091219044de85f3138625bcac789c7226606140d48e311299563e73b9080a26703842e9879f0de64284a419133136a0d1c4a68053135952ae33184f7005a01340258047135a25bc4a695ef068206ac4d795130d0e45644d8545da8ba1e9c24b84e1295600b400c8037006600e44b7894d135a01946408ab32396143c34d8201030a26f424a86472a571bc424554ab89c21234a558cb52a1a54662b295f6a9571384246945d0f4e176444b8aad18f6521c3628677098a1a1c34189af138a46ac4dd850f137a4ae40d581a5035a25bc4c78ca71299521e346869b114a021c4d8545d8f4e176426f84ff09ee25344dc81ad0066123495c89bd0a1e26eca1b8aaf2a194f6633086870fbe13ec90e86cb1f0e45646c086c1129a26b428889b104ee1a3434c807b244649e40fb89c713720c7c1ff8655181244aa96dcaad11fe334c46e850b137a195496d89c10cf249ac9308a932b6e270a96dc50b137a1d4c34382bd1efa26fc27085ad0ae23ff44e387cf0d321c2c6af90810cc217444e187ab0bfd474e163875300ca379c4df925112de2a2c4d684ff27e226e42bf8655091a13849408cd3152e23748e9850f137611f436d900f189e271ca2e89aea3a70b1c9f889b9151626b432a80651bce26fc928896f091a4a0444a857f231e024c34d8075006a26f424a85f301c210643fb86f103e6420432389c70cc21bcc4e14de789fe07543f28f7d1bce4f442608093214a385434d85f50d92109c3c4863923a549ae13b829d052225344d7806312de48944df81d51c5e4fc400189b9227a1234271898f0a06270c7a68511137602ec2d9958ea44b19e432784e70f5e13b44e18f3d137215fca0a8cd3155a237447f86a909ae181c2ff8d0d030a16ac2d6898f227626ea89ac27700e22a9454f89b3001e07ac4d6875100c63e84833896f1382263c01a833b226a139c0cf80b913863cf48ed89b9137611f4a55475184ee01c454f81eb135a0f74344825b129a023414e8283138226c47a587db0d3608f425a8d5f0ed618e47a38750a26b44d44a684ed1f42270289ac27703520a741f789c1247e26e280bcbbf1372194c24684e5218a2ab44079017136e0a640d39506a02f194c5df89b909ca12348628a97108e334c4128583006a0d1c1f7819b131e170c58c806f290e26cc05b8e1f83ca387a1f7c65309ca12348628aad101e334c4128095011a160c1a383ef2aea545c13b829d136a26c44e0841f040a48925dfc095006a0d1c3298bbf13823a5428889bd1f0e15bc4d795ef03c60a3c4db8aa90a4e211c6618f0e977f01ec04a808d006a0d1c329876f053a13ac4db8527013e203c40a8abf120e432c7a88215217226c44d781f3138e0a8c7a3452789ea2e7c0c2819b131e31842e1806f0fa2184ca4393d90be9140e1a385271372140cacd92da8a4f00d42c18527123e334caf345278b060d1c3258527137a143c4dd8bb7249e2712293c583006a0d1c32580e1091e56d46698aad152e209447f8847021e432c7a880b7136226bc15794e7227a271c4c787d1084e02e423a83d5136513b632587150b022efc4dd850f137a15244d68347006a35344db90171372123c27695b50a4e334c0cf891f131e443498b86cf1389405e38a8bbf1376143c2a489ad006a0d1c4de85810f6a192c80b910d1a2e49ac36686cf136626d44e280d706924c5c841898f135e067c7028f50a02f00d448f8921190e330c8658f0f136206146bcc2af27e12efe32587150a16144c36a89bd202e2a2c4d68347006a443448f8cd32a564b6c4dc48d18ede26dc14e829711a11aae4e185490a1e26ec36a91d11516253418f836906a20d744b780f7136a26cc06f802f0af602f408788251052334c5ff9585274e54844dc89bf1b1a271a2a4d1d1151625344e1864b0a2226f46bc9519177e26e40268549226a25bc2b787211242330c355831f05ca12044df46ab9386192c8e885111af21524a8c89bd177e26e489a896f0ade1c844908a8b129a00bc070866b009a38944d880790d56124463446aba3a254645df89b9009a19ac71289b11386192c2888d790a9226f489a896f0ade1c8448f8bc501f22a2c4a681f303f6306411689b5135e07b433d8c4d0d561c344e35135890a19ac0268b97019a3f9c1b48123214e2c4409389bf01b2122426f81850ace44d22a4d519177e26e4335804d137a4744545894d1386192c2a485450dee26d41a88e2516e226c2a8cc9c323a214446bc89bd1516253432587b50f3a1ea44df89c7138a3f9c4b780f90ade5644ac987270de21bdca8c89b4ab2700bc4de80e10a2224846618f0f021e06140cd80b7279e263aac8c31f067e564c4d94bbf938647442888bbf1af31b3436b86cf136627141ae8d78a3a326dc8e8945e977f138c4de856b091e144432586a31516253401995c900f61fcc6698aad0fea26fc48f88ff188a1cac390892d01f20c7c378854b0dee271c01589b503e62efaa2fc76f1299399e39b83650ddd377e3348e668edf1104a2f8f91135a00c43b78d4d13852fee32781e52b211dbe220945f1f2226b43278031053e01ec275876f261a026c0c281a1035a01644c789bf018a170c0a4814f02660f3c1e683d3135e26cc4e2867b03c656423b7c815120e42dc96c89c7138a1bfc3df876f063e0cd44d986e31bbe2fec7a9476f902a))) (q (q (ReplayFast.packedGroup 6 0x44493a9507041a26c414b89ad135e15240f59194994f15b427295c9155a203c44a807b0922574c2e981a910021a94a834c5180a226e428789bd00c625bc2b684e52b922ab44078cd3104a00dc24880e100f622543fb8c45137e574c2e981a905ca1e4ca439507041a3ccc4d64c459dba148c4e14063977e26e46228063136e494467f4063977e26e46228063131e17f44a68c51137e4bbc0e387e7138531465df89b9188a018c4c785fd129a00cc0d690168bfb01bc27f8ca680c72efc4dc8c450a1e12544de849118a2253403280632a9a010c27f89af137e0ed42b285d3034a405c00c8039135a475c162866528ba2acc4e3869b1ac254b45f987930de217f445e4c51977e26e4622850f092a26f4248807b006613940d09017137e16ec7c384fb135e016c1498b1b1016203c5568cb50a7a15ac2a18b2913861fdc34686611bae07cc62885f4a02f2efc4dc80cd0a1e26f424392b90f721ecc4e189c51b27167c6174cff929a13940198c45019a143c4de848d1e3626fc2b285d3196a334c55688dd290e33fc683898f03464ae46c987930b623ccc4e289ad0ea20a3c4d74d07819a07142e4806f166133fe01984e5091a143c4de8565196a2ab4407807b2a0e026c0c281a300b2263c2e48b30988b143c4de89c10c9a138c5b1894d0ede00cc62288d1136e26fc6838dc5298a2ab44e288ff1c1d2efe02889b7177e2de427b84f928be27025dfc051136e14446408493129a35fc3b789c08a4713ec2918bbf1372120c3318b9f235d2efe5df85230396263c0328cff136e0d140c28651006e160c29389bb0a1e121c4de8dc31e1e2714761c8291b4b2ffc8e345278b0600dc1a2916b272d148e67f89b7068a2efc0c2894d1b9a57bc293802f138a26bc4dc87ad1f0e12343288523137533fe5df818509f601443f281d5039a26e4747894d131e123432880370b0626bc03d84e519fd2efe27d8bbf136e01443f289b9091a194480b89c523a6253462484e5218a26b45568ec31e66521c26085d11b49405e7328fa1135a405c4a64bbf89f62efc4e286831b9a3b4c0328f770a212efe1a286cf0f5a563c28889bb177e15ec4dc86512b2300dcacc558f868a13ec2878f87137a26bcaf780652386566c4d689b90072078caafc28d1d114eee9dd87e7129a553464047e7970613ec03d8527189226e44d6848d006613943288049157226bc1498c9d0a2226ec8fe847d0fce2b4264ec50f19394eee27d818503a2071c4a6898f00f6149c62483b9137226b4246803309ca19440248ab9135e0a4c33f805b15a244ce3178b049b9b253462489ad0cca149c4dc84e50066123403d84fb0b821f643418dcd0d8209dc15c868d135e57bc4b78b83158a18440c293ba9893149c4dc865109ca00cc246807b202e25bc5c19133136e0a641a18c49138a2b140c292f3813e2b44407862f25772afc55451339706194427d8f1b0fca074c4dd8e8f158a11f436a9341135e2714763ca97189d3126019829906861eb476789bb0a1e3e1c4de89af0e03078c744452789f6120c3318b9f2abe12c44d6804b202e25ba028c051138e312428789bd0922149c4e084f70cc6464c3e786991cee25bc7998e8f0d821b244e280e1135a26bc33b82b1058e00d40f189b1129a021c0fb87f718d2202c41f8c7d22f626fc7ac8edd1385149e624850f137a124402889c71d8e26fc5cf848109ea566c2dd87d1005a0134025894d0c2226b44b7807b0a4e174414e90170e02270a763d13312de3b1c899896f1892143c4de85d3092201444e3807b005e06a468386670f961bfc82c8701053a26b2899cc490a1e01444e38b9716c62534683836d0f962cba683c9c30a9244ca624c051138e120c2888493177e26fc25289c12576120c02889c70a2212944e08bbf137e26ec2ba8ec7090601444e384a513822efc4df802f09d206a43f989c31ce62cec3e589ad165e0a7418f934b240d1296385849309ee198cac7854f094d01460288511094a26fc5dfd20b25ea37dc97889c312de26b45df894c894b014425284830bb231244e087a31a0e4aee4b790a71902199c335894d138644ce95d89ac9a0f341c763c94d1e7a13b44e14d079376144401781a90fe655944e1829d1ce626b2624c05113761444252848309ee198cac88d7f24464a24922802d12de270ca6a89ad129a194c1a3879f09d206a462485211d8d0146252805112de341c4df9133129a3cf402389c32b2213b44e04d078a1e26f42ef8491094a120c5cf892713821a3c683513380f61294028896f0a1e26f42ef84910ad213a40d4913313864a1c4e0868f164e4c92028c483214e4bcc02886670cd6198c27a894d138626b44e089bf257700c43f944a58912124c28889bd0bbe12944e0868f1a0e26fc27387a32b2625bc5b1894d00f6234426e92baab2712242498511137a177c25289c10d1e341c4df9593030a067c0d4898f129a172489d55938912124c28889bd0bbe12944e0868f1a0e26fc2b484e722664c944e188dd2506229c03d894c9a0f120427a959b005a0134025894d135a25bc03d829d09d6149c59444a58ee2124c2fa851109ee12944df87e5173e16ec30844a58926144431b919312de13dc4de863d091256442b4802d008e12944a6807b035244cc4e187e129a61b244e282771a0d564633184f7090617dc25884ab2342) (ReplayFast.packedGroup 6 0x270c4db91d11a9a00d44d645f9990225bc79e88e3137226fc27e8b3d0bf2270433088d1188a1f7c90e8511137a26dc61889af090e16eca6980e10ada263c8da89c51366079c36e8ce88bf3238c4df8b3d138e26dc545924d1e9a26b44e2851124d617e24e3cc491e7a26e427188e3137e2cf427e8c8112de00dc652850f1376485455688ff1e5644d485b8679138e27143e48dee9e570a2414d8f2a994b312479e89b909c6193447189bf09fa32044b78037091a019428889bd090e16ec7bb80e10ada46d433b86892b6a26cc4e28cd3155a0cdc3d8882511fe04445838185245226b2624cf3d1372138c35188e3137e2cf427e8c8112de00dc2468065135e19ec62489b7052a44d428889bd090e16ec7bb80e10ada46d434595b513663e0c6178cd3066e061405b8ca4a26b138c32680370a1e26ec23e857916ca3ae43d28693138e51ec4d84c4995163d344d68511052217e2471cc8112de3cf44dc8037091a3ca427095b5155a2a5c47f88471892270432691a9136e2a2c90389ad226a26bc7a8829103c6388419785f9043226c44da80f903e6238a89ad1a9136e31244e08c8112de2a2c4d69225138a44d48ed85f90a2146a679e89b9189227043268c8112de3ca424684e12b6a2ab447f87bb19c64c1454789af1e5726b44d880450cd2561a624cc8112de3cf44dc8f29091a1384ada8cd3104a2ab401b84ff0cc2234462489bd135a174ca438e29136e06ac1a08f0e9bb332044b784ff00ca148c4df8dd90b0226e4023866300a2120c92289b7121212c428889bd01f217cc1a287b909121914320863d0a5603842e99483098e2bcc3798683136a271c69f86bd268a024c21b879104da0de418e4dd98a4626fc640896f1bb200dc4d68a8b136e0d146e64dd98a4626fc270857d0ca21234640896f00721284669891f068e37344db8fa1272a2712640c0631901148e3f3852312dd3736328848d0afa13843dc84a11d9e334c4dd882511ba143c03189bd1e5625ba468c50f137632044b788d1137e15d43308e81137200dc24684e12a1a334c54b88dd108e31244d686a7136e06ac8c29011136246a44e34c498cc213fc0328a8b008a0b144db80af28ba024c85789c691a3143c640896f00ca26ec62292f10a4626dc4dc89c3167a49e43ef831f1862263cafe89ad008a0b146b08f708fcf1f9c03185108fcf31244e088d1189227046e687e7135a193c28789bb1bb22e0c018829d0ede26dc9b38051136a26e40fc847d09e244a44238a97091a45a26e6c1d103a625343b789b6989337344a687e7135a31244e1915f1b5626da6e6c50f19011f9e2a489c11b9a0b140e887e69b9b15244e091d3138619948ca89b7277637344e251d386de49e23f3cb83235e0dbc4e18549138219948ca89b70a1e32043f3894ca35f0124093800f184946560e982c31865376618f8dd9136646544d680490a92270493c89c306720c9c4db936b136946566ec89b317060cd419189b7136a3e460e993669bb32e0c18f80cb253e253403185111bb2270c7c889ad06620d0c4da939f136d3e4618f8b8301964a7c4a680630a2237644e180491cba048c0e980f3136e0cb44da4b63858a1994024836f0462310400781ed0406380407e85110b3e30da2a4c5491f2223465b1894c8a932a2c82b894d135e23442a4898f00b60144031807b09d626e44dd8033091a11f404d8ac922d115261b48049018a07140938b770a22167c2a4516ba2d62704545894d005e014435584eb137226fc794848d0fe606a4ada89c3155a0dac334880f070249d44d8516b951625340178665058631146ad89bf136a06a406f805118a201ec27489b913763ca4246847d0936556c66981f3104a550c6d45017850e0a4c9094dd986ce032c93c89c10ede37644db4f298ae254626d5cdab1372195414c803100f612342728f29137e06b46678ad1101e11f455689bb2502018c4b74f2989ca123403d876f138202549ec89af2bde25bc9778063131e26ec0d0847d15a136ae3b789c1053202545df807b244625bc4de83412bde43f44d793d9137d33fe4d8828303ee00c410a8219063e077c0f181e5135e26cc67f89c30d4e144479480d7256d33fe1ea89b103ee0a0c0188215063e07d41a389b512de032c17b82d7048601c412a4a8d80620ac415e89b1135e07dc0f1892e8d4f143c4dd915f0fc219844b78051188a26e44df847d0caa01045568a97101e53744d88c7d129a13fc7d08e8f138a36ac4d745f98a1e26ec54589ad0c9e1a9c4e18b6300a225bc4dc8035091a138c23e804119662ab454b89b311fe211c1b08a8d13620abc2fc86af0d661a3c33c89c7259227122fcd5b70bf2271426d8aa5218226ba546c64f010e17e454646a799fe143c4dd86d5151626b45b1896f006a15ec353953299ff2a2c4d6833d068e26cc9b2896e959f024caeb46ab81fe25343b784eb136e01444dc8cff030a066c4c7806f1632170c4d98b31001e000c06985111376405c65989ad209a1aac4e18acf0552309280bc76f136e09dc14e89ad209a1aac6124cff929a1dbc4db80511372193424684eb005e01ec0468cff137a143c4dd847d2b0a2b44556827705160a7414b88ff136226b44d782011e8e41343a889c7138627143ce95aa99ff12343b789b709d600bc03d853b01c215b4ae4889519a62ab43fb8825101e)) (q (ReplayFast.packedGroup 6 0x575e246850f13ea25944d28a6f00f6139402d856b2b922c7455681a30342203c53b8a4d01363f9c14789dcab6f138c1018e212b6e25ac4a9870d08461a7c1548c0d048209b2adbc07b052e411c93089a8ab4f0a7414b89c8ab331b3c3d4867919324982ac9c50f14e643f453d558f868e1b3c3d4953297671c345d947778ee61ddc580557f8582356aaa6c4870b8e1a0c8f744f38f6a13cc62a551b85661f9a663c071198d4b2633092c8825f04bc0284efd8b8e3bf2a8ccf8301b653460df8050a983321c10c54ab8d9e3a2aa44c291171d0bce032804309fe470c91380ad03e20bcc0b48900a26f1ee42b58651226e12840d28cd311ba247c68e91c70a8a5302a43c4f516f1517e3c99384a8bb194436b83272475512614f87b11c9950f6038804309fe0afc8ac8ab2a53718e43198423062a1e2494d8472a8230efc78253d9a33610dc120879107260c528f5c0492b4d093e27e824e9ecb1a7c8594063823e018c0934b2396463752127c487019a010c03291eb17de00547bb824f1ec940e681c8050a78f198476f408b80a20acc045951aa77719a4616504f8d32413a9cfc7ad076e348a9cac4f7090a01c434382bd22b2131c3628ba10a5618f4002906aa71f00c4141807918dd4dae24280472b2d16fe2df8050a6a70d042b786592462440a5d7c659006a2eba61dc7b50ace35bc78385ab18754b6e0f9802929122c02964c7e118914a8e1008d5ca4d71bfc3e58ee0a4c71bfc3e48ee09a1f00cc6874c63856e318a926c1ad226948961029448a4270a6c7bc5199869a466289bc56b226d481e1618d5aa3a3039c2eb854ca39308047a351a98376014232ec0390cba4dba8b5c0eb07ee07ec187513580f20a1c04f512b836e014280bc6e124c53e463349576967307dc59c423b848e0b8c11d844c9e571fbc794c8851f892d9634684db16ca191a61ac491010a1784015854d100207cc3788c348ff31fe40284e238dee30525c4c047234613e45c44ddb8b76121c8378b8309f60334287806f038e48cc0a48ddb1b86184c3e686eb0bea05b417a9088967301ec147805b1671376601a848d0b0650426e6c4f70cc61b04263863d001936ae11e874e9aff0d343754d4d858633fe3328d5a994b13dc5bc4c818d360acc6af45ed8bda0142632c5330a561304a684c5180ae0052624c70706aa3b82622c04d090130b637f93c6977f06b4986943d102a135c4838ae5160e30b43024b678466091a129c25303e12d960f9802a96ab196c1488b64969306e402847ff8072124414c807b0ffd2a3601b857f02212a2e0229586938f01e4017828b09e6027a4e2c36b2545270e1b5804902c638f4681846d1cb92706055800b251d26fe0fb909c937b120c25549bb908e2f6c66747099b0a03cc31c870893732d2402849b7853a148a4dac2c700ca13fc8a68e30936707dc63249b1840a478a4d7c0650926120c27c91a3268a158ca0549ad8b0200d49a6498f853a00c40cb8cce92df482c288494d8d3e3b624a0c19d26a5238e0ea93d091a307dc89547f3840a107c388831d1fd60b6a3f3d18f0edf022c0284751830a38ba355c35104061c4402480f31fd231340f68e5d08ba3092353c483045a39440f68c4c8bf314442498d7e8a931994024836f046207b4700450397063e42276c6990bde1f3cabf443d855a388a1f7cb3b1af9018e1ad80fc80a313b44a6843d00a20fbc4dc89c30a9226b432a85030cc2270414e806312de17e429189be80c713b44a68549135a10f41f789c30a0619844e0829d00a226e432a8033091a139403d87e700c626fc4dd8f2908fa47245688aad034623fc4c78e0f257e27122a4c43d07de270c8b5896f00c61524288915f1381140e21e83ef138601444dc84ed129a1954281896f0bf226fc291829d050627044d887e129b917e621e84ed0d5631144e04523806612340d492811592333a281c4ed129a10f402889b900660fbc4e187e700c60db44df85111376058c79486a70f261f5c4e089c5053a2d9a21ec4ed011a25344db876f1382140c4e18dab0cc226b42918277050e0a4c80b89b1135e0014100869b120642bc1398229047a0d6421e452389da253428189c31b5626b42fc89b9091a13943b789c10a4625bcaf781a7135e541c365880f137e2ab479495b48a4713b44a68503138636ac4d685f9137200cc3b789c10cc21f9c031836f137e14444dd8163035a3ca4667847d0f2638fa281c4ed129a1dbc4e08523137e140c4d686650bf226e40198dcd068a0ce4196896f136625044da45f989da25343b789c10cca01345df848309ee25bc8d095fa8a0713b44a6876f1382148c4df807b00620a649c79131137226f433194ab090613dc8d043ef8a06270429189bf09da253402889b90bf225bc8b581a907de26b22fcc051137213b44a685031382148c4df84e918a226ec2bb952719a6247c32885f9135a01241b4866516aa4a841618d0304061e4c4d99023136917e602889b909da253428189c10a4626fc2748c51137615dca938a97108e00cc328848d08fa1b5403d808d151a33fc34d85f9138a1f6c95f94dd131e18e40d18fd70ea22b422fcca9700a226e423e92db189e26ba281c4ed129a1dbc4db8051137200cc3f989bf0fce1aac4b744ed990225bc2fc89c31bb2270427689bf11a22a2c0ea8051135a26e4271850291a3) (q (ReplayFast.packedGroup 6 0x1420bcc17900a110ce21980509663054459841af835e0142049c151012502360a8808c83030604028443b887601420b0c16100a110d621a805082d705ac02841bd837a01425a9cb5300a103de0a880f681fb054407e5645851a3d3ab21c0390f720d0c76a5641809a19ac115563f819a01241b78123207e360c07e41b5836a01426acc6691ab106de0db80fc9ab31b941b281ed1ab21cf2b02cabf123658145544b5996b20142214c42900a14c4e9898050a5bb15ac412882919a62ffc96e8cec89e706a417284f3105158f60fb8d2e81df03bc0285097a12e0142b1dc62f043d175e2eb8567068e064c7a44fdb9fb60142a06c8471cdd4ede2eb940c98c7011463151eb8b3e47aa614cc29013147ae06691ea995315b40708039260632a4412862f276d31d633c8c74a89319e4a24563986861edc7ab5637866a32dab1ac0c3021d3dfe15f8f7e837f06140df811101b60142b19c2771ab9499e066859f0cd20dbc3708c3724ce47aaa44c6690e0e2f0c75481df0d9a325a968c91f1242321c6618aeb02213b563298d6725a22a5c3168ed49a53078ca44443d8cca10f2607cd2900a12cce1478653068e2ccc6078f4eac6306140cb9259a4b20142b17c031053a0852b16ca9722d106e602491eb024606e42368d5b01f914063f285010d9158ae026836b1c49387670e8050a29b453405a5629916e208408556278fc21984a6e44ef89de1954018828300f207dca8b809b0432068cb12c1e300bd428e16180710d0e07ac851825f1ac2118c1c0562380e226f425b90a2938f06a44e356218096418a948c35d2521587e15482011fad54c636f9348a3bb074c2c691dd19754bee03284ff25f606f48e14cdf99be01421c8c1c907b60aec1b0953101a207bc1c882f6ac3b078c33f953691c70b1c471561b83c61e6c62d561986ce49e2b0bc4f71379585632a83410532008a915d22b00a12bf61b18c248b4b1a1455140a986de47ac09181b701522bf407e4055809a169433984b10c8a004c02a56138daa11f401c85770e56247c6438cd32a5354a410a446988d20142764c0390af20d0476480251a6e54a26fecdfd00a117ae2f58050ac2301940228bef03a2404c1558acea6ab16bc9aa49bd892619ac02689bc88a311f4326857108a1583e278809a9873078c62d406b89fe01ac61c4505858a141279fc1c71e7d58360d890b100a1582e2eb81931e0d58262c18333021d581e05d810e9247248c3955537916a54da7fdc187022117562ea8ffa836706cc02853cd806206b414c80e10ad20d046658dcf104a211c56e93cd0429581631690ea90eb108c3868874ac070a745cc4d3d9a7a0142078c0f100a153862b99496a8d319448cb466f8cde51a2a4cc06d07ce07ac12e4cf38a420ba25cdc0d103da0d945cd425b839633ca12bc2570016096a727c2b91c9d48be0e88e5ca05707e419482148a7f1b549174217806a0d040d59545156a42620ddc4870ac606ec4ae853f005a00d4240894912c603346528b790ace35944b284df12ce077c3278c2f042e25a4a7088488a7f06ec4ae8543090e124410a88471092330c6348907010a133c26d80510a7e2594327884317ae1ab44a886770cf201c44b485c7098e13d44b1902b0ace1eec4a48967298a256a29fc5430ac6121c652866309ee2524253856f0ad219044b38963293216ec76e95af0dca256c0da89551282252a0ddc5430ac612442b2856b0ada00e432a896312ce252410a8c6f0b76211c4248085099e136c54b890700a214fc0dd86272b5e1ab44b256018072195463784cf1a5d457633086991abe09dc76f831f1dc64574624836d129e254c4ab894903f200d404395ff8fee20fc10a492d8de6159c2e9849109ce1a3cafd892d120a22e400f84dcabf7124448f8921114e007c45c4d1b8ba6124410183511b522594273868f0f46524432486350cd619a44ae89670aca1bccaae81ed207a346c4b4555d92aa313406c86d708325572a48c351040636a44b2868f09ce0e046ad895304ee021c791d0f72a153c8618f851112ae3c844aa8325064e0c8c4a48967129e03342cf80491e4647aa790c957063e258428880d7292257ec4b386e5256e4acc002894f065e25245b78f211e594c1e273868f21824c1c42155fb81ae255c18f83310666253c4a48049256607b4612852f08da049aa48c9570df203ac18f949112ce159c1988419129e23ec48b92a112ca139ca73549181ae255c18f86e5256652444a7832f129157de21187890f1e0c6c18a85f302c211cc8a7c38905b60f643a7508f92c2123c2708cb519a6237444a85d30a221064379896b211e0d0c1a3833d0e36256c4a48955257217fc0c280d5129606342d8805112d21f141ec9258a11f258424784e1196a225420c86f312d61c5466988250bee144424384970a26453c4ad908f1292169c0879303016e06140cf894b0b9257ce03794e981aa37a48ef514f891e138465a8a97108e2ab447f8cd3123e174c32a913726de37b48bf87b9119618b458388a11a161a5c452508f92c2123c2708cb5112a10643788a97108e1fd466985f70caa125c24a8353229e2544a7480ef20be3e940f9908f12a553a62478051011a021461a95670c7218cca74514f8846078c7a8821b12ca07cc34c87cf20be453aaf7c48d0dee03ac1988f12abcb143c2b5857d14d9) (ReplayFast.packedGroup 6 0x19a402284970a1e29b4271848d092a4b9c1ac82030e0e08bc3238ee104ee0aac34686a10f2628243578785010e241418d93b91ef603bc01b8984a5cf143c8eb8a1d090e12342718a6d008a28bc0759615130a00dc26a8325287e334c973882513e6043c05b8826ac2b143c022836f23d603342cf912b2b1703f4091543f89aa56d2973c065092e12542718a6d0cd2011444a8cd3155a1fd441288ff1c4228241558201045e0c7c1b78985006e13549818c351bbb06143fc4c538c9a19a424680650a1e1c14531847d22d2225c6698aad104a23fc6ee8a2f18a626141b78d4318c61e4c951cce313e53776334804506b22f0c6318ccb83da27cca988a1c98a7135433480450656037c84c810f030a064405e87f9143a28246298acb9c4227ca24dc49b130a139426a961513b600cc24695b519a62ab4412880f2a0e2b2c18f8ccb25ce044c06f850f145e298c1a580bd143913562b68579287e29b224dc4e50066125c6ee849b14c6143c0668a6d00f61234a8384951016203c2438aad2b92158c2a1856b0a7a1fec53c8801185e29ec26a8a771c771934a2444d58d1a07cc33086470dfe1c1c53e8a2f0d2a07e450489db00920dbc21e449b893613546ee807b063e11f40198ad1013e203c5568abf21a238ec53c836f13b5377614f8293050e0a6453b89f31412562c4ed449b88fa00cc565849b13b6195403d84e51bb9126e23e8acb254629dc024843d141201e423e92a314ee19942858a6d00661394246950715a22034407861f0c3a194463d8aad14f2126c3828d430a9214543c987d3057229ec47c89f2a54700cc32684f100f637762468ad0959709dc14f8287053229dc50489db0cca4a8a342c579006601ec272848d159656d226ac65513b6194453c80330d0a188418f836f06b2261451781a70af2037c665882515ba334c26a46858c3e188c32482770d0a292c14f8293050e0a6453b89f31412276c0f5820122da08a4b20802d0002012418f8a59130a19440d38a7906ca2874973850f14c615e405e86871bba3372973ca6d09ca123a342c64925ce276c3428a770c960a2c3268a79141258ac52c46858d0a143c53682770c924b9c4ed8d5b145e03ac248861f1dc6428c53c89f30ca209f452c8a0923260e04a6e8985063e1e4c3e7856f288b332453e52e78d0a19243278655051e29dc52c939513e51a16288868513b6194c327865514f235b653b922314b11a1628882770c92593c53c870506d635741c0863f14120a2c13e8a7713e61f8494b81eb1ada1b0c00180010d0a1bbc1ea8ea5288a4b9ab27c5110ca2192c52c961714ed3e26335804d178a30644f982970cf63e2423d801311ce08b40f3835d14393e2624984ab0aba137c9c086468d4f19ac026871104060d4435345cb8c96143c53684eb092215bc2e58a2f04060d447f88cd3178a56d452c804d0cd630641178e2513e609dc7c48a089fe3143c536856f01c2192c0178825123e043c08880b7030a066c4d1806f1bd2035453d8ff11439172e2878a6d0ade0384325802f0dee172c412891f2aea043c3938185033602dc36789a3279e29ea2e5c50f14da15bc070849109d601ec0178add19a62f143fe95b503e607ec52c8a09009a19ac1548c19045627cc007800b052e411c930809f134629ec0c285caab1b194c14783471e9d33c648f8825005e15ec06f957506661bd40c2810f1a3a45f405e879513b628746788a7a905f07ec1fb8e0c80ef01dcac684010bba20bab26c03d125208347604cf186ba33c2b25c6f701d62c0268ac1e31a294c960d49324a277072489d5649852e24a2993c1f92c5d46e61b491b8a4d300bc934448f8066123c070856d264e56d2adfc565091e00dcadf8150ac8f0dbc76f42f38ad644620a8c56903563c3a028c2f300a1018e0a88062a8530544a14513b82a244ea5b1c15116c532760a88c9c8bfb05442fe4de782a2379aa9ad53500a1443e8878050959f05445674d0782a2341a276c4ed00a155e60a89578a73b4e74028544fa89e014298cd31900a14f169e280509e773cec0284da79b4e0142a38d47100a110fe0a8843ea887510c0284fcf9f9e01426d1cda300a137466e88050a6d34da4028521fa43e01426fdcdfb00a14ef69de80509aeb35d40285311a62201420c1c18300a14dc69b88050a58b4b140284f159e2a014297bd2f700a14b0e961805098ef31dc0285191a32201427f2cfe500a130860a88c209b5b36b4028470f8e1e0142870d0e100a144f60a8913c9cab395402850f5a1ea014286ed0dd00a136be6d78050a11342240285027a04e014282fd05f00a1401e80380508837106c0285013a02601420ffc1ff00a136ce6d98050a07f40fc0284bf997f201427d4cfa900a12d5e5ab8050828f051c02843ad875a01426dacdb500a1374e6e980509b8337040284dc79b8e0142099c151026536c66d880509b7736ec028417582ea01420b8c17100a105a60b4805082bf057c028415b82b601420ecc15103b1075e0a881d6884b109402841b18362014207cc15101f107060e0805083b705440ed44398872014207ac0f500a110b6216805088431084028417b82f601420bfc17f00a117d60a885f482df05bc028417382e601420bbc17700a105b60b6805082cb0594028415d82ba01420b3c16700a117ce0a885f28bdf17bc028417d82fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18025b4c653006a0d1c13c8b691e9d59e63c994dc90bb1a5437a840d10b9584e32883432c25218e0fd86f510c6099a645c0df03f60fdc84c9309104a134c645485f834e00bc03d828707fe1a5422a88871112217c661941704cd59de8459010aceb00d40d49512974f00dc2468087174d59ce0d4966ea4df0a14ae35211a75e02fc1d888db24de21ac908567180661234a8649bb853200c44dd902aacdf13a4019848d2a0e2b24a86566d8f5e0a5c58a566ba5b61fda889c5672225593e3d0945f8ade500a8c4c0eb0bbe124434a81fb10ef103437c87fb0ffa24f443b91890f061e1418f945e9f4713ac7d150e1881a30220bdc17b21c204c201fc03f2c9d59a62be8bcc82a706540a94d25852a3492938c29b09c648641d2830103be087c5c788471092189c938515589fa16ec8aa8b20accf064c80f56658f264a62871c3ed0301098e14290e2811303840c7892904c6022270ec53b0ba217840e08e1cacc70a2c3498b28acc344ac055565f8f4a1004a1955398ba643e274dc185078d196632c953925511fc63db864b068a0a7c8208e9b11ba18943f84b9b81ce2e6a2f1c1910bc60384787965d903e2d040429360acb719a459e91bcacb31edc54756578d262292283c5070cca1a643e686c8acab17b413453c18c9e0a6c24885df0d1e1e9485b8bd72782241244cc64d0ada2264ada56538bbe1a3c325856f0de657ec390565183c6462ab27c2992c6d55462ef868f1149522634d82b10cc6357aa01c6f31992187c57a516b86a2080c18a5145806a11f424686550af2559c44a914499f3063c67c937e9813302410a4b6b817a07945b54bf9a256013c5fc50938872424a8b2c2791a5d24ae3cb942112561d7286ac0d901ce44ac62c4c6781ca06246334ff7856209b26ccc5bb2b5d33de06c80e516920492665c3410439314e01882830f092fd63ef83c697370ff43c2cc6922c91d9e3ef85eb235232ea03cc07922d51a16023849309062422339c0db19ee05642908bf4883700d41a39308880719cc536840309be26f2201c2a914120b0c53b8693055228243398a6d0d4e28bc0fd82c112c601e41618a77056a27cc33d847914f2192c13b86ad120a23ec5ed885b04ce102c206840314fa28fc04785ef1b6a106c4c29047134519ce16089630552282403c82c314ee0ad44f9867b08f229e432582770a761444275869309221ab44828bdb1ef613c44c2802f0b96411c93a833f1346061406a8a1c89e303345a4859d2371128e15a92c0890b19dc33d940313e511e633484a312c611e42888a6d00f612442428a4b06d63b8c616838114ee29f450484eb0bbe1a4414584dd10c224143578793189228bc0fd90d4890b11e4288848714da128c4b1866909e2126c52c804d167612142588d59130a13dc50e802f14ee0cdc14f930d101e2b743f7888722b644e405b8c2f14f513c60c281a723d6261223cc4a312c611e45258785130a01242428a59093606140ca8bf888f313c453b850f14c6128c4b1866913860dac1c08985141200bc23c80790516000c000804d14b21354272847d0c9a561444b8aad101e027c0c2819b134619cc50e86df017a4d2445b89f30b563fda339c50f0cd2270c4c284a312c60dac1c08a0900f200bc23c804d14b213942788a770516298cac28aad101e027c0cd89a311fe19345cd8a7b0cf23e2a278c4f1138a292a278c4a312c619a43c2898506de12147008a591cba061424d44798cd21e14525836b070228242878a630e0a128c4b184f114ee36a416187e1252e18fc6128d031b321b0c8c681eb14b21d9c4f9847904fa061434244f18cd21e14525836b070228242878a630e0a128c4b1802f051613c459d854f14b2139423e864d2b0a225c44a8aad10b6203c494867320a6332c11646738cd20dac1c08a090946258c145807903e618fc1019311145e29f4206869104cd13c6334836b070228242518963051601e439e873f0f261f5c3e586ef14fa07b43488bc3045a28bc0f98645081a383426f84f10ce629623c2c4a312c6069c24d8e7314b11216739866900aa0dbc59d804d0946258c28891eb019a12148358d590246190431e8645143a464c4138d65185e46341178a7713e6077c53d879308da09dc166867b077a292c3f5878501de10dc04685f3062a1e44563c39305b51e160c28a2f01fa0c840d78ad900b6268a251c4a31e7a2962251c4a30cd21e142888ac71386292a563c66909460dbc63189f30f0a14442c992c316c629dc33d84e30c9a1c146a187932aa2268c531847d008a062c1da829519c652245e28a2f110e0fe4229478589460dbc33496150f0a080c6a544a3808a19a44c284a30a2229b424880e11e7a01948eb8a59092a287401b84d50f0a3b8c16284ff2a9a292c55c91c3015e29ec19b89f3030a01d436e930303ce33a4412881f13461ff40d885e101261a6c96d44a3930a0114334850f1d02298c52c8037158e28bc06f84a314ee0b1427f92fb00ca470c0578a4b030a01d4246832b261242640fd881f14122d04857876f2a7e29f2251cac7145e037c7408a59006e143c531857908fa193427184a318a6334c52588251ece2874973c0bd064a043a563ce8114b2143c531847d008a19a41ac82031786318c620822f03be07b44f98a770582287433d864d14961b7c05e83af066e2b1a3c2ca770c9a) (ReplayFast.packedGroup 6 0x490c23b8f1d04e20c441c681311ca917ee28883c90bf601d400b80870042136403d8085140e25840de8cdf055e3cf47a68bfd231e300425a8a5714da260c53780030afe50544218cd313e223748ed8ef114e626843d78d0c8bf714441e48fcd14ae195401c85fb14de3b7433087e129ba4b245368a07145a07dc34889610506148c4c191e906da286c76f832321c229d2348c3c903ee123432a84ff24a23a3c4c189f10afe0cbc8b245fb9f9a295c2468511079217ec4b08f4d17fa29b44c19415112a2ab440093fb11fe17442ec81bd218229d44f886ff0f9610a48ed82bb0f164f8c23a45fb9f9a295c24683c90072195428885131152231c38a829d0d22241447f8a9717b6137455f849d196a027c31785fb1552041c2c34fcd8a22144c457880707923cf44b080310e8229bc14e864f0d2224145ed809f01363f343e587e314ea29b42ec81a32c4a540a7e6c1850e8229bc1e48f3d12c200c433385110a2622bc4038c49078e28b453681f90346210c02f47419e7a2584333851107923b743f094dd09ee464c5368a071e4a260c18f96748d2314441e4829d0c9e430435689f10cf2476c53943c9879227647e6851114e23b8c334836b14de30b41c08a75140e1a44043874114e619e43cb91cd0fc611e42ec8f0b09ba241435786a9051619344b08f3d14ad3c2e2888489091a295c0268f0aa39b0f2453889d90a223b8c5378669185a29d43a08a730f2e0dac1c08a07010e1a447e690591892190c5168d5d03f6103413b8e0c8e8327641e48a7106d619a41c08a070a223b8c53787d70dc253148ed92570e82260c4f88a570ac64b828a3c40d1fdb1e8c7064fcd93b20f242888a711dc629bc27384e308f2311452b43c99f9a2764971914713063fb452b91cd0ca212344f892cd140e080415496a314de138c33d95b5112a334c556882511fe4f3c1c086332c3e01d4b04826d04820f2423887930f8a1aa43478a74ac13109c212942114e94f3e01b91cd0a220c7c1ae8351143628b406f9609022202dc05c8185279e2682b51c7db1ac14b368a389831fda295c8e6808725c229bc7d08665240e1f6c9668961145a5a8c18f827d03f6037c42e52e1891a138c7108b612b694b363ed92a0a28f3fb452b91cd0ca2144495f80491fce415c1b489a114da27c46808961058201947b3948f039e286c0558f35140e024c0778171145a11dc3c991cd0ca25a9c5378e2111fe246c8a34f3585821dbc1008e2501fa18d4319841f1cb23cd48b54d0189c2123403d80331a01473628885832bca3f9c4c14fed8a22121c026866b090229b49208a6f0c961ed47f685630b0241ac5c48983091225841b484f11c4a176c5b88a069fdb0134288848114da490453784e70f6a192c7f6827705820ad4154896113e2281c33d86b3120a2dec5ed89c7130640842784fed809a14442408a6d248229bc3da864b0a2622bc449849708fe19ac6ad8d03145a286c36b914712324d2497089f09f9b29cc7e686490ca21b3c311864b13b25a942888a6f14ae121c16192fb2d4e481c8519193009a120427b916f0956340c4b0831f145a27c44c18a6d0962130431e8a1b077a160406f802f0a623ccc688846b08c602e491989a09f9b2764b528fcd2d51304e273891f12422f145bd8c129f9b14442438fed12c22f841608f6714da286c27391cd14ae4fc40298b89030a06f40e481cf145a158c2ed89a113060ccc06f8fcca39b2f8453684e71ece286c16080450a22144c455890b0cf21b3c246857d259a56d44c1905706d2073ca4789f1077a5ab45e286a91c421a343478a0714ea3f941008e25084e03f431a91ccad5b1444066891f1266451c3ae8a2d0b62303cb55cd0713414b3633c8cd3155a247c47f8cbf228e4b343544fed8a22144c455890b0cf21b3c27596ab13e2415c15a8983005e3fb45368c4514ae12342c18cb519a62ab448f88ff197e1cac354833325993fb601789f103d613ac03d85110a2622bc40385810352020450382012c82295c2469221163a334c02f88dd1fd95aae27585110a2622bc4498487052e498448288fd152e5aac4c18049019a3f9c536922114ae11fc2ce866b096247ec0ef8d64a44312340199220ad570a5c930890517b613ac03d85110a2622a4465802f208e027c4d08185035203542da8a1b077a5662b54d6a50d9e144453785130586199497d88af115233fc85189611126232c51689f10cfe5a9c18f835d06d2286c4c181e7077a037c01796a9104a247c499957d0e561d742c085b4ad53334c473847f091a139486256a7a5f6258403d8665214627c41618cff145a4a841c087cf0fca281c53a8a6d10c71a54206827d0bb2218ab52c7930f521e54b51ca6f253229d2921c42724855a8606f832f21315a7e34984e710855a762708ba6ad371094157876f04d5492e01a80df249640aab4cc02f199d5a5e3ef9442a99f1b54a67533f868a4cfc30e9390ad275a4c22b4b2d88ae2cb490b5695835a59bab49cc9f110e1874314953a809f44ac3b7804f180150c636a847d28615a462728ecead1f02ec2bc967cad1b039420581fb05161e12b45cb4101ca0214205808309a20562b44c48d08fa2e92b43c47d29f52b9e573802aad0b038c199881f22055a0e24881f90df243c2b40c0e52cff07e4637567d831e13948f9d1f3021559ee2ed819709d2)) (q (ReplayFast.packedGroup 6 0x224c03e847f14ae0f247ec85fb14e2194c0668ca5009647c45bc8a6f1aca1b3414e898f0f6a51940ef880f1946281c64b8abf0d1a19ec71b89f1136228b243dc51110f6237446d8add0fde263cab78a6f194a260a43dc4e90bb659ec7fa86070b6229d43da8a731cee29ba209c5110a2622bc449807d08fe295c455887b07923f642fd8a710ca6121c2d38085088201945c4804726d644ec27c85630a5614c42ce801514da2684263898303be176c0c98677068e036c4d68dcb104a207c4148cc30256321c5a08ae51eb2086c0ac8a7303f207dc341841314de1d047fa407d87923f642fd8a710a22169c2468e4d1bc2258489d89a1233201f42dd85c714da29cc2ed84e10f56455a8ccc511030e06344c1824f14d901f66f089611c9a12341e48fd90bf629c428885a700fa260c1279251184229b453784df0f6a176c8ab407d9bc225840328e4d00fa12341e48fd90bf629c43298511090e169c04280db0222209440f8cd32ace4a042508a0714da137c27182af098e29bc3418de6a277172489d4de19c9a01f424683c91fb217ec53886530a22169c8638cd3104a46644d085c900de034c6838b31130606146f05199891a431c54b884711a2334c46e889509ca144428988af11c202140c48cc7004627c414e8a6f1f0e29b49fd8ff50d2d393603e848d07923f642fd8a710ca614442d380852bca160c4c18d071e36093c4d08a6f12c21d0414e818925e501f61e48fd90bf629c43298511090e169c042831f068e0cf44c18a1b019a341c4d0807d0ac6579438f8efd253e3c6c539896114de19e42728189053a393203ec5a70a2217ec53883c9068e260c68389a1066228b419e8a1b091a3f64329808500fa27c4663896124a230848cc8a6f09be29b4148867b196a2d845cc4cc789ca016ca66407d8b4e14442fd8a7107920d1c4c18d07134203341988a2d067a286c2468fd90ca6121c042807103de00540218961011a431c2728189155a203c04f807d053a281c537869b1361169e2fd83c90a2229c432985a7063e0d1c19e83311306286c51680cd169203bc06a8c590242268402580430ac614bc5c18a5712c2420c5368d0113e1169e1e48fd90bf629c428885a714de331c8b2848d239a27c403882bd1f0e1a1c53695e509c2462c0ef81e504be0f5450d51cd8b4e29bc6639165091a0f247ec85110a2622ac48585fb14e2194c0f18f4f108e20fc4248bff2326258427f92511f4206f466f82c7231e260c5398a0700ea160c3678af12ace4f94745519397b62a5c246807b218e139404f85632bca061478c51658a22144c4578893079217ec5388653090e295c23f8663272a27c40f18f4f108247ec53985c70d061f6c6e64cc78b4e29bc2888513115e224c1e485fb14e2194c13b91650ac6464c5368cc714ae11fc331923f272a29cc4f886cf0f56078c39591fb1231464e28883c909f63e1c4f8828f04f2258466f8a06a2cb169c537851121c2295c66381c11e31331e24682770b4e29bc1e48fd90a22144c455890b0bf629c453695e509c232d444a8cd3152e247c4239165232618e431991cd084a09cc3b7896123d20a3c50d89f103de331a8f4c65303ca345c668941f27e947361e48fd90bf629c43298a0703ee0a0c13c821b12c227c40ef80651bc9464ea6e8d5f140e1a3434c80871002176453a5165879217ec53886530f261f6c39586cf14e54386288848707922e243318961272a0a3c4f84fcd891a4a022d3c511090e17ec1e48fcd04ee0a74148828512c227c45038065037a337c3b793f1096a12dc27e8c012156169c0028003153e097c29c83d50dd53f363a083c91fb217ec53885111f9a281c21290e10cb21e4c3d4879d0f6a29cc53a8a6d0b8e1a7c2f681c116ae185c5d9878d0a5e166425b80fb0e963a7c098817ca1c30f247ec85fb14e2194c28884870ac6438453695e50f6a160452b954913062e2402589f1019a2d2478b8961172a049c08f89a100f6286c1a980d9034628b465184d3267143863a083c91fb217ec53886530a2216ec0e08b5714ea1e7434790b917ae241447f802900422a5c55f84dd155217443178613093a13d452b4fcd8e820f247ec85fb14e2194c28881f70d263f345eb85630f521e743da8a7314ea29b42e38b569fb314442438035006200e44c1896114ae16745c44fcd8d260f240fb87410bf629c4329851121962124483926114e6171c4218659217227c43c987b514ea3b2c536852f16ad1d063a085109e3b15d42d780bb0c02237446d88a70fde009c0854d57891a543a560c68d27f5231e3d1868f0352328a348c3551aad17ee28885fb0d2229bc3a0c4e709d6138c536896126d6295a348c5fb1dba1d0453684e114ad17ee28883c9041217ec346869114de19843f092c90e82537424a8a07040e1a5432386ff14e91a462fd868d0a220f2432786930d1e281c53a84270dfe1f2c3c787890622258414e8691290a17b450d808d03ca231c4c1892906762b02463c7cb0dfe109c0e994c506da3f643a78473294a03f2348c5110bf61a343498a070d1e29d437f87cb084e1e3c3c4831112c2136c1e48a6d0be61a444c180cd298a0db42cf8b4902421d3c935847302e60e3431c82748d230a7432785112032148c40a8a57120e199c59d8e0f0e6e1b8453943118f96109c7a68bfd055e17cc77381bd0ede) (ReplayFast.packedGroup 6 0x137c0ba84910b76521459e8edd0fc62f9c30d8611143e296c4c389a5030a07042fa8667188a3c94070802f017241d44ee831f0212445c518417586da06e45a48511019a2ff42cf8127009605d44e0895d09d213ac52c8edd14b527060ba851117fa138427184e512c63b744b241bb92ae1394514417586da06e45a485110b3e40a406c80cd024e012c79d8bfd00fa53140ba81bb1382255c5148a371c3617442f695cb145d27060dd8175037214440668b490b3e3cec1b68127000a4adc81480d9009600b48f589c11b6e298488e8de09b6f01f403d8db70ba6572a6dbc07d09223d640fc865518d2211c7228a1d1c9a28924e0c175037214440668b490b3e3cec1b68127000a4adc025802d23d62ff403e94c50922257470b896b108e386c54b85ed196a15944b141bb837214440668b490b3e3cec1b68127000a4adc025802d23d62ff403e84910a8206ec4e0895d1c2e2ba465a49c1837601f428886f11b6e15040ba836d03722d242cf902901b20334093802d23d6124403d8de12b92270444a87f703f23d664ed89e31c9b16ec5ab4de180fa01ec0dc8511019a2d242cf8f3b06da049c00292b720520364025802d23d612444ea8a1714b637846e449c180fa01ec0dd85110de236dc2a08175037203345a4859f1e760db40938005256e40a406c802d23d6531424895c923322254556864d0fee23fc0fc89e113c6383c3e58429270906ee03e85110de236dc2a0817503722d242cf836d019a049c0258f3b23d62ff4a628957146a273c5148a3714621954ae48e1b053a2ab42f688ff1c1e28ba0bac1b9169214442cf836d019a049c025802d1e7647ac5fe807d298a12440ba86f10df236dc4ab8a35139e28a47ac8a3100f61e6432a868f053a4ee20bac07d0bbe06e428880cd1692167c79d836d024e001495b902901b200b48f58bfd0922270489085651eb239344b1894f12aa1f8c65d81f9064605d49c281ba9c9b270403e849103722d24288859f06da0334093802d205203642ef91210aca3d647268f3b000a4adc8f594c500f63ffc8cc8edd0cc21f84a6e89db143a282487083230caa4e3a8ccc9dd143e07e40f2865521bf31aca0f4fff8bbe124434795510c9a45a426e87fb0c4e24140fc86a90f2e27827acc1b9169214442cf836d019a049c0168f3b00fa47ac5fe94c50922255c51a89cf145e01ec32a8edd14621a3c14e8797277139364e0807d092206e45a485110b3e0db40668127005a40a406c85df2242159479d8bfd155a39344ab8a2f00f63b74aa88a309c9b2a5c42387f5155a270403e849103722d24288859f06da0334093802d205203642ef91210aca3cec00292b723d62ff470b807b005655440fc89db1dba277270bc94f12aa079432a941e938306e428880cd1692167c79d836d024e001495b902901b2012c016807d23d62ff4248895d1452275450b807b03f20c8c3fd830f2aa2103452d962714050efe02482c1039e27020dcc07d0bc202141b684910a220334a628bfd0b3e341c86f85f31c3645941df802d024603f4964870710f606e4726803112ca25ac4b4894b09ce385a726c94f09d239320dcc59f019a0db433481b920b1393604289e11322278c4ee8e179ffe508446b487b88f2276c0188962877f01f42888bfd1a0e437c8b2836d298a17cc70d808d0b3e0334243887b0cce32945bc804b214e137c25a80630c8a190431e8fe30a721cfc366879308da117c13983bf233229f21dfc0e70bc202142488e17077e2a0cb318a109c2f25944b4894b12aa16c433c9410877f20dc1df8a0f0cf2282a43dd0df1c2e01f42888d0717fa531407385e106da393443d92c91b6e28a44ab8a2f0de21384ae5487ba2ca3d6423c8a7b14ee1e5c43d4f59a39a2a047ac8a5aa39b021424884e728421e8c46b92b91ade26742d88a5e90f7276c52c896314ee1954a3143bf810a13a441b899513fa283c50583bf0b6224aa41bc0850d2a21ec4468836a33329ec4b18a7714121e5c0405165a2ae258c0c489a2a2af065c0c6894aa1c3276c0fb8a08a1bf14442cf80cd06da52143f181d321be32ec07e85f50e0e4a6c6c14e4d80fa14442f98e1b146e29f44b592c9032e393270bc07d0a22167c5fe94c5019a039c042836d09220c0c07e90df2052048c2f98185005a01240258e1b21c2278c6f08e1718db07e463650e181ce17840428491081e056441987fd03f227844ea89db1eb31e6495c4e4d94fa2a2453094eb1505386e37f87cb24d618cc20e4e1794fa29846e2896a9bc31444324865524d629826e4c29d267132863c98e4095c31f1470b49ad88420c7243dc5dd1c3517ee1a3857b006a37222d3c039091a11f42718ba48827108c386878a879313a4a8f407d8b4e17ec1e4851114e23f6403e8a570826258457089ad0b7612d42e48a6d16f226844c1858110f52b8620989610a22169c0c781892d56260a4d6c41312c201f452b83c91fb2144424385fb14e2169c04289ad14da165424084f5290e00042638983068e32848b28a6f0e822b8464b4ca18826258403e8a5707920a748708a6e992f0d1c7ec85112b1a27c47c3868914de29cc14e87a9194239ba4d6c41312c201f452b85110a2622bc40383c91fb217ec53885a709d2325c4c18347135a1604412887b1b7a321cac6805e992f104c4b084e90b4e02342888513115e))) (q (q (ReplayFast.packedGroup 6 0x23fc8604e4b94b225fc4ae88c713a937861aa807d136a19a431986350cce1924399810708b21a3c2ef81b902ea12446f08cb512fe275407089bf1406386e5fe80f91f492ff63b78bfc937f021c4df4de180fa1a3c2ef85110372124444a8aad100223fc03a8087004202145fe8a0913961e8c98386a913ca19e48ed8a0e97fb0abc7ed49b58e66041c03e84590d1e177c28881b909222ff46138cb50c9a2254556880111fe007c043808522421bc44da8355189210843c987d7191a1aa413b86790cf625a450789f9037a0814b4d823d08de0c54696cfe105b526d603e84910bbe11640838733184e06e43478cb5112a200400f91210df2021424b849517fa1dc42f8817501f6255c6fd89b4984f01f43b885f10d1e177c0dc81750922309c79e8a5912fe1e8c0708de101f634b45144de180fa05d479e897f0a2206e4248870706aa31243eb8a5f0cf2386c4828b7b09ba34346f080691339386e35786a904ee193c6ad89d49bc3021c0428a03084a06f410282af2d36392c18a4c2797fa01f43b885f10d1e14440dc817512ba258c59d87a31bc2312461387d70cf225a26f0c94901c2177c24880fb12ae34b637c854d18e2305445383ed081e061403a8180984f1e8c03e817512921a3c2ef851103721244383835529221cf44a786e50c9e255435481e50676241447f84dd157e342a5fec07d0d1e177c28881b902ea124403d95511002235c47d8bfd18921e4c3578277053a356c4b8932513b52ff64e088b30df225e49928a2e8e67041c03e84590d1e177c3b88511037205d42489485167a3d343f185d5081a31244e0872f12ba28a403d8d2c8e5f1a3c2ef84910c9a301489086f912ad103634785df09221924334840d196a301444a8a971292253c4aa8801108e079419d8d0a881b12444bf8a1712ba10344ea410788b201f428881b909221cbc2b4856d020e1924333866913aa2964a428f4d142e2574206c1e5067601ec14e8aa9157e5542083c07d0e5e15b42b485430a82116434785df03721244206873314b2276c79e864f12c601ec14e955110022ca455f88fb020e434c554473388b201f42a085430e5e15a42b6840d0ac61dc42888491290a3d343f18c490baa27545148a1712ba193c19281f900f64ca22eac5110b761752206c68f0a220dac23c8ddf17c20e04a428c450e0e257450b8a29140601ec19281fb081a4e0a397c07d0a86116434785df037205d42488bfd12fe199c79e873312921e4c3eb807b1316200433c88fb0d521abc327828b0e5d2ff603e84590d1e177c28881b902ea12442b2864d130a3d344a4807b10022e9447d86270d5a0a7414589711f2225d2399c45900fa14440dc81750922199c79e8c49129225e403d95510ff607e40fd872f92e255dc4ba445980fa177c3b88511037205d424884590a861cbc76e8ee30cc24b243f094dd0e6625d44bc8be7810e07ec34a909c8e67150c2a084910ad2276c5178a0921c20cbc043840d061d1cbe2b1807d0a2205d44c385690ada29dc52d85bb0fc6175627a8ef9078d116603e85df037205d42488459130e03842ea8a310df22314459912114b6199c79e896500f62294015869503f2282cb1589dc8bab05d403e8459130e14440dc849106aa2ff433386390cd2296c4ee8cb5112a334c46e85d50e5e29dca429493143e03e490281c108424e12397c07d17fa199c52d86330c7219240ba898701c2177c28881b909221cbc3bb8799100230145408075010e25948ed95d514151cbe5fe85d500fa199c52d835502ea261c0dc8be72ba656ecb338a0b12ca06142108c268bab05d403e89870bbe144424381b90f261f5c3f187330e5e2a0453b8d0d0baa26942d591f497fb0d5403e870702ea261c3b88511037231243c987e30be229dc5f38a0b040a0e047d2841f13ba03e418a8bfd14b6574cadd8965030a1dbc157969b02fe36de2378fe120392ff659d8f3d0e7a25943729041143e236c19d87ef05c92f9e2ef8491010e1a5445288a7155a2374ada904114b63cf44b244598ee201f428881b902ea3b74771866125921f84a6e85f101f627045f38f3d09ee4a1c0478f250c7a0c7c6af827708b2119c0c0808517fa25e451790fd12ad2ff603e808523125a0c4e54be78bbe124424a89b51452280c4ea86f9010e07dc86c49c181c203ac4bc49b5892232d43fa8aad0bbe448437886f916ca27fc04388a490f70d547d248778c9e0a74197967e837301f40dc84e309c2137c0ba84910a2221dc4c2847914ee03842b689db0cc24b243f094dd145e3a3c50490e1065e27cc13c960090ef14440dc84e509c63b747a68964837301f426784df02ea12440dc8511090e21dc2dd9485167a3d343f18be70c3625544a4895d1e4a252c0c280e1188a2e2c18f83550172253c0168957222e042243bc07d0a2206e426584cf09be05d4248887712fe257452c80e10ad2139c52d8ee30cc24b243f094dd136a38a44ea8a29005a1a640fc90db14c121de03e8511090e06e426584cf099a137c0ba84910cce2cec79e88f1096225244b1863d005a013407084e7129e259496487e129ba45746af89571e4a254c4b5845908ce07e443b41b980fa13ac2748095099e137c0ba84910a2206e44c28a7714b211e443d80e10cc21f84a6e93951e4a276c50490e113e60c7c13e95fe837301f428884eb099e) (ReplayFast.packedGroup 6 0x15ac3798175003e4482399c07d0a22041c7f3836908b201d4043807b077e3a5c4a9445989c61244aa88175155a29e42b28cb4873b01f434785df09c614440838491005a005c019880111f605d44b38989039e415c1b4948f21e63cd40dcc9f71c4228320bac68f0bbe1244271880111f6554448d856b29cd041e03e849102ea06e42888107005a005c1ce8037277e0dac7718b9d1f22128c4c3898d12ea25cc34785df081b43dc710439d80fa05d408383110a220e74017840d12ba27547a692fb0cd22e7452c8a5b14c215a4613440d80fa041c1ce802f02ea0c440168511090e199c59d8f3d090212c44a7847909ee2e742b48965184e25aa1cec07d02ea041c1888017005a14440dc849112fe25c4333962b188a3b8c5ce8f4312ea11e44c3898d04ee1a542e98f22862300c401c803512923cf44bf410780fa14440dc817509220e742068733020e0c4422c8f4d128a32d42b685651309251603e851102ea06e41ce840d0e66041c18884591e9a07e432a89c1092222546698a97224a1fdc412884712ea2824042856d065e2a340cf81bd021e086c4ca80b703ca078c2e480691de22512188c9c1092225e44ff856d2b6a021cab38894820f01f41ce87330caa041c3e586ff02ea10344e08497092a06e42488311084e1a7c3c785d108b225e44ab856d2b6a301444a8cd3155a1fd45b28825101e1984b268a310bda329c51744598e66041c5ce807d02ea10344e0839d0a2206e424881f908b232d42b685651292261403d94851dba1fdc8cc8977107e0c8cb17445980fa1ccc0fc839d0caa041c5ce8175081a27042888491112a2a5c3fb884700f6252470b832f01ae44fc22c4733820e2e743e5807d0dfe05d420689c1073a06e42488971139e15b4ada889519a6209489289cb0622109c34f894f0f1e01ec2e887f722420c1401e82e50bda276a083c07d02ea10344e0839d020e06e42488a37131a15b4ada88950e66278c7c889bfa24a2842399c39d0caa01f424881b9073a041c0ba898d0ada56d454b884719a620942068a371382144419781f9021e086c05b81df03ca289422cc361256d10361ce810700fa14440dc817509224b243838355081a1164541898d13c603842b695b5155a23fc39985f114fa174c653896b10ee28441028fa5083e0abc70d80f9062a1a340de969b0ede05fc860846f072a36844fd48778d2626fa399c07d020e103422c89e302ea263428892c915060e740dc8491290a3d3451295cf12d511661aa87070a2205d4399439d8a2205d41ce870706aa1164399c7cb24d6108c31c8633063657dc07c85bb167a2d5a22cc39d081a01f428892c9020e05d45418a61131a278c3338f3d189225ac3c987e300f60a7453e8569279510361aa807d0e0e14449648107037205d424886691ab62e746ef8381058225ac541898d14fa284403d85d30352598a1cec1070a2210341ce8ee3173a2a0a1cec40d00fa05d44e08107092211643338b3b1e7a0e744b58a37150626344f1807b0fc253741978733050628421cec07d02ea270428884910dfe1f2c9358737063e0d8437082d910ee5374213869f146227744b287890f1e07e403d874f2bfe0e7414789f490ef01f4288926b063e05d44e0849117221a6443b4b91946227744b28a0b03f201ec14195fe90ef01f4288926b063e1f2c0ba89c109223b748ae8d5f00f609dc399897121fa276a399d5ff03f207dc4ff4459892a296c53086610fc2537437f86991721103603e81751382041c2488459081a1ccc4bf8a611452257403d8b9d10ee27525ced3bb0a211cce03e81751382041c24886672c561ccc4b58a37131a278c03d8876936b0cbc397473380fa199cb158b3b0d4605d44e085110dfe1f2c213869f24d61cdc3c4878f063e0d84370874f05b20e74345873313d2255c4bc89cf142628d4148867b03c60ef403d90fd180628bc02c84f51eed1cce03e85110cce49ac18f962b03721244399894f12a207e4148884309b61cba399c6672c56569c399439d973a0e74046816e8e6701f403d85110cce2cec37f87cb0e6e1b8434f84270f121d3c935831f2c561a8c083817509221cbc4b890fd1eb2276c04684f509022e74000868b1eed1cbe327967e881b116403e81751382041c2888491081a2844501895313fe1bfc3e58667167601ec597905906c2272c4fe864f1b91103603e8459011e05d44e080fb020e06e424880870d261cbc3338b3b0e6625ac51b828b2d1a07ec20687850ba2174c1f68a7d03820602399c07d0d2605d44e080fb020e14440dc8491185a49ac18f8733137e10344e7473380fa023c28884910ba617846d98f5912c64384327938e8e5f01f4349808708b205d44e080fb020e06e42488a6114522574206968d0ba636cc52c445980fa05d44e081070a2206e42488f3d1e9a29645308a290ba60c44501869308190c463e586ff0a22109c34f878906221e3a206c08703f64272083c1b902ea01f424887710bbe116434781070e6617c44da86490cce19a420680fb13821cbc4ea8e4b14525a0c4df8dfb14051cbe03e8175081a270407d87710e6617c408384590d1e177c0dc8491196a1cbc89088950df2200404380851bf627fa206c07d136a19a433386490e66041c22c868f0bbe14440dc817509220d546f0840d01ae1b948418e4b196a3014556894f12a2)) (q (ReplayFast.packedGroup 6 0x12444a48da1130a138465a802d277e080c1a8916b05823d9c18d8d5b05b603e431981bd21ea11bc0b983890f21368603e8ac31292019409e851109221f445f084fd03aa4efca258cb50bda138c4c382c7187b55346f34379827a01f43868511112a2ab447f83790ba2174c2f08761130a16ec3e881c117663854319863f0d3e261c4ba840d1c4225c44b9835120a51d8603e85e10ba203341a98b4901de04747d28da7073b010c0474379912a01f42b5813d08461c3424b8495020e12441ce876106a62e7461e84e3194234b4504869f040a417c32395f7062a17cc33a87c50f220aa41bc4d2d80fa144406687f519a6225424a81070b763f9c2cc81d30cea2d5c093802d186930f63fa8cd3112a01f424b84950a22041c53b85bb1fce093c2cc89dd0cea25945ab803909ca30d25cec5111e3605e23b0c7f5112a04f4211807d0e1a125c24a8491130a1d844c3952f0d3221d427d93bf12e2425c04280f92ace00ac4ba81f305620c747a5837986f239623b0c13d0fa201f43868497092a041c24886a309c632844ba869f040a2ecc32385ed0cea03e4825439d99a6237444a807d0ca215ac09e870d0a221244270839d0ec225245ce89871e0e1ed461e898b262e25b40c68ca112ea1a7c5fe4ca1810e1a4c4004c3d955a23fc669891f00fa1b3c33c90eb0d520c7c34686931c3625d25cec4230a221a6443a82c72a9a1f3c773898b2b8625b23b0c13d073a17dc54b884719a6247c46e87f5112a01f4328856b08461c3424b84950a22124403d8033180a00ac34681f3173a261ca9788750f9e25c4afb8bb32ace0c7c1a4897512ee0ac4aef81e1292e25cc4c58ecb0ec217cc0b28474973b17dc24b81070b5201f42708511090e3c1ca57818512da1724399c06f01a653a21cec07d09c217dc55688ff19a6237444a86510ad61c3428880cd06a60e743998f070f6a06145ce8c2701de55b47d2894f29fe254a613c5111a0e45925cec35300fa144406685f708461c342488043177a03bc68385f327f606343468693132a1e443c782af040a1f1472c837906291cce03e85f702f214440668cd311ba2254211870d092225940218bbd01de341c2f993fb134a1a340c68c3d0f1d0e761a9807d09c217dc66988dd0fea19442b5870d092201ec0198c0500561a340f995f71942417a0bcc35308461c34928869910ea1f3c5d995f70be608145a480ef011e49640bc838f1bc64afc098413d80fa1444248839d0e6615ac3288b9d131a2a0c9288f1b12d617c453e807b00662b0c2e9889519a62ab46028b4111ba203c346964b146e300c0738d0722ca0554b3d807f027a26aa601c0ef1a592e7603e87330ca215ac1ce85110bbe1bcc5ce80d901ce00640758c27012a3014561868d0d2a334c48f8da1130e27044ba82b119fe25c4668897715aa300a6d0c07d0de619442b58511019a2d24ab68c2d1e3617c46968a2f139e1e7c6688cbf14262b5451a4d2d96920d4c2108da7011e0ac4102846f1cb20c4c624c3851a5930b603e8511019a55b4328856b13ba28c46688353143e40a406a852f2106575a613c07d173a03ac00c802501ce036439986510ad60e742888c27019a30b44b28a3100862ef2616cb4900fa1bcc328856b0a2212449288f1b12ae17c44b183530842369c270879f011e32d41588cd308ee247c3ed8cbf12d1309e03e86f30a2225244c38065037a4becaa684ff1c6225c44c58cdf000a1b3c3ca89751bca1c844b9891f03c609e4a604b9d8e6601f437985df0ca215ac1ce851109222c0444a891715862e744a489872a9a300e4c5879519812e7603e856b0bbe12443798b01112a2b0c2888b9d09c22e4478d824f12c92e7603e856b0bbe12443798b01112a2b0c48b86510a2244846b3802d0c561c84393879f063e41745c8c96324a229da561c4e52b911cce1ce807d092e12542888107092226245438a7f0bbe494478d896714f201ec27280330aca32d444a87f510021a3434a8a0d05622b0c015873325b619944ef4ac3820e01f406c80e701d610945a48a3321ba0d4c1028e591b6e44b2399c07d006612442728565196a334c46e85df00f6225440087f5020e00acae5877703e607e43788e4120be28ca1cec07d0a22041c24884e3073a1ccc2ef8459003e005c0438b91128a283222cc68f0bbe1934271849102ea20044c489df11f600e422c8ba5049e189c5618966972301f42ef8107092201d400f801700f625144b389890086073c83649458ad61bcc89047338d46041c24b839d0cea01f427184950a221244543898d13c615ac01c8cb5112a334c48f840d14221ccc34684d72bde28dc1a98205083e191c3788cd12242289406c80e7225a2d2416b80d5205204c45c190dc8e6701f40838a870ad612442718039196a22542068a11155a23fc669891f0c9a144486089fb0e6657bc4008c05146e02144b580ef06a6010ca474733854601f40838a870a8a17846688b49084a50ac512440d89c6124404395670d26151c400439d80fa138c2888491073a26340248fe720ae0da453e89fb0ba61ccc00b803312d6073ca4783bf1e6a2844349840c8e6701f482b89fb0cf6041c54385111fce29f43da8369009215ac32684e3092232d495c8aad030a23fc62c8b990d52388414b868d142225ac79a961e873b01f427181070922177c1ce87331312) (q (ReplayFast.packedGroup 6 0x1a477e89a71fba2a1216ec07d092204f42b684e12b6a334c41280ff092e041c2fb85a9006e038428884870222043c0cf80b7134e4c5c2e4806923bd05c603e8491027a15b427095b5152e211c6698825112a174c01b80e10a22041c071817106f2277c32a81f9065e044410d819f03ca269c0348a2082e301f424885d3027a00dc070856d09c2448437c81072b6a22540718a87224a283434f8cd3104a1bc424b84952a5a080453f932b194e01d44b387f71fca0c149a6413d820e01f424882dd01d605c44c4856b0ca21bdc09e89850ba6138420c95cb2242225448b8949277e359c7b3862b26c625da09ec07d05ba041c0b889890dee15ac18180fb01d604f428884910fa2368444a964b0ba2136426585e11b660704a2584fd1292023c019869f28ba1fdc7e7897703f218d44b8835d070105c616e830300fa1444083849102e20efc0248fe720ae0da453c89f30ad6194437b8b91010a341c07e8b9d1346523c00d8cc712c52e4603e81070a223f9c53c86f70ca215ac82b89f306d203341818b49237214bc9598a1d0dae0c9c393891f19a62f145618963172201947d48e2114112e7603e810714f215ac288849101fa43c4a47803312c50efe0b882dd027a01f4288810709220efc5ce896713be0be453c807b09ca00cc0fc85630b763c6c5ab8a7f1a0e0a7463389a6973b05c403e82dd01d604f43b88511092215ac61388952c9613642f08b9d007207e43fb4b9d93b616647ac43bf82e201f428880cd05ba04f4243810700ca010c127801514f2276c0ef856b0ca200e419881f91f2a309a0b8c07d05ba03ac08384910ba61594270817106f2494402181cf077e277c53f803903f21d8465a8a0d112a0abc3fb807518010efe2b280eb0ca21bdcb259121112a245c01c8d6713ba18ac3da872086f313842b285d301d6124417c86f72b96448401c894e85f303ac248896713be01ec0198c6d158505c603e84e10aca174c28880cd05ba03ac09e8497092a041c248905706d205c417c837912ce01ec0198ac32b9622543fa86f1100244943fb8b650d1a28340f98649084e0aa4995826d1a0202341208147134d0de603e84e10aca174c07584910ca21bdcb2595cb112a245c6b3862b0e421e4c3da92a112c90be607589f712a21bdcae5417186d201f482b804909c215942e980eb0a22121c083849100ca49440e7948f1ec60b041df8dc91f5205c423b879306f219345ce871d13ee0be44f34b9d941a0be44fe437994fe287c32882f98dee0c9c57a42dd827a01f4288849106f225e416e80491fce415c1b48a2f13d2174c27082f912ae0194928948f1b923ea451889ff0e3b388465088fa85f301f416e80490a223f9c517905713d20be450985d3019a041c51986510ad62b0c6808c0519a62664346891f0b9201bc68381b3257e48cc0a484292ada28d46f1816d2b523cda17cc07d020e28cc328856b0a223d9c0f689571f7a34044cc42dd80fa041c51986510ad6125c24889cf00722e744ff84270d3e363c378864305ba27a40f182f914260d7c6db8277055e0ac44ab81bb146242f48c5867b155a2a5c38e88ff108e45ec5cc80251a5a28ba6dbc07d0d3e109c1368fe108e211bc3c987d1030a4ae451742f980fa00e4328856b09221b5c19e8cd12476247c2708cd3184d0b7603e8039020e28cc328856b092e1444248807105462d3c13682dd05f2284c36b833d2476137c7da81ba85f30d7c7f081ef05f1363e03e89cf173a27fc34f8039020e28cc328856b092e12542488bbd146219d42718647196a07cc44a8cd3152e1fd446e88471a2a27a46c78b4901ce30d26c7c07d0d3e109c2888f17054626646c787930fa21f145178a350ba656c26c7c78908ea0f749f14bbd8d3e109c2888f1b0f9e0ac4a6e878f0f1218e42f9826d169211d41c6824107ba1d3a5cec07d0072041c51986510ad6125c2888491010e07dc3b08a3124a21f3c4ab81bb15860a0c8c988951a5e211cab3831f067a08640738a1303c62d2484289e88ec300e424884e3081a55621bcc13d00fa125c24a8511020e1244386837913122e743b08a7f09c62ef44ef8675007230b4506840d10ee22542a18cb4985b1c348d94bbd80fa041c5ce8a7f0c9a0d4c386851100923f9c82b820314f227dc839905f0aca341c6e489a71a02259a1bcc13d084601f43868bbd112a334c5568379123e23fc06c80e70a8e152c00c8c2d1b6e25c41018d8e9b6f01f45de83790a960364669891f112a15ac09e84230e1a1444668897706920c6c7d283170c7e25d416b840d130e21d456a874e985b01f438684970a22121c24880cd06a62e748398b4902423e94101811d0a562e0c00080430a1230b426384e3194219dc50489cb2c06254a5dec07d0ad604f43868511158636dc1a98bbd184e01247f3820312c641cc6e4905e984f01f45618511092239342dd824f0b32074c3e8861b129e137c6134e4d80fa2b0c2488b9113b6138c613c03919692ef603e85110e1a1d845ce80cd0ad62b0c24b8495020e12442708cb5005a005c01c8c2713ba253c33a87b5177a03bc6838991031a46b446e88d7114e32843468e091395309e03e84e10bee14443868761173a0d4c248820320e6417c6e48965011a309c3da8e97235a254c6f0cca111ad372682b81cf077e3cd40494db780fa2b0c09e84230e1a) (ReplayFast.packedGroup 6 0x2d043fa8171006e038424b8495037202142f08c35011a1fdc4a286390cca0e24aef8cef129e02244e54cefaace59344a9438993c659344b541b980fa124409e856d02ee56d444a8171006e038428883890cca481c0dc85bb038238542e885ed128a592c51b41b980fa19949038491027a15b40bb95b519a6247c0b88069006e038451781b90666347cb328a7c871301f4248813d0ada05dcada8a97108e334c412817100d200dc07085110712258c4ed958d068e27cc881810f033602dc78a89a2871301f4248813d0ada05dcada8a97108e05c401b80e10a2216ec0e08e151f0e17442f6894513f6278cac6896a82ef05c4034807d027a00dc2b680e10a22124426584e309ca0e240bb896312ca16ec0e08e150fca17b44b586f31e260c7c1a392a1129d05de1c4807d09c6133c26f81710ca201a409e80370ada03842488cdf02ee29dc5058be113ba0d1c0fb9567112a20fc6774177871206f426f8cdf00fa019426584cf02e21944034813d006e15b4070851109220b1c97d8e31231e00140018de518da16ec70a87e50bda05dc0b793c502920c7c78986f70de628dc4f18a1113f626ac1a48b6901722892636d0e11412276c4f983470e6709e4637438980fa139427184cb02e201a409e80370ada03842888491071229dc4b185f32a9a4bec4ed83471e261bc4379908114f90e2603e84e509c6132c0b8813d01c2125c248838917c225943328e650fca481c4b49299037625ac3ca90a0871313942718511071227744a782c72a9a01946f3438980fa139427184cb099e05c4328813d006e15b40708511092257bc1a38f130de60e244b58957011a259434c8f8712a2078c39990ff2c02254c0f995de8e67254413b8279244a254a1c4c17100fa124409e856d099600dc07083471e261bccaf785110b76138c26784df092e1254243810700ca44ec26383890bea1ccc34182c71bcd1cce1a3803701c2125c5188675134a30b40c38a0b2206559c40f438983aa14442dd944b1c4e1f44541417180d201f409e80370ada0384288810714f205c44ef83890ee22e445198c6d0e6617d469684df09ca512c0ea89669a5b01f41c48771020e04f4070856d006e05c44ef8b91146631b439985f50a2201a453c85bb092e125424895b5112a334c55687f5186a209440786752c9a389c4b34c6d871201f4034810714f204f424887930fba1f945428a7f0cf2138c34788989723177c24881b903f21be426790d88e6701f41c485df020e05c44ef865500d229e409e856d01fe125c28884210e6628345c88a7f0d1e30144b38c5189fa337a5c8c421038216ec24382b11efa13ec77d847708ea131466f85310692094c628473380fa0e242ef810702e2277c32a813d006e15b40708491010e1a540fb87612ace301453f8895107e259c9e28ced063e2cfa1c4c07d020e05c44ef851100d229e42dd813d0ada2a1c3e8873314660e242f681c11766385434f8a7f0ec228321c4c07d020e05c44ef813d0ada0384248838912ce1394561889519a62ab4412880f2c990e2609e80ff01f2041c543873314661c34211806914f21f440b889df03aa2e440f981f706360c74506834905b61a7c92183890f112e4609e807d020e144489d89a7030e01a453c81d5010a2a1c3998a3308461f4401b856d01c2124401587f70fea207cada811109c60c7c53f82c708ed1cce03e8069020e29e43e8817113be14442dd813d006e15b4070849105f207e419784fd03aa512c30d85ed0a62021489e87f7134e207c7fd417180fa1444034810714f216ec09e80370ada038407f849117c2259c03d84e5158622543fb81f302e228cc07d9125141a0aa40dc8a87084e1f4434f932b011a17b45ab81c1289605f43c6852f08ea12dc1c782dd9bc63a7c09841b98922177c37c912082e301f4083806914f22f844b3807b092204f401b80e10ada2b0c44a87f703e62ab447f84e501fe0d446d48a7f2aa22a1c21187d10e1a0c6c07c85ed03822ecc23b869f056a06e2034c07d027a00dc2b680e101fe041c24885d309c24484ada86f1112a05c403482dd1466080c1a88da914fe329c6508967141a386c319838085bb01a40b8807d092204f42b684e12b6a334c41288950ba600dc07091210de203fc24b81070bee16a424a8511090e251439987ab0e36440c08782e51eaa06140cf80b705ba2e74af9473380d205c403e8491027a15b427095b519a6237444a85d3006e038489086f101fe125c08385f70b52125428884872ba656ec2ff9667030a067c2d5873305bb01f42488999129626aca978fe5134a32844ca406982e201f424885d3027a00dc070856d09c2448428882dd077e2e441a3833f0e362734add8069033e26425c8c07d027a05c416e83bf0ca212442b684e12b6a334c48f88dd104a03fc24b81070bee16a42e9803701c214442439103021e067c05b8b910f6a1eac5ce8539184e4c5c03486ea984f2694aa689a8973b171c2e489a8972317fc98090ea877f12442b684e12b6a334c412803701c20efc1728957211e253a1dfc4910ba600dc070856d09c244841a3871b2ba6253a16ec07d092204f42b684e12b6a334c4128895006e038408389df0caa0b744b3807b05ca148c10687f685bb01f4248813d0ada1384ada8cd311ba03fc24b81070bee16a42e98511090e0b7419d8a2101ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec0838a7900d229642888491194a29dc09e89db0cd60da41c0413d80620cc414e872e811301f4029896300d22964288817113b600c404480e701c2261406683530b3a012c5a48126811301f40348a5902e2276c102841f00a6258c03d8511092202244c280cd16f20d4c652859d0096137c0938a77030a2d2414e85e1011a2ca4346868f04e629f4236870d2bed022603e806914b205c44ed8205083e02240bb8a1d069204f42e885df14fa1a7c386879126d236820bbc07d020e29e41a3805312c601a452c851103ca05dc53b8663272a53744f98793051e41c20bbc10714f20d1c32985111fe20a74a9d413d80fa041c53c806914b205c44ed83470ade081402989630a22124409e86350c66198c53b84eb217e3fc414e8f5714fa1e4cafb413d80fa041c53c806914b205c44ed83470ade014c4b18511092204f44238c8711723fc43798a7714fa1f3ca6e413d820e29e40348a5902e2276c1a3820500a6258c28881772b1a04f44f98a7d272a1a7cafb8a770f2613ac7f8829d1ead05c63358170837301f40838a790ade144432983472b1a2bc4393872913e629ec36694ac82ef014c4b186350e1a29f409e89db02e30d441c0413d80fa041c53c856f00d229642888491068e563485f89f3272a29da044c07d020e29e42b780ff040a107c02989630922178407c808d0be6063c04488c51052440c18f83470636276c31a8380811301f4102841f020e29e437886f3063629f434f8e331e8d014e03e810714f201a452c8511090e12440328b89008e0abc27c85630a62167400a80af27e2337c4c281df00ea06140e485e101ce03e44d18089145e107c102805313b600d41a391031b96207c0958b01147e1bc4606831d143a0b4436b9412811301f4288806914b2121c5c4859d130a158c0838a7909221bdcb428333217600d405c89db1ece2872034c07d092204f407f80e10ada00dc034817102ee56d444a8389011206e453e86bb14121a7c5658bfd05ba28bc2e880e2959701f40dc80690d7628240448491027a15b40bb95b519a620943fa889502e200dc07080ff092e125428885e101f230d489d964b0c7218d44d18a2f1846061c18f91028d7706e4044807d092204f42b681772b6a2ab447f889500d200dc070912503d228bc4ed92fb008a0d4453b84a315950b766fd876f055e1a7c7ed80fa8373022403e813d01c200dc0b88177071212442b695b5112a14445f081d509fa06e466f82dd0fa217b4a2542dd9422278c0f4c0872acd06e603e85110112019427e8f7717c2124409e856d02ee56d43fa8cd3112a00dc0708497092a041c61a86750d7630f2044c07d092204f42b681772b6a22540b8865100d200dc28881b9011207a416e896312ca16ec0e087d10bda2d5ca25852f096e33bc5d1923b0de215144a28ca10d3e254a5d1c6d70d9e25545d1896899df07a403e806905ba258c3e88089038206e44b28429027a038401b817102ee0e24248856d2b6a2ab447f880f0a220c7c1a38333067e11dc4a7895712aa0ad458c81ed207a56dc4a842dd83d206e403e8491027a15b40bb95b5112a05c401b80e10a2201ec3fb81f319de17442a28d2d0fa20b746c8831f068e0ccc19f89dd1462287c386841303da40f46d0cc0d0e9d3646696807d092204f42b681772b6a334c48f882502e2194401b91030e4e066c36b8d8f934a2c6450f42dd80fa142c0dc8cef0a8a34b404481c10ba214440f487d1289612dc2dd8b570a5e135c248813d0ada05dcada8895006e038403d87f703e610a4669891f104a05c432880ff05ba440c08787270336189436b862b1d72030c13b829d0516205c23a883903fa0c0c07d818102fa023c34f826d0f1a3f841cd8e9f132d0b763e881c100fa135c2e884910ada56d444a803701c201ec3fb81f308522ab447f880f0ca203fc18f8347066611dc23982770d5a541cb07867b0336017c401883903fa09840478db31c3a03ec386831508260e1c16e4d2d80fa124409e856d02ee56d4669891f02e2194403480ff092e144424381070b5229dc7f8833f143a035c77e8a7b0f5232fa677c1e9011206e40bb807d02e21944034813d006e15b4070849122423014378868d128a29dc0dc8107092e01f4248813d0ada05dcada87f5092a00dc07091210de205c43288c0516ca19d444a964b00d202240f4868d128a28bc1a8807b0fee07cc2148511194228242e5904b26560aa419f815f08de39647f08a1c928b1f442f68fce83d301f409e80e1006e05c40bb838903d225aa1c4c4910bbe25120f4c07d00f602240dc8491027a15b40bb95b5155a203c669882502e201a401b851114fa2a0c0e083891356066c04c9103208a01641a3833f13f6278c0f48a24871301f40348a7d092204f42b681772b6a334c48f81710ca2144403780d3163237a451293c9151102260dc807d092204f42b681772b6a1fd4669889502e200dc07080ff092e125408385e101f230d44a2964b0c7218d433a8389146e25ac8258088871306e4083849700fa124409e856d02ee56d43fa889519a6125401b80e1186a19d431986350c7205c42f0964b011a03fc07c932b011236444ab4089892215b4ada8895006e038404287f70bc22ab44078cd3104a2d040c7803d0112056418f944d13fd06e603e8491027a15b40bb95b5155a203c6698825112a) (ReplayFast.packedGroup 6 0x6cc4c489c112da0814394831b0e1a26343cf8c29125a016c0dc431380fa0354073842500320094070854b0a8603640298511020e117c4c489c1040a1ca418d83130c6a1c3431d898d21ba1e7c496898705624e5472c839504811ca6329831f069225dc0f28ce119a1117e066859d2ad10f0e034851112ba255c4a480cd0b3a0d4c5a4812082570abc66f81bd0ede13e4600804312fd0356104807d00a6174c0348107092203541e185670ca604ac35187b5125a448c22f872909f212545148a610eef19d4616472980fa014c2e980d50786194c248856702561ed4891892d00d214444ae896b12ae109c34f870d040a1ca44a480cd0b3a012c1a9905f024e57dc046846d04e51ca603e85d30786194c24885670f6a448c4ab8205125a25ac22f84b9096a139c2888035068e196413b82911e8e254404687291052043c08880b7033e3c544a54729868e01f4329856717fe3c2468b8185033e2554716894a88bf01f42e983c30ca612442b387b52246139c034851108be1ca44ae8b79129200d41a3819f26391ca603e85d30ca612442b387b52246139c03282af1f6a337c0c680f91e0e305446d86f10fde246c68b85d712f225dc1a48fa48baf00d4ab7445f80fa1ed449684e70ace144422f8065055e3ed466f913b12da00d4b058ab52add117e32980690a22121c4ae894b12d6255c5bc85c900de034c1028949098e00d41a386770cb234a413b89511e8e023478a412b80a601f406a83c30ace01a428884910efa04ac17d88210eee0ac403e869b0ba601a42888487092201947da8cdf227626744b68663008e24249f8803503265a14a6e86410e52266217dc0690efa14444b289a52276337a095c07d00d203543be8053078608242e98511090e124422f85c71042296c4b28b791712011c0328cdf130e14bc2988015098e02140c680352d0a1a242eb8a3103e204ac1a483d905f62902410c2b11e951df63be84f709fe25723beca5b09f2259222fc05301aa0f0c034807d0a22117c52d896515022de466f87ab0b62261c01a8347156d117e029807d01aa0f0c2b380690a22124422f8cdf0eef25744b48b790cc61b3c3d5894929ba0d1c3e78cc912d5117e02980d5078601a4288818d0be61ddc4ae896916f2117a3bbc2b100fa1a6c2e980690a22121c24880651f6a117c4c58a5f006a5a14331804712124fc451a94dd0c821ca62358e1a88bf01f432985670ba6124436787ab0b62180c45e88db0de21bcc48d90810e560d1c4c643c380fa174c0348511090e041c2488a5d12ce2e2402382af09f2158c2ce93f119be06140e480f9134e0f0c2738a7f0cc6553448494dd150a191432087930f9e11ac22f85b1150e0c6c45e86f914650f0e03e810700d2297415793f10392269c2888487171216744c4803509f2337c07c8065268a01d429584c70a62011c00a85630e5229fc1e1829113ee07bc3448a21150a0cec3d785b1156d1ca603e810700d2297415793f10392269c032934500ea06142888487171216744c484f919be158c2e984910cc65534a6e8a850f261f3c2d88c15150e4cdc3be8fc2878701f401a82090ba6041c24886a3136a193c519841f040a0f0c0f8868b06922ed418d8a870de21c5e4599550878719dc0f7868914422a1405c83c281ab082402980690a22121c083807b09d200c406a8a5d02ee1aec4c480cd16f232942ce804b097229fc00a81df0e2e333c0c281a3172a269c78b81f08e2f01f432785d3020e1244405880f102a1fdc4008abf120e07cc0fc868d0d1e2aa47078a33150e0c7c542870d0f8a57da35dc17700fa00c4274807b0ba6041c248856903520b7437890fd20322c54594831f10161e4c3bb868d150e0cbc3fb8a3303e657da0bbc10700d22974288829d051e29fc0bb89f685bb15a401884e900f6174c248841921b2202c40f9019041a0b9206ac07d0062014c274807b0ba6098403485110922159c04482dd0832436440588d7122e334406a897705e23c1c667828f03710bc60c281a30d75035603e856719a207e432984e900d214441788717142e1ca40c281a301aa2672394c07d0ba601a47838e0314b605e4530471786a601f428880cd0ca6159c0188095090e2de42ce804b096a14e40918ee90d9a03bc8ab8727041a333a178c07d0a22033403484871452284c652859d009628c461d818517290b76034807d0a22121c37b82dd0c7219141028a29214e25e216ec07d0de61bdc37880530ace00c403d851105ba1ed414e8b15162643940c281a305e2417c4bb86bb81aa25b2178c5111332035450942dd80d2144424381070d761c5c06682dd14b62a0c5188b790b3a012c21387c506a612d425c8539002a0c5417886ea8e2f26343e789868d7701a435d897f2912261a35dc2dd150628c41a9869f2bed0b760348511194a2ef453041b980d214444bf898712e605de33193948113142c3298567006213a403d85d309220d1c172930f21fa13cc412881f10421e7c3d5828f0ffa229c20c820b0d2e1c5c47a88f31122230423f86811169014e083807d092229e4029896300f6022451780eb0dee05dc4c2802f05ba276c0fc802b18d22ffc42381b885bb01f40448a2f020e29e40bb8985066615bc075805312c601a452c851109224a442e58a1d14ee1b5c6b087930f9e51120bbc07d011228bc075805312c6)) (q (ReplayFast.packedGroup 6 0x19ac0b882f10256116c53c8a7f141a259c4c485d3209e481c27480e1005e2a1c5f38a3288b704ac03e8511022a0bc4248845b0806261453b8cff01c215bc920904f145e29ec53e83330bbe1e54a01445b825601f4288811505e205c4026866b00d212442e9856708b61e4c3cf87ab08d6270427886f72c9622cc40f87c500f613a4452868d1e66261c0d495748f8b1df44b589650e532fcc4b444f1946e413c518446b80fa0d441018d5b240e08b413b8965130e07b403d8a1f067e43f222dc07d0ace174c0958511022a0bc40b8866b003e1244278808708b6413c4b2898701c200bc0d490a1162a28c413b8d5a88b7007c03e81150cd61444178812b0ba613c42b38171011e12442f8845b0de61a5423589491a360384790948289e301f42488a0b12ea481c07090a113fd11ae03e84e900f6174c24888a5114e22cc8e880d91b4e270222dc07d09222a0c4c6920701c2428451b412b80fa144408a82f102e2007c083849108d6192c22d812b0ba61ed4496896b16e22842235c49114f2174c1e142f1809a03342ce9008825704ac03e811502e2082400f85110922192c22d85d309ce159c3da84f1090a03ac850846b072a3054178894889e305c4026866b04120d443868203045a07b43da807d0ace174c32584912aba31345b880d913fa0e545c9833f12e912164ff8b7112ad11ae3da807d0ba6192c24880eb21420e545c9832712ed116e03e864b022a05c4026866b003e14442488a09080612144b186931ab6340c275828b145e28743568327120a172c7bd84f1130904ae03e81150cd6007c083812b14f2100c37b8d5b145d04ae03e85410a8a152c0b8866b0412041c248839507861ed437b812b09b61a4c4ba895313fe00bc0d48d5b04ee2c52095c07d0922041c0b885450a9608241ca83c30f6a139c095897512a601ec59390408787139c4c48a0d12ce328440589c682e30b049f8412b80fa12442738545194223ec33587b50c961bdc5b886af04ee356c9f88956822b082400f8069020e01f4248849514ba296406a8a030ace174c06e88b30de21bdc3798a2914c2108c1a8952f14b6139c65086930f6a192c47d86af0d5209dc13f867908de27b41ee8a5e81bb01f404385d300d212440298a5b25f6413c4ae8a6109d21a54452405389ce595a00fc06900fa041c029801f025603744ea8a5d0552159c08a81710832245c1e18d6114b61ed44968d1d14c20c7c7dd43c380fa041c0348a5d0ace08043c98d1d063e0e046d4864914b632fc4968a5f0f8a29820b8c07d04020aa4083806914ba1bc437b86f31452298420f835122d61a7c2378c4904d90456029807d020e01a406e8a5d0ace007c4ea82010256174c248818502e21e4c23583811b5218d43198a5b09ce24b460a8a610dee28a4825845b1c3603bc08a8dc882e30614029807d020e01a406e8a5d0ace007c4ea82010256174c2488d6114b6139c3da892d182a298437884270d3e4cac3c785f302c9037600f812b00fa014c2e98107092222440c280dd13be159c0b8894f09d20f0c4ee87b51e0e24b460a88db13c61bc437b87ef0d3e273c102845b2bee0c7c1a982e512e1116e102846d08d63d1c82a8fa4878701f408389df0ace174c248869b0562198c6af87930f9e1ca20b8c05300fa041c00f80dd13be159c448812b0ba614442438065055e06f45c484f9039e07242f980f90a5625c44c884c7078619dc4e7817113ba1a6c4108663272a357c4f089c90f260bee3678d1282e3107c03e810713be159c0c285d30922139c3da892d182a278c378869f0f1e11ac7d240dd80a6007c4488185025601f42e98107092219ac100804d252205c460c8e25063e0da423588b91ac20bec27380dd131225e42b387b51c450376029801f112201f49488171009a19ac712831f06d2041c0958201183222e42358d6105f6116c2888487092222f44b38a33144206f40e492090be6269c320863d0f1e02e454386f901b922f603e856909ce06142e984910f6a42847dc8a1312ae02e40e4899885f701f42e981070922259445e8a7f14620bec50f931f03792246095807d0ba6041c24883951af222443358201009a05c460c8e25063e22e44b38957129242843c987b51ac2259245cc5d3092213a445c88bd005e06a4172882915ca41043c98d6114fe5a1451848bd931225e44c385672c96358448b87931a3d22e62e98491117226244bc864b0dee2e4a45cc07b09e643f414b89f6912335e4095839512e2253c1e18891139e277403e810713be1ed449689e30d3e081420f856f00f600bc0d484f3162a0c7c19f827708de27347f08e58912301f408389df0ade174c24884f70d360ac4410866327e227846af894f0f561f3c27481a90e5340544f143c380fa041c4ef812b0ba601a424880e321420ccc40f87b50f560b944ee89e10efa20821cac07d0ba614440838491019a32942ce804b2372049c4ef89dd063e0d4c3258b930dee273a095c07d0a22036407380d502560c4e5a4845e8257035403e80e1138205c44b840d580fa038407380d900d214444ea897f00920da40668b490239007e029806900fa041c06a80e701c203ac095801f06262974514897f040a417c386863b14c217c43cf8c03125a296a00fc07d01b2039c07080eb00d204ac1e184e9084a007c00c80250a96150c08381851692) (ReplayFast.packedGroup 6 0x7c2888c4526d6521c24886bb130e25c40dc8f870cc60a3ca6e817903ee25d235dc07d0a22007c1e381850b2a1754a4380f926d602342f0808501ba12040168c45090e1244b42848513ba273c49386630d321406211870d0c8a1404233831a890b01f42b7801f0a2212441a38f0f104a321c3fe958d03e607dc0bb95df0d3e28c48f189f482ef27947c38a0a81bb007c03e8511188a16549b59487020e12444ef898912ce037453f8f870fca3c6433189f718c20704a6e89a71672283206ec07d020e007c2888c4513be4dac4b3817700f6521c4c48481000213d47bb8677005a1244351864f09d626d451980d5141a107c10280dd011a4d5c346868f23c63dac543868b0e961f441cac70d0f11037603e8511003e4dac083896709d631144ef864f02ee01ec240800109ea3ddc33b85950b7612440e08b57078e184c54387930ba21a3c63c40d583ee1a4c66c401f80d201f428881070922007c06a80dd14ba29e44ef8a0d0ba60c4c1ca8989194a2de453f84df09f221dc0188966872b0374189807d020e03544ef801f141a07dc0438a790ba601a452e84910d7600d44b387fb00ca011c0298a7f058e38c47e39344862701f4083806914ba144406c80e701c20c4c4c440dd81aa007c034807d0a2203741ca80d901ce0384235877f062629642428a028eff26144ba8485850a172a235c07d01c2039c06c80690a2227541898970872b01f406e864b01aa007c034849108d612144ed89cb13aa25c42e987b5072a2dc40e7894e890b11ac03e80dd0c96007c034851109221ccc5018a0912ea174c2b387b5019a2de42ce804b224613e4242895306a600c414e8b1301de048a399c64b0922021c0fb82850b9629644c280cd16f2012c27c8d6512c6077c01891008b971a4c24885d309ce1ed465088fb0d5d11ae06e80d5003e01a403e849108d627541cf8a0288d701f406e864b01aa007c248846b13b6272c2e984e70f6a1a4c6508b7111ae23ec4a78f0727ee1aba235c07d0ade037400f8069092200d41a3839f1412022427387b512a61964032804709f209dc8a6439f810e07dc142817081bb035400f806900fa144424880dd073e29dc4ee8a0b0ace194c04381f708b611ac4c38035068e05c43fe967504ee20944b284f1a7e2175c0de446b83ee03345bc804b1aca1df40ef80310506440222dc07d0a22036407380e10626261a1cfc0d5003e01f42888ca50cc64e541cf85430a9603840128019130a25c44ba89730ca6078c13c821910922ffc668897715aa262c3d58cbe873f007c03e85110cc64e5411f8ca501aa124422d839f0ca611ac4c2897512e626342b3808703ee09e4379879f02f210647d08917198111ae3298491006a0d1c2b7846b08da28240438c6c88db12442e9879f280511ae50889fb010e07dc399439f81aa007c03e849113b6272c4b889e30ba6159c379879f0d2a500c4598c7121420cfc49e83ed080e273c4e6877f13a21d0c1cf445b80fa14443319395194a13dc06a801f00d21f3c34c8e770d9209dc16382f108b6276c4b889e1129e159c01787ab2795116e178849102f207dc8708953011225d2178c08700f6254a0bcc65302e225cc4a481e3006231ac4974171806a0d1caff40dd81aa007c034807d0922275452c8a0314b607dc329808701ba29843e7817102f225fc01a83472cea31bc3be82791d1e27b20bcc07d00d20374530817101aa2754329801f140607dc248925102f225745148331271d05c6034807d01c203ac4bf81791451037603e8069003e280c0438a590ace174c06a89d503ee1dc43cf85f101ba036407380e101d625fc5148b4924a204ae2108115811e060206ec07d0de601a4248940321b20d1c018897f24a2257206ac01f00d201f4248820902560bc408a8a5901aa280c52d85d30ace037482788b30de6298208ac2f1025604540c2801f00fa144424384910cd601340b8845b08d603346528b4906d216748538a0b12ca039c41b81230c8a190431e8a8301fa357423695f688d701f42e9804d0cd61444248846b0b9613c44a4896512aa255c82786d701c625ac48b91788b97013424380d703da0d746b28bd9096113c603e807b138213c44c381b912ea25dc4bc904f04fa0c9c0fd885d131913c603e85670ba61244017968509e2284c3cf833f2805116e00f811502e20bc4095818500fa1444201896314ee33fc9208ca5209e28bc53d898514fa1e5493442f1825604540c2801f00d201f428882f1078619ac0b8845b0806258c4c28d5b0b960ccc517445b80fa192c24885d30ace139c3da8f0711ba235c56e964b194212144a989751ab609dcb4c43c38922296450185d309ce378478342f180fa04ac3258115003e01a424881cf169217841788a59140652cc4ae42f180fa04545a485e106d2012428880cd0256061400f8487092219ac5bc859d214e137c09186450c8218f407e8d5d080611b43da8f072bee24b446b8ca1142104ae08a8185003e01a403e8511090e041c2488a5d14f2283433585d3010e04ac53f84e70d263284453880b11f620cc0b88967078649d41458b49214e33d4357950b0be6190431e83ed0f261e3c543417180ca06f41608093268904ae03e85d3020e01a452e866b0a22124497d8ca5209e481c4b38989150e28cc4e084e9005e2f9a08ac01f00fa14440838491022a))) (q (q (ReplayFast.packedGroup 6 0x26245428a5d14f215d401a848d2a1a1384669882511ba403c9fe84ed150d2a660fc85630b222a644c44ab5a8ae35f24dcc6e9171926d605d81872c5124f60f189f2925b194c32889dd1bee296a45cc1e31171231652c879f14c123060f180311cf522f651886f5150522e60f289e6914b276c9d389dc912321d49d3879f150521d653b879d14f920de00f82c3239d2086002801309511fee4a78e5d12a91f3e4ee833114611e364e786f513c51dfe51486f514c11dde13b809a8e2f143c4ce85f9134918c60d195168bab02f419f810e8b1f03cc2c88df28a5f0d5497b450188f2276a1f7c66707dd1216019802f12fd11ce2c7801e88d726e400f445b8cd255fa1e2c6df2715095ea988896827b1b7c1928e8c82430cbc96f41078dbe079431840fb8cd2270a071c01f0a1e4d9471e40dd803e143c0c281a91866260206ac5890ac101f611e83c504ad01a634786f30bbe124445995fb11fe539a00fc10700fa12442888069003e16ec06a849514ba0374090897f01c6070407d89d508b629843e885ed1c2a512c52d867509fa0e7c4ae8a0300f630b409e8a2888b701f403480d5024225fc0838a5d01f627541a3856f01ba144424885df0de6500c58090bf0f2a245c52d8a5f19a22b5450b40fb80fa041c03480d514ba04844bf856f01ba125400f849117c2257403d802f08b628a437b833301f6298438985df21b242fc0fd8a5b1406119e34d952c81f7048422d80fb003e2f8407181c10fa210a42f68db302fa023c34f82a904021e34136847507360e34758445b80fa0354034801f17c2257403d80e30382041c52e812112fe15bc06e842106a2080c6d48a5b09d60c4c53087d10bda1c342098473229e0c52189c4910bbe119a071c07d020e01a406a8a5d024225fc2b780dd003e124404285e101f2038c0c281d512ba00bcb428a2908b627541a882031b52296c18984eb14c2119e379871688b701f4083806901aa29740718185024225fc2f08491003e07544ae802f2d0a0234042856f01ba0d1c7878825103e2b7458086bb0de6121453040e3824203e403e8085020e01a406a8a5d12fe15bc06e801f0a22124423380e314b63e1c827869913da27540f18653068e00d40dc8a2908461c3443a8f9f01aa01a40f981f706360c74501834905b60e5c7fb41b989221bdc0fc90f081c7007c23387d100fa14440dc852f024203e42f0810700d2035452e897f0ade0374248864b062628a437b833301c64284459880b122e20fc3d4872714be1b5c3168ecb142e27b422d8f5109d627545f0895c88b701f4083806901aa297432585e1010a04844bf8491114a1a944948aa912ba3d9c4ea43138d4601f403480d5024225fc06e810714ba124422d84230e1a280c189839f06a22752233c07d0bc20214083806901aa2974090897f0ade0374288801f0b76124453085f50de6385458088b314b6245caa8864b0f3a32fc26f8a5f0fba512a0dcc07d00d20354090897f020e2974288801f0b763c6452d84670bea06e430a86cf0fba297a233c07d00d20354288801f1e32296c09080f90bc202144bf810714ba16ec24887d10c36137c27e895d005e063cb318a0308b65a14514445b80d2035452d8495020e108c386831306a21dda189c07d00d20354090897f01ba041c52e84911f4a0c6c5018203073e27520dcc5110b7629842fa879d0c26137cb29412181ba01f4083806901aa297424a801f0a2212440668fe71e36093c2cc81d313aa296c33a895d09d60a7403d8031027a28a41a9812101de17846838877133a280c0c48c2d16521a3c53040dd81aa007c034807d0a22036407380e101d607044bf8a29019a16641a9812081ab01f4288801f0b76121ca43936b0902165462280030a721b3406a80e70a86151c2a580e108d60c4c0e08b571292194c1e38c85131a1e4c22d868f0e4213acafd40d5803e01f42888c4526d6521c24880dd0372192c2338971129201ec275829d01aa26342ef868f21ee42e206ac07d08ce007c2889487092203740dc8c4512e24dac4a4807b027a25e4240802d000213d47bb8677053a192c27580d512ea081420f85950b761f445ab870d0d3e0f1c04680f926463e92233c07d01ba06e43258511003e120400184870b76165429c86cd000213d47bb802d26d6521c248856f0efe02142f0808d01f214042ea83c7030a5a1423383471e1e20944148add190e2ffc7a8872b0f521aec4b4868912a11aee27592ce88cf061400f807d0a2212040168c4526d612444e7894f0e1a13acb3189cb040a3d1c2338fa48a0301f43bf85e10372037400f85110902000427a8f770cee000c24385bb0b2a14e43668c4526d61e4c3e88501129e1aec4f1477f8372037400f807d0a22120400084f51eee19dc00184870b76165429c86cd188a4dac2fb81c116ae0f1c30987930ba214044a78f590d7713acb2945018ade192c2488347217e454c14e896a8373037400f807d09ea14446228595290e16ec24881b903822d5c1e38c850c262a0c3c989dd130e17443798653068e15bc57a41b981ba007c03e8511090200b4622936b290e06e43c987d10fca2a0c4ee898712ca1bcc32983470ade063c5f241b980fa007c288948701f2178406e8481005a16549b58487092217541e38185037225244b29685124e198c34c850112ad06e603e808501ba) (ReplayFast.packedGroup 6 0x299ca6a860504ae277c274807b135a269c03781b3027a27dc14b9673013e297440789bd0fde12d40858e2d017a288209ec06f003e143c4c481a914ce5354302825713be041c51982b503d60f6c54f825f150a12dc26085ad137a38b47788a5d144202dc23e813c935b007c2878989035200bc53394d50c0a095c4ef84e900f602ec085882515ba334c4e38ccf208a59c4506827713ee297440dc20103d6590208ec01f04ae277c82b804906d22d2407889f71ca6049408e883714ba158c0628a7f0c9a34044d34605803e095c4ef84e900f6041c51980d901be03944c48b49106e415c72e956d14fe27dc51080c50cf60a5c0f388e5134d095e00f8107146607e412b881b0cc629fc4d885910096181446e8add190e263cb1789ad063e33da302c9b1003e143c12b881b0cc629fc14e86330c6a00c427481071466299c30289ad032e176ca1b8c730f261e8c3d783ed080a2a1c5428f81148526c600f850f04ae206c3318a7f053a19240838a3303f213a4533898929aa0cbc9cd49ad803e095c40d866314fe0a7431b86350c92041c51981f9006201ec2c8804b169203c48148561023e0c7c2f780c52bfe2a1c4d384d30f46068c6514605803e143c12b881b0cc629fc31b863509d2041c5198a6701b2037c072898916921644ab58561018a17442f789a7150e16bc0d187a30c09206e12b8649003e143c0838a3303f200c410484e900f6299c52e8675091a11f490d85712ab6225466989890fee237407284ed150e17648078a85257e269c2d781a31561095e00f850f020e28cc0fc803109d201ec533825705ce29742468655243622546698aad0fee237440788ff01ca134453f829d0d76383c0d18a85257e269a268c01f0a1e299c2b884e900f613b4543900f1aae2a1434a87db29ba2832173d19f003d095e00f850f020e28cc0fc803109d201ec533898929aa037c19781a9213259d49848825105228342688add15ca1aec303967914fd041e00f850f14ce041c4b3825713be00c41738a5d0926120c27789891036155407a89ad14f213a44d884a709ee29fc4c7880f102a1fbc57293fc9363007c2878a6705ce297427789ad14f25354083896709d2206c07a855b1312095c4ef80310c9218cc3318ad514fe283414e88c716262a1c3c98ed8935b007c1738a5d09de26240838967103603d40c7808d04ae277c018807b1d2a2bc453f863309d61aec43f8ad5102a2a1c50689070d1e26c486089f69037007c1738a5d09de2624249810712ce095c4ef80310e22206c18f89ad15ea29e474a858915e229fc2b08633053a2b2c2f5884717b613ac4944af590360c7c4d6801f0a1e095c4ef83491442079453382e714ba13bc4c480bd0dbe041c4b380310e2253540d4967519b631745064af1803e124c27a9582935b007c1738a5d09de262412b89df020e259c31c863f040a26b4506808f15aa59d46e98a789037007c28782e714ba13bc4c484830926041c4b3825713be00c43888a671f4a28340478283103618e431f89ad15aa374c2108a79062e06a4b3a833b14420b5c0c185d10a9e17bcab284a7150e1e8c27b8a7e95ab007c287825713be07dc083896705060b9c52e84ef131200c403d8a6701b624a4405880f102a216c3fb87ef15ca134c9fe826714f2104443f8a86935b007c1738a5d0926041c4b384df09d235f42c48a789037007c12b89df0e223e9450681f7020e259c14182e714ba13bc4c4803100f63a9ca38831b150e036c0c783ed0bca1a5463984c918a513be241801f09261c442c890a701e60d4c0258df30c723132173c01f0a1e041c4b3825713be00c4388830314ce14ec24684e50caa11f424e8895155a2a5c407884705ce262428180f306a629e47d28a0d2a2e13bc0f481971006206c07642e7803e095c4ef810712ce26b453f82e704ee0a0c1478a0d13ee1a6c102841f1cb209cc11e808d01ea1fca173c01f0a1e041c4b3825713be00c4533847d0caa1394246849d155a203c1739506935b007c287810712ce095c4ef803114ce11f432a84e5091a1274556880f00f60a7435d82e7996659cc0cd8a2114f22c644d34257803e143c083896700f6299c3558d4d06a21a9c1018989090a29fca388a5d031e5614275808d091a193423e889528422b44543827705163d1c5064107803e143c5338ab714fe041c4ef8f67008a0b0435583510d4e2f8451084a31ab6262452e8a7913ee1924246803708fa095ca864107803e041c01a80391312439c52e4107803e143c55b8a7f0e22299c08390e709264bc424191a3131229e492285630aaa18e43198ad5063e0d245658a21108e210436f80bd03ca330c59582e7269a0b444d64ad5803e139c3888fa51d4e2d4c18d8a0d150e02141f6869303ee0a147f64acb803e193c7a890cb13ee28345a787f2820f007c2878ab714fe299c327806514ba1234271847d22d22a5c4238ad5159629e492781d5150a1b6c33c8c4f020e27dc51082bb1d4a0f541a48d8695ab007c55b8a7f0c9e1c449b2835322c228849378a0c959717dc00f850f156e29fc52e84e314ce11f42469169152e211c66988dd104a225438889890b524ff407a8421159617446508a0d1caa08143f98eb32d352b2e00f80f5156e29fc32787110ac237ec3228a0d16a60c7c8654ab7803e143c53392fb24a23e8434288e313be)) (q (ReplayFast.packedGroup 6 0x2f148608f1d0d5e25444a58277178104f6351808509d60a740c7809f15ba04f4269868f041a0f6c53e413d89d602140c7829d013e203c55f8815101604f40149421111a29f209ec29d0c9e086431493568243047400f870524162cf476e87e31bbe116c434813d0242169c30c8085039a296c530895d0c9e1a3c2f284eb053a063c9ab809f165218a4a80880e839b007c59e87e30c32482c76e87051bbe21a408e845b027a04842d3848d039a083600f850f010a257c5328a6b09d60a740c7868f0bca2ca20e6c01f24162cf476e87e30e0a377c434811d08b604f409085a70caa123430c80db010a15e423e8041112a334c5568825101e1fdc0f981cd197617442ad84a312ca1394b2641cd8af206140e6810b213202ec10689a51296138c04f4619803e0704302c5eb1975169e00f850f129e27544eb89dd13c615e4326868f180a4f842e881c11975048608e801f24162cf476e87e30e0a377c22d8869027a143c92784fd248e2d6ca2185ab01b604844ea89d713c218144c84121803e493c3f184fd167a075430c91730c7219242ad85d1023a482c76e87051bbe116c434813d2886036c287808516b6169c52a8a5b14c2297c4ce868f0db619e43cb8187106e145c43b96a1213228a418f831b02420fb44f68159106a313a43bc825103e2f1447386a91526082c26487f6906f047400f920b167a3b743f187051bbe116c434813d09fa510c5ad850f0b4e26740c38a550176493c52f86db03aa18648b986390c92156c2e880db010a491c2d59629021618bc40f8b6d168228a40ac83552899169e08e801f24162cf476e87e30e0a377c22d8869027a13f4a2180db248e16ac5ad924f0a1e169c5328a81134a18162bc847d0db626d22d3c01f249e1f8c27e8b3d03aa18648b986390c92156c2e8811d24163b743828ddf08b621a409e944301b6007c28784e3091a02142518a6b14d21a3ca1086790f2e5672251c01f091a047427188770b4e11f434794fb142228dc7f59494827b007c287898112fe25c44c3898d091a11f4271868f22d2225455688ff218225cc038813d129213f40ea82bb0162510c03a9420827b138c2469169155a203c03d86bb174a061465e41218fc6007c3828b3d0e76143c92792e90ddd047608e8121027a116c188897088b71f8c00f836d23b904f6090811d003e00b4831850f027a29544bf8a5913aa457c1b6859308d600c452d85db12ba193c0328bb926ca4af49528c211452285c4ce80b7001e12dc36f81e50646063422d8b2b05d20e941dd949f13d9116e2738017003a210446c88a315521a94a1b4325803e143c52a95310fda27b4a508a5e827b048400e801f0a1e00cc9df803922be0db42c9894f13b6275c4ee92bd254a4d9427185710c9a11f44c880b7139a12642d786df24fd048608e801f005a418c287866906d6270c71284a3130225fc4b9848512ea11f44a48f6725f625dc4c386df0c9a38849a488fc823b007c01690630036005c00c801d0a1e00bc01a803712ba275452a845b209a19a41b58f6705824bec51484791c4a318c50b8a5b0aea280c4f680bd064a139c13f8693228e298488793fb03262f3a083c11d14f204844c48107005e00d44b38be113bd041e00f850f027a29fc0838a330242262406f811d14f2299c3028a5d1bee4bc427a858915e2277c4b3864903f20a74197807b09d657fc10a84d3108e2f5c661879326fe371a302c01f0a1e04f453f8107146604844c480df023a29e4533941d09c648545d38cd3141a20949738a211632269c05d84d10216259c0c38c5089a302ec9e1413d803e143c0838a330242262406f811d14f2299c4718e951d7e259c52e89a7090a1234272941d0176066c8f94121803e143c08e8a79020e28cc5c181d325ea38d452e8967091a00cc272807b024229fc41b84fb1d7e1f949e889df134e371c13b81f918cd048600f850f023a29e40e98e3512ce01ec53392f514ba11f42728033091a36745438b830d1e45a4b448aad0bca203c23480f10d762b5c4ef411d803e143c0838a3314ce04744b38ab714fe139c09090e726ca2974510848d08fa15c43268499112e2a5ca98884713ee415c4ef80391c89048600f850f023a259c09e81bd156e29fc2738065020e28cc533898929aa134452e848d006e11f45d3864d093228346698a971fca0abc66f876f104a211c4ef84b5015604840fc8003134e345477889f689a3007c08e8967027a06f455b8a7f020e28cc78893f11af2277c15d8a0d03f200d4b4f89f6827b007c287811d12ce2adc53f84e7020e28cc533808501ca176c09e898929aa064c12b8a5d1e22124c8d189df03f2193c54c8035065e09dc98493f109a6072478e89a684af139c246803708fa193424c8cd307b504f600f850f020e28cc0728085023a259c55b8a7f09ce299c873936514ba2884246847d0ae2193424c94fb112e277ca98905713ed047600f850f14ce025412b89df023a02340cb813d20ae3a5c4fb8a0d04fa59bc8ce8a5c827b04740cb8605003e143c12b89df09d2299c4c494d5005e04f452e96170cd6013453f83db15ba271c6678a0d052e080460c89f687b7209446e93fc827b00bc24696712cfa334c29088dd2cf5047600f850f04ae277c533811d131200bc09e8a7f0cca585c52e9671155e134209ec01f0a1e04744c481a9005e) (q (ReplayFast.packedGroup 6 0x39244cb89fd29421e8c3d79319128d038e00f84e3091a11ac090811d0e0a14044c2943f0caa2a5c42380e306c20d5450e8e45145d038e00f84e3091a50fc54b8847155a23fc2518a09084a038c51780f7840a4bda071c01f0a1e1234271943f152e211c669882509aa298c06f832f2d4207e497396011ea2061450e82771f2e27ca030c1070242047400f850f010a018409d80fb091a0c948af836d01c6298c2808a7708fa138c8b48895155a2a5ca1088ff108e29f425187cb1412361421386391fd2542451740e381ee007c2c9836d22be0474382850f0bb6138407181c514ca25944ee857108fa065c32a8ab10b5a16bc54092bf13490716446801f09c2176c24680852a1a5a24669869311ba501c38480f326ce3e940e289948e131234a868aad101e334c46e864d08fa15c427080851146039438494fb257e253c4f085ad2cf5228e4e7898f12ad223600f850f09c2176c246808513ae19544af829d032e263cb318b2915a2203c502868f0c5e2afc5358219084e07cc0fc8fe91455038e07b836d003e457c287848d010a04745dc80e326ca010c95e864917760364352870913ae28ac50c81e503f2437a384c4e1091a02142b884a119a62374a0389912d0e2662352c48d233228c2192c01f0a1e04ec07d848d024204744c289810bb615c4270950d112e225466993fb11ba1a34a03896d064a252423185ff0f261a944c38661058e357a352c1c90bb6021465094210f5e25d44c6898b055e109c5704463839201bc00f850f130211f42d5851f0b5a2cc4716898b001e25dc7d094a1130e25cc3269348864b007c2878121130a04ec07d84e1091a04744c0950d112a4fec3468cd311ba15c42ed81971c8259bc3c982770d4a261c3308d5e8277048408e801f0e0a143c74090630cce488c59d8e73009626144c08971130e25242ed829d131e065cab2880f0f262afc6cb8691063e4c9c4bc40fb8242047400f850f14aa29644bf85db22be0db42c98a5b09ce03dc4ea864f01f625745dc9365257a4a945148a17133a003c0fc832303ca16bc0c6821b108e21045bd83250a2e180207dc01f0a1e457c52d80f713aa193c2c9836d024229642ed8a55023a0a744c78197101e559455f87930f5e3d4c52f86e30e12285c71c8a2881ef007c28780fa80c3007c2878085020e048408e80f70a02176c0c9813b10f6139c2318a5513aa0f6c334836b15ba0e045018093138e1a4c4ae8f1d05820114030899c88c7007c287812101ee1404273811d0e0a124c74090630cce2cec73984bf097a00144eb894f07b62b744948277052e118c4e4487b827a007c52d8e7313b904f600f92230fc227541b592a08277041c09080f70a020474246857f09c204ec09e83db10ef334c65a413d803e143c4eb89c514c904ee00f850f024203dc28084e10afe12342ed813b13ae56d4334836b112a0e046508a048277048407b85010afe095a07bc01f0a1e0214090811d027a123407b813b09c6196c43b8a6312c611f414e818f15a121de32d801f0a1e20dc4db895e827703dc09e80db003e143c042811d027615fc2ed883712be19545328523180a19843f0886984ee570241bc4e1106d04ee090801f0a1e21a207bc13d01b6007c2878085024203dc09d886994c629dc8a286610fc25374504413b81ee04f408e84e1027620de1ed8cd3243504ee00f850f09c215fc2468a652b6a198427f8e291582225207bc13d01b6007c042811d0a76138c07b857f0bb6064ca0a889519a62d0441288dd07b605549a6810b0c0222a419d813b0fc7205c06140f78fc6007c287813d09c6123406d80ff010a04843828a63228a11f450494fb055e28bc07b887a8fc704f4271848d010a04843c987cb082250fca7c8a7c8823138c2bf9415155e599a09ec0ff0242047400f87050a1e04f479e8a5514b2104432784e707b6321c5e284a314060abc3f180f70f261f5c3e58a5f2b56298207bc0f7083e0d5400f87052af218e43198e5908e2312418a47e3803e143c2738a5507b6321c5e284a314060abc32781930bb615d406d80850fc60a444f688370c5e18b4314820b0422169c3fe934d14be134c3d78876906f007c28784e7190e2f142518a030c9e29542ba883714be1b6c2d686790c023ce44734837803e1a24552807d142e1fcca0f8a288fc7139c2518a030c9e383c52f85a704322aa40fc831f1f4a28a22d3c1df03c652844f644a38c9e07dc142869321a60862208c01f0a1e048479e8a5914aa15d404a80850efa296c33087e11f4238a4a6e8a5f0d32280c2d68a6108221e647e1413d803e04f4251895d24462592251c20d023a007c28784e90946295452d83db0cc21f8456e94dd18fa280a251c01f0a1e13a408e87050926418c3339223167612fc25e800514ca0f6c56e892904ee0a3c4fa846384be2a7c1ea84730dde116e2318736841b04846b6801e827b036c00f850f010a048408e8705027a1f2c0e684eb053a063c04f880f102a2b743f78abf120e08345318a5921320c7c6cb420d823a193c3e5801f0e0a143c1ed8e0f14aa29a43338b3b1b2e4094371831f196e28620e6c121023a007c382850f12ba258c4af86671676365c2ba864f0d220c7c1b0895712aa07e45b5413d803e143c0428121023a04f44ae896312be25ac2499063097e12f42ed819309ce0f6c34787a3000a) (ReplayFast.packedGroup 6 0x1f2c8058a82804f007c07d8693010e139c235811d004e25fc2498e8120c62cec73984bf097a252400289710516193c0fb884312e62e840988979228e26343e58b2f063e1184a3b8c0a8263007c24984bd20c6001425f8ba11676199c382835501ea108418b869108e611946a4402781f6139c07b857502fa1a8412e87a302623cf4013819f133a0c944ea866905810c9679e8693023a193c14281f710862f5c4f6833b0722285a160c01f1e7a1a4c04384e70e0a0dac1388c63145227b40fd827f228d009e79e87a30bb21a4c04384e7023a402c46e88db190e2f1445387ef09461abc013811113aa09fc18f866918c627b2098c11d01f605f412e87a32526176407b895d011e007c349808709ce0474382849320c6199c73984bf07de191c00184b5040e0d5407a8421062e11cc16b90270262487c0c280811e3a252a12ec11d003e1c1453084931d02199c59d8e730c8e25ac10381a926da1a420bec0f70aea03ec08e801f0e0a1f2c21485ef26fa18cc31e825d064a3cf40de836d02fa13644f6838f026250bc16089d503ee5a7a1c7c429003e17bc0be87cb0e0a1e2c07b8575023a1d2c803838f14be267482487af063e52ea26cc2bb285e52c423a436d81ee047400f870501b2155407a873f14520c7c1b0836b03f6285c4ea864f16d50c9600f870512ba2cec7398561129e03640e6425d803e10a42f7937d0c7a18cc3e587050f1603dc2ba80fb023a02540d489c7011e020440787af0fde24342b0818316761d2c52f40fb81ee11ac08e801f0e0a25d4501857509263a043338b3b1ce6254c17889cb0352193c35d88c7101e28443f787cb0bde24342b040f788d6048408e801f0a1e29544c08a6309263a049118e7307de257c53289d709be01ec0d4864f0d76231c407881514d62afc483847109462812071c061020e048400f850f091a038c07d825d14c62994270857f09da589cada8a6b140a03dc44a425d820e018407d80e3003e1234090825d0a0229dc32a847d0cc21f84b1380411412225455680872ace203c06c80df145e0d542108691278a153c4b1808f1b4e13940c2951684bb041c03080e304ba0c94b13847106da2a0a238c425003e17bc34f937c86db138407d8579091a56d466988dd104a589c21280e3023a17648078a810fae0db44b282af037a11dc23a831f07be4b7c4d2436d89c215e424695b519a6237441296730352444413b85210b5e044c4d2831f036611da192c01f09c203ec2bc80e3091a047450586610fc213b4ada8a1119a623748078a0f1f420bc44a98d5710d259ca12ec10700c2007c27080fb0af2038c246811d0e0a56d4b4e8aad101e071412e87cb09da10a42f7909f146218fc297425d81f6038c5418a370fc20d546a6842113c64f1463e896a838b021c34a8d5681f7038c00f850f091a11ac090811d130a26044c384e10ae232d433087e109da2254a6e898d12ea03de2ec950481c7007c287848d08d6047427180e301f626042b8864d196a22546698aad152e237447f884701ee25c4334836b070225d40438693194238846ab85d112e62634829863f262103de00f846b023a1c142518975038a25dc0f2941f12f20d5407b41c5884a007c235811d06c207144b98d1503e607e412ad47112f1071600f850f13020a8c1ea8aa508de11c412e898a81f7038c00f84e3091a0474382857f01f6071432d9415112a334c5568a97104a237447f884704aa0c9406f832f03f244943fb8a8d021e087410d84d9030a067c13b81e506da14842ff87930f4611dc212842914210db600f853b11521f8a192c01f0a1e505454b8847155a23fc66988250cb615fc2718a2b094627fc212832514260cec09d4325803e143ca0a8aad11fe138c54b8847094627fc515847d19a6237444b865b0afe0c944f481e30cf60a443f68b550a4628d43c9895707b20abc2384325803e143c51582a307aa2a942378471146a09760c287932019095600f92f701ea108418b81f3040a0c942518d1513fa279416b807107aa07bc121825d04aa1a2413b8e0f141d0c9619d81e50435071607d80e3003e143c271811d0e0a07141b6832525ee1084138863f040a275c4e580870d265a246ab85d126fa278a192c57f003e143c271848d139e28ac33483812b6a193423e89ff112e54c419289e918c6255a1b6c1c501f6038c00f87050a1e1c24138836d14551c262bf801f09c612344e689cf2b6a4bdc07a8421062e2ab410282d7101e23fc4e58243138e38844a789c900ca0aec752436d81f6038c00f87050cd20e041388a131ece27fc4ab8325851659ca138c01f04064bda0e2c0df01f6038c2bf84e3091a0474ada889519a6449441281c525ce0c941b689cb084a1c244a782af037a1dbc2378fe104d618fc13847098afe59cc2688277132206cca23436d891a047406f857f2b6a2254892866907023d9c17889532ab659cc0f99632864b273497289fc838b007c28789d725ca281207dc0e30afe007c287848d023a0d841b5835501f6275c4e789cd2a1a037c669882525cd03ee1aa8361063e038c2bf811d003e143c32d941519a62a5c412884701f628ac509813b817a387a07dc0e3282a2a5c4238cd3104a225418f857f091a047406f81f9151a1fdc0d4819f09b6047432d831f03f2086c0ef90cb06d60d8407184e30c5e18a40f288b91c2e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xc403d801f0a1e13a43298add19a63d5c35d901924420c7c0d1898114aa55c44cf407d804e194c1048715003e143c2b980fb123e24846438cd319862dec9a0807d12ca296c0188493090604844c3804b0b2213bc08384a914621f3c3748a81096e07e471b81f50b5a1eac10d828f14161afc0ef81e513ea068c5f49181132d04862748031004e15cc329801f068e3a640d481111416458cb5080d9143e3fac5184107803e124c274802705ce164495f8635134a068c1e493ff01e241e203ec027123e334c9a0892116f62b742b986530f6a060c03e803125163fcc083897f133a4afc52f407d804e194c2b987b50306247c5e294ff19a64d044908b7b190e2b7400f895d12a625a42498121020e3d4401a8951129201c41518689153e164403e817d096a20820c1c5ad0cf2304a0bec071004e1c5400f850f15460f74376876c827b246445a851d1825041e48f8c8715ba2f144908b7b02423d4401386530f6a53fc2738919165615cc7378277053a254c4a88071020e07e410d81df0c522a7c60985ad12d1041e01387b509ce15cc00f810712ae599c3888205084203d47f5831d12aa0b4405e81568243120c01387b509ce15cc329801f063e0d1c198833d020e01ec018829d131e1aec7f9809b1526061402c8629215a086425a81f328e2284c7168998820f2524277895681f7009c36a865301f600e40188035129225944ae925509de0cc44ab40fb804e15cc2fb86530412007c07d82df067a2e1c68b8cd129c222444b287930de22a0403d81070d3e109c3c787890ab617bc3a587f31462047407286a514b5041e00f8965011e282cb3a9513130e065c6da40fb804e15cc36a8653003e03ec08387b524aa1c8418f834706621bc40908a2912ae284c4bc8591053a012c5898b491729048601387b5003e048427780f312ba3e9414e808f16262d2421093670263153c0c04121804e1ed4273801f129225dc03d829d1626108407a92f71f4a0c5c0f9808f12ea0b5c0c1869312f617bc70684071319041e07d80270ae61b54329820914b6287c083872b0f9e0d1c2778986820f007c4b28209004e1e4c3cf87ab15062a040838a310f9e047450596752a26261c0c281970b220d7c0789028823b007c385896500f61a7c213878f0f1217442f7874b011a03945208f6b080a18e467c82e7130d041e00f80270f3e2a0c385879309d2194c2778423130e0d1c74c8a0b0d3e3fac2ad878e81f7009c2b9865304121c5424b934109c219d45568a970fea203c42380fb12ca287c08387930f3e1eac5418a8107b2047450581f518fa545c5189631130d047600f870b091a1a7c213878f0ba2155c2f78c0516ca30b40728a30820f007c4b280270ae61b5432982092d221c845af831f0f9e1bc44c380f31f4a023c50581c505062a0c5898db481f7009c9a08a97108e2ab447f84e10ae61b54329801f0f6a4954251872124f60d1c07d894912a6255c0798feb12a903ee01387b526822ab447f880f19a623742708653003e14ec03d829d1fe64eac22890b90cf6038e37e805f100a242a030d19d003d009e00f850f020e1c1408e812100c211ac07180270a0229644c2820d09263a048318667167612fc1f78963000a000c26f84b500f60a7407d8bdb0d7606140cd89a32466409c736845b08e503ee0908501023a211c48284a3141211c453e868f0d5e43043cb89f314f603de1518a9e804f03dc235811d003e1c1401392230fc204f4276962712fe280c53085d901f6211c43089350262187c30e817d03520a0cb3a9565063e0cec3cc9297142e1b8c52f417d803e13b45308695010e07dc351877d12ba3a3c0de82c71f4227b452f82790b5a1e641338ec50eb903ee00f80272c4e488c5018087027a07dc2768a6108d625fc33080f7023a1c145ed80fb18fa137c264895d1c5231a431f80df0a5e28a2098ca0303ee1a8ca1189ed00e23a3c6f2877d03be0a0c10c40fb8aea2dec5ed900f18fa297c7d0895c804f11ac08e801f004e11c47c880fb12e2261c4bf898d0c9e139c2498e8120c60fbc2ec868f0f46252400184b500f60a7465186af030a068ca81896d03c63bc44b940fb804e3e4423880f70aea03ec52d8a6109ce1a3c3d189d50c9e04c43eb817d14bd04c62388a61084a03dc2358121023a08243278e4b055e06f423a8477074a0c7c1b08355142e28a405e86df03ca037c68840fb81ee15d40138471023a007c38284931d02418c3338b3b1ce60fbc00184df01f6365c3488737063e0d84366813110f62a0c4b28a31143e176403d81a901be07e405e81e52612336c26982d31e3a29040a389a48263047412c8131039a097606f8956826315d40d4829d0262373c3d18847146e28943278e3884b315d44f1894f139e27342ec87a30352037c05e8fb881f7007c24983ef096a137c83180031ce63a04013847101ee04743c987d701f609644f1894f0bb21a3c03d81a92aca3c7414b8991139206cc77842598aea04c44b589690d1e193c0bec6791cbe403a098c07b03520a7435d8e792ac903ee3eb8793003e124c1f784df20c6001425e84bf1d0215d408e887b1506259454085d90352403cab288db04ee0a3c3f789f522c6096412f8fe1143d009e07b846b003e1c14013887b14b6261c50584931d020fbc2ba896509be06a463e9675102a0c7c5728d970f26) (ReplayFast.packedGroup 6 0x3c7a090c031004e194c2748121131a28440abc3471d31048600f854f0aaa158c013879f0bb22c4cab2818502f500a600886a3004e194c00f850f12be1b54014875301aa25440f1812112ba17e474a8663247e25244b187c504ee15ec01a83470f3e3a2a090c02902420f6400f850f002203544a887db0d06257c01385772682334c46e81571efa3d2c4b184df02fa09e44a9869b29ba18e47eb808d09da10944b5941b08e905f600880290d061f6c09083d9003e055c7a584b50ed6009c287895f26822a5c423803901aa25443298f4f1c6e0c7c20b895682af009c00f850f12be4d0454b88470072004401480d512a2078c3298277056208640fb89528243007c2878011005203544a881e30fb61a0c013895f0daa194c38a86ed12aa3a7c19e894b077602fc174886d190e334c7a7934104ee48fc4ae40d58fb61a0c0138715003e143c15e8aa507ba3a3c376901a8053007c287895f0022009c38a86e912d200a44b187ab01aa254407b895d268200e423e84e11d9e225c18f833d1d6e2554083c0b7210503de15e868700e2007c241866309ee46848ac800517410356013801f0a1e00a44b187ab12be15cc00886a30ca619fc03e895d0efa124c24185f90cc612944a48d7d12d600d41a394bb0aaa153c3aa894b1b7e1d142eb900712b101f601386d50ca64d0423e8ec68053009c00f850f12be1b5400886531d2a1f9427d895d1d1e4d0423e8ec712a100460138653003e143c03e802912c625944af86d501aa25242bd834701ee2574249848309ea16245788011104212a431a86330002041ca99872b04ee0a14148891912a6254463d8e19153e25644b4812112d61d1474985ab0b663c9c4a54121803e1f4482d4107804e007c3c987a90f3a25a45fb896a81ef009c00f850f005203544a48347006a257c4b2934108fa138c8a49481155a2a5c3d481df03c623fc423896912a2128c0388a9f0546254a06ac01f0a1e00a44af896500fa258c01392f50a0636744ae895712d600e4271957a805301f401386530412007c28780310052299453b86d501aa261c97a85031b3a296c3e788bd091a15dc91e40d5804e007c2878a650daa00c432987150af60d1c06a88471242563439589f50f2603dc1ee85c11e021bb45528277054608540fb8a0a81ef007c2878a65004e0d1c2bd80d5124245f437886d50ca61cac3c9884715021b4454185e9083a18cc34f8af11416234452d40d5804e0d1c00f850f14ca00c46618a9726fe4f6c9a089a51b62296a014c03100f601f4013801f09d60a7408386d5005215ec1a38d352b1e54cc3c980d50242330c54b80f726fe4d044d48db114bd048601386d5068e0a742bd95330f3a1e4c03d84eb006234d432982090e2a007c29d8847120a248471b958d042a2aa48be86fd03e618a437889110d5a201c346805f1b7a18642a885890cea191a07bc5c1004e01ec1a380311a6a15ec38a801f0a1e330c54b8dcf26fe4d040c28619121e162425b899d1d3e2c6437640d5804e01f408386d500520d1c14e857b2a661e4cac7807b09d600c469a82090e2a007c287887514f6268c385806f07be173406a88471986373c9bf81850bde10a49b48e2b08ea1a7c3768f0105950356013807b09d60a741a38031020e34d44d1806f0af6563c53d8653175e56345548a0913e6077c07b402980fa041c14e84eb0062009c329801f00521e4c3d4879d01aa261443a8a7b0e164afc0908847120a38dc2518a2f141203cc1a98fa48243007c3858107006201ec0138a9717b64d0435d8a5922ca124c2c880f10bde158206ac29d006201ec00f80d50a062e0c6ce91dd0c32048451b831f01ca123439740d5853a13ac018807b004e194c1048715003e262c4c685e917ee19d44bf848d268211f45568a9715a223fc4238185094638dc65d897512f215446164029820e0a740138653003e00a4198833d02ae05f44bc89770e222c644b681f51946555c0c4897f0bd603d424980d483eb007c346868f10fe26320bec01f25ea140c6ce8a29146e1a3caab4157803e26145178a1d09de03cc7f58a5914121a4caab4029820e0a74275803100f6009c329801f286219647ab80fb0ac6146c436891f0d7656540c28029130a29649b3804b145e2e540fc8a1d17ae055c26983092bfd00a6018807b09d60a7407d86bb030a009c3298f57123e565449986590a2a158ca18801f02fa00a40e681210d1e42e448288fb09ba50843bd861908d23a4c3ee898a839b2d3400f417d853a13ac018807b004e194c00f8bd709a61a3caff80d9024236746c6897e8243007c53092f51319041e14e84eb0062009c329801f0a1e298c08389810a0636745158a6b066207e4347879d17ad041e00f850f0a7622a440b829d09d600c40138653068e041c3c987a90f3a29a45358bf714aa12342c190bd0046462c6978cd30336079401288252c69041e0138347053a13ac018807b003e143c32c858314aa03ec35d8929033636c44cf40fb901e205455f89071cdd01f6013801f0a1e01f44af8a6509d200c414e87b501f626042c083470cb103ee07d88dd004e1ed414e803100f6007c28784e90ca6041c65186bb09ae203c8198abf14aa38dc2778a2a820f0a7400f850f09d2009c3298185032e068c078899f257e0314534956b1c1e29544828a97244103ee01387b5053a)) (q (ReplayFast.packedGroup 6 0x8320bec07f004e0cc4329801f0a1e04843d5817d041b295452d857303062eda0bec0270f561b3c198800d0ca6007c24984f92346011c2b185550a9e1cac6df891f190e05f44c389a5006a175c71b82772a6905f64908b7b123e2f1400f8493001a468c2b180270f56194c287818329fe26bc4c0812b940a175c3b74121801a009c540898b14be26a427387b50b0200d40e493f30cb101fe008802706620034032801f0a1e296453184930906439c8d180470d0a1b544c285630aaa153c53b807f016e02ec29280151346077c833889f14f501fe06f8035004e0cc40068653003e043c5b68dbf03be078c3d4802993e6528453d401183f2009c198800d0ca6007c28792f111c6493c0ea8a5514b6297c71a897f006a037c2bd8b6b176e285c4908b191986581c4ce400d804e194c00f80110d4600a4006812100fe04ac52c87e509f63afc2818b8303a62b148ee8e8f0e2e28a49e88a5f063e0d7c4f683c103f209dc33f88b900b64cb2095c07f024200a4018807b0022009c32982090e2a007c287848d09ca04ac0be82070e22140c07983531f4a298c50490e10aee4d0423e8283152e34bc5688847067a4594a118a1d257e03144f986e92105081e246807b004e007c2878a2f14561f9427d8ebf0aee3a3c4cc8cc713d105f6272848d006201ec0138653066207e4072802b18d21fd44238b3f093904ae01484e5091a01fc09080310022009c329801f0a1e13b406a812b14c629f451786d506621bd4098c577247504ae3f28b830c31035600f80f116921c441a984211f4a4d9c047813080ff0484014803100f6009c329801f0a1e13a403f81e3051e0354246857d244234048c58aad152e0c7c198880f108e027c497819703e651c4515899900fa4afc51a40d5805201fc14784e90242003401880110d46009c00f850f14aa15cc06a85db032e2c4c66787ab102a297c57292bf27fe1c5a06ac027003e143c0068a550ae61b54014807f051e078c2fb81210062004432984ed169203c44628e8b21ca0c7c1988a17205228a42a78feb025501fe01484e90242003400880270ca61c5400f850f00fe29544f686d50ae603543748a5f0f5605f42768a61201e236c48d872b1a2e0c7c50b80cb210505f600f850f001a01fc52a801113da035452f85ad004e1eac38a86e90d0e15cc01480312cf62c4c46d82831236280c68b9181142d01fe01484e90062004435180270ca6007c29d848d0afa488444a8cd3155a2374407817d032e4fec03f90d71fea1a5c47a88f3115a20141e4805e82fb009c329802909d24884669891f0afa04840188011003e143c27680f102fa27bc4fd879f038a49ec68b89e513d23fac4f3417d82422d24008801f09da009c329802909d2488454b884719a6247c46e88970afa00c4287853b00e21a1c06a817d115629a4535890b1dca3ff48f481a30b562864716899e82fb009c38a801f0a1e1ba42be817d15121e7c0e28d17141e4604511417d88fa009c2be87ab1d6e403c7678d17016e0c7c8418a24824300340148011004e007c287812109d205f44c0897f0ae64d0466988dd040e25cc06a898b0b5a0834b3d84ec840f009c00f850f13024d0454b884708fa1234274803100f6194c0f1828f125e2aa45688e3703e60c7c0cb825482fb00a4013858102fa0a3c12c417d82fa003401480310022009c00f850f13de27b45af88370f3e13b44fd417d804e0d1c2c0802909d200340088653003e143c06a817d14aa29a491086cf0f563b320bec0270e2a007c287801101aa1ba43438029068e59d40d484e9001a00c43299249141e297c8c0847d144602f4a654121801a00a40088027003e143c0908207068e099c52c8a6309aa27cc9a080d519a6209448f937f09da05f2133c027068e003401480310022007c28787e509f63afc747899313de27b49ed8a9b2681081e4b992531309055e27d8aa682430034014803100f600440138653003e143c1478121130226144bf848d08fa139403e898b1da606145684121801a00a40138653003e143cac6884719862a5c0908a55091a160c8634121804e0d1c00680290062004400f93db2682267475f8a58801b00a40188011004e194c00f850f0926120c2fc8e950cc613dc07b84a51afa158c2aa800d247e04844f9898514c629f453d81e3051e0d1c36a87951d15048601880270ca6007c287812103c60a3c12c8981131a262c36a879f0b5a4394745826712ee0cc47f58978824313a401880270ca6007c28789ef12e627e41a3914a801b004407b801f1d2a143c2fc8029004e194c158800d13e625cc4f284e902ad003613b801f0926004427b86631afa158c74a850f0bf200a40068a6304b22602006c1e300220ac40478277003e124c27b86631afa158c0068483094a3a5428785f9005200c40138653041204847438207098e16ac13390e102fa2c2c497426783c600c4013865309d209644ba820d03ee3bcc46e425989d2009c1a381a926965632106c98d1ffa262a103c011090613dc00f84930cc60034014850f0bf23a542528d7d04ee0ac404781211d0e009c36a81e30a9e15542b180310ca6082433b86b5156a07cc103892f108e21044248b7b17b622d45ff851d02fa333cb3d81851b4d05f60138653130a29f453d83470da10486018807b0412009c09090e1130a268c1a3819b00b6) (ReplayFast.packedGroup 6 0x12746698a97123e211c865813d0aee3b3c5db87930052009c38a801f0a1e493c92386e9144627e450784c1230104f600f810709c6048400880270a1e14ec45589811216160c6ec95210df904ae00f8107001a138c0908039091a009c329850f027a493c095898114d2160cada87a9241d04ae3298577025504f600f810709c6048401c80270ca6143c4c28a6309aa04ae23e94748243041c01c807f001a009c00f850f039e38d4090833d03ca04ac5318a7708fa5202095c12103ca009c19e86d7001a007c9b281070072123403f8653041215f427084a12476334c54b86f1123e211c3958d0b15d6086c3da879f0d4a07cc54180f320e5048600f800d0a1e073c71a804326ca041c03f8011004e286450f8a1d14261b549a0847d09c60d4c6698f5b257a265a083c00d004e007c0838347067a04844bf9365142d04860138107067a0d1c18f807f0022003400f84930906439c97891a3248a261c4bc8977130a15542a986391fd60484273831b28e225d41f680850d2607dc1428e0c820f01fc00680270ca6007c287810714ca295424990e725e2468c4c08a630ac615542a780350242139c32c8dbf04ee13c2083c07f001a041c09e812b028e296a095c0270daa01fc008800d0ca6007c249848325e2468c9228a2f130a153c3198035025606140de85fb0f262ecc43a412b803e003424192450c66124c8d185530a9e158c00892f1145e01fc0138d7927e239a4049812b08421e4c3c78874828f0034083813d004e1b54329801f12fe296401a857b249e13f40ea8a5f0f52563c09582851c5e280c0018cdf227a17ec0c3899c827b007c28790e7039e38d452c4107804e1b5403f8011001a194c00f810721ce4d945148a5b0e220d4ca6191611405041e01385730daa194c090872b12422dec48f8c8700fe0034083898729863d440be8254824301fc008800d004e007c3c987b50f3e296c5188a830926120c8d192450a9e18cc5d94107806a041c01385730daa01fc00680650ca61caca5d891f124204846438cc30bae06f409593f114b626742d38f5120ce0f7c09e89ed001e19dca4f412b804e194c395891f190e01fc006827705764aa47a789f4820f009c2b986d500fe00440068653003e1eac106872b0926120c87391a31242060c92289870aaa153c2a98cc3146218e401a92df0bae51c44d284210692401c6b5407f801a01940138653003e143c471868524a213fc7d0807f14b229544bf8a5f0ae61b5401a83470f561caca5d891f124226746438cc30392175c6258cdf000a280c72381f7284627b203fc0270e2a007c287800d1f421ba492888e300fe0c7c1a3833d130226144bb898b0daa15dc9a0847d00fa16b46698973020e22c203fc01f001a3e8492888e3004e194c287807f14c629a44c0857d0d9e1eac7668fcc80ff003427f82c7003e238c01386530daa15dc9a0847d19a6247c39587931d1e2a9c33b953703c627cc3d5807e802300340138653003e143c1988011007204ac0a388e324a213fc7d08a6314f626149a0807d01be334c4f990cf1701051e0958011007212340fc802706620034329801f0a1e051c10d8847152e4d045318a6503aa138c71a84a104b3160c4c04147828e04ac0088039091a07e40138331001a019400f850f03be078c31681e50c5e096415d826314ee299427e81d517de4d040588987112a01d49c64263801a0aec0138715003e143c374812b002200e4246833100ca194c2719169152e211c131826714c6286450281d507aa3864717800305fd099e0088039004e0cc4329800d09c612348b48a97108e098c669891f025615dc8cb8bb72a421e4c53d8a23141e2a240ea83d524850966013801f0a1e27d44f789f90f5245220a3c12b002200e424681f9004e0cc400680650ca6007c287924f14c629dc2bb847d2902138c69781df03c609dc54f89f28257004401c848d03f2009c198800d0ca615f42708d2f094209dc6698a97123e211c10d81e30c5a079439587930f6a1eac03f8a1f15022a944fa407f89fe3e8474789f8802307e40138331001a194c38a801f0a1e01fc008868524a23e8452a897f0dd2297c36a8573006a037c3d594bb16d61cac5c0899d142e248464380d107ae330c10d85d703be051c17f401180fe009c198800d0ca6007c287801121ce4d9452a8a5b041a285c36a8573274e1ed452f81e5257e04f44ce8627017e2ec2008c07f03f2009c198800d012a007c2878011025629943be8a5b130e15cc24984832346037c922854f0aa618cc12c8a0b010e099c0de936927e22a0c13b885c84cf00d401385d703265a2c40f4259804e007c2878a650ae6003466f8d79010a175c0c981c91052106c4d28ae50992547a095c07f004e0cc400680650ca6007c28784e70f6a09644c08a550b0200d424991a30cb215542a78277050a36fc095934484b3009c03f87b509ce07e4198800d0ca61b542b994c3274e247c4908c8716f63d440be8255006a50eca99821b030a09dc9f885a684ab25fc4b6897309f2011c699417d89ce009ca8f9399037a25fc6bc8974802301fc00880270662194c00f850f02fa04d42e782551502262c53484e7006a067ca1d4255801a01940138653003e143c36787ab0b620834249848309f2468c26385630cee1cac6098a65130e00d4a5d420d804e1eac329801f0a1e))) (q (q (ReplayFast.packedGroup 6 0x289451190c313cd08365f0801f0a1e2c6404089ef13d225444c9871104e2036c2684081804e1c5400f850f2006020400189b883eb287453d808113e5063601380290f6a1e743d4807f0e3e04f40958aad11fe203c06381d5067e138c18f92e103ea28745178f67031907d618f8be1031a255c0e4807b052e2c648238998831b007c38882712c9206320eac01f130a25e44c6898b10fe430c34f81cd92e638844ba40c7804e1ea43da8333064e26144c5897717c22c644a4896d00f600cc0408973052e016cb074081856a2a9203fc02700521ed43c9831f003e01fc19981211bee47744bf407f804e00a43d4879d0f6a0c7c00f81cd00fe37dc3538a2e80ff007c7b3817d004e192c4ae8a2912fe29645308a5f09d61c44138887f0846430c5da868d13da09dc33d935680530c7c014807f018e07347b38080839b05f4013801f03921a9c4bf833f142d07260138979067e284a040c17d003e02046fb86a7252228bc4ab897913fe00bc949408182fa007c4ae8a2912fe12143888271040602340c78c0d0102280c1c0841f0c663daa0bec01f0d56018451440c780fe00a418f8027003e0ccc193817d1ece031c0908df712fe074c72e417d942e01844bb412194b201844c240c783da009c00f850f09ce031c4bf89811292120c335804d25124a446818d6512ea09dc068869312da1abc5e38ff2818f139c013801f0a1e012482b806100fa031c4f6895d14aa02142ed8197133a41142b98a9d1c8101fe014831f001a009c00f850f13ae2754249848300fe273c199832712e22734873804b0b2255c497a80cb129e4194254899113b601ec27581851aca3fcc0f788dd281e272203fc01f001a00a44ea848309260c7c013871109de25c419f89cd00fe276c090806509f2468c02392450aaa18e47d2831b28e2024c734845d015d04862738027003e143c00689d70af61c444a7807b035200bca3289cb040a107c7f59471181a03642ed9667011a274446b8f6b16821a7c0ac840913c501fe00684ef12e2007c38892f115e22c644a786390c6626440cd802f28e23034040808d26f2272a014c00d004e007c28784e3005204840a3807f13ae25c44ed93bf0daa11f4a938333067e334c55689cf139a209447f8b19132202ec45885b313c2493c4a7817d09a2272c06c8fea80ff04840a3802909c61234013864b063e007c287813d112a334c556891f11fe0e6439086f1039226145f0894900f600cc0e6807f12f107365f0894900f609c410181f5011a5084358898d04ee0a2c7a38974839300a40908147027a334c48f80270c96007c2878aad11fe0e6439086f1112a0c7c199833f039a28bc50e82711ece258c0be81c8839b1bc45f0817d031a07240e08271142627fc1008381084a18cc154846f1fc209b20e4c07b09c61234006801f0a76508476086fd03fa20f4488418d92ae254c138820305520e0420f808d25f105f627180270c961a4c97086a90d6219e413b828b12d225540bdcaa512a1051e013801f0a1e15dc12c41218052138c013864b003e143c09086ab025604f42bb8a2b14c60c9c0e98e5d143104f6271848d004e192c00f850f217a549c4af8be114c504ae18f807d010a007c82b86ab0092138c2468027112a2ab4a1088ff025628bc4f983271c4228745048f67011a3a5a095c027003e2e0c6ce81d3172a28dc1938a2482430034013801f0a1e275c4ed86d50aee549c2818d9d19a61e34969402989c61234013864b063e003400f850f0afa00a400881070e221aac07989d71f4a549c4e58895155a1a4c47f93fb0d521ac47108b49084219e413b89c913c20f742374107804e15f4006801f0a1e041c66992212a4e257c51589d71ece0c9c50c4107804e15f42fb831f003e237448f81070bb639043038185031a04840248b77001e031494791648243003400f894f257a2642083c48d063e0034013801f0a1e2d2403e89d7139e0c9c4e6906526ca00b436a9527129e1c8444a807b00ff0c1c18287f680fb007c5a480f12052153c024956d001e03149478c2502f60aa40474029804e15f4271848d0c960c7c0068715003e143c19995b5067e334c55688dd123e23fcb3383990e421bc438482711456284c9cc81ed133201bc0d980d1253a37a43744011804e15f4246831f001a007c287898112e21b54a938897112a334c46e891f0e421bc4008827112f20c1c182832712ee3d9c4a4807b00661fda008c01f0a1e2604013857d0bb6501c72085ff12da118c4a4400d804e1c5400f850f0412194c008807f020e125c24680390cea0484006857d09c2128444a8cd3155a2a5c3fa891f11fe211c01487b50946345c1cc872b0e420c7c1a386f112f225dc4ba82051fd651c406c855f16ca4fea014c107001a13840138653091a00e42be84a119a6247c09084970e2a17dc2d4807f0022007c2878a651462261c388834707b63b3c07a87ab11222a042f793690c7a1582006c121020e01fc008800d004e194c00f850f005229dc5328a31130e493c0ea86d50aee4d0438883471502334c03e891f13ea1cac36882bb0f262a0c2f4887f039a108c209863f0aaa0c74a008474805304840838011001a009c329801f0a1e138c0148347130225e44c2934103ea493c556898b11fe1ea47304029820e00342718039091a009c329812b03be078c31681e50c5e) (ReplayFast.packedGroup 6 0x9c006801f0a1e00f432589d70daa00a404089db021a04544b8857b018e2754090882917fe2edca90872b13c2278c3c98bf68243007c287800d007a275c086811512e2031c4ea802f0102276c014802727b64dfc6d88990822b007c287803d001a02044ed84eb004e192c4eb86d50052140c97a8d9d13aa1e3424680330261043600f850f007a003404089db004e192c4eb8029021a25c497a835f23ba27543c99430821b007c287803d001a02044ed8b19132213ac03d80270c96275c014802f0af64f6c69a882904ee0a5c5ff89c9176e2a944f0408189d6009c006801f0a1e00f432589d700521ed42b993a71242060c5bd89e11fe6264495f897100ff00bc751403d803e00f47b38029004e143c325807f12be1b54040895d1bee19ac026929112c6340c4a982771a310206013801f007a3d9c287807f12be04344a4857b01022544325835d005250c4970879d0f52254c4b594e312d1043600f803d1ece143c03f895f004e192c01480611cba25740e994310f6a258a03fc0270c9600f41ae81ed00fe043436a8115024208041549291044e01244bf412189d600f40408029004e007c090897312ea25fc14b86931bee52e44c24121807a0d740f68029004e007c02480611cba309450181d304ee1a4ca5b8120822b009c08686d500fe13ac325803d01020d740f6801f1ece00a424680330aee32d4a18923b155a1ed43ce86f111fe04540e686ab025601f208ac20105520e04113863300923f5c4c2898d011a2512086c07f007a0d740f6801f0a1e260402486ab00c201f46128a55055204aa03fc0270c9600f400f850f005e01fc0868a551bee4a4453194671409043601784eb00f600f40408029004e007c751810d1bee2c644f6899d052e34d2086ca590cd601342018d0280ff00bc07f84eb004e192c01e8029091a051c65a8cd3155a209448f88ff00fe1b54751937f27b62edc88f95210de204344d18a7b00de03442e69026821b13ac013864b007a020458c8993135619ec14b9381128901fe01780ff028e13ac2468cb5155a23fc407807b007a0204013801f0a1e27bc33d8297208e2e644cf8b1914c500f60148027003e143c29d807f01fe04342758115091a195c0a390c519a6209448f80c711562864467890b0dae447c88695210de2298c53586fd01be00f400f853b0bce4f7c4a240c7804e195c275848d218a334c48f882501fe051c0178715003e143c37680290daa50c40638ea327b62edca908793144a288c50e89971d3e17a425b8f8e822b01fc086802f09d602540148027003e143c3258137142e295436b857b1d4629640a0882917fe2edca90872714be298437885c10bd2052c0e0894516ae10a434f85550229052e00f850f026e009c03f8a550af600a450b86d7021a05044148bff2a4229844128add09d60254494808d04ee0a2c8e48a028283009c00f850f14aa15ec017937f0baa037c5148711027b0d441384137804e192c086807f0052007c2878493090637dc335804d0d4e12b472885630a9e04dc5318a2b0f6a06a46df9574826f007c2498483009a19ac256854f0ac639442ae86a71bee009c325807f021a00bc27580290d461b547518a1d145e037c97388251b7e2b747c487a910ea18fc1008a7b26d228241458928821b01fc0138715003e143c3768029026e192c09e895d12be255424984831bee19ac02686a725121b542bd80bd12c612b47288957096a12dc88687b50a9e36fc06f818324da04344b4894b03260f7c803876c827b009c09b864b00fe1c5400f850f0dda00a40328be11e22011452c8a5509ce1ed42c093a71242060c5bd8a5f2cce4e640de899d17be0f7c2e6814b096e04bc3b6413789c6009c32b848d00fe03fc0a380370942334c48f8029003e143c09b8a1912be1b5c5f0910d14c504de27180270cae123403f80ff028e00dc2508cd3123e00a436a9255018e25545f08a1c818f03fc0a38029004e138c32b848d006e1284669891f0daa548491d8bb724aa11f4412889710f22cac44a801f0a76110405e85d52a620f1408980df01b61bf4488890b1226245442688c3117e219c469887d0e8e16dc2f38141026e32841708237082a0e0c16a407f804e1c5400f850f0dda00a4325807f130225dc063894917c23c444c2897f0f6a50c2063c01f0a1e2604013864b005213ac063848512fe5a44868847d0f52225ca98898b25c625ca063c4eb003e143c4c080270c9600a424984831bee19ac0269289130a12b472884b5096e1ed42b993a70a9e24840c18b7b13163fcc4b683df0eda4084803407f804e192c00f86ab20ae01841b4807d010a01fc0468e97018e13ac095817d13da280c33d82970d2607ec2058b7282570214013801f0a1e1234019812b0aee28ac50286932d1904ae019848d004e192c014801f0a1e42f444a8cd3155a247c47f8ccd004e007c3c987b523ba28bc0418a08818f009c325801f0a1e25744af895512a211f42bb86d5276501fe1b48049003e4a3c0e7800f16ed00a618f800d004e007c28780290f261ed43ce87a90e3e01fc4eb89db13c627848ee924f0e162fdc4b8894f13aa00dc199833f2b0a273c4e68cd310fe108c58c88250c7e0c6c4c880d909a101fe01380290e3e1ea43ce87b5063e01fc09e8cd3155a04ac412880f11fe031c0ea8037067e06340fa820d0392)) (q (ReplayFast.packedGroup 6 0x29ac34c800d0a1e13a452381ad0022007c013803d0066123465a8cd311ba40445358aad101e44d45028d610f8201ec04f829313de10ec13b80290aae1914320826d1b561e4201ec50f0cca15fc2be898114ce0dbc02480f1186e032c7004029801a143c52381ad003e123401984e9196a334c55688dd101e404489a8a6b140a1c2ca964027801a143c52381ad003e00cc27485630aa2154c2468cb519a62ab446e880f202244d45358a050d3254b200fc50f003d00462878011003f585c52a4011801a13a42878a47035a199401980110ac615fc2be898114ce0dbc0248e010a92426c065827714d6048c20085dd01b231ca008c00d0a7613a445588f30a1e291c3518033035a123465a889519a62ab49fd88dd101e404489a8696801b007c2878027001a00a40088a6513ae4bec33282c3209e585c4af8a6b14aa1394328803d14c6488406e857d19a623747fa403d803e143c00880270052299400689d72c2e2954328848d0cca428c4f792fb12be00cc03d82c31d7e4654083899f028e331a008c029001a009c00f803d00c227744ea8651091a15dc03e894f00f613940199527155a203c00889db0fca13ec75f8e8f13222724663805b0eee041a008c01f001a00f403089d500fa253c272802913ba009c0408971018e13b406a89e30f3e0042063c00d00c202044b88027007a27542bb807d129e1394a938cd311ba176c720951f0f56264495f89e08103009c00f800d007a01844ea857700fa253c272952719a62374019802913ba06a41ed8ff509da278a03ec027003e003401e806113aa15dc246847d0daa00a44ee88e324a23e844ed8971277e2784a8684e10f5616b444b8cd31d9e22dc46e81050d7d018601e8027003e018497d86650586353404080f70aee01f44ab89630daa11f49e891951d7e39940c28949129625a40638333021b16cc741407d804e03dc2bb848d01020184827801f0cca428c6a682c300f600cc086807d13f629f43288ebf020e331c4d5410d8066009c5178651040e041a03ec07b00c20b0c01386f500fa0ccc06f810d020e103c2f28cf8821b009c37a807d01ee1394246808100c20b0c6788cd3287d01f607b803309ca01ec0138577091a020403082c30cca01f4072810d1aba07cc3fb88952a4d043601984e5091a009c1b4835d28ba25da03ec2c3020e26141b4807c820f007c0e093d081ef0204030904f1a9a0b0c00f866525f600f4013895d1452298452c807b27a246540e0897f01b6103c2f2833319f10206030904f0cca428c6a692fb007a009c08692a107021e4c178808112ba27b45148a6110c6280a040c061021a4a843c98665070200f497d80f7209e02046a68027022a255c4a4895312d6194436a807d020e1a542ec8c9a822b018497d810d25421e4c01e80f7209e02046a680118066009c3289691020e0042086c03d00c24bec07b904f0102009c18f836912fe25244c680330f3e5a4207bc4e109d22572040c0270ae601846a692fb007a02044ae8a2914c206a4a37408181021e4c01e806125f6031c6a68665004e3b3c18f8333070228dc0e289fe810300f403092fb018e009c2b985f71a9a4a8418f8081104a20a46698bff2a4e009c3bf88c51a39031e07f8485006e2572040c06125f635841788f330d1a4a841ae831f1a9a00f40408a291aae28da040c0270ae6037c973811103522552030c03d0052009c00f8a5b0aee01843c9808114ee1e7c2708a832a4e1c2c669882511ba031c4c3803727fa17bc7e7813d0d3e28c45d38a0a818f009c01e802914b615dc0408a7709c2549c66988dd00c21eac540836900fa4afca8f89a4810301843c98029003e02044c3836923b90206013801f007a00a452d857717c22594272952719a6209401980610f26020430c8553027a28c419980df27b64b9c6c74081804e00f40148a5b0aee1394a938cd3104a00cc24680db0baa5a3c6c74061805200f452d847d004e15dc24686d50ca2018453b8be112ca01ec27280332a4e465c669831f104a247c39086f10102261c199833f1462287c09e8b19041a331c4d240818052009c00f86ab1b3a22f2030c029003e00f452d847d004e15dc36a865109c2549c8cb8cd311ba247c39086f100c2261c355810680c300a401383332cce04f4518403d8052009c00f8497090600f40408df70cd61a9c944961700c229dc26f877d1462261c2b981a900f60cccaba802f28de52ec41288291506269456e8ae5013e599c35f8277036610a42d68ae1150100f62418029001a009c00f803d13ba129474a89e30f3e276a01ec793007a120c24b8029004e007c6fb866b0d4e4a24b0b806114ee137c3be8a31130e15cc0d4879f0f5601ec1999575005e2a0c5408825023a2b74b118a0b013e09f44fa4081807a120c00f849300520034013850f13ba253c2fc866309ee03dc2528e9512e235f44e489e313b600bc2bd85530bb206a4274946f2aca273c13e89cb0d36382201ec029001a007c788868513b900a60068027003e143c014803d13ae192c040894f018e276c3da943113aa04348738970821b007c287803d001a02044a789d7004e192c01480c713b61ed4a1889d509f2120c35188a512422dec48f8bc509ce01942bd9667037a502c9f840c7803e143c01e800d0102253c013864b13ae00a492792f113c227543d494308103) (q (ReplayFast.packedGroup 6 0x57e45498ce3294e00648bf8b01063e1bc40a38645045a07b40f589e6828f121c8538647040625e20a0c00d00f6125452b8a4500fa296c24885d32a721ee4063864b15ee280c5308c2d145104f600680110a1e007c24386490cd6295c5228a5914ba296c4bf8c110f72033402488dd104e2f1467189ec820f004400f8815120e041c0908141027a19ac52e4107805e041a0a0c00d15ba221c40a89070022143c00f848700f6025409084e9027a29c45278a7f14ba26242489539035a0a7c3dd804d172e41ac25880cd141a191431e8d65104e077c0f689f7144219ec47283af2be2269c22b808d035e478209ec00d0022143c274881515ca202c0308a49149a29144be84910ba6159c3da804d019a3c1c720964b026f06146078a2680c32b94008850f090e30440308983026301c4095c1eb236104860068487149629dc52c8a79130a192c3db804d019a338c41389f2820f003440787ef0a1e041c08e8a4b14da29e40d39104823b143c2b4858114e1041e00680ff101e1fbc40a807b020e539408a8a71149e57e453f4115801a13a45728115149241f4526411589d22b944838c110f7229bc94695da820f00345258a6d14f2069c1a28f0e80c32b944838c110f7229bc67289f0802300342888a47002200bc0d3806114aa124cb0b8df7009a19ac7398a6514c6041c6238a67261a1eec2b1864b068a203c40a891b120e48b2030c00d148e00440d3802f0a22139424680611016203c40a8aad120e56d42b1857f0b06298c53387050cd2045408e8a650c9a45a485b862714d63e2c35685e9237a1f24502868d09ae1e3c51583ed0876037c639411d8cd214443ef8d611a8e281451580df224904560068011091a1394030880f155a56d42c18a670afe298c523829f0526299436589ee80c300342728a470022069c0179507261a44d41498a65140a27bc332801f0d0e13ec8ac4011801a291c28889810092041c8ce8a5509ca00440138aad101e541c0d680610b1a298a008c5111302467452a8049020e158c0088061801a291c0308510820f0034523829f050e0a4c5328a052b1227ba008c00d091a00cc2728981148e1444a83880f102a2ab4483801114ca19348b4862715261e4c3db88f714cd0046006848d006613944c080490a2214ec45588c9148e01ec00f801109f647f42c38ab9133e19444f78ad100b60ed43139132820b15a4afc40c789d63e8c34785df21ed02663ea86ee80c306140ca81a101e235c44cf402980664ae200fc00d003e14440148a4b14da11e42488a79018e026452c84e50066126c0d381a100c226144d18a2f00923ef437b945d03da287204cc00d0052007c2888a6d08f229e4063809914fa292c27b804d194a39dc55c898514f627cc070802f034e0d14149939e818f15bcaf28985194a296204cc00d003e00a453685df149611e453c87a1092214445798a2f00c2126c52c8ca5130a03841a2940280c3003452581a7032a06844c289a3019a012481c4029801a007c288807b0cca13a40308a490922174c04c8495148a1594013889519a6200434680c7149e03dc52986951402358410082ad230e54b40148d5c818f003446e85d30922592c51382030c8e1bc4386841923a2294c0708ff512fa06140668049181d026600685d3092213a4243807b0cca13dc0268ca501ba19c4257897d29ca293c2b1864501c200bc04c8a531cee29443d59041162a236c13b87ef238a357204cc79f2029018600f85110cca0184063809909ee013465284af157219140838a75150e26340178104820f13dc3328511009a12bc31e86410c8a121c338852b0ac62ae465281ad09d239dc0838a7113e2260c53987b905260edc1a28810820f06b403d810713ee2a144c482930f6600bc58a4107835a01ec33287b91822237446c8ae515ba31ec4458105005e25cc4c58293076e19fc3678d2b1ac6115c3ab83ed00b20c7c3a184c71aba1af43c441059822236c3f7807b226209dc1498d5d12e60c7c0a84099803e01840638665092a020404c8a5714ba298424885d3222628a4386952e813306b4274807b0066009c6698aad11ba203c04f809904ee0a4c08286991abe1e4c3e092b90d7e29cc28685b11012017a082ca7518222a1a063c1ad09d2144424380dd092a031c07b8a610066009c556880f249a284453a92b90f26358207bc6650dfe3b7c34c90e90f8e03561108d5e818f144424380dd0cca031c2b2856914c2591c4bf40c78a22121c06e866514ae29d42bf8edf06de260a030c1ad003e13a4288848700f6176403080d501ba031c07b8a57140e3c2c01982870d2a2ca207bc5d90f4e12442b2854114061a5449f40c78bb206b4274807b018d037627b8b3b0ce10356030801f0bb206b42748511090e01ec33280d509ee01346528671095e158c244901111ba235c4538695140e25d450686f301c2106206ac5d9035a13a403d8081018f404446e88d719a6009c52b8a0309223d12040c0810a2101863b8801f0a22199434d8d6104020ab46ae831f007a1254a9686f10e5a0184040c07d2bca1594538407d94ae159c52e40618f4e06b4274901111ba236c669891b004e347452e403d801a121c27b916f0ce21a0c2cd87e880531cb438940278066579a00fc50f14c6004600680110a1e291c0d6801f004e00f401984e9091a32d466988dd2022) (ReplayFast.packedGroup 6 0x2c7bb4169967a123401984e500f6261c4c1864d018e51244c68185032a1f240a3c5ed0c29050601984e500f6069c2478e3b14dd00ae0088b3d0a1e006c24684e500f629cc540848f018e262cafa8a8880370034008850f090e01ec00d85bb188a295c5228491005625fc01781a700aa29743348b3d236a285c19b814114b60a7c063930d14c22b743e486ff110e1cdc89c86e114bd050600680110a1e006c6228a45005625fc2dd848700aa29748da8a17066e2cf4334802f092a01ec27d87df0d96534cad780f70c2227b452f8a610bea1e6c0da8b4513390156006850f148a069c52b80e1005e121c03d856f068a3c3c4128add261a296c7c389ed05264e7c04b93d714bd00ae00680110a1e006c6228a4514ae16ec243807b019a0124837882713da0a4c0158a5d00aa296c33284fb020a46c42628adb1406041c18f835706c628a437580eb03f62b7c42e8a60820f01242cc80cd0a1e40fc091822d040603f2082c00b03da370c3754055801a143c52282930b76121c83786cd14ae01ec275864b0f6e19ec6719153120a0c7c5ed8f851dd60614822899c80570034008801b0b32143c6228a570922291403d866906de58fc93187df14c2031c52d401b801a00442438095003e00ac334810500aa006c522897d009a23a459d80cd16f20dbc6ac86450c82041c61788271aca1cfc50a8d5d1d5229443f589eb059a077c3c986cd0cf20ef409e401b80aa0414008850f005611e4334807b0036125452b8491018e54e45308a03023b1a7c37f902c8037004428784790f760a7c0d68669090e01ec02688e91676356424486450c7a006c18f835906de25e44c189770ba6031ca9c8b37131a25d421d811d2b0e25ca08ec31f0f760a7c0d6801109d201ec33d83af03ce047422b896d110e3ef442a82231f6e08cc136401b801a0134008848711d219043228b3b1ab211e43dd829f0cd2007c04a8ee10e7a357411686cd0a6e1b840ef81eb0fd60b3400d89e712ee288c33d83b70279006e02680110a1e121c47486450cd208b40f581df0c822cec39e86e10d9a11e43dd829f035a13a403d801b076204744f889f90cf24c8208ec67b11c9006e00680110a1e007c334804d090e23a43228d5d012a08b40f582cd0c823b8459d873d0dc21fac29b81410036262c08e89a882830034008850f003e19a4026848711d219146ae8095045a07ac16686411dc22cec39e86e10fd614dc4b98993023b47ac61b811d035d006e00683b30cf20044287801f0cd2013424388e90c8a357404a822d03d60b343208ee116761cf437087eb03be14dc36684b1097212d431e8d5908f21eec14f813d12da006c2f981db0292053c0998de308621e4200dc50f13060ecc33c863d0c8219143dd829f035a10ec0a08275028e2b74667801b02960c6c16c897906420c2c22b897b110604bc1d18c7b0e861d5a0a5c15f02d205220a3c43b076619e431e86410c8a221c49991390eae0c843a189790f2205cc6e84141876619e41198241048e04bc42a814d110e0e1489c9093064225e209ec63d0c82191428791eb186e047421d815f02c21e4413a8743046621643ab411d8c7a1904322811c80ab003408280110a1e00ac23c84e90cd2007c243807b012a296c4c3804d11d22cec02a80cd23d60dbc6ac86450c8218f425c8c37185e209c00a8ee11aba287c54089f503be1fac13b82cd0cfe23944d281af023b17cc04693d901f90416008850f005611e42748669003e121c01781a9023a050440788150fde2b940828a6f14b60b94820804d11d20c7c3c986411dc10416008850f003e00ac23c81a9005e04740a08add110e2054572890709d201ec14f81050f76576c4548a5709ae232c0268b3b22ce356450d83372979047600680110a1e00ac23c81a9005e19a400f848700f629245268a450ad201344748641020e43f458a831f1f61041e0068277052e3d74030c1eb13d500ae00680110a1e007c03d810700c200bc09e81a9023a333c13b8141149229345228a4f09220384279866b022a00ac18f81f31ab90506667827709d2493498682931416296c40d89f4827b00340178a4b14ee04860d3930c80c30034008850f003e01845258a6d14ee296453c89850242192c02680cd16f223fc6b2891b03da529c50e4061801a04f408380110a1e007c243807b012a13a40308a71149e29fc52e89890922174c0d6829f255e1eec986804d019a2de485380c72a72016400c801b104e12d46b286450c8218f45438a0d13ee077c0f6867b208a28844d38141207206bc5198149061604bc5214141801a143c52789f7075e17cc046814108ae2fb444383ed10aa09d41198fb682830034527831f06424f6451940618022143c274848702820134030890511f62dec09b87b9182222bc537898311260a7c32580cd16f2167423f8827096a359429c89f103be1b3493b4137801a004428784e9149229344be84910ba6159c3da80cd2c96181c720813680c300340268011090e0184526897d0c961ed40668827256a27aa030c04d0022143c24387b900c229bc4c1864b019a338c41389f080c3018444587b9035a013400884870922174c88981471462261c1018357019a3574116882704ee07b44fa8a1f06723eaa0a3c01100f6174c24884e918222374453868d11b6246c46b91130ace1ee4026829f0c96))))) (q (q (q (ReplayFast.packedGroup 6 0x258a08ec5110012259c53c91d72b7e01e619b8a20805700dc2468cb5112a03842888479035656fc20c92b9063e1bc47d8401b806e123465a889519a603843328497092a1fd461a85110012006c00f89670fbe03dc6b0896b05e2177c0089120803f011416283ac803713ec28885bb006e123465a889519a603843328497092a1fd461a891f104a19441c48345238e440c0c2801b0022021c00f87cd0fb22a2200fc4fb1ac2185c2f68a1080373c4c68e85d10f26512a008c6f10a8a2d9440040098022143c03d801b09ca00cc0048079003e3e1c08e8137034e05740138aad101e027c14989f1005627da0aec56d0b0629c209bc11d0022143c03c801f0b763e1c27d86650012006c243813702ba166483781052362041c26283630dd61f6456f81698bea18420aec03309ca260c4b98989052615ac0ae8dd4826f00442878079003e00240ba89830022002403c801f02ea262408e8f8709f6006c01984e502d215ac1c48027131a2ab43e685ed101e04dca2541758b76121c024859920de46a481f8ac506c61baa0b4c11d002201e400f8f870036139406c8543004e2ab4407813702d203340248b4682d30044287801b09ca151c246807b0a86009c44a88010d1a2ab44078cd3123e047403c801f1f0e19940048497092a00cc24389731382262414982030ca2026c32380590e1a370c4c687a1198104de27281852352541c1498972823b0034008850f00f2007c524811d01b2039c070897d019a01242cc91a9023d047600680110a1e006c2728a490012293c2b58027155a203c3fa8cd3112a01e400f85bb09f6199424b849500660e2461a8a530bda1f3434c8d610c2e1b24500818504ee343a03cc00d00120044287801b091a00cc272807b00f2193408e8a49149e15ac0ba802714a622546698825123e04dc4be8ca701c2292c3fb81f302d209dc14b828b13d6280434f818d220655d418f833f144e28543868437154a0c6c136827301f208f40b99314831b003434f80710b7606140c7819b0bda10ec4cd826d01a64d7c0a4839b14a21e443d486f1197d05a6006850f1492329c52585bb09ca15ac0138aad11fe203c03d817514a619342468033013e24a404d9261030a066c2f6805914a2266c3e180d326be38ac4f58a150cf64b8436b833f0d5a280488f868d08764d3a09bc00d0022143c00d84e500f204745248009149e15ac0138aad11fe203c66988dd112a01ec0ba8a530c9a00cc24380ff019a0124413813713d6292c14b867b0b76166404f809b1526061402d8793193a2d644cd411d8036193400480110a1e123401984e5090e01ec14f811d14e21edc0be8983019a012441389f119c6241454b8bdb196a45a49868dd52bca18ac0c2903f02d2303c18f8a751d2228b20bec29f0c9a13940d392ab19a9047614f80090022006c01984e500f6528c08e817d130a26242dd856b0f6e009c60d8aad0672203c47f8977261a026c9308185034201644c58e2b12d905f627281a70ada05b6a83815d9592009a08ec01100f6006c24680c70066528c14f864d0012139424380cd0092209c08e8a79150e27dc2dd859920de19ec0ae8aad22d218bc0b4880d102a214448386b30f261ec454286e714420ebc124805b134e071c64e85be82d316ec243906f0b32012414f930d1baa061481f85ed06c632ec3e186ea82bb0a7c40788ff261a375435981850bda367a08ec03329460a7c32684e50ad61edc0138c1b155a0c7c40788ff1baa338c81f89f280f3003400480110a1e006c01984e5090e02545268a6f14fe19442b5802719a62ab446e880f182229dc2dd802b130e03342cc804920de209c4fa95d705263ef40e3806f1e7e053c6ea81ed023e05b43758765197500ae1a2848e80130044287801b092e125401984e5012a19a4015801f0a1211e403c81ad0012158c0138cd3155a23744079011261a4934541811d1415002628781410b8e00cc2438c2f1fc602dc00480d3019a131c344815d2946287ca63898682bb29bc4c189f1134219342bf8d00828306b401984e500f605045378e3b14e505060d68033294600a43d98a8080f30034008850f005611e400f801b0066121c03d8a49149a1594653897d019a01242cf91eb185e209c0c28a512cda27aa015c00d0cd20044287801b092e1254246803309ca121c2dd8b3d236a00ac27d87df0d96534cad780f70c2258fc6b0874d0ba217d40b3815d02c208fc0da83eb07420b6c6a88079149225f45138a53140203845f34079891a00cc03c814106560cdc509414189ca123c0b48287140d01e64c1897712f226344ba83210df201e2015c0110a1e121c2dd91b5167a19a400d848d006601ec0159077202e1f5461786e1063e0d6405b800f0006034c39b86f10c861bfc1158277028205a44c38983018e26320b4c03309ca01ec0d3848f013e286c51689a1101e037c3f78940828300345248a4d12fa0384326911480570034008850f090e16ec8da8b3d0cd2006c24b8495091a00cc272807b001600ac5248a4d12fa28542b680e1004e22546698aad0fea30d4412955114a6497c3e485bf063e410c4cd402b802219a459e800b090e16ec8da801b0282288c01583371315050628784870b7646d4246807b02d2050418f833724c6286c50f80c71449002e243850f019a01248f5836f2c7e209c083860f0d16) (ReplayFast.packedGroup 6 0x244a482c5003e141c07395a11319041e0d987df1ac20632082c0790a22121c2cc8105001719a483b811d0fbe002a082c51100f2093c2dd848720de123400489670ca204dc4b28665020a05d40de810701ce1f3418f95a112d504de3288079026e0024288848700920334413824f12a216ec83786cd0cf60a546719153120a23f418f8339152e214477589552686252c0f6862f076a51448d841bd8a2216ec243906f037a1bac0f68363020d06f60048511049e259c09b84870092033441389510b7641bc3668599206a255419c872b123e2f14671896509f605d45f98168826f144412780090f2604744b387b70f5a1e844b289692bb225aa08ec5990cd258fa03cc511090e01e423c811d019a167c1b78c2f026e1e4c3d987a71e5e2a2209bc51100f204742cf80cd009230dc06c91eb030a121c6178d59104e11e427085d30cd2125c24a848d00124ae4303848b002e237457286f1114e222c346864704060804b0a895512d225444a98957076633ea08ec11d00f211e4270801b092e125428880091292261c03291d7008a553427f82c51572470c07b8977131602bc4b98185131a1ecc1d986dd0cfe3c1403a92b90b620064b06896c823b01e423c84e10036123432687bb005604744bb813712ea021ca9c41378012252402280650cd208041558aed045e07ac18f835912e634944bc83af0cf60fe46ee9202823b01e423c87bb0c9a13842e98669092e12542468511090e0024066804923d6209c0c292b90c0e005c46e9539178a229c671868d12a227948c3961480f301e400d848d0a22121c004898914f2259c06680490ba61384032882713ee047453f864d0f761c746718a0d120a3ea45bd93b6823b00244b3806509c2012424b84950a22553427f82c523862a14559818522561ecc23380e72a5501e600d848d0a22002403c811d23ae07b44b28963129219942e9911300922bbc4ab411d80f2194400d848d001204742e984e122261ee409b8949130e25dc03284ff06721b5c8e18bcd030a450209bc5110012033409b8a1f12aa284c33282032a3904de02487b909c2194400483390dae51f45e6892116f6181c0c28c0f12ae28c416291ca823b01e4328801b092e12542468511001229dc4b18a1d130a0194aa6804509fe0b1419c91cb14f62acc89587ad08ce039c2f090fa80f3194400d8511090e002427187b7005601e44b18a1d130a0114a5380cd123e209c5e292a280f31edc27186510036123428884870012174c8898079023a01c40f591b1129225dc8ba94a712da24840d288de823b1944288800912e6279c4f48951019a012419c86d728fa44ac60740798ba6123488987b709c6194400d85110cf60a5467181c9120a23fc0168b7b123646b49db94a7034a25dc5098997019a40e2015c511090e00248eb81ed12c625248d885d300de01c44a58951034a568a00dc48d006e006c09b81bd09c6193465a8cd3155a247c47f802b023a1edca5383451836471c67180792b7e09dc53d8aa513e501e603c81ab143900ae00d8137037a138c334802a837b1444004896514ee475c2708a1f066e56fa09bc01b0a2204dc03291d7008a13f47bb81b3037a1a2c15b81eb245205ec61281850c920c7c9818079105229fc6d28a80837b006c09b81b30a22019427e8f770cee475c2dd80e10d1206f432481cf14fe287c4fa86d703ce070406981cc839f01140328037091a138c65a8aad11fe01e40c281910ff202d413b81ce80f300dc24684e3196a334c48f88252606421c03c41bd803604dc0d9851100ca13f47bb8677008a475c2dd80e1006e125c24a848d090e06f4298801503be0734271864d196a22546698aad0fea23fc61a83ad04ee0aac0e7c1c91f161edc50641cd89fa0194070848d14fe287c32883452b421b5c54181c10f86072c0a4814f289e0f4c09941bd803604dc0d9851100ca13f47bb8677008a16ec0708037091a121c0de87930f861d8c29c800f15da3dc413b81c914fe2a0c32883452b410726271864d15262d8465a41bd803604dc0d984fd008a14448eb80650b76038401b848d090e186c618818529a206f400a853903be1b340e08cd5144233a44d341c1943e33a44d241bd810a01140708037091a02dc007810b15da209440f8cd3168256d47e584e307fa282a0d9c51100ca13f47bb8669167a05ec34587d51ed105ee0228065056e07ac5768f70826f14442dd8487001204dc1a2833712ce46d44aa4137806e123400d800912ca138c65a8aad11fe334c48f88250c9a038408780b7026e259c3db94a71836471c671895504ee05ec4b44137806e123400d800912ca138c65a889501c2125c24a8511090e19a459e8c2f12d21ec433c88990d1a135c26d966a8037038401b8497092a144400486650036137c27081370b763e1c0d987df01ee3f0459e8d610c36534c0c6818512d225444b5895312aa1e6c1d9827b066e348a0d9c01b09be138409b8497092a144400481b3068a0cdc4b391d7144106ce01b80090366259c1628507003e178c54341b38996038401b848d092e002432895a11e261bc437b8467031a25aca9781ba831b019402282c51ee104de01b85110012258c23c80652a9a0b1453c91c114f619441a281850f5a4b74881401b8cca00dc2468511001232d4669891f003600ac08e8651068a471cadf8a7b2a9a)) (q (ReplayFast.packedGroup 6 0x384288848723ae01140ea8a17066e03dc52d84e70f763ee405b882713da06ce1d781cc81ef14448eb800b03aa285c19b801b14ba12540228065023a06ac03c85d301c213fc07b81b32a9a0b1453089ed14be02bc3d383af0dba19fc6898075133a4e94a9a41d5801a011428891d700ca002c00d811d035601e42e985f701fe121c27c90ef17123cf432286410c7a14ac2988a21098e209c19b867713ee0ebc0e68a7f2a9a31046a98a8506ea1e4c3f486dd1a2605544d341cd89ce1eec14a8b7c823b1444082811d188a3cf453c411d820a29640838a5c803701e407084910016144424383450036041403291d7008a047436b81cd14b216ec27e84c70cee073c6648a6103a6296c3258175123a27b44909229104e330c0c2830c83a70b1428341cf8a221edc3d68a5b2a9a297a0e6c00b003604142888487188a13e4877863d039a1e4c3db8d5314ed07360068511188a006c005810523ae011408e86d700f203842438065171214c400a81df19d2268c41389f309f214ac263867721de18f43208645068a1c5407f8491199229f40ba8a77188206f60aa837482eb192caf1411d8a22121c50b959714390416288800912c631144ae401b80f2124400580090ba61ee4579801b020a25744ab957312a9041600d8079092203841a287b929061bc42e98af308da06ac2fb80ff00161444243806523ae011450b8a13144a19ac27c84af0962080c31e852b0a62131c413867713ce04144cb8155143e139c325929519c504163dc81ab068a14441da82fb1446553450f864b2405006e03c849101c20d143dc94830de2174c579846d035617dc00580090dae05ac0ba83af03ce006c082899d129606f44d24105868a17dc0d5807901c211b424887b90ba62bcca4186f10dae05ac0ba800b020a04720dec00d008a0194162800b001201e41a281ab0dae05ac3be80af23861444aa686650bee038423684910f72174c57994830de205d40f383af00360b7c38a80ff090e48248b786450c7a3d7433b8c410d9204141ba87e9184e076421c81650ede1e444ca874304f61b4a0bac00b00121df407f8511090e05d40d989ed12a227ec4f4804d24120194aa682c50d32080c4fc8f5d02aa0ecc0ef801b132506ce004868705722ae48b7804512b905d6004896513ea28c452d81eb056e080cb20416b8ba6139c3258f07175644320aac2c50a0a54d42f980f9012610dc548831d026f57a43c8411d80de14440698487001245d400a804d12b9041600682df00f212443dc85d315e61c5407f800b0a22121c0048005020a28a41ba89572412497432289ff1882021ca9c8a30820b00341d7806f0a22034c2e48079092203841a287b929061bc423681ab0ba617dc07f8203020a047404280f903b62fb40a4814f07da4f54099411d8012002c4ae866b12d6080c00281e7075e01bc28880d30b9204d436b807909221ee42e98af3087204741118137063a052c0aa82e302d6115c44388851106222c42a891b18f631548bf84e704923edc3e2805d0eae200c1be886482d7002414a827b12ca254c34d81fe82ab0024005895d0cd61ee4288887110d6315444284df09ce115c257896504f618f40ff8952826f079c1d7806f0a22034c2e486d705be1ee416882db05c604bc438886b029a3154442838509be115c257827b0c7a09b44a9411d845e0c5413b82d11f5d0416101800500de144406985c905be124407083450f72520c37881ab0bee002c004810503621fe40a4812f05b60474111831902d60c5208ec1b12a6a4fc41e1877c820b080c00281e7075e091403780d30b921b5c16f849101c20d143dc94830de206ac2e980ff090e021407c8bed07da0c6c18e822305a20b6c171886f10e220d462a815509be04a478180af029a024c1e983850d161a6c5484079801a002c28884870012143452b8961101201343358c451e7a01948eb84f924122e245368a7114362de432286410c7a14ac29883390dae1ee44c184c7104e00540d5867713e2077c1d7801b13420174a6b8ad904ee281c14a80af1aba54d4537807506ea17cc2ed80db01f255346a98bed0fd20fb41f9831d04da1e441cb8a3c803702e4aa58ce8801714440048497091a1254005896123ae286c00d807914da13840828a71023a260c01b8337035656d4669882511ba2a349a6901101b2037c53a8a2d0dfe080c1ac843906350476334800912c2011428896152ba2499c8f5859f04061c1c6c189a114e644ac32387930b621a3499b4105801601e453684e100361444004896123ae286c0228065091a121c32883390dae1ee4a3e8bcd123e334cada8983019a44ac7d48827181e281c4f88a2d04f60fdc9c440798036002c288800912c2475c50d8045091a093c27e8107130629c401b86d719aa29bc55c9393003e27c44d080db03ce33a200dc00900162584288801b049e041c0ae89828037158c004800b12c2011424685112bca29b4538857f0cd2260c066961506de30dc10180ef24b6352c04285db140e43e4537400b8036158c2b685650ad6002c23c8a7880171444243800900f2093c005896680f300244a481071311006e2468511090e002400d8079020a252403291d7008a13f44bb8f770cee041c4c4865106721b5c08e89870f6e529c8a9891f123209dc14a8cd31656096c4b9934312da209c3178cfc823b) (ReplayFast.packedGroup 6 0x35543e38a668057002c287800912be3c4452a848d00ca006c35184e30c9a00ac4c08037007a299c3348053140a0a24349944114c613f40bd89ef0cf6388448288fd11f62a5c63d849d08f618ac03487930faa29a434583b71c861d72034c00b0b1619a4004850f12be351ca2180831455014e334800b0012143c4af8f1114aa19340328045003608041558aed045e07b40f5831f143227bc1d7867b009e480c3dd87a514c629ac27e947a809f01140c281910ff100f601b848d0b061edc66a95b516c20e62015c00b0012143c4af8f1114aa1934271848d0a7622ac4858045003600ac10082ab009e2fbc0428a630f7606642ed805314ce15f481988dd11b6235c5e2891b28420e643908bcd065a1bf2015c0090016143c4af8f1114aa138c03280450036281404382890d2600ac531858d09fa07446fc8acf1456510c3c9882e8057002c287869300360a24043800912be3c4452a84e3091a1eec87c882f0bb617645158a6b04060d5c21c8fe880370034523400b801a00242888487001629244ad8491008a006c4be80cd049e3dd44138a4b148a27ac2e984e1007a2934015871d140100ae006800b007a293400d897d0012256c0228201055600ac52780538cd20dbc117403d801a002c00d897d0012256c27f811a8057003400585110012256c00d897d1eea29143288a490556013c0738201049e292c27085650ba61254022849100d2294c34f802b045e191c18f86f1172500ae006800b14921444004895b003625f41278a4b1eea29142b282ab009e039c270806914a61a7c2f982010ba6121c02280cd104e01948d891d7142a18d4112802b01fa289c62c86f7064e06145d6402b886e2a4409b83148037003400585110012256c8eb8a1500ca2924248801b149615a42e9802b149a139c01e8a0100a613e424a8a450c9a56d444a8cd30fea247c03e8669149e1ed419f86d721d501f64128037055608040708045045e30d418f87f9030a4c0a029c00d0012002c4ad85111492124400d8a4b0ad2174c0158a4d007a280415584e701c2011403280b5015e06143b78053092a291401b95bb2b6a1ed444a8cd30fea293c3348c3480a7003400585110012256c52484910036292c2b485d30056293401e8a0123ae285479e925d149e0c7c36b816a807b00342738065090e021c0298aad2b6a291427c8b891e7a14ac52784c70f6a192c33b959e805700340058a490036292c2e985690a2200244ad91d7142a011403284ff2a9a0b148e18ab914a202bc4f586dd0cfe00ac04981b11336344c3c987991aa61a64529402b801a0024005895b00ca13fc8e18185008a0b140578ab90036292c07f851123ae29242438201087a358434d876f0f260764add8a4521de3cf401e86410379006e00680090016256c022851123ae019424385bb09fa041c00d8a4d0cca55348e1818d15da1bac6b0800f0c1a14e200dc00d00161444004895b23ae28540838a4f0dae0cfc9b58a450ca200dc524856d008a124427195b524762254669854519422094500930305561d42005c0090016006c2b1802b00f215bc2b4811c80f314442438a5717122582015c01b00161444004812b005617dc03c8961129204c42b380dd12ce1eec1b7813c80f300ac00d8563001614442438009008a2e2452b897f00fa124429e80cd0cd247acb0a836f015244ac101925b0236021450190f901b900ae00d856300161444243810500f22e241278a588037002c288801b0056041403c824f1eea296203cc51112fe31144c2402b8036002c288800900561a8c332877d02620114aa6811b12fe262c07b87ad001a0024288800b003600ac09886a30efa046c4bf8f3d2a9a17dc24390ef0c7a354c3f491d712ee199402280f706721904322812b131619fc36e83af00ca470c0c282c5015e01e42e9824509222bcc4bc815512da07642d8876f193e09ec4ba411b80ca470c16285112a9a01148eb8487019a2acc895843d15b62d8c08d84c123bd04c64a48ca512b900ae005801b0256144400480dd0f7600aa095c511090e0024095894902622542095c511090e01940ba897f025627b20bac0450a22121c5c48f750a62209c4b9402b80121444005801b01ba139c2fb8079052a05d418f81cd0c96172c19c802b13fa285c92e8954839b0024288800b003603740ba831f0cf6139c2fb8079027a07344bf8f3d13110736022851123ae002c7ba8a5d142e47acae89267075e06144ce8a5f0b6256ca09ec00d0012144400580dd052a19ec12284871292259c4ae80cd16f2167402486691ab223a40ea84b5185e14e43228641075e079c4b4918d0d9a08bc3f5813d059905d603c85d30036144400481cd030a06640fa804d0cd605d407b84f9129247ac4b34175839a066414a867b09ce17dc00d8079001205d432585cb0dae00ac4fe897712aa0aac02741f5803601e4248800b0a2200244ae897f008a03348f58c0f14ba2bcc51441cd89ce01e42e9801b0016144400481cd0c0e0ebc46e8bc519c6192432581d512ba475c50b41d58a22002402680f709f225244b389550b3a356207bc511090e2de4258859b131103764c3877d16f2296a00dc07900161444243800901c2006c08e85d3035603dc4b3895d01ba2cec02689651ab2139c3dd8955066e3ee405b88270366254207bc00b003604740d580790ba6))) (q (q (ReplayFast.packedGroup 6 0x1b54a18803d0e420c7c19689750de225e410081d581ea374208dc00909c2024403f801d14fe261c328803725f9024600480fd00fe0074024811b06ae03cc048857109c2075453f847d0daa19443dc9527232e334c19c88dd143e4ebca1c8d3d134907563dd800901fa13842b8820306ae1c4407983191fd2012423e864d2686334c55688dd11fe4ebc54794391ba210b44ca8d3d05b5024607e811b06ae080c7f48049001201fc00e8a7914ee15dc32587b72862138c19c9527143a2ab40f68e5d019623fc5778227030a02446b28a8f0c66126c5048f9d12c5046e004807f003a046c53c8a77145e192c0a2c7b7065a50c208dc00900fe0074270814514fe28c423e86d50ca21ee408d41b3830a39720a2c7bb001213842b8804908fa19349a18cd3155a237448f88ff275e2a3c6718145134e28344fb80c503d60a846b28ceb12ce00cc0aa4145801211f427086d5232e1b6418f832d142627fc4f481ed207501fe006801d01fa00245268a4f1496139c3da86d50ae6192c03f897d00920734522848d08fa549ca1881b319a60c7c513891f1eb6408c4cd8a15257a07b472e895b184a061403d8033028907368ce80fc8367003407e800900fe25f41ab80490ae61b543da84e708fa549c66988dd1eb6266c95e80c512b6408481c407f801a00242b984e700fe0cfc1998a15144e55cc522952704ae2ab447f800d01fa002403f8333144e080c388831f0c961b543da84e701ea1c3c0d98dd114a6266c50086950b5e02ec0cf86a90c4e48d203fc00d0012192c3da80fd09ce50c45228f1100fe256a0d9c00d0c9603f418f833f06662854513820301ea1c3c18c8dd114a60b5c50090b9048609dc13f8b4b13d5007600680fd00121c147398479003a2934522847d09ce15c49a1889719a62ab441288ff037a25f401b82570366289c101835901ea1c3c6e88a53038a28020dec00d001203f47398a450c9a11f433487050b263aa436681bd03be07ac45a867b13d506f600680fd0cd21c146a18793009239cc522864d04623af413b82010d621a4c50041b3801a002407e8e73148a15c43348037174e037c50092e7040228540f68365045209dc155967312b5007607e8e730cd2002400e81b314b625942b884e1008a06f44fa81f514620734505820105562bb46ae81df03da0c7c1b78a1f130e1b7c0ea41f5801203f400e81b312ca39cc52d84e1037a27d402285711786077c00781ed1856287c4c386df066e07561d781ab006e47520e6c08701fa0024739801d0366296c270857112ca19a438283f72d3a261c6a18bf90f26176c0728d3a837b011407e80091ce6296c33481eb056e45b45e18231141628c45d38986836703f4739866909ce1eec0de895d008a06cc4f681eb22da2f0c5018a29010e0a24349882e8367002407e8e73039a25fc2ba81ab00ca1eec27382950366135c2ed867d0d5e297c48288ff16f621ac9d786bf133a16ac290851f036238ac50b81e7066e324a0d9c00901fa39cc0e6897f0aea06ac02287bb09ce19a4a1b88dd178a21cc501820105562bb46ae81ed063e06cc50b41cd808a002407e8e730f76139c334836f02562fe463181990bb627b4a1b8295250906f63dd84e70cd200242b8847d0c9a4d0c6698aad11ba23fc9d7887319c606f40ba943906de03f42c98bf926e2252a0dec4e70f7600242b8847d26862ab447f887319a623740d5803720d250dc18f832b09ae1abc13b8d5d040608044ff417592ea25245458972803b06b407e8e730cd2002400e8a5b2ce259bc6698277050e209450582011aba0dbc1b289871d56287a00ec4e9035a002414f87bb003a15c40199507102a38fc5728c06803b1eec274807b01fa39cc382800902aa00b4242801d0b260dbc09595db2a9e241407884dd0246174400785610c8a3af2095c0fd0e0a19a42c98ea91a8639cc00485130d261a3c5018a6104021efc0958ebc82d71eec27481ad120e2b947b095da82ab1eec14f84e9035a00249869565102a135c48395da828b09dc568413d825e353a09bc0591c5504ae0f686ee823b19a493e406d80da393a04cc0090a261c1433488f70132168a08dc32d232d041e1b28d20820b01ec23e84e5006612343288e0b093903f66a08008813b068403d83b500b647dc443888915ba027207bc05b076a068401780bb163620344078abd0fde051428a8eac816b13ac33d87b70c962f22054c4eb00f611f4019848d0c9a2b42051c4e500663b3a041c5d90f4e06ac2ba8085080219ca03ec08501b6207c5a0953e80d315e40d584e12a1a014e557901080571edca18400b808a07b472e836301463092004c00b0012143c4af801b0056299427f80691302014c3c991431ac21a0c0c68a690f66298a034c0090016143c4af806509fe470c1628f1114aa011400d854917de2acc8958a6714c610f4328857d063e0d8ca3e86d71431014e004800b0a1e257c02280650056299416284ff015e01d455c89ef238606143328f1114aa006c01b8053087a2b6c6b08aed0ede0c7c34181ed01b629a450c86dd076e01a453386510b06248a034c01b215e1f7c5358a630bb24e92029c00b0012143c4af802b14ca011427f8ab913de01948e18185058a02bc7888a55091a006c502818d012609ec53195350afe13844cf95b5076a334c44388dd08ae404418f834514d6) (ReplayFast.packedGroup 6 0x19e42d983b9010a24aa015c02b001203f408d80b502a6193423e84e312ce13f4917961117de07449148a210b8209dc4fb8cab150900ae07e811b016a054c2c680490e2a00ac0e68339025607444aa8f5f12ad051600480fd023602d40a9864d0b1a055472e809903060514095415381fa00240a981f5832a11a20e6c64d028a00220c1c9a7009a259a0a9c153001100ae326802b001104ae02480fd1bf219340048a3302561edc19c943082ab02d408d8009030a07440e3894b02a70a7c054412b809203f472e8df9142502d607e811b0b1a01246fb815512ba0a7c05a899d0b8601bc06281c722ee37e40a4811f14ba28a409480d901e21edc0a940b581fa37dc0aa895d053e13ac08d8049034202d452e88f7013204ac3c987c90faa3974aed8a6114be46a45e294ee816b03f46fb815512ba068414f84eb00f6046c32587b7030612cc0e680b501b203c40798a29065a0fe45e584d717d902d607e811b0b1a01246fb80b4839b01241da83b113da285c0658826830703f408d858d009237dc0c183b10772285c52f836301960734091418381fa00246fb815512ba068414f811b0b1a01240c18a5f039a02d605a831f0672048c0658a16816b1edc32580fd1bee05544ae829f09d6046c0248bcb016a1a4c34789ed140629840f5916d0c6e51520e6c5c100121b5407e8df702aa257414f84eb023616342ad80f30c2228a43e1832d1d2229820c1c5b32b31055607e811b0b1a37dc27e922f2c222fbc0268099142e16ac2e08277133a29741d8959914bd046e00480fd1bee046c0aa897f030629840e68a5d0daa0d142bd92012a4227b448f8921178a330c85b8fa32a46137c4ae899d039648a20e6c0fd1bee05544bf858b039a069c0ce895d009a26720e6c0fd001205546fb81cd0faa297c33c86db0b1619a40c18a610f4a25fc08d81f512ba01140bd804d13da26741da85b30eba081c1d689370556222c50183ff08a5081e04280db08022cd4a9f41f5890a4c345ee8fa2839b03f42c586690e0a00246fb81550306298434787a512fe046c289811d0e6e366c514831f06ca037c1fd86ef039a07d4a1990990bd600bc65d94d112b907d607e8185032218120e6c7a5104a1fbc5e28885216e115426f94a88307002407e8df702aa25fc2f4818314ba162cb2d87c924be05d465d8a29063e13f40c280df12ba12144114183801203f46fb815512fe046c28987150daa192c3db857b240224744f6891f124201c40f58bc519864984549952314be19dc4ce87c307ce5264296942d04bd055608d800901fa144c24684e308fa19340aa86d50aee1edc01e91972a4e07d41968895155a02144bc942111fe263493096590d5e17a44c589750d1a3b6a0aac64d001203f4271848d023605544c4858b0306252401980a9275206140ca8aad0bd623fc65d8cb90f9226320c1c0fd0012046c0aa89890b1619a4326847d09c613f40bd804d12e625b433d83b502ea26343d290b7120a23f454b8c7b2a624d0c4bb85150a320d943ae8559131505d607e858b0cd21c1400485130bd21f2492f87370c220d942e086ee82ab193400480fd09c612342bc80372b6a334c556882511fe32e40c1817502aa2a1c0e689a701760674756810b063e0cac06d8a3304061c3a0e6c4fd01fa2d6c0e587932452338c4fb415581fa0024334858b02f601340e6831f06b20d94756899902aa265a0e6c0fd0b1619a4382925f1b3627ec3c98ce282eb05d44b341838012069c054417581fa162c004896b2cb605d492f411b801203f46fb851304ee0a7c144811b12ba25244a9848d09c615e401b82012b6a00f46698967104a19a46ae835902eb0d944ab895502ab037c973411b852a09dc07e8df70012011427e8e2f075a096c0c2811b12fe27b44ce817b0c9219a452e86d50af648c4a91411b80ca011414a8289053e09dc004848d09c6046c0aa8579006e56d406d8cd3104a4264085831f066e02dc05d8c25132e004c5874155931219a40ba411b8c9a002423e84e3052a09dc28986d50f6e00f48cb8973063e4b02048cdd508d2027a03fc0871915013603785c301fa011427e81cb04b602b48dd8612803b01fc00e80fd0012024408d815514b629fc026866b137a07343dc84df0efa261c0d6807b005e0d14985924d013e282c13b8293040208ac0f589f482ab03f40c18a5d1e2207344b38989005e05520c1c7bb0012139c2b9864b040e073411093a7123e24840c18bc516f6297c5478ce3275e280c4f6899d00e207ac15086891d5d088610381cd0092192c00480fd09ce0c7c19c832d142e28a40f68e5d0e22080c0798fe90632089c1f682d704ee28ec110895d257a44ac15b899d0bb6514c4f64221830a07343dd800902d6558444581af08a60ea44ce4207801203f410387bb12fe3c444a481ad053e083419c832d12ee55cc4bc420d8c961b5427393a7296e248426b9472840f192c273800925fa06ac1a281ff80323a7208dc09100fe007407e800914f229dc52c86d50c9626f478881cd09be258c7b689848123002403f801d0122046c53c8a77130a192c3db83452861046e048807f003a046c3dd800909c2507423e864d2686334c55688dd101e23fc9d79439151e07d44c489a7141a06ac01b806f261a259c02281b10ff107d600480fd0c9a11f49a18aad11fe2a3c669891f0a26)) (q (ReplayFast.packedGroup 6 0x1394019848d0cca54340e28897155a294c43c880f0e161a640158d5f04ee0ae4b39950713d625f40c2819701e239742f78181142a1e1c1f6843908661d0c5138235147100ae006800901fa004cb0b8a45091a00cca868cd311ba007450081c514a6225c2b884e508fa1e4c3e387c1149e294476785ad1d6e0c7c35f80b7030a53940248b76803b003400480fd0026585c52284e508fa19941048201055a35846ae8793063e028c527836f06ca1f7c3e9897d142a14045288575017a06a46824013801a03f4004801d1bee00ac5268a45091a138c026897d0af256d4556880f00c2256c08b8a0100260a8413b89eb2a0e24a40c285eb01c5004e006802b0012045c500806112b603f400e8df7148a123452684e3009a25f42bc95b5155a203c03f85eb002627ac14b80e3030a541a08bc00d00560024030895b01fa01344be8a4d003a37dc522864d09c61a4c1458ba72aae2a845138793023a293a009c00d00fe004c015800900c2256c07e801d1bee29142468a4d09c601344be85792b6a334c48f8825006e19341008117063e0464513871106b20d2c21a80f5149e0c7436a93db176e548416d899b14a2294c1e8812f047a3e6208cc00d00060004015800900c2256c07e801d1bee29142468a4d09c601344be85792b6a334c412803701be4b9c2689099142a266c0c28eba822f003407e820100fe00ac004801d1bee29142468a4d09c601344be85792b6a334c48f8825006e19346ae86350cd2293c0ea8a2701be0ccc9738bb7142a02d65528a5080ff00340098003000a00ac004806112b603f400e8df7148a123452684e3009a25f42bc95b5155a203c6698825112a00dc28980db26fe24a4760818f09a2042c18f829703e6266c05e8d5d13d628543348aa507c24b1a009c00d00560024030895b01fa00746fb8a45091a2934271804d12fa15e4ada8aad101e334c412803700fe036c9bf8929031e042c18f8297016e30944f58013104d01fe006807f00560024030895b01fa01344be8a4d003a37dc52284e30bd6038c4f581eb016a3094500828b174e2a845138359149d038e006802b001201844ad80fd003a37dc522848d149a138c026897d0af256d455688ff0c9a19ec14b8a9315421e4c527858b197502d6006801d01fa17ac004802b149a37dc522864d03d645b461286350c6619a418f8a4f28621e4c3ce8a53013310ec3c7407f801a00ac004806112b603f400e8df7148a123452684e3009a25f42bc95b5155a203c6698825006e06140549275052e28044f581eb22da3094334831f149e4f6c9bf81b51335018600680fd0056002400e8df7148a123452684e3009a25f42bc95b519a6209401b804509fa018471783ad04b6061406d8c8e80c30034015800901fa00746fb8a45009a25f42bc8a4d05560adc50092e113d50136006802b001203f400e8df7148a01242c6807f149e15dc026831f00c2256c0328bef03a24b0c1558ace80c30034015800901fa00746fb8a4500fe293c2bb804d063e01245268099015209dc14b806118490266006802b001203f400e8df7148a01fc5278577009a0c7c024818508d22ddc0c480c5133501fe00680490056002407e801d1bee2914526809906de02d40f68e5d12b630940c2827701510136006801d01fa16340248009005629346fb8a450c9a11f42719343112e334c556891f11fe06f452786d528622edca90879314a2294c2e085e919765734308818512b612cc054827705160a5c50089eb040207ac4138119044d00ae07e801d1bee00240158a5b009a29fc2bb807f12ca011427e80e3130e1634917961117de07446fc91fd143e16ac2e082b7146226941908a8113ea0ec43d68ba881c7002407e801d005601fc4b28df714b6013453f8577006e0d142939397134a334c5ad891f0f26533a03fc01d005603f4004807f034e0654234898680ff002407e801d1bee00ac52d84e5006601ec0268a7f125a15dc36a847d091a2b4413b829313ea07ac03f8987009216346128f5d063e0d5c767923b117a1e4c2f49455022e32ea03fc03309ca01ec246800908fa2b441498b1f0aee009c66988250daa142c1a28527223e5274aba80e2809b002407e801d1bee00ac52d848d0cd201344b2807b0066139403f836502a604ac0a289870af256d41958aad1462203c101811a828b054c07e801d0056162c03f836524be2a0c0f68df714b601344b284e5006605120a9c07f01fa0074015804d12ca06140d38e5d130d04ae07e801d0056162c03f836524be2a0c0f68df714b601344b284e5006604ac4c38145809239741188bc3235209dc51880e50bca36e2095c0fd0cd21c1400e858b00fe0d9439f8793001200ac92f8a831bee296c026896509ca00cc03d848d0af256d442f8aad1416203c100811bac66027a03fc00901fa00746fb802b14b601344b284e50066123404c8a1f130e0cdc05e8579034e335cada404d803a03f42c58669001237dc0158a5b009a05ec4d289f5076a02d44c38579006e02ec0ce807f143e1b7c19b81e719b901fe00480fd003a00ac2c5804d134a02d44c3819d1bee296c01b80450cd207b41b28bc315da30945188a0b04ee0cac03f40b581fa48bc04c402b801203f408d80490b1a02d424684e302a6051401587050cd223dc04c836f0e7a1f243ea95551cba1b344b589692352) (q (ReplayFast.packedGroup 6 0x3f40098665009204ac100822b001e002400e96170a9229740718a17022e002c08c89ed075e079c08d8adb0d06297c6b087930cee0ce436a8a590fd216b4a308c9f0aa2157c648412b81fa004cb0b801d0a9229740058a0302aa29643dc812a82ab007407e80132c2e152452e80e3142e045c005811913da0ebc0f3811b0672012435191fd00c2051438b895d02a70ff404e412b803a03f400480132c2e152452e80e3142e045c005811913da0ebc0f3811b06721b540248573242226740378ab312ba13a40d6845716fe04964448a5f16f647b48088a608237002c19c800901fa004cb0b86d50d46137c27d877d14b206b42b987b908ae22244428b7b10d633cc3044119801603f400480132c2e00742a48a5d01c6285c19c86d500921a8c0f58ab9096613ec5f48a590e2e15cc3dc9210822f0074024800b01fa004cb0b86a3022e280c143827b0efa2ae44f64117801603f400480132c2e00742a48a5d01c6285c19c86d50092199435182011ac208ac3c981eb13da0a4c4ae91cb17de070c52c87170ae6484200ec0490016002407e8013003a13ec8e98ab9022e139409280e302320a1c14989e513ee279c23e8d610daa194419c93728233002c08b801d024a05140ca80fd09ca00cc009804909f62ae48fe91d30cca37544078add155a221c095811b1aba0c7c1ab8118825703f408b84e50066002c00e8125028a375456e8887101e2ab40ca8013009213ec55c91fd0b1a474c8d78df9063e046608c812b07f22f546b0414581fa163400984fb0092199480991a901e2130408f86c5001e305a092c00901fa045c272803300f600740308013009213ec55c91fd0b1a474c0058277055a023c092831f06ae051409585eb08d203c40c08cbb013e0fb43c98c1c82571394019807b091a002c0ca812b1ba905160928357063e004c156827701fa045c272803300f6012400e84fb157247f48e9848d030a46a404f812b9016203c56e8aad110e0464072812b0fed046608c80088257002c1fc81fb089a26541da89e4824b004c156827701fa045c272803300f600742c6848d0092002c3328125045a003c5bb8123030a46a406c855f01e6027c5928e7d101626fc51b412581fa045c272803300f600742c6848d0092002c0f9811b024a036459180f0823703f410181f30012045c272803300f6004c00e91d3091a06148d4809f1016203c3fb8aad01ca04668688a32822f0074030801301fa012427d8ab923fa16348e9800b0012199410489671296254423e86d50aee19441da811704ee0ab41788953023225543fd81ed06c6032c8d48aef045a048c1fe895703e60364196885d15f225ac3d6872882330ed400486d5002613ec07e8339017e079c174886f10d614a444285ab20260ff47b94117801603f40048013009213ec55c806112a247f44a583b523a6259c36a80e312aa0ce405f81e705d221b4a2d887081c701240f68afc80c3004c1628bee803b012407e80130cca0074026806101c604644b3909b06de25ac70081b3022d0466004847d0016004c33286d50f7219448cb8339065a25548308956822f03f400e800901c601842b8804d091a002c00985d9202223746699527196a259c00b8549114e0ab434a895281c7002c03081ad001215c400e804d009203f400986652ce259bc6698277050e0a4c46e8549202201fc3c993550d7e16b406a87c1141e561c4fc40d5801a004c4d587e916ea27ea03fc0130cca35846af86991421018600e804d0092002c07e80130cca002423c8a7912c600cc24d81850342065472e89a301e22874062833916ee047c76785510f261e8453e869901aa39f2026c4e5005713844b1401d8092002c00480fd0026019427f82c523962acc55c85492256070c6b0843d15b61e4c18f86770d0600742708a7913e6268c53d8577076a577200ec00908fa007453c86d528d1007600580090ae250e446e88d919a631eca9389f723562a12005c00d001203f40099617148a00744ad804500ca13fc16291c3015e0614015897d275a2acc0e1800b149635844cd8a1509c21e4c965402b801a002400e895b008a03f40099617148a15e401b802b09c2292c0c6801f1ac210f441487930fbe0c7c5ff94cf149d00ae006800901fa004cb0b8a45006e15e400e895b00ca13fc8e18185058a011424695b519a6209446e801f14960f6ca9a899b0b5e39ac35f831f0f26355200fc01300ca13fc8e18185008a00240c6801f087a036caa1401d801a002407e80132c2e2914332803309ca0074500802b149613ec030807f009a25f45d3818f0336289c2f5899b040637046ae87930fbe0c7c7678a4e80ff003400980090056292c27d80fd2c2e2914272803300f601fc4be804923a62ae48fe8a4f13d6266c02d8b1e80ff00340308009003a280407e80132c2e29142728033091a19942bc95b5174e334c51388250406357418f834b022602f450a4061801a00240158a4b01fa004cb0b8a4509ca00cc03d847d091a199413b806115a2027c328880f149e2ab438287df1a86009c2bc897c80c3003400980090056292c27d801d140203f4b0b8a4509ca1994026897d174e063c0cd8a270bd6266c38882031b8236ec35b85510c8d01360068013001200ac52584fb01fa012423491fd0312266a015c00d012a00740478009140203f40099617148a) (ReplayFast.packedGroup 6 0xdc0048579104a247c00f94cf12cd01de0248037001215e403b879301a211e453c80d5a72e2c24a6740d1809200dc0048579009a002c00984e10356038ca5d908b12d226a4a1c804509fe0b14a9a4077809200242bc800f001603f40099617041235840688077008a019427f82c5238602bc6a990a5030a024c0b2815f0c7a15842d4850109c259da068c04d00260354071896301a229f2071c049001215e400584e10356422c03640d5802625a454480d189fe1da2036c7b32019013600480fd0092123400780130cca01b40298579006e0134068896b0e161a645f987c109be13ec6b095b512c6254c669969d07b6255c2f7931281a30124029804d006e00242bc800b0026069c030827705260a1c03f87930fa61f643e0849b29760352029c00f00da002c00480130cca2524029898d0d322fcc3e08d5f09f609dcb4a898480db004c341866517e21f640684053801e002c00980fd00a606140d68ed31309014e272803300f6003c0098683091a002c3328053093613ec2e087d915b61b0455389750d1a09dc6878b29101e174455686110ac6009a029c00909ca002c2b880532ce10136024800f001600242bc806d01a2013403b81a72cee126a03bc00b12c606ac03b40d180261a0c07e96170cca011403284ff058a470c057915117e22b6c049816502be18f431d87d30b52158203bc049001215e4005804d2cee258a036c049006e004c341800901fa1234005866509f63b4c3ec8adb030a2fc455382f104ee01844a98c8b12ae04744b386510f424ec2030c037001215e424684e527d6541a024c00f0016002407e80132c2e25fc0248a1701c6296427d807700c21a0c8f68abb15b6298408b895c80c3002407e80132c2e038c52c807700c227b4007897f0016297c0368a610bd2074c3e68d3f12ba3584514807b090a069c1498c8b140501b600480fd0026585c0718a5900ee01844f6867f00160edc36d8049142e003c4bf877100da1d743ab85ab0b662674037939301a225741498745034e081c09e8a3a80db002c00480fd0026585c0718a5900ee01844f683b70db6012450b800f12fe199449889371236222c0368201055a35846ae87df069629743bf857b0e49038e00480fd0026585c0248a1703da003c4bf800b0aea06ac04e80e314c2020c0838a5d06ca046452f86db0b5a1afc46d88d90fde31ec756899d00de034409282f7025628ec09e82d7097628a400a80df005a4262095c3ab1ff1049600480fd0026585c36d83a5079a1d6408dc745147504661b2801301fa1b8c33741078012002c07e80132c2e003c4bf80e314c2020c0248a17013a15d4a928107133a297c03780d116ea17341f28e2b027a05340d8824102b62574481811790be280a071c00901fa004cb0b8049142e0274007897f001606ac2ba80e314ba54944ce810714be398c5ba91ed12ba27b426f807b090a0a4ca6d4107801203f40099617001e25fc00585752a4a267403786d50092285c04e81ab0b5a1afc46d88d9123631ec8bf91ab0eba2b8c4f640e3802603f434c870b0012585c0248a17013a003c4bf800b035619943e387391abe1b3437182770572297c9a389ec813b002c07e80132c2e19943dc87a70f662974530810714bd012600480fd0026585c007897f0016199436f80bd00921e4c03b8a590aea06ac3d3801d14c240c44f64077801203f400996170f2635845018087001e25fc005866509f606344ae8485034e0a1c6458a29023a29743d087ad009f29845f98a5e8093002407e80132c2e003c4bf80bd0dbe002c0248a5909f601844f683af03ce0ba4435888500da358456d87df098a29742bd801d034e013c4ae406d81fa004cb0b806113da003c4bf800b1406063413d895d034e115a030c01309f6002407e9617001e25fc00586650d0e0ae40bd8adb154e257450187cd10be2982024c00901fa004cb0b800f12fe02f436f800b0cca15d40d59211133a01bc00e89ed0d0e07ac15c806d16ea097c52f83cf0b5a090c35f916d11b600b4477401d875e079c66e82e90032339a007c00b001203f40099617003a003c13b82c5057225744f6806114b213a40d68077013a29742b987b90092285c1d781e716fe115c08d8124809303f40099617003a00240308a590016027452e87b90ae61b5403b800f055a280c15c89ed058a257413b80490cca07b40658aef1aca28a41fb9171206e2984442888317e6246c63d8a5f22fe46aa04ec077001603f40099617003a003c162895d00c229640d682ad14060ae44f682f1009219943828d4321360dbc2c98e010f261f4c53080cb14be17641ff8c37076e03645f680f080ef002c07e80090026585c00e800f058a25740308a59035a13a40248665063e02740f680cb15de08b45148643065a29746a1909b0b2630dc3c98a6101b201dc078409d863e007400580fd0026585c3328e01142e0ce452e4061803a012400580fd0026585c8e9858d14ba018419c832d142e3d7c514406181fa00740099617001e0ae44f682c512ba1a8c27d804923fa1c5c02d800b076a06842c682ad1406023c13b81530bd6404c8d480f1197606042d5811f0f260fb405b882c801f03f40099617003a012400586a30a92038c52e8a170672045c08c89ed075e079c08d812b087a0d5c514800f23fa01840a2871712ba0fe404e400f801a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42ca04ec7870f221cc421b958a80ff0034004850f13b2276c03189d51e7a253c03d89d3002e277424895391396031c4f1869f0dfe174c33c829f0cce2cec24187bb09ce2c54303802d005e237446c8ae5096225c45e28c7b111612d40668e0f1fc6187c4e6913907660c7c190875708a6048c4e7874307da03bc2f9879080c7003400489d3002e27743dd84e7091a193403f89e10cf202644eb850f090e27640a085d30aca56ec95c894f0c0e567c4b8802d00ca237446c89cb019a167c00a8cd3178a31ec99a8e0f19c618ac13b89c903de27341d9875d0b6226440e180630ede02aa04cc47d0ae2226c036407f801a002400b89dd0c9a274c3dd84e700fe2764287870513ae11f42b88d6719a62ab446e88ff202250e454789e30bde272c34f87bf013101fe006800913a6005c4ee87bb0a7656ec2888971090e171c37080cd2665005e006800913a6198400b89d90a2201fc04e894f09d202bc4b88569005e03443d987a713c2278c76f8e77063e038e24789d481a30034004807b13a600a458a89d505260a1c27b89c92992272a057c00d001202744a7807f002e144424389d913a60334652859f185e27544f087b300510276006800900fe005c288848713b2174c248866113a6019479e954d13aa278427085650f66181cadd92b911b625c40168019116603342cf80150de201dc29984c10e7a50f41b381f080ef0024243806b00ed01fe0068009002e144424389d3030a06ac0d681a512e2253c4c8859f0086489c2e48fbd00ef3f8c0f84017801a00244e98017035606b40cc81a512e2253c07889910b2635ca00bc00d0012488c4ea84e10a1e275c2b8848d13a601fc4b8807713c6176480888dd11ae334cb38950d129e006400b90b110024ef434a89ca80ef002403f89710b26488c4ea850f13ae198434c87c71d4244746af836704ee1bbcb37807680ff0034004922313aa138428789d70ae2123433089d3006e01a4ada89e319a61a643e388dd1abe01b413b89e12ce601de5f984ff129d0186329857b068200d43dc853f26ee4e8449040538caa11f4764404d81b6100456640498b165a5a022c4832489007e249869b040a2ad2009c4930cc6191a007c2051ba1002e6698c87007254a2004c0130cca0024005801f063e003c1a28337065601342bc8049144228cc0f6820315de3574022827712ce13940d3816c8093012400f831f002603f410492790a010136024800b003e003c1a2831f01fa004cb0b8a5d24f22962024c01f0016003c1958337068a0c7c00480fd0026585c33285750356012452e8a17145207b408c809d04064bac52f8d5d12ba16b413b84e92d322a747df4049801e002c0d580090aea007c18f80fd0026199401b84e10092080c6ae8277058a013446e83db20221c3cb39896a809b0024270800f006e12342ba887680930024270800f006e123400581ab0aea007c1958337068a28cc509950d0232334c51a88dd00d9003e00f831f001e002407e80132c2e19944bf80531316123402489850ae21384026898900c2357431f82011abe25d43e38087131a403c2ec8695164d018600480fd001e004cb0b897f00a6262c02489850b5a002c3d98571058a0ab44a48aab12e9013600580fd0012003c009961712fe014c4c58049130a1ecc2708571003e0c7c196952712f2334c10188dd201e50e4387898c8093003400480fd0026585c007897f091a11f4029801f063e002c332851309f649e44c486e90ca20ce4196897712f207b41018aef1aba00b400080070006011413b82b9055a0bf4180894905e20b5c2728ad107d206142e18c430d7a243a00fc00f0016004c026801f131601243d987ad0f3626144c4898d09f605d2024c01f0012003c00980771ac225d4026898b0db601240058061131201fc4c285710b5a2aac4a4804500ca13fc16291c3015e35540498365036225dc908896c80ff03f438280130cca00242898d9b0b16399a030c01300ee3584004800f003e01344c586db0092028c030894909c206344c240778012003c00f804d13161b6c024800b00261e4c03b898509f61f343ef898d283a262405194cf00c2252448f89210996011403282c523860eb46698835030a100467a939680ef1e4c004800f003e01344c586db009211f4246800b002615c427085ad00c226243e3898d1ffa237446c8cd318f659c465a8d67129200b430e84ff23562ae44b94061801211f4a34401f809a01240058009002619942bc8037003e13940d3908b00c209dc149828700ee1e4c03f849b01c6402c5078a891d9e42bc542407f809200242bc801f0016069c272908b00c209dc149828700ee1e4c00984fb0fbe01fc56d8687014627da03fc049001215e400f800b034e1394845806104ee0a4c14380770f2600dc7678a0c80ef139400580131ac201fc4f290110d0e055c24d401f8016004c07e807709f6007c6b0818d01a206740c8894b0bd63702068c0fd001201dc009801f1ac2063402689690db6012423e84fb006e15e406885eb1b8204344a540d1801201dc009801f1ac206344a982f1009200dc2bc848d0016036c1fe85c4803f01dc00987df0f9a1e4c27d8049006e00242bc804d091a002c332801f19a632d49cb84cf0996259c5438a85008a019416291c302f60eb40c289f701b61004884401f80ee004c3ef87930092) (ReplayFast.packedGroup 6 0x144474a89d50ca2277c3ef858b0e0a1cdc93c831f13ae13ec30f862313a6586497787671b0627343778991139e0ec42e08683017e0fe4a6c810784ee3602068c00d0012005c4ee84fb0c92274c28784870b763e1c4ec89c901a2275432889df167a1f7c8da95af0c2227340c285d1020e25c41278d832352253c4e780e7052613940198db8820f003400480170ca2277c59e861f0c46274c070856d006e0cdc0888ce9104a26446698c311586253a068c009001a143c4ec8491002e27747c389c90b76121c27d861f0c46187432489d3092e566c2408b9f194a253c01680011afa25c403d82931b8618f40d380e113c20edc03f89df0cbe1f7c8da85a111d6357c4e6831f06e220e442582c9060609840fe8c6910ae21bc444823a80ff002407092ff005f15bc9cf4017801a00244e989db002e277c3dc802f0a1e27642b3807f129e06b401489d5020e192432589dd194a50240684107801a0024017850f13b2276c4e9801713be01fc4a78c1111b6246c46e8bc50f7206b401489d509d2121c08389c9021a277414f87f1294e49844b889cd13c22e5c0668efc821b002427485d300f6124460888dd114e1a343318ca50d0e25c4a45933a820f0034004802f0a1e27644ed89d3002e277c03f894f182223745e28add0f7206b401489d50526338cb4c89dd194a25c203fc00d0012276c017850f13b2274c00b89df0922174c88989cf0ace121c3dc806500fe27540238b891eea13e429589712916131c0d580e1290611b437889e3021a17cc04280f90232041c9db84e713ba045c4844119801a0024017807f13aa3dd4287810d01f202142f9801713a6522c4ef89db13b2159c4b880e108da278c24887b929061bc40d5848700ca2e2429584f9098e011c2e99113139e192432584ab13ba045e322863d2a9a01ac69f89e113921af41db934517da024c1f683f304da1e4418e839713a104360068009002e274c017807f13aa3dd4a4589df13b6143c4ec856712e2038423689e309221ee4a4186f1090e01945c4852b09f2131c33b80470a6200542e99113139e10e408686490c9612ac4ee863d2a9a01ac4f089c903e20bec4c89535027a1af47ef410d801a00244ed89d3005e01fc4ea8f7512e206ac00b948b090e2e2429584f9008e277c28789d90ace174c3dc81070c0e139c4ee954d00d627844e491c7076e343448d8991110a54d413b8456820f0034004802f090e019403f89d5171214ac27c84c7002e274c7ba948b0a1e27644ed89df0f72237446d8bc51236471c4f086830d12277467189c880ff0034004806513b600bc28789d913a6005c4ef84910ba6444c4e784870f72194427080fd12e2010c066807f002a14ac083818503320694077899118b248dc0a4834d00a227340f889dd049a529c85589170ede32844e54107801a0024032802f090e274c4ed801713be1ee428789d901fa25c402180cd002a138432884910ba6444c4e785672066237446d8cd3178a246c24c862b0c4e43ac18f8339139a07bc4e48a9513ba55344f083b71e0a16c44c885fd01de240207ec1ab2b7501fe006800913b6138400b89df0ca200bc28789d913a612442e99113139e159c3dc80cd00fe02bca3e81990c56315a057c043225603bc08f407f801a0024032802f090e010c066801513b6143c4ec89d3002e277c24885d32226273c2b387b9063e0ce486a80c90246049c4e6899101de061477e81ef010a34ec60a89e11392110c38c85b12b8900be006800913b6274c00b89df0f7214444eb86d50ae601fc017894f0156275432884e108fa549c8cb8cd3063e4bfc46e9439258502ae2418b88805f0034004807f13ae144400b89df13b6274c27480ab13aa120c24980af12e200bc97e86490c96129c27b89dc815f003400489d7015627544ed89d3035a144400b89df0f7217e402589dd053e083419c832d139a163c4e740ab801a00244ed89d3035a13a403d8017015e277a03fc00d0012275c288801713be276c4e9807f129e01ec27481ad015625c42c889d5015f1944b378beb00662c7c04c8277053e0a4c19c805913c227744e485a5139902ae006800913b6274c0d684e9002e277c3dc80ff005e0d142d492fd2616192432591352d3227744e58277052613dc34d86c5013b1a1c4e4407f801a00244eb8511002e277c4ed89d300fe02744b8948b0b521a1402289dd0c92139c0ff92fc813b003400489db002e277c4eb85730daa14444e987b90b22275432884e108fa549c8cb8cd3063e237495e93af132101fe0068009002e277c4eb86d50a22276c4e987b9035606944b889910b224af44ea831f0ca2138423e9196802f003400489db13a6005c0c281ab035a06640d28971129e264403185110b2648aa031c00900ca0314021859f0b923ef45b78d73029e07c40a5824d1801005e006800913b6005c4ee89d300c6275479e8b3b0cce253c03d809d0a1e01fc4ec89e10922031c370907b13c50276006800913a614444eb8493188e05ac0168815261901fe006800913b6005c4ee86790ea6018c4ea8f3d129e01ec3338b3b0906274c3dd84e70a1e276424880c72a72278c4e586ff0d3e01fc2b48971019a429c588804b1aca191425c84b523e23f8c36689cd03e20ecc78285b11322027421d81af023e053c0a5824d04e50276004800d0be6023404e874f0862)) (q (ReplayFast.packedGroup 6 0x3400484e500f600144ef848d002e02744b88b8300fa274c287848720ee27644f080e313ba031c06889e3030a06543e485ed1975038e00680090a1e276400b85bb013a25c45c189d309f619843ef8f872b5e375c6c189c9030a46a42e889cf0526039c6dc40ad801a0024272807b000a277c2468497002e02744b88b8313a61e4c049850f090e16ec83b849513c21ec43cd89dd13c6198497795af0dfe3bfc34c8d830c8e26448d48277139e07cc6334093801a0024272800513be123400b809d12e22e0c03e89d30a22275c23e849d155a203c04989dd053e02a46ea846881271c1427d86612c321d9c39b86ef1baa1a0c0834005801a002400b809d12e22e0c4e987150216038c4ee84fb012602b44a784e5004e2ab4407810d0a2200143c987a10f5a278c6f789e0821b0034004807b013a25c400b89d31f0e376c4e4899105264f72002c00d001202b44a784e50216009c55688ff101e225c43c807b0126038c4ee8715091a005c04e8971170601f44e9851113ae0e64051847d063e0ce419689cd139e032c0798cc51be606140e391a90002001c0028b1d15a244d44c8808d1b86016c13b8449088a272c4f086e913921a6c10285b31fa20bf413788b713a20b44119813906fd02b600680090126005c07189dd09f602744b889d3049e0744021851113ae489c76991fd0daa4e5c4e489e11322225c1da867f0f5a16cc60f4093801a002400b80e313ba13ec085809d12e22e0c4e9802d0066253c032824f03a22fbc056851113ae489c76982b323fa27244f0809313220ed43d685b325860c7c5d440e3801a002404e897100fa005c4e987b701c600b4019894f049e074428889d728620c7c19688d5139d038e006800913a61edc271810b091a02744b8807d002e32d455688ff2cb2338c4e589c901c6253c1528bee81c7003400484e30216123465a8aad11fe274c3db8017053e038c93085c113c1042e004856b0aee276428789d681c7003400489d3053e01ec271848d002e02744b88b8300fa32d40e48c8d155a189c33c868f101e2b444f089e31baa06143e18146813b0034004801713a602744ef80e309fa13ec27a894f13ba275403d8033091a05f2071c00d001203fc4e9809d2916277c03e801701c62764288849101c215bc08c95a113c6042c4ea810d2206441c0c88991289e1f343e189dd2b5a2782086c00d0012042c4ea80ff01c6144408c809d13be27642b789d3291601f441292dd19a61edc3d68ac313ba2784aa6894e8217003400480ff01c6144408c8487013a277c4ec856f01c2274ca45807d002e2e7c5c48481129e00040d390ed104a20a456e8bff261a471c4ee8dc313c1038e006800901fe274c04e948b13be01f400b850f13ae1b542bd80e30322036c01b89d51d2a120c2c48b8913ba253c2758f6c806f123423e80371a6e127a071c00d0012038c4c8809d13be143c4eb857b0daa03fc4e9948b00fa005c2f58db11b8227543c9959081c70034004809d13be143c4eb857b0daa03fc4e9948b00fa005c2938ead13aa20a474a8bff286a277204ec00d0012005c4e98b3d01c61444086809d033a06446fe8990813b0034004809d129e043400b80e312de275401b807d091a275c2bc847d093e2ab447f8cd3104a22545a08511167a274c08e89dd09c6048419589cf0246021406d953f0216278c05d87c9022d048e006800900fa005c4e985eb288603d46d78793151e272a090c00d0012043400b80e312de275401b807d091a275c2bc847d093e334c4128511167a274c75681111322036c6fe411d809249e406d91c4813b0034004810d002e038c4b789d5006e01f424689d70af211f424f8aad101e274c03d84e5034e2b4498682770526277404e8d80821b0034004801701c625bc4ea803700fa12344eb857908fa127c556880f13a613f427d894f02422772071c00d0012005c4e9850f090e16ec4ec91b5139a0cdc08684df09fa13d4071894e821b003400480170b76121c59e80ff13a604640868185033a06440d395af1ede184c4c8894f01a601bc7818d9502921a2c0b7825100cd04660048487002e00b49df8b8b13a90436006800913a6005c24385bb236a273419b850f13b203842488b3d00fa04342b69303104a334c5618cb519da253c271862b0c5e277467487df022f30c44c8410d8012003400b84870b7646d44e6850f13b203842488513167a03fc03e89d313aa3cf43338d7d0962253c32286410c7a0004001807b1eee476461786770d9a27841d980d113ba1f7c2d08f872b5e357c1b889c9059209dc18181e704c204343fe88e703fa11fc447883a821b003400489d3066e276407080ff002e2094436888712820b8c226899105a20fb40da80f906390346275944880fb0034004801713a6192403e864b0c9a277c4ea8b3d09ea120c79e896f16f212c44a785bb12e200b400181a7053e46d49868c2f139a2b744f0833727dd01f600680090c3e1884324801713a6277427d80d10a22275c74a89d50ca2277c93c858b0fbe1c1418f8737021a25c49df857900fa0d3c4e780df022e16ac2e195471321045e0068009002e274c4878611030a17442f485eb022259744f1407d801a002400b85111d2a27544eb857909f6274c4e686ef017a3b4c2e08bf3030a18444f1811300fa17aa086c00d001219244ee801701a2) (ReplayFast.packedGroup 6 0x2a5c423889508fa1954246849700f604145688e3700b2061451380a31d9e44a47a788d1043e1e4c0f989eb1402077c0f28a150216063c0cb818912fa292c4cd80cb0b8637d2085c009001a1c440c2809501ea075421a834d063a015ca7282eb1aca005452584bb121d028e0068005006238dc5138711030a14ec03d831f068e25f407990290b1a292c0cb81a3013a1fdc10c80ed03c62074402805e813b001400681f303ee37445004091800a00ec32a848d00620a6404e880f155a2afc65a849d0a2e024204ec005013a0a64288853b0076195403d80311baa541c04d80f1030a06840518b830bd611a48148cbb0a1a267c18f8793101236ec02f84fb03c6537c53240a3800a002414c803b2a0e06b40188dd50a2219542468a6314f21b542bb8343014634bc85a87930f4207e48708a7714fa28bc34d81078bde3b6204ec0050532144401d8031013a203c6ea9507030a06840d3896d131226041a180a30f261edc4c38107035a2612083c5eb0b86384a04ec0050caa12345568abf196a1274a0e80918c5e299c1a18aa88077001401d809d0a22028414c809114ce297424992f50b12041c4c4880f0682069c3f7924b26fe28cc2f5939c8123001414c851100f600c408a92f514aa02440028b8325ea194c1a1880f02162afc52d902b2c6e3d3c9b784fb1452285c4f68a030e2203cc1a68687054e45648148aa70c6e04663058560822b00143298343053214440188117101e04543f78abf1d2a087452a941712fd045e002829900f600c404f8107034e25fa08ac0050ca60d0c14c8031101e1fbc55f821d004a042c5329095130d042e00283430f6e03ea083c005053201ec0188dd5013e36c40d081a712d90286002800d0a22006c5278a450daa124c27a92f52b0225f4526857b068e0a74a99958f0f261e745288bf714a502760068005007600c42878107013a29245278a45290e120427a897d0002000c1a3856f1eee2c5c36680a1149a3e1c4f581e32b1a0a3c74588470f263a6c6e740a1800a0034366856f01c20d1c248807b00620a74a99958f06260e7c397879314a2294c5008a270ebe1a7c21b8394813b0014083803b0b76121c2878031053202741a1810b14ae01544bf906f0d9a028452d87b72c724a9a050c0050076041c04e810b00aa25fc0188f871bb627b44ce81e30342016c050410b800a0d0c14c85bb090e143c0189487090213d40008003098e2c5c33b86cd0216260c08689871f0e370c4b987011315043600283430f6e454a085c00506860a6403d8031034e027c40787ef157e440c64b409d800a0a640838487007601ec0188a5d290e1654240898900060d040d3809f101e2afcb1b8f4f144227dc8008f870139041e0068005090e144c287803b00f600c4329864f0c3a188c5278a7114ba29fc14c8491290e12047c389890002000c4fb8341034e03846e18b17013e57fc54286eb101e2b740fb83b705be1fbc4438b05022237fc22b805b0a7a030c3cd8b2901c7205c044c8a10d2d00ee002803b0a1e022407186530c9e29c452e8a7914fe4f34652898881130034002803b0a1e00c45248a4b149e2914083810b194a25f407083472a260222085c00d000a143c524856700f600c408a8a4d102a1aea083c00d000a143c524856700620614a728b97009603346528127149a0c7c14e87b50cb1038e004800d0076121c0718a7914b2041c0c281a1032a069c4d1898501a601bc2e49233172e012c22f8127002a03bc1b94107800a0d0c2878a6d053201ec018809f101e1fbcb0291030f6e26146528a7681c7001414c84870a1e01ec01881ad013e203c55f9637012629c452e8a21279a035c4c48b97194a3bf404eca7f01a22a12049c005053200c403d81ad013e2b74443881515ca203c55f834318221ee4a898f4f043e115c07d8a0713e2077c1d28a6f00e21a1c9c3403b801a001403d803100fa00ec52a8a5d148a29642b98299035a51e440a809e807700140068511006200ec5cb85f90096024c00d8a4b149e29342b9829d0f6a196458990e5063e03c46f88a148127001401d804b0bf22e5c288807b00620a640498a7914ee0d0c3db80fb1baa027c07881850342047c06289a28127001414c8031035a333c0498a671d0a29fa049c005102a0d0c3dc8fef01f6299201dc00d000a00c401d8985131225f44c081ad0686509c14c9514807700140068511006200ec00d8a4b149e5394a6a834728764924b3a8a4d14a2280433184f71cee007c529946f144d00ee002807b00620a641a081a7013e203c3f78abf1996009484a8a670076298a03ec00d000a144432486530c9e293c52e8a7914fe06b427b85f91376262451983412cea007c5064033800a0d0414c84e527d1005e343943c800b002400b809d12e200144ea948725ea1442002c00d0012005c04e8971170601f44e9800513be024c0168033129e13f412781d117de14444eb8f8326ba09dc382912723fa27844e686ef13c6264436d83b10f3616cc06389dd09c619e464c8cb881270034004800513be005c04e8971170601f44e98093129e13f412781d100862fbc28889d71f064d7413b8705224e278437789e30f3602b44ee80c78cc232c2056c48d09c6038a049c00d001200144ef848d00fa005c4e984e5015a031c4eb80930fbe1f244ee89e3053e038e34792ec818f))) (q (q (ReplayFast.packedGroup 6 0x8c01f8091194a026c10a8025013a198459d84f729a64a1c31e864509122b74443880d18f62cac40586a30e2a02542dd87df1f0e186c30886c90ba20b2440080c1164a06d40b2899313521e6caf840c18d2e23cc47088c3117e250c2da80c113f21ef47d540c1800a07941d9875b089a0b8c1bd874881270014018829900f6027c4078abf00ae008c01f8091194a026c10a8025013a198459d84f729a64a1c31e848915ba221c3f7880b0d46143c4bb8a1b14464f348768109143a14f47c3893b1002279c33b83b71a4e024c3cd80e30185026e00283410135027600281f7230a085404dc33512ed0246002902b0a1e1254514805f140607dc8c2821512fe0cd42cf94f3142d017e33092ac807f001414c803100f6027c4078abf20562ab42878023092e123432a8ad1196a00fc24a862f0ac62aa410c834103e607dc02f8a2d12f2284c6e294250935017e330870729e6191c34d89fc80af0014011807b0062144400d87050532015c52a848d0caa017c5328091013e2b44407862f155a2afc5548219196a40ac18f81f303ee00942b18a2b140a44740ea8b2514d5024600d81ad0342069c531899f25de260202fc00500ae295432a848d0a2214ec45588c900360a6401187150062017c0c281ad034206540d38a630b0e267c2f58981167a431c2e193711b122ab454b831f0f2623fca06405f800a015c52a8655091a144429d88ab1192006c14c80230e2a01ec018809f15a2203c40a86270c5e2ab455f8907155232d458383412935015e006800500360a64288802300f600c4241849312de488c33390a714c62994a7289810f76027c01dc34101f5008e0048005012a00ec24686550122143c02b8299004629c4ad2898900be431c17c8aad152e28cc40788472a0e00fc0d681a1144229e44d3834d0b32026a02fc0050076024402b80230caa143c53895a513120a64246807b0062158c2b28a7900be0c7c19a8329144228cc81a8a850136269c0d083b901a22b4453f86271f0e024c4fb409b8b76033403781c71e7e48cc81483cd0e05024e00281e30062068499e405f800a00ec0488057004619542878a712b4a262414c807b00621ffc02f8f871bb627dc4d381e3034249ca02fc005001207e451981f7141a143c5388497092a29fc33a8459185a2a1a011c0050532144c287807b00620d0c0498245004615acaf2850d1f0e202453787b701f61aec9d581a100bd008e002834305321954246807b0062431c8c58d2f0046042c556862d03ee06843db87a1101e48ec04d805f1006228445486970a8a3012049c0050a1e1954049834305321234018809d2bca59444f9409d800a143c08a80ff06860a6424385130caa123403d80310b7641bc04e86cd023a462c554856b108e210428689f114362f6c5958819192a541c04d813f0181047645c8004822b00141a182990caa123401881150066462c0f18972822b15ac2c18982813b00142dd850f0caa024c1a18299090e144c03d803120de40d4366809d0f5a042c2b588a913e2232c7a78b45076e19fc2da8f40821700142468ed50c5e462a04ec005091a29cc4fc856b2ca1015e002800d0122143c01d8655091a125c01880951492293c2b590c719a62ab454b880f108e0274525810b0f26045450a805713d6078cac6828f1e9e24bc4be95070e3600942cc8185197a153202bc009001a035c2438f8700e207bc52680150f52015c81a8a50822b00140068009013a292c01d8655091a293c048850f149215ac8638a97108e334c48f87f5112a125c24a807b00620cf40f28cd103c22bac00889eb1f0e19d2085c005001a024404e8a4b0b7600ec32a848d149e143c524856b218e2a5c4238cd3123e20940188d17142a035c0858a51206a25f41a3958d1e1e27ac0c2819b26be266a085c0050012003452780910a1e292401d8655091a15ac8638cd3123e2bec513809d14961fd444a8497092a01ec01886cf197e43ac37886f30a9600441a38a530cea18cc4be8f871bb6425c4f58cc713350276004800d000a00ec32a848d149e02442878a490ad6431c54b884719a6247c46e8031012a174c1bc8a27077e25f4066810b00524ac468b85ff030a068c0778a150b56266c1a6806f246638ac1f08a5113d632fc0f1892f0de20272085c005001a19542878a490ad6174c602868d0bee12348638a97108e2ab4407807b00621e4c3d5879f14a2294c2e380a314020a0ca8b86312b8e026c0c2899b026e2852051c70d040a10dc3c4878f0e9617cc8c84091801a001401d86550062144429d80910036293c36a847d272e15dc44b8cd3152e247c42380a304ee0a74141828f149a28044f586870d36041445a810b1496045436186390c6a04743d58a510d022a944768a15117647a208ec005001a042c52580a305062804018939719a623742bb969124f60c7c513902103a90456002800d012200ec288801b149e042c52580a3051e27ac1418a0104ee00c49cb8cd3123e15dc36a879316be084cb48927b1a2e25f4378831f144e28540798205154a0c6c21b87e88217001400680a3051e27ac14e8a4d0d0e0a0c5008277006213ec55391590f2618d431b969124f60c7c1a38a2712fa03cc5c1811920510416002800d00e21a1c13b81df0422079412f8ecf142a0f8c3c98a51154e1eac27d8a4a814700140068031272e) (ReplayFast.packedGroup 6 0x1954ab18aad101e11f4246807b15a259cc4948185149600ce2f58b3d0fbe32ea014c005001a009c2898511004601ec018829d0c9e00a4513803312fa00fc35d80a9101e20545228abf120e124c4b786670946292c50088c7185a294a01fc005001a25f4327829d0a261444018818529ca063c52585eb167a25bc65d8a450f261f240568a5280670014006829d0a2614442c9962101e60d6c5229029030a02a2014c005001a0a7401385130a22008c03d803103f200a4525896f148a123423e80a92ab653ec4be80e508d100a6006800503f2193c14e8027005225f4a72857526f500a6006800503f2193c14e80270a261444011807b0b265884522848d08fa02a42b894fb030a34bc06c831f2051009e0068005004601ec01880570a1e121c0198a490922009c526829d0c9e00a45258093019a167c01f8c2f144e29440fc80eb2662383a049c005001a193c14e807b006225f4a728ca7118e15a487e8a4514a62c5418f8b3b0f262cba01fc00d000a00cc0148a4b004e2934327829d00ae121c011807b006203342cf8c2f14a2383c4828bdb013e263c0c28f3a805300140068033004e2934327829d00ae143c5248487004601ec0188095167a16ec7f18a15005225f4a439077148a294433c803f144e1c1c1ad80930d76202c40a840d120e28043568a93040a1a34347879314a610bc21b85ed062a1e240468ac681270014006850f1492121c59e85bb1fc6285401f8a2706b61c1ca438a45019a0794248807b030a3cec7c280e70312000487f899b140248cc0a48205026610ac1c38314807f0014248807b00622332014c005001a00cc02b848700462cf42dd8fe3142a07940138a4d0c9e0a742878a49092201ec01892050676291455484f5108e2afc5ed9551013e24a4529818518ed009e0028009001a015c287803314921244243802300f600c404a8661004e292c59e85bb09f61f7c7c386112b5e3f8ca6980e313d604742e88185142a294404f8b290cfe0ef4405880d0d1a21446af8249048e0b2402d82331336071c0da897d01ce3b040468c7303e64b52013c00d000a008c33080570a1e00cc524849100f600c401485630b36167c522849512fa009c07082dd112a1fd40084029801a001402b850f00662924248802300f600c401f8a1503ca00a40c294e5032e03346528f3b148a289c32a81f901d6437a014c00d000a015c28780331492174c0118661092201ec01880290f26024c41280e3013e203c556811512fa329452286551b890456002833b05c9038e002800d04ee0a0c6af869b1401024e00280230cc201ec0188add114e21a404f4029801a001402b850f006629240148a45194a25f419d95bc807f003400280570a1e00cc52485d300461984248848700f600c47f194f30b5612d42e48c65144e266c3c981f901d6068c5734033800a015c243850f004601ec0188299007e024c37280d723b200cc5378a7701824f340d68a31130e027c383834f0b3e205439d8fe315ca1e4c2d58d6e8067001424380230dca035c8ec807b0062193c019859f1dea3f8c61780e3134629ec0d080d080670014327848700461b9406b91d900f600c40198fe3185e038c4c28a7b034e0342071c005096a130c32780310f762efa019c0050c9e143c01885630b36038c019809d2946260a071c00500f600c452b95f914b1024e00282990a1e008c03d80310126027c406880f102a2b7459587ef157e241c443902b01c6284c50f87070c9e03442518cb9144627f451282050d3e1efc21b878f0f121d2c16d831d062a0c7c1ad80fb01f21eec2f68a1c81c7001414c80312056121c28781e5066a58dc10a86490c9e195430f81f303ee282c5188a5b0e0e2cec0718c2f15020ecc226845705c60fb43c9879b0f660b4418e8d83150629dc07c869f2ca9038e002850f14de00c405b80cd22b6261a049c0050532121c0118031035a06840d3809d0126261c4b6897701a6030c617898a81270014018807b00460a640c281ad032a069c049809d090e143c0668f3b20ee038c0608a1b14e6030c53740e3800a0a640188a351462284c061c0050cf22fea060c00509220a6403d8031065207e407595fe8127001404e850f14da28744c28a770922033479d864f119a28ba01fc057004600fc0c281ad034206540d38091012602762cb859f1309024e0118d99000a143c0118a6d143a261419a80cd194a3cec52c8a2f0caa07e43ff4091890e1b9406b91d9130a3bdc4d1403f800a0a6402b84870a1e008c03d8031013e203c55f902b007e024459d8ca5012628b44bc93cd013a28bc2dd8fe281270014011866100ae00c414c807b013e203c55f803f01222cec27b94d3250e18f43208645194a2b74443880d1656143ca79809b01260794b1b861f013a262c1d9844d08ae0b8c1f6879b0f660b444c68985063a03e484b409d800a024c02b803100460a6403d809f101e2afc01f8091194a026c3308b3b09ee534c56e8887013a17dca029592813b001414c803100f6027c40787ef157e015c011803f0122329404d8215004a024cabe90ed2c6e187c30e809d0cc22cec27b94d3250e122456e8887101a31ec595880b0d46121c2878715018629b453d89a30a7a0ecc2e480731002113422b87790181030e0028009001a0a64018807b013e203c55f80932c6e187c30e81e500ae)) (q (ReplayFast.packedGroup 6 0x558c65a849d12be158c317850f0b762584ad78e8912cd00ee0028655091a00e433c87b125b22e3c482862f2c59009e00280230042257432a803909f6009c4a88f870d0e14444af956300a62a5c4a48847170640ac9b7963712ae254c4aa871101e60a9c8ac80cb154e18dc08c8cc4804f0014004800d004600844ae8655007209141db8f4f1872211c64387ad0f362a5c41a888712ce25acab1844d0cc21bfc34c8eff12be0fb4164850f04d2258424a85d10bda30b404280e912ad0086004800d000a008c241802700762e7c27a80ab12be143c2dd9487090225844a4802d000212441a080e11eee19dc05489650cc6370c4938f8712d21914320863d12a20a340f183b71d12259c8da87df0b4256bc4aa83710c22357c0c285d105920984086821500420454443888910aa229c66188350492250402e894b100606d4450953f0d2d04560028969076e0a344a483411a4e11343cd83ed12d61e2484b874f011a03e41c9831c821b00140c281e3051a0d044238841190e330c428888712823edc226894b04660fb40da808d04e902a60028027004600ec5cf80ab12be12040018b170d9a13d40008f770cee00b428789610b76120c14d864f021a259c8da8c2f12aa030c4b4403b800a009c241802300762cec79e895f12c6143c4b080a90536193c07d8949019a012c5bc8c2f1aca12d44b481df1fc6383c4aa88ff066a4aea07dc0050f76193c2e985690356211430340a9800a008c01d8f3d12c6009c4af850f12c2174c3338b3b0906125c3be8965096204c4a69802d068215a40d58f0f12d220a43d98c3e807700140138497004600ec04980a912be259c4b2850f0ca60d0c3dc813112c200d40d5931c8153001401384830156158c5cb80e30a1e14ac0548a7f131229c4aa6806b006a0d040d58f0f150a3cac4fb40e38a221a1453240a9800a0d0c32980ab172e158c0238065092e008c3be84830a5614c400a81df015220a44248aa915d609dc14693f1030a3424068c98700d625ca054c0050f720d0c329806517fe2f34367809f1e1206940d58c27130e3a1c4c5409f8a1e29bcaa68a7281270014241896314c629e453b80650156011c7ba954d0a1e0d0c2958531130a29ec536806b002a00d44f981df2abd00ee01380230076258c531807b94f21edc02b403b800a193c14d80230f7600ec288805712c2259c24885d3068656e483885670cb2499457b894912aa4edc0168957172e03bc6f94057800a193c14d848300ca02ac27c80471eea14ac29884c7002a19dc0ef8a9311fe2afc55483410686262201dc0050536009c011850f0926299c4af83432346439c2b18981006a1962013c0050046144c288802721ce58840258b970bf24bd44b1896712ca15cc3dc834324ca0a6c9d79439041a252c07881851ae1009e00285130a22124c2418023004e25240328f3d25e2468c02284f90d0a26244c285630c92261c1a187b724ca14fc14d8bd32159009e00285130a22008c01a83410052009c3f78abf123600ec740922312c625942ba81ab0c9e39c4846403b800a008c01480350a26144401d8005068200d414d864f042a2aa4012862d213250d40d58a78805300141a080350a2614444b78e9525e2259c4b286d50af642d2013c005006a144c28880230052009c01dc0570d0a258ca368966804f001414d8005068200d401381ab0075015e002803514fe51b453b4027800a0d0401a8027007729e436a857b2769009e002864f11fe236ca6a80268053001447f88db0a2614440118e812446258c4b2857503560a6c32780278f763e6a011c005006201ec01180270a2614440148299012600ec911962100ae069c0548e7480af00144c389850c9e3a1201dc005012600ec02b80290532009c2898511004601ec0188a59035a26ec04f8a29101e2054054816b12fe351452d4093800a00ec02b80290532008c01385130a221c1403d8031167a25bc049809f101e205455f8907205628a4054897f1b06351407986490c6e296c6c58cb914c102a60028abf0fde0a640188341212a009410a4093830a065401f403b800a015c01480270a261444011807b006200ecb10809314b21f7c3ea8a5b14be193c0fa80d08127001401180270a26144401d96210f26015c014829900f600c40d6809f2aca20542ec816b14c21f1c52d403b800a1e4c02b80290532009c2898511004601ec018803b012606b44dd93a32aca25e44bf85d10bb6124c59d939c8127001402b80290532009c2898511004601ec018898514b20d040d39223013e03ec53b403b800a1e4c02b80290532009c2898511004600c44b787df022e296c01d897e80af00140148299004e144c288802300f600c4246865508fa558c5688aad152e06140d681a1032a069c47f88472c6e015c234803f0fbe1f544c392d91315015e50e89a3130a0d9c2c992c4807f2cf43024029801a001401385130a22008c0188029149a19849118a450caa558c54b8847007e015c0b18d4501c60c7c51381f90429015e002800d0062009c2898511004600a45269223148a1954ab18cd311ba1f7c3e987c7149629445298571201d00fe002800d0062009c2898511004600a45269223148a1954ab18cd311ba19844be8579007e038c3c987df0f8e292c52994e5201500fe002800d0062009c2898511004600a45269223148a) (q (ReplayFast.packedGroup 6 0x1f7cad7866100ef01dc30894d122aa17d429a80a51dfd02262b18051004e0224067856d0122030e53c824f1311024600280510caa123401c84870186035c3728fe31dfa02448ec85ab14f60ee433c87b125b2241447e8a9718f632b424e40c3800a0a6c0288039090e009c07e824f019a287461780c314f503f6002829b00a219542468039090e009c032898512ee13f47bb80c32c6e262c4238841185e1a2454b8b2b016e25cc24e862b19290226002829b0ac6014432a84870a1e009c536824f09fa16ec4c1834102ba00ec8da8a73143630bc2de81e5016e0614a6880db16a101460028655091a00e4243850f004e019401085f700a2158c2b2857f0102260c0668043185e005453987b300c629bc14d8e0f0cf2030c48288fd14362a5c63d81ef1fc612744f885ab0c5623e2031c009090e01940668043002a143c3308077002e14cc0f88eef16de06dc7964051800a195424680390a26009c250889519a62ab454b891f11fe211c08b805106861ee432e966922fe18b43678b071a16027c2e99137100202244654051800a195401c848d09422a5c4238cd3104a0084287849500a2018c07e8341260a04448c28f0f14de037c503805f145903f6002806300a2195401c848d09422ab447f8cd311ba121c287802700ca03f44c180cd0b3e010c617801514e61ecc96c86bf14de16ac03b40fd800a018c0288655007212342508cd311ba009c2e992b90c021eec3d985ab01fa261caa6898a81fb121c03280cd0b3e010c617801500ee2a02031c00500a2195401c848d094200842878495004e06140d281ab0332018c08687bb0f662e7407e40638a1e26840318982821b00140cc81ab034a061402881170caa00e424684a1152e211c55688ff19a6237444a80210a1e125428980270ba617fc2d580fd0536383c583902b0b7218a446582191176009437d8b0081fb001454b8847112a123401c848700ca04340fc902b01d609dc14687f701a201d48544051800a045c32a8039091a128454b884719a62374287802700422a1c538812125724edc0d2818501fa0142090c7bb0f6629fcaa68a8480a30024002848700ca26240668043002a143c5388039092a269c2e4923702920484028829b0ec219d48158a0d023330b45194117800a195401c848d09422a5c4238aad11fe334c48f88dd0042143c24a8513004e17643d390110bfe06140d281ab033216ac08c85b9119622a402e8117024604340904123a236001208cc0050caa143c96c8119021a04841a186cf2cd10486243806514fe26244d380cd008648dc0a480510029045e002834315fd043608b810c8233001401c902b00ba09dc53791cb1305045e00286550072121c08a898701a2017c14681e3263625d208ac0cd0b3e3cea086c99900c625e202ec0050072045a013c0050042008c4ae8039004e258c02e827705360a34140896512a2254c343869b021a255c08a86610d8635ec3e9896b12d2041c4af850f12c2159408bc0eb1721041e00286550072041a08ac0050012008c08689570652009c4b1802112ba00e44b383790f722584767850f12bd0436002802300ba0a6c4b2828d12a21a1c140895304ee009c4b1802112ba19542468039021a259c1a1857d0f7212847678cd312be247c2878d1d12c2152c847410d800a1a6c011895d0caa00e4330805f0d8635ec24a87d312d6143c4b4895f020f16b4ab18571155e3ff202ec0050046009c4b1802112ba1954246803900ba14444b0856509422a5c423902b2c6e255c4aa81070f721e9c4b3896b069e4f1c3dd8964820f001402e8511004600844ae80390caa1234013896312c215942508a97108e58dc4aa80d72056255c66988dd0ba64ae49db80fd0bfe06140d289490b56252c1a680ef246642241f0859f12a2259c1a18f4e80bb0014011802712c600844ae86550072143c4af847d2ac615c4b21889719a62a5caf0896711ba211c4aa902b12ae0d3c02e896501d225a43d986db0b5a0264aa288b7030a252405b935a81d31984a35405d800a008c010895d00721954287895f2ac62a5c423902b12ae2ab447f802712c615c423e964312ce383c906947f1972128c4b4868d12d6254c3df8106804f0014011802112ba195401c802712d201744b2829b01d214444af9563155a2a5c47f88471972128c815896b12a6255c3e185e9129903a6002802300ba259414d802712d21704010895d091a143c2438961019e259c83b91b5129248144aa40cf800a0a6c01c83430f6e15ac085405d801200340028023004e25a4010895d091a00e427d86830fb22a9c13b805d0a1e3e1c4b089510592078c34d86c10cc2259c1a1948c80bb0014011802712d21a0c27d87d9154e09dc2e0802112ba195401c851112be243c23e9563030a2a5c0298847129240ac5c189570c2235142f4896712d60d0c36a87a1232d009e00280230042257432a80cf004e09dc14d828d12ca254427d8f870d0e257c6c08aa708fa1b6c02e40cf800a008c010895d0caa123401c8341066a0d0c4a4895512ce02a44b292d9120a2a5cab1849d12be11ec2dd80ce81535864a128510804f0014011802112ba195401c803b12ca13ec0138a97108e2aa47a7936f0c5a18bc4a889531f0e1a1c153895f1b022a9c02ed37312cd009e00280230042257401d8965004e061432a848d0072) (ReplayFast.packedGroup 6 0x198401384ff003a195401c80510a2201b403b82b30d361b2436287930fa61a1c04c81990176260453489ef068230e205dc0050caa00e4ab18aaf2871026615981b10fcd01de002802700a21444036801d0caa01dc5ae80bb140a25d450781ab013102ee002801d0caa123401c80510a220a040fb80a71302262c2b881c5013234bc4c6819906521f1c2f78d3f12f1029e00281f705021954246834126a101de002801d0caa1234028809b00ee2604502857f050258f203bc0050136007432a80392ac615c46698a97104a211c9b789fd12ea02f40d5811280db164c07d4021941e2fcc508401d800a014428880270042008c52a807714ba03240538a5b0efa1984067897f0622013c4ce91ff14b215d40d5806d142e1b7c05e9163003a20944f68c870d0e45648c28a0280db0014010802700a2144452a807714ba03240538a5b00461df4027899d16ba297c067831112fe1c142ba81ab0b5a1ecc036821711ba036406f80db190e28a48c2834f001e280a027c005019e0c444bf86610192067405d8a1701d229642ba804f297503a600280c9243a49e44f6834f051a492c51440bb800a033c4bf80bb033a0c4406486df03ca485c1d88cdd10de15d46618a590212036c02440cf800a198406480650b26010c00b89ed051a033c50b83af01f626740748a59009207445f7810d85662b3a074c0e9009f1e9c3d9804e81f717f491540e9800a069459640cf800a198400b89ed051a010c2c980c90e0a5864aa9836726ba29644ce80e90e7a058c0c285af076a297c36687932d2503260028341066a0ca44bf8a171452164c0218f5e814f0014327802100ee29740288a550a22009c0268a590f76029c412886d11ba50e4064804322564d7450b92170b2648ac4ce40c9800a008403b8a5d00a229544bf83110aea3efc0d58e70809b13f459e804d0f261ec43d28a5f1bde2982026c005167a13f4327829b014e20944368887019225fc18880cf133a170c5ad81cb0c261f242f58a6103220132067c00509fa0a6c7bc80bb14be54648c140c9800a13f4021955523fa285c90b899c80ef0014028802114aa1444013865306861b5403b8a5b0f6e029c48f80af24aa2962057c0050ca61b541a187b7014e247ca1a897f00861cac2b1888710da0a6c27e81d123fa267490b8a170196331408f8a2901e2062c6b440a7800a0a6c6438bc5155218a45834077800a01440108a550a22009c27f807714b202443c987ad0f422d6c52f8a61133a17043418ed31efe17a48fc8aa729a227b4308897f0566036c2b180bb16d2280a048c0050daa0d0c03280910a2a15ec4bf81d117de010c769922704ee0acc52f89ed159e19fc1db8469193d024600286d50686194c395891f1242321c661812b13da0afc8858bef133a548c4bf4077800a009c27f83430ca601440108a550f7215cc29f9479124221245bd812b28724d544f6899d057e06c4a9a91cb005a51b44bf4051800a009c010850f090e014452b809114b6553452f80a700ee297432981cf238e247c4908c8716f604ac4f6806b1f0e16ac52c80810ba617fa03bc0050042009c028809114b6029caa68a5f00461df42878a5700ca1984031897f062202bc0648a590b761f7c03b95ae8193174c0a887b30ad206ac7c940af800a009c02880210122296c031831112fe029caa68a5f0a1e295c24385970a56296403587b323ca27b44448fc4814f00141a0834312fe2974031c59f00c5024600280210a1e014452b8487004e0a6c3278091063e0d0419a8343065225fc50b8a5d1452093c06680430b3e02bc52c80c91fc630bc2f0899d0b5631d452f4091800a193c14d80210a1e014452b8487004e01940488a590f7603ec4bf80cd008600540ef8aa91092241c5ff8e0f160e297c31290eb1b262972048c0050c9e0a6c010850f00a2295c013824f12fe00d49e08a61011229742b787b70cb10226002850f14ae093c4bf80e10b76121c59e91b50f9230c450b8b21133a07940c280b916a1014600280210a1e12540138039091a195402880890942334c5568a97104a247c47f8847021a033c092809106823c3c8c2812b030a064404e829b25b239bcb1b8793164229ec4f980a71439027653b8a0b13ea13f43b782a501650246002802700721954028848d0112128454b8847019e049404e8091014a29da092c0050d4604941a0809d014a018c4c24125800a198427f86a326de04ac08c82b30d361b2436287df0d0e27ca08cc1771411033e00280270042143c24a80390caa0144044848d0942334c48f8aad11fe2a5c423810d104a033c08c83430cba471c09581372a9a0494507413780ca29dc54089f509fa1a247bb412bac8a0012092c0652a9a0acc53d8bef0116262c0c88f0e8233001403280c314f229fc1a08f0f230a06440458a0c819f0024002865500720084351829b0946048c06786752056283408c8a86821b0014287806514da093c27e8f77130619dc1a09185140e04345388117013e1edc58341178f5a381a086c0050b76121c2878b3d1fc6286c0f2941f25ae28b402f8a6e8113001402886550072121c28780270ac6022407e8a6d14de093c2dd8f87130627c41a0815d051a3d3c3ef95af1fc6211c61894d11436330c4d080db128103f62b1856d0ad6030c052898500c629da052c50f00ca093c27e85bb130e))))) (q (q (q (ReplayFast.packedGroup 6 0x144288802709fa014c1a1803d008607445c191fd00d21edcb1c803b2292221c534899f0b8231fc3e1901326ea29aa034c005004e13f401e80510a22010c8fe8bef00a60d0c05e801d0caa123401c806903c604ac8c58c870aee221c532899f23f20acc1da8a6b140a1e841ff844e80d303ec013803d03a2014c00e80510a2227d44f78ed300d21eb44fc40fb807a2e0c0138bef03a2010c02984fd003a01442888065057e50a453294430f2601a201ec005007a014c1a180bd003a195401c8051004e260423e80690aee3844af087b70f5a078c4bb898713162b4c4b9403d800a014c1a180bd003a1954246803900a21444013803d0b061284697918b0216334c0fb802503c61e4c412910701d22d6c4c982a51329014e00280bd00ce007432a803900a214440138a672ac62a5c42396372056288451980fb1312014c8c28185032228343b78da281f7010c5c18f5e817b0014033801d00a2009c13b829b051a02f45f780fb14ce29fc4fb898922160d04afe89a681f7001413b8027017a2fbc140828d0536007432a848d00720144032834301d23b3c53289ef140a2604885808b0b06267c06d84a11536441a074c00506862fbc27e85110f261eb45ad80c5154e1a1c34189f8818b001453289872bfa269205ec0050536019c00e8051017a29fc5328a770f7201a205ec00505020a3413b8067004e13fc0368793154e1a1c4f987b913ed01b6033801d013201a40368a0c81330014033801d0caa123401c805114c6299c2be84a119a62ab448f88ff073237b2036c00500ce007432a8039004e558c66988dd00d229e405d857101324ebc4d34069800a11f432a83430daa465a033c005003a195401c80510a22009c034806d04ee0a6c146828100ee558c44a8b4100ce29dc4f980bd1411019e00284fd167a2fbc0568987141627d41a0947b2bfa2a0c4d285c30396019c309809d00ea174406d9360815b198490e87df1abe1a6c4f2407794c6299490e89ee80db001400e8655091a00e403b834100da241447f8a97157e58ec24e406d800a009c028806900da298c27e8511015a53440248f8314ca4b6453440ad800a009c028801d00721954036806914c601dc056834109fa123428880852d02036c51595ff069e07dc93c8a0514ca51ec0918a6a815b001459e84fd0a222864b1b8847109220d448380ad0b823dbc3ea861129a217a404280db2a7e29aa056c005167a144438286ef14d2031c96c8a6480ef0014028806900da298c59e85110a7622ac4648715003a123401c80271302161c02180772aaa462c0f28a1880db0014034801d0caa00e40288511004e558c5568a9711fe211cb1b902b015a01b42c98043018a074450e8f5f145d03169ae8a1d27ce284a056c005003a00e432a9563152e211c815963700d201442888705004e0d04029918519963d3c0c2819103e602b404e84ff009228745178a09069e0752056c005003a00e454b884720561954b1b8aad11fe01a40288511024639bc3c9803f143a28bc53e834f0e1d01b60028069003a195401c80510a22009c4c2897712f213f41a79279130e128c091897528f62632034c005003a195401c80510a2201a40d2806d015a03144c0847d2ac615c42d78cd3152e2ac446e88470ba2135c2ed85d926aa40ac906898d0f2625e44c386990872427a062c0050caa123401c83411f9a15fc6578d2e815b0014028802705360a3414080ad14ca27bc50280bd89fe1984a6440ad800a0a0414d827700da01a40d2801d0caa00e423e95630ae216bc6698ab1104a23742ec9355089639ac4c38975234a2632036c00500d2069400e86550072014428880270b2601b40568277051a02f423e95630ae216bc44b8cd315622cac46e85db26aa4b0c895844b06ce472c90b8a1e817b29944f78661002d02b60368051004e02b43d387b3017a29945358a6909fe3f2205ec00500a214442c98069034a007432a8039004e11f4ab185710b5e578454b8ab1108e176c81592c306ce0d6c50940ad800a01b403481a5003a195401c8051004e02b4ab185712a2102b602185110b26299403b8661002e27bc1da8b0d025501b6002802700860144288859300d2069400e865500720a6c3dd806d00ee00ec90c8a69076228641b380cb0dc649c203bc0050a220cd41948a191ebe28aa036c0050caa123401c847d0ae24bb42d784d7156101a6002801d091a00e40288511004e01a414d87bb260a01b44cf896d0ae2114405d85930c524b0c18f918a80db00143dd829b003a1954246803900a21444013806d0b26010c91592bd018a30ac04280bb063e5a04515406d800a007498287bb0536195401c8051130211f42b88451015a578433c867b131a25dc4c589730b9a1efca764069800a01b400e8655091a00e40288511004e29944d295630ae2334c4128077141602f44c3834100d206ac1ed8111150606c43b780d91ae902f6002801d007219540288a652ac62a5c42388951682144401385932aa648ac6b98a1f010a06642ed80bb01b258dc223815880ef001400e80390caa01445329563152e211c28880270502571c0538a1f2aa6261a036c005003a195401c8051004e1984036899f2ac62a5c4238077132a07dc053942312da005c4c9407780a201b44cf8661004e13fc00e82b30d3642bc36489ab0fa6041c4d4406d800a) (ReplayFast.packedGroup 6 0x740088a4d010e1a6c011895b0566009c5278a4b00d215f4669882511ba02ec912876f0bb6175c4be91cb0bfa06144cd86071fea4ffc3c987ab14a6006c528850f014502ee002800d003a292c0348cd3123e23740138a4f0afa00445268087040a1a6c011895b056613fc3438aa70f26345c50a8ad303de29443f48925086e266c13985b10ede176c2ff4087800a0034011801d12b613fc0138a4f0ca6292c0328a0103ee00ec522803900d215f46698a97123e211ca1189eb057e1a1c55387931a2e28540f783ca8077003400281f7010e120c055804712121a145cb84890a2229244be852b01c201ac0b8827913d50046002800d003a009c52786531496008c4ad87b501a6004450094ff175e0a14482897d0b962a5c05d8a4880230024002800d01a6029c00e8a4b004e293c3da86a30ca6008c4ad80fb105202f4522867500d215f4669891f1a2e2854008897d068e1cac7a886cf016a27aa008c00d01f6008c00e895b00ca010c1a680110ede5982008c005001a008c00e895b008629140348cd311ba22542468039010a00ec2888a49092a43540088418817b00340028065017903ee0068023003a256c03287f515ca01a452280ab27e24d142b18185203e1dba069c00d000a029c00e8a4b004e293c3da86530046256c03288471092330c54b890700d253fc5228a01017b02ac9a28563172e1dbc2eb897c814f0014006801d1496009c52787b50ca6008c4ad8277014e212448394ff0d66280433d82a513d5029e002800d04ee00745258027149e1ed4329802312b6029c4f582a5140253fc2e58baf120a29244be8a970177439c0348a44814f0014006801d1496009c52787b50ca6008c4ad867b1ea22a4c1a3890512fa2a5c0348a45172e02aa013c005001a0074525802312b63cf452280390caa01a45568a9711fe211c013879300a229343d784a30f4629445008a530dfe1a7c05382a513d63d4468a831f03e607e451384370f121e3c18d874b0ab609042f9876f2335029e006869f0132289c102843704e609b43c4878f0ede1d2c2f982410ab62a946b54099801a00140fc8d1513d62a947228a1480db1a7c6168437092a155c3c74051800a003479e8a450caa00e427f8661190228040fb942313d60afc8664027801a0074011895b1e7a29145258027149a13fc330805114020acc34d90af0d92294c3e98a51020e006c2878a49092a159402e805f144d0146002800d00a21984011801d12b613fc79e8a4500d22a5c4238cd311ba225432a848d007207dc0f4942313d60afc00b868712fa2a9c08181010f8e402c5294051800a003400e802312b63cf45228069152e211c32a803900ca014450081f7042a508c10d827713d6077c0f2868707962852028c005001a1984011801d12b613fc79e8a4500d22a5c42388950caa00e4159869b215e1b243628a530fa61a1c2ec8a5113d6041c0f1801b04362bac2878a49092a159496d4027800a003400e8a4b0046256c79e8a4500d22a5c4238aad11fe1954a7f8a0100a2009a034c005001a19542468039003a558c65a801b0aca019e2878a4880a30014006801d0046256c79e8a450caa00e418f80510a1e1c1400d956319a6237401d803d144e0cbc191897d142a010c895935c80a30014006831f003a008c4ad8f3d148a195424680390a2229242e98565257212840c28cd311ba17fc2d58051144e0cbc034897c80a30014006801d0046256c79e8a450caa00e42468a490aca128455688ff112a0614288831f00ca1c1c10280510ede045421a897d062a067c19d899b142a034c715923305ae29441f082411c1e09dc1354051801a0814288801d0046256c79e8a45091a0214a10806d086e294a013c005001a0074011895b1e7a291432a848d0072292c7a889eb054a009c2888a49092a174c2b292b90942061444a8cd3155a1fd446e88ff0bfe39bc2d58051144e1c1c102806715d6342c2a6955110020044529868d086e09cc3b785f30f1e1cd4036c707063603e4034c0cd00863e9a033c005001a121c00e802312b63cf45228655091a00e431481e504161aa450a84db1fc61fdc2cf805381c225f2028c0050caa123401c81f901d6086c3fb862909b61aa2013c005001a008c00e895b1ea227ac1528f3d148a195401c850f0e0a006cab1857119a62ab446e88ff004e00ec01e8a2703f2086c31481e50d52285426b8aa50bfe16b4528403d840a075201dc005001a143c00d8411280e25f495e899a804f0034002801d0046256c79e8a4500721954ab18cd3104a009c513834f06b6285409d897c804f0014006801d0046256c79e8a4500721954ab18aad11fe12340fc821b0c5207943548a1509b60d9caad897c803b001401380510a22007401c865500ce02f401d803d14ce29e4ab18aad152e23fc423902b14661c4402980bb00d22834036820503aa29fc18f8e6e80d30014033803d00a2299c01d8a79003a00e432a956319a623742b88027017a2a5c4238053275e269c28880a726de262418f92bc80a700143c987bb0f6629fc54284ff0d063dfc55389f70566078c98d8a0c807b001401d80bd003a195401c8051004e0d0c01e80530f261ee43d68a6314ee29ec23e857709fe3dfc49e8e1080a7001401d80bd003a584c04c403d800a0d0c01d801d00721edc8a480988077001405e801d0072)) (q (ReplayFast.packedGroup 6 0x440518d77014e02944b3876f2a3639a453f84e314b9029e0118011000a017401e8067014e0d0401a8d77090e14ec06980fb1676199c79e84b1017a000c27484eb0532069c6178a772b2653cc3cd8a1d0766348c22b854111122204661893912821e0c4d183f5025e28fa07dc49500be037e00880df09ce138c52c40df8022296c2708a7681a7008c2dd8b3d0c25029e0088435014635dc29d817f0ede029c4b380bd092a257402f84e312c902f60088067000a008c1a08035090e2cec33384b1000630bc4b4879b016a258c2738151035615a44b288290fde2b944428d0d0c06349c05dc94b0b5601cc4a840b5804646fa053c011004613a427284eb014a029c52d8a77167646fa053c0110046017400281a7053213a41a08035090e017c3308495167653cc25894d30002000c5fa8a1d2b260ecc36e879b08ae5a4c44485ab198605244a089a2814b004401184e509d2297453c85bb173e184a051c00500ce014c04cc3412c9d022e002805d00a607e437c83fb061d01a629d8511004600440028069006200e4140853b011602645bc895d049e29642738a5b2a9a018c9138a5f14ba02044f686cf0ca63eb47a74099804600142438035006200e40168281062225fc4a489890156120403286530ac614ac39984c701a203743418f4f131621245ff81168117001401a8039063e0d0c194808b06222622045c02316f2021452e4069807a01740298005004600440fb828104c214ec3c295ff07da0ffc1fb831f066a0d0c288807516f201a40428a5d150e13842f68a78810b008c00880cd16f2167c08a8127008606ea03ac0050022121c1a18341063e262404d898d0dca035c9e391d9130e139c4c24069804600445bc806901de06ec5198a1300862dba034cc59073a0602033c4cb00210176267801080a71324008403d899a0042011c4df00210076643812a802300140068023003a256c00884fd004e291401c806900a6293c02e850f0e0a006c23e803d12fa010c0e88bef2aaa3e0c13b8a150dde29440f28f8d018e293201ec005001a0074011895b0022009c52280390caa0174287801b2ac62a5c4238aad11fe22540298a4f091a13f401e8a0103d2128c06d8049149900f6002800d003a008c4ad8011004e291401c865500ba143c00d9563112a014c527870500ce294c2468075063e0cbc93c8a27149a00f4042942080eb0014006801d0046256c0088027148a0174287801b0af200e432a9563155a23fc6698825112a014c527806714a613f40df80871f062934528868f0f2e398202ec005001a00740298a4f00ce294c011895b0022009c5228655091a00e42888a49092a121c12785bb236a25f450a856d01c2079419d84a100ba22545568a97144e07a44238a011a16017caa88a4c80a70014006801d00ce294c011895b0022009c522803900ea1444524824f00a60e2203ac005001a0074011895b002201a4045806714a6009c5228655091a00e427e850f0036558c76785770daa22543c9923b28861dd43b993f880cf00140068069003a008c4ad8011004e291432a84fd00ce29343e68051149e022c03a850f1dae510c8fc801b030a25f42bb80db006d01d6002800d003a008c4ad801100d2019c0288a4f011629343e68027148a1954246803909fa1444524824f0b7615ac4be861b09422a6c0df4051801a001452687cd004e29142468eff013201441598511149220fc50080a501c207a2033c00d000a01a400e802312b600440138a4500ce293c04c85111492121c12785bb236a25f450a856d067601d204cc00d000a1f240138a4509fa143ca3d91272886006c500897d010a036c8a24067801a01a400e802312b600440138a45011601d42bb856b00ce006a03ac005001a0074011895b0022009c5228655091a00e4250889519a62ab454b882511fe211c25180751401022e002800d063e0d1c19e897d142a032c94f4075800a003434f8027148a123401c84fd00ca3d444f582a517de25f40df8e2f0166001c00180750ede036c3fb811103e607e40c38a27133610dc2e1923304da092c263406980120014006801d0046256c0088027148a195424680390ac62e0c59e84a112fa293c44a8cd3155a2a5c1a38825123e23fc42380691402021c52686751ea227ac152808b0146294c6168a2703f2037c04c821b0fee294431484db265d028e00295210d1e189469c408b8aa21252043c005001a009c522848d00720194159869b0116021406d87f7021e04440f981f9016e06140c38a271336170c9198149026610ac1c5826c80d30014006801d0046256c0088027148a195401c848d0ac6128454b8847155a23fc59e8a4f170625f41a381f70946508c697821b149a27ac0828f870035009e5cf80aa802300340028023003a256c0088a27004e291405580a3172e2804043897d149a034ca7e4027800a003400e8027149e0044513833103f2194c5258039091a01a42be8cd3152e34bc48f884704ee086c0f1862d03ca27ac3958a150f5602d2051c005001a00740088a2703f2009c5278a4b0046256c0558b9712fa037c0518a4d0f6a029c07d88290179028e006800501562e5c4be8035008e120c03282b3121202f49a28489225e207a008c00d003a009c5278a4b0046256c0088a4d010e0acc0518a45017a198c4148c810f2603ea051c005001a) (ReplayFast.packedGroup 6 0x15542a790e3181100ce00880690066254c08084e91d2a2822019c011000a022c034850f00e2007c02b8ed300fa00c42728a5f007e194c0198a5c807f00141db867f00d2143c52a86db03c6022c7a78c831082212428b851d18f62ffc72d875d14ba1e4c01f407d800a078c4af895d12d211f401c86550db63bb200fc023000a0174029869b0a1e125c24185f90cc6488c74a84932342007c6be8ab5005a158c0f995ff00fa09744a4407d80220014274807d145e3ad44c24071802201a403886631d2a034c4f984e912a101c6011869b011601a428780570bd63b4c04c89ed14aa257452f8687054e034c3638d810c9218d431b87930f9a297453080710ac615ec2b080f112fd01c600286db006201c48728e8b0da2285c0ef891b04be22141f091b7133902660088023000a1a6c272895f12a21a1c15386c71b021e4cb0989668117008c00280690a1e09dc14c829b051a0a04045895f12ca25444a986870d36034c36386630cc21e4c4ae8967007215dc06a408b80460014140828d04ee01a4287806527e202cc7d9808b00ae1dbc5028a0312ea2794afe910b132901a6008800500321d04537806905320a044b0951b140d01a6008805300ba00f400280190a22144c286884f115620743a08a6f1fb200944b0809f2a36281c0fb95ff042a302441f8c8707fe0fdc1f8885b110e29d4076826500ea08e47e28a6c804b004400285110a2622bc449874114de3f6427484e514da295c23f8f8717ea41fc4f88a7114e6078c33f86531139008601e805d1685006601180050042152c2a180e10032009429d8511005e026424b8b7900d204c479e954d27e226244c582770ca60d0c3d68c8880d3008c008800516f200bc2748299130a3e1c5fa83c720fe25cc4c487931316078c32980688133004401080e10a76144401780eb01b202640dd802b016a25fc2728948816b16ec2438b8320de04545628d7f205100ae05c802a81330024008802101c214ec288802f090e03ac06c80650132027406692270086316400a81f1069a28a42708a2e813b00444bf84e113090266002853b0a220084070802f017a0a04aa686a3090e150c00c85bb00ea093c84880d112fe26344c5898903c619543cd8069868652aa017c10701be03ec12781048043014c02e8005002201a46bb8021005e0264083803506820274058829b09d61cbc4ab40b1946203044b2409d804e39a4085876f1415026602e8053000a004406f80fb049e041401a8341011657fc0fc8a2909c628c2045c00501be17dc07d829b051a0272017c0211aee01a40588075013200bc08480c1016a022a084c01113fe546c0dd408b800a0ca404540b5800a00e401a80bd12b90266011800516f22fd49b58481005a026419480c1011625aa04cc00500ce014c4bc8a33013228da058c011004235dc0348057016202d427480c1145d02d60028497017604c44ab80350682022a058c05300ce01a402b86a30042142c04a8f3d2a36024c506911313fd015e0588010804300446bb80690a76015c05a8021005e01d4058c0b90056546c0588a028173004427484e514b100ae008802b12b901d601185ed0f9a512a017c01114c22844272951b12d5008601180050a7601a46bb8057016a2de403a802117ea3e1c9b58481078e41fc01687cd151225ac4c68a8713f60a640d3802e8043004402e8023000a015c6bb8b7900ea14ec03480b50cc6121c2858021017600c4274829914fa28244c2869f086e1c3473b81a72b26034c4f981e300fe29e459d94f30f8e12c450e878918ca0004001874f0212268cabe80b910250426097814881a7008ca6440bb80ce00140118b7900ea198c24b86a3090e25244b187c5006a06ac2b487b302a220a43f78ae5110a34343018fc50175008601180050cc61a8c04a8f3d2a3602ac9f88a0d012625d4010856304ee0afc0d58035273e279205ac01101a602d40858a0b14ee13a408489648217004427384eb014e258c084c76f1cd102d6008936b173e02d42f6896b09d62a0a069c009092a037c0448a0b150617b461680d30ce902260028011001203ec06f824f00ea0a6c32784e3014e298461680890ce90416084801080af00446bb8057020a041c06f80fb049e04264bf84e3130d041e011801116f2261c27384eb130a4dac4a441058046004400280571aee01a4082849716f225d4a8d8131006213a414c898517ea3e1c83f898912e6262c1a18700820b019c029800500ae35dc034853b092a02f4080805f020625fc0988a5d01de0a6432983430f4244648388563142e0d3481441038022001403380530caa13944b3834305e504060088a0309ca254a05ec0112a3625d4501824f016313845044057802235dc03480a300ae28340538a0b0162280c27084e5141242444a940b18022029c5058f3d17ea254c2748a08814f004427384e309d62824501936b12a5015e002802301460d0401a87711aee14ec05385f10b76015c7c18b3d0c3656bc05e80fb00ca1dbc7bb80b1054a1a2a07dc011296a004452d84e512c902f60118009001a16ec24391b50e0e081421a936b11e2120431e8003162e1cc418d831502e652fa02bc011004601742dd805714fe1a6ca8d8f8712ce27dc2728a5d09020f1c00080030f263ddc5a286bd134e48940b7814880af004427184eb0f4a297402b8966814f))) (q (q (ReplayFast.packedGroup 6 0x29ec14c87ad26ee007c870408f8022001400c800b030a13a43dc895f12d214fc2d692388117004453b84e912c9012e011848316f2012c5cb80859bd6144203dc011129213a44c240618022001401d84830032002c0c28f3d015644ac0d88061131225b44c283430f72139c4c386850a2214acaa680d113160a341da86cf0b625a4a030c005007602ac2b1800b03623cf400c834100f6143c3428061134a29dc532952514fd01ee002801100ce00641a08035007602ac2b1800b03623cf40c28511009e139c03d8a71134e29fc787954d10522a1457294f080f7008c008800509ce019401d8047090602ac2888531002a077c29584c700320d0401a85630016061432987b900f6045c042809f2a9a1a24702812b13e902160028019007602ac2b186530682002c0c28065008e120c2888531002a077c03d81170a5600d45398a811c0a01ac09589f880f7001401a92d0809f144c79e809500f6024a01dc0050022006400581850076037c015912b0362027401a8341009e143caa680550caa138453684d514f64c0c03accc3108e248409291c714f1015600280670056037c027954d0a1e0d0401a8a59133a295c52f81510ad21ecc786404f804600ac06f851100fa01d44ce804f00a901d6008800506821384afe89a280ab29644ce8a5d0aea549201dc011000a008c00c800b030a53440da91a901f600ec01884e5053225fc4ce83410092144452a80f7249627b40dd868701ea015452e86531cfe4e444128a5f190e1f648c28aa7054e040202ac0230fbe36b43308f30809301740298011000a0d0414c84e5006203ec287849514ae015407080c114ba57fc0dd805f03ee040201dc0050016534407d91a9036a00640c2894912ba252c1a086552bfa257c2878f8712c225441468ca880330044006800b0032291427084e5149653444ad40198022008c006800500ba002c0c280690a222de44be80350032292ca688481036a256c000899b09d63ddc52686770d0e1a0c4f58a5103c60a3c02d83c1160500660118011001a019c034851116f225f452484830016139c2748569149a256c79e80ab2a9a06c4527852b14a2266c03591ef0f5627ac33b82fa80170034008800b00ea291400c8a4b09ce13a4526895b2a363cf4500803b149d00660118011001a019c029800b009229242888075148a2de44be80e1003216ec9b583c7173e256c3c9861309d617b45268a5317ea517c527407580220034002800b0092292428880190072195427084e509c6292c4ad8a4d1f0e01d4848951b2a9a03f44f58a53149e280452881e304f21e54a5540498022001400680230032002c287801b00d2291432a84e109ca138c23e8a4b12b62934769804914a2293c36d85772682587466989eb123e1a1c15f945880d3008c006850f092e124c1f7806914960284013895a80d3004400684e709d22934342895a80330014006802300160c7c00c851100d225f41a38a4f00e22914241849311e101c6008800d09c2138c5259279149901a60118011001a002c00c8511063e395c0788a45205213842c68a4a80330014011800d0022002c00c8a4f068e0cc44be802f144e2de407780b5148a13845254019800a0044006848700320cec50a80d70dca476452584e109d22914941895a8033008c006801112fa00bc5bc8063148a13944ad400b800a0064005831f06820d0c19480690a22260c0428a7080d30014008800b06860d0418f806900e2023c52e84e50115023e2c5927901f64b0c082408b92ce26242c692c280e30014008834306820c7c015809d00ae4b0c270859314f101a601184931cae0fbc4c44057800a0d0c015803381922972005c00500d2143c045803300161a14038805703ee01f40478a5901222974329857328f2212410a8f4f006a27b4913897e8123008c002805d007a07dc3428705019e0c4460483ed07fe298434c85ef29ed023e008805d007a00140fb803909c20854604884707da0ffc54b8a7d26821a642f790c914f101f60088a5509c2298a038c023000a017401e80330016546c03486850116143c00c85eb00923b4c03888ab140a29545348a67121607dc32e80390caa1eb43678c0910920ffc1fb8bff0dfa1c8a038c00500ba00f4038803900fa28340fb8c0907da0ffc1fb8a8714661a64386902e80fb001401c9613272e1eb454b8a0f108e1972038c68514ba297c3d680908017004401980690a1e002c2718061004e2954026c04d015e2972030c011000a139c28780df14c63a0405590e714f2158c4c286d5006a42d2005c0050066022c034850f14ca002c06f8a771d02439c53f898703560182005c023000a01a42878a650066022c2f5802714b600e432a800b020a1634234804301e23f548fe8cbb26b2032c4d287930ede287c4d98a0a80170014011850f14ca009c52d847d0caa17ac07f8579018a002c5ad8dbb123e1e4c59e94cf14fd00ce0088023011601a4287803301f6124c1f7803f005229944b28a7f09d229dc2f58b9f1b624bd430989a5130e17040d0933f150100a6008850f09ce13ac4af896300524bd44a4403f800a008c241802d006200d42548b97129100ce002808b00d200cc130808f007e00ac2f58071007200c44ae407180a6001402e803d03ee57fc60480d921c500fe011800500ba00f40fb84830cc6124c8d08d7d005a) (ReplayFast.packedGroup 6 0x3ec00c802d007600c4272829914ba194c1a196810376001c52f87ad187227b4343802102021a6c10282a7154e09cc3e683ed0856298408d87808043001400581f707fa0082003c0530022002c02e8023000a0094287801900760a6401884e514ba0d0c3299681037600b407d85c11da61f643418aa700c2211c4208cc317b62cac9bf809712fe01642c680f3038e131c4ce8007242e37cc50b4061800a03ec9b7812b02020a9c4f6403b800a008c07d895d12ce19542bb934106861b546698a97123e211c72d872b0cba04ac4b4879312a6254434182a7154d00b600580050a1e006407d8025030a0654769895d12ce25a432a857726820d0ca0c40258016482c2c580fb004a06140ca818b18be252a012c05d00ce001400580110a1e482c00c80fb24f20c7c33087df0e0a162c012895d053200b44bf80db19f2492c1fe8401037604040368a60805b004400280230016482c4ae82990a1e006407d9279063e162c38280c70d9a19843ef86a325de1c5c0548d830dde285c0dd85c103ca0ec405f83f929b1009600880050016014c02e80fb0cc21f7c01c84e5003e252497780a91b06252c4aa81bb242e07e40728c6910dd007e002800b0caa036c2bc80368033004452a84e512bd003e0088053001a001402e8067001617dc2888a490e823f644b085130b7629bc2728299032a22ac28688af1f0e295c464882b112627c4025803f00de11fc4c18a7300060d0406d867f162e0094aff86cd03ae07e44608135145a194c538858529ea43b45e88a1b0fde04b444283f3074d002e00c800b0076007ca68800f005a16ec2e085111d2a00a4540402d80460044002805d0076007c0378001001653440078061006a06d42418019030a131c33b802d135225a4275829915021a1c4fc81e300b60ed4581402d80460044002803b0906007c0378001098e000c00594d1001e018401a8019005a06d45cf8185007e01cc30885eb0bda14446178b170d9a02143a084eb26a6259a042ca6f1506024453f407380ba1a2403780030f261d8c58b8511005225944d28b4513e901be0118b9f09061204042403f890600fa030c0110096120c4a4898b09d617044c3803f8d061f646e6402d800a012c24183410686026c4c589890b8246d44b7400f800a002c00f81b529a200ec0258019007e12040018b17001e0d041a1809b0dca2622007c023003e006401d800b29a206d401f85bb173e003c01687930f621e6c30885ed150500b60088005003200ec00f800b29a206d401f800f005e00b403084eb2426252a030c00512ca269414c9004805b017400280190076007c00594d1036a00fc007802f0902000c58b86cd005a143c0c2888711122b745e28cc325b229bc4b289a51bfe0a6404b83b902865a4a007c02300ba014c002800f003200ec00f800b29a206d401f848100062c5c0008f77005a143c5cf85f70096120c0c286a3124e3e1c32286410c7a27c44a8899312e603840608299077257fc4f481f7212e04644fd843500c21e6c18d831d08ae0bb444489e719865502007c02300120034002801f003200ec00594d1036a00fc24080011eee00b43a98b9f0096120c0c2824503c61a2c0078663124e0b2431e8d5f0f261f7c6938c5b110e194c6438989230a283201fc023173e012c288896f09263a54014803f1afa261c53289a514fe19249c8400f804600140f18019051a09143a9803b003e2e7c241800b030a13043458663096200b4007806f0c221e4c3ef8d2718b6221c3298c87205628ca037c023000a003c01d8483003e2e7c12287530d16198c258802d124e191434d8019076e19fc0f1828d001606140b381650bda09d4119824710a6215455f88872056349c3cd8a36801f00240068023000a00ec00f82450ea61a2c74a851109062e7c33184b100062c5c36689270c82191434d84c100320edc33f81e3051a012c0058185212e10d4030800f063a0b4417683770fbe18440b282750466091c429885510d6221c1718d270f362892030c0230d36130401d801f173e002c0b0815f0c221af47ed401f801a0044011805d00a60024002803b0096120c00c800b030a01840ee807b00de00d400f8341011e258c53c84eb05322cec33388f1011612c424986450c823a1c001851114da29ec2e480e10182131c7f180732bfe28bc33b8a1d023a27cc87083b3086a024c1198241048e04bc42a814d110e0e141c68d27063a1e4c3cd81610f1629f2049c01100a601740048023001a001400c803b00c2002c02581dd003e023c4b1848314f223c42498a6d018228bc14c807b068200d407095ff21c210d403784eb01163a1c53d8b3b0a2217247f18a1d0766199c25880030a721b3403989f3023a131c31e86410c8a061413682750d7a057c0b2831d1a7e0b4453e82e30f364fb2047c01100460014025807b068200d4037848309ce13a404589671d0e488c4b4851112c217240a880730fde3ca44a8401f8022018401d804b00f6006400f850f011e139c274808b12c202ec048c0e10145023e00680050022008c00f850f00320d0c32980610076012c03d8035001607740378483030a29b44b1856f220613ac414808b17fe3a1c08b8a7a803f00340118005001200641a1865300c200ec025807b006a002c0ee806f0906061428884930052022c3318e87094e158c047896314c6)) (q (ReplayFast.packedGroup 6 0x4fc40ec814d04a60bbc1f0831d13d100a60058017001a0014003801d006a007c5258a45149a064c79e954d149e2944329834722061eac3678be2803b00340118017003e00744be8b791489007600b800b000a007c04a80dd00520094329802d03320d0c00e402d802e013c52c4029802e3cf4031809c803b007c00e802594ba012c4c4401d802e001c00d801f012a0374aa68025009602ac4c5852b238e034400e891e804b003c52c8081002e003c005800700ce553452c809d14be073c2fe91c7133a24842d88fd2803f0044006801b002e001c002806700ba014c00980230016125c01c865509c2007c0158a771496019407e954d14f6009404e80cd00c6010c2fe80150186268c0ef8343238e3a24ad087ad03160ee448f8277051a29f45f687fd156627cc34c83ed07e607cc136823d147d009600680050016005c003954d14f6292c1a0819100ea3c3a00fc011001a005c0058005000e139432a801f12ca256c7c38951051a00944a48341032232a2012c00f001a0014005805d00a600440098017000e125c32a84e512b63e1c4a8828d03c643fc080808d092a00e4012812b2d02211c42081bb152e214402f89670206376c2b5896b129633b48cd83b50c4e2d9a012c00d000a005c4ad833506862554a128966803f00440068005002e006c2dd84e1049e007c068897d051a078c0128343013646d406140258022003c0068013001601740298007000a005c32a90ff12ea00bcaa6898b12fa125c24a84e100725a04744897900be030a00fc00f00220034005805d00a6001c03380050012005c00d801309c203f42dd8497092a195401c801f149a0d040c885e319523c3c5418281104a207c5058cd30ffa1a7c67692db041618ac33a8b3d236a1f2461881c0803f00440058007000a005c27086551f0e007c0128341032232a41468281023100960068053000a0174009865513d628040f1827921fd007e008800f002e001400580670026014c003800d1f0e093c07c84e101fa00e4159869b003e0094527834703723c4c51386f10de6081452987cd086e57ac1364025802e008c005800f0b762cf402887df02d1007e00b800b000e001415982612a9a3e1c32a834103224c0c6548829051a2ffc05689f9022e27da00dc487002f003c2884013800e039c005400f8a76001e00680110016014c002805d000e003c01380130a2229243a08fd9092a295c24385bb049e29bc04f865500d6260c4f880db0682064414681e318725a0487f87ad145a281c02f8a7080270044003800f004e143c009801714aa26042718bef00360acc532401780220034003800f004e005c2718a45015e00cc02640178016008c0028013000e003c0138017003e041452d8bef0086074400d80390caa0a948fe89f5134a062c0128a7f28f655547c18a83143e2a0419a961a804b001432a834326822ba4095401f800a004c00b850f000e003c013802505662fbc4bf8655003e00a44c4941d2682334c54b891f108e533c09580e88053003c00387df0cc2320200fc01f00090096005805d007a00140098007001e009c00d897f12ea00e414081f707fa302400fc31f068649e44c4401b8016003c0038065008607445674017801a002c007800700ca25f45268bef0086074408640138016004402e8005001a143c003800f004e036c009801b148a1954271847d0af245145268041140222546698825010e0c7c1a38071149d004e008805d00ce002c06d850f000e003c0138191002629542718a65002e4d840ac8a6b07da17a43e6869920a1005e00580050022001c007802714aa138c32a81910682036c01a85f7106620c464387ef0256044403b858314cd004e029800500ba019c00581910682036c01a8007001e009c84c9309003e207c0fb81f9009a296c5a08a0314524d840ac871114c20fb42f4869c801f00340028007001e143c0098a4b14c6005c0258f3d01561a144c28a790ac629dc01a834127a5005e00680050016143c0098a631496296432a8017013a036c2bc8341032200da00bc00d000a002c02e80530026296432a803901be143c5318a4b0bfa010c4d1802514f2198400b89f3051a00a451783292d0100a6079953c804b00340028a590caa037c52583430aee4d0444b8cd3152e2cac48f8847242e045c0958a1d14f62b4c4f94013802200340058023000a143c2708013148a01f406f8057033200944bf85fd019e267452e85af0ca61b543dc8573247237b2012c011001a002c029805d000a13845228199006a036c041857502224c24530882903ee51e450191a714b9004e008800b000a139c287804b1e7a038c342804500d2261c53f864903321b543dc85fa801f0034008800b000a001c04a851114921d047ec8a6d090e29bc04f84e10f66066452b807900963cf4295898314e201ac1a08653187227c2003c011000e003c4b084e914d9003e0118053000a0174033800b0056012c03d80db006a01a424980290682064404586631afa158c2a98111104a207c64387fd168246140f99361002639f434d8a10800f003c0068011000e256c03484e51489001e011800500ba019c0058009001a143c046800700962e7c2498e950052261c6be8a6512ca0d0406d8cf90c7218cc1f683fd07e6282c00cd0b31481001e005805d00a600440028023007a019c012850f011a) (q (ReplayFast.packedGroup 5 0xe0058007000a008c004800d002e003c01080fb002a01bc0018b1700023ddc0178035149a259414c8033141602c404682cf0d164894370869f01090086006800b001e0014009805d00a6006c0118017011a005400f8f870042256c098895d12a203fc01a8341173e01bc14680f92bfe249c0008033003a07cc320863d1eee254c01489568043004400380050036005c004800d002a3e1c2dd803100560a640608021004a06ec4f4804b007e078c4bc8a3506823a2451991b506e219b2010c007000a00c401582990066030400f89ff1406012c0104033800a001c005803d00a601740fb8b9a804b002c0078023002e001402e80151f0e007c0108b7913da125407f802b032a0a64018808d0d36489402f8ddb004a2674329834300b63b4403040218016003c00d8023002e00ac046801501f200cc5cf806f124e0004322863d0c8200840148f768043005c00d8009001a00540158033173e249c320863d0c8a198c7c382c90042357a019c017002a007c024897e804300240078023001a005c0338005001600543e685f50fb21f7c3c98f87059203e40158195053216ec2fb8637092a1b145cf806f098a184c00181d7162e1bac21f82f5063e479c010812912ea283459981188057002c007801b0046005c004805d0026014c002800d006200547c3808d003e29144f5804b173e01bc331828f01f225f449380010c8a190431e8f77003a289c01482c91402357c0fb87df02f2293a014c0170046002c0078f870b76489435e86112bda17d200ec0050026017402981f9065e57fa00ac01501160044006801d12b613a4525401d801e0034005801300ba014c0048007000a00ac025807b006a076c33185f3068200744b18299018257fc51790e101a627cc0f1803314fa39dc53d80291d1229e2019c00f000a004c0058007002e008c0608a2f05320d0401a85f30146178c052856329a6003c00b800b14f606442f994f3143a0ecc0148a7d0f36081a014c7c71a7d00760028011002e002c003802b009601ec1a0803509d215a42f180ba802b019c0298013000a01740058007001e006c00b80230be6007c00e8035005200b41a085690bc634c47aa86f1104a207c64387fd168246140fc8fcb07da005424a8a5b00aa29845018a29185a1a6c78186b90f1d00560338053000e002c02e8005002e006c009801d005200d400f802d06823d5440f8b411f960fb441287fd03f207cc64381910ad23d240948d310de203fc79e80ab0a560054329820f14fe0484aa6806b1a462a141db89f6802b003c011801700360014006800b0012019402380ab0a6200540ef852b098e03e4095821f04ee) (ReplayFast.packedGroup 4 0x1400180270002007c0068a44800b000400680151495000e000800d0022256a000c01f002a003c00080270059000600b800100a6008c02e8013000a008400580110012000c006800707e60fb40128341053657fc0f98033014e02344b58f6512b1001e01e805d001600040028019000e004c0108023002a004400d8017001e06441a0829b28663f2c3d888331062321c3f796371bfe044405b85630156258c4b4900112a9003e00280210046003c00f80170002000c012829b003a00cc24a8089145100960028021007a0004005801303220d0414d965e8047008401a80048043000c0178016802300042758010803f00042718010803300043278004802b0004273801080071a8c000c023002e003c006800b000a001c00f80150002019412780271eee12545228a5b12fe1a1c3418035032227b452f828d00fe00cc00e8a5d1406017c5144001801a00140118017003601740058007002a16ec0108a4d005e03ec4b28299032a0d0403780011eee000c3448a81005229fc8da8a1f076600645c28fca8033014c00b805d002600140058009001a008407d8015173e00944b28a4d053200bc01a83412bfe07cc0198a0b011a0fb41f98018805300140038341006a194c7619102804b008c319863d1af9))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok66592 : (runProg 6 (evenMask 217) (s66592,get4 s66592 0) p66592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z5439 := (m.outerC [21, 22, 25] (by decide))
  have Z5799 := (m.outerC [25, 61, 62] (by decide))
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
  have Z6315 := (m.outerC [7, 41] (by decide))
  have Z6316 := (m.outerC [7, 42] (by decide))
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
  have Z6336 := (m.outerC [11, 41] (by decide))
  have Z6337 := (m.outerC [11, 42] (by decide))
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
  have Z6356 := (m.outerC [13, 41] (by decide))
  have Z6357 := (m.outerC [13, 42] (by decide))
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
  have Z6375 := (m.outerC [14, 41] (by decide))
  have Z6376 := (m.outerC [14, 42] (by decide))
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
  have Z6393 := (m.outerC [19, 41] (by decide))
  have Z6394 := (m.outerC [19, 42] (by decide))
  have Z6395 := (m.outerC [19, 47] (by decide))
  have Z6398 := (m.outerC [19, 55] (by decide))
  have Z6399 := (m.outerC [19, 59] (by decide))
  have Z6400 := (m.outerC [19, 61] (by decide))
  have Z6401 := (m.outerC [19, 62] (by decide))
  have Z6402 := (m.outerC [21, 22] (by decide))
  have Z6403 := (m.outerC [21, 25] (by decide))
  have Z6404 := (m.outerC [21, 26] (by decide))
  have Z6406 := (m.outerC [21, 31] (by decide))
  have Z6407 := (m.outerC [21, 35] (by decide))
  have Z6410 := (m.outerC [21, 41] (by decide))
  have Z6411 := (m.outerC [21, 42] (by decide))
  have Z6412 := (m.outerC [21, 47] (by decide))
  have Z6415 := (m.outerC [21, 55] (by decide))
  have Z6416 := (m.outerC [21, 59] (by decide))
  have Z6417 := (m.outerC [21, 61] (by decide))
  have Z6418 := (m.outerC [21, 62] (by decide))
  have Z6419 := (m.outerC [22, 25] (by decide))
  have Z6420 := (m.outerC [22, 26] (by decide))
  have Z6422 := (m.outerC [22, 31] (by decide))
  have Z6423 := (m.outerC [22, 35] (by decide))
  have Z6426 := (m.outerC [22, 41] (by decide))
  have Z6427 := (m.outerC [22, 42] (by decide))
  have Z6428 := (m.outerC [22, 47] (by decide))
  have Z6431 := (m.outerC [22, 55] (by decide))
  have Z6432 := (m.outerC [22, 59] (by decide))
  have Z6433 := (m.outerC [22, 61] (by decide))
  have Z6434 := (m.outerC [22, 62] (by decide))
  have Z6435 := (m.outerC [25, 26] (by decide))
  have Z6437 := (m.outerC [25, 31] (by decide))
  have Z6438 := (m.outerC [25, 35] (by decide))
  have Z6441 := (m.outerC [25, 41] (by decide))
  have Z6442 := (m.outerC [25, 42] (by decide))
  have Z6443 := (m.outerC [25, 47] (by decide))
  have Z6446 := (m.outerC [25, 55] (by decide))
  have Z6447 := (m.outerC [25, 59] (by decide))
  have Z6448 := (m.outerC [25, 61] (by decide))
  have Z6449 := (m.outerC [25, 62] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6455 := (m.outerC [26, 41] (by decide))
  have Z6456 := (m.outerC [26, 42] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6462 := (m.outerC [26, 61] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6464 := (m.outerC [28, 31] (by decide))
  have Z6465 := (m.outerC [28, 35] (by decide))
  have Z6469 := (m.outerC [28, 42] (by decide))
  have Z6470 := (m.outerC [28, 47] (by decide))
  have Z6473 := (m.outerC [28, 55] (by decide))
  have Z6474 := (m.outerC [28, 59] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6480 := (m.outerC [31, 41] (by decide))
  have Z6481 := (m.outerC [31, 42] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6491 := (m.outerC [35, 41] (by decide))
  have Z6492 := (m.outerC [35, 42] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6498 := (m.outerC [35, 61] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
  have Z6520 := (m.outerC [41, 47] (by decide))
  have Z6523 := (m.outerC [41, 55] (by decide))
  have Z6524 := (m.outerC [41, 59] (by decide))
  have Z6525 := (m.outerC [41, 61] (by decide))
  have Z6526 := (m.outerC [41, 62] (by decide))
  have Z6527 := (m.outerC [42, 47] (by decide))
  have Z6530 := (m.outerC [42, 55] (by decide))
  have Z6531 := (m.outerC [42, 59] (by decide))
  have Z6532 := (m.outerC [42, 61] (by decide))
  have Z6533 := (m.outerC [42, 62] (by decide))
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
  intro h3 h5 h9 h39 h45 h50 h53 h73 h81 h102 h103 h109 h115 h117 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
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
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u33 := Z3893
  have u97 := Z3894
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have good : Claims4 f s66592 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3349,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u115 Z969 115),(R (R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 Z969 115),(R u115 Z969 115)⟩,Z1582,Z2457⟩,⟨⟨(R u39 Z310 39),Z3614,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1206,(R (R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1206,Z1206⟩,(R u102 Z1768 102),(R (R Z2758 u38 38) u53 53)⟩,⟨⟨Z571,Z3829,Z571,Z571⟩,Z1359,Z2073,Z3031⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R (R Z6336 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z775,Z775⟩,Z1488,Z2242,Z3235⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3433,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1020,(R (R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1020,Z1020⟩,Z1604,(R u50 (R u49 Z2525 49) 50)⟩,⟨⟨Z379,Z3680,Z379,Z379⟩,Z1228,Z1862,(R (R Z2837 u103 103) u117 117)⟩,⟨⟨Z614,Z3863,Z614,Z614⟩,Z1414,(R u41 Z2124 41),Z3073⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R (R Z6357 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z791,Z791⟩,Z1516,Z2266,Z3271⟩⟩,⟨⟨⟨Z161,Z3509,Z161,Z161⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6473 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1625,(R u115 (R u113 Z2615 113) 115)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3721,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,Z1244,(R u102 (R u101 Z1958 101) 102),Z2887⟩,⟨⟨Z687,Z3886,Z687,Z687⟩,Z1430,(R u41 Z2173 41),Z3104⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z813,Z813⟩,Z1539,(R u102 Z2369 102),Z3292⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3542,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1148,(R (R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1148,Z1148⟩,Z1662,(R u115 Z2659 115)⟩,⟨⟨(R u3 Z521 3),Z3763,(R u3 Z521 3),(R u3 Z521 3)⟩,Z1328,(R u39 Z2035 39),Z2984⟩,⟨⟨Z757,(R (R (R (R (R (R (R (R (R (R (R (R Z6316 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z757,Z757⟩,Z1452,Z2221,Z3191⟩,⟨⟨Z894,(R (R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z894,Z894⟩,Z1562,(R u39 Z2400 39),Z3308⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3380,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z989,(R (R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z989,Z989⟩,Z1588,Z2461⟩,⟨⟨(R u39 Z320 39),Z3618,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1210,(R (R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1210,Z1210⟩,Z1784,(R u102 Z2780 102)⟩,⟨⟨Z586,Z3850,Z586,Z586⟩,Z1376,(R Z2081 u103 103),Z3035⟩,⟨⟨Z779,(R (R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z779,Z779⟩,Z1499,Z2254,Z3259⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3439,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1037,(R (R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1037,Z1037⟩,Z1608,(R u50 (R u49 Z2529 49) 50)⟩,⟨⟨Z399,Z3686,Z399,Z399⟩,Z1232,Z1885,Z2861⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,Z1418,Z2143,Z3077⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z795,Z795⟩,Z1522,Z2275,Z3275⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3515,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1121,(R (R (R (R (R (R (R (R (R (R (R (R Z6481 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1121,Z1121⟩,Z1636,Z2628⟩,⟨⟨Z498,Z3726,Z498,Z498⟩,Z1248,(R u39 (R u37 Z1978 37) 39),Z2891⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z719,Z719⟩,Z1440,(R u41 Z2184 41),(R (R (R Z3131 u45 45) u53 53) u57 57)⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z817,Z817⟩,Z1549,(R u102 Z2373 102),Z3296⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3564,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1182,(R (R (R (R (R (R (R (R (R (R (R (R Z6525 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1182,Z1182⟩,Z1669,(R u115 Z2663 115)⟩,⟨⟨Z531,Z3782,Z531,Z531⟩,Z1333,(R u39 Z2039 39),(R (R Z2993 u114 114) u121 121)⟩,⟨⟨Z761,(R (R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z761,Z761⟩,Z1456,Z2230,Z3205⟩,⟨⟨Z920,(R (R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z920,Z920⟩,Z1569,Z2414,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3395,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1000,(R (R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1000,Z1000⟩,Z1592,Z2482⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3635,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,Z1214,(R u39 (R u3 Z1802 3) 39),Z2796⟩,⟨⟨Z590,Z3855,Z590,Z590⟩,Z1394,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),(R u115 Z3045 115)⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z783,Z783⟩,Z1503,Z2258,Z3263⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3463,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨Z1041,(R (R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1041,Z1041⟩,Z1613,(R u50 Z2548 50)⟩,⟨⟨Z403,Z3701,Z403,Z403⟩,Z1236,Z1889,Z2865⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z3876,(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1422,(R u105 Z2147 105),Z3091⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z805,Z805⟩,Z1531,Z2345,Z3279⟩⟩,⟨⟨⟨Z185,Z3528,Z185,Z185⟩,⟨Z1136,(R (R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1136,Z1136⟩,Z1648,(R u50 Z2642 50)⟩,⟨⟨(R u66 Z502 66),Z3753,(R u66 Z502 66),(R u66 Z502 66)⟩,Z1254,(R u39 (R u37 Z1988 37) 39),Z2958⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z724,Z724⟩,Z1444,(R u105 Z2198 105),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,Z1554,Z2382,Z3300⟩⟩,⟨⟨⟨(R u102 (R u66 Z292 66) 102),Z3570,(R u102 (R u66 Z292 66) 102),(R u102 (R u66 Z292 66) 102)⟩,⟨Z1198,(R (R (R (R (R (R (R (R (R (R (R (R Z6531 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1198,Z1198⟩,Z1673,Z2673⟩,⟨⟨Z545,Z3818,Z545,Z545⟩,Z1342,Z2049,Z2999⟩,⟨⟨Z767,(R (R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z767,Z767⟩,Z1460,Z2234,Z3211⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R (R (R (R (R (R (R (R (R (R (R Z6411 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1574,(R (R Z2429 u103 103) u109 109),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3420,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1012,(R (R (R (R (R (R (R (R (R (R (R (R Z6441 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1012,Z1012⟩,Z1600,Z2486⟩,⟨⟨Z375,Z3654,Z375,Z375⟩,Z1218,Z1858,(R u115 Z2818 115)⟩,⟨⟨Z603,Z3859,Z603,Z603⟩,Z1410,(R u41 Z2120 41),Z3056⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z787,Z787⟩,Z1511,Z2262,Z3267⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3498,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R (R (R (R (R (R (R (R (R (R Z6464 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z1617,(R u115 (R u113 Z2605 113) 115)⟩,⟨⟨Z471,Z3712,Z471,Z471⟩,Z1240,(R u102 (R u101 Z1954 101) 102),Z2877⟩,⟨⟨Z676,Z3880,Z676,Z676⟩,Z1426,Z2169,Z3100⟩,⟨⟨Z809,(R (R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z809,Z809⟩,Z1535,(R (R Z2354 u38 38) u45 45),Z3283⟩⟩,⟨⟨⟨Z247,Z3534,Z247,Z247⟩,⟨Z1144,(R (R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1144,Z1144⟩,Z1656,Z2646⟩,⟨⟨Z512,Z3759,Z512,Z512⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u39 (R u37 Z1992 37) 39),Z2962⟩,⟨⟨Z749,(R (R (R (R (R (R (R (R (R (R (R (R Z6310 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z749,Z749⟩,Z1448,(R u105 Z2208 105),Z3181⟩,⟨⟨Z826,(R (R (R (R (R (R (R (R (R (R (R (R Z6394 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z826,Z826⟩,Z1558,(R u39 Z2390 39),Z3304⟩⟩,⟨⟨⟨(R u3 Z306 3),Z3591,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1202,(R (R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1202,Z1202⟩,Z1677,(R u50 Z2745 50)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3823,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1355,(R u102 Z2069 102),Z3018⟩,⟨⟨Z771,(R (R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z771,Z771⟩,Z1477,Z2238,Z3220⟩,⟨⟨(R u3 Z944 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z944 3),(R u3 Z944 3)⟩,Z1578,Z2438,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3372,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u115 Z971 115),(R (R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 Z971 115),(R u115 Z971 115)⟩,Z1583,Z2458⟩,⟨⟨(R u3 Z317 3),Z3615,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1207,(R (R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1207,Z1207⟩,(R u102 (R u66 Z1770 66) 102),(R u102 Z2774 102)⟩,⟨⟨Z575,Z3830,Z575,Z575⟩,Z1360,Z2074,Z3032⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R (R Z6337 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z776,Z776⟩,Z1490,Z2243,Z3236⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3434,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1026,(R (R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1026,Z1026⟩,Z1605,(R u50 (R u49 Z2526 49) 50)⟩,⟨⟨Z387,Z3682,Z387,Z387⟩,Z1229,Z1863,Z2840⟩,⟨⟨Z615,Z3864,Z615,Z615⟩,Z1415,(R u41 Z2125 41),Z3074⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z792,Z792⟩,Z1518,Z2268,Z3272⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3510,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6474 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1626,(R u115 (R u113 Z2616 113) 115)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3722,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1245,(R u102 (R u101 Z1959 101) 102),Z2888⟩,⟨⟨Z689,Z3890,Z689,Z689⟩,Z1431,(R u41 Z2174 41),Z3105⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z814,Z814⟩,Z1546,(R u102 Z2370 102),Z3293⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3543,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1153,(R (R (R (R (R (R (R (R (R (R (R (R Z6520 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1153,Z1153⟩,Z1664,(R u115 Z2660 115)⟩,⟨⟨Z522,Z3764,Z522,Z522⟩,Z1329,(R u39 Z2036 39),Z2985⟩,⟨⟨Z758,(R (R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z758,Z758⟩,Z1453,Z2223,Z3195⟩,⟨⟨(R u50 Z896 50),(R (R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u50 Z896 50),(R u50 Z896 50)⟩,Z1563,Z2401,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3392,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z990,(R (R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z990,Z990⟩,Z1589,Z2471⟩,⟨⟨Z334,Z3619,Z334,Z334⟩,Z1211,(R u39 Z1789 39),(R (R Z2782 u114 114) u117 117)⟩,⟨⟨Z587,Z3852,Z587,Z587⟩,Z1381,(R u41 Z2085 41),(R u115 Z3042 115)⟩,⟨⟨Z780,(R (R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z780,Z780⟩,Z1500,Z2255,Z3260⟩⟩,⟨⟨⟨(R u3 Z113 3),Z3449,(R u3 Z113 3),(R u3 Z113 3)⟩,⟨Z1038,(R (R (R (R (R (R (R (R (R (R (R (R Z6455 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1038,Z1038⟩,Z1609,(R u50 (R u49 Z2530 49) 50)⟩,⟨⟨Z400,Z3688,Z400,Z400⟩,Z1233,Z1886,Z2862⟩,⟨⟨Z621,Z3873,Z621,Z621⟩,Z1419,(R u105 Z2144 105),Z3078⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z796,Z796⟩,Z1523,Z2329,Z3276⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3517,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1130,(R (R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1130,Z1130⟩,Z1643,(R u50 Z2639 50)⟩,⟨⟨(R u66 Z499 66),Z3742,(R u66 Z499 66),(R u66 Z499 66)⟩,Z1250,(R u39 (R u37 Z1979 37) 39),Z2892⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z721,Z721⟩,Z1441,(R u41 Z2186 41),Z3135⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,Z1550,Z2374,Z3297⟩⟩,⟨⟨⟨(R u102 Z289 102),Z3566,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1195,(R (R (R (R (R (R (R (R (R (R (R (R Z6526 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1195,Z1195⟩,Z1670,(R u115 Z2664 115)⟩,⟨⟨(R u3 Z532 3),Z3793,(R u3 Z532 3),(R u3 Z532 3)⟩,Z1336,(R u39 Z2040 39),(R (R Z2994 u114 114) u121 121)⟩,⟨⟨Z762,(R (R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z762,Z762⟩,Z1457,Z2231,Z3208⟩,⟨⟨(R u66 Z921 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z921 66),(R u66 Z921 66)⟩,Z1571,Z2415,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3397,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1007,(R (R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1007,Z1007⟩,Z1594,Z2483⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z3637,(R (R (R Z352 u67 67) u69 69) u103 103),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,Z1215,(R u115 Z1818 115),(R u39 Z2797 39)⟩,⟨⟨Z591,Z3856,Z591,Z591⟩,Z1407,Z2117,(R Z3048 u121 121)⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z784,Z784⟩,Z1505,Z2259,Z3264⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3464,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1042,(R (R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1042,Z1042⟩,Z1614,(R u115 (R u113 Z2602 113) 115)⟩,⟨⟨Z404,Z3703,Z404,Z404⟩,Z1237,(R u102 (R u101 Z1951 101) 102),Z2866⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z3877,(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1423,(R u105 Z2149 105),Z3095⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z806,Z806⟩,Z1532,Z2348,Z3280⟩⟩,⟨⟨⟨Z186,Z3530,Z186,Z186⟩,⟨Z1139,(R (R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1139,Z1139⟩,Z1649,(R u50 Z2643 50)⟩,⟨⟨(R u66 Z503 66),Z3755,(R u66 Z503 66),(R u66 Z503 66)⟩,Z1255,(R u39 (R u37 Z1989 37) 39),Z2959⟩,⟨⟨Z745,(R (R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z745,Z745⟩,Z1445,(R u105 Z2199 105),Z3158⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z822,Z822⟩,Z1555,(R u39 Z2387 39),Z3301⟩⟩,⟨⟨⟨(R u102 Z293 102),Z3572,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1199,(R (R (R (R (R (R (R (R (R (R (R (R Z6532 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1199,Z1199⟩,Z1674,Z2674⟩,⟨⟨Z548,Z3820,Z548,Z548⟩,Z1344,Z2050,Z3005⟩,⟨⟨Z768,(R (R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z768,Z768⟩,Z1461,Z2235,Z3216⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,Z1575,(R (R Z2430 u103 103) u109 109),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3422,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1013,(R (R (R (R (R (R (R (R (R (R (R (R Z6442 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1013,Z1013⟩,Z1601,Z2487⟩,⟨⟨Z376,Z3656,Z376,Z376⟩,Z1219,Z1859,(R u115 Z2820 115)⟩,⟨⟨Z610,Z3860,Z610,Z610⟩,Z1411,(R u41 Z2121 41),Z3059⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z788,Z788⟩,Z1512,Z2263,Z3268⟩⟩,⟨⟨⟨Z158,Z3500,Z158,Z158⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z1618,(R u115 (R u113 Z2612 113) 115)⟩,⟨⟨Z472,Z3713,Z472,Z472⟩,Z1241,(R u102 (R u101 Z1955 101) 102),Z2879⟩,⟨⟨Z678,Z3881,Z678,Z678⟩,Z1427,Z2170,Z3101⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R (R Z6375 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z810,Z810⟩,Z1536,(R u102 Z2366 102),Z3284⟩⟩,⟨⟨⟨Z261,Z3536,Z261,Z261⟩,⟨Z1145,(R (R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1145,Z1145⟩,Z1657,Z2647⟩,⟨⟨(R u3 Z517 3),Z3760,(R u3 Z517 3),(R u3 Z517 3)⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u39 (R u37 Z1993 37) 39),(R u50 Z2963 50)⟩,⟨⟨Z752,(R (R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z752,Z752⟩,Z1449,(R u105 Z2209 105),Z3183⟩,⟨⟨Z828,(R (R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z828,Z828⟩,Z1559,(R u39 Z2391 39),Z3305⟩⟩,⟨⟨⟨(R u39 (R u3 Z307 3) 39),Z3608,(R u39 (R u3 Z307 3) 39),(R u39 (R u3 Z307 3) 39)⟩,⟨Z1203,(R (R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1203,Z1203⟩,Z1731,(R u50 Z2747 50)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3826,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1356,(R u102 Z2070 102),(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z772,Z772⟩,Z1479,Z2239,Z3223⟩,⟨⟨(R u3 Z953 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z953 3),(R u3 Z953 3)⟩,Z1579,Z2442,Z3343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3373,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u115 Z980 115),(R (R (R (R (R (R (R (R (R (R (R (R Z6426 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 Z980 115),(R u115 Z980 115)⟩,Z1584,Z2459⟩,⟨⟨(R u39 (R u3 Z318 3) 39),Z3616,(R u39 (R u3 Z318 3) 39),(R u39 (R u3 Z318 3) 39)⟩,⟨Z1208,(R (R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1208,Z1208⟩,(R u66 Z1772 66),Z2775⟩,⟨⟨Z577,Z3831,Z577,Z577⟩,Z1369,Z2075,(R u115 Z3033 115)⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z777,Z777⟩,Z1497,Z2244,Z3246⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3436,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1030,(R (R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1030,Z1030⟩,Z1606,(R u50 (R u49 Z2527 49) 50)⟩,⟨⟨Z396,Z3683,Z396,Z396⟩,Z1230,Z1872,Z2849⟩,⟨⟨Z616,Z3866,Z616,Z616⟩,Z1416,(R u41 Z2126 41),Z3075⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z793,Z793⟩,Z1519,Z2269,Z3273⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3512,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1095,(R (R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1095,Z1095⟩,Z1630,(R u115 (R u113 Z2617 113) 115)⟩,⟨⟨(R u66 Z496 66),Z3724,(R u66 Z496 66),(R u66 Z496 66)⟩,Z1246,(R u102 (R u101 Z1960 101) 102),Z2889⟩,⟨⟨Z697,Z5439,Z697,Z697⟩,Z1432,(R u41 Z2182 41),Z3109⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z815,Z815⟩,Z1547,Z2371,Z3294⟩⟩,⟨⟨⟨(R u102 (R u66 Z286 66) 102),Z3553,(R u102 (R u66 Z286 66) 102),(R u102 (R u66 Z286 66) 102)⟩,⟨Z1171,(R (R (R (R (R (R (R (R (R (R (R (R Z6523 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1171,Z1171⟩,Z1666,(R u115 Z2661 115)⟩,⟨⟨(R u3 Z529 3),Z3776,(R u3 Z529 3),(R u3 Z529 3)⟩,Z1330,(R u39 Z2037 39),Z2988⟩,⟨⟨Z759,(R (R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z759,Z759⟩,Z1454,Z2228,Z3197⟩,⟨⟨(R u50 Z898 50),(R (R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u50 Z898 50),(R u50 Z898 50)⟩,Z1564,(R u39 Z2402 39),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3393,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z994,(R (R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z994,Z994⟩,Z1590,Z2480⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),Z3620,(R (R (R Z348 u67 67) u69 69) u103 103),(R (R (R Z348 u67 67) u69 69) u103 103)⟩,Z1212,(R u39 (R u3 Z1791 3) 39),Z2787⟩,⟨⟨Z588,Z3853,Z588,Z588⟩,Z1382,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57),(R u115 Z3043 115)⟩,⟨⟨Z781,(R (R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z781,Z781⟩,Z1501,Z2256,Z3261⟩⟩,⟨⟨⟨Z141,Z3452,Z141,Z141⟩,⟨Z1039,(R (R (R (R (R (R (R (R (R (R (R (R Z6456 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1039,Z1039⟩,Z1610,(R u50 (R u49 Z2531 49) 50)⟩,⟨⟨Z401,Z3697,Z401,Z401⟩,Z1234,Z1887,Z2863⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),Z3874,(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,Z1420,(R u105 Z2145 105),Z3085⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z797,Z797⟩,Z1524,Z2341,Z3277⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3522,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨Z1132,(R (R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1132,Z1132⟩,Z1646,(R u50 Z2640 50)⟩,⟨⟨(R u66 Z500 66),Z3743,(R u66 Z500 66),(R u66 Z500 66)⟩,Z1251,(R u39 (R u37 Z1980 37) 39),Z2946⟩,⟨⟨Z722,(R (R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z722,Z722⟩,Z1442,Z2195,(R (R (R Z3152 u109 109) u117 117) u121 121)⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z819,Z819⟩,Z1551,(R u102 Z2375 102),Z3298⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3568,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1196,(R (R (R (R (R (R (R (R (R (R (R (R Z6527 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1196,Z1196⟩,Z1671,Z2671⟩,⟨⟨(R Z535 u9 9),Z3810,(R Z535 u9 9),(R Z535 u9 9)⟩,Z1337,Z2047,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨Z763,(R (R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z763,Z763⟩,Z1458,Z2232,Z3209⟩,⟨⟨(R u66 Z923 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z923 66),(R u66 Z923 66)⟩,Z1572,Z2418,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3399,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1010,(R (R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1010,Z1010⟩,Z1597,Z2484⟩,⟨⟨Z353,Z3652,Z353,Z353⟩,Z1216,(R (R (R Z1832 u67 67) u97 97) u103 103),(R u39 Z2807 39)⟩,⟨⟨Z596,Z3857,Z596,Z596⟩,Z1408,(R u41 Z2118 41),Z3052⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z785,Z785⟩,Z1509,Z2260,Z3265⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3465,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨Z1044,(R (R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1044,Z1044⟩,Z1615,(R u115 (R u113 Z2603 113) 115)⟩,⟨⟨Z405,Z3706,Z405,Z405⟩,Z1238,(R u102 (R u101 Z1952 101) 102),Z2870⟩,⟨⟨Z671,Z3878,Z671,Z671⟩,Z1424,(R u105 Z2151 105),Z3096⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z807,Z807⟩,Z1533,(R (R Z2351 u38 38) u45 45),Z3281⟩⟩,⟨⟨⟨Z187,Z3531,Z187,Z187⟩,⟨Z1142,(R (R (R (R (R (R (R (R (R (R (R (R Z6491 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1142,Z1142⟩,Z1650,(R u50 Z2644 50)⟩,⟨⟨Z504,Z3756,Z504,Z504⟩,(R (R (R Z1280 u9 9) u17 17) u57 57),(R u39 (R u37 Z1990 37) 39),(R u50 Z2960 50)⟩,⟨⟨Z746,(R (R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z746,Z746⟩,Z1446,(R u105 Z2200 105),Z3179⟩,⟨⟨Z823,(R (R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z823,Z823⟩,Z1556,Z2388,Z3302⟩⟩,⟨⟨⟨Z300,Z3575,Z300,Z300⟩,⟨Z1200,(R (R (R (R (R (R (R (R (R (R (R (R Z6533 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1200,Z1200⟩,Z1675,(R Z2680 u114 114)⟩,⟨⟨Z557,Z3821,Z557,Z557⟩,Z1346,(R u102 Z2067 102),Z3006⟩,⟨⟨Z769,(R (R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z769,Z769⟩,Z1462,Z2236,Z3217⟩,⟨⟨Z941,(R (R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z941,Z941⟩,Z1576,(R (R Z2434 u103 103) u109 109),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3424,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1014,(R (R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1014,Z1014⟩,Z1602,(R u50 (R u49 Z2523 49) 50)⟩,⟨⟨Z377,Z3658,Z377,Z377⟩,Z1220,Z1860,Z2822⟩,⟨⟨Z612,Z3861,Z612,Z612⟩,Z1412,(R u41 Z2122 41),Z3065⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z789,Z789⟩,Z1513,Z2264,Z3269⟩⟩,⟨⟨⟨Z159,Z3503,Z159,Z159⟩,⟨Z1070,(R (R (R (R (R (R (R (R (R (R (R (R Z6469 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1070,Z1070⟩,Z1621,(R u115 (R u113 Z2613 113) 115)⟩,⟨⟨Z475,Z3716,Z475,Z475⟩,Z1242,(R u102 (R u101 Z1956 101) 102),Z2881⟩,⟨⟨Z680,Z3883,Z680,Z680⟩,Z1428,(R u41 Z2171 41),Z3102⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R (R Z6376 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z811,Z811⟩,Z1537,Z2367,Z3285⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u38 38),Z3539,(R (R (R Z269 u2 2) u5 5) u38 38),(R (R (R Z269 u2 2) u5 5) u38 38)⟩,⟨Z1146,(R (R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1146,Z1146⟩,Z1659,Z2648⟩,⟨⟨Z519,Z3761,Z519,Z519⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u39 Z2002 39),(R u50 Z2964 50)⟩,⟨⟨Z754,(R (R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z754,Z754⟩,Z1450,(R u105 Z2210 105),Z3184⟩,⟨⟨Z829,(R (R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z829,Z829⟩,Z1560,Z2392,Z3306⟩⟩,⟨⟨⟨Z308,Z3612,Z308,Z308⟩,⟨Z1204,(R (R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1204,Z1204⟩,(R u50 Z1745 50),Z2749⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3827,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1357,(R u102 Z2071 102),(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z773,(R (R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z773,Z773⟩,Z1484,Z2240,Z3229⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z1580,Z2448,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3376,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R (R Z983 u67 67) u81 81),(R (R (R (R (R (R (R (R (R (R (R (R Z6427 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,Z1587,Z2460⟩,⟨⟨(R u39 (R u3 Z319 3) 39),Z3617,(R u39 (R u3 Z319 3) 39),(R u39 (R u3 Z319 3) 39)⟩,⟨Z1209,(R (R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1209,Z1209⟩,(R u102 (R u66 Z1775 66) 102),(R u102 Z2776 102)⟩,⟨⟨Z584,Z3832,Z584,Z584⟩,Z1370,Z2076,(R u115 Z3034 115)⟩,⟨⟨Z778,(R (R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z778,Z778⟩,Z1498,Z2246,Z3258⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3437,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1036,(R (R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1036,Z1036⟩,Z1607,(R u50 (R u49 Z2528 49) 50)⟩,⟨⟨Z398,Z3684,Z398,Z398⟩,Z1231,Z1884,Z2855⟩,⟨⟨Z617,Z3867,Z617,Z617⟩,Z1417,(R u41 Z2127 41),Z3076⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z794,Z794⟩,Z1520,Z2274,Z3274⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3514,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1117,(R (R (R (R (R (R (R (R (R (R (R (R Z6480 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1117,Z1117⟩,Z1634,(R u115 Z2626 115)⟩,⟨⟨Z497,Z3725,Z497,Z497⟩,Z1247,(R u102 Z1976 102),Z2890⟩,⟨⟨Z718,Z5799,Z718,Z718⟩,Z1433,(R u41 Z2183 41),(R (R (R Z3126 u45 45) u53 53) u57 57)⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z816,Z816⟩,Z1548,(R u102 Z2372 102),Z3295⟩⟩,⟨⟨⟨Z287,Z3555,Z287,Z287⟩,⟨Z1173,(R (R (R (R (R (R (R (R (R (R (R (R Z6524 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1173,Z1173⟩,Z1668,(R u115 Z2662 115)⟩,⟨⟨(R u3 Z530 3),Z3780,(R u3 Z530 3),(R u3 Z530 3)⟩,Z1331,(R u39 Z2038 39),Z2991⟩,⟨⟨Z760,(R (R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z760,Z760⟩,Z1455,Z2229,Z3202⟩,⟨⟨(R u50 Z901 50),(R (R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u50 Z901 50),(R u50 Z901 50)⟩,Z1565,(R Z2405 u45 45),Z3312⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3394,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z996,(R (R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z996,Z996⟩,Z1591,Z2481⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z3633,(R (R (R Z349 u67 67) u69 69) u103 103),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,Z1213,(R u3 Z1793 3),(R u39 Z2795 39)⟩,⟨⟨Z589,Z3854,Z589,Z589⟩,Z1385,(R u105 Z2101 105),Z3044⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z782,Z782⟩,Z1502,Z2257,Z3262⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3460,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1040,(R (R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1040,Z1040⟩,Z1611,(R u50 (R u49 Z2532 49) 50)⟩,⟨⟨Z402,Z3699,Z402,Z402⟩,Z1235,Z1888,Z2864⟩,⟨⟨Z647,Z3875,Z647,Z647⟩,Z1421,(R u105 Z2146 105),Z3089⟩,⟨⟨Z804,(R (R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z804,Z804⟩,Z1530,Z2342,Z3278⟩⟩,⟨⟨⟨Z184,Z3525,Z184,Z184⟩,⟨Z1134,(R (R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1134,Z1134⟩,Z1647,(R u50 Z2641 50)⟩,⟨⟨Z501,Z3752,Z501,Z501⟩,Z1253,(R u39 (R u37 Z1981 37) 39),(R u50 Z2957 50)⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,Z1443,(R u105 Z2197 105),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z820,Z820⟩,Z1553,(R Z2378 u109 109),Z3299⟩⟩,⟨⟨⟨(R u102 (R u66 Z291 66) 102),Z3569,(R u102 (R u66 Z291 66) 102),(R u102 (R u66 Z291 66) 102)⟩,⟨Z1197,(R (R (R (R (R (R (R (R (R (R (R (R Z6530 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1197,Z1197⟩,Z1672,Z2672⟩,⟨⟨Z544,Z3811,Z544,Z544⟩,Z1338,Z2048,(R (R Z2997 u114 114) u121 121)⟩,⟨⟨Z765,(R (R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z765,Z765⟩,Z1459,Z2233,Z3210⟩,⟨⟨(R u66 Z926 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6410 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z926 66),(R u66 Z926 66)⟩,Z1573,Z2427,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3412,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1011,(R (R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1011,Z1011⟩,Z1599,Z2485⟩,⟨⟨Z374,Z3653,Z374,Z374⟩,Z1217,Z1837,(R (R Z2809 u51 51) u53 53)⟩,⟨⟨Z597,Z3858,Z597,Z597⟩,Z1409,(R u41 Z2119 41),Z3053⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z786,Z786⟩,Z1510,Z2261,Z3266⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3467,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z1616,(R u115 (R u113 Z2604 113) 115)⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,Z1239,(R u102 (R u101 Z1953 101) 102),Z2875⟩,⟨⟨Z675,Z3879,Z675,Z675⟩,Z1425,(R u105 Z2153 105),Z3099⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z808,Z808⟩,Z1534,(R (R Z2353 u38 38) u45 45),Z3282⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3533,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1143,(R (R (R (R (R (R (R (R (R (R (R (R Z6492 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1143,Z1143⟩,Z1651,Z2645⟩,⟨⟨(R u66 Z505 66),Z3758,(R u66 Z505 66),(R u66 Z505 66)⟩,Z1281,(R u39 (R u37 Z1991 37) 39),(R u50 Z2961 50)⟩,⟨⟨Z747,(R (R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z747,Z747⟩,Z1447,(R u105 Z2207 105),Z3180⟩,⟨⟨Z824,(R (R (R (R (R (R (R (R (R (R (R (R Z6393 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z824,Z824⟩,Z1557,Z2389,Z3303⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3577,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1201,(R (R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1201,Z1201⟩,Z1676,Z2734⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3822,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1354,(R u102 Z2068 102),Z3009⟩,⟨⟨Z770,(R (R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z770,Z770⟩,Z1465,Z2237,Z3219⟩,⟨⟨(R u3 Z942 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z942 3),(R u3 Z942 3)⟩,Z1577,Z2435,Z3340⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3432,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1015,(R (R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1015,Z1015⟩,Z1603,(R u50 (R u49 Z2524 49) 50)⟩,⟨⟨Z378,Z3660,Z378,Z378⟩,Z1221,Z1861,(R u115 Z2831 115)⟩,⟨⟨Z613,Z3862,Z613,Z613⟩,Z1413,(R u41 Z2123 41),Z3071⟩,⟨⟨Z790,(R (R (R (R (R (R (R (R (R (R (R (R Z6356 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z790,Z790⟩,Z1514,Z2265,Z3270⟩⟩,⟨⟨⟨Z160,Z3508,Z160,Z160⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6470 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,Z1622,(R u115 (R u113 Z2614 113) 115)⟩,⟨⟨Z478,Z3719,Z478,Z478⟩,Z1243,(R u102 (R u101 Z1957 101) 102),Z2886⟩,⟨⟨Z682,Z3885,Z682,Z682⟩,Z1429,(R u41 Z2172 41),Z3103⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z812,Z812⟩,Z1538,Z2368,Z3291⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3540,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨Z1147,(R (R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1147,Z1147⟩,Z1661,(R Z2653 u51 51)⟩,⟨⟨(R u3 Z520 3),Z3762,(R u3 Z520 3),(R u3 Z520 3)⟩,Z1307,Z2030,(R u50 Z2966 50)⟩,⟨⟨Z755,(R (R (R (R (R (R (R (R (R (R (R (R Z6315 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z755,Z755⟩,Z1451,(R u105 Z2211 105),Z3189⟩,⟨⟨Z883,(R (R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z883,Z883⟩,Z1561,(R u39 Z2399 39),Z3307⟩⟩,⟨⟨⟨(R u39 Z309 39),Z3613,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1205,(R (R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1205,Z1205⟩,(R (R (R Z1753 u2 2) u33 33) u38 38),(R u50 Z2752 50)⟩,⟨⟨Z565,Z3828,Z565,Z565⟩,Z1358,(R u102 Z2072 102),(R u115 Z3030 115)⟩,⟨⟨Z774,(R (R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z774,Z774⟩,Z1487,Z2241,Z3232⟩,⟨⟨Z967,(R (R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z967,Z967⟩,Z1581,Z2456,Z3347⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p66592 ok66592)
