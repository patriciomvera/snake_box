import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s28512 : Store4 := (node (node (node (node (node (node (lf 72329) (lf 15415741300776) (lf 72329) (lf 72329)) (lf 8737021485) (lf 13040392777) (lf 17345864257)) (node (node (lf 20725263) (lf 25799740480) (lf 20725263) (lf 20725263)) (lf 8668436978551958) (lf 59093657) (lf 216361)) (node (lf 48839835) (lf 25953662645) (lf 52807) (lf 207203)) (node (lf 7894515137984656) (lf 43506503749) (lf 16808995413) (lf 14038130530320))) (node (node (node (lf 19991) (lf 16515789807660) (lf 19991) (lf 19991)) (lf 23802501801) (lf 28105347729) (lf 34559353569)) (node (node (lf 23798817417) (lf 16520084774988) (lf 23798817417) (lf 23798817417)) (lf 7664325145) (lf 12504570397) (lf 219447)) (node (lf 7824008820896918) (lf 97855) (lf 24755144527912) (lf 213369)) (node (lf 85543) (lf 14320680929416) (lf 66973367) (lf 13214570545176))) (node (node (node (lf 52765321) (lf 17478134064174) (lf 52765321) (lf 52765321)) (lf 25950507665) (lf 30718549) (lf 220423)) (node (node (lf 24200163477) (lf 30094707808) (lf 24200163477) (lf 24200163477)) (lf 25952610985) (lf 24068753234974) (lf 216393)) (node (lf 8732817945) (lf 25954184879) (lf 34019318445) (lf 211867)) (node (lf 12668050427016) (lf 28613133) (lf 6849983639570143324) (lf 13764863234076))) (node (node (node (lf 45425293) (lf 14180669758518) (lf 45425293) (lf 45425293)) (lf 5552519983500118036) (lf 16934844337302) (lf 217369)) (node (lf 5047131659050690568) (lf 33738290867) (lf 34553052833) (lf 217429)) (node (lf 25946308241) (lf 5769115597764845600) (lf 32275012782) (lf 27675633742)) (node (lf 5444222897855679502) (lf 29146703) (lf 131713) (lf 15414399123486)))) (node (node (node (node (lf 76429) (lf 17339889280040) (lf 76429) (lf 76429)) (lf 8737021457) (lf 13040392721) (lf 34560932593)) (node (node (lf 27829019279) (lf 17480549983296) (lf 27829019279) (lf 27829019279)) (lf 7664855593) (lf 33479307977) (lf 215341)) (node (lf 5119330266396242964) (lf 34006726325) (lf 31777383) (lf 209261)) (node (lf 39203131429) (lf 105157) (lf 65399477) (lf 19357289488))) (node (node (node (lf 70153) (lf 12392889608238) (lf 70153) (lf 70153)) (lf 25950510761) (lf 32405562057) (lf 9059872261923008)) (node (node (lf 7330463521249416) (lf 15420841574478) (lf 7330463521249416) (lf 7330463521249416)) (lf 16257413673) (lf 30257027741) (lf 213313)) (node (lf 82465) (lf 8740695599) (lf 15195216429) (lf 219513)) (node (lf 14442023) (lf 40525) (lf 17625670871256) (lf 20431022104))) (node (node (node (lf 22722978441) (lf 14042962368564) (lf 22722978441) (lf 22722978441)) (lf 6767586187497616) (lf 30714389) (lf 211217)) (node (node (lf 14433815) (lf 17484844950624) (lf 14433815) (lf 14433815)) (lf 33468803737) (lf 34284617375) (lf 212301)) (node (lf 13036175901) (lf 34276212399) (lf 15195754031) (lf 20427876376)) (node (lf 40012109867) (lf 62235341) (lf 6849983638762731580) (lf 15414130688028))) (node (node (node (lf 53820045) (lf 16517131984950) (lf 53820045) (lf 53820045)) (lf 32931932821) (lf 13042493977) (lf 212253)) (node (lf 24872563349) (lf 96829) (lf 9022690991124640) (lf 206175)) (node (lf 25946307225) (lf 34544647857) (lf 34557239985) (lf 33855425620)) (node (lf 32124526247) (lf 58565327) (lf 17347443265) (lf 17338547102750)))) (node (node (node (node (lf 101029) (lf 12530060127276) (lf 101029) (lf 101029)) (lf 6588486161) (lf 30253883081) (lf 34560926433)) (node (node (lf 74257) (lf 15420036268104) (lf 74257) (lf 74257)) (lf 8739122713) (lf 113245) (lf 219439)) (node (lf 29704403605) (lf 25953659549) (lf 31772201) (lf 215409)) (node (lf 45437605) (lf 27038279) (lf 17077431911) (lf 17474107532304))) (node (node (node (lf 10760713) (lf 14042157062190) (lf 10760713) (lf 10760713)) (lf 32397157039) (lf 8459670569717904) (lf 215971)) (node (node (lf 76309) (lf 17344989553742) (lf 76309) (lf 76309)) (lf 24878344857) (lf 33881701020) (lf 220481)) (node (lf 13027786269) (lf 17062723119) (lf 66446061) (lf 201607)) (node (lf 45699239) (lf 105037) (lf 17625670856888) (lf 17062862840856))) (node (node (node (lf 72205) (lf 24189127732) (lf 72205) (lf 72205)) (lf 21043475934259) (lf 126681) (lf 218385)) (node (node (lf 48050839) (lf 34124391526) (lf 48050839) (lf 48050839)) (lf 33468797593) (lf 17339563609) (lf 215375)) (node (lf 13036175889) (lf 34275683999) (lf 17074802255) (lf 23112230956)) (node (lf 5408123594653062180) (lf 58038925) (lf 6886012574028586078) (lf 17338278667292))) (node (node (node (lf 73231) (lf 13768889765946) (lf 73231) (lf 73231)) (lf 93751) (lf 16265818697) (lf 210207)) (node (lf 7612489329617032) (lf 16793237045) (lf 58983) (lf 215393)) (node (lf 30249665181) (lf 34544640673) (lf 9023792654426288) (lf 10877034576912)) (node (lf 32123999911) (lf 62758543) (lf 17347437121) (lf 12392084301864)))) (node (node (node (node (lf 19977) (lf 14179327581228) (lf 19977) (lf 19977)) (lf 8737018385) (lf 30253883025) (lf 34560406209)) (node (node (lf 4902734445166467080) (lf 17344184247368) (lf 4902734445166467080) (lf 4902734445166467080)) (lf 16255315481) (lf 16802691661) (lf 210231)) (node (lf 81439) (lf 25414687389) (lf 29659689) (lf 221553)) (node (lf 86693) (lf 102985) (lf 13167629952672870) (lf 11840181000216))) (node (node (node (lf 9804456457) (lf 23383821358) (lf 9804456457) (lf 9804456457)) (lf 32392960681) (lf 24425045) (lf 210183)) (node (node (lf 11422415381) (lf 32242196564) (lf 11422415381) (lf 11422415381)) (lf 33470902967) (lf 13044063775) (lf 206149)) (node (lf 8732818961) (lf 17062190623) (lf 32408705709) (lf 217469)) (node (lf 6486041818646664) (lf 24418885) (lf 25992905942074) (lf 11840717871132))) (node (node (node (lf 10346576397) (lf 17478939370548) (lf 10346576397) (lf 10346576397)) (lf 48852147) (lf 114327) (lf 208151)) (node (node (lf 7659074069) (lf 17350626701426) (lf 7659074069) (lf 7659074069)) (lf 16524273179) (lf 6345578553394896928) (lf 202067)) (node (lf 30241275549) (lf 17331155505) (lf 34288819919) (lf 24991279162)) (node (lf 8316454338906252) (lf 29139535) (lf 9024756340341950) (lf 12528181079070))) (node (node (node (lf 6316368399) (lf 14044572981312) (lf 6316368399) (lf 6316368399)) (lf 5588619561984085014) (lf 12111683244042312) (lf 208165)) (node (lf 7926987291) (lf 8740166173) (lf 125605) (lf 221537)) (node (lf 30249665169) (lf 9020487664492704) (lf 61043) (lf 12388863076368)) (node (lf 32123997839) (lf 10892382737) (lf 17346912865) (lf 13766473846824))))) (node (node (node (node (node (lf 76425) (lf 22578514984) (lf 76425) (lf 76425)) (lf 6589012497) (lf 15187876425) (lf 17345856065)) (node (node (lf 20733455) (lf 16518474162240) (lf 20733455) (lf 20733455)) (lf 8668436843023510) (lf 65385161) (lf 219433)) (node (lf 80413) (lf 25953662637) (lf 52775) (lf 209251)) (node (lf 7894515137982608) (lf 43508602949) (lf 16271059509) (lf 14175569484816))) (node (node (node (lf 36375) (lf 17065547195436) (lf 36375) (lf 36375)) (lf 25950510765) (lf 32405562061) (lf 34559353537)) (node (node (lf 28097987217) (lf 17069842162764) (lf 28097987217) (lf 28097987217)) (lf 16255314473) (lf 16801638941) (lf 212283)) (node (lf 7824008820896910) (lf 8740697655) (lf 121453) (lf 214393)) (node (lf 12341799) (lf 14870436743304) (lf 127609) (lf 13764326363160))) (node (node (node (lf 44380809) (lf 12531133869108) (lf 44380809) (lf 44380809)) (lf 32397157033) (lf 24422933) (lf 206089)) (node (node (lf 77335) (lf 16522769129568) (lf 77335) (lf 77335)) (lf 33470902965) (lf 59096783) (lf 197963)) (node (lf 13027785241) (lf 25954184863) (lf 122479) (lf 217471)) (node (lf 12668050425992) (lf 5984586550283110412) (lf 6849983639570143292) (lf 14039741143068))) (node (node (node (lf 53813901) (lf 24457553974) (lf 53813901) (lf 53813901)) (lf 5552520258781464596) (lf 111193) (lf 218393)) (node (lf 5047131659991002120) (lf 25416259227) (lf 34553051809) (lf 199001)) (node (lf 30241275537) (lf 5769115597763797024) (lf 34154060974) (lf 30091558996)) (node (lf 5444222897720151054) (lf 24944143) (lf 17347443321) (lf 21236337694)))) (node (node (node (node (lf 101005) (lf 17477328757800) (lf 101005) (lf 101005)) (lf 15183667759) (lf 15187876369) (lf 34560930545)) (node (node (lf 27829026447) (lf 14045646723144) (lf 27829026447) (lf 27829026447)) (lf 7664855577) (lf 30255977113) (lf 210223)) (node (lf 5119330266396242956) (lf 25416260253) (lf 29675081) (lf 205711)) (node (lf 39205228581) (lf 101959) (lf 66448053) (lf 16512031711248))) (node (node (node (lf 6562313) (lf 12530328562734) (lf 6562313) (lf 6562313)) (lf 23802499729) (lf 30253879953) (lf 9059872259817664)) (node (node (lf 7330465535302796) (lf 27678788686) (lf 7330465535302796) (lf 7330465535302796)) (lf 16257413657) (lf 34016180893) (lf 215361)) (node (lf 4437326361) (lf 8740695583) (lf 16805829165) (lf 221561)) (node (lf 27024935) (lf 86547532) (lf 17625670871224) (lf 15413593817112))) (node (node (node (lf 27017945737) (lf 14180401323060) (lf 27017945737) (lf 27017945737)) (lf 8457467243090064) (lf 6128983214411515924) (lf 213265)) (node (node (lf 19111270166551) (lf 32242196582) (lf 19111270166551) (lf 19111270166551)) (lf 25952604825) (lf 66961103) (lf 216397)) (node (lf 8732815889) (lf 34276212383) (lf 17075330639) (lf 20964747292)) (node (lf 25144679083) (lf 54893197) (lf 9024618093459644) (lf 20967902236))) (node (node (node (lf 53828237) (lf 17066889372726) (lf 53828237) (lf 53828237)) (lf 6627330676574356) (lf 16263719497) (lf 217373)) (node (lf 6484940155332744) (lf 8740173365) (lf 9022690991120544) (lf 207763)) (node (lf 30241274521) (lf 25952608929) (lf 17624595028176) (lf 34124385364)) (node (lf 32128197295) (lf 62759631) (lf 17347441249) (lf 17475986580510)))) (node (node (node (node (lf 13491068016776) (lf 13217254899756) (lf 13491068016776) (lf 13491068016776)) (lf 8737020433) (lf 32401366729) (lf 34560926401)) (node (node (lf 6581132813) (lf 26873482312) (lf 6581132813) (lf 6581132813)) (lf 16257413687) (lf 13043542605) (lf 197939)) (node (lf 6625678181607564) (lf 25953655453) (lf 27038249) (lf 216433)) (node (lf 45437605) (lf 27041351) (lf 17077431863) (lf 10740669364248))) (node (node (node (lf 19149321) (lf 14179596016686) (lf 19149321) (lf 19149321)) (lf 32392961681) (lf 8459670569193616) (lf 218023)) (node (node (lf 7121154581) (lf 17482429031502) (lf 7121154581) (lf 7121154581)) (lf 33468804789) (lf 33880905884) (lf 222127)) (node (lf 4437324305) (lf 17062723103) (lf 63298253) (lf 212349)) (node (lf 47799463) (lf 24420941) (lf 17625670332600) (lf 17337741796376))) (node (node (node (lf 6047408653) (lf 16516863549492) (lf 6047408653) (lf 6047408653)) (lf 25146780339) (lf 111255) (lf 220433)) (node (node (lf 48053911) (lf 17074674001008) (lf 48053911) (lf 48053911)) (lf 6768137019150488) (lf 6345578553394901072) (lf 216399)) (node (lf 21650815641) (lf 98881) (lf 17074802223) (lf 23380666414)) (node (lf 5408123594653059084) (lf 8318658068973708) (lf 6886012574028586046) (lf 17475718145052))) (node (node (node (lf 8135183) (lf 24994434106) (lf 8135183) (lf 8135183)) (lf 5588619561984091174) (lf 13042487833) (lf 198949)) (node (lf 7612490269928584) (lf 8740170285) (lf 92857446) (lf 217441)) (node (lf 25946305169) (lf 6803665794982048) (lf 17624595013808) (lf 11564229349392)) (node (lf 32128196267) (lf 8389164252630158) (lf 17347428929) (lf 12529523256360)))) (node (node (node (node (lf 36361) (lf 23115376684) (lf 36361) (lf 36361)) (lf 15183667753) (lf 32401366673) (lf 34560402145)) (node (node (lf 4902734447180520460) (lf 17481623725128) (lf 4902734447180520460) (lf 4902734447180520460)) (lf 8739121705) (lf 13043538461) (lf 213303)) (node (lf 12767215131) (lf 34006723229) (lf 31756841) (lf 201079)) (node (lf 47536805) (lf 5911824443228325896) (lf 66974455) (lf 11977619954712))) (node (node (node (lf 9293627408785417) (lf 16516058243118) (lf 9293627408785417) (lf 9293627408785417)) (lf 25950509713) (lf 30716501) (lf 214279)) (node (node (lf 41235093) (lf 33317512276) (lf 41235093) (lf 41235093)) (lf 24878338713) (lf 17071128095) (lf 211273)) (node (lf 13027786257) (lf 25954186935) (lf 66443981) (lf 219517)) (node (lf 12668050427044) (lf 28613189) (lf 34291971771) (lf 12390473689116))) (node (node (node (lf 18427031855117) (lf 13218597077046) (lf 18427031855117) (lf 18427031855117)) (lf 92725) (lf 126663) (lf 211225)) (node (node (lf 5046004109876406280) (lf 17488066179186) (lf 5046004109876406280) (lf 5046004109876406280)) (lf 5660817894048293930) (lf 6345578553393848352) (lf 205139)) (node (lf 21650813585) (lf 5766898775895334944) (lf 34288819887) (lf 25796585536)) (node (lf 8316454742345868) (lf 21274127) (lf 9024756338244798) (lf 13215375851550))) (node (node (node (lf 10611335695) (lf 14182011935808) (lf 10611335695) (lf 10611335695)) (lf 25683650215) (lf 12111682303201304) (lf 211241)) (node (lf 37864619035) (lf 16794286637) (lf 32811092132) (lf 197987)) (node (lf 6766484524183696) (lf 9020487663444128) (lf 63091) (lf 12526302030864)) (node (lf 8386960926002318) (lf 15192072783) (lf 17346912833) (lf 14041351755816))))) (node (node (node (node (node (lf 84617) (lf 16515252936744) (lf 84617) (lf 84617)) (lf 8737021481) (lf 10891858449) (lf 17343758913)) (node (node (lf 23529857679) (lf 17068231550016) (lf 23529857679) (lf 23529857679)) (lf 94777) (lf 56988313) (lf 208171)) (node (lf 8194894349) (lf 25953662621) (lf 29150759) (lf 199017)) (node (lf 84517) (lf 53842629) (lf 16807930421) (lf 19357280272))) (node (node (node (lf 36391) (lf 17340426150956) (lf 36391) (lf 36391)) (lf 23802501777) (lf 30253882001) (lf 34559345345)) (node (node (lf 6203464102779016) (lf 17344721118284) (lf 6203464102779016) (lf 6203464102779016)) (lf 16255314457) (lf 16801634845) (lf 209815)) (node (lf 7824008820894862) (lf 8740697647) (lf 16806894157) (lf 215971)) (node (lf 14438951) (lf 14871377054856) (lf 33878585) (lf 14039204272152))) (node (node (node (lf 52769417) (lf 13218328641588) (lf 52769417) (lf 52769417)) (lf 32392958609) (lf 30714437) (lf 206093)) (node (node (lf 8139287) (lf 17072526517344) (lf 8139287) (lf 8139287)) (lf 24877814425) (lf 66962143) (lf 200011)) (node (lf 8732817937) (lf 34276212407) (lf 17075330663) (lf 19354134544)) (node (lf 87595) (lf 54893253) (lf 6849983639570135100) (lf 14177180097564))) (node (node (node (lf 27560059533) (lf 15417620348982) (lf 27560059533) (lf 27560059533)) (lf 32930883221) (lf 13042494025) (lf 220441)) (node (lf 5047131659991001096) (lf 33737762459) (lf 9022690991124688) (lf 201055)) (node (lf 30249665183) (lf 5769115597495361568) (lf 123505) (lf 32241667156)) (node (lf 25682075303) (lf 6020685853485730830) (lf 17347443313) (lf 16513910759454)))) (node (node (node (node (lf 84629) (lf 11980304309292) (lf 84629) (lf 84629)) (lf 15179472401) (lf 13040390673) (lf 34560930529)) (node (node (lf 27694538895) (lf 14183085677640) (lf 27694538895) (lf 27694538895)) (lf 16255315509) (lf 33479307929) (lf 215343)) (node (lf 5119330266396239884) (lf 34006726317) (lf 29675049) (lf 211313)) (node (lf 39205230629) (lf 13845172807) (lf 33888004788) (lf 17061789099024))) (node (node (node (lf 10756617) (lf 13217523335214) (lf 10756617) (lf 10756617)) (lf 32392961705) (lf 32401363601) (lf 9059734283993280)) (node (node (lf 7330465535302792) (lf 16520353210446) (lf 7330465535302792) (lf 7330465535302792)) (lf 16255308313) (lf 34015124125) (lf 217409)) (node (lf 4437326353) (lf 17062723127) (lf 25030561946156) (lf 199555)) (node (lf 27029031) (lf 106189) (lf 9024343486083256) (lf 20431031320))) (node (node (node (lf 27022144137) (lf 24189118516) (lf 27022144137) (lf 27022144137)) (lf 91699) (lf 114393) (lf 215313)) (node (node (lf 24603603607) (lf 33317512294) (lf 24603603607) (lf 24603603607)) (lf 33470902953) (lf 66961055) (lf 221517)) (node (lf 13027783185) (lf 25683648159) (lf 17075330607) (lf 21233182750)) (node (lf 48848043) (lf 58038981) (lf 130687) (lf 16513642323996))) (node (node (node (lf 27560065677) (lf 17341768328246) (lf 27560065677) (lf 27560065677)) (lf 8597655513548948) (lf 11967697433) (lf 218397)) (node (lf 7610840062175368) (lf 8740173357) (lf 9022690990071968) (lf 211297)) (node (lf 25946307217) (lf 34544644785) (lf 17624595028144) (lf 10464717713424)) (node (lf 32124526223) (lf 54894223) (lf 17347441217) (lf 11842328483880)))) (node (node (node (node (lf 7689) (lf 13767010717740) (lf 7689) (lf 7689)) (lf 15183667757) (lf 28105872017) (lf 34560406257)) (node (node (lf 4901607445747996680) (lf 16519547904072) (lf 4901607445747996680) (lf 4901607445747996680)) (lf 7664849433) (lf 16802691669) (lf 212277)) (node (lf 7753502233798796) (lf 34007775917) (lf 31777353) (lf 218023)) (node (lf 47534757) (lf 54366919) (lf 16271593015) (lf 10878108318744))) (node (node (node (lf 19157513) (lf 23383812142) (lf 19157513) (lf 19157513)) (lf 25950509737) (lf 58965) (lf 220075)) (node (node (lf 11416121877) (lf 30094704724) (lf 11416121877) (lf 11416121877)) (lf 25952612009) (lf 114271) (lf 198981)) (node (lf 8732818969) (lf 17062196791) (lf 63298221) (lf 213919)) (node (lf 86569) (lf 28615245) (lf 128635) (lf 17475181274136))) (node (node (node (lf 10342375949) (lf 17066620937268) (lf 10342375949) (lf 10342375949)) (lf 47802547) (lf 114375) (lf 197911)) (node (node (lf 78361) (lf 17349552956528) (lf 78361) (lf 78361)) (lf 8738943295645864) (lf 6344487631432228896) (lf 221519)) (node (lf 21650815633) (lf 8740698681) (lf 14925209135) (lf 24185972788)) (node (lf 6626779844921484) (lf 106063) (lf 6886012574028577854) (lf 11566108397598))) (node (node (node (lf 12329487) (lf 17067426243642) (lf 12329487) (lf 12329487)) (lf 5588619561984091158) (lf 16265818649) (lf 199973)) (node (lf 7612490269927560) (lf 8740170269) (lf 125677) (lf 218465)) (node (lf 30241272465) (lf 9020487664496816) (lf 17624594489520) (lf 11839107258384)) (node (lf 32123999887) (lf 107089) (lf 17346916961) (lf 12804401165352)))) (node (node (node (node (lf 11791) (lf 15416278171692) (lf 11791) (lf 11791)) (lf 15179469329) (lf 30253882057) (lf 34560402113)) (node (node (lf 4902734447180520456) (lf 15420573139020) (lf 4902734447180520456) (lf 4902734447180520456)) (lf 8739121689) (lf 16802691613) (lf 214327)) (node (lf 12767215127) (lf 34006719133) (lf 24755147164744) (lf 203659)) (node (lf 88741) (lf 14871377054916) (lf 34290921143) (lf 12389936818200))) (node (node (node (lf 40182409) (lf 17065815630894) (lf 40182409) (lf 40182409)) (lf 32397157037) (lf 23374357) (lf 216327)) (node (node (lf 47526549) (lf 33855431764) (lf 47526549) (lf 47526549)) (lf 33468804777) (lf 17070595615) (lf 213321)) (node (lf 13036175903) (lf 25954186911) (lf 66443949) (lf 221565)) (node (lf 12117354301576) (lf 20220429) (lf 66188986) (lf 12527912643612))) (node (node (node (lf 18427031861261) (lf 13768352895030) (lf 18427031861261) (lf 18427031861261)) (lf 5552520258781471780) (lf 102039) (lf 213273)) (node (node (lf 5047130009783248904) (lf 17488603052146) (lf 5047130009783248904) (lf 5047130009783248904)) (lf 25685227179) (lf 6345578553125412896) (lf 209235)) (node (lf 25946308249) (lf 5769115597764849712) (lf 32409231023) (lf 26870327368)) (node (lf 89647) (lf 24944199) (lf 9024755801373886) (lf 13765131669534))) (node (node (node (lf 10615529999) (lf 25799731264) (lf 10615529999) (lf 10615529999)) (lf 8668436978558102) (lf 59093705) (lf 213289)) (node (lf 25140476571) (lf 16794286621) (lf 56935) (lf 200035)) (node (lf 7892384431026320) (lf 100933) (lf 58931) (lf 13213496803344)) (node (lf 90673) (lf 13040393745) (lf 17346904641) (lf 14178790710312))))) (node (node (node (node (node (lf 101001) (lf 17065010324520) (lf 101001) (lf 101001)) (lf 6589010449) (lf 15192072781) (lf 34560932601)) (node (node (lf 27824824975) (lf 17343110505536) (lf 27824824975) (lf 27824824975)) (lf 8739122741) (lf 65385113) (lf 212269)) (node (lf 12489861645) (lf 25416264349) (lf 31247943) (lf 199021)) (node (lf 7125357093) (lf 103109) (lf 66450165) (lf 15412520075280))) (node (node (node (lf 9223120956693512) (lf 17477865628716) (lf 9223120956693512) (lf 9223120956693512)) (lf 32392961709) (lf 32401365649) (lf 34557248193)) (node (node (lf 7329364009621640) (lf 17482160596044) (lf 7329364009621640) (lf 7329364009621640)) (lf 8739115545) (lf 34016180941) (lf 211265)) (node (lf 7824008685366414) (lf 17062723131) (lf 16806894125) (lf 217465)) (node (lf 27021863) (lf 14871377053832) (lf 6777925770117427256) (lf 14176643226648))) (node (node (node (lf 52777609) (lf 13768084459572) (lf 52777609) (lf 52777609)) (lf 32397157009) (lf 22317589) (lf 208141)) (node (node (lf 14430743) (lf 17347405472864) (lf 14430743) (lf 14430743)) (lf 33468803753) (lf 59096735) (lf 203083)) (node (lf 13027785233) (lf 25954180767) (lf 15195754063) (lf 11565299945496)) (node (lf 7931189803) (lf 58041037) (lf 6849983639568037948) (lf 20967893020))) (node (node (node (lf 45431437) (lf 24457563190) (lf 45431437) (lf 45431437)) (lf 32932983477) (lf 16265818709) (lf 197915)) (node (lf 24870465173) (lf 6697975103968410) (lf 7931769028452512) (lf 203103)) (node (lf 21650289297) (lf 25954181793) (lf 6633810031209914416) (lf 33317506132)) (node (lf 23802498703) (lf 54894279) (lf 17347443297) (lf 17063668147230)))) (node (node (node (node (lf 101013) (lf 12392621172780) (lf 101013) (lf 101013)) (lf 8737020457) (lf 15192072721) (lf 34560930497)) (node (node (lf 27694546063) (lf 26873473096) (lf 27694546063) (lf 27694546063)) (lf 8739122729) (lf 17072551989400) (lf 216367)) (node (lf 25409436309) (lf 25953659565) (lf 31772233) (lf 213361)) (node (lf 24338846373) (lf 20746823) (lf 126583) (lf 17336668054544))) (node (node (node (lf 19145225) (lf 13767279153198) (lf 19145225) (lf 19145225)) (lf 25950510737) (lf 32405562001) (lf 213919)) (node (node (lf 7330465535301768) (lf 17070110598222) (lf 7330465535301768) (lf 7330465535301768)) (lf 24878344873) (lf 33881701068) (lf 219457)) (node (lf 8732818973) (lf 8740691487) (lf 25028950530092) (lf 200059)) (node (lf 24607806119) (lf 105676) (lf 17144231342264) (lf 16513105453080))) (node (node (node (lf 13766483845257) (lf 15417351913524) (lf 13766483845257) (lf 13766483845257)) (lf 7933291059) (lf 111303) (lf 216337)) (node (node (lf 41759383) (lf 33855431782) (lf 41759383) (lf 41759383)) (lf 33470902937) (lf 115297) (lf 210255)) (node (lf 13036175897) (lf 34275684015) (lf 15195741743) (lf 22575360040)) (node (lf 88621) (lf 62241485) (lf 17347427903) (lf 17063399711772))) (node (node (node (lf 14041899671693) (lf 17479207806006) (lf 14041899671693) (lf 14041899671693)) (lf 8597930794895508) (lf 16263719449) (lf 220445)) (node (lf 7612490269928596) (lf 16794286651) (lf 9022690721636512) (lf 213345)) (node (lf 30241274513) (lf 34544644769) (lf 16593399685296) (lf 10739595622416)) (node (lf 23533014671) (lf 54365839) (lf 17347437153) (lf 11979767438376)))) (node (node (node (node (lf 11785) (lf 14041888626732) (lf 11785) (lf 11785)) (lf 15179471377) (lf 32405562063) (lf 34560406241)) (node (node (lf 4902733345654839304) (lf 17069305291848) (lf 4902733345654839304) (lf 4902733345654839304)) (lf 16255315497) (lf 13043542557) (lf 214325)) (node (lf 7753502637238412) (lf 34007775901) (lf 31777321) (lf 219505)) (node (lf 47534757) (lf 54104263) (lf 17076899383) (lf 11565303091224))) (node (node (node (lf 5509489161) (lf 15416546607150) (lf 5509489161) (lf 5509489161)) (lf 23801975441) (lf 88663124) (lf 222127)) (node (node (lf 11422413333) (lf 29936724) (lf 11422413333) (lf 11422413333)) (lf 25952611993) (lf 17071128143) (lf 204101)) (node (lf 13027786265) (lf 17062194719) (lf 34020383437) (lf 215421)) (node (lf 5334235587691431944) (lf 21273101) (lf 17078482491) (lf 11565839962140))) (node (node (node (lf 10346570253) (lf 17341499892788) (lf 10346570253) (lf 10346570253)) (lf 48851123) (lf 126687) (lf 200983)) (node (node (lf 7659074071) (lf 17486992434288) (lf 7659074071) (lf 7659074071)) (lf 95803) (lf 6345578553394901024) (lf 197971)) (node (lf 25946308253) (lf 8740172337) (lf 17074789935) (lf 24454408246)) (node (lf 8315629705185420) (lf 24945231) (lf 9024756340350174) (lf 11840986306590))) (node (node (node (lf 20718095) (lf 13769695072320) (lf 20718095) (lf 20718095)) (lf 5588619149531696150) (lf 16263713305) (lf 207141)) (node (lf 79387) (lf 16794286645) (lf 125637) (lf 220075)) (node (lf 30249665177) (lf 9020487664496800) (lf 60019) (lf 11976546212880)) (node (lf 32128196263) (lf 13040393801) (lf 17346916929) (lf 13216718028840)))) (node (node (node (node (lf 36367) (lf 23115385900) (lf 36367) (lf 36367)) (lf 15183667729) (lf 32401365705) (lf 34560393921)) (node (node (lf 4902734447180519432) (lf 27410353228) (lf 4902734447180519432) (lf 4902734447180519432)) (lf 16257413685) (lf 16801638989) (lf 217399)) (node (lf 5155429569598860302) (lf 8879681321920668) (lf 24755147164712) (lf 211321)) (node (lf 92837) (lf 7614145052117128) (lf 65400503) (lf 12527375772696))) (node (node (node (lf 44376713) (lf 17340694586414) (lf 44376713) (lf 44376713)) (lf 32392960657) (lf 24422981) (lf 218375)) (node (node (lf 47528597) (lf 34124391508) (lf 47528597) (lf 47528597)) (lf 33468804761) (lf 24068753505822) (lf 214345)) (node (lf 4436800017) (lf 34276212411) (lf 62233261) (lf 210303)) (node (lf 12667110115464) (lf 24418829) (lf 129661) (lf 13215107416092))) (node (node (node (lf 41230989) (lf 14043230804022) (lf 41230989) (lf 41230989)) (lf 5552520258781471764) (lf 126615) (lf 214297)) (node (lf 5047131659991002132) (lf 25416263323) (lf 34553052893) (lf 212309)) (node (lf 30241275545) (lf 5769115597764849696) (lf 34154340046) (lf 27407198284)) (node (lf 5444221935647476750) (lf 20745743) (lf 8989227831901374) (lf 21236328478))) (node (node (node (lf 12336655) (lf 15418962526272) (lf 12336655) (lf 12336655)) (lf 8668024526163094) (lf 65389273) (lf 214313)) (node (lf 48838811) (lf 16793233949) (lf 61031) (lf 204131)) (node (lf 7894515137984664) (lf 11428729413) (lf 125557) (lf 13763252621328)) (node (lf 6589012521) (lf 15187877393) (lf 17345864289) (lf 22578505768))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8838552dc02a04d535b1c3889d327d35a32754b348d86c91c2c8ba1c2873d52bc1a215d81e552ac8fa529c83a1d343eb0fa833a0eb54a330493dd527c83e1d352eb19992e9158c56205e81e137ccb3e4884c6f37c8c6e072549b15e93cd37bcd5a3578e2a37b8c9e331813a00e9365525c5e61ad54930608025523c162009474f1c2874d18bc62e256822d29cca7249f548b06281c539acb0e27d4d4739a8d45492c95249289d722689d5521c19e0ae9445520c91a272547f039813949fc3ae49f83b5519d46604b52ab2c492a951ecb12137547726382ca069943151cc45a51bc35e0dd4bb71a48bb551ac13a1db8129519c77a1cd546304e945f00e81c5516c98e0b289d939ecd6639e4a6f2538a6e1e954572538a761e954430ac9441514c98e0ac89d11e3c9da1e389d1513cc462ba541f2d0941d512c59e3118b61511c99a511532f0b8932d511c696092544323e883a254898e273543f23f898e230543b26288fe2305437121837550cc686092542f2c489f550ac8fe2d854272418b61399ce6a3998b89507c9025074d7f3268e4a35f8735508c81a26a541f26288c1506c6a20924d2f3928d2d505c33a00954133368e75066c6860668241503c4f207a86b94fbc3224fb540b196850e1af54074d1813d47fd1fe2e254033108ae918aca7a18a53ff3058ab62b653fb16393f701f83851e3c78e1d74e3b1d787623b08d8f1d58d8e36cce3a36c886d3b0c9e23b053f301e817607653ef11c83854fac3fa0e1478b1e5878a00953e721392d14f8c7fa0a881354f7cada1e48ae54f6c90a02281e14d0c80a01787864d081314f5c41203a82a201791f1364ce6a36487854f4d1fe1b053cf2cf8b614f2cb3e4f1c90e2d84d3b0438155346c4f20f08d3a3928d194f0d1ee04f53bf09e823e26d53bb04481554edd1c626a53b31a88bbd4ebc5f61b053ab10785f61b253a736589b94c8c46e4c84d0f1158d0d4e8c83e209875d0e8c5da0e8539f0308151343c10a05243a734383a54a6d29a2b3539b24d89b94e5c836213875d498d2621b253930fe8acd4e3d336377462b18a83b54e2c1ca475c13e32fd1d632f4d973798c671e18c663654ce334c8cb508fcce208f538737789b90cac32a0e1538319486b54dfc82e211875d4ded1f61b253771c2889d4dcc4c64dbd22632e425f09785ea1b252cb01e92c9360ce2a3604c6f31b8cc94dac0ee04e53670a581c54d8c65a13c535f37b8cc5056c9de1f489d1055c15600081594d6cc6633081c531fc04e31f8d754d5c0be0535353196933147dd1f632f534f2e491fe1b2534b33e84c547fd1fe39953471e193433258e6a364522f0c385e61314d2b48b83c133ecd2a39a8cf9334c6560868cd21af533f34783c1340ce2a340533b39f8c914cdce6a3994c7331c804d486c0e608f921a04e533349684f131fce8231c4c6b0138c6a31f532f20e8952277532b39f8d4d4c9c82a210875d344c832212875d33fccfe34483a54c8c58e0c783854c7c8fe276467719d84ad4c6c48e213815d495c5a249553171e287454c4cb122d9530f25487a5318cc6232f530b48389b54c1c48e20d81594bdc0c60b992f54c0c5a207852ff053815e119811d4bec1a207852f7053815e117811d4bccc324bbcb0e2d952eb48d86c54b9c3220de4ce33388e8237652e305d89654b7cc4e2764d333a08d3136fc87e26e4d133928d11173c3961734c5f3178dbe22552db05687960524ceb3988ce9395cc6e39552d716881e5227c742227874d336cc6a33652d31228ae94b3c4560d783794b2c0c60ba884a05743730d783714b1c17600952c33318dee39452bf031884a0bc84820574ca33288dee38b52b720c82ea4ad52bb3928d394adc112056526f328926e1b052b331a8ca14abc17a4aac4de136860212c52a73458c914a8c7461f3874d4a7c112054529b3798e2738a8e25347cc663474d173a08d154a4c2e64a452970b992394a4c56e079528f05487e22b7528b1a28bb94a1ce4637852833998e6a390527f181839938ccc6e38c527b18784dd49dc4f231a8d4149cce46326526f31a8d5d49ad1ce32e522f48b8d15499c9ba498cd5e37acdee37a4e473928e45497c14a1f6815d496c6c607ad22e34c41d707a88a60754cd347f8cd1495c2ea07952531c48025493cd163a08e19492c2de21289dd491c4860e052431a1850148fc596079523b243859e07952373278e2a3565217013812a4858c7148cc72a241873948bce82353522b354922739a8d29488cb122d7521f04e87ca3248e82367521b33892173a08c911edc12a1ed813d484c9b647b8139483cc6e37c520b3048ad5481ce2a32752031168add0e8c4020e886c2343cd0e47fce6a35451fb33f91f73928d5547cc13a26e91ef3278e2a37951eb31a8dea479c9ae1eb89b9478cd561b251df2b487a5476cd7e475ce4a32651d33928cfd473ce6a3344e7f3a08e7d472ccbe3928de1471cde2470ce4a35f43a3176838e0e851bf11b832203083b5) (ReplayFast.packedGroup 6 0x25887a55a5d696079523b48e969700181dd5a4c2ae08b55530df84521b895515a1d68630c88a22d5568f1c3808a009568b30b92ed5a1c59a4bc56832c3967f2cd8c0e2d4567b10b86fe2499405484c0f625c92111bbc2ae1bb40f309d80f10ecc39a0ec56730a6967159dc2e2259567301b8139530d38e2e252032ae92011efc7fa221888e1cd87ba1ef94c159bc5e612e566b11c9639599c2a23019625598cbfa584536f263890227344c34db84c1597c96e26d55c72c595c5596c63613756571689536594c8be078560f0bb960d593c1fa090564b0a295e9091c1fa091564724c89b9590cde2326829a57c813d269c96e2f389a558fc92a26c530f211930d30eca6230e963b2ba87d62b6563729a83b5583c9021678c4a583923958cc92e0a395dd58bc33a18a4d0f0b08d0d0fdc69a0fd562b4ae8de1532c48e532562724989b9588c2ea24081e5264c992506561f06792d534ec2c234e49af25d826e26b561b2d489f2494561723f95b5494c0c649456130a789b9583c8be2d8560b0cf96072c589f5515d45606f56032c584dd57fc37a0e1857a0d9542f0cf942d57ec2e657dc07a057536f4db81c94bec90e4be55f31db877e26e55ef0c983b5543c90e54354574c28cc935bc71251547071c18d6e36855eb17e86c9182c8fe52e422718281fa0348225579c1a215855e31968b261394117045868e09255df2338bfe26e55db53d94f9575c84e1238a6651353b74ed8735574ccc206e4cff33f836d49ed3362e143370cd9279328cca22b355cf12193dd4d1d34604b52874a18b4d572c6822b155c718d8b9516fc5be07f40db29f846a0c980d9570c59a0e155bf313847a29a88532148ae956ec2521e355b73108b654ded37a07255b323f8c42500898a56bcad61198ac556acb421a78bb9262c98a30889d9569c5d229d894e30b8b95562c5fa56249d7211894e30d89d5476d1da04f55a32bf8c5d567c1ca566c9222bf94bd534c846534559723f8739564cb3e230558f23f8c4a15c93cd534c486534558b2518219534ca6653455870588219283c35a064865631d8a0e13c558329984722ba51fb47e86b955fcad6116898a2b1557b17486421bc55771218ae955cc77e04c556f0398c714c4c5864c4556b23689dd559c9fa2b3556316594e9471c8ca471555f17e8219556c5a24fb55570fe8bc22ba55535268365553cc0a10f93c14b5c90e4b5464b3478de50e8c64a0e8554b24a8b0239655472418b363058b5227a8ae954ac8be54a94f5550c89200b81bd54fc18e05b81bd54ec32e2c58a6227d540702b8a5250155371688b5d54cc30a0db4dd32c38dd152dd4b604f552f53d81e154ac9ee2d7552726e8de23188e4627f9515548c32618a551f2c4951b2cf8b55545c1ca2248b4d544c6fe27751c726e91c6277550f2cd8b51542c48e51355070cb942d540c8a22d951db47689dd53fc16a52f9249504d41208654bf3178cb94e1c8de492531723f8e81492c16a0724e831668c4a2d84e632129249397c9ba47b812d396cc5e4e14e4b4c5874d38ac58a0754e1721580821cf4e070998139380c8521ce49df2808735275c9d6277485b216874137fc2a210c813d37ecc620724df70fe850a0e14dd72418745374cc2a2d94dc322888b61d14d4b2d08bb933ccd4a33c4c8f3528c8d32ccd4a32c4d0b3528d0935ccdd635c4c8b3758c89321cdd63214dbb3758dd136bce1636b4d6f3858d6d36ace6236a47573988755369ce623974d9f3968da5362ce5a3674c833968c81333ce5a3334cab3968ca9349ce5a3494d673598d891e1cd661e147cb38a87c931dce4a31d4d873a08d8531cce8231c49e738189e536dce022794daf37f89e536acdfa2794da737d89e5225cdc2225486f36e886d368cdb621b4d9f36b886d1f2cda61f24d9b36887c9362cdaa1f24d8736787c91e1cd9a1e147573628755320cd861d5404f320804d31dcc7601354bb1598df10fac44e0fa543b06294bd4f5c44252e52f720693d54a3c75a4bd52572cd943920dc8364a3524b0b7924948bc53648b4093024925553bc09a53b431f11a831d0dcc56a0dc46071118605245c2ea2454a6f2118a6d4fcc2ce4fc541f068941d066c2ba06652bf01f92bd488c58e4884b732bd8b712cccaf22cc4ec321a8ec153ec90a07953c34f089b953dc8a622e874553cc1ca32fccbe04e52c34b081c953bc90a52b52834a08b8553ac46a52e461f2c39161036c62603683b50c7c31e18783b519dc0ea4d044ff140867613f54e716581d6006890e52b8386538c37e1148365535d4da1d746db1d794d621289024bd819e51686da07954df06781d903cc0f204d54db242949d4c6c0c64c654d721280c605754d33138ae9533c62205f822d532cc462b9432b1608329531d1ca06f54c304e91ee26a43731148371244cc4a244878d52fc26603981c632f812d475d1d6071527702a813d181c6060e583a9052c46e0308149245c85624589cd31ece2a31e804d331d27633154bb)) (q (ReplayFast.packedGroup 6 0x262584b01e984947ac92e0a491e9494c33201f925133eccfa5ef586321380c61e9585f34b922d616c45a2b1585705b9389614cbf24f0584f476887e4f046db01e86d94a3c07a4a3584b05e833e4944d0f0318d0d080c22e08a82ae08053734dc81c9505c18250555f721395f54b1c0d24b1584739196f1610c48a60fc07e057583b2128d6d60dc4560475417035871250558330358a7e0ce83b560bc44e046582b16484dd609cbee592582348d8129316cbba2ef8b7631657e31f181394e0c4024e0568f16584860e1511f3ae911d45ccdae45c4f0b3a28f091c6c71a5a3423f09b823d553c81e55347bf21e87bd545c8de545555b021955937bc05637b56ff2409821599c8ce59940230218021519c80a51953cb15f93c903cc27203c56e71c996fd264c1a6264546301594615b1c2665b9567b0a396c5590c81259052bb2039679484c7fa4844a0f4ae8a0d552cbea552540710b9405536c08a536470b22987095dcce923d44cff0c38cfd5c3c9765c35657243965548ec90e48e543b01594395d4c86a5f84e070649771359c05638140f703d8d650fdc35e0fd55e314995e154ac8a654a539f069975130fc2e230f523301f939d19ec82648c424719e82454dbc2be4db55632988e694bec57e4be552311a9521246c09a558414b01f8149024c91a0244ebb21a8eb93a2c86a3a24eab21a8ea936bc86a36b4ea321a8ea13b2c86a3b24ebf21a8ebd128cafa12858231d6819e0af81da5c2936e05d8c3625944e7242808a07641eb1b181ea13954d724293a202296ce1ca94d5607ca1e440581b4e58155605c54e0a081b5604d4be072580f0a48bfa25185fa3578d52336933656288922e4423f25d89ae062823d602c59a02194e9184c08616881d512cc4aa18484b1601c48630e58032fa96455ffc0563798de24818c62517812d482ca6248257fb1b08d5a35492064cd94b61d98b912c9cbd62c98b4d54bc8ce54b4e9321a8e91599cc060a8926254bc81259940230e18022006952d5fdc8261ca870e1d057f340197ef21a8e9d5fac2a226c57e73b48ed659f97e32788b0e3b457df2cd8ed55f6cbc22f98bfa3b597ca3b457d72878da15f4ca263684ebb2788eb93a2c9e23a257ab5ea8cc149fd27e2d957c715b97c5151c50a151854214491763d497c643157cf15081c95f2cb0e54344ff2cf857213f4eaf278850a15185421448ece3a48eae5f1cc464f2532b19886c64ca8ba55c9cab23098ae5520c9025c9526f310948103cc41203c865e49b57c32ae97b55efc536281836d0c9ca6a4fb832611c92025eec5760d983795edca6a1138add5ecca6230a8ae95ebcd1231091695eacd8227743a70e986c95e9cab22b957a3168838533fc536179841e33f579f34c84e53b2c9e23ab4daf2788ec9368cdae368579b19786b53a8c9e23a84e932788e91426d09a3aac9e23aa50fb43e89e23ad516b29992d13b1d16a2788ec55e5c3fe5e4c30e0db578f0d2977f5df84ed5abc67a5ab4c9f32796715e2c5ee2fd86c9219c866356577731097755e1c65210493315e0c65a2f993315dfcc6a350447711d925d5deca6a27d57774df82be24689d95dcc0fe0d48c715dbc34a14784f15dacbc258e576717284ad5d8c6ca48a84bd519d20636094655d7cc7232d575b29a9401381c0e638157570a689a95d4cb421a88501136c32e136574f5bd8dd95d2c32e2c484d95d1cd561ad57430b092db12092d9264cb421a889921418bb209382b25cfc5ca07f48674818139218c8661d6886130fcc3e25589d15c9c9865c941df16782ee24681dd5acc42e5ac52df4df92dd5cec99a23043970ed83ae0e5863d2b8c48e2b857374ae84e95ccc2ea34497095cbc7721cd56872c3859a5a14e9f3a789e23ff572b2658ab230597015c9cc4e20b89d95c7caba5c7539f11b939d3afc9e23af54634d792b2518572320996cb1ca89065b292315c7c4623138ae55c6cc425c5cb5227a8ad5380c70e380559323f95915c4cb5649fc9ea58e43230c8846a49f570f2f986664ef53df3058ab64f7570b26189022764747242808a1d14ae34e58ae15c1c98623f82de20c89d959dc9da59d89c95c0cb362ee56ff27e8a065becc76366568f1fe88ca24b942237989fa1f24f2f0ce968d3a3c9064a843c73cb89e23a343930f083c6100839116dcafa2bd85b55bdcaa225b8d855bcc9fe2d356ef3058b364f1c5a24f156eb071887a06d56e706280564854d671fe897235956e31988aa60f056df0a581b621e93655b6c7260d5810631c554f0a68c0a553843e58487825b5cde638995655b4c88e072569318896915b3c73a5b2c00e1d2564f0a9964d5b1c93602a93c1089c2ae08956c325a88c15afd1ee479413f20280ae04f52e711a92e5591c812591467f2eb8bba19f8b795aed2ba32656b711a83220dd5247491800a50d56b302981355abc2ae59342470ab82455aac1d6068830224081e15a9c8e226d56a32f68b4d0fdc45a0fd54c753196115a7cafe396569b) (ReplayFast.packedGroup 6 0x28c84352a4c86a42795e6432443721a8efe01e8a920fe843664c8ff12a4c07a21a912624399ae3fc833216897a20df98ba11b84560d08fba40a905e19780fe2948a920f0924e55959af21a99ab2869125669c536147908e57990b9668ca1a3fc582b22c886a60a999f28a8a164664e2b05e8e29664c926577582b22c886a66397e74498a1244b561f2c4960318c84dd4fcc1760b5861118dc63658052770a2927522cd3f2663875e43e91724478a2a3b3890e66689e222c95872fd8be25f948b3278890e447805e45c812228c8e9e0cc808616897a20df961e2188ec65618e9605d92fa4c0836622c88ba0f483ce1f955870a880862bd8aee10f893602a992a32591ce4cd994a5d4965660a9585587c5a202183322bd8aee278890e10f968a5878ed23258a4a4cd994a2e1894a17485ee3a58eaa05d9479587d92a5048e963a682d6587547f149853e3b295e63aa541309c947d4fcd99266390fa45c8ec63c2911e302807a28c8e9e0cc8a2a3b3890e16897a20df846e11583660688b3e52b92fa4fc953609481622bf999a2788af63a897523a58a5217c80b224c94122e0599b2858da14e6c2924e6599714d851e3aa99963b2582b17485ea3aa833e05e9829665c17a4be5993240875e261998e45c8f0a44782ea5cc8d122738a323a799924b8cc2e4b88611664ca2a3b3d1762788ecd663c75e662c70e022998724292a1245c9164698c0a442597f09482a20a382763df997e3ed5983094829209e8ede3b8997f05d819e139597b0ce847a18996354abc33e2c492ad65dc08e0e157cf05b97cd225cb0a05b889555bc056062956d557c93e0a5816a4d6c0aa557489322481c9215c8564d6592f2e38b8a2bf992d65cc2165238211033c33a18980ce58d596f23a8b4d65ac38614298d1659c03a04b548b09b94895edcaba20997b5658cb4e5188e51657c0ae4f0572f011972d656ca6258252630a798fa17c9261655c0ce54859532bd8aee24c99124e39949653d64231891c24d9803a01194661cd8de61dc9611648c8ea6488b4d652ca4a2e0485b020870e216571f20b971d1ddc7761cd59472fe8be6404991e405594301e833212285760de92b60d94653194940d64ac28a64a593f10d843a3be593b0228e8d64dce2e55959330cc97a1055cc4e0bc848e05587e22b957a730897a5096c0e6096921564bca4627d41bf06f926b49a821964ac0aa52d54cb04492314eed39653246df121833201f97e21b7837a15a8aba0d946df121833201f93965f8837a2b9856a1b78366117c45e4ee4bb73078bb5649c10e05359233919641647cab2482591b3f28f9a4d5c10e4d559174e58d39644cbf2591590f0cc807e570590b16698995b5cbf25b59645641cfba0439819420caba42059032ae8ae55dec33a5de58ff11583660df58fb0a193992cecc0e2ce8b5563dc81e10f8135608d8221b258f302b904563bc0ee10f81394c2c8d20a78c9a3298c6248381ca22196111f1c8d25ba98ea33287c64c258eb5d796e9639ca7629991a9638c88e06e58df61a9131636d8d6221887e5ea58d71fb88d247991c637ecde22238df9634cde231880565ff81ca523c0a2523535b0209359633c42602e58cb28798c72849129588d5b63d0855a3fb55b715585520f149173018bfe44140fb1ff80f91e6c1a6490473f022873d025c2ea212809653e88b222e89161e6873d524c83a211c08a4d647a31c488fe211986631095b6299942a2b58aea27c8b3622d88ae2b196ce272846602787a225494914c3c9021c480c6612884a60e807a0ba8b1a58881d622c801a273879e27d40d3034930d630c8fa020949d62fd2364e0585b2118c42299942a2b58aea2cd9859026c09a0df53af10993ad62ec19e0ad969562dd6f662ccdda26c568f5bd8d75343c2ba067923916fc6a22e2835e2da8ac22ef43830cc80865a3419b01e82e61208d0e0e083661a1819a1b985be13e58af4ff83651cecb121c489061ce58ab2418b5d629c71262158a3188989f05f84dd1ced42e2d787921ce589b12093f5170cb3e311924612195ce526835e2b188a6226868a13e8bb21ba85c212b58973869565624ca6627d47bf3118b5501cc0722398c6247087be072489f023889d4e8d3a202393755f8c48a4fdc3324fd560737a92b25f889b103ec41a03e813934ac65e34a86c10cbc32e58157ab0a787ee5ea473b22d8739623cb3a3058b554c6c2e601e9319622c11a0925887020884222758832338e5957bca765824a832a087120ce8e69032c0ca11b8a7e57b587f06793f10f7c0d611f95f5052c46e01f814a0eb837a0f795fd560c846560406f01b88ea4d944cf29f847229b963627d84ce2c6587b0ce89f55ead7aa072587735886c961cc98e5dd52ff01e82ce4fc819e4bf586f222922d61ac7120cc9561499cbfa24a92661b25867299871250b4223031884e6108a661c492521e9822206041db24089520b5817627388b207651f71b291f606f54ab02394a9217c90221782ea))) (q (q (ReplayFast.packedGroup 6 0x1bf88d601781f228797f24608332021892654b8c063798dde4bd9206360933641c8736116803e0e1813a04b858a10980a202a8782428903e58d8f962c1992507cc05e23586fe094801e1d7882e0af82d628789e65fc8fc63e58d0a0218326039894202a903e04b934617c8c923258c9a2918a5634591ce470920246782161cd907230d81f2012865e2b58a860e440df2388cd24ae92a2094801e5358ff20cc8086037912254b8de648184b214293ee0e1902a0fe80ae52d44b354b8de23918c0623380860cc91265bc8afe2c1908e05e858a137838617483fa59940df4ae801e5358ff202183322388cd204892a2094875e20b82be0b583263e0902a037894202a842617c992a3258ca6473821a058888e05c80261e1908e27b8a5616284da13791325aa84b1334d2ba4a8825200794d61d788e233491024498f125fc86fe235939601e82ea0b392ee0c991823e5920240f89263018a4602c93a5334d4d633493f328790ed334d4d62878efe3fc82b614297e10adc2525358efe3fc939601e82ea0ad82ce5f883264488fba3e0858a15d902a2498c0642390ba17980b205c8cd11dec77a52d52a300794d61d788e24fc92a2611910244997f21bf88d601783320218e2a428853e2c194e646089260a8952e3018de63778e5a4bd9206360933605c90721cd8f96116803e04e812e10980a21e0903e29a83b6649c5d218e8b9246754e70218e2a428882e2618902273970a30d96fe0c989222f0919e3f194e640f58471d7801e23893f24a88a1e595580b0218e29595d4d643b8ff20218e2a423853e2c19656448952e2338c065eed8463785657535808638a908e20b898624089ce5c28c365bf83262488bc244c8fba40a94e717b82721098a564d353f3007875e4ae93f23c497f22d692ed4fcd4d64fc94df2878efd4fcd4d62d692ee4d6ca1e3fc52ef01e833212297ba5f852bb00792a35358a22397ca364494b5b1198112606493702f99263ee48e300794d65f5911d11dc8e23b140930308475007c0921d7801e36b8936469890e1678b5a4028bab0cc80864fc4b5b465893646988b2289912924dd19666281d72879129007c0921d792ba21a89e22bb8af600782520bb82e60ae82d23b18f0a3a68e9603980aa24d81d63b3890e16788b2447805e04b8c923258e7e4cd8baa2d68bf26524b5b278886a5d48ed230c8b592eacaf62bc89e221a8b3e5f78eca2f7897619b8ba9075c86a00782ee3b189e20b48e9624d82e63c280aa0ae8e9a03982522ff8a2e5fb81d6447805e2388e5d075c086242870e4a8401f21a801e3b3993a22c8a32447401f21a8a2e5fb859602181d6007998628a911d4aec0924d692ee01794de59594e609482ee285916e46697f2460980a4ae903d539d35a285919a53997f1663c59e165900d64ece9e3b394e702194e518ac01a004901218a8fd9077cc4a07752ef53792ee60ac08601e8ee54bbc092537935a59592ee0b9924d4bbd2ee3b994e63c652ef4d6875e4bb99b1595c09228a9359554c01207554df0248a324d6d35a6638ff20cc8596021843644b890e4fcd93255494e5077c59e50a88be077535b1d7998a66a52ef1208596075801249748b31c399391d2c9021ca808a2088749024c8b221a998e0249102441887b28590ed184cb36444409322c886a6638092184919644a86fe017987e469890e66e900a168887a46189260a891c62fe8bc24bb91a921ec86a24399ba402808664c83fa168805e46594de5a28c9632691aa47391c224f951221e935a4fc8f994d6c28a4d654df240886a64a94123e694de3f2461302488b2663982a66b96566718bc23028bf62f8861266c890e21a85a24f1968a2cd91b9671c05e1bf886a28597f20219932671918224988ca0a892f64ae9072110903d671c5a2021890e10f886a5a299c64678ca624f8a4a1e180aa4fc8f95595c90e21a8ff216896563028bf6184968a44c5657674912610f99ca559912238b82a24ac9655674c33216880860df890e294902a29293d644c83662c38b3e54d59cf44c968244d5657021833264a94b63e080a205d965627b8025672c5a2449890e10f968a44c8a4a5598e2e4ac992a4fc8f8166bca3266b59c721a992a5048f965378fc5670ca2a46654df05d82d653744372849125024c8b221a998e1d784363c5912a0248bc25cc91862458bfa2f9890e66fd1aa5a091ad024c86a61f91a602499ba402409324386fe01e886a0cc85a264c837e11583660688b3e52b92fa024953609481624618afe24988ca39659bb21a99b7289919561fc86a568ca1e465443722c886a663875e10d8bc230286125cc924e3bf461321a9122285918110dc8b2663982a10d861221a924f2858f11184c07a22c998e60a84361bf890e21a924e1848a165fc91820cc85a224988ca5e8837e62e84563f1836609e8b3e4be89ba54d81625688ddd344c86a3db987e3ea4613243875e26182ea5cc8d1230b89ce259817618499b328597f1493c8b2663982a) (ReplayFast.packedGroup 6 0x2480f200780de43e8fee44286fe02185a2556890e0968dd264c902643f910e0fe845a02b8a562498676416445f024801e1d7845e4ae886e0fe8a2632c9199352c90e311927d345cece40d8c4629a963921bd2ba1d7801e11781ce0248492017886e4669182243859e51297c63438b364338fc646888d7064827625d866e486486f289809111dc8d611d419f06782a65a54493024801e21b8d160e097f23b98492287998d345c86e03c801e0378efa3fb83924424cb32438c46167927d2cccf0a2968ecd2a9cf0e4628a5b167849121bc092007845e4ae89ee1678492192ca263c444930b99396123807a55495f9117c09203c83ff2899101024c0f200794d61d790ee44791260e08ff20d380923bf805a07391220ff912e2438c46167944a5f18b663438b3642e89ea3ee9136064963a09d897619b83fa48643ff00794d603c826309890ed0e7c0a202b80aa40a997a3e0427b1a28d49098d4d60e08ff207cca2244941cf0bb9481024d4d60e08ff24499396123807a0b9930657e81561179726645809203887e202f912241791363ee902a2b98f8224983fe2a9867225d8bc209883c219289b103cc01e1d786a6037827a07382ce01781f203c86fe096839e0fe842621b89260a8849247197f2556903d124cbc22fe963a298849121bd00255690390e7c01e09e81ce1a980de0b3875e07c825a03c86fe243805e0e789260a888ca00f8de621b89ba5fc8be65bb91a121bc8ca0a889261bf890e47191da2f08be62fe80ae1248b0e374950e1689015124d01255690490e7c6fe4008086168955a64c845a374903a41b918e02b80ea24f8a564d0425b243805e1d7882e2619776310926e1f393ca25597b25a283fa16897f23ea8fe63db87220d6819202a825903cc01e1d786a6037827a07381f224382ce01781aa368886e3a7872232c833202185a255696ee64c82160df8dd240d917e0fe845a42683420d9917a1f380ae2f4906a17984e252b8ec603a80f2065825248541f30b3805e3b3919a40386fe0e7918a24982a223291c62778bc22fe91c246c8c9a298966a58e81f2411439f021919a1bf805e20b96fe0c98fce4118272039842602b813e4768c9232589fa28188723458d92291920241e865e0f042cf535911e44b8ff2243833202185a255696ee64c82160df8dd240a91360fe845a423836644c80ae17d8a562f4905e52b8b0a19882525fe41cf09e86a6037801e1d4805a10c82ce07386fe27b839e12489260a888ca00f8d3e379942226e8bc22f993ca2898db636a8dba38d89822cc90ce19581925db403f4818d8251a803e1cd449328991810e7c36a0488aca1d7882e2618c4249b83a61f389220b58b7e29897b22b58aba124839e2898d9e41c8f9638380ea02a8a5a4d049ef2899199073c2ce09e805a1a980de00794d61d7912e24381ce002800e558913224f87ce44889ee1428536147908e37c90b927bcbfa0a8843227b902a29a977a50b8afe37f908d27bcbfa0a880ae27b93a91f3d0820e941cf24394d6449843201699a6073912220b96fe3108fba4f280e650490ba2838c99073d4d60738bc22f98bfa44d97ca44c41cf0a889265358216423890e669912610c805a12c902a29a92a61f387d20739136365905e113963a30a91322c28dff17b934e1b2878227bcd5a4818dfd073ca6a0ce94d6085908e2438b36305950e2308b6258e89ee2c3819e073844e00991323ee905e02885ee03c52a7449859244d8d965f0905d365c34e10c805a03a946a344d2a65b844b30a8843202b85e652c8dfd0e9c82e31097090b3c01e53597d2447427b1a980de12c83a660a801e0e992a209e8ee63c68332168955a5bb890e08599320df8dd23ba8f223bc83fa11683663c785e62f48eee52b893e2c28a5619882524f48b9109ec01e1d7939609e84662ae81124ad8b5a2b9815209482ce2f080a20048d12243821616499325ec92fa2b78fe240590023db90123f98a4617a980e5024d131bf900e4628f9e4808926232939a2918d9509ec01e4e586fe1d792ee3f797f2403890e136859203090024058fda24988ca2f984024d191c60a4827a34453472f9835600a802e5b8970e3488d1237a93994a8d4d644b8efe3fc839301e83910e9c01e1d7883601a92a23c4919a4e5807a24384da0858592030918242891a240f85362f9841e0c385e647e83a641c51fb179841e14d83465e5866247e52a31d7801e2898835420c82e26182d6259926d342cab24204cd31bf918a24991c6238cbe62fe91b664791b120dd4d6449912e3bf890e4e5807a0308216669902a423841e179830e136912216491362f9878641783a71198aba0448b5a2b781520948a4602883a51e1c34e19886ba3568d0234797be00a96e1164cb362ac8c165c544db310973112cc0de00794d64478f0a3b3807a5f48e9e0e4c48a64c42172438b1205e85925948b5d030ca6a11f80c220d40df00794d603793f244041f30fe813d037c8e233492ba4a8825200780de)) (q (ReplayFast.packedGroup 6 0xde902a27f8cfe235840241780924b380a202f90ba3e0818e05a85f206f48d715588d61b2855e179908d235c55644990ba0d98b2a4808cfe29886ca17d913101bc01e1d7872a5fd885a014808e56d88d636a8bda38191823c497f2204952e10c930a3789672318803a01b4e072f6883627f8a224008ee654b8de237fcc6239195152f6c8262fb8c062f6918e647919136acda22888e9d235cf5a1afca220f1466720b877a3d1911e44986be3bf829627f8a223fc8d4a19985564498cfe20b86ca1b188d640a8a6a11c92025e9905e1989135352c4121098d2b41797c240a4cb306393511afc5561de912620b89fe2888ff20cc807e12280c25e9902a44d88d62f68cb21af8cff2378d5e355935e391951655096f132cc25209a99051afc6ca1af8402196905e4b390b9235c5f617985f244c908e3e08a6230d8956571477b23e872a380473f007841603c873e1de88d646591823d68f1230088d20a6880e6648556015843e378930a318945e51a48d71c3886e2848a223d791863c5900a2378836204952e0cc808e634486f15581cd20dc2960a78f0d1ded1721d2ca12368473f1d786771c3872a02093261d0441703c875e098c8fa1ca88225b341cf2848f5d03cd8c644940df10a841640a94ca417401f1d7801e1fa867603780f221a8eba2008ec503cc0de03c875e00787ea19d81ce098873e20288022a990fd1cfd12243b912e2048a5a3bf42631db876a098880a2008f0e460918a01e8216030909e40e873e0e490011cfc06a0d38cfd098c7ea19d912220488364a841cf03780f2007875e073826220090fe4608382136ca2240042631fa867609842cf0e08561073c0de00781ce20082b72879181073c0de03c875e00787ea19d911e44888123bf81ce3fc97e24bb850a0ad8b5907ac46664041cf1d7801e1fa867607c40df03c875e00787ea19d81ce21a8eba2028e8a1368ece03781ea5fb41cf0b3801e073880a240875e03c873e3c48f1a1f38dd21688a263b9473f0b381ce1d780f213682ea4668b5a4bb82d7289900d0b3c1ce007880a0b382d60e9ca1e3c442d7073875e03c82ea2d692ee28797f10b3ca36073c75e03c81ce00787ea19d90ee1cf8efe0e982ce0b586672fb8bda0c9d13264791350b5c75e03c81ce00787ea19d90ee0e98ff2021832640a873e3bf912644782ce59582d63e085f25bf8fba03984260948902261876e1da8666272896629892022b5905e2a1835634a46673088c3644d91321998b025fe43a71d7801e1fa86761cf8efe03c81ce43b912624081f244b859231083a61f391360948a623658ad62ae905d1cfc75e03c801e1fa867644984da0ba912e2d692ee158ca223fc40f31d7801e1fa867603c886a1588636201880246145631d7801e03c886a1fa898624085621cf88062028f1640282ea5cc89ce61f92e2469473f240875e261801e03c886a1fa8676449912a3fc88163bf82ea5cc89ce28492e244b4677242870e1ca873d18dd12a2039121158c75e00780f221a856220199b5158c75e1d2801e03c886a12ed126096ca1a44a40f345c880e2018ec61d2911d024c4664a7401f007875e024886a2788aee03c97ee0e0808643e825a3b3890e168955a5bb821664c97e23748ea23b58eaa0fe845a3a28ed21f380ae1798ea62f48a563b186620a897f9096c86a0e090fa02183325358eba2bc8aee2be81ea3a2805e09683fa10983860de8ea214285760d08a6a0c98eca58e882e2f08ec611d8b4e0a88e4e3948e3e4818dea34c95f265984ed096d4d63ae81ea3a2805e21a838243e83322bc8aee278825a3b1847630182a259e8e9605d82723798e4e6008b4e3b4850a14f86363aa427301792061de803d096d4d63ae805e0218332278886a20b89025bf832651f8e9a3a882725049206356825a0e1837e1168ea60d9865e06886b615885e63aa425b15d858a3b28eaa195949507ac86a0e090fa02194d63ae8af62bc8aee27893965f892ee030850a650858a4808ea23b184763aa8a4629885e63018b4e4a08ed103cc01e53580923ae89e221a875e01a80f243e81ce3b181ea0968ece243859e51297c63438d4a5f78eca3a683fa235449319b819209d9219096c01e037809107ad4d63ae886a28d8b3103cc01e53580923ae806a2bd8aee278886a1d780de3b3890e03c8e8a10c825a3b182a25f681ea3748ed224c845e3a581760678e9a5048c964cd8b8a17485f617b8ea23aa833a51e445f64a85fa3998c9507acaf22788afa21a850a15f8eca0d281ea190865a5ca8ed5096c4322438af22788afa21a875e20b89865dd8c421f385923a693ca3748ed650486663b2850a324834a5e740f324394d63ae806a2bb89e22be886a4e5807a13680c216499960858ec63a88ed63aa97da10785e647e830e12e8ea634b8b5a35582521b240df5358a363ae4093007875e0248492017845e03783820738e9e5fc90021c888ca5448d76287998e4038d4a5f18d0e1188fe63ea8e063f740df1178492) (ReplayFast.packedGroup 6 0x14293f60fe846e5598a5240a46f301f83321bc83fa57f93fa4b3908e54f90b91bcd12655986ca2918a5217491be40a40df01f898623f883203786f223889364238a0214e882a1f84a03248894227382de3e0482b23f91262bf8b0a20a913124dc07e0cc858e4fe94ba63f48e32f88bf667347e323f91261f89132235cb0e20acc2e59f949a2d4913642e8b1e0d68cb11f8c07e292934e17d85ee40a932242346f3094828209a89363e0469301b80f212e444731282f2276433720c88fe26180625c189da3e082c605a98160628fb903cc01e1d7870e1ca80f219e88265fd877a21691763d88f1a4628daa5b38052204829a2348926228889a0cd910a09e91b6105844615090aa1a493c22f3995a46c4693108840e41197b641e4447234829a5ff89ba2f391b22988c3a58283fa61590a9105c0ae02a90462f68f9d0cdc8122388b2903cc70e1d7841633f8dfe03c8daa39990821fa87d61f487da20a88223818e360a688d224983362418e8e0028006000808e5fc868e26e8446377850a4cd92f24048a4a5b5842e1068fda3f786063fa8b7a2ed90162db994a2e38afe2c285d21378fe11a3cbde2fc90165a09011111c29a01589ba3798de25ff8e2631880ae02a878252281c63f68f6e5598faa06182ae09186260fe81160e683a90cdc29a015870e40383320238dc20cd850a0df94ea0e190460fe845202b83664f08bc22f7928a46d43370cc829a63489ba2f08bde46d8bba1a5868a1a48fce0d9943a4b998f103cc75e1058cfe37f870e48287ea1f587d220888d61f889063a3800a00180022808336142852a15092f2257844623489261a390d203c90a51a3c06210e868e2f08bf24c490ad1a3c29a4f0967a26e878237992063898d665598fc642896923e5444742680f243143370a6806249f917223489260cd89ba2f09312429816e5f38cc24818d0211183fa108840e410907658b860646a8b7a2f38bb646b4447465834e0a6806259c8d660db938a03a8fca0c380aa41d90423e6868e11186260ab86f10cdc06237897fe31880ae5f3904242985862c4833549fd27e2f78bf228691a25a0919d49fc43a0a68062286916e234892659089ba3188de6071920600e967149bc6965c048d71d7920a20a88d5497cbde2fc8f225a08f1d486cc1e5c0520b1d796ca1f84dff1c3910244291063a3808e2868fed33fc4161c3875e33f8daa20a8822381805638d8e662348926420954e5fc8dfe46650831c391a637f9009399c70e3b38dfe3a74e371c3918a37f9001381c70e3b98f1a37fc08e3a34dab1ca96ca199900d33fc70e09887e22418e8e5b280821fa88d62808cfe2868c0a2ca916d33fd1722ca8bfa2f999bd2cac8d210c854e018930a59096722c0cc6200e96dd280d1862869181235cf162868f111f8d1a62869199100d35e4ac84025b744171c3801e1d78f5e3d88e8e02383c60078a1a3d640f32c48b3e62a406f007875e01b80f21058f46447912643b87e223591222fa91326018561235d126158882e601848644c97a62f191351f8c8de44988d63bf80560e787e24488926204829a1d289ba142855a14c8de63fc90ba481924604b835e03a905d1f8c8d63bf839e01588de449882e5c78c4e417835603a81f23fc9806121957644c8ae62918a6a24f8b022a187e240a84062ca96f214c8a0242e96c651d8fb92cace4e3909206347933651a83c22e4825255e48d744986de15844171d788261ca877a5b38666228889a1058b2a09e88d61368bd64688a2240548d71d788261ca96ce2318666216877a13688d645b8f125fc8926204829a15689ba5ff80ae02a903e3e58bdb11e80cd235c75e1de872a216882619997f601496ce23188a222684da2298a223b98e9e204829a249874a26e850a14c8de63f992062358aba5ed87e63f680e202b812d136c4da4604b2b44087432888fed105c75e209872a199801e0f1801e2888f5909ecc262ac920a19f40f301b841609e80f11cfc48201f925d09ec75e1cf87422f08bda45c910646188de2f591ae2658cfe1f5882a3c58b2a14c827a4344b2b01591961c38daa402808e3708bba19086961a28fca434818a522835a2ca8cc536aca224654cff465872a1998dfd2f6cbfe28491811d0c73e1c3875e36a87ea20a874245c919644191863c588de249829a01589ba37992061d2855a14c900a4348332023996a0dc83fa41d80ea51a474b23795251d0cbda142855a1d0874a2378cfe0cc808e0e194ea0fe8a124608f1240f89260a680566574bdb1c3874a2378bda0cc808e28491823c4829a634999136ac75e1ca866636a919637fca224024dab1d7872a1998bd933fca125fc4bdb2848a2e5fc48d70d88fde1409242190868a3ea901608fc0fe08f474328491011cfc01e3d7801e2848f59199c70e0238741100c03a51a406f007875e1cf866601b8f4644791264488556301829e1008efe015952e37889fe37f44030a7892630188de15591264e581f23fc833201f848a5f880c2)))) (q (q (q (ReplayFast.packedGroup 6 0x12087dd1f9cb161f8c33e62847df400990e462476f4278f92462860f0cf8b1262844a7005875e129875e01b860d1cfc3161d7801e00580f20cd88da1bf80661ae91961299186200956a3608cc21cf8f9a1dac286492473f1d780161bf88da01984a64619196200956a3608cc25228fca0b080be1cf8769129d19601b84a51daca2640246935a186911aec6ba0c547673228ced1bcc18e31c46bb005860e64283b21a4ca325fc463725794ce08b862640e904a4078926225460f00583b267045e306188c10c5c0160c583a34938f150c5c3160e844472c38b362d543a3441801628591010c5c3361d7801e00580f20c584462f083a2142855614e852246990a654790d10e8c44646588da1bf80660e89186200829e2f9956a46b8d822658cc25ba924a52281860638f9a3f290d204382aa50644a728791a5111d196019839e4618446155854e14e91a640290a623f8935111c066465839e46183a356883a2469439f1bf88020e743a346588da1bf806626188fe20c99b6402833201f893604490a6410816e17983a2360956a1db876611181ca6048cba2c291ce46a821a30b97063e64447094828209a99190e8c16e23f8cc2072825227689ce30b892222591a90c5c01e00580f20cd999e0ec83162f08c0a2f88bf646091a246788fe2cd8b0e2d443172798cf2005880623686fe1d78a325fc833201f8446142853a14883864288316433846e115893640f907223f8a5246089260a796120e88de64398c6612980b25d2817e3e5444720188da1bf80661119182249829e58485db3798de23608c621cd80465ba44470cc88da1bf898623f883224d90a205b811240f842a179880601985da1cd8d824708cc23568e2207281c21ae8446094826a06186421f7824a3f145db1c580460708cc23188e263558445044c07e11b923204495fd111ca521798ace1b28a8609a87e60438fc50ecca16005439f249829e4714337005823f666917103ccf5a037ca163d7406f26188fe20c8445005c01e1d7806e03c8f46447912e0378336448892608f8efe204801643b8c460e783b214284023fc8486107d63a102d71227a9501100c50a14a854242e832642343b3311829a23497fe26e89aa25a83b20fe8c3a44c8bce44d83f72cd8ab219f43b3015938a475816e063908e42e85860c9cb122cf87bd005c23e3bf829a204892623480163fc83320c9850a14e852242390ba2c48b3e6238b5644d8bc230a89ba44c8dde48391ce358955e3e0817e137860e18c90e240a864e4eb43270058ff208f8efe0a6881201589262348326352841210987d61f6905e40a8a6a59a8bc226e8de231896de522818e3ee83f642e43270058ff208f8efe0a688122348dee0ec8bc22fe8be60c9913244d87d61f48a622cd972a2eb966a1908b7640a86b617690e10ecc29a2048056234930a5908b0251a401708f8efe0a6881201588d2449834e15384322ca8dee5188bc22fe8be60c98d0644c91361f587d20db8b0e2988b365ca8bae0c28ada27d86422dd80161ad90e217485da40a844e0ec423f24988d24e5840243b8c464ee848e07a8ab25ec8d3a417913644c8fba2f3867208f44034e58926234829e1008ff20cc97e201f848a4fe850a15e97b257f908e42e9132024816e17b818e02880be06f8f81100d3960c98402102841e34a43272fe8be60c9440315391260d380620a79396234840244c8a6230a8ad607a8ab2417913619886c63568d5e347935e51796e1100c29e24988d210092661b2876a357934e4d78891100c5d217e85f63e0902a02f833a11f96350cdc06e03c912e037911e0078f461d7882e26188fe31089da0cd8efe10090ee127d67637486d65ec4403015882e23f859244d8c4244984023fc949a42e85220d6818e2cb865a13c8ce25b7440320b8d4a26188fe31089da094859244d91260d38d96153905e2ae971a2b58b1e2cf8a6242e9132063865a2f493310cdc06e03c875e44b80de20b88fe16491362618c4227289da449911e0078f460bc970607a82c643b89664178fba29897b20d580fe4b483fa5b88ff2348935e0cd40df01b80f244b9126447801e3d1875e44a86923fc833203790ee166968662691323bf8a4a2058402448829a2348bf25b596460fe842e1068de20e1837640a905e34b800600086060d792aa43890ba423849e178816e1458b0a12f440301b80f244a86923fc912e1d7801e3d1911e03790ee166989a3bf8816015968644c8a4a24f912626188fe3a0958e3128b1e2cd88be42e96764c48b6644d835a06387da4238afe2a28bca05b851610081b63308cb632e8e2634c933655984f22e483fa19085d21ba440306391260d682520998fba045824a417864203a841a34640df44a91260378efe015840244888d2249954d100c8fe100853a148908e52e90b9100c8fe238843e0a58816015912618d913229295661008e2d18dc8fe2359125037d12a44980de18d912223489260a78c0a5848de6378920e3898c6235886f2) (ReplayFast.packedGroup 6 0x23681fe1bf80b2017880a13d8a16460892628c829a5fc94060cc903e11a8a2a4669686570919e25780060008a4a6448de600f8c6610680aa41c8f961818626080469314291b24048fa2150860e42b44f7056850a03c81fe0058a16235919a56390ce14590a20eccb1212943ab0dd84f61b9415b0cd801603c88da07f86fe02c805e202875e0ec919655a8d8247083a63308de63268f9a0569186249829a52297565ba81ca3f2896a061803a05b82ae5ab811604b946a429839a02880ae0fe833e18883aa410415b202805e23686fe465956a0e98f9a3608cc226182e256891a623f8c4a5638c3e05690d246a8922063889607090a605885860cf92a90ecc33600580f223681fe1bf80b220288d60ec919a2d991820a681be64486924674b6723583b2466833600580f223681fe1bf80b201788fe312958e433818e28c97f25a1859a2d993124678afe428893e05b94be0704977462918e166893e225876d235ca2a005482b1a1868a3f540f3005801e03c41ff0cd801602c880a00780f223681fe142882a465910210f8296155854e14e852209c919a5fc90a24338de62c48b3e4888b5623f8bc2589918120ac0f223686fe017880a55a8d8237983a6287882a224ca16441482b1428296153853a1488a164698f9a40290a643483322c48b3e2d783262d588fe46a8bc25919185192d1b246e90da3f486a25c046032c583250e9d1c23268d82330816a02a827e65981b90c9c17e59641ff23686fe017880a07f9196440843e0a5831709c8cc25b782c300e804635f946907fc8da1bf805e202956a36091c23308c9a2878a1644191a60a596de2ed81ca00e818e3e6816205b946a43490a6109833e2c485665809041030c68606982ca1b98242180862207f40b3005801e1d782c202c8eda3c280c23be831614283263b984860e98f1a311841d0c9c50a156852a1508f1a3bd83263bc43170b080b21d780160078eda3c280c23be88da1bf80663c4882a3c3880224995123608cc21da8ede1928ee60c5840920ac2c202c875e005801e3b68f0a0308efa3c4882e2618c4e1928ee6601967623f840b2878f19030c0663c480c2142855614e85223c68ef23bd8b122cf96162d58f0e2f0839d030c64a3b988da0198f121028f0e20d88020e780c25448bc22f98bfa3c68d823c88f1e3308b362c381c62d5818e15e8ef5102c64a3b98f12019882e26183a63c688fe3108592276949a3c882523bd818e2cb96ea32d8d320d6936102cc016007875e4e580b212386de05599165c9882a01988921bf88da10297f24008faa4058722200892609b89764ed440b4e588d6142855a27b848e5428c461024cd32cf9711235c8da1bf93961239726645815628991823f191a2200892609b897606f89a9224c0163688a263a7482b2a28f5902cd396005801e1d7889201980b214297e258885da2358fee5fc900e14e882a280cfe2250cb1258548d715383fd176d0fa1538e9d02cc8924e580161d78a021bf88da02c85da235910246097f220089260a7833201f848a06f89ba2f08c0607a95fe46648d717688da1bf80664e58a1e235910a3fb90fe5f8848a200892616397b2544908a4438d8222548d723686fe4e5882a0cc848a235918a33893fa5ec89420a094fe4278b0a46348d7122807e0cc9396200829e0e78cd22f088d5338c48a01f83324e58f9246280be02495fd20ad002651839d176c8da1bf939628991024608802249829e06f96122f98bfa468991e46741bf236806617640c3301839d02cc8920058a0223680664e5875e20a8ce228780b24428fee1228b8d02cc01623680664e5875e06f8b8e403807e32c80c23e780b241141bf2619396122847e4038fda23f8c4227689ca5c182520b189223db81be3ea4ce34e5875e44097f201f80c240f8cb23e580b3250816a0a085f202c926a2ed4cb302f82de6104bb70a0924920ac75e26188920058a02236939628d882a440919a23f8c422e389da272970611f82520b189223e5903e3f181bf05a85f202c818a06f4b8f26188fe31097b227297062594a030058892019939636890fa2808ec6200829e2398a263a797e212297d63b3857a5ec90c645e818e2fe89320718b034729611280c01636893961d78b023a7833201f8a022caca1e45d4b0320a8da1224c01e2248f412a2ca260f14893005801e5dc86fe3d6875e2248f5620088ca249873e0f18a8a122807e0cc93964fe97b257f8f3a3d98b5a0248b0a2fe825202f8e5a05c8f25224c0160078f5a4e5875e22483c60cc807e2808a8b2878f61280c48a31088d707a95fd224c01e3d6882b28980151cfca263d642c30b083a200546bb23f8c4a5638ef64c485163bc44a723f8c4a2d943175a1859a3c788961838ef10b0c3161d7801e00580f20cd88da1bf80661cf850a12986ba46591861c8880224987363608cc237982c262690090b0c50a156852a15091a643490a62c487e23e6816a0a181ba26a8186062896a3f2810e0b094311f7d002)) (q (ReplayFast.packedGroup 6 0x10743ab10586fe017880a55a83360ea83f64008fee1ac839d0fdc6fe105880a153842243f902624991c629a97690eac6fe017880a55a91c23268d8233088da0e9813a04f803a06e816205b8a263fb852213543374708c9a3608cc2202805e23683a60fe813a04f803a03a81ba058816e0cd413314290fa3b185da155853a14888e60cc8ece42690c62c48b3e2d58bc230a917a24c92f651c9069049c0e603c801602c805e202875e20b8986049971e11183aa1bf88da0fd813241e43f700583aa1bf80f211a81250eac0f21d7898620b812611180162ca8da1049c75e26180f220b803e03980b200581260b083aa0fd9102466854e1488c4223f97f252690cd0fdc8da1bf850a017880a55a83a61b983fa0fd873e0cc8386000864a442853a10986051cfc50a3fb900e14e8a010fdc3fa15384220fd46e71bf805e202956a4708c9a3608cc223683a614291da04e813e028803a03a81ba058816e0cd83f615385221358332181864b58589ea50043f7442975a40943370c5854e14884d611684724064317409844e41642c3155981d049c50a43e855614e8ece250909900fc0e603c801602c880a1d783160cd803e04986fe236864a460919a249829a31181be50889ba25a82c20fe8c3a4678bce0fd91a10b0c8da1bf805e202827233082c25ba464b039801604988da1bf803e0cd831603c80b2017880a1d7956a36091c20e98cc2326864a249829a52291c65ba81ca2f0803a058812e51a80a202b83fa30e963a29a86373dc8fae0ab8635192c6fe017880a55a88da0e98d8213d8633289900113dd80625d412700f83360c580e603c801602c880a1d787523688db23b38ec637388e60a681260fe8d1630e80ae45e97fe50e893259194222f38981049cc46017880a28982723a78cc2121859a07197120638b3e431403f0cd831603980f200580b2017880a1d7875204986fe236841613d81be36d91024608dba249942226e8bc22f98bfa260919e5228a62330963a0fe803d13dc41623686fe017880a55a8d8247083a63308de632696ea072803a063818a058816e221813a04b83fa02880ae28984d60cc849e508896a18c8f7e42284f640946330fe84120e78bc22f98bfa58e8d0a2988649127cf9242784f640e44170a5829a43f41270cd831603980f200580b2017880a1d78da243e8ece3b187220a597d22398e9e0cc8416109903629a966a2f08c2a45e964637997fe0499465105c8e60a5805e20282723308de6071803a04e8c9a47087361be877255896122fe91790cdc31603980f200580b2017880a1d7882e26183365c7844645d907a1bf88da04cc13255a919904cc0ea10591c20e98c9a3e781320fe84060339045111cc4e23f849e27643371d7898603c882e0c580e600580b2017880a0ea833645b910246688da31088fe11189da09c8cc22ed96ea3e5818a0ac8fc50cdc0b203c80e60c5875e20b89860ea8016017880a0cd86fe236956a36091c20e98cc232696ea072803a063816205b812e04e80a202b83fa28984d60cc860631088fe500949a29a9021181cf9e42a904613dc63258d44d74038f6e3f98fe23f6833e159961d0eac2520a5910a310931d0cdc0161c8875e03c882e0c580e602c805e43e8ece31088fe164917e5f48e9e52690c60d6818e1968b2e13c8d3e31e80ea41a8aba1168ae50c5c0e603c801602c880a1d788ee0c583361bf84d628791820a681be600919e60183a9135c0160cd86fe0c580f211ac0b21d7882e5c78c4e287907203a8a365fc980655d919e2918a6a24f903e02b84064d04317039801602c880a0cd86fe0c58a1e44091820a581be54b431700583361bf80e623b80f202c805e202875e20b8a1e44082960c58447104842641c97c240f43ab28d97f10cdd7d600542e33118b124c488a21ef41b32878015039c01e0398f4200580f21d781b23d88c461cf83c607fc486166841d06cc0160078159039c01600797721bf8f5a03c80b2017880a039850a06c8f5624982a24718bc22f98c062fe8f6a3d884463d941b3142815a3d88c42585942a2c48b3e3ce850e3cf40e7005801e5dc86fe3d680f202c805e202875e0398f5623289260a889de47191c22f08bfa3268f66298963a0fe8a2604f83c659a8f31039c01e1d7801602c80f20568f6220b88fe1648f6a2618c422768f5a1c8805e27f8a0628983c65268f3e19681b23c982b23ca80e60648c7a34f84f106cc01e0058f5a28983c6281875e03c882e23f85923da898631089ca02c805e20282062598a625ec92020fe8f3649d80ea344415b2878f5903cc01602c805e20283361bf81fe03c88da056850a11a919655a8d7a36091c20e98de63268f9a06c918624982e2469860e4298542225900a5a191a90b8c29a142854a60090a61f991a906cc50a06c91a656390d214583b242941b30b8850a156854a14c900a42990d20cc87e205f86222bf8b1613591aa24f8c5e06c84f60fe83a913dcd6604e8fca038947511ac33600580f2) (ReplayFast.packedGroup 6 0x39c920635994b63a680ae02a8ea23a586260918201012c29a2058af22bb89e221a88ea6488b4e654843a10b8e523b497ee3a88dea65598fa3a54047007800e3a4886a2bd8aee278875e3ad804a3a280560a580e6447880a07a8ec62398046142855614e85221768ece3aa8eca0cc8b122cf8b562f080fe36b8c2a3b489325918de637782724cd86ae2e240ff278886a10f995259e8ed20c98e95011c8e620282960158af62bc8aee278886a07e8dae0118bc23018be62fe8ece3b597de3b497522ac972a2658b562988ada2eb86420fe8b7609c8dee3ac8cc21ad85d64d98eaa0638125011c8e6011880a0a580fe2d38ed23b38a6230a8b0e58e83fa09c8dee37986ca58485d22488b9507ec8e62028296015843e302994d07ac00e0128e8a21a80e6447880a0078e922788eb60a580562bc8aee2be875e261822a07e8dae20b81ea3b388fe310859227289da3b5826a08b8bd25d48ed22d489562cf8e963b2992a063865a3248d3213a426b0fe84265008a6a3a8422f278886a08b8e9a0ac8e96259992a2c392062d48d5a2cf86c61968ec908bd2ea50441eb23b80462d396a22fb81e9011c2960158e4e394935e4d9803a011946508ac86a2788eb6155853a1488ece3aa860a3b241fb3a2886a4478e9228a8ece23f81b223f843e20282962bc89e22be886a28c97ee07e97523b4967e30b8ed65268eca063865a49684e907ec43e2bd8aee278886a07e8e9608a8d5a35492064cd94b61df994908ac3325e286ca3aa85d22c4858e62741fb252845d039c00e21a801e3a4804a3a280562788eb62bc8aee1d7870e1ca82623b181fa0398dae19e88263b3866630197ee10c992107ec5561538e65039c00e21a875e0078e920128e8a0988ec62788eb6302843e204870e0a580562bd8af22bb99223b38e662418e8e002800600080e62c3967e27d8ed629e8ea202b84b252d8eaa4818d5a1b286c6174865a13781271598ec9039ceb6302843e2048ed22578a4a24c845e4d38e9617485de08a822e3ac81fa0c1404b003886a2788eb60078e922bd8aee1d7867644780e63b3804a142853a14885da3aa8eca0cc97e201f8b1224d93fa2cf92ce36b88c623f83fa11b8b563a988063b18ea22f08a520498ed20c98b3a3a58ed64e68a9a4a6412724c994a03cd38e584404b003886a1d7801e3a480e63b38af62bc8aee2788afa03c8ec623988020498dae3028a3203f97ee3b4833201f804a3a8846e29e95fe0de91be4b3834218e8eca3a5818e13b962a4e6404b28c97ee01f8332278886a2bb8af630280fe3b4975220088e60a780662bc8afa10a92623a580be09a8d820b1873601280460718cb63188d3235584ee1b28eca179857a0c98ea90b1c29e1be877200996120588c6d09ac29e3308d5a37981ca52286ca58481623a685d224882aa08b41274e581262f98bfa07aced66478ed1049c29e03f8ed22988c2a5ec8ad607a83fa2a18ab23a9932a3b540ff20088e60a7806624c96123798de23778d8231893360718b82011877503cc01e3a4886a01989e21d7898620c88fe0498dae3108b8e16481ea5c189da27283fa1228ed63a98e9609482c625997ee0d186623a68a6237480fe2b580f22a1933d049c8fe20c8af62bb89e22be886a28c97ee0cc807e24d81123aa8ea2294842a179812606c86ca3558d5234b933612f8b860598ed23a58c2e5c141b3278886a5614127094828209a8e964d58e9903cc18a2bc8cc234f81b60598eaa1598eca195976d039c0662bc8aee21a855623b80e63b1829e2008c062d38e4e3948d824d78dea071972e58440e728a8dae4e588ee15580662bc8aee2788afa21a8a365fb83325f8807e1228cb20de97a63a583423b582825a88e5238f935e34c81ca57881663b2855e3aa40b3161860d00fc72a21640171c380823a3400f1d7801602c80f2039803e142812600381b20e784860cd919a31182e25c490a22cf851643343370e7803e14280f21d7801602c80e6049800e12183320e1800200192460d0980606c833623686fe017880a1c8956a35e8d7636083a655b84f6249829a4718bc258e8a4629a8d9202b86350e7c1b20cd875e00580b203c80e600f8126003850a0e7919a5fc82e215090a10e7c8da1bf850a017880a55a8d8247083a6326839e249829a0ea8a2640382e230e8fe222586910eac05e20283fa118847a04e813e03a90190e7c50a1db854240041b303980160cd88da1bf875e02c80f200f8126003850a202855a14c81b246097f2433829a6018486491835e4679072600954a379816a09c8f9610180ce40f43371d7801602c80f2039803e049800e1428da22878ece31182e242685461458e9e43181331218cd1003caca04c82c20038d9e4408e0a1538a3d003c8da1bf8416142805e202956a36091c20e98cc20cd83aa0cc8386000800e0fd839e43f910a24991c65588bc244397122f386110e7c53a1ac84260e7849d0fdcc9a236805e202813a04f803a06e816e181849e5908bc2))) (q (q (ReplayFast.packedGroup 6 0x5188d4244f8a0627f813e4508016451818e13c978202fc6425ca914d02bc00e3af875e1ea8d8e44f80c23d290f204c91160248f022898ff60a58016451813e45088da0198c4223f882e164914e52690be148835a063865a2cb8cc607140930038ebe005914643c813e45080c23d2875e1ea8d8e04c911623680664e5810e44e80e63fd833201f97e2122811214295fe40b80ae2d680be02440e70038ebe04c80e5043c00e3af813e45093961d78132445913e00591462e3848a043413f0038ebe04c9116285913d04cc00e3af8016451913e1d7870e5c88e8e450808e2868ff5030c00e3af8016451913e1d788b244580c243c810e049c59e2438ba903fd60e00181dd030c00e3af875e005914622c911624387aa36380c245080fe3c0812644e88ca04c8ff602185a264c96ee1168dd245390624528be624a92f504cc00e3af875e005914622c80e70399115049c00e3af875e005914622c91160309142243913e1f38dd2168810f2898ff503fc00e3af801645180c2450875e22c911603f83923fd40ff0038ebe039ca2644f40c30038ebe44f875e005914622c8a1644540470a1892e577401f09598e9005c00e3af80463fd913e1d7801e45080161ca882619940bf02f82fd02bc29e4e5800e1d787aa3af8d8e043981a05482aa0288f8605a876a24b85f249a401f0038ebe00740470038ebe288913d00fc18a09996e9007ca1244f40172879115003c01e1d7800e21a8e920118016447806600f8dae02b850a0308ec623988020398ece31182e23aa854214597ee04c8ec9039c50a2bd8aee278886a15685325fb8eca1b798064918e8a3b4835e0a68bea24c8ea660080ea3798dde481933604f812d030c50a2bd8af2278886a261971e313806e20b8ea63b3815623b855a15285323a297ee3aa8eca202980612195763b497262b980c229a8ed62a18e9a3a88bc6099867210182723a18ba502bc00e00f8dae0078e9221a8016447806601189e21d780e63b380fe3b188e6200812606d980630e83fa123846211e8e8a0d88ea20a680ae50e91d63a6818e3b28b3e15c879906dcc463b48bce3b597de2ac899619f4127278886a0498ed26018c3a5fb83fa123846211e8e8a3a98ea2590967a0d191d23a5979602c8ea9049caf62bb89e221a89320498e8a0a6964637797fe4cd813f1e08b81049d3ba1238ab26458ed63a6948a47289ad03fc98620b8445039c9e221a80e63b180fe2fa812503fc80223b8af22bb89e221a8b4e3948e4237a933663e8e962f68ea203f81273b49806045ca365fb40ff2bd8aee24c8a562e040e723b80662bd8af22bb89e221a971e313882e3a981563a2880a03a8a365fb980612195763b497262918a6a3b58ea21018bc62d38e4e39092064cd95722e0403f003886a005911e011801e3a4880600f8a2a3b3806e3b188e603f8bf203940ff14289e221a8ed25d4968630c97ee14a951a3b240e72bd8aee278886a24c994a39d8dea63e89ba3a5829a02c8e8a3aa990a15097ed01bc50a5638eca14583b23aa403f003886a005911e01189e21d78a2a3b3803e0398ec62fc806d039c9e221a88fe03989862f08ed259d8bca1f58ed65f7867d00fc00e21a801e3a48046005911e28a8ece278803e3b188e60128e8a0a6995201bc0e63b4404b642804900fc00e21a875e0078e9201180164478a2a3b38af62bc8aee2788afa01b958e3a28eca063803e0fe843a10b97ee3a88332166968612995c25ad8ed227a80020d08a4a0ed84ee174927a34d403f003886a01180164478a2a3b3803e039d686012ca325fb403f003886a0078e92011875e005911e28a8ece5638eca063806e3a28c4a23f898620180662bd8af22bb89e22be8ed259d87d61f6803e28c97ee16684a650a8b1227a88be5f78eaa012920635994b604f8e9a0288ea20b281160c8404b3308d3e39c81b613a994a059866e2488e965148e9900fcc4a094826609f89d23a68e96248926e091994a3b58eb239b866a5cd4017007800e3a4886a1d7870e1ca803e0058dae19e88260124017003886a1d7801e3a4872a00f80e63b1850a27880162f08bde2ff8ed63b380ab2cd9425005c00e21a875e0078e921ca803e0398ec6142870e01180fe3b38e6600596ca2418e8e3a287d21f6800600092f210e80a903fc80e14289e221a88ea156854a5fb8eaa0cc808e0ca989a0fe8e8a015829a654967a3b486023a540e71c3886a2089596012c6663b3855a5fb403f1d7872a1c38046007800e3a48af22bb89e221a804a36b877a00f867a20997f63b18e8a3b386665b380525fb88a2226827a3b58bd6648840e1088ea65ed8ea1012c00e21a89e21d7804a0988ec62fc8bde2ff8ed23b58ece2c3890659f404b003875e21a801e3a4804619d8e8a20580561c38af22be82623b1829a0128ece39996ca2418e8e10e87d21f6800a001800202a8b0e4bc89f615c8a7a3b28ea2063834a02b84ee5ae94b502ac29a2058af62bb89e221a8ed22578a4a24c8b82) (ReplayFast.packedGroup 3 0x2898ff60cc80ae44e80be142853a148909242f8b122cf8b562f08c2a452892a4bd811102fc00e3af90f204c91160248f0202b913a20680c23d28296005914604f91421d787aa36388da019913e02f83fa109902e29a963a2f08c2a452892a4718dfa26e40bf003875e1ea8ebe363913e0308f4a43c813244580923c080ae44e881a2898ff60cc8296005914604f91422369462348810e42f857a02f811351c906102fc00e3af913e28189fa0248f0243c813e4508016451875e03a83c25b880bd043c00e3af90f204c91160248f0202b913a20680c23d282961d787aa36388da)) (ReplayFast.packedGroup 2 0xaf03a946204e8d2232683be31880ad02fc54e4c2967102bc0425ba409317c80a660840170ba845652b8365003c0920038ebe00591461d7813e4508c4603981fe3fd40930038ebe0308f4a005914644f875e1ea8d8e43c813244588da04f91420248f02))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,204),(5,2079156057640278499976),(7,205848472182761753853565960),(8,7613661728297625),(15,5047026106740515336),(17,3248810681703793179161),(18,8774191000904265),(19,15134095467617288),(27,8776396466582041),(28,1018374395076689049497383441),(36,309792481017842287650282504),(37,4060853603523441297),(38,7084725899970713),(42,17626476942008),(43,69829927631705758844789446681096),(44,33470900893),(47,158691258777727347689041173512),(50,14112771101329),(51,16587344140957),(52,8495681722747037),(54,14113442189981),(55,8454709989642776),(60,3516414008268999918105),(61,7768082714927316497),(62,4903897663780430344),(63,33479295641),(69,22580356681),(73,33470894745),(82,2300877133757093585548),(86,10461630730776),(102,305070982596672840800997289105),(103,14868144798361),(108,8775769401385537),(111,3257384372658472239129),(115,8454710932065816),(117,8458009466953831),(118,7930804927017608),(124,13760165613609),(133,33467740808),(136,8493545369710737),(137,7226084277697172),(143,32242182217),(150,8458008524525609),(151,2953787185642344562205),(154,2300969038010447585809),(173,15409433067593),(176,6763729817727513),(179,2226442341698060734024),(181,8737285286186569),(197,4348237618891217964),(199,8316799010820748),(200,8316798071296652),(202,13287198642824),(203,17417754471081),(220,6803183009876104),(224,32397152921),(229,610414865711957646804859020),(232,16512031691280),(241,22588444696),(247,8493544427827857),(250,4349895347044425356),(255,13209459523625),(256,1178095696573553067708953),(258,8735635210539536),(269,13760165634632),(285,30096536137),(292,600636906584015535612424),(296,41085856819),(302,16519547883561),(304,280886875866445378987763720),(307,600767375809796515215788172),(309,794724793926112301305884),(310,15415743145056),(313,13834129845396),(319,8774196118244502),(344,7048435560140360),(365,11055803912975914),(367,32369273983812391854745579287350124525628),(368,1178095805087600493815977),(371,3429363253233146522),(376,16934844337175),(391,8777772603335758),(394,1783287258481026422824),(395,4564868903552231564),(396,7892859547861065),(404,310042849668344103852330006),(419,2300516667109541200424),(430,2300679677336206193168),(431,11565304958488),(438,7930665878237841),(443,4618489684222361245),(444,7442413275140332552),(449,15322880069),(450,14321218563720),(454,249497656920431889449493006),(462,17138717126837),(464,6766960583429696),(465,27029768345),(466,158749372376950559435319685640),(467,14871378104968),(469,103062604),(473,150285),(474,2584294669048180126216),(475,2069518597353927370780),(481,158763879191060546850473660964),(482,14389928339592),(483,9022690990070944),(486,8668643136982175),(488,2300969037885119484056),(493,4902699262808430600),(495,8777846453797560),(497,81249924494325926070733206989832),(498,7659996117848591374),(503,4042025830397296680),(522,6803733828133918),(525,7891210270425625),(529,54629017),(532,9023792383103664),(533,59085457),(535,17555872101009),(536,16522794078352),(537,5785439974145137672),(539,4328811997217718841),(542,7050083887795776),(548,8457458768712256),(551,27970078889),(568,2300517793009448030273),(580,4493516996006478496),(581,8742242756125793),(582,13838564283033),(589,17140188271249),(610,8988606532264096),(612,2365784844818789777038),(617,3248919190308256784463),(629,17418433174176),(631,5912352759505782792),(633,107013222),(635,17058566279721),(643,3884897401402203839496),(662,17143546851985),(667,8918237785196684),(668,2226532415278285146252),(672,34022464173),(674,11565300224536),(676,2069931838901203528756),(681,2226874687262154080272),(696,9023792654418577),(704,2594076804583522337305),(713,3470279979761624182839),(714,17057758095433),(716,8492717099231248),(718,8989434394538167),(732,50767394362),(749,2584132432534088987144),(758,32397154973),(790,617725588172578563230366907),(792,215833),(794,15098911095528456),(795,6362182751183185928),(796,14535961142107144),(797,14817436118817800),(798,14958173607173128),(799,11580473886645256),(800,102014028),(801,207625),(802,207629),(803,209677),(807,61590186527553362393878082362376),(808,4922442172809125936),(810,199447),(815,5064864033765858312),(819,199451),(822,219933),(826,201509),(828,209701),(830,2851879733067373627400),(832,217897),(835,17137102044825),(839,217903),(841,199475),(843,215861),(844,211767),(849,213819),(857,9575653216891409),(859,17416281234060),(860,207685),(864,217929),(865,7443823335734807566),(866,102032468),(870,7569924125301181454),(871,102032486),(873,201595),(875,62973552),(877,105964646),(878,207711),(879,3248936218924930861600),(880,33204570248),(884,17419511115960),(885,17138179475592),(890,220001),(891,1516692741183119019749905),(892,17140189064885),(893,11635638956593),(896,16591649608390),(901,7931354156730513),(905,217969),(906,12460950106760),(908,221041),(910,54044750),(913,215929),(914,14870974401672),(917,221049),(918,310033700660872262009765908),(919,13760165628969),(920,17622438853265),(922,17419509794980),(926,221053),(927,211839),(928,8777843897107113),(930,37807632),(932,39904792),(936,45147692),(938,47244852),(939,4348268538627385897),(942,52487752),(944,54060622),(945,58769492),(946,47769142),(947,65073236),(962,37791760),(971,13835874674828),(1062,47228980),(1086,50374720),(1095,52471880),(1114,9023788619747985),(1116,62971988),(1136,215881),(1139,213789),(1140,215849),(1143,2374756402170126492300),(1144,7570555448443559968),(1145,6345578553125412384),(1146,3959135865762748334621),(1147,181009),(1148,309943929508495936385719304),(1149,309901178673857531306322964),(1150,1182881739960753607176),(1151,5787134127510698044),(1153,217873),(1155,221025),(1156,605359164944826568024584),(1157,331009061333201575221256),(1158,8989158034473662),(1159,266408322059974804597120008),(1160,17144223984297),(1161,213813),(1162,164661),(1163,5552520601974100500),(1165,164625),(1166,8774196247212694),(1167,3897912296967842952),(1168,4438345286134873750),(1169,16587346236070),(1170,2584132431912392471048),(1172,27559012497),(1173,17556945865878),(1175,2300515822684611068432),(1177,302690337643277990389375008),(1180,193297),(1185,6363594604399341624),(1187,7332462832726673),(1188,3897913258100204168),(1189,8774192083837576),(1194,4492388481533036692),(1195,8774196252994201),(1196,219921),(1199,15489447580305),(1200,6794528315410753544),(1201,7226287348593288),(1202,15489443115665),(1205,8772543756709000),(1206,3699753913361439880),(1207,8494925408731808),(1212,17419504550584),(1213,1182342260392192138769),(1214,17135751735432),(1215,2226731103486768128652),(1216,4493196687398480008),(1218,1290388391836963898929672),(1219,8741213723243153),(1220,17625662980789),(1221,17144226349737),(1222,16588959199889),(1227,4619617373121774237),(1228,310042849704372900868931606),(1229,213885),(1230,196369),(1234,5354361875177162772),(1235,310076377491656525620469792),(1238,7048435560140328),(1239,219929),(1242,4902736579635716616),(1243,15491464773273),(1244,280886912814082275051579400),(1245,27971129992),(1246,309901178673857531306321928),(1247,63292113),(1248,2952652102614654933536),(1249,2584726907063205376520),(1250,213149250945457119270541320),(1252,6635535096637610064),(1255,17548210687135),(1256,32400315049),(1258,2953789297323547054624),(1260,4602484649933500063),(1263,309943947955241182356581390),(1264,309943929508495936385718280),(1265,17625670832793),(1266,34425106073),(1267,17625662976183),(1269,12667917259400),(1270,13837351070868),(1271,8989158432661679),(1272,2510507374718526692364),(1273,9023792377844369),(1274,12667109576753),(1275,16586135392904),(1276,7050084827582016),(1277,24742285969),(1278,8773370542114961),(1279,8989158440788143),(1283,310042849704513708018912278),(1285,7225189044662408),(1287,17553717554841),(1288,3248377667293299359761),(1289,17625670849208),(1290,17625670861496),(1291,33482180789),(1293,8492721272868004),(1295,8777843892371094),(1296,15489449672349),(1297,8985299258256526),(1298,8777846044590745),(1299,8777501774021296),(1301,309943947955240559853186068),(1302,9022690182660767),(1304,3958414689484041892369),(1307,6486523796869796),(1311,3896502649097060921),(1313,17549412348558),(1315,13491064809997),(1316,30252831385),(1318,17625662975657),(1319,16590438765192),(1320,8989433319234224),(1321,15490927137416),(1322,30252831401),(1323,7612422760247944),(1326,33476931253),(1328,6363594879814121532),(1329,158691291908350519215097392148),(1332,16591646720681),(1333,63279769),(1334,32400315033),(1335,7046786292698640),(1336,3483265367540058248),(1338,13287600509576),(1339,13837221052569),(1340,213149250945457119270542344),(1341,27029221000),(1342,7084724688596104),(1343,280906061057377482313052680),(1345,17142876564137),(1352,17411977073292),(1354,17138175782536),(1356,5338071234945240072),(1357,8777846447231641),(1358,17418425559721),(1361,8989158433460912),(1362,591413588873897153937428),(1365,16593123869233),(1368,17419511105700),(1369,6633810030940168240),(1370,3027124507313844531720),(1371,14535961144472081),(1375,1211152911605395548103337),(1376,9023790901451433),(1378,2621692453423137695756),(1379,33479295671),(1380,8776400380718742),(1381,8776398502464708),(1382,5070681351164037140),(1383,593418107794241993618761736),(1385,8918790096394813),(1386,9024754723417775),(1387,2365767394335672328849),(1388,2300969426219290935441),(1390,9022690990070817),(1391,16591645672109),(1392,8774195175835784),(1394,8953282165046967),(1395,9023792646292137),(1396,7641203395148654600),(1397,17143550018193),(1398,7085552545378952),(1399,3248810681704734040096),(1401,14868016345736),(1402,2953789297323547836445),(1403,34010925237),(1405,4348694953206293132),(1409,1037863712466391569327464968),(1412,3248936219200211419673),(1414,2365677496890177954440),(1416,6766964746019897),(1419,17411977861772),(1420,3248810681703793179153),(1423,3248937204707033915424),(1426,2953789297323547834897),(1427,4005894371725882006),(1431,3248937275074971475488),(1432,3248882176004682973721),(1435,2842890548417974000164),(1436,2510507408733730251278),(1439,17557489051864),(1440,34291970776),(1441,34022458025),(1442,17419506921656),(1443,3036780859402798009358),(1445,14868145058454),(1446,2328549046956206405772),(1447,592979010848489924633575444),(1448,3470279979901613277752),(1449,3248937063969544245792),(1450,908394767370551997571208),(1451,7824218603207318),(1452,2510795638902516621838),(1455,4922441070876335648),(1456,16934034287711),(1459,29045658310),(1460,2584132432808967680520),(1462,14538234394323976),(1464,2787749812204392434702),(1465,1858795885620108296),(1466,5047026106874735624),(1467,17556950045337),(1468,6777925769845583928),(1469,3811544110498599177230),(1470,520328754023386945428488),(1472,9024756204027070),(1478,4494257177791672528),(1485,7588217796536591382),(1486,8988948916944534),(1487,33735653531),(1488,3699753913227222152),(1489,7568338626843533344),(1491,3258141788287312628750),(1492,33484503155),(1495,9891624026381320),(1496,310033404935378227391643668),(1497,33735927451),(1500,39888920),(1501,8777500301278873),(1502,32812402861),(1503,557885891766096045284360),(1505,310042849596250774340381713),(1506,2953734831915555643424),(1507,557885891766096447937544),(1508,2731128797301850786824),(1509,2731128797233131310088),(1510,2952652102613715402783),(1512,8773026003890824),(1514,127742771953613737917591857160),(1515,8777500296827537),(1516,17419511111856),(1518,6363594604127498296),(1519,2731975896588261541896),(1521,17143546867353),(1522,17626478015129),(1523,2584132431707442786824),(1524,15322878505),(1526,4490977316318783553),(1527,17144334568532),(1528,32394793617),(1529,17069303718472),(1530,3248936219338187244049),(1531,44099112),(1538,24337793177),(1545,2953735113390531033617),(1547,8493613687578767),(1548,27564007597),(1549,7260166721970831),(1550,17416280416908),(1551,7330466747196044),(1552,8493750049383052),(1554,27562160785),(1555,81257381186615761941467698042888),(1556,155016181065592591423535061000),(1558,4494080152119373993),(1559,7588147633545564692),(1560,8495681051658385),(1561,33483496117),(1562,17419511110313),(1563,2842332243420142391828),(1564,17143555243673),(1565,7750699433538379808),(1566,32811092141),(1568,310057487827568040512339988),(1569,27567425681),(1570,2051306255284115942544),(1572,16799952636068),(1573,7426443565357375536),(1574,25952342673),(1577,53842577),(1578,17144231334584),(1579,4602449121685102759),(1580,7426442463963815968),(1581,158763879486822210076136718350),(1582,14868144796305),(1583,2519153616882480470560),(1584,16591646724753),(1585,8458009466949192),(1586,16519549740135),(1587,4830537286169928205),(1589,158705822667002363006049858056),(1590,81257381186615743928240644829704),(1591,2300968333780513252424),(1592,2584132432805744618504),(1593,16314063185008),(1594,402047797232024732310536),(1595,2510795641243408802312),(1597,2510796238411228519436),(1602,33470894737),(1611,3508417975162598111292),(1612,17134816408200),(1613,7714673941509087280),(1615,6765310376174121),(1624,158749443387619636013999075857),(1627,3470297994300125114393),(1628,1342962821206963189201434),(1629,13837357109924),(1631,3627660029253141009),(1632,1856659056776397996560),(1640,7048434620354120),(1642,13759225827369)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28512,get4 s28512 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28512 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x289900e0cc829623680661c48a664df80d23e78bb63308cb6481813a04b83fa10984120288a062ba8ade411907a1e9813231c89be27183ea0eb8fce06183e609243a7466839e003919a53482d50b0d19a0b0839f28591a50b0d19a09982d5056c2c20568096003839e46594d20c741f716c81f50b0ca2a025415b025812a05682c2025800e04a815a01987120e7916e44083a63c480ee1fc8a2a4658a664df80d23e58a3609c90060fe842610483322b7903e41c80d60eb84ce0f883750e9ca2a46582660c7439f28780950e4c00e1c4900a0348f6d0cdd75e070432714182631728b79056c2620568a2a28791960e0831f28d90050c6c48e2b886f61a295c9098c26205689022879102154853e149900642890ce02195e50b3d30e003426300387120988a1e08b91023c480ee01787f228a919629980d23e5828a28d90060cc80860a189f60fe8472116825e04e903e41c82be48185f23f182c735697990a1c00e4df8a661c483320218aea27d838630d858a2c6426300380c660e8a1e08b9102467984a0ba92ca2fb90a228a919621782660f78466468900640f826241c42670038a661c4986221280c645a89c6610426301a91f9077c266003412b003875a3b0915e0258a1e4554097003871202581de0a1812a21a89e22bb8af63ae8dae3b18ece52a88fa20e8a6663080d25fb96ce5278e8a3a5855a018871600080ee09f8d6e1e98ed2248826243e82ce31395be51683fa1188ea23a68ea6029818a0d19215098c4322fb85fa47f982504ac1de003871204a918a461912220f889e13641f30898b7904ac2860778096003812a44b91a652a88fa380900e22d88ba22a81f2142854e14a910a43582ce09892dd07cc00e3b387124698a660348f9e05a98c23c6827e03b919a52a900e0d388fa38088aa52780521c998ea062818e3f390d607c910a0b292dd07cc00e1c4875a46988fa527800a624883a0008d6e2c684b629987a624891b22bf98c23c680ee46694aa403834e0348f9e38088aa014876210c81f20db82c62f08bd22b591b60c1cab6046836226442c717e80924d3831a29782b333c8e1107cc00e1d6883a23e949e0008d6e46c871229980d23e785fa52a900e6308f1a10c87a62488e0222a88ba3b38d063408cda356958a08486b659280a607b86422f09046093982e214412b00387120ac911e449912a2378a664df80d23e082c63bf805607c8ff20cc94d227d90ee2bf85562ed8cc23328c624818e56355812a55596f10b1c00e0ac912a29981aa1c482c63fc83320bfd2520b8d7e208884d227d42c707c82b300387121d894aa23e883a0aa82b24658db645b90063c48a6652780d235c88de156806200280023e5870262487a605a827e56742b30aa88fa00394aa06a87120b183fa288900a3ff8ee6299949e03488520b388de015800a3db8c225888fee62482b24058afe3328b2239596a10b3ca6631388510b1c2aa23e800e52a81aa288900a3b98a6638088b622e88aa0b1850a588853231392de3f98852098c6ce11882610b1c00e52a883a23e949e0008d6e404871229980d23db827e0158ffe4e18cc2318920635587b660980a63fb95be3f642b309f93850aad8a600342870778096003875a3b0915e454915a003871229980d24df875a38e88de3b087624468c823e294aa23e98c25278d6a05a8ffa3c1805200280021c0855a09f989256787a5077c1de21a8eba3b18ece00394aa28b97ed09ec00e04e8d6609f8e9a5108e95077c1de5f942670358a7e0c741df00381de080826608a427309f8cbe4e1426752a8a2e40141df077800e52a8a12286900d06bd2b231a81ae04e41eb2fd81e9098c36214041eb0a095e9025c00e07a809608b82563ae94da36b425700391965369125025c00e27880963d18f623d594aa1af409707a89e204281da025825644a82ce003871229980d24df875a27889022888ff20cc808627d825e0af82622c6894e30d8aea55f89c9098c17a16296aa0e1837e1168365097c9d638a8b1904ac00e03b87120a2982604a91320288a6d095d49200341db00391865369121042c00e44b94da469409700392ca0fe875a0ba86da031983a212984a278809644a908e44c90ee21783de610846614f85ee2fb913640a8ff2417830e1e1409700392ca0fe807a031884a0ba814e1d686da076983a240984a1c494da52a8e16025870a441917242991aa3e6900a22d88aa14285aa2c181722fb878e314810a3f2811e097844a355985e4104247003875a3b08f4e45694d644641eb00381ea080822e091800e5249125091d4923ae422f3a48f5908acece21a9199080cec621a918107fc71207ed88644941eb27881ea2848f6107ac9e20038a1244b949246241df2849189042c10a1a88ac20d882422ef973e14141bf28981b72859009055c06601a83c504fc9fa48740930a2809104cc8da019818a099956e32d811335d81ba2239569043d1ea38b40e70a4892e47940c33788c6223680665b481bd) (ReplayFast.packedGroup 6 0x3875a23f81b60cc859a3a088ae1e382ca0ef83420d5835a0dd845241543bf28583b31fc871e3d781323f2431b003875a0ef916e401831a0ec43bf0ea800e299937e3108aea0fe801e1fc871e03b88fe0ef83b25dc90fa3ff8296526845a04e90c641a8c9206396d90efc3aa310800e4df8a662b58a862ba83fa2b2801e03b93ca0ed83923fb8fe60a2813a4878c9a25a8a0e5dd8fa90edc00e1d683190ecc3aa0038a664df8c422ba83fa1c480d2619801e1fc80ee23f83b20ed83c63ce8f26560949a11685ea0a28f323cf8f3662f81390edc7f203b88da0a5813a3268c6249281ca05b8f750ecc00e1c48a6603487f23fb908a3df8f42560817209f88da40980a64e243ab00394d20af423708d81590b7c8c25a589c250a42370da800e025801e1fc871e03b88fe1c48a66619937e31080d20af8aea2b583fa2a18a2636d916e44090a23e58dba05c85ea0a2813a4878c96481896a4738d5a27286ca1ad89222e7821208d897d0b5c00e1d68ff9007c01e014839e0b582de3bf439f23f94a600342df003875a00782d63c4806601a8eda3b985a261682c10b5c00e62980160b591263fc80623d180fe05082590b5c016019806a055900603f81420b7401723f80150a0ca1a455401f007800e0a082d63bf8f1252a8ee60e783a72868f150e7c00e1d6883a23f874e0008d6e3c796ce22a88b600294aa3b994923b68f0a3be8712299986631080d25098aea624971a3bc878e3b785a60fe8afe05b85ea09482f60c18f222b18bd211386ca3ba832f6178d550b5c8fe00398a6050912a66a8ff2005c33201f814e168801664c428300782d63c482c2003875a00782d60a08eda3c48a263b9831b16898590a0c01e0b58f120b0800e00782d63c288da3be8f1223f871229998664df8c420348aea3bc8ede17a8bb60a08c623558a263b99582116949a3ba8eee4e08ef50bbca1645c42d705082d600388fe0bb8f5a465807a4b28a32401833216880150bbc1420b58a260b7ca160b742eb05383c50b7c8fe0038f5e40285a201e92ca0cc8017005837d050c00e212875a29981420ba95b10b5c1aa05381420b5919628c90050b5c1aa053814206f414f003884a03188fe1d6925201f893606089520b789ce60f814e26398350b1c186062943e3f24143003884a23f87121d68a6661997ae31087a20348aea56c818216981422cf9619007c00e1d6801e3c195d6642915a003875a45582872868ff9007cc4a03f958e23f800e0a182c63bf8eda3c48f0a3bd883a4cb87260d6818e5168ede0078ee10b1cc4a03f958e23f800e629884a398912642e8f46447945a3e087260d6818e3ee801f040801d0a1c00e0a18f120b18ee653482c10b1c2863c4836a0af82c32858f150afcc4a03f88fe003875a299937e1e8944e2b586d6118898a2b1428700395d6642825d099ca8a08b425f056820b4028a16401415b289812b28c9195025c09604a815a21a8ec63b3820a099825e43e426715485565fb8e92021890251f425f142825e3a489020bb96960688eca14b851a5fb980a3aa425f003855a5fb94d20ad420b003886a3b38af2278820a014806601a802e00c805e3a497ee3a2890261282ea4b282664af94ae031983a3aa83fa1158dae43e8eca3b485ee3a98c02194420b21a8ece0b08e8a03b87f20b590fa0ad89e221a800e1c48a660348e960a2820a3a48a365fb83320a1808627d83fa11c845a097813a3a88ea60af920617c82c63a6420b21a89e2003871229980d23a5828a2bd8af22bb88ee28d97ee0cc89f60c68b4e3938e5239092064d7933604b81ca028820e0828a6e2e28ed10c6c86a278800e1c48a660348e960a2937e2f08bee5608aea3b48ea20fe8b160298eaa05993890b5c2b600394d204542cf0d284ed0b0ca365fb82660adca2a36b41d300380c649497e212281d257d415b056918a0ad809508ec00e0359521066c22216097e1047c11e228889a066415b04a8096056823a01982d63d8423b466839e003875a08e82c23c687f203b871229980d23e7850a466871e1cc872e27b900e0cc94d244289f60a289fa0b38f6202182860df825e0fe845a0d982be487941e3f3897a46d42cf003875a0b08f1a1c48a660348f9e534910a0a283324df850a3b3816a14e852242a90d60cb91b20b383fa11c813a4118c9602991ce56242cf2ba8ade0dd8c220d78ac50b0c00e299850a1d682ce0998f62403852a15390d64428c4e0bc831908ec2c23d8823a0b5c00e1d68712014806a017900e3c68332031884a60e984a0ba92ca0538b1a115811e27d879e4db423b466839e00382d644282c23d8919a1c7871229980d23e783a63c680ee1fc828a27e8a264038332021828627d83fa11c845a097921e04e904641e82be324920617c96da3f38d5a08e86b50e9c00e031983a61282ea4b2885e09983de46c90aa11991b6403904641e8bd247e42d70b08f62466839e46683820b542c3466871e0b08f1a03b87f20e9910a0e7800e3b3919a)) (q (ReplayFast.packedGroup 6 0x61687a1007c096003875a007803e014802a017803601680560e7911a003875a0e7872e00788fe1c48ff23d1839244983320ed85a25e880fe4b1821644a968a0df83fa0c58f824238a8e1ff913223885fa0a289465928b0a356934e1f28a4e25a902a4f58366068959100fc09600f800e1d6915608d911a52a82d60b1832f28691590b1c00e1d68e3a20e88fe1d3800235b91625b388aa22d800a52a82d6524801e0488712299986631080d22ba83aa50998925c690961e38f8a0fe90f61698afe05c82f60c18ac6459844e2f490320cb964908dc00e1d6915608d8243285915908dc00e1d6915608d8f4e0ed8a260b54237003875a38e83aa43d801e1c48a660348f8a0a29866425817231091562368a264928ffa32e958261a91ce40c9162029958900fc09600788fe003871208d82c600f839209080fe52483163fc912a0cc808616887fe10f92c6238968a3e091320a2964a48d98ed0e4c00e44794aa3ff424300f800e00780ee23f8b4609083160e494aa20e874e5b3900640283c600180021c587fe10f829635b83e263b901232992062fd8e323569566592978a29384d50e4c03e0908316003875a00780ee1cb91263d1912a1c982962a387fe10f83e263b921e42e8c9a25a8c6256481865ba4243003801e03b88fe5638c4a09094aa20e96ce4cb90063db83c63f9871609f83e1090cc4a563800e1d6801e03b88fe4498f463fc90ba1c98e820f888ae56e403f003824200f949212e424345b81eb286917100fc00e00780ee23f83920909126465822e440883a1d3843a1ff8296000813a35b8c9a481919e3188d5a00f81ea3f194423e542430e4800e00780ee23f87260d3825a20e874e5b3800a00088ba22a8d6e28691063d791aa0a598ea0628fca5108f9a05a894609083e243442430038d6e0078a1a46a91063e685fa10c834e03b87120ee8bc2306964a02491ae3568d5e4108d1e3368a7e5b882121e9907607b89c61a682410eecb3e138800e1d688fe0078a1a46a91063e685fa10c836a03b81221d8942a2d485662bf89ea42983ba04e87b61ec87ae02990420f584960f695aa46b8bd2592934e3558d4e29789fe34b8e7e3838ba212f8d262db84a10f6cabe0f483da26443d7003875a60c83ae0e5863e171811a16e824d0eecb3e17e8c9648191ce4898d5a08484be59286b607b849a2f4864246b850609397020fc83610e4c00e00780ee23f958e3128392449822e433883a5b3932e063834a1c58f9609f98e90e4c01e5638c4a003875a03b88fe1c9834e096883a5b3945a22a8912094831a2868f5d0c6c3e263a818a3ec42c708d809600382c60ee831a0e493a244743bb00394920ed8ff10e4c3aa0c5800e1c48a660348c4200780ee23f831a4e8949a4498f823d190ba1c9828a0f8431b0ea83160038a664df8c422ba83fa2b5871203498662b2875a00780ee04888fe3fc83921e8874e38085a600288aa558878e40482f60c18ac6405844e2f480923f6431700390ee52a8fed0b1c096310800e4df8a662b583aa2ba8712034986608d801e04888fe2d1875a0da82c64478d8a4268f8e43e94921d38e0237185ea0a297721e8800a22a88f205985a6624878e2bf82f64dc83060c38ac611390350b1c36a310800e4df8a662b583aa2ba98662b2801e23f875a1c482c6449825608b91021d38e021e8800a22e88aa16998925588afe0c542c70038a664df8c422ba83fa0ea8712034986600780ee0b194924f2908e3e090ee42e85ea0a2831a61c8fb90c6c65628397450b1c00e1d6834e0da8a664df8c422ba83fa2b583aa1c480d2619801e03b812223f87a21698b3e2d48afe2c382c60c68f463c98f6638088aa1e382f60c18ac63da844e2f480923cc431b23f801e048800e6198c42299937e2ba83aa2b5875a0d3836a1e885a62cf8b522bf8b0e0b1872603b87120a598ea061818a0c588aa26395963ee43170a5836a0fe800e1c48a66034937e048875a272878e24882f60c18ac611383da0f5824e07b83163e88f763e98f7205b8bd248b922a4ea43170a5816a08f8cd6473920635487b6029904a4138bd259242c70da83fa003871229980d21d690ee3d0910e4228f7e38085fe05b88aa1e382f60c18ac60ee83160c3934a0db423f08485f217e904908dc09608d831a08f831a003875a1cc872e00787f21c780ee23f87120f782c60f98a1640191020cc8086168843e4b182165a28f96428919e0a288665e243e7003801e03b88fe1c4900a441833202185a24b197a20df968a3e683fa0d091aa0a2813a324920631c8d5a061964a4958bd246b42c70f7831a00787f21c780ee0b1919608b9102236843e0a5813a3268c6247081ca22387350b1c3de0c68a16003875a1cc872e007871e03b8f5e44182960f890d22cf82c628198e90f8c35a06398e90f7c31a00787f2003875a1c780ee23f80fe31283be465900608b8e8223693122cd88ae42891a21e3816e2a582520b281ca3f18cc225e87c90efcc4a03f958e) (ReplayFast.packedGroup 6 0x25800e1d680163b1886a454803e4008f5608087262d18712166990a5a18f0e46380ee01b91861ff814e432835a06383e231a8c7209f8e2e32d8f921db80da05b903a070842e29388da55991222f0808e3709425053c00e1d680163b1886a454803e40080966428f0e01b91861ff9686463859a0cc8f5608087261c48b3e053912224194260238bc2392837e57094ea53d837222a83420fe86d21b8903a0468a4e09295663f0956e386414f0058ec621a806e050d186285820101bc00e1d680163b1886a454803e40080966428f0e03b859a0cc8f56080872661994364e8909e1708342448816e43288da063833500fc00e1d680163b1886a4548f560808726025834e01b90fe00f8f0e20d80ee28998ea44881860628fc228683e246190ca619814205b909d050c016003875a3b1886a45480960c5909e2cf89063c384320da82021c487622b28a6620f949e5b3800a00088aa55898921e9918e2588afe24885ee08181421ed814e40e80ba3238e12297934e2f08bd22ba919211386a204683622ec8326093414f0c38cfa48b41430038a660258b3e0da80163b1886a32592064898d5a48b84be1b286b640e849a2f086422ba8506113836103fca16461406f003875a0058ec621a9152080834e3d5872603f90ca063803e3c3806e03b91220f88c6a09f8d063e480d2005800e3b1886a02580b242782020d38a6620f8bda513903a0fe979103fc0163b1886a08080962cf857201b91225098c46034ca1a461406f0058a26080403f00380163b1886a08098a6007ca264484017025801e21a801600f806e3a480fe05390fa3b2850e1478eaa0e497ed01bc01600f886a23f806e43e853a1488eaa52e8ec9005c0520e78eba01a805e5fb80163a2403f003875a3b089e221a88fe1c4803e03f90fa05380d25fb833200583b602185a264c8e8a36b92c60df83fa03b81b23a5836602493d63a840d300f814e3b2800e1d68ec25248eba1c7886a03f90fa278834a0508e8a1fc84320af800e03b8712299937e31080d22b58e962a1828a487813a25a8c925dd8c720648e99050c03e00380fe52481423ae414f003875a524872e15f82c500fc00e1d68ec2278886a23f8e9208d97ee52a814e3ae8e8a03b87f200f8eca06382ca43e82960b78eaa09a8dae06c843e63b9206356978a1b28ed25d495a509ac00e1d68ec203b94aa3ae871e278886a1c48a664df8c420348aea560826a3a5845a3a88ea6029835248542df003875a3b089e221a871261992225418dae5f78a4606c843e63b8a9632842cb003875a3b094aa3ae871e2bc89e22be886a23f8c4a534931636b88ae5f7878e2a582ca3a6897a19b9736366403f00382365fb94aa3ae875a3b0814e3a287f23a4886a23f958e15e8b3e43e803e2d792220a58dae5d48eaa10f98ee09ed2365e242373a4800e1d68ec22bc8afa21a82f244788560b78e8a1c580ee08d8eca063978d08dc86a278800e1d682f2447883a23f874e0008d6e3b48e9208d90fa2158e8a0a584323b080ee0b788aa22d836a2bb8afa0c58eaa0bd8dae1ff978a48d82790bdc5ee23f800e1c4875a2998c42034971a1e38e960bd81660c184be3b58d2e2f491e10c5c00e15987390bcc00e1d68ec21cc886a3a4823643e836a0bc83163a2809e03b84320a587f204e8c9648982be3aa8e922bb89e221a800e1c48a6603494163a58ea2059922d0c5c236050c1420af42f300398660afca3236b42370da800e1d68ec22bc8afa21a958e0af8eca36b818e0d284ee3508a3244788560b78e8a1c580ee31a401f025801e08d800e1d6850a0bc8f4e03f90f60c59492430872e0b14317003875a143851e42583923fe42f3003875a23f82f243d853a148909652e90c10bcc00e1d688fe5638c4a4309312145909508dc50a003875a08d82f203f94921cb90ee0b190ba143851e0f683923fc42f323f800e0bc83aa0c583be0f6853a3d194aa0f143bf142800e1ce83be3d18b3e14890b90f6c00e42394aa3f843bf003873a4888ff10eac50a23f958e312942a22d82de3d190ba145931242342f3142800e0bc83aa14d854e0eecf461ce8f390eac50a00390ee3d0873a15090890bcc50a5638c4a50a88b60b78f4614a90b90b7c8fe003883a5b34237142800e1d687321cb823603f82c60b790ce440850e14790a20e490050b7c50a003875a1cc872e08d82c628982de0bc83aa1438a1643443ab285900a429839302182150bcc00e61983b63f8850e3f942df03f8fee0ed88910b1c8fe2cf81a20b7423723f82363d682c6440853a14890a252e90cd0b1c8fe5638c4a433931214590a108dc50a00f82ee142803e03782c6142803e08d83be23f889214e852228582eb43494ba42942c72898f5a153852a440958e433423708d82c63c48f5a440801615390050b1ca260b182ea3b642c708d8a260b1850a00f88fe14e852206d814e3bd94ba3bc42c73be80163fb423714288fe003875a312942a22b878e0bc86ba3b6403f003875a))) (q (q (ReplayFast.packedGroup 6 0x3875a0d3803e1428016156854214a915e42a90d61c980ce3c687fa03b8a2644b806e59c8c9255b96f63f391b620a8096054c33e005899e0038712299989220f8b164dd80021e9896230986221bb4143003871257b40cf15682aa05a403f005800e1d6876200f80ce050915608a8db645b8f5a43387fa03b88ea35c829a063834a07198ea33287ba1c7920e26d91261c08bfe06b9195050c18a003875a050801600f829a033872603b8a2245d83e243540cf00f800e1d880ce08a8db63d68d7228d91261c0815206bc0160a688ea003875a45580ee1fe916e1c48a6620f9376002800262487a62bf892253f8f962f6895a40f919e1088bea5af9671033c18a003875a050801600f829a034800e0d387261fe80ee28891760538fce1a18a2644b806e04e89fa2868c92326921e46996f6318896a20f91b6072876a4dd8c262d081623e780022ec82ae18b81f101bc016267800e1c483fa10e84224699046299883e03580ce58b969900fc03e01b418b2888f6105aca2644b403f00f800e1c48a26288988644b415f2d096c1054ca2e465414f040818a09b98e9020c0c621080820574143288915d034c01623488ea45d409728691a501bc22a3c482aa397403f2888f19007ca264464017003875a1c480960058ec621a803e142801e01480d23d5890e01b90020cc9932049837e4b1821643f909e14390ca2cf81a24be94ae526835e54d801227a8b0e25887a62b481462b08c560c0811a26686a203fc4fa2ef80935d9824d01bc01e00380163b1886a01a805a024401f00f80163b1886a025801e3d5806e43f80fe432850e147909e0e4900103fc00e1d680163b1886a45481423c380ee01b90fe025801e3d5890e00f850a08087261c484e22cf81a22d896962f0825203f90020cc808664c837e08d95364c092c62a4835e27a8b0e0048f92258830241b918e17a89461e98aaa1fa8ad2487813a2b08c5625a8c961a893362ef8b6a64b40ff005800e3b1886a01b90fe00f850a080809614d80fd050c0160038ec621a806e43f801e3d5803e6128152427850e432406f0058ec621a801e3d5803e1428096049900201b90ca4ab8512427406f003875a0058ec621a91520078f56025803e1428d0e3f0806e03b8126400890e08087265f18b3e06891862d8923a2a387fe10e8c1e094921e25e9191007c03e142800e0058ec621a8202025801e43f853a03fd09e1ce986603f401f003875a0058ec621a91520538f0e03b803e14282021c980962d1801e432835a063851631c909e1db8cb61ce827e05a912223681b9007c00e1d680163b1886a454809600790025a1918e0cc814e3c380ee00f850a08087262cf828a46187fe06c8142448808e509837e53a8bc20d0903a06b8a4e64d41430058ec621a801e400828a05041b30cc803e14280163b1886a0fe841a06c428b00f850a02581db003875a61985c1007c00e0058ec621a803e14282020258542427873a007414f00f80163b1886a07690fe1538522400814e43241db00380163b1886a02598a644882022d18a261f7403f003875a0058ec621a91520808726025871200f805200a80d23d5890e0a28f0e017805a44881da40094d62118dc253d8a8e1ff8332168993204982161e28b6254d96964b183fa43f909e0588bc22bf8b0e09483023e4918e315823217a964a251934e2e68d5a3558a4e1f28d2e25f84c63728cea0c4428b00380163b1886a00f80d20af8f5503fc0fe44840d300380163b1886a0198056024d1226298f0d00fc00e1d680163b1886a45482021c980961c4803e03490fe0b18f0e03b82de0b290020cc808616899320df92c60fe83660f28f9211684420f4828a461903a2a387fe024921e2f08be225a970246442df003875a0058ec621a91520b18f0e03b80d243f809600f890e1c48b3e068857e2d896962f082520b290020cc808608d95364c092c627a8b0e0048f92258918e1e9964a1fa88650b2c0163b1886a00f82022868a2607642c7005800e3b1886a00f82bf08098a644880fe00380c6025890e00582971c4875a299827b21398624bf89622c397b230a967e56b4153005800e3b1886a6299122080814e18c40d3025803e243800e1d680163b1886a45482021c981261679002343834e3f0810205490ca0648c6a350827a51280d109ec1920058ec621a80962c78b3613c866e46441530058ec621a8202025812640097c6034406f0058ec621a809608081264008b462a980d100fc00e1d680163b1886a45482021c980961c48f5600f900201b90fe0548f0e20d80ee0f890ca15e8b3e08d826a448889e4e8873a62a87ea461909e2c3813a09e918d09ac8da1fc813a3268c6247081ca22389dd08dc09615e83320058ec621a83fa10481b30dd835e41b4153005800e1d68ec621a915200f90023d582021c980c6629925201f912205888da05390ca0d6818e0cd80e2041906e1158a16054884e461414f00380163b1886a02598a6448820215e97e203f406f) (ReplayFast.packedGroup 6 0xa6800e619872603b82be003875a03b80161fe87260a68c4629981220d382c6241883e5b3944e2b588b622e83fa1188a862b19426046921e14286d625c94460c68fbd0b1c402010426700398660998016003875a0a682c6455916e40190ce03b871e063852a0d298e90b1c00e1d682c60b2ca263fe42c71c880160a680ee28982bf3ff8fe60a2cfe209fc5160f841c314a8542421409f025812200f809e06bcf5e08b8a1a0f1409f025812200f8572005800e1d6829a0279196455916e40187fe10e80ee23496723268c625f3815a428873a449409f025812200f800e1d681c206b85722cf80161c987fa03b809e3ff8ff2234890650992f23078273404901609bc92a080d74e269409f03b80161fe829a286872615c8b3e005917244a88d20c594264298c1e5f391ae5bd8cb500fc5722cf8c4600f942602741c302581221cc809e06f803f15c8b3e005899e0038a666198c4600f87be2d889f222984fe0d884621a0944e1ba86f61e2821e0be409700380964018f1262995d60569125025c00e0258eda62995d606f8f4506bc32e3fe4097025815206f800e62999a244a41530e98ee5053d15a2859119038c9720408d85034c8a61404097005800e1d68a6661995d63c28f063bc8ee62348726150816e0d3814e3b8803e3bd818e0cd81063bb8a261188efe020c83e513403f311800e57598662998b3e15c868606987be50992422d884fa27c809e0d8889a12b84625ab944e0608789001c006442910200f806f284910500fc03e0038006440910a4e893f1011c00e5f8855e088403f00191021d09109001c016003875a1d8803e001915608a8db645b8f5a40188ea3228096433818e14c806e3c4829a1fe80ee0718cc232d8cca481920e395813a04b8082465804610b80b9020c332003875a45580161c48a6627d93a22bf91262c9871e4688c7230983525738ab641c406f003875a3d680964338532063801623a916e4558482494806e058919607087f6332920e0118f960b6808228a9125025c33236d8d72003875a3d6801623a916e45587121d880963c4829a1fe80ee034919628a91261c081ae023889e152878a4288162050954a46740d3003875a45580ee00587fa0a6856a0cc88ea45b848649193a20e1835e449800241c8a721c7903e101813a3268ca6470807248387362d28dbd001c0063d881ce00f80060f1800e3d893a22878f45001c03e005800e1d687120348006457917640387260cc80e23c6829a1fe80ee05490d60d6818e31e8c7631c8cc23268d7606e812e058888e028956a009808e44b4153003875a001915e0388f1a03b80161fe829a00f900e0cc87261c4856a05491a62a38a1644b808e0dc8dc253d83860468ac20fe921e25a897225b8fce46d882a09286e22ee41f3285912d05ac35e4e74153003875a00f8006403856a45780e23c680ee00587fa0a683321c99176267848649193a20e183420d7872e247912e000907a29c81322aa90463f38406069921e25a896e2308b4246d40e3003875a00f8006403915e1c98152435835a06380e21429899038c00e494816201f875a45d915e034801605383363f380e25d04153001803e403809715a9899001c00e1d6800605a800e1d6800600f82023fe4007001853200f809605481b207c98ca0cc800e03b80161fe829a1c9854a1428712023889e37094f60df83861e4878a0d083fa27d813a32496f655b882a13e84ca28490a5054c00e001853200f81523f993a228790b9054c00e02580ee00587fa0a68006152850a034803e1c48a062878b4a054833212192464e883860d7908e447800229c905e54e902a44c8406089c92a47c415303b80161fe829a1c98ffe3f88ff2050901224a89ba37696f655b90163ea882a054409702580061428226284989a3c5423701f92d9089c09600f81b1025c00614c803e0258ef601b8fe5025c03e0338a1e025400700f800e1d680063fe816a003875a080d3a2062ca1e446416b284915901bc48201f816a0034007034803e062800606c806e281833200380ee1c98a1e631808e4dd878a058833606381f328490d101bc03e005818a1fe800606c80ee03481ae01b41b3284900906bc0160a6800e0cc856a02393760e1878a0fe816253c406f632800706280ee00587fa0a6872600f80ae0018a1e010d11e0f890b9001c016267803e06287fa003875a03b80ae247872e0a6872603480060d0804228281c632d8cca5bd80f6287913601b8fba15a939d02bc00e29980160a6871220f889e4dd8ffe00087a6248874a2f08bea2ba90120fe895a09c8f6d001c00e299818a03b80161fe829a1c980d200f89fa2878ff2447833215a848605392460e18fba0d780060008322417902a10180ae09c838e3e08226438418b287818a00387126319886066ca123c5418b00f800e28780ce3fc819a3bf416b0ca8221033c00e1c482aa20f889e3b940973fc8efe15a97e101bd0163ea8b42069973900fc03e01b822a1568f5901bc18a)) (q (ReplayFast.packedGroup 6 0x24c31e08a404706f800e4c68409001c016003875a1c4800602590f63d090fa44088d21c9804642d835a06380923fb833203790ee629808e2278efa1e280ee0a6816231e95d1037c00e1d680060258f4201190b606391020d690f61c9801643e88d21fb80de3be80ee0a68c7a31c8cc204440df00180960248fee440889202ac00e6198221024c006025800e1d6804642d90f6440872643e8f42005852a02a90ee6298efa03b829a0f84047003875a00180963d0801643e88d243d87122cf80de0cc857a01190ee629808e227942662a8efa0e187ea2f08b0e03b829a0fe8226443404700180de02591023d08046224800e1d690f63be80ee00587ee15e8b3e440872643e88d2299986661a910e24a82024448c1652688a6226809203ac45a4ff4093003875a3be801643d87ee440872643e905a046835604c8fb61a884fa0248bb1011c00602580de440804622440df003875a001809643d91021c98f4200590fa2348fee03790ee62983163be908a1fe80ee0a697ce3308cb648196f659c91120fe993e10391064f79059037c00602583fe3fb40ab00183fe025c016003875a02583325a1859a03a81c202c808e02a8f4608b8f523d38f6620688ca1c980ee24a82023da8b363078b5627a80de166848662b943502ac33202c808e003875a09f912644680aa44740b316681d902ac726005829a09f80ee0a287fa16696860cc88d206e80b202a82da26e965e24a825e44c8b3630794250b6c0160a6827e1fe88d20cc859a03b87260a281ba02c8de637692065bd813a09783fa2cd8c1e0dd94260d086f242e40ab0058bc22f78bf209780aa44c40b31669686005800e02c81de1ce8f8240a913224b842e02998510a2c00e61993a2423912642e911e14587260f8427f005829a003875a206827e4558242005800e1d68e3a5a1916224a90c2239859a0cc9866311943642595ce0d985162ad80c24598bce26e427f00588e6206829a5a1871e09f828a45b90ce465919e063892a2fc91e63798de23608c6263887350a2c00e1c780ee00588e620687620a2870643189de0d6818e31f428b09f871e03b8016239829a166833228581bb434835a06383e231e851633090a606e81624aa427f003871e03b80160a6859a0cc9866311848650d95ce0d083662a18ab60fb86f609f916e43390a2063851663a427f003871e03b8016239881a1d8827e1c1917e5a389dd09fc71e03b8016206829a04c825e25b8d9a1c68c760638f7a0ab8fb1097d0de09f90b1070c0ea025859a6428332005800e1d687122cf809e070822e3d38f5e07a8f46097808e509825209d8dd654a95c20dc8f2a22a86d262241eb285822d070c0960278b3e03a859a5a18016003875a1d8829a07a81c238e8c82456911a45888d235a881e0c598aa24a8bf21c0828a42541c3005829a0278b3e166968600387621fe81c236d916e44991964678d72234831662a892a2fc8702428828b2bf816e39641c3005829a027825e45c88d2070425f1c9826603b80161fe8a8e097921d099c09e2cf859a6428016003875a25a897225b882a09984520468ac248691363f5942606986e20924267027859a0cc800e1d695c20dd808e0d791362b09219097c59a0cc83fa10695c20dd808e0d7905d070c72600587fa0278b3e166833244a81c202394263f295c22f083fa48441eb00580ea0a68096027800e1d688e607a824245541eb03a80162068096027859a5a1833203b81ea45b9196467892a2fc89ba379920604e80fa0fe946e41c41eb025809e0bb8a161c780ea005881a025809e0708a060ec41c3003875a03b809e2cf859a00586861e6835e2b090762aa81c2487896a25b921a46b41c300390760cc83fa10195c2410800229f832103ac096166990a0cc80163c28eda23480ea0708efe02381db53895c1070c00e1d6990a0058f0a23480ea3c48f061fb82c2003875a6428ef606380163c288d25a18f1e3c1859a0cc8a666198c4612194362b68ef20d98ab60fb851605b8f221bd896e2f3825251540eb005800e1d6990a3c296863c7892a3c48f061c9859a0cc8b3e0278f1603a87f63bf808e50983723078eee3c881af041820103ad90a0e8809f16681d9025c09602780ea09781ae005800e1d6829a070915645b900643391961fe80ee234818e14a843a32741c3005829a07082d63ff8ff23f9872603b82be0a241c3003875a0cb80160a6872603b82660af81c207a82c700580ee1c9829a0f88a1a43442bf00385861ce426742e852a010425f09780eb02780960488016003875a2999866311826603a822e3d383c63cf8f3a3d187261fe834e144890620f96ce5138ad622d88ba11e84622a18ac65098f323cd811a1b597965118cf60388f2903ac00e61980161d680ea455916e40190ce428912603b88d2063852a0d2816e241883e0cd87165b340eb005829a0039866299875a0af8e3a3fe90c24469096234834e063890620f97ce5b3944e33087161188c7a03a90650afc016) (ReplayFast.packedGroup 6 0xc590a5033c00610c80161fe82a2003871261995620338f3a3d985ee49940cf00580060a880ee1fe843204e8c9a31880be5f38bfa42b409300580060a880ee1fe843204e8c9a3188f6202f97ce2fe90aa05091b1013c00e00780ee00587fa1c980060a880460138a263ff83c64028a1e40398663f8853a05b826a07283fa1048cb63f796f64f79015007c01e003871201380923b998863fc4093286801d013caca06f401f003801e3c598a606f9129007c00e1d6804e3fe8f060aa801d013c00e2998006005871201380920a7811e03388d20d38a22054986606287ea06698a64dd8ef200280025f395621e98cca3c789224838bfa479419b06287ea0039866005811e2348006153829e29987123bf908e61897ce2488cc23328d02483819a479418b0039866005811e2348006153829e29987120628efe423986221397ce2488cc23328d024839612066cbc22fe8aea44c83fa54c9561062c00e619801623480060a78a661c48906629883e5278ef200280025f395621e98cca3c789224839661054cf1a0aa912d033c0ce3fc411f3c282aa44740933b6806f0aa8f45013c00e2998006005871228780462898ffe0f18ee6403829e618884e61989223f8853a05b98d65ea8bc22fe888a2ba901211f95622568fda0c28f6e17c9371011c01623988ca3d44007005899e003875a1c4800601190f643e91021c9804e442890e01b8efa1fe80ee0248fee0cc808616899324b182160df83fa3df908a0d0892e0a3813a3248c9632996f631c933638c91120618b365bb92d654d93c644183022bf8b0e2f08a8e2b3899a4438a4e17f90262e284422da83662b093b1024c00601191020248a1a4414093003800601191025368a2643b406f001800e011910262990ee01b8fee074889101bc00e001804662983fe43b404f0018046440806e0038006011910253693f1011c016003875a1c480460cc8086049838216592c60138e3a455915a4578f8a2338bfe24b80923c1881e0a38a16446890a246802240c83fa02993c1024c00e1d68046049804e45791560aa8189013c0460e08126024810201391264658a2a08a404f01180920408382049804e07c91a5040c596021833224294e2008404f284800e1c9810203b80161fe80921c4804602185960e0917243488ce0d6804e28795da44a410301180fb16580860cc83860e081261208101024c00e1c4804602183324b1838204980160dc809204087fa047916e465822a3e590722338bfe24b828e26e91ee03e411f003875a01181260e0871202183324b18372024810203b80161fe811a165872604791a63e78a8e054828e487897225b8fce52191b5047ca1204741530cc93e9047c00e1c9804604983821c480860cc92c60dc809204080ee00587fa1658f9a41d828e2aa8a1e44a890a53b82ba0088fca0fe897248741033c4819a3c6409302183320dc81a200387124b185961d682e64a4811e08d404706a800e1d6810201191560a18245011c09201180161fe80ee05481ba401900a3f987262a3835a076900e1678d0e3ea897206496f9076c1b240141bb054801601187fa04081ba0959126433843a2428a2e08a859e34380963f181da46841bb054804603b80161fe80920d38a2228681b9076c96e12441c3243890a44b41bb1c9801646990d2243859e34380963f291ae25c81922a896f9013c01609482d20ae8f9a0138fc9054c04603b80161fe8102024856e06881523ff90064028ff21c98a8e24293da5a5817609482ba3db8faa24b8972038921e37683fa10b89b22fc8629054c1a215b804603b80161fe8102054916e095912610e890a4f6969605d82520ae8f9604e8fc624b8ca625c920e26c95de2f093ce08a415301180ee00587fa0248a2228691721c981a215b8016469890e2cf8d0e48e8b6202592f23f282522f091ae46a89725bd811324a98b1040c092082809205640972cd8c1e2d8409301181aa005800e2b294da02482560918ff21fe80ee02590ba040810a1678d0e3ee897206496e5040caca2888255013c92e25c819201389a9025c00e5368ff22b282565f18a220424093003875a024890e167944a5f18dd23438b360258046005881a1c780ee0408ffe401901240588ca09b41035f4871e00588ca28990ce4678fc6468834a24a8192269804f483804d024c0922898a1e40340df24a8fa1011c00e1d680460378f066299119037c046003871203781fa3c440df01180de04091722868ffd040c72601180de0058112243859e34381023c58efe3b88a8e1fd808a54a8972038925e4bc923a3768f1e094963d040c59e343800e1c980460378016629807a4a38ff244a8fba4a587ea0d38a8e25c810206196f9044c0460378152011800e1c49886158912d037c00e4c694da3bf4047003875a01180970b29155011c04602590063c48a5a05640970118b460258b3206f4097011871e00587ee23281be1678d0e2438016003944a5758dd22cd8ee23c78f22040826d011c046)))) (q (q (q (ReplayFast.packedGroup 6 0x3875a007803a3c181d20aa814d00ec01e0038712002833202192c60da80061a98016267875a1d8803a04780aa3bf8ede24294d6227998224b8f1637094f639287921e28c0a22a89f6058817a2bf8ef22848f1a16899324f192d62c3837e0fe8c560c08f1e041850e3bd835e1a88ac2046810f2ef84fa098824d041c5ea1b2934e3578d562938cda34b821a13180b602fc7660c440ab00387261c4833202192c600581d20aa912a3e08c0a2a387f624b829228481c244b85a262e8fba25c80e262c403b007800a00e8f0a07482ed00ec0161fb800e0078712002833202192c62328a1e00e8f1a3b7892e0b080430219932003872600596ee61a845a3c88f1e06b8eed00ec01623287ee00387261c4800a0cc80864b1800607489fa28591a600e890e1688dda62e80e23f2403b0058f9a02b80e5007c00a003875a0078f060aa911a287915e02a8241007c00a0cc8006005800e1c4801e04780be00e8eda3c68efe0a788d2241808e22793a237087ea1e4878a3c5922227d81623028ef22c3853a3c781ca24a8b0100ec00a0018016003871249482aa0588f4644b88d202a912a30287f6281803a142853a4fd908e0fe950605f8a463e0810e559403b002801623480060a7872607287c632d8cca00e920e5bd8042584913615e892a44c8b0e2ce40bf007800a0cc800e1c480be49482aa284912a29982e102fc00e3bf8a1201cd3a23c5401f0028a1e0078f0a45d80aa0bb401f287872600189fa2818a1602f80723b68f1614e801d01cc50a01180161fb800a001800e1c4807202b97e24fd8de637791a63d783fa1158d1e360933614e90761cd90a604183c221f888a54186aa2918b9263940bf2858a1e011800a0018016003812a3b68f1a3c5986a0078f1e05b8bfa02f412b011800a0018016003925205880ae02f8f6202a8f5d02fc29e5ea887e63540af0cc801600387122f08bfa63989f64f991a62c391a901cc50a5f8800e49480161c491a63d7853a429950605f98e63e68bfa039400b0018016003875a1c4800a4558d9e45b900638280ae3c482a21fe80ee10c813a4818d5a01c822e02f82564498c0a0228a2e08a88461e4821642885365e286ca46785e62c3987a40f40bf002800e1d68016001915645b90063678e0a02b8f1201c822e0a884321fe80ee04e8ca64838c9a470871e232873628d887e08a9422479896e2f08bfa46897ca46740730a884321fe80ee04e8c9a15380be01c8c063028a3902bc00a003871207e800a40180ae08b8a3608a819a05640af003800a1c481fa002900604a800a003875a00580060a7916e401854e45587ee28d822a030871e23487122999862213986624890a2584816e5f38bc23308cba2ba8d82489847e1cd986e40f400b0018016003871200281aa02b82a204f82d63ff87261fe80ee06c900e24381ba3fc94d6022900a0858dc253d8e4a10f8c0a2a398ee3f888aa4878c92325920625c896e4cd8d5a3ea90162818c7206f850a1438b622d7819e3f981963038afe3db86a213e8cae404892e17a84ae3698b8a16b8b7106fc6ca1b185ea17586423db964e3fa41bb002800e1d680ae04f81b2403890e0b580ee00587fa1c98ffe00182a21cc88ca1cb81ba0548c925bd90162cd89fa281921e31c896a17841bb00382d603b80161fe87263ff87120fe843e10984124028fda3f78a660ce93fe558827106cc0ae002813e2878ff253581b104fc1aa04f8a26286824504fc006288843200582a200387120548c9a48191d23568a2604f8a1a042912a0228846085879242985365ef830a27d92c62c38f9a46a8bfa592413f0018a22003875a005872603b82a210c815228981c20d38c9231c81861fe96f62b294da042872e44d8b36230896a04f41531fe936902bc00a00380ae3b9815206dd00e6298ff206d819b243800e03180162678295054c00e02b8ee61c480cf621935902bc00a28880932898a1a013c04e0038f166299129013c1c2005899e003875a1c48a6653681523bf80c609e401f0038f1a6198ef1002c006005800e1d6876200782a20138c823d38ffa35a8a261c0911a288915e0cb800e241875a38e80162348712299986620f949e425800a000816e5f3989256687a5013c016001801e0a8872603b804e02483c63fc80ae4038906033819a14e83be3f8419b3ff801623483e20728fe605b83163f840cf00380ee00587fa1c980060a88cc232d92065bd98ee04e901640283fa20f954502bc04e0248ff20f1801e03b80161fe80061a9962202b81b1024c04e003801e03b80161fe80060a8871210c834e04e8c9a48191d23568a220338a1a0db830a024917245d9866558909a45e818b2fe85ee1b2409300380ee1c9800610c80161fe82a204e8c9a474834e03389fa487836e0c28a1a4818d5a1c480922348f623d789a261995621b28f3a17b8f65033c00e142854e14d83ba3d8409300580060a880ee1fe843204e8c9a4748c620d38a1a0db830a02480ce3d7825a0b197ce) (ReplayFast.packedGroup 6 0x285920e4478a122428dc245d88f654d8b0e26e893a45e403b003802200780ee00587fa1c9800a011808600182a2536911e287917664c96ee0fe814e45f4023003875a00780ee00587fa1c980461c4800a0cc80864b181aa00182a204886a6267803a056813a04c81c200885a264c82160df83fa0d081523248c96329920631c91ce4cd8e324838d5a06193024b58162004830208c816a2a395664878a4625a89f62bf8b0e25887a62188dc24f18c56037887205b819606c8fa23dd85ee06741b30cc800e1d6871206b90ae17a850e65c86c243681ee190835e046824d06bc5fa067cb8a1b08b6a1908bbd065c3d22b0416f00582a21b2816e3e885ee3dd416f00582a21b2964a17a90ad037c01603980de26e416b00582a200387623e690a604a892e2c285ea562964a2e480a61438a5e0658caa3834023011803a04c81c2001800a0cc815a04e800e1d6801e03b80161fe87261c480864b182a2048912e0428f9e22794f61d1843e2a398ee24b878a22a96064878c9605e8d5e25c91ce42a8fce17a99721b086ca07b8642142824e008837e0f3811904cc0060028332056813a005801e011800e1c480864b188ce05a889e1e489f62bf81322848f9905ac006002833200e815a04e801600787fa011800e1c480864b182a23e0912a03991ee63b415b00e800e00780ee00587fa1c980461c4800a0cc80864b180060a88a6653680d227d8f822bf813244b99325bb83fa44d814f05496f632441330a888ce0398de63789206391815237d96f100ec0460038712002833202192c6005800600782a2232803a03a8a1e2858f9a46980e664c8de60fe920605440eb0cc813900ec016232801e1fe80460038712002833202192c600182a22678a6627d803a03a85a264c8b0e0df83fa1168962613836602891de4f240eb0038016001800a0cc801e011808600e8a1e1c48a6627d88ca03b92c60a88f9e24b871a4bd896e41e91b61168ab60e18ada1628c122c6403b002800e1c4833229989f601180060058bfa2f9803a2c396ee46e403b00580062f98bfa3018bc2002800e29980461c4833202192c600782a23e791b246d892e05090aa05c85ea00e815232591ce08680a2029904611c98320eb8ada1868ab60e6403b00380163018be646d8bc22998039011c016001801e0a8800a0cc800e1d687121d8804638e8c823d38d6a23481324468702023889e4e8878a1fa879204e816227d8afe03a8e5a457892a1874133003875a01180163d3800600782a2002881a287915e090800e1d68e3a00588d261a986645890962fe892a14e80c25844047005800600782a2002833200387121fe804604c9772447889e4e8879245c89f610f98ee4818d5a284917650b8b0e426917a04fc53a5e24133011800e1d6801e03b80161fe872600182a200283321a9899e1c4813204e813e053815a142816a3d78f4610f8a8e63b808e370873a62a921e325837e5098f3a2bf8b0e25a89724cd8c561438f663ca8f3e24a85ee16f416b00280060cc813a005801e1fe82a20038712234853a148816a10f98ee3298e3248395665848a4624a89f650b8b0e42b416b44a89060ba415b002801e011813204f814e00587fa00182a20cc800e1c4815a3d78f4610f98ee023889e370890648187924888d5a27d8f3a5e28b0e3d9415b00280060cc813a00780ee00587fa1c982a24c283e205498ee43483fa44a857a65d414f001800a0cc813a00587fa0a8800e1c4912e3d891a6023889e23498ee1e28ca64c2920e14e80e642a817e3e7413f001813221b8006002833204c813a005801e1fe82a207380ea220874904ec6a60058c0a2fe812a2454133011801600787fa00182a20028332003871229993a227d8f462bf88d203480ea44b986a6199132423892a14e816e31b961103ac8d2155874a5bc88864b040d300393a20058c062fe98de44b4047003801e03b80161fe872600182a21d8804603487062778d7647096f6326917e05498ee0fe841245c906a29993fe2ca40d328580ea011801e03b80161fe872600182a200283323d78a1e469812a2fe892a08098da4bd91ae142853a14890762cd90d20ba869e0d780d104ac00e1c498e639a91a903ac046003801e03b80161fe87260028332001871229989f604a81322c3813a04f853a3d9892a08092f63da80ea3cd413f00387120cc8a6627d8b0e50b80ee00587fa1c990ae24a82024bd90b203a905104ec00a00387120cc8a6627d81322c3942e04a804600780ee00587fa1c980060a898da3ce8f6624a85ee08092f64998f6a3cd83fa4ff4133287812a002804600780ee00587fa1c980060a88f6228181323f398da142853a14890aa435814246c892a08092f646d816a41e412b002800e1c4833229989f600780ee00580060a88bfa2f9812a50b8b0e3d990ae46e853a09a83fa10493de41f412b00580062f98bfa3018bc20038a6600780ee0a88f6246c91b605090aa14e826a00ec3fa1048ada2ad9079007c00a)) (q (ReplayFast.packedGroup 6 0x6580ea4f18b7e24a8b0a0588302315806a14390d20d786a204680fd01ac5ea4d3964a3568d564818d2e4f884c60298a5e0ac8311013c01e00e80060038042017810a09580161fe801a0cc871201492c600d802a447912a3e0838224b828e5bb90ee44d80d225b98b5010c03a007801a001802e00a8052005804e1fb804245c91a63c588ca2438126168993244180ae62e84563f29076018c97219793bd010c016007803a01387ee0068332003871200180524b181d23c48f0a3b78f1a232892e010403b00683320038712001805200792c60058b4600e8732535889e0aa825645c8f9a1e4878a3c588ce24b828e27d817a2bf90a6018891644191e614f97b9018c00e00794d600682aa3c580160cc871200180524b18f9a0a3889e1fa94f61cc8256242803600a8596246810248f838641083720ae83fa02990763f281362aa80f6329403b00683320038712001805200792c600a801600e805e095911e44a8f822338a660e089f643b8afe30180e63798de24818e465bc850a4fb838640a83fa02993e100ec03a5378f1100ec01a00781d20759195007c01a001800e007805e0158f5e4e88f45007c01a003801e0aa8071007c01a001801e00880273b680663bf401f0018f5e0199129006c00e1d6801a00182d6018806a0a08245006c00e001803200b805200587120078026017805a3fc9006535900a01b8fee10f8c0a00e900e21182161e594f63f889fe00681763cb92fa4f684e63f68fe614282a6179940e1958fa9006c00e1c4801e0018026016805e3fc803a403874622a80520858fe253d8dc221187961e4801601b997e3fb94d6402890a3ff87fa048802a2678f6e24b817217a807e142850e07896962d898aa3f9801a0c08b0e31586a24e783620248cda4ac82125ac81ee3f6824e0f383d5024c0260488016267806e007800e1d68006016805e3fc890a1c4805200e900e53d8f6e01f850a5a583023fb82163f8850e3f98dc22d894d662a8b0e315939e4048afe078801a3ff892e1d188aa21187961e4900a302843e65f90062a387fa3578e2e39d81ae2b3819629383d63f6407f0038006009805a007805e3fc803a40380520858fe201b8fee17a8ffe05c801624b88461e494d64028c0a10f997e4018a8e1fe803600a87121b28d5a3578d563548d4e4818cda37a8d2e4cd80e25ac82120398fda21d833a13184be27d83122c38ce64048cce07d8b8901bc006009805a401801e0178ff2535900a2a3890a3ff80161fe8036014803a403859e343952a5a5868e4bc8faa094901225c80e2044403b0018026016801e0178ff253581d9009c01e00180263b98f1201a8efe53583a5009c01e003802600e81b6401403b001800e01a809207f4027007800e1c480260339005009c00601a8a2228b8255007c006007805a01583c5007c01e0038006055806e01898a63fc401f0018ee60188ed9002c3465e54007005800e1d68712001800a0da83320079156367916e382803a02192c63e5892e0a4807e1fe8026028919603a95de03988ca29040a3005800e1d687120cc80864b18f960a4916e24b91562b282562329422039896e30191a25bb8229009c00e1d6801e455807e03b80161fe800600e8712002833202192c63e582922798cf20da8de6378920634b815263b812e0fe842646580a240f8312009977a60c93ee058817a2bf85d214284c6428407f0018016007800e1d6803a1c4800a0cc80864b18f960a4916e24b8db632291561d88f1207492520aa984a46580ea058912642888ca17a80e6377920e4738d620868a2a02d822a10a890e16899321b098ba1158fc6197907100ec00e1d6801e45b915600280060058f5a0a788d200e919603a87f601f8f1263b8ca64c2920e14e9612428892a050919d01fc00e1d6801e455801600e91961fd800600280ea45b8f5a23483321c482aa4498a2a08a80ca01f845641c8a9e030961224a919e29d8e69030c00e1d6915600587f60a7916e1c48de60308e2614e8ace4288a46541407f002801e001800e1d6916e3d680160a7803a46580ea0aa9126455871e28a822a01f87f60cc93f60de850a15e8342433818e1f140cb003925203183320fe842a4fe903e060804729f80ca087814900ec00e1d6801e45b80163d68d9e3828db63229156002836a00187622b293a244980223c48a3e03b87ee234829e3018556030930a0398152633812d008c00e1c4833229982fd007c00a0cc80061a98016267800e1d687121d8801e04882a201180864b1802238e87563e28dca24b803a45680ea10f881e03785a264c837e0658a164468dc253d874662a94fa4f188aa2bf8b0e0c08c5645882322e6898226c8dde483933635881ad037c00e1d6803a4568a12457403b005800e1d68e3a1c4833202192c63e2892e06a8aca09188ca00e99325bb845a45990662f992f500ec00e1d68a1e4574023011800e1c4800a0cc80864b181aa005800600782a21fe80223628f8e371803a45c80ea63b8ca6) (ReplayFast.packedGroup 6 0x98f0600580060178056091881e2b2801a0cc87120148f4e4b18e3a26787621d58c824468f8a3728d6a242889e3928dc253d892e0a387021e4878a22a89f6058817a2bf909600a915e04985a264c8b624b58b0e43d837e0fe81962f0830231585ea08c8b9a029898243080325fa402b2ff9881009c01a0aa800e1d6801e001915644680663d381d2090401f00683320018052005899e003875a1c4801e2b2802606a92c60138122017802a45b8d8a4478f8e371890a2278e4a37094f60a387921e288aa27d817a426802e02690fa10f85ea284917623d85a264c8b624b58b0e0df81960c0917a315893a02991e64318033483850e61d402f006802a009916e0078126284917500ac006013805e006836a011802a00b8d9e3828a4100ac026001800e1d6804e0178046070803a048801a0cc871201492c60078aca0da802a005899e1d88f7e3e78f8216899320858dd62278dc253d837e62a942607981963dd88aa1e28afe2c383020588fa2315892a01c80a61438f7900bc026001800e1d6804e0178046070803a026812200683321c480524b1801600787f62b2802a267892e0a3806210f806e2278e4a37094f61e4878a22a89f60588afe00b85a264c8b624b58b0e0df81960c08c5602983660f293d60f3824e07b823e3358cde473920639e8d525ac81ae412402f005800e1d6800600a803600787f6013803a026892e01880920098052006833201b8712227878a05e879227d805e01181c239288aa53d8dc210f828e04892c62b2803200b899e2c690aa17a91b601d90d612a850e1b289fe3568d5e4cc97864818cda190864641e96b265c90ea41181ee18685cd01dc57653b83860df83020658075024c96e5bd809101dc6a213e8c5a12b406f007804e10f80160a38026001800e0178046070803a026812200683321c480524b187f62b2802a267886244b85a264c82160df908e17a80120d990ba110850e40a86ca48d96b1004c016267800e1c48b3e4be8b5e00489ea2c39699018c01624b8026001800e1d6804e0178046070803a026812200683321c480524b1801e1fd8aca26790ee4428dd637094f616899320858b5e2d888aa4b5837e0fe81964228b0e315830244385fe01895662939026110811a01f8365018c00e1d6801e2b281961c48006014801a013805e43b8dc2005828e02687f60cc802a38b8e1e4ac93365ac992e4098b6a1108bbe1a88365011c03a0268006003804e017801a0cc871201480264b1801600787f61d888ce0118db63e5912635c892e0a3889e1c087921e289f6058969d00ec006003804e017801a0cc871201480264b1801600787f600d802a049803a08a8f9e44b8a8e0a3891a040904653b96b20ae8c920388fcd00ec006003804e017801a0cc871201480264b1801600787f600a80463e591260a396322468de600e903d013c04e007916e285811d013c04e026802606a801600787f6006836a001802e00a805201b80a236d8f1208a9102321890e168993201d98ba11588ca3f1806241c40a301b804e026801a0cc800e1c4800601480264b1801e2b2836a005899e1d687620288ede3c68efa24b829224385a264c82160df83fa0658ef205c8a163bf952a53e8dd6370830222a8b5e4f18afe2c38c563c781061438ef6029c35e046807d028c01e00680260288a1602a40a30aa887a007409b009801e2b280163028bde2fc8916444910e243968101bc01a001802606a801e0da804636d8c8628a8075013c02603e8019009c01600787f62b2801a0cc836a003875a001803600a805226787121d88026048805e0158f5208b8f462a3889e37094f61e4878a27d81622bf804e3d88dd65418b0e22a8f3a0608f66081892a2fc806e3d08072142850e50983860df8f3e31581960d7811a01f8f2a25c80e2024cdda5fa407f1a8810d01cc5ee0a8843e2fc934e1b28a4e3568d564818d2e63d84c602f80b901bc01e005800e0018026015801a0178f461c48332227879227d804e3d88b0e3d98bf2014878a541818208b8a8e1fd803600a95c202c80da0fe82663cc8d862939895013c00600980560078a1208b403b48196b1009c01600787f60068332003800600d802e00a80521c4803a009889e0aa87921e28f123b689f605888d20138f1a24195062c3925e3bc8f1e24a82023c8806a3be829e14e94c501ac59a025404f001803a00982aa3c48047284801d00ed772019811d009c01a003802649481620078aca001802e005803a0118f4644990ee2348a8e0a780ea284912e0138f8205f8042423902a14e85e610a91f5013c00e49480161fd83321c48206039818237995064fe8e262919391011c01e001806607a4043003925203183320114027009800500ec01e006990a00e843628a801d00ec0063d8806644b401f00683320da800e1d6800600a8052005899e1c4876200792c600e8042048805e04285a264c83fa01381262118dd6085809a54a94d665f9106370812a1e288aa42992d645c8f9a))) (q (q (ReplayFast.packedGroup 6 0x26787120fe842e5708ea20008a7e0369699008c016006829a003875a001886a0078ece0028dae3b080ee1fe8af22788afa10e9672324920634c8d5a28c8eba008802a43e854e1b280263b283163aa85e65e28ea22a08ed100ac0060028dae28c8eba21a801e3b3802a0af85423aa402b003875a0018ec200680ee00587fa0028dae10e96723248e7e34c886a0078ece2bd8af22788afa28c8eba24180220098eca15c80963b5896e2a58ba1009c18e0b34023001886a0078ece241800a36b89e20058bc22f78bf25f797522d4401f00380060028dae0068aee2788afa21a80161c48bfe0078e9200897ee0cc80864b18e960a380263ae890a227802a1e290fa058817a10f947e3aa85ea5d8402b0068016003875a001886a278801e3a4871200897ee02183324b18e960a3800a36b8ec203b87fa242891a04087463a894ae0dc87165ac82ba3a98c923a68a9e0384027001800a0ad4023001800a28b8dad007c00e1d680060028dae0058ec200687fa2bc8aee21a80560a6802243e855663b92720074023003875a0018aee2bc801a0058ec21fe800a36b8bfe0a688ea00897ee01589e221a80261528eaa0778ea210b81523298e3248389b61f081422b38a4e3b44027003875a0018aee2bc801a0058ec21fe800a36b8bfe0a688ea00897ee01580ee278886a2d38e4e39492064d78dea518812e07289ba10b820e3a880da3a5402310e855a658400b003875a0018ec200680ee00587fa278886a00294da3ae805e1c780223b3802a43e82a200997ee02196ee64c8ed60fe845a25b8ea62ab921d009c00e1d6800621a80223b3801600289e200a90fa5f6801a0a898663aa94da3ae805e3b0843214d815232592064898d5a00986ca17b975100ac00e1d6800621a80223b398663aa8ec200294da3ae871e006805e03b8af22788afa0e0859e5f197ee3438eca3ab8e9a0d281925df4023006800e1d6800600294da3ae805e2998ec22bc8aee278886a005899e1c4847600890fa3018a365fb833202192c627d8e9600a8b4e142853e0e18eaa1168b163a98ed224e92f500ac2a21fe8e4e394920637a815259789ba0fe84123b5893a3a98ab65288ed1008c00e001800a5368eba0e08115002c00e29980161d680063b0801a1fe886a1c48e920a6800a43e802a5fb83324e889f63ae88e600898665d48eaa17b8bfa14e802e37b86c900bc00e1d6800621a800a43e8016299871200a97ee0cc89f64e880225d48bfa6198eaa17b986a3a48eba239801a0a68ec21fe89e20fe84261048ea23a980d60e598320eb93fe185838a3b58eb2597864e3778d4616d4023003875a0018eba1cb80160068e920a680563b087fa21a899e3b3891e3018556008402b003875a001886a00290fa005801a3a4829a0158ec22bc8aee10c854e0548c9632692064898e46356801e3b398663aa80260629751009c00e00198663aa8a662bb8afa1c4977a27d8ea20c2966d007cc0665b400b003875a00680063a480563b080ee2bc8afa00283324e88eba1c7801e619859a0278eaa50d8eca0d0818e145977d007c016003875a0018e9200293a23ae88e61cb8332006829a0158ec21fe89e221a899e3b3891e0078022142854a14c94363aa8eca077835e3a88ea610181524848ca63a6920e069965e5a9815e3b540232398af22bb89e221a8b4e394935e37a81c659796a6061818e3b5896a2308b423b2401f005800e1d680064e88eba2398ec21c7801a0a6805603b87fa04889e221a8bc22fa8bd65738ed23b58a862ad823a050811a3a98ea23aa840615281524878c9a25a89723188e9a07181ca1a58186059824a0ab8e95002c016006800e1d680063a4829a0158a663b080ee0488af22be886a5fb800a3b3986600f8eaa3b28542063834a13b8d3e4818c7a054871e0fe80823ae400b005801a0a6800e299875a0018ec22bc8aee1c488ea1568a363ae883e4dd80021e989220029286479400b003875a0018ec200680161fe8a363ae883e15688ea0a6805629989e221a8bc22fa8ed22ba81420fe846211e8eaa5188ea63a88d06002401b003800621a87123a2801a36b801e01e80225fb833204792c628a8ece24385a264c84560df836652b8146004402300380063a2801a36b98a628c8eb9007c00e1d680063b080160068dae1fd8e8a278886a3a4801e3b398a63ae8066239802243e8c0a0a78a325fb925205880263a5817e0108eaa3a8853a179842a4de402700380063a48af62bb89e221a80161c4820606095060508a463b4893a03c8b81008c00e0018e8a21a801e3b398a63ae801a0128dad007c0060068dae21a8a2a047401b0018e8a21a811e00781d20668019007c00e1d6800621a801e43e80163b087ee299871261889222bd8aee3a4802201988e60a797ee1538a363b3942e3aa802617b8bfa5309611009c00e001871250b8eaa2bb89e22be886a5d48ed227d895a0c28e9605984c1007c00e001886a4c695d6008801b0458ecd001c00e1d6801e) (ReplayFast.packedGroup 4 0x31588aa01f402b30282a210f86ca3568d564818d2e63d948e12f4027001886a00890fa0078ece0008e922438026142851e14d8eca37c8ea9009c00e1d6800621a802243e800a36b801a0058ec21fe82a201698ee4818d5a302843e0008e920078ece27887121b28a323ae808a0858eaa17a85e63a58ea20ce92c5008c00e1d6800621a801e3b380023a4890e0028dae0068ec22bd8af22788016049859e5fb8d0e025805a10e8e9a3b5897209d8bde2a581524ce8ba1000c00e1d680060028dae0058ec200687fa2bd8aee278886a015829a00090fa30298ee32593360088a4629d8a7e3b48ea217d8b85008c00e1d6801a01580060028dae0058ec21fe829a21a800243e98ee4818d5a10f801e3b380225fb83321c489f650b975204f8ea9000c00e1d6800600897ee005801a0a6805621a801e3b3800a36b8ec21fe8122278899e5a18ed22fc80263ae8862239800205492123298e9a483965e26d89ba5f78ed625a893a307806a1a58e962298bb25ab8b79009c00e1d6800600897ee0cc8016006829a015886a0078ece0028dae3b080ee1fe89e21c4808e2418dd6570806a1c583fa3b5896e2a5921d000c00e001886a0078ece5a183320028dae0068016)) (ReplayFast.packedGroup 2 0xe1d68712005899e001886a2be89e22bb8ec2006812203b800a36b801e3b380023a4890e00890fa00997ee0cc808616892c664c82160df8e963aa819617a802a1438eca0688b3e52694ae004835e54d8302218811a2c38dd6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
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
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z517:=zu 10 0 [11,14,2] (by decide)
  have Z520:=zu 10 0 [11,2,26] (by decide)
  have Z529:=zu 10 0 [14,2,26] (by decide)
  have Z535:=zl 10 0 [11,8,14,26,42] (by decide)
  have Z544:=zu 10 1 [11,14,26] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z557:=zu 10 1 [14,26,42] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  intro h3 h5 h9 h45 h52 h53 h69 h73 h81 h107 h109 h115 h117 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u2 := (R u3 (R u1 (zu 0 0 [1,2] (by decide)) 1) 3)
  have u17 := (R u3 (R u1 (zu 0 0 [2,16] (by decide)) 1) 3)
  have u67 := (R u3 (m.sepC 2 (by decide)) 3)
  have u37 := (m.pinC 36 0 (by decide))
  have u101 := (m.pinC 36 1 (by decide))
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u106 := (R u107 (R u105 (zu 40 1 [41,42] (by decide)) 105) 107)
  have u43 := (R u107 (m.sepC 42 (by decide)) 107)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u116 := (R u52 (m.sepC 51 (by decide)) 52)
  have u33 := (m.missC 0 (by decide))
  have u97 := (m.missC 1 (by decide))
  have u66 := (R (R (R (R (R (R u65 (zl 0 1 [1,2,4,8,16,32] (by decide)) 65) u67 67) u69 69) u73 73) u81 81) u97 97)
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
  have good : Claims4 f s28512 := ⟨⟨⟨⟨⟨⟨(R u66 bk65.1.1.2.2.2 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.1.2.2.2 66),(R u66 bk65.1.1.2.2.2 66)⟩,(zu 23 0 [22,21,31] (by decide)),(zu 39 0 [37,35,47] (by decide)),(zu 63 0 [59,55,31] (by decide))⟩,⟨⟨(R u3 Z318 3),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u3 Z318 3),(R u3 Z318 3)⟩,(zl 26 1 [27,30,18,10,58] (by decide)),(R u107 (zu 43 1 [42,47,11] (by decide)) 107),(zb 19 3 (by decide))⟩,⟨(R (R (R (zl 12 1 [14,8,4,28,44] (by decide)) u69 69) u73 73) u109 109),(zu 29 1 [28,31,25] (by decide)),(R u52 bk49.2.2.2.1 52),(zb 48 4 (by decide))⟩,⟨(zl 15 1 [14,13,7,31,47] (by decide)),(R (R (R (zl 33 0 [32,35,37,49,1] (by decide)) u2 2) u33 33) u50 50),(zu 57 0 [59,61,41] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.1 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.1.2.1 3),(R u3 bk1.2.1.2.1 3)⟩,(zu 23 1 [22,21,19] (by decide)),(zu 39 1 [37,35,7] (by decide)),(zu 63 1 [59,55,47] (by decide))⟩,⟨⟨Z396,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z396,Z396⟩,(zu 27 0 [25,19,11] (by decide)),(zu 45 0 [41,37,13] (by decide)),(zb 26 4 (by decide))⟩,⟨(zl 14 1 [15,12,10,30,46] (by decide)),(m.sepC 30 (by decide)),(R u52 (R (zl 51 0 [50,49,59,35,19] (by decide)) u50 50) 52),(zb 59 1 (by decide))⟩,⟨(m.sepC 18 (by decide)),(R (zl 35 1 [34,33,39,51,3] (by decide)) u116 116),(R u107 (zu 58 1 [62,42,26] (by decide)) 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z180 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z180 66),(R u66 Z180 66)⟩,(zu 23 1 [19,31,7] (by decide)),bk41.1.2.2.1.1,(zb 2 5 (by decide))⟩,⟨⟨(R (R Z508 u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,(zu 27 1 [25,31,19] (by decide)),(R (R (zl 46 0 [44,42,38,62,14] (by decide)) u43 43) u45 45),(zb 35 3 (by decide))⟩,⟨(zu 15 0 [13,11,31] (by decide)),(zu 30 1 [31,26,22] (by decide)),(zu 53 1 [61,37,21] (by decide)),(m.conC 6 (by decide))⟩,⟨(R (zl 19 1 [18,23,27,3,51] (by decide)) u116 116),bk37.2.1.1.1,(zl 61 0 [60,63,57,53,45] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z285 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z285 66),(R u66 Z285 66)⟩,(zl 25 0 [24,27,17,9,57] (by decide)),(R u107 (zl 42 1 [43,46,34,58,10] (by decide)) 107),(zb 11 3 (by decide))⟩,⟨(zl 11 0 [10,9,3,27,43] (by decide)),(zu 28 1 [29,24,60] (by decide)),(zu 47 1 [46,63,15] (by decide)),(zb 41 3 (by decide))⟩,⟨(zu 15 1 [14,7,31] (by decide)),(zl 31 0 [30,29,23,15,63] (by decide)),(R (R (zl 54 1 [55,52,50,38,22] (by decide)) u115 115) u117 117),(R (R (m.outerC [38,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 22 0 [23,18,30,6,54] (by decide)),bk37.2.1.2.2.2,(m.sepC 63 (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.1.2.2.2.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.2.2.2.1 66),(R u66 bk65.1.2.2.2.1 66)⟩,(zu 23 0 [22,31,7] (by decide)),(zu 39 0 [37,47,7] (by decide)),(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨Z336,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z336,Z336⟩,(zu 27 0 [26,25,19] (by decide)),(zu 43 1 [47,35,59] (by decide)),(zb 21 2 (by decide))⟩,⟨(zl 13 0 [12,15,9,29,45] (by decide)),(zu 29 1 [28,25,61] (by decide)),(R u52 (zu 51 0 [50,55,59] (by decide)) 52),(zb 53 5 (by decide))⟩,⟨(R (R (R (zl 17 0 [16,19,21,1,49] (by decide)) u2 2) u17 17) u50 50),(R u114 (R u66 (zu 33 1 [37,49,1] (by decide)) 66) 114),(R u114 (zu 57 1 [59,49,25] (by decide)) 114),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,25] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z141,Z141⟩,(zu 23 1 [22,19,31] (by decide)),(zu 39 1 [35,47,55] (by decide)),(zl 63 1 [62,61,59,55,31] (by decide))⟩,⟨⟨Z402,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z402,Z402⟩,(zu 27 0 [31,19,59] (by decide)),(zu 45 1 [47,37,13] (by decide)),(zb 31 1 (by decide))⟩,⟨(m.sepC 15 (by decide)),(zu 30 0 [31,26,22] (by decide)),(zu 53 0 [55,37,21] (by decide)),(zb 59 4 (by decide))⟩,⟨(R u3 (zu 18 0 [22,26,2] (by decide)) 3),bk37.1.1.1.1,(R (zl 59 1 [58,57,63,51,43] (by decide)) u116 116),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z184,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z184,Z184⟩,(zl 23 1 [22,21,19,31,7] (by decide)),bk41.1.2.2.2.1,(zb 7 0 (by decide))⟩,⟨⟨(R u3 Z529 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z529 3),(R u3 Z529 3)⟩,(zu 27 1 [25,11,59] (by decide)),(zu 46 1 [47,62,14] (by decide)),(zb 37 1 (by decide))⟩,⟨(zu 15 0 [13,31,47] (by decide)),(zu 30 1 [31,22,62] (by decide)),(zu 54 0 [55,50,22] (by decide)),(R (R (m.outerC [11,41,50] (by decide)) u106 106) u115 115)⟩,⟨(R (R (R (zl 20 0 [21,16,28,4,52] (by decide)) u5 5) u17 17) u53 53),bk101.1.2.1.2,(zl 61 0 [63,57,53,45,29] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z291 66),(R u66 Z291 66)⟩,(zu 25 1 [27,9,57] (by decide)),(zu 43 0 [41,47,11] (by decide)),(zb 13 1 (by decide))⟩,⟨(zu 11 1 [9,15,27] (by decide)),(m.sepC 29 (by decide)),(zl 47 1 [46,45,43,63,15] (by decide)),(zb 46 4 (by decide))⟩,⟨(zu 15 1 [13,11,31] (by decide)),(zu 31 1 [30,23,63] (by decide)),(zu 55 1 [63,39,23] (by decide)),(R (R (m.outerC [41,50,61] (by decide)) u106 106) u115 115)⟩,⟨(zu 22 1 [23,18,54] (by decide)),bk101.2.2.2.1,(zu 63 0 [62,61,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.1.1.1.2 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.1.1.2 66),(R u66 bk65.1.1.1.2 66)⟩,(zu 23 0 [21,19,7] (by decide)),(zu 39 1 [38,35,47] (by decide)),(zu 63 1 [62,55,47] (by decide))⟩,⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z353,Z353⟩,(zu 27 0 [26,31,11] (by decide)),(m.sepC 45 (by decide)),(zb 22 4 (by decide))⟩,⟨(zu 13 1 [15,9,45] (by decide)),(zu 29 1 [31,25,13] (by decide)),(R u52 (zu 51 0 [50,59,19] (by decide)) 52),(zb 55 2 (by decide))⟩,⟨(R u66 (zu 17 1 [19,21,1] (by decide)) 66),(R u3 (zu 34 0 [35,50,2] (by decide)) 3),(zu 58 0 [59,62,50] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z149 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z149 3),(R u3 Z149 3)⟩,(zu 23 1 [22,31,55] (by decide)),(zl 39 1 [38,35,47,55,7] (by decide)),(m.conC 8 (by decide))⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,(zu 27 1 [26,25,11] (by decide)),(R (R (zl 45 1 [44,47,41,61,13] (by decide)) u106 106) u109 109),(zb 31 5 (by decide))⟩,⟨(zu 15 0 [14,13,47] (by decide)),(zu 30 0 [31,22,62] (by decide)),(R u114 (zu 53 1 [55,49,61] (by decide)) 114),(m.conC 1 (by decide))⟩,⟨(R (R (R (zl 18 1 [19,16,22,2,50] (by decide)) u67 67) u81 81) u115 115),(m.sepC 37 (by decide)),(R (zl 59 1 [58,63,51,43,27] (by decide)) u116 116),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z247,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z247,Z247⟩,(R (R (zl 24 0 [26,28,16,8,56] (by decide)) u9 9) u17 17),(R u107 bk105.2.2.2.2.2 107),(zb 7 4 (by decide))⟩,⟨⟨(R u107 Z548 107),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u107 Z548 107),(R u107 Z548 107)⟩,(zu 27 1 [19,11,59] (by decide)),(zu 47 0 [46,43,63] (by decide)),(zb 38 2 (by decide))⟩,⟨(zu 15 0 [7,31,47] (by decide)),(zu 30 1 [26,14,62] (by decide)),(zu 54 0 [50,62,38] (by decide)),(R (R (m.outerC [21,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 21 0 [20,23,17,29,53] (by decide)),bk101.1.2.2.2.2,(zl 62 0 [63,60,58,54,46] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z300,Z300⟩,(m.sepC 26 (by decide)),(zu 43 0 [47,35,59] (by decide)),(zb 14 0 (by decide))⟩,⟨(zl 11 1 [10,9,3,27,43] (by decide)),(zu 29 0 [28,25,61] (by decide)),bk49.1.1.2.1,(zb 47 2 (by decide))⟩,⟨(zu 15 1 [13,31,47] (by decide)),(zu 31 1 [23,15,63] (by decide)),(zl 55 1 [54,53,63,39,23] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,14] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 22 1 [20,18,54] (by decide)),bk101.2.2.1.2.1,(zu 63 0 [62,55,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,25] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.1.2 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.2.1.2 3),(R u3 bk1.2.2.2.1.2 3)⟩,(zu 23 0 [19,31,7] (by decide)),(zu 39 1 [38,47,7] (by decide)),(zu 63 1 [61,59,31] (by decide))⟩,⟨⟨Z376,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z376,Z376⟩,(zu 27 0 [26,11,59] (by decide)),(zu 45 0 [47,37,61] (by decide)),(zb 26 0 (by decide))⟩,⟨(m.sepC 14 (by decide)),(zu 29 1 [25,21,13] (by decide)),(R u52 (zu 51 0 [55,35,19] (by decide)) 52),(zb 55 5 (by decide))⟩,⟨(R u114 (R u66 (zu 17 1 [19,1,49] (by decide)) 66) 114),(m.sepC 35 (by decide)),(R (zl 58 0 [59,56,62,50,42] (by decide)) u43 43),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,21] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z159,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z159,Z159⟩,(zu 23 1 [21,19,55] (by decide)),bk41.1.1.2.2.2,(zb 2 0 (by decide))⟩,⟨⟨Z478,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z478,Z478⟩,(zu 27 1 [26,31,59] (by decide)),(zu 46 0 [47,38,14] (by decide)),(zb 33 4 (by decide))⟩,⟨(zu 15 0 [14,7,31] (by decide)),(zu 30 0 [22,14,62] (by decide)),(zu 53 1 [55,37,21] (by decide)),(zb 61 3 (by decide))⟩,⟨(zl 19 1 [18,17,23,27,3] (by decide)),bk37.1.1.1.2,(R (R (zl 60 0 [62,56,52,44,28] (by decide)) u45 45) u53 53),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,21] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z267,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z267,Z267⟩,(R (R (R (zl 24 1 [26,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(R u107 bk105.2.1.2.2.1 107),(zb 10 5 (by decide))⟩,⟨⟨Z577,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [59,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z577,Z577⟩,(zu 28 0 [24,12,60] (by decide)),(zl 47 0 [46,45,39,63,15] (by decide)),(zb 40 2 (by decide))⟩,⟨(zu 15 1 [14,13,47] (by decide)),(zu 31 0 [27,23,63] (by decide)),(zu 54 1 [55,62,38] (by decide)),(R (R (m.outerC [28,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 21 1 [20,17,29,5,53] (by decide)),bk37.2.2.2.2.1,(zl 62 1 [63,60,58,46,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z308,Z308⟩,(zl 26 0 [27,30,18,10,58] (by decide)),(R (zl 43 0 [42,41,47,35,59] (by decide)) u43 43),(zb 17 5 (by decide))⟩,⟨(zu 12 0 [13,14,28] (by decide)),(zu 29 0 [31,21,13] (by decide)),(R u114 bk113.1.2.2.2.2 114),(zb 47 5 (by decide))⟩,⟨(zu 15 1 [7,31,47] (by decide)),(zl 31 1 [30,29,23,15,63] (by decide)),(R u49 bk41.2.2.2.2.1 49),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,25] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 22 1 [18,6,54] (by decide)),(zu 39 0 [38,35,7] (by decide)),(zu 63 0 [61,55,47] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 bk65.1.2.1.1 66),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u66 bk65.1.2.1.1 66),(R u66 bk65.1.2.1.1 66)⟩,(zu 23 0 [22,21,7] (by decide)),(zu 39 0 [37,35,55] (by decide)),(zu 63 0 [59,47,31] (by decide))⟩,⟨⟨(R u3 Z319 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z319 3),(R u3 Z319 3)⟩,(zl 26 1 [24,30,18,10,58] (by decide)),(R u107 (zu 43 1 [42,35,59] (by decide)) 107),(zb 19 4 (by decide))⟩,⟨(m.sepC 13 (by decide)),(zu 29 1 [28,31,21] (by decide)),(R u52 bk49.2.2.1.2.2 52),(zb 48 5 (by decide))⟩,⟨(zl 15 1 [14,11,7,31,47] (by decide)),(R (R (R (zl 33 0 [32,37,41,49,1] (by decide)) u2 2) u33 33) u50 50),(zu 57 0 [59,41,25] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.2.1 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.1.2.2.1 3),(R u3 bk1.2.1.2.2.1 3)⟩,(zu 23 1 [22,21,31] (by decide)),(zu 39 1 [37,47,55] (by decide)),(zu 63 1 [59,55,31] (by decide))⟩,⟨⟨Z399,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z399,Z399⟩,(zu 27 0 [25,19,59] (by decide)),(zu 45 0 [41,61,13] (by decide)),(zb 28 1 (by decide))⟩,⟨(zl 14 1 [15,12,6,30,46] (by decide)),(zu 30 0 [31,28,26] (by decide)),(m.sepC 53 (by decide)),(zb 59 2 (by decide))⟩,⟨(R u3 (zu 18 0 [19,22,2] (by decide)) 3),(R (zl 35 1 [34,33,43,51,3] (by decide)) u116 116),(m.sepC 59 (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z181 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z181 66),(R u66 Z181 66)⟩,(zu 23 1 [19,31,55] (by decide)),bk41.1.2.2.1.2,(zb 3 4 (by decide))⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z512,Z512⟩,(zu 27 1 [25,31,59] (by decide)),(R u107 (zu 46 1 [47,42,38] (by decide)) 107),(zb 36 0 (by decide))⟩,⟨(zu 15 0 [13,11,47] (by decide)),(zu 30 1 [31,26,14] (by decide)),(m.sepC 54 (by decide)),(zb 62 3 (by decide))⟩,⟨(R (zl 19 1 [17,23,27,3,51] (by decide)) u116 116),(zl 37 0 [39,33,45,53,5] (by decide)),(zl 61 0 [60,63,57,53,29] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u66 Z286 66),(R u66 Z286 66)⟩,(zl 25 0 [27,29,17,9,57] (by decide)),(m.sepC 43 (by decide)),(zb 11 4 (by decide))⟩,⟨(zl 11 0 [10,15,3,27,43] (by decide)),(zu 28 1 [29,20,12] (by decide)),(zu 47 1 [45,63,15] (by decide)),(zb 43 0 (by decide))⟩,⟨(zu 15 1 [14,7,47] (by decide)),(zl 31 0 [30,27,23,15,63] (by decide)),(R (R (zl 54 1 [52,50,62,38,22] (by decide)) u115 115) u117 117),(R (R (m.outerC [41,47,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 22 0 [20,18,30,6,54] (by decide)),bk37.2.2.1.1,(zu 63 0 [62,61,59] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.1.2.2.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.2.2.1 66),(R u66 bk65.1.2.2.1 66)⟩,(zu 23 0 [22,31,55] (by decide)),(zu 39 0 [37,55,7] (by decide)),(zu 63 1 [62,59,55] (by decide))⟩,⟨⟨Z346,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z346,Z346⟩,(zu 27 0 [26,25,11] (by decide)),(zu 43 1 [47,35,11] (by decide)),(zb 22 0 (by decide))⟩,⟨(zl 13 0 [12,15,5,29,45] (by decide)),(zu 29 1 [28,21,13] (by decide)),(R u52 (zu 51 0 [50,55,35] (by decide)) 52),(m.conC 3 (by decide))⟩,⟨(R (R (R (zl 17 0 [16,19,25,1,49] (by decide)) u2 2) u17 17) u50 50),(m.sepC 34 (by decide)),(R u114 (zu 57 1 [61,49,25] (by decide)) 114),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z146 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z146 3),(R u3 Z146 3)⟩,(zu 23 1 [22,19,7] (by decide)),(zu 39 1 [35,47,7] (by decide)),(zl 63 1 [62,61,55,47,31] (by decide))⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z403,Z403⟩,(zu 27 0 [31,11,59] (by decide)),(zu 45 1 [47,61,13] (by decide)),(zb 31 2 (by decide))⟩,⟨(zu 15 0 [14,13,11] (by decide)),(zu 30 0 [31,26,14] (by decide)),(zu 53 0 [61,37,21] (by decide)),(zb 59 5 (by decide))⟩,⟨(R u3 (zu 18 0 [22,2,50] (by decide)) 3),(R (R (R u37 (R (R (zl 36 0 [37,38,32,44,52,4] (by decide)) u5 5) u33 33) 37) u45 45) u53 53),(R (zl 59 1 [58,57,63,51,27] (by decide)) u116 116),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z185,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z185,Z185⟩,(zl 23 1 [22,19,31,7,55] (by decide)),(zl 41 0 [43,45,33,57,9] (by decide)),(zb 7 1 (by decide))⟩,⟨⟨(R (R Z535 u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R Z535 u9 9) u43 43),(R (R Z535 u9 9) u43 43)⟩,(zu 27 1 [31,19,11] (by decide)),(R u107 (zu 46 1 [42,38,62] (by decide)) 107),(zb 37 3 (by decide))⟩,⟨(zu 15 0 [11,7,31] (by decide)),(zu 30 1 [31,14,62] (by decide)),(zu 54 0 [55,62,38] (by decide)),(R (R (m.outerC [13,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zu 20 1 [21,22,28] (by decide)),bk101.1.2.2.1,(zl 61 1 [63,57,53,45,29] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z292 66),(R u66 Z292 66)⟩,(zl 25 1 [24,27,29,17,9] (by decide)),(zu 43 0 [41,35,59] (by decide)),(zb 13 3 (by decide))⟩,⟨(zl 11 1 [10,9,15,3,27] (by decide)),(zu 29 0 [28,31,25] (by decide)),(zl 47 1 [46,45,39,63,15] (by decide)),(m.conC 4 (by decide))⟩,⟨(zu 15 1 [13,11,47] (by decide)),(zu 31 1 [27,23,15] (by decide)),(R (zl 55 1 [54,53,51,63,39] (by decide)) u116 116),(R (R (m.outerC [41,50,62] (by decide)) u106 106) u115 115)⟩,⟨(zu 22 1 [23,30,54] (by decide)),bk101.2.2.2.2.1,(zu 63 0 [62,59,47] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z87 66),(R u66 Z87 66)⟩,(zu 23 0 [21,31,7] (by decide)),(zu 39 1 [38,35,55] (by decide)),(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨Z356,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z356,Z356⟩,(zu 27 0 [26,31,59] (by decide)),(zu 45 0 [47,41,37] (by decide)),(zb 24 0 (by decide))⟩,⟨(zl 13 1 [12,15,9,5,29] (by decide)),(zu 29 1 [31,21,13] (by decide)),(R u52 (zu 51 0 [50,35,19] (by decide)) 52),(zb 55 3 (by decide))⟩,⟨(R u114 (zu 17 1 [19,21,49] (by decide)) 114),(R u3 (zu 34 0 [38,50,2] (by decide)) 3),(zu 58 0 [59,62,26] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,13] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z150 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z150 3),(R u3 Z150 3)⟩,(zu 23 1 [22,7,55] (by decide)),(zl 39 1 [37,35,47,55,7] (by decide)),(m.conC 9 (by decide))⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z471,Z471⟩,(zu 27 1 [26,25,59] (by decide)),(R (R (zl 45 1 [44,41,37,61,13] (by decide)) u106 106) u109 109),(m.conC 11 (by decide))⟩,⟨(zu 15 0 [14,11,7] (by decide)),(zu 30 0 [31,14,62] (by decide)),(R u114 (zu 53 1 [55,49,37] (by decide)) 114),(zb 61 1 (by decide))⟩,⟨(R (R (R (zl 18 1 [16,22,26,2,50] (by decide)) u67 67) u81 81) u115 115),bk37.1.2.1.1,(R (zl 59 1 [57,63,51,43,27] (by decide)) u116 116),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z261,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z261,Z261⟩,(zu 24 1 [25,26,28] (by decide)),(R u107 bk105.2.2.1.2.2 107),(zb 7 5 (by decide))⟩,⟨⟨(R u107 Z557 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z557 107),(R u107 Z557 107)⟩,(zl 27 1 [26,25,31,19,11] (by decide)),(zl 47 0 [46,45,43,39,63] (by decide)),(zb 38 3 (by decide))⟩,⟨(zu 15 1 [14,13,11] (by decide)),(m.sepC 31 (by decide)),(zu 54 0 [50,62,22] (by decide)),(R (R (m.outerC [22,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 21 0 [23,17,29,5,53] (by decide)),(zl 37 1 [39,33,45,53,5] (by decide)),(zl 62 0 [63,60,58,54,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z305 3),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u3 Z305 3),(R u3 Z305 3)⟩,(zl 26 0 [27,24,30,18,58] (by decide)),(zu 43 0 [47,35,11] (by decide)),(zb 17 0 (by decide))⟩,⟨(zl 11 1 [10,15,3,27,43] (by decide)),(zu 29 0 [31,25,21] (by decide)),(R (R (R u49 (R (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u17 17) u33 33) 49) u50 50) u53 53),(zb 47 3 (by decide))⟩,⟨(zu 15 1 [11,7,31] (by decide)),(zl 31 1 [30,29,27,23,15] (by decide)),(R (zl 55 1 [54,51,63,39,23] (by decide)) u116 116),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,19] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 22 1 [20,30,54] (by decide)),(zl 38 1 [39,34,46,54,6] (by decide)),(zu 63 0 [62,47,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.2.1 3),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u3 bk1.2.2.2.2.1 3),(R u3 bk1.2.2.2.2.1 3)⟩,(zu 23 0 [19,31,55] (by decide)),(zu 39 1 [38,55,7] (by decide)),(zu 63 1 [61,55,47] (by decide))⟩,⟨⟨Z377,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z377,Z377⟩,(zu 27 0 [25,31,19] (by decide)),(zu 45 0 [47,37,13] (by decide)),(zb 26 1 (by decide))⟩,⟨(zu 14 0 [12,30,46] (by decide)),(zu 29 1 [25,13,61] (by decide)),(R u52 (zu 51 0 [59,35,19] (by decide)) 52),(zb 58 1 (by decide))⟩,⟨(R u114 (zu 17 1 [21,25,49] (by decide)) 114),(zl 35 0 [34,33,39,43,3] (by decide)),(R u107 (zu 58 1 [59,62,42] (by decide)) 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,22] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R Z167 u2 2),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z167 u2 2),(R Z167 u2 2)⟩,(zu 23 1 [21,31,7] (by decide)),bk41.1.2.1.1,(zb 2 2 (by decide))⟩,⟨⟨(R u66 Z496 66),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u66 Z496 66),(R u66 Z496 66)⟩,(zu 27 1 [26,19,11] (by decide)),(zu 46 0 [47,62,14] (by decide)),(zb 35 0 (by decide))⟩,⟨(zu 15 0 [14,7,47] (by decide)),(zu 30 1 [31,28,26] (by decide)),(R u114 (zu 53 1 [49,61,37] (by decide)) 114),(zb 61 4 (by decide))⟩,⟨(R (zl 19 1 [18,17,23,27,51] (by decide)) u116 116),bk37.1.1.2.1,(zu 60 1 [61,62,28] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,25] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(m.sepC 25 (by decide)),(R u107 bk105.2.1.2.1 107),(zb 11 0 (by decide))⟩,⟨⟨Z586,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [59,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z586,Z586⟩,(zl 28 0 [29,30,24,20,60] (by decide)),(zl 47 0 [46,43,39,63,15] (by decide)),(zb 40 3 (by decide))⟩,⟨(zu 15 1 [14,11,7] (by decide)),(zl 31 0 [30,29,27,23,15] (by decide)),(zu 54 1 [55,62,22] (by decide)),(R (R (m.outerC [31,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 21 1 [23,17,29,5,53] (by decide)),bk37.2.2.2.2.2,(zl 62 1 [63,60,54,46,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z309,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z309,Z309⟩,(zu 26 1 [24,30,18] (by decide)),(R (zl 43 0 [42,41,35,59,11] (by decide)) u43 43),(zb 19 0 (by decide))⟩,⟨(R (R (R (zl 12 0 [14,8,4,28,44] (by decide)) u5 5) u9 9) u45 45),(zu 29 0 [31,21,61] (by decide)),(R (R u114 (zl 49 1 [51,53,57,33,17] (by decide)) 114) u116 116),(zb 48 0 (by decide))⟩,⟨(zl 15 1 [14,13,11,7,31] (by decide)),(zl 31 1 [30,27,23,15,63] (by decide)),(R u49 bk41.2.2.2.2.2 49),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zl 22 1 [23,18,30,6,54] (by decide)),(zu 39 0 [38,47,55] (by decide)),(zu 63 0 [61,55,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 bk65.1.1.2.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.1.2.1 66),(R u66 bk65.1.1.2.1 66)⟩,(zu 23 0 [22,19,31] (by decide)),(zu 39 0 [37,35,7] (by decide)),(zu 63 0 [55,47,31] (by decide))⟩,⟨⟨Z334,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z334,Z334⟩,(m.sepC 27 (by decide)),(R u107 (zu 43 1 [42,35,11] (by decide)) 107),(zb 20 5 (by decide))⟩,⟨(zu 13 0 [9,5,29] (by decide)),(zu 29 1 [28,31,13] (by decide)),bk49.2.1.2.1,(zb 51 0 (by decide))⟩,⟨(m.sepC 17 (by decide)),(R u66 (zu 33 1 [35,37,1] (by decide)) 66),(zu 57 0 [61,41,25] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.2.2 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.1.2.2.2 3),(R u3 bk1.2.1.2.2.2 3)⟩,(zu 23 1 [22,21,7] (by decide)),(zu 39 1 [37,47,7] (by decide)),(zu 63 1 [59,47,31] (by decide))⟩,⟨⟨Z400,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z400,Z400⟩,(zu 27 0 [25,11,59] (by decide)),(zu 45 0 [37,61,13] (by decide)),(m.conC 5 (by decide))⟩,⟨(zl 14 1 [15,10,6,30,46] (by decide)),(zu 30 0 [31,28,22] (by decide)),(zu 53 0 [55,61,37] (by decide)),(m.conC 8 (by decide))⟩,⟨(R u3 (zu 18 0 [19,26,2] (by decide)) 3),(R (zl 35 1 [34,39,43,51,3] (by decide)) u116 116),(R u52 (zu 59 0 [63,51,27] (by decide)) 52),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z182 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z182 66),(R u66 Z182 66)⟩,(zu 23 1 [19,7,55] (by decide)),bk41.1.1.1.2.2,(zb 5 4 (by decide))⟩,⟨⟨(R u3 Z517 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z517 3),(R u3 Z517 3)⟩,(zu 27 1 [25,19,11] (by decide)),(R u107 (zu 46 1 [47,42,62] (by decide)) 107),(zb 36 1 (by decide))⟩,⟨(zu 15 0 [13,7,31] (by decide)),(zu 30 1 [31,26,62] (by decide)),(zu 54 0 [55,50,62] (by decide)),(R (R (m.outerC [7,41,50] (by decide)) u106 106) u115 115)⟩,⟨(m.sepC 20 (by decide)),bk101.1.1.2.2.2,(zl 61 0 [60,63,57,45,29] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z289,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z289,Z289⟩,(zu 25 1 [24,9,57] (by decide)),(zu 43 0 [41,47,35] (by decide)),(zb 11 5 (by decide))⟩,⟨(zl 11 0 [9,15,3,27,43] (by decide)),(zu 28 1 [24,12,60] (by decide)),(zl 47 1 [46,45,43,39,63] (by decide)),(zb 46 1 (by decide))⟩,⟨(zu 15 1 [14,31,47] (by decide)),(zl 31 0 [29,27,23,15,63] (by decide)),(m.sepC 55 (by decide)),(R (R (m.outerC [41,50,55] (by decide)) u106 106) u115 115)⟩,⟨(zu 22 1 [23,18,30] (by decide)),(zl 38 0 [39,34,46,54,6] (by decide)),(zu 63 0 [62,61,55] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.1.2.2.2.2 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,22] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.2.2.2.2 66),(R u66 bk65.1.2.2.2.2 66)⟩,(zu 23 0 [22,7,55] (by decide)),(zu 39 0 [35,47,7] (by decide)),(zu 63 1 [62,59,47] (by decide))⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(zu 27 0 [26,25,59] (by decide)),(zu 43 1 [47,59,11] (by decide)),(zb 22 2 (by decide))⟩,⟨(zl 13 0 [15,9,5,29,45] (by decide)),(zu 29 1 [28,21,61] (by decide)),(R u52 (zu 51 0 [50,55,19] (by decide)) 52),(zb 55 0 (by decide))⟩,⟨(R (R (R (zl 17 0 [16,21,25,1,49] (by decide)) u2 2) u17 17) u50 50),(zu 34 0 [35,38,50] (by decide)),(R (R (zl 57 1 [56,59,61,41,25] (by decide)) u106 106) u121 121),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z147 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z147 3),(R u3 Z147 3)⟩,(zu 23 1 [22,19,55] (by decide)),(zu 39 1 [35,55,7] (by decide)),(zl 63 1 [61,59,55,47,31] (by decide))⟩,⟨⟨Z404,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z404,Z404⟩,(zu 27 0 [19,11,59] (by decide)),(zu 45 1 [37,61,13] (by decide)),(zb 31 3 (by decide))⟩,⟨(zu 15 0 [14,13,7] (by decide)),(zu 30 0 [31,26,62] (by decide)),(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u50 50) u53 53),(m.conC 0 (by decide))⟩,⟨(R u3 (zu 18 0 [26,2,50] (by decide)) 3),bk101.1.1.1.1,(zl 59 1 [58,57,63,43,27] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨Z187,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z187,Z187⟩,(m.sepC 24 (by decide)),(R u107 bk105.2.2.2.2.1 107),(zb 7 2 (by decide))⟩,⟨⟨Z544,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z544,Z544⟩,(zu 27 1 [31,19,59] (by decide)),(R u107 (zu 46 1 [42,62,14] (by decide)) 107),(zb 37 5 (by decide))⟩,⟨(zu 15 0 [11,7,47] (by decide)),(zu 30 1 [26,22,14] (by decide)),(zu 54 0 [55,62,22] (by decide)),(R (R (m.outerC [14,41,50] (by decide)) u106 106) u115 115)⟩,⟨(R (R (R (zl 20 1 [22,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),bk101.1.1.1.2,(m.sepC 62 (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z293,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z293,Z293⟩,(zl 25 1 [24,27,17,9,57] (by decide)),(zu 43 0 [41,35,11] (by decide)),(zb 13 4 (by decide))⟩,⟨(zl 11 1 [10,9,15,3,43] (by decide)),(zu 29 0 [28,31,21] (by decide)),(zl 47 1 [46,43,39,63,15] (by decide)),(zb 47 0 (by decide))⟩,⟨(zu 15 1 [13,7,31] (by decide)),(zu 31 1 [27,23,63] (by decide)),(R (zl 55 1 [54,53,51,63,23] (by decide)) u116 116),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,11] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 22 1 [23,6,54] (by decide)),bk101.2.2.2.2.2,(zu 63 0 [62,59,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,21] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.2.2 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.2.2.2 3),(R u3 bk1.2.2.2.2.2 3)⟩,(zu 23 0 [21,31,55] (by decide)),(zu 39 1 [38,35,7] (by decide)),(zu 63 1 [61,59,55] (by decide))⟩,⟨⟨Z374,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z374,Z374⟩,(zu 27 0 [26,19,11] (by decide)),(zu 45 0 [47,41,61] (by decide)),(zb 25 1 (by decide))⟩,⟨(zl 13 1 [12,9,5,29,45] (by decide)),(zu 29 1 [31,21,61] (by decide)),(R u52 (zu 51 0 [55,59,35] (by decide)) 52),(m.conC 9 (by decide))⟩,⟨(R u66 (zu 17 1 [19,25,1] (by decide)) 66),(R u107 (zu 34 1 [35,38,42] (by decide)) 107),(zu 58 0 [59,50,26] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,14] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z151 3),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u3 Z151 3),(R u3 Z151 3)⟩,(zu 23 1 [21,19,31] (by decide)),bk41.1.1.1.2.1,(m.conC 10 (by decide))⟩,⟨⟨Z472,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z472,Z472⟩,(zu 27 1 [26,31,19] (by decide)),(m.sepC 46 (by decide)),(zb 33 0 (by decide))⟩,⟨(zu 15 0 [14,11,31] (by decide)),(zu 30 0 [28,26,62] (by decide)),(R u114 (zu 53 1 [55,49,21] (by decide)) 114),(m.conC 7 (by decide))⟩,⟨(m.sepC 19 (by decide)),bk37.1.2.1.2,(m.sepC 60 (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z262,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z262,Z262⟩,(R (R (R (zl 24 1 [25,26,16,8,56] (by decide)) u73 73) u81 81) u121 121),(R u107 bk105.2.1.2.2.2 107),(zb 10 0 (by decide))⟩,⟨⟨Z565,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z565,Z565⟩,(zl 27 1 [26,25,31,19,59] (by decide)),(zl 47 0 [46,45,43,39,15] (by decide)),(zb 38 5 (by decide))⟩,⟨(zu 15 1 [14,13,7] (by decide)),(zu 31 0 [30,29,27] (by decide)),(zu 54 0 [50,38,22] (by decide)),(R (R (m.outerC [25,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 21 1 [20,23,17,29,5] (by decide)),(m.sepC 38 (by decide)),(zl 62 0 [63,60,58,46,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,19] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z306 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z306 3),(R u3 Z306 3)⟩,(zl 26 0 [27,24,30,10,58] (by decide)),(zu 43 0 [47,59,11] (by decide)),(zb 17 1 (by decide))⟩,⟨(zl 11 1 [9,15,3,27,43] (by decide)),(zu 29 0 [31,25,13] (by decide)),(R u114 bk113.1.2.2.2.1 114),(zb 47 4 (by decide))⟩,⟨(zu 15 1 [11,7,47] (by decide)),(zl 31 1 [30,29,27,23,63] (by decide)),(R (zl 55 1 [53,51,63,39,23] (by decide)) u116 116),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,21] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 22 1 [20,6,54] (by decide)),(m.sepC 39 (by decide)),(zu 63 0 [61,59,47] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,28] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.1.1 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.1.1 3),(R u3 bk1.2.2.1.1 3)⟩,(zu 23 0 [19,7,55] (by decide)),(zu 39 1 [37,35,47] (by decide)),(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨Z378,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z378,Z378⟩,(zu 27 0 [25,31,11] (by decide)),(zu 45 0 [47,61,13] (by decide)),(zb 26 2 (by decide))⟩,⟨(zu 14 0 [10,30,46] (by decide)),(zu 29 1 [21,13,61] (by decide)),(R u52 (R (zl 51 0 [50,49,55,59,35] (by decide)) u50 50) 52),(m.conC 2 (by decide))⟩,⟨(R u114 (R u66 (zu 17 1 [21,1,49] (by decide)) 66) 114),(R (zl 35 1 [34,33,39,43,51] (by decide)) u116 116),(zu 58 1 [59,62,26] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,25] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z178 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z178 66),(R u66 Z178 66)⟩,(zu 23 1 [21,31,55] (by decide)),bk41.1.2.1.2.1,(zb 2 3 (by decide))⟩,⟨⟨(R u66 Z499 66),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u66 Z499 66),(R u66 Z499 66)⟩,(zu 27 1 [26,19,59] (by decide)),(zu 46 0 [38,62,14] (by decide)),(zb 35 1 (by decide))⟩,⟨(zu 15 0 [14,31,47] (by decide)),(zu 30 1 [31,28,14] (by decide)),(R u114 (zu 53 1 [49,61,21] (by decide)) 114),(zb 61 5 (by decide))⟩,⟨(R (zl 19 1 [18,17,23,3,51] (by decide)) u116 116),bk37.1.1.2.2.1,(R (R (R (zl 60 1 [61,56,52,44,28] (by decide)) u109 109) u117 117) u121 121),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(zl 25 0 [24,27,29,17,57] (by decide)),(R u107 bk105.2.1.1.2 107),(zb 11 1 (by decide))⟩,⟨⟨Z587,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [61,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z587,Z587⟩,(zu 28 1 [29,30,20] (by decide)),(zl 47 0 [45,43,39,63,15] (by decide)),(zb 40 5 (by decide))⟩,⟨(zu 15 1 [14,11,31] (by decide)),(zl 31 0 [30,29,27,23,63] (by decide)),(zu 54 1 [55,38,22] (by decide)),(R (R (m.outerC [35,41,50] (by decide)) u106 106) u115 115)⟩,⟨(m.sepC 22 (by decide)),bk37.2.1.1.2,(zl 62 1 [63,58,54,46,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z310,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z310,Z310⟩,(zl 26 1 [27,24,30,10,58] (by decide)),(R u107 (zu 43 1 [42,47,35] (by decide)) 107),(zb 19 1 (by decide))⟩,⟨(zu 12 1 [13,14,28] (by decide)),(zu 29 0 [31,13,61] (by decide)),(R u52 bk49.2.2.2.2.1 52),(zb 48 1 (by decide))⟩,⟨(zl 15 1 [14,13,11,7,47] (by decide)),(m.sepC 33 (by decide)),(R u49 bk41.2.2.2.1.1 49),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(m.sepC 23 (by decide)),(zu 39 0 [38,47,7] (by decide)),(zu 63 0 [61,47,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 bk65.1.1.2.2.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.1.2.2.1 66),(R u66 bk65.1.1.2.2.1 66)⟩,(zu 23 0 [22,19,7] (by decide)),(zu 39 0 [37,47,55] (by decide)),(zu 63 1 [62,61,59] (by decide))⟩,⟨⟨Z335,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z335,Z335⟩,(zu 27 0 [26,25,31] (by decide)),(R u107 (zu 43 1 [42,59,11] (by decide)) 107),(zb 21 1 (by decide))⟩,⟨(zu 13 0 [9,5,45] (by decide)),(zu 29 1 [28,25,13] (by decide)),bk49.2.2.1.2.1,(zb 53 0 (by decide))⟩,⟨(zu 17 0 [19,21,25] (by decide)),(R u114 (R u66 (zu 33 1 [35,49,1] (by decide)) 66) 114),(R u114 (zu 57 1 [59,61,49] (by decide)) 114),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z113 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z113 3),(R u3 Z113 3)⟩,(zu 23 1 [22,21,55] (by decide)),(zu 39 1 [37,55,7] (by decide)),(zu 63 1 [55,47,31] (by decide))⟩,⟨⟨Z401,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z401,Z401⟩,(zu 27 0 [31,19,11] (by decide)),(zu 45 1 [47,37,61] (by decide)),(zb 31 0 (by decide))⟩,⟨(zl 14 1 [12,10,6,30,46] (by decide)),(zu 30 0 [31,28,62] (by decide)),(zu 53 0 [55,61,21] (by decide)),(zb 59 3 (by decide))⟩,⟨(R u3 (zu 18 0 [19,2,50] (by decide)) 3),(R (zl 35 1 [33,39,43,51,3] (by decide)) u116 116),(zl 59 0 [58,57,63,43,27] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z183 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z183 66),(R u66 Z183 66)⟩,(zu 23 1 [31,7,55] (by decide)),bk41.1.1.2.1,(zb 5 5 (by decide))⟩,⟨⟨(R u3 Z520 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z520 3),(R u3 Z520 3)⟩,(zu 27 1 [25,19,59] (by decide)),(R u107 (zu 46 1 [47,42,14] (by decide)) 107),(zb 36 2 (by decide))⟩,⟨(zu 15 0 [13,7,47] (by decide)),(zu 30 1 [31,22,14] (by decide)),(zu 54 0 [55,50,38] (by decide)),(R (m.outerC [11,19,50] (by decide)) u115 115)⟩,⟨(zu 20 0 [21,22,28] (by decide)),bk101.1.2.1.1,(zl 61 0 [60,63,53,45,29] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u66 Z290 66),(R u66 Z290 66)⟩,(zu 25 1 [27,29,57] (by decide)),(zu 43 0 [41,47,59] (by decide)),(zb 12 0 (by decide))⟩,⟨(zu 11 1 [10,9,27] (by decide)),(zl 28 1 [29,30,24,20,12] (by decide)),(zl 47 1 [46,45,43,39,15] (by decide)),(zb 46 2 (by decide))⟩,⟨(zu 15 1 [13,11,7] (by decide)),(zu 31 1 [30,23,15] (by decide)),(zl 55 0 [54,53,63,39,23] (by decide)),(R (R (m.outerC [41,50,59] (by decide)) u106 106) u115 115)⟩,⟨(zu 22 1 [23,18,6] (by decide)),bk101.2.2.1.2.2,(zu 63 0 [62,61,47] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.2.1.1.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,25] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.2.1.1.1 66),(R u66 bk65.2.1.1.1 66)⟩,(zu 23 0 [21,19,31] (by decide)),(zu 39 0 [47,55,7] (by decide)),(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(zu 27 0 [26,31,19] (by decide)),(R (zl 43 1 [41,47,35,59,11] (by decide)) u106 106),(zb 22 3 (by decide))⟩,⟨(zu 13 1 [15,9,29] (by decide)),(zu 29 1 [31,25,21] (by decide)),(R u52 (zu 51 0 [50,59,35] (by decide)) 52),(zb 55 1 (by decide))⟩,⟨(zu 17 1 [19,21,25] (by decide)),(R u3 (zu 34 0 [35,38,2] (by decide)) 3),(m.sepC 58 (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z148 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z148 3),(R u3 Z148 3)⟩,(zu 23 1 [22,31,7] (by decide)),(zu 39 1 [47,55,7] (by decide)),(m.conC 7 (by decide))⟩,⟨⟨Z405,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z405,Z405⟩,(zu 27 1 [26,25,19] (by decide)),(R (R (zl 45 1 [44,47,41,37,61] (by decide)) u106 106) u109 109),(zb 31 4 (by decide))⟩,⟨(zu 15 0 [14,13,31] (by decide)),(zu 30 0 [31,22,14] (by decide)),(R (R (zl 53 0 [52,55,49,37,21] (by decide)) u50 50) u53 53),(zb 60 1 (by decide))⟩,⟨(zu 18 1 [19,22,26] (by decide)),(R (R (R u101 (R (R (zl 36 1 [37,38,32,44,52,4] (by decide)) u69 69) u97 97) 101) u109 109) u117 117),(R (zl 59 1 [58,57,51,43,27] (by decide)) u116 116),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z192 u67 67),(R Z192 u67 67)⟩,(zu 24 0 [25,26,28] (by decide)),(R u107 bk105.2.2.2.1 107),(zb 7 3 (by decide))⟩,⟨⟨(R u107 Z545 107),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u107 Z545 107),(R u107 Z545 107)⟩,(zu 27 1 [31,11,59] (by decide)),(m.sepC 47 (by decide)),(zb 38 0 (by decide))⟩,⟨(zu 15 0 [11,31,47] (by decide)),(zu 30 1 [26,22,62] (by decide)),(zu 54 0 [55,38,22] (by decide)),(R (R (m.outerC [19,41,50] (by decide)) u106 106) u115 115)⟩,⟨(m.sepC 21 (by decide)),bk101.1.2.2.2.1,(zu 62 0 [63,46,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z297 u69 69),(R Z297 u69 69)⟩,(zl 25 1 [27,29,17,9,57] (by decide)),(zu 43 0 [41,59,11] (by decide)),(zb 13 5 (by decide))⟩,⟨(zl 11 1 [10,9,15,27,43] (by decide)),(zu 29 0 [28,31,61] (by decide)),(zl 47 1 [45,43,39,63,15] (by decide)),(zb 47 1 (by decide))⟩,⟨(zu 15 1 [13,7,47] (by decide)),(zu 31 1 [27,15,63] (by decide)),(R (zl 55 1 [54,53,51,39,23] (by decide)) u116 116),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,13] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 22 1 [20,18,6] (by decide)),bk101.2.1.2.2.1,(zu 63 0 [62,55,47] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,22] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.1.1 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.2.1.1 3),(R u3 bk1.2.2.2.1.1 3)⟩,(zu 23 0 [21,7,55] (by decide)),(zu 39 1 [38,47,55] (by decide)),(zu 63 1 [61,59,47] (by decide))⟩,⟨⟨Z375,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z375,Z375⟩,(zu 27 0 [26,19,59] (by decide)),(zu 45 0 [47,41,13] (by decide)),(zb 25 2 (by decide))⟩,⟨(zl 13 1 [15,9,5,29,45] (by decide)),(zu 29 1 [31,13,61] (by decide)),(R u52 (zu 51 0 [55,59,19] (by decide)) 52),(zb 55 4 (by decide))⟩,⟨(R u114 (zu 17 1 [19,25,49] (by decide)) 114),(R (R (R (zl 34 1 [35,32,38,50,2] (by decide)) u67 67) u97 97) u115 115),(zu 58 0 [62,50,26] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,19] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z158,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z158,Z158⟩,(zu 23 1 [21,19,7] (by decide)),(R (R (R u41 (R (R (zl 40 0 [41,42,44,32,56,8] (by decide)) u9 9) u33 33) 41) u43 43) u45 45),(m.conC 11 (by decide))⟩,⟨⟨Z475,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),Z475,Z475⟩,(zu 27 1 [26,31,11] (by decide)),(zu 46 0 [47,38,62] (by decide)),(zb 33 3 (by decide))⟩,⟨(zu 15 0 [14,11,47] (by decide)),(zu 30 0 [26,14,62] (by decide)),(zu 53 1 [55,61,37] (by decide)),(zb 61 2 (by decide))⟩,⟨(zl 19 0 [18,17,23,27,3] (by decide)),bk37.1.2.2.1,(zu 60 0 [61,62,28] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,19] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z263,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z263,Z263⟩,(R (R (R (zl 24 1 [25,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(R u107 bk105.2.2.1.1 107),(zb 10 1 (by decide))⟩,⟨⟨Z571,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z571,Z571⟩,(m.sepC 28 (by decide)),(zl 47 0 [46,45,43,63,15] (by decide)),(zb 40 0 (by decide))⟩,⟨(zu 15 1 [14,13,31] (by decide)),(zu 31 0 [29,27,23] (by decide)),(zu 54 0 [62,38,22] (by decide)),(R (R (m.outerC [26,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 21 1 [20,23,17,5,53] (by decide)),bk37.2.2.2.1,(zl 62 1 [63,60,58,54,46] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,21] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z307 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z307 3),(R u3 Z307 3)⟩,(zl 26 0 [27,24,18,10,58] (by decide)),(zu 43 0 [35,59,11] (by decide)),(zb 17 4 (by decide))⟩,⟨(m.sepC 12 (by decide)),(zu 29 0 [31,25,61] (by decide)),(R u114 bk113.2.1.1.1 114),(m.conC 10 (by decide))⟩,⟨(zu 15 1 [11,31,47] (by decide)),(zl 31 1 [30,29,27,15,63] (by decide)),(R u49 bk41.2.2.2.1.2 49),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,22] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 22 1 [18,30,54] (by decide)),(zu 39 0 [38,35,47] (by decide)),(zu 63 0 [61,59,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.1.2.2 3),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u3 bk1.2.2.1.2.2 3),(R u3 bk1.2.2.1.2.2 3)⟩,(zu 23 0 [31,7,55] (by decide)),(zu 39 1 [37,35,55] (by decide)),(zu 63 1 [61,47,31] (by decide))⟩,⟨⟨Z379,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z379,Z379⟩,(zu 27 0 [25,31,59] (by decide)),(zu 45 0 [41,37,61] (by decide)),(zb 26 3 (by decide))⟩,⟨(zl 14 0 [15,10,6,30,46] (by decide)),(zl 29 1 [28,31,25,13,61] (by decide)),(R u52 (R (zl 51 0 [50,49,55,59,19] (by decide)) u50 50) 52),(zb 59 0 (by decide))⟩,⟨(R u114 (R u66 (zu 17 1 [25,1,49] (by decide)) 66) 114),(zl 35 1 [34,33,39,43,3] (by decide)),(R u107 (zu 58 1 [59,42,26] (by decide)) 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z179 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z179 66),(R u66 Z179 66)⟩,(zu 23 1 [21,7,55] (by decide)),bk41.1.2.1.2.2,(zb 2 4 (by decide))⟩,⟨⟨(R u66 Z502 66),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u66 Z502 66),(R u66 Z502 66)⟩,(zu 27 1 [26,11,59] (by decide)),(R (R (zl 46 0 [47,44,42,62,14] (by decide)) u43 43) u45 45),(zb 35 2 (by decide))⟩,⟨(zu 15 0 [13,11,7] (by decide)),(zu 30 1 [31,28,62] (by decide)),(R u114 (zu 53 1 [49,37,21] (by decide)) 114),(zb 62 0 (by decide))⟩,⟨(R (zl 19 1 [18,17,27,3,51] (by decide)) u116 116),bk37.1.2.2.2.2,(m.sepC 61 (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z284 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z284 66),(R u66 Z284 66)⟩,(zl 25 0 [24,27,29,9,57] (by decide)),(R u107 bk105.2.2.1.2.1 107),(zb 11 2 (by decide))⟩,⟨(zl 11 0 [10,9,15,27,43] (by decide)),(zu 28 1 [29,24,12] (by decide)),(zu 47 1 [46,45,63] (by decide)),(zb 41 1 (by decide))⟩,⟨(zu 15 1 [14,11,47] (by decide)),(zl 31 0 [30,29,27,15,63] (by decide)),(R (R (zl 54 1 [55,52,50,62,38] (by decide)) u115 115) u117 117),(R (R (m.outerC [37,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 22 0 [23,20,18,6,54] (by decide)),bk37.2.1.2.2.1,(zl 62 1 [60,58,54,46,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z317 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z317 3),(R u3 Z317 3)⟩,(zl 26 1 [27,24,18,10,58] (by decide)),(R u107 (zu 43 1 [42,47,59] (by decide)) 107),(zb 19 2 (by decide))⟩,⟨(R (R (R (zl 12 1 [13,8,4,28,44] (by decide)) u69 69) u73 73) u109 109),(zu 29 0 [25,13,61] (by decide)),(R u52 bk49.2.2.2.2.2 52),(zb 48 3 (by decide))⟩,⟨(zl 15 1 [14,13,11,31,47] (by decide)),(zu 33 0 [35,37,41] (by decide)),(m.sepC 57 (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 23 0 [22,21,19] (by decide)),(zu 39 0 [38,55,7] (by decide)),(zu 63 0 [59,55,47] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
