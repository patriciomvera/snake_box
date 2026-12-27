import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s57462 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 139104933028021) (lf 2113570) (lf 2113570)) (node (lf 319523) (lf 3408201) (lf 319523) (lf 319523)) (lf 1548349) (lf 16443416725)) (node (node (lf 113260302041231) (lf 114852675792889672658288700) (lf 113260302041231) (lf 113260302041231)) (node (lf 130304812884139) (lf 3162487) (lf 130304812884139) (lf 130304812884139)) (lf 96114251527134608856891438) (lf 68725987057693)) (node (node (lf 117659959230615) (lf 141304358904033) (lf 117659959230615) (lf 117659959230615)) (node (lf 97318390276241) (lf 864785693166534700) (lf 97318390276241) (lf 97318390276241)) (lf 47834058006599) (lf 9445746397716005126304)) (node (node (lf 86440483642843358226989070) (lf 3440927) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 31339772813353) (lf 1008898681950502946) (lf 31339772813353) (lf 31339772813353)) (lf 14966972615) (lf 13429734148748914294828))) (node (node (node (lf 40134926082057) (lf 17114800375) (lf 40134926082057) (lf 40134926082057)) (node (lf 1324083581899038754) (lf 3490127) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 33538661785629) (lf 16577667287)) (node (node (lf 114908697059465) (lf 9445872513900345131196) (lf 114908697059465) (lf 114908697059465)) (node (lf 91277957943850287122169894) (lf 3391869) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 140200551833775) (lf 139103053717661)) (node (node (lf 101715631349897) (lf 9482770504547611443392) (lf 101715631349897) (lf 101715631349897)) (node (lf 1378133375302656034) (lf 14227767330) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 99135754527527676485861384) (lf 1958121)) (node (node (lf 8191210140627843072142) (lf 3440941) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 66524816023593) (lf 1080959575597105186) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192781) (lf 1648386740367253582))) (node (node (node (lf 1155085) (lf 113643749955258445950943320) (lf 1155085) (lf 1155085)) (node (lf 89464347826474012186542088) (lf 3244383) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557138605) (lf 66526963769429)) (node (node (lf 29139004497941) (lf 9445881521099733975230) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 116558836432926) (lf 1450033) (lf 1450033)) (lf 106115691421857) (lf 12913288357932668993614)) (node (node (lf 12483543195) (lf 3178765) (lf 12483543195) (lf 12483543195)) (node (lf 134702322573477) (lf 900799095143415824) (lf 134702322573477) (lf 134702322573477)) (lf 5436448781) (lf 66527500738601)) (node (node (lf 53328528777233) (lf 3522869) (lf 53328528777233) (lf 53328528777233)) (node (lf 101716973658265) (lf 900825483422728226) (lf 101716973658265) (lf 101716973658265)) (lf 132506252353741) (lf 70926084202601))) (node (node (node (lf 13758603405) (lf 9445854496202495295672) (lf 13758603405) (lf 13758603405)) (node (lf 1342104577746755618) (lf 3228009) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 69823350956091) (lf 136904298930389)) (node (node (lf 14295670933) (lf 70926889590881) (lf 14295670933) (lf 14295670933)) (node (lf 62125695672337) (lf 116561655005256) (lf 62125695672337) (lf 62125695672337)) (lf 9445602264933595480224) (lf 70925010313249)) (node (node (lf 85837127663781805736230924) (lf 3326231) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 93694038668630720082395158) (lf 1008889885857431576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1695823) (lf 136905372803241)) (node (node (lf 123708011454623) (lf 3440961) (lf 123708011454623) (lf 123708011454623)) (node (lf 94902964506261946789871642) (lf 1008923970718318626) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 7852466261) (lf 8892402629997261095088)))) (node (node (node (node (lf 1613961) (lf 138555110105268) (lf 1613961) (lf 1613961)) (node (lf 29140078370853) (lf 3539273) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311931) (lf 5973401671)) (node (node (lf 26939175854089) (lf 139105067245805) (lf 26939175854089) (lf 26939175854089)) (node (lf 8707709976289488486564) (lf 3342711) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 140200686117051) (lf 68725718491165)) (node (node (lf 31337759285257) (lf 141304224751841) (lf 31337759285257) (lf 31337759285257)) (node (lf 132503030833297) (lf 10469261340) (lf 132503030833297) (lf 132503030833297)) (lf 14430052551) (lf 23757357090)) (node (node (lf 86441664369572614550765582) (lf 3178789) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35737953558553) (lf 810742494416699426) (lf 35737953558553) (lf 35737953558553)) (lf 16040714383) (lf 139104396091565))) (node (node (node (lf 1188989886728962057) (lf 16712130743) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11745435815) (lf 3277139) (lf 11745435815) (lf 11745435815)) (lf 95507501207548606221221916) (lf 16577650887)) (node (node (lf 114910844559501) (lf 9445872510601273245884) (lf 114910844559501) (lf 114910844559501)) (node (lf 91277957943849737030778894) (lf 3506557) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1581121) (lf 1135028616360984732)) (node (node (lf 7969714099905612644488) (lf 3227907) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12483723443) (lf 16107044898) (lf 12483723443) (lf 12483723443)) (lf 8560226109437932765320) (lf 2023663)) (node (node (lf 35736342749213) (lf 3359023) (lf 35736342749213) (lf 35736342749213)) (node (lf 101717107974313) (lf 1080962874132037666) (lf 101717107974313) (lf 101717107974313)) (lf 53331750363153) (lf 17114734831))) (node (node (node (lf 42334217805837) (lf 113643749955258445145505848) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716705222823) (lf 3440993) (lf 101716705222823) (lf 101716705222823)) (lf 139101174472877) (lf 66526426865689)) (node (node (lf 1243022086335823893) (lf 2105473) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 62125695688749) (lf 11543543852) (lf 62125695688749) (lf 62125695688749)) (lf 141300197744817) (lf 123710025162911)) (node (node (lf 33537051025421) (lf 3244303) (lf 33537051025421) (lf 33537051025421)) (node (lf 134702591025301) (lf 79171548364816) (lf 134702591025301) (lf 134702591025301)) (lf 7315628109) (lf 62129453998121)) (node (node (lf 53330676293657) (lf 3473719) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184553) (lf 1080969471201902626) (lf 136902151184553) (lf 136902151184553)) (lf 123709085524113) (lf 111225898279995991999184944))) (node (node (node (lf 1171471) (lf 207816154374202) (lf 1171471) (lf 1171471)) (node (lf 12483657899) (lf 3342701) (lf 12483657899) (lf 12483657899)) (lf 35738356146207) (lf 136903762026649)) (node (node (lf 47830836387863) (lf 70926889394241) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446929) (lf 13691027532) (lf 62126769446929) (lf 62126769446929)) (lf 46734412161093) (lf 106390194929471084095471648)) (node (node (lf 6936696433977169445004) (lf 3473689) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 93696104730989123407757334) (lf 864776894657347612) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5436465167) (lf 1941613)) (node (node (lf 106113677893777) (lf 3547567) (lf 106113677893777) (lf 106113677893777)) (node (lf 138001394393259) (lf 1135030259721961506) (lf 138001394393259) (lf 138001394393259)) (lf 6241820693) (lf 2007157)))) (node (node (node (node (lf 1351829) (lf 69827109511255) (lf 1351829) (lf 1351829)) (node (lf 10773132750418941878306) (lf 3391821) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723570860077) (lf 7986733143)) (node (node (lf 82208726765350394861289480) (lf 139105067049149) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8707709976289488437388) (lf 3449251) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 106115691307167) (lf 123709890928845)) (node (node (lf 84628054252200188107210772) (lf 141304224555201) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607889) (lf 11677319202) (lf 132504104607889) (lf 132504104607889)) (lf 44535120453641) (lf 7047258149)) (node (node (lf 105014166282383) (lf 3408169) (lf 105014166282383) (lf 105014166282383)) (node (lf 66524279136281) (lf 1008900880973791266) (lf 66524279136281) (lf 66524279136281)) (lf 62127843434569) (lf 138554573168812))) (node (node (node (lf 11342651529) (lf 140204310192311) (lf 11342651529) (lf 11342651529)) (node (lf 1384489) (lf 3490133) (lf 1384489) (lf 1384489)) (lf 106115557187757) (lf 1777753)) (node (node (lf 114910844690577) (lf 69827243729007) (lf 114910844690577) (lf 114910844690577)) (node (lf 131403519221903) (lf 3441023) (lf 131403519221903) (lf 131403519221903)) (lf 70922862567473) (lf 53332690001951)) (node (node (lf 7969822190145161560200) (lf 3416479) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 64325524299797) (lf 684626310479413264) (lf 64325524299797) (lf 64325524299797)) (lf 647245) (lf 2023591)) (node (node (lf 53328528793625) (lf 3506479) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288719513) (lf 918834384642424866) (lf 106115288719513) (lf 106115288719513)) (lf 132505178595529) (lf 140203907735727))) (node (node (node (lf 1207006484530167821) (lf 141303956283577) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 6789194545579406164104) (lf 3539297) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 139100905971869) (lf 66526426767385)) (node (node (lf 99516339658901) (lf 70927023841345) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622097) (lf 12080414772) (lf 35737416622097) (lf 35737416622097)) (lf 141300197728417) (lf 140202699579599)) (node (node (lf 51129505521677) (lf 3408145) (lf 51129505521677) (lf 51129505521677)) (node (lf 9002857884217955877012) (lf 1143993478645301264) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14027432133) (lf 13282160193960214593576)) (node (node (lf 88521357631633) (lf 3391803) (lf 88521357631633) (lf 88521357631633)) (node (lf 9150449853405433594024) (lf 963880277192015906) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8855446076609772716176) (lf 111225898279994892218925104))) (node (node (node (lf 43433863667727) (lf 17047707834) (lf 43433863667727) (lf 43433863667727)) (node (lf 59927477755949) (lf 3309935) (lf 59927477755949) (lf 59927477755949)) (lf 34638576148511) (lf 9150593986187843141784)) (node (node (lf 1252047979033067543) (lf 70926084087873) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 132503030849709) (lf 14362116182) (lf 132503030849709) (lf 132503030849709)) (lf 1459212463857270853) (lf 141302345490593)) (node (node (lf 8117414155484147122316) (lf 3195163) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7010591510958326464662) (lf 85768618131484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7449862223) (lf 68727060930637)) (node (node (lf 123705863905425) (lf 3260741) (lf 123705863905425) (lf 123705863905425)) (node (lf 102816351084699) (lf 1117024657037197346) (lf 102816351084699) (lf 102816351084699)) (lf 102762974726248130400518164) (lf 66528306045013)))) (node (node (node (node (lf 1122313) (lf 1684415537923154006) (lf 1122313) (lf 1122313)) (node (lf 12148121765) (lf 3539277) (lf 12148121765) (lf 12148121765)) (lf 68723839311925) (lf 7986667543)) (node (node (lf 82209907429036952849072136) (lf 141304224653501) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34637770743847) (lf 3162491) (lf 34637770743847) (lf 34637770743847)) (lf 140200551866551) (lf 123709890863261)) (node (node (lf 101715631349911) (lf 141303419248833) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827497320592) (lf 12885426210) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 99135164195684672269221896) (lf 7852564549)) (node (node (lf 7010483411371519295630) (lf 3522857) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 31339638497305) (lf 810743593928343586) (lf 31339638497305) (lf 31339638497305)) (lf 62127843434513) (lf 69826572574799))) (node (node (node (lf 110511187435657) (lf 66528440393833) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999369) (lf 3490135) (lf 57728185999369) (lf 57728185999369)) (lf 139100906021045) (lf 66526426882121)) (node (node (lf 7674638256168252850316) (lf 115457138711704186097745982) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8781442908838841073806) (lf 117657945423896) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 96718788228421268288176160) (lf 69825364418639)) (node (node (lf 155035032076315) (lf 3547567) (lf 155035032076315) (lf 155035032076315)) (node (lf 93091568007182266614972436) (lf 783705503086952464) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1679437) (lf 66528037642341)) (node (node (lf 18143888220177) (lf 3391797) (lf 18143888220177) (lf 18143888220177)) (node (lf 136901614297241) (lf 1080963973643681826) (lf 136901614297241) (lf 136901614297241)) (lf 132505178595473) (lf 16040714415))) (node (node (node (lf 95118293082253) (lf 9445854497302812360888) (lf 95118293082253) (lf 95118293082253)) (node (lf 8560118009301034123400) (lf 3457381) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1564735) (lf 136903762043081)) (node (node (lf 117110136316053) (lf 70927023743073) (lf 117110136316053) (lf 117110136316053)) (node (lf 26941055115281) (lf 116560715481146) (lf 26941055115281) (lf 26941055115281)) (lf 141300197630113) (lf 1008928926440472734)) (node (node (lf 51131384569869) (lf 3522833) (lf 51131384569869) (lf 51131384569869)) (node (lf 65424633258007) (lf 783709901133463576) (lf 65424633258007) (lf 65424633258007)) (lf 14832738501) (lf 16712016073)) (node (node (lf 106113677910169) (lf 3211583) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150449853405299277976) (lf 1117002666804314146) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1753300) (lf 132506789224625))) (node (node (node (lf 113810124972175) (lf 70926889361469) (lf 113810124972175) (lf 113810124972175)) (node (lf 90673421238059478307651620) (lf 3457393) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 34638307647519) (lf 68725987057749)) (node (node (lf 118209782161559) (lf 141304359002305) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783057) (lf 16643981412) (lf 106114751783057) (lf 106114751783057)) (lf 14295834821) (lf 141302345375905)) (node (node (lf 34636696870935) (lf 3473693) (lf 34636696870935) (lf 34636696870935)) (node (lf 9076653869361651826838) (lf 774711497837576226) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14027448519) (lf 68726792429613)) (node (node (lf 8265006124671624773784) (lf 3211591) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7010609527555859234970) (lf 1144050653250650146) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14564368533) (lf 68727329300533))))) (node (node (node (node (node (lf 1155209) (lf 136905641074869) (lf 1155209) (lf 1155209)) (node (lf 352291) (lf 3424585) (lf 352291) (lf 352291)) (lf 35738222026805) (lf 9003002018649834291348)) (node (node (lf 113261375783055) (lf 114852675792889672121417788) (lf 113261375783055) (lf 113261375783055)) (node (lf 103915728511141) (lf 3211639) (lf 103915728511141) (lf 103915728511141)) (lf 106115691405495) (lf 68725718556749)) (node (node (lf 117659959279767) (lf 141304358904001) (lf 117659959279767) (lf 117659959279767)) (node (lf 132503030833321) (lf 864786792678162478) (lf 132503030833321) (lf 132503030833321)) (lf 179226167328839) (lf 9445746397715736690848)) (node (node (lf 86441664234464075638292494) (lf 3490079) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 31339772813337) (lf 1080956277062172706) (lf 31339772813337) (lf 31339772813337)) (lf 13893165199) (lf 13429788193594314162220))) (node (node (node (lf 1188972293469110281) (lf 140204444672215) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1324087979945549858) (lf 3539279) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 68723570810925) (lf 14564384919)) (node (node (lf 97317584773263) (lf 9445872513900345000124) (lf 97317584773263) (lf 97317584773263)) (node (lf 91277957880799342247591950) (lf 3416479) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 140200551833759) (lf 139103053652125)) (node (node (lf 119309428072601) (lf 9482761497348356702400) (lf 119309428072601) (lf 119309428072601)) (node (lf 1378133375436873762) (lf 14362001442) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 119311039013001) (lf 2023657)) (node (node (lf 1318945) (lf 3457325) (lf 1318945) (lf 1318945)) (node (lf 66524816023577) (lf 819754091852234786) (lf 66524816023577) (lf 66524816023577)) (lf 53331750395921) (lf 1648386740367253550))) (node (node (node (lf 24740957921293) (lf 113643749955258445950943288) (lf 24740957921293) (lf 24740957921293)) (node (lf 89464347826477860678582280) (lf 3318163) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557138589) (lf 53332287332377)) (node (node (lf 46731190542357) (lf 9445881521099197104318) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 10604019742) (lf 26941189365801) (lf 26941189365801)) (lf 106115691389105) (lf 12913288357382309134366)) (node (node (lf 1286173) (lf 3195149) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 918813493921333264) (lf 103916265447589) (lf 103916265447589)) (lf 6241755205) (lf 57731139051561)) (node (node (lf 53330676293661) (lf 3359031) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614280873) (lf 918839882200645666) (lf 136901614280873) (lf 136901614280873)) (lf 123709085556881) (lf 70926084186217))) (node (node (node (lf 13758734477) (lf 2056315) (lf 13758734477) (lf 13758734477)) (node (lf 1342104577880973346) (lf 3309929) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 35738356211759) (lf 123709622493337)) (node (node (lf 954862087519273109) (lf 70926889590849) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 35737416572945) (lf 117661166649416) (lf 35737416572945) (lf 35737416572945)) (lf 9445602264933327044768) (lf 106390194929471084095537232)) (node (node (lf 121506572230805) (lf 3375385) (lf 121506572230805) (lf 121506572230805)) (node (lf 93696104730989123407855654) (lf 1143997876691812376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5436465223) (lf 132506789159081)) (node (node (lf 88521223381137) (lf 3473729) (lf 88521223381137) (lf 88521223381137)) (node (lf 94905178124558541550665770) (lf 1080981565829988386) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5973385237) (lf 9445818464107209818288)))) (node (node (node (node (lf 1220749) (lf 136355885252788) (lf 1220749) (lf 1220749)) (node (lf 55528357437477) (lf 3162443) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504365) (lf 7986683991)) (node (node (lf 18143082815497) (lf 139105067245789) (lf 18143082815497) (lf 18143082815497)) (node (lf 8707655931444491223180) (lf 3375481) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 106115691372719) (lf 12839366271999003951132)) (node (node (lf 48932092846089) (lf 141304224751809) (lf 48932092846089) (lf 48932092846089)) (node (lf 106114751733905) (lf 10603479070) (lf 106114751733905) (lf 106114751733905)) (lf 14430101703) (lf 7315726437)) (node (node (lf 88521357615247) (lf 3211559) (lf 88521357615247) (lf 88521357615247)) (node (lf 66524816023607) (lf 819749693805658146) (lf 66524816023607) (lf 66524816023607)) (lf 8781650092566125265038) (lf 132507057627309))) (node (node (node (lf 10268844169) (lf 136905775308983) (lf 10268844169) (lf 10268844169)) (node (lf 12282306727) (lf 3391829) (lf 12282306727) (lf 12282306727)) (lf 95509714830349899919622172) (lf 14430036119)) (node (node (lf 97317584773257) (lf 2089087) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524510351) (lf 3539325) (lf 97318524510351) (lf 97318524510351)) (lf 70922862583869) (lf 1826911)) (node (node (lf 7969822190145161576596) (lf 3260675) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12483739827) (lf 16643981346) (lf 12483739827) (lf 12483739827)) (lf 8560262138234951729288) (lf 1958087)) (node (node (lf 53328528793629) (lf 3408175) (lf 53328528793629) (lf 53328528793629)) (node (lf 101717107974297) (lf 1116991671687872546) (lf 101717107974297) (lf 101717107974297)) (lf 62127843385361) (lf 16175194319))) (node (node (node (lf 1206988891270283277) (lf 113643749955257345633878072) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 101716705222821) (lf 3473761) (lf 101716705222821) (lf 101716705222821)) (lf 139101174472861) (lf 66526963769417)) (node (node (lf 1243039678521868309) (lf 70927023841401) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 35737416622121) (lf 116559910174766) (lf 35737416622121) (lf 35737416622121)) (lf 141300197744801) (lf 140202833862863)) (node (node (lf 18143888187405) (lf 3293455) (lf 18143888187405) (lf 18143888187405)) (node (lf 6936804533563976614036) (lf 1080943082922590224) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6241755149) (lf 66527500509225)) (node (node (lf 53330676293649) (lf 3506487) (lf 53330676293649) (lf 53330676293649)) (node (lf 136902151184537) (lf 1116998268757737506) (lf 136902151184537) (lf 136902151184537)) (lf 132505178546321) (lf 111225344864161882050265136))) (node (node (node (lf 25840603766799) (lf 140204713140411) (lf 25840603766799) (lf 25840603766799)) (node (lf 12483674283) (lf 3211631) (lf 12483674283) (lf 12483674283)) (lf 69823350956079) (lf 136904298930377)) (node (node (lf 47832447000599) (lf 70926621089889) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318524526761) (lf 13825245262) (lf 97318524526761) (lf 97318524526761)) (lf 55530505183301) (lf 106390194929471083827036192)) (node (node (lf 8117288054694580748428) (lf 3490073) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015777091751) (lf 900805692213182492) (lf 105015777091751) (lf 105015777091751)) (lf 6375989319) (lf 68727060930661)) (node (node (lf 123705863938193) (lf 3178821) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015911276715) (lf 1144037459110920226) (lf 105015911276715) (lf 105015911276715)) (lf 7852433477) (lf 68727597867109)))) (node (node (node (node (lf 1613973) (lf 69827109511223) (lf 1613973) (lf 1613973)) (node (lf 99517413531813) (lf 3440973) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860061) (lf 6376054807)) (node (node (lf 82209907356971112272592904) (lf 141304224719085) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1433647) (lf 3473785) (lf 1433647) (lf 1433647)) (lf 140200686117039) (lf 139103322218709)) (node (node (lf 84628054252196339615170568) (lf 141303956250849) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7084346957107568115856) (lf 12080021538) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 57729259970569) (lf 7852630117)) (node (node (lf 87421577519247) (lf 3424553) (lf 87421577519247) (lf 87421577519247)) (node (lf 35737953542185) (lf 94564711235618) (lf 35737953542185) (lf 35737953542185)) (lf 44535523123217) (lf 131957301805228))) (node (node (node (lf 13490135177) (lf 16577650871) (lf 13490135177) (lf 13490135177)) (node (lf 31339370061833) (lf 3539285) (lf 31339370061833) (lf 31339370061833)) (lf 106115557187741) (lf 53332287348809)) (node (node (lf 6493974569610265067656) (lf 69827243663423) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 105015105904783) (lf 3539327) (lf 105015105904783) (lf 105015105904783)) (lf 96716463925156082222497824) (lf 69825498701903)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 93089501971846011145191444) (lf 702640708988928016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 22146564172) (lf 1630375)) (node (node (lf 35736342749201) (lf 3522863) (lf 35736342749201) (lf 35736342749201)) (node (lf 136902151184567) (lf 963870381587218466) (lf 136902151184567) (lf 136902151184567)) (lf 114912858284177) (lf 132507191861423))) (node (node (node (lf 10537279629) (lf 141303956185273) (lf 10537279629) (lf 10537279629)) (node (lf 8560118009301034123428) (lf 3309923) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 139100905906333) (lf 123709622509769)) (node (node (lf 117108525703317) (lf 70927023808625) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446959) (lf 131953475846196) (lf 62126769446959) (lf 62126769446959)) (lf 106115288670369) (lf 122609976598687)) (node (node (lf 51131384602653) (lf 3440913) (lf 51131384602653) (lf 51131384602653)) (node (lf 9002857885867424645268) (lf 702645107035439128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14832771277) (lf 16712081641)) (node (node (lf 106113677910173) (lf 3440955) (lf 106113677910173) (lf 106113677910173)) (node (lf 9150449853405433594008) (lf 1008916274136809506) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 712789) (lf 141303419363505))) (node (node (node (lf 1216014782356914191) (lf 2072701) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 59926672416781) (lf 3375473) (lf 59926672416781) (lf 59926672416781)) (lf 34638576082975) (lf 9150593986187708924056)) (node (node (lf 1252047979033116695) (lf 141304359002361) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 106114751783081) (lf 15033204832) (lf 106114751783081) (lf 106114751783081)) (lf 1459221260487196741) (lf 141302345474209)) (node (node (lf 8117414157133615890572) (lf 3244315) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9076653869361651925158) (lf 1080949679992356892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6375989263) (lf 68727060930605)) (node (node (lf 123708011454617) (lf 3293509) (lf 123708011454617) (lf 123708011454617)) (node (lf 138001260109995) (lf 1135039055815114786) (lf 138001260109995) (lf 138001260109995)) (lf 14832836821) (lf 66528306044981)))) (node (node (node (node (lf 22541666230281) (lf 1684415537923153974) (lf 22541666230281) (lf 22541666230281)) (node (lf 98967590600869) (lf 3359055) (lf 98967590600869) (lf 98967590600869)) (lf 35738221912093) (lf 103367511432038939215052822)) (node (node (lf 82209907429036952849055752) (lf 139104664527069) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 34637770711055) (lf 3187075) (lf 34637770711055) (lf 34637770711055)) (lf 105015911243935) (lf 139103322218653)) (node (node (lf 101715094462601) (lf 9482770506747171700928) (lf 101715094462601) (lf 101715094462601)) (node (lf 8855301943827497287824) (lf 13422362658) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 99135754491495030974873608) (lf 7852564517)) (node (node (lf 8191075032088930599054) (lf 3244331) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 66524279119913) (lf 819750793317302306) (lf 66524279119913) (lf 66524279119913)) (lf 53331750395977) (lf 69826572574767))) (node (node (node (lf 110512261177481) (lf 66528440393817) (lf 110512261177481) (lf 110512261177481)) (node (lf 89462576903014139050622984) (lf 3539287) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 103916399599773) (lf 48934106505241)) (node (node (lf 7674638256168252850312) (lf 115457138711701987074490430) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8781505959783715651726) (lf 10201366552) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 96718788228421268019740704) (lf 52232641437727)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568025196665124454420) (lf 810727101253828624) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 5436448837) (lf 62129454227529)) (node (node (lf 35736342732825) (lf 3424565) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703145) (lf 1116992771199516706) (lf 106115288703145) (lf 106115288703145)) (lf 123709085556937) (lf 140203773255855))) (node (node (node (lf 112710479126669) (lf 9445854497302812229816) (lf 112710479126669) (lf 112710479126669)) (node (lf 8560118009301034107016) (lf 3506533) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356244535) (lf 119311441666201)) (node (node (lf 12147990677) (lf 70927023743041) (lf 12147990677) (lf 12147990677)) (node (lf 62125695672361) (lf 12483067962) (lf 62125695672361) (lf 62125695672361)) (lf 7121298999747529801888) (lf 1144037465621446814)) (node (node (lf 85835946946058649289785356) (lf 3178773) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 34638307581975) (lf 810731499300339736) (lf 34638307581975) (lf 34638307581975)) (lf 15906480325) (lf 16712016041)) (node (node (lf 123705863954585) (lf 3350935) (lf 123705863954585) (lf 123705863954585)) (node (lf 1531963) (lf 1135017065582231586) (lf 1531963) (lf 1531963)) (lf 1744981) (lf 141303419117745))) (node (node (node (lf 113811198713999) (lf 68727329366077) (lf 113811198713999) (lf 113811198713999)) (node (lf 90673421184014633310388236) (lf 3482023) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 69823216672815) (lf 53332555767837)) (node (node (lf 118209782210711) (lf 141304358969585) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607919) (lf 16912449636) (lf 132504104607919) (lf 132504104607919)) (lf 14295867589) (lf 9445746397716005191888)) (node (node (lf 52231030431771) (lf 3490077) (lf 52231030431771) (lf 52231030431771)) (node (lf 9076653868811560468630) (lf 810740295393411106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14966989007) (lf 59930162339885)) (node (node (lf 8265006124671624773776) (lf 3260743) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9224227824150620029082) (lf 1144052852273938466) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14832804037) (lf 68727329169461))))) (node (node (node (node (node (lf 1220745) (lf 139104664330421) (lf 1220745) (lf 1220745)) (node (lf 417827) (lf 3457353) (lf 417827) (lf 417827)) (lf 35738222026797) (lf 1761367)) (node (node (lf 113261375897743) (lf 114852565098911132447113276) (lf 113261375897743) (lf 113261375897743)) (node (lf 130304812884133) (lf 3252619) (lf 130304812884133) (lf 130304812884133)) (lf 106115691405487) (lf 51132995575837)) (node (node (lf 1253401) (lf 141304358772929) (lf 1253401) (lf 1253401)) (node (lf 106114751766673) (lf 9663954960) (lf 106114751766673) (lf 106114751766673)) (lf 118211393167559) (lf 9445746396616225063072)) (node (node (lf 86441664369572614550798358) (lf 3522847) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279136309) (lf 1144006672784883746) (lf 66524279136309) (lf 66524279136309)) (lf 16040845519) (lf 13429788191944442740780))) (node (node (node (lf 1188989885655154697) (lf 140204444672183) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1324087980348203042) (lf 3162451) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 68723570810909) (lf 16577716439)) (node (node (lf 114909770817679) (lf 9445872513899808129212) (lf 114909770817679) (lf 114909770817679)) (node (lf 91277957943850287122169870) (lf 3441021) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 140200551768223) (lf 1135030266232471756)) (node (node (lf 119309428007049) (lf 3162371) (lf 119309428007049) (lf 119309428007049)) (node (lf 102816619602099) (lf 15033172002) (lf 102816619602099) (lf 102816619602099)) (lf 8560262142083443769540) (lf 1908935)) (node (node (lf 18144022470681) (lf 3506477) (lf 18144022470681) (lf 18144022470681)) (node (lf 66524279021593) (lf 900818886352863266) (lf 66524279021593) (lf 66524279021593)) (lf 62127843418129) (lf 1648379043718479918))) (node (node (node (lf 42333143965709) (lf 113643749955258445950812216) (lf 42333143965709) (lf 42333143965709)) (node (lf 89464347826477860678565896) (lf 3375457) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 139101174472885) (lf 66526426865737)) (node (node (lf 46732801155093) (lf 9445881518900173848766) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622125) (lf 11275108392) (lf 35737416622125) (lf 35737416622125)) (lf 106115691389089) (lf 123710025162959)) (node (node (lf 15944730714125) (lf 3244301) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916265447573) (lf 963849490866126864) (lf 103916265447573) (lf 103916265447573)) (lf 7315497029) (lf 66528037642313)) (node (node (lf 35736342700049) (lf 3408183) (lf 35736342700049) (lf 35736342700049)) (node (lf 136901614280857) (lf 963875879145439266) (lf 136901614280857) (lf 136901614280857)) (lf 132505178579089) (lf 62129454063665))) (node (node (node (lf 112711552966797) (lf 69827377979451) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 3342697) (lf 102816082665643) (lf 102816082665643)) (lf 35738356211743) (lf 136903762026697)) (node (node (lf 1237015) (lf 70926889525345) (lf 1237015) (lf 1237015)) (node (lf 62126769446953) (lf 13422592072) (lf 62126769446953) (lf 62126769446953)) (lf 9445602263833815416992) (lf 106389051217826615441096736)) (node (node (lf 121506572230797) (lf 3408153) (lf 121506572230797) (lf 121506572230797)) (node (lf 93696104730989123407855638) (lf 756690501989842972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6376005711) (lf 136904835670185)) (node (node (lf 106113677893785) (lf 3506497) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399648939) (lf 123152013983778) (lf 103916399648939) (lf 103916399648939)) (lf 6241820741) (lf 9445818464106941382832)))) (node (node (node (node (lf 1351821) (lf 138554908508340) (lf 1351821) (lf 1351821)) (node (lf 55528894308389) (lf 3244363) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504349) (lf 5973401623)) (node (node (lf 26940249612301) (lf 139105067245757) (lf 26940249612301) (lf 26940249612301)) (node (lf 8707709976289488486540) (lf 3408249) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 106115691372703) (lf 12839492374438441746460)) (node (node (lf 84626873552489231146975240) (lf 141304224686305) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132504104607913) (lf 11274616866) (lf 132504104607913) (lf 132504104607913)) (lf 117661570236615) (lf 7852597349)) (node (node (lf 105014166282395) (lf 3309863) (lf 105014166282395) (lf 105014166282395)) (node (lf 31339772715033) (lf 864785690750451746) (lf 31339772715033) (lf 31339772715033)) (lf 1712209) (lf 139104127393965))) (node (node (node (lf 11342585993) (lf 17114783959) (lf 11342585993) (lf 11342585993)) (node (lf 12282355879) (lf 3424597) (lf 12282355879) (lf 12282355879)) (lf 95509714816837451367415836) (lf 16577650839)) (node (node (lf 114909770817673) (lf 70927023792223) (lf 114909770817673) (lf 114909770817673)) (node (lf 97318524477583) (lf 3359103) (lf 97318524477583) (lf 97318524477583)) (lf 35738356228129) (lf 53332690001999)) (node (node (lf 7969822186296669536392) (lf 3293443) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 16912449570) (lf 1482805) (lf 1482805)) (lf 8560262142083443769480) (lf 1958055)) (node (node (lf 18144022437905) (lf 3440943) (lf 18144022437905) (lf 18144022437905)) (node (lf 136901614297269) (lf 864791188308672546) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192721) (lf 16175194287))) (node (node (node (lf 1207006483456327693) (lf 136905775554745) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 128104984289445) (lf 3490145) (lf 128104984289445) (lf 128104984289445)) (lf 103915996946589) (lf 53332287234073)) (node (node (lf 1243039680132513813) (lf 70927023841393) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 26941189333009) (lf 11677761582) (lf 26941189333009) (lf 26941189333009)) (lf 141300197728441) (lf 123710025097375)) (node (node (lf 33537319477269) (lf 3326223) (lf 33537319477269) (lf 33537319477269)) (node (lf 9002857885867424759956) (lf 1116971880478425104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7315496973) (lf 13282196226605860028488)) (node (node (lf 87045020344130017658339344) (lf 3522871) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614182553) (lf 1135012667535654946) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353681) (lf 111225898279995991998988336))) (node (node (node (lf 43432789811215) (lf 17047716091) (lf 43432789811215) (lf 43432789811215)) (node (lf 1417261) (lf 3244399) (lf 1417261) (lf 1417261)) (lf 69823350956063) (lf 123709622395033)) (node (node (lf 47832447049751) (lf 70926621089857) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751783085) (lf 14227898452) (lf 106114751783085) (lf 106114751783085)) (lf 55531042054213) (lf 106390194929469984315408416)) (node (node (lf 8117414157133615939732) (lf 3522841) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 135802505339063) (lf 963856087935893532) (lf 135802505339063) (lf 135802505339063)) (lf 7449731143) (lf 62129722662989)) (node (node (lf 123708011454621) (lf 3195205) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911276699) (lf 131948912345122) (lf 105015911276699) (lf 105015911276699)) (lf 5704818709) (lf 68727597867093)))) (node (node (node (node (lf 1613989) (lf 66528440148023) (lf 1613989) (lf 1613989)) (node (lf 11611218085) (lf 3457357) (lf 11611218085) (lf 11611218085)) (lf 35738221977645) (lf 7986667591)) (node (node (lf 82209907429028706310520840) (lf 141304224719069) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 26941189316623) (lf 3506553) (lf 26941189316623) (lf 26941189316623)) (lf 140200686117023) (lf 123709890928797)) (node (node (lf 84628054252200188107210760) (lf 141303956250817) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855301943827497320616) (lf 12214255650) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 57729796874249) (lf 7315693637)) (node (node (lf 122606218043535) (lf 3457321) (lf 122606218043535) (lf 122606218043535)) (node (lf 35737953542169) (lf 1080958476085461026) (lf 35737953542169) (lf 35737953542169)) (lf 62128917192783) (lf 138554371571884))) (node (node (node (lf 13490266249) (lf 1144050661371592886) (lf 13490266249) (lf 13490266249)) (node (lf 57728186064937) (lf 3359063) (lf 57728186064937) (lf 57728186064937)) (lf 139101174472891) (lf 66526963769431)) (node (node (lf 7674566190327676371080) (lf 69826975096895) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7010555477762724118670) (lf 117657408552976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 96718788228421268288241712) (lf 53332689936415)) (node (node (lf 32437673631771) (lf 3482023) (lf 32437673631771) (lf 32437673631771)) (node (lf 93091568025198314593337380) (lf 756683904920076304) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1695949) (lf 1108016365787725990)) (node (node (lf 53328528793617) (lf 3277107) (lf 53328528793617) (lf 53328528793617)) (node (lf 101717107875993) (lf 1008906378532012066) (lf 101717107875993) (lf 101717107875993)) (lf 132506252353743) (lf 17114718415))) (node (node (node (lf 11611021453) (lf 141303956054201) (lf 11611021453) (lf 11611021453)) (node (lf 8560081976655523119240) (lf 3391845) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7084401006900703232156) (lf 136904298930391)) (node (node (lf 12147957909) (lf 70927023808609) (lf 12147957909) (lf 12147957909)) (node (lf 62125695688721) (lf 138550545711156) (lf 62125695688721) (lf 62125695688721)) (lf 141300197695665) (lf 140202699579551)) (node (node (lf 33537050976269) (lf 3457297) (lf 33537050976269) (lf 33537050976269)) (node (lf 1499191) (lf 756688302966587416) (lf 1499191) (lf 1499191)) (lf 15906513101) (lf 16175145161)) (node (node (lf 123705863954589) (lf 3178813) (lf 123705863954589) (lf 123705863954589)) (node (lf 9150418326558640242840) (lf 109957874253858) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 22683500628) (lf 132507057856721))) (node (node (node (lf 1216014783430770703) (lf 68727732084797) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 59927477723149) (lf 3408241) (lf 59927477723149) (lf 59927477723149)) (lf 69823216705583) (lf 1810525)) (node (node (lf 100615985504407) (lf 141304359002353) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524493969) (lf 139653010145376) (lf 97318524493969) (lf 97318524493969)) (lf 117111747322053) (lf 141302345441489)) (node (node (lf 1302559) (lf 3391773) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925142) (lf 1116978477548191772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449731087) (lf 62129722466349)) (node (node (lf 123708011454609) (lf 3342661) (lf 123708011454609) (lf 123708011454609)) (node (lf 138001260109979) (lf 1144046255204073506) (lf 138001260109979) (lf 138001260109979)) (lf 14564368581) (lf 66528305913909)))) (node (node (node (node (lf 40133852274697) (lf 1684412239320891446) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 3440975) (lf 1368103) (lf 1368103)) (lf 68723839311917) (lf 14967054551)) (node (node (lf 97316511015053) (lf 139104127525053) (lf 97316511015053) (lf 97316511015053)) (node (lf 61027123585039) (lf 3219847) (lf 61027123585039) (lf 61027123585039)) (lf 140200551866527) (lf 139103053717709)) (node (node (lf 101715631349909) (lf 9482770506747171569856) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827363070096) (lf 13690830882) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 99135754527523827993837576) (lf 6778560549)) (node (node (lf 8191210140627843104918) (lf 3375405) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279119897) (lf 900815587817930786) (lf 66524279119897) (lf 66524279119897)) (lf 62127843418185) (lf 62129856700463))) (node (node (node (lf 110512261243017) (lf 70926621122665) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582308) (lf 3178845) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 139100906021037) (lf 66526426882073)) (node (node (lf 7674638256168252833928) (lf 9445881521099734106334) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8781505959783715618958) (lf 116558702215196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 96718788228420168508112928) (lf 69825364418591)) (node (node (lf 10604478619) (lf 3178761) (lf 10604478619) (lf 10604478619)) (node (lf 93091568025198314593222676) (lf 819734300642787344) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6241787981) (lf 62129454227497)) (node (node (lf 53328528777241) (lf 3473717) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288703129) (lf 1135007169977434146) (lf 106115288703129) (lf 106115288703129)) (lf 132505178579145) (lf 1144046262788145326))) (node (node (node (lf 112711552868493) (lf 9187586568371679461560) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 3539301) (lf 1400875) (lf 1400875)) (lf 35738356244527) (lf 136903762043033)) (node (node (lf 14295474325) (lf 70927023611969) (lf 14295474325) (lf 14295474325)) (node (lf 35737416605713) (lf 139650460008506) (lf 35737416605713) (lf 35737416605713)) (lf 9445602264933595545776) (lf 1144036915261587614)) (node (node (lf 85837127537679366701088780) (lf 3277077) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 65425170161703) (lf 864774695634092056) (lf 65425170161703) (lf 65425170161703)) (lf 15906611405) (lf 15638012073)) (node (node (lf 106113677910161) (lf 3375425) (lf 106113677910161) (lf 106113677910161)) (node (lf 34638576115755) (lf 1144024264971190306) (lf 34638576115755) (lf 34638576115755)) (lf 6241853525) (lf 9445818464107210014928))) (node (node (node (lf 113811198828687) (lf 114852675792889672658419804) (lf 113811198828687) (lf 113811198828687)) (node (lf 90673421238057828838834188) (lf 3506545) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 69823216672799) (lf 68725987057741)) (node (node (lf 100066162573463) (lf 141304358969569) (lf 100066162573463) (lf 100066162573463)) (node (lf 132503030849681) (lf 17046683748) (lf 132503030849681) (lf 132503030849681)) (lf 116561924391109) (lf 8302034753247350751392)) (node (node (lf 34636696838159) (lf 3522845) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515577) (lf 819747494782369826) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 68726792233005)) (node (node (lf 8265006124671624741008) (lf 3342663) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9224227824150619963546) (lf 16443482325) (lf 64328208916533))))) (node (node (node (node (node (lf 1351817) (lf 138555110105300) (lf 1351817) (lf 1351817)) (node (lf 1351717) (lf 3490121) (lf 1351717) (lf 1351717)) (lf 35738222026781) (lf 6376071255)) (node (node (lf 1187857) (lf 114852675792886373586534460) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 3277175) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 106115691405471) (lf 68725718556701)) (node (node (lf 31338296188949) (lf 141304224751857) (lf 31338296188949) (lf 31338296188949)) (node (lf 132504104607917) (lf 10200825880) (lf 132504104607917) (lf 132504104607917)) (lf 13893181639) (lf 827427)) (node (node (lf 86441664369572614550798350) (lf 3211553) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 35737953558569) (lf 783720896249823266) (lf 35737953558569) (lf 35737953558569)) (lf 14966972559) (lf 139104396091597))) (node (node (node (lf 1188989886728896521) (lf 16712130775) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 100617059377319) (lf 3227987) (lf 100617059377319) (lf 100617059377319)) (lf 68723570745373) (lf 14967038103)) (node (node (lf 114910844559503) (lf 9335178535360133824700) (lf 114910844559503) (lf 114910844559503)) (node (lf 91277957943850287122137102) (lf 3473789) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 7084410014100092207262) (lf 1008927826794610844)) (node (node (lf 6789122479188201341064) (lf 3195139) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12215287987) (lf 819234) (lf 12215287987) (lf 12215287987)) (lf 7969930299079227113608) (lf 1908903)) (node (node (lf 18144022470673) (lf 3522861) (lf 18144022470673) (lf 18144022470673)) (node (lf 106115288719541) (lf 98962757812258) (lf 106115288719541) (lf 106115288719541)) (lf 62128917192777) (lf 1648386740299874350))) (node (node (node (lf 42334217707533) (lf 113643491687329514818043960) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318121824421) (lf 3408225) (lf 97318121824421) (lf 97318121824421)) (lf 106115557073053) (lf 48933972287513)) (node (node (lf 46732801187861) (lf 9408965512754617893054) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941189365777) (lf 116559775957036) (lf 26941189365777) (lf 26941189365777)) (lf 106115691323553) (lf 140202833862871)) (node (node (lf 51129237069845) (lf 3326221) (lf 51129237069845) (lf 51129237069845)) (node (lf 134702591025317) (lf 1008885487810920464) (lf 134702591025317) (lf 134702591025317)) (lf 5167947789) (lf 66528037642281)) (node (node (lf 53328528744465) (lf 3424567) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115288604825) (lf 1008911876090232866) (lf 106115288604825) (lf 106115288604825)) (lf 132506252353737) (lf 111225898279995991999184976))) (node (node (node (lf 918828892453732493) (lf 207816020156474) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11678351531) (lf 3178861) (lf 11678351531) (lf 11678351531)) (lf 69823350956087) (lf 119311307448473)) (node (node (lf 30238650343447) (lf 70926889525313) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695639569) (lf 117661435084876) (lf 62125695639569) (lf 62125695639569)) (lf 1613893) (lf 106390194929471084095537184)) (node (node (lf 121508719730843) (lf 3424537) (lf 121508719730843) (lf 121508719730843)) (node (lf 93696104703966975552176150) (lf 819740897712554012) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7449747535) (lf 1117024664621220008)) (node (node (lf 123705863938201) (lf 3522881) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399648923) (lf 1080987063388209186) (lf 103916399648923) (lf 103916399648923)) (lf 7852499029) (lf 9445818463007429755056)))) (node (node (node (node (lf 1613965) (lf 2023543) (lf 1613965) (lf 1613965)) (node (lf 55528894341157) (lf 3342667) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860085) (lf 6376054855)) (node (node (lf 44533509398537) (lf 139105067180253) (lf 44533509398537) (lf 44533509398537)) (node (lf 8707709974640019669132) (lf 3424633) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 140200686117047) (lf 12839492372788570325020)) (node (node (lf 84628054144109948558278664) (lf 141304224686273) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132503030800529) (lf 11543085090) (lf 132503030800529) (lf 132503030800529)) (lf 1646665) (lf 7047258181)) (node (node (lf 88521357582479) (lf 3375401) (lf 88521357582479) (lf 88521357582479)) (node (lf 66524279136297) (lf 900814488306286626) (lf 66524279136297) (lf 66524279136297)) (lf 53331750412361) (lf 138554573168844))) (node (node (node (lf 13490069641) (lf 17114783927) (lf 13490069641) (lf 13490069641)) (node (lf 100067236446375) (lf 3473749) (lf 100067236446375) (lf 100067236446375)) (lf 106115557187765) (lf 9076798002144061472918)) (node (node (lf 114910844559497) (lf 70927023726655) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015240155279) (lf 3383707) (lf 105015240155279) (lf 105015240155279)) (lf 70922862583841) (lf 69825498701911)) (node (node (lf 7969822190145161576584) (lf 3326211) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 17046683682) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443753096) (lf 2023623)) (node (node (lf 35736342749209) (lf 3457327) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719529) (lf 900819985864507426) (lf 106115288719529) (lf 106115288719529)) (lf 123709085573321) (lf 140203907735759))) (node (node (node (lf 1207006484530069517) (lf 141303956300009) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 101716705222793) (lf 3514795) (lf 101716705222793) (lf 101716705222793)) (lf 139100905971885) (lf 66526963769369)) (node (node (lf 10537345173) (lf 70927023841377) (lf 10537345173) (lf 10537345173)) (node (lf 62125695688745) (lf 131953073193006) (lf 62125695688745) (lf 62125695688745)) (lf 141300197728433) (lf 140202833862815)) (node (node (lf 51129505521685) (lf 3375377) (lf 51129505521685) (lf 51129505521685)) (node (lf 9002839869819446395028) (lf 1134986279256342544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 100344827939109294114897932) (lf 13282196226605860028456)) (node (node (lf 88521357631641) (lf 3359035) (lf 88521357631641) (lf 88521357631641)) (node (lf 7084382990303170461848) (lf 918844280247222306) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8855446076609906933904) (lf 111225898279995991730552880))) (node (node (node (lf 43433863553039) (lf 16913490106) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941055082509) (lf 3285391) (lf 26941055082509) (lf 26941055082509)) (lf 34638576148527) (lf 136904298930329)) (node (node (lf 1252047977422454807) (lf 70926620958785) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 97318524526737) (lf 123159664394326) (lf 97318524526737) (lf 97318524526737)) (lf 55531042086981) (lf 123710025212065)) (node (node (lf 8117414157133615939724) (lf 3162395) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015642841239) (lf 1008892084880687132) (lf 105015642841239) (lf 105015642841239)) (lf 5302181903) (lf 62129722662957)) (node (node (lf 106113677861009) (lf 3227973) (lf 106113677861009) (lf 106113677861009)) (node (lf 105015911211163) (lf 139646433263650) (lf 105015911211163) (lf 105015911211163)) (lf 7852433429) (lf 68727597867061)))) (node (node (node (node (lf 882795696851353736) (lf 69826975031351) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 12148088997) (lf 3490125) (lf 12148088997) (lf 12148088997)) (lf 35738221977629) (lf 5839052823)) (node (node (lf 82209907429036952849072140) (lf 141304224653533) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 61026184060967) (lf 3539321) (lf 61026184060967) (lf 61026184060967)) (lf 105015911309471) (lf 139103322218701)) (node (node (lf 84628054252200188107194376) (lf 141303956119745) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855234388183685070992) (lf 12482723874) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 99135754527527676485877828) (lf 7315693605)) (node (node (lf 122608365592719) (lf 3506473) (lf 122608365592719) (lf 122608365592719)) (node (lf 66524816023605) (lf 1116987273641295906) (lf 66524816023605) (lf 66524816023605)) (lf 53331750412305) (lf 1957999))) (node (node (node (lf 92919001391241) (lf 2039929) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128457) (lf 3424599) (lf 57727649128457) (lf 57727649128457)) (lf 103916399665325) (lf 53332287348761)) (node (node (lf 7674638247921714299016) (lf 115457138711704186634616894) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8781505959783715651750) (lf 9664495632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 96718788228421268288241696) (lf 69825498701855)) (node (node (lf 155035032059931) (lf 3514795) (lf 155035032059931) (lf 155035032059931)) (node (lf 93091568025198314593337364) (lf 774698303697993744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1687756) (lf 1908841)) (node (node (lf 53330676293663) (lf 3375413) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614297257) (lf 100062269456418) (lf 136901614297257) (lf 136901614297257)) (lf 123709085573265) (lf 17114718383))) (node (node (node (lf 13758505101) (lf 9445854497302812360920) (lf 13758505101) (lf 13758505101)) (node (lf 8560118005452542083208) (lf 3424613) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9298023808193998979228) (lf 123709622509721)) (node (node (lf 14295441557) (lf 70927023808577) (lf 14295441557) (lf 14295441557)) (node (lf 35737416605737) (lf 12214632502) (lf 35737416605737) (lf 35737416605737)) (lf 141300197695649) (lf 140202699514015)) (node (node (lf 51129237020685) (lf 3490065) (lf 51129237020685) (lf 51129237020685)) (node (lf 65424633258023) (lf 774702701744504856) (lf 65424633258023) (lf 65424633258023)) (lf 14027432077) (lf 16175145129)) (node (node (lf 88521357598865) (lf 3244349) (lf 88521357598865) (lf 88521357598865)) (node (lf 9150449853405433495704) (lf 1080973869248479266) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1761493) (lf 141303419347121))) (node (node (node (lf 96217938927759) (lf 70926889492541) (lf 96217938927759) (lf 96217938927759)) (node (lf 90671650296583557193433100) (lf 3441009) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 69823216705567) (lf 53332555767885)) (node (node (lf 118208171548823) (lf 141304359002337) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849705) (lf 16107044964) (lf 132503030849705) (lf 132503030849705)) (lf 13758963909) (lf 141302345441441)) (node (node (lf 52231030448159) (lf 3440925) (lf 52231030448159) (lf 52231030448159)) (node (lf 9076626847213796245654) (lf 1134992876326109212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 100949364644900102929432590) (lf 68726792429645)) (node (node (lf 8264866511433774596240) (lf 3162439) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 138001260044443) (lf 1135043453861691426) (lf 138001260044443) (lf 138001260044443)) (lf 16443449557) (lf 68727329300565)))) (node (node (node (node (lf 40134926016521) (lf 1684415537855774774) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239724216359) (lf 3457359) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311901) (lf 14564384967)) (node (node (lf 88520417992841) (lf 9445872513900345131228) (lf 88520417992841) (lf 88520417992841)) (node (lf 91276186993368266130636814) (lf 3244411) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 105015642808479) (lf 121510330736797)) (node (node (lf 119309428007061) (lf 9482770506746634698944) (lf 119309428007061) (lf 119309428007061)) (node (lf 32439284441139) (lf 13825064994) (lf 32439284441139) (lf 32439284441139)) (lf 99135754527527676485877768) (lf 107598678076773038304034852)) (node (node (lf 8191210140627843104910) (lf 3391789) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35737953443865) (lf 95664222879778) (lf 35737953443865) (lf 35737953443865)) (lf 44535388905489) (lf 69826438094895))) (node (node (node (lf 900812294652559497) (lf 70926621024313) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 89464347790445215167578120) (lf 3277149) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 139100906021021) (lf 53332287332425)) (node (node (lf 1220629) (lf 9445881521099734106302) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 10469802012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 106115691421881) (lf 69825364353055)) (node (node (lf 12483526811) (lf 3326217) (lf 12483526811) (lf 12483526811)) (node (lf 134702859460787) (lf 864770297587580944) (lf 134702859460787) (lf 134702859460787)) (lf 7315529805) (lf 66527500738633)) (node (node (lf 35736342732817) (lf 3506485) (lf 35736342732817) (lf 35736342732817)) (node (lf 136902151184565) (lf 1144014369366392866) (lf 136902151184565) (lf 136902151184565)) (lf 114912724066449) (lf 1974385))) (node (node (node (lf 11611119757) (lf 9445854497302006923448) (lf 11611119757) (lf 11611119757)) (node (lf 32438747504683) (lf 3178857) (lf 32438747504683) (lf 32438747504683)) (lf 35738356244511) (lf 123709622493385)) (node (node (lf 117110136348821) (lf 70926889590897) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446957) (lf 12885721152) (lf 62126769446957) (lf 62126769446957)) (lf 9445602264933595545760) (lf 1843297)) (node (node (lf 85837127663781805736280076) (lf 3211543) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 65425170161687) (lf 900803493189926936) (lf 65425170161687) (lf 65425170161687)) (lf 8707854109071898083468) (lf 136905372803273)) (node (node (lf 123705863954577) (lf 3408193) (lf 123705863954577) (lf 123705863954577)) (node (lf 67624193450027) (lf 1080976068271767586) (lf 67624193450027) (lf 67624193450027)) (lf 5973385285) (lf 9445818464107210014896))) (node (node (node (lf 95668115996815) (lf 114852675792889672658419772) (lf 95668115996815) (lf 95668115996815)) (node (lf 90673421238059478307602444) (lf 3539313) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 69823216607263) (lf 53332555702301)) (node (node (lf 117658348617879) (lf 141304358969537) (lf 117658348617879) (lf 117658348617879)) (node (lf 106114751766697) (lf 783720899873718316) (lf 106114751766697) (lf 106114751766697)) (lf 1630279) (lf 9445746397716005191840)) (node (node (lf 52228882882575) (lf 3359007) (lf 52228882882575) (lf 52228882882575)) (node (lf 35737953558581) (lf 900812289282998306) (lf 35737953558581) (lf 35737953558581)) (lf 14027448463) (lf 13429788193594314358860)) (node (node (lf 303139) (lf 3375433) (lf 303139) (lf 303139)) (lf 9224227823600260169882) (lf 16443416773) (lf 139104933028053))))))
set_option maxRecDepth 524288 in
private def p57462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x386e6e0829e9c3323243754e17862216e405d4e1587d60caa709c6030c221fa44204df780ae07bc6fb4e118f16157a707c3cd02593836008825a9c1702d405e82fd0109382634c8ccc9c0f1ffc3014e058ed2157a4efc9df0979380e07c812c9c0331d44254dff8a1214a2498c93113720cf26fec72704a137ee31180fe9bf3122c1bc4df7816a02f417c80849beb267c13d4df394aa1c7a6f8c7b30fc935e60f38d789bdf1aac2c54ded842a09526f5c90d0f2937a648c87e492ff25fc6f3caaf1489379606b85d89bc70fc41954de184f61f444cfc99f1bbf2a8c53a4ddd89f217626edc0f90c5d376662c84bc9baf106c6eac4bd18b209da6e9c219002d374631a86ea9b9f0ec40814dcd92321c0a6e5c6ab118937265458dc7955e270a6e2c4831b870c941b94dc19a8a263a4d4c9a9155e26726dfc45909bd36f628185169b7717fc27e4c839906025a6dcc9bb1b6f2a444d04db583d233aa6d9c5170bd613ca6d8c5f70bb1260e49b8982945724c451585f09b5f02ec2ab80b29b5b24e454b4dab8c8a212a6d4c1f50b6e02ea6d3c65d1b4b19a42ec4da3879a04ba6d0c469053d367e2ec86571b3b1b1c37d4d9b89ee14ba6ccc78718c525ee49b897a9b2f34642974d95861e1f9a6c9c05703e2170c05e4d91995a12da6c7c84b1a4a1bb26c6cd670fa1089e11382509b17033c00b4d89889605ca6c3c8491b0b25ac5278a949b07015c2e18d8183ea35fe18580bc9afb255c5278a7c9af7345c25b4d79824e04c43118cf6930326046bbca91138d35d668c8d738a0e14b26b8c5b703ea01ec05d4d6f926e255a6b6c353069e10bc1954d6b94fe1f3a4fbca9b13ed35a60298cea9acf33b453b4d65854635144a74d63830232d44b14d618a5615e42974d5f91de212a6aec7cf1ab735444f14d5980f602da6abc6ed1aab1f446a9ca4b1aa329ec53c4d4f876e08ac3ad82569a9b0c2c1d782509a9701ec3dc858a9a93190447586ed0bce212a4d7c935135d351e5458d45955e26a26a1c48f06f12ace49c8ab299f733ec25d4d3983de34e26a0c1ef197534fe23983e09a7b23bc23484ba9a7707cc69cc3b1025d34de46f87ed1095349e2d388eb1a4e1baa69ac0b70b121f82699c48f118934c606387f51a5f19ec696c84b0be234ae5468aa3145534a635b86ea9a4f2124692cced1491348e443884b1a432a8468fcaa31519347647c84451151346e218826a9a33194c32f85d89a2f24e44f34d1590020d4a689c8eb0fa1344632d86670bb1343e1de81309a1b24e44d94d0b8fa229fe49c8a7e9a1311041a94d07908617844244d058a4e1c942974d0399da254a680c7f5109533fe2328cfd91e212ea67dc93713c933463c386a319a133e632b8cf78cc6176267ac5ef109533ce3768cf193ca33be5278a4c99db2a445474cb7935e32dc25d4ceb816615fc05e4cab897632ac4e14ce9877a315e0988623024d25d662b8974997307c465c4ce181b23382673c7cf19cb26a4671caaf14e533861e28130981b30344ca4cdf8a1233762928cdb801214b266cc52119af1f4466aca0319a72a4453b4cd188a220044544ccf8e0e2b0a666c1eb0b861c12665c1d519931b3c37f4cc7861a0962662c48d06f1330e24282ed04ca0ada660c9050d8e1bfa65fc45d04be0a7a65ec05f089a0a1a65dc65d079604ba65cc663025125564aa8cb794f6278a65acaaf12fd32ce33086550bb132c632c86650bb132be28286590a4932b64bf8cab955e2772654c16b02e610cc0a04ca790421d6442f4ca5867a277e4ef8ca3954626e2650c97f155e253a64fc803122e198442d4c9d8b861a443308704993730f40494091812215a404d4c9983da05ca64bc6910cbe180a64ac6ad0b2e324e3758c4b0131324633380330a5d323e10b802d002d323628085930a2d311e62385d899172654644ca7b1525321e1728c0298271e346094c8585ba026c13f8c8392a23206551899e98ff28d430d4c7d9022212263dc22b04b131e61c58c77902a212263acc4f151d31ce4248c718c362a2c5578a3498df08ac12b4c6d84520952635c51d18d3265c503ca4f140d30be61788ba98cf24e45284c658606084c1484c638f5223d43ee4c618dd6312c04b4c5f94f6255262ec64b0b1e148262dc7570f5a0bdc3f04c01858a300425c8c59933e315e55189de98ab22a444f87dd08721ea44384c53888a243c4544c518976264c627ca9113c1313660e86ea9897255453d8a4a8acb1b9c2b286ec98930c4460b4c478fe2175c3838b20988b278425e4c438f0e0c246094c2b861e30aa619c78701b61a8c61980150abd310604c8c3d0a3530fe28487550b7a13dc29480030abd30f65018c3b9522254a61cc953186f2a444c94c35954625d2619c4511152229c1a8817111ea0fd443849cf955e273a618c8b9185f2914616caaf1559268e49a89a298571d5c10b802d18530954613c72d0fc130963738c2392ce2a445244c2183ae021260fc521183b292460dca911405306606a821706a5305e222890f0f0e22a42a98c158fce1c843f14c1380c60864227829098231e341484c0f940a303653d896898170ae415e8c09890a09a2603c2190521301616f8c038fa2159c3e44c01880a097c13c4bff85ea0ada581c2d316031e743e74aff96020b7c1698afe96032c0c1648b0097fb0c0410a80550521) (q (ReplayFast.packedGroup 6 0x9647c8c00704a53e3e414885e9f1b0c3c12c872d0fc93e2e2908f8798d208fa7bdcf7b14713e0610982529e8320a41158376954f23a47a04a15910e153c50a8aa69cdf1c7c7378a009ef73d9c7bd870706fa3e041d0839f1f0e3dbc5834f8986121e527c3c70716553e0e32d803302593e0638385371f063e04595870707162c527c2c65b19bd3e0638387ab0a1620cc7c087349f071c1c29b87ab0a160df44138f6f0e6a3e0c583870707122c527c1c7071f0308ac5864cbd843232f27bfc8331efb08ac39a4f7b9ece1c1c58c4f798c3a162a7bbc65702553dce135828e9ee32a8c508854e9edf209c7b44f679ece2b7c1be8f6f1ee22b5c1158f7315f20e8c1cb8f7595762b440188f6c9ee72c9c7b78f7115ae08ac7b98aeb1472080c100837d10be18c4311865d0caa196430f837915762bcc572873508b20e540e4858f0f2e1ea43d68ad115fa2b3410b88dd0d66094c37582c11a1b294468682a09ee328e41be8f709ee728e41be87ab0a163dbc39a822b15ae3dc61c4838b15763da457c4f6f9472209c4198af907162b5a7b6c21704ad3dae415885e9ecf3d9c57c8ac507422b7a7b4c65d10bd3d9e51c837d104e2b7c42f865d1ecb2aec1cf8ac49473176c2ec461b9472186a7b1c6af185e1baa7b0c07103113d7e03c8eac938f271c54889ac94f3073c53c4ebb8f663aea7aecc4b0135379e53e8611149b293c52686ea946b186c3758de714693d6e0db8ef10dd53d6606081609eaf0b4c25d4f558a7a1baa733c07b1d5928de03782d50aee399c3e74a1d8c3615dc50e8a369b9337244244f538afa14da7a8cdc906c53d3e0f48ee09e9b23bc4244f4b8a3a14ec28f4f498ee219f46ab4f479aa61bb250eca91143939fe73f851e9e8b03d40934f4385ae107425e4f418cfa1ddc77c86ec94f303440934935926a29e43e84f3f8ede105479ec7d11ab612d24e1c2f513853cee25e8d5b0f993ce62de85b10a6d30062028c009e6f015405b4f3583960b8c799c6eb19e212ea798c1c3082e35ec3754f2f8f3a2c0c796c70b0f99270e03b80b29277100c18f84b513ba24ec4e183610c320d8a67dca4d05a233ea6bdcd7b14a13cae62c827e9e530914793cc0d022d3b7e20b80c11dbd3c9635686ea9e4719fc3764f218b72171429b4f1f99e212f278ece4f04753c6e08a8a979de60d8249cca97066a24e44e04f19902a3c5e424870d10893c3e3a08f0e9e2b359c3e34f138e262102788c2c10f993c3e3f9839b10953c3602182769e170c7c1c28815066a26e44224f09910e3c1e7348a469e0b3b540894f03837a1a043734f01892a230277fc48d01093bf60f78cea990707042108043190609fa68fc8410c221b8a52acd1f14a93bee49c8a0894b329ec52c4c3b822e259e04d8c3b12cd3be65258ef78a9e285649a8a149deb0c7c19d4ef39b8e258a778c97f03113bbe52386ec9ddb085c12d4eeb88c612ca774c5b50b8214da773c20f063e0cd2772c7970b153b8e22284e49dc3016405e4edf867a3b4c0884edd8e721dbc6024edb83ea0c2c05d4ed985f201dc7564ed7888e139276ac33d1da7328c4b24ed18352105c25e4ecf981e045a6c9c02b1b253b3653d8a049d8f1d047634c4f989e045a51dc61b127228ea765ca97022a3b2649c896c9d8f1fcc4234ec5981a0452761cea302293b060e281149d7f204435c8c7110893af62488ebb80fa0af275cc763006a14ba4b5ca4f12d5395e2e08e569d6f1fac4204eb58e06154c37f4eb38e0a15ec37f4eb191b61e643e74eaf85aa01ac04c470f8a3e1c3c28c4ead8172000c05d4e8b8a9e3a2c5004c8999122812755c99504893aa61878ea7805a02f2752cc6904892a3e4b4811494071fe474349338e7613ac2ce876d0fa229dc4998a03151e145c30a88489cc302ec05e85831cc13a8e60682449d43003c05a4e9f80a602d2749ce9304893a766db82449d3732044c84e99894a22fa74bcdc1054d313e25d8c4f12cd3a562c380b49d2730340864e918aea1f3a4dccd1f13713a3e1da81029d1b153c4a88e8b95462842735c2e9083239aa744caa1110d3a1e3e88e858e3e39bc53a4e839d0239e41224e818412105419e4cd38b0e14da4c9ccd31325345e54b8d17097939fe66a87ce9cfb01640594e7b848239e64dc8aa3132125d60b08975096d39de4d782a6932b29ec4ca4e75920a1b2c3814ce38a7e1f3a556cce3155939ce48c87049ce3091438f89911cdf2a8c52a4e6d88ca0e2c25d495792121a6c3824365863e100c19983651b8e26da49bc957048a24dc4cb4e6b910e1f44550cddf154139a65518aa09ccf338c50d4e65831232866508098995b32b40c44e6399560da2730c00f0a4d397e2dd85af0a6d2ac64e38a911561397600680b69cb7085412d4c3d987a026a72cc5bb1caf1a643824e55920a22fa729cc2d13b939462d985bf0a6d393e6e3898e9c9b16dc2e185369b6f264c6db827e9c97049c2fc812e9c931d6c1e482589c8f1b5c2c54e459092390e30886ea9c831a5437e4e1783ba385a71fc9dd097538f61e1821304b538ee65987029c73120c1944e378622171405e4e359b5a212a719c5510a5538c6411862e9c5f20bc39a4e2d90061762715c82d0e6938a620a82769c4f1a543824e25983a145a711c30f04b1388649989669c3f16cc2964ce19b4e338270ecc670dd5) (ReplayFast.packedGroup 6 0x2a8c6f94a13955e284a38fca5d0e3d28a652d871e944f295c38f470994a61c222f8ca310be1289651985f0944728bc2f84a21945a17c22eaca290ba9287e51385d4943728942ea4577944215da50cca1f0aed285e51185769427286c2bb454f942e153a507ca130a9d283650c854e8a67283c2994a0b941a14ca497ca0b0a6500064978000925b24b4000492b92560002494c9290001249e4938000924b24940004eff8a6a3bfa1a0c3ad068139ae4738e6aa13b001484e4a5581d2295285fc2eb1cb541063b090409277116c49d4f498b423d2251bc599146d0d9622d8364926718e44994df78a6a37da695c6491a55426601690989f7f19fc7df4eb58cae3ad2693c7451a4d3fae4118fea9f1b1d5c7c64f858eba3e12797c2d31e5d39860178e609a7b06dc69e4d358b7234d267fc1b719fd33360f58ccc9d030e4c7404cbf858a32fa853c2ff214d41d60fa9074844f0ebc113506585da4192336c1f10cd940362e0900c9f030eec7c04faf83c63eba7fcc0f91ff13d3e1828f4e9f331d5c7cc4ed983ba3b6270bc0791c2d35c617c8d709b8b0e9c6e24d83805a360a108c1ff0421089610082248447080411142218402088264fc3bf193d325e27a8c96992313e464850bd8e0e2b7a85dc707158942c63838af894b317c438f8a59145d34ae3fa839d216234ac42550b989160ada508ca110a9d34866908886a16f315c32d90b5002618ac29350b58cb604ba7aecf5d0dd9339667282a0a167188c315852aa15b17c42a790ad14593e567ca8846a1631fd406285f0a15f1cc412c4e0d878e383462b50aba1561f1a6b2cd650131377e2a787d11423377c50850ad9522284a855ca7d140e1482854c44700ca0a42853c21308820a42852c8ff1179428e62b85d8a14319d42af4e3986f20dde71c8376a13f33bc376509d8022004c12b87330a55426e52c871ea1330c2c6bf800d04b537f66fe825aa12f0f1c62b80d50cba32ec3ad862d10ba425642f909392162032848c72b1f931f847e487e4a11f14dc81585d8a11b1ac43724dbf919210046df508b8a6e176483f85c30cae37dc07b900f09aa04ba63bc38f18ed422622c90879192138a261c4d509862312842c06b012d40ae32d902aa107111c5fe508180ae38da83fc5c300ae02f283ec7710fa141ee221907981b605ca83bc9150fc941d648c85cd0e0141ce4b58a7c9b0f361c08a5071892a1382783cf0711053bb61dd8eeca0df1b94836cc23022105b606d816ca0d70bcc11482589897026462586e4844f0bcc113504f85da413a834c6130dc9259e4b38114a0cf011404d5065886209941435063888e155414850618eba40c282fc7b7118941763c58c06a0b724642e08700a0b311644625057848a41566348520a0a71dac3e85051899a05ca827c3c90eb6396a826c30100aa02ca825c99f04fd39f61808e7c8cdb172433686fc9b2320bc4634c259b22062252ac6370d62309408a4a0994aa1c7a502ca09140a27a453d896d1526412608a86191091411e35786eaa08b19fc303504390ba217c483880ca083096c12b87330e6214b43ed885ea07f269481ecd6f013531be1d48c6ea077045c306810ca073113406d8fdaa06f0a3c1fb88a6a00b1b2480250358f16316a819c32506a140c632985bb1b3540ae3aa902aa05f01940b9502d8d92244c800502b8b7a366a7b5c3ab01aa04b2764c2171a9d29465288ec9022d3d061db8f6a8683353c1a08f409b3b1a5c6ce5029817e005a813c6b10cfe1b9277fc3110b8a245405c84e309163bfa812c44b0d4605ca811c5cd017140863c58d1a93a32a8c4e8501f8f1a157a666c699199a407630e8700a0371b54416862e9caf079c72b5019932a292a75ac1f30256189c75a501781ee3fb268dc28b1a360a42809d0130125405624f8378a027151c28c50118eae1f9a807c6c903c21c0a555c9e91555403634b900b8f0e157a804c1d50e01401e407862e994332840c14ff183aa3fc2802c69903aa1bf2801c6c903aa1bfa800c7031f661bfa7ffc2ed05213ff648a87e69ff71e2c7de4ff990623f3a729c4bb1ca622e27c0c2ff1f013fde1e589150ea6217a7f1c65703e624143638fe319813fd636a8ff29cb307b472c4ff3892a06827f8c6530b761a6436486fc9fdf278c25d4fed99661b243174feb8d8e32cc3174fe98eae0c341294c658f1631927f3c9190e013f9624582bc9fc7154c381494b9486252a7f0c1150c2e14627efccb310bd3f7632c885e9f9f195c7e7416d888605b27edc05b0d3207ac0b94fd990d622827ebc5a90dc93f561db83789fa71d047384fd18ca63f3e363862e9f9b0e9c1bc4fcb866625dc4ddca9113753f2648787949f8f08547d24fc58916120c1354fc387963dba7c7c3b91f1d3f06233837f096d3efe2cd81c30c0d3a36746809a9f7b244c3a987e69f771f442a6809a98ff2abc63f4c21816e308405e4fb98bb2196c27b85248f6323ec3d887de9f6f00b412d4fb5888a0d4a7d9c5530a6d349e3258d269f6318142ec4faf8056033c0944fad83aa0682303c6e90c0e1bb27d5c5211f53182428d4fa788c612ea7d2c7570606096a7d1c8fd118924d649a89e29f4314d458fcb1f0e0e2baa61ecc3d0a3d3e7e2f285209f3b183c28b4f9b8aae154400b4d958b8a36527ccc2f70f5a3e5e3ef85550fc93e5664485209f27))) (q (q (ReplayFast.packedGroup 6 0x2adc12f87cd0eea2ba429a8aeb164e218e037820104060a8a12fc7970f361e7457e8aeb11fe1b4446288bd08b21224247886315b62b5c18f840b04be0f8a8ecc8c911ca05ee42c880115f505761858ab703820c3457b85ad0cf60bfc564804305e62b3416085d315e201ac04b894f12a225646a28c3518ce476456891dd15f2477c55d864301861b940ae8b2702f60804101829ea3bf00c41e380d518ae13648ed51dd8c8223ac37651db8eb63dba8ecc0c723af10840b051d58bae2bb459381ff040a0f1c62b9097017e004c06a80cf00222be45688abf0fea1a148ea8ae509d228944e0833906760e142108ad7159208ac17f8250a3ab1d7485990b4a3a707fc102833906760e14200840d15ae137c8e8c48315b5473e2eb8aed10962a545468cef1946472c56891c918ae02fc59391cd840a07fc19c51c9834607948e451cb8bae2bb406a8c5719d2068c8e4c1ef157e2adc33d85a90dd930661e387e90fda1fd457d8ad1088a30628e3c637036246fa8e2c7770fd628b28e1c96b140e044c30b851ca38326546a890e6a37f03a408a51bd9d9a147a8ddc8610e46216a64ec1f5122e32728dcc67d11c2181a8dbc72f10b946d63c3890f182946ce24991b18f6e0af2739c5c71ce533264828cc8a35f245c414885aa35b1c8c4304fa98e863ea48cf4937926e02528d5ce21021d46a63578c4ca34f0f9413451a5861a1d5c7cb51a38eb6208442f51a191923e5a8cfc7430a41467630a8840a337111c64c519992321f8a8cbc09b12a6306c7d551678e561ea48b390c0a32b1ccc12b519390c2217c2ff872f0a4946460ec8102a2cf17ec8b3518f84861c4411d4e4391d6390a89fc69d227d46360f9918b8d2245a28c4c0d3205d461e48a830d07923e5c394885e9c87390c78b50ef8f1643ba8c2c2d90489391660d8ecd14922a4c72251838c1e1baa8c0cc671b5a3912684c3bb042634228bfc8eb0dd545f61a98351074e0caa4b3c09b12ce25643098e1ca07b40f44cb517b92ce185c61e51799e12181a8bbc05b0d3e157a8bac7530f523e5a8b9c7ff1151388e3ab8e22a2e3079c3828173119245be20084bca2db2014301514d8ea645328b5c45111510f9e1f3813ea2d3170473951678e0a459637d81e10db9458e49b809aa2c31a7c0698602a05f111c817515f900620a442e4d5d9aba12f28aec66303ce034c098515b92021f728acc905092a1b3c46184df0866112c4374c1f983e1b928abc5a9038e193460f8fd6a2ab217c8a9c5f710b145463f68d2ca29f25dc4dd833ca29b244c4304ce399c61f22811c3112045452e363914992021c0a8a3c62510ad44f620f913ca28b170434b890d154544163439104a2871484644884aa28319241d28116a27f1124454482b905618ba89ec68702c1066e364819aa27717b428e51399c4233b467a51379232170434c81ed154544d650689a69dc3078c77051339556269a552ca21154a221a898cd0b048944be1e68256a25b0f347e3512b91e20ba47ae4da38cba368a685cd0b133133562908cd50f9544163f6841f22093b8e0f783bd121e3b8a894c9af1495300622e8c00a24f01ac1668098a24b363c891c6790fda3bba890c44b09c9294652886ea9feb03dc7fa511f892a137a88ec0470eea3a3288dc3cd10b94466220828699eb33d408b5117822e17bc4224d8f8c82363a88ac44b2229363e2f285eb1b1d445635188a8a22723bc32085e90bde1bb4888cd251abd443e2f88a95108d443628486532181442e18881e901712a063ac8a80a213359c42151078d924002882ca25220725f40b051018f160c1c60a50ff83ea245c38250fd9916091287dc779145143e65158964a1ef08343b58e70a1eb00bc87450f38c92437a878ccb321b943be3d687e09ffb1d4c7fe50ed8b7a1d546cc50eb9d9a1482874ccb10eb238ca873c2450e2e1f42872c44b08862032871c463053d43862e188c91999437e0618116a1bb0f2448b885e9c23019470850db8b86333286cc65d078a04aa86bcd671abd43562908c891abd3bbe5158eee955b2ab445c50d38742357a674c1e519d138ce7198d9aa1a30f0462b50cf91c6212a548c75b152143361e2865d10b5432e3938cc4a193142429550c79cd2221a2e4c5c9218b00bc29350c385b208fa860c5c70eaa149280ec1a301353e7e38f89a704fd016602c844d052137ce476884a955f039c08a4aa3a03a1c1254ec7550b9614a254dc0470ef63dc254cc16b02d211443524a91879a3dba542c1cb05c6026a540ccb10a4929ee1cf82e503923ca2537ccb10eca14aa2a7c54f145129860d186ec94bb243c2724a5b81ee066a52bc63f0f8e29f46778a071f3e1bb2314c6210c5214aa529c65701f204ba527c48f0d8e290e41888c4946725ac503811313b717b4290400193b600024a6c9db1299251e4ed8946927f276c49f496193b62582496ca43125927ce52189f2925729bc49549f194de27c24fdca6f13f5287e5428a1e92532a144944a31950a29824f7ca8513dd249e54e892693db2a744f64943953a250a4b8ca9d12e1286e54d8a1a925f2a6c497492595362492517ca9b153127a654d8a8092df2a6c4b7471f93d21c7a512c9e91449285e4f48a16941b27a4506461b949e186a2f8ca4f0be115de52785768a9f293c2a74a1994f62862513ca91144d28865488a20945b) (ReplayFast.packedGroup 6 0x23ac2aa85bf0aa61544572874520f62afc68e8391071e2aec5628df781aa323a68ed2211bee212c42487e9102a204c5788afd0bae2bb43f68d1d15f537de9108a95151633bc6e39213037a2aec1de8df7242a2bc26fbc3bd2395351e29b80571c6e2bdc5758385241a2bcc47585951bee48846a385bf15ca1d149088a95151633bc6e39212a443190431a91e6a41b14dc02b8e3715ee08040ff907f0b86360c16082f9158a2b348fcc747243a370411e4df7870a14dc02b8e3715ee2bac0ff82051bee23ac2ca87f50fde2bb457d85d715e218d43568d470b7e2b943a2920d24222aec54a8a8d01ae33bc81286e3157e053c0a98ca30665351e29b80571c6e2bdc05e8d7f05f22b145668747243a351c9084df78a6e015c0d181ff040a0e148fc8335067210040a680bf157e05cc0b4869f0d463ecc5768afb241210642078abb15be2b6c015813b1bed47e60d18385137a27044ca8dad243e47e431a8815108a23ac4778af721022b7a8fcc385137a265490f89c11b5a015c0d18af10bae2bb432091f91576072456f8e3715ee23ac90887450e8e2b9456285bf1afd487e10081ff003200b40178ac515ca1d2c120521d8a6e015c5758203040238dc05e80b515ee0b04034921b8f3a0a8a8fccaf10bae2bb432089c11b5a26f44ca805703460e14015921723f22bdc57290810b8a2b7c05e8d5f061e1d2c562521795e2175c57681a3040207fc1c2864111d6485c57285090cb647ec39b875d24222b14549899523f208f429b82c1243316cc730521791d62bc42eb8aed0c8200ac08280870fea068c10081ff040a0e142d3874524222a4c54a8a8d132a3b346778ca3066a0ce40a685ed0bd22afc28b85210dc6014c2b58aeb0a0633ac4fe82c1127e08f401152158402081430288150bb20d9c07280eb157600ac7255213840208148ef86eb15da175c57888150c260d9a908c385109621243fa920f902a479a6f0c2e1040607fc3ba80471bc124e60ff82050926138c26d88f908022bec3f78939109531ee1d78c7aa41b0e1432589b915da175c578881501d61ab42808c7293731fd442589b92411482e48187a91f2e1f942dc8536a41307fc10280c50671481e1c88205011e0b4c1628ac315ee2b2454e85cb00aa13dc05b80790a6d481671992010a6d480e283882719624806317857b0a5910f63b4877105220a2c57d843d04d547fe16082e705aa0b845628acd159200d48fec2291bd947ee0178e330a5a16cc29b51f98cb600cc284820103fe13dc8158e3321d2149c57b87370eba2be42df8ac5156e0b9c11e839b071e2b4456b8a6581f23daa3e2c58d0a4e14b427b875515d2168457b408f91de06dc232820101ce193c1b089cb139a371c4b58cef1b5a277408881151cda023c57685d715e21ac463c881514761bac39b85110b1a2b9427c8528811f23bc2f785e91abe1bb428a808f0f8a009c3a8893f14c9406e55d8af90c9214d45758021003a2b1455b821700ae2c9c6fe820504020df41dd83a915be2b5c8fb901b158611940738361139625ac4c18111017e030c7cd8abf017a02dc0f5806915e61ad40c4501b80ae143c57c853515d6176c55d91f115e619cc2c7901b157e074406d8f9b0179406e47786491472030c33d86ed149238846bb811101ca47d480d8afca3ef1ccc3928254a3eb119c8f9c81306c547c60ef907ea3631164231846508ce2b345618afd00fa08a48d84d0183fe08140628333137634044f08af7096e1d5c12a822b045247be56b91ed88c62b32680c9bb13c227046d684bd05a62b3411482550e6e1d743ad8ae515f2191c68051eb834607140e48ab720fe2bca6d5cced137614c4574805d005a08a410a8251164e095410281ff0e6e1d743ad8ae515f247a400b84fb15da1fb46d551e9880202fc1a291e8850b27844dd853115d2017420082850ab600b4114801704a22c9c05f8345040a07fc8f4c33315a1479e57691e58bae2bc28efc5d315e21bb437585e90cee19ec33c85e70d562ba455f8afb0a6a112c0308aeb164e15cc2b886b50d6608140ff820104062b0c57e81d311f220b424a902509c2137c46280db05820df43db8ad106722b344de89af054506360c682c105e60c2c1868acd156e2bdc0e3801d0dda19dc574853515d62c9c6b2c06f0f3a08041018d64831b1d6c1e491d1031a2b3412d82591dda081c0068215043a08ac5688ac915ae477c55b91e3016633ac0348aeb0a6e2c9c71b820315ee0b243ce82a3135a26cc4dd8a7f08161f328f1c1a303d21bb433d8abea3c3174c57888270eb643c4579863f0bb6472484b51df8c7e071c0628383003a1bb408b85e712ca2c9c6518205067106362e98af1104e1d6c8788af3079200140018035006200b45728abb156e18fc0e386ed0dd619d433b867b0cf22ba455f8afb0a6a112c0b8902512162bac26e818d0d6a2b0a12fc3c90ba62bc45248e2123be1d6c413825f21e22b2457982151bfa094c00c8035006200b41158ae515762adc56b863f038e03141c1811684bf0f242e98af123be47445668827148e274452489bb1496354420582c904be1f328e8d06b04523e42205c5d315e2209c1e4877315f6242c8ed885915761fa459380c5040a07fc19c833b070610042058ad723a213728efc5d315e2209c52389d1149635444d782c105e60bfc1858acd1592)) (q (ReplayFast.packedGroup 6 0x33b492089e1158611b425a525791ee1c0438286cb1a3217d4575853715ca157c80687690f1a2bdc564874505be09e44cf8c02a4ab0e5c10281ff0402080c7268335137a26ec4ca89af13c2487c05a80bd058212d49278afd24a62b0c2348acd05ea0bf45628af70e8e08f2929c06900f201dc3678aeb159a1c0415189010f3a2bda927c46d08d62b0c03b8acca497114483c52418e8a26546a8921f016a02f403c82c115d61644758523d840208141c591f5102637228f6c8c911c61c0434d8afa895f080410283a324962bc42eb8aed0c9247b400c802d005e487c5628ae5132e263c4cc874b12d6371c6d68849108e0d8c2f784af228147b69258af10bae2bb43248201040a0e8c8f68537247a493c56181af01ce0d9c4e589cd12d636b40889241018649460298abea49f142c10082050da601e46a5924f159a26b42318d7706c548f629b8ae90c920e8c2c685b91c9a48f457b8af3152a23b40e48677213d493e10182011a96162c56687970f56118c57b82d30541492e10082050746181407585d906ce49244e48af3132a487c0a3924b15ca13e432f85070b91492e1d18201040a03ac1b389c9132a487c8f681470c0a17649248af31c9a371c4ee89cd1b5a272c4b5863d2496212446488ed11c6235c57b8afb15fa1eac34986cb0e02068c08a8021158a493618787570fc9492e72687370e8a1d2c57b8ac50f560c3c8d887e50fc223244868afb0f2a015467581a303d612dc20f8abea4930e8c2eb8af10c7a2054100820501d60d9c4e68dad1392265490f8147247a47b457489cb19de25ac47781c91e9a045439b924515ca14543a2874b23721bac57b8ac515f61abc3d5830f15fa491e47a87e4a48b13e4921c5070a5148f62dc85b31c9a2bdc5728af30e8a3d328f6c38b0a6a2bac8f6858d1e4216fc7268af715ca2bcc47686510e8a07244248d2715261ab42b58ecd15e2145c2eb8d8f15d947b602b85350716080410291ed028e0d9c57889cd0bae36b49208aeca3db14d457580570716080410280e701d62b0c57885d715da192492180b5247a01dc8f68362a487175c576838b040208140d181d103be2afc579867b11de15945248d7719da47d41b1884515fa116422d84630fda20b436a8adb159a2bec43587b7118d49063248391040208141b389cb12d648f40d18111018617bc55f884503d648fe4778af2a47b371c4ee89c9135e02d405e80690582438c56682fd00ee2bdc56188ed035e39b2871c2030402438a0a3c53700ae0e4457582030402081440a863d06ce27244e589cd135e36b40a38adf247a186c35686bb0ae615c45798ac30b86077c83f80b5058201dc1518acca47b14dc30285d909f62bac27f850115ca16fc54e852915ee1cdc4768848828f0e441008205102a0d9c4e5898319de25ac31e8aeb1a3a068c0fa81dd03d204445798ac3157e1ab430d85630ade1b940a38182a46f0804102802d00562b1455d838f243e263c6e3923715e248ee40a80eb06cd48de0168ac5071e487c4cb8a0712d600ac55d802f15ca19443a5801915d6175c5769237022628cc2f692398ac6147291bc5d715da14dc5758019005600bc0168ac5071e2b943a5921f132e26646d6923715e6170c4c78d45140e2aec32880e715861b2476c8acd2472164457b831120ea24642ae8c14a473080c100851f0a4215b42b785eb05520d7c423523799de281c55d8ae50ca220dc36f858f18ba147c27f85010ad62bc42eb8aed0ce617942f58a330dc6211c07280e711aa203c3178ac30daa2bf291ac63f0c66479a919c997133233bc6d68d48a463008408a8969132a2c9c0ff8201048148be10a805f002d48b610181ff0eea09ea915c6910b76197c38252298eb21d5457c88eb15ed489e219813b00c205a2218c041008e01145648abf0862074c09d8168a44b168c3cb87b50f562bf457b88d90d5e1bac5258c5f1aa2026c2a687cc8b0b16042c28734a4471ffc42c83b3079208ba90ac69319661bea844c6d7118a20b441788210bb22be446f88eb11da2bec5798adf0d26078437f81a10cc60402237c45921122b0c36b88c5118620bc4108ad715f211bc46f8adb23f321ac57d508988b211e42398ad715b620bc46288bf0d9621ac5798d4791ca2bea0bbc1ff0402080c29a8ae905f22b341888af71a8e0c145648775058202d403480790b12161c56188af04f609e4024854b08022afc84484df11921f4453e8a7319de351414f847f15fa241447f88f915e62be457d92210dc605dc7a450898406080422c829f136629fc3e5879b15fa123c2448ad702820e341c081691576035456848af840608044ce89a71a8a29fc14f82a30fa21164457847911922bf456b882f1189027629a8ae9060a2b243ba820303fe010404e827b134e29fc3e887cb11921e5c3cd8afd0d9639d42c587010a1617cc2ec40bb8a6a2ba4101820103fe33ac05d804100aa01a4564877504f626744d38d4514fe0a7c84487d0a3970c2c10b8dfc9b7f1cdc3a390991589351e6a38041001a01545648775059209ec4d08c37047a2b141858dfc9a8f33ac05a8d7f05820c140348ac5159208f43ba8991131e26646408d4514fe09e414f8dbf0fa1347629b8d4715a2472c2c685c31a3a2bca8e5c53700ae38dc57b820103fe02f46bf82c105f22b14566838f23f1347602b8e3715ee) (ReplayFast.packedGroup 6 0x42c45688ad7217632cc3a98913068221826cbc70703d62afc20d81df199e07c455d81a31c9a08040ff8ffb24822b1416b823b047a008439b8d9715c9490638381eb157e07c455d81a303fe08143ab8f9904522324480825515fa085c9278ad1096e03044f089bb06653fee20d87071322265464089e313a60b5c85d8f991192240493484b69cf71c1c0f58abf03e22aec7268009005a02ac562839f184a26446408dab0f162b2416b89d29b573054379855e984b1c1c0168ac50032393410081ff0476487c16b90b11ff62b22606cc0d048129a60fa902293a7080c0ff841b04f11e1647683a309750cee29a8ae884e739343b48273217a1e04020854d15d207d4497870706762bec3b98af68f030c4448c8c1486771c1c13990bd0a9a2ba46c18ac5008239343b4926d15da07d4043820103fe08140278ac9128e0c145348d93017a1e043c28abb0032002401780070abe2b9414886990e9210042208abf15a2030c3fd833b073239ea497c9110d2e498a139c54d15d21da402080870e0e09cc0278941128e24bc53487810f0a239c61282c105ca0b4c7268203040a1c1c85d802d017a07ac0ef8ccf159a2b2455f926d17fa085420f85d905162b541328dab15b6274c09a845f07c130964978c2515d1486e03886bb0aed40e61d0823c984b239c726926d0bb230944c8898f132a32046a289e324362b5481c521b9c9a07c40158d93016a01a482f920d8e0e2b241778acca0bf080c100921aa0731c1c564905f0832107c5689039157d417e726926d0bb21c1c25e81a324ca1a6466690390abe2b440049256988b107c25e4c2591ce393493685d90e0e2b246128ad5a0be07c456a4c259c9a49b42ec870715a640b4562830117fa02f48e68401034636ac6224ad3840207fc3838019005a4832139c54d15d2010410081ff0e0e09d41398ad3132a309400c802d24e6483611d8ac4984b39343b48995135e49b42ec85350e0e2bac939902d158a48348308af715ca1dcc57d86970abe139c00a924103be333c93b8acd24aa3092920c6970e0e393493685d920c22b949068af70a6a02d405e926324be0bd447b8af9010a490457e502d8a6a393410081ff0e0e08ec11e873720622b9401087490e962aec57b90b103e2195c8168e0aa4f3077c05a52778406080493ac46900e20a7a574c70715d12b4e0208ad324e749cc0f8905f8e0e417a939ce4d0ed249b42ec870715aa417e55d83a3072a0e7c1c490b115a22b1456b802d1d912b561be87070056294c62b8ad701aa0dfc5684ad38a6a278c4de827304ea1da4726804115aa12d425988c90346498c34886990d2e2b4c2ec4ad593c609cc13a8e4d00821c1c22c8ad50346077c25e8ccf08d211b457e87690dde1da493685d91192417c34b9267104649c6462926f8e0e1edc566505fa4da176438386fb0c42417c566526d89f61a442af46ef8dde1b1c2af926b89f6176256ac9e304e609d40208ad5119212f43b48e4d00821c1c936855f001202d4927926b11ee2bf2936ce4d00821a6434b9265005602d4935c70715f6493c3b98afd12022bda56ac53513c626f43b48e4d0e0e498c34886990d2e176456a84bd24ce32cc80086c90d8e333c934c46d15f9499e38390b111c62bea56ac5d91c9a2b4e932865720021b2431381ff040a00ac7058129017e03541998ad50ee62b4a932c707157606ec55f52638abe2a8c38292618bea1762612c5911c9a1c1c7668d511d622bf441687b711ee1b1c55186fb118a068c0f881df0c6232cc22c84a115762b0c28b8af915ae0e8c2b5856f11da039c61252558e0e1cdc3a48ac518db0bd4636515b9c9a080c100870700d20a7c151924f0f2e456c57e51cd8a6a4732906ce4d0a6a00b41878c5b239b02dc8f880849b7f080c0ff870704ee09f416f82c505ae1da457b8acd18b62b12669ce4d0e0e497457c8cd3017a483418887010dfa2bdc464891109aa18c46df91cc99a71c1c92e8af91c9a00b40178ac515ca1d2c3288cd324aa1c0292ece4d196643fa669c707005e2b940168ac5000a487c3a586511322328c6699255919224448e6d1cd15f5334e72681ff040a1c1c55185d919a6495419a87ef15f5334e7268aa30bb21c142fb87070802326455f842508422bec56488a9060a1e346698eaca4ab497472681ff040a1c1c92a8adf12221c0438285f9241a487c4c88ca3066603046c48abea41b393438380b50b0e483292ece4d0e0e080c0ff82050082015c029800300aa2ba429b8abf159210840608333137a268c13b827d058249643ba8ead15be2bdc2c39074a39b1c1c0ff82050fde212c5468ca3066a47342008425017e2afc0298172937319244dc52559c9a497c57c925524ba232455185d8a4bf32cc4848704a4bb3b1492a925b91da2bda92cce4d05823ab405e907f00aa14dc564807b058a2b3292bc8c9040607fc25a92570082015413b8ac8a4af232472680b524aa493c57c88fd15f94956726820303fe0e5c92a87f50fde2bb457d925715fa3b1457b925905820b9405e802d15893b162eb8af11c9a243438087050c62198c2fa8abb201a14dc2c386cd016a2b0c00c921f01d206bc76252599c9a496439b874515ca13e4017865f0a5d49662eb8af11022393492d925915ca13e40178d04a4b3204431c92591091496e72686311a32212457292599526)))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c2ae8ac924ba41d48b48cd315460b0c57c8ad1159a48dc03b8ad70dba37ec247822d105e3f323ebc20103fe14dc57487ab0b0e15042a387e50e061cdc3189054868309cc72680410e0e0d0456a87d7001200b40038ac513a62b246d58af706123ab481682cb159a01ec29b878b201a30947628fbd0abe0a4457d926713222bb457c867508021fb4863502d8612001c0048e4d0e0e2b4c4c8898f1cd235144c985370f1640347628fbd0abe0a4457d926715da2be433a84010fda221a6d5c34115aa36ac9344ec58f1649b24e9c7070fae00b4562800506822b54139820303fe0b5c5698991190249fc13c89d315d210047ed8abe8faf0d0456a8e4d00821c1c92c80b5017a49a457b8309159240b42ec928b1d8a1f5c3318abaa05b1c1c0208e4d068202f456a925924d22bdc1848ac9061e2b1405a8273251a26844ce8c371a8a40b44c98536a51b080c0ff870724fe09e4574841d228a2bea762c707008239341a080bd15aa49649348af706122b241878ac5016a09cc101820103fe4a2c3eb8d1915ca008411d8c371966268457c82791d8a107457d528b8e0e1a4434a8ae900922afa3ebc6fd0e0a161c3eb926d0a6d4a26659880322992b56383837d15aa17647b2928321764a1455d928787460e541c490b115a23b2456b52858cc6035c09852838e0e0e7c1d08393157642c46708ad09ecb1c1c016802b1ec936ae38382e51b564962934c34104e6010438392690a6a158457485410a8e4a0c00c802d005600bc5698ac515762b944cb8749140e148428d863b0c8e27ee28189fb0ba94a0e0208273068249a429a8ae91c9a08040ff8707016a02f44c989ad135630dc640927f15920c04562823d24fb1d2493e527f8082080c0ff8707009209e455f841d082a2bec568869b249549a6726820303fe1c1c29b8aeb250602d405e927f00d2417c4d689ab186e320468590bb060249a456452838e0e2bac29b8e4d005a00bc5698ac515ca26643a4859114fe321c25788e721622bec940c69724bd49fe3838acd1c9a080c0ff80bd241a0bd45628d0b13223204934c27913a6107420a8abf15f62b4434c924a9a17393410081ff0e0e08f481687370e8e1d242ec90b115ca13ec659852e932701a410182010e0e01e403d8ccf1b422b321a0ce4d040207fc38381f103be2aec667834115ee49a45648d0b05820c049068ac5073e264c4f18995135e08ec11e927700422bac93ecae51a3235ca4c9c70703e22aec9348ac91a160c04562839f03be333c906846905820d0457b81a31c9a010425d8785119242c44c98cb31b2e14da934c70706822bdc0ef8ccf03d62afc0f88abb034609cc020820303fe0b7c024841b04f22ba44ce89a30a6a35144f18aeb24ee490456a8395073e176456890bb09f6038464752418e0e12f425988c911da236c473845908be42c457e8afb15b620849378db390d622fa685c70706822bdc0ef8ccf03d62afc0f88abb03463934020820103fe36cc56282e5073e49a446486f71a1614dc92089e3132a08f4569902d0e6e1d242ec8ae509f614ba685c2731c9a08040ff85351ae62ba411e85411a1536ce383834115ee077c66781eb157e07c455d81a304e63934020802d042a02dc6fe837d1b6601ec56682d308d239ec4f18785096642c420b875b1c7a2b426d9c02d042a37f41be826d199e010404387070a6e2bac04285390452013c12a89450e6e1c843ae875b13de2b9457c865111da36cc93d8bff04ca2b6c203845f096d49ee22c82b3096e10041434db38b221c1c4f189e11d9a354467687c7109615b46d952698e0e0d0457b81f1157609cc020839f132614dc57592691a3232cc5728af90b2212ba934c70703e22aec1cf82e503be333c0f58abf0346393410081ff1b2e49044f18995047a2b4c39b874924c7366c57252418e0e12f4768841f15a245466098afa9b2f1c1c46d88e715fa2bec34b878d0dde1bea4c9c70703e22aec1cf834115ee0b940f58abf034609cc726820103fe14d45748541095e42c46598d73132608f26b9c7070e6e1d24572802f1ae5264e4ca89e3133229fc38387d10f96236c473879715fa2bec3658821117a3e8c435845915b6101c25944af85ca08040ff88ed0e8e1f444c9823c86831c1c0f58abf03e22aec1398e4d008208040ff8d970a6a1eac57485410a8e01245648309068212bc56290350fca1cdc3aa875315ca2be4010865120ab415412050358e0e07c455d87ab095e2b141a0830903be333c0f58abf0346393446489131202243457c8afd15f611b420f84b713c6265490f80b700f62b341659034895f0c247268707005a1d5c10a87e504aa244c480822b15f22bf456b8813095d40d618487071cf6278c25984bb083e232457d8ffb8f12305273dc203040226544d78ad3053e01a405b43418e0e07c455d839f068236ae01690ba9b2f077c667870703d62afc10181ff0a6e2bac6cb82c105fa0c245668ac924ee106c4d482789b2f39ec1a0870703d62afc0f88abb1c9a47343d68d9715921e2c60a8fbd24da36ac3f088c9121a2be457684e70e6e2bec32480c30d0e45426cbc7071cf639348e680b7206a2b141a081df199e07ac55f81a31ff6365c16b84fb205a176281ac3410e0e07ac55f8e4d206a490492bc41b15910d0638381f11576077c1be8ad507460e541c4839f01fe) (ReplayFast.packedGroup 6 0x46d204fc70704e62bcc0178ae5246a00ac55d802d2176006404f90bd1eca07246f78af711e20b9494a8749246e295c4cb4def84e61c1c579802b1576027c85e81c91eca00bc572923500323c843a990ef0a6a1eac57485410a8e152c9538ad3132e263c5038cef1a8a1464372899309fe37ba953d0bd21de14d4574854b0a8e15043d585611e4209cc3838af300562aec0e48f65005e2b9491a802d21760064020808705820b2c16b87e5159a232403d86ed0172292c5248ecd1c42146408a84ff0c2e162c57885030da627e40fc89430286012a877cf211eca1c1c0158abb005e2b9401690bb001200641398af3008214dc952899715a60b0416582d7159a43bc56452a58e0e2bac2c78537039248d44b58a0719de045c95286ad0ad62bc428c85d70bda2bb2952c7070dca1bac33a88e90abe4a8e3c38afa813f1c1c1398af3005e2b9491a802b157600b485d8007000a006402082030402027c77f8af71e420c443a9891524161f9457e87970f561eb429b8aeb159a46d4810858f0d662bec56488cf05862b4c4cb898f19de351437582a3034601a47564eff8e0e48d4020820103fe169c3a48241132e281c677851f06821484574853515d615ac2808af10bae2bb42f286e30dca23940d181bd15f611d68128abe813f1c1c1398af3005e2b9491a802b157600b485d8019040207fc1be838d07322b5c568847515ee169c3a4809f05820be411f8acd132e3e2c52bca0715d60d0419d409f84e61c1c579802f15ca0df40158abb005a42ec1c68ad707322b4423a8af70b4e20a491a80190082027c52b853715d63e2c566848b045a138c26d8dc511fe110c2208afd157e2b2413486b3037a0b6c15a80a11c39295e383802f15ca00b485d874904e62bcc91a8019040207fc29a8ae90682281c4cb823f059e2b3403d848b045a1ee415e409f8e0e00bc572837d00562aec01690bb071a2b5c1cc8ad108ea2bdc0038005003209cc5798041010e068c0ee80ad03d2027c55f8a570a6a2ba40248ac908820a441a98c3190021e3a52bcccf0e92169c4148707246a010429b8aeb0a723e2c35a8acd1c3a122c11682db057a0de4564804f0f2e1c8407f844112824764302829114361da452b447590521c1c1398af3246a010479083110ea6245490587e510b22bf43cb87ab0e5a1eb440188010a6e2bac6e28acd15da2bec77f858f0d662b6c33c8865119e068c372847518614a860108f8aa53f32c494ec7590a59442e790910aa53714d4677927f15d14a662348cb724ed4a5e85d929585ca431a949c20103fe0b9411e5291876e42c2947c2f505794a3663389e7148a32d425b8185080604da945ccb1216149fe2a0854b0dd932ae6558360a4fb40643765275996214ba934c203040232dc1505259840608041699274a46f165410081ff047a265c4cc8cef14fe1bac8b4c5710f9d431e10081ff0e9208f282ac61d0bb1408e57485470a8208040ff80210476265c4c8898f140e33bc6408d450a3213fc811502d8d3a157a811c203040207fc29b8ae90a8215342a582790dda1b9425586ab1dca0a827e6c44109b53e2e3a4820103fe0b3c11f8997131e281c6a2851f0ade417a70ec7490b4e08040ff823f132e26645038cef14fe148428f86e509ce15b433a8e050f95366e2bb89b0999b00847c54aad9c3a25b24abccb312ad1f5e488869b0e011f262c8879d0f950d062a085470a4109ce1398e4d00821c1c1a090bd03ea1f5c57b8dab158a33341be87c9005600bc55d8ae5074a0e341cc874921622b5c5688cb3122e20a43818c9f10be216c35585d90e4e1c8440086c5201e293c6e28afb15d6333c57e8adb10ca16443cc88cd08ee2ab43e347c98e0e01047268341217a07d46d58ac5199a0df43eb8af704e6080c0ff80b5017a0b0417c8305159a2b247e6853715d6021490e879d135626cc6408a7f04f210043e487370e8e1d248588ae51966366a3e4c70715d61f2c3e4859111922b9426f8d19032e40027e6c0411c9a0d0485e81f5017a1c1c6d58ac5199a0df43eb8af70a6a342c574854102ed36ae0168d7e999b01041398341217a1c1c3eb8af7199a2ba42a385410a6e08040ff8d0b1b560064015802f04822aec5728997140e14846e0c63b0c8e479a6d5c7070fae2bdc0208273068242f466685371a162ba42a081f51c9a08040ff80b5017a161c16083051592012455f8177047a13544cc87010e0629fc34d8cb30fa22bec46f8af89a173934383927c999b07d472687070a6a360c5758ac5199a0b0417c8acd0f3a334c90e8dc11a15334e383802f15a62b944cc87490b2229fc3e54ccd8e0e14d457585391c9a08040ff8ead017a364c00c802f15762b943a485910482265c4cc896b140e29fc4e985010ada2bc43e587c70bae0b3c5768acd0c8e01dc2908ccf119217b46668117034a2afa4e9c7070a3e146c31d864709e627c42ea47d7868242f40fa82731c9a010410181ff0e0e1e041888919204602f400c8009005a00ac0178ac515762b9461287d713a61e2c806855d15a62b2457d8cd313222b44640907b04f2109c55f4c258e0e39340fa8311017a00ac55d802d158a24641be83a5071a0e6427290b115ae2b44222844324ba3bfc94486a893a71c1c0208e4d068242f40fa8311017a00bc572802b157600b45628019204624643c087d70a6a)) (q (ReplayFast.packedGroup 6 0x2bcc0a48af72562068c0ee8ccf03de2aec95a840b217605141c68ad7059e0fec1d290b110520e6456881e9157e49c410182010e5a1c9c8ec91e3149626bc82a8afd08fe4ade3cd82a0a0ab23fc42f8859118a200c82a51e384e61c1c57981ef15764ad40ee8ccf0346052457b92b10dd6478c93f86b50d6247e650f8a0a828b09cc3838af302922bdc20590bb03ba333c0f78abb03d22afc93892b503464ac404f814501ca039c0748ad715e2175c4198aed0cf60f8456682cf07f60de439687331a1a265c6778d290dda1b9457e88c91b95343610081ff0e0e431c11e8ae50e8e394494f90b087f7080c100870708b2123c57e8d290f3634321f0c22d1bf10516139870715e607bc55d92b503d22afc0ee8ccf0346052457b92b1081642ec04f8041040207fc1f080c302ae051457685d715e21ac43728a4b149229144ca8e21196a04540c1802100d22b9472880b705820be411e8acd0e6e01c49228aea87c309cc3838af302922bdc20590bb03ba333c0f78abb03d22afc93892b5027a068c95881ff040a04444b1896512da371c6518c6707f62b5c6948afd091e0f845688333080210840ac8ac90dda0c1446484dc9a53236469443e18e0e09cc579814915ee4ac40d181dd199e07a409e8abf03de2aec95a840b217649c408889631b8e2594651896d18ce0fec56b89cf196a25a44d78995040608040ff8205105e47e456d8135256e0b3c239823d05420f843e081590dd94ade0ee8ccf03461c1c566926f05f208b415e806900f6060c35a8aeaa3f31c1c6e283250e4e1ccc1168375159a37ec16791fb218e2b921fdc201040a1c1c1aa836108b211e423e8471159a2bf456d82f907f62b4421784dd119223fc9098af887f707fc1028707065a0ccc1938401084a47e41fd5271a56a068c958820103fe0814383837d09ae131495990b107660efc56b8ad101ce0304088896312ca25b46e38ca318ce0d841b3833308f211f440781590dca2bf43559270a56b1c1c321863723cd4ace475874721054ac638385950a82483e19d8aeaa1071c1c910837d1a9a2b441d38ad701ce420c633918123be479a841c201040a1c1c4b689cd02220d9c061920e9a9b1c1c91080c113722bb42eb8af101d246044b6811088171c1c0a48af7013e09cc579840b0e6e1d743ad8ae515f248d42d388eb21062afc6a681a303de2aec95492af87760ebc956cad1254e2b5a954c30b03fe081438391cb1bfa2b4410a80c1073a2b244dc842115da0ccc2eb89c123022bc26a6c70708161d6c57c87210e461c9c185809f008233ac0598d1d15ae0ebc6a6821525520214955c48b2172469e26d91a706e54aa6383809f08161c9c3ad8af9061601046758d1d15ae353410a8ac9075e472c56880b300d22bac8418abf04e62bcc0a48af711d61d7457285a7246a1c8c39b82030402270c6628acd01ea03ec3ce82c915762bc415181bd073a46044d950838e0e102c3ad8af90e461c9c185809f008207a46bf8ceb016634747d98ad7075e35340088ca902d6064c662440b86161c1c0a48af7013e09cc57980410406080463d8ad708162afc0f48d7f19d602cc68e858d0a6e2bac03490b10aaa0f248418dfd23a22b240088acd059240943ce82a315f626cc4728c0d8ee629fc3e6440b8e0e0c2c04f8eed15a231ec56b814915ee09cc5798041040608040ff8c0d1ca22b9491a92a719d602cc68e8aeb00d242c41e482591bfa47443988215159a2b243ce82c908420a8c4d689ab1376320413c877308162bec576890b24454a9e10081ff040a1c1c0d181dd03de333c55d80e707060304088896312ca371c6518361066611e423e847108422b3457e8adb159208a49378cc2981b1c1c185809f1dda2b4463d8ad702922bdc1398af3008208040ff8205017a02dc0d181dd03de333c55d80e70706030460683c915f24884475811112c625944b68dc7194636b41b38339107320e49084c0d8e0e37f48e88215010a2b2429a804915d1052604f82730e0e2bcc0208f21062202f405b81e9157e43bc29a87ab15d20124564814921761d5c7e384d70fc9052638380410622027c79080bd03d22afc0f78abb03ba333c0d1827315e608040ff81490e6e1d543a98ae515f248d4458c021074a061e6068c5c829309cc3838af300820c4404f8f21017a02dc877853515d2152c2a6854100f62b343d581e9157e07bc55d81dd199e01a40d182030402482c3f28afd1192243c48a86b708fe1ba457d8af9149629245238a4524420e944d78e7b1c4233b47348cb5055231740c38237029221244588882a1df1c1c0f48abf03de2aec0ee8ccf03460c44790820303fe14dc5758085236a1eb457d868121de42ec953920b0fca1f8457e88c9122a1da43c58af9159248841d284270aca292c5248a47134638846768e6904f2317444382370fda2124576881123c94a9e35a87070eaa1d4c5728af9246a163c01083a50dca308c62e50ef8eae3e6426b91d09bdf1c1c62e837d1bde2bc4074810f028a060a6f7c7070bae2bb4061810f01ca039c56b822d106637e262ec707238e437c8f3409f84e61c1c5798019005a00bc01590bb15ca2aec91a809f15f20e943a5921f132e26645038cef1b5a0d04574853515d6163c62e851f0ad6140457885d715da17942f586e31abe23ac47090bd15ee2bec52bcf210622) (ReplayFast.packedGroup 6 0x1c1c1cf82e5210e48dc9498aeb2536265a205c70715ca07342ec84f904e62bcc0a290bd02922aec0e48e51013e010410181ff15ee1d542979245196217cc29b8af90abe0e8c47787690f161e1c5648afb083a102c7a182d713c61d464d1827888171c1c57281cd0bb2027c7288af70eaa491429b84f90a5e17cc020855f0f162b240a290bd0f0e2bec20e827315e632c457c88ef02922aec1d18af115d61ab429c85f9256a021c0ff82052176323c56887ef066a26fc4e08cef1b5a3c0c6af804d0ea228c44a241cd84e61c1c5798145217a052455d81c9256a394404f8509253e2be41d188ef0816188430e81cd15ee1d5454e84f70a6e2ba43d58d4b24fe1cd42c58acd149626bc4c982c10596481c85d822b15ad0736139870715e6027c0a290bd02922aec0e48e510a124a7c57c83a30816187447785d715da4ad495881cd21761d7429484f70a6e2ba46a5854d24fe2b3452582d3135e35444c98ee50f9907363a381cc88171c1c7288509253e2be42eb8aed23f61f1439b87550eba2bdc85d81cda4664a4a0a4ce51028a42f404f82730e0e2bcc68e85d91f0a142432d90bb0f8a4a7c8fd852715f21d5427b83a115ee2ba42a684ae828b027c139870715e608040ff814915ee102c85d92b1028a35041678f87157607345728e511a3a17645768605216e196c1be83b107960ef48728d73047a2b5c57c8ad1242e48ca68ecc910cce13e43928526839b1c1c7c38abb081642ec0a48af71a820b3c0a2827315e64ac404f80410e92428c575879d1a3a431c4c789991a8a29fc82f87cf00d201c446c80b315862bf41828ff5039a176268ec09f028a1c1c7c38abb2146439429b840b217601044f685d909f6035c0e68017026208643348ad107362be24f6c70718ae0354568838107362b5c85880f90cba34e20e6c70702922bdc0e68ac90ee62bec3b4809f028a3e1c55d90a321ca14dc205804109f6035c34e80170262086c33485f7088a0d3457c88a9114e347447c8871064a2b5a4c3c707019e409462b8afb0bb21dcc34f918915910736383814915ee35048518aeb0f3a14dc29c809f028a3e1c55d90e5081642ec3a4827315e648d416792b1095201040438203040207fc3e48a7d14ea29cc5038cef1902351482f82a100d215cc038856f08b202cc28b8305159209e420084df11921b8c37585e502b2073427989ed130d428e383814915ee102c85d87491f0e2aec6a082cf028a09cc57992b1013e010429a8ceb15d20c142a68ac900922afc06790a3218e0df40988c570bb217d42f9801720f6086a851c0cf040607fc38389911332320453f82790fa2100447588e502e642c457d83cb0d42428a7c3c40b21761c1c0a48af71a820b3c0a2827315e64ac404f820103fe4ad46f7853515d248a4572874900423e1c1a0522984e61c1c579809f02922bdc20590bb256205146a08def0a6a2ba42a5854d256a0b3c0208e510a0e02d494f807915f2333c47587470362355a6f7d2b5059e08040ff87070a6e2bac3ce92a115ca394427b921d135a26cc61b8a7f210e08f43e783a5245237ba843c7370e8e37be945852e9a830514139870715e6052457b92b1081642ec04f8041159a0be405e8ceb016639447d98aeb00d201dc5728ccf246a1d2435a8d2915fa49bc2498def15e24ae455d81b1004203a49188d4106fa421c37552b98a1a176406b90e50262049c33481030ece08b47174def8e0e09cc579809f02922bdc20590bb2562051402082f919d602f47d980b300d201dc7288ae51a522bf42498aeb199e1ad43a492350a6e15542eb8def15763bc487284e318ae23fc06a8af915a20e6c49c50e58e0e0ec41e58ad71a3a2be2778c8c911d6138c1e590b09bdf1c1c5769235036200846a086e50dd619ec33c88c9157e2bec27090e5222935060d88041040207fc3838a4b149229144ca8e21196a09046f78399157e41ec5684d298e0e2bac66786b50e9248d429b88d912fe4ae495f8ad71a3a11f48588d41157606c40738ef11a514afe38385d715da20cc1f0837d07620ecc1d38abb257b2be495dc9b915a14ae63cc88d90d6a1d2438392350bb22bc42808577142629f452287cf1a520b6c0d881ab15922aec8c48abe92ff1c1c5758799199e1ad491a82f901ca25fc57c8d1d15ae4ae457888110a02287295cc749040207fc38385d701f22bb455d81b100420e94919824092ff039446c87490e0e48d466791ab08b212142458adb01fa040c1e58c57019e2afc0d5813512fd46ae3839235199e07fc10291ab15ae03f408183cb0bae138c26d8c5715da242c20080bf019e035457d8abf15a219e40d5838106661594938ccef137d46ae66787070766138c4858afb08e6176407f80d70cd204c2239c0e50d6a1c1c91a85d701f22bb455d8679036200842b28c1f149217b48d5414584e61c1c579814915ee4ac420590bb034607740f781e9199e2aec55f92b524e205141d2838d073242c456b8ad1105211cc566848b045a0f846e280e501fe2b6c313813520aa478e57e847712fd415693788ff118911ce38381ef1576102c85d8145071a2b5c1d290b110520e64568827315e6052457b81dd199e07a455f9271256a068c95882cf07f641541bc8dc501ca03fc6fd8adb0c4e04d4239897f15fa23fc42f8721118925fe35b8d2912fe061282ac2730e0e))) (q (q (ReplayFast.packedGroup 6 0x33bc61b85170a4249fc37192950042068c0e1860f06fa2aec55f8af10a67033c62b416f84e61c1c5798145217a23c40a49235013e080c0ff90bb02de005457f92290a6614dc574854d24fe292c63389a313ce3e141be8dfd05820c0413c8ac88a6748a4383853315a242ec57f816f002a004c1398af32562051485e88f1029248d404f84fb1f42176492483c118ae37f40eb82c105ea333c7c384b908d22b32924d0bb02de3e8400a809f00263e6c2ad92290e0e14cc5688aff04e62bcc9588145217a23c40a4923500822aec0e68ee505820b7c16980bd016e2b24566805900ee07e2914c7070a662b4485d8aff02de0054009827315e64ac40a290bd11e2052491a850f013e0104200921709fa156c2ac8fa117fa2b2416f841b04ea2afc0b981e303a22aec66786b50dd6073494c8a4b159a354492a8c04a42f005400987070bfe0d4c1e083c307522aec57c924915ad14ce85d8aff02de0054139870715e64ac40a290bd11e2052491a850f013e01040438533127e34c4575853515d213f493f85d718ce2bc44f38f850802105420b840315922afc0258adb06020a1c0f181d11282099455d8ccf12de2b3435880e908d24a327c2c707097a12dc1698459159a08a43dc807b251d34c600a893f0026139c4788707246a14c457484fb0ab63e6c57687511dca0b0416f82d31bfa34045648acd15763b8492a83cd157e34c457c4ee59f0e12f249fc7071f091d463838401082a3b92299d0bb15fe05bc00a801304e61c1c57992b1028a42f44788149246a027c02080870a662aec0e687510a6e2bac7cd80bd05820c047c38ac9082a12f23a8c70704e62bcc0a49235028a42f404f8041040607fc29a8ceb15d20b04180854d24fe2b2452584150ea114ce00984e721764ac43839235020a3cec1e683b515f22b5c3a2921115262a547668cef0a2e1484375927f0ad6008c49f853295ff05bc00982730e0e2bcc0a290bd11e2027c0208087034607240e181b715762afc56189c31e8a2b3456b8f3b06fa0f0457f8ad09e7704c462b926095ff1c1c561894d0802100c0b4813b15b5253623182d3040608040ff8205096a278c4f089af137635dc150829f06660cd41b183610f3a01cc2f78619143e25220b7c2730e0e2bcc0a290bd11e2027c0208087040608040ff816f15763cec0d181c3036e2afc56180cf245e270c6478ac9159a2bfc5688415242e3d1456b8463096a278c4d189af04f20a8414f854d0f3a01cc4a685329e8b0ed47a252178e0e0df41bf812701ea2b5a79dc70702de2aec0a290bd013e3cec90b801101aa2b447c2c39706fe3e1485852179e760df4383816f157609cc5798145217a23c404f8041002e323c10a8ad115920e5c1bf82df082a42c456b875b045620a412c82f5159a481c63389e709721164234837901ea2b0a903c2730e0e2bcc9588145217a23c40a49235013e1bac93f8ae90a6a2bac35a86ad15862bc40eb8c569e771c1c0b78abb04e62bcc9588145217a23c40a49235013e01042058017191e08545688ac905be105425e89e51f0e33bc575927f0675102e0ff82050e0e02fc06780d501ae2afc5688aed082e19ec19992710dd905be139870715e6051485e88f1029248d404f8041039207340b7840b05820b7c1698ac9159a085411480171bfa495412a87210eb62be479d853715d215fc93f82bd0572319c22c826515b6428c8fdc9e7096d428e383840708062afc06d8ad09e771c1c564809f028a42f40e6827315e6072495888f1029248d404381ff040a14e42aa804f17fa25048f4834513822b448c089b91435102e0b7809f028a42f40e682730e0e2bcc0e492b111e2052491a80411e7614d457589df15923e1c25e841b08153e1e10182010e0e278c4f289af19de1bac35a86b30ae215cc5618afd054649bc5668229094a01dc94749df8aaa07fc1028707060208545fe8f9b1bfa10044ef91e89e77027c0a290bd039a09cc3838af303924ac44788149246a14dc574854d24fe292c6338d5113ce1f4425d84bd0e8a42c479d8ac9060208548d88f859a9e2b5a79dc145217a010438380490817105455f8ad101b6323a0b7c09f028a42f40e682730e0e2bcc0e488f1029248d4020840b02de14dc574927f1496319c4d789e7132612ec05a80b706020bd45648acd009235062348abf1a730744561440b813e051485e81cd020a09cc3838af311e2052402082c105be0b4c05e80b715922b3403b8215045207e400b925504aa037406d875b257a2bb20b7c7070a6a2bac04f8145217a07341398af303924ac44788149246a010420584011a7212ec22c816f149635446a0876904ea3b965fe8ac89a8323c438387cd18061e5c3ce87370e8a2b3485882f504520af412c8077076e333c67f8ad682df1004383853515d609cc57992b1028a42f44788149246a027c02081ff0dd61bb435a867502b22b0c2af8abf0ed207440b780bd138604ec1808acd15b630045644d3993c627946a88cef0dd61bb42b886751c0a1f32205c8f1097a279467786eb0dda15c433a8e051e75073638392868293051485e809f04e61c1c5798041040607fc5728e5102922aec95a81c9039a176457884f9081623c49588d3921761d7429792450bf217cc29b8aeb002e323c2af86ad042a2b443b486eb1592105452582df0ea134e647881c9256a) (ReplayFast.packedGroup 6 0x2bdc790815921760c3c05b80690eae09cc5798149246a051485e89e90a6e2ba43d58d3500f601e42a087e5159a333c46488fb120e11a457e87950d6e3f1c8968f5b076e2aec0738ad693d31c1c0b78af702b242ec3ab830f1e42027c4f48ac913df08543c58c2893d309cc3838af3028a42f40b78af702b242ec4f7809f0a6a27a455d81cd15d60104790830f017a068c05b8149143623ec4838afd15f61acc927841d1af6492250dc757061e3c843838f8d1f321f941db8acd0f2e2b5c162846324d127be3ab8707119223a49518d9493d31c1c0b78af702b242ec1878f21013e010461083cd0452388a0acc70702de2bdc7908149028a42f404f827315e60104043823102b2068c0e481c3036e02d405e8abb157e2b0c160830905fa033c03c8acd0a6e2bac29c804d128225144f489ef143642c467085d91dc303dc32e8fae99c313ec6708c8b8436005a50dc58f00d21c1c91a8203040207fc3a588ef074208f44cb898f1332281c6a28dad21c60a7c1518849249e15b440f85170ba613ca0acc70702de2bdc790827315e6052491a8145217a027c020808702b20b0416582d7016e2b3456487ad00f601dc29b8aeb199e14e43c5858f0d6a013c60a87e11282251446487370ea627bc9248af9149629241d08ecd19da212c57f8a1b09e6140428b4aff8e0e1fb43fa8afb18862b420acc2310e0e05bc57b8f21028a42f41398af302b22bfc46488ef11d223748588afb15fa1d4c3d4882118c61f943c382fd0a6e322c2ec850b0da21cd4462836b045d322e383816f15ee051485e827315e62bfc4748afb11de42c43a98f2111ba2bf4631878715d21e245648049157e23243d487e505fa2b34410815906fa08c40a49235013e01043ff80dd0d42215c2fa8669002e2aec10d90230146492a57fc15906fa1c1c0b78af71e4205240a290bd013e09cc579820103fe322c2eb8af124c242c457f8ad11dc24a1e383923524fe492457486ad2451322e0ac837d0e0e09cc5798149246a051485e820103fe2bb494d8af90e964a1c11e85e719154a6e0ac837d0e0e05bc57b8f210292051485e809f04e62bcc10081ff0ea62bfc568929b1dc3292c633899513ce08ec25e8021082a105c55d8ac9157e0c24770529b8e0e2bb491a927f24922ba47d085650d6619e457e8d9915f52bfe0ac837d0e0e09cc5798149246a051485e820103fe0f1455d80210476265c4ca8cef13c62bfa0acc70702de2bdc1398af3029248d40a290bd013e08040ff920702b22aec010823b132e26544b58cef13c6045c94d85d715da03142f48ad1250e42c43a9882702f62bfe93f84bd15fe2ba20bdc707119223a40bd529b80421c1c91a820103fe08ec4cb896b022a33bc2ec8af124c2184c07590b115ae1d4c414924911924552924c707246a49fc92486ea82b3027c0a290bd0e0e05bc57b9207029209cc57981ff040a0564568929b0bb22bc406b926121621d4c3348131025a078c0eb8103157e20a47c7841710ba232425e87e9257b2784958c9bb066949863839235040207fc930529b8e0e2b4491a820103fe175c576928d15f21d2c3fa823d1917322c869528d8bae1d4c41390438cba410a0acc09f028a42f4383816f15ee481c1398af3029248d4100820501aa05642eb8c5715da078c0eb8abf199e19ec94390b10ea6209c32e8e0310be04b456b88c901ca11946555287840207fc3a588ef047a265c677927f0aca49c67d08ae882b3027c0a290bd0e0e05bc57b920704e62bcc0a49235040207fc2ec8af102b219a457c92618e9623bc11e8997133233bc8c0927f2493163c90752298a6a2baa0acc70715e2176406a809f028a42f40b78af7240e09cc5798149246a08040ff8131025a078c0eb8103157e333c358915f15f21d2c477823d132e265467789e30dce056425e515f8ea6457a903c707073e0e841c98387157642c45688ad70ea6417641480d51c0617647c3c8030cd2217257fc70702de2bdc7908145217a01042008aff15920c2482e4aff8e0e107420d8afb157e2004619416f8e0e09cc5798149246a051485e809f11e205bc172874915fe2ba429a8aeb1f0e0044924923724520df41cf839315762b44903821914962b246a88275190d49267c380110e0e09cc579809f028a42f40a4816f15fe2ba429a8aeb0e920b9495888f1246a021c0d181c9038606dc55d804d158625144f792490bae315c07b8aed06fa04a4863865d132e266457c8a0714fe36b486987cf0bd615b428b52498e0e2ba429a8aeb0e920b9428785d914722bc4286928309e614046868c690a2d48a67c380110e0e09cc579809f028a42f40a4816f15fe2ba429a8aeb0e920b9495888f1246a080c0ff923706fa0e7c1d08393070e2aec8588ad115ae481c41482191496319c56489a31aa2279c13c8eb116061f3c25c877315fa2b343cb845915f623cc1168379118a03e407a86d89f0f1c1c1398af3013e051485e814902de2bfc574853515d61d2417288f1246a01047c3923706fa0e7c1d08393070e2aec8588ad115ae035400b84fb0bb2380e32e8e029f0f1c1c1398af3013e051485e814902de2bfc574853515d60b9402081a30392070c0db8abb157e2b0c06780171f363cec05a837d00d201dc8638acd131e351482f4aff8e920b9495888f10e0e48d42a3854d0a961f4453e8a77140e)) (q (ReplayFast.packedGroup 6 0x30dc4f1823d1e861cdc46487dc997f386c1658f21040207fc05b80791326333c4d68469186e32dc11e88c90e6e1f924b8c5370f5615843838afb1e421efc1018201040a00b418787570fc21f943ca88c900aa08547e38ceb016e47dc12a837d034640d403480790b0e1cc41158af3199e2b5c2348cbf06c227244e58dc7135e260c4ee82a90312060425b86b70812107c3d0813712e229aa65fc70701ca039c0768abb15e2048c3174cb7996e264a2b3cf2100ae37542b38ea92175159e6ea805718ba42f43838afb1e422b34165856715920c243c580bd182a00ac0038f6511920a2c1488ad304d6100421d899524ca278c25e456785963c8404f841d1b7e268461b85671eca2b4a2b3c7070a6a2bac165809f1e4210746df899d1a8a49dc56189a1186e015c101820103fe02d403490e3053e32fc1518ad7249e2b6c2b38afd1c3608f439b8e3715e6456c2ae92529c6f1c1c165899d1a8a49dc56189a313c623a470b8abb01ea3d0c0e18abf019e04ec7d7816b0c6219d49644e1b86fa481a70bc8e9073e07247a14dd58e0e14d45758c5d217a2bec7908acd013e068c6ea90bb0596386c70b8309159210746df89a5133a33bc6a2927704e62b0c0ef81d703a22bcc55d8abf11d24ad47814e1b85961c1c29a8aeb00ae3c8410081ff003200bc004802b1eca08ec5728abb132e263c9528d4515e649dc0ef8ac29c2f1c1c56682cb034614d45758057239a02dc6108af3010a2aec47492b503a20e7c55f8681083e3c7c2b24dd580ae14d462e90bd0e0e2bec7908acd013e080c0ff802d061e1d5c8e68c2113de2bcc55d8ac911d20734162841d1ba9317679087070622317485d802d1c2e14d402b8d831c6d385e3ab802d06223c8429b87ab0fc21f943ca80551f8e135c6bf4c5d86221c1c57d8f21159a385c564805502de2aec810853715d21eac9688ccf1c3608dc05e802f15ca317448a891915f22bcc1d2921f203222c262ec70706223c8402a80bd005e2b9429b8ead0b0e001c00292d1199e2ba40b78abb15f61f943a98af9074a487c4cb8cef11622bcc83a87030be61aa4223816909c20a1c1f781409163194433e81b10b36238437642379e420c449688ccf0f5608040ff8707034607d40f48af3157e19f495a82370fca1cdc3aa875315ca22c457c4237a56a3c8418892d1199e1c1c4648903122a2bf457c92cd074a292c52489951c4233b490f8c5d046e00844258ae50fda1d549228aec9c373c8418892d1199e1eac383816f1576386c0d181f515e619f495a909f24161f9457e88c9122a11fc9668af914960e9473d509fa56a19f438387550ea64b2c5728af9132e166c470909e9c373c8418892d1199e1eac383816f1576080c10080bd1d5a01a42c38e1b0fca1c8c965898f1a8a0a7c22c847f118a2bf270dc20304021c1c481891515fa2be423f83a51c36487a968c1dd1ebd408602a83111e421c1c29a90212202001c48c8e379c6e02dc877d0ef15e54b3635b81b10dcd4b2e10081ff0e0e1cdc3a9823d074a2be270bc3110e0e2bec7908acd013e080c0ff826d05864b2c29b8ae90f2a1eac3be8781182a3ff43f0827b15e623244818af90eaa4b344d2867d15fa48845728abb19de166c01586e31c2e1adc66752cb8e0e2b3416183111e42027c101820103fe14d402b8aeb02de2aec966920b15fa1e7c9658277133a3514151806900e23ab4967c1dd15854b2e02b85350e0e109c2118411157e2b449658adaa59b080c10081ff0e0e1cdc3aa875315ca2be40108651074a08fc4c88999190236b413d827710f621dc42552cb83d2442c06d922701094b264d2899d19de351413986e2a58f1b2c38052c599664532961ccef13494b063f792b1134145be8268bfd034645ba95fcd191ac14a6e1698b030ad2417a930ccb311fa217a924c1c90dd944b606e8016a11b393465988fd0d961bea811c1c319c135ae94a87491ad6266251fc79d040607fc51f4f2781ba05ca672c1b1211928fe3b9827b133a269c6a28a7f20be15a43e649f184f6267e4cf87cc82a7080c0ff87070f9e29f453a8a071902145c13b85e509e6054c34789f1147d338691685a10cfe427c4d24ccd91d6193c3a39236955b2ab40884c299c6a266250dc20103fe1d243268ccc93d3080c1008ce50f99250e20a82788a830f0c1a944af874212ba139c203040215c42b982a282df07bc0acc02b0179052610081ff00423c9c12041459da6045a04fc27300821c1c579809f028a42f40a4923502de2bdc790815921760c3c3ab80bd016e068c2a08af911de250c29a8aeb0b1e27bc56489e90fc21e1c57d841d143608a41158acd15ae0b141c58ee494371c1c04f816f15ee3c840ac90bb061e1d5c4a189ef1592051485e8041016e02f40d1827315e6150457c88ef13d21f843c38afb083a052429a8aeb0b1e48d40ff82051c4609541be82171dca2b4416287ef159a0cd403b89bf199e33bc35a924893d31c1c3cb872d0f5a1ea47118acd15fa0df4162924f24d1250e0a290bd04e61c1c579854115f223bc04f804102de2bdc790815921760c3c05b8069017a068c3ab8149246a021c10182010a6e2ba42b087ab1a6a01ec03c927f0fca2b346678a4b18ce11a44d789e713260aa41628ac91f8e1e241be8afb123a12dc455841f0f42012c4a18a6a8a83027c020870702de) (ReplayFast.packedGroup 6 0x29c610081ff0e0e26844ce8c371a8a08fc00c921c94c31c1c29a8aeb00ae16342ca8af3125f07d449745698f3a080c0ff827b133a269c6a28a7f20be15a43e5477f8e0e1d24572802f1ca213dc843410b813e1c1c29b8ae9245a1dd44d089a7186e29fc085830b217629841be877e94c30c2c85d83fb040207fc383856715e6393468581f5047e00644e78d1915ca167404e8176939f1c1438186930d8a17622b3c3fb0e0e16842b38ae5005e3944283929f15f21d1c6894567840207fc3838749218e08fc3e88019004223ac46c8abb21622bf40f7882113da17643ff866910b5042e04f8ae9245a269c53f899d139e26846768c37134a25ec3ba8537040207fc383810b0b1a39347288af315ca28c485d83fb0e92431c11f87d106fa008446c8abb15fa07bc77884e5092a159c6674a31813e1c1c0168a2f239637f4568800d19d6068c0f781e915762afc060867f23ad28be383923507920ebc1dd8af915ae2b4447587452421042e4d38a7f133a273c6a289a11aee30dc4d28cef0402081438392d1199e159c08590bb005a22bc0068dfd078e0ebc55d8ad708f2039c1be8360915f00b49688ccf133a35144d28cef04060804383816f19d602dc6c08abb034607a403485890b0e2bcc95a8abf0546168433f86ed0f8222ba4a5d1f70b063972085c70707f6042c3bfcad3218e34342838ae487f71c1c48583fb0e8e2be2085c37d25a2333c101820103fe1c1c08584e509ba08fc0d181f503d211646b98af3157e0a8431885a10cfe1f043764567840608143838401089610d455f8adb026a34fa1fdc707119224443e885a115e5042e1be870709ca13740d181f503de2bcc55d85a1071a042c1fd8ad680e71c1c566809f040608040ff8f210ace01cc85e8311121e46d460a85370ed21e243d58ac90fca1cdc3a9875715f242ec161827b134230dc11e92cb07362aec7718ad080e73c84383807305820b141658ac9217601543c4802d0eae27bc69a853680e725c404f820303fe1c1c62e8ac90efe01cc29b8aeb00ae1e844d58c8104ee252c20d841501462afc56886a32495252e3bf830f2176144c383807315d625c43d089ad186e2b4c4d789e318ba2b24790894b0a2925c6383845908c611742358ad715b62bf4417886b0f5223d445f494b80e614dc3c380570e0e2bac3bf830f2176317456488c912961e8422c846308ba11ac56b8adb15fa20bc43587a9117d252e2898f21013e080c10081ff0e0e26b44d58c3719022b4c11e8277016a1cdc20d8c63157e2bf40f588dd15e51e8610182010e9b0a7c2ba82a080e71dfc18790bb0a261c1c62e8ac91e42027c10181ff0f5632fc0398991131e26546408d4513c609ec13b89930ed2106c20a8abf15a21d3446487dd0e4a1d4c2c58af911de235c57986cb15f91d3602987070a2a12ec01580ab1576492c0e485818d362bca039c7ab197e1dfc18790bb0a261c1c62e8ac91e42027c101820103fe08f439b807300f2264c66789ab190209ec3b487dd1192243465b81b715e501ce0ff877f061e42ec2898201047a1cdc56987ab197e14d4574870718ba2b24790809f040601cc28a89e313ca268c677827b04ee1da429f854908361f7455f8907121a014c57c8af3016a488453045158e0e12ec25a81a30836494405a407383fe1dfc18790bb0a26080411e87370f5632fc3838c5d15923c8404f820311921f743b4827b133a269c4d18d4513c60a7c03982a08a270df47b2920680e7232429a8ae90f56158479087bf013e021c10081ff0e0e2b4c11e823b0e6e1f743b489712162160457988dd0f4229b45388a3112961d3403985150042144c0db8abb141a12cc33a867f0cee100455f8aed00a6078c7934581945e142c2c092150bb128be383858b253e1b1457285d900421a4c55d81f124bd25c639b870711de1d2c5798d7515c91dfe3838c5d15923c8404f820103fe1dfc3d58cbf12e228bc4d088c9186e1f9439b87530eae2be481c90ba997f1c1c22c846308d211742358ad715862b6c57e86d710d63642517c09f1e421c1c62e8ac90efe25c44ce89a31a8a278c4c98ead034612e425d841b1eca2afc02980b692e3027c790870718ba2b243bf820303fe09ec13b87690836305455f890700a625c457c477f90e61efc101820103fe1c1c29b8aeb0a721e1c60a88c9121a23d45798afd08d61e7c35982a1135626cc6408ab304f609dc45c877f080a219c5178a6698bb3c8410182010e0e01541848789182a232448388f515f22bf423589710a6e2bac621879f15a20a841cb89ad24d230dc0d1921f017925c67908c15119208040ff87ab0fc21cdc3ab90bb074208f473d898f13c6351425d899303463ab22b3cf210e0e2b3404f820103fe2bec62e90bd0ace14dc57487ab12e242ec1658cbf00323d9411d8991131e26546408d4513c6264c70d8ac906123ab40d19021097a12ec20f8d40a043232493387530fc9386e10181ff0efa09ea65fc2cb15d214dc3838afb1e42027c101820103fe386c65f81a31baa0c2456487950efa107413d89a1133a268c61b8d4513c608f44c98737016a1f7402988c9157e12d40e1846b15e638de4808afc9bab068c3838ceb1d5a014c03c8abf0352333a65fce1b059614dc790809f1baa01541848cbe9bab2ba43838afb040608040ff8ac90f2a1df413d89a11346))))) (q (q (q (q (ReplayFast.packedGroup 6 0x75c37592b515751506478810b0e0e14d4575879d05a61f3c39b85410c6248d493145418e0e14d4575879d05a6042c47887cf0efe42ec3e6876900ae027c2a087c3159228fc6df85c915f6106c57c8abf0e8a1a8c57284f70abd1f0e10a8bfd060237f420080bd06fa068c77245c985a61c1c51f8dbf08ea2bea2a0c9a5133a351482f827300d202d40d18a4c88eb1c1c200841b082a2afc56880db042e0fee400854082a71c1c0398af702162b3429a8aeb0f3a015c04e90bd05a647341fd8ae50b9226cc53f815319662be447687450f9d054e383853515d61e7402b82d308ea2c0c3e58eb102a61da457e926d0d8e17622e4c7070a6a2bac02b82d324b2417c561806924f111d6383853515d60b4c04f87490e8a42ec85883011592172451f847515f629d44848c811c1236fc20d8abe8b931c1c29a8aeb05a6080c0ff87c311b6054c13d8afd0d9e26746678d4524b111d6383853515d61e7402b82d3013e1f3451f927315f61a5c92f81a303be4a6466741538e0e232447386fb0d2e2bea085c7070a6a2bac2ca859115e60fec572409d8e0e01cc57b809d0a6a2bac0a9810b0b2a16445798ae5005e0fee27b8d190a5e1c942e4410b8e0e2b340398af707f642ec04e85350efe054c23a8aeb0f3a015c167810b15f61f2c3e787690ee623945648af3060a346c00391cc88eb1c1c57582cf040207fc53b8a73186e351411f905f003201c4967921c82a71c1c0398af7159a027429a8aeb0f3a0fec85d877f00ae0b3c0858afb013e16347268af311ca317451f87cf159229cc18281531a8a02cc034905e813b1c1c566807315ee0fec85d82cf02162bec04f820103fe14dc574877102ee02742c68e4d1ca215fc5798ae511ca48d43e88f4914ee29d40d18c37190208fc9168ac900aa0c1400c80b2813b1c1c0398af707f642ec29b817715d22b34167810b15f6027c45784750b4216745798ae503ea027468c922d1cc20c1456444758ee20b3c383847521621f2c3e8879b1192239457e8af30d9607d471d48af8e0e01cc57b83fb217614dc0bb810b0f1e2ba456682cf013e08040ff8a7714ea30dc640823d245a2b2402a83051a3605bc10c8abb07322b4223ac771013e08040ff870711be1f4453b8a75186e320411e922d074a2b2455d8055060a05ba0bbc7070e8e1d248588ae5005e394405dc507253d02764ce8d45134230dc5748537059e080c10081ff0e0e393468581f5047a08fc1be80190176027405a817700d201e42ce829f199e2b9423f8d191cea2bf204ec1f51c9a2ba429b8707001e02742ce8ae50a0e11d205dc1f51c9a2ba429b87071b5202ec67585830b3a003c57284759a3217221fdc70702162bec0398af7159a027c101820103fe00b418583fb15920b243b9827b133a351423a853715d224bc5798e4d1db622bc9688069001a333c14f8dfd08f20ebc56b492f813e080c0ff877304f6269c53f89a119da26944bd830b005a1c1c47285a1146219f43e88a0d15ca1cdc2738e51248511d6164809f0e0e14d46c18aeb15e6239451f43fb8616015410a8d1b0f1e155429a80b71afe0774042410b8e0e01cc57b8acd02160b0416782c921762b24016821500aa11d46fe8537078e0ebc1dd8ceb15762b5c56881f503d22bcc55f92b5254d042e383807315ee042c564830508ea14dc57483fb034607d40f781e903ba2bcc55d8abf199e4ad433f8569217600b410a92af1bf915a695a85a1040207fc383892f0ad22b947288507253e2be43a383a511d649f411e4569a56a168410081ff0e0e1d240108568925f4ad42d0820103fe1c1c00c802f15ca1d242b4ca1b047e13a44cb8aed19de175c6728af087f71c1c0858ac908ea2ba429b8305089201540398af7159a08040ff8ceb003200b4017800721762b9421e82870b3a1d24135823f133229fc1fd87cb09c21e6c2448afc88eb0c1422480550e0e01cc57b8acd0a6a1e345308d1b17fa0a3400390bb04d6054c6d7907f010a2bcc2438def09b6439455d41538e0e2bac182805500e62bdc56681f503de07745798abb010a4ad405b92a11ca22b92085c70700e62bdc566810b0a6a015c575879d02a642ec016830b1b062bcc2ca8475034607bc0f481dd15762afc6678085256a01c435a80b720be39444d88ae519de15dc37285010cf6479a23ac7070216360c579830b005a14d45758057013e080c0ff8dab1b5e39440348ae520be26b44d58ced190228bc13b91cb1bfa2b44008842108e9054e383807315ee2b34085853515d61e7429c8873013e08040ff877f0ad21da4530892f0f9e29f453b8a7319de30dc6a2823f20be09cc00c80710ade2b0c0ee921d1c9a39445798ae5246a1bac0a986e2925f1c1c0398af7159a042c04f853515d61dfc2b4876914c208c413688c9125e39347288af315ca236462e923515fa4a8455d81ef21ca29c4561849509be3bc422280a704363fd46f28f9a94e31c1c91a92a1157607bc62e879d040207fc03886b520be26c44d68577186e140411e89ed15e124be464870700e62bdc566810b013e14d4575877f0ad21da45308057125e2bcc46c88eb15fa42c462e8a7103de077455d8085256a02dc95084d315ca32c46534a718e0e2b340398af715d6317404f820303fe29c413b84011bde02d455d808521ca447a62ec707003200bc57292351f15) (ReplayFast.packedGroup 6 0x23cc866436b8e0e2b34039809d217a028c053817f21762bdc1698e5115ca3934579923504e614d457488af0af615f42bc858d034606dc0e181c915862afc55d80cf005602cc18a84ad15e2175c07b8c5709fa06847d780170cba188410c87670e6a0dac1e844ad8e921c1c91a88f10c0a17649419295132e26645038cef14fe1f442a48545087f3e74371417f8e0e2bdc1698e5115ca3934579923504e614d457488af0afa15e4478858d010e00b40bf84e7002613f42fd85d715e212b421f81a3036e070c0e48abf157605cc79d83c1076a1004568894d15ad12b600a8013005a1c1c1be81cd1bfa2aec0588f3a887f00b43838af705a648d429a8ae9115e23c40ff84ad11162b0c44886ed1f7e152433e8abf15f6074473e8173159210fc6008ada912300b404f87071496319c4d189e7245a45bc564488b88d21ac479944ad805a14d4574870715ee23c4169809f0ed21e3c3c98cbf209a12ec4f189e51dee33bc33f86eb157e1ac469c417f805a1c1c57b82d30a6a2ba4457856111e2080c10085c9095a1da43c78793197e413410a89e90346005c3cd84bb017e102c4f189e5157626bc4b58cef053e044492486eb02fe184c33b86c3143e2902256c02d05a614d457488af11e2021c38384ad034606dc0e181c915862afc55d80cf1bee3d145688ad70ea225322e4c02d0e0e073455d8df715a20e5c1bf90b115ae1d6c4148f7c895b00b429a8ae9115e23c404f8707095a2b4464780db157e19fc67086ed1592319c4f3916e895b1c1c2568abb005a14d457488f1013e07fc10287511f0a278c4f289e1134633bc4dd922d24920ccc564867f017e48bc55f44ad805a14d457488af11e2027c3838df708162b4400b8751042a3e1456489e3134648b2139c7071ca22b947268af3246a163429b8aeb1f66015c2aa855104e642ec01685c884e71e7447882d30e9235ac5818a7d14e633bc6a282730f4212b437545c98f3a23c4169809f010e1c1c2e48abb1bee2b443a8888b1dca068c0db81c31586253455f8ad7019e3d12445c2d30e0e0df41cb893f06fe42c4008821515ae2b247018a3f0bb22bec3348e068b931c1c0e681c924d23b9422c846308ba11ac3a88ad715b62bf4568882f04560ea46e140a78e0e028c7288ae51c9a2bcc91a809d217a01cc57b88f10b1a2b3416980690142029c052857f0a6e2bac042879d20be26c44d989af19de29fc4f18b030efe1d1485d90b10b92285c3568af10bae2bb428a8abb0392492433c8afb039a1c1c25e89df08ea2b222e4c707246a15ac28086eb15e247ac55d851581ee368a0a9c7070d561b542bb850115e1028e3838acd00e62bdc04e90bd05a6028c7b28ad3131e35140a980691326417c575415385a63d94569899914fe263c6a28997140e1c1c0178ae5005a42ec3a4802b157600640a9929b15d614d4574859d19c61f443cb879b0a8a2bf428d8a1b09fe2bcc365858a82a700b485d8f650012000c169870711e223b447388db15e642c457d8afd02a614dc57586970f3a38146694153a11a1ed436586930b16142c2ec40a3813a42f4383807315ee054c29b85c915e6028c28a88c911da239c46d90b115f62bf46598821211a1ed436588bd1116162c39288568a2b028c04e90bd0e0e172457987c302a62ba429b8acd00e62bdc169809f0a2a224425d926913c61e5c3cd899513462bf491686cb1592162c02a8507016e2b94180929691231f0c04f870708b211a422e846b15862b6c57e86cd03be067c3da80b5027632fc02a8abf15f62b2420d8dd91c351456051809d217a1c1c2e48af30f86054c5748537159a01cc57b82d3013e068c6ea80b500a6002c02a8abf24ca2b2418a81a9245a2b0c4d18f4513c62b5c23185148147027485e87070b922bcc3e1815315d214dc566807315ee0b4c04f858300f2264c66789ad135611a461b8c81245a2b240518cb71a1a375418090ba8f871c1c56a81f115760e7c0e690ba81471c1c0a98ae900e62bdc04f8acd013a42f41698537132626ac640922d159201542c385890b922bcc46488ed11ce236c8588afb15fa32cc41089cf211a22f4051886b111e2244135828c8b93054c57485370e0e2b340398af7013a42f416988f10b4202ec2e480791326333c4d881b719de1bb437586770d62479a2e4c707159a01cc57b809d217a054c29b8ae90b922b9416980bb115e1684478820103fe02dc05a81a30f862b2418090bb0e923d2457d892f157e19fc3768a4b132a08fc94a802106fa0e4c1d08abb15a242c4518c219089e035468a492f83462ba42d085370e0e07440f18ccf157615a42a18a1a8f871c1c0398af7013a42f456682d302a62ba429b80bb115e02d40d180b711e2027c136922d19c20c544d18abf13c607440f18ccf157611a40e685148b930b4c05d88af0f861722457c8f1013e1c1c0298055157e408c56447c38e0e141c94f8af90176168447882d300f2264c66789b1135e11a40db8cef13c61e143768abb0cee347457645c98e0e141c94f8af90176168404f80b7016a068c2a090bb0eba0c04922852915922bb4273922d0eea19dc89a45418b4223c425783a10a9249f468640bb8e0e488491a90b101762b920a9c707159a01cc57b809d217a0b4c29a805715d6042c0a98af311e2150453e8a7319de351492c905f04e62b0c03480b50346)) (q (ReplayFast.packedGroup 6 0x2afc03982f51dda31ec9564285834601cc11482370e0e2bdc14290bd03ea2bcc47590b107921d6c835428580e60bd411b870715ee23c44768af321621f0c3ad899304a909f62ad876900e6015c17a80b700ee333c05e81a3045208dc3838af7021614d4575809f050a2bf43cc86bf04fa42f49278513159208543c68dfd04aa005c57d837d0e6e1d743ad811d0f8e2b9457c8abb14ee29cc6a8865119da30b44f1884b117221d425b4513840607fc16f89f084fb068c03982f5046e1c1c57b809f040607fc0f781f503d22aec5798abf256a1bac2898a4b1592268c6a8827d0f8e108439b8a719dda2b42142c07300ae0bd405b8077199e02f40d18229046e1c1c57b810b0a6a1edc14281ef03ea07a42498abb15e62afc5ff85130f2209a447c886b117e230c41686d88a2708a43838215209e37f412a8af90e6e420a142c0730f6e156c3b4805705ea02dc03b8ccf017a068c11482370e0e2bdc085853515d6027c85e85131162264c12a87370e46277c564878d14e20a1c15b828524f529c613282b310de22fa4efc20303fe0b7c6fa8c04932708dc3838af700e60a4c04f8217042a2b44564841505be36fc62c9240916301cc11482f506fa172439282588a2742f42ad81a300e608a417a87070a6a2bac02b8237013e144c10a878d1bfa47dc12a801715f61c8c3ae875b023a2b9457c8923157607ac37b86f10ca22afc458837d083e02fc0ff82050e0e04444b28c35194644f41998aed01c22b42458c70701ca03a43c0c62f15e1144e3b482370e0e2bdc04f820303fe2b243c882df11ee23cc13d8af315f2269435a9221149908de039809f03fe08143838f2105fa08dc01687570f5a316c11487e504aa0964464837d001a085c10a80bd016e2b4456481a309ae01ec85e8537082a1e1c6df8afb1342268c4dd89e3066a12dc3f7924f216223ec57e423780e60bf479087ad2176144c85e8237116214dc3c0807b182a1f8475684cb0e4e0af2458c07305fa3c84383853500ae420405b81f521dd1e0603987ad05fa3c8429b807b016e01543ca890f116108de79080730a2642f476c8ccf0f5a0bf43838019005e000c002802b000e2b9455d878113be264c29b807b1d5a08dc57d890f0f1222c63f28727181508de38380730a6e01ec8858abf15d207d4579867f0ed21eb417e8f2110e608dc3ca909f20ca222c3f2920b15b62be44648afd10ca104c78388b093271da4383802f15ca333c03982fd1e42027c10181ff0a6a46d43c58aeb15f62b244c981f503d22bcc55f858f246a1ad434084270dca4b0c13e49df8e0e30547fe87e111922be44e7c3a5147d264e383802f15ca333c04f820303fe1da43c5855d159232a455f842704fa26944d08cef186e264c579858f246a1ad434086e493271c1c612925d243e2be23c0c70700562aec00280031e4201cc76c8ccf05fa068c0d281b11d5a2afc579807b19521e042ae85368a2701cc17e8f210e0e273c0158abb0a26068c0d78ead00ee2b0a289c09f1e4201cc17e87ad0a26273c00c89930e0e00ac55d802f15ca000c4ef8ac9147e1f843b4878b0f1214dc5748afb00f63ab453887e5206a2bca538c073013e1c1c2cd92350cfa49245258a491dee3884274811515da175c57891c701d62b0c56b822d14c3127c15e4a3f840207fc38387370ea6090457c8997133219444b58dad022a33d450fc849143718648f349df813e3c8403982fd0f5a144c00c8993040607fc38382d715a626444ca8c8113c609ec25d8f430ed2116457d8c150fc223d43938afd249e0af24c9c203040207fc38388c9204230543f287690f121cdc4c98ac8939f144c03987ad05fa3c8404f820103fe1c1c4ef853700f6375405b805300aa2afc56482d70836273c6df88c913421f9461b87370479277e28980730f5a0bf4790809f0e0e015c05e81a313be1e1c3c58afb20422b2420e8f4318b236fa4efc07305fa3c8402b80b700ee333c05e81a30e0e14d457585130f5a08040ff8c150fc2232439b87550ea62b9457c89df03d6078c5798abb0c96163c35a80210dd6406412049df80e60bf47908057016e01dc05e81a30a2612a404f8707157e273c56489df157607e43288ec50292030c57649df80e60bf47908057016e01dc66780bd03461c1c29a8aeb03e22bcc325858f0d6a102c3758a4919da357c57f8aed09f6157c00b869d04322bec3f78ad0939f080c0ff82d71bad264e12082d71d3609ea4a6c8f310d6228a457c7451a252246628823a91170c4483b46bb840607fc71445418da2162a256c6770dd90dae727836084e71254462417f83e2195c09740b180e21aec0c440a78d8a162a051c6570c5d02764cb899919de29fc37685490fa101ce10081ff0e0e2b340398af7013a42f416980a30b1a39347288af315ca23c491a80a704e614d42bc857d15d205fc85d874906d63d2457d8cbf0a822bc405884ad00323d94628823e81631c1c566807315ee027485e80a30b1a39345798e5115ca09cc2bc853515d2029c0bf90bb06d615f43a4923511e20b4c7a48afb197e150457888af013e02c44978abf19c23efc5648a4b132a354494a87d1072610f410c8ad08a831c1c3a4923511e20b4c7a48afb040608042eb8aed0cee13a43768a1b14962aec4ca89af00564a54150854107260e1c3cd90b115a22b5c57e88291002) (ReplayFast.packedGroup 6 0x42ea2e4c473011e2ba429b82370e0e2bdc0398293013e172416082f5241a48b485d87751342269c0bb8c3714fe4a4c3e18af30b4223c43e845c988e601cc047853700f62ba411b870715ee027c05b8ead1baa014c02a8abf15920b7c20d922d1346278c2e48af3017623c467045c9846e1c1c57b807305261f0c0ef9241199d11ce039808f0a6e01ec57482370e0e2bdc149809f040207fc00c802d0006001c85d817704fa09044c889951902278c2398af30b9242f4172922d1592483475681a303be07ac6678abf248210042038875850e1bbe1328ada8b930be40fa8eac88e707fc01690bb0032080411b870715ee023c29b817704fa09044cb8cef140e2ba40178ae50b3a00ac55d807300f64ad428f852109fe150c6a586ab0dca068c0e48ead05f242f213ec70700562aec01690bb00e601ec3dc8f65071a42f456b82f9021708b47f2408f846e1c1c57b8073052614d429c805715d6023c00c802d005e00ac85d8ae515761dfc2c8810b216209f457992b50b920df47b2838d073242f456b8ad105f23b64245882907c2333c07f862703621ad482a8e1d15fa0b6c46c8ac908e645422e4d2b5046e1c1c57b859100e608040ff8241132e281c4e985210a022bc42eb8aed0bda052453d81b1217a3b64561427d846e1c1c57b802f15ca16440158abb005a42ec00c820103fe09f42e48241132e281c4e9850115e2175c576864713b605222e4c70700562aec01690bb00e60df47b2838d217a2b5c17c81f50b9109f611b870715ee00bc572859100562aec01690bb003201cc0d1827d06fa3d941c690bd15ae0be42e4c9170916138a13ec20103fe1c1c12089971322281c65189d309fe140457885d7104e2bb43238a330a4203942f58fed2412333c56881af01ce42f456b83bf07c1042e383853515d6164410081ff074a194412089971332281c6d6851f0a42140457885d715da17ac2f6884b0292232447588df03462bcc57d86971545023e383853515d6015c11b8af700e6042c04790bb0efe09f485e82f91db205bc05e80b7199e2aec0d181f503d201a45798abf0d6a4ad42e486ef15a203040a48ae509ee1bcc57c88eb1a991bce3ac92748ddf1c1c13e90bd00ae01cc17c80bd03d22afc0fa8af3034605bc55d8ed9199e023c85d823715ee042c37792b3077e42c2377c073046e1c1c57b810b011e42ec13e90bd1db2015c17c816f017a068c05b806903ea2bcc0f48abf0a6a2bac66786b50b922aec95a877f0dde2b5c07386f315da19ec061906e8de71c1c2eb8af1028e48c48588ae510064a7c3ac8cb1236d1bbe3838abb256a14d45758ccf0d6a08b437785d709f62bc407f80e91bf248c439787230a522b92377d2b50e0e176457688330cf6030c1f086e501ca41b22e4c70715764ad4667837d071a0e941cc8ad721622b44116848b105237141bc8adb01ca03fc09a85d703062bb44c2867b18ce1b9213ec2370e0e2bdc04790bb0efe14d4575805700e60a4c04f827d241a17241be87c3073e0e841c3839315e62aec8588ad715a223c406a89df1c061da43b985d915f613ec81645c9846e1c1c57b82e50efe14d45758057013e080c0ff9293132232046df86bb04f6100420d841d15a21da455f8afb01b63f6c3518af30abe05cc47884f703462b9491a923684fb023c85d82370e0e2bdc172877f021614d4575805700e60a4c05e80b7034601dc66786ef0e421bcc9498997133226545038a7f13c6490420085c904fa1f3c27384f7002a156c2b68ae50522145c564923508362bcc0f58abe8de71bbc0398057016e01dc66780bd0346023c85d82370e0e2bdc085853515d6027c1be87c3073e0e841c3839315e62aec8588ad715a21ad447881e30eb2035455f8ae51c0648d42ec86eb09f6292c00b89a304322b2420d8dbe8ddf023c85d87070dde0df41cf83a1070e0e4c55d90b115ae417456846ef80e6015c05b8077199e02f40d1808f217608dc3838af705ca1dfc085853515d60a4c9498997133226545038a7f13c63ac49208afd08021edc2e48c870f9e12ec13e87690ada119427384f7002a13ec1488ad715ca17645768ac9045a20bc28b841b0e6a18c43238abf0c563ebc55d45c980ae08dc3838af7119223c44768af3216207ac6598abf1b2e495a13ec7070a6a2bac1729293133229fc7588afd132a278c4cb8cef0346321c3e784bb0ed215c422c84650abe2b5c33a882f0dd22bcc37786f31189023e11b870715ee042c29a8aeb00ae01cc17a8229017a02dc0d18077199e0a1443a90bd011e095412c837d1325023e383853515d608dc57b810b00ae01cc17a80bd016e01dc667828510ea42f413e81a30e6e1c943ae875b15ca2be42e48dfd011e2afc45c89f103e2194455d408f86fa01cc02b82f5016e01dc66780bd034608c4383853515d608dc57b820503c607ac55d8af3011e2b5c1d48ad11a621d44680917715d927c61be870715f242f4039805705ea02dc03b8ccf017a068c1008205028622e40f8926d15762bb44dc8ad10752406c56b90df08ca039c54b48b9a17a068c383853515d6015c11b8af715e607e408e83c1002e34c456845c98e421c9400a85c9132521d60d182370e0e2bdc0f781f503d22aec5798abf256a1ad43758a4919da21d439b875d0eb62b9457c8a2f255121d638381f515e607bc55d92b503d2))) (q (q (ReplayFast.packedGroup 6 0x48ea0a3cc571b4a04c2052c5e71abd02863a383a12525027e24583a7011f20cc1bc4073846e1c1c57b808f0b1a39347288af315ca48d40bb853715d63ecc2aa80a1014a051c85e88f1029242ec2058abb039201cc10b821515a22b243a882df1dc901ce0398707013e2b0c03b808f1c9a2bcc7288ae502ee14dc5758fb3014202940a390bd029242ec11482f5046e2bdc478923524aa0954390875b057a2be4252849f15fa48f456b409f828e42f4383808f1c9a2bcc0bb853715d602840528e5115ca3ecc0a490bb08162aec0e4807305ea08dc57b88f10aaa015c91a858d013e07fc10286b50dd6292c52489a31376154405f8011155a37f407391e915ae0a441d4877e8aa3154402b82370e0e2bdc04f8f9b191e08543bfcad115920b7c35d440b846e1c1c57b8e4d15e623c42a8855500ae394457292350b1a01cc6fb8ad10ea2061c66781b71dca102c16f8f9b050b0854564418783ae270a0a4c2370e0e2bdc4788057246a01cc149809f040607fc3bf929505ca264491b8c81034607240db81c315762b0c55f8077019e05cc6d7840104ee48320a3c0a5014205dc29b80570a72023c7d9870715d639445728e4d15e6163411b8af700e60be40a390bb0efe061c6d7806900ee34a457e87b7050a2aec0108148850b01cc24982f90a6e1c1c572823715ee42ec3bf81871b5e01dc91a90e525723bc427185d718ae23fc57680d515f22b443fa91ce828f01cc17c80a50142023c0bb85370aa2015c7d9870715d639445728e4d15e6051c1e38df71bfa41ac56880110e6e1d6c1428af8828f02940508707011e39445728e4d15e608dc57b80731576051c2eb8aed0f86472c8358ad10e6e1d6c57c88eb13711f0e3838a2f07760f245468ad115f2328c2e4c7f52411051e3838abb00e605dc29b8057014211cc6678af101fe03a42e483af0792051a2e4c07302ee14dc02b80a108e6333c074870720d61c8c3ad83e1028f2be40a38ad688e707744e14285846e1c1c57b88eb00e60be491a81ef1386315c49c8ccf19522bc457e86b5157e20440d58d26814b05dc29b82370e0e2bdc039837d050a42f417c80a50e6e1dfc8e890ba850b0df4050808f02ee14dc2a88fb30e0e0a1485d839f070e0e4c1d08abb15ae2b4485880d51c06176433482b59006180a142c37d0142023c0bb85370aa2015c03982f5045222c43908258814b0df405080730e0e0be405290bb0452472c6fe906b15a2085439187210eb62be41c2839d15ae2aec24590b903de469a052c07305f20df405081770a6e1c1c0478e5115ca3934579858d046e2bdc11880a5157607bc4f68daf0bb201a403b8e4b12fe2bf43db92b8814b01cc17c837d01421c1c0bb8aeb0a6e023c7288ae51c9a2bcc91a858d046e2bdc1c68399074a2b5c56890b1045a20a46fc848b1b8a039456d8285034602940f481dd057a2afc66787b7026a478a142c07305f236bc2718077119246aa050c1770a6e015c29c808f1f661c1c5758e5115ca3934579858d046e2bdc0398019005a00ac05080ad015e42ec55d877f02920df47b2838d07320e9485e8ad715a242c4245822d1052136c15a8dc5088209a20a4c707246a08040ff8241132e26445038ca313a614842808af10bae2bb42f585ed2412052453d8ad1037a42f413ed07b157d05de383808f1ca22b947268af3246a163411b8af700e60a4c10081ff040a14d42bd8ae9050a0064016802b04fa42ec55d81770482265c4c7896b140e33bc6e385210a3e150c2748aed0bae2bc48e3860f0c2a185c56186e50dc60d9c0e488eb11b22b5c85e90b115fa20a424f9054850b01cc03d87b90a6a1c1c0478e5115ca393457992350b1a08dc57b8293050a2b2490680550166068c23990bb0452085494782b924aa37f412a826506fa13143ad8adb217a2be4478856913ce3e1420090a30806005c568921709f915a63838c671b5a46046a491e68acf1c1c4cc92332302479a239c07300f60a4c142920d0e0e2b2402a80b30a6a2ba40478e5115ca3934579858d046e2bdc0bb856706fa11ca2b3c1a30e0e48d411b8af7030e42f4478929505ca02720c3c1a30e0e48d410081ff03de07a40ee8abb157e333c010818688e701cc03d8293050a48343838ac900aa02cc3dc823715ee11cc17290bd03de2aec1c6810b15ad11ce11b870715ee05dc039807b05260a149068ac900aa02cc0d1853515d2023c7288ae51c9a2bcc91a8473217a23c41cf839307423d2455d8ad1216228c457d44738e0e023c7268af30a6a2ba47288ae5046e2bdc4978abf0cfe068c0f781dd157615a466742858a6a2ba4383808f1ca22b947268af30b1a08dc57b809f0eea0a1491689a1134e30dc53f8473217605dc86387d106fa23944788afb0ace42f2239c707011e3934579823715ee163429a8ae90eea0a147288ae5013e48b44d38a7f115e42c44d08d770af201cc03d87b90402081417a82290eb64a3c39a825908b2203c414837d06c62b5a142c26d00e601ec3dc82c105b60b7c85d90bd04524a3c60482b8811f08dc3838af700e6023c29b87b900f611cc2e490bd05f202dc756800d00aa2b2414282db217608a46fe84c5251d0a16383807308e6023c29b85c9217a35c45798ae900f60be405b8053157e19fc75681ef1576015456480bb03463b64667823715ee027c2b48ce1050a) (ReplayFast.packedGroup 6 0x3b341a0809a9cf3232446b90b1076e3f7a730cd5b0979393e48088c4995701bc64a4ab7897633c49244a6185ee2982526c0730e0e2ada45ac019003a0d260e2870715ca1d741a48ad1116a42c452684f70de629bc79c85bb0e66142457b8af3050a176457888f1256a32dc7274a4d99621c1c29b8ae90a0e358494f84f90b1a3ce42d785d915da2bdc5799203018a23c495a867701ca41b492448b58e0e0d24568875d038a32ac56b822b050a22d429b8ae9149a17645768e1d0b92192457989bf0b4633bc2564a4d8a0e08ac3ae87070bae13e49228cb715e24afc2c6857d0c7a2bcc39a88ef105e12f457e89e50d5e293245ac75d0e0e32ac56b822b050a0d2456881c509ee22d472e85d915e232dc31e8e4e850b1c1c16082dd050a095272ec8370e0e23b4477926711ae2bdc5798afd1dd23662727c7070a6a2bac0ff8205097a27944f08cef13760ccc19a80bf0fd2325c57985971e4932de3838415082e2b2465b8abe916b1c1c29a8aeb09ee07142eb8509206218a4576852915e61cd43fa85c90c92163479c88ef137a26fc4e089bb15ee26bc6778dad13c20ba43c28c450dd6211493788b515f932ae383834915a21d740e28cab09ee393c2eb850920622bb42948af30fea172406286491e7223bc4df89c113762bdc4b58dad13c20ba43c2811106be2112727ccab09ee1c1c1a48ad1038a07fc10285d915e2052431e80eb139627146e3896b1946277408880bf01822afc9178ac905ba105419a84bd0fd223bc64b8af299571c1c1a48ad10eba071429b8cab0bb22bc427c9245029218f440a80eb257e3ce44e589cd1b8e2bcc57b896b1b5a277447782e9022238ee422833109790d263ae81c50e0e085c6378ad70692036c4f68af91c3614dc5748cab0bb22bc427c9245029248bc79c89c915922bdc4d182e1116132ae0e287070bae2bb43248caa9c3713dc0308016995714243ae8201040a1c1c29b8ae91c3a2bcc2d188ef095a29246338d7713ce47d457e882d0f6a1cd41148acd05a23e9a4f6c7070eba085c6378ad70402081465883c313da37f412b84f709f20b0411487310e6614dc2ec8acd10be480423188c901ca32aa1a4c7070eba085c6378ad7038a2afc1a484e709ee13e429b8ae90bb22bb434280c31c3a2bcc95a85a31c3642c465883c3104e21740bd87e91ddd38763ae8d190b5e337a70dc707157e2ba40228aed220a2bec3428201040a2bcc35388ef0b4612b47778a4b1492291c3f48ef71aee30d43b491f502c22bf42008407114e21ac56d43498e0e1d7410b8c6f15ae0714100820513da2be41a48e1b0a5614a43188d190b1a3ce45798af711de38742eb862915da19ec9248a4918ce35dc4f391f515fa0ba43c28463159a49bc714c2290e6938762c687070bb22bc407081491f36272c5748cef2089386e38384ff0a0e142429b8aeb0bb22bc407081490c7a20540758c9713962bcc30dc6ad0c3527b63ae8a6f078646521a4c7070eba085c6378ad7038a38741a48e1b1c5217642fb852f1ac227b2714c6290a1214a439a8f9b1ea5386e3ae81c50e0e08a43998acd0a5614a41688e1a9c3b1c1c3ae821718de2b5c6fe8257058208a43998acd0a5614a470dc4631a3217dc2c68f3915e62bb457b867b23ba33c43c24e058d32018464c477d8efa30026fcc031245d37d616a8d649bdf164c28c856f013104be6f7812e997732ec6f7c005025537960e981729bb32ba4023903f1161375e02f82909bab192400e874519e937260ff82051a7e10542f783349b43080c100806b1b41370e0758ec099cf31143ce8ce69b7f14043568a378f3a28da6d5c2e109d219dc88e4da985d21b7c039853515d2174433b858b0dda44ac3cb8a4b0a9a35443e64c9380da1ad46494da58fea0e144254da38d6a1baa6cbc1b5210936464588775008e44d26c0c41706653506173820103fe1d246a04d7f851e0bb41354d6b838e35aa6bac1ed0d5135ce1cc92089ae30e9411d4d6b803602626a6c20103fe1d2c6a0c01f047d312e2cb85e90bda14642b5856f189534fe0ff8205082a0cca69cc419066934d618188b8895b072c47784ac9a63007c171859f040207fc0e2839f013608ec2a3899712d6281c7f04d298d92195c37e4d138f3e218a519cae90b3e007c29b8561040207fc16c827b21861514519414583fe081406287fb028a0ce2686c51f0c1e3f5a685c6790dd9309610081ff040a0b642118c249a031acc3754ce38fde11ec4098f511089338640a8dc90291334e0e386ec8907120c2478870997f232425c4cb781ba48ba653c3cd223618b40964c5d8ee609e2628c8fd19953116037905e984b0cd473c823a981704ec0ce4c09837e311257fc77d04f52b5610181ff0086109c13b4ad38032026254bc74b138529ee09d819e94e7007c04d4a3398d2270a518c6930c0527ee0dc8f5893e31a142748a0e93db3e6c29b49df840607fc16e841d04f1276e6888d609387148428d86390c8a27ea4d0c67d0dd9264e36584930f76230a13dc20303fe09ea4c2ca4912a6071c4bfd27f013524e635988cf0dc509ee023827a925f243c45cc7e70afa1f7a458c04724591f0e10181ff08363c323a8c20303fe1d423bfc0c1037240ea3a8c043084209da2a8c69b2005102e035829e846f418468c875d1ac214da0bbc8df0fde212a0a4c201040a)) (q (ReplayFast.packedGroup 6 0x316c14889070af2113c3a783d306da1cd2198c2b902fa029c526870705a22b3411482e915ee1d5c142800305ba2b243d6846f042a0b041298349116a071457d833108ea1d3c22c84b713ca2784252896b1aee2b441e1844d07522be455f8ad721be1e060a491e68e9f1eb411482b7057a0a042bf8c5a88eb0ae40be80a705821c1c52682dd15920b44566821504520ba457b8757050a000c57d83310f5a11bc0e2828704ca2b6c23a8ad1094a12dc22c845f1d762b0a252c707149a22d40e282b90692051457685d715e205f405382c105ba2b241688acd042a08a41748af70eae0a14001833104a607fc10289e513c225ac4dd8ec1066a03ac3f7929115ad11d63838a4d057205f405382dd15920b4456682c104520ba457b8757050a000c10a828704ca2bec19880050f5a11bc12981c507860ea457c8ad7065646c41a884b7100e27842eb8d7707f7052457843318e0e1004204887482fb2934383859f0b26483a053c2b90692293445a81c50e0e029c4b489bd13c62a4c7608117017e05f457b874f0a6a1e0425d84bd094a1004858833115f61e3c20f841d0812106455f8ac915b62b4402f821507860a441a582eb064a47ba198c401017e1c1c23a8ac9042a0cc41fd8ad08663100405f8707082e100c1989209157e2b6c576805f0bae1a84578817101d204ec56147818e9e1c1c0be8af7014e278c52681c5119223b447888db11ce42c45798afd15f61d6c65986cb0f6a208442f8fa3117a0f0c22c886b15a212cc2018ada8e9f1c1c0be8af7014e26f452688b5038a07fc102853715d635945668781119223b447888db11ce42c45798afd15f61d6c65988210e9e217c42b83c30fd20cd456847818e0e29340e288b502fa2bdc5758d65159a14dc15c8349014e25a47608a9313c612f425290b10e9e2bec20f841d0812106455f8ac915b62b44175826519791d3e200870708ea2b2410a80630f1a3c1a252c349149a1c1c3a28dd5143d05f615c8349149a22d405389691d82039452589e3038a1c1c0be853715d6129425d84bd0e9e1e0457d890d11ea2bcc6808afc8f031004383841f083a106455f8ac915a2017c632474f8eae1c1c7cc8acd12e211ac57d8afd083a1ea456483031f2d12963ab8a4d0e0e232472e8f9921622b340378099129e351468987a121c62bf422c8ad7104208ac7ea417d8eae293410181ff0e0e14d43d58ae902fa254464084a50e9e23242378ac904f62bfc13b876915f61f7423a8ee9247e2be2237c8c90eae1c1c237474f82fa2544640853515d2029c4f18a4d038a1c1c25d874f05ee0c0c5668ac912e22bfc57d474f814e278c52681c50976116425287ab0eae0ae41a488b512d23b0438391b115ae08ac13a8af101d2259c5618af31d763ba456687e508d638da13ac50b04e912960be8953183614d457487ab0eae0ae41a48a4d116a029c4b48ec113c607143838781008e151c25d8ac90a320c0c27f861723622bc47bf8ad684eb20cc39a417d8a6a2ba43ab82b90692293445a80a712d23b040728a4b13c60714383809b01321e040228069097649fc55f845902fa2bcc56186cd1f59029e15c8349149a22d40e2870718be3b3404d8099008201a476d827515ee3b9405386050ba617643e084a50a6a1eac57480470a8e01145648519157e0c0c27f861701ba3b0471089e1130a12f457984011dd21a540b9858b0de21f92252c70715ee01a42878231149a14dc575850d0a7201b46f7806f158613cc56689f304521eb417b8a63057a1cd4530874f094a20dc41a47c1949a1c1c46487810a6e2bac7cc806f15991e064648a4d0e0e14d43d58ae9008e2b24237c3030fbe1f943c48ee915f623a457940a78e0e0ae413a8af7149a22d476d81c518be0264034809b1d9a26bc1188af108de2b3411487ad05ee0af422c80a711923e5c3f285371dd215e4579873511de209c85840a78e0e175c5768a4d038a02640348349097627944b58cef022e17b42f485191bde492427f8aeb15e63ba4053446f8e0e2bc42eb8aed06923b9457b8069149a07140378da115d63e8456187ab0a161b4c574858b0a8e3ba428c8af30a0627f44fb896114be1d3c25688ef1492319c7108ced13ce3b0488b84bb06be03ca1a4c7071b810ae6526870706920a7601a8ae484eb1c1c6e0850f149a22d476d81c518be0264034809b1aa23b344d7820304021c1c74d90b11dca09d4575853515d2011c2a38ac90a3213fc15c8acd053a232446d87c115fa0a843da846e853b1c1c52681c518be3abc56184ff013614d4574854d0f7e02640348d5100e61f343cb879b053a2bf425d88210dae27942c5896b0ba23b0465980e50c2e1e0215cc21504021c1c11487b905d61cd415c8253104e20a4410826507862bc456b8afd15b62b4446d893a84eb293445a8ecd1aa2071462f809b01323a6c858870700da35946f7857515862b347788e2113c209d447888db15e62bf4410926f094a1b3c7d14275949a071445a8c5f013601046a887070f9a1da425e840104ea2b2410a8f0785d60a42778c229149a22d40e287071d82045c07285ed15da175c57880eb15ae20a41db90149dcb1c1c1a0851f15d215bc9144e9b8e0e1d1474d4edb949a071462f80990136354476687070e6e1d6c3ab875d15f22bdc57286511d3723b43e783411cfb15d49074e7b98be) (ReplayFast.packedGroup 6 0x29c55d80310332033c23787c1050a1aec25d84bd08b220ec0cf8acd15ae08a404785d9106a333c236845f15fa2b6c4178373064a2b4420a8cb71592005443ac2eb1bf920d60e78f448d771c1c0538abb00620664067846f0f820a1429a8ae9149a07fc10289e513c233bc4dd86bb039e079c6678af30b4602ec2eb8aed0cee1bb491a92210bc6178457290b1067227b456840bb949a14d457485a30e0e176457886b10dd648d491080bb15ca42c42bc84f914dd1aee4f28cef13c6268c0678031149a1c1c62b8f3b0bb22bc4917915d15922bcc13d85a30a92181a237ca4d0e0e068c0e5813118ae33dc579419f8e0e067a0ccc707014e2aec01887c1050a0f341e083b521622b4456b819908de2afc2c08835033f1164231846708b611945668afd15b62b0c36b807d0276073c0cf446f83321c1c0538abb076a2b5c1e08ad1079a42c401887c1050a29340df86bb119223b44778af715e61d5c3d5846f1dd22b243f2875105ee268c56689e31dd51aee142853515d2293402281bf03321c1c0538abb076a2b5c1e08ad1079a42c401887c1106a12f48d8846313c62b344d182eb0d762b222c0c70711da23bc46b8af715e62bf477481e70d9647b20ccc707014e2aec1da8ad707822b441e690b100621f042008419082a105c2018afb15922afc56d8215019e017c3778af711da16040cc8acd05d621d20ccca4d04060804102870708c612ec93489e313c21e6c4d78d7715fa368414f8361158601a4072813b039e12740cc4581949a1c1c0d181cb0b0205ca377c78906060a42142c707014e2aec5268201040a14dc1428aeb15a200c43e086ef159a01bc4b083cd076a42c456b846321c622d44d689af15ee35dc4f1875706c20d8c72e8619096a12ec57884190346072c57d914515e5258638386ef159a029c55d80310f820a145688aeb0a6e20ec45a87a115ee26b44d787571f8e26ec4f18ac9082a34fc25a84b3017e39740d18147216122d63838aeb149a1bbc566806f014e2aec01887c1050a2b4429b905f135e278c4b084010832105420b840315f62b2455f8adb0d461e3410a8063019e05cc147817103460fdc25d88c9114920ee383845908c611a42358ad715862bf411580f5105e0de2377c707014e2aec01887c1050a2b4414982290dde0bac17b8ac915ee105445a8ad7076a20ec4b08459011e176406b89f315863d140d181db097a27de4788af293e729340d99240811f03e4047498189f6260241dc4150a6e29340ff82050e0e278c4f089a313761d4435d8dc9066a2afc0208aed0fd213ec4f9866722c11bbe1148707014e2aec01887c1050a2b4429b883b15ee27dc564821500c609546fe87210eb60ed48588ad711da1bbc41a88758e0e100420188748ddf1c1c22c845b0dde0ada4fbc70710762bdc1148293014e2aec01887c1050a2b445268415116a2b5c1da825904a21d6c3ae8011001a005485888ed13e612f40d181b31e8a2b0a4f9c4150a6e2934039820303fe1c1c4f189e1134626ec3a882791b922afc3b48aed0d3e26068ae89718b9e157a45ac707050a2b4420a80a7157600c43e085370402081445a896113c226ec6bb8dc906c2286c1b149618e0e029c55d80310f82293425984b5039623b446d8af321622bf43ad83cd1042498245ac4150e0e1164232846708b62b0c57e8adb24de22d44b084bd11e223b457990b10d9e20847d14961949a1c1c0d181bf03962afc57980cf00c204ec34c816a916b293438389e313c2268c4dd87510d7634fc6e48abf008202fc576869f039e04ec0b5483b84521c1c0538abb00621f041428ad10a6e29340ff82050eae3e6412c825511920f341da821521622b5c5648415106a119c57e890111ea2bcc57d81cb0fde20e695e84bc906b08040ff82050e0e12d44f089bb1aee33b419a8363107620e23e0ca4d0e0e0b0417482dd05a22bdc5648acd0eae47f23a7c8ef09751296100820501da06244c0836088eb328c4d54285850a1c1c0538abb078214dc52687370eb61d5c3ae90b115d62bdc5728031042e0354174859911da3e6c6fe8ce7159a0bac564836d15e6072c3258569134e279c3e184bb097a2afc200840500c20d2c56d8017064a3cec56b81cf08ca333a1b6ca4d05d20354383836d14ea32043e18d79157d0db6526859905d21c1c7588c0315fa1dcc57d869711ee367c198c69701aa198c27d916c857304b47e78cf68517192c37542858e0e029c55d83c1149a080c100820515d600c410b80d518de095c6fe8ad704520b04566806f08c60a7c4d689af1aee278c1b0836301ca1864096812715e2369c0d1865715f248fc25d40a7949a1c1c0e282b9069205f405382c105d20b741688af715922b343ab821504521eb4142825308de000c198853715d63e5c3c58c5b05160a44774826508022bcc56d836d15f611d4568844d07522afc56b868108b635ec2b244758e0e0ae41a4817d014e0b0452682e915ee0b7456482d1159a1eb423783310a6e2bac3ab8f9704520a1400182150f160a4462d8ee915e60a2c1328adb06da2bec200850f116a07140a284a515da12dc2eb845b08c2143456b8e2f15f90db63838c1311ea114c5688afd157e11843598f3086630ae40be80a7149a1c1c1688acd04520ba457b8757050a000c16e8ac9042a0b0412987ad020a12a419887890fbe)))) (q (q (q (ReplayFast.packedGroup 6 0x27046d688451192234c7cc8af682a714dc3838ad7048e029c85e807314c22bdc0a982f323a246cc24983c707920eec0408abb21622b440a48af10bae20b436a8aed0e6a23142e48509120a27045728af31b5a28ba0a9c707014e42f429b8a6115ee2bac56b8a4d040607fc56682d5188a26ac640815305fe2b243c083fb15760f1c12b8011001a085c5688751157e07944c3902504f2108c57d43fb8e0e2bac05390bd0a6e298457b8acd15ae054c3c08a4d05aa31144d88d6f0f3a01bc03980830b32091c10082050202026400e8ae509ee0fec27f85090aee2bc4309861106cd0fee12387070e6a29bc31483fb2161230e27f872f1b9615da080c105149a1c1c0d681c715862bcc24a89ed0d9e2414080882d11891e0638380a7217a0bfc5648a4d05aa31144d88d6f00de166400c8031049e02546fa8abb0086068c0d681c7157e2b0c8ac8af282a71c1c05390bd0a6e298457b8a4d15d60b5462289ad137626c43ce806f0b32091c49787810032000c0028031006a37d455d8ae5034606e40d68abf1586409424a922702a621bc4614781814e42f43838eed1c92096456890b1078e2aec2e48780925f293416a8c45136629fc3ce8599014e42f438388c911fe23e467387cd21622bec3a2877315ca2b2401a8dec848f029c85e8a4d0e0e27244e589c5139a268c4d78cef194636b453d8acd18b2091c579892f0a6e2bac6328afd14c22bdc16a8c4498cb29340378203040211ec3cf82a8925f1c1c56680a7217a293429a8ae918ca2bdc65b8ac9058e09ec57f8769125e2bea65bca4d0b46029c85e8707042a3e0412a8fe915a2000c01883c91a362aec8588789038e172457d8aed23724792632c0a7217a293438382d511622b2410a825504a600d45178ae498b3029c85e8a4d0e0e0b0418682ff15ee2b2462288b1241d091e3838acd1aa23b344d789a318be029c85e8a4d14c62bdc16a8c4515d614d457485a511622b2410a825504a600640018031006a0f2421e8d1b15762b94858878f06921d14123891108921f2c73d806b0f36068c561907115f929ee4e28ca3139633bc4b580a7217a293438382f323a20f1c1e483bb157642c456885c915da175c578863d01d611f455f80dd14f62bdc5588af30d2a07b462c8115035a2b0c24882bd056e01f429b9227205e09a262cca4d0e0e006400e825515ca005468c92bf0a5e16ec29b4ab18c7a293438381c70b5a23ac37586af0d5a1ac457e8aeb158601f48d94a7b8e0e293405390bd078e2aec1dd8ad1079242c42eb8af10c7a11f455f80dd14c62bcc0e381150032007412a8ae5001a005479c8eb90fca17cc26b905094c73ba46f44a619206469252fc757061a3ba448c87ab0fc9287e3ad882721e127b60f086cf1fe525860dc86bb8086025a2c0c1d3181511f606081b902210a160e98a7a848f1d1400e83410129066623e8198833f071c37541998402081446987990d7e204c45d8ab106c5029e142853515d21c1c0538abb149a00c43e08199033e2afc0df82470b021aec56882171bfa25845648fa505d62bdc566883b13da12ec15cc53515d229342d2820304021c1c4f189e5135e33bc150879b15fa287c2ec82b901ee42c46d3812c943f1c1c2eb8a1b15e2411457942b98a6a2ba452685a50e0e1764576850b01ee20b434291dd05722bca4f9cda7100604b407b85d893db1c1c47389f311da2bec40090b092c31c1c35d8ad1042e067c55f80a7157600c43e08a4d08361f0c62c89608d77091c5268707033e2afc0df8199014e2aec01887c1050a14d457481ff040a105c35d8333066a031c3f48aed0bae2bc450d8af30cfe287c2d1821515921f0c4d28cef0c0e232447888ef15ee42c43ab89ec943f1c1c0cf8abf050a14d457480a7157600c40cc8247040a105c0ff86bb0666031c5768a1b15e619fc2eb8af1066a1fa452681bf0f8225844f189e5134633bc3e18ac91f4a2bdc2d289f30c0d286e0ed928493e7232447690b10eb627b66d3886092c3066438380a7157600c46fe8247149a067c55f81bf0f820a1425e84b3119227b422c883b15ae2b3423387b905ee01f457e908915ed1aee5268707033e2afc0df8199014e2aec01887c1137a26ec4d189e10f8612cc564883b0d7516065268045037e07fc1028707017e035c06a8aed15a21a1420b8fcb02c1091e383819f157e06640538abb006207fc1028ccf10ea26f412380bf01aa360456842478e0e029c55d80310332067c55f8ccf10ea278c52681bf0f820a142548073048e08ac2c085d912c223244f68015042e2b4465b84b308b220ec2368acd13e62bf43dc8af7105e23143ab858493db08ac38382571a9e1d5c92d90b092c31c1c0538abb006206640cf8abf10ea278c52681bf0f8212f47688c0908022b4457d8217116b20141a948758f82293438389a3135e1f0c6d08ac90d772b3410a88748b03315c07c81fb0cae04b2123cccf149a1c1c0cf8abf037e06640538abb00621f0414284a900e608041028ad708ca160462b81fb0cae04b407283611b8e38fc0188657025a18b429a85d71c3a13f428580730e0e23248ed90b111da2bdc3ab8fc70f563ba439a80670fca091c00b458180e617640818127025a198c0fd419f83321c1c0538abb00620a14067819f11921604858875b1b4e3dbc0a3812d1f1e073c081419f8e0e) (ReplayFast.packedGroup 6 0x8ac56b8229159a029c85e8a4d07ca2bf44828af3256a16b40e3833b0292484c5788a490bae38846768aed1baa0a7412f433b949a16b416a87071392272c4d78cef188a1bb4575867d06750f9652682d50406080410283e4831b1c1c03e822b15ae08a456680a7217a29341018201040a0634485890f11f242c457b8afd05aa0f963cd881308f60a844e38362831b1c1c03e8229159a1c9c05390bd149a063457b830d14c646943ef87e515e62ba43b487890b1a3ce40e38ac915ca0b1c13d8047003a40fa0c6c07d0e661c9c05390bd0e0e06345728035033242c41f2852b0a5a13dc27c858d0a6e2bb42d7864904be2bca1f2c0a7217a01f40cc90b1006a1c1c1158ad70e6229343188d1915e616b40e3825f15da175c5788149139633bc37586ab0d5e1ac457e82731585097e52681c70e0e08a45668727014e42f48ef8a4b1492268c4d789bb18b2172453841998e4e1cc41e48cb110bd063639387310452029c85e870702fa0d240cc90b1079243c442c922315e62004576818d04be2b420ccc349149a00740be870704522b3416a822b15ae029c85e874513da339c6708ac915d62bc417f84490a6a175c5748aed09d226e44e18ad11d9a0eec4b48a9309ca068c6ea407d814e42f4383807d0e6e1c8c3ad87570eba42c457b8ae507ca2b5c0cc8ac905fe08542388abb06920adc6708af10bae2bb44dc8ad1077611046fe8003000a0a1c1488d090696201c195889307d6137215bca4d0e0e232446988df11d62bf457d8af3056e10f424982d5159911c610a82ff078e00c46fe41998e0e0f9456b807d0eba2b943ab8af70eb642c439180a7217a293417081991192234c46f88eb15fa2bec579843d15760f1c01881f3250a17645768fe30c8a4754574443d82fa293410082050e0e007415b8459092a124c6678acd035a039c035809906c235dc4a942b7949a1c1c46288bf0d561b2c36786c710d62bac6678af115b611c403681ad0949066638383e515ae01f43ae8ae502fa1d5c57b875b21621cdc05390bd149a27b46f08acd15d20bcc29a8aeb03320adc1e383bb15762b441a48ce11372479a0ccc7070922124c667819915f90ade383817d13da2b3452682e104da07fc10282b7057a09a421e84db080210cc21a842f157e2bec56892c10ea110f60398a4d02fa37845748535010201a41708707034607640f081d315762bcc55f834912c215a44ac43e58e0e01f43ae8ae502fa1d5c57b87230e6e029c85e8a4d00e60ebc50b843d159a0bcc24583e1057a42e41b98cb7159209a46f083e515d2136c29a818f010132de03e8723014e42f41d78707142e10f456683e101ca122c1b982f30eba2b943ad90b10e6e085466182270652006400280311a12110455d87e909b60d2442581a31d9510f605390bd075e1c1c3ae8ae502fa1d5c57b8737149a0a4c16a8ce713da2bac564853505fe08545748dfd0032000c018843d1a362aec3e8878f069229f42248a071ade0a1c1a0809b1f8a068c26d4a17814e42f41d7870700fa1d5c57b875b21621c8c46488d311be23ac57e8afb15e6123c52788bf06f20dcc46285d910d61b3c19480ff042e0354402844522f927b652682d50e0e3784673920e80fb029c85e8a4d0e0e01f41d789a915ee33dc56482e11a7e2b344618afd13da1e6c13a883315d61cd42cc8d1300de13fc31589b3142e331435f8cce918729341708707105e123c39a8379196e18ac4618af098f70ebc7c88c7a9a7f0bcc8e84cf785fe331e10a8252996f293438385ab0b322b942838aea91871cd427f8a4d0e0e32dc5758c4500de1e744d889b3142e230c356890515e532de39a8a4d0e0e14d42c2850715d2231457288c911fe37843a290b093db1c1c57880a7217a01f41d789a915ee29344f6825904ae41ac1608015159a29ec575853515d2169412388d911a62bcc858882921e129ee3cd870715e2176452686b90b32344c03789b119de15dc27f85010c121cd457288290a5642c43338d1911a62aec0cf8af293db1c1c4d48af7014e42f45268019000e00c401a825315762b9416082f305fe05f45668ac90f362674574853515d61ae42808d1300de366a4cec79b149a080c10087071162011c3ba89a5133a269c6b78d4514fe026c15087cd034606e422c88c9119a137c55f844b15f526a605390bd130f331c0038fe8848f029c85e8a4d0e0e096483582c105fe2b3456481538f3622c43ba899e80fb029c85e8201040a1c1c56b824702a601f457e861f0bb22bc43c08367101e20542c290b111fe41641b04781814e42f438380e501d603b455d8ac3078e00c40ec8e4a8c3f142c715407d82a614d4574870715ae091c05390bd0402081430f8abb0f020d9c1b180e708b211ec5618acd00fa0bcc15e47818e0e203c40b87350a162bc230fc0a7217a293410182010e0e0f1c018906b04b2331c56682c105fe2bdc23d8ac90f3622c44d482a082a71c1c56b8247014e42f410082050a6e2bac0a98afd0f022aec1e3803120d6095c566801108f60d8c1b0880f102e039439a8af10c3e04b23c0c247014e42f410082050e0e0fec5668c6508f626c41b18cef101e205c409873515e242c4284861f0bae0f248788ae515da217c579834902fa23240c643fb814e42f438382f323a20f241dd90b115a205244098af10bae2bb432485c90fea)) (q (ReplayFast.packedGroup 6 0x34fc566806f1b3631120ccc17d00fa1c8405390bd149a1c1c00e81c71bea2b34937906b15fa28bc46c81019a4a3402041c07d0e421cb43958797014e42f45268707006a063456480830bae13e4578852b0a5229bc3188d191a2217dc2fc858d0afa3ce48588af3157614dc5758af711d6071c2aa8f9b0d5a47fc10b86eb15a2292c4d18d510ea21f3455f8773222a2bea041c707014e42f403e872d0e4200d40c68ac903320c3457b8101010506663838aed0bb200d403e87210e5a1cac05390bd149a096477682551c920f1c568801521622aec2e48529046e19244df858d1e722bcc6778af711d6071c8ef418d85fe37b2080c707149a01f439091ff15da176401a872b0f2e029c85e8fa11c6640c487485990c62344457990b1157623ac0e391df149629244d789bb10c617245668ad1077641aa041c707149a01f439091ff15da176401a872b0a6e2ba470e857d0b4a2bcc294867709ce364203ec0a7217a2934383807d04521c9c3998acd01062aec018847115920b1c15b810115e606345728d110a5614b43e284e709ee13e479c8ae915da2bdc33b8d90831b1c1c0cc90b1056e04045799221031a029c85e8083157611c45648031078e01f43938a4d02fa10c42ec8aed1832473c3a28af7061a46943ef8e0d15d21da48e480470cee13a477c44318e0e066485882b702022bcc910818d00fa08a45668a4d014e42f40418abb08e22b24163822b15ae1c9c10082050bae2bc43c0881506ce27244e689a3135e36b462c88490e8a2bdc8d287df15d21da413d42b7833242c40c6870701062aec018807d04562b5c1148acd0e4e029c85e8201040a10c45799221056e344457284a50bae2bc43c0881506ce27244e689a3135e36b462c884510923bb43a28ad115ee1fbc4878afa894b1c1c0418abb014e42f403e8229159a08ac56b8199216210c457982b71a222b94910818d00620f1c3938201040a17645768c19239e1d1457b830d121e240c7068afb15fa068c23d8813094a0d8a218c707120a246457e83e515ed0ade0cc90b1031a1c1c05390bd01062aec2388ac9006201f41158ad704522b3439987270402081491082b715ee0c3448789031dda2bec57e8ce315a10ade52682c70e0e0f942d68afd13da23e43a28afb15ca14ac27384f715d219f46c84199831a1c1c03e8229159a293405390bd01062aec2388ac9058e0f1c1158ad70e4e1cc48788da715e63fdc42f8af7121623fc2d68afb15fa1dcc3cd847b13d1063605390bd0e0e020c55d83c700fa1c9c39888c9031a42c46d3885e831b1c1c464810115e601f41148acd149a029c85e8083157611c456482c70e4e1cc447588d515ee2bf418691a50fbe1f9429b8ae90ed216342bd804704f623144d284951ade365c66741018e0e01f41148acd149a029c85e8083157611c456482c700620f1c393873121e207cc85892850bb22bb462b8c19017e033c06a8abf15a2474c6dc875081071c1c03e8229159a08ac3998727014e42f45268073031a232415b8535234a2bac0418af70b32268457e81011bea006400e8ae5033213dc858852b11d6346457942b7831a2324383807d04562b5c39387310452029c85e8a4d0a6e10c457b89a115fa0adc57992b5038e23ac47290b115f6488c0cc85d915ca1b4400e825e856f1c1c03e818d08622bdc4d08afd0a6e23241158ad70e661c9c3988229014e42f403990f10d9642c446282b7092a2b9403f85af0b1526863938731014e42f438388d311b242c48788af288632ba429b818d11921c1c03e822b15ae08a456687270e62029c85e8a4d061a298c3ef87e515e61da42c68f390af64ad40e38ae5003a097c57e88cf11aa2bec858878924462b2457682c7008e19dc2748e8c84bf080410288c508b2125466780e71e35063603e87270e62029c85e8a4d0e0e063412f8af7061a298c57992b5038e268429b843115fa240c3f2857b087910c65268707031a2bec05390bd00fa1c9c12f8af7061a298c57992b5038e2684574833b148e39a4525867d0b4612941158ad704522b343988201040a11ec1b18361102e204c0738af121622b0c2eb83c9122a21640cc8aed0fbe1fa44068ae50ed21e5443e8e3d09d221940028ef708622b6a4d0c707014e42f403e8727061a298c579822b15ae08a45668a4d0a6a29845758afd0b2e34048948c64894b1c1c05390bd00fa1c9c1868a6315e608ac56b8229159a29344e489cb135e33bc19d8ae90a6a29845758c6515f90cee2d189a084bf1c1c0c68afb00fa08a45668727014e42f452687bf05aa097c4e489cb134626bc4bd8c59188a2bac29a8ae90f1e2bfc56482151a360104001805f1dda2afc56884250d1227ea12fc07d0e0e063457d825f149a129457985ad06751296383807d04562b5c1148acd0e4e1cc405390bd21e242c41f2814915fa2bc4363843d917a2314244886e86771c1c57d825f04522b3452682d50f7e1c9c05390bd256a071c19d8a4b148e268c4d78c3518b23114575853515d21e3c33e8aff1592085468d80410006017c7768abf15a210947ac433b8e0e08ac56b87270e62029c85e921323be42c4576829d8792455212fc70704522b3452682d504562b5c3938731014e42f4101820104be42c487888ff15e62bf495a85ad038e1e6c23d82a113d226c43b88cef15d234047d0425f8e0e) (ReplayFast.packedGroup 6 0x1f41be8f6f1b4e446c701880d15ae242c1bf90bc87f71c1c1f28af30bae2bb429a8aeb01062bdc04a807d06fa293412b8dfd04521ccc1608acd21d2311457289b1246a33bc2188abb1ede0fec4648ad123c224fc85e4431949a071c00e8df487f71c1c03e837d104e020c57b91d90bae2bb404a8da7223603544008c5715f6068c68543e58bae1c1c29a8aeb00fa0df452683e507f642c4413885f10ba43749308909101a42f457e821718de1f040e6825715ae2aec114846701aa2b343d0812d13e611bc03789b101ca333c4c186bf03110fee03e837d0e0e09dc55d83fb0022085c62b8ad103e60e5c85e43fb8e0e09dc55d808315ee40c457287450a6a2bac04a807d06fa293412b8dfd045208ac1608acd15ae339c1c2838b11922b4485e80d51d6909de03e870704ed0f9603e87071966195c8588abb04ef0e441ce824795ae2b440ccc21718dd02560cc8a4c810729343838757012a1764041858d02fa2b9401a850919be14a468c84f715e6168c57440838eae01f43838247010642f40c68ad704ee42c41cb83a315a22aec15bc217006231ba13bc7070eae091c04190bd031a2b5c03e809515da3d9c46485d906fa2934483891315f62bcc33c81cb04ee2aec0e692b5249200640038a4b04a6317c16082f70fa60264566827500de2baa13bc75700fa0df40188f6d2519091e383809515da17643ab807d06fa2934114822b159a2b5c12390bd1ece118c1bf838b0712232456890b11576085c06a88fb122600c46d39041194e27cc57e8af3025a2b9466780e5246a01ac35b8f5a848f1c1c1158ad70e5a1cc404a85d90eae01f41be830d048e42c448a8f6f234a1f7c42c8abb07062b4410b8eed1002000c0028795088213741a58e15050d091e03e8707048d02563ab807d0e0e0254398822b014e2b5c85e830d02f642c4123c391070a2aec56880311dd905ee48a829c812b025429a8ae90eae01f41be8a4d040607fc3838083217a063456b817b157600c406b87c104b2095c7e3846f05ee085c5648acd15a2011c41d8415072e09dc85889a3048d05ee3838757010642f40c68ad7012a14d4574807d06fa29340ff81c507460e540e690b115a2001400388292512200c1298af310b20d3c18182f702f6241c1928ac9159a2bec3be8ada812b1c1c2eb8af10eae01f41be8095217a029c0c68ad7056e2aec1d18395039a42c45688007006a20a440182530a1a21643e98734856f1c1c3ab85d715e2025485e80a7031a2b5c575807d06fa293410182010062035c3e0825904ae3f1c23782f7042e2b245668ad100de20ec20a8397053e42c44d782479b4e278c65f8f8e831b01f41be870706fe0e247ba40a780fa0df4383873104562b5c1bf838b07122b448588f87157502563838aeb0a6e1d5c03e837d061a34fc56680830e5a08ac53191a514c22b5c57988c915fa205c23d8c650d661e7c45d8ab31365020e3ab807d06fa261a03eca4d0e0e029c85e807d0f2e1cb4390808311920254858818d15ee0c3448c89a912061eb43d582b718f62bcc1e38afd159a2bac5768ad724422aec2cb85d7102611ec0e38f6315e10636526818d033316942cc9270831b0254858808300fa1c84396872b014e42f43838199048e0bcc3db91d118f62bf41e383bb15ae2aec56883fb139627146778ca30b922bb42eb818d09f62bc45728ab1006a14a457986f50a55091e38381990a6a2bac3df8083119201f4390872d0f2e029c85e8a4d159a1ef416a88f9125e311457d82ff136630345644199812a42c404188c900fa1c8439680a7217a2934383853715d21ee43da8acd15fa0b541f28ad7075e33dc1238ac9003200c44ce8aba812b020c464807d0e421cb43948797014e42f45268707079243c4485891511fe33dc69f8af315f62bdc3de8ac90b5a1dcc29a82e10f9a2ba453a8c811161020e03e87210e5a1ca405390bd149a1c1c0418ae502fa06642ec8aed012a42c41e490f11ede26a467b8d3f15e62aec57b8ac9159a071c00e8dab1bea49c204ac70703322bb42ec808315ca05f403e80a7217a293415b8af70862234c46f88eb15fa2bec579926f0f6a0b5429b8aeb188a3f8c34b806f136226b455d8d6f1376007404a80990b9201040d181b915a2492c55f44318e0e020c572819915da0adc57b874502fa01f4390872d014e42f42188cf71a7e2b2423ac9ed159910c605390bd0e0e0f1c1dd92bb15750ade03e87210e5a029c85e8707061a26a43d687ab0f5231ec1e383bb159a2bac57e8ad715762b4463284750b910666383808315ca05f403e87210e5a1ca43cb80a7217a29342eb8af1053a42c431c818d15ee0c343d687ab0f5231ec5668aeb15fa2b5c280806f0d7220443c08a1c831b1c1c2eb8af10c7205f403e87210e5a029c85e874503322b2417f8471031a31ec55d801915ae052467089c911a63b3457e851f0f6a140457541998e8a05f403e8a4d0e0e0b840cc85350f6a2ba457e88d31bc1066638385d715e218e403e853715d60664280801902fa1e5c52687070e8a0adc28f41998e0e175c578853515d6140429c817d00fa1c843948797014e42f4526819915e643c48588745046e2aec00e89d3056f27fc60d8d4514ee218c3e7926f11a62bf211bc3c703e64a120ccc50102fa01f43908797014e42f452687070c661ab40cc8abb078e))) (q (q (ReplayFast.packedGroup 6 0x1f41be803108e237f456482f308e90576383808315ee029c3ad90b111d602ec29a8aeb0eba2b9439087230e4e025403e837d00e60e442188ad7159a122c1f082f3057a0dcc040818f067e136a05dc217014e1d6c85887370e0e020c57b809500fa0df45268ae91bc22b2417f8471088237f455d80030722429c1438ad70f1e3f1444984dc814f1c1c0418af700fa0df4053801900060014018803515762b9405d8d3f159a057456b8391070642c456881cd0a6a091c57981531592342461890a6848f01f41be90f11966245c4138e2d10c1073604a8a4d0e0e14dc5758df50862068c0dc8af3031b2afc34c907a82bb1c1c0418af7149a01f41be80bb1a7e2b3416a80a7006a2b940188abb000a000c00c8095040607fc1158cf71592054c579815d0a6e2bac6fa8c45034606e44d58abf19021a6464c90250802317457d415d949a0b5404a87070a6a2ba44ce8afd0f6a230a0a9ca4d05aa025438381c708622bac29a8dd881771c1c053803515ca00c455d800700120014001801901062bdc04a807d06fa293403990bd038a0e8c1c4839521622b5c568822b105202ec2ec8af11006216442e8353119232cc2f98af302a614dc575850d0b9e37d439a855f24de226448f4153949a0ba40e28349012a1c1c29a8ae9130a489460d873509fe14642a18547225502ee053800700fa0df4383803115760e2456b822b04a60e8c858882901062bdc52682e9038a00d457283490032025405d8af324c232cc57e885f1cf2242457d815315d63e842c2850b04ea2ba431787970f721dc407d8acd13d211a466741538e0e020c57b8a4d05d202546fa8799159a0bac5648773133e277a05dc7070bae2bb457b8a4d05d2025447880bb15d637d46498acd158603ec80a40bb91e229342c2850b04ea16246d440a780fa1c1c05390b1017642f41c58397048d02ee05390b10e0e073455d807d06fa02ec12b8dfd04562b5c1c28ad101aa054c2ec8aed18ae33a40f981d9157e2bcc0ae8cce82a71c1c0418af7149a01f41be8d3f159a0b541f28ae9039a2aec2388ac91162269c53f8775014e42c429b8095046e2bcc4578ae509f2276a05dc70701062bdc526807d06fa34fc56682d507ca2ba40e68abb08e22b2445889a714fe1dd405390b10a6e025400a82170b5a176411b8af3115e276c57240a78e0e073455d807d06fa369c0538731104e20a412b8ad7002206340a3812d232242f2053c707039a2aec6d383e515d214dc0418af7012a01f41be8a4d2236217c3f488c9014e2b341148d3f0f7242fc12c82570b0a42f439a8ac90582004410b818d0a161dd44588047025a11bc5688ad70bb226944d389a30a2603d420a87ff19de2aac4f18ccf15f621fc25c80bb116611645798fa315f9029e03e837d0e0e073455d8da710be446c1f28ae90a6e020c039829302a642f413b8319042a095c6a7893f0e5a1ccc0538ad10bb203544f9880118ae04b403f878f0c4e162c37c81fb0d4a017c226834b051e378c0b842778e0e073455d807d06fa096412d80a70022085c25285d882a71c1c0418af7149a0b54464809508e223fc564815315f907361f28ae90e0e020c57b809500fa0df452681cd04ee42f48588d3f159a0fec8788af3038e4ad42bb829d10be2bb46588ae5003a36ac56482ff1cb515de52682d5012a1c1c464890b11fe2bec57e87710f361f346a88a4b06750fee13b90b100fa0df438387311052095c56b82170de90f9603e837d0e0e14d457583e50bb22bc427d83fb1576073413b90bd216234fc566857715e643c465989171052218456b88030deb0e0c56845778e0e020c57b8a4d05aa31144d8806f0f3a025435684310aee2b9427f8a6e87f70f942ec84fb0e0e2bc429a8aeb01062bdc04a807d06fa29343be87510dea42f469f8237159a2bcc3ce806f07f51bd61f285350f02143c28687070dea085c5688215001a176406b84fb010601f41be80730952029c1bf839704b22b5c85883191052369c88d814710be1ffc14987350bfa1e44937855f0df2247a3a8c7810a1e1c1c0418af7149a1bd410a8ac905c2085c568800d07ca176429a8aeb00fa0df4039820303fe26944d88751188a2afc566869f1a7e260485e876912851e06383853515d60f9457885d909f61df40418af7149a1bd410a8ac905c2085c56880d700fa0df410181ff15ca324468885bb1f6604c4295812d0c062bcc39980e50d5a09643d08781134a1d4455f81e5217a0e5c20a90b104f21ffc3b98afa8f4301f4526870700de01b45668ac305e603d485e837f15ad1e064c18d6f03461c1c0418af7149a0b840828095046215dc04c80970f3a00a40218acd127a2afc179896f039e42f466781890306117c09b477d8e0e13fc2808ae51a2214aa37ac3e50bb2035c3838af10a6a2bac0418af7012a01f41be8a4d04ae37f47cd8229014e0b0468e8acd217a2b94622879d00de08dc28089b115e60fee356857687cb1c1c29a8aeb01062bdc04a807d06fa29342eb83e515e60fec85888eb04ee2aec2d6821701aa095c6fe8f9b04521ccc1608fb9159a2b943a28ce68b5b01f41be870715a20e141cb8ad7217a08ac419837781f20ddc04743fb8e0e0f94579853515d6020c57b809500fa0df41fd8011042e2b442528abb072a42f469f8acd08622b9428490e8894b1c1c56888270bae) (ReplayFast.packedGroup 6 0x7fc10287070eb213e464882471f1e21746b08f390e561ccc46487e90ffe2bac0408af715f60b9c1f290bd07260db21f2c07d21762934173870709b2132c47f82bd15fa29ec56642138e0e073456b83b91b4e2b442ec8aed01f2380c946812f00262bdc0d1821315ca1d648644213812a01f485d8a4d05ce1c1c00f8d410e92265c4c88a071ade328c04d809905423b941c99235217a34ec57941cd9b4e1c1c568807d2176293410081ff07020dac0e684ff0e5e084c2ec8aed067e142485e8ae505c609340be801f0bc617b411d8c690a31084e1b5807d21760e041aa8da7149a07fc10287070bae035c11390bd05c6084c572850709f2324429b8fb31e7216ec3018af715e61fa43ff81cb11e22bec1b6c4191071084e03e90bb149a0d542eb8227217a0b8c3838af101ae1cbc27f836b0702369c10081ff0a1e05f400f850d047614d44cb8991131e2ba45038d6f1946371c0a982130a3203942a3901d02510dae03e90bb0702293410082050e0e1cdc3a9875915ee2b9404a8d41003e265c4c8898f140e328c6e382a115da175c57881530a3e185430b8366854301f485d8a4d003e07fc102818f0a4217ac2f68338844f0f2c6d385d901ae089a0e6c70715a201f485d838106aa369c52681cd1042209c57e85d915e2035c1238ae5003e09dc85e83cb044f089c081812c84ef01f485d8a4d040207fc1718f1d017507363838ad100fa42ec1c08da7149a080410281cd01ca09dc2ec80f7199e0cfc85e82e3036611941508361003e371c57289dd253e43a425d8f390a6e2bdc2d789f6867f0f2c7e182b9a1262172150c07d2176293410081ff040a0b8c232836b047509de072807d21760e041aa8da7149a08040ff87070bae035c5788103044e42f4171824715ca007c11d8995137a27240a98212848f13e42954227879607640a3421380fa42ec526801f02fa1c1c2eb8af1070208040ff820505c608ec4cb898f140e371c1b380bb0c2a2bf428f874915ee23ec42b87e90ffe0a820e6c70715a201f485d83811b4e293410081ff040a073485e821305c62b341138ae502fa007c11d89971322263c5038d6f1946371c12382770bb22bc406b8153017604a457e81a3013602640208ee5002e1d2410d8af705e223ec3d888570f121fa4150cd3915f509de10081ff00fa42ec52682e30e0e369c1138ae5003e08ec4c88ca3132e33bc0be85d70c5e2bb4355818f049a02fc2f480c702522afc0d181e70dca2bca126c20103fe01f485d8a4d05c6007c11d89911946063c4cb8a0702fa08143838333067210643f485eb15f6215c29089070e922bda0c7c1ff040a063a123c20103fe01f485d8381149a0b8c3838ae5003e08ec4c88ca3132e35bc5038da7040a139c00981290346091c2eb8aed09fa3e840c78dee848f139c10081ff00fa42ec52682e3003e08ec4c78dc7132e281c0be87070bb22bc42ff81530176215c2908afd0e9223ec57b42278a5648146ee421386aa01f485d8a4d040608040ff82050e0e0a4c166822f0e6a1e5c23182a1135a30dc6bb823b06c60d8400f861915ca481457841cd8796217c096885d1216035c406418f8bc6178419c415384020814306860b06cd02ee100820508ce205c1b140a78b3e011c04d408385fe084c6fe407d80fa0df4526870701062bdc04a80a70e6e1c9c3ad875d21622b9405d90bd07460ba41cb88ed07162aec5688ad70062085c06a8dfd08de054c56682eb159237845748fa11f360db45799221031e1f0c55f8061106a005c66784fb0d6a1764375808f149612846a88eb115f9063e4d289a719de29fc8b4828a82a701f41be8707014e1d6c85880bb217a0e5c568821707462aec0188dfd01aa0e2c56b808315ee23b452682e90eba1cdc04a80730526339c18c8fa1031e2afc0a98adb064a10dc1a5418f842e48bc2268dbb06a5054e3838a4d014e1cdc0418af7017642f417480950eb642c44768ce715d601f41be83a3157620ec018839715a2035423784070972278c15c8875199d02ee053875b21621c8439187270e6e1c1c0418af7012a01f41be815315e6073455d839d07222b4456b82171b8a091c05d8acd04d627b41268ac900160bfc88c40bb831e01f41be870701062bdc05387270e461c843ad90b102a62bcc0e68abb07222b5c123839d15a2371410b807309160f84179822721720af407d800504d202ec040418f814e1c8c383807d0eb642c40e68abb073a2b44393839115ae3714390837d0bb203841268acd09160f8417990b9057a03fc134818f1f99093603e837d0e0e020c57b80a70e4e1c8c390875b2162054c57981cd15760e4456b8247073a2b4439b8095149a0b544f68ce715922bac05dcd090a6a02ea123c7071192234c57e848f149e0de446286cf01fd0736383815315e6029c3ad90b100fa0df401881f3046e17642d6815d81aa315a0a9c0a70eb642c439087230e4e1cdc383808315ee025403e837d149a01cc475815315a20e741c28abb15ae11c40e68ac9049a37844f68ae9159a14d424583e1057a03d404041538e0e020c57b80a70eb642c4475875d15ca1c84391872700fa0df45268217039a2aec1c8801d02ba2b5c6e282471bfa00146848ac904d2054c85c8acc848f1c1c053875d15ca293400e808315ee0bfc1798ac902a62b320e6c0a70e6e1c1c0418af7012a)) (q (ReplayFast.packedGroup 6 0x1c1c0a2803315ca48d40be820103fe01f485d8ad10726006452682e30476265c5038d6f150a072c04c8ee50e6e369c6778a39104e3dbc126811b0bda17a428c86e509fe1aac317436b8e0e05140198ae5040207fc03e90bb15a20e4c00c8a4d05c608ec00485690bb22bb41fd874915ee4a34383807d217605140198ae515a20e4c10081ff00322934171823b001215a457683fb0e922bdc77485d9104e369c1dc812115ae0dac12680c712ae2afa2b4c7ff0aa31a4c27942a180fa42ec10081ff0482265c4c88a0719460a82289c1c7022911d61d88d42831f182c4214145828a42c403e90bb149a08040ff82050e0e2b441cd818f0bb22bc423a8ae50e9605f400f86390482265c4c8898f133225ac5038cef1902371c6d685210a3e139c28086150c1e185c575884706ce14d43f487ef15ae2ba45198afb0a862b242658af30d2613cc55d847d1d82044c55f90bd017e017c8cd44f381ae198c30144cb9092232438388eb1e9a23543728af7217a2bf40d18449060e123c27044758e0e063c57885d900fa42ec1cd8a4d040207fc2378abb01ae344468e858d1e722bdc3a382e7047a26646d68e5f15e6488447591812422068c0e58ad702620ec485e446f89f21c1c31e846f15ee12945798d1908ea1c9472f852688eb13e423a85bb257e14da252c1ff00fa42ec1008a4d00361d1c1208999012a23ac0e3856888eb01f485d8a4d05ce13e4383852f248a34645758af3038e3332237c63d00fa42ec526801b09f208040ff87070eaa3ce4294852f248a1cac68c853715d62bcc0e385970d5a11bc11d899719de1bac46488e125461f72237c07d2176293438382c105b21f843c58ac8831f01f485d839b149a08040ff87070bae2bb40c78abb003617240e689bd038e265457982410e961d1c5728af71a32084a0c7c07d21760e6c526820103fe1c1c1b6818f048208f400f82e715ca2bdc6888212831f0db438385d715da1fd403e90bb073607fc10289911332328c6d6818f0672212c0638abf07f62b94688821315ee23b40bb88d311d642f457d8afd15e6079434d8cc084271d5410943fb9322328c4cb8a0702fa0a82109c50904250db603e90bb0e0e1cdc3a5874715ca2bdc2848d1104273ce429641cd80fa42ec1cd8a4d003617240628ed32281051603e90bb149a08040ff870715a2073455d801b0732084c2eb8aed0502090411d873705820b9c17182d9059a2bdc85e8ac9159a24543d687df14c61e245798afb256a071c0a242818e0e175c57680c500fa42ec1cc8a4d0036265c4c8896b194635cc0c787fb022e2bec0e281b9035a071c85e8abf15862bcc4858cb30aa1084e3838ad100fa42ec0e68abb0732293400d820103fe1764578821315ee0b9c04a823b132e25ac677828115ca1d6465884f90de6358429b8aeb1f6616ec57992b5038e1ab481d86eb017e239430187ff15f50a0610081ff00fa42ec1cc8a4d00360b9c11d8997140e25ac04a87070c761d2428f85010c2e2bac08a847d1d82068c0e38abf217a2bcc6598695122e3aca109c70715e21764568807d2176073455d8399149a006c10081ff07f62b9431d836d042617d427d85ff0bf62ba41408437217a0b8c6988c39047510de3a9807d2176293400d8201040a1c1c48a886110ae0ecc4078ad7086303ac08a8ef306cd0a065268707038a071c85e8af3122a3ba438242138e0e17641fd8ae506da2bc40e68abb149a0a0410981c50372071c85e8abf15e624546598e2684271c1c57885d907f62b941b68281039a2aec31d817d15a201f485d8399149a006c10081ff04262b0c21890bd05c608ec4cb896b1ade40ec698809b017e03045748041002e2afc34f8e11043510c63a9807d217629343838915086e0aee16082cd0fca1eb456642818e0e073455d863b02fa1d4c568807d21760e645268ee915e6071c1098ac3086242f448a843705820b641668ac9159a12443d684e11f2e1f7c14085370afe0aea21bc9150e0e2b4403e90bb039a2aec1cc8a4d003608040ff823b132e25ac6b7903b022a026c05f80eb00822b5c00b83b3091a086c18384e28863293438381cd1576071c31d817d15a201f485d8399003608040ff82e30476265c4b58cef1ade40ec698809b017e03045748041250e2afc7cd855311d205cc10d845315f50fee27c8f390de50db60d1870715e228e42ec8ad100fa42ec0e68abb0732293400d820103fe05f431d821315860db485e82e30476265c4b58a071ade40ec7608d31013602fc060861715d2010428c84fb002e13cc10d89f504da251c028436d83461d4c03e90bb0732293400d820103fe0814383891503a62afc060903b12d225944ca8ca304760ccc16082d9059a10945648acd15f61eb43c487de842718ec0be875300fa42ec526801b040207fc38380e9022a25a44b68c5f132a319c893823b159a0b0417182d90f5a42f4564891514c63e5c3ef8af315d21e24672867d15f507363838ad100fa42ec5268da7039a2b5c1dc88290426175c06b8af1025a051c07a81a3199e0db4572817d07ca2bdc3a98ff71f1e42f446488fb12260e4c57e8af308da1abc91a8f3487cb01f485d8a4d003e05f438382e71a821d244cb8a071ade026c04c8ee500da1824575851b0a6a151c574436d8772035c0a381a31b4e04b407a85d7105201f485d8a4d00e6) (ReplayFast.packedGroup 6 0x42f40028003256a071c8e381151586184c0e986eb0aa2351a140c24d0e6e0734858870715a20514004801900fa42ec5268073040207fc1508abb007e0a04284823b15020b9c79c8af68543073485888270bae046c85e8da7067d054e1268737039a42c408d90bd0e0e2b440a2801900fa42ec52681ff040a18142ec82a1157600cc6d383cb15ca1d2457b89151fee21847c7872910421fa43ff8ad715fa2bec2128c25066a2b244df89b7060e33bc6e38a631f2e054c5798ae90382233c19d42a1849a1cdc0e690b1023642f43838ad1028a006403e90bb149a01cc10081ff020a06e4060803f207625a44ca823b05ce2bdc79c8915057509360e690b10e0e2b440a2801900fa42ec526820103fe09044cb896b049a00cc55d828115e20a843bf8abe8543051400281ff00fa42ec100801904821c1c56881cd216209340198abb05021764658800905421fa4301867515e2265c677896b06662932150c70703fe01f485d8201028a00641208ad1039a42c4126803315760a0457885d91322328c4cb8cef12d62934102833901822afc150867506671a5434f8af315d24ad40e385a320d20452150c707028a09340198abb15a207fc102807d2176080400c82411322328c19c80c1157e0cd420081cd21620a04578899712d6046c85e8005000605cc64c81d315e6471c667424d83fe01f485d8201028a0064120899119460734858811b217a1c1c5688005000601cc1028ae5007e0fec576824d0fd21ffc2fe833515f610042128abf03ca05ca126c70715a207fc03e90bb0402051400c824115ca0fec57685d715e2046c85e81cd216201cc01f83cb1b4e263c6e3824d246a054c57991af15ad09363838ad103fe01f485d8201028a00641208ae507f62bb42eb8af1023642f40e690b100e600fc1e58da702fa266453f898f1b8e265c5038a4d040a148428f85010c2a185c57583670a6a2b5c57488290a8a3fdc42d8af711920b9c3e841cd8e0e2b440a28009003201f485d8a4d040207fc102839b039a00cc572817d0e96090415089971322263c4cc8aed140e33bc6408dc71b5a175c57886390a42147c28086150c1e185c575884706ce14d43f487ef15ae2ba45198afb0a862b24265824c839b01f485d870715a20e6c08d90bd028a0014001801900e608040ff8abb007e0ccc46481cd0bae2bc431e8371081e030455f85f50482265c4cc896b1b5a045407486191586211c0e987ef0aa22bea2fac70715762b4420780c1157e01f40398145007e0ccc46481cd06e2175c578863d21760e6c08d90bd000a000c00c8a4d040207fc10287370e8e20f457b8f39057608ec4cb8991131e25ac6518dc7022a0cd40a480e908022b5c561848d03a615442708afb0b930c1c6128ac8857701f485d8a4d0e0e0aea207c707157601f40398145007e0ccc46481cd06e2175c57890bb15a20e6c00c820103fe081481d896912ca26546518241107a0ce2206c69503da1c121b8ca4d0e0e068c0e381b915e62afc68c8e5f1c4d073619988c900fa01cc0a2803f0e0e2aec08d90bd15a229342ec8aed039a071c0d68af31586346472f900e866701f40398145007e1c1c55d90bb15a20e6c0048a4d066617645768509039a26e40e3874715e62bdc68c90c086671c1c55d807d21762b441cd811b217a051400c8a4d040207fc10285d715e20dc455f81b9018240ec4b4896312ca26546e38ca3048208ec0a483330e8e0b641668ad7081a2bdc5648acd15b61eb41168cc286e31c1c55d85d715e218f403e8073028a00fc85d8ad10736046c85e800500060064526820103fe103c66780ff035a03a408a896912c626546e382410476052439b874705820b641668ad715ee2b245668f39088e1eb41168cc309161f94194814106e2135c0b4440f8e0e175c578863d00fa42ec568839b023642f40a280050006006452681ff040a074c2a88afb0fde3094564844702e605a434a869f02762bcc5748adb038e0cec20792b1149115463508d8882371c1c5688145003201f485d8a4d00e608040ff839305c608ec4cb8991133226544b58ca31b5a278c08d90b10aa22aec01f81c50b922bb42eb8af10c7a40ec76080c101d2186455f8ac31c7642c438388c911de235c9338af315fa1a8468c8cca8aa3046c858820103fe01f485d870715a20e4c0a28019149a0b8c11d89991b5a265c503800900662b940be874b05422bb42eb8af10c72147c30a836b908e21247a687e924ce09362a88af2823708040ff807d21761c1c5688393028a006452682e3047626544f1899119460024002820502362bec20c83350fd21fec576836b1b4e180c2d68c09097a2afc0e5824c8b5b1c1c46488e711a22bdc57e87530aef208442b436b8e0e2b4408d8afb03fe081403e90bb072608040a28019149a0b8c11d89911946106419a87fb15da1fa4199899513c600240028073157600fc0e280c1196212f455f860311d2093634a8af2823708040ff807d21761c1c5688393028a006452682e30476265c4b58009000a01cc08d8abb007e07141408cb10bb22bc43ff903b0c0603043508abe823708040ff807d21761c1c5688393028a006452682e30476263c6e389971ade281c0198da715ca05f41b58af3246a072c54280991dca1cdc3a48af7120e3e3c56b811b15da175c3ff8af110ae02ec4108afc8237)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x344455d83a508dd0aa603e90bb149a05f481e8d4c84fb046c52687070346070413e424d80fa42ec52687070036007c55d8d1115c9051e220821906a5051608d807d2176293410082050e0e0efc0a285d710062bc41268af3028e2bdc3a9891510c221643188da7101e20a455d8ad70036071c1c68430828f1c1c0a2824d15e6046c40180e1077e01cc3df81470cea0aa44858afb0d0219f455f8ae90886018429a84fb06a6180c10c8cb10f2225c2154c09500fa42ec52682e70e0e05141268af30236200c1df82a910b621643188da719621cdc55d8ae50036071c6a08997140e35bc04c8ee501350aa604a807d217629341738707028a0934579811b100603841df81ff0e4620a44308ad71b4e32c455d8ae50036071c1c687491dfe458a126c11b044f200c1df8c9f1966245c8d64147812a1c1c0a285d715e2046c40183bf00fa42ec526814715fa208447f885b10b218c46d38cb10e6e2aec572801b038e35044cb8a0719de34320a3c7bf0236051440180e1077e1c1c45588d9028e2b6c113887115f6111448588a106a6228c10c869d0f25089e03e90bb149a0b9c08d8145100603841df820303fe1c1c432836706a6086456487730822220c8998278828f025403e90bb149a0b9c08d8145100603842eb83bf040207fc383842f069a0d4c192800715ae089c55d801b256a071c1c686ed203208ea0a2ca4d0406080438385d915da209c0a288c9122a245c47f890b15ee2bcc57e8afb012a19e41f1814706ee093422c8371090e12144a78ccf159a35143cd806b05510dde0a385d90e0e051448b8af307c62bb44858afb0cf2245457b809500fa42ec52682e711fe2bf4464882702360efc10081ff15b621941b383e512b2266404d8d41047e010457287371962142442e87e907f62aa467791df0dd24ad435586b706ed0fee3838adb0236220443e84110ed22b2410c8d7f05210f963838aed0cf202546338aab23be1ba42f086b310fa3e843b88ae886cf01f485d8a4d05ce046c38384010882110c5648abf0ee62b548998882828f051408d83bf00fa42ec52687070032006c1b38abb09a203540a343e38236293438381a3038e06d455d8ac301aa03dc86c424d812a1c1c57685d900fa42ec526824d12a6256461b8c671a82477c3748ae50c624ad435586b70a120dde55d862f01ee2b0a1b3c70715da05144858afb122e2bcc33c891515ee025403e90bb149a0b9c2ec811b077e006400d801f15762b9406a8da7028e1d64284852b21d21364273800f002a2ba43c78d9105222b22126c09500fa42ec52682e70bb2046c3838099013601a4020824d159208648328acd1bea3abc5758fa115861b4c5748285008a2afa126c11b149a1c1c0218047157e2ba406d8fa100da2b0c0e6c1d3244d05162ec88270e0e2bb408d83bf00fa42ec52681451576006c0e6885f10b218c46588cb30c3a1fa44008ae515e62bec0be81c70cf2093457b828115fa233c3768a4b148e317c4d789d11cd20ddc1b38adb085e137416082fb060e2b345648d13014e49c21b3c70710ca2204200841106ce13721bbc11b04060814383845906e22b6c43283e310fa100420884130ed22b2455f805f060e301a1b8c07d217629343838487090a0cce66782a1a24e2b32140c7a9087909360be811b00fa42ec52687071a82476493e41cd80fa42ec526801b0e0e2bb42ec87370ea61d6457b8ae505ce02541a48d41132e281c6b785210a3e13a457485351f4215bc04c8d6b034606b45798ac31966441a0a2c5d9104e046c1df807d2176293438380d51b4e3fdc7b790cd15ee1cdc393875910020b9c04a8ae51a82265c4c78a071ade35140a2815321b2051c07b8003000e333c0e681a7157e110c1a584df02d20fb419541cd8e0e2bdc526807d217635044cb8d6f140e007c04a82e715da046c04c809b224e01b47728acd1f4217742ef8ae90f1e447456484411ffd054e03e90bb149a007c38381a303e6026404d8af3246a3b920a2c07d21762934173811b0406080438380f9011e027c23a8459159a4adc57e411b80fa42ec3838ad1023642f40e690b102a60df41cc838115762b5c6d38829028a3e3c126872706ee17620a2c707028a2b4403e90bb02a60e6455d803315ca29340e690b1023642f46d3838115ae20a47fb8af71a82266453f874905ce05f446488ff12161f3c3e88afd15f61e643b8920e849b1c1c2eb8af1039a42c408d90bd15a201f485d815307322aec6d3838115ae20a47fb8af7028a00cc572837d000a000c42d8f8f0bfa1c9c1408ccf07ca09340d18ca9157d0a0607a8cc4849b1c1c0e690b1023642f4568807d2176054c1cc8abb1b4e0e0456b88291fee2bdc0a2803315ca29340d383e482a70734858811b217a1c1c5688145000a000c00c807d217629341268737050217645788153157e0a8455d80331b4e0f2c0f28ae50aa21d2457d8af7122a21843f485fd184a05cc2238ac885431c1c1408af10bb2093439b81cd2162046c85e8ad1028a002400c807d217629340398105007e32c41998af3256a071c1508af71e72245421b8a810fd21ffc3958afb0b921f921b3c30715910cce0e690b119621c1c1408af102a62afc2ec811b217a397c48b840c854308040ff807d2176051400c8a4d05ce08ec4cb8cef12d60254383828115e2054c55f85d90236) (q (ReplayFast.packedGroup 6 0x93418b823902361c1c0a290b100fa42ec12f83a5157603541c78ad7042607dc1b89221149a0c9455f833315d214d45758c93158603d4154812b088a17dc40343338cfe01147ae4325849a0c5c11c811b0e0e0514858807d2176097c1d28abb01aa0e3c56b821303ee0dc491086df149a110c1548ccf19262bac29a832501f217642fb85fd0262000c83d43258236035409581270bee000c0038a9906960c940a0431782361c1c0a290b100fa42ec12f83a5157603541c78ad7042607dc52681a3038206d455f8ac308860aa607a848d0256137c2fb890f100d093611c811b0e0e0514858807d2176097c1d28abb01aa0e3c56b821303ee1fa41b89221149a01cc10081ff15ee1d1c475823f013a26640d181c1036a29fc6d68abf15861f44420844301ea12343b4880f024e0f8426d83750006001c18b83251ee508e608d8707028a42c403e90bb04be0e9455d80d5071e2b5c10981f706e248845268019003e08cc1268239025a2b941bb813101f203d457b81a303ca17645788ccf11d62afc4028d1d0d622bec3758f4914962ba44d18f9b15aa09f610c8ac884bf084c1b88707028a42c4910811b00fa42ec526820103fe097c00c801b049a2aec1bb80d515ee04c43a382e711d6068c2b3823c84bf084c0fb87e906e21c1c0a290b1244201f485d8a4d040207fc1548af704be23244878903100e2bf42eb85fd15e21abc408884515262a544ca8cef04761bac16c81c104fa2b2402f8abe855301f485d8a4d040207fc3a382e711d630a411f425f842607dc3f48707028a42c4910811b00fa42ec526820103fe097c16082d9059a0d345648acd048211044cc84dd1b5a124c42588d515f9097e10981452162046c03e90bb149a08040ff82050e0e08ec4c78dc704be068c0e081b5157e2b0c22184df08b212542468afd23e62b5a12fc20103fe01f485d823b132e35bc1098371028a42c408d8a4d0e0e026c12f8abb0552238446a8afb15fa111419984df09ba07941838abf00862b22199c07d217629343838493092a0cca154c9991b5a265c677821303ee1fa41b88707028a42c491091df0dd62114576861123c9097e677896b06e21c1c0a290b12442045408b825f23be1bac576861323c9097e10981f706e21c1c0a290b12442046c47088d515f62bf440287a90bb22bb441685e90dca1aac12f88bd118a120c56b42138e0e05148589221023601f485d8a4d040207fc1be83a7077a2b5c55d801b038e129457b82130476265c4c7896b19de371c08a82a90292039c46488d515e22b0c57e86d5105a1ea412f42138e0e0514858837d2442046c1de8abb094a2bdc52681c700fa42ec00d83a715ae08040ff82d9059a2b2456687ad04260d341208997131e25ac6778dc7022a0aa40a480e711aa2bc45618afd0daa20b412f434d80fa42ec38387370e960aec79c8ae485532934383811b077a2aec0e3807d2176006c1d38ad706fa0dc40a290b12442484c8ef89cb15da25ac2eb811501d62bc2109c707028a42c41be922102360ef455d84a515ee29340e383a715ae0dc446484d7121e240c57d8afd1026084c52491df0dda0cec57686750d022ba4070902f157d084e03e90bb149a006c3838e211aee33b40a4911723cd07de1b88707028a42c4910811b00fa42ec52681f71192084c16c8ac9028e02fc06a80e115762bb400d81c7074a045c61191de842707dc46483710e0e0514858922100fa42ec526820103fe084c55d801b038e0e941b3823b15ee265c61b890319de261457e8ae91a0248a2109c34d0e0e0aa41b3821315ed0aa608d80d5149a1c1c0d181c102620f8c55f41f78dbe046c526870703ee0d3415481a3038e070455d8abf01aa04c41f1c443000e0d4a154c6df03ee0d341b88707028a42c4910811b00fa42ec526820103fe0d9c57b837704262aec1d2823b132e25ac6b781170132026c05f81471592010c0238abf15d2110c29a8aeb00de01b45668ac305f6074c272421386ee0514858811b149a1c1c06a81471592084c003803306a62b9422182a900862afa109c11b01aa0ddc0a290b1149a1c1c09881e5157e010c154821286ef01f485d8a4d0e0e006400d801f1576084e5728f39042634742ec4367869a0dc438381452162488408d807d217629343a388eb013a006400d8abb01aa04c40a381e503b22b2455f8ccf1bc2010c574853515d61ad40368c60813b0dc403e90bb149a08040ff870701390d361b88707028a42c4910807d2176293410081ff049a0d341b38af70e8e23ac04ec23f013a265c5748cef1ade14d437580990ae62baa1a6c11b149a1c1c0e381c115762afc06a844306a6001c1a68ce90bb107de08d807d21762934039870705820b641668ac9159a11040a384e509ba035406d849103ed0d9e12683710e0e0514858922100fa42ec526837707c62b943a583671a990f8e0a290b106e20ddc020824d0e0e488408d807d2176293410081ff1e72344455d83a50476265c4b58cef022e02fc0a38ac90086011c55f8ae9088630cc1a98afb069a23848ef8aec86ef093403e90bb149a08040ff87070552026c57289531a2230dc6b88aba86e3293438385970b46483a1a6c5f3049a1c1c0a290b1244201f485d8a4d000e003413e834d15ca05f43a58d4d05520d9e4cb8a071ade3b9404c434d8e0e175c578807d2176) (ReplayFast.packedGroup 6 0x7dc7c74149828a42f408d8707029242c46d383c5104e06344648f6f03ef216c3a9880115ee239c57d418d8236052485883c501aa051485e807d21761c1c0c687371ede07dc232846715862bf407b88fb1f062bdc3a48ae483ef01f485d8387149a0b8c100820503ee039407b8361199e371c0d98e3e83ef046c1e28da700fa42ec52682e3040207fc86c812d03460064448418d829242c403e90bb028a42f41c3811b01aa2934171820103fe081411e898f132a371c4f1818d06c212ec07281a321b106360a490b1104e046c1e28da70e0e175c57680d500fa42ec5268145217a0b8c22c846508c6119c5618acd15fa1b5407b87b7118a43647c1812d1f4623ec0d18ae500322bcc57b863f0139052603e90bb028a42f41c38a4d05c608040ff82050e0e054c11e898f132a278c6e391f515fa20b40a4836108b21194231845b158649bc56d86d501ee231446388c910d62bec6048abf039e302a0a4c0e503fe01f485d8145217a0e1c52682e30402054c11e89991b5a1c1c2eb8aed105a052422c846508c60d7c561926f0daa23144648d0682a701f485d87070e960db40198ae4829326544f189991b5a20b438385d715da01f485d8a4d028a42f4171815315e63f3c0a4850b0a12232448088f715d62b9425a8af715f6164c3a58645095e21ec425415383961d3a0a4c82d00fa42ec5268145217a0b8c32b8fcf0d8e1c942858537200239740d184ba828b046c03e90bb149a08041028707028a42c40a98af303ee08d40c688c902922aec06a83bd04262b946a68991131e080c6408dc715ae08e41c784df08b20d8c1b0881501ca3ddc578414983ee0514858807d2176293410081ff0e0e006c1d2823b132e263c4b58dc704062b5c0a48af10bae2bb4324824d199e06b4557424d849a1c1c0a290b100fa42ec1d2820103fe07dc526801b0476263c6e3820315ae05245788d45046a0634464815315e61b2412f827b15fa20b446287970f6a49bc4318aea84f708040ff807d217607dc526801b028a42c41d2823b1322320411c8235031a232412684e10e0e080c56b88d308f62bdc17d8acc84bf1c1c0a98af3028a42c403e90bb074a08040ff81f7149a006c11d898f1b8e080c56b814915e21b244c88c81047208d40c688c9049a138426f8d45040a0d8c1b0880f1026039457e81a1098601a43cb82a724dd0936383820103fe01f485d81f7149a006c0a290b1074a08ec1018ad7131e371c102845906c60d8440980e715fa125456142039322320411c898f1a8a08d40c688c903ee046c526820304021c1c1d384df08b2122c2468acd0816333a11cc1f7023629343838441088a110c5648afb15aa2afa11ac1f70e0e054c5798145216201f485d8a4d040207fc0d181f303c207b455d8ccf157e006c1d2823b132e25ac8798aed0bae2bc431e91be831b07dc383815315e60514858811b00fa42ec526818d157603541de821315ca1d2c6a68991190208d457b891904722b245198eb50bb2198c8c5423988820c1c272423583ee293403e90bb028a42c4383815315e6063455d811b077a084c5728d4d133229fc4cb8a070e96007c0be87d10f9e08d429b8ae90ac2151454b423583ee293403e90bb028a42c46a68997140e1d2c00f817d0e0e054c579853515d615b43cc851f15fa18e47f18af08427046c06a8d19006604c20c6c1f7028a42c403e90bb149a08040ff870700360e9411d89971322281c6b78c81042608d457b8239049a2ba429a818d01222baa126c70702fa2b943aa81f702a62bcc52685390a7e14dc13d87ab15920c1c53142398e0e054c5798ee9123207dc0a290b100fa42ec526809b031a14dc57485610f56011c2a38ac9152e0c1c57287550fc90636020870702a62bcc7748919023629348808ac90086063211ac20103fe01f485d81f70476266453f89971ade05148588a4d0e0e1d1c04a87d10f9e458c04c854d1cf9084e10081ff00fa42ec0fb8a4d0036051485883a50476266453f899119021c1c0a98af3023606e455f80db08863814574821315ee1d1c04a87d111621dc45648afb00be1a6c8cd42138e0e29340d68ac302a62bcc08d81b9157e036c2218e050a6e1b342b08ae9040207fc03e90bb03ee006c0a290b1074a08ec4cb8a0712323ba438087030d2a34645768ae509d205f454b41f78e0e054c57981452162046c03e90bb149a0b0417382d9059a2bdc5648acd12323ba422087ad057644043f187270eaa14dc3c48cc315ca2bec437801f13262bf446581f709ca13841be83bd09222aec66781ad147d07de0a290b10e0e293403e90bb05b22b241738af70582054c5798919059a2b343d68ee90fc61e2457d91010a6e0aec3938cc310de264c57e88cb0eaa2b9400f81a303e6273c55d4153828a42c408d807d21762934383922106e2084c0fb87e904be0e941c78abb15ae054c16082e705b20b3411a8af715922b3418b8441045a122c04784dd09b62bc4464890f1206079457d8afd157e1a0440886071a4a21020a9c23902361c1c0a290b100fa42ec12f83a5157603541c78ad7042607dc1b8820103fe093446488e111aa20fc57d8afd047e1114402848f132e176426f8a071ade03e47c1815315c90936126831704721c1c0a290b100fa42ec12f83a515760dc49108a4d055207940ec8abf199e0ccc649920e8553))) (q (q (ReplayFast.packedGroup 6 0x1cc5a8483980e62fd241ac07317d91f4e0398bb68f8b01cc5a447c380e62ee23e0c07316511ef60398bf08f6301cc5f347a180e62ec23c0c07316391dfe0398bde8efb01cc5ad477380e62e223a8c07317451d3e0398baa8e0f01cc5d446f580e62de2379c07316ad18260398b368bf701cc58745f580e62e2a2f5c073170d17860398b968b9301cc5c945ad80e62e522c2c07316d9159e0398b6e8a8f01cc5a9454580e62d9a29cc073166513760398b0889a301cc5ba44cb80e62dca257c07316b112960398b60893f01cc5ae449180e62cc2242c073174111ee0398b9a88eb01cc588446f80e62d2a21bc073167910c60398b04882701cc5d9441180e62d12207c073164510360398be2881701cc5c743fb80e62f5a1f2c07316bd0f8e0398bce86ef01cc5e8437180e62e921b6c07317b10dae0398bdc86cf01cc5b5436380e62eba1afc07316810d360398b9c869301cc5e0432580e62f4a18bc07317c10aee0398bea855301cc5c842a780e62ed2150c073164909f60398bcc84f701cc5e1427780e62f1212fc073163109360398bac847701cc5e4423980e62e1211ac07316f9084e0398b34840b01cc5c1420380e62c52100c073164107fe0398b2683ef18d47a6418d879a3da2086c1150bc604320bec1c5021a178c76041458ebe32ba08dc8271fd9028624988c4813b03ac08a409591ca3d2203ec4431bc901ce08d807d2176293410081ff0e0e051485e82e3013a2aec00d81c5073e08ec4cb896b19de01cc57280950bae038427c8af102fa02845798371256a045430986e50dd619d4477928b0c0502860be811b012a0384383807315ca028464b85070a6d05f638380950bae2bc410081ff00fa42ec5268145217a0b8c04e8abb073e006c11d89991b5a265c4b581c502361fa440188052162499c31e884502a7186408a40a18e0e01cc5728d191cbe02542eb8af109f208040ff807d217629340a290bd05c6027455d839f003608ec4cc8dad132e25ac0e28a810a4a4304858873715ee18f44769048812b1c1c0398ae5013a2aec2ec8aed0a12025405092b50c922bcc8588e5f02932a04004929e812b1c1c0398ae50b1a02541b88af715e61d5405dcd1919b9028610081ff00fa42ec5268145217a0b8c383809d15760e7c00d823b132e25ac0e2811501ca01cc57285d90a1235bc04c8069014214dc05d8af31cbe3464362858b0e5218ba05dc0a115d21c1c5768a4d028a42f404e8abb038a01f485d839f003608040ff82e30476265c4b581170bd20454072807315ca17642848cef0dca12b435590b11962209c31740a1949a051485e8707013a2aec0e2820103fe01f485d82e3073e006c11d89971ade0264576896b21be2afc08b85e90bb201cc5728cef1f4201b42b98ac30dca3fc45794073840207fc03e90bb149a051485e82e30e0e027455d839f003608ec4cb8d6f140e25ac0e2811b00e6143c0be8349007e026c08b8041017e028457685ed1bde3e8457484fd014e09f400b40a18e0e01f485d8a4d013a2aec00d817d040207fc0a290bd05c60e7c11d8997140e07146b780990692026c772874915ee1d2c858873712d60454677811b0bae200c578861301d62b5c1d688292512216470c8af2813b01f485d8a4d028a42f4171870702921764578809d21620e840508ae502fa007c3a58d4d0c72265c4cc8a071b5a147c290861509ce0daa050c145217a01f485d809d21620e840a485d9149a1c1c0198d1d0b1a3ce472f8af715e61d1c47680a12442072c2b3409d8292176408d87071b4e0f14401809d15ca1d64019885d0e5e091a04ec11b0292176440183c51b4e1c1c57880d500fa42ec5268145217a0b8c0be801f013a18cc3048af325122bdc6a08749132e26645038a7f0a36139c30185690d222bec57485ad20f9027603e90bb149a007c08d85d910061c1c5788145217a027457e815315ae20a48af885d15ee1cdc6a08c690175054e03e90bb070e09da05dc70702361764401807d2176293400f809d15fa05f45788145217a0b8c10081ff047e14844c781531b8e2b5c1c380ba813b01f485d8a4d028a42f417187071042216c42e88c911fa23ec39b8af315ee072c04e415380fa42ec526801f02fa046c2ec88030e0e2bc40a290bd05c620a48af885b10ba2bdc46487371a82147c4cc850114fe2bac3e885350a8a2ba20a4c11b01aa01f485d8a4d028a42f417187070bae2bb40a48ad7075603e44198f8315ca05f400f818d02a642c46d390d9034607dc39b87491ede217457b880111f6244c57d8afd15e619e491a86ed1496317c4d78ecd040613a45748fa11926344c5618acd045a127c0474203906607dc39b807d2176293400f817d028a42f417187070a3237bc27f8aeb0c5e1b4c2c28ccf045a0a820fbc07d2176293400f817d0e0e175c5768145217a0b8c10081ff047e265c5038d6f0132026c772863f0bbe2bcc28d84ff0ade18bc3628aea82a7063403e90bb149a1c1c08d814915ae0eac06a80f91f062b9400f817d0bae2bb40a290bd05c60e840a98d4d0c8a265c4cc8a071b5a14842f5884a831b01f485d8a4d0e0e046c0a48ad70756035407c8f8315ca007c0be85d715da051485e82e3031a42c40a98d4d0c8a23bc46b899715e62bf45038ff909fe147a0c6c8c90e0e052456b883302360eac0a290bd1b4e) (ReplayFast.packedGroup 6 0x197465d4bbf8cca464a5dec01d22ad2eee0188e0c92770dfc49d436586fe0d925cac5c317292d763aa8b5c97730e6c76347df8e521f7a54bc6cf152d22be2d388ae813f08b404f4bb78776472a5dac38b23e92ece0f291889763018c7624baf8c6e33925d6c761230d2eae3c6913e975300cc85b483181f620c257fc05b15fd2bc60f68af0955300b455440838776020a142c4870509187e3da861e974f076c6944237806208da0bdc76102f5061e01b8186974b0ee470147d783da1f5a5d1c1e119912e86331918c973f00cc68e4b9d86223b8a5cdc02d2099293e4828a4e81a3034467445618ac22e664948a0a857f08b43db82be972f24d425d4b9583d61a641848e11001241fa5c9c73f0ef2348a5c8c51d233e158c28142439836281c4a989970132090c0378224940b1cfc3288b8f0baa1404502870e971f1cfc27687f122852e3610784151f3d2e2e2eb853501ee076c09489f51a52033c48686a89713344401981289673184c30b8b38954b19044708aa4970f3c546d24a2f9a223ce43aa8a2f006633742ec8505211d2e167908eac9707217c42c85f7101929c62e08a709703086488c4b7f8f5e491a5bec7571a692dee38587131abd2de687c811696ef216442f91db1b612dd60168e2296e71d043f8884696e308ac63d4b6f8c9e0e444224b6d80620f3462b4b6b8a6e1a640f385d91c9a1bf43138fae96d323d47ec4b678dda44e45244b6581ba014c00b4b63839610748bc4275845609d2422c8d510262112256c64109592d863ab87e10e561cb4294801504a912b62d184ac96bf1d8c2e58b3696bb3ce49224b5b84520bac12a4b599e42015400b811d01790fae143835104d60fac1f988c696af168c0e584ad08c633ea5aac73b0a352d4e42588430c62401a5a2c30716892d4648188c4969f0ed412c49378b261d0c49b4b4d8fe63f4a5a5c399022d2bb632b8aec96931e7c235839711ae394a5a3c753122a3f0a140c903050129463278a50968b1e2c8544b438e821fcc3f287e111921da45048f0e968318d48bf4b3f861a1f924b3c63712cd2cf60e586ad1ba12cee0e585970d5a18d447791110dd52ce63758c1d0e1d2cde18787e0966b1d04423466b8eb219ac2924b339e5612f2598c75b079a096a597c39b0fe628b431c8a01151a147430a8846965b0c3c3d58b2b92261f92594c2e50b3a0914634851a94771d2c423418f8fe61d041cd818f1e1d03b607684650c6a06dc51d91fa87df0fbc1354b279a4a1baa30dc6370c352c960fa869900b632a21f4c3e910dd29568e3896d18ce06c435886371eaa29522c0c4870b012c8e20c88e709792bde57b84b2962b244c58a4b218d5a165c51a4b0b8d7a2c2a58ec46711ba398a58dc30519d52c661f8828e962f007c1214b159dd2076c3378702962720541c78c72962332244234b0f91f6217a586c06d05ce007c6504b0b9022235c6394b0998be3b348094b07838e1b92418c83109460de2582c20b04892c06475884a95ff07a48124afd91da3d5a01dc75d007614a2305c8430c16212a57dc7a90eae1cd257bc9e3132a463a2e8cf0f041a43f22e7c5d10a6a173a579d1090fa12bc6488869b0dfd2bb63628ab295d70f2c0f9866f02551aee17086ba95d33ba46e64ae58e7e148256dc6050ba92b5e62f8d511f752b56172838719fd2b461678b008fc70c443f145d592561752566c20d06710616736846513ca260c0c0c1850ae60602564c1f11c9a27d2561c6d11c612afe774858a956724642da870295631d4c4138734955f164c00f851e95570074328851e95530c0479b41458b6214146588cdb02892a5e2518e4e905719544154a858346138a53dcf2d0f9d29c648c8753196629c453d885f077e2a142eb880d0d2e46d4269925e950b32cc29a89190bb21a448c586fb09a607848ba86dc94f732cc29a89190e52208441387dd0bb215748b2918a94e332cc3a9891910ae453439489ed104e134c8c585d894c7235c1d1846b189d298601785b30cb24a72526c02f1c3d28fe3cc88d30f9d28ce46d87991e5a3ac2517cf3919210c7615f82bd04ca0c7250ec8dd08da3d6a50bc7cf0fa215c43b490a10dc527ee28490f493ef015401580b293eb1b1432b870293e719dc2778f708a573444019852a8fbf1c8c7cb87950fbd27b639187e48fc73c843f149e9874637ca4efc7031aea1bea213cf03084e1a0478449dd872220546388f1893b7208c46249d380260014293492d91d617bc2f4884b1a4a4772039c073125924ae039892a924f01cc493492580e62492000c073000124a603989288e1301cc384426180e60982131c07304c527460398b76939f01cc5cc49cd80e62ce24e5c0731675271e0398b4e938b01cc5b849c380e62e7a4dcc073174d26de0398bd4936701cc5ed49b180e62d0a4d5c07317c926a60398b46934f01cc5bd49a580e62dfa4d0c0731701267e0398b64933b01cc5b4499380e62cfa4c7c073178d26060398b8c92e301cc5b1496f80e62d524abc0731699251e0398bca928701cc595493f80e62cb2497c0731619230e0398b1a916701cc58348b180e62c4a190c07306410c8e0398322914301cc58b489980e62c2a449c07317d122460398bbc910701cc5fb488180e62fca43fc073177521ee0398bfa90eb01cc597486380e62efa41fc07317f120f60398bee9077)) (q (ReplayFast.packedGroup 6 0x3c640e28d1697d3175c20783450a6e2fa468e821b06fa2c7c49f82a103fe24bc49289411666315268ec5d7081e0d1429b8be906fa2c7c49f82a103fe24bc07088e90d5a24944a08b33116628bc1e283ab118610e44a182030a0218cc5c98057102a03b461886750d0222641a18d1b89ba075c0b94b3385ae082c3bc86ad11d214c40e486371c2e344c59989e313ca1c344ca8cef048a3c0c00d804c97d3175c2078be906fa2c7c7cc893f054207fc45884750ef21fe410782c5124a250468988b300620f3421c85c5061e015c6104d138d5a23a429881c90c6e109c25e8b3313ca013467785970dd52fa62eb8be9081d33c64f08bea97d30f0c1be8b1f193e10e24b0c021118510e649f82a10862250c47482dd0b2e072c25e8cf114390d161a285370f0e10e42e08c4509b917e667c8e56887314dc34e8787068a2c7c4b084dd08722fa410d85f903fd258615085370f0e1a7458f834509ba21cc2ed8f990eae365427d806101ba157c2ea8f390b1a176c29886ad08ea10c449288c305a2072c0378a3d0a0218cc34786e51496317c50c80990f2e00647cb824b1f3510e6402916a868b2c7c1a2843912c214da682c4f50cce180a4b0c1ff12c2086c2fc8be89907171402b855e8bf30df415085f918ab22cc06b8a2f186218cc46145f9854212a41be81050c6e0f641e787ff0ea620a442b85f9196230c24b0c4fb0d3a1e1c2ed837d100a03844548603068618c44b085d5186313ec49785fb05420b5c10588c30a02163c5f08019003e005c02b843092c3201434e87870b7a1d5462a489f8ce2180a22ac9bb1d0110e61a28b1f0a6e115434e878706fa13ec0ff87571b2a10e45f482a1116610c44588a2f079a230c4a1873f0fe62cea21cc3c108711156082869d0f0e0df427d81ff0eae36547cc84390bf622c4150843108ea030410782dd0b2e01bc4b08c8312a21c4c49844398eae175c40283c301c231543018f390ce10d1658f86931a0a115440288a9068a10e429b8871900a325c2e08693066249b427d8c310082015c5f486030c6224bc45985fb1186250c21882d703760084280874b0b2630f221cc6931a0a1154402889f115210e443885370b822d263ab8d9888ab34141be84551692343e58f85370b8249b427d81ff0082000c60a8be7058224bc45884311186007c1068743037e164c8b14b499a0a2c7c29b8d0f08aa1704439926d09f607fc3ab90110006318c16082f717ce2fa45a483cd11652d2645985fb116210c443a8929118611d44a183b5041e06fc35c8a9f0c722d243f988d704063c2c4334d0f9a0a14dc2e084a9020a343c1ec87ff24da13ec0058cba9a1f06ec22a8b1f1a0a14dc2e0837d182a1d5c1278c6324da13ec0ff8be7001634343ff8cba9a1b342c21888751186250c2c988d71409342e218801d1185115668285370b821a4c0a184a908aa341c1ec87571b29341e0f88cf90e09115634985d70ffe45cc5f89215113e11540ef886b0db930e661c80909a0b1e1c29b4cff81be05c267dc131025a095c0ed822b020533d6484886099d33a2c7d44ce791da24ca672c7770ff228b2671cf71148e181a670c63712d633bc6684cdf8c6e072439c8bc912da04546688619149233b478b4cdb8ffe15da668c1c90dd6184c08a4c73860a31ca667c6991fe232a2572c64509da2b92666c021073213b410687431d4a332a12dc30b04b5332e010919e999323947a38cbe996f00ac65b4cc192161ffc5d54cbf91ca414a65dccb30d22180a65bc3cb1b4e035c0f78130995f1cfc4758b41115e18447894ca781aa343a650c02b211511ce02b8472993f038427d8057191d32660b9817103a60502649ced5022d31ee7a781e91f6640ba639d0631e9d30462248c1098e303ac4ee4c65818e1ff431f84ed1ddd049e1e380110452049c62b825902061c8c39092aa97771d5c5dd4c619b1e34b262ec5c502b131660308d8a989f13b4625c01f233d3116030926c98671fac3054c3190061d4c3c389070d3a31524f7c30313dd30a602b8ea8984b23f441283b710bd308e05a82f5010930660188130914f004c2ac835107e6229a606c5bb17cd302e65982b581c20ad2603c5c117612fee06b8031002d2fe6017852e97ef241c6684bf589ee43125f9c02b2509065638286fd10a20654750860297e31a4c92f4bef91e20ba45f6c6eb0ae715cc04c4beb858a3baa5f4c5db0ba92f9e32f8d048bef0ef422181310bee0d4a5f2c3c7061a096a539c2d914e52f8e2799285079a2022570cae30bae2b825f0c7431d4a1c3a50bc595142d2d661848b5881db23bc0764b43841a2d0a5efc01d22f52f76019908e97271fac5c94b918e862e425b1c8e916c52d5e4778b56926f007c49b4b0d8b562c32597c73f165d2ca63a48b2897b7178c6254bd98c6a390a5ebc73d21cd2f563248cf49717192c86a4b398cae2e2a306c60d16712a9633c8aa48ba30e6c2e84b4d841a2d32584c59f16112b5e2d28ad6925b190449649dd8c7a2772199c1c106650cfe413833e97a7167c73d49858b4626125e8c597192527be3ab89ee979f1d649014bcd8b8647325e5c73d23812f2631a9180978f18d47224bc591c2448a5e1c2e122392e3e019902a96c306ec76f4b3d8c8a2e3a596c03516c128764778b3c92971734596475f8d6e28720a2c75f028915e62bc894a9783) (ReplayFast.packedGroup 6 0x119c6cc887497d300ac0f18faf01ee382a55cc21f08c60d822fcc53707a603b47d8837d163e17e455c85d511662fa4218892f05ba071400d81ff041630a45ff82a11322230c32387431e512ffe105801b038a0b74321859717fe045c61d893f12d2010c3c3899509ba09143518743187e230a614c2dd003607fc10580c3018a17bc2f684dd11622fdc49f8bff0ef20a8473889910e86230a5f4c37d07860edc3b084311162080c16e81c5018a2fa449f87fb17fe0a8443488c30c8e0074649820f03fd2ffe0e286430b2e2e4a5f4c90703fe083c3fe8f99067a11d44dd8cf0972723a433c8cf309792ae67d8837d0baa22cc55c8ae71226436c4fd892f09ba230c16b80c30376191c010811703fe25a410587431d552b9e58f82a1125e072432182d715ce07fc4fd88c30b1e13b40108ecf19952b9e32185e90bda07fc10589fb1186163c010874317c215ac60f4ab98baa17141be83c30ec20edc55c89130caa36542ae87870df620348a34ab9861e22cc2e28057005a3aa44588203054202dc0d180c50c8607fc10787fd067a26fc4dd896b13c204445f580e708ea01dc44c45f981da17621e9c94301da080455c853707a60df458f85d9171e230c3228ae7125e0b5c3a581ff09da082c2fc84310b26007c752919e8bf32e3c46185c100ae00ac0f885f91c16451443a8ba7127e235c33a8b9295cf17645c788c30b820df41e083b500622b9c458820308621fd416e81ff09da1cfc1078af709ba010c0638b8d067a1da44dd8c5b13c211d40df8bea95ef195c34c81e7019e1bf4313812895cf170402b81f11d512ae629b83d31f620df42ea88b312622ad632485d903fe249c4fc892f05ae1d04105899111860084276824518d22e424c8c4f7221924c63438b1e910b1cfc91c8ae48d0f17042ec81ff0fe21d5c43488c309da1cfc3438431003a07142c98a0511c6235c49f8b4910e91a1e32485c100ae3aa41a281eb1f321374464890d018634b4343893e90d300d481845f98cae17340f8914a8a3b380425a442785ba06cc25943d39f620df429b83d30402250c58f837d07bf04142ec81ff124a2e3c3f8893d0542230c32088ef0b1e13b439f8b3d1abe2a4c54a8a8d1d9a33bc65185170ad61bac37181a30396070c33a85e90cf2008c21884dd1d0224fc02b924b11610f762f68e8087a71754459894307a619240ff87f1054224bc47781c905ae1d0468b90d287a70f4c47782a087a7192458f81ff0fe21764150875703920f4c25e89e513c225ac6778ced0aca357c2f4873f022e230c00c84f70b7a37fa1e9c2dd058a1764150843108ea1d5c3d685c5005a2cdc3c3855b127e37fc33c8b93118503b62eb85fb01da103a1a1cb1f0a62175c57385c105ae13ec5178be7157200640178245156a26540e289e31e85055e2eb88050782038444f40ed82ae23242ed837d163e14c429b83d301da1b7c489890d02a307fc497893f1286082c3bc82d70fd61d04492860b147a2a4c5468ced134639a44f0827f110e3d0c0a8868a81db055c29b83d311920df4076890711ea0a840ff892f128621d410582d70c6a1d0440889271e2e262c5498ced132a278411e84b508ce11ac11240ed82ae14dc1e988c9163e0df415081ff125e24fc356820b05ae24944a08b331166035c51788c30a02163c3198be11862007c006821b068610c41e283ab1286080c5c9881501da19d43408d1b11310f4e4648b1f07a6244c48689010d22170436f837d0a6207fc49f894310ea13ec68e87eb1186140431c8ebf07ba22cc1e08d2287bb18e44928a3d0bb60df449880eb11620ea410143d391920df458f82a103fe0f4c48388f50f0e250c43a863510223c5c54a8ced19de27841ee81a3039610c42e28c2887bb411c25e858d0b1e0b0459688c287a724fc58f88c9054207fc27d86ad0ef20f4c1e18851079a215445888b30ff218dc21384dd0d3e037430143d3924a250458f837d03fe1de427d82a10eae12a421c8943123a1714187802d193e015c75487eb0f5202dc4588809166e083c2ae83d308ea30841628d1311650f4e2eb822900ee095436c80110c06048c6fd83d3105e1284463837b17fe0fcc43741578bae055c2074345861e00b45e641578a6e2c7c2fd8be90d2217041a28c55127e07fc49787790416055c67c8a2f0bf2341c38288c309ba10c40d18043003e0c4e2c98c8482af0df41a28b1f0bf631544948a9f124a250449782d703fe082c49f87790a6222cc18988c30a021d0c31d8021048a2f844cb8991132a164c4b58a07190239a44f1851d04fe09e438c804d037640ec25e84b302ae234444283df10d10c4e29b837d068a2c7c2fd8be918aa24a44cd8927131624944f5892f05ae07fc105893f0ef213ec34885c10bb612a4298850f24561d5468c8be709e2068c2928019000a00bc39586030fca1fa41898e7105261d044a1880311620f3c1aa8225231e2bdc4c88c81194609e419a83dd04c5315629b8b1f0bf62fa434885c1068a14c47cc893f03fe11d427d8d1d18aa22cc1e083cd1a4720242794c559186249451e82c50d221b7c2ed837d18aa22c43fc820f0c7624c44a18cb3076e1c1410181a301d62fac5b089e509ba25ac0f58d0b022924c610787f911c61cfc5c9884b0d162a3406089309a3b346475c4c5586fa0f0c1d48c9f1286080c21888e30c7a)))) (q (q (q (ReplayFast.packedGroup 6 0x72c14988c911d224fc34e87ff22e6157c229844f1e72137445888c30a02007c319874b116619a406b86028e97030481d896903fe1186766870e852712f44f28cef0dd21bac33a86330abe3ce4461415f8bb20df44a1815f1166301c4978431145e0a8417188c30b2e072c477874b08a9057e4a1837d180e24bc21882a105c607144778f1f07b904e629b808b0f1609b41be8b1f0612171402e82930ea63ef43f388c911f617642e280870a620a8443a84fb0d5a2494494855f22ee25044b9867509ba013c0e181390dd215942c78637118628bc4594139948e319c61a89e702be12dc230846d02710a4e045853701da2c7c56985d900ba1e2c18485c50f7e0df458f8943116613ec603802b145e3174493855f22ee0a845ac80b71842230c0d181d714d619d426e86ad0c6623bc10c8069052614042c788990aca22c4798846d14961e8c50c4ad3895204141ec85d9127701743c585c5125e250c27d8c070432038431e855f0542005c33a81c911de006401785651186292c280874b0b1e46f2110c73b0a4103b620785d9127614dc045837d163e1f040ff84fb042a018c5fd88b301da10c417481c5143a250c3ad8ad3119223c447388db054224fc110887495a70ba450e89430eb6166410a84bd13c6317c6a88f2f14f611d42ba8ad316b528764768739097a278c4f08d5119da300c389860a81db085427d806317f622cc180802d193e005c8fb88b1017e00ec46185910a0218ec39d8a1d12861d6c5ad8475179a0b4c3ce80ed0541287639d88ed0fe6212c5498a8d1d9a328c28b871d0679270619e8a25138124ee0458537081e1e2c181837d163e17642f6875703fe10c427d821500c62fec45986ff1a16230c2808593127618ec38783b71d9a080c4b48dc2927710c446185931a1607144a18d0d140a1ea48d046ff8b7a2cb22f6c5c5005a27ba22acbc913ce12f21eec597143903b64788c54811717ec0768b1f01161f0429b8c291a2e347456d82df06fa07fc497876f127622cc1e2865d043622c422a82a107ba29dc60188c911ce236c49f88750d2e1b1c37f8c8b0df50f763fe820b13760f7451344558ffa082c3b782df11e216546438e8714ee17b422a493b924a25040ff820b0ede0b7c49d86551a46232447388db127e21d434b86c70df616342dd85c3118610c432384ed00422fa2691c2df0a62321c58a8a75038a06ec640804d04fd347668b837d163e0f0c1e68adb1166346e0ff875b116224ec3b787fd041e0314434833d118626f4276909a9a2f33c46794d138e7a07fa679c1ff0e7a24ba678c1ff0e76230c65dc509006a43a2645c121023a3e6a614c7c105be0df4618894311da2b6c64581ff0ede1fc46018a7719da212c2ef8c29041624ba645cadb191622cc1be83c11976336e16f81ff006222c43b79061041e30a427688c2997723b416f81ff05421dbc3f8864121ae300a645cadb03fe0f4e32488ed05be1dbc3f883d3180524ee0ff82a10ede24ea642c7f3041e0ce2634cd67180531560e48c518b2a3572618c9430e7207fa614c8ed0fe21ce47428c0293473a947d5493b91e2072458a408b81161762233c5bb0cd500ee2df803a8117022c2074263838a006c74942219966336a045c08b163e14dc076837d0f8213ec11088b3079a0f1433483b9125e080c131843103fe1dbc39e84670bf323c447382a10ad224fa233c59905be2c5479e81cb037e06cc23382a109ba226443a869118a109e60df84dc84c714dc06b84fb00ae00ac6454221963e14dc07687c105be13ec045837d0bf210c42cc81c503fe088446488f111ce236c150893f10ea1a4465987ff1042302c42b88b10eb61d64107892f1186342c61442218ede24a44cd892713160b7c1be84bd162a278c39e87111346354449782791e5e0f0c1db822104c622c449d82028bf30b7c58f853709f60df40ff876f0bf2214458a88c911e2239c46d82a1127e21d43488cb30ffe2084605885711621d6c3ac820f125e230c0108591185314045eec63b17c12c5616f8e611809214627d81bb0392137415080dd196638244288cba8bf31cdc39d873d118624bc01a85bf24e9022e045840e85333034577408b963e14dc4a180ed06fa1f0416f88ed053217e42188b15125e1d1c0ff876f0416301453b8a751aa230dc64089e3048a09fc04584bc962b2c7c2cc88ed05be0df41e083b51162080c40a81ff0ede1ce43f98af28bf3035c08288ed05be249449e8b1f0a6e13ec1be808700ae00ac00b82070bf224bc3a381ff04361dbc1d58c05040629dc40a8c3719da09144248639004917e602b84fb01ae00ac00b837d07820ed412588b1040607fc6c987f3102a1dbc39c82a10b2a2bca14cc94311da0b7c493898b09520df44598b15086217e41eb892f06aa1d1c0ff876f0416301453b8a751aa230dc64089e3047a09e425a829904492c5647682df038a12f44f18d511dba07fa2fcc63d11da327c45881ff0ede1fcc39c8c0507a7359c4f440ed8bf603b41be8fb107a614dc2fc83cd078a0ee42ec8b1f17ba17544978203118622c416b8209162a10c400f8bff03fe1ff43a18e8297ff007c2c985e30bda07fc3a18be99d4a312a58ac7530cba171402b8be909ba031c5ff81c303520a8444c86c916292ffe2e2820905ae07fc3fe874309da3a044de89bb213627843bc84b3127e) (ReplayFast.packedGroup 6 0x1ff40638475067a1e74231821f1cee26f237fc1bb035e1374802889888bb07240e181b7116613740bccee11131056658f80b30a6e250c0ad81a301160df4218806303fe05e43f881590542170c259892f0e82057c3e088ed08ba00ac6c980b505de02145d386750d2e24fc3b58e89190d117603181a309520f6445981bb09ba1a64226907882bf068c5ca845d02bd05664a187f1034607240e181b711de190445984dd1132117406780f70f822e240ac8c310b2a230c4978d5f09da0b945498ecd1aa2145c2b68a7a89670c04753445d80c60c2462e41598056018c18082151f3605620bccadb0165057e45981bb09b9056e29b80b301162c7c0ad815f09520df4218806303fe209c0bc892f05c61174150865508ce230c3a180ed13c612f425988c908b21bfc3e088e711b624fc43a878d0d8e276c46087210f6e21ac42b831b04d6223414646ff8f161d4c2e08fbd0fba0bc43d4847508d621d2233c4f70a12119a22ec5d702f224bc171860506fa165c22e8201124e230c4fc898b003e1d0c276863f01da2e444f18c1b140e090c25e84b312a6265c23188f108b2026458b84750f8201a410e82f10f5a0af222ec7590a120d7487487c1003223c40b5435d8cb214242de8cdc82f3175c1be83c3079a32ec10088b11166230c3fe8647018a164c0bc42838b2e080445888b311861ff432180c502f313b400e8117192625a438890ea82bf056c29b80b301162c7c4a1815f02f224bc2eb837d086207fc171874105061f04476859902d612f400c801f13c233b4623884b0c620a8446184f70a1216ec29342838e820b8c1be8adb124e0a844c589911186007c2c9864501da2b944f18a93140e090c2598b73132e0d748c740ed8b26007c62f89951d9a03b20bccb1f011602cc29b815b02be0df411885d7128610c40ff81790f8230c4476859905d2357425e857513c6278462f8ced0132311c42582010c921914492893d005105e610082a10b821a1c4f780311165057e4a1837d02f224bc47785d7086207fc171874102bd05e62eb894311de18141be843103fe08542cb81790f8230c41748d5d097a15c42ba879d13c627944f38c5f19de029404c828b15960064570875d16b505e62cb821500c623bc1be878b06060a4437f82010fe21904461873f09da444c7778bc50cf60a0c49f415f897a279c052820082b714dc059808b06fa2c7c0ad892f02f20df40ff89fb15b6230c3a184ed02be0a842e18655089e1f0422e88c911ce236c2f2c93f1b3a21d222ec59105ca1d0c0b58d5d00421e74459845d08e9057e4fd88c30b1e18fc2f287c105ca23c40af84bd0ada278c2fccecd0a2d17963c583090b8a30543a989070fc224fc3d68b93059611d222ec2ef1b25113e2e1878b06123ef20bcc92f128605e4043826d0a6207fc3a08adb0fe22494150893d1282013c21d87c105ca23b425e89e313c226546a88ced190e212c38b86490c8a0094122443b8b861e2c1848b95132230546c984dd1186243445980c30c8a13b4882893e814b19044778c671b5a02942b2417991de0174136853103fe1d0456d86410fe224946af8a6715262a546768cef13c2159425e85e50cf619e416082e509ba24fc3e0878308a61e1c84d82070521056e58f808b016614dc1be815b02f20a4e180805d042a00b43ad8b5b179a0a820bcc5ed0f8208540168cf10eb62d6c23a82d30f3a057a0adc5ed0f820c042eb826d06fa250c618829311da021c29881ff005a2b6c3f88925054225048308d9323e241fc02788c3116622640f5864509ba212c0618a9519da25ac4bd89e10222056c0bc84b6852716544a188ed18620df40ff8201027219046c7892d0fe224fc777878d0cf62ff4141c45309b9065631f858f233d057e4788c5082731654320892d224902ce059840e81db0264122856f0e3a146a059c5d9016604e4076853701160df458f815f0326068c497837d09f6018c3e0843105ca16640e281cb037e22cc15084dd0772035c2b4869102e6080c49f81ff19e610ec473876b1142116c79e419382be2c7c49784fb0f8210c42cc81ff19e6064c45985f9163e16640c988b301ae0b9425e816b13c6007c6a888c3190e1d64648876b1f6624fc3ff8d0483270b9427d801b02d623c447382a1127e1a4465987ff0c06302c05f88b120760834751416b85ca12f45e589e282bf2c7c497894302be068c27d8063086207140e581bf11660a8426e80d70d2213cc0b9844d08a620220afc15f0f8102ce2ec813901da14dc0458b1f052601741be84fb0f82117422781a310a222cc33483b901ae00ac0948017020602cc26e81c305421a442e181948167017434f816b02e6064c14180b2889f24bc17284fb097a278c6a881ff19e6113c64388b30ed619a406b893f096b1a74703445d80ba23c447382a1127e1a442e1901e889f0b9425e89e3132a354464387690ed61c5c49f82450d3a00842af85bf11850a4e29b8b1f1286022c02e813901da12a41be84fb124e24ac3e0892f131626d417288ed0e8e057c14988b301ae00ac00b81ff040e086445883d10fe6063c1aa8a93151a33b44ca8ca313c208f419a84b5044a11741914293895204140dd81c907b2137415080e1089a3f6a0afc2e5143a07fa09cc5d9163e022c29b80ed0272057c1be878b09f6018c603892f08620a8417186ad0b2e)) (q (ReplayFast.packedGroup 6 0x14c40ab83cf06aa0804459892f124a24ac45881c500360b8c4a089b5018a105c20a840300a20c8c048895103fe328c3fe8acc82af04dc02d85370116100458f8531046222cc4928927125222c40e289411316266c20b8419082a100c028826109ba24fc2fd88a100c21e3410a828f0dde0a4413287c1058211d42cc879d00de025c4a78d4505460a942318222826f0cb402e860500b614dc045840106fa2c7c298813715b622cc4978925124e071400d82e3128227544af815b09ba036c030815710e61a8c0b8817302b217ec028842d04321e34609809107b60a3c4a98c5f028209ac71089e302ea0754178817d01e60a843e0845b19f9056656d815b09ba018406d840102ae1a8c0b8813302e622cc0e2892f010e12a41be8405114204ec0fe889902b2250c1d6880117ee253423382030f8221d446180e70d7e2c320acc1ff0bae24bc3028741156a05620abcadb02b6137403080db124a25042eb892f05c622cc00d81c5080212a41be8531127e107420485fb00a2228410c809112a6388461b817d03fe055c8c783ad0406087c07384751132099409d828f0aba05c20adcadb125e0b8c459801b038a021c20084a90836101c20f80c30bf6228449f806304321e34609828f04ca0c6c23a81ff02b620044838753114e2da4454835d201a21d433a88c305421acc27687431779056e25483d7128620cc3248a6310ea1ea447a84991b65055e1eb8807206504de196805d00b614dc045840106fa2c7c1d483c3042e2b6c4a188b3124a24a410181c513aa25cc0ad84dd01b6018409b85fb02ae05c40c088730f1a304c216828f05d60f6c13541818266175c4a18401127e201c20488e306a222841f8813b050e226416080e7030904de58f84dd0bae22cc0e28087080212a420e840505ba24fc45081370d4605c40b9813b03fa226449880e70301056e0e28943042e100420d841f0bf624fc0318c130dde0b0417587c102b611d20abc0610ab215740ab922e8303061447687c082b7166461888ed08c62c0c6ad878480bb016c29b808b163e100425485d900ba056c1ec88b1082e106420a84dd015a17ea0adc05d0bb249ac043840106fa03840ff80650bf6018c10c8017003200fc0ad893f083e137434f8173030232c415a4181834617642ed85310baa2494497894312820b8c3f588e30e8201443058d030121056e34e878d100a157c291860280cb07fc2ec80e1065a176c9358087080212a420d840509ba1a7c0308cff02e6019460581fd02762282032c2dd0baa22cc492892f128622844ad820b0e8204ec066826301d2226202ec5d924d6100402e88b1082e106420a84dd127e17ec03280dd245e1e3410a8157849e0a4202ec1ff0bb249ac200837d01c20f0c10b805d0bf6018c00b8019049e00d41488c130aba1e2c49f841f09ba05cc0d188b30f82250c461859911ce281202ec21707860ea42ec80e124d6100420d841d09ba24fc34f806119fe20149258603002e0d4401a832b02ae0fd437b88a280b7016c218853701162c7c0ad8adb0bf6181445984a906fa249c49589f9136a0604497805d07b20f3c4588355018a100c19181ff13f608343fe88c3067213b40108647137a113e7668b9080bb2b6c2fd8181125e24944ea805d11661004196821903fe113c26e80db1fb60a8427d842d127e0f6c3c68c13051e0bbc13544fb8c8607243fb88e90cf215945258a491d9a33b4255894313f6230c2768021032912ae3a090d2889f07fc0c0892f124e257c4fc860511660df4061841f037624fc6218c130f820b041778d1308ea113c4fd88c309da00843238ecf1721113e30284a906fa250c1eb86490fe20d544f48a9519da25ac4f081110f0a11a4079418180ba10045fe802d042a1e342ad893f002e106420f88b101b613720adc08b083a106c20a8b1f0a6e2b6c459840106fa015c49388b109ba24fc4c580db0d463f6c92582a10346074444c81ff02b624bc16b820b15ce12a41be894307ae1d0405983551332279c11e8d3d0449056e06d8057005a085c1e18c8f1f36386c4a1855b1856230c39f815987a61f0202dca390a6e022c58f843102b2176420084a906fa016c05583d91162105c20c84dd015b1a7c27d80dd127e1e343ff917310aa180a055c32d00b6017420084fb0432038400b80af127e107c26e869f1fb605c40b981a303a202ac0568141197a38441f883511006103c0ad82a10c6a250a057c4fb01c2017410c80170d3a1e3460980af0abd016e20085fb082a106c20e88b109ba037c34f805b1fb605c40b981330346074429884fb127e20143018631081e22cc49282a1113228f44ad80e90d1e0334088896312da32d46338181095615920adc8b3124a0a8444c89430f82256c35688ef0b2a03a40668aac82b314dc04581590bb2022c29b8c9f1162105c26e84fb042a00b45b241598bb217ec20a8c9f116104062cb864102022112059c7410149022e1be808b016614dc0ad81590527071445981b3037e072c0d1806303fe2b6c15084dd113233e434c80cf1fe203dc5d3812902e6230c77480190062114c22684ed0f8224bc679893f11620ba43fd90f682b305640ad81a30a6e02cc2eb808b06fa2c7c218806303fe1174149892f15b60a842e18655089e1f0417286ff116600ac1e283b91b262dac05a88b104060bbc26e8069041a) (ReplayFast.packedGroup 6 0x164421887c103ea4202077c63d0fe608341188bb902ee18643e08c070bf6086c21180ef1e0a030426e42638b1e23843878c891e1d0976493898b124a299c4f5863d0bb21fcc1068b1f016649ac29888c309e2097449f8c0d0542098478785d11526265484d8241044a0b0c167878284c323ac46a87c121da21d212ecb1f0a6224944f584f11186249c4c5863d0fe6083405985d924d6097454989952136091412087790ed608942fd87c1059a018c79c8c0702ae10c212ecf0f02ee23843e082a11e722f9a090c5d924d62c7c00c801b0042048421888c300ae16fc5f3840f02af1fcc10680b30a62249415089eb0d5a13c40ab893f0d3a157c3b4878d0f0e426c51685fb0f82292c53a82db11d6285a0abc7f3041a23847878a93152a426c67787691e0645dc26e414d84124612091c53700ba22c42ec805b04be0df449783c9075e250c0ff87f3024605340fe840e829b0534130893e82472c7c4588943125e093c091840f125e09843f9853104062054075884715262a544b5825d0a1e1404685861b02ad097649289eb127a00642ec892f24d6230c01384f104ba11f43e084dd01ba48bc07785fb040e1dbc84d42618e721cfc46187c104bb0c3479c91b4849f19440908223806a230a0fec63d040620540758847152a2a344b58ca30226045405f80c10346137434f8137205e100421985fb1dce22820a6c7370e721cfc4618035081e17649358b1f04061f040758f3917ce14a415084ff0d5a23844ee4123963e22c44a1893f125e14c400c812103fe2024091840f12861fbc101881501d6211c54a8a8d12d6053426e80c108fa044421881bd02af360c150414d994624944f5801912861fbc2ec926b0d3e037491780ef0c0617ec10384230ef20cd4516831f09e2228428781cd1a162c9433841238e6e1ce439f840f003204842ec926b163e249410187c1118624f440a80eb1e72009c5f38529054213fc47081c71641048693585d90c7a193c328829915c503be030912c80bb176458f805b04be0df41df83bb074e24bc4a1805d024203bc0a685fb03fe082c09080b30baa080c40a80eb024505364028c1309aa2eaa091c5d924d61a7407088050c0618c40ac8123054240344888c970f822eac46185910bf6140416d8be082471ab40de811512d2258c4b6899518fe319c6d682450ac60b045ec8c170f8103be22285d9100a0eec49783bf128602cc070832d06fa13740568061204a2bfc70281a309ae134c2188123175603bc4b485fb132a2c140ff41218bb249ac34e80e1100a180c31880b30036008421880af0bf607fc62485d50406230c3e08815192e0b6c3b782a111d631a478b405d963e016c12f83bb125e0efc4a183a706fa24fc0908157030207f40a6840f0406205407581ff0226361402e414d8bb21754101881501d607fc10587eb0e2e01742fd8a95151a25ac7348115029a06f40a782a1110e301c46f87c0830306040fec63d081d060649f80b30baa080c40a80eb03fe01745498a95132a25ac1208115043e06f40dc81a508ea0a8421888990b863b620acc04100c6015c2fd843105b206e461c824482af1764070926b06fa006400d80210862015c00b820704320d1c2fd81ff0ef2055c318863d0c9e180c3488aee82af02cc29887eb0baa249410189eb102a13c4504805c8243016c12f83bb125e0efc4a180b30bb20384196837d09ba110c030869f1c0a04dc0b88c9900fa1b640d181e9098a135c2698431015a006c077812312d225b44ca8dad048a081c0ab83f107ee0d443f481590c7a04820acc8471096203c47088cb11822bd20abccbd0bf6082c0ff4123a076045c090c64f15dd03be03080e108861a7c64c82d905ce0b342fd8b81043209945a28ace81671d040ff40ad819a022e495895c80bb1fac59a405b963e022c29b805b08020df4298805d015a175c07789251162250420b8419082a100c02884dd127e17ec45080cf00c21a8c3c6813702e2068c0f18121039e079c2188899054207fc0368597024624bc171820d012e24dc4ac88c301661424874894282470f3410a880b206d03be56d80ad80ba10041be85d924d622c406b84170832105426e85fb0d3e02b409b81e3024604840f3843122c248bc3f481ff081e24bc4a182a10e822cea02ec10508020df419683c1078a0eac06a805d0bae18140ab887302b224bc4a18925040617ec4ea806304321e34609828f058203bc26e842d0d460f6c09b8171039e0502077c25d0f1a24ac4da892712be100420388a10642099423a821f08c6060407781a900e20a7c4d689af1aee278c5da84bb1a7a21d446482a110d61a5c4524185839e04da0c0c21f08c62ae44e489af0e99056620d8201125e250c10184dd00c21a8c92581e3039e079c218889905421ad4232859711de190479a415780ba175c06a83c507820cb4082840106fa24fc20f841d08122b6c4978943124a228426e85fb11c61fb44ad82190192055c21881ff100e0a4c3a0835102b219d434c82a10b2e363c0adc6411ddd0566030813702e204841f88c590ab60a3a0abc02b03c631642ac813680bb035420085d924d6017449f869d100a180c0928123026e137420d85fb00c6374a09bc06102e5017693585d901aa100420f841d09ba17ec34f8061043205cc090801680b704dc02e85d700b6022c254837d163e))) (q (q (ReplayFast.packedGroup 6 0x212c5498a95151a35446778ca315a211d417c816f1b5e16fc03b88c3113213b435a909b0dc61dbc3b585e90cf60ce41d4833c853f0eb414f853700ba016c12f83c707620ef41e588b103fe250c218840f0bb2035c9358b1f125e0bb43e082031186166440a8b9f006630347d98f9b0542086c356863517662ee426e8a95038233bc5a043ad80ba2c7c02d825f077a0f2c1d883c7125e0a7c45881ff128610c451788c3081e0bb63a085010c72080c55788151d9a2a4c5dc42a391d61904697429f853e017458f805b0a6e097c0f783c7125e0ec41de83cb06fa07fc45885d924d6250c02b802b0e821fcc06b801704360c1463d89f71b2605bc26e858d0b7e230c207863904061f0415088150d5a23ac51d8d27152606ac6a8889915a201dc23a429f8a6e017402d825f053307bc015908080bb017445941dd8d2e244414c405d83ba0a8c02e8b1f00b614dc12f837d03fe0bb44a183b3077e080c45880c50ffa09c4150865508ce29c446187c109da191c2c88ccb199a28041738a2b086219d42e190fe84e307fc3fe820d018a24944ea8643053e230c27687430b1e332c6668a01194628ac5168339067a19ec33c827107530c7c215429f86b208c44fd875908620d740e387c1022e33cc14f43598036008421889fb11850bb6151805d0a6e249c54181ff03ba08c43028b1f00b6097c1be88370c921fc43a0831b054a230c27688851d9a281c4b48a93132e2dcc42588c9066e0a841a387c111a6237c40f893f06aa1a5c1ea829908620b9c58b8245043e082c23a85fb05da304a14cc5c305310d1e4b486490b8244dc26e80c321e6288c0d1867515450cde4648649124e2a0c30288eb11aa23843e08875103e24fc3d487870fc610c40e3811721be045405f84dd01ce018481281d383a62262152cb1f0c921fc43a0831b09ee142415282a11322194c2dd87c113a62fd4293843100060cdc26e81ed199d0cde0dc859905ce43cc4b48c5f17960264464806d0647403c44c432188863812152cb1f0c921fc43a0831b05261f04475859510962a4c54a8bcb12d60b0417382db086217ec02b802f0b7e3d3c05e84dd034643ca149c4f70c922c7c3aa82930862071c2cb82a5127e09843c38b670cea30fa18dc0190036008421888c300ae16fc27b85090a4e2a74311861d0ca61f0415088eb0b2a2d4c5498a951aa233bc5688a1708ea0b0476c80bd1132068c6d142f1836203ca152c6490cf223845b341dd8546017458f805b0a6e097c1be892f07920ebc1dd8943052e07743248203116207fc46180c50fea13b439f888514023b3465189691526044c08b8da5108e039c1ac81a31192204c44c8c85066e21d424a85fb08020bfc27041dd80322c7c02d825f0792250c32483bb075e080c45881ff118613b439f801d0862015c6c181dd05421f042c788eb1b4a34ac549867b0cf23b3426e893f0a2e2bfc2b68011170e31cc3b785fa852f24bc15289430c9213dc01a906103fe22c43ae82a1018a0a4c6ff90b30a1210c42de8e33038e1f0430e8117186223ac14b42a58bae202c00c850f163e250c49784f720c207fc492820311621d7415087fd127a37fc013858d0aaa16f40e387c1186223ac09c81011b1e24fc43a8d2b11f219ec88a84dc85472b6c02e429f85ce3a8a14cc1f515450a5e2eb896d1b5a311c5a94293805e16fc6ff41dd8616015c84085c509ae077405b8f990109017651c805d081d048e3f487f90c061a7449f405d963e016c29b825f0526250c1d981230462017445885d906fa080c07581ff041a0a5400c82970a1e1d0c280863b007e327415086ad0b1e1c3c5f089ff1d9a281c1608c7f12d2265c40b91c7048221d444c821d043e11d403b91b2852f0df458f805b04be17641d9820303fe0174458820d052a000c0028019124a27ac29888c309e232c4017843105320a8431b8296853308c453885bb192e49b43e087e90ed233cc1738e70852f176458f805b04be0ecc10180eb24d60df436f86ad0b2e071c08a896512da328c63386e50dd619d430187e9109a1ffc49f88e50d0221e446787c109ba0cd443a8281063e1b640e688a0852b176458f80eb24d60a5446180210a0218ec14b82a114e232743e084310b220b9c5f042978c7614043a1802101d6163c3878be11d9a281c1608969132e04548e382410346071c44c821f086211d403b8dae852b08c46588759181a14bc15085bf0b7a18dc21887c10036071c67982e71d850a4e09182310a6e017402d825f06fa20dc1ea835503fe103c077cb1f1162048410680b304621764935863d124e262c077800500060974287850104c600fc13282a103ea1f04348905b201a301c49f85fb08460a4c5498995048a09041618224852718f43f9820d1e1e2ee4465861910ea3c1436780c1164a137212ec003000a24944f588b10bb249ac29888c309e200bc218829304ba0a842dd926d201a1da43e082e71699097631e86ad04c20972149c63d106e24fc4048c9705421ab4470825d838e165c5938f0e81df249c4c5863d163e22c4090820d01661764935825d0a0203bc49f8263054209943e08787201a1704622815909b909962c8870f17c2281c1678997044a0902131c5010d5a163c3878be113fe281c4cb8241044a0a5c14a8a1281df140431e88b10bb249ac13182a101de2a4c766870f155e) (ReplayFast.packedGroup 6 0x17ec45884151a35093e01682431bfa353c17a820308ea3cbc2318d511fdd090e16082df1bfa08542fd418b8402190c47885950392250c618892d014a0f4c04e896d0bf63cbc08b821508ea00645ad415780ee22cc12f805b02ae0e7c1ca8389074624bc4a18757104e062c46488e910b224fc40088b083172c7c29b89431976230c2c7864d0392016c0c58431003a1d5c30289271162080c0c88a83042e08ac5e8881d04a6226417b883108ea21d4359879f08d630bc6804157963e097c03b88b3039207fc127892f04861d4c3aa8943118623bc0ab4243963e175c49781c900b60a0c46180210c9a1d0c12188c911de23a44a1893f104e2164400829308620b8c0768969022e08041abc0c511610a4e49782831186090c47783571285090e58f85d7125e1d0c2c7864d0042072430282931286249c100835713f2262c276843117220b8c0768a07048625a44f1899702fa12ec1ad918e86af14dc2e28b1f0bae24bc1008ae709f617ec49f878b0612241c60a42938392055a141c5370bae13dc1ae8f391bfe250c00c874105260802127cb1f0bae14dc30288b3039207fc02d875702aa230c2c7824f1286209c1ab88c911d23e6442c893f10021e1c6ca8431003a0a0c25885d503a211d44a9849886af2c7c29b85d700b607fc3ab81551186093c4a1864d0b1e07240c58431003a08040c881d112a629245f641d1803a19347108c1b17b6045a0c8c2c105a20b7423a85fb0452331a0c5cb1f0a6e1d5c0aa88c30b1e07fc2eb805b0b8a00b402b85ed1d520c3c5ba80b71f1a37f4115872d045202140c888fb120e081c10b83270fc2099c0e8818b10da24fc3b483ff06ae19e44588c6509b90d5e5638acb18022b62127c58f0eae07242eb88ef0c9e1cfc1008a051b1e444c00e8bc5086224fc2e2830f16ea1e1c613415589ee3ce401a8dfe8157106449f409d94fa29dc6778ced1a92175203bc25f116602ac29b805b163e250c03b809d081d02ce3ac85bf016502762ec81ff0f820a8435686370392165447886eb1496319c6a889e71e5e11d404e892f19e60e7c1728c871d6232fc25e876910ea24fc200869d11e645ca04ec6ad0b2a18dc0e488f10dd6319c4f38a4b1aa21d6c114809d08620ba453d8575192a006412b90bf042e17ec4588415072a12f204ec02d075101de29b805b163e103c2ec875303fe249c150898b058a01dc497839f049e027421840778bb21d4c16281c90c6e1ab40ff926b02aa01dc46183950a02163c45886eb193e292c6858460858b232447488dd127e0d5c43a409d8b2e006c17181c90c6e1ab467086eb192a265c524806f231e388404e8224849f072431b86ad0bb21d4c93585c500ae02cc46180210a02163c3878c1b14921bac37288e90cea402c49f40b38cca2fe203bc1c90c6e17643a981ff24d602cc218859702aa230c68585010e1e3b344b48a4b022a334407588e911ba080c49f88750ffe01da0aacf390cca3ae2059c1c90b8a00b42f68b751f1a17ec10e822b045223ec101847510ea03ac40b82c5163902ae58f88b303fe093c49780ab081e18f415087c10d5a23bc0e4859507ae2d02055c40f163e22cc127892f016617642ed81ff074618f415086ad11de0724055843105c6006c2cb85d112ce294422a8155015902ae58f853711660e8c0ff824f125e0a8447781c902ae230c93580ab005e2a720abc0210b1e2812055c53700ae171449289410bb22c7c15088b30c7a093c49785db03fe49ac1d188370a1a1c94287802f0a5e055c2f988b10abe02ac49d87870bf62ccc49f424f8a6e07fc58f8231049e10e420783a3054224943e086ad11de07242ca893d0e72337c5a08bc7149629246a88ced16f627a478b8c030e3218541748517004d10e60ff840f0a6e093c1d1883700b62c7c15086ad11de10e42b9843107ba29246768f191e2e080c407881104562bec43a4573a4d62dd401d822b1186080c2808c70887314dc2ec875724d6016c58f850d0e663ce401a8eb916ea27bc12b85f30bf6003410b855f11621e1c20a84388adb163c28f455da0e604422adc6551e8115561c78b3c8a4733bc6b785730dd113163a988271fbd1266037809888fb165c6d1445b8ad61baa216c56d0f9d10ae60d8a4b12a62fba204c7f70cf23bba202ca7d19de4772201c5c70cbe459a0cfc6ad033d0fde1c88f1887eb18f41d2815382a63c5a1edc59905aa1e7403780991afa29ea1ecc63d01d60e447658f1887af0e8439c8a4b149235446768b7b190d0f3e48491ba875b244c2e38bbe87530bd412c43578ffe208442c43398b9a341a19ac48d09bd0a7e332875910c1053631b81c7058e32aa03bc82511f6216202ec8eb0c82212a02dc05d163e016c29b825f07620ef41e583c7053e175c1be81ff101624bc4a1874100ee10c456d87f1124a22c41018a67029a1f042cc82e7066a0a847f18875102628fc4699108866b1fc4475864110962a4c54a8d5119de28fc65f8a7b0fa221d449f85710ed223e488a86e30cf613720a6c20d0fe21d0429887bf171e230c2768645003e164c6258b3d14023b345038ca3145a2a4c4cb8b73048205341ab878310ee0cd203bcb1f053e017402d853704be0f2c2eb8943078e24bc0ff874107620ef4302837d03de015c015829919421f042ea87f1124a22c410182a113aa083447585950c82)) (q (ReplayFast.packedGroup 6 0x332c7668969149603cc0d181b1037a226426e806101b641ec0e690250cea24fc43789390dc621d435588ff1e0103ce010858f0c9a159437585e90d6a086408b838d01e50a5e3ad82951a7e10c414b8474843300842c7864d021e25a44b68ecd18ce116c10c4297838e00741ed87c1122a05560a6872d2349027641385d70a6e016c58f8cbb0eb219644fd84f70a12096c4978e330a4a0d74218880100320014001858d1f661f040e3893f0e7a0b9c65f8a7d1ade148c04c86790d0201b455e807d158100ee0aa8b1f0a6e18144598adb1286016c0ff892711622a0c1ce803b1186163c276873f05ea2cf46958431004219ec33c892f09ba24fc0ab801115fd00ee58f853712861814459815515b622c41ce81ff00b613dc1528509052e24bc01d8833045600d43ae8431029a096439a8597038e1f0416087971862027453d4155963e18144598adb1286016c0aa81ff124e230c541858f05ea10c414a892f074a008459e42f58e7e163c3f8864f038e007459e8ae507223b345258a931a02207c420415591662b6c4a18155054a24ba178c31114b90a961d28537054a07fa0aac15511650a7e327811716ce25b42f38e3482ab2c7c29b89430c0a016c27b8035042e1d746fe81571a7e05546378dff058210c423a87c1040616340e3879d18621f3c1c8809c852b085c0ab4293919e21d2141c11305e2045a12dc7590cb2217210cc0210ad902be2ec82a1015e103a0fec803056a21742a9872f1501067e48a875310b104e64028c52815f2c7c29b88b30c6e01dc09c892f00b607fc493898b015e23240cf81fd0f82165467988e5127e33043ff85fb053e0b6c105876f11860084280870f17c2306c503838d14ee265c3e48225047d07f631b86ad0ea607f446180210b1e140438789ff050645520cfc077015e14dc93581ff027224bc4a180ef11c2038449f869d04c2201444f40af8a6e249c4c5926b03fe2c7c45986370d5a04e4497805b015e250c12d87c10b2a33cc1498207000e08644588399033e0a5421880b3118600841314219801a08642fd82db0ede1f4453e8cef0dd61b8c0d181bd0cea41ec26e429384b61f042ca8927131649ac0ff86370d5a0a4c4588399041a067c21880570166230c010850104c60bd43878be101d61c8c39089ff1d9a0b3c16d8c7f12d211d42fd8817238e41946608875113221bc47f8e98833f165431b801b05ce067c5e58a4a85eb1654493898b03fe18dc35680210a02098c3878be101d627fc16d8c7f0bf6203c40b8cc1170623fc43a429390060384128814706a624fc2fd844305b613740de86811991096e0ff86370d5a24543a981fd1186096c010858f0a02200c387885913fe0a0e407882918fe09fe075820284b724543a981fd118607fc31b88b1024210c400d8597038e067c5248e210732088e306811483fb3ce45df4121922a17141888a5722021f7c5c140af8a6e2c7c35688b30e82088c218825b127e295c3e0859501de03840578aff0bf6137416d876f037a1f446a98b4081df1d0429b88b3074a176c45880ef02421fcc1aa81fc84a30384128425b8a6e2c7c45982230862015c3a083a50c6e1ab42ed87eb0c162a546778f0309ba1a7c06e81e9205e05cc83d85fb080210cc45880ef04163c2c45042238e820e9431b801b0b2e071c0cf8bc9149225b467683f4827304e420741d18eba34fa0abc30b005a37f20a6c757130d04e6459815703a207fc3e0875b0272232446c829d104221d209ccb1f0a6e016c3ad8d3f08ea1e742ca8925128228f431b86ad0bb614c40a688b10272081c10a85fb0ede0b2453d8a7d14ea33bc640819f0dd61b8c0de804d0d1e108c13f4139963e1e742ca85370eb649ac31b805b0446230c09c873b0a0236fc73f843105823eda111c75b0cca00d4297909d1f3505363ad8d3f08ea200c0708217193e0d4c0a3834f086210bc2fd832b029a00646a741d18a6e0c3448a876102f61ca47cb4157963e14dc459805b1286055c12d839d072222c431b853700b62c7c0ff892501c2085c64f8a3d0f82080c21881d10b2a23ac115819f14963b346a88223127e094622288b484471ce447586371d6e32fc30a82c11556088c128425b928618dc02d81ff124a28f43e088eb0e72074442587e90fe61fac458893f0403038410b8fb483a31ce44758b1f0b2a18dc35685db0a6e14c45498a951aa233bc5a0819f0dc606c40de843111321374347802d08e6037463d8cbf08ea0b242fd4157928622cc0ab839103170c343ab8b710405055e459830d03fe1d5c5b8820302ae232446a91a50f5221d20abc81501d618dc3568f1713ba2a5427f856319de15cc0cf84308273006412d8d0a80ef2c7c03b85371166097c02d81ff0542055c3e08139125e0b941cf88f10b2a072430285d70402190c0c5894306b22f2c4b48a4b022e17a42b2418b8e7a0b941cf88f10b2a072404e83d714f615c43754139839207fc2eb8139072a0e241d1894319761d6c67888c30c9a165410088b1040613b410b8c6f003200b429084311d9a10aa09cc8f10b2a07240ff85d70402062c39b875b0eba250c46187f11b1e04e449682a307a6281449f84dd0bf60074229878d17fa10c20c5c8f10b2a07240ff86050bae0804321818b1976230c141824f08620ba400e81d112a629245f7428399e2175c1008215042e) (ReplayFast.packedGroup 6 0xf6036846d1cc900a62ec803b007a02ac2078537005219a493580d7096a24fc47288cf0f8221d44108ff680532c7c29b805b0d5a19a42ed81050a6249ac0ff80d7015e2494218895b0b2e00a449780b10a0218cc3a18aaf14023b346518a4b0dd61b8c0d181c1036a19d409784dd0196226415a8603026e073407a88b10fd210044508203041a3bd2058c92f01ae19a493584b5127e24944f581ff0bb6230c2788759145e00cc5cf81fd0f823e6c4588cf305ce1dac10381231d0d00a6492893d0cd2035c057843103fe1ab40828231175a00c43ad80b10f8204c469f8633034611d401483da815702ac2074135842e35b2055c03d007614dc02d8b1f0156250a06cc0d9069d049e0da828a815718d40ff8927131602ac46488e111d624fc3e0869d14ae1e1c1308155027210c4461892f11621cfc00f839b05da08341aa82628157035c0ff86350d5a02ac05784310b2e02c44978741024e230c2808aaf1d9a292c14581a3036a04bc1498898824f035c05784310b2e249c4ec84a9145e00cc3e08131025a0b9c0d181e503b2039437584dd1132040c5258a4500da0d546a88cb50312060c5688a3f026a1202058c0d7015e10c42cb803108e204c409685fb034607940ec86eb09ba22640818a4b00da0d5462f818b0d761f02055c0d703fe18d435685f30cce230c2c785010e7e02ac49780b108622abc7668a4b15260a2c0c781a3038222c426e8443026d02c639f80d70c6a07bc14c80570056392c3e08293113232a426e81ab0516292c5248ecd1aa233b428b870f0e321c543058233115d02ae0ff866711861cfc280858f0be6249451e926b0c6a1ab42ed8531006211c42fd80ab086202c43e085cf1b7e1dbc1708475115e0bcc53e8dfd19de00345a086e30abe07043c888730d1d02c60ff818b02aa053440a890f120608a449f887508ea3adc037879f14262a2a055c471006208c4492893d020a021c0f7829900ae0c2c0ab80230f8236bc28f806913fe284c3ce8475030e049a01ec03d081d01364108b0e807b00ec58f825f009a016c01e892f0156143433481ff01ae230c05888f1058a02ce3a987c0816318cc280858f0e861ab405884310396313455740b1924e2a0c31985010b1e1d0c3568837005604c409681a303ae03943758899020628d45258a4506aa20a47668d51196a206c28b846d0e2a02c464384750f821eb411687530e6902ae026853709ea24bc334805b01ae02cc0198759145e04c429781fd03463ecc7cd88b1043634141c981930ffe02aa01ec03b163e097c026805b007a09c43ad82c484e308c43568669106e04140ff80d70062230c49289270eb604c4096858f0a0218cc49e8a83034603943758a351496319c4078ecd13ce446c38788030ffe008c458893f0322106425e84b906fe080c40d80f508da226201ec03b0a6e097c026866900b613d401e876514de14bc397872b0e6616342de85bf22362ddc12b8259086207fc3f4860110061ffc48f8215026204b449f85fb06321de45b1868109ba073c36c8081020612841b988c7057e0fcc194404d809a103a10cc739042a085c2fd88b10ede10541cb8b14809b14dc02d8b1f12860864286863511de1ab40ff88c30b1e1cfc2808271125e0a0c0d181b711320a4c0e5804d1c950a4e07280f51626080a141c3a10e7e18d4477828b178e292428b8ced0e32434a138c50103fe1cfc2c7863511de0414018827108620f745258a491d9a35446768c8d18f21c6438a8203167621041158397101e20444588875042e2bec6fe87c10582300a138c2310e7e249449e8087193e008c458870f072e1fcc7668a930c15086629b805b163e3444287863511de1ab408281ff124a035c019893d145e04c45cf87c1034616342df8739168210c452583d705d235440148e91192902be0f7809d805604c203bc131009b00ac218403b85422c7c0578537116601dc02d803b013a01320cac6590eca217a04ec8c90c0a07fc413809d125e0484461864d004208642ea84ed1162065406287fd073228047668a2b12d21b8408b42199192209c09088c300422b6c276819513fe32d410c87c111ca236449f88751002216442d87210c3a42944ed8459092a120c2498899040611d40d886b501ce3d8210cc82711921d4c0cf885f1002187449f8281052504863ac8fdc813b209c0ff88c90eb632ec0aa8d3f10b2217c46187c10fd218c42c788e519e224fc4008adb09da22c423a80c5013a10c400e82d500de148477d8959038e026204ec157040e004410a8aff0bf613743b7867b14b1013601d894311662c7c47587c111c2193c464853700b607fc49f8a570862165c0aa892f074a006c56d82a511862b94766896915260cdc5b9403b916600ec30284a90a6e016c58f81ff013a03cc461864d009a24bc01085d509da065449388b11d9a257c062839912d209c4141404d963e14dc02d81ff013a03cc46185310eb634fc56d84ed124a22c423a8941018a1ff410c81a3037a071c26e8431009a01840ab81212132081c00882150f823ecc0b985fb19e210043b782c91f3d08663ad8d3f08ea13b42c7864d08123bbc49f867b121613742258219086200741ed81550f81086618581e909c903ce41385d70eb2196484a825a813b209c302853700b62c7c04e88c30c9a163c56d84ed124e257c14b892f0e86))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b14489804d0bf61ffc37d8705082a083c49f86dd034607543bc81db03be13744598431008600741894065963e14dc01d88c30052016c4a18065016224bc09184310b260b8c00f840f074207fc280863901e61c5c5f04123816224bc2ec80570b8649b43b480f3081d04060f88bf281e70e840ff873f0a0218e43e0859105ca23b43e88a7d14ee281c67685170e32182a058c1ff016210c42c9873f24d617643e082e911da032c4598cf901ae00c40988a1b0346226410c806d17f6010403180970bf625643b78a7f1809032e2c9801d0746071450240b183fe176402b802d0b86327c93688b10ed20e5c3f9840f03fe1cfc3e082430b2223b46c6860a80cb103c58f85370bb200a42e08bb10bf6250c01d926b0d221b7c02d853100ca24bc1d080b1121a1e1c8068c83188a002c26e88711a1d02c64a1892f074217642ed893f11c610740a840658b8249ac2ec86910eae019405888b319f2035c01884f319f6003410b900d101102c646184310b26250c0ff801d074607145028d0d11c62d2449f406580ae2dd41148344807714dc2ec802900b616ec032825f0076245c3ac8bbe80772c7c29b806504be1764014803b000a325c3f4802f086200d449785bb173e22cc28781ff00b6250c058840f074a1d0400380190bb2176c12e87c104a21664173893f11be01c430540b18a6e176401485bb173e22cc01d8035125e0e94032825f0006006468c81ff24d61a442ed805b12321d545d890c11ce640342018e591f2e17ec397873303c21374263820b01fe0de40c040658a6e176401d802f086200d449780290b76000c9368b9f1166001468c926b0d22016c1cf81c500ca302c3ac84b511620eb449f87910832064c2074065963e14dc2ec803b005e10c401485bb173e22cc01a892f000a325c3f480191286019420781ff0e820b8c1cf863d0f82166447689e900e32f2c54940658a6e07fc58f85d9007600d449789430e8200a42dd8b9f11660e7c0178431000a325c001926b0bb61b7c2988bb1201a17ec49f8809041601944718151068500ee014853709ea3032014c2a1005200ec29b805b163e01c405840a58e86415a038c1ff014a1974413807104be098c5a381390f8222642ca86b501e6032c4648a9110b604844978cf30fd2230c276863f183e1b9400f8a490862288405f80ae81e706d40d5843104661372065c07104be04e444c86b5168e1f042ca82630cba1ba45258c5f01e602bc0658431003200c4036892f05ce0262079c1ff01aa033c07988b109ba319446140cb83fa24bc5a387c10cba02bc09684310c560b9c03690e90132007c4614071819601c422e81cb0861032e46488f101663dba038c1ff00e20064018802b006624bc21888c30b2e0b8c276863f233e3b3460d8a4b12a62fb2038c925128207fc2988071125e032c05f80d5019e22c426e87fd0726083433d8417067a26fc4dd897b13c2058425e82e305ae013a065c65d174a04b410180e50c5603dc874889911861ad4232858f09da18fc3a186eb1eb6292c2b785f880e3209c32e81ff0bae2a4465d875b2236230c2c7863f00e2203448388f30f8221d41218d011aa628ca038c75b0cba035410b8ec91c1e095c10180e501ee08a444c84750d6a11940388f5a814b07fc4a180a504be04040d180cb11c223ac49f87c102460a6426e81c10861032e0ff81010346175c4a180cb18ae00640038031005600cc49784311186165c0e08b3d09ba0e6c0e688b08197068c13189430fe2190405f801101aa033c45884dd038210c414c80cb02ae1f04461892f186213b41cd8d2c8203098c4a186410202232447088d511d624fc43a87c104c220b43d4829902aa230c218892f0b1e13b439f801f183e1aac35a8185918a125444c410184c6250c320856514963b340808031005600cc49784311186165c627410184c6250c3208565149233b43f88101125e1d0478781851161098e33c867b127e13740f28122830b19044938a8312be181408280d501a2315c26e81ef03b219ec21888990aca01b435a8a49148a33b465a884b10820e3c407881f040603c407c83e1031211fc23a410192861fc432089271506181423885fb02021f042ca8c310ede0614458826311321ad43758a4b1492354467687c7108236943cc881e84c7076407b8c57216a033c46184dd0cf631920c2c59508e217ec14a80d108621374170867b080a300a080c29902aa053418687570862240c1158eed10ea080c4588385020102964a181ff030a02940d181c318ae066606784dc830b23bc00c8031005600cc497843111860e842cb8b3c814b250c47781ff0fe21904052892f09562a5467785650cf613740678c57039e078c44c847d086102962eb894311de07fc3f88641124e2a0c30281990f821654618824304e2226413188b1072e444c0528d8f1dde279c1518675097a137420080cf030909c62ca88ef0d6a1bac5258a4918ce354467689e71d622104736881e84c703542ca864101ee29e47c184dd118619ec27691dd14963b346a8842d0a2d06667e387570bf60f7c1cb838b116206641014233819e02ba0fec65d0bae2a443ad909709b23bb419f41cd8246110c403835283171d5c5f2418781ee075c0974183842a37f209cc1d901ee2f02091c0cf00c24092065c5bf175102c656d802980520a82055c67b1445) (ReplayFast.packedGroup 6 0x13c32b80570b8600ac0c38d9303e200e40bf80b50ece18b43158085055a0ac439a4051963e00ec29b806f125e097c4a183a10052016c027865703fe17044c8809d118610c400f859315b62cf446488e311ae1792027c1ff125e181429888b3073e013c4a18467118600843a180910f820b942c880cb0862071407689690baa2494276864721be2504625811718362ffc4a9820b00a1032e17288b3004219541cf85c315b613b432386ff19963b3460d8a0712d229dc4cb90df17ae438426e409192261312027c92f073e07fc3028741009e1f0447682e50196230c2dd865309ee14240488527086200640e28599179625a45498bd50ba9032e0108591167a1752048c5c30ca614245fa404f83fe175c4978741073e1814298899111860084065804f08620b8c0e2859301da17544928ae512d2250460d90f312a60146028809081970e7c55a85d4809f021c0ff8adb124a17ec4a0815f009e10ea01cc1f10b8600e485a86270c5619b42ac8526813b14dc01485c10076195c02d80570056061c0f88e0a80df2c7c29b825f0076175c014805b046207fc09588c300de250c32a88270eb63f7c42e88c9122624243f4880d0f8224fc196821719e216443b5809d08620ba43e88a7d140e35bc06588b300620354598825704520c641368063002e139c7438211124a2622065c2e90b2218140e2801d013215bc28d84ed0ba9027601d8537163e175c03789430052016c3ad88271fbe244c3e089090256230c2c8865510ba203410b88c90b86027445986ff005a353c0ff82030712093a037cb1f0a6e00ec014812b1186016c0658031013a10c42c9806f0f820ba407781a30a6609e2077c0cb03fe181409588c30e7e03d410a85d501de17ea07ac8ed019600c432b81ff0256230c39f8dfd15b619143f880ef0bf60bac23a8f2f14ee33b44258397071622c4532820281df23b4018865703fe336c3b780d5180a315c0968d5103b603e44f188991cda080a037c12b1186164c06580310cae17043ab89ef15ee09e40778011025a18b431580f9032201bc3d68e2881df1d5c6fe825705820bdc115806f8bf611d410184dd00de0e2c20d8043012e25545f540cb83fe181409588c30e7e22cc07787c1019610c4091821501e9032e47680ca82571d7443441238c0a22cc07787c103fe00b46fe830101eb17541e985fa81df0e8c30285d70d0e175205cc65503b61b2480b884f200102c632a869712121bec3128fde813b00ec29b80310052195c02d80570b86364c0f88187184501961a7834b088a201a01dc40f163e14dc01d88c30bb2019412f8029013a250c64e84310b2649ac3488c0b116229c40ff805b0a02249c3e0898b0e7602c405c892f003e083407788b301ae2bac0918a7d14ee30dc122823f0702080c11280f50f3a486c44c41238a6e07fc0148b1f00ca097c04e894314e21f042ec926b0076230c3488c0b1162327421885930a02016c058873b017224bc07788b30ad224fc3b580d715d607cc48b8cb30f92300c3e58475119a1e5c43a88211746124c0408103117e137c1f482be81df08341cc8150817329c43e085d9193a10c448b8cb30eb6468c69f80f310ea11d449f86b9119a28da058c2e705aa24bc23a875b1a7d02762078b1f0a6e00ec46180b10862164c04e81ff0e7e019412f80290bb21a4402d85010c72249c3e0898b017222cc0f98cf901ae08dc942812b125e006455782e7183629dc51f815510ea24fc5d18331020622c41aa839b041a099205cc537013a2c7c3e0803b118618e428080b10862164c0ff873f00ca097c93585d90052016c0828d0b1556281c4cb80b9125e00fc17383a501de091409180e1040e005a05cc1ff0e7e14042c98aab183629dc4a98ecd152618e405c8a3f10ea24140aa893f02b21dbc2fd82ff042a018c60841598b261f243e584750aea0bcc2498a85013105563b588df1805048e020806117be06e426e40b983fe0b0417082d50bf611d40318215182234fc832893f0e461c84437876b11be1f1c1fb8799040621d42458e5481631764014805b020222cc2078b1f0a6e00ec461809d0f82164431c850100ca097c0148d83125e170c02b81f503fe176402d8105074a0084077870f1836281c53b899701622f845eb820711be094449f40b185820b6c16780b90bf611d42208b810566136a04ec40f163e14dc01d88c300521764032825f174222cc02d891902aa24bc01083a50b822ec42fd81ff0416194439f926b0d22176c077850101c20c8426e8159201a060404e84310b260b645f0409d923207d4188907514d2138c0cb848f0db9019658f85370076230c014805b00ca02c4207809d0862164c93585d90d22302c45881ff0a621f0439d82e9024624bc1c9820d003e064c12288b3133215a453f893f0ed6239c601412385d2249451e926b0bb21a4460588b1196607fc2ed86df0eb603cc49f876b11ce1fe420c87d114ea354473489e3110e1a2c0df8c0909720e541bf88b3040600c45f181db184a22642368874813b49ac2ec8691181622c465981ff00ae170c9368123125e0e4c106809d1166103c0c9c1ff0a021f042c882e502a1027606b81f1013905460108bdc82471d6c01680f30f2208541808dfc81e71ffc67a40b1963e14dc93580290bb21a440328c0b116232cc01d88c303fe016c3a985c11762)) (q (ReplayFast.packedGroup 6 0x3bf202cc78900b10d1e2e687dc868b167c2c98a0a8687167c8cb43418b5e19aa19bc8c900750cce38183318be61c02193c2db0eea22ba190c1c3178d0c762d183328637077c364870286270e943288f9485eb19f409142f38ac20042177c6e90bba1baa176c82311fe10f2175c38b16ad0b6632b8eb2858b1dd41648dde857f0a4437a42bd872e0e2c3a841918346064215ac1c70396127a159c2c118750abe77482ae85630d4c1a883ab06550abe3628657121a1c0a11fc7af0da2240c11f42ad8a6a00420adc8eb02b50aae0db86ea81ef03dc31742a591fe0a72021c04314e500a61d1802885470bec6f8429f8b6a0c3c0ef8f5e8533242435442978c8e25ac503913b022d066e0de867b23b900a647781c9005103ee2db86c503be01e407d819b034202d424b8053027d0a5646a88748527114468a428b8fda433a141c05303d63aa213cc1bb21bd09c60628a2a84db114406d8d1484cb1b1465985b7122e07d4381426391fe276a130c30b04bb00b4675424f8d521bf20c0c4e90301090e17e8d588127317c76683410125002e005816e847f123c521423383e62bb210cc7691df107f64778641222631820eec5b513e9073617e807b170906e602a8b1a825f0ec407c812e8017002c62b4197805607bc18583c718ae002c675419383de00ac0aec3bd02b9064605f8c56830f017c2298172830319dc31f8eee82ff035486841778cee47720b5c1bf20cd057e0e18f2282b303145a541559f8a38520a8c1c30dd904f672681f5013902163a98084816f00bc72880b6826f1b2c2d78d19017102863dd80a080b703740f4805a80eb393403a41238ee221f2078c59f01e103d6366810280db01b444c40f18382011461e40ef8b42239483e40ed8d9602e2065cdb7047902e634988f70df501d60fa807481632acc2f98fe6813b39d42f98905258d02660338016810b3c84445408191b2411a03ac2f91ccd01be03a809280db01e474f406391ca0cea030c6af0f4d016e0298550809f128c462403b837a3c8a01cccef12d6072467081150a7a184c3734029a2260a7a008c537007600e4014804f0cae07cc30285d700b62c7c650812f03fe10c4313809d20022ba446188c9122e24443e08593128624fc6188011125e0b9c00f815514fa281c57285d4802304bc07c86050062329c62b80111bfa0b040aa8a7719da175432282031b4a22c2027c03b0a6e22cc01c8029009e068c03089430caa245c80086c9113206b40d2843121b61372030c537007607fc02780cb124e27e40d180390c0a00a458f86490fe201844978741074a0a9418d88c309da2e447668a93109623241a387c10b22237c49f869703ba2a8c218855703720b9c26e8ccd20f622c2030c7f10c92249451e81a30dbe14c46c1812b0862230c0dc8593003a13b439f84dd15ca018489b869920f6280476687c111622a4c062839d02ee1a34515404f8a6e00ec0ff80390c0a00a402d8b1f15b6249c5418063125e01b44a18a710caa245c233882706b21f047ef885b1186164439387210c8e13b48cf89ff1d9a30b44b4804f071a0e64101881d1162371402b8a4f1002228444c8875127e1e6423b86bf119a22ea036cb1f007614dc0ff8063125e00a401c8adb124e27e43028741074a19243f882a50636013c461896909da113a031c039007600a40318b1f00b614dc014803b00722b6c09588c30c8e360c218801d0b262b947668c1b12d2254c0278391040620cc115814d0f82015c040889900da3abc04c8475058234fc24587210579018e50f894280af03ec6624051891a2262027d0df022e137405f80c5064222c201cc03b005214dc02d8b1f04be01bc027865700a210c401c81a3036604bc01ec0f7113100e601d85370196249c4af81ff163e1814014805b04be01bc027809d118613b449780510862007c01c80910f8216441728743020a015c1c983871162080c07880d501f243640ed889900da310427f856b1ff200f443a4057807614dc065892715062c7c028843100de24bc12f802900b600e404887c105ca209c41b8605009e0274461865703fe015c46488e711b63dbc42d893f10ea2064390872510021b1c7f588bd1ff222c4072886b040608344508bff06c9015e58f85370076014421881ff00de24bc014805b04be013c04e88c30e8600e404887c105ca03b44f1801f0b2205ac25d840108b2015c7d98063127e24247b787270e4a023c05c820308ca2262031cb23181222c404284dc80af2c7c29b825f007601bc497802900b600e404887c105ca014421881ff009e0274461874301da278c25d8459003e0f6c23a865700ae24fc34b890901622e9c37d87270e42020444c86c7063a117c2368adc80af0b947a18b23181217ec45884dd00c6015a065cadb0075021606a81e7026d015e06a869922e1014658f803b0a6e00a402d803901221f0441381ff0bae01bc497825f009e027446187430cae015c2e1802b030e2dac6c981f102fe02d4529813d2502315c072862700d2021415582af056224fc06a82ef1f46239c3b58457064e321c1fc8a7d1306226426e8875114206a435f845f031100e658f8537007600a402d825f00de013c04e88c303fe24bc4a183a100a21f0447680390862166456d801f1679027632b85bb09ee142401985268073014401d8029163e016c29b825f00de) (ReplayFast.packedGroup 6 0x141c2df46a380662d7234fc59f1f510d3e2eb834e82573874095853684030eec100469d8eb643c221ec6cb08791a6636587b5104210f234bc79704e90fae40383ea8bf31dbc2fc469180a636d2347c02d0b66141c27c875d0a510ac6226816906a22c6415844538fe207f21a7c03101ae04a4747928484130c2c1a783c7001a37f206ec6050bb203740088019124a24f4218802300a605cc675924b0802114c16088b10bf61f44104904a8d1b18142ec81c9038e097c02d84308d1718cc39d88f10b4e24a45cc8a6d09d61db41bc90ab1f560b4c8d487a6887f18cc5038cef087d043608681150c7617521c9c7430726083482b468791ae31f2340ce250dc519ce0d6801d022919c633985d70ce119e6171866f89d6167c3a1801f134519b6319859f09d61d0c00f82e3183e152c1f4466b822a043c1ca80ac8ccf281c67791830a2d0de62758378816316d405844b7883e12da332c4eb19d1147e48987dd0a3e1f92315c5b90f5e01e472346258ff245e230dc3cd026107de0fb87d10392379a305c0ef0cfa3a2224cc7f3093118062ff8601002d094610b82508c07471431a8a47151a347a2fcc20f145917de337911a8be71a140638417138117b60248c1b13e117ae17488ed1b1a17722f3c685008a42b22f2c4ef238a2a341454405809210122eec7f11be50bf63d982fc8ba3082c87d4583861e1d8c7548b850b0616422e7c453060608543c48dd68b9b1914696448d874612322e3c8270eb61cd22e1cc5b045215b417b85c28b8b1b1432b8dda85df1adc17745c384aa27b410a8dea8b83142c68887550b7f16c466e45a98ca616a22dec5af0eb233722ddc64d1fad16a63aa8cdc84e720b4139450584523af21f3c7ab0a090dd61ba83e709bd165e050822f0c3d134e1838ed687cf059c1f3431b8b6a24643d586c5196602443a98ab309a61f920cfc3bf1002067a176c915214a0bb418d83c9061a067c44488b88b2b23643764593879604821d8c3b101f234447c1862f0af6274a19ac3b10669164600780030a51163e02980db00f90ae63b28cb10bae0ae40ca448f8c86492218dc8ff04c6028411742638da2123c13142998a6e142c3d585b90aea1d4c413802d061e493459b8275120e1e5407e8aa9042a161c6fe88550c5d077e65985d703be0a6418d45898a161eac5584579805607bc0dc40f78da603da0c6c02b0a6e142c3d585b90ea62ac417e818d045e03e42bc418d8ea6209c0c683cd061e2cdc48384fb1c7a1e5217ec5b904860bf402a84038fc2100c3f245798cba1d4c1dc8f6b09f515d603c86d30b150a6614c86fc8ae7142c36285b71a9515c63278b0088f311e40738d6302290fae22683ea8adf08ac57d456d8eae38a22b5c653149915a639c88d31095150628587b50a81064601580cf03c6315a055ca4b0cf602ac0c891dc8acb00ac0f18e9e8ac7326c572456191b21e6c53d455f9f820dfc65245598f5616e42c541198122209c65985370b6a142c381862f023203f22abc5b906221f92164c2c919b1154e4028a30883b1ce46aa43f58c7625a454981150c321072122c3f5048a185c635415392d22a4c0a9453d8f8a071c55d4533957606f44e2452f8fea1ff457c45258b522e2a291c82111f6454c026451f860e1e545f884d301e5143618388b88a0b1d5c59f45018eaa16c43f244fb904e175c82144f78eaa16f47dc44f586fe0e5c43f44578ffe242c22b442188423e7a215c76b085510e60f6843889e718e47d588151621125624a8a9489e31dac3fc8a2888e713ac23943798b3a0de21f9c4eb07e50c4e0108312807318dc01c40938b3e024a271c20d165d0fe627583f8824f16a409341818b360602175c64105d5037e06f85f689b716d459c44c58fda2a9225ec50514c10cfe32e833e896b16945e144b3872a2d82240c4e909010166184805880bb1ce402e42f591ca0bd20bbc5a102ed12c63a9894a894700b42bc44678cc6119a1d4c50907510d3e01b834e8867198421942438b72090a141c5cd050505fe018817e89430154259404d8ea60132079c66101e5127e0168bb68443191c767822089330e5c476860a892b18ec8e14493860a0a42246c8d71679120633b863f144911fe2c4873488fb1d6c897434792260d1a239c59d0eda1cec737822088cf1a540f38eb286732434349833888c3237482340d38cc6034c34a81e71d66180c489890d1011117e0f58700868f0d1c7c487e488bb03ac78240858f56021222dc8291c71115e1e586692375115641087b5089f1b5c13941278d62049a1efc66303e60f7a220c661122e0f2c0f991bb087717f475944398d2a3aca219c69312123aca216c0d303c604c2215c8e71405107631c8f1688331e6c66a43f3839223bc39f83a307e50de63b68378880b1dec16b841b1d39100e483879487ff0c243c487e087f316747d44153874623b40a943f785c20b542f543f58e8618ec76143f38b362f1c7d543e98e860d0a1f0c91723750f7e48886931d650f76181879487b71cfc3a089a487af11a457e405d8fe2017202bc83300ad0f4e46b846d097108863238220875b200444043a9905a3f421c0c6210e6902ae32080aa81471b1405143798e76335c7d541f791da07dc2d08d8c86cb238c619435d9ce214fc82b435b838e259a1acc31106b103661e080d886b317348cc434f8616))) (q (q (ReplayFast.packedGroup 6 0x4449784c90b4a0ba40e287d1083e29f453b88c319de33b405d8849054218445a044c99732103c00885d9125e23b4218868f118624cc16982df08ea17ec03d8b9b1552068c2db84c905411e362d386391d9a306c5258a9314ee0aac657889903463d12155c6b105551d2e016874a8f1716e4926478780221eac29a830f00f216e455484028f0b0854636434189f20d023c1c5b90ac91dfe2db8f5e8ef316d459547718486003463641eb8b6e07aa3b0c6cd2011197e28384f90cbe4302395ccb10b7d192e01a8b5c83d7014c34a81eb0c950d1e00887ab0a6a1d4c1a346f186123fea202c20b080903d601580d70b6e32e40f886630d261d2407a86fc8c973a5437e415f8c96166c4778521183a057a35dc7f317190d3e33186cd0de20d3a34cc37d1f4919ee3ad88291a9e446c10387e91d0d198603c88988c9f193c475801b05ce071c14d451f8886001c00183530bfa41ea05dc5070eba16bc05d4335866a2262058c1f501610f8633083e0858f14d42da851e84cf011c1334097808e0b1c54d8951012d172e02382c71d19153e2e583110eaa0154848859083d31dec2a740bd805e0c442e5805303d202f20e8c3bb03a110663e584190fa119463fe85f882232594088464d808a105c0638a0d220514963fe83950a49054633d8150848b1d0c31d8244844718ec111462591e2199c53e87d08b571eac2d8830d1f9116162d883e687071ff41c18525818a2de2267c30d122a22e427284d308961e52264c76d11de1cfc492893d125229b4319859b09d61a2c333802314fa2a541d1841f0f8e1a1c39544ab922e1a6222fc2e906f1116e00e80e908472f4c547441f8746339a20cc8d90f4d104e2e980e9238e06c45d78399021e19fc056411380421d0c167879b0d75033631c85d3074a00840748ccb09c6303c0898115034a0332208c2e50b4224d456a44038ea6100a1adc5b10eaa0a8a14dc5a50fa22b5c53e8a4b1ade25fa112c4eb0d3d00e6039898d073e0b8c00d85a30c6e261401c835b1c4230dc4f2927f022a463c25d8a4b01d6089462f829b1ad5103617183a10e821494325871b01490ff6579871b22610d06283834087ef140c49389f887c71a140228f7086ef030c51543738b3e2b92149c69b08bd0a3606d821707860a4a144c289001a0a32194c045037e3a3218ec63f233d0c5e3f884aa85930b2c1d086411a7a31d4255427d84be107c26e41398272226213dc0450d121992133c20b22c5093613d875d11860044115827b0e46371439087bf0a6a1e3c24f82170ca209dc1268dfd0006429c13490b904fa0fdc133427d83fe1ce40088535136227344e386090eda13ac2ce88df0591093600885350582093213dc0110456127c10b853518de094c00c80350582230c328824d84ce26c42ce824c84cf16ac179824d83fe1ce4008876d09d6336466a88c911be23ac469879710f6224c417843c81ff03fc458413b905e34ca07fc37d072a0e741c18771049a250c2eb81ff002214d43ad824704be34fc3b080ff07c60d8c1bb835f069a0dac41486e90b4a0b543cd90f11192242c53d8325136629f431b81c719de018a07fc1ff00221d6c3b08d3f0bae14d439d827701fe1e84209843708f6218c3b6859d09d618ec16a841881ff09dc3ad87611a7e175c08288290456116c5b886e921e233dc07f82c1099e1324464890b04ce0dcc436832907fa04ec13d91f908220c5c2c2864d063909ee0ff837905e509de00e8430848f1d6c2838cb1006a091a126c77103fe004429a840d0eb609dc312899304f6093411d8829045645547c988c91226241c181898f04fa108c4c0462583fe00443ad8535029a1dfc3e1846f105208ac37490f119ee232448587b10b5a2204211c67d0b46071c3bd84230c4910363de89470dd621fa13bc5d704ee0534206477192861d6c12f820306162dc230dc0310c351b1e09486c702611dbe47586350c0e2d0433a8e128ed7072c474833a8ecb1a840f1805324951d8641088ff22a91d3641088fd22a91d2e1808e5a8def198448b86f68e930eac080472f861a2dc2198c5b50a6a1b2c48083310e5d1d1e0ed88988d7316e43d585350d711cce2dc831125a11cbe48080b907bb1f741ee87e48e570b4c3d340b186222e142c380b08e4b16cc5cf471d8056035c2eb85b7020232e49688dce8e2b00ac0f18d688dff075c44c46f7a37617f42db90fe8deb13e428385b315010f3e3ff83ce82f720bc54b414d87920534398817a8ddf1d6c88d873108f91bae186875716e11b3e36788988dd320a41d99154854b2084152429d87920c2c857829c89b31d2416d8cd883b3076444c433f879200c47b7833f1dda13640bf46e799762f3c29b45c5801a055a263c7ab0a1616e42ba42638f6a098a17ac2f5154203ba17cc9fb097a14da085c7b905f201ec085448b8452171a07dc0fb11310dee28588330b8908b6116848b10660dec04f8328811f0ebc1158833006203e40478e39042e05fc2638dfc8a1342cc10b8e3889ef176428485c109ee14da36ec50900662e2431780130e4618a2097ccf9025d1b563d486d5120609ca36ccd110b7d1b262838cb119b91b1e1dc81028d7f00bc28384f91a32149a35dc76d09d6167431d8cd48d731d5c59b84a11bd6493235ac02f16b91ace28586c50f562afa097c1f3025d1ab62d78b9e8b7f) (ReplayFast.packedGroup 6 0x3dac10b85170c2a3adc420893f0fd223dc06c836f118900262078b9900221cfc03087c1124a24f401c84eb00761db42ce806f1526126445889e311661764331863901ae20443438eb710820df449f87e901ea154c2188009002a0ba49428a1b06a6068c44c840107a501be7668d511f561f4417282e9004501862078011007222cc2ec8663173213ac2da80611202243443a893f1022029c0378a930d2a079c76686fd0b0e0d3c2b2892f0862007c34f4061802216d43df840f007222cc2ec8663007624a454f8a6d08ce13740308875102201bc49f869306721c1437d84310346076c355889908da029c5458089185a101c43388b6814f00ec20786390e7e00e4459868718f20e841cb8203125e22c43ab82b6811311b45458ced185a278445d83d305a21e92037c40f1732137401d84a90c721cfc3bb87eb04fa1a246908eb680c300445cc85d9007222cc23384dd0cc600ec25484eb0d961bec19980b90cea07c449f84310eee1fac13e859f008a285201dc011007222cc2ec88c911ae23b447788e310ea1f04150893f0d96198c2da86930df500e65cc840f002200ec3e087ab00c2097c1d1803911861cfc037858d0b3e166c21882a1016e029c04488c911ae238c3c58875127e24bc36586f1052617ec20284dc814f02dc5cc840f002200e4461806f0b360a842cf84310a7e163439f84eb00c2097c1d1803b0f8217642ed81a3037606bc35c84dd113224bc34a876109c6029c0568494816f2e6420780110072230c037859b0542167c218858d0e7e018412f83a300761f043d5863d00421444497924d053e240444c887501d22c2a044c73f0c7a0fd47668f4b0c2a185c6c34039881e2e64008806104be00ec3e085d90d6a192c32f8431125e0a840e288ef007101be2078b990022018412f83a300761f043d5863d09d61cfc037892f0eae022400c82770ee216e4926830f094611d446480a7152a33b467789e1016e21d423580cd05421ae4141890d0346137425b893e819b072433340b79192103c00889010c560a841558898814f103c030825f074600ec3e0863d0d0e0d9443a88f5127d0226008840f173200ec3e085d900de24bc3ab873f09d6018412f83a30f5618f41f9852105423b3460d85b51526254c343836510ea24fc4808c6316fe0cc43c587890582068c218807b814e17ea037c73f081e2e64008806104be0e8c01d87c10f5618f42ec802100e20fcc76682a112d22a4c2da868710ea240436583330346043407480eb113205ec10140618022103c5cc803b0f821eac31e892b12ba01844978741074a01ec03787190e261c6c3f5893f121e0224461802100e2033482b8a0711320b044cb8733048210c410e82cd1d7a11d2044c07b00221eac5cc85d90d6a2d7432f850106b610c400c82a105820c1c23a81c722c617ec2a585ca80df00445cc803b0f8201ec2ec8061125e0e943a087ab00de232404488c30d6a2d7432f85010862006415082c1060e071c13385fa811301bc4648011081e2e6401d87c100f6018449783a50e821eac31e84eb004201c418984f31d9a203c30c8811040625a408a88750276113c365889903620a8203dcb990022176403d88c30b3e0222037cb99081e00442ec8061125e0e943a0803b0f8218f44258a93152a33b462f8ecd19de01bc03d88c300420894044c59b086202c4150407b973200442ec86b50cbe10c42d182a080df103c5cc8929129200442ec807111861ad45ae84310032197c15081c7130a295493f82cd00dd01c62758cca80c300442078b9900761f043d5863d0bb2192c3ab8a5f00f60c34461872f054213ac39f82030b3620541c884f3108e006413b8a950d2216e49268cef066e137201dc40f0c7a2e6400885d90e72054c12f8061125e01ec044807108621a3c24f830b005a02dc46188b10d22212c275859d09ba2a5454685f919de17ec01d81b903ea0a82044c5d900c224bc0a9825f0bb60df41c880ff04060944126407180e22e642d2840f0022054c12f8061125e01ec39c876d0c7a24a4536884b15262a546a8896b13061f443e382c105aa0b843cb84750f4e17ec28282291986226445080e9035a1af423b81150112062203dc5d90fd21fac3f9893f040222c2038cb990b4a103c00885d900c224bc0a9825f0e72232447588d3054221d405d87b50d9604ec461820309d600741c884f30fd21fcc45880e1077604d2030c40f173200440a9825f0e721db431e85d9074a018421885a50036193c17382a100e221d43da86cb120a04ec101881500f6237c49f8137118613ac337871b09e501ee39c83fc80e3204446980711e2d01861d2840f1732054c12f87390eda18f44948a6d016e01ec0d1809d054216840de84dd0d1a24fc33e87eb0ae22a4c54a8d5119de03bc3e386e3059e018204ecb99081e00442ec85b700ea1afc04e84751186044c43a40b78022176447588d3054204f443a407b874a103c008815304be07dc16082cf05b611d42fd810b00f6015410180b712c20f620fbc40f173200440a9825f0e721db431e85d91266230c2d986bf0542168404a87d1127e29f402d8cef007613720a9c73917321db4207863d0022176447683a309920b9420f88c302a610c42d986bf054216840fb415385ca0e8c476863d0b4a071400d8bcb02a513261d188ed0e722e643b6840f0c7a)) (q (ReplayFast.packedGroup 6 0x3446184eb0012250c01187690eda1ddc2a6877b0f8224fc2fd87ab0ea6241c5be87dd117224bc2dc82c1060e008421882b507d1008e5cc840f00220034461859b0c7613ac0048943125225142ec8023086200e40d181c9037a097c26e808500b6014c3e0893f04c2239433e892f00421364025866480732e642078011004610c400688c30b3618ec00489430072097c021868b0f821eac040892f00e20e7c76689691496088c08691c708c22324075889910ea080c36b8821009d0206008840f17320034461868b0f821eac2cd86df0012250c3c5830f0f0e232447d84a311321b6c30688750ab201a43af4043881e2e640088023086200e412f800d1186166c31d8009128614d400c8021125e010c3e087ab0b720c3c3c3840311322aa407480690f1623ec3af88748087103c5cc800912861d6c00688c30b3613ac39d862500770b4c16f84750f0a17ea01ccb99081e004400688c30b3618ec27580091286176404287c10e7600e400c8021125e1d6c24f83c9053a22c40ab88c91216081c33384f1127d00e62078b99002200344618009128602143e0873b0b3618ec27585d90bb63eac76689691496020443a87b5104223fc22788990826471c497849f01fd008e5cc840f001a230c2cd863b0012250c2ec85db003a071c011892f00e23b3460d89691496254c20988990072097c01d810d021e0df41cc80bf116202b44018147008617ea01dcb99081e0034461859b0012250c2ec80e501d6183410188c9076620a486586e8807318ec2cd80711d9a25a40e3801d073e19b43098ec08047071c2078b99001a230c00e859b0c7613ac00489430bb2176c01187c1029a097c01c8ecd0e1e185c01d8a491c4219ac33f80451ded00ee2078b9900220034461801d0c76166c01c8ecd0e1e183c27f8c5f0012250c2ec81c700461f040a6825f0f56118458388750a96208404d856d05a211d201cc40f173200244a185d9001a230c31d801d038e008c3e0814d04be1d6c2cd89691496118443a852306fa0edc13f8ec080472e64207800d1186166c275873b004630747d54023881e2e6400489430eb60034461859b0bb20184040825f054a21d2006c40f00222e6400489430bb2141c27c86f5048e32c43ac83411ac210c4497872b0a560a8400c87c11166071c3b6873d05ce18dc04a829b127e232446c87ff0aee21d2004cb99081e00442ec80391166035c00488c30a0e13e435186ad0e4a2e7c29580331a221f0415084310b1a1cdc3ae876d11d618d449782e70fa229f453b8cef19da063c3b78c771162068c10183ab0261002600885d9081e00e445980d7173213ac004825f004610c42cf800d05420f7c0f982370cc624fc4978777003e138c45883bd194e147c13d84dc801b2e642078011004610c42cf800904be18e439f84eb007222cc01d88c911d623543e088750f5602c4044800d09ba07040228fd70c1e1ac428b88991402113c54d8f710e4617ec3b4850c801b02c45cc803b11c224fc01184310b3e002412f873f09d6176401c88b301ae07942a886a1030e010400680030bf6037c3bd88b1141e1fcc1078a2681632e6401d88e1127e23ac3e080230862167c004825f0e7e13ac2ec80391166035c33a85490a961b8433f84dd03ca15440c3800d000617ec06f88b10fe6083c38f895914e6062c497403b9732103c01184310b3e002412f86390e7e13ac2ec80391166035c01d893f016219d42a4867f09ba07942a88187001a000c2fd80df11621fcc1078a292136281c549919d0a2d02c62078b99004610c42cf803b127e002412f86390e7e13ac01c88b3087e2a5404481270c0e1b8c44c81a30382184435784dd1e2e21d4225837d11f2447a044cb990b3e13ac5258a471d9a2a6c62585fb08e224ba01dc6390e7e13ac33e843f152a3adc30886150d01008e5cc803b0542166c011403b881e2e64008800904be00e445985d907be1c740588101127e0b043e0837d11be24ca011cb990022176401c88b30012097c0158209125e15e42fd820b0ef607bc39f84eb004623ac47087c1127e16e40e68311173a016c0b784751162137402082c30fe61082011cb99081e00442ec80391166002412f802b041224bc2bc85fb04161dec39f84eb004624fc02d84dd0cfe0124671843f035629f444c83270e661f02011c73f09d619f43f586028013103c31c873f173213ac00880391166249449e803b00120a842cd802315262a54677843f0cce3efc15585490396137444c806f086201e43c187c080472e6420780090542166c01d86390e7e13ac01c88b30bb231e410180890862008c1d0818f06ca2124458893f0c2a1d9428b832109b9008e2078011007222cc5cc8089086200ac00482a10b3600ec31c873f09d6176406b8925127a24bc011822b076a14840af8e2309ba1f0438a82c10f1902265cc80090542166c2758039116602dc4978031011102de00f840c8113103c5cc803911661cfc31c8009054201843e0808909d61d5c11583b504b2095c18182170bf622c4053c77b008e1aea044c2c105c624bc3ab803104562d3a030c1cb0b3613ac3b682e90c49002601d840f0c721cfc5cc84eb002200e44598925127a176433180610f821db42ce806f15261264458800918f221d410187b50d961d24417843105d2339c3e88379074229f400c892f140e) (ReplayFast.packedGroup 6 0x2260ba8140810305d40fc407f82ea07ea03dc49b113101e60f0889880ef05d4253406f82ea01fa031c49711310186369889880b7067444c404f893a2262026c4871131010e0ba8ca88077073c44c403983422262011c17501f900360ea889880132e6420780110bb200244a1800d118613ac01180d70cd200e412f803b06fa0f141e688b1125e1d0c1068679086200ac02182a103e210cc363804f127e1dfc3e082c10b3a10aa021c0231732103c008803904be0034461803b06fa00244a183cd125e0f14458820d0cf210c401587430772080c29a859b0c66010c02687c10ea60bf423a821f009e0b2c11e81d703c6265c44c84dd19de409a027c40f00222e640118009128600ec1dc82030bb20f3449787530072097c00688c306fa0f14458820d0cf210c4015853505fa11d410f85b90e8619a406b86c700f22e1405a856505820c2402084dd0bf6105c3bd80ca809b18cc2cd874309d61db417286248087103c5cc8011001a230c319859b004600e412f803b06fa17640048943079a24bc1e288b1041a19e4218802b0e8619a406b810509d6068c0e186c709ba01e438a8565058216e405287c10eda23c421587d1127e29f435080dd0a9610fa01dc03904be00244a185d9004619a406b8043054200ec0d181cb00ed010e5cc80110072097c00489430bb2008c334800d118613ac08083cf086224fc2cf87770086200c2ff804d0f821eac3a9877901a6016c16084dd125e1a2400f8328809b103c5cc800912861764021880311621fa40118669079e24fc3bb800d11860404218859f0072097c39d88e705d239ac1bc86890032457426e40439732103c2ec80091286008c33483cf127e1ddc00688c3020210c42cf803904be035c275914d23761f04464873b05d20de400c801f025a286c497867b020500ee2078b990072097c00489430bb2008c33480d7020a003446184eb124a24f42cd8633007610c4015812d085a04c426e81d70cfe226408186b110521b945258043127e1ddc474827d22f21fa4386885d00de02ca021c40f173200e412f8009128617640118669020a003446184eb124a24f43ff91bb10ba232448387370f821db4037403b881e2e6400688c30c6600e412f8009128617640118669007624fc3ff91bb120e1f0439d80608077103c5cc800d118618cc2cd803904be00244a185d9004619a4275876b154e292c02080471d9a17ec625892f0062085430086ee8073103c0088b990012250c2ec80230cd200344618441196e115c1e582a1086224fc319867d011200e4031833b0f82233c02688748073103c5cc8011001a230c00489430046176422082a10c66166c22b893f196e10c41e5866901ae13ac0d181c10c3604c426e892f0a3e1d0c62588b1140208346724023802200244a185d900460a8465980390346010c12f89171d6617f41f08011081e00244a185d900460a8401c81a3086624fc021825f122e32cc21c84dd044e22c421287f91166030401d892f041a003446180210c760df41d9845d0405010e01c81a3002200244a18023054232cc45985d9035e07140dd88990862137436685b71c8100ee01c80110012250c01182a1196622cc2ec803b0792097c0e281bb0862137401681ea807700e40d180110012250c01182a11966176401d825f122e10ec1f0403b80720044004894300460a8465988b30bb207140dd80810862137400c81ea807300445cc80091286008c1508cb31166003446184eb0bb200e400c8277004207ac49784dd0eb612c43e0876d0b3a010c37b80f30e96097c49f85fb00761a240248a108087004420785d911660034461803904ee00244a18023054232cc00c81eb09ba0084497863b06fa0f241e183b704be22c4101803b018203ac2ae40399732103c00880230542003446188b30c7613ac0048943007224bc3ad80430862167c027825f01020df41e183b71162080c0758ec112d2317c76685210e1a1c4439d84b30f8213743d5877900b6173c160807a81032e642078011008610c400489430eb6003446185d90e9a03cc43a893f11a2016c22f87c080b714d43d589130b6a0f72027c40f1732004400688c300460a842ec8039125e010c218859f0012250c3ad8cb3116618ec2ed869d044e245c21c83c90e6222c407f84dd1f26030402282b280872e642078011001a230c27580091286176425887c10e7616747d58c1b14ee00ec12f83c90ded00ee5cc8011001a230c004894309621f042ce873b0eda00b42db875b008600ec3e840399732103c0088023054222cc00688c309d600244a185d9007210c402787c10f561d4c3bc82c705820c2412f85fb073e082c122404f9732103c0088023054216dc459800d118616741fc8c1b140e29dc4cb804f04be0e7c172804317ad013e01182a1116607d404e4043802200244a18cb30bb2239c46d893f01da21d201cc40f1732004400688c30e8600244a18023054232cc459863b09d617642cf8c4b183629dc01c80430f820b9c1a187d1008a232426e869508723acc12f81d5073e116c44c4043881e2e64008800d118622cc31d84eb0b3e312c60d89531d9a25a401182a10012250c2ec85db0f561d4c3bc82c70582097c1cf816b072602b481d40399732103c008800d118613ac00489430eda15343e083e90f561d4c16087788047103c00888b31732)))) (q (q (q (ReplayFast.packedGroup 6 0x80c05581f3071e0e14497813702fe22c20a7c235102608e209cc36310260daa078c5af175102ae1be81370a6e142c0a587810bae04e4078814f032603440a984f70066196c0af847103a21d740a88cdd0542139c2c6816f0f8a271441a85c90eea02aa0b7c4dd02d619dc055860908de2734024873911d60b120b5c76d0ef616b2055c0450cee3bdc05587c082bf084c4d08ac5133e081402286770b4613bc055876d1ded054e09b85d709fa24bc0a8c0d5026e064c2388031042e02620a7c0f111620e1409b8203011e24ba078c37d071e0e6c0ff88b1013f0a84068813703261d0429b850b0f0214c430284dd0002080c21889fd10660ec407c809f0a06230c23a801f059a03c2068c0d500e204dc2eb844303ca03440018007153241ec03283530d4a225426f83ed01120cd4195413982961fc40ff4135806a0c343b18eec8243315c85a80132165043e2d283fa81eb1db43bb888081b31ff41384085804618ba038c14b026e1e042988605095207fc494800109de25144eb89fd0a0603d44978085054219dc03888c9122a242c47f87c1127e21d43b685a10e7a1fdc06c843105f2230c31f851714023b3450389f31456292c2e8927f01c2012a06cc73d0b421db41738e871bbe182c17a820d04160114057c865085102160a581370f0203d449781ff0a62181400089fd0a06004428584ef063632cc36285bd04ca1f0446184310eda169439e801f05ce043c5008c1b07c629dc26e87d115e212ac49f88cd10e901c63c08011015e01c42d185a1010a10c2057c137104e052c31f86431186164c4594071826e1e040a5867701ea24bc0ff84ef015e03641e583bf116622c40e387fd018a10c451582f9140201c446140d9815e04dc3c0814b0cee03d449781ff0a62181400089fd0a06209c494894509de004409088c30e86145c60d81350272036445988750042071c0de8431029e021604287c0829f1db450788d909b2012a09ac1b1036a06ac459843103221372057c1370f02052c33b80f5125e07fc2988605000227f4281892914da13bc09a80bf029e230c3a185171d9a306c525895314ee1bb437286ab02a222cc5a383cb0cba1f0409c80af0eda10c400f82e7224e10620a8c14b0f02053c46185ef01ea24bc0ff8021018a030c45884dd077e05443a987c111ca11cc49f820704d905461df8137104e004442c8801127e239446787c110ea16243d582ec829f04dc413814b0eb204847e183bf06ae22ca09ac1370f02052c33b80f5125e07fc41380110a1613bc09a88c30eb232c452681211f86215c218837d11661fa400d8b78826b04dc3c0814b0cee03d449781ff0a62181400089fd0a06209c27780110e86145c5008ecd1456292c3f487fd0fee1bb4458893f219a067c45987c1004223641108875071a098c10140f583fe04dc3c085310c0a052c00089fd0a06209c008850b09de175c50f875b07920a8419f86771166190c07a84dd018606f409a88c30b36053c42c87e914463b3428b85190e7600743e080ff0861053e09b8781029607fc50f82a109de00442858827079219dc2eb875b067e22cc32180f509ba030c0de81351186166c464890b081224fa09ac75b1962065412d8cdd11921fa42c68eee81eb04dc2eb875b067e0f2450f88270022142c07a814f118503d609b8781029614c40ff85d70eb60cfc4598a1f0542004409a8431038e190c33b8605000227f4281859b003a054438780d903a63b3443a80f5149616543e04135805a04d20a8c13702961e0429881ff143e0a842eb875b067e22cc0d8859b0c860f2469f84750cee181400089fd0a06209c2778011003a01ac38780971612306c2fd8a4b12a633dc2dd8eaf0e5a1aac35b87c105da21d20a7c19501ee00d453782b90dce242c007801300461a9403e41158f3604520a6c7ab026e20b43688b5082972b6c09b4141920a1b3c0c2413d827a26a40d38566827b06d40d58538826f0bcc298800903fd04d61858690826314d432b86c50b6a0abc127412d85be3cfa093c73b0e11046e2d28599173104663ad8cb3184901de4358076822b3a5c8c740378dfe00dc04d41138b7233e40f886cb2291043e2cf84e90a35042e48e83eb0f29040e17f818282031134147834b02e20fc413540ff831a0a6207ec0cf1bf103de3ae8035106608ac1d78257002a142207ac3c9099d03be390857d19b903a615087bf04be0024490882711920044285860510ea03bc3ac84bd0cb21b242c6857d0e6a0bcc2ea84310cee03a417480f514fa33bc24782ef018222ca07ac2f30eda1f442b0873d08ea08a449740ef8f7e1b7c12f88c91156248446180090c0a03bc2ea40f38f72122a077cb990c7e13b42d3873b0022002428586050eda19dc0758a011d9a306c4f98a4b14ee010424786ed02a21f1c3e881a3039606dc3cb879b05820b9407785c7045209744e640ef801225bc4cf8179042503b600880090a161d6c2e38275045211ea075c3f70a2d03a600880090a1606d415a8d11018103860a7814b1ee1036647f80d881bf0f1c60c40dd8ec2226206cc4551131035e263889881a7163c44c40cd82ea0462065c5751131030607b88988173077c44c40b78daa2262059c2731131015e02b88988163136c44c40ad8236226203ec07d113102962c08898813b0a1444c409b8a2a226204aca5b1131) (ReplayFast.packedGroup 6 0x52c3f88057001619240478847101e041409b85370a1601c433880850296002c32487f100ae023c42580b7852a0a8204fc14b0fe2015c0058649011e211c407884b119204dc29b87ab020a142c038878114be1bac186878b07ce14042bd86710c5e039401180b70272025c00e83731d9a25a428982a0810b1b4405b823f0109023e09b85370a161d0439f808f14be16d42d489a4811f1cfc3a0873702961fc4047809f125e04dc29b87ab0016041428580710e5e0c341f385010af619c41b18b6f06d620b404280b6813f14dc4d085850649023e39f87410e6e04dc29b87ab0296002c32480570a16175c4648903121e3c5c352880f0e6a023c40980c50b62027c153822b1341031609c822b1349027e09b87810296002c324805711923c5c40987370a6e1eac285880f0e6a1c2c3a084ef013e08ac3a0892e813f04dc29b850b0b22243c481814b029e224401a81350b56040c294875109ae133400980c502e613142128544811f240c43a400b801622ca032c1371192234c1918971149e008a005c057026e14dc285807102961e0400586c5025e08cc67c81f300ca04ac01985af01e205744fa80670dfa39d466e8527099a135446489110cea1cdc273800f24321e3c148808f0a5e1fc44dc408f9086053c04b809f011e1f4c409883c811f03d4047409f8f86204c41c4097886e204c41d408f8b4a0b9c6ef8e87008e0226106877280cb052c03286451185019609b814b03e614dc119812f0d8a015c285807101121d9c03281ff0fe21d045b9884b101e23244fa857d0e6a08bc05087c10ad221d2044c1370f02052c0f98cf90a6e08cc02b819701be02fc0ff810f020e230c3f885310c0a1cfc42588c905b219d45158a0101d5019602b81370a6e01c40a58ac5134a08143b387f10e7e15a44258847047223244078596801704dc07b86310c46187432d81ff001624bc09b85370056052c3f880570a16023c03288c912063c5c5a9873f027101960a587f10f02041c29b8031061a1d5c5f281511dda22e410381e511621da4150867700ca1cfc4614065945217c406384dc8057015c0a581090541002e0a581ff0fe204dc32d86210c3a18c402b853700e208c43a0884b1192002c3b3802b0f6a04ec2cb402b8056017446a883880571ec446982ba80170a8409b85370f5618c40a581ff0fe2015c3a0884b119208c43c0865b020e175c27e86210c3a19dc46a800b023e04941de88750142053414084c3091212fc135802b0436005c02088c30b3622c42fd820d03d100ae3c48288801718c40a581ff0fe2015c3a0884b11aa232409b865b0c421874032808910ea04dc29b800b0f5608c409d80b301420a04117806f012e187c2a0813d0fb24482005c137005616e4188800a812f04dc29b8231045e187c3c0814b0cee041c03785410b1a1f642728449086211d42fd806b012d022603881370bae202c318814b03fe1fc402b874110962354464823103b207bc0f286a710ea04dc29b87ab0c42187409d80a1029a0a04117806f0982187c2a087d5115101960a581370f0214dc0c980d1013e054c03281d9118621d421884dd0b36028400f8045011101961aa80d5026e01c42eb815d000e0194195842f09be122443a415381a204dc0c9813d016e21d20a8c137061a2eea07bc2a101ee07fc09b85d709ee015c0a5810980ba1f0207bc8c30296015c15081370f02041c07b81ff00ba1fc432085370a1614c4302873f0b36212c42388c911aa203c00088b10f8221d44fe8a89029a1b440508503103e1164244862f08ea145c45080e513fe0c7c6e38361043a087c57d892e820f13a427789b681ef07fc0a582a10c820ef40688153026e064c02b85370a161e043f8809f0e822dcc422884b101e2324060813d0862230c26e88750b46007c02286d1014202262b1806b08e9015e0a580570c921904322808905420df409b8537025e07cc0788363071e0e144d280ab82fe0dc2044c137094a0f94095815f12dd019e00380150a4d015e05588b30007054403381ff074a24bc00183910405000e044837d0dd6000c02b82a080071e043b4816b0206000c85340578dd61f0409b8781029619dc1be822b00ae06b407b80870dd6043c41980891b8a1fc427785d711d61ce40ad8177020e02fc08480c31496148425a8ef706ce102c02084431932429c684889b0d49054645983a5073a22c4218849f125d041e33b8a011d9a28ac7b88a4b020e49fa033c06703ea10c40ff8067034607b40a888b302961fc43c084ef0a6e02ec52f8231073a249426e88c30f822624342801d08e612d4108415f874a22ca033c06702a322cc1d2892e80cf0df429b80670b8a0982033c5370176297c3c0810f00ce07fa087c0db06be167423740db8b3e043a033c37d02a2019c4598089873a22c2033c0670861020e342837680cf052c3f8878109de14dc52f8067017e001406d808302d6179c26e4067826e08ac02b88331b8a022410b8781029613bc2eb8537017613f452f807102be05b4222891109be139424182c105fe1e4c0b58067114a005c33a801909ba01140d38e8c82db04dc2eb84fd00e2052c3c08807028e0d4c0338401002e00640b68a0106e6230a0b6c0f50fe213bc73483e30996274434188df110d057e09b85d7088605b41a9869b100d05461018391116502ae09b80ab025e)) (q (ReplayFast.packedGroup 6 0x23ac37186ab0c0a2a4c7668537001e015c01581771aa22a342eb89b706be0f943f887390eda066c06c81b10be2426c3e889f306ce0dc433080d3017e081c020826f08860274352840b0926226c8be405b826e18143c0814b000a2a4c7668537152a33bc007800300ae1684015805b136e0d7c3f887390eda065c2bc8193213602244d2405b8296190409b87810cee000c2d08005152a33bc47586e30d5605dc0d18537001e015c5498d510cb600cc65386dd007a1adc0d5805b0fe21ce43b685f121361f4405f82c101be4864109820d1395016e09b865b0dba18b429b850b01de1f1441e89c52432130c0c840578a16139c2a1853b0bbe13bc08389ab11d605dc37186ab009a1f142d9802f000e149c32d8aba809b068c04381b50a7a00f4021c65b0db9000e0a58781000613bc0ff40038f8207fc02b87550a6e16fc318804d001e001454a8cef02961e043f880030086016c29b85b107ce24ba021c1370eaa14dc2df86310b62142c2c885c1001e001454a814b0f02175c4b784a5006a04d42d583e70cee14a43be8103121e17c400980c709ae133435281730a8d000e0a587f100ae04dc3aa85370b7e18c42d8850b0b2217043d5804d001e001454a8cef151a1e042eb8003094a19dc2d185f1153602fc379830716861f84280877d0ed21e2446483e30d4a1bb42a3807d0346010a001c13700ae1d5429b87ab0a1616fc3108735043a18c42e0804d001e001454a8cef152626540a587810006006c8c782c10a02016e15088c90cee168c669404d8862015c09b85370a16052c3c0802f009a139c2778a9d1069013602b87c1005e04dc29b85b3000a2a34285807102961e042eb87ab0b821d542df80bd0622153c0268a9d0aae3f241ff863119d6004c40384d7028e016c562899f12de1fc4041405b8f5622c45a181fe80af052c3c0810700ae230a026c7570099015e007800515263b3409b814b0f0214c4302864503fe0004150873f13fa166c6de404d861a14dc3d585b9009a08547e4404d8a6e1eac188875707ce055c0168fc909ae06e2007c537001e16d43e081370f02052c29b800f0b5e041c2c6800515263b3430288c3005714c4322874501d5003e09b85370d8a00145468e6915263b340a587810c0a12a402687c1001e19240ff84ef0fe21ce43b680510106426c49488c309ba275c05d865303da1f5c4978e750e061bf449f820b041a21d44648675024602bc443400f83fe01343e0800515262a340a5878109de1fc439c876d2136081c0158057026e1e040a584ef0a6e142c05d865312de07cc01980f113ea057429384cd09aa24444d3800f0f1e194415f402b826e1e040a584ef000a2a4c3f8804d0f821ce43b6909b1aa214dc105820d00ae00ac03287d10b4a01b40f980f100b613544fa406d826e194c29b86f309220c140fa921880cb14dc16082e7059e016c2488075095d016e09b86530a6e07cc019921902ba272a015c1370a6e142c362865319ba1c8c31780ef009a1f04464806503e600aa02bc1370c0a1e040a5800515263b3402687c11186014639c84ef0a6219142ce80ea809b04dc29b8233116607fc09b85370a1616a452f83db026e1e040a586490a6e142c2d48107000a2a343f8808309ba052c3f88649026e1e0429b850b0b52041c48c8a5f04661b140028a8d152a07b43eb8fe70cea17c405f8051125e081c038804d01120c1c269844700be0a1c2708fc507a9014608391c5127d01362218071026e175c403820704160d442fd8443060e32f40aa84e080571b142d786530e05002e0618083034a0442002c1370a6e00ac362814b03fe1fc43c084ef000a002c324810500ae14c430280010f822a2439c85691a6e212c4238875127e232440f87b5149e02cc07380230752230c2ce80eb14023b34041896909ba19cc3eb85b7086100ae0ff80050055001e08281a30a6606c4036400583fe04dc29b87ab0296002c32480570a161fc4047884b108e2324407809f000a16c43aa85bf06b616a439a861d045e04ec05b4005813e052c3f88057001619240478847101e212c46481370a6e1eac08285d709fa021436286b30b6a0284002803f000e01e419187010c46013402888751026080a028c05100b604fc0b2816302ce0dd400b84e1074e0c1c10d404d826e14dc04285b50296002c32487f100ae023c42588c9000e0c8c31186c500f21c0435987ab108e203c050809f125e1e0427785d7009a0294354843509c2137c1608307118621d4010835d1026082c04483a70be9001e0058105013e001401f81370a6e1eac0a586490fe2015c047884b1192211c40780850d66028403485b50d8a175c27e892f0f0201bc17d82a3182a1c9c00380931b8a330c10d87950fae038c04c409385f604dc29b87ab0b6a0a8c39390b9182a1b142eb8269045a1e2431189de800f192409c8097004206b404989690ce6039c1014005826e14dc04286c50296002c32487f100ae023c42588c90f56175c03a81f5062241d41ac80c50f2a1aa402f81b9088e001c00284e1050e0fbc0b440c5826e14dc3d5808506b21da436290750cea07d40a5800b0c921fc402b808f10962324423880f0d6602842da809f125e1e0427786f1113a0bc443a881304060e9c044909b06ae288a044c20b0111028609b86c5087a050405088bd00de41d44478358810b) (ReplayFast.packedGroup 6 0x23bc01580490dda1d5c3d58219166d02f60a5863f0cee01c40378107017a1d5c3d5830f166e1f943b488c90dda292c77b80411bee137463280490ee502f60158942816f052c057853700de02cc31f87810cee176c27e8071001e00c4413875b01fe01f432e8a91223623243f486ed0302291c63380bf13ce2e9405b816b13e602f402088f31bee203205bc9c50fa6172441a89c30836119416984b880eb052c31f867700e201bc08385db0b7201d401580b7104e1d6c32e8a91223623243f4880d0dda06044798a47017a271406389b8817b000c298816b13e603a426580490b5900ae31f86770ba623bc3768a4b1d9a00ac3e040b78cee2be4268874f0f7a23c4632406f8062142c03740b38f02052c33b85370bb613f408389b7081601c43bd83670092106c77b8979149605842f186ed119223bc548836c815f00c429b850b0f0216342cd806d1185029e03f8430812f052c33b87c50bb60df41e689570fe207f439f873906be13dc237407f842a00c429b850b0296176c02a83011bfa33ac08e801709fa01be2d9806c80bf1dec3f8867709de23ac8ee87391496354484d8ef704de1f4202dc00304be021400782a10f02052c29b8085001e016c0ff85db00be01bc03f87570db213f407e808b89de230c45889430bf61cfc3fe82dd0ef6011c5c6407f8f02003c037814b0f8223c44a180778eda0ba42d1841d095901be00185310296176c413875b0cba2a441e684fb2236203447980e90f81017e001808500b6033c043800f006214dc285814b0bb6085c1e08dfd00ee250c03e865d15220a3423e806f1c1e1a9439686270b161f6c18c878f00be040203bc7810a6e00c41e082171bfa01dc196814b0cee168c042805b03fe13bc0a186410fe23bbc04580c880ef000c28588c911de237447888e9152220fc44187bd105a1b443da856f117a231417b807680b7000c043800f0f0201fc04b805b03fe0a843b6814b09de16940bf8677014e1372054c5a50a62174c27482a10c7e19dc47886ed14963b34075873b03fd025e0018087001e01fc0bf85370f02052c3ab86d90106025c15084dd03fe02963c0814b0cee167c29b87570db2041c05280a78c9a22c2052c0030f02052c33b863f0b3e14dc3ab86d9020e1c4c38b80a5149212b437688c91ef62a442f9874e814b288406388b0812f041c4db8367064a0dc41b18685008a168c3fe8417018e19341bf81610e2e453a02dc17f0062052c3d8883509961c1c2d1867709de01143fe8417018e19340b0871712ee25f44dd8481067a0fec1be875d0241003e29b87810296176c09584fd012e016c043800f01b6024c3e0812b118607fc0a5812b020e1db439d84dd013f0ba40a58685008a377c46488ed1522250a02dc00304be1e0429b814b0bb604ac27e809706f61b14018850b013e07c41af84370f8a003c23780a112ae01f4548805b00de1be410b858b0e5a11f2050c38b00a1003e29b8757001d027e1bd812b0296176c0bf813100b6027c1b6835f06e20d9c1b183fb072e02843428417018e1194476840b009225d202dc14b0bb6209c3ad8a9100b617da04fc14b0bb604c40bf812b020e027c57c89b9138a20d41cb852f0d0a031c3a288ed0b99027e0a585db026205fc095810706f6027c2fd80a1086e11bc4ab805106fe272a050c5b70941014639f86450ba6014464485dc813f0dec45884f506f602744ab887f0f7a2b24232859d0e762324096409d841e1ff432285f309b9025e001814b0256041c01885d303ce033c03880fd02fe315c5b6837d012e0d7c4c987c5139618244ab87f10e7e1dec10786451452179450389c700a20abc2374097820e0dec0498097136e0dc41b1840b08ca0b743bd8047082a083c7958426812f250c0ff873f116217ec16e80a68127000c12f40858006021445980930366097a049c0310a6e142c0a585db0126025c04e8071013613f42bf806c813b000c4c981b71351026e0a585db00e215942d984fc812f000c04b899d0356263a04bc1b70352159a049c431000614dc0a5812b0bb613f4038825f03521372042c0851165023e33080610b6e02d402980b8810b000c042825e8113000c0a580310136251c56f8061007a010c1a4873f0c8a041c29885d301ae1984038823b173626743b6859d01d617b44c040858a6e00f428580850112028c3948431011b16dc0654089810a068c01e80890542070c26e40898a6e052c2ed80cf171213f40388430810b068c0df81cb054200c401e8657033204a2041c7570f5609d203ec50b01e501e632e80c080eb00b410b83c11bee02a46fe4071805a0644067871500a6092c00b406d8eba196c296406585a6236c2358b9680b72424406405784921de2026c1ff15b60022007c6b30b6a1eac28580310162170c03740078f56142c2d88f790b7d000e15680710006250a002c38119b9000e00782a1026e1e040a58537000a2a54677800f0006015c5498d511d9a2a3430286410cee23ac2d081770dc600ac355800700b601344db405b8b4223ac39c876d0fa202344f940078006001454a8cef029604dc3c081770a6e003c02b8a8d1526016c032806d0f8a2aec2d9802f000d01b667781770b4223ac33b86411aa21fc439c876d0be2426c3e889f301c209bc02589251281019602d814b0c8204dc3c08677000616840028a9519de))) (q (q (ReplayFast.packedGroup 6 0x7243218677000e1f04494894509de0e7c0a285891186087401087430b360c7414b8a011d9a265c4b4918f048209e417182d70e2e012c4f9400785ca1cf43b685a111e2355a002c2ad029628e400687c1001e005c0498537000a1d6c0ff878102961cac07f80070542190c0e486770862002c1e184ef118622c400e85248017052c00382a10b4619dc3218589043a1d6c395807d106e13bc29885d3001624a400088c308ea29044fe801d05a2140c28c8ecd1836292c4c28b0711ba1b0a005c0e7029619dc321838909de168c00585fb1536259433988c28017168c0738465029619dc32183890ba608547d2801902fa258c4b68dc718ce0da42478b07115a20644958a86800f16243d5875b00ae0242002c00304be003400b81ff0a6e003c3c08005000e230c4a1800f002e0e240068781029607fc27785370a62174c39f892900021f04218834513fa1d5c3d581c5003a00a459e8503054223242da86b30fca01a41608c40800f0e240a584ef0a62174c00087c11286230c4fe80d7005a19243f8873f0a06039c00588c91096137454982831d9a0a842cd8516800b000c0078017071200343c0814b03fe13bc29b850b020a176c118850f017600d43ae802b0c86072433b89250f82250c49e87ab000e16fc2d8800500d2161c31085290b2208a400a801308ea0bac2188027061e2d7c06b8583005a0e0c23c8081116204cc0858451112e05c2016c7ab0f1500ae29b80bb05410036007814b001a190c32382a10256230a006c00f002e024c3c0814b03fe14dc01b800d0cee00ac0188022801b1e04007853703fe005c049803702960034011c9430142230a006c781001e14dc0ff8017012600dc1c4850b104e0a8436286550c5e039401c800d08620b4c0e280731186049c00e8422801b003c082801706aa14dc28588270d8a19543178023005a003201cc0310a6d00de05d82a10712052c0e486770b4223c43768a4919da01740158943006301f423a402b8712118c015401781261e040ff8537001e00c400b8037040607240a586770c8623c42d086ed149635443b6850b045600e43ad83b70b8e3e4c3cb8f108073052c0e486770c8623c42d086ed149233b402e8942802f00dc01c82a10296080c00b804500a2250a022c12b008a0db200bc8330eda052c2ed875b00fa005c32a8119076e242442e8047042e2032022c12b0eda1efc0a586490fe21ce44258ced13c2011408785eb06bd0116095802d0ae603ec1a681af07ad00e646480390542005c1014039806e23b44a14031801e1e040a580310d0619dc1be8045054200e4484893e80630df43c0814b03fe14dc00785db00620114413875b00fa0a8401c80910caa23f4484885d01ea203410b8037008f04ac0a584ef00e611d410188751186049c1698d4f0f36191c2ce801919a901161d189428073209c3ad8fdf054100c6001800f072a0e8c1be8537029600c446488f111d200e4413875b10b23dec1d68706807321fc04187bc8063003c1d18943001e07fc29b8781006200de3e08083040500c603e875b0296190c1ca837d0eda16849248a4b1aa200c416987cd0d2e080a018c75b0a62273c23d80ed042e08ac3cb8253058229ea015c1c90b4223c41698ab6802f1d6c2ad400f801e22ca006c5b70d8a02e4006808e801f0214007800304be14dc01d8037007a00c428587810296176c01c8215002e203c31087230e62095c12a837d060601244a180450a1e13a427e80fd00560a843a38129017e07fc32284e90fe21cfc028910f0d0a132a022c21500621c8c5ad88330a6e1e040a580450f8a26dc3e989c301760bac4d540458f0214dc2858723042a00c439882550606012412b8b5b1066052c2ed804509fa02ec02380971351011e02387c3090a0bac3d8404791da01dc1504045829613bc391821500621cc412a83030c5203f41af83fb06ce1db439c809e802f14dc01d8039042a00dc01e80310a161e040a585db0182028c318865b09fa041c07e8017136e0c941af836d06ce19dc25685a311de01145258a4900ee3bdc67683fb0d322dea00bc14b0bb6196c27e80fd0f02041c318821500620a8433b859b008e23bc01586ed1f4a292c524837d023e33b400b80411dee2dec0ff404782961e0415082150062255c57c84d101521ef47d283c1014900ee285882700f100e601b85370f02052c2ed81ff0072143c27e803b008e022c4ab40478062052c3f8873f008e020c05882a10cee166c15e81fc808f22c41cb80510f8100ee018821702fe035401d8098807307fc0a585db007218242f0840b017613dc15485ad11de01da01cc0310a16052c3bd80390eae1b64058835f06da0c9402385a3095a27cc523403980921f0401c8942809300c42c6806d021d00e639c82df11da052c3f8877b09de017c74382a1041e04ac3a380aa806f00f429b80610f02052c2ed80d70cc200dc37f807f00de025404d817f007213f409f808900f6018c027804915f217244db88351372270c41e83970e8a1dd402dc59d00c90126083804908160d9c1fd836d06e20d8c1b5841b018e23b43f8820f0abd01262fd88b10ffa1054107804909a21ef443f883f018e236c2af4049872e0272007c085001e016c04980a708620a8429b814b0bb601bc27e80710f02041c0078677015e02cc31f8075016e02f44e28af90b92) (ReplayFast.packedGroup 5 0x260ff876d0e7a024c17288f10b421f4453b8ced001200ec4a183a100b9002604982e50b4207fc39e876d11e21f4453e8cef0cee142c20881b705de080c376800910ea03e43188ac31285000e00181ff09de024c45985350b82230c3a1800f054219dc2cd863f0a2e3b345038a4b1526265c18b8943007606342c48753036e10c410e86ed05c62c5c4648f7a801f07fc45985c111861d0c492895b09de24a404985db0a6a1b141bd86570d6616d41018069070e003c2328013086206340f885731592250c37e8131055e11d446487f10c8a19d40a1893f059634b428e85e5065e0322009c01f05c606cc1a28c40801f0dec10185c1118624a40ff803b01ae1d1c05889430862077400c834511921552006c0050cba209c28585350d8a0dec2db857303e22b2411786fd12121aa40c8856510a611fa005c003000a195c2db86c503e21bf456485730a6a044c47b800b0d520c5438a400b800a000c02a850b0a6a248c403878f12360dec32b81f10f6a20b411786fd0e6a1aa43b380cf0322019c15883d080131d041d08452800f07fc00486050baa07fc00880090a161814049839f173200044fe8503000e0a8400587c105ca1cf400680130ae6003c23a8469002a167446184bd1286192457e8c750bb900560ff801100122e64302800113fa140c00382a10a16002c3e0809305ca1cf400680130ae611d41cf800f010e1db44948945148213bc03288750d820054461864700423d2c59482211836082c2f480c30096283a00ac5b70a8201a4416857308ea11a428584bd1fa2250c0728cad15f9004e0ff876d0e7a024c1cf85d70a6a10c42d28013118616bc0a489430c9217aa009c0050b4a006c39e82e509de0e7c082850f0c8e2ca461e822109fa00fc10380412051003e0ff876d0a1602342b987210f6a11d42b5887500b6230a006c1ff0eda13bc049850b034607140dd81af0862137404685b70cc2014c39087b5016a15ac43a80191186236c323859d19b1002e00881ff0012024c00581c5035e035c218400b83fe00440048093073e2e64302800113fa140c00382a10a1616d42d488c30042191c3a18f4b1d9a25a413c84dd152628043628535021a056408b80e5116217bc005800d128602b44158913019900360ff87430042191c0008a8901260e7c4258b7305161234464893f103e1a6c07380dc801707fc00880090a1616d42d488c30e862e642778929012614fc1a28a2d0862081c10585fb00b224fc1a3828b1285001e0ff84ef01260e7c0e486430cee001c3e0800b12861d043f888ef03fa34b42d1859b018610c446184dd01ae00bc02982c9048611d2005c1ff0126)) (q (ReplayFast.packedGroup 3 0x1f04172873d0eda0024150837b0cae080c1c3800f08ca002c00685bd0862230c087801f0366004c5aa806b1d9a306c4f18a7709761f2c46d87a680170044026800711662e642e9800113fa140c00187c100120a841bd82030126003c23283870cae1b140ff873d05ca249449e850b0bb6250c01180a101de16bc2c58069002a046c21880250ae6002c23a8875043e045200ac0110542142c32b8b9903fe024c1bd8203004600cc2d7852d0e46028c07280ef0d8a162c034894311da1fc400784650eda24a452085db0ba62bcc3e8881314fa21d43608983001606240d98430801f1b1404981ff007600f43a380430045) (ReplayFast.packedGroup 1 0xbcc2988005125e01342ed85d90022142c02685db0ba6001c0ff88b31732024c494800109de29b44fe85030006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok57462 : (runProg 6 (evenMask 217) (s57462,get4 s57462 0) p57462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1816 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1832 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z4245 := (m.outerC [2, 7, 42] (by decide))
  have Z4247 := (m.outerC [2, 7, 49] (by decide))
  have Z4266 := (m.outerC [2, 11, 42] (by decide))
  have Z4268 := (m.outerC [2, 11, 49] (by decide))
  have Z4285 := (m.outerC [2, 13, 41] (by decide))
  have Z4288 := (m.outerC [2, 13, 49] (by decide))
  have Z4304 := (m.outerC [2, 14, 41] (by decide))
  have Z4307 := (m.outerC [2, 14, 49] (by decide))
  have Z4325 := (m.outerC [2, 19, 49] (by decide))
  have Z4339 := (m.outerC [2, 21, 41] (by decide))
  have Z4342 := (m.outerC [2, 21, 49] (by decide))
  have Z4355 := (m.outerC [2, 22, 41] (by decide))
  have Z4358 := (m.outerC [2, 22, 49] (by decide))
  have Z4360 := (m.outerC [2, 22, 55] (by decide))
  have Z4373 := (m.outerC [2, 25, 49] (by decide))
  have Z4375 := (m.outerC [2, 25, 55] (by decide))
  have Z4377 := (m.outerC [2, 25, 61] (by decide))
  have Z4387 := (m.outerC [2, 26, 49] (by decide))
  have Z4397 := (m.outerC [2, 28, 41] (by decide))
  have Z4400 := (m.outerC [2, 28, 49] (by decide))
  have Z4405 := (m.outerC [2, 28, 62] (by decide))
  have Z4412 := (m.outerC [2, 31, 49] (by decide))
  have Z4420 := (m.outerC [2, 35, 41] (by decide))
  have Z4421 := (m.outerC [2, 35, 42] (by decide))
  have Z4423 := (m.outerC [2, 35, 49] (by decide))
  have Z4431 := (m.outerC [2, 37, 42] (by decide))
  have Z4433 := (m.outerC [2, 37, 49] (by decide))
  have Z4442 := (m.outerC [2, 38, 49] (by decide))
  have Z4450 := (m.outerC [2, 41, 49] (by decide))
  have Z4456 := (m.outerC [2, 42, 47] (by decide))
  have Z4457 := (m.outerC [2, 42, 49] (by decide))
  have Z4463 := (m.outerC [2, 47, 49] (by decide))
  have Z4468 := (m.outerC [2, 47, 62] (by decide))
  have Z4470 := (m.outerC [2, 49, 55] (by decide))
  have Z4471 := (m.outerC [2, 49, 59] (by decide))
  have Z4472 := (m.outerC [2, 49, 61] (by decide))
  have Z4473 := (m.outerC [2, 49, 62] (by decide))
  have Z5449 := (m.outerC [21, 22, 49] (by decide))
  have Z5503 := (m.outerC [21, 31, 49] (by decide))
  have Z5623 := (m.outerC [22, 31, 49] (by decide))
  have Z6279 := (m.outerC [2, 7] (by decide))
  have Z6280 := (m.outerC [2, 11] (by decide))
  have Z6281 := (m.outerC [2, 13] (by decide))
  have Z6282 := (m.outerC [2, 14] (by decide))
  have Z6283 := (m.outerC [2, 19] (by decide))
  have Z6284 := (m.outerC [2, 21] (by decide))
  have Z6285 := (m.outerC [2, 22] (by decide))
  have Z6286 := (m.outerC [2, 25] (by decide))
  have Z6287 := (m.outerC [2, 26] (by decide))
  have Z6288 := (m.outerC [2, 28] (by decide))
  have Z6289 := (m.outerC [2, 31] (by decide))
  have Z6290 := (m.outerC [2, 35] (by decide))
  have Z6291 := (m.outerC [2, 37] (by decide))
  have Z6292 := (m.outerC [2, 38] (by decide))
  have Z6293 := (m.outerC [2, 41] (by decide))
  have Z6294 := (m.outerC [2, 42] (by decide))
  have Z6295 := (m.outerC [2, 47] (by decide))
  have Z6296 := (m.outerC [2, 49] (by decide))
  have Z6298 := (m.outerC [2, 55] (by decide))
  have Z6299 := (m.outerC [2, 59] (by decide))
  have Z6300 := (m.outerC [2, 61] (by decide))
  have Z6301 := (m.outerC [2, 62] (by decide))
  have Z6302 := (m.outerC [7, 11] (by decide))
  have Z6303 := (m.outerC [7, 13] (by decide))
  have Z6305 := (m.outerC [7, 19] (by decide))
  have Z6306 := (m.outerC [7, 21] (by decide))
  have Z6307 := (m.outerC [7, 22] (by decide))
  have Z6308 := (m.outerC [7, 25] (by decide))
  have Z6309 := (m.outerC [7, 26] (by decide))
  have Z6311 := (m.outerC [7, 31] (by decide))
  have Z6312 := (m.outerC [7, 35] (by decide))
  have Z6313 := (m.outerC [7, 37] (by decide))
  have Z6316 := (m.outerC [7, 42] (by decide))
  have Z6317 := (m.outerC [7, 47] (by decide))
  have Z6318 := (m.outerC [7, 49] (by decide))
  have Z6320 := (m.outerC [7, 55] (by decide))
  have Z6321 := (m.outerC [7, 59] (by decide))
  have Z6322 := (m.outerC [7, 61] (by decide))
  have Z6323 := (m.outerC [7, 62] (by decide))
  have Z6324 := (m.outerC [11, 13] (by decide))
  have Z6326 := (m.outerC [11, 19] (by decide))
  have Z6327 := (m.outerC [11, 21] (by decide))
  have Z6328 := (m.outerC [11, 22] (by decide))
  have Z6329 := (m.outerC [11, 25] (by decide))
  have Z6332 := (m.outerC [11, 31] (by decide))
  have Z6333 := (m.outerC [11, 35] (by decide))
  have Z6338 := (m.outerC [11, 47] (by decide))
  have Z6344 := (m.outerC [11, 62] (by decide))
  have Z6346 := (m.outerC [13, 19] (by decide))
  have Z6350 := (m.outerC [13, 26] (by decide))
  have Z6352 := (m.outerC [13, 31] (by decide))
  have Z6353 := (m.outerC [13, 35] (by decide))
  have Z6357 := (m.outerC [13, 42] (by decide))
  have Z6358 := (m.outerC [13, 47] (by decide))
  have Z6359 := (m.outerC [13, 49] (by decide))
  have Z6361 := (m.outerC [13, 55] (by decide))
  have Z6362 := (m.outerC [13, 59] (by decide))
  have Z6363 := (m.outerC [13, 61] (by decide))
  have Z6384 := (m.outerC [19, 21] (by decide))
  have Z6386 := (m.outerC [19, 25] (by decide))
  have Z6387 := (m.outerC [19, 26] (by decide))
  have Z6390 := (m.outerC [19, 35] (by decide))
  have Z6395 := (m.outerC [19, 47] (by decide))
  have Z6398 := (m.outerC [19, 55] (by decide))
  have Z6401 := (m.outerC [19, 62] (by decide))
  have Z6402 := (m.outerC [21, 22] (by decide))
  have Z6403 := (m.outerC [21, 25] (by decide))
  have Z6404 := (m.outerC [21, 26] (by decide))
  have Z6406 := (m.outerC [21, 31] (by decide))
  have Z6407 := (m.outerC [21, 35] (by decide))
  have Z6412 := (m.outerC [21, 47] (by decide))
  have Z6413 := (m.outerC [21, 49] (by decide))
  have Z6415 := (m.outerC [21, 55] (by decide))
  have Z6416 := (m.outerC [21, 59] (by decide))
  have Z6419 := (m.outerC [22, 25] (by decide))
  have Z6420 := (m.outerC [22, 26] (by decide))
  have Z6423 := (m.outerC [22, 35] (by decide))
  have Z6429 := (m.outerC [22, 49] (by decide))
  have Z6431 := (m.outerC [22, 55] (by decide))
  have Z6435 := (m.outerC [25, 26] (by decide))
  have Z6438 := (m.outerC [25, 35] (by decide))
  have Z6444 := (m.outerC [25, 49] (by decide))
  have Z6446 := (m.outerC [25, 55] (by decide))
  have Z6447 := (m.outerC [25, 59] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6453 := (m.outerC [26, 37] (by decide))
  have Z6456 := (m.outerC [26, 42] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6458 := (m.outerC [26, 49] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6462 := (m.outerC [26, 61] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6478 := (m.outerC [31, 37] (by decide))
  have Z6481 := (m.outerC [31, 42] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6489 := (m.outerC [35, 37] (by decide))
  have Z6492 := (m.outerC [35, 42] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6494 := (m.outerC [35, 49] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6498 := (m.outerC [35, 61] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
  have Z6506 := (m.outerC [37, 55] (by decide))
  have Z6527 := (m.outerC [42, 47] (by decide))
  have Z6530 := (m.outerC [42, 55] (by decide))
  have Z6534 := (m.outerC [47, 49] (by decide))
  have Z6536 := (m.outerC [47, 55] (by decide))
  have Z6538 := (m.outerC [47, 61] (by decide))
  have Z6539 := (m.outerC [47, 62] (by decide))
  have Z6541 := (m.outerC [49, 55] (by decide))
  have Z6544 := (m.outerC [49, 62] (by decide))
  have Z6549 := (m.outerC [55, 59] (by decide))
  have Z6550 := (m.outerC [55, 61] (by decide))
  have Z6551 := (m.outerC [55, 62] (by decide))
  have Z6552 := (m.outerC [59, 61] (by decide))
  have Z6553 := (m.outerC [59, 62] (by decide))
  have Z6554 := (m.outerC [61, 62] (by decide))
  intro h3 h5 h9 h45 h53 h57 h67 h69 h73 h81 h109 h114 h117 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u2 := (R u66 Z35 66)
  have u115 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117) u121 121)
  have u51 := (R u115 Z2575 115)
  have good : Claims4 f s57462 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z2985,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3653,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1519,(R u105 Z2153 105)⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3181,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1130,Z3850,Z1130,Z1130⟩,Z1594,Z2345⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3298,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1239,(R Z5503 u114 114),Z1239,Z1239⟩,Z1789,Z2485⟩,⟨⟨Z745,Z3463,Z745,Z745⟩,⟨Z1415,(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1415,Z1415⟩,(R u101 Z2014 101),(R Z2757 u53 53)⟩⟩,⟨⟨⟨Z161,(R u115 Z3030 115),Z161,Z161⟩,⟨(R (R Z959 u3 3) u51 51),Z3686,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,Z1536,(R u105 Z2199 105)⟩,⟨⟨Z386,Z3206,Z386,Z386⟩,⟨Z1170,Z3874,Z1170,Z1170⟩,Z1616,Z2374⟩,⟨⟨Z608,Z3315,Z608,Z608⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6293 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,Z1863,(R u115 (R u113 Z2602 113) 115)⟩,⟨⟨Z775,Z3530,Z775,Z775⟩,⟨Z1431,(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1431,Z1431⟩,Z2044,(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨⟨Z247,Z3073,Z247,Z247⟩,⟨Z1013,Z3753,Z1013,Z1013⟩,Z1556,Z2235⟩,⟨⟨Z471,Z3260,Z471,Z471⟩,⟨Z1201,(R (R Z4304 u3 3) u67 67),Z1201,Z1201⟩,Z1654,(R Z2403 u45 45)⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z3372,(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,⟨Z1342,(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1342,Z1342⟩,(R u37 Z1928 37),Z2643⟩,⟨⟨Z792,Z3570,Z792,Z792⟩,⟨Z1453,(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1453,Z1453⟩,Z2070,Z2845⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3104,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R (R Z1067 u5 5) u53 53),Z3795,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,Z1576,Z2261⟩,⟨⟨(R u66 Z505 66),Z3276,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨Z1217,(R (R Z4420 u3 3) u67 67),Z1217,Z1217⟩,Z1675,Z2451⟩,⟨⟨Z697,Z3430,Z697,Z697⟩,⟨Z1381,(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1381,Z1381⟩,Z1977,Z2672⟩,⟨⟨Z813,Z3616,Z813,Z813⟩,⟨Z1487,(R (R (R (R (R (R (R (R (R (R (R Z6527 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1487,Z1487⟩,(R u41 Z2120 41),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z2994 u114 114) u121 121),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z894,Z3660,Z894,Z894⟩,Z1523,(R u41 Z2172 41)⟩,⟨⟨Z359,Z3189,Z359,Z359⟩,⟨Z1143,Z3857,Z1143,Z1143⟩,Z1602,Z2349⟩,⟨⟨Z579,Z3302,Z579,Z579⟩,⟨Z1243,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6281 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1243,Z1243⟩,(R u115 Z1818 115),(R (R (R (R u49 (R Z2505 u33 33) 49) u51 51) u53 53) u57 57)⟩,⟨⟨Z749,Z3488,Z749,Z749⟩,⟨Z1419,(R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1419,Z1419⟩,(R u101 Z2019 101),Z2775⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u115 Z3034 115),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u115 Z969 115),Z3703,(R u115 Z969 115),(R u115 Z969 115)⟩,Z1540,(R u105 Z2210 105)⟩,⟨⟨Z395,Z3210,Z395,Z395⟩,⟨Z1174,Z3878,Z1174,Z1174⟩,Z1625,(R Z2380 u109 109)⟩,⟨⟨Z613,Z3321,Z613,Z613⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6298 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,Z1886,(R u115 (R u113 Z2612 113) 115)⟩,⟨⟨Z780,Z3536,Z780,Z780⟩,⟨Z1441,(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1441,Z1441⟩,Z2048,(R u115 Z2818 115)⟩⟩,⟨⟨⟨Z267,Z3077,Z267,Z267⟩,⟨Z1020,Z3760,Z1020,Z1020⟩,Z1560,Z2239⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3264,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1205,(R (R (R Z4342 u3 3) u67 67) u114 114),Z1205,Z1205⟩,Z1660,Z2415⟩,⟨⟨Z679,Z3385,Z679,Z679⟩,⟨Z1349,(R (R (R (R (R (R (R (R (R (R (R (R Z6318 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1349,Z1349⟩,(R u37 Z1932 37),Z2647⟩,⟨⟨Z796,Z3577,Z796,Z796⟩,⟨Z1457,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1457,Z1457⟩,Z2074,Z2862⟩⟩,⟨⟨⟨Z300,(R (R (R Z3131 u45 45) u53 53) u57 57),Z300,Z300⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z3817,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1580,Z2265⟩,⟨⟨Z519,Z3280,Z519,Z519⟩,⟨Z1221,(R (R (R Z4433 u3 3) u67 67) u114 114),Z1221,Z1221⟩,Z1742,Z2459⟩,⟨⟨Z718,Z3436,Z718,Z718⟩,⟨Z1385,(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1385,Z1385⟩,(R u37 Z1981 37),Z2734⟩,⟨⟨Z817,Z3620,Z817,Z817⟩,⟨Z1501,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1501,Z1501⟩,(R u41 Z2124 41),Z2946⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3005,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R Z904 u2 2),Z3672,(R Z904 u2 2),(R Z904 u2 2)⟩,Z1528,(R u41 Z2182 41)⟩,⟨⟨Z374,Z3194,Z374,Z374⟩,⟨Z1147,Z3861,Z1147,Z1147⟩,Z1606,Z2366⟩,⟨⟨Z588,Z3306,Z588,Z588⟩,⟨Z1247,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6285 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1247,Z1247⟩,Z1844,(R u49 Z2526 49)⟩,⟨⟨Z758,Z3509,Z758,Z758⟩,⟨Z1423,(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1423,Z1423⟩,Z2036,(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3044,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z989,Z3713,Z989,Z989⟩,Z1547,Z2223⟩,⟨⟨Z399,Z3222,Z399,Z399⟩,⟨Z1184,Z3883,Z1184,Z1184⟩,Z1640,Z2389⟩,⟨⟨Z617,Z3331,Z617,Z617⟩,⟨Z1326,(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1326,Z1326⟩,(R u37 Z1892 37),(R u115 (R u113 Z2616 113) 115)⟩,⟨⟨Z784,Z3542,Z784,Z784⟩,⟨Z1445,(R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1445,Z1445⟩,Z2062,Z2822⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3091,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1036,Z3764,Z1036,Z1036⟩,Z1564,Z2243⟩,⟨⟨Z497,Z3268,Z497,Z497⟩,⟨Z1209,(R (R (R Z4373 u3 3) u67 67) u114 114),Z1209,Z1209⟩,Z1667,Z2425⟩,⟨⟨Z686,Z3393,Z686,Z686⟩,⟨Z1358,(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1358,Z1358⟩,(R u101 Z1951 101),(R Z2651 u51 51)⟩,⟨⟨Z805,Z3591,Z805,Z805⟩,⟨Z1461,(R (R (R (R (R (R (R (R (R (R (R Z6492 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1461,Z1461⟩,Z2082,Z2866⟩⟩,⟨⟨⟨Z320,(R (R (R Z3157 u109 109) u117 117) u121 121),Z320,Z320⟩,⟨Z1110,Z3824,Z1110,Z1110⟩,Z1584,Z2274⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3284,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1231,(R (R (R Z4457 u3 3) u67 67) u114 114),Z1231,Z1231⟩,(R (R Z1753 u2 2) u33 33),Z2471⟩,⟨⟨Z722,Z3443,Z722,Z722⟩,⟨Z1407,(R (R (R (R (R (R (R (R (R (R (R (R Z6359 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1407,Z1407⟩,(R u37 Z1991 37),Z2748⟩,⟨⟨Z821,Z3637,Z821,Z821⟩,⟨Z1509,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1509,Z1509⟩,Z2143,Z2960⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z3020 u51 51) u57 57),Z141,Z141⟩,⟨(R u66 Z926 66),Z3679,(R u66 Z926 66),(R u66 Z926 66)⟩,Z1532,(R u41 Z2186 41)⟩,⟨⟨Z378,Z3199,Z378,Z378⟩,⟨Z1159,Z3865,Z1159,Z1159⟩,Z1611,Z2370⟩,⟨⟨Z597,Z3310,Z597,Z597⟩,⟨Z1251,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6289 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1251,Z1251⟩,Z1859,(R u49 Z2530 49)⟩,⟨⟨Z771,Z3515,Z771,Z771⟩,⟨Z1427,(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1427,Z1427⟩,Z2040,Z2795⟩⟩,⟨⟨⟨Z185,Z3054,Z185,Z185⟩,⟨Z1009,Z3722,Z1009,Z1009⟩,Z1552,Z2231⟩,⟨⟨Z403,Z3235,Z403,Z403⟩,⟨Z1197,(R (R Z4266 u3 3) u67 67),Z1197,Z1197⟩,Z1649,Z2399⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),Z3339,(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,⟨Z1331,(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1331,Z1331⟩,Z1924,Z2639⟩,⟨⟨Z788,Z3564,Z788,Z788⟩,⟨Z1449,(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1449,Z1449⟩,Z2066,(R u115 Z2832 115)⟩⟩,⟨⟨⟨Z287,Z3100,Z287,Z287⟩,⟨Z1040,Z3780,Z1040,Z1040⟩,Z1572,Z2257⟩,⟨⟨Z501,Z3272,Z501,Z501⟩,⟨Z1213,(R (R Z4397 u3 3) u67 67),Z1213,Z1213⟩,Z1671,(R Z2430 u109 109)⟩,⟨⟨Z691,Z3399,Z691,Z691⟩,⟨Z1376,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1376,Z1376⟩,(R u101 Z1955 101),(R u115 Z2662 115)⟩,⟨⟨Z809,Z3608,Z809,Z809⟩,⟨Z1465,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1465,Z1465⟩,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z2885⟩⟩,⟨⟨⟨Z335,Z3174,Z335,Z335⟩,⟨Z1117,Z3829,Z1117,Z1117⟩,Z1589,Z2341⟩,⟨⟨Z548,Z3294,Z548,Z548⟩,⟨Z1235,(R (R (R Z4471 u3 3) u67 67) u114 114),Z1235,Z1235⟩,(R u66 Z1772 66),Z2481⟩,⟨⟨Z736,Z3455,Z736,Z736⟩,⟨Z1411,(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1411,Z1411⟩,(R u101 Z2004 101),Z2752⟩,⟨⟨Z826,Z3644,Z826,Z826⟩,⟨Z1513,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1513,Z1513⟩,(R u105 Z2147 105),Z2964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z2988,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3654,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1520,Z2169⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3182,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1132,Z3852,Z1132,Z1132⟩,Z1599,Z2346⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3299,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1240,(R Z5623 u114 114),Z1240,Z1240⟩,(R (R (R Z1810 u3 3) u33 33) u51 51),Z2486⟩,⟨⟨Z746,Z3465,Z746,Z746⟩,⟨Z1416,(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1416,Z1416⟩,(R u101 Z2016 101),(R Z2758 u53 53)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3031,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z960 u3 3) u51 51),Z3688,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,Z1537,(R u105 Z2200 105)⟩,⟨⟨Z387,Z3207,Z387,Z387⟩,⟨Z1171,Z3875,Z1171,Z1171⟩,Z1617,Z2375⟩,⟨⟨Z610,Z3316,Z610,Z610⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6294 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,Z1881,(R u115 (R u113 Z2603 113) 115)⟩,⟨⟨Z777,Z3531,Z777,Z777⟩,⟨Z1432,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1432,Z1432⟩,Z2045,(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨⟨Z261,Z3074,Z261,Z261⟩,⟨Z1014,Z3756,Z1014,Z1014⟩,Z1557,Z2236⟩,⟨⟨Z472,Z3261,Z472,Z472⟩,⟨Z1202,(R (R (R Z4307 u3 3) u67 67) u114 114),Z1202,Z1202⟩,Z1656,(R Z2408 u45 45)⟩,⟨⟨Z671,Z3373,Z671,Z671⟩,⟨Z1344,(R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1344,Z1344⟩,(R u37 Z1929 37),Z2644⟩,⟨⟨Z793,Z3572,Z793,Z793⟩,⟨Z1454,(R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1454,Z1454⟩,Z2071,Z2851⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3105,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R (R Z1068 u5 5) u53 53),Z3799,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,Z1577,Z2262⟩,⟨⟨(R Z508 u73 73),Z3277,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1218,(R (R Z4421 u3 3) u67 67),Z1218,Z1218⟩,Z1676,Z2456⟩,⟨⟨Z704,Z3432,Z704,Z704⟩,⟨Z1382,(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1382,Z1382⟩,(R u37 Z1978 37),Z2673⟩,⟨⟨Z814,Z3617,Z814,Z814⟩,⟨Z1488,(R (R (R (R (R (R (R (R (R (R (R Z6530 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1488,Z1488⟩,(R u41 Z2121 41),Z2890⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z2996 u114 114) u121 121),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z896,Z3661,Z896,Z896⟩,Z1524,(R u41 Z2173 41)⟩,⟨⟨Z364,Z3190,Z364,Z364⟩,⟨Z1144,Z3858,Z1144,Z1144⟩,Z1603,(R Z2351 u45 45)⟩,⟨⟨Z585,Z3303,Z585,Z585⟩,⟨Z1244,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6282 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1244,Z1244⟩,(R u115 Z1827 115),(R u49 Z2523 49)⟩,⟨⟨Z752,Z3500,Z752,Z752⟩,⟨Z1420,(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1420,Z1420⟩,Z2028,Z2776⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3035,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R u115 Z971 115),Z3708,(R u115 Z971 115),(R u115 Z971 115)⟩,Z1543,(R u105 Z2211 105)⟩,⟨⟨Z396,Z3211,Z396,Z396⟩,⟨Z1177,Z3879,Z1177,Z1177⟩,Z1629,Z2382⟩,⟨⟨Z614,Z3323,Z614,Z614⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6299 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,Z1887,(R u115 (R u113 Z2613 113) 115)⟩,⟨⟨Z781,Z3538,Z781,Z781⟩,⟨Z1442,(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1442,Z1442⟩,Z2049,(R u115 Z2819 115)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3078,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1026,Z3761,Z1026,Z1026⟩,Z1561,Z2240⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3265,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1206,(R (R Z4355 u3 3) u67 67),Z1206,Z1206⟩,Z1661,Z2416⟩,⟨⟨Z682,Z3388,Z682,Z682⟩,⟨Z1354,(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1354,Z1354⟩,(R u37 Z1933 37),Z2648⟩,⟨⟨Z797,Z3578,Z797,Z797⟩,⟨Z1458,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1458,Z1458⟩,Z2075,Z2863⟩⟩,⟨⟨⟨Z308,Z3135,Z308,Z308⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z3820,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1581,Z2266⟩,⟨⟨Z522,Z3281,Z522,Z522⟩,⟨Z1228,(R (R (R Z4442 u3 3) u67 67) u114 114),Z1228,Z1228⟩,Z1743,Z2460⟩,⟨⟨Z719,Z3437,Z719,Z719⟩,⟨Z1391,(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1391,Z1391⟩,(R u37 Z1988 37),Z2745⟩,⟨⟨Z818,Z3632,Z818,Z818⟩,⟨Z1503,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1503,Z1503⟩,(R u41 Z2125 41),Z2957⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3006,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z920,Z3674,Z920,Z920⟩,Z1529,(R u41 Z2183 41)⟩,⟨⟨Z375,Z3195,Z375,Z375⟩,⟨Z1148,Z3862,Z1148,Z1148⟩,Z1607,Z2367⟩,⟨⟨Z589,Z3307,Z589,Z589⟩,⟨Z1248,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6286 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1248,Z1248⟩,Z1853,(R u49 Z2527 49)⟩,⟨⟨Z761,Z3510,Z761,Z761⟩,⟨Z1424,(R (R (R (R (R (R (R (R (R (R (R (R Z6413 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1424,Z1424⟩,Z2037,(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u66 Z182 66),(R u115 Z3045 115),(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1006,Z3715,Z1006,Z1006⟩,Z1548,Z2228⟩,⟨⟨Z400,Z3226,Z400,Z400⟩,⟨Z1188,Z3886,Z1188,Z1188⟩,Z1646,Z2390⟩,⟨⟨Z618,Z3333,Z618,Z618⟩,⟨Z1328,(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1328,Z1328⟩,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),(R u115 (R u113 Z2617 113) 115)⟩,⟨⟨Z785,Z3543,Z785,Z785⟩,⟨Z1446,(R (R (R (R (R (R (R (R (R (R (R Z6456 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1446,Z1446⟩,Z2063,Z2823⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3096,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1037,Z3773,Z1037,Z1037⟩,Z1565,Z2254⟩,⟨⟨Z498,Z3269,Z498,Z498⟩,⟨Z1210,(R (R Z4375 u3 3) u67 67),Z1210,Z1210⟩,Z1668,Z2426⟩,⟨⟨Z687,Z3394,Z687,Z687⟩,⟨Z1359,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1359,Z1359⟩,(R u101 Z1952 101),(R u115 Z2659 115)⟩,⟨⟨Z806,Z3593,Z806,Z806⟩,⟨Z1462,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1462,Z1462⟩,(R u41 Z2085 41),Z2875⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3158,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1111,Z3826,Z1111,Z1111⟩,Z1586,Z2275⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3291,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1232,(R (R (R Z4463 u3 3) u67 67) u114 114),Z1232,Z1232⟩,(R (R Z1756 u2 2) u33 33),Z2477⟩,⟨⟨Z723,Z3445,Z723,Z723⟩,⟨Z1408,(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1408,Z1408⟩,(R u37 Z1992 37),Z2749⟩,⟨⟨Z822,Z3639,Z822,Z822⟩,⟨Z1510,(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1510,Z1510⟩,(R u105 Z2144 105),Z2961⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z3021 u51 51) u57 57),Z158,Z158⟩,⟨(R (R Z931 u81 81) u114 114),Z3680,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1533,Z2195⟩,⟨⟨Z379,Z3201,Z379,Z379⟩,⟨Z1165,Z3866,Z1165,Z1165⟩,Z1612,Z2371⟩,⟨⟨Z599,Z3312,Z599,Z599⟩,⟨Z1252,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6290 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1252,Z1252⟩,Z1860,(R u49 Z2531 49)⟩,⟨⟨Z772,Z3521,Z772,Z772⟩,⟨Z1428,(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1428,Z1428⟩,Z2041,Z2796⟩⟩,⟨⟨⟨Z186,Z3055,Z186,Z186⟩,⟨Z1010,Z3724,Z1010,Z1010⟩,Z1553,Z2232⟩,⟨⟨Z404,Z3236,Z404,Z404⟩,⟨Z1198,(R (R (R Z4268 u3 3) u67 67) u114 114),Z1198,Z1198⟩,Z1650,Z2400⟩,⟨⟨Z647,Z3341,Z647,Z647⟩,⟨Z1332,(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1332,Z1332⟩,(R u37 Z1925 37),Z2640⟩,⟨⟨Z789,Z3566,Z789,Z789⟩,⟨Z1450,(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1450,Z1450⟩,Z2067,Z2833⟩⟩,⟨⟨⟨Z288,Z3101,Z288,Z288⟩,⟨Z1041,Z3782,Z1041,Z1041⟩,Z1573,Z2258⟩,⟨⟨(R u66 Z502 66),Z3273,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1214,(R (R (R Z4400 u3 3) u67 67) u114 114),Z1214,Z1214⟩,Z1672,(R Z2431 u109 109)⟩,⟨⟨Z692,Z3412,Z692,Z692⟩,⟨Z1377,(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1377,Z1377⟩,(R u101 Z1956 101),(R u115 Z2663 115)⟩,⟨⟨Z810,Z3613,Z810,Z810⟩,⟨Z1466,(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1466,Z1466⟩,Z2117,Z2886⟩⟩,⟨⟨⟨Z336,Z3176,Z336,Z336⟩,⟨Z1118,Z3830,Z1118,Z1118⟩,Z1590,Z2342⟩,⟨⟨Z557,Z3295,Z557,Z557⟩,⟨Z1236,(R (R (R Z4472 u3 3) u67 67) u114 114),Z1236,Z1236⟩,(R u66 Z1775 66),Z2482⟩,⟨⟨Z740,Z3456,Z740,Z740⟩,⟨Z1412,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1412,Z1412⟩,(R u101 Z2005 101),Z2753⟩,⟨⟨Z827,Z3647,Z827,Z827⟩,⟨Z1515,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1515,Z1515⟩,(R u105 Z2148 105),Z2965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z2991,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3656,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1521,Z2170⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3183,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1139,Z3854,Z1139,Z1139⟩,Z1600,Z2347⟩,⟨⟨Z565,Z3300,Z565,Z565⟩,⟨Z1241,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6279 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1241,Z1241⟩,Z1815,Z2487⟩,⟨⟨Z747,Z3467,Z747,Z747⟩,⟨Z1417,(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1417,Z1417⟩,(R u101 Z2017 101),(R Z2759 u53 53)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3032,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z962 u3 3) u51 51),Z3697,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,Z1538,(R u105 Z2208 105)⟩,⟨⟨Z388,Z3208,Z388,Z388⟩,⟨Z1172,Z3876,Z1172,Z1172⟩,Z1618,(R Z2376 u109 109)⟩,⟨⟨Z611,Z3317,Z611,Z611⟩,⟨Z1281,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6295 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1281,Z1281⟩,Z1884,(R u115 (R u113 Z2604 113) 115)⟩,⟨⟨Z778,Z3533,Z778,Z778⟩,⟨Z1433,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1433,Z1433⟩,Z2046,(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨⟨Z262,Z3075,Z262,Z262⟩,⟨Z1015,Z3758,Z1015,Z1015⟩,Z1558,Z2237⟩,⟨⟨Z475,Z3262,Z475,Z475⟩,⟨Z1203,(R (R (R Z4325 u3 3) u67 67) u114 114),Z1203,Z1203⟩,Z1657,Z2413⟩,⟨⟨Z676,Z3375,Z676,Z676⟩,⟨Z1345,(R (R (R (R (R (R (R (R (R (R (R Z6316 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1345,Z1345⟩,(R u37 Z1930 37),Z2645⟩,⟨⟨Z794,Z3574,Z794,Z794⟩,⟨Z1455,(R (R (R (R (R (R (R (R (R (R (R Z6481 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1455,Z1455⟩,Z2072,Z2859⟩⟩,⟨⟨⟨Z293,Z3109,Z293,Z293⟩,⟨Z1070,Z3800,Z1070,Z1070⟩,Z1578,Z2263⟩,⟨⟨Z512,Z3278,Z512,Z512⟩,⟨Z1219,(R (R (R Z4423 u3 3) u67 67) u114 114),Z1219,Z1219⟩,Z1677,Z2457⟩,⟨⟨Z706,Z3433,Z706,Z706⟩,⟨Z1383,(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1383,Z1383⟩,(R u37 Z1979 37),Z2674⟩,⟨⟨Z815,Z3618,Z815,Z815⟩,⟨Z1497,(R (R (R (R (R (R (R (R (R (R (R (R Z6534 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1497,Z1497⟩,(R u41 Z2122 41),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z2997 u114 114) u121 121),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z898,Z3665,Z898,Z898⟩,Z1525,(R u41 Z2174 41)⟩,⟨⟨Z367,Z3191,Z367,Z367⟩,⟨Z1145,Z3859,Z1145,Z1145⟩,Z1604,(R Z2353 u45 45)⟩,⟨⟨Z586,Z3304,Z586,Z586⟩,⟨Z1245,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6283 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1245,Z1245⟩,(R (R Z1832 u67 67) u97 97),(R u49 Z2524 49)⟩,⟨⟨Z753,Z3505,Z753,Z753⟩,⟨Z1421,(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1421,Z1421⟩,Z2030,Z2780⟩⟩,⟨⟨⟨(R u66 Z179 66),(R u115 Z3042 115),(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u115 Z980 115),Z3710,(R u115 Z980 115),(R u115 Z980 115)⟩,Z1544,(R u105 Z2212 105)⟩,⟨⟨Z397,Z3217,Z397,Z397⟩,⟨Z1180,Z3880,Z1180,Z1180⟩,Z1631,Z2387⟩,⟨⟨Z615,Z3325,Z615,Z615⟩,⟨Z1307,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6300 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1307,Z1307⟩,Z1888,(R u115 (R u113 Z2614 113) 115)⟩,⟨⟨Z782,Z3539,Z782,Z782⟩,⟨Z1443,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1443,Z1443⟩,Z2050,(R u115 Z2820 115)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3082,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1028,Z3762,Z1028,Z1028⟩,Z1562,Z2241⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3266,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1207,(R (R (R Z4358 u3 3) u67 67) u114 114),Z1207,Z1207⟩,Z1664,Z2417⟩,⟨⟨Z683,Z3390,Z683,Z683⟩,⟨Z1356,(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1356,Z1356⟩,(R u37 Z1934 37),(R Z2649 u51 51)⟩,⟨⟨Z798,Z3579,Z798,Z798⟩,⟨Z1459,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1459,Z1459⟩,Z2076,Z2864⟩⟩,⟨⟨⟨Z309,(R (R (R Z3152 u109 109) u117 117) u121 121),Z309,Z309⟩,⟨Z1095,Z3821,Z1095,Z1095⟩,Z1582,Z2267⟩,⟨⟨Z531,Z3282,Z531,Z531⟩,⟨Z1229,(R (R (R Z4450 u3 3) u67 67) u114 114),Z1229,Z1229⟩,Z1745,Z2461⟩,⟨⟨Z720,Z3439,Z720,Z720⟩,⟨Z1393,(R (R (R (R (R (R (R (R (R (R (R Z6357 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1393,Z1393⟩,(R u37 Z1989 37),Z2746⟩,⟨⟨Z819,Z3633,Z819,Z819⟩,⟨Z1504,(R (R (R (R (R (R (R (R (R (R (R (R Z6541 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1504,Z1504⟩,(R u41 Z2126 41),Z2958⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3009,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u66 Z921 66),Z3675,(R u66 Z921 66),(R u66 Z921 66)⟩,Z1530,(R u41 Z2184 41)⟩,⟨⟨Z376,Z3196,Z376,Z376⟩,⟨Z1154,Z3863,Z1154,Z1154⟩,Z1608,Z2368⟩,⟨⟨Z590,Z3308,Z590,Z590⟩,⟨Z1249,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6287 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1249,Z1249⟩,Z1856,(R u49 Z2528 49)⟩,⟨⟨Z768,Z3512,Z768,Z768⟩,⟨Z1425,(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1425,Z1425⟩,Z2038,(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u66 Z183 66),(R Z3048 u121 121),(R u66 Z183 66),(R u66 Z183 66)⟩,⟨Z1007,Z3716,Z1007,Z1007⟩,Z1549,Z2229⟩,⟨⟨Z401,Z3230,Z401,Z401⟩,⟨Z1195,(R (R Z4245 u3 3) u67 67),Z1195,Z1195⟩,Z1647,Z2391⟩,⟨⟨Z621,Z3335,Z621,Z621⟩,⟨Z1329,(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1329,Z1329⟩,(R u101 Z1908 101),(R u115 Z2626 115)⟩,⟨⟨Z786,Z3559,Z786,Z786⟩,⟨Z1447,(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1447,Z1447⟩,Z2064,(R u115 Z2830 115)⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3097,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1038,Z3776,Z1038,Z1038⟩,Z1566,Z2255⟩,⟨⟨(R u66 Z499 66),Z3270,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨Z1211,(R (R Z4377 u3 3) u67 67),Z1211,Z1211⟩,Z1669,Z2427⟩,⟨⟨Z688,Z3395,Z688,Z688⟩,⟨Z1360,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1360,Z1360⟩,(R u101 Z1953 101),(R u115 Z2660 115)⟩,⟨⟨Z807,Z3598,Z807,Z807⟩,⟨Z1463,(R (R (R (R (R (R (R (R (R (R (R (R Z6494 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1463,Z1463⟩,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57),Z2878⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3165,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1115,Z3827,Z1115,Z1115⟩,Z1587,Z2329⟩,⟨⟨Z544,Z3292,Z544,Z544⟩,⟨Z1233,(R (R Z4468 u3 3) u67 67),Z1233,Z1233⟩,Z1768,Z2478⟩,⟨⟨Z724,Z3452,Z724,Z724⟩,⟨Z1409,(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1409,Z1409⟩,(R u37 Z1993 37),Z2750⟩,⟨⟨Z823,Z3641,Z823,Z823⟩,⟨Z1511,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1511,Z1511⟩,(R u105 Z2145 105),Z2962⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z3023 u51 51) u57 57),Z159,Z159⟩,⟨Z936,Z3683,Z936,Z936⟩,Z1534,(R u105 Z2197 105)⟩,⟨⟨Z382,Z3204,Z382,Z382⟩,⟨Z1168,Z3868,Z1168,Z1168⟩,Z1614,Z2372⟩,⟨⟨Z603,Z3313,Z603,Z603⟩,⟨Z1253,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6291 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1253,Z1253⟩,Z1861,(R u49 Z2532 49)⟩,⟨⟨Z773,Z3527,Z773,Z773⟩,⟨Z1429,(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1429,Z1429⟩,Z2042,Z2797⟩⟩,⟨⟨⟨Z187,Z3063,Z187,Z187⟩,⟨Z1011,Z3742,Z1011,Z1011⟩,Z1554,Z2233⟩,⟨⟨Z405,Z3258,Z405,Z405⟩,⟨Z1199,(R (R Z4285 u3 3) u67 67),Z1199,Z1199⟩,Z1651,Z2401⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z3351,(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,⟨Z1333,(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1333,Z1333⟩,(R u37 Z1926 37),Z2641⟩,⟨⟨Z790,Z3568,Z790,Z790⟩,⟨Z1451,(R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1451,Z1451⟩,Z2068,(R Z2837 u117 117)⟩⟩,⟨⟨⟨Z289,Z3102,Z289,Z289⟩,⟨Z1042,Z3783,Z1042,Z1042⟩,Z1574,Z2259⟩,⟨⟨(R u66 Z503 66),Z3274,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1215,(R (R Z4405 u3 3) u67 67),Z1215,Z1215⟩,Z1673,(R Z2434 u109 109)⟩,⟨⟨Z693,Z3417,Z693,Z693⟩,⟨Z1378,(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1378,Z1378⟩,(R u101 Z1958 101),(R u115 Z2664 115)⟩,⟨⟨Z811,Z3614,Z811,Z811⟩,⟨Z1477,(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1477,Z1477⟩,(R u41 Z2118 41),Z2887⟩⟩,⟨⟨⟨Z346,Z3179,Z346,Z346⟩,⟨Z1120,Z3831,Z1120,Z1120⟩,Z1591,Z2343⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3296,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1237,(R (R (R Z4473 u3 3) u67 67) u114 114),Z1237,Z1237⟩,(R (R Z1778 u97 97) u114 114),Z2483⟩,⟨⟨Z741,Z3458,Z741,Z741⟩,⟨Z1413,(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1413,Z1413⟩,(R u101 Z2006 101),Z2754⟩,⟨⟨Z828,Z3651,Z828,Z828⟩,Z1516,(R u105 Z2149 105),Z2966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R Z2993 u114 114) u121 121),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z883,Z3658,Z883,Z883⟩,Z1522,(R u41 Z2171 41)⟩,⟨⟨Z353,Z3184,Z353,Z353⟩,⟨Z1142,Z3855,Z1142,Z1142⟩,Z1601,Z2348⟩,⟨⟨Z577,Z3301,Z577,Z577⟩,⟨Z1242,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6280 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1242,Z1242⟩,(R u115 Z1816 115),(R u49 Z2494 49)⟩,⟨⟨Z748,Z3470,Z748,Z748⟩,⟨Z1418,(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1418,Z1418⟩,(R u101 Z2018 101),Z2774⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u115 Z3033 115),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z967,Z3701,Z967,Z967⟩,Z1539,(R u105 Z2209 105)⟩,⟨⟨Z389,Z3209,Z389,Z389⟩,⟨Z1173,Z3877,Z1173,Z1173⟩,Z1619,(R Z2377 u109 109)⟩,⟨⟨Z612,Z3319,Z612,Z612⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6296 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,Z1885,(R u115 (R u113 Z2605 113) 115)⟩,⟨⟨Z779,Z3534,Z779,Z779⟩,⟨Z1440,(R (R (R (R (R (R (R (R (R (R (R (R Z6444 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1440,Z1440⟩,Z2047,(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨⟨Z263,Z3076,Z263,Z263⟩,⟨Z1016,Z3759,Z1016,Z1016⟩,Z1559,Z2238⟩,⟨⟨Z478,Z3263,Z478,Z478⟩,⟨Z1204,(R (R Z4339 u3 3) u67 67),Z1204,Z1204⟩,Z1659,Z2414⟩,⟨⟨Z678,Z3380,Z678,Z678⟩,⟨Z1348,(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1348,Z1348⟩,(R u37 Z1931 37),Z2646⟩,⟨⟨Z795,Z3575,Z795,Z795⟩,⟨Z1456,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1456,Z1456⟩,Z2073,Z2861⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R (R Z3130 u45 45) u53 53) u57 57),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z3810,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,Z1579,Z2264⟩,⟨⟨Z518,Z3279,Z518,Z518⟩,⟨Z1220,(R (R Z4431 u3 3) u67 67),Z1220,Z1220⟩,Z1731,Z2458⟩,⟨⟨Z707,Z3434,Z707,Z707⟩,⟨Z1384,(R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1384,Z1384⟩,(R u37 Z1980 37),(R Z2680 u114 114)⟩,⟨⟨Z816,Z3619,Z816,Z816⟩,⟨Z1498,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1498,Z1498⟩,(R u41 Z2123 41),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z2999,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z901,Z3670,Z901,Z901⟩,Z1526,(R u41 Z2181 41)⟩,⟨⟨Z372,Z3192,Z372,Z372⟩,⟨Z1146,Z3860,Z1146,Z1146⟩,Z1605,(R Z2354 u45 45)⟩,⟨⟨Z587,Z3305,Z587,Z587⟩,⟨Z1246,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6284 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1246,Z1246⟩,Z1837,(R u49 Z2525 49)⟩,⟨⟨Z755,Z3508,Z755,Z755⟩,⟨Z1422,(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1422,Z1422⟩,Z2035,(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u66 Z180 66),(R u115 Z3043 115),(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R (R Z983 u67 67) u81 81),Z3712,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,Z1546,Z2221⟩,⟨⟨Z398,Z3220,Z398,Z398⟩,⟨Z1182,Z3881,Z1182,Z1182⟩,Z1635,Z2388⟩,⟨⟨Z616,Z3327,Z616,Z616⟩,⟨Z1324,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6301 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1324,Z1324⟩,Z1889,(R u115 (R u113 Z2615 113) 115)⟩,⟨⟨Z783,Z3540,Z783,Z783⟩,⟨Z1444,(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1444,Z1444⟩,Z2061,Z2821⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3083,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1032,Z3763,Z1032,Z1032⟩,Z1563,Z2242⟩,⟨⟨(R u66 Z496 66),Z3267,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1208,(R (R Z4360 u3 3) u67 67),Z1208,Z1208⟩,Z1666,Z2418⟩,⟨⟨Z684,Z3392,Z684,Z684⟩,⟨Z1357,(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1357,Z1357⟩,Z1950,(R Z2650 u51 51)⟩,⟨⟨Z804,Z3589,Z804,Z804⟩,⟨Z1460,(R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1460,Z1460⟩,Z2081,Z2865⟩⟩,⟨⟨⟨Z310,(R (R (R Z3156 u109 109) u117 117) u121 121),Z310,Z310⟩,⟨Z1107,Z3823,Z1107,Z1107⟩,Z1583,Z2268⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3283,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1230,(R (R Z4456 u3 3) u67 67),Z1230,Z1230⟩,Z1748,Z2465⟩,⟨⟨Z721,Z3441,Z721,Z721⟩,⟨Z1398,(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1398,Z1398⟩,(R u37 Z1990 37),Z2747⟩,⟨⟨Z820,Z3635,Z820,Z820⟩,⟨Z1506,(R (R (R (R (R (R (R (R (R (R (R (R Z6544 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1506,Z1506⟩,(R u41 Z2127 41),Z2959⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3018,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u66 Z923 66),Z3677,(R u66 Z923 66),(R u66 Z923 66)⟩,Z1531,(R u41 Z2185 41)⟩,⟨⟨Z377,Z3198,Z377,Z377⟩,⟨Z1155,Z3864,Z1155,Z1155⟩,Z1610,Z2369⟩,⟨⟨Z591,Z3309,Z591,Z591⟩,⟨Z1250,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6288 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1250,Z1250⟩,Z1858,(R u49 Z2529 49)⟩,⟨⟨Z770,Z3514,Z770,Z770⟩,⟨Z1426,(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1426,Z1426⟩,Z2039,Z2787⟩⟩,⟨⟨⟨Z184,Z3052,Z184,Z184⟩,⟨Z1008,Z3719,Z1008,Z1008⟩,Z1550,Z2230⟩,⟨⟨Z402,Z3234,Z402,Z402⟩,⟨Z1196,(R (R (R Z4247 u3 3) u67 67) u114 114),Z1196,Z1196⟩,Z1648,Z2392⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),Z3337,(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,⟨Z1330,(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1330,Z1330⟩,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2628⟩,⟨⟨Z787,Z3563,Z787,Z787⟩,⟨Z1448,(R (R (R (R (R (R (R (R (R (R (R (R Z6458 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1448,Z1448⟩,Z2065,(R u115 Z2831 115)⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3099,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1039,Z3778,Z1039,Z1039⟩,Z1571,Z2256⟩,⟨⟨(R u66 Z500 66),Z3271,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨Z1212,(R (R (R Z4387 u3 3) u67 67) u114 114),Z1212,Z1212⟩,Z1670,Z2428⟩,⟨⟨Z689,Z3397,Z689,Z689⟩,⟨Z1375,(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1375,Z1375⟩,(R u101 Z1954 101),(R u115 Z2661 115)⟩,⟨⟨Z808,Z3601,Z808,Z808⟩,⟨Z1464,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1464,Z1464⟩,(R u105 Z2101 105),Z2881⟩⟩,⟨⟨⟨Z334,Z3173,Z334,Z334⟩,⟨Z1116,Z3828,Z1116,Z1116⟩,Z1588,Z2340⟩,⟨⟨Z545,Z3293,Z545,Z545⟩,⟨Z1234,(R (R (R Z4470 u3 3) u67 67) u114 114),Z1234,Z1234⟩,(R u66 Z1770 66),Z2480⟩,⟨⟨Z734,Z3454,Z734,Z734⟩,⟨Z1410,(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1410,Z1410⟩,Z2002,Z2751⟩,⟨⟨Z825,Z3642,Z825,Z825⟩,⟨Z1512,(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1512,Z1512⟩,(R u105 Z2146 105),Z2963⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z3025 u51 51) u57 57),Z160,Z160⟩,⟨Z941,Z3684,Z941,Z941⟩,Z1535,(R u105 Z2198 105)⟩,⟨⟨Z384,Z3205,Z384,Z384⟩,⟨Z1169,Z3869,Z1169,Z1169⟩,Z1615,Z2373⟩,⟨⟨Z607,Z3314,Z607,Z607⟩,⟨Z1255,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6292 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1255,Z1255⟩,Z1862,Z2548⟩,⟨⟨Z774,Z3528,Z774,Z774⟩,⟨Z1430,(R (R (R (R (R (R (R (R (R (R (R (R Z6429 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1430,Z1430⟩,Z2043,Z2807⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3070,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1012,Z3746,Z1012,Z1012⟩,Z1555,Z2234⟩,⟨⟨Z459,Z3259,Z459,Z459⟩,⟨Z1200,(R (R (R Z4288 u3 3) u67 67) u114 114),Z1200,Z1200⟩,Z1652,Z2402⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z3359,(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,⟨Z1340,(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1340,Z1340⟩,(R u37 Z1927 37),Z2642⟩,⟨⟨Z791,Z3569,Z791,Z791⟩,⟨Z1452,(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1452,Z1452⟩,Z2069,Z2840⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3103,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1044,Z3793,Z1044,Z1044⟩,Z1575,Z2260⟩,⟨⟨Z504,Z3275,Z504,Z504⟩,⟨Z1216,(R (R (R Z4412 u3 3) u67 67) u114 114),Z1216,Z1216⟩,Z1674,Z2435⟩,⟨⟨Z695,Z3424,Z695,Z695⟩,⟨Z1379,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1379,Z1379⟩,Z1976,Z2671⟩,⟨⟨Z812,Z3615,Z812,Z812⟩,⟨Z1481,(R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1481,Z1481⟩,(R u41 Z2119 41),Z2888⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3180,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1121,Z3832,Z1121,Z1121⟩,Z1592,Z2344⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3297,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1238,(R Z5449 u114 114),Z1238,Z1238⟩,Z1784,Z2484⟩,⟨⟨Z742,Z3460,Z742,Z742⟩,⟨Z1414,(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1414,Z1414⟩,(R u101 Z2007 101),(R Z2755 u53 53)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3652,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1518,(R u105 Z2151 105),Z2984⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p57462 ok57462)
