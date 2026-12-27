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
private def s49913 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 113643749955258445950943288) (lf 2113570) (lf 2113570)) (node (lf 12148121765) (lf 3375481) (lf 12148121765) (lf 12148121765)) (lf 68723570810925) (lf 14967038103)) (node (node (lf 113261375897743) (lf 70927023808577) (lf 113261375897743) (lf 113261375897743)) (node (lf 61027123585039) (lf 774702705636900888) (lf 61027123585039) (lf 61027123585039)) (lf 96716463925156082222497824) (lf 1135030266232406172)) (node (node (lf 84628054252200188107194376) (lf 3277077) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 32439284441139) (lf 819749693805658146) (lf 32439284441139) (lf 32439284441139)) (lf 8560262138234951729288) (lf 7449927751)) (node (node (lf 8191210140627843072142) (lf 3178821) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 66524816023577) (lf 62128917192777) (lf 139654017433774))) (node (node (node (lf 40134926082057) (lf 9445854497302006923448) (lf 40134926082057) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 3359103) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557073053) (lf 48933972287513)) (node (node (lf 114909770817673) (lf 141304359002353) (lf 114909770817673) (lf 114909770817673)) (node (lf 8781505959233624260750) (lf 14362001442) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7121298999747529801888) (lf 140202833862863)) (node (node (lf 155035032059931) (lf 3490077) (lf 155035032059931) (lf 155035032059931)) (node (lf 103915996995733) (lf 864791188308672546) (lf 103915996995733) (lf 103915996995733)) (lf 6241755149) (lf 66527500509225)) (node (node (lf 35736342732817) (lf 3490125) (lf 35736342732817) (lf 35736342732817)) (lf 136901614280873) (lf 132506252353737) (lf 9445818464107210014928))) (node (node (node (lf 24740957921293) (lf 139105067180221) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 11543560236) (lf 1400875) (lf 1400875)) (lf 35738356211759) (lf 136903762026697)) (node (node (lf 10537345173) (lf 141303956250817) (lf 10537345173) (lf 10537345173)) (node (lf 62126769446957) (lf 79171682582544) (lf 62126769446957) (lf 62126769446957)) (lf 1646789) (lf 106390194929469984315408416)) (node (node (lf 85837127663781805736230924) (lf 3440941) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 105015777091751) (lf 1135043453861691426) (lf 105015777091751) (lf 105015777091751)) (lf 5436465167) (lf 1639378441600868428)) (node (node (lf 123708011454623) (lf 3473751) (lf 123708011454623) (lf 123708011454623)) (lf 94905178115550791936065562) (lf 7852499029) (lf 139104933028021))) (node (node (node (lf 112711552966797) (lf 141304358756543) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421184014633310388236) (lf 13691043916) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 140200686117051) (lf 68725718491165)) (node (node (lf 1252047977422454807) (lf 3383707) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 132503030849681) (lf 756691601501470750) (lf 132503030849681) (lf 132503030849681)) (lf 1646665) (lf 843811)) (node (node (lf 52231030448159) (lf 3506485) (lf 52231030448159) (lf 52231030448159)) (lf 31339772813337) (lf 14966972559) (lf 69826572574823)) (node (node (lf 303139) (lf 3506535) (lf 303139) (lf 303139)) (lf 35738222026797) (lf 5973401671) (lf 69826975162455)))) (node (node (node (node (lf 1613961) (lf 113643749955257345633878072) (lf 1613961) (lf 1613961)) (node (lf 30239724216359) (lf 3473785) (lf 30239724216359) (lf 30239724216359)) (lf 106115557187765) (lf 9076798002144061472918)) (node (node (lf 82208726765350394861289480) (lf 70926889590897) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 91277957943850287122169870) (lf 10603479070) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 96718788228421268019740704) (lf 69825498701911)) (node (node (lf 101715631349897) (lf 3375385) (lf 101715631349897) (lf 101715631349897)) (node (lf 12483723443) (lf 1080958476085461026) (lf 12483723443) (lf 12483723443)) (lf 22146564172) (lf 6912794663)) (node (node (lf 18144022470673) (lf 3211591) (lf 18144022470673) (lf 18144022470673)) (lf 101717107974297) (lf 123709085573321) (lf 111225898279995991999184976))) (node (node (node (lf 1188989886728962057) (lf 207816020156474) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 89464347826477860678582280) (lf 117657408552976) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 139100905971885) (lf 66526963769369)) (node (node (lf 7674638256168252850316) (lf 141304358969569) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 26941189365777) (lf 16643981346) (lf 26941189365777) (lf 26941189365777)) (lf 9445602264933327044768) (lf 140202699579551)) (node (node (lf 12483526811) (lf 3522847) (lf 12483526811) (lf 12483526811)) (node (lf 134702859460757) (lf 1144014369366392866) (lf 134702859460757) (lf 134702859460757)) (lf 14832771277) (lf 16712016073)) (node (node (lf 53328528744465) (lf 3490127) (lf 53328528744465) (lf 53328528744465)) (lf 136902151184537) (lf 8855446076609906933904) (lf 9445818464106941382832))) (node (node (node (lf 1206988891270283277) (lf 141304224653501) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11678351531) (lf 12080431156) (lf 11678351531) (lf 11678351531)) (lf 69823350956079) (lf 9150593986187843141784)) (node (node (lf 14295441557) (lf 9482770506747171569856) (lf 14295441557) (lf 14295441557)) (node (lf 62125695639569) (lf 756688302966587416) (lf 62125695639569) (lf 62125695639569)) (lf 1745093) (lf 141302345474265)) (node (node (lf 121506840682645) (lf 3359023) (lf 121506840682645) (lf 121506840682645)) (lf 100617327796375) (lf 7449862223) (lf 16980517101)) (node (node (lf 106113677893777) (lf 3277149) (lf 106113677893777) (lf 106113677893777)) (lf 138001394393259) (lf 7852433429) (lf 16980549845))) (node (node (node (lf 43432789811215) (lf 9445881521099734106334) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915728511141) (lf 138552693194836) (lf 103915728511141) (lf 103915728511141)) (lf 106115691307167) (lf 139103322218709)) (node (node (lf 118209782161559) (lf 3195149) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751766673) (lf 1116979577059819550) (lf 106114751766673) (lf 106114751766673)) (lf 57730333745161) (lf 1908901)) (node (node (lf 52231030431759) (lf 3473719) (lf 52231030431759) (lf 52231030431759)) (lf 66524816023607) (lf 53331750412361) (lf 69826572574767)) (node (node (lf 1351717) (lf 3211631) (lf 1351717) (lf 1351717)) (lf 33539064504349) (lf 7986733143) (lf 140204444672215)))) (node (node (node (node (lf 1351829) (lf 136905641107641) (lf 1351829) (lf 1351829)) (node (lf 10846928735012546469922) (lf 3219847) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 103916399665325) (lf 53332287348761)) (node (node (lf 82209907429036952849072136) (lf 70926889525313) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 131403384971431) (lf 12080021538) (lf 131403384971431) (lf 131403384971431)) (lf 106115557171377) (lf 69825498701855)) (node (node (lf 7969714099905612644488) (lf 3490073) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 64325255864357) (lf 1008901980485435426) (lf 64325255864357) (lf 64325255864357)) (lf 5436448837) (lf 62129454243913)) (node (node (lf 35736342749209) (lf 3424585) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184567) (lf 123709085573265) (lf 111225898279995991730552880))) (node (node (node (lf 11342651529) (lf 16913490106) (lf 11342651529) (lf 11342651529)) (node (lf 128104984289417) (lf 116558702215196) (lf 128104984289417) (lf 128104984289417)) (lf 9298023808194401697948) (lf 136904298930391)) (node (node (lf 29139004497941) (lf 141304358772929) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695688745) (lf 711647908243685392) (lf 62125695688745) (lf 62125695688745)) (lf 178125984563269) (lf 1144037465621381278)) (node (node (lf 18143888187405) (lf 3408169) (lf 18143888187405) (lf 18143888187405)) (node (lf 9002857884217955877012) (lf 1144019866924613666) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15906480325) (lf 136905372803241)) (node (node (lf 88521357631633) (lf 3277139) (lf 88521357631633) (lf 88521357631633)) (lf 9150449853405433594008) (lf 1761493) (lf 68727597867061))) (node (node (node (lf 10537279629) (lf 9445872513899808129212) (lf 10537279629) (lf 10537279629)) (node (lf 59926672416805) (lf 117659958689846) (lf 59926672416805) (lf 59926672416805)) (lf 69823216705591) (lf 68725987057749)) (node (node (lf 14295670933) (lf 3195139) (lf 14295670933) (lf 14295670933)) (node (lf 106114751783085) (lf 774704900767760412) (lf 106114751783085) (lf 106114751783085)) (lf 56630687899719) (lf 141302345441441)) (node (node (lf 6936696433977169445004) (lf 3506479) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 135801968320663) (lf 14027448519) (lf 139104396091565)) (node (node (lf 123705863905425) (lf 3408225) (lf 123705863905425) (lf 123705863905425)) (lf 138001260109979) (lf 16443449557) (lf 1135043461982617780))) (node (node (node (lf 1216014782356914191) (lf 9408965512754617893054) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 130304812884109) (lf 131955757547606) (lf 130304812884109) (lf 130304812884109)) (lf 105015642808479) (lf 139103322218653)) (node (node (lf 1253401) (lf 3375377) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 864783491727163426) (lf 132504104607913) (lf 132504104607913)) (lf 99135754527523827993837576) (lf 2007237)) (node (node (lf 86441664369572614550765582) (lf 3350935) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35737953542185) (lf 53331750412305) (lf 69826438094895)) (node (node (lf 1315079681447600162) (lf 3441009) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 68723570860061) (lf 7986667543) (lf 136356019486902)))) (node (node (node (node (lf 1122313) (lf 9445854497302812360920) (lf 1122313) (lf 1122313)) (node (lf 12215189671) (lf 3416479) (lf 12215189671) (lf 12215189671)) (lf 139100906021021) (lf 53332287332425)) (node (node (lf 97317584773261) (lf 70926620958785) (lf 97317584773261) (lf 97317584773261)) (node (lf 7010555477762724118670) (lf 13422362658) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 106115288670369) (lf 12913288357382309134366)) (node (node (lf 7969822190145161560200) (lf 3293467) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93091568007182266614972436) (lf 819754091852234786) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 6241755205) (lf 57731273269289)) (node (node (lf 53330676293663) (lf 3244363) (lf 53330676293663) (lf 53330676293663)) (lf 106115288703145) (lf 114912724066449) (lf 141303419347121))) (node (node (node (lf 110512261177481) (lf 114852675792889672658288700) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560081976655523119240) (lf 117659019165736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356244535) (lf 136903762043033)) (node (node (lf 1243022086335823893) (lf 141304224686305) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 35737416605737) (lf 819734300642787344) (lf 35737416605737) (lf 35737416605737)) (lf 13758963909) (lf 106389051217826615441096736)) (node (node (lf 51131384569869) (lf 3522857) (lf 51131384569869) (lf 51131384569869)) (node (lf 93694038668630720082395158) (lf 1080987063388209186) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8707854109071898083468) (lf 68727060930637)) (node (node (lf 106113677910169) (lf 3473749) (lf 106113677910169) (lf 106113677910169)) (lf 1531963) (lf 5973385285) (lf 1675405039931916340))) (node (node (node (lf 112711552868493) (lf 69827243663423) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 12885737536) (lf 59926403915789) (lf 59926403915789)) (lf 69823216607263) (lf 68725987057693)) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524493969) (lf 900805692213182492) (lf 97318524493969) (lf 97318524493969)) (lf 118211393167559) (lf 9445746397716005191840)) (node (node (lf 8117414157133615890572) (lf 3375413) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9076653868811560468630) (lf 14966972615) (lf 15906480301)) (node (node (lf 8265006124671624773784) (lf 3514795) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 9224227824150619963546) (lf 16443416725) (lf 69827109511223))) (node (node (node (lf 113811198713999) (lf 70927023841377) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709974640019669132) (lf 16107044966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1581121) (lf 139103053652125)) (node (node (lf 84628054144109948558278664) (lf 3490065) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8855301943827497320616) (lf 1116985074618007586) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 128107668906121) (lf 7986815079)) (node (node (lf 7010483411371519295630) (lf 3473729) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 66524279119913) (lf 44535388905489) (lf 132507191861423)) (node (node (lf 12148088997) (lf 3539313) (lf 12148088997) (lf 12148088997)) (lf 35738221912093) (lf 16577667287) (lf 66528440393817))))) (node (node (node (node (node (lf 1155209) (lf 113643749955258445950812216) (lf 1155209) (lf 1155209)) (node (lf 1417381) (lf 3408249) (lf 1417381) (lf 1417381)) (lf 68723570810909) (lf 16577650887)) (node (node (lf 1187857) (lf 70927023743073) (lf 1187857) (lf 1187857)) (node (lf 91276186993368266130636814) (lf 9663954960) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 96718788228421268288241712) (lf 1135028616360984732)) (node (node (lf 101715094462613) (lf 3293461) (lf 101715094462613) (lf 101715094462613)) (node (lf 1378133375302656034) (lf 864785690750451746) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 8560262142083443769480) (lf 7449927719)) (node (node (lf 8191210140077751713934) (lf 3195205) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 66524279021593) (lf 53331750363153) (lf 1974385))) (node (node (node (lf 1188972293469110281) (lf 9445854496202495295672) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 89464347826477860678582308) (lf 3383707) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 139101174472877) (lf 66526426865689)) (node (node (lf 6493974569610265067656) (lf 141304359002337) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1450033) (lf 15033172002) (lf 1450033) (lf 1450033)) (lf 9445602264933595545776) (lf 123710025097375)) (node (node (lf 155035032076315) (lf 3522845) (lf 155035032076315) (lf 155035032076315)) (node (lf 103916265447573) (lf 900819985864507426) (lf 103916265447573) (lf 103916265447573)) (lf 7315496973) (lf 16712081641)) (node (node (lf 53328528777233) (lf 3539277) (lf 53328528777233) (lf 53328528777233)) (lf 136901614280857) (lf 123709085524113) (lf 9445818464107210014896))) (node (node (node (lf 42333143965709) (lf 141304224719069) (lf 42333143965709) (lf 42333143965709)) (node (lf 32438747504683) (lf 100067235512366) (lf 32438747504683) (lf 32438747504683)) (lf 35738356211743) (lf 119311307448473)) (node (node (lf 99516339658901) (lf 141303956119745) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695672337) (lf 1080943082922590224) (lf 62125695672337) (lf 62125695672337)) (lf 14295867589) (lf 123710025212121)) (node (node (lf 88521223397525) (lf 3457325) (lf 88521223397525) (lf 88521223397525)) (node (lf 101717107859607) (lf 1144050653250650146) (lf 101717107859607) (lf 101717107859607)) (lf 6375989319) (lf 1639378441600868396)) (node (node (lf 88521223381137) (lf 3490135) (lf 88521223381137) (lf 88521223381137)) (lf 103916399648923) (lf 6241820693) (lf 16712114389))) (node (node (node (lf 918828892453732493) (lf 140204578889951) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90673421238059478307651596) (lf 13825261646) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 106115691372719) (lf 12839492374438441812044)) (node (node (lf 1252047979033116695) (lf 3178761) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 106114751766697) (lf 774706000279388190) (lf 106114751766697) (lf 106114751766697)) (lf 57729259986953) (lf 1941737)) (node (node (lf 52231030431771) (lf 3522869) (lf 52231030431771) (lf 52231030431771)) (lf 66524279136309) (lf 16040714383) (lf 62129856897103)) (node (node (lf 319523) (lf 3178861) (lf 319523) (lf 319523)) (lf 35738222026781) (lf 7986683991) (lf 69826975162423)))) (node (node (node (node (lf 1220749) (lf 141303956299961) (lf 1220749) (lf 1220749)) (node (lf 56628003282983) (lf 3506553) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187757) (lf 1777753)) (node (node (lf 82209907356971112272592904) (lf 70926889590881) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 131403519221903) (lf 11274616866) (lf 131403519221903) (lf 131403519221903)) (lf 96718788228420168508112928) (lf 53332690001951)) (node (node (lf 119309428072601) (lf 3408153) (lf 119309428072601) (lf 119309428072601)) (node (lf 12483739827) (lf 1116987273641295906) (lf 12483739827) (lf 12483739827)) (lf 1695949) (lf 108203214782563847118569510)) (node (node (lf 35736342749213) (lf 3260743) (lf 35736342749213) (lf 35736342749213)) (lf 136901614297269) (lf 132505178595529) (lf 111225898279995991999184944))) (node (node (node (lf 10268844169) (lf 207816154374202) (lf 10268844169) (lf 10268844169)) (node (lf 89464347826477860678565896) (lf 9664512016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 139100905971869) (lf 66526426767385)) (node (node (lf 7674638256168252850312) (lf 141304358969537) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 62125695688749) (lf 16912449570) (lf 62125695688749) (lf 62125695688749)) (lf 9445602263833815416992) (lf 140202699514015)) (node (node (lf 12483543195) (lf 3178789) (lf 12483543195) (lf 12483543195)) (node (lf 6936804533563976614036) (lf 1080969471201902626) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15906513101) (lf 16712016041)) (node (node (lf 53330676293657) (lf 3539279) (lf 53330676293657) (lf 53330676293657)) (lf 136901614182553) (lf 8855446076609772716176) (lf 9445818463007429755056))) (node (node (node (lf 1207006483456327693) (lf 139104127525053) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12483657899) (lf 131953475846196) (lf 12483657899) (lf 12483657899)) (lf 69823350956063) (lf 9150593986187708924056)) (node (node (lf 117110136316053) (lf 9482770506746634698944) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446929) (lf 864774695634092056) (lf 62126769446929) (lf 62126769446929)) (lf 1630279) (lf 123709890961569)) (node (node (lf 121506840682637) (lf 3408175) (lf 121506840682637) (lf 121506840682637)) (lf 135801968418983) (lf 6375989263) (lf 16175177933)) (node (node (lf 123705863938193) (lf 3211615) (lf 123705863938193) (lf 123705863938193)) (lf 138001394393243) (lf 102762974726248130400518164) (lf 16980549813))) (node (node (node (lf 43433863553039) (lf 9445881521099733975230) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915728511117) (lf 139652204838996) (lf 103915728511117) (lf 103915728511117)) (lf 140200686117039) (lf 123709890928797)) (node (node (lf 118209782210711) (lf 3244301) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607917) (lf 774711497837576226) (lf 132504104607917) (lf 132504104607917)) (lf 99135754527527676485877828) (lf 2007277)) (node (node (lf 86440483642843358226989070) (lf 3506487) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 31339772715033) (lf 62127843434569) (lf 62129856700463)) (node (node (lf 29140078370853) (lf 3285391) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 6376054807) (lf 140204444672183)))) (node (node (node (node (lf 1613973) (lf 141303956185305) (lf 1613973) (lf 1613973)) (node (lf 10847144912192706764834) (lf 3244411) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 103916399665309) (lf 66526426882121)) (node (node (lf 82209907429036952849055752) (lf 70926889394241) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 105015105904783) (lf 12214255650) (lf 105015105904783) (lf 105015105904783)) (lf 141300197728441) (lf 52232641437727)) (node (node (lf 7969822190145161576596) (lf 3522841) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 64324987297813) (lf 1080959575597105186) (lf 64324987297813) (lf 64324987297813)) (lf 6241787981) (lf 62129454243881)) (node (node (lf 53328528793625) (lf 3457353) (lf 53328528793625) (lf 53328528793625)) (lf 101717107875993) (lf 132505178595473) (lf 111225898279994892218925104))) (node (node (node (lf 13490135177) (lf 17047707834) (lf 13490135177) (lf 13490135177)) (node (lf 128105521160329) (lf 10469818396) (lf 128105521160329) (lf 128105521160329)) (lf 9298023808194401632412) (lf 123709622509721)) (node (node (lf 46731190542357) (lf 141304224751857) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622097) (lf 756683904920076304) (lf 35737416622097) (lf 35737416622097)) (lf 178126521434181) (lf 1843297)) (node (node (lf 33537319477269) (lf 3424553) (lf 33537319477269) (lf 33537319477269)) (node (lf 9002857885867424645268) (lf 1008916274136809506) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15906611405) (lf 132506789159081)) (node (node (lf 106113677910173) (lf 3293523) (lf 106113677910173) (lf 106113677910173)) (lf 9150418326558640242840) (lf 1753300) (lf 66528305913909))) (node (node (node (lf 11611021453) (lf 9335178535360133824700) (lf 11611021453) (lf 11611021453)) (node (lf 33538393350157) (lf 12214648886) (lf 33538393350157) (lf 33538393350157)) (lf 69823216705583) (lf 53332555767837)) (node (node (lf 954862087519273109) (lf 3227907) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 97318524526737) (lf 783712100156719132) (lf 97318524526737) (lf 97318524526737)) (lf 56630687948871) (lf 141302345375905)) (node (node (lf 8117288054694580748428) (lf 3522863) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 7010591510958326464662) (lf 14966989007) (lf 132507057627309)) (node (node (lf 123708011454617) (lf 3440993) (lf 123708011454617) (lf 123708011454617)) (lf 138001260044443) (lf 14564368533) (lf 2023543))) (node (node (node (lf 1216014783430770703) (lf 2105473) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 6936768500368374268044) (lf 139652339056726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 140200551833775) (lf 139103053717709)) (node (node (lf 31337759285257) (lf 3408145) (lf 31337759285257) (lf 31337759285257)) (node (lf 132503030800529) (lf 900812289282998306) (lf 132503030800529) (lf 132503030800529)) (lf 99135754527527676485877768) (lf 2007205)) (node (node (lf 122608365609119) (lf 3375425) (lf 122608365609119) (lf 122608365609119)) (lf 35737953542169) (lf 62127843434513) (lf 13503584177088541343790)) (node (node (lf 99517413531813) (lf 3457393) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977645) (lf 103367511432038939215052822) (lf 139654554370230)))) (node (node (node (node (lf 22541666230281) (lf 9445854497302812360888) (lf 22541666230281) (lf 22541666230281)) (node (lf 12215238823) (lf 3441021) (lf 12215238823) (lf 12215238823)) (lf 106115557138605) (lf 66526963769429)) (node (node (lf 114909770817677) (lf 70926084087873) (lf 114909770817677) (lf 114909770817677)) (node (lf 8781442908838841073806) (lf 13690830882) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 141300197695665) (lf 123710025162959)) (node (node (lf 1269787) (lf 3391773) (lf 1269787) (lf 1269787)) (node (lf 93091568025196665124454420) (lf 900818886352863266) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 7315497029) (lf 66528037642313)) (node (node (lf 18143888220177) (lf 3391821) (lf 18143888220177) (lf 18143888220177)) (lf 106115288703129) (lf 132506252353741) (lf 141303419314353))) (node (node (node (lf 110512261243017) (lf 114852675792889672121417788) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 11275124776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356244527) (lf 123709622493385)) (node (node (lf 1243039678521868309) (lf 141304224686273) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 26941055115281) (lf 864770297587580944) (lf 26941055115281) (lf 26941055115281)) (lf 13758963909) (lf 106390194929471084095537184)) (node (node (lf 85837127537679366701088780) (lf 3244331) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 93696104730989123407855654) (lf 1117015860944044066) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1695823) (lf 68727060930605)) (node (node (lf 123705863954585) (lf 3490133) (lf 123705863954585) (lf 123705863954585)) (lf 67624193450035) (lf 7852466261) (lf 1675407238955171892))) (node (node (node (lf 11611119757) (lf 69827243532351) (lf 11611119757) (lf 11611119757)) (node (lf 59927477723149) (lf 116561655005256) (lf 59927477723149) (lf 59927477723149)) (lf 106115691405495) (lf 68725718556749)) (node (node (lf 47832447000599) (lf 3482023) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849705) (lf 1080949679992356892) (lf 132503030849705) (lf 132503030849705)) (lf 13826064583) (lf 9445746397716005126304)) (node (node (lf 1302559) (lf 3391797) (lf 1302559) (lf 1302559)) (lf 1515577) (lf 16040714439) (lf 139104127393965)) (node (node (lf 8265006124671624773776) (lf 3539297) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9224227823600260169882) (lf 9003002018649834291348) (lf 66528440279127))) (node (node (node (lf 113811198828687) (lf 70927023841345) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707709976289488437388) (lf 16643981414) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 70922862583869) (lf 1135030266232471756)) (node (node (lf 84628054252200188107210772) (lf 3522833) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8855301943827497320592) (lf 1134999473395925026) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262142083443769540) (lf 7047274567)) (node (node (lf 8191075032088930599054) (lf 3506497) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 66524279119897) (lf 62128917192781) (lf 140203773255855)) (node (node (lf 12148088997) (lf 3178869) (lf 12148088997) (lf 12148088997)) (lf 68723839311917) (lf 14564384919) (lf 70926621122617))))) (node (node (node (node (node (lf 1220745) (lf 113643491687329514818043960) (lf 1220745) (lf 1220745)) (node (lf 1482917) (lf 3424633) (lf 1482917) (lf 1482917)) (lf 68723570745373) (lf 14430036119)) (node (node (lf 26939175854093) (lf 70927023743041) (lf 26939175854093) (lf 26939175854093)) (node (lf 91277957943850287122169894) (lf 10200825880) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 96718788228421268288241696) (lf 1826911)) (node (node (lf 101715631349911) (lf 3326229) (lf 101715631349911) (lf 101715631349911)) (node (lf 102816619602099) (lf 900814488306286626) (lf 102816619602099) (lf 102816619602099)) (lf 8560262142083443753096) (lf 7986798663)) (node (node (lf 1318945) (lf 3227973) (lf 1318945) (lf 1318945)) (lf 106115288719541) (lf 62127843385361) (lf 62129722695729))) (node (node (node (lf 1188989885655154697) (lf 2056315) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 89464347790445215167578120) (lf 3539327) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 139101174472861) (lf 66526963769417)) (node (node (lf 7674566190327676371080) (lf 141304359002305) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 26941189365801) (lf 835618) (lf 26941189365801) (lf 26941189365801)) (lf 9445602264933595545760) (lf 140202833862815)) (node (node (lf 102815008792731) (lf 3440927) (lf 102815008792731) (lf 102815008792731)) (node (lf 134702859493557) (lf 1008906378532012066) (lf 134702859493557) (lf 134702859493557)) (lf 100344827939109294114897932) (lf 16175145161)) (node (node (lf 53330676293661) (lf 3359055) (lf 53330676293661) (lf 53330676293661)) (lf 106115288604825) (lf 132505178546321) (lf 8892402629997261095088))) (node (node (node (lf 42334217707533) (lf 141304224719037) (lf 42334217707533) (lf 42334217707533)) (node (lf 1342104577746755618) (lf 11677777966) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 69823350956087) (lf 136903762026649)) (node (node (lf 117108525703317) (lf 141303419248833) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416572945) (lf 1116971880478425104) (lf 35737416572945) (lf 35737416572945)) (lf 14295867589) (lf 123710025212065)) (node (node (lf 121506840682651) (lf 3506477) (lf 121506840682651) (lf 121506840682651)) (lf 135802102669479) (lf 7449731143) (lf 1639371844329504812)) (node (node (lf 106113677893785) (lf 3211609) (lf 106113677893785) (lf 106113677893785)) (lf 138001394393267) (lf 7852433477) (lf 16712114357))) (node (node (node (lf 1171471) (lf 140204578824415) (lf 1171471) (lf 1171471)) (node (lf 90673421238057828838834188) (lf 123159530176596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 106115691372703) (lf 12839492372788570325020)) (node (node (lf 100615985504407) (lf 3227913) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318390276241) (lf 783713199668346910) (lf 97318390276241) (lf 97318390276241)) (lf 57729259970569) (lf 2007273)) (node (node (lf 34636696838159) (lf 3359031) (lf 34636696838159) (lf 34636696838159)) (lf 35737953558569) (lf 8781650092566125265038) (lf 62129856897071)) (node (node (lf 352291) (lf 3309933) (lf 352291) (lf 352291)) (lf 68723839311931) (lf 5973401623) (lf 69826975031351)))) (node (node (node (node (lf 1351821) (lf 136905775456441) (lf 1351821) (lf 1351821)) (node (lf 56628540153895) (lf 3539321) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187741) (lf 53332287348809)) (node (node (lf 82209907429028706310520840) (lf 70926889590849) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 105015105904807) (lf 11543085090) (lf 105015105904807) (lf 105015105904807)) (lf 106115691389105) (lf 69825498701903)) (node (node (lf 119309428007049) (lf 3424537) (lf 119309428007049) (lf 119309428007049)) (node (lf 1482805) (lf 1135001672419213346) (lf 1482805) (lf 1482805)) (lf 1687756) (lf 1908841)) (node (node (lf 53328528793629) (lf 3375433) (lf 53328528793629) (lf 53328528793629)) (lf 106115288719529) (lf 114912858284177) (lf 111225344864161882050265136))) (node (node (node (lf 11342585993) (lf 140204713140411) (lf 11342585993) (lf 11342585993)) (node (lf 101716705222793) (lf 116558433779736) (lf 101716705222793) (lf 101716705222793)) (lf 139100905906333) (lf 103972048137830297584173080)) (node (node (lf 7674638256168252833928) (lf 141304358904033) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416622121) (lf 17046683682) (lf 35737416622121) (lf 35737416622121)) (lf 1613893) (lf 1008928926440472734)) (node (node (lf 1286173) (lf 3211559) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759972) (lf 1116998268757737506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14027432077) (lf 15638012073)) (node (node (lf 53330676293649) (lf 3162451) (lf 53330676293649) (lf 53330676293649)) (lf 7084382990303170461848) (lf 712789) (lf 2007157))) (node (node (node (lf 1207006484530069517) (lf 9445872513900345131228) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12483674283) (lf 138550545711156) (lf 12483674283) (lf 12483674283)) (lf 34638576148527) (lf 1810525)) (node (node (lf 12147990677) (lf 9482761497348356702400) (lf 12147990677) (lf 12147990677)) (node (lf 91880723694654925561987088) (lf 711654505313452060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 47834058006599) (lf 141302345474209)) (node (node (lf 121508719763613) (lf 3440943) (lf 121508719763613) (lf 121508719763613)) (lf 135801968418967) (lf 7449731087) (lf 16175177901)) (node (node (lf 123708011454621) (lf 3318163) (lf 123708011454621) (lf 123708011454621)) (lf 138001528610971) (lf 14832836821) (lf 139104664330421))) (node (node (node (lf 43433863667727) (lf 9445881521099197104318) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812916909) (lf 123159664394326) (lf 130304812916909) (lf 130304812916909)) (lf 140200686117023) (lf 139103322218701)) (node (node (lf 117659959230615) (lf 3326221) (lf 117659959230615) (lf 117659959230615)) (node (lf 132503030833297) (lf 783718697226534946) (lf 132503030833297) (lf 132503030833297)) (lf 99135164195684672269221896) (lf 1941701)) (node (node (lf 86441664234464075638292494) (lf 3440955) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 66524279136297) (lf 44535523123217) (lf 69826438291535)) (node (node (lf 1315075283132653602) (lf 3375473) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 33539064438813) (lf 7986667591) (lf 136905775308983)))) (node (node (node (node (lf 1613989) (lf 141303956185273) (lf 1613989) (lf 1613989)) (node (lf 100617059377319) (lf 3309947) (lf 100617059377319) (lf 100617059377319)) (lf 103916399599773) (lf 48934106505241)) (node (node (lf 97316511015049) (lf 70926621089889) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403384971407) (lf 12482723874) (lf 131403384971407) (lf 131403384971407)) (lf 106115557105825) (lf 69825364353055)) (node (node (lf 7969822186296669536392) (lf 3162395) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93089501971846011145191444) (lf 1116988373152940066) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7315529805) (lf 66527500755017)) (node (node (lf 35736342749201) (lf 3490121) (lf 35736342749201) (lf 35736342749201)) (lf 136901614297257) (lf 123709085556937) (lf 132507192074417))) (node (node (node (lf 13490266249) (lf 2072701) (lf 13490266249) (lf 13490266249)) (node (lf 6789194545579406164104) (lf 116558836432926) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9298023808193998979228) (lf 136903762043081)) (node (node (lf 46732801155093) (lf 141304224751841) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 783705503086952464) (lf 62126769446959) (lf 62126769446959)) (lf 178126521466949) (lf 70925010280481)) (node (node (lf 33537319477261) (lf 3457321) (lf 33537319477261) (lf 33537319477261)) (node (lf 1499191) (lf 1080973869248479266) (lf 1499191) (lf 1499191)) (lf 14832738445) (lf 1117024664621220008)) (node (node (lf 123705863954589) (lf 3391829) (lf 123705863954589) (lf 123705863954589)) (lf 9150449853405433495704) (lf 1744981) (lf 68727329169461))) (node (node (node (lf 13758505101) (lf 9445872510601273245884) (lf 13758505101) (lf 13758505101)) (node (lf 59927477755949) (lf 12483084346) (lf 59927477755949) (lf 59927477755949)) (lf 69823216672815) (lf 68725987057741)) (node (node (lf 1237015) (lf 3260675) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 810733698323595292) (lf 132503030849709) (lf 132503030849709)) (lf 1468220762757857351) (lf 9445746397716005191888)) (node (node (lf 8117414157133615939724) (lf 3309873) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9076653869361651925142) (lf 16040730831) (lf 16980484301)) (node (node (lf 123708011454609) (lf 3473761) (lf 123708011454609) (lf 123708011454609)) (lf 7010609527555859234970) (lf 16443482325) (lf 69827109511271))) (node (node (node (lf 96217938927759) (lf 70927023841401) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709976289488486564) (lf 15033221216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 140200551833759) (lf 121510330736797)) (node (node (lf 31338296188937) (lf 3440913) (lf 31338296188937) (lf 31338296188937)) (node (lf 132504104607889) (lf 1008898681950502946) (lf 132504104607889) (lf 132504104607889)) (lf 99135754527527676485861384) (lf 1099008067021340836)) (node (node (lf 87421577519247) (lf 3408193) (lf 87421577519247) (lf 87421577519247)) (lf 66524816023605) (lf 53331750395977) (lf 140203907735759)) (node (node (lf 11611218085) (lf 3482023) (lf 11611218085) (lf 11611218085)) (lf 35738221977629) (lf 14967054551) (lf 2039929)))) (node (node (node (node (lf 40133852274697) (lf 9445854497302812229816) (lf 40133852274697) (lf 40133852274697)) (node (lf 1384489) (lf 3506557) (lf 1384489) (lf 1384489)) (lf 106115557138589) (lf 53332287332377)) (node (node (lf 114910844559501) (lf 116061638510497148122693696) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781505959783715651726) (lf 13825064994) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 141300197695649) (lf 140202833862871)) (node (node (lf 32437673631771) (lf 3440925) (lf 32437673631771) (lf 32437673631771)) (node (lf 93091568025198314593222676) (lf 1008905279020367906) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 5167947789) (lf 66528037642281)) (node (node (lf 35736342732825) (lf 3440973) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184565) (lf 123709085556881) (lf 132506789224625))) (node (node (node (lf 900812294652559497) (lf 114852565098911132447113276) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8560118009301034123400) (lf 100067101294636) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356244511) (lf 136904298930389)) (node (node (lf 1243039680132481045) (lf 141304224555201) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 62125695672361) (lf 900799095143415824) (lf 62125695672361) (lf 62125695672361)) (lf 14295834821) (lf 106390194929471084095471648)) (node (node (lf 85837127663781805736280084) (lf 3375405) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 93696104703966975552176150) (lf 1144037459110920226) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6376005711) (lf 62129722466349)) (node (node (lf 106113677910161) (lf 3539285) (lf 106113677910161) (lf 106113677910161)) (lf 67624193450011) (lf 5973385237) (lf 16980582645))) (node (node (node (lf 13758603405) (lf 115457138711704186634747998) (lf 13758603405) (lf 13758603405)) (node (lf 90671650296583557193433100) (lf 117661166649416) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 106115691405487) (lf 51132995575837)) (node (node (lf 47832447049751) (lf 3514795) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751783057) (lf 1116978477548191772) (lf 106114751783057) (lf 106114751783057)) (lf 14362935495) (lf 9445746397715736690848)) (node (node (lf 18144022421519) (lf 3424565) (lf 18144022421519) (lf 18144022421519)) (lf 35737953558581) (lf 13893165199) (lf 1135039063399170220)) (node (node (lf 8265006124671624741008) (lf 3359079) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1548349) (lf 1761367) (lf 66528440279095))) (node (node (node (lf 113260302041231) (lf 70927023808625) (lf 113260302041231) (lf 113260302041231)) (node (lf 1433647) (lf 16912449638) (lf 1433647) (lf 1433647)) (lf 35737953509409) (lf 1008927826794610844)) (node (node (lf 84628054252196339615170568) (lf 3178773) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8855301943827497287824) (lf 1144006672784883746) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7969930299079227113608) (lf 7047274535)) (node (node (lf 8191210140627843104918) (lf 3522881) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35737953443865) (lf 53331750395921) (lf 139654084813006)) (node (node (lf 1384613) (lf 3342709) (lf 1384613) (lf 1384613)) (lf 68723839311901) (lf 14967038151) (lf 66528306077753))))) (node (node (node (node (node (lf 1351817) (lf 113643749955258445145505848) (lf 1351817) (lf 1351817)) (node (lf 1368103) (lf 3449251) (lf 1368103) (lf 1368103)) (lf 95509714816837451367415836) (lf 16577650839)) (node (node (lf 26940249612303) (lf 70927023611969) (lf 26940249612303) (lf 26940249612303)) (node (lf 91277957880799342247591950) (lf 10469261340) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 96718788228421268288176160) (lf 53332690001999)) (node (node (lf 101715631349909) (lf 3211543) (lf 101715631349909) (lf 101715631349909)) (node (lf 12215287987) (lf 1008900880973791266) (lf 12215287987) (lf 12215287987)) (lf 647245) (lf 7986798631)) (node (node (lf 18144022470681) (lf 3260741) (lf 18144022470681) (lf 18144022470681)) (lf 101717107974313) (lf 62128917192721) (lf 70926084186161))) (node (node (node (lf 1188989886728896521) (lf 69827377979451) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 89464347826474012186542088) (lf 3178881) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 103915996946589) (lf 53332287234073)) (node (node (lf 7674638247921714299016) (lf 141304358969585) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737416622125) (lf 16107044898) (lf 35737416622125) (lf 35737416622125)) (lf 9445602264933595480224) (lf 122609976598687)) (node (node (lf 10604478619) (lf 3490079) (lf 10604478619) (lf 10604478619)) (node (lf 134702591025301) (lf 1080963973643681826) (lf 134702591025301) (lf 134702591025301)) (lf 14027432133) (lf 16175145129)) (node (node (lf 35736342700049) (lf 3457359) (lf 35736342700049) (lf 35736342700049)) (lf 136902151184553) (lf 132506252353681) (lf 9445818464107209818288))) (node (node (node (lf 42334217805837) (lf 141304224653533) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 131953073193006) (lf 102816082665643) (lf 102816082665643)) (lf 35738356146207) (lf 136904298930329)) (node (node (lf 12147957909) (lf 9482770506747171700928) (lf 12147957909) (lf 12147957909)) (node (lf 62126769446953) (lf 1134986279256342544) (lf 62126769446953) (lf 62126769446953)) (lf 1679557) (lf 141302345490593)) (node (node (lf 103914654638229) (lf 3522861) (lf 103914654638229) (lf 103914654638229)) (lf 105015642841255) (lf 5302181903) (lf 1639378441399271468)) (node (node (lf 123705863938201) (lf 3178845) (lf 123705863938201) (lf 123705863938201)) (lf 103916399583387) (lf 5704818709) (lf 136905641074869))) (node (node (node (lf 25840603766799) (lf 140203773386943) (lf 25840603766799) (lf 25840603766799)) (node (lf 90673421238059478307602444) (lf 14227914836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 140200686117047) (lf 123709890928845)) (node (node (lf 118208171548823) (lf 3178765) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 864777994168975390) (lf 132503030833321) (lf 132503030833321)) (lf 57729796874249) (lf 1908933)) (node (node (lf 52228882882575) (lf 3424567) (lf 52228882882575) (lf 52228882882575)) (lf 35737953558553) (lf 1712209) (lf 69826572574799)) (node (node (lf 417827) (lf 3342701) (lf 417827) (lf 417827)) (lf 33539064504365) (lf 6376054855) (lf 65427854778423)))) (node (node (node (node (lf 1613965) (lf 141303956283577) (lf 1613965) (lf 1613965)) (node (lf 56628540203047) (lf 3187075) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472891) (lf 66526963769431)) (node (node (lf 82209907429036952849072140) (lf 70926889525345) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 96218744414351) (lf 11677319202) (lf 96218744414351) (lf 96218744414351)) (lf 106115691389089) (lf 53332689936415)) (node (node (lf 6789122479188201341064) (lf 3473689) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 64325524332597) (lf 864786790262095906) (lf 64325524332597) (lf 64325524332597)) (lf 1679437) (lf 66528037642343)) (node (node (lf 18144022437905) (lf 3408201) (lf 18144022437905) (lf 18144022437905)) (lf 106115288719513) (lf 132506252353743) (lf 111225898279995991998988336))) (node (node (node (lf 13490069641) (lf 17047716091) (lf 13490069641) (lf 13490069641)) (node (lf 128105521225897) (lf 10201382936) (lf 128105521225897) (lf 128105521225897)) (lf 7084401006900703232156) (lf 123709622509769)) (node (node (lf 1220629) (lf 141304358904001) (lf 1220629) (lf 1220629)) (node (lf 26941189333009) (lf 702640708988928016) (lf 26941189333009) (lf 26941189333009)) (lf 46734412161093) (lf 1144037465621446814)) (node (node (lf 15944730714125) (lf 3375401) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002839869819446395028) (lf 1135012667535654946) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14832738501) (lf 136905372803273)) (node (node (lf 88521357631641) (lf 3227987) (lf 88521357631641) (lf 88521357631641)) (lf 9150449853405433594024) (lf 22683500628) (lf 68727597867093))) (node (node (node (lf 1207006484530167821) (lf 9445872513900345131196) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (lf 34638576148511) (lf 53332555767885)) (node (node (lf 14295474325) (lf 3162371) (lf 14295474325) (lf 14295474325)) (node (lf 97318524526761) (lf 756690501989842972) (lf 97318524526761) (lf 97318524526761)) (lf 56630151028807) (lf 141302345441489)) (node (node (lf 121508719730829) (lf 3457327) (lf 121508719730829) (lf 121508719730829)) (lf 135802505322663) (lf 100949364644900102929432590) (lf 139104396091597)) (node (node (lf 106113677861009) (lf 3375457) (lf 106113677861009) (lf 106113677861009)) (lf 102816351084699) (lf 14564368581) (lf 16443416757))) (node (node (node (lf 1215997190170869775) (lf 9445881518900173848766) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 130304007577741) (lf 14362132566) (lf 130304007577741) (lf 130304007577741)) (lf 140200551866527) (lf 123709890863261)) (node (node (lf 117659959279767) (lf 3211535) (lf 117659959279767) (lf 117659959279767)) (node (lf 106114751733905) (lf 810740295393411106) (lf 106114751733905) (lf 106114751733905)) (lf 99135754491495030974873608) (lf 1941669)) (node (node (lf 86441664369572614550798358) (lf 3178813) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524279136281) (lf 62128917192783) (lf 69826438291503)) (node (node (lf 1315079681179164706) (lf 3408241) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 68723570860077) (lf 5839052823) (lf 140204310192311)))) (node (node (node (node (lf 882795696851353736) (lf 141303956054201) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 11678318759) (lf 3391869) (lf 11678318759) (lf 11678318759)) (lf 139100906021037) (lf 66526426882073)) (node (node (lf 97317584773263) (lf 70926621089857) (lf 97317584773263) (lf 97317584773263)) (node (lf 131403384938639) (lf 12885426210) (lf 131403384938639) (lf 131403384938639)) (lf 141300197728417) (lf 12913288357932668928030)) (node (node (lf 7969822190145161576584) (lf 3244315) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 93091568025198314593337380) (lf 1144009971319816226) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5436448781) (lf 66527500754985)) (node (node (lf 53328528793617) (lf 3162443) (lf 53328528793617) (lf 53328528793617)) (lf 136901614297241) (lf 132505178579145) (lf 141303419363505))) (node (node (node (lf 92919001391241) (lf 68727732019293) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034123428) (lf 10604036126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1564735) (lf 119311441666201)) (node (node (lf 46732801187861) (lf 141304224751809) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695688721) (lf 810727101253828624) (lf 62125695688721) (lf 62125695688721)) (lf 117111747322053) (lf 106390194929471084095537232)) (node (node (lf 51131384602653) (lf 3506473) (lf 51131384602653) (lf 51131384602653)) (node (lf 65425170161687) (lf 1117002666804314146) (lf 65425170161687) (lf 65425170161687)) (lf 15906480269) (lf 1941613)) (node (node (lf 88521357598865) (lf 3424597) (lf 88521357598865) (lf 88521357598865)) (lf 9150449853405299277976) (lf 6241853525) (lf 1675407239156768820))) (node (node (node (lf 112710479126669) (lf 2089087) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416781) (lf 138550948364346) (lf 59926672416781) (lf 59926672416781)) (lf 69823216672799) (lf 53332555702301)) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783081) (lf 864776894657347612) (lf 106114751783081) (lf 106114751783081)) (lf 1468229559387799623) (lf 8302034753247350751392)) (node (node (lf 8117414155484147122316) (lf 3277107) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9076653869361651826838) (lf 14027448463) (lf 16980484269)) (node (node (lf 7084274890716363292816) (lf 3490145) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9224227824150620029082) (lf 14832803989) (lf 69827109511255))) (node (node (node (lf 113810124972175) (lf 70927023841393) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707655931444491223180) (lf 139653010145376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 140200551768223) (lf 139103053717661)) (node (node (lf 84626873552489231146975240) (lf 3457297) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7084346957107568115856) (lf 1080956277062172706) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119311039013001) (lf 7449944167)) (node (node (lf 122606218043535) (lf 3440961) (lf 122606218043535) (lf 122606218043535)) (lf 31339638497305) (lf 62127843418185) (lf 140203907735727)) (node (node (lf 11611218085) (lf 3506545) (lf 11611218085) (lf 11611218085)) (lf 68723839311925) (lf 14564384967) (lf 66528440393833)))) (node (node (node (node (lf 40134926016521) (lf 9187586568371679461560) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061833) (lf 3539325) (lf 31339370061833) (lf 31339370061833)) (lf 139101174472885) (lf 66526426865737)) (node (node (lf 97317584773257) (lf 141304359002361) (lf 97317584773257) (lf 97317584773257)) (node (lf 8781505959783715618958) (lf 14227767330) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 141300197630113) (lf 123710025162911)) (node (node (lf 155033153011739) (lf 3473693) (lf 155033153011739) (lf 155033153011739)) (node (lf 103916265447603) (lf 1144013269854748706) (lf 103916265447603) (lf 103916265447603)) (lf 7315628109) (lf 62129453998121)) (node (node (lf 53328528777241) (lf 3457357) (lf 53328528777241) (lf 53328528777241)) (lf 101716973658265) (lf 132505178579089) (lf 141303419117745))) (node (node (node (lf 1155085) (lf 114852675792886373586534460) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034107016) (lf 117659287601196) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823350956091) (lf 123709622493337)) (node (node (lf 1243039680132513813) (lf 141303956250849) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 35737416605713) (lf 1008885487810920464) (lf 35737416605713) (lf 35737416605713)) (lf 14295834821) (lf 106390194929471083827036192)) (node (node (lf 85837127663781805736280076) (lf 3391789) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 135802102669491) (lf 1117024657037197346) (lf 135802102669491) (lf 135802102669491)) (lf 7449747535) (lf 68726792233005)) (node (node (lf 123705863954577) (lf 3359063) (lf 123705863954577) (lf 123705863954577)) (lf 94902964506261946789871642) (lf 6241820741) (lf 139104933028053))) (node (node (node (lf 13758734477) (lf 115457138711701987074490430) (lf 13758734477) (lf 13758734477)) (node (lf 90673421238059478307651620) (lf 13422608456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 106115691405471) (lf 68725718556701)) (node (node (lf 1252030385236410391) (lf 3547567) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 132504104607919) (lf 1134992876326109212) (lf 132504104607919) (lf 132504104607919)) (lf 14362984647) (lf 9445746396616225063072)) (node (node (lf 52229017165847) (lf 3473717) (lf 52229017165847) (lf 52229017165847)) (lf 31339772813353) (lf 16040845519) (lf 1957999)) (node (node (lf 8265006124671490523280) (lf 3457383) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738222026805) (lf 6376071255) (lf 66528440148023))) (node (node (node (lf 113261375783055) (lf 70927023808609) (lf 113261375783055) (lf 113261375783055)) (node (lf 26941189316623) (lf 17046683750) (lf 26941189316623) (lf 26941189316623)) (lf 70922862469153) (lf 1135030266232471708)) (node (node (lf 84628054252200188107210760) (lf 3227925) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855301943827363070096) (lf 783720896249823266) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560226109437932765320) (lf 7986864231)) (node (node (lf 8191210140627843104910) (lf 3547567) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 66524816023593) (lf 62127843418129) (lf 131957436039342)) (node (node (lf 12148121765) (lf 3252619) (lf 12148121765) (lf 12148121765)) (lf 33538661785629) (lf 16577716439) (lf 113643749955258445950943320))))))
set_option maxRecDepth 524288 in
private def p49913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x352e1658d4a9a9b1f741b488009a971c3c3b185731a1620026a4c7170fba08344008d47974e08a249ac9f51269238647089dd0e15351645886a10db934c63858d310f11350e2b787631a65350628a87909a7f231436f4d3d8ec234ca47cc44306d2122246ec8f90456237449b4d3b9432285a69cc35b09112f8e5f189a49a6f003c27e4d358b2a16242864d338e161e44698cbe313b934be1148d2d8e1624bc51189dc96ff122c5bf82289a5707d411f4d2996da024a693c5951a4b19bc36f4d2390be25ce51089729a4316342cc850c9a3f25944974d1d8b22167428649b5926626d41334d1b821e174c08b4d198e9a1e9268bc8070bd21afa68ac6ab0ef61592689c1bd19e134461d081f3047d343e45588229a1b11b42544d0b9412342662987909a0f0bd42cf80ac9a0b17e44374d03996220225f0c3ab17c134063e2882299ff1c1c4034cfd8cde14e267dc05905ca029a67cc3f304b933de5ab84ea91b3236448640cb995a032a67ac8bb0f5533ce5c786be99e30bd42c980aa99df1eb43ff4cd980aa073c66c4ced87560452675c0c1178133a605280ad05c20202673c66f17b1339639b853899c703a408a4ce18cde056266fc0c7066533765cb880899b7118c1ab4cd9814a02b416e808099af24fc1304cd5916e334e3de882299a319c40ac4ccf819203a42d94cb785de0e940e78cb7047d333651189ce9997158436e4cc984c2331e3c9893f927e331650c89ee99870fe4660c48b1706097265fc1ff002d281646c8a04997b183c35f4cbb918a1b724b2ca2312c932e6622892e92932524511893c940b28144044cb7801a2fba65ac95d136b281c4a0492791ba249a46bc8d7136a172a659c0ab0a5a028a658c8df141932be3388854995b18e4655c6450b6532a62238282994f13fc28285f709bd329625d8504924323744904ca385e61eaa650c2d9042a08e264fc05503a216740564c9d8f6616fc64dc809184a1b0264ccc6d0f25325e10a8234992b030400b4c93884a0562648c91113b2282a647c0550b3a32360ea8c8b85de02b2644c8f913b227da643cc1b090932163e185b298f716440e88c7a92cf281c4b34c83847e320611c8c7f871a086a63ec59103aa31ee03c80aa98b3014c62c4c0391f2300c2434c7991ba23e263bc0c718eb0ccc639c32f08120c2a638c9f90f2131be2608c6898db2fc44f84c6b850e31144784c698a0215442824c6791322022632c72b047d318e3c88c6198a625e262fc72d09fd317600b84210836034a62dc5930e9a014c61c4c5980f2029a62bc6c10f2631564ea8c5393ea27ca628c2ef071a08d2627cb651405313630d88950d8217044044c4b884209ea624c82d10a5311e4bc8283129f236c4a74c4594462522621c1cf071e043a512c8df144930f60e78c3c9883073c5e54c3f9132111c2444c3d871e045a61dc8890f5e2022613c581112a309c35f4c39814e158c3d24c358b02225461a88070dfe1c143c88c37932213aa61aca051412236446d89f113261e4438084ea9867194c618c809185f172c616ca03143226d2615c053002d30a634886be984f201c612cbf113a5308e50c8a029843102c1264c1f860a0caa60ec62f0c7616ca60dc8df12f9306644a8792982f18dc32185b2982b0e6c08c4c138f2627e646f89f89823288c5004c0f89fa1b9c2814c0d88360cca605c4df09f930263d98808980f110c602c89b0911300e46e897a98031f744034bff8c6618fc2d94bfd8b9220225fdc5bf09d52fe63608bf792f6275e4ec89d697eb1ef442a4bf3972e201a5f8ca0714092f1e4a78bc709112fbe051855701592fb61cd8beb823217ec0874bc983a22f225f0c1d1022d032e0658be097d3131c00b4be78f222f964a48be3944627b25f0c3a302312f7e07e8b4f969e24d25eec4fb0012140a4c8c99117b7281c4f84bd98396167436f4bd7836a1a9436c4bd58b2e12e427f4bd385e208f25e8c8b10d3a1b625e7c7cf03f60cca5e6c153083204aa5e5c6390752045a5e4c63f02212f1e4fa89788c7b18f431885b2978b18d432085b29787136431a84fa9783054c0ac840d02552efe50c895a977b1cac3e2881e97771674333863d0dbd2ee60458b6d09e52ede044854101252ed60e681589767199c31d85da97631a1c2b886bf16f202425d7c643006614125d6c1f9005a005a5d5c4cd0ada13aa5d4c807174f24d45d2c9f514112e8e1638b4a96a71d6c5a94ba1857e024c13388f3173f286449f4b9d937e17ca5cdc36917331f7c4034b9796fa28125cac8070be6280451189be972724dc5c8c9d913292d865b0885e971f237c4ed4b8d85ce07cc13d4b8b91421e8247bc9f511ed246e48d8a1913a12e2616d87a4970f0a9c1218b85890e2e0e49f8975943225d25c0c41f117621525bfc93316fb281c4bb4b7b8d822de647b89f513a92dde46e89d716eb1aec29e86c096e70dfc2454b7192ee122a5b7c74f05da2d4a5b6c99116d7281c47a4b6991ea2d9e503893296cb286448d4b6396ba1b025b0c9cf1443288c510494391b6250a48fc94313ea247a5afc6bb16bb243450389d296b706dc0404b5989ea2d5e4e98b55940e26425a9c05f03fe10a413d4b5193262d3e4fa890e85370a6c14f845d04952d361608b4b8f2614fc3c5424387c2090c12f4b49856a2d1e3b58790968b0b940fa805304f5) (q (ReplayFast.packedGroup 6 0x3ba43c4423d846a1ba411e4c6b98d602425fac755084a19e45fa499b8a4a1e4c662899a9dd327dc773cb9109e90186210806104f53b960f9841b04f53b8e4eb86c09dc3194c0a04edf85de2d1413b840b051e093276ec2f10e4e231411f86ef0f5530061b18c009db70e945f580110c721cac746823f04760b5c10d4ed98a1a3b2c2d94ed78d161ae276ac50d0b663b1c2ce863319b2039c72b849b022d3b4e21b8ed190e6129a767c49b091a21ba766c067011d3b2e31b8e869d9310845a24d0780aa341a763c59d00aa02b2762c8c51cb53b0e39c87929d83107475fc0cd02b13af646087a89b47368c41d4ebb874e12aa6c9c3991b253ae60488b790d71325e16b8c969d4f0b44753490d921a03fa75bc5210d713ad602180929d67102c12382729d631cb4652428b90de21ac1458831084a129a757c46d02fd3ab6234817e9d572e4c27a4ea988ba1282753c3a70e5634aa752c0c702313a8e172805301452d7e308868b16be03fa750c3f509093a7e5ae85de9d3b074408c4e9b928a3a6663c80929d2f13046534e959ace201a72fc8ad1cbd179608085e501ed3a4e0668e2e9d231a7c7274e8f8c0a12ec27e4e8d81d20e4c08b4e8b818e0442652c62f0b2a3292744c0eb06ad3a1e3928e829d0b01840ac4295852a080c13b4e838b2e3292740c389018e045273fc7ed1779276e2fb84fe91bf276c46f81009cfb02c409e4de3872a378a73dc1fd0de939e606980169cef02bc00b4e75884a19e40ac4e738b4e02a2738c753184139be3de86f49cdb1d6c29c4bd98cde2f64735c5f50db539a649a89d49ccf039c0dc8e429ccb191c36a4e6381ce38fa610c277184209ea63ac7c518e939863e283329c6f1a7c0e080eb1c6d397e3bb886c9cbb024428b80889cb71c9c3d54e59918a1eaa72bc69f03821b7272ac83b143f25fc50f4e538cda1d3c29c4e518cda1d5429c4e41836a3902727c66f036a1b5a726c69f036a1b62725c6dd1c061b62724c8c10f55391e3de88189c4f1fbc7134e458752230439188209c6718cc0e988b10d3a38cc5e84e438d5211b40c04e418c5e1654337869f0dad38fe31e869f0c1138f634e863d0c1138ee3938e3985e208da71bc465030138d63e286f49c6714a436e4e318c7a2082713c6331c4d38be02b866f03960562716c82d109d38ae2c186b89c531d6413d4e278d3a1822712c47503012576503895c9c47080c00b4e218c8e1b6270fc4651c3b03940be4e1b83ea37ea70cc4690941385e15b87690f21116e231845b04993856222835d0909384e2ba81a50bbd35666ac80929c2322fc39187aa9b371d5c6cd4e0f913606b4706c7930a46024a6e6c7191b992e765118b9c96b7029c5ad80ac9c17229c3bb87a29c130e84703c02d047d381620f83329c0714a42864c278c4a309a700c5dd0b6537fe01580c10221177e35e85df0d8137f627a85e109dd37ee39382e7047d37e6454886e9bef142c6fb86e114c537de2858a9c9beb0fe40a04d299a5213ca6f9c7cf0de937c62968527002d328e2cf8ca29bdf1e8c29587a89bdb13d45c982249bd72fdc2434de98c6e00cc08a4a199432266c2924de7818e379601881149bc71fb44104de18fda18e44104ddf8b6a16ca4dfc5f3137e1aea4e1c9c30be52d863448b610d7d37766d982209bb701dc6b440c3835e030a6eccb79012533362f986bf137f33344df4dd78ef214326eac0b10281374e28986be9ba301e46b44c1190fa1e225f1c06b056e153c5f1879093bb1c2c4038c1113b9373e2aa850c9b9b13442794dcb80f214326e4c229172613ca6e3c899100d2656114893713b226546e2c4f10a2213ca5d2c5f30e1627044fa89de93e727cc5d2880698af1ce432a8c569b8731543604d3d8fc234f26a9cd5309e52dfe1b883f516fd3706072810e9b7f0ae41fd848a8187030c087446f88de05fa6dbc2d91b6d36f62cb858b0a192e1e1f08b869b77014c0534db9835a0b1435f8bf70911321e0d283f5190e1afa6dbc0750145321e64389da9b6b2e0c1334db3969e04026d8c5530a1936be32b86c09b5b164c2cf850c9b572fdc2454da998da1e226d3c04104b90c0618083630fbe0c5c6d2c95b1005368e69d89d09b43360407e4d9f833e196435d4d9d88da21aa6cdc42304f52dae080890d81262dac486499f93aa236e29288db133d36664b289089b2f1b0448dc91b028136564e886c09b2707e411f4d91888212026c7c58f0b3614326c6c45f094d362e3af85649b13107c2554d8785de02aa5d3cba7044d361616e80751ad1360e28584bb194d360618e8d7f977e242a6bec18b1af70fd42454d7996a204026bbc02b18f5327e0158c9e9aeb359c279499393ea264a5becb7d0201237e46f89129ae7069c07f4d718712044a399c733006a1412488c9d9122134962cd8d249adf1b7c2a986d89adb22143b387909ad70adc03380909ad302a400180aa9acf2e944c94d6585e600b40564d37815602b42ae8d369ac7003c0524d6180a20292691c8850896348c2444d5f973e24c26aec4df09f52df62448b7d121925d641f89750915308e2a68790942f25d441f495b9846256a4bac975142d356e1c980ee9ab314944798a191335355e5108a0098370b4c0534bdb83d60fcc18e493397b624ca506ca0d1836122a6aac4ef1aa726443c84d51844e353e4ad8a191261) (ReplayFast.packedGroup 6 0x3f660d986751d093f5e3bb829c9fab10741994fd3857608aa68bcb551326274c5048d169fa33f3c4038913141603fc4eb85eb0d7d3f3e5c78cb11a2d07ce1cc81f318193f3644a86be9f970ccc198838506153f26049890d11f617ac6794fc7921a17bc6944fc580ae19d429c4fc38f7e21526c3c02d1b0d3f061ee848a9f7f1f342ed4fa58e463e927dec6e30a713eee21588549f73083469743c3878604a269fc59b1a7d237646e8092818b130c3e186450cea03142ed4e8588423a12631cc6309153ede31f81c7018a04627dac63d11860e9c7d9c7c310453ec63ac82e303ee01825accb590d713ebe2c181a90c4e2d647154fad9042174440d4fab874e31927d4c8c505d61d347d3c7250b421eaa48fc91f02813e9645f88229a831c4c1058765045224cc3c5cd410f1539ce17a8e729f4718f445f87231c223e743d082e10f013e863f78f9f88e621ba7cec69d115a1b727cdc7391112266a7c2c3fd1f093e662ff8f889f2f166c33688b913d52db65b6809292ff197c4bf4f959ace20227c9c623070604027c8c42310a93e0e2cd8f829f1f18f439484fa9f1b03f40c780e29f1718f446183910fda3e264108f878dca20727bdc8c50c7a39243918e4b05be3dec3d04f8385e23e0a7c2c65f02813e0e3a58ec49f031e4437f88069eff1d2c1738e5a9efb15dc7904cff99fe08a27bdc69d0f013de646c8bf117f93dde1788e5a9a030e746804f759186208a7b9c8730f213dc631089f49edf23142cd866f039a27aa7b6c7b31b293dae3c98f698dee1e3a7b3c3a51ecb1cb47754f1f8c323c7a7b1c7350de9267e449899e9ec328644f7878c9ebf1ca466a499f8d821cfc4cf4f5d9bc6086a7adc89b059637627accc13127126464c8878c9eaf19443d788d692ff1ebc1fe897e9b13073c1cd88bb1b113d5609481829ea70fec41d4f518f561e9445087809e9f253c4ea4b8788762e1a7a6c067055e02427a0c5290a5a21447a081569e9714b43d54f49973e09827a3cc9b1e8b19443d78d949e87082c1124f41905a04aa79fc42d04f539263918e4891bf237c35f4f3d81ce390a79dc7651e731cf43c64f2b8e52181c7958ef29e6f1d2437a4f35808a1cf46ac4f3391ee314c4e04f318756207a4e6c7bd13993cbe05b81409e5b1fa440e4f2b8de2207a794c41b04e53c9e36089d311b22fc479186f917f93c960fb8d9a97fb2ff40804f23820217244014f21895e27d264dc61b1935357e1118d5f04b93c7e3608b5713e926f61b589bc9e33109478c4c9b8b7e171464d4f1d8fd2206278dc2f51c913c6633c88549e2f1c544ea89d313262fc42758705100d3c5644c861b0b8617243608c2518cd3c4e0fd8e349e23109442a4b6d96da27d2787c873107d3c362e58a0b10093c2e17a81c901513c260598f031df53c1e6368800940b1ebc502497f92fe248c0a04f0583aa230c36f4f0391ae242a780c6231df53bfe505864d015e172a77ec155024a20ca77dc0b302013be638e88950f11304638e8c109cff16745ec4d9591ae3652735c37f18cd2fb60e28bec9c7b0e7c5f54e0f911a20225c6c7d5100d288e396803b0a01168e2d18a11805e13f2507c2bb0449281e2d0872509f527fe44b880893eb13d437d84ec93d739ac36f45a58e4a169427f49e189320cca4efc1ad058a024a4ecc35b047d273645988229387109c5c649c18596383a4dec20d045105ee073817a937717e43018500937318cc0748116936f119c34e89af8fde21ba4b8c911172203f42e384f4920b25c448248ed92e223b22d7c9cd0b5d240e4e689029233273448c400193d600024c3c9eb130d262e4f5898a934f27fc4d348d393fe234a4c2c9ff130923fe4ff88fe91cb27fc47248d1942223424c1ca11130523a650888e8934b283c4d248d5941e2352467ca0f119d2456507891492ff25fc4d749a192fe26824cbc97f132d26ce4ec89c28b9727642e5454f93b2153a292c9d90a491c2e4fa870a934727d44d149ab940e26aa4ceca2313391c2e4ef870a9363278438545f3938217ca2e5c9bb0b9526be4de85ca935b26e42e549ab936e172a2d7c9b30b5d26a64d885ae934f26bc2d749a5935a16ba2a7c9a90a9d268e4d3854e934326ac2a7499d934a153a292c9a10a4926664ce8524932f268c29245099332142246ac9970a11000646a800091a7234c00048d191a20002467c8cf00010a2e235828a9c270e2c73f429585aa0a5264ec5b919392d7e06c8b5e9a570b3c6954c578af6315a5f1c57317c5352e44b8d4a99b3142c66c4c358e2230d2616c623185934de32b8e12984f1c6c6134c3f8fd238f261cc02f1a6d301e0cc8c3e8b27164c61c4be18332301a5ecc1cb17b12f6e1b88bda806f00dc5f04cb7806e32da121c2a704853b961718ee4992f0e3464b4eb385a23aca729c59b1ca537fe0e18dfe9c4f03a47134e1f8372387a6c2c1bd1b09344e03b8d1298fb0b7463e4bd58e4a2f52647c02d191d2ef61d08bbc83df07840f7421183c60842109c1e3042507c60f081f083db07840f64bb3896e2eca5d7c4bf175d3bb626084df0a0130b63d9837b1dda30b44044ef797d618dc77a80130c0a13f264cc73d1932300277ac637022d37666ec86c09de717ec30285009de3202464881009ddf23044114eed8f6602d42e54ebb88423aea775c2e31a553ba674d8260998b))) (q (ReplayFast.packedGroup 6 0x78c0f0850d14c6143c2b5907118220d6c113893712222e4483784cd0a8a29bc3c687890b620a8c158887314ce35a45228bd90c4201d45198f99946e061c77d4c118e3e1b84531850d0a1e15ac8388c1114f618f47cc4c118ad61c7c37081e303c20e0c1138937172241bc2a2878d0f12304415182b110e629fc254846b14893e6668e88c31ff61b747cc85b2a0e31b840f181e113ee27c45c88b6720de089c266838306d629bc53d8f8b14a541be27984ef0c2a188425a8987135141b63a98e8aa0d718fc0648118931713d427786150c42135e26b898b135141a63388ebe852710dc149848507ba09ca833c2c703c6078444b871d12671e4c4998222a0cb3aac113506392ee257418a50618d9a14e282fc1e503c20fe412f505d912e0e04244505b8a16292a822c0210449095e4a08b67044904c6098852314961cdc68e803f01061b840f181e103ce3a2c5338a59098e07546478539147619bc3368a3314fa095c0268a4111da080c17489e704f6327c056874507ba106c5178019005e29240598a5f0f6a0c6c1bb871f1aa13dee49a822684af00fc2918a4b02621b8468e8737098e14e43368a7d0cde28cc52c8c8f147607547458a670b66142c0f281e303c2095c39d8a7905ea341c73988c51ef61eac3d38c9f003200bc0328a7b0e1a1d7c5178a5f0c3e0e0c1128937125e24446228efb050e061c5228d85146d235645e866d208904c62918a4b0e6e00fc0418131009a239c47588ed11ca279c3a2874711aa0a8c16382b51503347474586e1148a290451d8c9f03fa2d14263802d04ee14e400b80a7051e19bc06983230479235646a8a4b004b224468e86e11d1616cc2ee89a5004a24bc49a8c4512f2417482d90570d8a2a0282ecd1d0dc207440158c9f014a01948118a4105a62912811c1e503c6408a82dcd1d20b31b8426385390cde28cc8238cfb87fa122a012cd1d1d1616cc44886e103c2079c2638a410a72080c3378a3307fa1b140128a2f208e02cc245897712ba0c545249051147600b41728b4519f62eb4821827706460a3c11e50518dc2078c0f0822104460064010870d20a1009604186e103c607840788c9f05ca28ec11082230e3e0092362cd1d0dc20d6c82b8a2f03a21b1282bc6e107020dcc1be836714f6292451d8a530c7a384a362c50b0056327c31980a505a6045c07380808263148c525803f04ae04c449a86c5003200b482ac02b0d971b840f181e1147628bc1be82208d8b24d44a787371a3a1b8426385390cda29f439d8a79209e0d6c36281d10d9628bc1c0837314f629243e28fa4a09f347426385390a161b845318e8b0b66078c0f0904f015a3e8c1798a7b1476088c829c70d0e4241466c18a5ea09f347437081e303c206fc366904f209a291417087ab1cb61c341118a3aa09b07940f18a61888e01b41414a4b8dc22982098c7371a3a00fc37081311d1616cc36281d1098e28bc29c838106e60df41b386cb14f6292451d8e1314a51b1668e87371d1616cc28586e1098e14e43368a7d0e7629e47d18a7b06ea0dfc1c08a49147640ac51741318a1625e44af825704b61cdc68e803f0262120c2408873030a4114333866f0cda292c2d9413192f2095c12d8d1d007e1b8421b8131030a06fc245904f088e112c53f87370d8a4132827c6e1146d413639b8e8b0b6621cc37086c90cda41243f4886f14fa291439d877714f13a2e26286670a711b16362869d0a72293626285b2826325e44af825704b600fc526887309161cdc68e803f02621b2626385388263096c37081e103ce199c33786c90b66411c0158a33031604c451b831501ce3a2c5244a4d8a1625e44af87371a3a4114333866f0cda16cc526848b209218f4725869d20971b8453e887b14fd41263708a7d111a29ea526c5b31a3a292e82386331c961a7c30081e103ce00ac6748111015e031c18a8a4d0e76292a823c6e1145e067451950458a7227ac36f85cf8b9e16ca821c50b014e405c0404f059a3a18f478250218c464082820c63d116a1b7a75fc42b1d7d40fe44b8806a07b1f7c06d833ca07700b401583b2a07324dc49c89d71962313281bc1f500b6005a74fc0b10cae3a7c07d503583ca078439e8260a067199c2ca863b0dbd40c6206812500ba0542817c29f05420b44125502d8cd218f436a502b818e2eb2814ccb90445409e5df8314a04b1c8411350238ed60a1a61cc58d1871332616181e503c21cf40228cc8a0431ecc404895b203f07840f380b50631407620b824ca03703a47405019888a1f6419d5017837e3b1a80ac07b202711a40c04c6b80d61dac0f181e518d5404603581e303ca0a1a807c61b112a1b026a0c2b11a8140063088193200140365c889b0a01721cc4ee50099412201a803c5ef09e5401631f87c311860ea42ed86e710453bbe3228eeea00716c43948bc51ab9400606c80fe9fff1d941058d2e9ffb264c2794ffb83aa230c5dd4ff98b3e0bd43a58e489fef195444585de9d5f1a947574ff590fa34f2511c4bd14453d0e0728178981b1c4c7a14201840230327f9c1fb179e07cc37a841f0eb93fc61548dd89fdf0bc43938dee9fdb10845da4feb900e3fa6636878a9fcf201c7f2cc250bbd3f5e2358fd69fc7275c35e4fe188d60a7a7c8c6731f213f7e3958fb49ddf1f0c39183a91ddd3f760e98d3f8cce34fa7edc8730f11) (q (ReplayFast.packedGroup 6 0x1b0435c847b0d0a362c1424e51934a37b625a84cd09d933ce38f81e303c20ac41128937125e2e4462284f30a8e408a672c71f0b02078c0f08225126e24e45c889d713f213d427986b9095a15143268ce50f192f662a78950970b00846f645038ace078c0f0850b0b1a292c739851d0e3e0084832413599e6244a098c37f0e42088a012c1350262347401f86e1004a28ec6468a590a0606140e581bf146628dc5ec8a7d07fa394405382a305e60b9416c8a7914822914448905f088e2e12728c6e10a06072c519803f1a3a04d40128a3b191a29645ec8a7d07fa07440c281fd0262025c728904304fa2a045208f050e961b8c53c823f11220b041ad8ea509153c1626386e1145e14e474586cd0b66396c82b8a7911220b0482c8ea59706417a540c24f0eb22a02728c503012e1b840e58a33007e347409a80251476323452c8bd914fa0ff40e88a2f03fa14345258079008e29145208e510dc61d3411f8a7906b60ad46234e518dc201e4522856303fa2d1413b824d082229241b98c47056a29e439387a497b31b8428181cb1466009451d81351a3a00fc69f8a4b008e29041728bd9014d34fe2638e5097b307f401f86e10a1a292c03c804714821d5c46acb45203a09da281c6e1007e347409a80251476323452c813103ca078c0f080a5015a019415182f305ca0b6453c8a41148a140c2858077149628dc0238447209e28ca281c6e1148a01940f281e10a1a298c040902312962e7c82f824304be28cc52a83dd0cde04940aa4025826a04c468e803f0dc2009452c81d5014a02b403282a305ba0bd41748a4514f22904281850b0ac201dc5258a370a3a14840238a3311aa19ac2d98d3f0dba30743198e73145e00845ec4d3f8dc207940f188731162230c53f8a7b08b21da438e828317ca1e2a46ac6e11a3a075441e8a7d1e0a2f0436d86d71d8229ec05780c1019e21cc3058a490e3a1ec45178a6706ee30c241ec8bd0ce21b6a281c6e103ca07842868a63098e408c4a58953173e27e412f85030dc6360c739871f1079140e37088d50a7229f433784051465009609a8d1d007e1b8469f8a41004a0a8c16382ad015a029c53c8a450e9a01e414a850d0f4e131c83040258dc234fc52081351a3a00fc04185030a1a298c28784c70eb2013429c88e711d619b44728a7d004a29e417680ad014e410c36682950f4d140e3708d3f148204d40988d1d007e07940f1850b1496145c7528a3320f2292483e80a5015a01942ae807700f20bb451b8a4514f2111c141894d16ce140c1ad837d06fe28bc53d80c70c7a0462281c6e103c60784833822314f61c3438f863d0a06297a83ec6e11d4a28cc83c8a49040634740e88a2f06fa41f40538c4707ba0ff413d875714f941f637081d1145e0df40df8a37030a07940f182ed05a629e45229067088e29ec31e87c520f624bc49a8c4512f20a1424084890ed20f741fe83e310e629fc53e8a55105a1d5c427507b8dc2078c0f08221044600843868c6f14bd41e668e86e103c2079c1b883f5188e029c05282d3030a07440df8a45145e28dc22380b120c61202623c6e103ca078c032807700f228dc522818b088e311c2404ea59a3a1b840f281e303c2072c05280ad00ca01dc03c82ed146e291453c8447050625345b38ea514920dc411190670e1a1c7c53d8a5f0c7a31ba752c203019a109c00b81510dda1bc40958279079e0cc269fc1350262347401f86e103ca078c0f082b91a7e28cc0e580a500ca3a94286807700f228dc5228447209f0a0c4a58b9f04be0fec1f98a7d20d22922752c2b90dc207940f081e7098e19bc29c86ef0eaa005c53e80af018203341fd8a2f1492097c1be8cb5996a0c5269fc2b9026a04c468e803f0dc2078c0f0804720be292c4a0893d128e142c5b38c4513f2298c6658a791a7e297c6c1870d0e52088c1bf8a7a9a7f0ae437081e303c21c7c5a682250446225c010835b06e229ec5178a490c7a07447524ccb9a3a1b843a58e8b209e16cc1ad837d06ca28bc52981d1137104d668e86e1003200b40178e731f3204d40ea81d10396027c6658a5914f228cc0048d3f0e4229ec708874b0e9a292c83bc04714813e663708a3a9ce71b8452f4135826a332c00c8d1d0dc200240158a5914f234fc3908a7b0c7a22fc36e86df1776143452585610d3635a42d982ed0cd63676520804714652eee45f8d1d0a161d2c5dd8fa30b6534fe3708a2f20e60df401f81e303c2089c49b891117221b0c525874b1d1614e4533866f1466411c77d4ccb805a006409886e10e3e00ac52c8a2f058e41cc365893712722e444fc86c31496142c531856b20de15143c6483d8ad61dac3c64135805e00b400c81311a3a00fc3708a3b14be00240158a2f17b229e47398ccb14f61c8483a907303c607841138937126224e44888b911a7632c469f813514961b0e28b851d09e904d6462803f0dc21d2c7298e8b0a7229f42d98a670c9a1b0c33787af0bf228cc4048efb10ea04d40c38a7f107a28dc4128d9c9a7f231437086dd0ac2143469f8d250b66299c5198e571f31332e4628d1d1ff218f4665850ca0eb2314370838306ee29ec524863d0e4634025ecd0730262347437081e303c21c7c5ec850b1496145c28e84f5172224dc11282a3056235a403c8a44a0e71b8430a862120e329bc608c5b114cd2f6638f8d1d0dc2) (ReplayFast.packedGroup 6 0x290417a8a590546426c7cc8dad004a29d40f281e303c2079c391879700ca02548568e7317b2142c263874b14c638d42b48a4906e20fcc854828712a225345b3895d0442088c18a831709c617242a78a670d0e4282854c6e10ebe1dc43d088a714fd2f663cb80650e461b844ad82e1148a0bb452082f514b20a8c6d681e503c607842868a4b0ac601dc2918a37088e0a0c4a58b9f04be0fec53e874911661e823cbc6e112b60b8452282ed14820bd452c82a321363e646d6802514ea00fc3cb8a3317b2292c29190a91492081406690af002e00bc0158e73145e06ac8398d8aa15f1b844ad82e1148a0bb452082f514b20a8c84d8f991b5a009453a803f0012132426080a514ce39cc0c281c30c3228bc6c5c37d1b1542a6370895b05c229141768a4105ea2964151909b1f3236b401f81e503c607841b883f304be25044a18b6712f2088400c80a5030a06c42408e47888e28da5ecc6e10f2e28cc391895b05ea2964151909b1f3236b40128a75007e078c0f081e7098e1d2c29c8e351f8a19e45248a6714fa0dc41fb87b511260c5c4af895d126a25dc110848b0032061405247978e461b844ad82e1148a0bb452082f514b20a8c84d8f991b5a009453a81a5008e0fe4525850b098e1d2c5318e3514920dc43cb87a110e6229c2458a7f12f21dc449a8bd89c6b081471a479792b60b8437082ed1482011c525850b0f021e5c3af84c70e9636b401f85390c9a298c17a8a5907f2009453a81a50e46291415181e503c62f644978935215231144bc860b050a122c220889314a629f43f58e4697b31b842858a6312b60b8452282f514b20a8c84d8f991b5a009453a803f03c607848288221044628bc00c80a51b0606dc7398a370ad2138c036868f17b24132854c1e503c624dc49789d7188a0a1c2a0854b0d71256e6d6803f0dc2256c52c90a914f63fe4724872311821434525874d0f5229042b180471e1628ca854c6e1007e36b44ad8a59214e28bc84d8f99004a29d431483830dc200fc6d6895b14b2429c517909b1f32009453a90a9015a029c0c281bd039228dc51990ad1ce61c8485550ad89821c9427f855d1d2d42ae37081e303c200846d98227016624dc53389110b62400453750a9a1363e646d680250dc229d401f81e303c2006401780091ce61c8411389371722275c3618a4b0a161d2c29c8a630c9a15a427985430d721adc0cf888b146619e453e50a7839e2e9e01580ac92b7426c7cc8dad004a1b8453a803f03c2079c84f8ba70e1a1b9c37487230e4a29ec739837f0c4a429c0568017030a02bc6d98a2f0182031c0648a331492299c1fa87b3062a256c7354db383c607840108db3044d429e1bf80250dc229d40f181e1003200ac1138a2f126e24e40d5891119622ff4851c0ff100e299c2f890a18b6229ba5d3d0a3004a1b8453a8dad213e426c7cc803f03c607848508a7b06fe429c0538019005e002401580071ce628bc37a862b0e421eb45d38808a14f36b485187a521363e6401f86e1214e0ab415c8a45052a2902853cdad21461e942b1850d098e00fc29c864d0dc2298c032909b1f32428453d837f0ebe1eac0128a75213e11e485380750eee28dc53f88c90332112c339848914ce25ec30d8b76a14f143484d8f991b5a00fc37081e503c607845228287129a2d9c8288221145e00645ad50a3a1363e6437081e503c6078439b874b0e9a1d242868a4114fa0ae41fd825f127a3114851806500f201dc52290a5995228da851c1e103ca1b843a48a7d0e9a29041fd873721363e6415c825f12822d9c3a58a4b008e28cc6d6803f1ad2029c0e180190d95428601286e114ea36b484f909b1f3200fc3d287ab114e22cc53e90a11ad2029c0c28019005e002401580071ce628bc37a837d0c4e1eb43e187c514ce292405a901f1afe0402850c6e114fe426c7cc8dad004a29d401f85630a1a298c3c084c70d1a01d414a8539146e2904326819908960ae41fd848712f6275c35e856914be00bc6c1509f8dc221cc44c889314f629f439187490f55426e6d680250dc229d401f802d03fa0bcc393823f0472029c84e821b072a29ec1c68a591132426a84ecdad00f20a5c286874b0f49426e016803f1b5a0bcc0538065015a061439381fd047e0d6c11c80250dc2291410d83871492425c520874d0b263d442868081098e06c429c80172133175c33f509783ca078c0f082a707e6122c4bc8943129e097c14387370ebe1e9284ac0e70c7237fa849c95d062d338e31c8ce2a12303045f545cf82322fac2e74dc187263702847d0870d8142360668baca1171c7481c907ea11303a431c8c3ca10f275c4b049a78d1e1a2c4d385089853220c6144b5d81f62d748324cb999723c12728c1e303c2008438f8e51126e089a842c02119e53c2e6d68f0a9ca324445c88efb1ca1420e4e9896706712f1e2238bc7209942061638f04a0ff078c0f082c7044541f616c829ea0f3110c19c50658a2e1484360505f978a1412827c1e503c62f1c1424a6183ca078c15a8a6097070f841218b83090540762b781e303c2088c49b893913ae27e435f85490f213c764ea8b8f18a625f43c7825b09153c160f181e10e3e088a6c5ca4b0a3a145c0f181e10042088449b8931125e2e444eb8b9f188a13b42658d8a9d4b18e478e4d8b83ca078c0f0850d1496145c291852104be)))) (q (q (ReplayFast.packedGroup 6 0x2d6c0518d2100ca39cc65c828680e31b840128a75012a29e4624846f034a28cc0d58a2f018200ac0c28139146e226c23c827d007e020c0f281e303c2298c285807717de292c05285231a42154c7398f1d1b160a0c03888ef11d2012412782f903fa005c26485cf0b660d6c0bd8b831cc1362e01286e114ea025453c889b189200fc4a58953173e27e43c98d8b0e3e005c0fe8a3a9e3b1b8421b843b02fe39860928a5498931b842b7851713cf416c531446f804a1b8453a809514f2226c2378bd90a1a298c3b589af0b6e1e5c4a9894f13f225e45a4870d13ce081410181fd149229047cc83f306e2122a2dbcbd90a1a131c01286e114ea00fc35e86bf0c9a16dc29c8a671a4216c4739860d14dd279e370809514f2009453a889b08de2f642868a630ed626bc263827d11da1bd452487ad13ce1a1c3cb8a6f129a254c4a785b112ba27e44bc8a670f1e398453d87bd14fa1cec1fb8a411892122a730c89b03c2079c1ba895b0b860c624f3cbd90a1a131c01286e114ea00fc35e86bf0c9a16dc29c8a671a421f0c739862514f526be37081e503c21cdc3aa87590f1e29f452089ef07f62e7c12f48ed8dc21bd471a87cf0f9629ec5338a7d0ca2256a237c6e1027228dc0128a75012a29e444d847904fa07940f189d5129e314c237850d14c61dfc28784c70ed62d24142878f0e1a10dc22084490e6e294c53f8e610dea23b45248e350f9e1f2c2d988cd0d5226ba476c6e1012a29e40128a75113639844ea8c530f1e2e3c4be80831e3a29040268c4911da122c4f383f70e8d3c764ea8c530f1e1b8439d8f1d14fa0dd482ac7bd14f539863708205040607f45248a411f320dc478e446f93aa314c4a186e1027228dc0128a75012a29e444d827d03ca078428580771496148c3c9878f0e1a1da453f86ab1b1611bc1028203149229041f9825e88df292c5c7897d13aa24d43708139146e009453a809514f2226c730835b091611bc52083f3008e292451980cd20a9398652585210a3a2e3c4be89d5128624d44e986e1027228dc0128a75012a29e444d827d1cc22904237848b090e110421d8a5314aa3124524841120aa0c1405780c701a20cb45178a670f5a18744d54c498dc20dc41ba8a3b14f600b417285e088df1b846248a4907ea0f7c5198a55036204942374c4987ba292c290851d13aa24d44e880250dc229d482a80af018e03340688a2f146619f4533861d07fa0f8c46b8a7d14aa1eb43ab8c48a0ab00fc5d6801720a7006482a4e618a461b840f281e104be0fcc1fd804707ba292453e8a33019a1f2c1994d8b8e1a1b8404a8a7903ca07840048013002a1bc42608e730e361c7c53d8a3b0bc20b94520825f07e60f7460fca4907420cca2f0c239047e0e5410d4139804a1b8453a809514f2226c0cc84470bc228cc09c8a630a16292c28b8523008e29041018bd913aa2e3c629897d0f261224243870d06b60f741fe83f514fa29243ab87cb0dea004c1994bd98a16292c29085170dc2025453c802514ea41942ef895b14de29ec2d88a670c32297c260802f1a421ca4530c4d909fd04e62238199113615bc530868f12a2253c4eb89790d7a04e424345e1888e00943708a750332025453c889b010604b45ec8a7b183e292c025850b11ce298c2b7876b14c201b434789510a9e275c35e86bf0b6e17844d24c1f804a1b8453a809514f2226c6c58f991cc21224243835b06e20f745248205183d398629185170dc2025453c802514ea25e44bd8c5313ae1e4c832870d0e3e182c52f84c1005e39826c5c5210a2e00943708a75012a29e444d802d0e56362c4bd89d720ca177c3058a6f0b62299c30c8a5f0982398669085049b171cac0fe802d004a1b8453a809514f2226c244848706b60f7411f82e514820fcc5248c1f819a39825ecc447004a1b8453a8199012a29e444d803f183e143452585170a4614845ec824312b6290451d8b8f05ca00b44be8bef20ba070c5174c1f804a1b8453a8199012a29e444d803f0a16131c5318bc706fe0dd451d908d14912f66223819911361b840f281e10a2e148c2908b8714aa090c51d81fd12b627545c7894312fa097c82e8c0711f20f741f98a2f06b6294c52480c1183d256e370900f0bbe41c2121c37f20cd025601286e114ea07940f181e121363e644ad82a305ea0bb41708a591482291404a8a7b06fe22645ec850b1496011c51982431b1628dc0cc8447180e0a0c4bc897b00ca24d44eb90af0442088c83280190e1a1c843058c6914bd362e370895b05da29045ec850b1496011c519809514f60b8452282f514b20a8c84d8f991b5a009453a803f00ee06c4052802f005639cc51786250356362a121c6e112b60bb45208bd90a16292c0238a330a460bd452c909b1f32025453d837f05c22914151802514ea00fc0f281e11296253c5cf897904be090c60383dd07e6295451b8a49024a06c4066815097b31b844ad82f514b2426c7cc809514f60dfc1708a45054636b40f281e30a1a298c271892f188a2f6429f8541050d2f664ad82a30dc20b845228a631b5a426c7cc809514f60bd452c837f0a1a138c4978c450f2e24dc4eb84c70e9600fc29c864d004a29d444c86bd0d6e06ac312860f145e297c537802b1d951e5e0f281e30a92152c14344e38dc2078c0f082210446006482940958dc2256c1708a4505da) (q (ReplayFast.packedGroup 6 0x25453c8c4911d23e6460984910b8e36ca82fc03f004a1b8453a810f00e2291416e80a300ea2fbc28680ad0a5233ac6908e731e5a362c5318a370d1e143c293809514f231242d88a6f099a417c51788e91f32304c7828021126e2e44837505f807e00943708a75021e01c452282dd014601d45f7850d015a14a46758d211ce63cb46c5852714c6025453c80c9002e07f43798f990bb6304c3229045a03a225453d4f2d8dc21864306907099d71b8451b8193031a28bc6758a329b170d6c3708071148a0b7401f810f17de298c0128a75014601d451b868f0a1a02b4293809514f2312468189d518a6362c51d81fd192e3eac474801714a629ec51780c706c629226c5c0250dc229d404a8a7900e2291416e810f06b6331c01f8bef14c614346248c130f261e443b38a7f08d612a425088a5115629f453d873b06f2290420d8a48998f1b844398883198d340e37086bf185221cc663ca7f08d612a2087c6e100e2291416e802514ea025453c8c49007e078c0f08185037a073c0e48a37145e28cc0878a4b0a16131c531868f11d23e645f68c131a060ddc1c18a4914f6081400b80d114ce194c35c89d5126a08940108cc69a0700943708a7517da025453c893314f642ac663ca5f197334845c24c138dc2025453c870d0e3e298452f4bed8dc21874308907092672254314871d203923a637081fd192e3eac00b8a5314f602bc06b836f112a18a409ac13501f5043e37081c91466073c51781bd146e01c452282dd007e078c0f3850f1266011c2868a3b148232e40fe8c971f563acc4e98a5314f629544b380d706de113c19c4071807e1b8413e807114b2043c2858a4b08de23a451d81fd05de2fbc0e48a33008e290461086e3190523a6087850b149611bc29186e100e229640128a75012a29e4624803f126628bc0e788e917de28cc17480c11482362c739871f17da04641ad83a91e0a29ec49c889518252fb638f80c10dc207940f08bed0b9a19140ac8a7b07ba2254663825e97db182c38f80c10dc216cc5338beb0c722fb41ad8a7b14923c1444a87b31a0624e26c5c03f0982348400b80a50dd2157427f493388de148c28e80250dc229d404a8a791892078c0f0849114be13046908b5b170a29ec44a838312652e16394905e96b71b84386871d0a0a2f1453d449183c6078438f8627170911be370809514f2009453a8019005a00bc0158bf51f3239cc51789370e3e189c5c886c2821f00943708a75012a29e46248a63021e0064016802f00563e647398a2f0c4e33ca087c6e100e22964286809514f2298c3b5846f204601940f281e3050a10dc0368a370922043c49c89f912622efc0de84c704fa009453a8c49007e07840f38cb3014a005c82282ef05d214ac29480af0f221e347cc8a4110e62254447825b14f629f43de8855083e292418a837716b628ba248c10f127227e44988b9f037a00943708a75012a29e4624803f03ca07843748205040607f400386f30dde04e45308a4914823e6465980a5146639cc29483ff0e3e097c3c8873b10e622544418a7d10aa213453d8a7f0922103c40d812910c605fa087c1bd098e1b8404a8a79007e078c0f08bf5196602941778d211f3239cc38f8f05044a0d6c0108a2f16b6005c087820501ca29241af8a5296b71b8406380c9149216cc1bc80e7179629ea237c6e100e2296413e802514ea025453c8c4912a225344a989d716ce27e45fa846f146632e42868a6316b61dac00890450f2221cc44a888f1106362c53d8a7d14fe28bc3de83a9019216cc31c8f2ca08b1b8404a8a790e1a2984739871f0e3628ec53d82ef0bc1362e26386e103c6078444a888f14f629f43aa87bd0dea1c3439587291f3241147394cb98dc2025453c802514ea00fc28588e9149606140238bd91482223c10182e91b3629f25adc94d16ce2fd44a989f9004a1b8453a809514f2312401f850d14c6131c3b580170dd208140fe86f314923e645308e730e3e3c143c8835b06f20d7c439888314f6294c40d87eb14fd29866908d8291d300fc370850b17de292c174907688df25345b38bf512962e7c370807114b2025453c803f03ca07840e4846f0a1a292c28e85230a4223a45f78b5b05de0ba43748015040a3e645208a4904be10041ee8a7d02b219dc2d98cb91e0a297c6908a6099731b841ad837717d628ba5fac6e1012a29e45c1c1e303c20064016802f1f3239cc38f822496b725345b3895117221b8404a8a79004a29d401f801717de132426082ef14ce39cc7cc871f1e0a1864361835b0042173c51748e9839225345b389510dc2025453c802514ea00fc0578005019e03040668bef14ce28bc52482ef0c3a3e642e583770f6641ec7828a7b178a297a237c6e100e229640e4895313f2009453a809514f2312401f850b098e298c3b5813902f602bc00280c1019a28bc524846f10e622544478a7b17ea29f2237c95313f225344ae86e103c2079c3c787910e6e1c3437a87ad06360c6412d835b06ee29047758a3a82f700fc01286e114ea025453c8c49039204e42638e75002e29f4016802f111e3e64739871f0f2104e63708011040639d45208a7d111e1cec3c7407184fa00943708a75012a29e4624803f03ca078c23c846f030a06ac0d28a2f146600ac06080710a0e14ec3b58a4b098e005c102820303fa29247cc82f906e2) (ReplayFast.packedGroup 6 0x9ec5204253912a07f401f8017015e2fb462486e1192e23a4529868f06de035c5318b5d20b5087e01286e114ea05ec5f6810f147607f4016804b0546025453c81e103ce08fc11c835b0a063284529821f14820b041298a591b26292419488e5037a072451b8a3301ae02c407d8d7f06292396370809514f2012c0878a3b005a07f4151823f0472140c194821f14820b0452c817b004a29d4624803f17de36dc2868a63146e131c34788e8865305ec370810f147600b40128a75007e06140c98db7146d087e370809514f2012c0878a3b005a07f4151823f0472140c0bd80f1007e0ca410f850d0b5f06145f745038dc2291410d82b5071a296210fc6e1021e28ec0fe804b054600b411c817b01e200fc1948a4b0a42087c1ee827b04e61d5c1238a7d14aa0f941f58a591b262922194c4c70eb2005c37a827704f61764194828f01a6051c051421f8dc2043c51d81fd005a3284529827d049e012c151823f06b605ec0128a75012a29e4624803f0106143c28e850d17de01e40538d211ce611bc52c81bd0392087c519446f80960a8c01f86e1021e28ec0168079014e155404a8a79004a29d444d8bd9171e25f4242843708720a74166c24714a9087e09686e1147607f4151823f06b629d45f680f1146e076406b84791f56364c1668a7b1492255444a871b185a3a7c2d7417b8dc2043c51d81fd005a012c151809514f2009453a803f145e05ec2868a4b17de14840c281cf038606dc52c8a33146e226c16082b517b2290452289d1171e2d944be821f047e32841ad839f14a629242218ea0843f1b8437386e3002e09dc13d80af048e04f61ee813d023a29520bdc6e1021e28ec016817b14be34843968d8282f71b840878a3b005a07f401f84c7002e142c517804b0546025453c802514ea020c796821f14b2429c701852b02f5087e79686e1145e28ec0fe803f098e005c0608a330192299c32980c7149202bc28782a3189207840f3889b05820ad429381a51482013452286c111d627544e988e513262574011831506360d6c2e28d2b0e1a13d20bdc0250dc229d40608a330192299c32980c7149202bc0878a3b03fa00b402582a3012a29e4624803f03c2079c7d581cf074a29ec0518235112a1ecc76f8a410556094c522831b1b6e25846758ee2821f012c15180250dc229d404a8a79189200fc0f081e7058e0af41588a59148229141018d9b14fa223c0bd810f145e073c8538bef01463484701850d14c601d473987591be228dc6758f2d04f602bc06480c70d1e0f745338a490d7e1ed44e9895d0635043e0bd86e10096025453c82bd1482080c1638a590546009453a803f010603c410f84c70eb2043c00b827b14be108420d8d2101a6175c29c421f804a1b8453a8bed02f638a404a8a7900960b1c52c803f05460af452082031b3629f444782b1148a31242868a4b00f22fbc29080a7030a348428186c11ce6087c4ea89930d8505ee370809514f2009453a804b058e296401f82a3057a29041018d9b14fa223c1588a451d66020c0f181e1003200bc002802b1ce628bc796871f021e292c36189931722275449b9065044e067c1bb83831466292453d84270f8a3f2a087cf2d0dc229041018c49007e142c287875914c6013413d88e711d6108420d8985146629240cf83771ca1012e01286e114ea025453c8c4900960064016802f000a00ac5fa846f1f3239cc51789371272292c796871f09222e444eb89f90a1613cc5318543099a151453787910b62226c5338a590b7e05ec35c8071833e28ca025c6e100e2291401f810f14b2012c1ad85b7147607f416c88ff846a08fc10a872b14a60da453d45b786b61b841b8837f06fa0d945248a7b145e294c10280c719c6005c26485b2809700943708a75012a29e40878a59113601c45228c49007e020c0f081e70b6e06140d581a5033228cc51b8db700ea3e6405180a51c520b4c690907f148239cc49b893112723cb44eb8bbf13f21e4c3c8852304b61cec525804b14fa142c29488eb1d7e298c47f8a490a920c5435b85c3017516de01286e114ea025453c810f14b2226c0388a45189200fc2db850d149601e45ec852313aa2e3c629897d0f261e3c244870d0ebe10dc7148a3b03fa0b646508bef053a294c5f08439146e29540d882471b3938a6370809514f21c7c6c5ca5f0982304e6908b5a8b6f00943708a75012a29e40878a59113631242858a631b163e64609907f126e24e44eb89f917461e4439b85490b6d362e26380250dc229d404a8a79021e296444d8071148a312401f81fd05b2005c0578d8b149203345198e29018e03442458a2f14ce25ec32989d717da1b02714c6e107fa0fe453e8b531481362e0f081e70a4e418c24545278dc20f741f98e291481043e3708071148a009453a809514f2312401f81e103ce0b740878bef014602b42868a6300ea34842938529146e39cc3478ceb1e5a362c82f85b314ce419c517907b147607f41d28edb002e340c53d80af018e274c524895d211b1ecc18c507b8dc2419c517905f14ce00fc0128a75021e01c452282dd014601d45f7850d015a14a46758d211ce63cb46c58a63012a29e46248c131e0a407481c8cc720ef0ea453d50678dc2417c533803f004a29d40878071148a0b74051807517de1434056852919d634847398f2d1b16298c51b868f0a4e))) (q (q (ReplayFast.packedGroup 6 0x33ce370864d189229d463886570c9e28cc53384c91973033c00b4c499a3a18f445486a10da92f6615a86e11f322f6400c802f0056043c3658e73145e145428d89370e3e41cc7734bd98dc22fd47398c490aee29d431e8bd906b616dc1be800b1d3a28ba5ecc63d1a3a0ad43708bd921021da449a8a7f12f222a435086dd190306140df8e47091131263708bf51ce61c7c15a80250af63cb463885b718922f6484084ad09921bc43738769127212442d98a7f13f228bc7528793113e1ce453e4c71804a1b840288053146629040d2817a98933cb42bd871f0dc216dc8408937126224e44eb8b9f13f240d43c98a410a3e146c10186c10922005c0d28a2f018228ca5fac4c119711b16370804b14b229142858055098e298c09b86c514ea2fd47cc8c4914be00bc65c4c498ade1dac15a8f2d17b233cc609c0190b6d2fd63708a450096296415a81370a16298c3b586c514ea15bc4d784c7004a00b40fe872b0dea17843de82e514fa11bc52046c58dc2012c52c8137148a142c531876b098e015415a80251a3a34fc53e846f14821d6474585b30d8a2394739856b17b228ec01682e520852f66840871f14c331c449c48e5805e2e12237c76b03ca0784237413780aa1b8444d889117b1012e3708a450096290409b88e517ca29ec4aa8a611f312f9602a86e1112a22245ecca7514fa2d6e68e8d3e94c31b842858a6314c2182c31e8bc514ea39cc2b79085195a28ba530c6e10a16298c263887314c216cc5338bd9005e00ac7398b5b145d2f663708cb91ce62d6c51783a918822d763038f8896b715ac310908494c31b842858a63098e01542d88ffb0f8629bc53a888f0ade29f43aa86730a72176c69080c91ce628bc306908491cb04dc43982ab0dc200940f181e10a1a292c04a873d206a29f44a28941128e2d9c4fc821f1ce615dc4b1878d0ed229fc4728a75112a29ec4aa8f99044a008451781cf14c214942578a670192191437081e303c23c14112802106b6006408c8a2e94c31b8432686570c9e28cc5338051084a27260678158930f064c76b48e5804a1b8468e81d51a8a1a8436d864d0b9a14942578a66843f1b84260802f1a422e1453d889510fa29d453f81d5183a351209bc2ab0dc2009410f81370a1a292c39e9035128e27e44c38a5f098200bc69088e514ea15ec3c9870d16b613fc51d855d1b0d261e2bb89630f25239668e86e1098200bc60e8d4518d229fc38687690f1504de15586e1004a07940f0850b00aa298c3b5813714ea347469f8a7d08df1cec130893d128e31144fc90230a821e3a09bc6e10a16298c3b582ab004a07940f0856f026e1cdc194c261127e1e3a09bc46f004a087c02a86e10a16298c2b7832913aa1dac15588e5130a39cc7968963026e1e445f29022930b00bc53041378dc2142c531856f098e0154287802503ca07842a585470d6e193429c8d211ce6258c3c8813713de1cec7a449638dc21c7c38d8a3b14f6255601688eb83fa0bbc7d5413783ca07843c889f713de2e445cf84eb04ba16fc25a81370cca261c4e448e588de009410f80550dc2142c531856f065227543b582ab03ca078438686e50f2227bc4f68b9f188a098412e90230f2e1cec1ee806500da29f451b88e50d6e193409b885510a628cc4528efc91cb1b845f68f2d145e297c0158d21014911be012821f00aa1b842858a630ade0ca44ea895f098e11bc3058bed1e5a28bc52f802b1a4214145c286e314f614e4326895a88df1b842858a630ade1dac26382ab03ca07840f38b750d7e1a3c34687970d0e28dc53f894b12a629bc2368b9f13f216c4130825d0f22299c39b873b07ba1c342e085c314fa0a4c4528a49094a0d6c18c43298dc2142c531876b098e0aac0f281e11286253c629826104ba408c3c887370e760f74036870d14fa28dc1498a4907ce0ffc52a8a33024a19e40aa4293840a1f2c37a421f85560094370818503aa073c0de81c914ea28bc51b8a3317da05ec525850b14c615bc036868f20463d3c35f417ba06a15ec32b8ee31289012e3708a450406014c1748d9b184229f439b86ed0eb21434525804b1f320ac404a810f17de06140ea81cf14ea28bc5f68c570e3e304c52f410f83c6078400c802f1ce61c7c2bb8f59044902563708889111e21dc53d8a7514fe18f468e81d51a89012e029820305d23084371802d19023baa012c6e1007e025453c804b0546043c51d81fd043e1b8c0128a45056a0aac52c8c211481009601286e114ea025453c810f1476087c3958a7b112a00b40fe803f0dce005c057872d1ce61b8c0bd8bed00960a8c624832911ca2fbc0518db714c628dc34782530d7e29645c782c1070211bc4be8a41184e04d4529829304ee09ec3e980d5042a091c1ab835906460c22472c329004a1b8453a809514f2043c51d821f0e5629ec44a802d03fa00fc3738017015e1b8c386817b17da03c402582a3189207840f388e5037a06c452c82c10702290413d83dd08de294c10a82350646292406983150b62258c7e78a6e88df1b8404a8a7900960b04520821f0dc60a8c0878a3b03fa00fc13b824714aa09ec1ee872b14f605ec1c08329004a29d444a870d17da3124041846f08721434242850f12f625dc4be804d13ae2fc47e788e7189a2692472c1fd007e005c07882a30dc229d451b825314b2076416081470a07) (ReplayFast.packedGroup 6 0x1d245208a7d09ca28ec01682f30bc208fc11c8c8314f60d6c10d8a59070e0a9c1fd8a4904c21ec4849894089cb1b843a48a7d0e9a290437586ed0e6e1c34525850d004a07940f181e1054a09844a0894716ce02a40288003146625243308e730e4229ec31e88bf10460d6c11084e709ca265a054c93d188a25045b382a5043a1c342868dad0dc202a452c8cf320a623542db80a5145e06144a940a985ea075446280a90ac61ea20b1c70d0a1a1b840258a79148a2f6452c8c831f32367452082a51dbe3a7437781629dbf0bd4386850d1b5a0094370800f00a2000c0058d13146e3a8478d87a514f6156c76bc7210b4a297a750c6e11466063452586570d6607940f087370dd61d241308a7d0d0225144a384051242275c50f883f0282172453385b10bb629bc305868b0d75058e15282f5149614346d686e1004a07940f181e1214e28bc5f68e9d0e6e1bb4375874904c229f44a28941127a195449089d716ce31147508d13015a029c00b8a37030a072403280af0d7628cc141816302753a865f686e103c6078400c802f000a0884739835b06ee15d452486c10666067c20e8a329d3b0bd43868dad0dc23c6c723c59314f600bc3908e729b3b0bd410180530e9a3082641c6e1009629e417a802d03fa320a5ecc70d0a1a1b840258a79148a2f6415182a7055a290451d80530e9a00b42c94bd98e1a292c28686e1009629e452281bf1f322f6400c802f00561b2c7398a2f126e15d4796837d035624444eb80ff02021b0435f85c30bd641c25ecc6c50e1a14343708bd914820bb43a6859297b31b8436285b70e1a292c6d6802503ca078c0f088d5145e2fb40d5895304c2097439b873f0a2a147c1f98a7d1afe29244ea8293126a13041108bc7804239ca4a9c6e103c607844a0894316ce25e4110848b1b7e00841f98a7d14be29243a484c1052523562db8a4b0a1a00944a9893d11aa31140c28cf30149254e38686e103ca0784130825d0e6e1cfc1ee83f314fa29243e58205018e0a4c19984c1074639cc3908a7a91ab1b8449e8943188a25e4679848b014a0fe40e18a328d8b292c28680250dc207940f0805100a628cc5208657034a0fe412e8945127a250c4908c4512f204fc679848b090e046c1be8365086e111c5178a53146e06dc7a141bf8dc2012c53c8a45004a07940f0802d03fa0bcc11f823906b6086c1c98387145e29240d581bf00a2014c5198cc3148106fe6d686e1014e164c032874d212e2902025c6e1148a012c52c82b50d8a29ec44b81bf14ea2f1c51d802d03fa2354386871b14be130469089850a0a13fc74b84d91496182c2d98c710ba6005a46ac6e1148a012c52c86c514f606fc53a88971b3a2f644a989f911aa292c2858a630ade2d2246acd9d17b2254c4fc86e1148a012c52c86c514f606fc53a8897056a15ec46a87929b3b1b845e38a3b03fa00b4522804b14b21b1453d81bf14ea225c15a802506b60e041ba8a2f1492031c5f48a4b0af623543c989ef173e40d4520805305ca005c373823e97d301545f44bd98dc22f1c51d81fd005a29140258a590d8a29ec0df8a75112e0ad401281e503c236742858055098e298c00b876b20462f642b7806513de314c4d78b9f12f2391c520825d07e60fe4728ca49019a28ca723cea3168a06147e04d9d8dc22f1c51d802d148a012c52c86c514f606fc53a8897056a00942868a4b19e615ec46a879313ee27bc62989d7173e25e481a8c07148228dc75181b1030a28cc640c65712b523563708bc7147607f439b873d0e72290453e805305ca23525e3c6e1148a012c52c86c514f606fc53a8897056a00941bf871d20fe24dc498892f127224d44eb8b9f188a27e44bc8bd9180e298c51b850b149640d42bd8a410486080c02987370e72147c53e895b030a06ac0d28a2f146610b4060815104f2049412641bf856a1b840f281e3037e3e641bf871d190241fc53f892f0ed211246228284837f225c15a86e1004a00b40df800f00aa014c2868a4b148240d439e894713f211bc4a48e730aee1c6c3c94949983a31a2237c70d0e5a1e4c2bb8e72837f00b468e8897056a1b8401281bf014a02b41728a411292142c69f8a6308de29f24a4c2b5004a14345258cf3129240d20dfc02d1a3a225c15a80250dc206140e881bf145e28dc1c08447178e122453189790a16250c4a78a4b19e640d405382e51481320668e8897056a0094370837f0e3a41fc49b8931125e24e449a8b91173e31144fc897917b2298c28586a1149640d43c58a410ebe014c67985650996367464080a49b3b1c74370802f0056043c7398a2f0a2a146c31584ea99e71b840f281e300ca01dc8524bd9856a2d242a090228d8b1b840258a590d8a14345ec8873113622444428a7514fa29fc68e863d0d4231243de902d0dba19c42d98a67030a074451987e9145e02cc40c90570e1a1cac3948f991ce641cc6d94bd98d8a292c28686e1148a012c52c82b5004a2f6401681fd0e562fd42f08e7305ca15dc520873d206a25144a389d713f21e3c3b48a7f1b3a28bc1d5823b04361fac7148a751e5a31c467989970d8212b425781a5002e299c0678a329c5318f445488209b3b292c01286e1148240d44a289d7128e1cf45fa8e730aee14343c1907319e6265c25684af14ce1f0c37a875d113e35fc53a8d1d0d4240b26bfc1ab0d81)) (q (ReplayFast.packedGroup 6 0x224c1be81ab1b7d02a644586c0813f06f46ed40998d22064c35d404b804a1b840f281e1148a012c53c8dad013201540df87230e4e29ec7cc809f14820a940548a7d02c609744a08b6709c60dfc1c18a59145e0bd485340a98dc229140258a79037e1c9c7cc809f14820a943868099098e01546d6874b0a72009433c8a331dae296417a86e1009629e401281bf0e1a1c9c7cc8a45013e290415280990e96131c02a8dad0a7219e45198ed714b222ec054875f0f4d058e370809f1482026402a850b009629e41fd840508020fbc52c8a33149229540e48f0b019a40c4040409f8dc2012c53c81bf0e4e3e64374870d013e026426380551b5a1d2c29c82ed04ee09ec0b1824d082a410c5f48417213106fe04f86e10132131c02a804b14f236b43a585390c9a142c5318a45004a261473984e91ea21eac3d28781115a22bc53a8a591e5a15a40df8a41040609dc13d86f5049a10542ea867e837f07940f082a711aa06fc12e44e9930a39cc37084c700aa36b43a585390c9a142c531802503ca078c0f082a305ea0bb41798a5914823e6446a825d128224f45b38c4520a616dc6658223044229d427384e9037d235637083fb07e61b1653e8293149106fe4a2893d13ae31143cb86b6813f1b8404c84c700aa012c53c8dad0e9614e4285802503ca07840f38873037e3e6436287a10f561e0415182f505da2964520809f14ea22644498a7b14fa38d433c8673149228cc533837107e602dc65a825c813f36b4439874b0f56131c02a85391a7e3a2c33790490b662eec31e8e350fd2027c0e880d310321bcc5f446c581320154370804b14f236b43918a7b11aa0bd452c88990d892356370804b14f21c8c0df8f9910e602643a580551b5a1e9c3af80a914b2427c362d0491a7e29d2054c6e1009629e43928e730e4629ec374870d0132142c53180550a1e36b452281e503c6078473890a7148228bc15283830042088c49b892f1722311414385410a8e41ba04cc6e1009629e46d68a450a1a02a443981bf1f321b1404c870d0dce1c8c53d88d50f4e158c3ba8d6914fe220443f8a591297075453a48d58dc229ec4398dad004a0a8c17a82ed14b2290444c8ed72092220453a8a3314fe072c33886db8d421b6a04cc8731b5a009437081e503c607843d087ab0ebe1dd42af82a305ea0bb453f8a59148222042248887209629ec1428a750c7a252c36e8b9f01322f6412e46c59f3221cc6d686e1004a07940f181e10e6e1b8c3a686eb0e92290453e82a504c2250449e8b67188a1b1400c802b20a608845178a5920ea0bd453a87a910f21dd453f46c58dc229f44398dad0d8a1ea417a8a59112641248258cf314ea2fd431e88190d421fa426e85648d8b1b840f281e30ebe1dd41428a7f2096116452c8d13146d06fe43986e1009629e46d6802d03fa0bcc39385e11906396c52c8749209102a628686e1009629e40548a3b005a0bcc39381bf18b629020dfc6e1005a012c53c872703fa0bcc11f823904360e1c5248c8314b20d6c2f08a7b148a00940f281e103ce0a9c1f981bf04ba29d44a088d512ba1d24272c3170f6229f2054c0a914961434370804b14f236b4522802503ca078c0f08953132e290415284e50e6e09844a08b670446089436285b714b20bd485380a7145e42b45e346c586b61b8437582a51d422964362837f1b113a8637080511466002c1ad86eb0dda292c28680251a2628dc7508ee31b1329d453d8c478c7a3e92272c2a5149614346d686e1004a07940f181e1188e003c028800b14663b5c52c82f51a26392451b8a7b1dc6088c4988b9f04c2097439f83ff14fa29241498d890e4a28bc739862b00421392771c2f5004a1b840f281e106b60e0c1bc8a2f1492073c5f581191b1216cc537863f0c8629f453a8e730e7e15d40c682611fee3b7e4eb89449daf1b840f281e303c20fe412e894116ce088c1b8837f149229ec74ec7231c69311e1528dad0dc200940f281e303c23a7417a8a590b6e311c11180a5126224d40c28b9f12f2097424483f9088e28cc0d88a369d3b36b43708593014e02b4391872500ee061453d8e73146e311c52c81d5214e072453a8a2f1466391e79683832155311e0f181e10b6e40a467949978dc2012c53c8dad148a080c02982ed0e9a367413b827b014e296412683dd082a0ab42db8c471465254e370804b14f229140128019005e00ac7398a2f20e61394520874d02c513960f281e303c20a94112893712622e445cf82610a2a146c27a4163800e00ac00180190dc2012c53c8a4503c60bb46ce827704f629641268415055a1044519904716fe2922054c50d0dc2012c53c8dad148a1c340b18a7509ca23547cc80a91482014c1768e111c8d02a6525850d004a1b840f281e1054a254c0018e9d01522964130825d17b21cfc53e4953854a292c28680250dc207940f08953132e02a4130825d0e7e29f45ec82f514b12f6637083f907e628cc52481cb20d1265e28689530e1a36b4370800f00a2003404c86f5129239cc3908a7b0c7a22fc3e187bd0d061b7a4a9c70d1b5a1b8470887a50b2629ec2ad800f1dad2356370804b14f236b4522802d03fa0bcc11f82391906396c2c987a506b6086c52c88ad00a2014c3af839314fe411c5208449054e413a272c6e102c629d4386804b14f2291401281e503c2079c39b86ef0e9a) (ReplayFast.packedGroup 6 0x1b840878a75017a29e40d286af1ce604de38f81368d5f1b840878a75034a02f453c889b00960094260802f170a29ec1bf86af1482014c60d41378dc202f453c82c7021e29d444d8f2d026e292c285805514c64074540c5b706fa0a560158a2e826f1b8405e8a79021e29d42c08f2d058e226c025832918e22f645208b831835043e37080bd14f2012c68e81370a1a01e40878873110a225c4488a7f14f629f43bd8c490d421ef431e902d0ce215945e385b314ce28cc26c8603030a07447398819103a28bc310870d0e560d6c0598db31f31043e02581370a1a01e45258d1d0dc202f453c81e3052a2904101805305a6029c6b48019005a00bc0c281cb1f3239cc51982c7021e1c7c5bf87370e72292413d842914f90a5602581370a1a01e45258d1d0dc202f453c8025058240d44a08b6717060ca451d82d9052a029c1fc898580a228ca194c6e1017a29e41608025206a25045b38b83128e27e439e8a1514f62fd4739871f0aee1e4a14ac6e1017a29e416081371496009481a894116ce2e0c4a389f90e7a012c28680791a3a0b640fe846f015608fc0c2835b131504de68e86e1017a29e4025802503ca07842858055026e34fc5318a7d15022904160873b07f6097414a894512821c344938b67130a2e0c739871f0ad628ec19482d903fa15342a48c9f202e3b1c6508a2f146e061452980d7088605c2540c6e100aa347469f8a7d017a29e409b804b04fa0b4c3ac8c9f150228bc163837d20a22d9c4bb9058852b1b8405e8a79004a1cec14a4a158e3a0dfc83f49fd8cb21b024c5c1e503c20b046604919857a1e42239c77b08e641f2482c6e1131521860db8db68f8f1ecc80f47b9837a36da363c7c70bb50ca60f281e105820ca214ac1e503c20b0466b8b4c817b02f4393802d00960b846d680250dc207940f081fd047208fc650909d06b6294c6b480a7030a015402880530a1a292c5198a410ef23b8c3d28873093a1cdc3a48a5914fa0fe43308265128a251c4a18921143e25e409f8f53090a0ef422284431056048c48c8a14817b012c1708dad0dc2078c0f08f99017a00640178003001200ac7398a2f20e60a546c28a370f721b1c53d8383044e24dc49c891113ae32c4430850d14c61d2c29c864d120a1e9c3bb8a7f0d2a27f453a8d3f1d1619bc53e8a67146621d40c38bfc93fb064c43f86ba920b1b8443988af118a29fc04c8a7490c31b8405e802b145e3e643638a7b07061ee46d6804b052a361451b802f1ce641cc00182e10ef201e47718d691e1623140c28a33215629d2363c2951b5a012c39186c68f730a5405e802f1ce63e643708dad00961c343908a7b0d8f3fe46eb8e70852b02f40178e730dc200ac51790730012000c00c8f9900960b846d681e303c229641be86c71ad201e403a850d14c628dc3a585390f7224dc829822705721c3452082950f491ee632681910dc224444eb810101fe036453785b114ce02cc519866f12091b1e7cc86e1017a00ac5178a5906fa00bc73990730012000c00c804b05c236b40c286c70a161d2c29c8a630c9a1ee449b891113ae2184482ca75213e2dd2430c1850dc2072c7458a331df6299a3dcc0bd000636b400486e114b21b1c3a585391f3200ac517837d005e39cc003801900960b840f181e120a6089c15c870d0e4229043d586f514f609dc13d88450f8a091c0a684308d8f06147cc86e1017a00ac517837d005e39cc839801900960b846d6802503c607842868a4b0ef23b8c43986c71466072c0d88a75146e15d43dc893720a6089c15c870d1a3229023dcc6e11222275c80086c114de193c60846c78dc23b8c439837d20e6078c0f086af14821d343d2870d0e46089c6d98a7b126e24e405989111962428a05ecf990dc2012c1708dad004a07940f086c70e6e1d2c3a687490a1a292c5208a7d0ef201e47718d69014e21cc0c28051146619842028265128a251c49089d7143e050441f85c914ce16c4537886114b21abc1be837f06e202f43dc890513f9218602586e11b0a31f40e78a3714ea28bc34586111b3d1b1e7cc86e100960b846d686c70a1a015405680a7030a42b403a8e73146e218452c8ff903aa073c0e48a7b14ea28bc51987211c8d2186370804b05c236b4363850d00aa029c03a8a37215a39cc0568185098e14e43268a631f3221843d287ab0eee0a5443986cd14fe290453a844b0d220ae446a85691bd61af2430c6e11f321b1c28680550b6e36b402582e1014e42b473980ad030a131c29c864d14c61c34374872317d229ec05785d714ce187c6d98a2f03a2031c53a8a49213e15a43d98c9d18611b1e7cc86e100960b846d680250ef201e477187a51ad2029c439870d0e4a1c8c0c2805100a639cc53d8a3314821b1c52c837f0d5d1b1e0c2804b0dc2361463e81cf146e29d47238a2e8d5f07940f082b9198505ce0b986c710c21aba771c7a70dc61ea276bc7750f51306638d8c189d7b1f2c42a4ea18c6e16ca098c1e303c204c2738c2f51d7933e60f281e119f1389648880fa9bb71f3c1004d998c9e1b026c4d035149533ce0e88633022d332e3528e249907078c0f380d7016a0ce46cc80fa98b7078c0f3844101b60ce25ecc9371272275c4fc86c10a3e1e4a5e3c6df0dba19a434d85b2977707940f1899785061534142495383ca0784274c73f04c106fe4bc848a82c7))))) (q (q (q (ReplayFast.packedGroup 6 0x14c10f8a4114120af4190c9350445095e690809900961b840878a5905ba02f453c80ad014e06140ea807914ea298c74b89330dc60af4281421f8982081404c86e1021e296405e8a7917d20ccc28687ad0dca087c634860b101106c637080bd14f2076453d871d040a02640878a5903c607848398021044e24dc49c8911196206c45f483330a1a1eb43e58809012a29f20d8c09900961b840878a5905ba06c20ecc2050132012c370810f14b20b7405e8a7903c607843e2813717ea39cc4b190730042089c12b8937066624440d8c0af019a04045198185030e12842348a36826f0814370810f14b202f453c8019005e0014739833312c6095a04cc6e1021e296405e8a7906b6026400c802d005e001401580071f3239cc517896307060ddc53d8a490f8a095c199409986b61b8404c81fd040a3e6452481b106f20ddc5298a7b092e28ba04cc35b00961b840878a5905ba02f453c81371f3206c4529846303b20c8453d8bf51ce6258c24b8a2f20e60ddc0108a490f8a095c19684a109460ccc18281d5039206f443988ab116e004c52a8a75146628dc53f8a7d1c6a0fc4413865901321cdc6d142578dc2043c52c80bd14f200940f281e303c20f7420d82571481125e370810f14b2073c19480c9211216ca194cbeb19560462190c1d900961b840878a59026e3e640d88a5308c60d6c16e80bd06f20e0c5248a2f018e073c5f48beb0232173c25085b30ba2107c20d82958eba1bd20ecc1371f32012c370810f14b20b7405e81d914f61cd41c18d21145e361466c81cf1ba214320ecc6e50e1a1b8409b8f990362294c1ad810f14b202f453c802503ca078c0f08bf51ce6076451783770042292414a8201066629041ee8257857a095c12e4295804241cc37286e30e1a012c370810f14b2118c16e80bd14f2078c0f080af0016034406685b314ce28cc7c58a750b02194c0cf8295064209ec2518a4110e60af43608e6904490c863f68497064220742fd8354852b012c370810f14b20b7405e8a79004a128466383dd1b2d076602586e1021e296423182dd039e12a44098c3d199e04620d8c35b0dc2043c52c836d06be0dac53d8a49145e031c0e78beb019616ca09bc35b00961b840878a5905ba255464b823f14f6294c372836f06c628bc09acc771491043e02586e1026e28ec01682d903fa043c1ad88fe821f1b8405e8a79021e29d444d8025026a01440298a33148206941fc898a826b1b8409b8a3b03fa012c16c802d017a29e40878a751136009414a8a2f17da06ac09a8a3700ea36dc05381b10ace28cc0ec8d7f13a22d941948a6701663e140a08a7d07ba0fe452085278eae09ea194c6e1026e28ec0fe802d004a132400b80af01a20ca20ecc6e1026a28dc09b8a3b005a012c6db81b114660b6403a80a70ace043c53a8295145e06ac5f681fd017a29e444d81e103ce195c3298a4b14ce142c5f485b101a2298c0578a6f14921a1c29386bf210e0c5209ac6e1052a28bc025813714760b64016810f14ea11e40ad86af015e1e1409a8a630a162fbc52581d90c9e033c53341358dc2043c53a81ab17da04dc51d81fd005a02f453c889b009615bc34786bf026a274c06b80d917e2294c5378ca10b621c343958a6714f621862e08c668f0b1abc05786e1021e29d414a8a2f03562fb409b8a3b03fa012c16c802d017a29e444d87851496142c531856f0d1e2dd409a89d301ae03645f88a5314de085465085b1047a1c343958a67070e29ec5408a488f0b1abc057815b0dc2043c53a8295145e06ac5f68137147607f402582d9005a02f453c889b08f2143c2bd850d1afe2fbc4e981d911b2257406680cf01f6292453380d7203e294c3d98ca10e5629ea357c6e1021e29d414a8a2f17da04dc51d81fd005a02f453c889b0096078c0f3801717d213243738a4b14ce32842bd864f14a635fc06b844321050a563708137147607f402582d9005a02f453c810f14ea226c0128861146e066414a850d149601e45f7857b014e070c6908a331ce6195c79686c113a627445c78bf116ca25f43578017095a13243738a1914ce328411f8a5307560e7c5f08a7b14921e14540c7b318cd1abe01286e1015e031c194c14107ea292214ac6e1021e29d40258137147600b44308a37033207f416c80bd14f2226c0f081e70a16131c5f48a63205602bc06480c10ade1a3c5248a671466149c18a86531fc6258209bc6e1017a29e40878a751136012c01281e503c20b1c09b8d211ce61c7c3578a8120fe0a544988185033206940d58b9f146e28cc51780750056030405182d314820ca412e8a4b07ba14a40ac4a818d5e1b8454046af8dc2043c53a81371a4239cc79680bd14f20b1c44d852d18e2292a14ac6e1017a29e409b8d211ce61c7c0878a751e5a159c163889b20fe40745ec89e6826f1b8405e8a79058e043c53a889b009604dc03c80750a1a298c51b805503321a3c14a8e731e5a1c7c80e8c1319c90a56370810f14ea012c09b8075146e066405e8a7900f2298c2b7850d098e01540178e97170a16dc37186e914f6422c29c80170bae299a09bc6e1017a29e4163810f14ea226c02586af1466014414a813714be13040178b85014a029c2db8a7b03860b4c5178a4112660ca44f341378dc21abc5198051052a02f409b8a78852b1b840878a75030a06ac14a80a48d5f) (q (ReplayFast.packedGroup 6 0x29ec1c88a530b6229bc06d817b149202c44aa82191f32149c04c80bd14f2012c0d88bf5060239cc28689631b663fec0cf8a7483631b840878a5900e229ec4aa8f99013202f453c81e303c2006401780fd1ce6243c4b18f7a80e3149c04a80990dc2043c52c804b092e01c453385b1099229bc0d88a3b005a07f41c687b9002e294c51b80af019e036c0ec8a3312d6061c71245278dc205ec5248099017a29e401281e503c2079c02a805100a6292c5198a410e7a02c41ff8cb504c906c637080bd14f21c740388a67092e05ec52480990096043c52c82dd036224c449c8b9f1962095c53e852714821abe1018d9a8a4f1b840878a59017a29e401281e503c20af412e903507ba0ffc5258a330ce607244e4425791121ec440441b18dc202f453c871d02f602640f181e10446089c15e80190042290452f82030362095a038c6e102f6292404a80990096043c52c82dd017a29e40f181e10f66407c4af893500e2294c1c68f990e3a088c81082bd1112290453e85038406014c6cd40718dc205ec52480990f66407c4b08911016a125c3fa809501e2012c0878a5905ba0cd481d83b3037a03ec0c285030a1a31f45f78a7500a201c2281c6e1021e29640258055191e1ee453a8193146d06f602586e1021e296416e80d501ae28dc0de8d8500ea11a40c08cb31b61125e370849682f70254370810f14b20e7453d817b092f188c30b907082f70254370810f14b20e647cc80bd14f20e7453d871d070a0864529809900960b740f181e102f60064113892f12ca0764537849701aa035c51b81bd1b0a01d42348e4303020a7c2a9877c892f1b8404c810f14b202541ce8a7b070a294c0f083991f3202f453c871d03c605ec00c8227125e25940ec8a6f0b62299c49c8cb1126e244410f804b05ba079c07e80ff067217240c284371da220220ecc1e303ce40f20bdc1d9012a1b840878a5907320e1410c839d14f63e6410280bd14f2012c0128be90a1a292c63e8a75112a0c040288053146629040cf82bd02f50c0603c82dd17de029c2478555053d076604a86e1021e29641cc8f99017a29e41ce8a7b0e3a087c102809900960b74057800b000a033412b8a331ce636cc0c2819f015a04de68e8a74812b026402586e1021e296416e80bd14f2025451d802d12aa07f464b823f14f6294c372872d1ce641cc18081d9026e29241968333061602bc00580d1019a11743dc8a671466128451b818503aa035c53a80fb0b02194c5b141378dc2025451d802d0096043c52c82dd03fa08fc3718301168a2904281813686031b8404a8a3b005a012c0878a5905ba07f411f872d1ce641cc37186e7192e294c4aa8a7b01e202f453c81e107ba125c52080531d92106c211840b002e292453e8a5501a622243d885b1060229ba24bc3dd0dc2025451d802d0096043c52c82dd03fa08fc3968e7320e61b94386895514f6325c04c80bd14f200940f281e1026e292420f840914fa0c2c39d8889065e09940688941140a299a09bc6e1012a28ec0168099021e296405e8a79009600940f281e103ce04dc18a895f12c2250c48882650e7a292c24b80550f7228da24bc6e1012a28ec016804b021e296416e81fd047e1cb47399073192e294c04c80d701f606140c98ec714e904de3708095147600b4025810f14b20b740fe823f0dce02bc0588985002d025604c86e1017a29e401281e503c6078409b809507ba06c452082bd04ba25045b38b83092d06c61ee86e1149202640878a59017a29e40f181e103ce10842118a3314fa02c418a895f126a06c400c802f044e258c73941b183ce02640f086e1149228cc058831512c224844af893500a6080c07881e30362131c3ac8be901a6175c2ec85390dea34843868e730042089a0d8c04b0dc2043c52c82dd004a14345258bef0cc206140a040958dc204dc524804b021e296416e81b1012a29f43578a410406014c29346af81321b8405e8a79004a07940f181e1057a140c357825c8a07012c370810f14b20b741ff83e7146629540e48ea8812b026437080bd14f2078c0f0809514820af428186af92822d9c24bcf051b16088a04ac09900961b840878a5905ba02f453c81e103ce080c029827b1d661d643768a550a1a292c00b83eb00f231f45f78095015e029c53a8185062a159c5f68655211d06c6370813714920264025810f14b20b7405e8a7903c607840f38019005e000c00280071ce6258c1138931173e2efc0d88a7b092e29f42818a411d6629541f58315016228cc0e48151094211a409545038dc202f453c802503ca078415e840104b9125e02586e1021e296416e80bd14f200940f281e11b3622dc52084a3057a09741f3845d14a906c60f080190132078c37080bd14f2043c52c802f1ce6258c1138939196224c45df8b9f20e6001c0048003026e292410e804b05ba00940f287f50e6a06c437a873703b220243d88a7d1b36290415e826083b3012c370810f14b20b7405e8a7910e622544a584aa8363026437080bd14f21eb480f880914ce22243e48a7c826f026437080bd14f2078c0f081d914f61c7410f81b1003200bc09b82271ce61eb43e5893920e629f465883f19112202210fc0990dc2043c52c80bd14f200940f281e303c20f7420d8a41057a357a0d8c6e1017a29e40ec8a7b0e3a081404c81e303c206c452f82570016) (ReplayFast.packedGroup 6 0x39cc38d828b2042066c72843019d6230743968c690a190a2e00e871b1de106f644486e1095a1bb426384c11dca292c7398a490cb61c6c61640bd8dc2299c0388a2f004a28ac4e98a750b0e06a405e81bd056e0b241618a45147629040fe8d9b1d4e29f453d8651201d06f63708025145606a42c38155002e12b426384c1149639cc3278491201e28ec7d58a7a82ab1b840128a2b03522fb40f181e103fa08147cc8a49003602d41bb8ddc817b1b840128a2b00e228bc53a81a90b0e2fb453385b30f06274c4a680af0026004405e8a7b112a403c35f864d0ca619443278685146629f45258ec1084a1d546cd850b0a7229240aa8a4114c616a41bd902105861a3c34687970e1a28dc53f8a451de626ec0928e43114a0a2a05ec6e1004a28ac0d4858717da299c2d989d311ea3eac7cc801b0592024c04880bd043e124452f87290379087e370851d0b7e292c35c850b0a96298a0dec0650dc200945158bc50a0231a42fe8a6300d201ac51b9013148902f6370802514560b2400d81a917da078c0f080d501f2243c49a82250e1a1c7c7798a5e80e31b8403881b10026032405e85b314ce29d430c861b14be29ec3948ef3179506c630586e1004a28ac0f181e103ce0464088835b074a0ea41cd838f01aa3e6453d8a4914a61c741648223126224bc5df8965067a178c3fc8a6f063216c42de8a6680e31b840128a2b03c607840f3807114ea02f408785b120d618fc537835b074a0ea41c781111f3229ec52980d50e3a0b243ef8223026f347c19e410f8dc2009451581e303c2079c2d98a6717d618cc04c835b074a0e6c1c7811114f63e645248a5301aa1ecc38e82c9044624c44978939177e25946588317067220241ee8ed2817b1b840128a2b03c607840f380af018e032452485b314ce026453d87b3017a0d6c1d283191f32257c38e82c9064102f6370809914f618cc0f181e103ce26e408b8a5301aa0d8c18c895912ca0cf419c87d9086e29fc45884a8813318cc1d488c316ba2f2a038c6e1004a28ac4e988f50b0e012c0388a7b0652004406480c11f5616cc5338a331f3218e45e586530346039c79586c1146e39cc663801f1ad62912038c6e1004a28ac2c38071019203045338a330ca6068c8074071912a1b8402580991492009451585870b9e2fac08c80170b66190c0fe8e731f321c7c164837900e1026610280c70b9e005a038c6e103c6078411189391962202403885b314ce2fac3d98095818e2922038ccb1100e1b842d880c91a3629bc08c87df1f9e173452980e519d5012e37080251456078c0f0835b074a0ea41cd838f1f3229ec5248a530e3a0b2444a8223127232c440488070f661f7c83840258dc2012c05e8a79021e296416e8071145e00ac0e781370ace34746908a751ce63cb4012850d14c6380c02a8cb300ea28dc675868f012a274c35f8d0317ca41da04ac137004a143429584c700aa1b8405e8a79021e29646908e7312c601c4517802b0132012c16e81e103ce2d9c4ae8bf1012a3e640d88a41040609ec00b83dd043e02bc18a8a48812b009428684c700aa1b8409b8d1d14ea34847398f2d017a29e40878a5912c602545338071145e073c04c804b05ba25541d2902b14f6331c6048a4883631b8405e8a79021e296409b8d211ce6258c04c81e303c206c2012c6e1026e347453a8d211ce63cb404a8a670b66159c0878a5900e228bc0e7802b00960b7405e8a79004a142c5f78a4b00a2002c02984af0c9e28cc5f58a4107520e6c39e8a7b149226640bdc7b3016e26aa09bc6e1021e29640388a2f039e00ac02582dd1b0a33646e580aa812b1b842d88a6f021e29640388a2f039e00ac04c804b05ba02f453c81e303c234746908a751ce6258c796809517de00340298a41026e25045b38bf102f63e640d8c2bd044505ee370810f14b201c451781cf0056026402582dd017a29e44aa83a5192e29ec6638b9914a504de2858a4b0dc202f453c8071145e00ac025810f14b20b740e78bef00a6290439e80511466032401281e503c2098413282bd07ba0ffc51d8a49074a2f3a04ac6e11a3a29d46908e731e5a02f453c810f14b2258c0388a2f019213240e7802b0132012c16e850d14c6380c02a8cb317d201d40fe86f3040633ac7cc85db1482191415e904480e3012c370810f14b20b7404a852700e229ec4aa8391043204dc51981c902f60c040de80ad0146299c7018075019e2f020bdc6e1021e296409b8a3303921df404a807114f60e4452989551f32026402582dd017a29e40f181e103ce00640178e7312c6089c49b892f172225940bd8a670b6229bc06d833d0bda13cc2b3856b1ad201e4531417b83c2006404c81e30dc2043c52c807114f625547cc80bd14f200bc7398963044e24c45df893717221df404a839114a605ec524804b016a407c0d885c501ae13d451b85671b0904de3be86e1021e296404a807114f60e4452989551f3205ec5248099017a29e402580b1092e299c0de802f036239cc06b89631b6628dc0cf81371b0906f63be86e1021e296404a807114f60e44529895504323e642938099017a29e402581e303c22fd418081bd1ce6298c4b180210ad6089c4b889368efb1b840388a7b17da41cc53a8a5f1a3a130447244978dc201c453d84c9092e2fb48398a7514be347447244978dc2043c52c809500e2))) (q (ReplayFast.packedGroup 6 0x7404941698dc2009451583a3073e29ec7cc81310e42187c00f8eaa80e31b840128a2b128201c452c82cb02d228bc43188e9148204f41f98a331492030410288e490c71b840b48a2f004a28ac0388a59059625040f281e11296290409e825f14661cdc39e873b0182292c53e84c70cf2005c37481fd0de63e642db895910e6221444d8897109a29fc53a8a7b038e18f440c88630db125663708025145625dc4b681e503ce122c2418185035a05640a98a750832046c52a83c1087e209453f88a31099252e3708169145e01c452c8a1b12ee080c4a588ff0182005c37684c7099209ec5258a67084e10b45248a7d0f6a224439c865b107d252e370835b0b6e252c51d8a49047e031c373801691ff1b840128a2b14660684165848b112229f43ab827b082e295409488fe92971b841ad85b706ea28ec6328a7a91ff1b840128a2b0596122c2408885113610dc21e843914fe29d451b8a5303761a9470e41698dc20094515807114b20b2c4bb81e103ce069c0b486931482080c474848b090221cc442889b112e224453f8a7514f629f431e87bd0eae09ec2148417085a292452a8a33016210e418a8a5312be1fac49a881d10320e54386907f1f3123a610186e107ba09ec3768757002e29f41fb83fd1ca11a4e370802514560b2c4a0813d14661a4c1f98a49040a0334472c017098e204e52587d7808a40d2349c6e11282009451582cb027a28cc0d3832112ee23d40f281e104be1cdc39e873b149629f426386790a72122c43988851136225c53f8a7514f6165431e8e7317ae00741f6c471146d05a6370835b0b6e0e0451d8a7b03fa319209ec1e503c20fe46d3407186421b840128a2b13e2250447a81e503c201c40c2813902d228cc09e8a410586010405e8093206a098412e808f1492292c39b873b07ba0fb428584c714fa29545318017052601a42a680c70e1a28dc517879108be006c43984a309cb0e6451d413d8dc205a45198071030a0c844e986af14fa04f451781d3037229d451b888f0cb21b044ad86bd0c163cb453d868f14be1ca46378a62827b1b843578a7d02d228cc4a080710272061419089d3124a094c09e8a7502da070451b43218dc20094515857f0ae6279a0b6c6e1004a28ac330865f1496299c28587590b62298c6108a6f00d23acc06c869314aa04740b6413d8dc201c44e9818502d228cc3578a7d04a629d40e08a37128204e448e83211496131c3ac8017184209ec0578eb302790c86370807113a606140b48a330d5e29f41298a75038228dc4a08139004a28ac48e88f50e72010c4cc84ad002e02bc09d8141023a0f742018a5504f6292475986e31b2629147cc801b1ad5094e3708025064228aa0b4c94100e204e40c286e1004a28ac4e988f5039a06cc0e28a75146e28bc5f6858702d22904357842114fa09ec44787590d82195452541698dc20094515858717da0b0c238801d0036297c51d84c10e5a08fc11c8d93071a3eac00b835b043629245298a7b019e23a41298a67011e05a464144718dc2009451580930122011403489e6837b142c53141398dc2009451581e303c207f410282031f32292452082c9017a28cc0e681b3038a29d451b8a2f02aa006c1bb8a67044216c449b8a6f1222400205ec1e503c211c2038c6e1004a28ac4e9894103c607840388a2f017a16c42648a6f037a29041618527002e07f437982051f32292400d8377044224dc4988911177e04e453a84e514661e16058819b0bc9139637081e103ce19ac2ed81590c7a0f7421284e514f504e6370802514560b0c4f888f50b0e06a40498091008201145198a4b0272142c2a68a628a4f1b840128a2b03ca078406880cf149228cc238c04107fe09720dec4c90dc2009451582030d5e005c53e80af01a2033c2eb85d30bb22924519819b080606f453a832197da161c44789fc837b1b842d88a6f03c2079c0de8873118622c453d8a7f0c2e1ec41bd87d71b4a0c6a0dec6e10b6229bc0128a2b03c2079c36f8d6f0ace1434531850f20661d647398c210dea41cc00e84cd0e1a41bc4c78993177e243c18a80f906b60d8406c84a914a611c451b40bd8dc201c45178025145625040f181e10b66299c05e81bd0a4e29ec31e88c31f16294c3c28a7d06421fe452082031f563e6400d836b044224c44978bbf12ca204c20d8a490f6a407a409c1e303ce09ec25386e30dd610dc40c87d306751fe637081e503c2097c1ee840109560e7452447858dc23e2c52988c30c7a009451581e303c2079c3578a410efa12ac253835b074e0e7421b8f991492006c11080b5126224bc5df8965062a0ce41ff80d7146628dc3388e4c8a4f1b840388a2f0b66299c05e81bd004a28ac4f8894d128207940f184970a4e21cc444887d14fa29fc3578a410efa129c21b846d08d628dc522806705051df63708025145607940f083dd084a173e12e80411465149e3708a2f0b66299c0de8491064229f43578a410a4e1cf42b38d3f1495149e45e86e1004a28ac3c8875f1992292c285866d14c61dac3b38a4514fe2f4434e846b1a09125e370871d0e3628ec52f84c106011246370802514561e4c5a5857f13cd0c8637087370e761ce45208a4b040609ec2638c5c837b1b840128a2b056e0b241618a45147629040fe8c971b363a9c5298a7d14f60dbc3d788890c4606f400b80af0602) (q (ReplayFast.packedGroup 6 0x1ec452581439cea29f2038c6e1004a28ac4a081e503c607840f3807114f2050c4e484e914b2218c206870d0dd21c943938723002e39cc7cc8a7b015e007c5c18a410576283c293825d1262299c0208bbf146603345248b858f660c6a5c1c6e103c607840f386af04f629f420d8a490f620de46a8831a881b2504370807114f2050c43184e914b227240128a2b13a610345c18a4104061abc13d80170dea308453e841b084217645198a670fa2197c4608e491c1625c42b38d8f14fe298c53a868d10f2068c35e4b838dc2009451582bb055228ec52281fd1b263eac11f80170dea0e942ec8a2f0fa222ec4b587a30a1a1ddc1eac3d514fd218e3708025145607940f087370e961d345258a41008a0992206c1430dc201c453c894103ca078420687370e9a097c520440d93921b840388a79081a14344318a5f1503162c27f855b0f49218e37080251456292c2748a5900e229e42868971118a29d42be88af14fe25040a189c912d629f4540887313a63cb435b86c10d1206a40d18a6f145e28cc2d880c110c528163708971118a29d44578a7f10e6009451587790f4a162c2a98e731e5a1adc36086890d2206140d48a6f146e28bc294c0e72029103637084e914b227240a1807114f20094515894d1282142c5318a051bde1eac3af85670b2e363c2948e7314ea3cb48088a450eee29fc206887910fe29f453d86af0f7a29043be8854881b1b8453184e914b2050c0128a2b13a625b40f281e710ae1a343c086bf030a06a467581a3145e11a451984a709520304206838f02a62954529811b08a20efa502c6e10a16298c0128a2b13a625b40f281e710e622bc45d88c514fe29f453a868d0ae228142cb85291ce63cb435f8185035233ac0d18a2f14660304818815314aa046c41383c0940b1b840128a2b0a16298c2b885391b0619347398f2d0d6d13a64e481430dc201c453c8025145625dc50284e914961d2c5c18b8510e62e6424581ad034229d45198bc78b3633f25ccc6e1004a28ac15982bf058a29145208a3b040609ec69580170dea0c9c2ec8845101e1f425c2c6e100e229e40a189c9140a2e0c2748a4b0a16298c3a58025145637bc3d5875f1b1e29d45c282b3057e0b145228a411476080c13b829104712e163708025145606b44bb894d03ca078c2458899110e29ec53f8e0b148a01ac1434b838dc20d6c2db8a3b03fa08fa274c6e100e229e40a189c9140a0094515894103ca0784287850d09d225c439b874d14820afc5bfc04504c1281637080251456078c0f081e70e1a1ba439287270e46005c7398f9914f602bc16285b7003e089449b893112222efc18a8a49019a031c0688a33145e411c7808a6689d3143c28689c90dc201c453c80251456274c43984e914ea06b42be8a0514be1c94634858b0c1613fc360855b0caa1e945b1c74914f913a643986e100e229e40128a2b128207940f088b9115a22fc53e8a7f14f62d8c52082bf008a13a25b1c9410286272454086e100e229e40128a2b14362474101874d04f6005c0578b6314660684021814096c71b84067841514ce29543d78b5d904e20e2540c6e103ca078428f85210cb619841328a67146629040678e22940b1b840128a2b0af2050c0388a7913a625040f281e1035a3cb447490650a3e195c32a8265146629f4520874904063cfa4e4c1430dc201c453c80251456274c37684c70026132437384c10a1a292c5338e7312e215e44398863117622e452c8a75130b193c47448638a1a25c44398a4b0dc20094515857914ce274c4a681e503c629f432d886314b223a453a88ad0b1e29fc3d2875f0ef229141598449050923a63708025145606b479686c090c71b845338a4b14fa196c4398025145615e450d89d31182231453d8a750cf6187c3d786c1107e06140d1873f14662904210815882871b840388a79004a28ac4a083dd10c629644748959028629045178963002e131c373850d149625ac4a5804512a629f24b5c749117625c24b1c6e1018e030452483ff146523a637086e90de61bbc10282031492290420083ff14fa28cc45d8f190f56373c3d141438dc2218c52c83dd00e229e44e988e9002e02bc4ac8a410286257c53e88bb12c61d242868a4b12d625c63d585550f4525ae4a081e503c21b840128a2b008a098428a87250dca39cc00e88e492c71b840128a2b1ca629d45f681a912c61c3439287270e4639cc7cc8a7b070636ca4b1c74b11761b841ee895914821bd414983d50f56292453f852907ce21444168a5492bf1b8420284011ca111760668a4887ab1b842858a630e96009451588bb1ca61ef43d58a7514f6159c5f681a90d1a21fc35f414387ba1b840128a2b05760aa44a58a3b148a143439382391b26325c524830708020ffc1f38a7d1466295445d845d1bde129c148814307a925663a6827a92971b840128a2b05760aa451d8a450e4e364c3bc8a49080229f43a488bb0f4523a61ee86e1004a28ac25686ed098e132437886e7098209ec2868a4b14ce39cc5208579008a007447282a904aa29144cc87790c9e1e946c78a7491cb1b840128a2b008a250447a8953012629f40d4819b117629d46578a3290c70f7437080251456250447a88e914820afc09e83f307f628cc5248a7d040a03343e58017066612b426384c90982292c5338e730af201140b48a2f034e) (ReplayFast.packedGroup 6 0xc843708025145627c44a088f503ca078416183d50286056438686f5108629f439d825f04c20fbc0228a55149640c420943bf81761b840548a79064201c40038009000a00640128a2b13e2250447a83bf04f612ac52082c311fe28cc0ac81430e1a1bd42ea84e507da39d46c444e58dc2009451582c314fa1cec3fc8a7b0fa21c7427241438dc2009451582c3064233243c98a4b0e76050a47fc6e1004a28ac4a088f5017a010452480930736066c51743bf81761b840548a7900e2001c4b6894103ca079c1ee83d514821abc610841b0842102c53e8a491466295447f84a9086e11a41df811d146d23fe00c86e1004a28ac0f181e103ce0d6c47f8f99059208844f2893114f62efc48148ff86b6001c00486e1004a28ac018803504660e9c5178e730dea29ec0cd80b120e61eb414540bb8dc202a453c8071000e00240028019004a28ac43980bb14b223fc520827b0d5e30841ee841b0842102c53e8a491466295443b888f111229fc53a8a7b08d605b425483a713ca0b247cc416d924a247437081850382074c51b8a2f02da047473e49e58dc2078c0f081e706b60ea41d38a2f1f3202c41108d4f062923fe43983210dc20094515894111ea0b0c1ea88ff14fa0fb481a8093011a292c0c2850b094e298c034806b146e11a452243ed8dc200945158041008a28cc5258e75030a06cc1f648ff8dc2009451582c310e607940f0873b111e222412f8a7514f610143fc81cd14650f56370802514560b0c0f281e107ba1df412f873b14f902ee43986e1004a28ac4bb89410596221444d8897112229fc53a8a7b14fa18f43de86f50e521cac01e8f990176290409e8a33038e19c40ac8bd7179902ee370827b085a0f7421488ff06e22922054c071000e002400c89770dc202ec520827b015229d46c78e1114f60f5452c89e510e622041e687a714fe1dd428649e58dc2363c7088a7b0032001c13d83d514b213a41ee827700122f445cc8a7f115a1eac3d389e50eea29f4729850c89d31b842744bd18dc200945158483090a0b140d3840c97331b84224843f17070b3452249e587ba1b840128a2b03c607840f3870d0e4e3e641bf8227058a24c42458bbf034228cc2138a4912071ec418b43d58dc2363c7088a7b07ba078c0f081e70d5e106c4628a7d1492396c3d587b11f321c341bc82271a9e0c5a054c071000e1b8405d8a4104f6009451589d30152142c531857107aa29643578c21084229f451981a30cb2240c3608bed1e5a254e517803314bd240e370888b10f229ec53f87231c150f561ee80070012274c4bb86e107aa1bd448183cd11261ef453e49038dc2009451581ad0a16298c2b880091206193429c85971ce63cb435f868714de16c453386510ca629f42168a3292071b840128a2b035a240a054c071000e1b8405d8a4104f60f7400480251456274c4bb850d149615f40548a59035a0f5437a897110e6211453e8655120723a43608a5f17da20de0198a2e87ab1b840128a2b035a1c9c3918f9914f60dfc1628899091502a637080251456292c2be850d04f61abc610842114fa28cc32a81a3140a1c943918e7314f63cb405440bb8dc2009451589d3128202ec4818a5907aa1434525896b12e2011453e88c512a629d4154857d0caa281452243d58dc2240c52c80bb07aa29d42cd8e5887ab1b844818a5900e2002400380bb0dea00140128a2b13a6247441b82930f92292453383d5146602dc1ff804103463b821eac8bb0f561b842128e75036607147a083d5145d20de37080bb00e2002400386f5120629644f28a7b004a28ac2858a630ae200144e9896d128207940f081e714fa222c5c18a670b6217543e78a6f14921a1c30784010d7e1adc0c281a9034633ac5178a33206200c40a98a551f32046c15d83c1106e097a5c1c6e114f629f444580251456298c2b885b50ca2186c3e889c916ea29fc0c281a3115e28cc3d58e031d81279637080251456142c531857113a625344608e490f7a1f0c3d1859714fa299c3af8e730ca23cb44e48a7f1c162914154901093931a3443c86b6920701c4004800701761bd400c86e1004a28ac4e98977128223d40f281e111aa0afc09e825d14660114525850b14c62f1c53a81ad0ae202442a5806b148a173c3de87c31c1629f4533904b0ca21af22e7c0090dc229ec1e6848b09d30e041bf840d945e00c451d43cd8dc229ec44c90491ca629d205dc78300e2001c00280190dc20094515894103ca078c0f081e70e1a1c9439386e50e4639cc7cc803d14f60aec50780f112622efc1e68a59027a0dfc2068a4907e633e412f8315062e01143d885c90e8202ec48189e4881b1b844a0802514560aec09e8a3314f6001c00289d3081a0f741fd833314fa042475f86710c9a19e453a8a4b0afa2264474440d8dc225040128a2b057604f4519801912ee23d40f281e104ba0114525850b14c615b4206833306620e24084830b02b2054409284138cde28dc53a819708e110363708a7b06fe009451582bb0856104c53e904914aa20c46df8483032a06b421b843f087628dc53a8a7f148a1a9472f43cd8dc2009451582bb03ca07841e68a4907360ccc1ee841d0b9d0f36370802514560aec1bc80bd1466071420683dd08020f9c0a88a7d14aa22ec42783cd094d10363708025145602f451981e503c2079c12e8317008a)))) (q (q (ReplayFast.packedGroup 6 0x412422947fd83ca078415f83fb04bd114e006800f0dc200945158a1b00be016c5258a330cc206841fe883f0f5a114c53c874d0e4e1bd2229c6e1004a28ac4f88977059612443fe848a815301c4005800d0006003c01f8a1b0dc202a4520805f00b614345258a330cc2114c53c8739134e28ec7d58a7b1112279441f8403149207cc3728d9293cb1b843d687b103e629224d3c0710dc202a4520805f149600fc0078003001a002c286805b1466114c53c87390642009451589f111ea0b244cc8093030a066c0d18a2f14ea06c4087906b075229ec38e88890f252666370802514560b2400d801f145e297c47f8c1718d123fe19086e10e1a1ca43c9888914f5114e33086e1004a28ac4e988f50e9a0fac7cc8965081629d40d184530126007c52f87251501114e4e983eb1f32139447f440b8dc20094515894d11ea07940f18d8f1f5223147398ee3003e1d7c3ba877914fe29141578285012610dc229818514aa102c25349658dc20094515857d0af229d47d48a5e87d71d34370802514561c9c1f589710afa259247fc74d0dc2009451582af148a1de447f85670afa1e9c4b2c8c514e923fe3a686e1004a28ac4e981e303c2079c4cc8a050e1a1c9437287231ce629ec00f84af14ce16c4537861309ae089c49b892f12722e444b28cb109e617b42f78805067a1ec45298a49070a080226bc6e109ad13963a6853b0dc2009451581e303c2146c28a83eb1f320abc5228a050e1a1c9437287231ce629ec00f8413172224dc11384d786b60de41008a4888271b8427a84ef0c26187c26b43eb8e9a1c9c11c8eeb140a31fa054c071001a000c01f86e1004a28ac4e9894103ca0784054825d04ca0b0c15d87370e7e29e451d8a4b0e4e08fc1d2850b0a5a3e0c02e8a2f14c6396c53a8a330ae221cc5f681a913f902a600186e1004a28ac2028a3300ba1434525873f10860b0c4a58a7880e31b840128a2b128201c4002800701521bac20983eb14f21d343a48863148229f41ee83fb08020aec52c8a4914760e6419943eb8dd61cdc00380050dc200945158a1b13a60c8415b82cb05920b0c5228a59147629047598031006a07cc3ac875714aa20c45178e73149214345258a7d07d641cc27288ff14ea06a44d2c6550d8123fe37088ff1076209c53f86a108d61dec458886c91ff1b8432686611fda28ca272c6e110e621dc4478a7f14ea1a84235877b10d9104e05486eb0dc61cdc03880190dc20094515894103ca07843fc8a790642104c09b8a7d0eae1d54272413790e61b840f181e103ce224443b888f1112296453f8a7514f618f440c88230fa61fa43f5835b074e0ea45378a531f3228bc06d81370441210e0f281e116fd1fe639b86e1004a28ac0f281e10e961d34272ca4b16fe2902209c0a90e6e01c400280190dc2009451589f1128223d40f281e10f1e104c525850b0eb21d542998a63148229f42a6825f01220f74202818502b228ca209c6e100e227c40548737092212ac53d86eb0dc600640128a2b11ea104c5198043012606840cd81a314b228bc53a88c3075218f441144138dc201c44f880a90e6e12442558a7b0dd61b8c0038009000a00640128a2b02da39cc38f8a3b006228bc839840d14ea18f420981a714b2230c1d3882288271bac3708025145625dc47a8093008a29043ab8a7d09ca19ac2d9841314b2230c0e68eba88271b8420944e58c7a1b842ed85b31fda2964209d05709160f741fb8c1e881b274c47a840c82db143c2868009000a006437080251456274c47a8033145e05b453a8bed081b06a4832809282db2f142c48bc30b6602ee33585da815301c400380190dc2009451589f103c607840548a79064202ec0b68a5905960efc0ca81ad034e068451b8a75145e28cc01880331f3239cc38f87930f22089449b8b9107da1cf439c8a411e7e29f21f6c3210dc2292c285866f14c615143b384f309de29fc30585b9096a2f5c4c088a9134a184c53d43bf8dc2009451582cb0642001c004801913e225dc47a809301220a2c38684ab0dea29ec3de87c514fa29241fb825309150a2e19086e10f261e44291854d13cd094e370837306e210320b6c6e1015229e41908071000a00640128a2b11ea0a2c0c2816d14fa1abc52082c307da024a0b6c28b030a02ec37080a914f20c844e9816d146607340d981c514ea28dc5178bed0d821afc32a8651134d05b6145818501761b840548a79064201c40038019004a28ac4e983bf056e0b241618a451476290475980311dca09ec52a8a2f14920f740b6825314e90efe0c286e1004a28ac4e988f50126024402080431482292c13d841b0816142c1ee8a4914aa298c0b6854b14ea196435e428b8dc202a453c832100e2001c0028019004a28ac4a081e503c2104c519828b14820b0c1ea804111fe02f41308a490e760ccc3e58a7c85171b842098a33077e02ec0548a7900e2001c0048019004a28ac50d89d304f61abc20d840b07ba29f45248a5509ca1fe41648a3b006200d45178e73033602c4839825314ea230c53d87b106f60a2a3fcc3210dc2009451589f111ea1e4c3c887391496142c531854d0ece024453f81a3116229d2272c6e10e1a1bd43d684ab14f6230c4558a7514fe19645ae44ab8dc21c7438d8a3b006a297a209c3bf01761b840548a7900e2001c00480050032104c6258a408827) (q (ReplayFast.packedGroup 6 0x22ec1a2878b0f1e1c3438d851f14be256c4a48a74868b09d41ed83450dca276245dc6e107ba10a4245837514910f6e3708275068a0d6c1ba833314910d16370802514560684244848b05020f8c5c1423586421b844a08025145604f45208757034227c44bb83eb003e1bd452f870d0e5229ec44b837f0f221224245828107ba0f8c52282cd04e9043e14680a900e227c44e989410dc208d47cc810f10e622ec45b88a514f229ec53f832103621c74519879107b61d9c4f3410f846a3e6414680a900e200fc3708025145625040f281e303c2043c53c834500ba016c2868a4b148214ec4b582610e1a1c94391851b0a2a39cc53d894b803e1e1e112840b9726104a1a2c6e1021e29e411a8f99051a02a4038803f004a28ac4a088f514660d1402f850d149625ac4b28725081639cc53a801f0346024a087c2351f320a34054807100160034001800f007e1b840128a2b13a6250447a8783064206c4519834500be1d5c2118a4b12960fac42a86f50d6a16c43348a6f14ea068c2ef810f01251ad628686e114663e640128a2b0b6619f42298e730e6a007c0498185033602645174453983a162426c8c0e87d71b840f181e103ce1eb43de87cb0f9229ec5248a670e3a0de405b82231a9e0c621a2c6e1146600945158a4100c61df405e87550a6a3af452441b1807e1b8402e805b149640d4520404b830a1b840128a2b112a06a435a8a7b145e012c194410f8dc20094515801b003e28bc52f810f14ea225453d8bc507523d7a087c1d3183a06c408787c90cd2176a11ac28d015201c40068003007e1b840128a2b13a623d47d58a7b068a290402f875700b6108c2868a4b04ea28cc1f58a7906420f6c4a58235148a09344d3808f0f0e019c44a8a3708a629d24d3c6e1004a28ac0c28189094e117c51b494b8dc2193432e88550f92299a3c3c28d0dc202a403883451482017c28683eb14f20c8447a803f004a28ac04789d3000600347d58a7b1496016c51983db08461d5c13a823512b629141268a7500ce28dc229c1c11b190f6e19086e1004a28ac43988bd14ea068c6404345851a02a4038800f007e27c44a086e103ca0784130825d0e6e0d1443988bb114a29e453f8321206a292c285805d14c628cc3b383ff0f2229243868292868b079401f81e104c21cdc12e877d0016003400186e1068a29e481a8a4b00ba14d4519885507fe1f2c524434587d61e1c72d428d815201c4001803f0dc20094515894103ca07841ed834514760a3452082bf04ca0b0c52c8a790e92252c39388bb1e961432146c6e1068a28ec0548071001a000c0078025145625dc02f875700b61434519828d14b20b2c15981a114f229143938239052625c410a8a4910e6228452983f51c2a29fa146c6e100e2016c519805f149614340548757068a28ec0068003001e00fc0128a2b123a108c13a83eb14f20adc522824714aa114c37282350c9a195c42a88bd14e908d6370807100b628cc0548757001a108c13a824714aa002c48e803f001e000c02f8a4b08a61b940f98a4907d214341f58a790642009451584e5145e0e9411a828d094612844398185134d13960cd8dd488a71d5c370802514563bac37a83a50f9228bc533819b0cba114a1f5c72712d50d160548071001a00fc370802514560b2415d82c5055e29e45208a59148a1d3445d805f00b6108c2868a4b04ea25ac3bc8965048e1b9439187a70816215442785570aa619f441985b108d621bc81784a3068a1fc21edc0a900e2002c00680030dc2009451589d3123a0f6c52c83eb1f320b2415d8a791482017c2868a4b0a3e13921f5c6e1123a01c405483db14b21cdc005800d0006009451583eb14820b0c53c8727117625ac3d587879be214321f5c6e1123a01c405483db14b21cdc0068003004a28ac4e9805f00b6108c2868a4b146609d428f851507d629e43c382b7148a091c52a8129134e06140c481a3146e29d4351807b1d59269e37089d300e2000c006805f0a1a292c1f58a7900b628cc05484231f5629ec005803f123a256c53a88bd08a61b940f98855149219a41f48f2f14cd114e3708d931dd629241d283e91baa28ba1edc737001a003c01f86e1004a28ac16582bf058a29e45208a3b0e4e017c02d86f50526292c51987c91492147c0d08a67060f0fd479740a980e200fc37080251456250453e80a914b20ef452083db058a28ec183845287b71b8453e80a914b201c44a08025145600fc1de8a4100b628cc1fe81a100be292c330850d001a000c0078a1b12ee0f6c2298f9913ca29e44d3872314f641245b949e58dc2009451589f111ea0c844cc8092934f1d3437a89710f5a3c3a1edc6e1015229640128a2b00e2250401f83bd1482016c51981a100be292c2868003001e23d418387390a2a3e6453c80930036007c5178a5f0e4a162c6348baf1d410ef60f281e1057e0fec12e43078e6e1b840548a5900e20034001800f007e00945158a1b12ee247402f805b0a1a292c51987390a3e06841fe8a79027e1c9c70d811b04721bd44b8835b0f5a21cc2428839091610dc1de8825056629545228247042a0f641ed8411060d114e3708a7d01522964038800d000600fc0128a2b128224743fe8a4100be016c5258a330cc206841fe814108a61cac688823f14920eac0588a2e88a71b844a08025145629f43fe8a4114f6) (ReplayFast.packedGroup 6 0xdfc824844d1466016c2718185035a06540d38a75146e28bc35180c102a2120c21b84410876294c52a80e5024a05f20a8c6e107ba0f94730815089c71b840128a2b14fa113451984890916110421d844707ba0fdc5298a55146e292409280cd060a055c0a88331036a1f3c33d444d834233ea1e6c73f10850d4e37080a914fa01c41518025145625041a9805f00ba29042058a3286a71b842858a63098e04c40548a7d128201c415187f9004a28ac4a683cd030a138c520840b14662f1c53a81ad0352065c52c8a2f146e0b7c0608a45042e40c45dd901114aa10dc3b8844d14fe294c457838f01ca12941a9841d0611138e0c286e114c60a8c0128a2b05aa0bac522807f14b241345dd843b089206840d68a37086e295453f8a3314ea0494352817e879b131c0988f990dc202a453e87f5128201c415187f9004a28ac4bb83cd14ea2f1c519840b14820bac52c837f209233ea205c1e503c20104202825c879b1b842858a63098e04c47cc80a914fa250403882a30ff2009451589d3129a23d44458571079a296416f8a4500d61e5c04886bd003e193452f85970a710f3637080251456142c5318571015229f444584c702623e6403882a312ee23d41bf8dbf091629041fb83fd04060b545248a33148a0334035801700320242098c6e1015229f43fa894100e20a8c3fc80251456274c4bb894d05b607f417382f1148a290452c83fb0ffa1cfc1de813d2092292c01f8a330a16131c5e38a6314ea15c43cb81ad0d7a173c32880170a4e299a054c7f5128201c415187f90dc200945158977015204c42638e5314ea102c51d872705ce0bc41498a4114b229241f98375079a06b4245440b8dc200945158131098e02a47298a750a16298c2b8894100e20a8c3fc89d311ea102c392879d1ce614e400f8f2d0c9a19e451981a30122152c715440b8dc200945158131098e02a47298a750a16298c2b8894100e20a8c3fc894d11ea078c0f0829314920de42058e730e42007c7968223126e2e4427985450a8e40440488a45035a0b7c52c440b8dc2131c1498a4906f2394c53a80251456165c29c8d8309c619cc33c8019006624dc5338a33145e244430d81a31df504c6054894100e20a8c3fc86e1004a28ac0f181e103ce1434525853b0262145c022851d1482080c17382eb1f3229641bf840b046a088449b893117222efc28a8a5f09820a4c37a8a490f5a1f2418c8a67015e02d441b80168a2b1c84209440b83c6078438687250446102c73941319496250403882a30ff21b840128a2b11ea04c41838f9907ce1c944d38e7287cf292c28686e1004a28ac11a80930ace15f42bc8a7514be22e460e84c109f6156c3d042358dc200945158019003e006c52f8a2f0982162c11a8baf0b650c1e4a0807105461fe43708025145623d40f281e103fa1c9c17382f114822964130825d19f2235428a83dd1492004c37884c101260ccc739801d073e28ba098c0a9128201c415187f9030a04c42d883e70e4e0c1c7cc43e78f9213243708025145607940f082930dea292400882031482097405e83dd146619dc0ac43078a1a14ec525807105461b840128a2b128223d40f281e303c21c34392879d0f2a39cc26e8579003e02341128065126e15945c884130a36098452082d505d6291452c8067035a28dc3518a748263143429d8a4b00e20a8c37080251456078c0f08a6702621c3439287271ce63e642578579129504c62d98a4b0a1a02a44a0807105461fe43708025145623d41838f990262159c2be857914ea297c2608c1d09b213ea183c2a30ff21b840128a2b03ca07840fe82e705e2290452c825d19f223540d383dd1492004c3788a2f073e0cca098c6e114ce16cc29d8025145604c400c801f046a04ce2608a5e82630a8c37081e303c204c45248293095a130473987210f0d04c60c282a30dc2009451581e303c2079c3d98379044224c45df831706320f740578133146605640a8867114ea277c0cb8a59146e0bac0928a4107ce2952054c94100e20a8c3fc86e1004a28ac48e88f503ca078401f800f0006003405486f505261f2452485b314ce04c4520826104ba33e405e83e714b228cc52a82f105be01747cc8a450a1a292c28a8235012602340c2806500ce28dc353845f051b04940bf42358dc20094515801f0036297c517863718d104c601f86e1004a28ac02f805b05d6292c5198a5903421974183410f87ea0502054c03f128201c415187f90dc2009451588f503c6078438687250e4e1b943cd8e731f32007c1128937172202a4520805f00b60bac5258a3314b215e40d08092815300fc0f281e104c209741ee88550a6a1434525853b0af2146c20940718dc20094515894103ca0784038803f001e0034054828d021e296411a8a3300ba016c0d8850d1496290453c853b04c209743a483450a36145446a8a7b0e1a1c943938e731f3204c4205c01f081508d6370810f14b20a34054807100160034001800f007e00945158977128223d409e81a11482017c3ab850d149608d453c834514f6259439287271ce63e644d3c579003e024a4b2c6e1004a28ac0d0829312e2292443983751af50d163918e6e846b1b844a08025145604f45208757034223d41908093011e08d451d834514f61cac737434586421b844a08025145604f45208757034227c44e98977112e))) (q (q (ReplayFast.packedGroup 6 0x24c45df821d0f06079c52082ff07aa0c1c0ac8a2f015e00441bb83190f5a1bd2046c6e1004a28ac025814314ea2504038894d054602a42858a6307ca29142098a330cde06c429c85951ce6007c2878185064227c447a81e303c2079c38e83e7044a28bc49b8931034e063c1c1907317222efc52c8a3709e60b4476083ed0a8e2904524878d011a0f5412d8159015e0c521f3c0a90e3a1b840128a2b0096050c53a894100e22534151850b14c60f945228413146619bc0d885390b2a39cc00f850f030a0874190878313e20f9c3c880c1060e05640a98a5905fe105450a812b126e2e441f6441385461b840128a2b03420f2c52c82d114810f9e15186e1004a28ac444889714fa2964149830705a2292451980bd14810f96035902287971b840128a2b081602f436243078dc206c433780c11d0a05640a8c3d51481050e370850b14c60614054832100e20a8c0128a2b13e225040d681a30352065c52c8a33145e28dc0d880c11cea29f4447815114f61c740a1879114821dac1688a4482a303141d485b301ce18e4089404b843a02a403882a30dc2009451589f11282143452587d71482080c0258a7d0e720c1c37a83530e3a1c7c53d8a5f0f862f142d98c69178600cc2c48151145d0d4e19082a30dc212443c6887310ee223c44488910ebe29fc53a8a7b14b21a8431e87c30b661fa47678820860f080c0c280a906421e0c03882a313e22504370870d11fe12443c6873510e621dc44788910ebe29fc53a8a590d4218f416886d90dba155c1838421036219ac13c85b3049a1fa42308df8860f06143708025145628cc0c4819b146e28bc2368eaf0752047e436812907961292025c6e1128200945158071054602a452587d71482061410e83210f0623d408f804b0a46146c098870d0dca0c1c51981a10312066c0d18a59146e28bc53a88bd10aa19a42d986b501ce18cc002803302260ea439a43078dc200945158a4b0fae290408f82030a1a14ec0c2832103c607840d883071ce6007c11289371722241427a8a2f1e5a03046688a74860f1b840128a2b060e005c0608a2f0352033c53a84530b650c1e0c286e1004a28ac002803302b228bc3388151835229d2098c6e1004a28ac52587d71482080c286853b0642078c0f081e705261bd452487ad0f7a1f241f58a7b14ce28cc38e83790362088c49b893117222efc18c901f015e28bc00b80190066104c739404b8dc225040128a2b00e20a8c0548a4b0fae290408f8203043a0c844f8804b0dea1ef43e483eb14f616cc519871d048606c4248878d14b209e4439889510fa1d7c168824d14ea29fc230869d105a21b2025c6e1128200945158071054602a452587d71482047c19089f111ea1c34372849100961e3208fc6e1004a28ac211842d14b20684519404b90e61b840128a2b109e21540258a59034206b4519867114e9012e10183210f060a8c37082d1148a1da453f882d049a09e401f80030016016c02586b50cd229d2054c07105461b840128a2b128223d453c87f9015229ec391815114fa22cc3de811f14b20bc41758f9914821df442a830705261bd45248007002202f45198f190ce219dc1f28a750b6606140d48130860f25043708a7902a229f403882a3023e29641758a410efa0bc47cc80a914f61ef439187f9004a28ac47a8009098e004c26484c10a1a292c1f285b31ce608d40c2857911ca04c651783a917d5047e3708a7902a229f40548a7b128201c415187f9004a28ac09883531482047c51d81fd068a131c5258045060d047e3708941004a28ac03882a314f20d4c520813d14661fe40548a7b0262054453e87bd11661c8c4bb896d11ea07940f081e707ca143c26386790526235442a884d1492097c20c882506e21d0452a83c10902278c21e8915023d0f9637080251456292c02283e686a7250403882a30ff21b840548a7b0262054453e87bd11661c8c0128a2b13a623d410182e705aa0d147cc800f098e13041f38a4b1ce6145c0218521146610b413c884f10aa0934416867114fe29d444388e882a31b840548a7b0e46250403882a30ff200945158977106a05441a98a5907ca143452583cd1482080c17382d51f32291411a843b001e00242db84e310e6224c8258a750eea363c3d0443b8dc2078c0f081e71c6a1bd452487ad07ee0dc418b8d4f04410f96370835314b205440548a7b0e46250403882a30ff200945158977129a142c2638a631c6a29241fb83e51482080c17382d50dea3e6452287c306e241345dd9011089216cc2458a37086e1d7c53f86a90fd221cc43743e58dc20d4c52c894100e20a8c3fc80a914f61c8c2638e3514920fdc0a88025145625dc20583bd146600fc5e38a751126122c129837106e628ec51781fd19290d4e0a886e1015229ec391894100e20a8c3fc80251456253447a82f105d60b7c7cc8a41148a0f34525850b14c601ac808853f215202442cb801f1ce5054637080a914f6250403882a30ff20094515894d030a04c452c82eb05be2904522840b079a28cc525850b098e0174531807f178e404453a87710352065c53f8a2f146e3cf477785b28263061439186e1004a28ac0d081ad146629d46c788bf0c7a1e8436e8d250abe1432054c07105461b840128a2b12ee25043fa80a914fa04c47cc83530a1a292c1e68a4104060b541758a4514b2) (ReplayFast.packedGroup 6 0x131c28684c90b661a6c3708071002a28ec4a0802514560a8c0548a4b0fae29041678a45098239cc378832112ee23d40d3801d20ae39740498d6b00ca010c51b8a33036a04c478e8488812b0eac798804b8c0e045200ac0a9064201c415186e1004a28ac4a081e303c2079c02584ad001e00242638013002a132437884c10a1a292c2d98a671ce614ec3eb871f003e2904112893712622e445df851509ea241453d8f2d0b7a16ec5178a75011a29642db8319149205a4199832f19c61044185408d83a60262025c0a9064201c415186e1004a28ac4f8894d128202340d880950e1a1ba4372804b017a04e4520842105a209e4522824d07ca298c2858a4b04b629f439c8877111e22240a1878d14fe29d453d848d101a1d7c3508df884b721cc370884f10aa20b43388a7f110629d20a1c8730dc221dc4478a7f14ea11840e684a4827321cc0d886e1004a28ac0f281e10fae0f545258f1914fa1cec447825f14ea257c0e68ce0817b02a4190807105461b840128a2b13e225043c98791017a29043eb873b149629f42858f1914c622943b38a7e817b02a419089f100e20a8c3c9894103621b840128a2b129a10841688279148a09341f28e1714c629fc2858a4b0e7229f44528e2c8097025437286e9128202a403882a3011a06c4025821d0f0600943708a5905fa0bfc09883bf0b6e02f2098c6e110e6224444d8a7d14ea10b465740bd928202a403882a3036225dc37083bf017902564a080a900e20a8c04681b1009608743c18977004a1b8404a8a5905fa0bfc10186f5025e0efc2db80bd802e122c06680bd149104be3708891112e415453e40bd8dc20f741ef82cd04f102564a080a900e20a8c04681b100960c843708025145623d404a8a7d0526292405e8a410fae292c2858a63025e29d40988e75027206cc00b8a37003211c2098c6e10526292400880c10dea28bc3de8377126629ea097c6e1004a28ac1518a410fae292c0e6825a817b1b8404a8a7d05262924054807105460094515894d1282078c0f081e704060b4437a8a450f5a1f243de83e514ce29ec531871d06f2142c11181311262171c5df8318812b02a4190807105461b840128a2b13e225344a080bd0dea025452082d1148a0f94531850b14961ce41a9871d0e3e29ec52f87c3178a16cc6348bc3003200cc2c48a2f14ea2fb4447840c812b250403882a3015202f4025808d012a06c419086e1004a28ac4f888f503ca078439d825f0802257c52480171c6a006453d80910e3a222414540bd8dc207940f08205040629241f38a40812b25040548071054606c419086e1004a28ac47a81e503c2024c00c801b145e030400b820314821cec130408d809602a4190807105461b840128a2b12ee25344a088f5146602341e58a4104061bd41f58a7d012a29641688a4507ca298c2858a4b0e72010c4f2801901250256370802514562244226837106fe292471a8a7a811b1b84519804b043a02a4190878300e20a8c0128a2b11ea1b940468a5905fe02542868a4b00860c1c0498a750032007c00d8a5f145e1ca460e845314f616cc12180c90e72176c3348a7c812b1ba4386804b01520c8403882a30dc2009451589f112ee25b447a850b00be298c05e812f077e0a2c2db80170122122c00d83f5012a28ba097c6e50e1a1b840128a2b03ca078c0f081e710e6224444b889b14fa29ec53a87290cda39cc42a884d003e0f742148417104a08945248a55078224c41b8812f204d02f638680a9064201c415186e1004a28ac4f888f5011e024c2a6801f0f22297c44b8142811b1b9438686e11466012c054832100e20a8c0128a2b13e225344a088f5011a29d405e83071496142c53183e5148a0b44520840b07aa010453e808f10aa15347b9430781520c8403882a30dc2009451589d311ea010c32b8093003e297c3948a7b112a256a05ec6e114ea1ba451980a9064201c415180251456274c47a864d017a292c33e80430b62024c537801f0bbe297c44a81438e5229ea05ec0a9064201c415186e1004a28ac4a6894111ea142c29a8a6307ca29141688a41008202f40498a490032006c00b80c7145d023637286e1146602a403882a3004a28ac4a0808d028629141688a4108161f5c53e866d1495050e3708a33043a02a4190878300e20a8c0128a2b129a23d41f28a630a16292c021808f0126019c00c801f003628dc35a8a5f145e1a8c0e0863f20d6162424d86dc811b02a4190807105461b840128a2b129a250447a808d14820b4452283e514c6142c5258043011e024c033801f146e297c35181c1183a162436b408d8dc20094515840b07aa0fb453e404b843a02a403882a30dc20094515894d1282012c2858a63028629d41f28a45011a1b941838a33034229641688a4108160f5453e866d07db22f442a43078dca1c34370894d004a28ac03882a30152142c53183e5148a06143c189f1128207940f081b10cde14e42ca8735060e29641688ec111863c645208a4914fa0f9e39d840104bd0c1e31e83210dc2009451581951ada28dc53f88a917ad0236370894d004a28ac03882a30152012c2858a6307ca29140a18a75030a25042098a33036219bc29c85951ce6007c0468a7b1c6a292412d820305a21bd452c87bd087629f212dc1e30cde0a8c0d885390b2a39cc38f81e10dc20094515801f044a)) (q (ReplayFast.packedGroup 6 0x3c5f88b67059a28ec1d58393074a29ec5298a590c26225c5cd47878b66132437080251456003c5b381e303c200cc321878714f21e54386872d1f320b24111479598d23bb23c3cdbd0e4a2eba1f3c35b0dc20094515800f12ba2d9c0f181e103ce16c453383e714b20e941cd83a91f32292453d87b3063202bc05b8a33038a1d9c52f84c1006618dc0888ef30e1a1df639282230ee30b2453c47678dc20094515800f16ce078c0f0801f20491d062608033002d0f9e37085b114ce0d6c0128a2b001e25745b381e303c2079c3a08f99058a088c110870d0032007c52f84c10c6e31a4282850d1db214ac53c8a1514f638d452481431482080c37a8df10f5a0f9a0a1c1e103ce050c1f985c9062d1d061ad800f17e2259c4ae86e103c607840f381fd00620eac1cf839314f6292452987b302720c5c80c831914820f741fb83f507be29fc05785bd14fa28cc52a90370eae016c41686f1098209ec4278e7305ce21cc53c871b10111c7e0f281e300ce32a2362c8b519a51ad631e88a91c52208c3f48c848d271cac1d38cd48b9f1ef42afc7e9113e20622a2c3e50ed62f9a29fc76b17c5149e35f89d511ee314c611808e8a2f0b2c35980250a16292c2d5864f0aca1b047ad875f13aa148c629878e8a1f3324525446f8f660d8c4044453914a06cc2524415832e3b32209c3a71a1d0fb61cc8eea87d7111419d42cd8592078c0f0871f05990f9e0578318878306a41e043d5839a1a0a1e5c377203d0f0600d8090877f1eac771874b1bad0d4e3a48cf4860f100448142ff83c6078439082cd803e0892145c7791711096e4eb85de84873a6c12e416d83f637ca0b4c5710b86171c27685430a8e3ae20a1c1e103ce0fcc18a413983c2079c3d983f3062d04de1738970826306b444c8d98825f1a7c31986d6817b0bc46c78ec48153215442988a5106501c62a5808e802b1f2c7dd400f928200943708a2b00e20a8c054800f002a29f43ab87551026290200ac6e1002a296400786eb0dda1b8c377873701520c8403882a3004a28ac4f88977128220d444887fd09221e3c520826f0eb209b42868a4b025e28ec1678a450ed229fc09880bd02d229d4271894906b639cc11d871b043629ec3f58e2882630a8c3708025145608b40028031066628bc52481a704a6138a097c00f0dc225040128a2b002a296439b87fd14821d64525850d13e201c415180a91122124437586ed0dc60c844bb82430e3e29ec52f8bc518d205b40198a33145e0df42264015801e1bac371873701520c8403882a30dc2009451589f1128223d400a8f99021e29043ac8757149629f40978a33008604c400c8137012612440cd871f12a504c600786e1128201c4054810f14821d645258025145604bc51980430eae29f428680151f321bac37686e30e6e0a8c4f8899913ca04dc0d1849114ea1c7c4a48a5e825f1b84007894100e202a40878a410eae29f43ac850d04de00547cc86ed0dde1cdc15189f103c6078409780171332030406680cf145e292453383770f6a08846a7901e825f1b84007894100e202a40878a410eae29f43ac8a4b002a3e6437586e30e6e0c8415189f1003204dc248871d0e3e29ec0b68a5e821f1bac377873705461b840128a2b03ca07843eb83d504c2097c525803f00821d542998a3314fa257c200815913c2292200ac0a900e20a8c3708025145625344a0810e801f02a403882a30dc20094515894d1282005451d800f14b2043e17182d7148229143eb83e513cd003e3708015147607f4054800f026229d40a18139148205a40878897025e29ec118c72b0de905a63708025145606840d38a33145e030481b410f8dc225340128a2b00e20a8c0548015147607f4007813114ea050c09c8a41059e29141f28a630a16292c19089f112ee23d4087870d0dca1cac23787911c2e29ec39c852314fe29f404788a31176213c1408855105a121c3388a5507c628ca087c6e1002a28ec0fe800f028601c40988a75027229041678a45129a009451582a301520f9453182311ce605a4517850b14960c844bb891d11ea1bd40878017007e023c0338a3703763704529821b088234e411d410f8dc2009451580af018217640638a3314ce2924021865d021d05a63708025145600740b442318e5a25220b4c6e1129a00945158071054602a41f28a630a16292c19089f112ee23d40498e5d007e010c291801714661e3c066828114920dcc2444143801e1b8400a8a3b03fa02a40388025145600c41188a2f0dea069c09783be82732504054807105461b840128a2b027a28cc0d880170a4e03042d98a2f20ae1a4a098c00f0dc2005451d81fd015201c41518025145625344a081ad11360efc05e8a4b0a16298c1f28a45059e290409e8a330362005c06680c1149228bc1b98692817b02a444d86e1004a28ac0d6832100e20a8c4e989410a1e1f5c2868a41012a23a43608a5f0c1602663968c68812b1b8432b864f1466299c0679036801f02a419089d30dc2131c26484c11496299c739800f14ea226c4c2400f8dc201c400a8a3b1282009451582a30152131c52587d714820b3c52284c11ce613242d986e70de2004c004800f03fa0c844f88977013228bc319809514f61c6c44b87931c2e1ce453f8a7d114602f445d8279109e20b412640bd8dc200945158185032a04440738a368133) (ReplayFast.packedGroup 6 0x11542288a4514aa0b5c2048fab000a0cca0b2c7c501f61b840128a2b001e23643058bc50c7a39cc53a801d03523bec0808a33015e3f5209dc72b0275050e37085ad14de1cac07d800f12ba407c3d687b514fa04ee34988b70bf2206a07dc6e1077e03ec52c83a70f2e29ea07dc6e1066e29e419083bf03fa0f9c517835b004a28ac0078bf112ba236416581a7028629ec44b87e50b66299c3fb8a5f098200d4396830114ea03ec00b813b12b62e3c4be848b0f8e2924066832714661bd422683f914fa1d5c520413b877e07f4370800f11b22fc40128a2b06b60f9c517833714f2069c0a18a7b112e1f9453387f714be00d426080fb002e16cc1808a7512ba194c2e08a33203e117207dc6e1077e003c46c8bf1004a28ac1ad83e7145e0cdc53c81a7028629ec44b87e514ce1fdc52f8035098216cc1808a750e5a07f400580fb0c9e292c6f88d8281f71b841f38a2f001e23640128a2b034e0d6c0a18a7b0fca299c31186ed01f600fc1df8bf1066e29e444b87f714be00d426085b3060229d43968ef3059611e4190895b13aa27445c788f712862d944be808f036241740328a3303be10dc0b2813b146e046c0bc46ed8dc20efc00788d917e20094515835b07ce28bc19b8a79034e050c53d88970fca299c3fb8a5f006a13042d9830114ea0b2c19080b30b8628cc376895a8fef188c00e871b17f91f96370814314f60cdc53c832107ce28bc1ad80251456003c5aa88d90b6229bc30b87e51ce6007438d90071ae51f9637083bf028629ec1f38a2f001e259c1ad85b114de076452983871492185c264833714f2225c0128a2b034e07f45f880350e5a1e5460e85d10ba629d437a8017007e14dc52587e510061ec453e875714820fcc4c547e58dc20efc0a18a7b07ce28bc007896706b6076452983871492185c19b8a79112e009451581a705960c842f885e91d3e1afc51986ed93aa1aa64a181b082870efc37083e7145e0d6c0128a2b001e259c46c81e303ce1cac1ca8a530286299c2d884c914de036c19e85e31ae6006400e8a5f178a1e520a1c6e1077e0e84524872b004a28ac1f38a2f034e07f41ad800f12ba236405a901f02861eb43da85bb148229f40808757003a04ce09986f4866f0efc37083e7145e0d6c0128a2b001e257446c8337074e0e8452c8a49034e1aa42d98a670f3602d480f8e730b761aae00e81008d531b841df8337072a294c1d38a590e4e07f41f38a2f06b6003c4b381e303ce16c426487c314de1bd406d8c5b0e960cf419c8a450a1a1f4c3f2843708861de453f8a37114e1aac4374337877e1c9c0fe86e107ce28bc1ad80251456003c4b3895d11b207840f38a7b0f2e29640d383370b621324537861703b2294c1c38a490d5217c46b980fb0032007405780b1002e297c519803f00b601746de8ca71482292c4a483f3057e33e453a8317128e22642be87f71f9d1aa637083bf14f60f9c517800f12ce0d6c19b85b114de076452983871492185c264879714b21c9c0fe8bf107621bd43a48a7d20921ec440143b18dc229ec0078bf10f5a1f248248802866f1b840128a2b07ce28bc53d879714b2069c1df835b001e23642d98a670c461e6c739801d0202171c2e183b10b920cdc05a8a53070e29221d8c6e1004a28ac39b874d0e96290452582bf0af201146ac4337877e1c9c3708a7b0f2e29640128a2b07ce28bc0d385b30f3639cc00e8a670c460d6c00788d91df628cc08080af0b8e170c19a83b10d521e7411680031ae607f45f88b550dea0a4c1928a7d209225644018a41066e0afc46a8bd112f2250c1e68a4b02d3142c5e38a6302d229d2354c5b30dc229ec3cb8a5903ce078c007896706b6406453f83e7145e299c3118025145623641df879b1ce600746b980d7146e1aa40d381010b86171c06a8bf116aa1bb4263850d14961dd42bc84ed099620346c78a750c96226430487d31005203639386e1004a28ac3d287a105ce22844568a4114fa29d4022899e8f3b07f437080251456005c81b803f00ba290452582bf0af2356439b873f052629f23cdc727098236f401a89db0e651e5e1df86e107ce28bc1ad800f12ce25741c6839914a629240ec8a6f0b621f1c53343bf8dc20f9c517835b004a28ac0078b6703c607847cc801b044e088438682a305920b1415d82af14f229645208a4504061d343cb8a7b0ece297c6de83bf0f4a124c3bc895900063a5a3cbc6e11f32009451581e303c20d6c0078b6707ce28bc00d8221059229e415d8a410e9a080c1628a590546089c38688d91c9223046c78dbd12e229d4739803d0a1a3cb40d48df1015e04021f3c35b0dc20094515800f16ce078c0f083e70b661e1c73987971f32007c1668767044229e453d82c51dde29623cbc7970f3a0d6c1f387871ce616cc26486e114de003c5f8896703c6079c0fe83ab073e0e4c1d28a7b1492294c52c86130e361f7c80c8a79067629fc2208a4505b61ddc3cd88030f5a1ec45b186f48f3721cc82487490f451e5e3ce835b07ce1e1c73985b309921b84537800f17e21e5c53c879b147607f41d58393074a29ec5298a590c261f7c5cd880520921eb479b479b8dc20094515800f16ce078c0f0879a8f3b0d6c1f387871ce61b840128a2b001e2d9c0f181e10e1a1e5c53c87271f321e6e00f82268f2f0d6c1f387871ce61b8453780251456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x945158e730b06224c30581a70e6e16c42fa85f714ce19446bf89d511ee250c3fe8a410e9a1d6453c850d14960b2c28b80651cb9077e13981450dc2050c52c80fb004a28ac1a78e73069a28ec0fe823f0546077c305863d195a29d451781ad1126160c00e83290b66299c1f585f50bee194440d8d7f1bb2275447b809100ca10ec28584c714c61bd42a68799135e29e221dc6e1004a28ac7398583035a1434525804514820b9c28b8a7886530d3c73986e1004a28ac0ef8cad145e007431e8a750b06050c52c8893035a182c07d8273069a28ec0fe823f0546051426485d30dea005c29b803f149619546ec41df81f609cc370834d147607f411f834f1ce620d40a2814314b20094515800f11b2207c41181df145e069c00e83eb0b6629bc19480af01a217941b98a4887d71f4c370814314b2003c4b381e303ce1fb43f48a5314fe0d9c1f543298992176c37a80170a6a1e64137875c83bf09cc0a280fb03be16c426480c90bb60ca421d8114869b0d3c73986e1004a28ac00f834c869f09cc0a280fb178a0d3c40f434d8dc2050c52c802514560b1410e8273028a03ec0078b6703c607843658221195a077c1b285b706e2207c0648a53001a292408a834d065d09ce370802514561ca43958e731f32007c139443b830a19340a286e10286296407d8025103e208c3ca88730d9a39cc53a843b147607f411d823f002e1bd41a8821b059e14dc228c14b00c510ee37080251456160c796800f16ce078c0f082c5003e08846ec803f0b6d0f9e0a281df099232b406485db0c9a1b840a18a5901f60094515800f16ce0064003803100663e6473982c504e60b3421d882314f21d2c3fc88731f4a292c4a28a750af2275c47441df995a0514370814314b203ec0128a2b001e2d9c0f181e10b66299c1f381df003200c47cc82c504e6088440f83650fda294a1f3c00f12ba1b840f081e7015e03040638a3314920ff43da831a83bf32b40a286e10286296407d800f12ce078c0f38ce3022a294c06a80e70c0e28dc40f84430e560ce41b28f98828b1b840a18a5901f6003c4ae81e103ce1eb43e187bd0f8a16cc53e8a4907ee0c5c18d825306e60d740578a2f19c6294a0a1c0fb0dc2009451581431f3205145178cad07ce006400f8a5f09821ca43ca8f2b1bd2077c66a85b1018229f4533845114650f9e3708145145e32b40a18f9901f609cc66a8a7d03be1f0c2d98a6707ce11441eb81c51465077e3708145145e32b40a18f9901f60094515800f16ce077c41188c114f20b3452f8033069d1146007895d0dc207840f387ad0f8a292405b841388060c6a1f3c1431f3209cc3708145145e32b40128a2b001e2d9c0f181e101d2181c5298e4503be29e43e282c914920d7c11043d7979605e60028112828b050c7cc80fb0dc20094515801b02f209cc1e58145035229d431e8f7487971b840128a2b0036003c5b381e303c208141018a4914820ddc1dfc2bb044105160a18f9902f21b840128a2b003609cc0ef80fb001e2d9c0f281e1028a0d3c73982cd14f22304411863d0bf229d42d985830992174c37a80170e6e1d3401f8a4105763ba21a7c4c1178a26ec3ca42738dc20094515800f16ce078c0f0870d0e461dc411241df82863e6407d86e1004a28ac0078b67103e206c5e288c11ce60b3453c4179801e257437087ad0f861f1453383cb149105160a1802501e200f439480fb178a335400480051f321b84515801b001e2d9c0f181e10dea207c41188c114f20b24110837706d6292452982010fda1d742d985330bb5050e07d86e1004a28ac0fe872b0286299c2648fb50f861bd453a8179145e2fb40d481df1f5608dc00c8003000a00d4739858307ce08545228327077e1d5c3ac85cd0d02207c2098421069e0d2c4178273094209340a283d687cf1b842d88a6f03fa03ec00788d914a6036c07f8361149231cc5e743bf8dc2009451583270e9a1d5c3ac8a7914fa292c15b888f0caa1b046ec89d5008623dc5198d6b084228dc19bc1b302b10c9e370802514562904154832714f21d2c3fc8a4b128a011474c43278dc229040128a2b05520c043c18c6b037a1d72180c6e1004a28ac3a4875514f2292c0228e9b0fad077e370802514561cac0a18a671f6a29d40bc8a2f03521f0c0fe84c90dea0a8c17182d705e229045228a79021e0c844a2893d18f231141f28a630a16292c3ae80450d26024c5e2801d1ce505e6370814314ce1f0c39581fd01f600c40648645047e0ca424f882282871cac0fe80fb0dc216b45378143145e00c431c8edb047e08ec16b849f1eb9050e0fe800f12ba1b840f081e702861eb437587bd0f8a29f452480b506360f7420184011466059652082e302a3016c13d41438dc216b4537872b01f60094515800f12ba07840f3813b14fa050c3058bc50c7a17e47398a751036160c0d4865110e623043608a7913aa250c0a88a49016a1ed46ca831b095e100c2008a4b14663ec4520415183fa03ec370815082871b8407d85ad14de04ec53e81430e5607f40128a2b103e208c3f688731182230c5298a7914ea0d841908bed0352194452486c113aa250c0a8c16503e6054419941658e5607f407d86e10026001478983ed047e043c52041438dc216b4537872b03fa03ec007896703c6079c0a18a490f8a059440f84130fa61fb453f8a530676) (q (ReplayFast.packedGroup 6 0x1b843d6814314f6188c1808a490f9629f41958a7900321bcc37580fb004a28ac00788d9006a39cc1e581011e0203fc519816905460aa415f8273148a2964529841d01ae28dc0d98e1882d3170c2e386e1060229243e58a7d028629ec3118019004a28ac0b48a4b0af2011439f8d5882d3000c00c86f10dd61b840128a2b001e2d540b443cb8dc2009451581a70352296405e8a7486571b840a18a7b001e2fc425583f084bf1b8413285b114ce0c0452487cb14fa000c37986eb028629ec0128a2b07060e041b78a3b14b2294c139825f030a06a40cd8a75146602f47608a790cde0c8425588890a1d097e01a8e730dc216c453383011492050c53d8623000a006407d8025145607940f0833d14661074195830514aa0fbc1a78945079a097c525873b0a1629e426d8e3b05e23dbc1a4834b068e128c2508609115e06cc358434f8dc216c453380251456003c5aa8c79043e0d3c531850b149615e4022873f07950d3e2b684ed0a8e024210fcc7913ae1b842d88a67004a28ac2578a4b0a16298c2b68bb7012211c4032821f146e38dc53a433d8166010432f8405123e102a139c0fb0dc2009451582a3055208dc10a8a4484cb1b842d88a67028629ec07d8025145607940f08273145e0c04524834f040a0ccc1ee833d0032002437a873707ce28ec1f58a4107da0e0452c841f083a29f4519865f033602cc020891f04c90fb637083011492050c53d8623004a28ac00788d907da296420e8a3303363bea1f6c3dd0dc20c04524814314f6188c0128a2b001e23640f281e1034e0afc0808f0104be170c2e48a33128e10ac50f8a7d209220fa1f5c0fb0dc20c0452482050666050c53d8623004a28ac00788d903e6109c52c8a330702069c77d43e78dc2050c53d80251456003c5b381e303c20e0c11082c9057629e43a68a40867b1b841808a49040a0d3c1218a5f09820cf437a424381f61b841808a49040a0ccc1ee814314f60094515800f16aa07940f0801d04e212b4263850d149614ec2bc89050a2a1c6c51d8a79047e37ec15182f11482296402281a7048509c607d820506660f743708025145607940f086f5002e1cdc01f853704e2292c5208063095e15e4132842b128a29f41e5c65b0a490d3e37083011492050c53d862301f60094515800f11b202bc0098011000a1bd40668a3303360cf4739801d02023e4c1c0836f14762964529823f192e29141f682f1064e161453c433d8a0a31a4295850c86031b840a18a7b001e25741bd87c684e71b842d88a67028629ec007895d03c2079c1398a7d0f5e0c0405780c1018e28cc2098a4886031b840ef8a5901f60c0451d81fd06750c0637081df14b2050c53d80fb060205543b3811514be1304779433b806208ec11f811505ae03a410d43018dc2050c53d80fb004a28ac0078b6709ae0db45208a53057603a417f8de914bd09ce37081df14b216c453380fb004a28ac0078b6704a609cc1808a5301d204546f48009000e00c473986f51f320b34194c74914f10c06370814314f603ec1b68363147629240fe8e0484e71b840a18a7b001e25740f081e7015e004c00880c70dea29243ab87b30636258c52042538dc2077c52c85b114ce050c53d80fb001e25740f081e704a6055408a80af018e423452441558dc2050c53d8031006605520bcc7671ce5045e0bc811684a71b840a18a7b001e259c0f181e701aa181c30080e901ce294c51b833d06721f6421b844f14fe295441688a510d5077e370814314f6003c4b381e303ce077c06a80e901ce294c51b836920f1077e37085b114ce05140a18a7b01f604546f484e90062055673987671f310516370814314f6003c4ae81e103ce02bc0638a4906ea42320a1c0fb001e259c37081e303ce050c52c814504e6077c53e832902aa207c2af87d307d61fb43038a7f145e294c222833b06ca0d7451d8de71491055637083290b62299c0a18a59004a28ac1298a75035a077c53e8273028a03ec3058bc5195a0c042fc85f50bee39cc517881b0b06007443988b314f20b2c0aa86f5098e143452585170c9e01944748b791cb90ca613981450dc216cc2648329195a28bc18086f5069b07f41e58f9886032f1473986e1004a28ac6568a2f003a094c53a8583028629640d681df14fa1d243ab8a7914820b2c18043298b66132437081df14fa09cc0a2814301f60094515800f16ce207c41188b3113e29e43f98329069e39cc1668a3b03fa08ec11f86f5042a1d5c17d43298992001400385db108e1bd2129c6e103be29f413980fb0c7a1b120efc273028a1b840a18a5901f6009451581df00320014004800707ce1bd45178737034e0ca440f882307d621cc2d98a6f0bb619342998a4b04a629d435a8fa50cd629fc53c8a3306420b2c1fe8043012623cc47d88f71a7627e44bc883b0f1e216424342538dc200945158a2f034e1cdc00c800f16ce2fb42be85df13aa250c3fe8a410e9a29e416586cb006a094c73943298dc20094515814314b2077c1f38a2f034e0514003827300121bd400c860b178a18f4739803d14ea224c2c183290b6629bc1298a4b0a161d2c3ac8a6314f2290416189af0a9a2ec2129c6e1004a28ac2c18893034e1cdc002801901f6003c5aa88d90caa177c4ea89430ffa29043a68a791eb6010c28e8a3309da17bc07f82531492109c5e743298dc2) (ReplayFast.packedGroup 6 0x3ec3708025145607cc1978ff3081210745208063044a218c1858a33008209cc00b8a2f128a066c00c803518f239cc2bc809282f305940ef85b3099203ec37080251456003c5b381e303c209940bc8a2f1492032410287cf0bb60ccc10086f50a66212c520850d0eba08d4507416583be16cc26480fb0dc20094515800f16ce078c0f0870d0dd21b940b28a4901a2176c199825f1f320aa452c8201083a29045078019002e14d403142a98dc2050c53d80251456003c5b381e303c20dfc162822284bf03ec37486e50dc2059452481df0b660344199832f0992176c3868a6f028629ec0128a2b001e2d5446c872d0e4e39cc53c8613064208945178253803a13cc2f784cd14c6142c525825314b20e046b9425386421b840a18a7b01f600945158201083e290453e88891991089601881150232005c0a6853500c61044135830b069208f20b2c6e50e1a077c2d984c90dc229bc0a18a7b01f60094515800f17e22d540bc8a3b0e5a1c9c0b28e7314f22964309832106ea225c12b8b9b100e29f452985ed09e6006400e8a2f0192045408c85db01ca094c33481da82f31b840a18a7b04ca0de4517878702f1059637281df0b66132411285db0c9a1ba438686e114de050c53d80fb004a28ac39687271ce629e4309832102ca094c51980b1145e00c408a81190372005c0c281d3146e03bc01f8a75192e22544ad8a4513aa0adc47b841484a70c8426486e1028629ec0128a2b001e2fc433b867514fa292c444825719920dec5208a2f006240da0b2c6e10e4e29e419086e503be16cc26482250bb61ba4371870d028629ec0128a2b001e25740f081e704a628cc33b867514fa292c3d88889063633241ee816484a71b843938a7906421b940ef85b3099208942ed864d0dd21b8c386814314f603ec0128a2b025a094c01f80030a6a018c171823d04be0f7420183e904ea29f452a8669048e29d4522821b034622544ad845b13aa128c62988a51c2e29fa12fc64d0dc2077c53785b3028629ec07d800f12ba07840f3831506360dec3d887fb145e29f408c8669030a29d448d85de84a71b840a18a7b001e25740f081e7002e0f34018831506f628ba112c6e90e1a1b840a18a7b001e25740f081e7015e002c06780c9146628bc132837b14760f3418a41df8dc2050c53d80fb001e25740f081e70b62299c12f86e90dca0cec51781df14b2089400c82a91476094c19e8a4906c6294c0748e8d022a0714057800b14662e141e6c6e108060ffc53e8a4105c6366a19ec0c7065e0ccc08a840901d20c2a18cc6e1028629ec0128a2b05860adc5208a45192e294c1b18a49018e07ca129c6e1028629ec2d88a6704be0aa451d872d1ce6187c3938a79067628bc386800f17e2094c61d8a7c8553089400c86e10b62299c12f833b145e1c340128a2b001e2d9c0f181e1003e0aa43be8a5e844b097c38686e1028629ec0078b6703c6078419e8a49044a29e43938f9906f2089a112c25f0e1a1b840128a2b001e2d9c0f181e106323e64164822486330c8437085b114ce050c53d833d14921ecc12f833b145e077c52c86e90e1a0094515800f12ba2d540f081e700621cb4739861f09ea171c257831914960d8c2858a5314c63a3464b8185148a0adc635433d8dc216c4533825f067628bc0ef8a590dca1ba438680fb004a28ac0078b6703c60784063832f066608042048a410616283c0748de514750cee37286e90e1a1b840a18a7b01f60094515800f16aa188c1808a4904ca28ec39687271ce629e400e832109ea17142e384af1496142c531833b07020dbc52c8a53079a0ccc1f5841f083a290453e8a330586066c19e43cd8dc21c341328a3b0e4e29e4190802514561cb4739801d0dd21b8c0058005019a3b9464b8a33148229140cd82c318d50cee370802514561c341328a3b0e5a39cc00e872714f21b8c0a18a7b001e2fc446c8809020221cc4448895033629f453a8a330cda0052132c6e1028629ec0128a2b001e2d9c0f181e100360e0c113425f8dc2050c53d80251456003c5b381e303c20994378825f067628bc1e68f9900360e0c3b3822114be0b242828dbd14f10f3637082650b62299c19d8a2f060229243e58a7d04be1bc437986eb0f5a03ec0128a2b047e0a8c1df8a33019a005c81b803f00ba29042868a4b18d20f3432d873f1ce6251425785790a490efe07d823f05461b8453e85b114ce0c04524814314f6188c0128a2b001e2fc40cd833d14823bac70d8a5914f20e04824844d064220244bd849713ae23b453a433b84be099437987ad01f6003c4ae86e103c2079c0ef8a59077e28ec19d8eeb015e031c5208a4912c60c6a1dfc25f04ca1bc42d886e1028629ec07d82a904a61d9c3e88a5f018e3bcc6f442a98dc2050c53d837906da292480d8a5284bf099437986e1028629ec0128a2b001e2d9c0f181e10032000c12f8a2f03be00c4019815514b23e6473983790e420b3417f8a49141e29e41518a410836256212fc0030032099437587ad0dc216c4533814314f60094515800f11b2188c1808a490f9629f412f8a41055228ec7728a590702069c1958f0114f2270c51942a98006006437986eb0dc2050c53d80251456003c5b381e303c20e0c11082a3058a09ec20d8a5884bf006413286e10b62299c0128a2b001e2d9c0f181e104be05a41df8f9882d3))) (q (ReplayFast.packedGroup 6 0x170453e88e9085610a44e88a3314822d940208140812b1b8409e8a67011216cc31b8e73004a28ac3198a750b06059451d80310c16050c53d80fb001e2fc40aa823f0dca1c9c53c8895012a20243d787b314fa292420f8cde812b1b840128a2b028629ec044813d0b6618cc53a8a670c6e39cc2c18165147603ec0188155047e1c9c53c8895012a29046648a4b0a16298c37283190a8a291464b8a5306c604d204ac6e1028629ec044813d0b6618cc53a8a670c6e39cc0128a2b0b06059451d80fb006208fc3938a79112a1b9437186e70c1606c452584af012a077c005805b04022fac5198a49030a02dc7b641df8112182c370814314f6003c00b8d9b015e29f43d789aa8363142c02f8fb10b52366c0bcc67f0a710596044860b0dc2050c53d80251456003c5b38b5503c607843908767003e0b3417f814b06f213d45078a790546296452484af1482292c3a6841b00be09ea09ec0890dc2050c53d80251456003c5b381e303c217442e986431ce604f452c81651f321c843b3801f09ae283c52041658dc204f452c8025145602243218e730c7e29d42c185b114de174c2e685d10992182c0a18a7b01f6003c5f88031029e055411f872714f222540b282b7063229144038c970fbe294a0b2c6e1028629ec07d8155047e1c9c53c88950dc6005c044860b004a28ac0b28a4b1992290481b80951466068c62b86c114fa275421180a910a6314c13a882d0f22091c53f876914890596370814314f6225401f80890c160094515850b00ba298c51986870346149a0aac6e1028629ec0128a2b05460b8c17882d7148229e452288950a8a33244f3414f8dc2050c53d80fb0e1a1c6c11f82f114f104f604486431ce6174c31f84c90dc2052c51d8031027a005a0a5c6e1028629ec39082a8827b00fc370814314f629d444c8025145606b473985830b62137453780890ba61744264814b0e1a1b8c3938a790596053c4ea8b8f11ee250c629897d011e06c460c879100ca28cc3af854d027a298c520850b149616ac39c856514fa1a140aa88bb07b50556370814314f6226404485d30c1603ec13582cf179e2914524828106ea321a0a7c6e1028629ec44c8025145606b42c180890c16003c5aa85df0d7e1a1c2f38a6309d6142c28c8a4a8297000c37080251456160c0a18a7b01f61bd411f87370a6e0a8c1378a4b1482210c4a2894713ae27e47fb8c19065229f2044c6e1028629ec07d80251456077c2d984c902ca08d40a5814f0f2a39cc390871b147629e40fe823b047e005c15182f105b600fc52c8a45043605545178115023203940c28a370e3e019c4a88c790112139c04741558dc2050c53d814b03be16cc2648165029e1e54739871b14f21c8451d80fb03fa08fc16d8a4505e2296411a80171bf629bc30980251456003c46c801d0702069c6b985f107621bd429b83270af2292a0a7c14b03be16cc370814314f6003c4ae81e103ce000c00384ab14f2053c3d687c90f9e29f45248155145e0dec18b83dd07ee100452c8a4105d625620aac6e1028629ec018815506f23e620a7c0070032052c0b281df0b661324370814314f61bd40a78f990e420f9c4a9414f8dc2052c0a18a7b095629e4003816503be16cc26486f50e96292c3a682350bb6006453780fb004a28ac0078967006200d45178e730af2053c1938a4505b608dc10a8a5306de07620a7c6e1004a28ac0d4819b14ea19ac519414b846a05940ef85b309921b84537814314f60094515800f16aa23640bc8a59055228ec0fe814b003200c42748035145e39cc30b8d730bde17c427983b10af21bd42ed85331495052e370823502f229641548a3b03fa05940ef85b3099203ec012823f002e052c52487cf02da2f3c2ed826f0a6e053c031414b846a1b840bc8a59055228ec0fe81df0b66132400b80fb02ca08fc0a18a7b001e257401281e103ce0dd40a58a3307ea0c5c3d686f504de14dc031414b846a03ec370825f145e04640a18a7b02f229641ba81df14de16cc26481650f2a39cc30982a9147607f400b800f17e23edc0a58a750bb61eb4633425f8dc2050c53d823502f229641ba81df14de16cc26481650f2a39cc30982a9147607f400b803f01f608fc15180251456003c46c801d034e35cc0808fc701b202c42b385790b0615b451b8a33149629d453186a31c9d08d60b281df0b6613243708a6f028629ec0128a2b001e23640578005019e03240688795146628bc5248e730336185c1bd86aa82f31b840bc8a3b03fa05940ef85b3099229bc0a18a7b01f607940f082350f5a1f243e78a7d1492097c11f8eeb002e0a8c1788a41007e29e4200873b1112124449f825c84bf07f4370814314f6003c4ae81e103ce000c0188a2f0c2e0dec18b832b07ba100453c8a4105e2256211ac6e102f228ec0fe816503be16cc2648a6f028629ec07d80251456003c5f8896716aa236437a85db0a66292c11a8bcf1492097c517861706f607645298315003200d4739857909e617bc2f680ff100e06140c78873094a119451b43158a6607f4264823f1dd6005c17880630cee1d7212fc1fd00623bac00b8451023108d60ef85b30992176c0fe81650dea1b840a18a7b01f6003c4ae81e103ce0f744258a7d046a29243d8831706f628bc018823f092a046211ac3dd03fa05940ef85b309921bd42ed85331496) (q (ReplayFast.packedGroup 6 0x3bec15182bb1466290420e815080271b8404a8a2f028629ec73980131f320e0c3b3401380261b8404a8a2f004a28ac739801d0112050c00485d10c9604f452487cb14fa16cc3758145026a182c53d80fb017a08ec11f814f1dd629e415182d714820c84444821b0e761e4c1a789f680271b8404a8a2f004a28ac739801d0112050c00485d10c9604f452487cb14fa299c2d986eb028a182c53d800f16aa000c01e8ee5017a290453c82c30e7605a419088890e360dbc27a879314a6087c4fb4009828a1b8409e8a49026a025451780fb004a28ac08781331476002437a874b0e9a292c0098a5905e238ec11f8019000a00d419783331ce6102420e8579061628cc10a819b064e2912009c6e1021e051409a80090dea1d2453e874d14820fec0878145026a002437a8863128625e4370874d14821d2404a8a2f028629ec0128a2b0702069c82482bf091500260a286e1012a28bc00480130992130453382431ce504ce0a281350dc20254517814314f60094515838300361d9c1f38132821f1b8404a8a2f028629ec53c810f1f321c74132410f8dc229e41908145027a292409a8095145e0224305814314f603ec0128a2b02aa12ac38d823b047e297c15184c1183a1bd453a8737035222540d88a591dd60b5c5208a450436043c4a2893d128e275c62289f90d7e0f943c7868514c61d7c3b4850b14fe1d7423388a5083e21bc1a5832c83631b840a18a7b0112307453a8895004a28ac04a8a2f0352130407d8145026a08fc15183210c160e040d885b314ce17dc27f852b149604c44ea8b8f128625f43eb8a410eae09bc69584e3148906c6370814314f60254517838101f6051409a823f027a292404485d3179e005c1ee826d007e262c52041558dc229e41908145027a292409a8095145e02240a18a7b01f60094515800f17e206c452f84c1006a307437a823f14ea1cdc15181a9112a05543c98a5913ee314c1c089d712f231342458a6707ba174c5e741b18dc229e41908145027a292409a8095145e022430580fb004a28ac0078b55003a13cc27a84ad0dea06c452c81d90b6629bc2e98ff3099a06f20ecc6e10642003c5aa80890c16025451780251456007427981b114b213d40a18a7b01f62fc42d885f90bf6299c2e284af1496142c3aa875914c629f45208889058620242a2836f148a294c10a8cda83631b8404a8a2f004a28ac00e80890c16050c53d800f17e223641c081a7112e35cc3fb85ef20e10516370813d1492025451780890c16050c53d80fb004a28ac0078b5511b21c34372833b04ca299c51d85b10ba62f3c393872d14de29e4739832104a504f63708095145e0224305814314f60094515800f17e22d5446c830106f6299c2d885d10b9a29bc09e8a3b0362051437187270e5a29e4739832104ae007453e84f30bde17b46b980ff100e29640cd88731e2228ca0a2c1b10dc20254517830114ce04f451d814314f6003c4b3837b0b6229bc0ec8a530112174426481350c1603ec0128a2b17e207940f086f50e6e051453c832104ae29f43aa87570a1a292c5208045199209cc1308873112e225443e894714b229d453f89f9183a119c350878d1ce61d7c00e886d1f8e21040c284a483631b8404a8a2f0602299c09e8a3b028629ec007896706f616c453781d914a602242e985d1099204d430580fb004a28ac38686f5028a29e419084ab0e36005c11d823f14be00fc29b8215054609bc60e8a4b0eba291417d8a4100c629d481a8425035222544a289d718f21afc20a8689146e29fc2328452828b1b8404a8a2f028629ec1bd800f12ba07840f3874d0e9229041838a7c827b02242e884c9026a1b8404a8a2f004a28ac132801b0e1a0f9c37a41358dc202541a68a2e812b0224370814314f602540fe82051f3229241bc876714be18dc3c3409581121b840a18a7b01f60094515813d0b66299c319863714ea39cc2c18165147600c404a870d0e36053c11d823f14f2296416d8dfb028a2264522821b148204d452481b10de21f2c00b8a7d007e19440ef83bc83631b8409a8a49028629ec44c8025145606b407d81e1065e0ccc1388305046a131c52a8a7d14961cfc5c341398dc2009451586eb0de21f2c46a801714fa122c01f897912860ef209ac6e1028629ec007895d06ea04e204ac6e1011204f42d9863314ea299c305814314f6003c5f8809514b204d452487b306ea319a09ac6e1028629ec044813d0b6618cc53a809514b222640128a2b035a299c0a286371ce6160c0b28a3b0062182c07d800f17e204d43d686e50de21f2c633823b047e005c53e8369054600fc3288a5311d208544ea8a4511ee250c04783bd00d629046fb8e1b1496315c53c413581f61b8409e8a67011216cc31b8e73004a28ac3198a750b06059451d8031012a29640a28beb028629ec44c81ad0bea17e4197833307ba06c41b48a53060a295409a823514fa20c432888e913a22e3c69d897d1072209c53f825d1c36109c46681db08ea21aa12ec6e114aa0f7452c80251456290421982bf035e121c21e8a36846b0f74370814314f622640128a2b0b0607940f0842b085228cc52080410ca60afc12e81df9dbe23a209ac3dd0dc2050c53d8899004a28ac0d685830f5e172409a41b187ba1b840a18a7b1132009451581ad0b060224305800f17e2202478a87af026b) (ReplayFast.packedGroup 6 0x269e8008913171e064c34586111ba62d7a4d2c2a503d608824d0c70509e525b645f896c933f0ba45f749998e9a1bd24c5c2af130b007c114496d9b1e06ec32386dc92cb307469a8c0e88e7085423943d187a20c22484c90f1212264c5ce853d09e5258e0d486b892bf067c666495d8b12156c27d41fb83f60cba4adc9f70f21254e1518ee280731cb401c84fe92a326fc2898ccc8bc720042f1880892971fbc23a8ccb06b221ac0c181b507a204a22d5c4cf09e516a62d5850b0b51252616489bc84bb0de415e81eb04b9250e7838792928322f449fc6710db1239634d88e4927b0ea40e986470225051616181449267146c3c449279b1e32ea48fcd47100d247638a88d29237082c38c8228886309ec13b8247086124562ee816e920b23dc6298e0c92070ac45a348f988d6128a0b7c001135105ae47c844312f6249c0b7854b02d523fe0e88d1d106d04ee3de83a7027523b643e8b8c8d9f1594367886e91d31c1c11348e5918a163c36e46a78ef2233a294c6a7037214a246ac56d003e13ca469c01d0c5613ca468c2e51b75233e16f88c51dc5233639188bf1177206437587a0913f1304503486989a61d8c4ce4863912e0da4403485383ea0b8c610484b91020e042248b7c908736f45d74841805e1ca4652481391120ff41c0819d141a204a41bc69b0c661b72280cc1700661402417cdad0f4d209e34d863d0396164436e4813870227fa1eac6dd07aa1b52406c7e910dd1ff62b886190ca638ac4ea899313461bdc27947fb912a17242e18809184a403a004cbc50e5231a2000c00900011fe600488d08fef002446747e58012234a122c00904891f660048b0c8faf002456f47c780122b423cec00915a51e6e0048ab48f2f002455b478780122b1a3bec009157d1dc60048b108ed30024577476780122bea3a8c00915e51c7e0048af48e37002456746f180122bb2376c00915ad1b860048aba8d9b002458146cb80122b22361c00916291ad60048ac48d63002459d46ab80122cb2354c00915811a4e0048aa88d1b002454e465f80122aaa325c009151517de0048a988be3002454245ef80122a42181c0090605179e0048a948b6f0024570458580122b8a2a6c009156115160048ae48a4f0024544452580122b3228bc00915cd14560048ae88a1f00245a044e980122be2273c009163d138e0048aac89af002459444bf80122d0a256c009166112ae0048b16894b0024593449f80122a9a24bc009167d12560048b388923002454d447180122c62230c00915d511760048a8c88b70024580445580122bfa229c009161511460048b08889f002456a444580122aba21ec009150d10ee0048adc884b002456d441380122b2a208c0091625102e0048b0e88130024547440180122b0a1f8c00915710fbe0048a8287db002455043eb80122c121f4c00916690f9e0048b1a87cb002459b43db80122b621e6c00916450f2e0048abc877f002459943bd80122c721d8c00916790d3e0048b06869b0024592434980122a8a19dc009165d0cde0048a9686570024578432980122c82193c00916550c860048afc86330024559431780122bda18ac00915490c1e0048a928603002454f42ff8eda1a344ce42fb8f5e223446b8c3114060b3637c88028553183c6e3428d81fe16f407b42818ae21a3c4d04273834e03dc2de8d7284e32384500880484d71c44279899316aa28244f88f8084cb06a444d8f5b059635fc29189d518a63da479942618e5e2f0a12fc88f18ad09765d4822284a7107419b42438cae010c6ec4235836640c210fc87902d1079e33581cd0dbd079633b8c9283c71efc0f0c66903bf032431f85da83b712fc28041d98af2011404941bf818e2faa0aac8c102a906f61d281b183a641aa0b4c57d13490596434886f08c220c20aac3a71f5905465e980071c75053e5bd808e8297066c0a2c041011d050e0d9828c827b06a435f41398f9a0cca09acbeb01d2076c3198114826706bc6e0410f8ea20b9c13d40fb8cda031c31f84c51f7d025631286be811323dc4c986c301250096630848a8027264c0df400f8d0e26ca004c0250dc2003c46c8a2b028629ec044860b012a28bc09a813d1492051400487ad0dd61bc42e887cb0b66299c0098a590702069c0878a3b01f628cc1df80191df5043e370814314f60254517801314b20e040128a2b001e2d9c0f181e100360b1411040fb8dc2043c52f813d149203340a180090f96004c52c9049004a28ac04a8a2f034e29ec1c086f1028a04d407d8035047e40dc15181391481043e370813d149203340a180090f96004c52c9049004a28ac04a8a2f034e29ec1c080890ba2299c37886eb028a182c0078bf111b2052c00e87f71476040453c85c70b861e74001816913862902009c6e1011200242e88a670dd604f45248135012a28bc305814314f60094515800f16aa004c0d4819b14ea28cc60e80cd083a39cc00e80bd149615e4257816509ea28ec38d83cb14f102f6337805d1769004e04480090ba216cc2fb86e1027a29243e58a7d14ce1bc437587ad028a04d404a8a2f028629ec07d8013183a29d44458651017a28ec01a879b09fe0efc11f8a790ace28cc151895b019a27543548016817b1b8404480090ba2299c375813d149204d404a8a2f0c16050c53d80251456003c5b388d903c607841c1801b0442)))) (q (q (ReplayFast.packedGroup 6 0x17dc349859f17d2260434388930ad218347e2802b096a10f42f88f171b3d28fe3a584c30e4e07f465186f50f8628e62d883ed0e9f197c1a483ef0d26224c15f8571035a122c5fb8a0e885f1c9421746658c9a176a07dc0fb0a1a1d3c332859b14533a2c02e843c8ccb143407d868d162e19cc3a7883509861f2421e805d019e14e42ed85670b3e36f43058ad7069216d428386870c960c543fb83ef0bee271c4c081ad003e1c6433284b516b125ce3e68fba8b4315b4566442f8b62168460e8b1281f71a3407d8b17085e143242ec59f104b015429c442f8ce61d3c09685b508f20d6c3e48855109a2094514842f105a05bc325845d06920c5427182b9034a1a1c3f088870eda122c4b9885c94531f2426186730e9e16d42d8835b052603441028b230e1a1c942ed83890c1604345f48017007e2c9451f8a39145229bc18f8a5114da0ae400f8571143d2c96325845d06920c542fb83ef057206942698569003e34a2591c7c90b620a4c0688e9d0e4a2c6e32485da897b1c9425e86f4962f1434578c74f09861f243938e7a81f71a343348b1716461f3442a8323163614343e68bb30b3619a407d8e8b098a2bc401f805515ae176c305864b0be211742fb869307de0ae40ce8021099a1c842b68d2896472c5c23c850d163619a426187c91646077c1db4b1b962e2c6c2864b238b36130c745800d06892c863df8b08963f0fbc00e85f6963b0b6c3c04b1b8b36130c3e48e8b0e4e2c6600686f4962f1d3c2864b159136177a589c4bd1ab9288e26f86438c86288a588ca1913a2177a587c6111222275c586c1ab0d7e17ac07f4b0780562c1a585c8b70f7e2a8a584c63d0cce176a583c3a9195a03240e78118960b07f45714b03818e30522c1c02b1da9053e2c181a3029d2c06063820517d11ee602a87b895ff03442628055175906ce0ac8157036604aa57ecd8102012bee263875904062ba437a85d901a52be643a82cc95ef167c5d34af580ba3252579c05d1d152bc639184c50e9e0a4a577c1eb04552bb645487eb072a2082575c0550b3a3b1c052807505f1020605282d901012ba602f84c71c452b9e02f8759040609ea56ac59515a91136446844c8d8f18f406886c695cb166c5524ae3819200c400b4505805e14122c0c60d0b021afa508c4bb14212b86015906a82ef1b7c36b880f02ee358c2ed4adf8cd2410256ec89b05961afc56dc54b01212b661538d9095af16d40b74ad58c76302a569c39b083a04642e8833294b70e94178823e863f29742d88a5a844b0c7c11240ad85da02b23fec4cf0ff92b461cc8ff2959f184474f4acd803a3f1a546c0331db1287e38c8a8c8b0f1c9c50f42658b0e0992565c6231e452b263118bfc825f18cc0974a3b872e28ea159c195056524262668908928f226c4a348e98e2e23a2482c57f12091b3e35086ce8ff7186c3fd494b81d6252a12ec71d04b9090e0d18242811315e4044440d8afa103219ec39b06792b1e3878ff4958b16748214ac38e263ffa560c60f1f9d2afe3078d16957b222c7a24abb85863cd255cc0331d952ade2fd8e8e938315ec4e0427583fe09d2507c899141d26be2b789ae87af18e41eb4ab5803a3eba559c5871e652ac60c98b5e955f0db46a44aad8c4a30d2548c57b152122961c688a494931c9452448ed8e1e23b2140c06905012aae2c08c188f2b13043ca4aa986d24062553c4bd20052a9602f906c930f18444c34aa38eb63e42550c2b118192a7e30d8f56950300cc77b4a6781a22a02503c72714cd25063918a0691a307344a0445f805a2342130c58b04c1050e22f8142868b1d241a241bd806206f20aac73102a92a763958f1295370e5c671483d839a20f254cc2df1fad2a5e0e08eae8c7f18fc7ee4a9585c63c9201dc03b1ecd26de0168ea28c8f22c44db40378c8e00da284c53b0fca1422549c62b0ada1f5426787151d2a234a46fc7f7130218ac44c809511be275405a89931bda05ba548c7390caa2862097c5b10a16039c0dd8111106e04bc06088b90d052a3e60b8033022109d620d827504f6091c0058fca951b133c1068dc8951736a42374843982e36f4392884300662f742d984d91db12a266d68d68950f07fc79442cd859a2022452c467114a0b8c25141378e4e04da542cf03020128163938a04950734747454a818f9e08141994a7f80620eac5f54a7d81d235c253dc61b1b8d29e64508e2c94eb0e6c7024a6785e225aa531c6c11ef2274a52fc88b02d10d061a08477043529661a180ec94ab033c028801694a71d245c54a4b8c3604c62be8130815b36b40298017020e02b2524c58b09b2130427f49d991f627e447a8b550e222762522c757116a32ba030c2eb00c127f64fe890e94831ef47524a3b8e46378251bc8071aae2172519c775115e3b8a472c63311c9111e45f8e6485670acc20a84471805237e31488de80c31d4c0304a2f8c1e3f32515c3710443088437e822a943f1d3470d81f705ce0a2c50dc393043608e250ac6111f91283e0d686871979281e3a488b30f55281617987a493ff20b421749fd932627d24f3cdb50915251e39e857b0582099c4a389f91ed527963ba8ee293c31cac1d5823e93b70bb468c49d989de1c043c849c3972613ba4d7c763058e226c3c849ab8e422012474c90f122624d465888070df31be447449a985e6396a007c611001d) (q (ReplayFast.packedGroup 6 0x21cc44d8891110a0d2432f84e30cce2c243aa8fc3109a1b1c06789fe96570c5438687110e2617dc3258035178a3bb2594c2c115b12c9e160802516992c96262819d035610f41a480cf0c7a339c4078b0895b31a34283850d00aa1fdc4c085b5062a12d43b184d3164617dc2b586150e2213ac5aa89f10f221e3444d8ad8964716645534b17862a1c4c02a8ba3135e2b6639b8a83069110d621a83ec95ab2b545364a8d899e09aa433cc53089110d6346850d0d2603ec1ad849f058210d443383ef141b0c542b98897098a1f6c2248d4b13ee1eb44eb8a0f0692199c0ef486785820d6c364c68d0a0e143402a84c5019200ac00b87f7130216d437786e9062a137c25a8a830a020d2455685f6886b1a4c44b82c108f20d6c2f885bb07de10d41db864b0e3a03443fb89810b6a141c1028315096a2fa43b184d3003200bc2fb856b1aa916ee44b82c10ae6069c245897918a60c54224c7630e1e1e4221ac2c1098a00b430b889703fa0c5452a87db0e1e10f4403819d141903ee22e80fb06b6380421a850d08920eac1d183970b6613be3468a8d02de192c18385f70bde0ae40f585bb07de15b400f831514561c642678a1f126e16e45c884ee8b771c8c31c859f00aa1b2421e85bb034a062c1a485270d3e25b22ddc1eb0b751b2601581c31bfe039c67445bb8b3e0ae43a58315041a1c64111893512f2122c56c887308120b843d543398412110419c44498a1a10d407d8e0106b61a34224886702de17c436483ef0c960afc0d3801b12fe0c542f781eb016a28ac49b893112222efc08085bb17b51b261ad83a10e620fbc2f782bf034e02d4579865f16020d242cd88290bee18842b6801d16d600fc020843d0cde1d2c3644b01834e18742b88ad695e7131c0fe834495af224c3288a3f97f2122a433ce0106b605bc2f88867147e22fc73f859f1082192c21e85f7016606743108ad6947f167c1a4864b0356187451f8ad785721c8c4bf83150bde07ac5378101169e28aa537c01900423a5c2fb4a3f816a17bc4bfc74b098e3a72433c3a1029301542cf8d650e96131c09385390292034a224c0fb0b6510d634980fb0602219c28684350d1a16cc4bf864b157217dc39082b90c3e0d6c18a84cf08920fbc2b6801f11aa287c5c88307126e0e241158a3783d617ba224cab90bee187c02a8b5b193e169c32f82e109c622343d7840908921cca4bfc5b3157217dc30f835b073e0e4c2f783070f6625fa510c6330cde071c06086d70c0204424bfc5b3157217dc4bf83ef0ada0afc39380310e96131c0fe831515ea1bd438a87dd087a1f4440281a100823e5c50481bb11ee149c034808e92ff166c02a81d11ac9219e28684351c0211e41ad868d02de17c445983b70e96188c28384c7062a192c38b82b914420fbc00d81a712fe17dc2b684cf10cd25fe0d387f71302131c3a586230b3613843928d8309620a4c001865f178e10f4059804112fd2886263874b0c4601545ad8bc70cbe10f444687af033a33742454a05899e1c5427848b38c461a34450c7270e9616cc263882910ca0c542fb83ef0e2a133c2b682bf003a069c433cd29007e01045e3843c90cb131c3a5859b00aa35948308ca2905300d465245a78c66169c0e88f9c8e6733742414481857e065424044359c020d6c286843506021a4c34685d906b60d2418a88430c96186c44c85f7057215a426786df0bde0e24352830707de007c50f46df8e2e1ecc1668a091406264c5df84eb0b8e2f6a352c02b160117661ad839f0b430d2418a80310bde131c0fe861b11321ecc57a82cd087a282c32981a516ed004e0d6801311a910d60b785f10d261a3421a8623062a0d24325889903560ae4245897b12ee275c5f88b750b820b3221ac43511320d2221ac6230e961c9c18a84c703fa0d2437a81ab0f5a0b345f8897709160a8c15f82a7085f1c9c3a581fd07de10242cf802d00aa28140538297047103ee2d8845d01f60fb2124cb23076d049e0fe812681f703ec439835b0a1a10bc07d850d049221cc2d8835b0d1a137c18a83490c961a1c3f28a13086a20d445988a10d26138c30787db0e2e1db44038a37140220a4510843f10bd10d61ad874f162d0926439835b049210be45f88b90b361d2c745842f062a197c3498a2900aa17dc3ed83ef0c261c5415f83d997e61132124c35b0d1a130c3a58af10e4e07f437a85d90f8628e4093c02d17d1047660e873281f7143407d85b106b61a34261874b09be117451f859b0cce10bc5148e8b15e600fc02a800d023a049c32585ef062a17dc1f782b903d61c642b6801f03422372093c00b001a015401f866709861f3c56b81df0bb61bd42f8860b0e1a192c2fb83ef033a0ae42d0411d8b6211e434687271cb605b437a87a105460b6c21a85d10f861e0412486df0daa1a940c2886510ce075c09383d907260fb432f8527060e1a4c2f3811d01ba22340b54a3f8b620d6c51f8a6f07da2c5e2da835b0a0e192c2f7865f062a1fdc3fc8349057207ac2698981120e1a1c44984b5162e03c442185f70ad2183438c84eb13262e444bc89371b7e088c0cc820d0e0e037c2f94b178bde192c0f582b9062a1d2c26184790be20edc0b187c30e4625e437a8935000e28ac5ea8b13804217da537c5b106b60fb43a7c2050e961f3c25e84c31d3a03442da85070e9e197c18a87f70692) (ReplayFast.packedGroup 6 0x51e286812301f6051c34644318c3622645c78cb110c22dd20a3c0590b62093c1ad8759062a051c218849f0ec6192c16385bd0e2607dc1a48b5b1082197c2fb88910ad6318a2dec3150ec6131c04185070d262cdc44b8b3d03ee122c2b3834912f625dc29c8b5b0cde24845f883010fee197c21e88e70f5e013440485bd1f0910c610184c70eb20bb42cf84310e3b1c8c3d5880f0de910c62638203015a1d6402c82ed04f60c54127847906b61a4c1db830d16de0c8c2138ae900320c0432587f70be2197c21e892b0c46223478081f111d102b601580ac828f080c3ac80590b6211e401682e5168a049c13b83230b02127c21883490e3a0eac39580d30bc208e40a3828f136d10c6101875900b22d6c5628ec7039610c238ec6930eb22d14093832306b61acc38e85a106011c7618a8693112e2cdc069842d060205d432f45818eb22d140938323005a080c26380ad029107de44d8b3a82eb15bc30d87fb1e8d048e1f685b302ea048c0fb850d01f60d6c2c086d907de069c0d085f1018a10f236cc5810c96127c1f7868d0ae60b1c3fb89e3130213142d6824f0a0e1d6410187c316560c5425a86f50ec61ca463185f71122007c3a389911bf91606346864b0d261604349849f07de0b1c0d38a0d0be1160624f83ef058e225c38e857318c61d8c18a417582ea16ca134c873113622445328a690eb619b43e0858082ef134c3b187e70e263ee20bac12303ee143407d868d0e4201641ad84c5093e1d4c36c8185164a17c43228397019200ac088801701de05d421e81a50692199c2ce817682eb016433a815302b205d413480a28db31b64325475380b2226c44883490cbe199c2ce8e6c8e431434346869301f6048c0fb835b093e192c16387210ea61b242f8475388f203c40ce81ab076e10f41a480d1084e38ba390c8970db30b1c245897918a62c5a091c5b30d1a03ec28681f702461b641ad8753098a017c572864b07de1c8c1a482c50d0e15c40d6872110e6224c32f86730f7e3f0c29c842d085236f457185f10c8a03242ed4ae381e200f457d4721891625ec4eb86bd0d7e193430685391b7a17da36cc5b306b61a4c36c85f115ca192c1f7884306920b142fb8571035a226439085d88db31a4c1ad843e8b0310a442a443f95ca192c1f78349058a069c44c8dab0869048e28680fb0ea6093c1ad868d05da167c02c85810e4638443d58873114e16cc2cf80830a0e0d2427184c50d0e1fdc3f285391f8a239c48b864d087a01340d281230d7a2dd42b486110bee210c2f8412393a22e3c5b2897d027e121421f844b0245160607d850d03ee1a342c085b30be200ac0648ae88b0311e407883b70b66133602c87530b3e192c34984c515ca07fc06886170a720d2400b864d0356226400c802f16ea17dc4ea84cd0e4215a47fe41f787da1b6428680fb06b61a3426f85b303ee1d64261849f062a1d8c02f8ae30be216041f785730596069c59e86930f8608c259ec8970e1e318a2c0c5ad0a0e1fdc4c084b5062a134c5418b29069217dc44d86870ade06ac308871119ee160236cc0fb0a1a1b641f649fd93fa040259ac71515d715b446946d986b61a3436c8e01141f1c9c0fb85ad0ea6141c57884c3062a0fbc32f86f500be2b8c2ea87c30fee17c429c86931302185c2b38d8f1b7a223425a83490bee3c5c50746d99c02167c39381f70ea6130c0b6802d1f8a02b457d45d9958225f424544358ae2283a07dc45d01f61a3421a850d0bb2127c160835b062a2d0448a8b330be20eac1d183970c72192c2f7830703d60834111893913f226bc1a48aeb10e62244442865f09c61ef4336869d0abe1b6436a86e90212041c6f84aeb862a192c24f89af06921d8c160879115d615cc1f74b33968216c418a835b01e22ccc3258b3510e6226c44888850692197c27186310eaa1ef4336869d0abe1b6442a86d50dd21ca42ce803d1be20c8c0a380d2966b1d8c59e8349168e17dc4208b3507dd2d1e3b186210ad6133c0108d5296670c543958b471136224444283490cbe2ccc2714b478e561d8c59e83490c6220a42fb86210ad6133c6a98c63003a2d0e0ce819107de10f4293859d1d212d06263831506b61c343898711122a192c2fb81fd075600d441485f11b060d242b3852b0356187437a8ad70f7a197a2ecc49f16720b041ad83150ec61a4c44b89150b7617c42ec864b167e0d2457583ef0ae6112463189f7032a06845c88527087a39042fb861f099e2352575c49f08f2015401581d10b3a2d6c5758a210cbe149c21e873b03162c9a59fc8970ec6186c2b789af18c627c40d68bf107de39ac35287b30bdd176618a85f10fee238c44b82c106b608741cf8393006217642f783071d621ecc3ee85f71a9615ac30f84cf004609aa2ddc8970582188c2dd8b3d07de0d2402a8b5b0cbe1ebc39d880918da2d2a59ec1ab167715bc6314b39862a2cde3878692966b15cc0d38c62966718c42e74b3198da0aa221ac4350b652ca625c8b28965b133c6a94b298b3200e221ac3ed086a03ec1ad849f05822ca42f883ab072e0c1c59683ef0d1a15cc28680c513fe2cbe0d0843c965b1a34286864b019213143e18b2316560c5458485f70ec6134c3f3820d069215ac44d8d3296531a3407d849f058210d41ad8b2907de15cc0d389ff8d1a143426284790f860c543b18b2b18c6))) (q (q (ReplayFast.packedGroup 6 0x2d2437e821281430c3409185dd00b2143405683dd06b61a3428380a1122a17c432587f70ff2069c00d82c511ce25bc4838121087a033402e816b106a19e40ab8159024a1174027840703fe1d6c5a98bb7077209e447a88f70256093446c897902b606d416a827301c60d2424f843918090496090843d00ba03341ee816b0cf2055c0ac808308f20f842f3812503ba19e402e8755002a1b4c69f416b82421fdc49588e70c960b142f8801b034e0c341ad85070cbe0fec0278bb711ea2d9c18a81f10441048648a864b058a17c400d81a701060f7423c83f907c60ff4059845d0bce197c02f81ff0eb62d4c13c824705fa10243e5897f14f21a4c27186231095028609180590a1a02b41ee868d070e0e8448a86930be21f94183891703f210f4066805d0242028422e41218d1a10f42d885f1034e020c1ee847907f60f8415f865f0bce048433c815702b204940ee85271166035c0b541f9834e1a4c0fc83dd07f20ff422e865f00be2d4c08782a3059e127c134840882d705ac44b849e84d315cc59c889708822d24630905c8247016428680ad07ba11e42d9827d04d20edc2f783f507ee0fcc21e812308b909a60418268850b0364293426984fa16cc52683dd08f21f3c0688205066209a422e875915d21bd401e84f90e52176c1da86750ce60c1421e83e307fa295a134c2050b6603443e78a4d07ba11e41fc83fb07c210f433a805d0bb6055c0ac8017007a2ecc5e281dd04d2049452b427d8b660f7413e85ef07ea0fcc21e845d019e028213ec1fd0b6629341ee87cf01a20e84050845d07f20fec21e867500ba176c00b865f04d301743aa8ebf002a14e436884f70c910286573822d15d101661f7850d015a1a34050845d07ba11e41348059076e17bc1fa83f7087a197c0bec6790eb6131c101817c80b30d6c22e81ff061a09a432587f7125601641ee831515ce1d640f882a305da0b4c13c849f0812090438987630416088c4978939188a27e4142828708f61504481426980b20f745a2802d03ea1d6c298865f002e0fdc1fe85ef019a10f2050c0ad07f60fe41f9850d00aa17bc21e865f019a19e40508ebe82fb1ef442a88150de9028602a84c7040a1d5429c80a1002d048e33a84c5019e197c3ad87bf1f86041e40b85da820b00b452a4103835606940cc85f1087a425429340fb80be0bb457b40ad820a143409180ad01f60fbc0d381ad034206541a486310be210f4293866f0d3e39040738e4d09b609f207dc0ad01f6048c286820300be131c3468759020a0614083817d093e09a432582c7166617c4015863915d22bd4081843d034a062c1a4852710821a7c26d8e4b04fb202c304426985ca00b439589b704ee08e414785e082fb1d64176859f0e39041e05680fb02461434101805f098e1a342d883150eb204140c285dd05ce0d242ce8b5b108214e47d18a6909b60c7c337849f112215ac2678711020e28c43b1802b193e0e5c1d5818b15d20a8c527864b146a040c1068e3f0fa634ca056c0fb02461434101805f098e1a3418a8759020a061423c835b0d2602b41f781a7035a06840ca834902fa17c421e852717fe2f1c3378af51c82393424f80190bee21cc2b982cb0c3e2a320bec20300be131c3ac85b1145a09a45188a3517fe00140188033178e19bc0ac8427085a393426d83af1c4e231a056c68d024616c428683150d2603ec02f84c70eb204140c2847906b602b424f8b3904fa192c19183ad069216745ad85390cde10f40c5819d0a4e17c434f80e70d4a327c5ff8e4b075e0b4c463877f042e1fbc23a835902fa0f4443843ad858e06ac59f85f08647245409142e783560694516802b04d109f610184c70eb206141ad82e5005a2d140938ec706460d240d581a504d216842f84269945a2bd451840ad8406131c23c82ed0b0202b457383b7084e17c40a3c19d0879041e516819d146104160a3850d024603ec23c835b0d1a0c5410183ef04fa0b9c32582c5085e0d24218849f0ec61c4c2b98c6310e6224444281051666197c27185f10cda1a740838e20820b048c23c80fb0a1a10c424f8885112221cc318805f0eb216c4534826914d634fc3de866d0d3a165442a8e4b09b610b461f8105075a03ac0eb44318c62017c2638759117e1c8c74e859b178e1eac3d082d5042e01fc3c08f9d0862041e08385bd82122ba2218c69d075a252c0eb442f858a0c5420b849f0ec61c4c0fb44178ae2131c2d883450602197c5808ad70be2186455c85f685cf080c2638759049e1cac1d586f50f5a204440782e706920c9424f82cb122a2ccc2f843258b363dfa173c3ab07421cac10e85b1062a0d6c14880351d06127c3b182cb168207da148c3010fee17bc2f885f7125602d430e801d03da2bf213ec5b1062a0fbc02f84c70eb2093c1ad85070d260b9c24f827d0c960b1414883490b36394c5e385390c9a0c043fb843d0cbe278c446844d0f5e1d1450b42918e2e0b142d88899091625f4218830084fb0d6c2d8831507de0b9c24f820300be131c13e829106910b9e3498b39112e1d8c2b982cb18c50a463ac82e70e4e394c4ac86f5064a1f4213ec31507de0d6c13e849f16721d8c16581f684fb16c418a86931132080c02f84c70eb20d6c173872712b209dc37a83250fa2105c422824d1efe1e8c13e8dbd0eee0a4411c8031085e17dc2718a930be1) (ReplayFast.packedGroup 6 0x278c1ad8385019a0c1c21e820d0fba3c343d7865f02fa2d6c265834911c2067c2b789cf14023132109c20900021a3402c850d066e0d6c32583a7071a0e6434982130467188c18a83070bde17dc3ee80b50f66133c38a88051412264c1198aeb07dd08ce2f787b30b620c5438a87dd100a280c5df8a0918a6049c0a48c8f01a6127c1a48fb10ad622543b1845d15161124110c25104aa0c72109c6930c46192c01a868d0b621a4c18a84b90e5a0c1c2f781f9194e32940fe83ef0ace14b42cb8349002e127c0698b390ec622547d88c0108ba28241618d088413245400041ff83aa27aa0fcc02f0b32329a0fac5950e961c9444f88c50bfa1eac24c8e4a83bb1c946de82eb12b2124c3d541db898e16c402a802f0b32329c37486e30e4a2fa429c849f01a619e412b865e82471c5c4878913126a32c437c8804821f1d2c46282f51f4d00066ef800107d901f65e28aa703ba2f1439481da80030164286833700021a4c1c8812306b601f41834075881201d4659407d81b61fdc4c085b3149a1a342838315096a1f0c0ab820d0fce01f42fb810f178a2a9c0eec0051c06176a03ec4d30e32185403e84f0821f137c2d9868d0bee043c591817705920fba000c1230a1a1a3400085ef00b20d6c26f8157001e0fb20d9c6e517b902c652684cf09e623542b3882507dd003e18a80ad0b66293419b85070c2e1f6c3fb87f91302278c51388ef096a003c32f86730eaa1f240588a050bee05f400380050dea13e42ed40b18ce6185c19b89931722243c5048937100e21cc5518f1910aa213422e843d081e07ac05888330456179442b82bd033e22720bec507021e02fc3b188950ade201c5048c531df21e4415e8746801f134c3ed86170b661ec44028a09141624d44c98c53122228142fb817d000a00bc1f7800f01b2149c0d7845d1fb21e1421e41af83d63f4a007c911001e26cc07f83490d0a0614333863b0b2a1b5a0bec91109a6043c05f88890ec61a1c800856f0a9e1e44481816b859201ba0abc4df0b66293400c801b00420fbc2fb80550b32303c74b85cd1f79048e286868d0c96016419b83a70d26056c1c680010bde16cc526835b062a07f408681570246197c3aa87c90dea1c3439682330bee018421e80b107da0c1c06d890901f9055e3468693062a043432581fd02b616cc526801902ae0184339875515e21f2421e86f50e5a2c7c2fb8055191e133c29c856707da0c1c24f834901b62254343895e82b718ac09280350bed048e3d8868d062a048c086802d006a0fbc2fb84cf0e2a18ac2b681599aea20120abc5ef0d26197c00c8123824a1ec43468315021a137c0908122824b29342d986170c5218ac56a8a5c8247141c4028a09141628044c9816f0fee0c1c269898101b6003c25a8b9d017e14f427541218e1e1c54087c49f17aa17da086c7dd0fb6294205fc34912ca17da030c05d197100062d9868d00b20cdc1ad839d0732192c0008061017e043422e85b3149a19cc06887cd0bb6182c20f864b0d2602b418a82050eaa0a4c42a8b810e6a13e4439801717d200fc1f7819b05762edc47a8b6717e233fa086c7cd16a6126c55140bf8b6619cc068843d00ba39d424e875512e500063468059066e0e64325839d0d260e1432f800100c202fc183816f01b61f7c3fb8981015a16cc0688507062a12d43e7820d09a604341a48bb30bee281403ec07d13190436343888b033e19644df40bf8c2e0fb203ecb9d0a922382030c5b301a2293400c801b07de015410280168003016419b83990c960e7434980ad0b6603441c2830d06b610f420e805d0cea02f408781570366094c35681850392123c24e849900fa0fbc000801b00c203844878913126a32c4115822903d204341e783d306621eb40908617017d048640288090fa6222c43a886b14ed04361038299062a08341058a4281c3179408080bf8c5229b2030c05d01a2107433a81b305760b24157845d150e07fc1238061148d02b638b8314800302fc00089008143222c558405780ae070c0ac40598d1a02b4286805907ba02842f783f507ee0fcc21e865f08ba030433c85bd021d028607883dd06b60c341cf83a30712031c05085b10bba043441a81210c961a4c3fb830708ba25bc02f81ff0eb62d4c13c82a301c210f420386790772043c0ab81af02550386120875b0002255c3fc890707ba0f8c2f38303048e10241048441024603840c5806d050625344a7896712f22aa42448c0709c621cc1a4882d0cda2142091c20908820ce44b4894f132d04861fc83010c961a4c183843d00ba19e475f81c3035e071c1f7852706921a3c22185711132186c6dc410d8142031c1c483a3073e0f7432f83fd07f624543258693060e10f422e888d0f5e07fc08683ef058a0c545748019155d043601581c315ea14bc08740a1818e0f742d98a4d0142197c33987cd0bb60434085810f087a0fe422e805f197d043e02e8158814329342d980c707ba0ff41fd843d08ba19d402e81ff02b2042400b40598142143405683dd08f201641db85ef07ea0fdc1f9843d0cbe05f422e40598142016428680ad07ba1a34283821d0be21fdc3fc87e50bde069c473892d12760fd41fb83f307be013c122843d0cbe11742f3805d0eb607d413c810f04f6091c24f82a3081215cc3b5806b011e23c447d8c4513f20a1c144847b0882)) (q (ReplayFast.packedGroup 6 0x219c4ea427d8be22ca41c085b3149a07f40168061087a17dc18a819d07da1f6c1a4849f0d0e309a070c33704fa0a0c346850d0c9617c41c0800107de02b416281a701c2197c446828705110386346850d0b660c5432580ad0be2055c526874b0fea137c33987c9051a00f432485f7024a176c05880af1326243c070428d8e962f5400384bc851317bc2d983810fea197c1fb8a3908ba10fc1f64287834e16cc18a874b0702299c10287cf07ba12f424585f712f2133c2b6899311a50a0e2f8850d0b3e1a34325874b0702137c28385b3149a01547e2853902ae10f433985cd0cbe0ff40ce8a110bee0fb414183490bde1a1c2b488de85070e043fa874f099a117213ec68d0a1a0cdc13e82818e4e1d2c3fa85b3149a2bc40b685ef0cbe0dd41fb8a3908ba283c1f6427d8e4e000413dc2f304f307f470342739f0e38c2138c9d718f22b6c35e426994c208a212ec1ab0ad227f212bc60309f504f6343813c84ab119c254417d8c8a3eca0bbc6410e52208a0acc713135e15bc44d8b0f13ed02fe44d8b0c80b31fac453881a8003000434680590a1a0cdc1c7839b07520e940bb835b062a192c34987170bde05f41f789150f660c1c10687dd02b217dc55c8033093e15cc1648763044e0d2405f8e330996138c43e8d32844f225430d8449042731b416641598e2e187c00f856d099e05620bec68d02ee16c4286800100b20cdc1cd85ef074a0c5432583a90d261c5c1c785dd06b6141c0e7815f0b06127c1a48763112a15bc0b7861b0f661fdc183880913c608343ee8a8b141609c412e89d70a861d1c32886b682ef1a340008059066e084c0be83a50c960e3c1d4835b09be0fb41f7831509a61a4c24f8307015a1f6c2b982c90ec608340bb8d330032007c44a80be8427000434680590a1a0cdc1cd835b07520e3c1d2864b02fa0fb42f783ef0b6616b428387f7130212d418a863f0d260c1c4218349015a1f6c2fb860f0ae2007c5d58a1f13260a8c15d8a0908ba201402f86af0f62197a104c8950c3630ca0ffc59d0b66293402a802b1d1603240fac6ef002d05f6000850d00b20cdc0af850d0002016419b83a50c960ea41ad86930b66127c064802b0d922ba415e845c82bf073c0158d06800300042f840bd8cda22f42ce81fe809b107405e400184260824000868d00b2143419b835b062a05f42fb80210c421c64267804d0d260e441ce83070bde02d40ae834902be127c2b584f3143e264c16482b1121e0fbc20480fd0b3a361406b852682bf1d2c7fc859b1c220fbc151856d143d057610684cf0e3200842b484f3143e264c5c882a3121e24dc0808227033e07a40f5843d08ba01743ac8c4a809b0c5426787190c4200843fc89070bba0d6c0c08307070a17bc05a87b3048a0d24026849f0ad61d8c279898d1326243c7c980fd01c6057c0ae899c809b0c5426787190042141c7b7843d03ea3dbc21e859b0e961fe448387f711ce131c2ee808300aa394c29c865f0c9a100c02681870a4e038c6c28da11b3a09360f5845c809b040457e890b03d62d940268140848b1884010856909e6264c4878f9301fa07760c980e283030c5426787190c42008410687dd0302127c2b58763201a13ca0c0c18106920c543ee820d099e1c643108021098e1d2c7b7843d016607740fac3ef11aa066c6bc41dd918a166c02a82f51ca61e9c32f875f0f5e09c20c0c3150fba083426787190c4200842b484f3143e26344c982a311c22754504875f0a921d8c4d58807093e1704439874b12c620bc1f7417d8a1a000426383150426082402c833706b605f43498391073a18d439483070bde07e405a83ef0036060430e8349118616540fa8e57093e149c38982c901ae063c4de8b4f05190606263872903f20fbc00d8059066e0e441838635062a0d6c0c08349118616540fa8e57093e149c38982c901ae2f7c4de4181898e1ca40fc83ef00360c5402c833707220c1c106839d0bde0d6c0d48101121e244c49a8181137a089c0d782c903d2117424f805f0eb207720c0c68d098e1ca40fc83ef0c6a0c5402c83370e261bdc37d849f050223043a58dbd0a4e1eac5ee849905be123430285fd00fe06020bec209000214343fc89070fee278c3468315042608742ee8059066e0d6c28387f50c461c5c122817d076617bc19a80b50f66076c1f7824d069218bc0fa849f05921d8c2b982511f1a3e4a128c717121e244c0918c53196207ac3c682570e8d09363d980b5062a1c5c31185070fee260427084b106b615c40d4824702022a1432f89130246194c3aa8b8f196207a40f5843d189a117402e81dd093d076e34685ef0f66141c3fb898109c212c426380550b3207e40ed86e3141614e432685ca82fb1a3418a871700b20cdc1ad8385060e08343ee817d07de09341a4862f03ea127c16487630ae626f469789371272151c63c89f901221e440c2819b10e6349c21e424d862a1c5c26385710352091c32f875505261c9424f82c9207226f2123c6230ca2222c531417d840a1384263868d00b20cdc02a802f0b3207e45f486e30e4a14e424f864d02f90916109868d0002143418a87170412188c28387f71302138425884c700b20cdc1ad801900360fbc02a859903f21ba4371872517d214e424f80af0c9a05f42f781db0f6630ba0bec3150ec602bc02a87170c46141c3fb89810962) (ReplayFast.packedGroup 6 0x2a42f7837b04fa1ecc11081850326067c0d48527087a0fbc02e8fb1005a05246db8c8b08ba127c20485670556089a110c693062a0dec31487b3059a280c5df8a0918a602d414c849f0ade2ce43b182270f1208840ba427d922a003a054c50d0152067c0d4827d087902a648a850d03fa1a343498629062a000413f849f0ade2ce43b182830bee133c144836f060e0a3432f87550f9604f420f8305066602a400580050c9a3b9464b900f08ba10244ea82ab10cd0a36328900f13aa264c62988d30f120fbc39b873b00aa3b9422e428999363c5c2758d6718990a0e28687f7130207f4263868d0a0e138401a872d1d2e12c42958df1052602bc55e865e84ff18a428684c70d1a0c54000874b0e4e097414982e704f617dc32f83ef0e2a133c32888d316ae2dd213ec3ef019a049a0b6c8c10e46206a0b5c0db060d04e6068813882a31c9c0a8413d883e0cb209cc41f027101be155845c801f03841a4816d0b6617c413e864b07da1a34286831509be000424f800f06ee0e0c2f7869314ce03443e7820100fa107c22e85f70cbe0af4447831e801f16d4286868d0a0e1fdc4c084b50ff223bc18a87130ec615bc26986110d0e055c26f8001001e1a4c03e85f709e626344c98b55172221a448789d513e224dc800827f02d601bc439888f0cbe2c2c3398fc308ba107c51b406f8ade184409e890300dd05ae3898aa102d608aa13fc7370eaa3314447865e80fb1f0c261807c801f0c5438987630ade18442da84790fb6003c44a88070bde282406887cf0402314c48c845c84fb17c41f6821d0d1a143418a80010d0e1844269849f0ff224b413f86930e1e1f6c44a827d06f60dbc2f780d10f9e2bfc10083ef08ba14fc16182111a8509fe2da850d0d1a141c3fb8981096a0c543b1856f09a607f426187c30e562cac37a87370eaa14ac32f8aa7111e17dc61b878884fb1d8c2b784d30c221a1c38787db112a2e5440380db1412314c4d1870b0f2209fc108416d81c217c40b6864b0b6614343a584df00021a34261815704fa0ddc1c185ef1d3a1a4a13ec3ed062a130c2da874b0a0e184426987f7130212d413e86931ff21f0c4bf872305060fbc2f786f50bee15c4101871909da11745c88937035d09f62da85070fee260425a86110d0e0c5423c800f0bde299c3e7841f083a0a3432f843d0bee222c6cf85691e2d05b6286868d0be200042d987270e96130c578816d0cbe17bc13e827b0512222c1bd87b1062a18a41f785f7163e0b342b887150523133c6ba425d897636f418e40e181c216c4346850d066e0d2418a84c70be206ac12e86930522127c2b7889b0ec60c0c1be83730c9617bc0fe872b1c6a1cdc3aa85370a56197c18e85f70c4e133c388878913ee2e444eb84eb09e62dd400c85bf0cb2005c0668a30863b00d4653430391361a34286831504ba1a4c26380010606192c163831d07de0c7c2fb83238e5207e218fc7130ec615bc010862716590c7616381ab11361c4c4d78c5312f2122421b89f116ce27dc63c89d70ec615bc2d8801b07822b7413489bd00d218741038a4f146a1fb474443038d1a0c543b1889b0ade097434981ab00021cac18185f70c4e133c388831d07de0b2c00e8d52863b16c418a8711099e189c3b1856f04f20a8c3c889f71722275c2758b750b7e0c02181c50d0d1a16c412e86930e56131c00081f90c6a00d41f789bb0596207c5de87bd0bde197c1fb8b0106010a46346850d0b620c542f8825d0d2606ac000897f0e4617bc1b982910c960b9c18185f70042189c38c84cf09e6264c4878101016a0c02181c68d0a1a25fc2f78723098e00046de81f90c6a329c1f789cd000e10bc17ec3f70cbd0b9e28684c70d1a15c42b483ef03f217da148c5b10be225fc2f783730e461d2c0d584c7043a07f4579827b05121bd432f83ef0f5a0fdc20b82bf052109760d5868d062a17743fa83811132097424f8b390ade1d8c16784490f120b040bac5b10fea2ce428387f70602278c0ba8746859f27dc4f889d717e231340b7425d91320e040d5868d0a1a16c418a80010532192c38b82cf0e4a17dc010856904b90b4e4ea89d313262fc44d08dc6859f1a3428685b1062a00040d5838111320a6432587170c520b3c1f782c5003615c4169825d8c5222641c081ab060217dc64d8f1504b90b4e2b8874b098e36f46c1800700061bd429c87ad0c9a0b341388a0a859f1a342868315000206ac1c088990532192c38b874b0c52131c2cf80550a7219345ba89d513a624d45f882cd1b8e1eb437a81e914de1be214cc74b0c52131c18a81fd0e4e1bd43d682cd1412282c4c989d704f60fbc2b886bf0a860a2448e85f6851336f401a8d82850712dc6de86410e5e13ea0acc6410a0903862f8833701c21a3428682830c960df426f81570d260c540ac85b30f860c54526874b12fe1c8c14685ef0dea17dc0f482030e32133c22e82b9145624dc5c8834907da1844143c56909e50a0e286827d0b6629340fe8693062a1cac3e186f50eaa1d64295865f08ba2a9c2fb83ed0d1a133c30a8349093e15bc449876305821c446a98ad9163d09f6393874b0b6629340fe86f502b71f0c34940e18be20cdc070815b0c960e04286868d02ae0c540acc3ed0692056424f415b8d1a14342f884df04fa143434683ef02b60c541f68349093e22642b8813d0596))))) (q (q (q (ReplayFast.packedGroup 6 0xec32540758d260c540788083039e057c352802b17d6127c2f780c10ade2ce409185f7122a1ecc3fb843d11c6194c09e818d0a4e039c08b85f90bea04ac3258379044e0a8c1588074827b133c31288950ade0a245ba837913aa008c7fe412b8056073c17787b9047a086c2328e1f09420f0c1aa41238b322a0207dc68d0a1a004c34984c7062a003c44c80fb07de15c40d689150c36048c2fb84cf0e2a057432581fd00622bd421e865316ea27544e8899316ca13ac64d85c706ea17bc063801715d200fc6fa845c82471fdc47186930c3606b42b88899062a03c42708ab9093e2ce4165844913ee27c44eb8c7917e22b74626837f005103ee44c850d0026131c3468315001e1a942f7837501c2186c2d087b30c960b3438b8a091416314c4eb89af093e2ae43a585f710ba15a4267864d0dbe2dd422e818501f5038648a8012818b0a3c13b40ad8e4e09ea009c0130691015e4ce8a008027003c28680010d1a137c00983370b6616d426180c9024617dc02b86931dde031432287c3087a176c32685350ce62c1432f864b00e2037c1f780ad111e127a056c01f062a1c642b484cf0a0e02b45388763059209c44ad40df839e00ac08c4071830a068c08c802b07dd015e2b485b300ae21cc44588950cbe19cc3aa87c91546215478c845d083e10f42f7849f062a1c542d98af102be192c1f781eb06f2007c0d182bb0082237202bc3150b6601c432583ed0c4a1c542b484cf0b6a03c428386870fb6015c3fb87f9030a260448384b509d626344c98b9d141203544038d1b06da00ac06f819707dd01c618a87150ad2133c2d980c9098616d401881fd024e2c145748af507de00fc22e843d0346015c03e8a710ec60b0c3c889f713ae31e4038809480fb1c9c52d40578c4a15a428386870fee015c04a4013801e004c26f850d0d1a141c2d985b5098601f406286450f8603242fb843d0bb60c542b481a50c9a14d433984cf0cbe224c582864b0e320fb4056c60d0bbe1fdc02bc9d51302264c25a84ea8027004c44c86928027137c007850d00021a3428385b3149a0324349831501c2192c1bf80ad024617dc2b48625099e004c2f7813d0cbe19cc0ae875507de0154015885d15d2117415c83f302ea06140d28d1b087a015c0a98419025603940868dc71412314c4d7849e82eb1764538876303ed057626786250ad20dfc162801f11aa0b4c5aa88f5035a05262b48adb012904f6312837f0b6a1ec46338a09132613ac25a87f71301004e53386a507ba0fbc16280128247305c019850109fa1ba46f840e18d1a0c54007850d0b6603240188a23024e2ba42fb828107de11742b482bf01c210d41f640e193aa314c224849e801f003c1a440a98e6238e2007c68d001e14342ee85f101c2000418a80a902461a4c48a861d027a17bc05a81510bee0574325872b0276197c4478879093e0524271415190e61ca431a8cd51042197c3f4887909c504f63fc890710e60c542ee897f040a1f1412b849f0bee15bc44788830e22133c32f84e30eaa04ec09e841f1e3221543258333109e10f43268021044202bc416819f13260c2c48789d5066a03e435c868f01c505263a5815105e2076c705821a8247143434685b1062a17742f880010c52222c43f88950cbe127c48a84e302ea17bc1bd80b5024617dc2b484cf02ba192c0fe872705e2052411f83ef003206a46bc891c824702d43d9837b0c52143426383150e4a36f40fc825d06a6329c1f7864b05d600640d4845d1f2607ac09141758ff2241c3aa84c7062a177410287cb027a107c149827d066629e438687270bee02bc185864b099e0cd41c1824481531a34007850d062a17742f880e1000202a40ba864b122a187414385ef016a0a342fb815d86ee15a42678719004213cc4c9890f0ff2241c0ae80fd03ba0402146c68d0a1a00040ba864b050e17bc05a87f71302187428384e10e5218d414184b105ce33541f7865f035219443da8d94850f0c544bf87c5093e095c2fb831f05460af4158845d050e102212bc7c5098e1ca431a8256850f1d6413a4283898e0c8a13fc41d019a0cca12bce35103e14ac12b41758a1a1a3418a80010a0e1cac09d82e70cbe05d42f7824707de06a448a861d0ca21ed405a87f716ea36544c089d513a612c44c988d9099e007408084f306c21c4418381db093d091e177827883b71fb439588c102a20bc47f78de3042a1e042fd85f508ce0d5443584a3078a0c220bac50d0e560b9c0fe84c70d1a0c544bf8a9d093e1cdc2958763063a17dc3138711099e1e244fb8b9109e6006400e8fab05de0fba054c68d001e143418a85f101c21a4c31480a90c960e0c38b891502ea17bc3d980b5059a28244c9824703520fbc0ed85f7004215a42d542478d1a143418a85f1070618a448a81750bde1ecc1668a0b122202d438b827f1f2617dc00d81db07dd05d6346850d062a1c5c1c18629098e00041028175033e06a421e83ef00ba10740668333002e1eb43728019005e0b3417382910bed05d6346850d062a1c5c1c185dd04fe17dc123849f0ade1d8c16787911df20af40ba427f8ff2241c18a8717070618a42ee80210ad2133c0c08a630b860912123c50d0e960c5438b8383098e1c946de82e7052629bc123865e84fb1d2c39286f48443008414340a98d1a143400785b10d260c542f880e10002) (q (ReplayFast.packedGroup 6 0x52c22e40418fee27ec4e383150fb616cc2da8807100a21cc44487ad0cbe198c3dd875510aa2a8c78c83dd08ba10f402084e480eb0c5426780030b6600647fd81ff005a2a0c5ad86930be2192c3ac874b0cbe18ac1c1845d093e222415e80618ad609aa01dc315000600142d986670986006403083ef0ada00ec2f8803103be192c3d687cf0f921f0c3758719058a17bc32f86931d160dd44468d8f093e1d8c6a5870704d100ee2b68315099e16cc261803b093e1d8c1658075112e22443498b210cbd01b65d98595183a06ca030c315000600142d98667098600640ff802d15062d6c01785f10c961d643a586eb0cbe17dc1be845d093e2c242ed8891099e0b042b586930c1609aa014c029066e003c00085b300c206c42f840618d1a143400784df12ca17dc014833700fe0fbc2b68315099e16cc33384c300022c7c04a849f0e2201b443980a30d2618f43e18fdf0d8e208c2ed864b0bde1b8c05780cf06ee10f40cd80611af202c2051c06d10e61a3428683150002003c2d984cf0ada025424f8711024a222432f87550f922a8c78c845d087a0104161819b1a5101b6346850d062a000400785b3099e15b404a849f0e221d8c05186931fbe192c164806c81471a3418a87110ec615b4267850d0002049448e8d5317220a8c16482c30c96117411e805f0eb2214c1038215021a26c204ac3150cce130c3a5859b154a3b747458a2908ba192c01f800b03361c6415d8d290c1618ac0ad85da80ff1a34286800f12ca17dc18a84cf0b663fec0ff81d500aa341c5ad8c8f0d2617c4763849f0cbe192c090812505461d8c2b5888902ae354a014c4df001e143400085b312ca130c33385f7062a00a42f88fb7019207fc0ef843d15d20fbc3d687cf0f921f0c22e85ef0cbe1a4c15f8715111a0dd4226897717e2178c1f640298d1a14342fb8315099e003c2d986670986000401483ef163e069c2b6803b093e1d8c38882cb00ea21cc442889711221a4c32f863d0f861b1c41187551f8609cc2f7872b07ba1f4c1b9864b1a5e083403f8a730fd6294203fc50d0db227fa03ac3150e2201b66a980618c2a0fb201dc1a7062a16cc3a5859b154a3a2c22e803f057e024c47a8b55123a1a4c3e18c4680530c542d984c300aa2a0c5ad87370eb21d2c377865f08ba2fa403083fb01a210f42f7819d06e6127c3888891164d003e00783488027039c0db8116801f004c007850d00021a3418a803b0c7200a402780e10a4e1a3c03a849f0ade1d8c03f85f7099e1864388806d07de01a40cb899d139e26345fd86b880db1a3c0e780550056037c060843d0ca6063435c89d51346019403680a305ba102203fc68d002601d424f856f0a1a0004007803b0052013c07085270d1e18e426383150e520a0c0a880331376140466a882107de132c32f88ab00d2065c32884e305fe273c35e40758a1a004c3468001001e00ec014804f01c2149c31c831515723fe4391807d1c8a17dc1f782e70c961fa4267861900d21c6427188d505fe2632027c1b901ce0f5a014c03b0d1a004c2868315001e0004283833701c2013c1f78571035a01d424f889b05961d8c01485f7099e1864388879113ee2e444eb84eb0b7e2dd2014c68d0026143418a85070002003c01d833701c2013c1f7857100ea127c3b181ad0fca284c3fb892b11c618e426380f109c21ca412b803313763bcc2f78821103e37a43d687bd0de602bc32f88cb0ca20fdc42b802906e210ba014c3f70596226c0d68571005209c44b0897b13ee2874243878f10721cec41581ed07760c6a03ac1ad0fee278c31c84c70b621e0c55c874b0e4625fc2fb89cd0bde186432f88930ca21ed41fb86c113a22e3c69d897d107e1d1415f848b06ba0dc4183864b01d228ec0fe803113c233b43cf8af5001605e2027c0e10d1a143419b800f002600ec31c85b100020a0c352802b0bee17bc2b4861900ea045c5f580e901ce03041838527087a013c221835d0d1e127c44d8c8680eb18642d88315099e15a408180830fee238c31c80f1036e070c293843d009e1a3c329849f0d721c444ea899318a613cc4d78022809f131c3a5872310ba273433f403b802614343468315001e0004283869301f60cdc03a83ef0ae2038430d803b025617dc2678715009e068c0cb843d0a4e030404a80e7046a2fac32f811710620064018888b0f5e19442fc85f509e6192c4c989d51412272440484e306da399c2368871060e01fc14b8356809f0c5438a84cf0076186c2b8804f10e6222c43f88950cbe138c24f807d0c96007c46a899316aa275447a8095087a194c715854b0d1e024429382a31a190256060805d1ce9013e18a8715099e00ec3fb88e70c3615c4263804f0c9607f4018807d15ea2fac24f843d018e0a2432985ef06c62dd418389d5192e314c20482b70891013e30d85710a0e007c46a899316aa275447a809502921b042a582bb0ca6013c045407d83fa00c403e412b8fee260434984e1182e2ae40198ef509622c0c24f8beb01d217bc59c80af01820c1c3d9843d06c6082201dc61b0ae206140e281b9087a149c329868f00d21ae44ea88f718a604ac2fb8ab90076225424f412b830a15c40e2843d0ca6186c0dc85270d1e1ae44ea899300d20c5426787150ffa23544d180190c961d8c0fe807d093d00ee18a8ab9093e0514224845d0592) (ReplayFast.packedGroup 6 0x23dc49a899318a6028c24f80950005028e38b85070ec60b242b9822b176e1e343c8825911121d1a04ac4cf1669020634680290a1a0c54007801100c2192c38b83830002075405e865f00aa188c3d7806d0042133c0c0804d060e243c4898993196213cc166856b10e621d424f84e305ea0952036c7f713021a3428680290022003c05e865f0f5e16740ea84c70a0e17dc258862f021e00bc50881f9093e17f437488890dae2fa477f880880c30c542ee8c8f00d63e0c1f785f7093e00742b9862b099e24744c98b55121e23d40b7804d06f60dbc2f7830700c2024403280691c6e149a030c2a30586117420d8ae6809b3bec080843d015e02d402685ee80bf039c2934055922a00a2020c03309f9004e4de820d0fc634b2008c029001e0044318868d0a1a0104325833700020c5402f80f100c2127c16387130ec6004c1f7857300aa17dc267801f00da020403fcd550b72354a036c2c70c621fd42ee85b10d6601b4439888504e61fa453540558b2a0152036c7130ec615cc3c889f71722141c267801f11aa355431684b51306271202ac72900663a5a009c68d0052143418a87630082192c3898337058e003c318800100aa0a0c352859d16b600ac00981d10bee17bc32f80a5099e15ac1b8889107ee01943c88c6313ee314c2a7897909060584293406180be1a3401485b10a1a0c5400780110c62010432583370bba00042cd897f0e4622fc3a58ab900fe27342f787a10f5609cc51d85f707de197c1b8875f05461f4c3f484cf0e32007c1fb8d2f0f0213bc10682d51479017e014850d0d1a003c00886310082192c19b80010be2017c24f806107de069c2b9891500da0206439888504e61fa4271406d862a1d8c38982c706fa2d1c63185f70b2a095c394806d05fa17ba030c68d0052143418a80410c961c4c19b82c70bba17c4007805505062d6c2fb865f11222d1c0b7405f898e18c42d8859b12fe1c8c45f8fa50e9609cc3d087ab0de61fa430185ff0f022f7436a82e1007a14d43378e7880231a34014850d0082192c19b86930bba003c00080610102127c00883ef02de0b1c18a88970ae61124629897906fe017c2fb84cf003e187c135405f8b2a00cc55b8de900be28840638527087a35f42f740118c66131c2d880550d4a16745ad802b03a21f446798beb0246180400887350dae14cc37a40818052003c346850d066e010403084c7062a192c3a58ab90bee01fc1f78081165e01745e340818ada007c16284cf0e2e0dfc48a861f11aa34a44c9803f12f2394c5e3865f089a10f203fc50d001e166c014863300020154015801303a233a2030c64b06fe17c403f849f112e0b1c0308081034e2d0a040c3150ec60b1c44b871706fe177404083ef003615cc224826913ee27c4383891117e22b2c0b7408181022452030c3150c1618bc2fb84cf00420182040c05516b6197c2ce82c7112e0c5438b8623168e1ebc2fb88130c5e284421e85fd0cde072c36b407f8bba17c432583150e2e131c1bf85070e9601fc1f782c50036069c0b786230006133c2b688d51a52264c01f890f178e3bec21e40038fee26042ee816f0e96166c26385f7096218bc7438007000609f45e385390f5a10f43268f0880ff1d2c2d885f10c960c5438b84c700aa2d6c5e3865f00fe17dc010862b028e2234325837f06021ebc21e880919223c0203fc62f005e3a1a020c041066d01d61ba83690bde406c183406d8c6219b445a86d50bfe38c2020c029001e0104318850d00021a3418a872b0d8a20a432f81fd0bee136c267807f093e1d8c388889100ea15ac2f8803100da278411d83ef0546081c3c88d3313da1f4c7188e631152138c293869500d2267203ac6310e561b1432f8891062a20a42fb87110ec6133c2ee80f100ea0fbc00e856d0596354c310816e80ff1cac318859b117e1d2c13987a11cb61fa458e4075898e07f439586310b6201542ce8127005a09e411d82d904361fb4709881f01a61bac67e405f81ce06ec77a40418d1a143401486930082127c44b8b390bba003c00083150ec601ac2fb84db0ad6133c02f85f100da0fbc165879113ee27c45c88bf102de187c27585c50ffe35343ea83071c4e138a036c0290a1a00c40078633000201542ce8c9f03a2004c040405f862a01ac2fb84cf0ad6225c1c0862b122a01d422e805f00da0fbc165801d04d501d63158381062a133c2b58763112e0b042dd826b07ba0fcc1fc801d0bde10f474983ee80db1d640fe859d005a117c172823d018a2b12035c72d1051010601489150a1a003c2cd868d005216c434980010e961c9c41481fd098e17dc26d86f50c3e01ac2f88633006208fc11d82db043603a47138e810f0201043e8406b83fa1c9c3a584c70dea1eb443283ef0ada0c542678381123a22844c9845d14120c9443982cc808322e43d0403b83a22b82014c4df001e1434000868d005200642d984c30cce001418a806d0bee00ec19b807507de15b402085f10c7e06f480281df093e192c34987ad0f9e1f243b18711059217bc32f83791112112413489f10e0e2fc440040418bee00ec19b807507de15b418a84cf000a16cc078803d043a3e0c7ef849f0d261c44315891d131e26344c98b5516ca282447a83ed062a1d8c2d986670d66141c3ed87f911c224b4020837b06de17bc10887cf009a080415b806b087a))) (q (ReplayFast.packedGroup 6 0x197c3ab810708b902264478168807b0fbc2be81a90c2217742d984c90c960b24389803d000e080c102800908ba17bc2fb804506ee2b3201ec61107de06a432587130592097c32f857d0fee26042ee85b30f8613242d6803d0bee12cc3948bc500121bd400287570bb611743268aba807b15f40d4861109a200f40448d290bd6275475b40f98c2217742d980e10bee134407c849f0e460bd46d6896b013e28cc32f852709c6195406c812481f317742d980e10bee13442ba86110e2213cc5aa89f1027e03e432581fd005a3eaa07cc5dd0b6603842fb85750e22184426884f316aa27c409f8b91126e264c4ea80f9027a07a4102822b06ee17ba09fc2a305d20b7422e8f3b081104f62ee85b301c217dc2ba861109a21c442798b91126e2d544f8899313aa03e44de8307072204f412f865f0a0604e422e85ef06ee2bba09ec5dd0b6606140c9819f0a4e10f423280cf00a20794254865f10e61ce47b540f98bba16cc07085f70e2215d430882b1057a102422e85030cbe1ce444786550f12038c36089870ec210f40c2852709c6108423480f88237086c3f987791466154c2ab821b0fe611ac08d8a9882571c8c095403d8e3200f2095cbc50b162f742ad8ee2824f21e434489be824b1f8443c8689032626fa091c779095504863bc8ee281f322ac253403d89c20224694803d121e00fc73b80f8823721b425183c9049501ae03585f0821f15f40d687131566275458a40d391360b1c7b540c58e460432035c06b069102fe436818305420f4c418406b80d6142418a8337035617742d987c3099202fc00c80090bee2c7c2ba80210c9607f43958061014e041439b849f087a226c69b89d518a63dac1518e09047e17bc1ad839502d62b3a05fc7f713020c5419b81ab0c2217742d987c3099216b405f85f709661ca45e2800901c203ec003800507de192c37a85db0afa0b1439b864d04ca356424f8045021a117205fc7f712560c5419b81ab0c2217742d987c3099215d426880c5043a07f439580610e6e02fc1ad837306ce17bc0f7830701a20ccc19783dd060a034c1f7810f093e043422e8117808a2e82087c57503561c4413282cb0a4234a205fc315018a1cac0fe8575035617742d987c3099202fc24f810d014e0d1422e83ef0cbe0afc0228893142902fe26886110e2213cc4c9890f13aa02fa062c4d10aea06ac308864b06fa1c64279899316aa2e4448789d511ea24dc07f80bf161a17ac24f88731126221c35c865f0a4203144ef83ee81a71cac3e184c904f200b408282e5047610cc1a580d2821b080c4cc41078586076207dcbc5000503de16c821b0475038e0cf8dae81c313243948d2102b1034e424881a818b17742d984c90e4636b43a48293068a25043d081e905461dd41908a2b09cd02f62ba857d0795029e264802d03fa295439587c3015a0bcc6d683450bc21a0403c8779014e3b8c005810680d70c541a486930c2e0cdc1c081ab00d602c644c87db092217dc2ba871509a22afc15484eb1416146412d406b913206ac1c084e10fb6185c3fb849111c601ac24f870f0af60aa45048a0b18a6275c05e8b150a3e3dac16382cb004d01ae44c81ab07021f6c30b85dd0b6613242c587250162192c38b82a914162fc44bb80bd0032006c035879507de156c2e689db08ba0ae40b1848b0cbe0f741f987490492299c2f740bd93ae24440d58b0f01fe144c2f586ba81631c942c585ad09c21fdc4c084b30fca284c47181ab0bba16cc264821d03fa000c01a85d30ba201ac85680170dea156c2ac803f0e6e1d243a6865f08ba19541fd8b110afa0fbc01380ad05e629544d382391dc610f42938a591192215c1a08183023604a409f83b9124620ac72a40a38d02176a04ac57b0cae2c52040c7b1059901b60498c891ed501ae2c5872509fd01a63ed84250f3a1c3c3b28d3080c307f4118405d8fb60aa202bc7ad0bb5015638a870f07d10136026841307060caa026c38106fe1b2a014c899112a0c9a008c7db0e2e2e52007cf171afd000e39680350f29000628680290022003c0018e330c66074c2d880010d1a0c542c1811707de180407480e71c96249c43988c3117a127c349865f167215cc3b1804d0c960b243c889f117e224543d784e3060e1f541b68800809b0c54719863303a6177403580310bee2c0c26785ef02de187c27183070a4e11bc034869500ad000e34680290bba14342f88011001e000418a80030d2618c44618f8b04e61f4c3f485ff1c9606140ea81c1039a0fbc0b78527087a0c1c27180690166035c3b684570d2a05c4492892911b2289442f804d0c96006c1b580f6809b04ec7c1865f10ee127a001c68d0052143418a85dd0be2004400785070006061402683ef031e066c02a864b0706006c48a86230fee1fe4293843d13c6241c02e8f6f0cde390424f8ec10bee15ac3b182c90bde287c3d980b504a2038c07e4055862a17742f8806b0bee18ac267856d003a24744c9890f02de1fe421e890700ba19bc76085ef06f602d407e8233066a038a026c0030d1a00a428683150022003c00080bd191e197c32583830e2e015431187af00da00842678181060e013424f856b11123e54279404d830a23147b782f5087a12a40c384650a4d000e34680290a1a0c54008800f0a0e0184325838301020fbc00d89150c4601343fb890f13c6) (q (ReplayFast.packedGroup 6 0x17742d984c9066e04f41ad838106e60d9c349863d0f8604fc00c8b1f0c9617bc0fe806101a205420a3c2c11e7104fe3c185dd0b6604fc30a84d10e2215dc279864b16aa27c40a3413f8bba16cc3e1863d09921d441f383cd03fa1cac03080d1177a299c19786c5027e1d7209ec5dd09ba1e0c2d984c90bee192c30a84d10e2215dc0fe814b00322c7c52a843d033a054c09e8693112e0524504899318a624cc27541539a3a1a142b086a10d46117c271852708ba1f841608d2282971c4426886150bba16cc26484f313262d544878a0913e2052434987c3028e01841ca8737060e1e343c480db08fe03fa09ec4c90f8601840a58563027905462ed80170cd2014c3ae414b9a3a117c3ae88b5205905263ed903e828f132431e87c30e56018441187371fb503e6026803d01f20c520a2cc1d000504fe136834b046d04f60168d1d09921f0c030872b03fa02042b285e105ca025c56f875c81f31d7c2ee86f70e021bfc3b0876501f2049e60e81078006192a07cc5dd09ba03e409283370bee1a4c20484e30aee0e0444b86a1100e02045048b1f1ff903e62ee84dd0b6618f43e183370bee102432584e30c2a15dc39588a90d422bb44118081060e0d6c58f83ef01b613cc5a88d728103347404040a180f2117a026c03d009a0c540508107024e185c07c8692824f1c4c07c83370d260b1c3ed88971fd503e660e84e10e2617742d984c90f8603e2050c7130142049419b85f70d260b1c26880210aee225c6a940a18142041e1be83368143041c38980a10bda1c1c19b85f7058e00842bb8dc881431c4c19b85f7058e134401085771aa601646978873110a102410684e30ef60c1c35087eb1f3d013601e80a1009a0c5438986ff0e06049c30b8692824f17742d984c9066e1fdc34982c71256225c4038a0917e224d44bb82290446006400d81e907de295421e819d09160fe41fa81f0809b0874026837d0d55049630a861707c9028618a85dd0b661f0c31e875f09921c4c38087030ec21d9405084e101f303843948009000e001437a85db0e6e1934334866b0b5a0cdc3fb83ef0cbe10f416389810afe224402184b31335028607c835b014103e62ee85b30f8603e40bb88a909c503e607c80a18142041e30a85f681f318f41be836b095a0ca445487eb04e5028638980a1066e17dc1f78b1f058e15e427980a997262612050c5dd09ba347427184090d42020603c8564807b00f42f8407385e21c9c0fe802d015a01cc11c838d0ef2086a03dc423114901ce178872703fa00b46d680ad04723b8c1c6849d00ae086a035c07b1a2900f601e834880b30ac4561405785ba374201ec509062a00f403585dd0b6613242d687f70d26260402c83ef035215f402b8019163e007400d84b30c9607f439680030ba6174400b86f5007e1cdc039849f140e197c4458655162101ce0fe85dd0b66132437a8737002e00fc2be81a90fb618443c188950e1e2b4458885ef0cae0dec21e8807206e282422e8c5305861e4a02bc06b007a01641f7857d03521a4c3088073093e028432581fd0e4e281c178865f1116297c4e98bf100ae00d411f8d9306b602042f740578d2617dc38a8056814306a434987db07061c5c050858b0e4a02a4445887f0cbe03e427140a98c223f42050c6930e2e0e0c0d487db0c2217742d984c90c9217dc268891d1326243c4ea8a0901fe179440285eb015e1eb4332896280e715f40d486930fb61fe447786110bba16cc2648783112a1c3c050864b03fa015c3968003006a174c2e8801715a200fc2f7837b134e2b0450a88fb056e01cc04540578afa06a434987db0bba19242fb805709a22472050c89507060b244038bf10819016634987db0fee238c30885dd0b66132404180a1003202a4325802703fa0bbc09284d1020a127c21e80591b5a281c6898a330cae197c29384e301b2049a054c0190fb618442ee85b3099200841c187170bee3484054849f05ea344c2d28a330a4e132c27180d90d1621fc5ca40a99a421f6c308857b112a201c5048a0b18a6275c09f80a9013e28bc345852681431a4c2ee85b30992041c32581fd005a041421e8657024a127c50380ad1a26197c1ad80a10a4d04962ee85b3099207f4082843d0d261f6c3fb89fb0c2216b42bd88950e1e038c4e98bf1100e1ffc1ad837b0f5a1eec12385ef106a1cb406886811635041e1c18125093e0bd46d68a33013e138c0838526824b1c5c1c187db0c2215ec44a8d41100e269c2048a090a4e264c6c28dcd0b1a17da07cc77514a5015e30885dd0b6613244c980f913aa282406786c10ffe193402b4059833e01646898424823701dc6b0410790fe269a07dcdad013d03e630885dd0b66264c55f89d506b60dec0718ff7089e04e43eb40698af61e0c21d87c7112a1cf403440a9805e348404f8059830a064c0cf8bef00a2149201ec06b0bba16cc2648315007a006400485f7163e0084475864a807b17742d987c30c22132407c83ef035215f401e849f11821c8c062845d008a024c32583a703fa0bc40aa80a9140e046c32f8059042a1954271840910f23fc2049c5dd0b6613243e180c508ba1c8c46082bb012623d45aa8b671b9a17dc5e2812b02ee340416f835b0bde102410589a4807b0fbc2be81a90bba16cc3e18611099200f403080fb0bee134438884f313262d544ea88f50112) (ReplayFast.packedGroup 6 0x2560d28094824f159c2c685dd0b661324064802b01b20274092845d0e7a032c7b589f71722020c07884d10e220d243fb860d11c6008c27940cb9136032a092c5dd0b66132415182c1056a0d3c22983eb08c2115444d860d0fb61c540fe81050f8e34dc4e98bf10292218c1ad845b023b085411e409d8bba16cc325802b099207f4582809d13c103e60fe89e0802f17742d984c9019200ac06c871301b60cdc00b83490bee1174349873d0fb60dfc5988aaa8197225c358409b8c261ac200bc7130bba16cc26480c9005603642b380170bde0d242fb845d03d60fcc44d860d09a21cf44a38f6b0a3a30da00bc02b0192132410280cb0136005a06dc2c7057a1b3206cc2031855025e45686a10eea01bc36e80970ac900f601e85f0819f23140ea82f51ad2158c771407b8eca1c4c158805880df22b44f2405991c227b43c5404d936a088a01ec509009a00f42ee8059062a1a4c30b806f0dfa1c0c03d85f7183a1624001864b0706082c20481170d4e0fbc24f80cf003615fc06c84e311da21f47f440d98bba16cc458809303ce06140e0843d0a4e010c06c890c80f701bc10386930d66138407c864b03fa047409383ef163e01ec24f8e3b0d4e0e34092407b8af21c2448e8b5513e2264c32587030dfa185c3fc892d1396036c1838211056e354c3c6887d11121cf403d84e281b7282448787db0c2e0dbc06d88ed0be603fc0c78696824f07f41038117005a3144092c409041e0c1a08ec64b09c21c2437e86170ff224b42b385910b1e15542ab83ef163e127c48e899316aa28244f8811d09c623b443e836f1c2e084208ec7030e121bf4103811d08120adc1078d530f1a0c1c444873d00f7197c03d845c823b0b5c7f040f989c201bc38187090dfa081c34987db0c2e17742d984c9043a0e0c010820d04163714183840913262d545c88463141227c449b89ab0f5a03e408b83ef0af21a9c24f873505921e34115873703d21bd208bc1d500ad03e62b385910b1e15542ab83ef093e0a7c164878d05a202fe39e845c80df1a4c30b85dd0b6601bc1f780bf0bee30742c480030c960e0c38b801b019e08a449b891101f2138c049818503820a1407f40f98bba3074001864b0e2e08a449c8cb10fb6034469784cb113e23b424f40cf8bba3074001864b05760b2422e8fa9093d02fe349806f07de1f6c30b85dd0b6613842688715003a15e426e88d3131a23843af80bf0c96033c06884e30d42024c2b28185039a01945dc8043087903463af876f0ec21024467849e819f1d7c2ee858f0aa6155c24f87650ec2102427182d7116211ac14f886f042a1fc205fcb91126e007430b8383130a0b2424f858f01f101be3ed86170bba16cc26481d51a3a015c049840909c61dbc03785f7183a000c2d1864b099615641c1871720161b72037cd1d03aa015c20485dd0b66024c271876f0fb6185c268871511c226346e280190042192c0398c8d093e014c2bb806f158d024e6a285cd11621b6a02cc5dd0b66132431e88c31fbe1f0c18a864b012617dc2c4872900123e3c0bb895d1032006426585590aba0d6c1c887d30dba08643f98499091e28cc14f849f00b21022049c5dd0b6613243e1863d017610f47ef864b0c2a008438c84d11b8a263405f83ef0336010c2bc8d2901260b2424f40bf83aa347402b8d450812138c10587e10ede2382026c491007a17742d984c9009a02fc068849f0b1e033c08e864a819f163c2ee85b30992049419b83150bee192c34984d10e2a07f439387db070203b45048a0317e2264c69d89771b8a006458f8a5505e6033c21e823910e622b445c819d040e2774271865f0ebe19841fe87a5090a1cdc42c883a81db17742d984c9100e201444687ad1e6e197a067c02d0e4e07f41798239040e1f6c4d487a90e921d7c32f888d13b902ee06780ba81a302fc2ee849f0c9616cc3e187230c7a22fc40c8fa5099203142c780d101da175c33580630e4616cc26481fd072a005c3f9822d1dad03b62ed86d51ade033c35181d681a30e541798ed70fe502fe18a80d10b1230742ee85b3066e0df405f849f113e1c942ac8795005e1a4c1f786170fb61c5c0d382c501da1eb42ea87cf0f92201436a85ef0cbe2fc443983f716e103b660e85dd0e4a1e5401783ef000a001c2d984c9097a176c3a4866b0cbe10f444683d8817f0cdc1be80d10b12307410e85dd0b6613243e180e10e5200247c7895d000e00142ac855d0dea176c39b86690cd6127c06288bf1f4a233409586dd05460bdc0c281d7017e0e2c3f585ef09c60fbc32f843d08ba21ec1fd804303d6279a05fc0ed04321fcc23b80be81a30c5406883370bee0df4589861509a21c6408b8693093e1f6c2c78127041610243bc8dc50fee27ec2d689931722282449b8807100a21cc4468ee30f760a8c16a824d0455049e58981170d261f6c24f871909a218541be812713ba04f63ba888109c5045e38c84d106fa17742d984c90c7a1f0c24f858f018a1c8c45f8fa508ba206415c87d31a5e0834105830708120e2c3bc85ef0f423b8c1f981eb0e6e0b841f78579034e045a068cb130ebe1bdc38086ff0e060cdc06881250bee049e1be8693093e163c6e280f993262e445048937100e08a4439895281a317dc2ee85b30f860df42648615093e031422e82b91329013601e804d01f20c542ee81270f06)))) (q (q (ReplayFast.packedGroup 6 0x22442874095912e222419d407181ca11dc0bf87f1043204a443883d3054101a639c873d0fb101662d984c9019200ac06c8bc903a200ec68e8bff0f86078c1cb875d01de1a8c03b86dd014a205458c40178a7600f42ee86b300e2192c04a85dd0b6614ec01e80c90d66005c038864b00d20fbc1d280310f0601ec34980cb0c1e22543ed84c9160a00fc26e85a90bee134402c8185038a06e421e80630a4e195c0a782e30d16019c11e89bf0812085406e830680b317742d980c9074a00c4065860f0e1e22543ed8d1b01aa034c4a886890d16138c293806b1b8210241838765041e0162069c5dd0b6603241d280310196183c387889503fa15ec26481a3032e10f4293903715a6370422e85ef19320c1a065c60f0e1e22540fe857b0bba16cc26482a305860adc11f823d08ba10243728215206e07cc183843d0bde195c0d18fe51801027621188f880f700c406d40718af601a400b85dd0b66032426485ad0e261fdc1f78981059201c434987db112a183c02e84e10066305c3ca84b30dd21b943a085db007e19347cd865f0cee29d421e85ef03460de47f3405d8d260b2410e87830bba16cc06485f70e6a134400f826b06b60de42f787cf04020172038c2c90e2615ec2ee85b3019213241d48645024a052c2fb84d10c1a007c6e68b5513e2027432f8677087a01c40654069869217742d98017160e00ac03d864b0d2632dc1d282ef047a225439682070bee13440698107039e015c2bd85dd0b662c1c26480c90056036403487db0e1e183c02c81530eca0e946c384551a3601dc39e80d50a8a3dac3458b9d13d901a62bd85dd0b6613241f2845309d21b0c388860d0e7a07f43b28f6b020a34c44fb80690bd2275c32b86b6820f073c02b857b0bba16cc58384c9019200ac06c82a3214e027c0288069020e1f6c307810f074a346c06a813905561514345818d112a3332087c46105561bc2083c45305561b0a069c5dd0b662c1c01581cf099215542a98557021e049c4398895020e13a41d281fd05de08f468d81050952034c233821a824f15ec2ee85b3160e1324064802b01b2073c09387db0e1e183c0a983a503fa0bbc11e8d1b020a081c06a80d300b2086c03487651b8205420a9c70f0fb617742d98b070992032401580d90f0611843a887350e7a01747b5876913ee27c44f78b9117e22e7c27588070ffe1474188830f04cd049e2bd85dd0b662c1c26480c9005603640e7845309d21cf41d281fd05de08f47b58d1b020a27dc069843b13ae086c32b85df1b82063428a410f8aae154c2aa802b039e0a8c5f7800d00a2043c44a810f0c1e1c3c3ed82a30af617742d98b070992032401580d9039e049c1d2823d1a36081c06a80d3043601a46e08139055605462a2868b031a333209cc60f0e1e1f6c22a85850eca1a2c5d240d3992e034a093c2a30bba16cc26480c9005603640e784610e7a0aac378829b040e0864698838f08c6310c3b084a1053a0d44190824b079221c2087c2a30bba16cc58384c9019200ac06c81cf08a613a415583a5047a1b0c68d821501a703bc234817f09420a741e3812880f715ec2ee85b3002e2c1c01581cf0192034c6908c17181e30e402b80df0996156c2ac82a3071e1fc4767810700f6082c2044107912a220c25f407b8e2634f425584d70fce01ea069c713043a15ec2ee85b3002e2c1c26480c9005603643c1873500ba17bc2fb845d0d26183415e873d0fb622541bc89f31ed50176264839b0f9e081409c8294802f0d2419b805d002e1774069810f182e041a087c7830bba16cc26485f70c960fbc388860d00622c1406d82cb035a1a4c058825f06b60dd432f85ef14ce10ac214806281b71f0c26481fd160a036c030826f13c1034e44d857b0bba16cc06484c90e26034c60b8baf024a1b9409385da81a71c4c2bd810f0a3e146406989f7172217dc268860d09d5052e3e186450bb5043e08785f7003e0fba087c10f07dd0496019800881c3068c065c0431a5102762bd888f1d85017600b87830bba16cc04e833701c204fc02e8348812b305c001405d819617742d984c9019200ac06c857b012a305c5d780030e1a118438d82c10e7a195c02e8792812b15ec06585dd0b661324064802b01b2049422e873d1ed627dc4eb8095087904fe26480c9005603640288b050255038604e85dd0b661324064802b01b21e0c32580db819213243e186450e5601841d585db02fa211c3ae409d8bba16cc26480c90056036400b8783043a036c19b812b01c2032c09f8c17175e1b942ed864d013a0d220a4c94512f6098c24584830482061421b82a1023204441a18218813b1c4c2ee85b30992032401580d90af6017406987910e7a1bfc229809d0f8d01764fb89f113ae2fc458a8185034a046421d835b00b903862ee85b30992032401580d901c204fe1a4857b113617dc22e843d0e7a34dc62a80d2825700ac0e18051014a2fbc03c82f8802f1e0c2ee85b3019213242b38551002e16a43218033182e1404004870d0dca176c325833701960d24093c64d0bba16cc09586b5024e1f6c1bf867705521e1c504873918a6034a095c1ad0bbe1a4c4e987db06fe2fc415441278d6a11143ed809d86fe06947f282a8802f159c2ee85b301921324015858d01b2005c19b809d024a117439e80cb1ed627dc4eb8127077e1d440fe810507b6) (q (ReplayFast.packedGroup 6 0x1ee306809a80e317742d984c901920f943a883bf07d61f6c0188727017a06b430788991c3640dc086835b07b61eb432b8fe5100501662ee853b00b200f2036c00d093d018e0088055066e0b141f740558a7600f402a806300da17742d9864b00c31c8c3e184c903fa00c41d5806113c21e640be4063866e14ec01e800d00220154038849f000617742d984c9019217dc349864b06920fbc309889903fa00c43938b05017a06b401f80b106b60da41ba823f1c360c1c2f782db00c604cc53384090a4e0f7415940718bba14ec01e800d00aa004424f80598c96163c5ff85b3099203240188587160a018c7db866b038e0e4c36b81110d4603ba02ac011001a015402c849f066e17742d984c90f86031429d803d024a17dc1a483ef08ba134400f8719017a18340d680451a5101662ee85b3099214ec01e80c900aa19143e18011001a02ec24f8723018a311c2c788bf00c60e5c40c87f30d421dd436e87a1021207d202ac011001a14ec01e849f1086015419b80590d2617dc1a483ef0c2606b405840558a7600f40068011093e210c19b85dd0b66032c02a805986fe1a4a02ac0170d2617dc32f83ef0fb6184c268801f111a3a546e240178e2e1c641f240118bba16cc264853b007a032401580d900221914092814b09ba005c02c807100da029c02a832b08c20e5c153821900761bc2038c5dd0a7600f400b85b30992049426e80c90296191401580d9001a0874049807100aa00ec1cb821880e30c9c15c845080b3177429d803d0022005c2d9805900da029c325406d801a17742d9853b007a01ec18b405980220cdc29d803d0bba16cc064802b0c8a13240a58017001a127c02a839707460d6c09280d908ba17dc1a485ef060e134438c85750c1a07ac1f9820d044624dc4988b91173e13ac28d851d04cd01563918119139a070c340403b9b5a01e417087790aca35a47718173053d005e2d984c9024a137432287c31a3a00ec02c8397012e1c8c45f87f31031004619b853b007a0034008809500da0a8c2ee85b30992032401580d9002e13a424b845303fa1c9c0568dad054e041403886c2802f14ec01e800d0022025403680030bba16cc26480c90056036404180f1002e1fdc32585f70692238c0fe80ad0e2a184c2ba8899004604141ad82d31a6e10f200bc7db054617742d984c9092a0fa418b8451002e015430781fd054e041420884251a6e274c5f88b9b055212941ad811c80db0a8c2ee85b30992032401580d91a3a00ec0e88bc900da31ec6b4807701de0e4c23082a70de1025600885dd0b66132429d803d019200ac06c833705721172049c0930d9a0a942054093855a0ae422a40118a7600f4015800d0bba16cc26480c900220254274849703fa1c9c05682f3072608e46d6810500d6024a04ac53b007a0034001808301e21f6c2fb87f7093e0cdc32584d10e2a184c47181fd0e4e02b4011835b1b8a359c0764093843601c603c828b15121bac3a4810b0145000e2ee8843182e000c18b406d8bba16cc01d832b064e01ae01581fd0e4e0bcc1c9823918f6086a008c6930a7600f4015800d093e0cdc4218dad06fe17dc3098011069202c40c281a500d3066402ec43d0236149a008c8430bee184c26885dd09ba0dfc6d685b30992032401580d908ba1c5c3ed8bff019607445e480970cbe0354271873f07f6223400888070d0a280c5f886d71a7625dc326883b10b6120a00bc0290929003618a87830bba16cc264853b007a032400b834917fe032c32f8739001a0fbc2bf805d0f86049403d80bb0bee192c21e8711003e0b24021806d066e074c1d488c3127a207404984e30fe61d8443b80e50f16149c4fb81891d31017600683ef0afe14ec01e85dd0b66005c1a480cb0cbe1a4c3ed870f111201a419b81d3037a192c164806b20d600cc2fb861300b901ae444873906b60e6c4a187b10bdd01a62ee85b30196197c444870f0fb60fbc2bf873917fe132406482cb1ed6314c4bc806906b60dfc1ba864b0bde07f43e781fb14ce08940ef4069859622242bf87390992250c22687ad017610f2006c53b007a17742d980170692032c3c184c90192347401d802b00b22f2406c875d001a02542ee8783001a16cc065865f0d26222426480c90056036422e8bc903a200ec68e873917fe01a419b813f118e087415e83fb087a1a8436b85d5013e01dc03580ab0ab601c417c409f808e0d6c2ee852701de062c1c48a3713cd01b644881a100d902561c7849b013e03ba034c0950bba1e0c00685b3019601a446340958bba16cc26480c9005603645e481d1007634741518c7b1ad2043c03b8d5a801b16cc064802b1792074401d8d1d17fe13246b780d30dba17542b086a3014a03bc00683931ec501a62ee85b30196025426480c9005603640348bc903a200ec68e8bff0f061a8436b85d501b6137403580ef0726037438784e880d701dc03580ab014a0be4006822f0de903761ad839307121d9c27487510ed21f6c2bb87b11285036e0e88d1d17fe1a8436b864d0bba16cc09f84c9019200ac06c8bc900760d6c06581450b4630e4195876708c21c6c2ad855d05f2011c2028071029216dc077892103160e240a0897513ce0c4c3b4409381261554049855711861a843f580ef152e11b408f40d397fe00cc2c489650ab21b72065c4c90f92078204ac0950d56) (ReplayFast.packedGroup 6 0x26b446d87390e7a197c54a845c80530c5400680930a1a015c04f83ef059201ec2fb8637098200cc0148c69006e0d2437486e5030a0714327861b112a0cf4055843d013617bc0bd89d280f70b2418a870f095e187c00f89f513262e445048937017a197c02f85ef040a031c064405f8c3e1ecc1bc88050e0e261201bc2c9062a1c3c0198029006e0d242f7864f0c3622543d9837900f630c405787fb151e065c02f409f80ae016418a800d0126143401581cf013a027c06885ef0bee11741bc84af0c3e0af455680c506910346029899e813300c431b84c10131032e0188eda8163230c05840c98f9629d2062c50d0d3618cc47f8d1d10e622f436b80490d060d6c84840c380162faa05ec61f095e1ce444487af198a1bfc3ff40b1875218e413986071279029e0e782ef074a2fac0058bee814b1304092409f805618dc26084d91a4213f204ec1cf005600de1cd81be805318cc26c80330b12303a006c0930a1a00a402b8315093e0cdc2fb8711095e003416580370c9600c404e8693013e0d243278619035a226c061409f87561cac31c82cb0d8a197c32d87391122266c021809f0879027616584af062a1c4444b861f009201d43198349017a292a024c711016100de2578315003e00dc1a4864f035a226c78f403781761a4c31c801f059612bc388869b006e21cc44888850cbe138c05387bd0fd220741cb8307041a261449b8c79012e10f40e3893e806f007c165871113b2025c21e80c1038e0274183820d06ca09a44c287011385003602b8029012617dc25787f711c60cdc24f831501e214341f7802b0092192c01181fd001a1a4c31c872b075603e411d82d9043603a47468de3006e061443980a50691003638888970c3e3df44c98b5513aa28244f8800c8093024c02b83ef005217dc257849f062a1c4419b82c701761a4c02483490c9e186444d810301871b0405ec9d51326314c27587010f150126049805700b20c5424f8337005217dc05d86930c720b1c10e83ef095e1fdc47387110a1a1a6c47f8d1d03a221cc45a86d70cbe1a0c3268739025a04ac4cd824f009102ee16384af0e22225c30f837f016302c4275899316aa28244f888070dfe1e2a058c7010e0a3faa053c35b06ca09cc3f687e909ad02963278f1e8147193c30c8d948023031c71e400d814e0a8c16082b5014602940fe8031001a0d6c1ba847d047e1b9c05580110ef902ae327900e80230d3c1de80c700210036018880911da201c2e087b30fba00348078095030a066405583f10f2e11142a680e90726030a055cbef00a601443e340a58632118438f802b00a6193c2d7900e814702ac01880a306b60da41ba823d014a07443cd821507e1028e40488ed100e1ebc3d987dd01460e7c1c9847081570c646bb86f0814f3dac3c5851f0e721cf437f87610eca1ffc40388630f5a1ecc1ad80a3014e00c4006900f012a06145f580c70182113a006c77d07621dc4006834c814f1d9c23087690852080c66f40a3814600c405281d103760fc43cb80c7038e04d2052c9b917d6031c23840a386321d9c19088a311fd027e06081c714fd027631c839701d2044a04dc51b0a32370c7b5409783423ad204ac1a51b5d00a6049850d0c6e130426c803318d204944b28c0f0e5a163402b809706920c54349864b093e0cdc3278095013600a424b889b0d5502560c281ad0346065c37680950a2d025e20086a906321b843be86b51136193c04b809ba01e01864ea89d318a62fc40304097830a06940cc84450a9a025606080e7151d024e02c85b281071ed405a89ac80f7146c2e282131ed501c64fb8a0b00db1c3c7b5878b0e6e1bfc67786f480c31c3c163837f0f161bfc53d40598b6a015e001816e80ab016c54a403d9a3a045a01dc2e90a05009601287928007000c2864017805e13042d2400d80f211ca001c491062a000c29d803d00c2000c2ee85b30a7600f40368eef0d2614ec01e806d1086000c2ee85b31dde005c02a82a301921f6c02c84d10c26003401d83ef055e0aec00f840908ba37140318ddb13260d242f78a0906f226ac40387b110e621fc32f809d09c500ee10e81cf1b5a00ec02b8216801b14ec01e800d0006015403687f913d2016430984d10fb6210c2ee85b31dde005c10e835b071e0864183820d00760fbc157801f08123714031898d13260d244708a090ee621fc403403b8bba210c26e85b309920324008803b08ba0a9420440638b1e1a9a02ac0030a7600f402a806180da01f43254055800617742d9853b007a01b477786930a7600f40368843000617742d98eef002e01543ed805909a2184c1f7801f1b8a26345c8893700e20d24030843d00f6018c2f78379035e08ac22e81e90e9a0bac02d8c4a80f70d6c1c78229041a0c1a038cbff0b1e074c3538d450812138c10580d111c1018e20e8a6680c315e40704059908617da02ac0030bba16cc29d803d160e1a4c2ee85b30a7600f40018b0700da36b406781cf10860bd4519802b19e201e42fb807b0ac63b8c43990a700a2344c3ed83490812149c271843d0aea063422c876f16c1000e0018314802300ac06c40038bba16cc264853b007a004402a806300da000c3e18061018a0cac18c82bf08c1000e036806300aa004419b853b007a003400183ef057e0164038807b0d26192c1a4845d006206b470d835b0161))) (q (q (ReplayFast.packedGroup 6 0x221444884e30b9e197a050c185033a064402e407f802217dc38885770c4200841638f7d13262e444878937013208a421e87090e06209c439807e809315dc18a83810176012432582b505821024050845c80d72314391863d00d61b72053c8c10e461f1468085f902d90126257861f112e0122052c7af1c1d028e0c9869116b101361518dad05720ab4051807b10e6221c0268ee2814736b41a787710d621de439189da813f28244878dad001a008c0c288731591027644c807a813701440e58d648133067477d40958d3618f445f89410daa209c341408f911e1eda046c20504fd022e10287c504fd021e0cf8efa80a7014c14f40858eca0ac43c5407b895e15d403d407d805a0b9422f80790bc101ee32781ab1e3d01d640386ff0f11019e34d863d0b22019a035c3d5139a12644a04069805a1cac0fe83a11c12384c07b40679186075436e406588d6203202fc8af0eea294c0b2405785de00b45f7405381d60862027c6231e4d012e0d480aa8083130401a8c5e806f188c114891f126e24e43e989111962182416680d50b9203f2018c511193500ae31784d9113d007e38787611a1623b2008c62f098213642d140078126143402c800301e2001c2b385110a26007c18a85f70aee15e42ba849f07de0d24015803703a223fc067869b0c661a4c36b800d11720044341812d018237fc5f580e906b60ebc186816f0fee0cdc32f861f11fa02e417d402385c2048200fc6370982136402040078126143402c8003000e210c2fb80230d2618e4391801f0c9607f401883ab01f208ec4e682db00a6086c1a48a3b0fda2a6c74688731e6202bc0c287ad02de00ce25780a2803f001c04980230d261c8c31c88430bee0c542868057095e00cc1f7801f00960d2430c864f1e42264c4ea805f066e0ea4722804f19aa1fa4293865f09c6065c10f405f835a3c7c43988871126138c520865e8097024c02c850d000e008c349805700660fbc42185f7062a1c6439186390b1e1a6c4b688bf00f6014c29381850e9227343d0835b0ef2017c20440338e4618e442185f71b5a00ac01b80290136012c019834908ba0cdc27185ef0c32193c08183f30572221c1b88a3e80bf007c1058f4d16d2262a011c093000e210c2fb83150a1a000c0b784af0c3e017c32581fd0e4e01f401883370046019415182bf047e11741ad874d0b0e04dc2c7887306923c5c098406580fa0cdc018872703fa210c2fb861f095e0c5438a8067069204c444c81ad13aa274c78b88f713262fc41ad807506d20dd42758e1b047e08ec2fd85f5060e17bc382845d05b6031c3ff804508121eb43d7808f082a07ec199865f00ca149c182834708563d52033c07d066e00c439381fd108617dc30f83150e2a163c319812f0b0e01d4293845d032a0114034823f04760b6c204821b00ce03a4746808f022a3a040e388f3015e17bc21e8b6507e619740a04069862a0e4c1cf83070bde1f7422187b307e620145cb84808047192c03e83370fee238c30f83150e2a03c41f78023015a13d41ad806b0726264c1a4830714121f7453d405f8fee278c0498007108617dc001816f0c3e12bc18a87150f06143403483ef003e13d44c7899316aa275447a805f05460b1415d82af066e1174204808d040614a41a485270c9e065c042808b14be00fc6cd865e80bf210c2fb83150e2a12bc30f801f09ea2e4449b8b5511ea264c50489d5131e1fdc47e80f100be17bc10280c7010e0cdc04680c90692027c32f4087818e0c54525837f012e0d24114843d0c6608340e38a7d060d01a6001816f000e024c2868dad0056021c19b806905460ab415c840918b21172043cdad108617dc30f84af062a1c5404682f5013a429c04c8a33069217bc028835b09c6193c3d9843d10fe02dc61840698056001c6d688430bee000c0b7861f095e0c54286837f010e0d2432788991e2e1b0404a818500d1021e0158093000e36b43fb88fd108617dc001816f0c3e12bc02c83150e2a03c4286869b0c66074447f85a7025e1b5c43988b909c6149c32686830cbe112c09687af05f61ccc1fb80b8810b021c0428a5f0e86286204fc88b153e090c05c409b875202660e78dad05ea00ac06190a6811b074c472405380a601ee2c788bf106d014e2c7869b038e1a0c223404d8eea048a025c7230fd21dd445388ba806f22fc47f40338c721f1406383a30096207a014c74d05da014c2c94011805607f41798727143602b2006c2e100f22a22003c093093e0c5428680110d2602942fb8711001a000c0b784af00520fbc003818503a607141a4843d0c32010c019864b006203e409d82a304be197a019c01f05922db2003c0070196192a003c3a907ae03a418384af062a1c4400f82c9041a00cc0038005016231d41a485ef0c320d7c05489f4806712bc1d4804f0a4e0c540468beb0692030430c8197087a010c5b64029862a02942fb8711075218e401581cf013a310406f80a701a217bc07480c10c961174183843d0e7a0af40f583ff041a0d7c023804c80230c5400680930a1a1c3c014864b03fa0e940188099014e17dc1f78057095e187c008818503a607141a4843d0c9e2254807804313aa274c4e8899311b62fc454884eb0e7a197c382845d08461ffc54a87ad0f66002c19985ee802300c41d2801117d617bc057800b01821ecc21e865d0086) (ReplayFast.packedGroup 6 0x193c0d4804b156a2aec78f80890d26117443988830cbe080c21187570d321ef442a8d6b0cfa102402d82d11b35002e18a8711095e15e400e8f71172224dc4c98a090c42004434980bd001e197c1ad838306f6192c2f781fd0f96107c0468333087a002c32e819b152a2aec22e4011862a18f44618f8b060e2524325813b0e56197c680865b010617ba007c3150e2212bc2bc801d1ee2264c504890f0c4223b405e84e30cbe003c325801102023bec2e1843d1576015422e40118d36063c0cd8527087a11b441e88d10aa215542ab85f90d9d003e388801d1ee22e4449b82c9001e26f420483070ef6191a002c093000e17c4001816f00121884257800d066e0c5428680110692193c2ba8005093e0bd40398dad01f628cc325852709c61c6401080a2800b0024049850d000e17c4001816f001a0cdc00883490aea193c31084af0fee27ec18a80130d26255432580211ee2263c4c989d5000a0d6c1bb85ef011610f405980e3011e235a002c093000e17c4001816f001212bc02c850d001a0cdc00883490aea0c54009869312aa192c0108f71132627544878621001e021c204843d05ba01e402881c91ad22fbc2aa8553000a00542938bc1032630a433d84e3116e019200ad01508d2014a009c009062a1c44049850d000e17c4001816f001a0cdc00883490aea188425788950026275478b899318a63dc427580f501e61c0455e87890cbe1cf401d845c8027016404980070be2000c0b7850d001a0cdc00480110692193c18a8711095e225461685ef040a15d4310900f0d6e038c0c98685087a149c02880cd083a01dc12981430cf61f2c7e54011895e0c542c881d5007a019c06784090d26127c3b2870f0aee00443258383001d0046016805701a200fc028845d087a1cf4155865d1ec1003e01082b11ee22e4c48d40098126003419b800302de001c2f883150a1a17dc26084d90012127c015801704c2162c3928a4906920fbc349804117ba006432781a90afa192c2fc85f50706017c027887f09c5002604985f70982000c3fc89890a0e1354006833702de001c2f883150a1a003c1f78011069218740d480150d262f140048729003200d432587130592097c32f87bd19aa157c1c884e3060e1d8400940158c3a15fc2608315009622544eb801507060dec32585ef03fa00d43968d93054601c200ac57f0096274c5f889d518a60c5438788950352193c30e8031009e01d4616801900361cf42f7864b08ba0e647b240118afe136426083150d3616244b2862f1f1e010400c86930c960e0c31182c9002206140e6843d0166010c5b540119a8a1b742718873003d003e049850d09b213040068337000605bc00385f1062a00440178d210072009c1a484ff0c961a4c59c861d0c9e15ec37186e50706225400780ab059e00c44e98085185a2fc420485ef00ea0b7413a80be801f06140cf819300b900363fc89cb000605bc04980070be20c542868507001a069c00785f7003a12bc31085791ee2264c5aa890f13aa282447a89f10046127c00a83490c9e027403d89630d2621cc44388930e46138c34c865f0fd21d243de881b12e20d6c15180ff02ce024200ac6210d36163c00a8693117e18f436a86dd004a0d6c1b98c470f8a17ba012c63d117e1c8c07f8099020210f405780b5029a06d42f78527040a1f1406b8331188e206419f8306802b188418a83810e2a029404c81011592197c21e80b510e61d2433880150bdd008e2bc831505961c445b6809703b22704291843d08ba0d243c9889711221a4c32f87bd085a2912007c1a7062a1304007849f0056098452483490d260064327857d07022264027400f8982069c18a82cb0afe003c1a4861d0c9e226c13286c10032006c4ea89d30012192c6298bf10d2607f4396806c801f0b2c26c84c1034e0c5434d858912ca18bc7c7804100321a4c59c864b0702225c3118037120a1c1c804400d800605bc04980070be20c5428683ef001a0d24012849f002e17dc007864b06fa008a007c3150c3a193c2578575001e1a4c6d681ab015a0bcc1d089410bde197c05a88930f6a00ca011c61d0c9e12bc2ba800f1b5a00840268f7100f62e4443989370046246c204400f87022264007401789b2005a012c1ab0c9e18741f787f711c60c542bd889b1afe27544e8899318a62d940128693004e17dc257807b0e22006401084eb0c961c0439581470f121e4422e87370a461ce41518d11168a197c2f783dd085a02d40a0843c804f13040178008804b18742bd864f113635fc0d583810e1e00c478b804f00c2009a006c00302de024c00385f100b20c54286869b002216442fb8621004a127c0068693012a22fc15182f305c2209c3258409087a0df4010891b169e0262006c6210b220c541c08715001a192c393802d05e6026c050802900de10f422e84e30cba02cc02383f90faa22040a08c4f100d003638a83810c42164401080491b8a132c3848705001a01a411482ad08121de404040698042188449b8939122232c408085c9135500361c0818503220034293840900ee0ab42b2813d123d012601087150702264c5c8809f126e1024156891a804b00442fb859100921a4c31e802506fa0dcc32580690bdd00962c880110bee0124349863d062a1c442bb807f0c9607f4016872b00d201f42f7845d0e7a0b041f980a1004a)) (q (ReplayFast.packedGroup 3 0x17c400e84af03523c7c4398f711326275431089630d0a002c24f8b5511ea243c00683370ff2272c286850714be21fc32f84e30d32281c3ba864b07063d3407f840901ae3e84183400f80b2024c005849f000e17c4001816f001212bc00283ef0af20c5400e8f71172224dc4c98a09131e188400683370a1a1a6c2c7806b118a1a4c00783830c96281c7bb865f0e6e1d3432d8a19008a1172007c3150e2a018c204858f001e192c50382f10cbe01bc3d78af909c5003e105898a8017024c00385f1000605bc00484af000a0fbc2bc8059062a00747b88b5511ea264c4ea8621001a0cdc3fc89cb0a1a141c388800b0692) (ReplayFast.packedGroup 2 0x30a160002001c491000e024c2868003062a17c40b7800d066e00242578621000a0fbc00e85791ee2264c487800b093e003c1a4864f03520044349801306b6029c2f783770106192c503865e8027021c080843d016a17bc1ce808a80230024049800507de15e4001816f001e0d243278315000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok49913 : (runProg 6 (evenMask 217) (s49913,get4 s49913 0) p49913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1806 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1834 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z4245 := (m.outerC [2, 7, 42] (by decide))
  have Z4248 := (m.outerC [2, 7, 50] (by decide))
  have Z4265 := (m.outerC [2, 11, 41] (by decide))
  have Z4269 := (m.outerC [2, 11, 50] (by decide))
  have Z4285 := (m.outerC [2, 13, 41] (by decide))
  have Z4289 := (m.outerC [2, 13, 50] (by decide))
  have Z4304 := (m.outerC [2, 14, 41] (by decide))
  have Z4308 := (m.outerC [2, 14, 50] (by decide))
  have Z4323 := (m.outerC [2, 19, 42] (by decide))
  have Z4326 := (m.outerC [2, 19, 50] (by decide))
  have Z4333 := (m.outerC [2, 21, 26] (by decide))
  have Z4340 := (m.outerC [2, 21, 42] (by decide))
  have Z4343 := (m.outerC [2, 21, 50] (by decide))
  have Z4349 := (m.outerC [2, 22, 26] (by decide))
  have Z4359 := (m.outerC [2, 22, 50] (by decide))
  have Z4360 := (m.outerC [2, 22, 55] (by decide))
  have Z4374 := (m.outerC [2, 25, 50] (by decide))
  have Z4375 := (m.outerC [2, 25, 55] (by decide))
  have Z4377 := (m.outerC [2, 25, 61] (by decide))
  have Z4384 := (m.outerC [2, 26, 41] (by decide))
  have Z4385 := (m.outerC [2, 26, 42] (by decide))
  have Z4388 := (m.outerC [2, 26, 50] (by decide))
  have Z4401 := (m.outerC [2, 28, 50] (by decide))
  have Z4404 := (m.outerC [2, 28, 61] (by decide))
  have Z4413 := (m.outerC [2, 31, 50] (by decide))
  have Z4420 := (m.outerC [2, 35, 41] (by decide))
  have Z4421 := (m.outerC [2, 35, 42] (by decide))
  have Z4424 := (m.outerC [2, 35, 50] (by decide))
  have Z4434 := (m.outerC [2, 37, 50] (by decide))
  have Z4443 := (m.outerC [2, 38, 50] (by decide))
  have Z4449 := (m.outerC [2, 41, 47] (by decide))
  have Z4451 := (m.outerC [2, 41, 50] (by decide))
  have Z4454 := (m.outerC [2, 41, 61] (by decide))
  have Z4455 := (m.outerC [2, 41, 62] (by decide))
  have Z4456 := (m.outerC [2, 42, 47] (by decide))
  have Z4458 := (m.outerC [2, 42, 50] (by decide))
  have Z4459 := (m.outerC [2, 42, 55] (by decide))
  have Z4462 := (m.outerC [2, 42, 62] (by decide))
  have Z4464 := (m.outerC [2, 47, 50] (by decide))
  have Z4468 := (m.outerC [2, 47, 62] (by decide))
  have Z4474 := (m.outerC [2, 50, 55] (by decide))
  have Z4475 := (m.outerC [2, 50, 59] (by decide))
  have Z4476 := (m.outerC [2, 50, 61] (by decide))
  have Z4477 := (m.outerC [2, 50, 62] (by decide))
  have Z4784 := (m.outerC [11, 21, 50] (by decide))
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
  have Z6297 := (m.outerC [2, 50] (by decide))
  have Z6298 := (m.outerC [2, 55] (by decide))
  have Z6299 := (m.outerC [2, 59] (by decide))
  have Z6300 := (m.outerC [2, 61] (by decide))
  have Z6301 := (m.outerC [2, 62] (by decide))
  have Z6303 := (m.outerC [7, 13] (by decide))
  have Z6304 := (m.outerC [7, 14] (by decide))
  have Z6305 := (m.outerC [7, 19] (by decide))
  have Z6307 := (m.outerC [7, 22] (by decide))
  have Z6308 := (m.outerC [7, 25] (by decide))
  have Z6309 := (m.outerC [7, 26] (by decide))
  have Z6311 := (m.outerC [7, 31] (by decide))
  have Z6312 := (m.outerC [7, 35] (by decide))
  have Z6317 := (m.outerC [7, 47] (by decide))
  have Z6319 := (m.outerC [7, 50] (by decide))
  have Z6320 := (m.outerC [7, 55] (by decide))
  have Z6321 := (m.outerC [7, 59] (by decide))
  have Z6322 := (m.outerC [7, 61] (by decide))
  have Z6326 := (m.outerC [11, 19] (by decide))
  have Z6332 := (m.outerC [11, 31] (by decide))
  have Z6345 := (m.outerC [13, 14] (by decide))
  have Z6346 := (m.outerC [13, 19] (by decide))
  have Z6347 := (m.outerC [13, 21] (by decide))
  have Z6348 := (m.outerC [13, 22] (by decide))
  have Z6349 := (m.outerC [13, 25] (by decide))
  have Z6352 := (m.outerC [13, 31] (by decide))
  have Z6353 := (m.outerC [13, 35] (by decide))
  have Z6361 := (m.outerC [13, 55] (by decide))
  have Z6362 := (m.outerC [13, 59] (by decide))
  have Z6363 := (m.outerC [13, 61] (by decide))
  have Z6365 := (m.outerC [14, 19] (by decide))
  have Z6366 := (m.outerC [14, 21] (by decide))
  have Z6367 := (m.outerC [14, 22] (by decide))
  have Z6371 := (m.outerC [14, 31] (by decide))
  have Z6381 := (m.outerC [14, 59] (by decide))
  have Z6384 := (m.outerC [19, 21] (by decide))
  have Z6385 := (m.outerC [19, 22] (by decide))
  have Z6386 := (m.outerC [19, 25] (by decide))
  have Z6389 := (m.outerC [19, 31] (by decide))
  have Z6390 := (m.outerC [19, 35] (by decide))
  have Z6395 := (m.outerC [19, 47] (by decide))
  have Z6398 := (m.outerC [19, 55] (by decide))
  have Z6399 := (m.outerC [19, 59] (by decide))
  have Z6400 := (m.outerC [19, 61] (by decide))
  have Z6401 := (m.outerC [19, 62] (by decide))
  have Z6402 := (m.outerC [21, 22] (by decide))
  have Z6404 := (m.outerC [21, 26] (by decide))
  have Z6406 := (m.outerC [21, 31] (by decide))
  have Z6407 := (m.outerC [21, 35] (by decide))
  have Z6412 := (m.outerC [21, 47] (by decide))
  have Z6415 := (m.outerC [21, 55] (by decide))
  have Z6416 := (m.outerC [21, 59] (by decide))
  have Z6417 := (m.outerC [21, 61] (by decide))
  have Z6422 := (m.outerC [22, 31] (by decide))
  have Z6428 := (m.outerC [22, 47] (by decide))
  have Z6431 := (m.outerC [22, 55] (by decide))
  have Z6432 := (m.outerC [22, 59] (by decide))
  have Z6434 := (m.outerC [22, 62] (by decide))
  have Z6435 := (m.outerC [25, 26] (by decide))
  have Z6438 := (m.outerC [25, 35] (by decide))
  have Z6443 := (m.outerC [25, 47] (by decide))
  have Z6449 := (m.outerC [25, 62] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6536 := (m.outerC [47, 55] (by decide))
  have Z6537 := (m.outerC [47, 59] (by decide))
  have Z6539 := (m.outerC [47, 62] (by decide))
  have Z6549 := (m.outerC [55, 59] (by decide))
  have Z6552 := (m.outerC [59, 61] (by decide))
  have Z6553 := (m.outerC [59, 62] (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u50 := (R u114 Z2522 114)
  have u33 := Z3893
  have u97 := Z3894
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u2 := (R u66 Z35 66)
  have good : Claims4 f s49913 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z3074,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R u114 Z927 114),Z3858,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1537,(R u105 Z2209 105)⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3271,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1168,(R Z4784 u115 115),Z1168,Z1168⟩,Z1646,(R Z2379 u109 109)⟩,⟨⟨Z591,Z3417,Z591,Z591⟩,⟨Z1255,(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1255,Z1255⟩,Z1887,(R u49 Z2587 49)⟩,⟨⟨Z775,Z3632,Z775,Z775⟩,Z1432,Z2047,(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨⟨Z161,Z3103,Z161,Z161⟩,⟨Z1010,Z3880,Z1010,Z1010⟩,Z1559,Z2238⟩,⟨⟨Z397,Z3292,Z397,Z397⟩,⟨Z1200,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6294 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1200,Z1200⟩,Z1672,Z2416⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),Z3456,(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,⟨Z1339,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1339,Z1339⟩,(R u37 Z1933 37),Z2648⟩,⟨⟨Z791,Z3677,Z791,Z791⟩,Z1454,Z2073,Z2887⟩⟩,⟨⟨⟨Z261,Z3193,Z261,Z261⟩,⟨Z1042,(R (R (R Z4343 u3 3) u67 67) u115 115),Z1042,Z1042⟩,Z1577,Z2263⟩,⟨⟨(R u66 Z496 66),Z3308,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1216,(R (R (R (R (R (R (R (R (R (R (R (R Z6319 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1216,Z1216⟩,(R u114 (R u66 Z1773 66) 114),Z2461⟩,⟨⟨Z697,Z3530,Z697,Z697⟩,⟨Z1391,(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1391,Z1391⟩,(R u37 Z1981 37),(R (R Z2755 u50 50) u53 53)⟩,⟨⟨Z813,Z3721,Z813,Z813⟩,Z1491,(R u41 Z2123 41),Z2985⟩⟩,⟨⟨⟨Z293,Z3247,Z293,Z293⟩,⟨Z1118,(R (R (R Z4434 u3 3) u67 67) u115 115),Z1118,Z1118⟩,Z1602,Z2349⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3341,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1237,(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1237,Z1237⟩,Z1837,(R u49 Z2498 49)⟩,⟨⟨Z734,Z3569,Z734,Z734⟩,Z1416,(R u101 Z2018 101),Z2792⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3791,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1521,(R u41 Z2172 41),Z3016⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3078,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z941,Z3862,Z941,Z941⟩,Z1546,Z2221⟩,⟨⟨Z374,Z3275,Z374,Z374⟩,⟨Z1172,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6282 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1172,Z1172⟩,Z1650,Z2388⟩,⟨⟨Z608,Z3432,Z608,Z608⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),(R u49 Z2591 49)⟩,⟨⟨Z779,Z3644,Z779,Z779⟩,Z1442,Z2061,Z2861⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R (R Z3130 u45 45) u53 53) u57 57),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1014,(R (R Z4245 u3 3) u67 67),Z1014,Z1014⟩,Z1563,Z2242⟩,⟨⟨Z403,Z3296,Z403,Z403⟩,⟨Z1204,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6299 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1204,Z1204⟩,Z1676,Z2427⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z3467,(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,⟨Z1352,(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1352,Z1352⟩,(R u101 Z1952 101),(R u114 Z2668 114)⟩,⟨⟨Z795,Z3686,Z795,Z795⟩,Z1458,Z2081,Z2891⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3199,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z4374 u3 3) u67 67) u115 115),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,Z1581,Z2274⟩,⟨⟨(R u66 Z500 66),Z3313,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨Z1220,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1220,Z1220⟩,(R u114 (R u66 Z1777 66) 114),Z2473⟩,⟨⟨Z710,Z3536,Z710,Z710⟩,Z1400,(R u37 Z1991 37),(R u114 Z2771 114)⟩,⟨⟨Z817,Z3746,Z817,Z817⟩,Z1501,(R u41 Z2127 41),(R u114 Z2989 114)⟩⟩,⟨⟨⟨Z309,Z3258,Z309,Z309⟩,⟨Z1132,(R (R Z4454 u3 3) u67 67),Z1132,Z1132⟩,Z1606,Z2367⟩,⟨⟨Z548,Z3373,Z548,Z548⟩,⟨Z1241,(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1241,Z1241⟩,Z1857,(R u114 (R u113 Z2552 113) 114)⟩,⟨⟨Z744,Z3577,Z744,Z744⟩,Z1420,Z2035,Z2796⟩,⟨⟨Z883,Z3820,Z883,Z883⟩,Z1525,(R u41 Z2182 41),Z3031⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3094,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R Z957 u3 3),Z3868,(R Z957 u3 3),(R Z957 u3 3)⟩,Z1550,Z2230⟩,⟨⟨Z378,Z3279,Z378,Z378⟩,⟨Z1187,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6286 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1187,Z1187⟩,Z1662,Z2392⟩,⟨⟨Z613,Z3437,Z613,Z613⟩,⟨Z1322,(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1322,Z1322⟩,(R u37 Z1925 37),Z2634⟩,⟨⟨Z783,Z3654,Z783,Z783⟩,Z1446,Z2065,Z2865⟩⟩,⟨⟨⟨(R u66 Z181 66),(R (R (R Z3156 u109 109) u117 117) u121 121),(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1034,(R (R Z4285 u3 3) u67 67),Z1034,Z1034⟩,Z1568,Z2255⟩,⟨⟨Z471,Z3300,Z471,Z471⟩,⟨Z1208,(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1208,Z1208⟩,(R (R (R Z1754 u2 2) u33 33) u50 50),(R Z2432 u109 109)⟩,⟨⟨Z682,Z3509,Z682,Z682⟩,⟨Z1358,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1358,Z1358⟩,(R u101 Z1956 101),Z2672⟩,⟨⟨Z805,Z3703,Z805,Z805⟩,Z1462,(R u105 Z2101 105),Z2959⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3208,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1108,(R (R Z4385 u3 3) u67 67),Z1108,Z1108⟩,Z1585,Z2341⟩,⟨⟨(R u66 Z505 66),Z3319,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨Z1229,(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1229,Z1229⟩,Z1792,Z2480⟩,⟨⟨Z718,Z3542,Z718,Z718⟩,Z1406,(R u101 Z2004 101),Z2775⟩,⟨⟨Z821,Z3759,Z821,Z821⟩,Z1511,(R u105 Z2146 105),(R Z2995 u121 121)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3263,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1141,(R (R Z4459 u3 3) u67 67),Z1141,Z1141⟩,Z1615,Z2371⟩,⟨⟨Z565,Z3392,Z565,Z565⟩,⟨Z1245,(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1245,Z1245⟩,Z1861,(R u114 (R u113 Z2556 113) 114)⟩,⟨⟨Z749,Z3613,Z749,Z749⟩,Z1424,Z2039,Z2807⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z3828,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,Z1529,(R u41 Z2186 41),(R (R Z3049 u115 115) u121 121)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3099,Z141,Z141⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z3875,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z1555,Z2234⟩,⟨⟨Z393,Z3283,Z393,Z393⟩,⟨Z1195,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6290 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1195,Z1195⟩,Z1668,(R Z2408 u45 45)⟩,⟨⟨Z617,Z3447,Z617,Z617⟩,⟨Z1331,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1331,Z1331⟩,(R u37 Z1929 37),Z2638⟩,⟨⟨Z787,Z3665,Z787,Z787⟩,Z1450,Z2069,Z2881⟩⟩,⟨⟨⟨Z186,Z3181,Z186,Z186⟩,⟨Z1038,(R (R Z4323 u3 3) u67 67),Z1038,Z1038⟩,Z1573,Z2259⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3304,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1212,(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1212,Z1212⟩,(R u114 Z1769 114),Z2457⟩,⟨⟨Z691,Z3515,Z691,Z691⟩,⟨Z1381,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1381,Z1381⟩,Z1976,Z2748⟩,⟨⟨Z809,Z3712,Z809,Z809⟩,Z1466,(R u41 Z2119 41),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨⟨Z289,Z3226,Z289,Z289⟩,⟨Z1114,(R (R (R Z4413 u3 3) u67 67) u115 115),Z1114,Z1114⟩,Z1592,Z2345⟩,⟨⟨Z519,Z3333,Z519,Z519⟩,⟨Z1233,(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1233,Z1233⟩,Z1815,Z2484⟩,⟨⟨Z723,Z3563,Z723,Z723⟩,Z1412,(R u101 Z2014 101),(R u114 Z2779 114)⟩,⟨⟨Z826,Z3763,Z826,Z826⟩,Z1516,(R u105 Z2153 105),Z3006⟩⟩,⟨⟨⟨Z336,Z3267,Z336,Z336⟩,⟨Z1146,(R (R (R Z4474 u3 3) u67 67) u115 115),Z1146,Z1146⟩,Z1625,Z2375⟩,⟨⟨Z587,Z3397,Z587,Z587⟩,⟨Z1249,(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1249,Z1249⟩,Z1883,(R u49 Z2577 49)⟩,⟨⟨Z771,Z3617,Z771,Z771⟩,Z1428,Z2043,Z2823⟩,⟨⟨(R u66 Z923 66),Z3832,(R u66 Z923 66),(R u66 Z923 66)⟩,Z1533,(R u105 Z2199 105),Z3055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3075,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u114 (R u66 Z928 66) 114),Z3859,(R u114 (R u66 Z928 66) 114),(R u114 (R u66 Z928 66) 114)⟩,Z1538,(R u105 Z2210 105)⟩,⟨⟨Z353,Z3272,Z353,Z353⟩,⟨Z1169,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6279 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1169,Z1169⟩,Z1647,(R Z2380 u109 109)⟩,⟨⟨Z594,Z3418,Z594,Z594⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,Z1888,(R u49 Z2588 49)⟩,⟨⟨Z776,Z3633,Z776,Z776⟩,Z1433,Z2048,Z2840⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3104,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1011,Z3881,Z1011,Z1011⟩,Z1560,Z2239⟩,⟨⟨Z400,Z3293,Z400,Z400⟩,⟨Z1201,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6295 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1201,Z1201⟩,Z1673,Z2417⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),Z3458,(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,⟨Z1345,(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1345,Z1345⟩,(R u37 Z1934 37),(R u114 Z2665 114)⟩,⟨⟨Z792,Z3679,Z792,Z792⟩,Z1455,Z2074,Z2888⟩⟩,⟨⟨⟨Z262,Z3196,Z262,Z262⟩,⟨Z1044,(R (R Z4349 u3 3) u67 67),Z1044,Z1044⟩,Z1578,Z2264⟩,⟨⟨Z497,Z3309,Z497,Z497⟩,⟨Z1217,(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1217,Z1217⟩,(R u114 Z1774 114),Z2462⟩,⟨⟨Z698,Z3531,Z698,Z698⟩,⟨Z1394,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1394,Z1394⟩,(R u37 Z1988 37),(R (R Z2756 u50 50) u53 53)⟩,⟨⟨Z814,Z3722,Z814,Z814⟩,Z1498,(R u41 Z2124 41),(R u114 Z2986 114)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3249,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1119,(R (R (R Z4443 u3 3) u67 67) u115 115),Z1119,Z1119⟩,Z1603,(R Z2350 u45 45)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3351,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1238,(R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1238,Z1238⟩,Z1847,(R u114 (R u113 Z2549 113) 114)⟩,⟨⟨Z740,Z3570,Z740,Z740⟩,Z1417,(R u101 Z2019 101),Z2793⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3810,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1522,(R u41 Z2173 41),Z3017⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3085,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z943,Z3863,Z943,Z943⟩,Z1547,Z2223⟩,⟨⟨Z375,Z3276,Z375,Z375⟩,⟨Z1184,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6283 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1184,Z1184⟩,Z1651,Z2389⟩,⟨⟨Z610,Z3433,Z610,Z610⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,(R u101 Z1908 101),Z2600⟩,⟨⟨Z780,Z3647,Z780,Z780⟩,Z1443,Z2062,Z2862⟩⟩,⟨⟨⟨(R u66 Z178 66),(R (R (R Z3131 u45 45) u53 53) u57 57),(R u66 Z178 66),(R u66 Z178 66)⟩,⟨Z1015,(R (R (R Z4248 u3 3) u67 67) u115 115),Z1015,Z1015⟩,Z1564,Z2243⟩,⟨⟨Z404,Z3297,Z404,Z404⟩,⟨Z1205,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6300 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1205,Z1205⟩,Z1677,Z2428⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z3488,(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,⟨Z1354,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1354,Z1354⟩,(R u101 Z1953 101),(R u114 Z2669 114)⟩,⟨⟨Z796,Z3688,Z796,Z796⟩,Z1459,Z2082,Z2892⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3204,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R Z4375 u3 3) u67 67),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1582,Z2275⟩,⟨⟨Z501,Z3314,Z501,Z501⟩,⟨Z1221,(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1221,Z1221⟩,Z1784,Z2474⟩,⟨⟨Z712,Z3538,Z712,Z712⟩,Z1401,(R u37 Z1992 37),(R u114 Z2772 114)⟩,⟨⟨Z818,Z3752,Z818,Z818⟩,Z1502,Z2143,(R u114 Z2990 114)⟩⟩,⟨⟨⟨Z310,Z3260,Z310,Z310⟩,⟨Z1135,(R (R Z4455 u3 3) u67 67),Z1135,Z1135⟩,Z1607,Z2368⟩,⟨⟨Z557,Z3375,Z557,Z557⟩,⟨Z1242,(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1242,Z1242⟩,Z1858,(R u114 (R u113 Z2553 113) 114)⟩,⟨⟨Z745,Z3578,Z745,Z745⟩,Z1421,Z2036,Z2797⟩,⟨⟨Z894,Z3823,Z894,Z894⟩,Z1526,(R u41 Z2183 41),Z3032⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3095,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R Z960 u3 3),Z3869,(R Z960 u3 3),(R Z960 u3 3)⟩,Z1551,Z2231⟩,⟨⟨Z379,Z3280,Z379,Z379⟩,⟨Z1188,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6287 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1188,Z1188⟩,Z1664,Z2400⟩,⟨⟨Z614,Z3439,Z614,Z614⟩,⟨Z1327,(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1327,Z1327⟩,(R u37 Z1926 37),Z2635⟩,⟨⟨Z784,Z3656,Z784,Z784⟩,Z1447,Z2066,Z2866⟩⟩,⟨⟨⟨(R u66 Z182 66),(R (R (R Z3157 u109 109) u117 117) u121 121),(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1035,(R (R (R Z4289 u3 3) u67 67) u115 115),Z1035,Z1035⟩,Z1569,Z2256⟩,⟨⟨Z472,Z3301,Z472,Z472⟩,⟨Z1209,(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1209,Z1209⟩,(R (R (R Z1755 u2 2) u33 33) u50 50),Z2435⟩,⟨⟨Z683,Z3510,Z683,Z683⟩,⟨Z1359,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1359,Z1359⟩,(R u101 Z1958 101),Z2673⟩,⟨⟨Z806,Z3704,Z806,Z806⟩,Z1463,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z2962⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3209,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1109,(R (R (R Z4388 u3 3) u67 67) u115 115),Z1109,Z1109⟩,Z1587,Z2342⟩,⟨⟨(R Z508 u73 73),Z3321,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1230,(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1230,Z1230⟩,Z1801,Z2481⟩,⟨⟨Z719,Z3543,Z719,Z719⟩,Z1407,(R u101 Z2005 101),Z2776⟩,⟨⟨Z822,Z3760,Z822,Z822⟩,Z1512,(R u105 Z2147 105),Z2999⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3264,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1142,(R (R Z4462 u3 3) u67 67),Z1142,Z1142⟩,Z1616,Z2372⟩,⟨⟨Z579,Z3393,Z579,Z579⟩,⟨Z1246,(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1246,Z1246⟩,Z1862,(R u114 (R u113 Z2557 113) 114)⟩,⟨⟨Z760,Z3614,Z760,Z760⟩,Z1425,Z2040,(R Z2811 u53 53)⟩,⟨⟨Z920,Z3829,Z920,Z920⟩,Z1530,Z2195,(R (R Z3051 u115 115) u121 121)⟩⟩⟩,⟨⟨⟨⟨Z158,Z3100,Z158,Z158⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z3876,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z1556,Z2235⟩,⟨⟨Z394,Z3284,Z394,Z394⟩,⟨Z1197,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6291 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1197,Z1197⟩,Z1669,Z2413⟩,⟨⟨Z618,Z3452,Z618,Z618⟩,⟨Z1332,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1332,Z1332⟩,(R u37 Z1930 37),Z2645⟩,⟨⟨Z788,Z3672,Z788,Z788⟩,Z1451,Z2070,Z2884⟩⟩,⟨⟨⟨Z187,Z3182,Z187,Z187⟩,⟨Z1039,(R (R (R Z4326 u3 3) u67 67) u115 115),Z1039,Z1039⟩,Z1574,Z2260⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3305,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1213,(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1213,Z1213⟩,(R u66 Z1770 66),Z2458⟩,⟨⟨Z693,Z3521,Z693,Z693⟩,⟨Z1382,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1382,Z1382⟩,Z1977,Z2749⟩,⟨⟨Z810,Z3713,Z810,Z810⟩,Z1479,(R u41 Z2120 41),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3227,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1115,(R (R Z4420 u3 3) u67 67),Z1115,Z1115⟩,Z1599,Z2346⟩,⟨⟨Z522,Z3335,Z522,Z522⟩,⟨Z1234,(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1234,Z1234⟩,(R (R (R Z1833 u67 67) u97 97) u115 115),Z2485⟩,⟨⟨Z724,Z3564,Z724,Z724⟩,Z1413,(R u101 Z2015 101),Z2780⟩,⟨⟨Z827,Z3764,Z827,Z827⟩,Z1518,Z2169,Z3007⟩⟩,⟨⟨⟨Z346,Z3268,Z346,Z346⟩,⟨Z1147,(R (R (R Z4475 u3 3) u67 67) u115 115),Z1147,Z1147⟩,Z1629,(R Z2376 u109 109)⟩,⟨⟨Z588,Z3399,Z588,Z588⟩,⟨Z1251,(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1251,Z1251⟩,Z1884,(R u49 Z2578 49)⟩,⟨⟨Z772,Z3618,Z772,Z772⟩,Z1429,Z2044,Z2833⟩,⟨⟨(R u114 Z924 114),Z3842,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1534,(R u105 Z2200 105),Z3065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3076,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u114 (R u66 Z929 66) 114),Z3860,(R u114 (R u66 Z929 66) 114),(R u114 (R u66 Z929 66) 114)⟩,Z1539,(R u105 Z2211 105)⟩,⟨⟨Z356,Z3273,Z356,Z356⟩,⟨Z1170,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6280 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1170,Z1170⟩,Z1648,Z2382⟩,⟨⟨Z597,Z3420,Z597,Z597⟩,⟨Z1281,(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1281,Z1281⟩,Z1889,(R u49 Z2589 49)⟩,⟨⟨Z777,Z3635,Z777,Z777⟩,Z1440,Z2049,Z2853⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3105,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1012,Z3886,Z1012,Z1012⟩,Z1561,Z2240⟩,⟨⟨Z401,Z3294,Z401,Z401⟩,⟨Z1202,(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6297 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1202,Z1202⟩,Z1674,Z2418⟩,⟨⟨Z647,Z3463,Z647,Z647⟩,⟨Z1346,(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1346,Z1346⟩,Z1950,(R u114 Z2666 114)⟩,⟨⟨Z793,Z3680,Z793,Z793⟩,Z1456,Z2075,Z2889⟩⟩,⟨⟨⟨Z263,Z3197,Z263,Z263⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R (R Z4359 u3 3) u67 67) u115 115),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,Z1579,Z2265⟩,⟨⟨Z498,Z3310,Z498,Z498⟩,⟨Z1218,(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1218,Z1218⟩,(R u66 Z1775 66),Z2465⟩,⟨⟨Z701,Z3533,Z701,Z701⟩,Z1395,(R u37 Z1989 37),(R (R Z2757 u50 50) u53 53)⟩,⟨⟨Z815,Z3726,Z815,Z815⟩,Z1499,(R u41 Z2125 41),(R u114 Z2987 114)⟩⟩,⟨⟨⟨Z300,Z3251,Z300,Z300⟩,⟨Z1120,(R (R Z4449 u3 3) u67 67),Z1120,Z1120⟩,Z1604,(R Z2354 u45 45)⟩,⟨⟨Z544,Z3353,Z544,Z544⟩,⟨Z1239,(R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1239,Z1239⟩,Z1853,(R u114 (R u113 Z2550 113) 114)⟩,⟨⟨Z741,Z3572,Z741,Z741⟩,Z1418,Z2028,Z2794⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3816,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1523,(R u41 Z2174 41),Z3018⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3087,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z945,Z3864,Z945,Z945⟩,Z1548,Z2228⟩,⟨⟨Z376,Z3277,Z376,Z376⟩,⟨Z1185,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6284 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1185,Z1185⟩,Z1656,Z2390⟩,⟨⟨Z611,Z3434,Z611,Z611⟩,⟨Z1307,(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1307,Z1307⟩,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2628⟩,⟨⟨Z781,Z3652,Z781,Z781⟩,Z1444,Z2063,Z2863⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3135,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1032,(R (R Z4265 u3 3) u67 67),Z1032,Z1032⟩,Z1565,Z2246⟩,⟨⟨Z405,Z3298,Z405,Z405⟩,⟨Z1206,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6301 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1206,Z1206⟩,Z1731,(R Z2430 u109 109)⟩,⟨⟨Z671,Z3500,Z671,Z671⟩,⟨Z1355,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1355,Z1355⟩,(R u101 Z1954 101),(R u114 Z2670 114)⟩,⟨⟨Z797,Z3697,Z797,Z797⟩,Z1460,(R u41 Z2085 41),Z2946⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3205,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R Z4377 u3 3) u67 67),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1583,Z2329⟩,⟨⟨(R u66 Z502 66),Z3316,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1222,(R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1222,Z1222⟩,Z1789,Z2477⟩,⟨⟨Z713,Z3539,Z713,Z713⟩,Z1402,(R u37 Z1993 37),(R u114 Z2773 114)⟩,⟨⟨Z819,Z3756,Z819,Z819⟩,Z1508,(R u105 Z2144 105),Z2991⟩⟩,⟨⟨⟨Z320,Z3261,Z320,Z320⟩,⟨Z1136,(R (R Z4456 u3 3) u67 67),Z1136,Z1136⟩,Z1608,Z2369⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3380,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1243,(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1243,Z1243⟩,Z1859,(R u114 (R u113 Z2554 113) 114)⟩,⟨⟨Z746,Z3593,Z746,Z746⟩,Z1422,Z2037,Z2804⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z3826,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,Z1527,(R u41 Z2184 41),Z3035⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3096,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z967,Z3871,Z967,Z967⟩,Z1553,Z2232⟩,⟨⟨Z385,Z3281,Z385,Z385⟩,⟨Z1190,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6288 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1190,Z1190⟩,Z1665,Z2402⟩,⟨⟨Z615,Z3441,Z615,Z615⟩,⟨Z1328,(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1328,Z1328⟩,(R u37 Z1927 37),Z2636⟩,⟨⟨Z785,Z3658,Z785,Z785⟩,Z1448,Z2067,Z2873⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3158,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨Z1036,(R (R Z4304 u3 3) u67 67),Z1036,Z1036⟩,Z1571,Z2257⟩,⟨⟨Z475,Z3302,Z475,Z475⟩,⟨Z1210,(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1210,Z1210⟩,(R (R (R Z1756 u2 2) u33 33) u50 50),Z2454⟩,⟨⟨Z685,Z3512,Z685,Z685⟩,⟨Z1360,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1360,Z1360⟩,(R u101 Z1959 101),(R Z2679 u115 115)⟩,⟨⟨Z807,Z3708,Z807,Z807⟩,Z1464,Z2117,Z2965⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3210,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1110,(R (R (R Z4401 u3 3) u67 67) u115 115),Z1110,Z1110⟩,Z1590,Z2343⟩,⟨⟨Z512,Z3323,Z512,Z512⟩,⟨Z1231,(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1231,Z1231⟩,(R (R Z1806 u3 3) u33 33),Z2482⟩,⟨⟨Z721,Z3550,Z721,Z721⟩,Z1409,(R u101 Z2006 101),(R u114 Z2777 114)⟩,⟨⟨Z823,Z3761,Z823,Z823⟩,Z1513,(R u105 Z2149 105),Z3004⟩⟩,⟨⟨⟨Z334,Z3265,Z334,Z334⟩,⟨Z1143,(R (R (R Z4464 u3 3) u67 67) u115 115),Z1143,Z1143⟩,Z1617,Z2373⟩,⟨⟨Z582,Z3394,Z582,Z582⟩,⟨Z1247,(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1247,Z1247⟩,Z1863,(R u114 Z2574 114)⟩,⟨⟨Z761,Z3615,Z761,Z761⟩,Z1426,Z2041,Z2821⟩,⟨⟨(R u66 Z921 66),Z3830,(R u66 Z921 66),(R u66 Z921 66)⟩,Z1531,(R u105 Z2197 105),Z3052⟩⟩⟩,⟨⟨⟨⟨Z159,Z3101,Z159,Z159⟩,⟨Z989,Z3878,Z989,Z989⟩,Z1557,Z2236⟩,⟨⟨Z395,Z3288,Z395,Z395⟩,⟨Z1198,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6292 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1198,Z1198⟩,Z1670,Z2414⟩,⟨⟨Z621,Z3454,Z621,Z621⟩,⟨Z1333,(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1333,Z1333⟩,(R u37 Z1931 37),Z2646⟩,⟨⟨Z789,Z3674,Z789,Z789⟩,Z1452,Z2071,Z2885⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3183,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1040,(R (R Z4333 u3 3) u67 67),Z1040,Z1040⟩,Z1575,Z2261⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3306,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1214,(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1214,Z1214⟩,(R u114 Z1771 114),Z2459⟩,⟨⟨Z694,Z3527,Z694,Z694⟩,⟨Z1384,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1384,Z1384⟩,(R u37 Z1979 37),Z2750⟩,⟨⟨Z811,Z3715,Z811,Z811⟩,Z1482,(R u41 Z2121 41),(R u114 Z2983 114)⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3232,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1116,(R (R Z4421 u3 3) u67 67),Z1116,Z1116⟩,Z1600,Z2347⟩,⟨⟨Z531,Z3337,Z531,Z531⟩,⟨Z1235,(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1235,Z1235⟩,(R (R (R Z1834 u67 67) u97 97) u115 115),Z2486⟩,⟨⟨Z729,Z3566,Z729,Z729⟩,Z1414,(R u101 Z2016 101),(R Z2784 u117 117)⟩,⟨⟨Z828,Z3784,Z828,Z828⟩,Z1519,Z2170,Z3008⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3269,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1148,(R (R (R Z4476 u3 3) u67 67) u115 115),Z1148,Z1148⟩,Z1642,(R Z2377 u109 109)⟩,⟨⟨Z589,Z3412,Z589,Z589⟩,⟨Z1252,(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1252,Z1252⟩,Z1885,(R u49 Z2579 49)⟩,⟨⟨Z773,Z3619,Z773,Z773⟩,Z1430,Z2045,(R (R Z2834 u115 115) u117 117)⟩,⟨⟨(R u114 (R u66 Z925 66) 114),Z3849,(R u114 (R u66 Z925 66) 114),(R u114 (R u66 Z925 66) 114)⟩,Z1535,(R u105 Z2207 105),Z3067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3077,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z936,Z3861,Z936,Z936⟩,Z1544,(R u105 Z2212 105)⟩,⟨⟨Z361,Z3274,Z361,Z361⟩,⟨Z1171,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6281 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1171,Z1171⟩,Z1649,Z2387⟩,⟨⟨Z603,Z3424,Z603,Z603⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,(R u37 Z1892 37),(R u49 Z2590 49)⟩,⟨⟨Z778,Z3637,Z778,Z778⟩,Z1441,Z2050,Z2855⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3109,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1013,Z3887,Z1013,Z1013⟩,Z1562,Z2241⟩,⟨⟨Z402,Z3295,Z402,Z402⟩,⟨Z1203,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6298 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1203,Z1203⟩,Z1675,Z2426⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z3465,(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,⟨Z1349,(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1349,Z1349⟩,(R u101 Z1951 101),(R u114 Z2667 114)⟩,⟨⟨Z794,Z3684,Z794,Z794⟩,Z1457,Z2076,Z2890⟩⟩,⟨⟨⟨Z267,Z3198,Z267,Z267⟩,⟨Z1070,(R (R Z4360 u3 3) u67 67),Z1070,Z1070⟩,Z1580,Z2268⟩,⟨⟨(R u66 Z499 66),Z3312,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨Z1219,(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1219,Z1219⟩,(R u114 (R u66 Z1776 66) 114),Z2471⟩,⟨⟨Z709,Z3534,Z709,Z709⟩,Z1397,(R u37 Z1990 37),(R (R Z2759 u50 50) u53 53)⟩,⟨⟨Z816,Z3742,Z816,Z816⟩,Z1500,(R u41 Z2126 41),Z2988⟩⟩,⟨⟨⟨Z308,Z3257,Z308,Z308⟩,⟨Z1121,(R (R (R Z4451 u3 3) u67 67) u115 115),Z1121,Z1121⟩,Z1605,Z2366⟩,⟨⟨Z545,Z3372,Z545,Z545⟩,⟨Z1240,(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1240,Z1240⟩,Z1856,(R u114 (R u113 Z2551 113) 114)⟩,⟨⟨Z742,Z3575,Z742,Z742⟩,Z1419,Z2030,Z2795⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3817,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1524,(R u41 Z2181 41),Z3019⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3091,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z954,Z3866,Z954,Z954⟩,Z1549,Z2229⟩,⟨⟨Z377,Z3278,Z377,Z377⟩,⟨Z1186,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6285 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1186,Z1186⟩,Z1657,Z2391⟩,⟨⟨Z612,Z3436,Z612,Z612⟩,⟨Z1320,(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1320,Z1320⟩,Z1924,Z2633⟩,⟨⟨Z782,Z3653,Z782,Z782⟩,Z1445,Z2064,Z2864⟩⟩,⟨⟨⟨(R u66 Z180 66),(R (R (R Z3152 u109 109) u117 117) u121 121),(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1033,(R (R (R Z4269 u3 3) u67 67) u115 115),Z1033,Z1033⟩,Z1566,Z2254⟩,⟨⟨Z459,Z3299,Z459,Z459⟩,⟨Z1207,(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1207,Z1207⟩,Z1742,(R Z2431 u109 109)⟩,⟨⟨Z676,Z3508,Z676,Z676⟩,⟨Z1357,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1357,Z1357⟩,(R u101 Z1955 101),Z2671⟩,⟨⟨Z804,Z3701,Z804,Z804⟩,Z1461,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57),Z2958⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3206,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1095,(R (R Z4384 u3 3) u67 67),Z1095,Z1095⟩,Z1584,Z2340⟩,⟨⟨(R u66 Z503 66),Z3317,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1228,(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1228,Z1228⟩,Z1790,Z2478⟩,⟨⟨Z717,Z3540,Z717,Z717⟩,Z1404,Z2002,Z2774⟩,⟨⟨Z820,Z3758,Z820,Z820⟩,Z1509,(R u105 Z2145 105),(R u114 Z2992 114)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3262,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1137,(R (R (R Z4458 u3 3) u67 67) u115 115),Z1137,Z1137⟩,Z1614,Z2370⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3384,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1244,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1244,Z1244⟩,Z1860,(R u114 (R u113 Z2555 113) 114)⟩,⟨⟨Z747,Z3598,Z747,Z747⟩,Z1423,Z2038,Z2805⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z3827,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,Z1528,(R u41 Z2185 41),Z3044⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3097,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z3874,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z1554,Z2233⟩,⟨⟨Z387,Z3282,Z387,Z387⟩,⟨Z1193,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6289 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1193,Z1193⟩,Z1667,(R Z2406 u45 45)⟩,⟨⟨Z616,Z3445,Z616,Z616⟩,⟨Z1329,(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1329,Z1329⟩,(R u37 Z1928 37),Z2637⟩,⟨⟨Z786,Z3661,Z786,Z786⟩,Z1449,Z2068,Z2875⟩⟩,⟨⟨⟨Z184,Z3166,Z184,Z184⟩,⟨Z1037,(R (R (R Z4308 u3 3) u67 67) u115 115),Z1037,Z1037⟩,Z1572,Z2258⟩,⟨⟨Z478,Z3303,Z478,Z478⟩,⟨Z1211,(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1211,Z1211⟩,Z1768,Z2456⟩,⟨⟨Z687,Z3514,Z687,Z687⟩,⟨Z1379,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1379,Z1379⟩,(R u101 Z1960 101),Z2734⟩,⟨⟨Z808,Z3710,Z808,Z808⟩,Z1465,(R u41 Z2118 41),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨⟨Z288,Z3211,Z288,Z288⟩,⟨Z1111,(R (R Z4404 u3 3) u67 67),Z1111,Z1111⟩,Z1591,Z2344⟩,⟨⟨Z518,Z3331,Z518,Z518⟩,⟨Z1232,(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1232,Z1232⟩,(R (R Z1810 u3 3) u33 33),Z2483⟩,⟨⟨Z722,Z3559,Z722,Z722⟩,Z1411,(R u101 Z2007 101),(R u114 Z2778 114)⟩,⟨⟨Z824,Z3762,Z824,Z824⟩,Z1515,(R u105 Z2150 105),Z3005⟩⟩,⟨⟨⟨Z335,Z3266,Z335,Z335⟩,⟨Z1144,(R (R Z4468 u3 3) u67 67),Z1144,Z1144⟩,Z1618,Z2374⟩,⟨⟨Z586,Z3395,Z586,Z586⟩,⟨Z1248,(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1248,Z1248⟩,Z1881,(R u49 Z2576 49)⟩,⟨⟨Z768,Z3616,Z768,Z768⟩,Z1427,Z2042,Z2822⟩,⟨⟨(R u114 Z922 114),Z3831,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1532,(R u105 Z2198 105),Z3054⟩⟩⟩,⟨⟨⟨⟨Z160,Z3102,Z160,Z160⟩,⟨Z1006,Z3879,Z1006,Z1006⟩,Z1558,Z2237⟩,⟨⟨Z396,Z3291,Z396,Z396⟩,⟨Z1199,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6293 u3 3) u5 5) u9 9) u45 45) u53 53) u57 57) u67 67) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1199,Z1199⟩,Z1671,Z2415⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u45 45),Z3455,(R (R (R Z640 u5 5) u9 9) u45 45),(R (R (R Z640 u5 5) u9 9) u45 45)⟩,⟨Z1334,(R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1334,Z1334⟩,(R u37 Z1932 37),Z2647⟩,⟨⟨Z790,Z3675,Z790,Z790⟩,Z1453,Z2072,Z2886⟩⟩,⟨⟨⟨Z247,Z3184,Z247,Z247⟩,⟨Z1041,(R (R Z4340 u3 3) u67 67),Z1041,Z1041⟩,Z1576,Z2262⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3307,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1215,(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1215,Z1215⟩,(R u66 Z1772 66),Z2460⟩,⟨⟨Z695,Z3528,Z695,Z695⟩,⟨Z1390,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1390,Z1390⟩,(R u37 Z1980 37),Z2754⟩,⟨⟨Z812,Z3716,Z812,Z812⟩,Z1487,(R u41 Z2122 41),Z2984⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3236,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1117,(R (R (R Z4424 u3 3) u67 67) u115 115),Z1117,Z1117⟩,Z1601,Z2348⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3339,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1236,(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1236,Z1236⟩,(R (R (R Z1836 u67 67) u97 97) u115 115),Z2487⟩,⟨⟨Z731,Z3568,Z731,Z731⟩,Z1415,(R u101 Z2017 101),Z2787⟩,⟨⟨Z829,Z3789,Z829,Z829⟩,Z1520,(R u41 Z2171 41),Z3009⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3270,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1154,(R (R (R Z4477 u3 3) u67 67) u115 115),Z1154,Z1154⟩,Z1645,(R Z2378 u109 109)⟩,⟨⟨Z590,Z3415,Z590,Z590⟩,⟨Z1253,(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1253,Z1253⟩,Z1886,(R u49 Z2586 49)⟩,⟨⟨Z774,Z3620,Z774,Z774⟩,Z1431,Z2046,(R (R Z2836 u115 115) u117 117)⟩,⟨⟨(R u66 Z926 66),Z3854,(R u66 Z926 66),(R u66 Z926 66)⟩,Z1536,(R u105 Z2208 105),Z3073⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p49913 ok49913)
