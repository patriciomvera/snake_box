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
private def s52276 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3408145) (lf 1155209) (lf 1155209)) (node (lf 89464347826474012186542088) (lf 83570534957080) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 34638576148511) (lf 1941737)) (node (node (lf 5301854223) (lf 3309887) (lf 5301854223) (lf 5301854223)) (node (lf 35737416605713) (lf 1116987273641869356) (lf 35737416605713) (lf 35737416605713)) (lf 1638599) (lf 69826438291535)) (node (node (lf 84628054252200188107210760) (lf 3457383) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 93696104703966975552176150) (lf 1008918474368221260) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 62127843418185) (lf 17047675062)) (node (node (lf 53328528777233) (lf 1080956277062680616) (lf 53328528777233) (lf 53328528777233)) (lf 1531963) (lf 16711884953) (lf 9408965512754617893054))) (node (node (node (lf 581671) (lf 3490073) (lf 581671) (lf 581671)) (node (lf 163830319906859) (lf 1008892086089154588) (lf 163830319906859) (lf 163830319906859)) (lf 140200686117023) (lf 108203214782563847118569510)) (node (node (lf 82209907429036952849072136) (lf 3408201) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 132504104607919) (lf 819754095878783028) (lf 132504104607919) (lf 132504104607919)) (lf 1695949) (lf 111225898279995991999184944)) (node (node (lf 102815008792731) (lf 3457393) (lf 102815008792731) (lf 102815008792731)) (node (lf 7010591510958326464662) (lf 138546787532886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709085556937) (lf 9445854497302812229816)) (node (node (lf 88521223381137) (lf 927851481246842952) (lf 88521223381137) (lf 88521223381137)) (lf 138001260044443) (lf 16980353181) (lf 70926889525313))) (node (node (node (lf 13490069641) (lf 3326247) (lf 13490069641) (lf 13490069641)) (node (lf 130304812884109) (lf 86869069840414) (lf 130304812884109) (lf 130304812884109)) (lf 96718788228421268288241712) (lf 16175145129)) (node (node (lf 151734483877909) (lf 3162451) (lf 151734483877909) (lf 151734483877909)) (node (lf 8855301943827363070096) (lf 100063209242678) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14027432077) (lf 958579)) (node (node (lf 6936696433977169445004) (lf 3506553) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35737953542169) (lf 1144052852273938546) (lf 35737953542169) (lf 35737953542169)) (lf 2007261) (lf 114852675792889672658419772)) (node (node (lf 99517413531813) (lf 711647913612394512) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810925) (lf 123710025097375) (lf 141304224751857))) (node (node (node (lf 11611021453) (lf 3457327) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959783715618958) (lf 92366627979304) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9445602264933595480224) (lf 16175177933)) (node (node (lf 5838675991) (lf 3318163) (lf 5838675991) (lf 5838675991)) (node (lf 64325255864341) (lf 1008911877298454592) (lf 64325255864341) (lf 64325255864341)) (lf 14027448463) (lf 16980549813)) (node (node (lf 8191210140077751713934) (lf 3441023) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 101717107875993) (lf 66526963769431) (lf 70927023726655)) (node (node (lf 6912548903) (lf 1134986279256997904) (lf 6912548903) (lf 6912548903)) (lf 139100905971885) (lf 141302345490653) (lf 3482023)))) (node (node (node (node (lf 1351821) (lf 3522833) (lf 1351821) (lf 1351821)) (node (lf 101716705222793) (lf 1143997876692467736) (lf 101716705222793) (lf 101716705222793)) (lf 69823216607263) (lf 1941669)) (node (node (lf 113810124972175) (lf 3408193) (lf 113810124972175) (lf 113810124972175)) (node (lf 62126769446953) (lf 819750797343899694) (lf 62126769446953) (lf 62126769446953)) (lf 99135164195684672269221896) (lf 13503584177088541343790)) (node (node (lf 119307817394313) (lf 3309929) (lf 119307817394313) (lf 119307817394313)) (node (lf 135802505339063) (lf 1135019264605831244) (lf 135802505339063) (lf 135802505339063)) (lf 62127843418129) (lf 113643749955258445950812216)) (node (node (lf 53330676293657) (lf 8855364991469339918380) (lf 53330676293657) (lf 53330676293657)) (lf 67623924883483) (lf 68725987057741) (lf 70927023841377))) (node (node (node (lf 2751602697) (lf 3375389) (lf 2751602697) (lf 2751602697)) (node (lf 12483674283) (lf 1134992876326764572) (lf 12483674283) (lf 12483674283)) (lf 140200551866527) (lf 62129454243881)) (node (node (lf 114909770817677) (lf 3539273) (lf 114909770817677) (lf 114909770817677)) (node (lf 132503030833321) (lf 927840486935871540) (lf 132503030833321) (lf 132503030833321)) (lf 6241787981) (lf 111225898279994892218925104)) (node (node (lf 1286173) (lf 3178869) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 1117015860944191584) (lf 1515577) (lf 1515577)) (lf 123709085556881) (lf 2056315)) (node (node (lf 123708011454621) (lf 113256543469646) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 53332690001999) (lf 70926620958785))) (node (node (node (lf 92919001391241) (lf 3457321) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707709976289488437388) (lf 1144001175227351070) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 96718788228420168508112928) (lf 136905372803273)) (node (node (lf 10537345173) (lf 3342675) (lf 10537345173) (lf 10537345173)) (node (lf 12215287987) (lf 1116992771200008246) (lf 12215287987) (lf 12215287987)) (lf 1062970472298815628) (lf 2007157)) (node (node (lf 52229017165847) (lf 3219847) (lf 52229017165847) (lf 52229017165847)) (lf 66524279119897) (lf 6376071255) (lf 114852675792886373586534460)) (node (node (lf 12148088997) (lf 810727105414725648) (lf 12148088997) (lf 12148088997)) (lf 106115557187757) (lf 1843297) (lf 141304224686273))) (node (node (node (lf 112711552868493) (lf 3391797) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622125) (lf 1144006672785489960) (lf 35737416622125) (lf 35737416622125)) (lf 21743894597) (lf 16980484301)) (node (node (lf 47832447049751) (lf 3473761) (lf 47832447049751) (lf 47832447049751)) (node (lf 64324987297813) (lf 1135012667536064576) (lf 64324987297813) (lf 64324987297813)) (lf 16040845519) (lf 69827109511255)) (node (node (lf 35736342749213) (lf 1143993478645727248) (lf 35736342749213) (lf 35736342749213)) (lf 106115288703129) (lf 66526426882073) (lf 115457138711704186634747998)) (node (node (lf 6912663591) (lf 756688307932692504) (lf 6912663591) (lf 6912663591)) (lf 9298023808193998979228) (lf 141302345474209) (lf 3383707)))) (node (node (node (node (lf 188425) (lf 3277077) (lf 188425) (lf 188425)) (node (lf 6789194545579406164104) (lf 783712104720220188) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405487) (lf 7047274567)) (node (node (lf 1187857) (lf 3522881) (lf 1187857) (lf 1187857)) (node (lf 97318524526761) (lf 927837188400988206) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485861384) (lf 132507191861423)) (node (node (lf 7969714099905612644488) (lf 3211631) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642841255) (lf 1080977167917908046) (lf 105015642841255) (lf 105015642841255)) (lf 62128917192721) (lf 136905775456473)) (node (node (lf 106113677910173) (lf 1144009971320143918) (lf 106113677910173) (lf 106113677910173)) (lf 105016045559987) (lf 1567320846287601692) (lf 70927023808577))) (node (node (node (lf 4899282953) (lf 3490077) (lf 4899282953) (lf 4899282953)) (node (lf 59927477723173) (lf 783713204231847966) (lf 59927477723173) (lf 59927477723173)) (lf 140200551768223) (lf 66528037642313)) (node (node (lf 6493974569610265067656) (lf 3391821) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 106114751733905) (lf 1080962874266746932) (lf 106114751733905) (lf 106114751733905)) (lf 7315497029) (lf 141303419347121)) (node (node (lf 85835946946058649289785356) (lf 3211639) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 66524279136309) (lf 136347495841894) (lf 66524279136309) (lf 66524279136309)) (lf 132505178546321) (lf 140204713140411)) (node (node (lf 123708011454609) (lf 1135020364117360718) (lf 123708011454609) (lf 123708011454609)) (lf 33539064438813) (lf 69825498701855) (lf 141304359002337))) (node (node (node (lf 1155085) (lf 3195179) (lf 1155085) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 819747498809016360) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 141300197728441) (lf 1941613)) (node (node (lf 12147990677) (lf 3473751) (lf 12147990677) (lf 12147990677)) (node (lf 29140480991253) (lf 900822187706482746) (lf 29140480991253) (lf 29140480991253)) (lf 5436465167) (lf 16980582645)) (node (node (lf 86441664369572614550765582) (lf 3391869) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 66524279021593) (lf 6376054855) (lf 141304224653501)) (node (node (lf 1417381) (lf 900799097962299408) (lf 1417381) (lf 1417381)) (lf 139100906021045) (lf 70925010329681) (lf 141303956119745))) (node (node (node (lf 112711552966797) (lf 3359031) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189333009) (lf 864785694106058796) (lf 26941189333009) (lf 26941189333009)) (lf 5302198343) (lf 1135039063399170220)) (node (node (lf 10604445847) (lf 3162467) (lf 10604445847) (lf 10604445847)) (node (lf 93091568007182266614972436) (lf 109958813892680) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1712209) (lf 66528440148023)) (node (node (lf 53328528793625) (lf 918820092736274460) (lf 53328528793625) (lf 53328528793625)) (lf 136901614280857) (lf 66526426767385) (lf 141304358756543)) (node (node (lf 12215189671) (lf 819738702715994136) (lf 12215189671) (lf 12215189671)) (lf 35738356244511) (lf 9445746397716005191888) (lf 3522823)))) (node (node (node (node (lf 319503) (lf 3375385) (lf 319503) (lf 319503)) (node (lf 8560118009301034123400) (lf 900805695032066076) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372703) (lf 7449927719)) (node (node (lf 82208726765350394861289480) (lf 3260741) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 106114751783081) (lf 1080959575731863598) (lf 106114751783081) (lf 106114751783081)) (lf 1044953874296258696) (lf 70926084202601)) (node (node (lf 7969822190145161560200) (lf 3342703) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015642742935) (lf 123152953507926) (lf 105015642742935) (lf 105015642742935)) (lf 114912858284177) (lf 141303956054201)) (node (node (lf 123705863954585) (lf 102261427191866) (lf 123705863954585) (lf 123705863954585)) (lf 103916399583387) (lf 139103322218701) (lf 70926889590897))) (node (node (node (lf 40134926082057) (lf 3178789) (lf 40134926082057) (lf 40134926082057)) (node (lf 90673421238059478307602444) (lf 900806794543693854) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 70922862583841) (lf 13282196226605860044872)) (node (node (lf 7674638256168252850312) (lf 3457359) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7084346957107568115856) (lf 864791191664197686) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315496973) (lf 8892402629997261095088)) (node (node (lf 85837127663781805736230924) (lf 3408249) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 31339772715033) (lf 1135039055815131248) (lf 31339772715033) (lf 31339772715033)) (lf 22683730006) (lf 68727732084845)) (node (node (lf 1351717) (lf 138546787434582) (lf 1351717) (lf 1351717)) (lf 35738221912093) (lf 12913288357932668993566) (lf 141304358969537))) (node (node (node (lf 42334217805837) (lf 3440941) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 918826690611347496) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 141300197695649) (lf 68726792233005)) (node (node (lf 2080579607) (lf 3293533) (lf 2080579607) (lf 2080579607)) (node (lf 33538930286613) (lf 900825486241366080) (lf 33538930286613) (lf 33538930286613)) (lf 100949364644900102929432590) (lf 16712114357)) (node (node (lf 8191075032088930599054) (lf 3506557) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 136901614297269) (lf 7986667543) (lf 9445872513899808129212)) (node (node (lf 3154452519) (lf 1008885489019387920) (lf 3154452519) (lf 3154452519)) (lf 106115557073053) (lf 106390194929471084095537184) (lf 9482770506747171569856))) (node (node (node (lf 3154255887) (lf 3522871) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688721) (lf 94565651103788) (lf 62125695688721) (lf 62125695688721)) (lf 56630687948871) (lf 62129856897071)) (node (node (lf 84626873552489231146975240) (lf 3309923) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9002857885867424645268) (lf 1117002666804658248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 62128917192783) (lf 113039213253971786519461942)) (node (node (lf 18143888220177) (lf 7600869298665473605672) (lf 18143888220177) (lf 18143888220177)) (lf 136901614182553) (lf 16711950553) (lf 9445881521099734106302)) (node (node (lf 57728186064937) (lf 918817894518325272) (lf 57728186064937) (lf 57728186064937)) (lf 69823350956087) (lf 9445746397715736690848) (lf 3211535))))) (node (node (node (node (node (lf 1220745) (lf 3440913) (lf 1220745) (lf 1220745)) (node (lf 89464347826477860678582280) (lf 1080947481103958040) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216705591) (lf 2007273)) (node (node (lf 5301985295) (lf 3326271) (lf 5301985295) (lf 5301985295)) (node (lf 62126769446957) (lf 1135001672419786796) (lf 62126769446957) (lf 62126769446957)) (lf 1687751) (lf 69826438291503)) (node (node (lf 84628054252200188107194376) (lf 3506535) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 93696104730989123407757334) (lf 112157837279308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 44535388905489) (lf 2039929)) (node (node (lf 53330676293661) (lf 918828888829296684) (lf 53330676293661) (lf 53330676293661)) (lf 34638576050203) (lf 136904298930329) (lf 2105473))) (node (node (node (lf 9666409167489918418952) (lf 3522841) (lf 9666409167489918418952) (lf 9666409167489918418952)) (node (lf 163831125229611) (lf 85769558212636) (lf 163831125229611) (lf 163831125229611)) (lf 105015911309487) (lf 1908841)) (node (node (lf 82209907429036952849055752) (lf 3424585) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 132503030849681) (lf 864790092152569908) (lf 132503030849681) (lf 132503030849681)) (lf 1687756) (lf 111225344864161882050265136)) (node (node (lf 10604478619) (lf 3482023) (lf 10604478619) (lf 10604478619)) (node (lf 9076653869361651925158) (lf 139646433378390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 132505178579145) (lf 9187586568371679461560)) (node (node (lf 106113677893785) (lf 109958008586312) (lf 106113677893785) (lf 106113677893785)) (lf 9224218816401005428890) (lf 139103053652125) (lf 70926889394241))) (node (node (node (lf 11342651529) (lf 3375401) (lf 11342651529) (lf 11342651529)) (node (lf 6936768500368374268044) (lf 1080950779638841374) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 96718788228421268288241696) (lf 16712016073)) (node (node (lf 151736094490645) (lf 3227987) (lf 151736094490645) (lf 151736094490645)) (node (lf 1466419) (lf 1008906379740315702) (lf 1466419) (lf 1466419)) (lf 15906611405) (lf 974963)) (node (node (lf 8117288054694580748428) (lf 3539321) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 66524816023605) (lf 1810581) (lf 114852675792889672658288700)) (node (node (lf 11611218085) (lf 756683909886181392) (lf 11611218085) (lf 11611218085)) (lf 68723570810909) (lf 140202833862815) (lf 141304224751841))) (node (node (node (lf 13758505101) (lf 3506479) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959233624260750) (lf 1080956277196980264) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9445602264933327044768) (lf 16175177901)) (node (node (lf 47832447000599) (lf 3375457) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538661720085) (lf 105560767512640) (lf 33538661720085) (lf 33538661720085)) (lf 14966972615) (lf 2007221)) (node (node (lf 1318945) (lf 3539327) (lf 1318945) (lf 1318945)) (lf 136901614297257) (lf 53332287348761) (lf 70927023595583)) (node (node (lf 3691372583) (lf 1143993478645956624) (lf 3691372583) (lf 3691372583)) (lf 139100905971869) (lf 141302345490649) (lf 3514795)))) (node (node (node (node (lf 1351829) (lf 3178773) (lf 1351829) (lf 1351829)) (node (lf 128105521225897) (lf 711654510682161180) (lf 128105521225897) (lf 128105521225897)) (lf 96114251527134608588390430) (lf 134156258181284)) (node (node (lf 113811198713999) (lf 3440961) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695639569) (lf 864786793617686574) (lf 62125695639569) (lf 62125695639569)) (lf 99135754491495030974873608) (lf 13503584176538181550126)) (node (node (lf 119309428072601) (lf 3195245) (lf 119309428072601) (lf 119309428072601)) (node (lf 101717107859607) (lf 1144026463994789964) (lf 101717107859607) (lf 101717107859607)) (lf 62128917192777) (lf 113643491687329514818043960)) (node (node (lf 53330676293649) (lf 94564845797420) (lf 53330676293649) (lf 53330676293649)) (lf 94905178124558541550665770) (lf 53332555702301) (lf 70927023841345))) (node (node (node (lf 4899086345) (lf 3391773) (lf 4899086345) (lf 4899086345)) (node (lf 1417261) (lf 1144000075715723292) (lf 1417261) (lf 1417261)) (lf 105015642808479) (lf 66527500755017)) (node (node (lf 114910844559501) (lf 3162443) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751766673) (lf 98963697614900) (lf 106114751766673) (lf 106114751766673)) (lf 7315529805) (lf 141303419363565)) (node (node (lf 15944730714125) (lf 3228021) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953558581) (lf 1135030259722109024) (lf 35737953558581) (lf 35737953558581)) (lf 132505178579089) (lf 69827377979451)) (node (node (lf 106113677861009) (lf 1080977167783477326) (lf 106113677861009) (lf 106113677861009)) (lf 35738222026781) (lf 69825498701911) (lf 70926084087873))) (node (node (node (lf 110512261177481) (lf 3506473) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 774711502535229480) (lf 1433647) (lf 1433647)) (lf 106115691389105) (lf 136905372803241)) (node (node (lf 12147957909) (lf 3359063) (lf 12147957909) (lf 12147957909)) (node (lf 12483723443) (lf 1135007169977925686) (lf 12483723443) (lf 12483723443)) (lf 1695823) (lf 68727597867061)) (node (node (lf 52231030431771) (lf 3277179) (lf 52231030431771) (lf 52231030431771)) (lf 35737953443865) (lf 5973401671) (lf 139105067180221)) (node (node (lf 1384613) (lf 819734304669483024) (lf 1384613) (lf 1384613)) (lf 106115557187741) (lf 53332690051153) (lf 141304224555201))) (node (node (node (lf 11611119757) (lf 3424565) (lf 11611119757) (lf 11611119757)) (node (lf 26941189365777) (lf 783720900813242412) (lf 26941189365777) (lf 26941189365777)) (lf 1630279) (lf 16980484269)) (node (node (lf 5838921751) (lf 3490145) (lf 5838921751) (lf 5838921751)) (node (lf 93089501971846011145191444) (lf 1144019866925023296) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14966972559) (lf 69827109511223)) (node (node (lf 53328528793629) (lf 756688307127386136) (lf 53328528793629) (lf 53328528793629)) (lf 136902151184565) (lf 66526963769417) (lf 115457138711704186634747966)) (node (node (lf 10847144912193109426215) (lf 774702706442207256) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 1564735) (lf 141302345441489) (lf 3424519)))) (node (node (node (node (lf 319497) (lf 3293461) (lf 319497) (lf 319497)) (node (lf 8560118009301034123428) (lf 810733702484492316) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405471) (lf 7047274535)) (node (node (lf 26939175854093) (lf 3547567) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751783085) (lf 95665162731566) (lf 106114751783085) (lf 106114751783085)) (lf 1044953874766045382) (lf 140203773255855)) (node (node (lf 7969822190145161576596) (lf 3244399) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 100617327796375) (lf 1117005965339541582) (lf 100617327796375) (lf 100617327796375)) (lf 101553901283135817486237712) (lf 136905775456441)) (node (node (lf 123705863954589) (lf 927840485056823348) (lf 123705863954589) (lf 123705863954589)) (lf 103916399648939) (lf 15101305037) (lf 70927023743073))) (node (node (node (lf 22541666230281) (lf 3522845) (lf 22541666230281) (lf 22541666230281)) (node (lf 90671650296583557193433100) (lf 810734801996120094) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1581121) (lf 66528037642281)) (node (node (lf 7674566190327676371080) (lf 3440973) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 132504104607913) (lf 1116991671688380468) (lf 132504104607913) (lf 132504104607913)) (lf 5167947789) (lf 132506789224625)) (node (node (lf 85837127537679366701088780) (lf 3252619) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35737953558569) (lf 138546787532902) (lf 35737953558569) (lf 35737953558569)) (lf 8855446076609906933904) (lf 16913490106)) (node (node (lf 7084274890716363292816) (lf 123152148201558) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738221977645) (lf 69825364418639) (lf 141304359002305))) (node (node (node (lf 24740957921293) (lf 3309867) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957880799342247591950) (lf 837761897318531112) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 141300197728433) (lf 68727060930637)) (node (node (lf 1286293) (lf 3490135) (lf 1286293) (lf 1286293)) (node (lf 64324987412517) (lf 102262232498234) (lf 64324987412517) (lf 64324987412517)) (lf 7449862223) (lf 16980582645)) (node (node (lf 122608365609119) (lf 3416479) (lf 122608365609119) (lf 122608365609119)) (lf 106115288719541) (lf 7986733143) (lf 141304224522429)) (node (node (lf 1482917) (lf 918813496471814160) (lf 1482917) (lf 1482917)) (lf 106115557138605) (lf 70925010329633) (lf 141303419248833))) (node (node (node (lf 918828892453732493) (lf 3424567) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 62125695688745) (lf 900814491125088300) (lf 62125695688745) (lf 62125695688745)) (lf 56630687899719) (lf 1957999)) (node (node (lf 12215058583) (lf 3195235) (lf 12215058583) (lf 12215058583)) (node (lf 93091568025198314593222676) (lf 1008916275344965704) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 53331750412361) (lf 69826975162455)) (node (node (lf 35736342749201) (lf 927827290917290012) (lf 35736342749201) (lf 35736342749201)) (lf 106115288604825) (lf 12691900407449987498056) (lf 140204578889951)) (node (node (lf 12215238823) (lf 837753101225508888) (lf 12215238823) (lf 12215238823)) (lf 69823350956091) (lf 8302034753247350751392) (lf 3178761)))) (node (node (node (node (lf 581647) (lf 3408153) (lf 581647) (lf 581647)) (node (lf 8560118009301034107016) (lf 918820093541580828) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117047) (lf 7986798663)) (node (node (lf 82209907356971112272592904) (lf 3293509) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 97318524493969) (lf 1116988373153497134) (lf 97318524493969) (lf 97318524493969)) (lf 1044953874766045320) (lf 62129856913457)) (node (node (lf 1269787) (lf 3375473) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 7651246166) (lf 135802505322663) (lf 135802505322663)) (lf 132506252353743) (lf 136904835801273)) (node (node (lf 106113677910161) (lf 8265069192104676802624) (lf 106113677910161) (lf 106113677910161)) (lf 138001394393259) (lf 139103322218653) (lf 70926889590881))) (node (node (node (lf 9740205152083657228297) (lf 3227941) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 103915728511147) (lf 918821193053208606) (lf 103915728511147) (lf 103915728511147)) (lf 35737953509409) (lf 13282196226605860044840)) (node (node (lf 7674638256168252833928) (lf 3490127) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8855301943827497320616) (lf 900819988683227190) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 100344827939109294114897932) (lf 9445818464107209818288)) (node (node (lf 88521223397517) (lf 3424633) (lf 88521223397517) (lf 88521223397517)) (node (lf 66524279136297) (lf 1144046255204089968) (lf 66524279136297) (lf 66524279136297)) (lf 1810649) (lf 68727732084829)) (node (node (lf 29140078370853) (lf 139646433280086) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311917) (lf 12913288357932668928030) (lf 141304358904033))) (node (node (node (lf 1207006484530069517) (lf 3457325) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8781505959783715651750) (lf 927833889866104872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7121298999747529801888) (lf 1639378441600868396)) (node (node (lf 30238650343447) (lf 3211615) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325524332597) (lf 918839884750880832) (lf 64325524332597) (lf 64325524332597)) (lf 14027448519) (lf 16712114357)) (node (node (lf 8191210140627843104918) (lf 3539325) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719529) (lf 103367511432038939215052822) (lf 9445872510601273245884)) (node (node (lf 56628003282983) (lf 79172488445968) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472877) (lf 106390194929471084095471648) (lf 9482761497348356702400))) (node (node (node (lf 5301739535) (lf 3359035) (lf 5301739535) (lf 5301739535)) (node (lf 35737416605737) (lf 1008900882182176812) (lf 35737416605737) (lf 35737416605737)) (lf 5839118407) (lf 69826572574799)) (node (node (lf 84628054144109948558278664) (lf 3342691) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1499191) (lf 1135017065582575688) (lf 1499191) (lf 1499191)) (lf 53331750412305) (lf 140204444672183)) (node (node (lf 35736342732825) (lf 7600923341861002149928) (lf 35736342732825) (lf 35736342732825)) (lf 9150449853405433594008) (lf 15101272217) (lf 9445881521099733975230)) (node (node (lf 89462576903014139050622984) (lf 927825093773082648) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356146207) (lf 9445746396616225063072) (lf 3244303))))) (node (node (node (node (node (lf 1351817) (lf 3457297) (lf 1351817) (lf 1351817)) (node (lf 89464347826477860678565896) (lf 1116976278525591576) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 34638307647519) (lf 1908901)) (node (node (lf 9961593105864873607183) (lf 3350935) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 62125695672337) (lf 1144008871808745516) (lf 62125695672337) (lf 62125695672337)) (lf 1646665) (lf 61029808201775)) (node (node (lf 119307280507017) (lf 3539303) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015777091751) (lf 1080976068406280268) (lf 105015777091751) (lf 105015777091751)) (lf 62128917192781) (lf 113643749955258445950943320)) (node (node (lf 35736342700049) (lf 927836087010312236) (lf 35736342700049) (lf 35736342700049)) (lf 32439015923739) (lf 1117015867454455960) (lf 70927023841401))) (node (node (node (lf 1122313) (lf 3195163) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 1080949680127213596) (lf 102816082665643) (lf 102816082665643)) (lf 105015911243935) (lf 66528037642343)) (node (node (lf 97317584773263) (lf 3457353) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751766697) (lf 900818889171599412) (lf 106114751766697) (lf 106114751766697)) (lf 1679437) (lf 111225898279995991998988336)) (node (node (lf 12483526811) (lf 3506545) (lf 12483526811) (lf 12483526811)) (node (lf 9076653869361651925142) (lf 123152953557088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 114912724066449) (lf 9445854497302006923448)) (node (node (lf 123705863938201) (lf 112157031841868) (lf 123705863938201) (lf 123705863938201)) (lf 9224227823600260169882) (lf 1135030266232406172) (lf 70926621089889))) (node (node (node (lf 13490135177) (lf 3408169) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488486564) (lf 1116979577060474910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 96718788228421268288176160) (lf 16712016041)) (node (node (lf 151736094523413) (lf 3277139) (lf 151736094523413) (lf 151736094523413)) (node (lf 32439284441139) (lf 100063209373750) (lf 32439284441139) (lf 32439284441139)) (lf 14832738445) (lf 1007731)) (node (node (lf 8117414157133615890572) (lf 3187075) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 31339638497305) (lf 2007189) (lf 114852675792889672121417788)) (node (node (lf 11611218085) (lf 774698308395696144) (lf 11611218085) (lf 11611218085)) (lf 68723570745373) (lf 140202699514015) (lf 141304224751809))) (node (node (node (lf 95118293082253) (lf 3522863) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 1116985074618613800) (lf 1450033) (lf 1450033)) (lf 9445602263833815416992) (lf 139104396091597)) (node (node (lf 3691241495) (lf 3408225) (lf 3691241495) (lf 3691241495)) (node (lf 64325524299813) (lf 1080969471336513600) (lf 64325524299813) (lf 64325524299813)) (lf 16040714439) (lf 2023543)) (node (node (lf 18144022470681) (lf 927820693847523344) (lf 18144022470681) (lf 18144022470681)) (lf 136901614297241) (lf 66526426882121) (lf 69827243532351)) (node (node (lf 56628540203047) (lf 702645112404148248) (lf 56628540203047) (lf 56628540203047)) (lf 139100905906333) (lf 141302345490593) (lf 3547567)))) (node (node (node (node (lf 90169886736520) (lf 3195157) (lf 90169886736520) (lf 90169886736520)) (node (lf 128104984289417) (lf 756690506955948060) (lf 128104984289417) (lf 128104984289417)) (lf 96114251522628260181950494) (lf 7449944167)) (node (node (lf 113811198828687) (lf 3473729) (lf 113811198828687) (lf 113811198828687)) (node (lf 62126769446929) (lf 900815590636716078) (lf 62126769446929) (lf 62126769446929)) (lf 99135754527523827993837576) (lf 140203907735759)) (node (node (lf 119309428007049) (lf 3260781) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802102669479) (lf 1008919573879849038) (lf 135802102669479) (lf 135802102669479)) (lf 53331750363153) (lf 113643749955258445145505848)) (node (node (lf 88521357631641) (lf 1144008871808516140) (lf 88521357631641) (lf 88521357631641)) (lf 94905178115550791936065562) (lf 68725987057693) (lf 70927023808625))) (node (node (node (lf 2751668233) (lf 3440925) (lf 2751668233) (lf 2751668233)) (node (lf 24741897609229) (lf 756691606467575838) (lf 24741897609229) (lf 24741897609229)) (lf 140200551833775) (lf 66527500754985)) (node (node (lf 114909770817673) (lf 3195211) (lf 114909770817673) (lf 114909770817673)) (node (lf 132504104607917) (lf 1008905280228687924) (lf 132504104607917) (lf 132504104607917)) (lf 5436448781) (lf 141303419363505)) (node (node (lf 51129237069837) (lf 3309941) (lf 51129237069837) (lf 51129237069837)) (node (lf 31339772813353) (lf 1144037459111067744) (lf 31339772813353) (lf 31339772813353)) (lf 132506252353737) (lf 1702429936701104242)) (node (node (lf 123705863905425) (lf 1117005965339312206) (lf 123705863905425) (lf 123705863905425)) (lf 33539064504349) (lf 53332690001951) (lf 141304359002361))) (node (node (node (lf 110512261243017) (lf 3522857) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060943) (lf 783718701789986856) (lf 61026184060943) (lf 61026184060943)) (lf 106115691389089) (lf 132506789159081)) (node (node (lf 1253525) (lf 3408215) (lf 1253525) (lf 1253525)) (node (lf 12483739827) (lf 1144014369366884406) (lf 12483739827) (lf 12483739827)) (lf 6376005711) (lf 1675405039932162100)) (node (node (lf 86441664234464075638292494) (lf 3309947) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 66524816023593) (lf 7986683991) (lf 139105067049149)) (node (node (lf 12148121765) (lf 837748703178997776) (lf 12148121765) (lf 12148121765)) (lf 103916399665325) (lf 70925010329693) (lf 141303956250849))) (node (node (node (lf 13758603405) (lf 3473717) (lf 13758603405) (lf 13758603405)) (node (lf 62125695688749) (lf 810742498577514540) (lf 62125695688749) (lf 62125695688749)) (lf 47834058006599) (lf 15906480301)) (node (node (lf 10256777044239291973655) (lf 3514795) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 93091568025198314593337380) (lf 918844282797391944) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16040714383) (lf 66528440279127)) (node (node (lf 18144022437905) (lf 927825092967776280) (lf 18144022437905) (lf 18144022437905)) (lf 101716973658265) (lf 53332287234073) (lf 115457138711704186634616894)) (node (node (lf 100617059377319) (lf 783709905696964632) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244535) (lf 123709622460577) (lf 3457287)))) (node (node (node (node (lf 581641) (lf 3326229) (lf 581641) (lf 581641)) (node (lf 8560081976655523119240) (lf 819740901739249692) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117051) (lf 7986864231)) (node (node (lf 26940249612303) (lf 3178821) (lf 26940249612303) (lf 26940249612303)) (node (lf 97318524526737) (lf 1008901981693804590) (lf 97318524526737) (lf 97318524526737)) (lf 972891882211819656) (lf 139654084812974)) (node (node (lf 7969822186296669536392) (lf 3260783) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135801968418983) (lf 1135020364117459022) (lf 135801968418983) (lf 135801968418983)) (lf 123709085573321) (lf 141303956185305)) (node (node (lf 88521357598865) (lf 98962892308532) (lf 88521357598865) (lf 88521357598865)) (lf 103916399648923) (lf 16980386013) (lf 70927023743041))) (node (node (node (lf 40133852274697) (lf 3359007) (lf 40133852274697) (lf 40133852274697)) (node (lf 90673421238059478307651620) (lf 819742001250877470) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 35738356162593) (lf 62129453998121)) (node (node (lf 7674638247921714299016) (lf 3359055) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132503030800529) (lf 1135006070466297908) (lf 132503030800529) (lf 132503030800529)) (lf 7315628109) (lf 9445818464107210014928)) (node (node (lf 85837127663781805736280084) (lf 3309943) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953558553) (lf 139646433378406) (lf 35737953558553) (lf 35737953558553)) (lf 8855446076609772716176) (lf 17047707834)) (node (node (lf 8264866511433774596240) (lf 131948912361558) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738221977629) (lf 52232641437727) (lf 141304358969585))) (node (node (node (lf 42333143965709) (lf 3375405) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122137102) (lf 864783495082803240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 106115288670369) (lf 68727060930605)) (node (node (lf 1482901) (lf 3539287) (lf 1482901) (lf 1482901)) (node (lf 64324987412501) (lf 1008908578763571258) (lf 64324987412501) (lf 64324987412501)) (lf 6375989263) (lf 139104933028021)) (node (node (lf 87421577519247) (lf 3441021) (lf 87421577519247) (lf 87421577519247)) (lf 101717107974313) (lf 6376054807) (lf 9445872513900345131228)) (node (node (lf 1368103) (lf 927820695726571536) (lf 1368103) (lf 1368103)) (lf 106115557138589) (lf 106390194929471084095537232) (lf 9482770506747171700960))) (node (node (node (lf 1171471) (lf 3473719) (lf 1171471) (lf 1171471)) (node (lf 35737416622097) (lf 918828889634603052) (lf 35737416622097) (lf 35737416622097)) (lf 5839069255) (lf 69826572574823)) (node (node (lf 12215107735) (lf 3228003) (lf 12215107735) (lf 12215107735)) (node (lf 9002839869819446395028) (lf 109958814023752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 62127843434569) (lf 65427854778423)) (node (node (lf 53328528793617) (lf 85768752775196) (lf 53328528793617) (lf 53328528793617)) (lf 136902151184553) (lf 12691900407449987498008) (lf 140204578824415)) (node (node (lf 1384489) (lf 864774698989781016) (lf 1384489) (lf 1384489)) (lf 35738356211759) (lf 9445746397716005191840) (lf 3293453)))) (node (node (node (node (lf 319511) (lf 3424537) (lf 319511) (lf 319511)) (node (lf 1400875) (lf 927827292796338204) (lf 1400875) (lf 1400875)) (lf 106115691307167) (lf 7986798631)) (node (node (lf 82209907429028706310520840) (lf 3342661) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 132503030849705) (lf 1135002771931414574) (lf 132503030849705) (lf 132503030849705)) (lf 647245) (lf 70926084202545)) (node (node (lf 32437673631771) (lf 3408241) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322647) (lf 131949046661206) (lf 135802505322647) (lf 135802505322647)) (lf 123709085573265) (lf 9445854497302812360920)) (node (node (lf 123705863954577) (lf 105559962075200) (lf 123705863954577) (lf 123705863954577)) (lf 138001394393243) (lf 16980353229) (lf 70926889590849))) (node (node (node (lf 10268844169) (lf 3260709) (lf 10268844169) (lf 10268844169)) (node (lf 130304812916909) (lf 86869069709342) (lf 130304812916909) (lf 130304812916909)) (lf 70922862469153) (lf 16712081641)) (node (node (lf 1220629) (lf 3539279) (lf 1220629) (lf 1220629)) (node (lf 8855234388183685070992) (lf 918834387192741942) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832771277) (lf 9445818464106941382832)) (node (node (lf 121506572230797) (lf 3449251) (lf 121506572230797) (lf 121506572230797)) (node (lf 66524279136281) (lf 1135043453861691506) (lf 66524279136281) (lf 66524279136281)) (lf 2007257) (lf 68727732019293)) (node (node (lf 160532187643941) (lf 684626315848122384) (lf 160532187643941) (lf 160532187643941)) (lf 68723839311901) (lf 12913288357382309134366) (lf 141304358904001))) (node (node (node (lf 1207006484530167821) (lf 3506477) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8781442908838841073806) (lf 92366627848232) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9445602264933595545776) (lf 1639378441399271468)) (node (node (lf 47830836387863) (lf 3244383) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638464533) (lf 927847084005638208) (lf 31339638464533) (lf 31339638464533)) (lf 14966989007) (lf 2072821)) (node (node (lf 8191210140627843104910) (lf 3359103) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115288719513) (lf 1777753) (lf 2089087)) (node (node (lf 3691323431) (lf 1080943083057446928) (lf 3691323431) (lf 3691323431)) (lf 139101174472861) (lf 106390194929471083827036192) (lf 3350935))) (node (node (node (lf 43433863553039) (lf 3391803) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941055115281) (lf 94565651234860) (lf 26941055115281) (lf 26941055115281)) (lf 6912860231) (lf 69826572574767)) (node (node (lf 84628054252200188107210772) (lf 3359079) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93694038668630720082395158) (lf 1144024264971534408) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 62127843434513) (lf 17047683319)) (node (node (lf 53328528777241) (lf 927833887987056680) (lf 53328528777241) (lf 53328528777241)) (lf 9150418326558640242840) (lf 16711885001) (lf 9445881521099197104318)) (node (node (lf 89464347826477860678582308) (lf 83570534826008) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823350956079) (lf 942183) (lf 3293455))))) (node (node (node (node (node (lf 1220749) (lf 3490065) (lf 1220749) (lf 1220749)) (node (lf 101716705222823) (lf 1134990677303509016) (lf 101716705222823) (lf 101716705222823)) (lf 69823216672799) (lf 2007277)) (node (node (lf 96217938927759) (lf 3375425) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416572945) (lf 810743598089142318) (lf 35737416572945) (lf 35737416572945)) (lf 99135754527527676485877828) (lf 13503584177088541540398)) (node (node (lf 101715631349897) (lf 3178857) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015777091735) (lf 1117004865827913804) (lf 105015777091735) (lf 105015777091735)) (lf 53331750395921) (lf 113643749955258445950943288)) (node (node (lf 53328528744465) (lf 927836088084054060) (lf 53328528744465) (lf 53328528744465)) (lf 67623924949019) (lf 1810525) (lf 70927023841393))) (node (node (node (lf 1677860873) (lf 3293467) (lf 1677860873) (lf 1677860873)) (node (lf 12483657899) (lf 1116978477548847132) (lf 12483657899) (lf 12483657899)) (lf 140200551866543) (lf 62129454243913)) (node (node (lf 97317584773261) (lf 3490121) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318390276241) (lf 918833287681114164) (lf 97318390276241) (lf 97318390276241)) (lf 5436448837) (lf 111225898279995991730552880)) (node (node (lf 12483543195) (lf 3539313) (lf 12483543195) (lf 12483543195)) (node (lf 9076653869361651826838) (lf 1080987063522558048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 132506252353741) (lf 9445854496202495295672)) (node (node (lf 106113677893777) (lf 1080976068271980620) (lf 106113677893777) (lf 106113677893777)) (lf 1548349) (lf 1826911) (lf 70926621089857))) (node (node (node (lf 13490266249) (lf 3424553) (lf 13490266249) (lf 13490266249)) (node (lf 8707655931444491223180) (lf 1134993975838392350) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 96718788228421268019740704) (lf 15638012073)) (node (node (lf 10537345173) (lf 3293523) (lf 10537345173) (lf 10537345173)) (node (lf 102816619602099) (lf 1080963973778374710) (lf 102816619602099) (lf 102816619602099)) (lf 15906480269) (lf 942131)) (node (node (lf 1302559) (lf 3195259) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 134155184308372) (lf 114852565098911132447113276)) (node (node (lf 12148088997) (lf 783705507650453520) (lf 12148088997) (lf 12148088997)) (lf 106115557187765) (lf 139653010940062) (lf 141304224686305))) (node (node (node (lf 112710479126669) (lf 3309873) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941189365801) (lf 1134999473396531240) (lf 26941189365801) (lf 26941189365801)) (lf 21743861829) (lf 132507057627309)) (node (node (lf 5838725143) (lf 3440993) (lf 5838725143) (lf 5838725143)) (node (lf 64325524299797) (lf 1116998268758147136) (lf 64325524299797) (lf 64325524299797)) (lf 13893165199) (lf 69827109511271)) (node (node (lf 18144022470673) (lf 79171683008528) (lf 18144022470673) (lf 18144022470673)) (lf 106115288703145) (lf 48934106505241) (lf 69826438225983)) (node (node (lf 6912598055) (lf 711652311658905624) (lf 6912598055) (lf 6912598055)) (lf 9298023808194401632412) (lf 123709890896033) (lf 3358983)))) (node (node (node (node (lf 122889) (lf 3227925) (lf 122889) (lf 122889)) (node (lf 128105521160329) (lf 774704905465462812) (lf 128105521160329) (lf 128105521160329)) (lf 106115691405495) (lf 7986815079)) (node (node (lf 113261375897743) (lf 3506497) (lf 113261375897743) (lf 113261375897743)) (node (lf 91880723694654925561987088) (lf 918829989146230830) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135754527527676485877768) (lf 140203907735727)) (node (node (lf 6789122479188201341064) (lf 3162479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802102669463) (lf 113257348907086) (lf 135802102669463) (lf 135802102669463)) (lf 62127843385361) (lf 113643749955257345633878072)) (node (node (lf 88521357631633) (lf 95664357425198) (lf 88521357631633) (lf 88521357631633)) (lf 94905178124557991190806554) (lf 68725718491165) (lf 70927023808609))) (node (node (node (lf 4899151881) (lf 3473693) (lf 4899151881) (lf 4899151881)) (node (lf 59926403964941) (lf 774706004977090590) (lf 59926403964941) (lf 59926403964941)) (lf 140200551833759) (lf 57731273269289)) (node (node (lf 114910844559497) (lf 3244363) (lf 114910844559497) (lf 114910844559497)) (node (lf 132503030833297) (lf 98963697745972) (lf 132503030833297) (lf 132503030833297)) (lf 6241755205) (lf 141303419347153)) (node (node (lf 51129505521685) (lf 3342709) (lf 51129505521685) (lf 51129505521685)) (node (lf 31339772813337) (lf 131949046661222) (lf 31339772813337) (lf 31339772813337)) (lf 123709085524113) (lf 1702429936633921594)) (node (node (lf 123708011454617) (lf 1008919573074542670) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860085) (lf 69825498701903) (lf 141304359002353))) (node (node (node (lf 900812294652559497) (lf 3162411) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 61026049810447) (lf 810740299554258984) (lf 61026049810447) (lf 61026049810447)) (lf 141300197744825) (lf 1117024664621220008)) (node (node (lf 12147957909) (lf 3424599) (lf 12147957909) (lf 12147957909)) (node (lf 1482805) (lf 864793390687453242) (lf 1482805) (lf 1482805)) (lf 7449747535) (lf 1675407238955417652)) (node (node (lf 86441664369572614550798358) (lf 3375485) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524816023577) (lf 5973401623) (lf 141304224653533)) (node (node (lf 12148121765) (lf 864770300943269904) (lf 12148121765) (lf 12148121765)) (lf 103916399665309) (lf 53332690051105) (lf 141303956250817))) (node (node (node (lf 13758734477) (lf 3506485) (lf 13758734477) (lf 13758734477)) (node (lf 35737416622121) (lf 819749697832271916) (lf 35737416622121) (lf 35737416622121)) (lf 56630151028807) (lf 139104127393965)) (node (node (lf 100615985504407) (lf 3539297) (lf 100615985504407) (lf 100615985504407)) (node (lf 93091568025198314593337364) (lf 927851482052149320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8781650092566125265038) (lf 66528440279095)) (node (node (lf 35736342749209) (lf 83569729519640) (lf 35736342749209) (lf 35736342749209)) (lf 136901614280873) (lf 66526963769369) (lf 115457138711701987074490430)) (node (node (lf 11678318759) (lf 810731503461236760) (lf 11678318759) (lf 11678318759)) (lf 35738356244527) (lf 141302345441441) (lf 3490055)))) (node (node (node (node (lf 188431) (lf 3326231) (lf 188431) (lf 188431)) (node (lf 8560118005452542083208) (lf 864776898013036572) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691372719) (lf 7449927751)) (node (node (lf 44533509398543) (lf 3227973) (lf 44533509398543) (lf 44533509398543)) (node (lf 132503030849709) (lf 95665162862638) (lf 132503030849709) (lf 132503030849709)) (lf 1044949476249747592) (lf 1974385)) (node (node (lf 7969822190145161576584) (lf 3285391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 135801968418967) (lf 1144027563506417742) (lf 135801968418967) (lf 135801968418967)) (lf 132505178595529) (lf 141303956185273)) (node (node (lf 106113677910169) (lf 100062403936310) (lf 106113677910169) (lf 106113677910169)) (lf 138001394393267) (lf 15101304989) (lf 70927023611969))) (node (node (node (lf 40134926016521) (lf 3490079) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238059478307651596) (lf 864777997524664350) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 70922862583857) (lf 66527500509225)) (node (node (lf 7674638256168252850316) (lf 3440975) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132504104607889) (lf 1144013269855256628) (lf 132504104607889) (lf 132504104607889)) (lf 6241755149) (lf 9445818464107210014896)) (node (node (lf 85837127663781805736280076) (lf 3375481) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 66524816023607) (lf 1117024657037213808) (lf 66524816023607) (lf 66524816023607)) (lf 942167) (lf 2072701)) (node (node (lf 8265006124671624773784) (lf 136347495743574) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 68723839311925) (lf 69825364418591) (lf 141304358969569))) (node (node (node (lf 42334217707533) (lf 3391789) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 900812292101832744) (lf 131403384971407) (lf 131403384971407)) (lf 141300197695665) (lf 62129722466349)) (node (node (lf 1237015) (lf 3178841) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 1080966172801630266) (lf 33538930286629) (lf 33538930286629)) (lf 7449731087) (lf 2040053)) (node (node (lf 7010483411371519295630) (lf 3473789) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 101717107974297) (lf 7986667591) (lf 9445872513900345131196)) (node (node (lf 30239724216359) (lf 79172488314896) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472885) (lf 106389051217826615441096736) (lf 9482770506747171700928))) (node (node (node (lf 2080514063) (lf 3506487) (lf 2080514063) (lf 2080514063)) (node (lf 62126769446959) (lf 927836088889360428) (lf 62126769446959) (lf 62126769446959)) (lf 6912811079) (lf 62129856897103)) (node (node (lf 1253401) (lf 3260771) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 1080973869383024712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 44535523123217) (lf 113039213253971786519593014)) (node (node (lf 53330676293663) (lf 86868264402974) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184537) (lf 15101272265) (lf 9445881521099734106334)) (node (node (lf 57727112241189) (lf 900803496008810520) (lf 57727112241189) (lf 57727112241189)) (lf 35738356211743) (lf 9445746397716005126304) (lf 3326221)))) (node (node (node (node (lf 581655) (lf 3473689) (lf 581655) (lf 581655)) (node (lf 32438747504683) (lf 85769558081564) (lf 32438747504683) (lf 32438747504683)) (lf 140200686117039) (lf 6912794663)) (node (node (lf 82209907429036952849072140) (lf 3375433) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 106114751783057) (lf 1144009971320373294) (lf 106114751783057) (lf 106114751783057)) (lf 22146564172) (lf 111225898279995991999184976)) (node (node (lf 155035032076315) (lf 3441009) (lf 155035032076315) (lf 155035032076315)) (node (lf 135801968320663) (lf 136347495841878) (lf 135801968320663) (lf 135801968320663)) (lf 132505178595473) (lf 9445854497302812360888)) (node (node (lf 123708011454623) (lf 927851480173101128) (lf 123708011454623) (lf 123708011454623)) (lf 102816351084699) (lf 14832738461) (lf 70926889525345))) (node (node (node (lf 11342585993) (lf 3326245) (lf 11342585993) (lf 11342585993)) (node (lf 130304007577741) (lf 1008893185600782366) (lf 130304007577741) (lf 130304007577741)) (lf 96716463925156082222497824) (lf 16175145161)) (node (node (lf 29139004497941) (lf 3178833) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855301943827497320592) (lf 927841586447499318) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906513101) (lf 9445818463007429755056)) (node (node (lf 121508719763613) (lf 3473785) (lf 121508719763613) (lf 121508719763613)) (node (lf 35737953542185) (lf 1144050653250650226) (lf 35737953542185) (lf 35737953542185)) (lf 1777813) (lf 114852675792889672658419804)) (node (node (lf 160532187676709) (lf 702640714357637136) (lf 160532187676709) (lf 160532187676709)) (lf 33538661785629) (lf 140202833862863) (lf 141304358772929))) (node (node (node (lf 10537279629) (lf 3522861) (lf 10537279629) (lf 10537279629)) (node (lf 8781505959783715651726) (lf 1008898683158921256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9445602264933595545760) (lf 16980517101)) (node (node (lf 3691192343) (lf 3293535) (lf 3691192343) (lf 3691192343)) (node (lf 64325255864357) (lf 105560767381568) (lf 64325255864357) (lf 64325255864357)) (lf 16040730831) (lf 16980549813)) (node (node (lf 8191210140627843072142) (lf 3383707) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 136902151184567) (lf 53332287348809) (lf 70927023726687)) (node (node (lf 56628540153895) (lf 1116971880479080464) (lf 56628540153895) (lf 56628540153895)) (lf 103915996946589) (lf 106390194929469984315408416) (lf 3449251))) (node (node (node (lf 3154370575) (lf 3211583) (lf 3154370575) (lf 3154370575)) (node (lf 62125695672361) (lf 1080958476220235820) (lf 62125695672361) (lf 62125695672361)) (lf 6912925767) (lf 62129856700463)) (node (node (lf 84628054252196339615170568) (lf 3424615) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93696104730989123407855654) (lf 112157837148236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 53331750395977) (lf 16645021878)) (node (node (lf 35736342732817) (lf 92365822541864) (lf 35736342732817) (lf 35736342732817)) (lf 9150449853405433495704) (lf 14564270233) (lf 9445881518900173848766)) (node (node (lf 89464347790445215167578120) (lf 1008889887065899032) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823350956063) (lf 23757471846) (lf 3375377))))))
set_option maxRecDepth 524288 in
private def p52276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21e2687c00f00320802686c475091d342e03d802b09b2123c45a88a992be227a419c8a9106604e25b1c3db04911f963f288a892bb1fa44ae876c9053028c200cb631039053e2c68138823b210440c40e9880216b40b5811d01d204dc414814e9a13071c10d4d078a36149c2514d058ce613ba681c08d02bd340623a848c99ff0ac405c4cfd853e021c66f4cfb894230e267ccbc1103533de48f86a299eb2d240814cf39742123a452c923114931663f48c5891ab156c3f288d49287250c08087e5104533c60c2810099df01e404e4ced811a0982675c64d008e126a674c8ed1041339e2e085f899cb17ec26e85f499c7107c3bc4ce1883a118a66fc0b7000202e25d0cba11149337640f81009933008c64c889e99b702e4273849499b3017c0594cd78516324a645c79507fe322c2234cd58906124a5bccb791039334e3a48cd188922df65be8950999f0d8407a4ccd897620044a988b097af21a410242f383760ecc179484797ae211a665c48b1993228c353486990d2254c4224c6f851a31ba663c6ef066e1c1a637c6250cee13f46378706998b1e0c2fd4cc38c5a1bbc0ef870719832e8c1014cbf9246212265ec1b903fd32ce3ef8cb299771fa447e862099731efc2df85f897bb18845ee869e996f13e433b8c9a996b12ac3534cb3908e080a658c7d30bf532be33a8c9a995b077c19983f717b5201e5ec848a8fc7201c10287e3109532ae3548ca998922542653c801194b254c4a84ca380d60512650c7e70045327e3db85c30bf12f6e5ed8302993b148428a84a292c324f44b04c9b8c421a9c5eecbdd11f9324664882029933257c3f34c978516325633a8c9384061884421895f11f9324642587ef80461f8c3f74c8f88922dec1014c8d96ca028a642cc8503f5322e3b78c8996b2221a643c5190a4a128a642c303190721044214c818a3a14a42514859908e216411c4c7f821e14fc08b4c7d883a098263dc6630d7131e638685530bb931de2e28c758d2613ba639c19b18b531c6210846298df24fc636c9210d4d31ae15b852b017531a63c1870c98cf1b643934c658d1a13ba631c7df1039033e2c080ce98c30fac1304c5f8f921afa62ec7830bb9316e15b851f017131664ae876e96af2d5c09b4c578da6151a62ac29f08c5314e20b832698a31a4435e4c4f8f8a313636887269883169c277483585620dcc0d58c41043520a641a895f1051312e4af88e29893254c48e4c478ac21772622c7d30bf1310e49b884192be21c23eec7dd108131060048bde90b324f442c48378fc620da61fc0b9098202c261ec7e5128530ee0d8851d017130e6241849690631f8c4184c37853607b410a4bc5978a110a61ac1ed0421031e063800c98670f740a240db81b61bbc07e8c318e1a30be41088ed128130b60318529185706c415880ba9853027c3548c27900e23b44924c238a3a06b46114873927a21ca612c51d0362308e04580b8981701846054c21813e307e3f18806983b0be417a83c70599306e49386a698332f8448f4c178932136c24d4c15862a0bd2609c7a90e1d3046322821a981f1a9c606c9211119302e04580b49813177c3548c0791d224864918920980b0ac41ad821090571124415813090c30f6412447e18fc22182601c1ab06ba043a600c0b509da1ae249dc50b0f4a24ec38686150c361a9c4518486927724ec49f87df0fc2247c45286a70c2e121a5ffc06100192ff65f088e697f725444a9893897f30f5c3ad4bf7879208a214ac29517eb089412f46d58daa0be25f9c7a50d512fc61b4811890671f944194bef8d52249e3f2892697db257c49b4beb87a60be25f4c48309292f9e5ad881a97cb1bbc3864be3911e23ae47688ea97c324f449d4bdf8162138405d4bdb888e2f0e5e1887090572df44154bcb835a2f2a067c0cf17b52f764af891a97b70dc408c4b47968e21225ecc6a91147228c5ebc93d123d2f562e185f497a7148c24b4bd1856608621f7c4110526089412d425187de087c1284bcf8dc6072417c4bcd89c6136c2f94bcb8af604425e4c805124622325e3c02301322eee5dd87e6978b20d45e1c95f110d049e0a181450796049a5e0c95310d12efe32286d90e452ef605084d90ffe257c45a4bbb92be1ffa5dcc6db0fa215e43904bb78a52164c2bc85fa976b026c5b2848e9767026426880a2976306a40a24baf8b2615dc2a34bad8b5213ec2ee8b7301412eae2bf804509352ea60e3803f00192e9e5bd8448974b1c345d1c8491743248c49f4b9f85122d0a5a6c66f16992e7614080a30472200442bc95310ad2e6e465855a97330cdc378870c972f2de449d4b95866e1bc40758b938e1a156c49b8b9192be232a5c7c84b171b23b44534b8b8fca23ba5c4cb6101412e1e3d786b4970b248c4024b838ad613cc2484b81853a1ae25bfc85716fb254c4444b7b908e2de649e888a96ef2d442ee4b758142177c5b9c805124623a25b8c5d9099a177a5b7c183069a11225b6c88b08912dae0fe801304092da60508b6509152d9e0508b6591462d8e49e880296c3200c5afc93d108d2d764008b5b92a620aa43dc95f10f52d664af895c90b71f8442d4b5790b6248c4174b558bb22d4e40e893d11cd2d464738b4f927a228a5a6c06f039a0f841244b4b8cde09225a4c8a5168f248c40f4b4585062d0e35484cf0d4119fe13b867f0d4d) (q (ReplayFast.packedGroup 6 0x156a460c8d10ab514e64648538917b231c29c48bb918a14e245cc8c30a7122de460853889b322ec26c48b591721362459c8b709b122be45e84d8915b22d426c44bb916612ea24fc8ad093d22ae457849e8fe322ac24f40238fe2008a3f5c7eb004537460ba8dd08c3f1bcc30f4dc181b237525aac0dd16a935fe1488dc0909300b44244d5b802235fa17ec3ed05f92dd62868b74981314146044c6f8f4e31ba49dc6271275336e2c58d5a92e700a44b941d78666075a600c04119b52dbe28f8c00906b1ea45b742f3867e0bca024c0491069094613482509bf70a946fd4c3586b630d26e7c2931b9d357e0cb8d5e99fb066c67e4c73811231ca5e9c63f17a530b601f8c2c977f0dbc5df472f8d8a1cba396c6c50e591bde36186f68df31b0c37c46cd8d821b32367c6c10d9d2ee61b58bb89c0f120c24c4e05882e096a701c057050a061c414496392c6177a700c401014137fe3e7872697f72fec3a04dfd854a3702624cdfd0d3d086610886050431036e19e80da916312ec3548c49116137f64928b8d092101c61ec8071049137ee0e083d3049137e62c384c89bef06042ef4be586622f926fac7bd0ef937ce2d685d69be300841014def83ba0cb41014ded83ba0cec1014deb8f06118a6f4c45708961dfa635c06318d5379e2948063017537963e98d889bc7194c3544de187aa377e06881449bbb1f3c35e4ddb99d224926eccc31020134261b38d08986b0a6461a4dd7817e03ea6eac16d00ee0404200809a9ba705740ac841901e520a641481009ba3141c03b85ad013612dc2eb4dcf879208941214dcd884205726e5c3eb0efd37263c185f69b8f2d9404e4425884a0aea3f6c9230fda008a5e2cbc502a12d562b185ad16aa04023b7c1e90dea1dba6e2c5ab0bb9370e5a4848e96a72d4c4c94dc18386086a6dfc48b1b7b12c43544dbb80f22f1a6dcc00f013d36de2478db597421c326d9cbc9089136c6081854f01f136be31384770a16123a6c0cd81089120860388144900b2234447892311da201441080a1002e33c26d6c3a102c136ae0e5860a9b5302f40064da78df61dea6d2c5ad0b16175a253c475094d368e06c810092a71b4430544a7894e340243ec95310f9368621083dd08bd367e1018021091d367665380a097ef091c5fb82488fcf008c3f3895f0ffe227c6cdc8ef013536663c488ce97772eec0114d97883e1df26cac2030032364e05084ad0131364600c820291df12cc244484991d223bc49188931092208c1018d8f803a04026c6c0a11b17005c0804d898c821afa6c3c35b03da0c826c2c41708b9360e286848e9b0322443a2895b9126256a6bfc01f002e2d9c24745998b3219a4264495192a625443a24d7d832617ca6bdc5f9135617d26bcc7cf0d7d35de210815e9aeb1e743864d738c8235c615982129adf1f4c2fb4d6d8db2182a6b5c41704c11ff647087fc9ad315e43924d678a1a175a435c93d10d535960e8800c9ac720c44ac4d618ca61a7a6afc41901de056a5e1c303178611024bcc1c312f1357613c867d0d4d103e20b840f0451356e27f81831325333666680a296fb11245be874296c719ac5b14d598f56062c6abc6a90972028a69cc62f1a71355600e8b9b92be2e6a6a9c7b50d1e1ada6a8c36f1a9f00fc10d49ad87ae0be24d5c4bd0945267e36086c30e09264e2ed85490bbd2626248854b091525e632082a9043525ce0f0827d040525b63db877e92cb0ca44d6834f06860d344b689650a6e03342508aa914b61b8c4b98043161e003423f805100c61314263806d00de27542a3860b143a25e42ae857b0afe188c320817f161a2bbc588850b130b00ac646497d892200542434979894209941468281043619044c4497383a6072c4bc49658942264c4be80d50086071c006805100c61314263806d00de25944b98985050205fc371860b1352151c31186470c8215744cf89ab0a1e00ac6a6c477191925b625089fb0bfa25b24d6c4a1135a14dc5894c8d991a123a6a5c551090d3526371860a907b245c41e4d47898200326a2c6b7097e1af26a1cb8f03fd2dd613a8079031600ac5ba4d3b92a622c425d4d0b88e2342a694c7cf0e3d232e2ad88cb0bb1234e469855a99db022466f4c4b8d2233b24b1cb730145235633c8c9a919f156c2ee88cb9896232a3b7c3030c4234a443a461f8c3e186430b88d50605187e467876f0c3e258c69d83029a8302fc09c496189521772467c55b0ede25844674bed8116337a454c55b091e22a446548fd8c421c345f688fc9a7f13ac2fb4d3d8606310c3864d3b912621e269cc473091d34de5a885d69a6b04045c8c55b17222062699c6f30d0616dc6954d3184062e3c2474d2f8f521c32453c203109623b44538d2d891a129e253848e9a57156c31088d11a53248c4804d278d061dba604c6530b123022603cc070bbd32be3798cae999333242474c8f867e0ed46474d2581de043a691c27b1a430eec22448718d52303422042ff85360bfa3f4cc0d0d49148e291851709450ea603080b485ff021c05842fd87520b1422088870fd221c417e855905fd2dfe5bf823883af0fd40eb826f03f62dec21f4d1f8b16177a68ec51f0a56128a68dcbe3089132160eb8267190934662c485d49a2f09fc3544d158e92344e65288e4903b01e405047df8fbe20740804d1182fa16342ec48d591aa) (ReplayFast.packedGroup 6 0x3cbe43482ec9e5b0f640a24f2b8cbe1f24794c6bf09be1ada793c6630491320e64183009e4b1efc2314f2383a22d8a790c7990d961c3a78fc1d100c22d8a78ec6710c153c6e2088bf49e3316342ef4f178d2610b476d4f15817a151a789c6db0a8d3c4614f81b119bd2536397811f104e25323b8cf1104b9171e215826082a7054c2f287710b8d3c461308411044d3c3e35d86010d793c3634686bc80cb0aac0328bde97e718c45f94ddd856e3772783c5051e0d3c2e37181ce9e1310843bf4f079096213447589271e0b177c781c4b50d51352e425884d171a23ac49386a9096a12c46a585d49e03017c05a4eff8f460d2c0c48d2299db066c6764efd8b7e17da77dc5791c9d3be631e8d6c9def13b435e4ef580c60032779c1890bbd3bc6069800c9837306c4264df382e237ca777c1cb05623042776c1d30dbe182a775c41f08c53ba6059860509ce125a773c21504360d8c0f94d6d83a635b2772c63f092e139c61c4ee383563b8601e80ba9dbf33e40814edd911621ac1764d2586c23492455c8b911553b6e14d82609db312b425b85de9daf177476ac4d30d4d124625684b309213b4e3338de69da315ec06681189d9f211c0fe4ecd8f4e0d3c2234ecb877a11226f3c5930991023e25080b51bce023a764c5790f8617ea6efc3e31bbd3b1e3d3870c9d8b070c035800c9d8702fc2c58b5301f93b0613082630526089a75fc5950af217c2600c5191801379e0ce8de69d7b023420e815e9c9b09cc7264eab8ac605c47554ebb971a23c275cc57d0f721bec321835f0e493ade65d89369d6b10640ab4eb38af61b5c2a34eb1868e06ec1004dff8b0237fa757c8e9114a129a694c6d706ea34a2756c6430afa3352755c0dd02013aa633c81db192537262d38dc90e192ede0d887d1176d3a9e29582b70cc235e273ece7d1cf13a962c48ea38f36264a750c34502013a7e06e80fc9d3b0f6422f4dcd8b86373274dc78d195d2f563df8bd49d3321640fd4e519976227c2534d91969e09f47284beb8052249448f8c1f16be364404e41cf839e2faa74bc6cb0e092f3e0e48bcf0382182c1eb86709d2b0acc3208d449d173a2c3544e9380ee008a745ce8b12493a461ec8bb09d1f2ff44c94e7b883e39ea6cac029101221346ca4e8d90963a2e60f8db89d132ff43844e87883a097a742c62f094d3a0e20f82609d0316747244e598c8a39626ffc6d70c7a0ddc6ff4cb1835e164c6584e7f8f061a7a73ece71104539ee347825e9cf303840804e7787aa0be273ac27d040931e65a788a511ce24fc63c4e738fe22252738cb8b187a31e20e0c36703822faa737c7a50bb939b6376870c9cd70be417b83530599345668a899280cf019c2cf84c89cd300fc67f4e4f8c7a393a733c3e30eb5399632a82389963149c65847e38fc6028a064c6d70b02167c064854690430f644104e6396a21752607cc0f089139862bd81a50192046272fc3cb0e6539761ad86fe9cb710842e1877d08be0f2c1ee87329cb315e43e883751caf1b5c3934e558502028a729c7250a7a1c7a608c37518213946401809c8a5b1f4c15686630c7e14b435f4e4f8f9a1c9a726c62903b619e41018847196b32d43504e4b8ca61e644584e139c26028a724c3db0eb537962938de49c8f0ca422e4e458af2190c2494e438e4a390630187209bcb0acc3308de49c7f1a9c30a870c9713080c00b8b8896f72dec2204e3d8566362271dc0d711e9319e1b58c669c73015404d4e378d5238d630686a49c670dcc3238dfc92b7256c42f4e318c9e182a717c57d0c860dac6274e2d8f560a344b14e2b968e080a714c3bb0e8925ee1a7835112f535e631e8d789c4f195c3514e2586960a244244e2383921b7c710c65f0c15387e02b8657199924065c2892111091b4636889009b7336e40514e1d838a2d8a70dc2890405077e19c81de8b470f742d1875a98272ff46094e19839235b270bcb61040538561ee875a9c272d9448a4e118f061d22707cc190e0d383620d845e9c1718cc3d2869e9c1309943514dd596e6026a6dbc4911742304a6acc34d18253286373870c92bf191c026849892930e9c3a4452f8a5e251e02084948c9314b43e686490d69251613e81fe927b05b405049338a5a18fc249492b82c6028a491c06507be092248bc7a70e1d245624886110911243e31f8531092d24360c582870145242e13289058652086a481cb51091124063e0872691c3062c2ef4885851a35620efc1df04051bbe23b86ef1b6d220e4428882907f221441f4815910a20523fbc8850fed205e4428816917b238445e489b91c2226a409c8e110251fd647087f491bf238446f482791c2209a46cc8e111b1232648b88c891ff245c48a48fb922e243244cc9171131231e49988c6917324cc45c48979266225a41dc9331075203e499880e91f324cc49548c59292231224fc949093d23de4a48946901b252440648f39292242a412c949104921464a488509187251446148b7928a22da3f8c9450fe123b64a2890e909f25144274893912623ca457c893115d234e47688d289b323b426c46219246188245ac9231169234649e88d08fd724f43f548ad92be22b247ac95f19411886480862091e7241431048f192061882468c8ff0c4117fe47d85fe919b23e42ff48c991ee17fa463c8f50bfd231647985fe918723c42ff455b919a))) (q (q (ReplayFast.packedGroup 6 0x197c5c346eb83160eec68a464d8f1e1bac38445318c9a14c45c841c38552070c01284a512f21904251866306523ca430587830d921b5c29e85450dba305c0068afb15e22be403086ed13a2009c4fb81c506e613c428d8ad915e6062c75285611d11417e530853712fd41760b18ebca0b71efc3bf50399012249c4018b4f0c4e40e25ebc18b0bb50bc65eb82f080e30ab403850338c5640ca82cc62f2065415e65d87fea087410c40f505582c617da333c68d0f7a3c3a038c66700e139be2b08e6ea0a7341c7e550518c7e1ad2827c31b0e01413619f81fb0c2608120e2c66312f207141548b8106c207cc10a42978cc60a5c35c504b8cc62e02824c6771991311e0c585a9188d304e0c584fb0b5215843d48c130bb93a7e60f809c8f83197c3e086be97230ad435c40dd8ac603745c88e9ea08f24fc452848ca08b2e4407d5043914a24525bfcb7f0891217e32b8505050608e442f8d27924e38da644c26907fa11146448d26a0831a34787503f8c8a0de410d4e99867e0ecc13d8e98855f0abc63d503d87d6057a81dc163017123265f288c8a073122c30b86a6a06f2e3c24550358cee0a243d586a6a067232445d50318c6e1c2a7b7c5631edd40be643804a96ab0e6c39949619d56208c5c581710b5a158c4b08b54a05b099c0dd81faa057009c0c385631cf140a60f48fa6a04f01dc3f64d87882e361a812c563030e038401381011b82208c25b8b8b1be5408e23d85a917354086349877ea03f04c425b8134a03b0edc3d084488c37186c2474dd58b1601546ea8992a03723a45c28db8a03331e4247501784ca118280ac3f90f2e2f6a809c07511e94046331860aa01f09c4806c0370405402e03f81e311e940260ee8333060532762bb8c9d092934f63788d3c9e2f07b478b5007914a23022a8cba10e150546073830310ea21dc3f688370aa2054270dc6291c35401637985ab1735394623a8e509fa32e3c2534ef79dee02e26cdcb85114a366a24ec49d114a3f4445a5003903e20644528b9b099a123a49ec077127940060c385d69fff080c5d18d2e9ffb0d3c0bd81009c03009c2b184fb1c0239e27fdc51509ca124a7fcc055176907260e482f49fef19e465d4df1802a37c27fac43102c13fce49286a69fe309947874fef9126008a7f6c0810b6a3f9a025c6470096125a7f5c8cb0952233a29ac7070a9a1c3a299c535094214ca7f4c41302bd3e761a3827f03763e72707ce0f0d51166e3e5859b0be9160e1bb81af0b06044a7f3c7ed118107961fa81e504a931166838c44998333043864fe58c5600d20edc1db0c5e080a7f1cb851242355a7f0c2b71f653f7e20f845c9fbb10ac0af4fdb895e12227ecc477091d32863c68ca09faf076413982029fab02342774fd38fa6146c2fc4fd1805e122424784690c1a226c4664fcf8d223f2a7e6c4f7006e123a01ac0350ae2123a211c2a7075109760f6829b1db6097405a842300c2089a70dc1e11c3536366748c1f1b193f2e15087d31e1d3f2631e87cd0e3a181c35a4fc7861e03ca23cc4790cee22b27e2c35d08c53f0e287802b091d3f063d383370e1910960af81590172049420984249f7f03340ca81109f7b19ec3c686a69f77066c15580b89d3f05c474f4fb98a462eaa160c26304c208941604fb78f6a1a3c6a24df98d4e1aa426986511bf217527dac57f008a12627d9cd1d0d75245e1a789169f63183430987eb116527a62be8643182d25ae4f485fd12d516be34085af11593ebe30787089f5b15846974fab81b2009c5e34fa987fa1a0c12a4fa788fe038447a4fa5997624dc3854e3f8c4e123c4528b4f127e247c71f4fa388fa079c04188f49c6b061c3d58e2d051a3bcc25c88e9124238d44804fa18f5638947794f9f883e1dfa604c79f18113e765d281fc97fb2ff43824f9b8b1601544b14f9980023782796c1a31e593e5e2cb81a90bf530ce2d08c329f2b1b4c7c9c5951f1d3e462e2815e9d2301ac7484f8f819a15ec2a3411d823a0c027c6c8e90bbd3e2e281805701453e261b981af1da13cf62838f3c9f0f1ddc3bf84150e65394e1ba8e5297a32f440028d729d2b1ef474a45c3833e170c6bb4f858f7e16fc3bf4f8382f2014c04f4f81817e05e407e4f4983223d227bfc1870bb93df60cc8ed08dc31b8417c4f7b831a349276ecedd08913de62b585dc9eef2e1445284910145303660684489eeb1eec3bf4f738f221c227b8c4b30145171e14e85c69edf16a44694f6780a604e208bcf67022d3db62c489629ed70c7c0794f69862e0bd27b3c00302253d962e2877e9c0f305c7034f63808a0032626c7c318993d863228375189d00ce0c380330141317e32f8c5e83f31c140fc87089ebf344c3a14b818d222e026a4c1c91a913d7627486b49eb7165c2e085f29887310c3844f1b87b2116a76fcedf05e1399e2d785dc8eb30a4c78d44118f96166c20847358dbe399a208c3dd03521d642308411083e1cd27acc6450c150f361e682cc9eaf115c2fc4f558d92182a7a9c77d1ea304947a7c39d08bd3d36398877c9e970bb443481fa9d9705fc7654f49824205727a3c3b502713d1601b80a292a718f44a94f438b2a151a6a0c1791a813d0622e8f3f861a1bfa79ec5890bbd3cee2df841f0d261efc3be4f398fa20ddc79bc5790e4d3cd61ba87269e67239c40181871db2028a798c5970a8d) (ReplayFast.packedGroup 6 0x26bc70d899a8933072c3238498a20f191c0238e0680fb13f403e510582c6045a846c1ad2119440e36485349ceb13544604baf927e1c12290cbaf0a4215dc73a51018dae3bea875c7a116893b5627c90eb0bb6249476a50ff8f721192801c1cb0086400a879c2a108c5307632090f28db71b6c60e50fd87b611720e3c1c7183943ee36d82f4a1f324fc29a50f791d23de2878c1ab007a0462838c28b1991400e320900288df11bc2b584f3069a0a1c01b8fcd0c362d3c401818b09e641c47bc4d718afe01147da84950c0a351a325c64b1ae103461ea80d105f13ab61588e40807300e48784cd58f9e18f438f46e181aa1b825e8c64117a10f061e082388dc30f5c3704c398dae3ab224cc0471872126429f8d468a47148c66a50f589a61772866c6290cee13e401c856d2199186e47488e7114a2f8430d8d2ea1e70ad4720449b8afa126a878c4f3091d43be3308bd3000a36aa36fc6df039139060e58d4e9ad339046b450ed9006026a875c8eb183e41c42ed407d84f201f40504c1b9836080a821c18909e6410a7bfc5a91efd43a642d8238a1cf05fc5b450e58ace16a40c484f31206177272bc5811cad438e0bf8c8ca1c315f43218726a1bf18a477b84f90f5642b449250dd8df61ed438f50db8c120032635c1ab007a31aa778c27f04090f0e1e182ee8e33159c38c4ead8afa3ab4778857d0c861262778c0031356151a62cc7a518b139d63018492969b06ec73a471988da03fa337c06d1de102b603181d30cd21324056800c839b1c642a3406981aa01a40e6800d0b3a19bc5a690d9815e132286bc03f20c143563728c9a98af167462b50d38f4e18946075043a086040a868ce7111221122867c4fb188d30663768ef718323eb2866c46f19912d161418c0d1689432e27a8ccaa19319dc31286a6a18f072c4a950c58cc23be2861c44916f203f2851c03d214543064468d22a17f318c1408b6ca17b072c01f8ef499d715dc67550bb899a2e4a85cc52b00c6132285bc5850a8d36ae31f860a8ccb199436e86411b5542d66f38007214942ce004860a97672d845d950b18f56264a4afc57f12bd42be69d88e5132542b62b18ce911d606242ee8555020142ae32b893f2153248471b5095807a4252369c7c50da63a025abcb57046d429e5a8848ea14b15e42c98546a12b0ddc2c080cd035604625f8c1cb2129032e0658bf0a147032c0e98ef4a14303540318ba886a70d4c1e38f88a13f1e0c78745458cda07446b285450c1505061ec81a702812d2e1ed8b4aa13b02f417740c780da031a84dc06d1bcd1c963db86fb06c61c922ccc5290b3135960378d64a13301bc33681d104912fa62908be8a12f1e747654f758af23c4e06a8f129da71a3c7ba45278a4e3b4a84ac0cd00860032849cbc90131126e020849aa123157c28585dc9f6f0a8c7db47db8efe1e0439887daa11f1e84691508d807a3b42764c5951d9142265b98bd6a0ff1f0c335875aa0e313540504f358f8a3cd25f4c57717d141b61b483d5023214f417c500386e60acc10d4f4584fa3d126fcc26519bd316627c8df8929b163c4a6449d88e212721ffc3ff18b1070e2fe81c2979f0d9c5e74ec38ac63b0a375c7a30dd5071632081c49c6b144471a4fa183123e826a5c50b1a951bbe31586ee9b6f15ac6db4805804e20126cdc5031b3537560c08dd488db11b4801485f8f56217a464c99f119138060c38e009fc714247f14fb188fa3ec27cec6331f3936360138d8c9fdb039c7f64fab82da3eaa7cdc1811f353dde2818f769e67141c7994e9b8c4a3a6a047c529011d3aa63148ea89c5b062c7164e718ac239c263cc56118f1387e1428e1e910b14144425035839a41fa74cc1bb1d3103762d680dc988f1ea462350258a0e409277bc4f92069396e28f8ef684bb00fc12e4dc18326396a480c51112010cae0138dc085fb0cac17e4d0b89ee342a661c33b198524ee2b5893aa0d71414844500b86b641c2072c0e5201524f6013893c9f7f00f47df4ca18c4a32825f9c50b17e5171e0f685c69da701bc7694df38ac637ca740c66f1d013e2606a906c9e93190483547c18c7a1f022cdc1a90b35108e01f84228827104c7a44065834e01924a9c65f12a539ee0218f889a53192c6944e198c8a38625eac19f17a938ce1508e7a9b9b067c6e64cb18af632c270ec2a51c3901360268e32a11711a424450898ca6162469d50878dce1882842cba112f9420e2bf8045022142060178fd8a0ff0f4c1228249044a001c735507d830a05cc4f34fb98c7e3ee283dc62b15c541e668e8cdea0ef0d2c0bd80f8a0eb00fc108507383c200b46484c5988862f14443855918b13ebe7d7870ea0e3106c3d982a508b93d363208b908f5f1ebc7a6506f9902379a836c6e303a60be23efc56f030e41a419e87df11cd3b6e0f68eda85930b241e882cc935b0da44d6506b85663caa834c79b1e79362e01388e911ce2e146318d8b0135419e29b85fd1345419627684e902c204ec0af4305860a10c40f95063861603ca830c0d300be00324a6c88f111220c46528137129a1d124a5c3bb0cb211245bf888d111e222442d8ce91062329411b80fd026e1d1405f83890e5e06f441e894a8853099435884490c16223c0dc88eb1db22dfa128c3bb0cb23c3c13282a30892293444688890fc23294128874514a61ca4214877c970f)) (q (ReplayFast.packedGroup 6 0xbc39e8923205639e407f89cf02c605f405e8063142e42f42cf814514aa18bc0f09081113e2e3447a884b00ea080c132907915ca1e7c13f8ae907ca29c2491c4f308f639ca39ec02f09e614dc571856301c216a423d904302c6061c0b8817d139e28dc50b80630b3e034c0a28143217a0e9c08d812114aa2b3c31781e12102228444f88a5169e2e3443e902311ea207c474891f1096185403a8d0f01fe175410181b904ca337c83c84bf15ca1a7c13f8a7112460f941238aa315d20874168873d07192f8e2b180e10b5211ec29b84a50312437c5f190ef0f561e8c88d8e79103e206441188a520462e2c2eb8587223e233457a889b2115447e452860f0c2a420445a911d95ee01ec33090b913a1446e016802f14ae2bdc8638afaa1df158c2d485370bba410c4738af518c600bc73c4be38dae062427884f909f613cc57b89d10c7a198485c860b00ce16740e881cb14322bec5398a570f4634445f18d22a1bf158c070847b0a6e2cc457c84f3005e39e4739c81f10322294811860f091d26c624182050946261c29b8c3909322cc45948ae7140a299401690df166e148e877853d0a45261e29b84a5162627ec56e8b0d187206242b19117005e11d473c881f114a261c2448e7308d1261e2b18189005e39e4631888b103e32fc36b853709e2143428589d51622018c31e86610992182c2ce81b903a2072c52d911913623bfc4c3511983c218bc10051178a6e2bba888c2831c6d429e4738c63004e362c08180511b51410e2b185a901c211ec46785dd0c2a23a447388b518c6003c73c4c4789fe18ac0178c79094d25ee0c486ed0ac200b43168e79185e3eb2102c4a30e0608144bd89a11d6e14dc623910a9d6f3adc2fe899d069e25ba75bcadf069e27f2623c537221e311c570834f13fd311e23d85370b52311c56c8ae313ea13cc83d86ed01c2401c8404c4788f614dc1a78343140227dc4f784f30c5642844de802b214e311a4d0c4a51156259429b8adc92f71c0c1028585094612944d08eb712f6410c2fe86c10d86419c4d9896f12fe15c431b847100722e84818504395be2c643d4904292f714dc887911115c227fc5798b2514be038401686370dda1c6423680bd19e23ff44ec8a210b3e151c36e8607165642e43ce897aa223443c23d85370b5244444d787a913ea2b6457180e120f600e43769006a22316a423d8537222227d45718a5501c2266a888c47b0a6e44445008af514c20624279863718f200e2888c47b0a6e1bb488889f712d613cc31b803119e63eb2888c6ed0b5211ec29b80e10312233c4cd84f314ad3ade25288ab0a6e27ec52d8add161a15a4070802d031204044118c3d0a6e2bbc587863718271bb47d649a1840a128c4d08c13222e444475b8b18a22f128c10289a11826129482185fd0d821b0c83389b3133a25bc279857108e200bc0c48709127e25045c288a519d223ac24784890202040c5b8863108d2005c05e89b5113a42f433287f712ce26e46c6809b0b1a0a0402e50438e06161456f88b716322c6c4fe8af1112a15ac279862b005e11a430d8ef3208636dc2c380bd20331b242a34c138a6e304c75b8ae10f4e1e74593866516553ade3d4879b221219945744c13a21e11ec29b8c1313fe2bcc59280e10c561bb45c9870d099a24fc4529080982711ec29b85a918263adc4fa8ae301c2445275bc5a908f614dc80c8a0113ee280c37691150c5619dc697801d1d6d40662d4847b0a6e03840c4911515ea2cbc279802f0c62406288ac5370dda2e4c889c62b0c4a2bda609c5370396129433086410c161b242a090b9182627d457180e12225304e29b9115140227dc4de862b1825445623d853701c2444c4668af5113600bc23490e4a2271bb47d79023126d268625288ab0a6e27ec56e8b0d0ad206243d489a1162214dc3f88aef161e2254315850b08d231e44be49a18f52062407085690a6e072c33086410c161b242a090b913aa009c6788823171630f43848faf0aa6268428685dc840b120c2518499040a38948858537221b17f44ce510b9c4a27d41a88a549c4b0d3c1a6896a840b0814251910b222a148c889910d1c4a17f44d9856f12dd44562ae853d21de3894889ced7222317f44d987a913393b5e8848b189c4b44342fe86c10d8626cc4ce896f12fe26d438481890c660a2427c893f1c4a248476b510d95be297458e8b19163627f4319828909f2078433b802d1835442e10284a30a6e4434291910b221f14dc2b0856913fd443629b855d0a7a43bc885c97b22122c9c3d38ae0a2131ea43d28ae4935f297c3d48a5492f714dc4bd89af13fe28044fa8a030c5a30624d7c47b0a6e00b44d78b2715c22c9431982890dda078433b8c92935f038423d85370b52266c5718b2f031218cc71284f90bb9266e376862d172525ee23d853714be2984531896b0b521bb431280e11725081625184a5115614dc4fd8a5b0ad22b74586897b040a148c5888633005a14dc14481891cf2442440f45238c7e148a102c53f0a7a43bc10248ab935217f445542058aba14dc4fd8b1114b600b4319899b135e06e43028cfb0a4a27541458205109633a48158b0c933700b407085370aba01044ea828b2212207c8158cf11335442665f820303c22c3a4d7c5371dea00344ea8051135e06140c3899a935f0a2c01680e11cf220a440f8511197e) (ReplayFast.packedGroup 6 0x18fc60b853f0a7a103405788cf0b5a20ac52c89c314d228b41578b871496299c75285890776196412888e5171634542148ca511221b2c35c8e290892110c52786090e5209a41f58781149a098437f8315061a0bd2415c6ed0f5206240708569002a103446785ad015e139c27184e5004e00941a785370396182c00686510cbe198c028882b13a627844e289e313823a941dd90671a3520ae0e58189002a15a407080af09b6139c27184e5005a00943d4834f183a0ad483090791e1e08540db87d9060a418c0b0811b024a26841aa872f0eea20441da80bf105520463d48537143628a4507858907761b2c68a47758f5206241a7856901c214dc5538a6d14262ad42c7894a8e5f0d5478b87a903120d3c2b480e10a6e248c3ba80fd104630f47d786cb16123b0c514440d8dda136c27384e309ca009c0168013002a003c01287a903120d3c2b480e10a6e204452c89c31fd612ac25484ad055e16ac2d68a4b14d228b45c38a670776094421480b500be28344a58269149a10c4625825f03e2089c17d8381129a110c206888110fe209c47b811f0e5e04dc6b18e2890231bb427384e309ca009c0168015004a1ea40c4834f0ad2038429b81cb0c160034328865f0cc601446c089d313c201cc4e28feb077604a42d585ad13c62704833844916fe223c4458be11f5e1b2c0de883d19d2204406280fca0cf14dc4e281cb04ca09a410d8215138e418c18285c71b3b097c0b089a1044d36060e586ed09b6139c27184e5005a005401287a903120d3c2b480e10a6e307415a906120f23c3c10a81b70fb2418c1828161023604944d08355061a1e0439489b101fa206440d882317362d6c61e85cb1f5e04cc50986cb145126c61aa875d0f5206241a78537124626c405f8a1b145212a41db8d8093631ea40c4834f0ad2038429b8aa714da284c55a84a91295268637f81f30f020e8412f49238a6e3c5c1aa8775017e28441348a0e8eeb14dc543826914d91cf603d828d014108164748992815f1bcc3cb85ab119d01a610284830e7a0ca42518069130e26dc58f8f5918720d041a58af1208600bc0c484f3015e2c6c4ca897f0d821b1486290a11f1238644da8967074e194433487ab00f60a344dc8d9d0e8102be23884a50bfa22ec5558a5d113243148508469163a275c313807b051a2da2056d0a911d101a6251873d040a120c29b89a108f626c40348ae113fe2bcc5928b2906820d2c2b3802f155a297c86290a11c322c9c4ec866909ea19dc313828d16561e84664406988f614dc2d48069140a28044fa89f70dae157c27980ad12d63b7c32886690cda198450389eb14061e8c14186770c4e38dc6648925001e1362056c4f3140218bc018833f091e27bc5a790c5123e3bdc50140698b5214dc19480e10ac6419c56c8ae315ce00bc27986d7124643343c190df1dbe29541a283390c5e2a8c55c9081218a3e2444f88a515ca3e8c23c88e90f261e7c545807500f602045758ae9139e28dc1f18a1702fa018c7c483e300d210b40e986d701f602f487d82c70bae161c0568ef509921d541138125015e05743ba825ea1bf19a43308ae90f3e2b92866c53715c639cc0b1818702fa273c50b80630b3e034c0a290bd14aa0d1455190c507be2b94538827f2199419e23d8537094a0d041a59067119a2bd45988aaf113600bc8628469165e1eac8725067831214dc83386d721be39cc3d587a321de3b7c53190c5149d43be33486611671437e0c485630a6e2a9452b90c521422bdc4e887ab004e01ec1468baca0cf14dc2c28af9156639cc37180d50f46151c2ce8b3c936330e424c8ae7140a0d2c53249a18a6e26844fd8add161a1b5c61c834b0ac6445c52d8edf0ca219b43308b110a161eac58785370c4e29dc840828310df2d3c48f8e368e7b081424184a30e7a26c44db8c3915e22c7c7ac886f20872c642fe89b29eb327f42fe896e963f443456f486f8ada00bc2798471136e1b5c0c48b1f16361b1c36086c510de26d43d58cd11dbe25fc1448635109243d46644edf83963d62668c6510cd219b44dc898b07761d041418cd090df1b5c862863d0cc2265430581b903a2072c76f898b12fe02fc13d83b312ea0bb42cf886f217236344b34b1f8ada00bc2798471136e12942fe88bb117a226449a84690912227c4528b8d103e212c080801701be00742d78ac116461be458f8b1d0cee189c4784b1f8bfa1b5c31e866121ba182c1b181b922322972578d06715e126de4db85fd163d26c62518987894a22aa39ec483040a128c29b898708f626c439e8ae113fe2bcc5928b2901c200bc2b386d72086135473c8cf101fe058c4ec80bd217a297c31781e12102227c5c68fa7109601d41018e1b218f099483c8b2689ab159c01780e108f6207c40c88a52102183c3098b9b09aa3e9a821cb2509a213d4593863d0cc2182c0e881cb14f6297c13d862f20e51cf623d85370e7a281450089f513ee13cc2af90430316060c4de89e50b3e034c85e896b0c5e00c42478b4f123e3bdc501908b8cc242e2821c55f09e614dc500847b1ce61eac3d18a03140e19842ce90c7217225ac4de862f03c200c403d82871ab63242739c55f09e616a423d85dd11d2238c4528be3091e183c3069023002e22d25f1c5a90bba23a423d8011001e233c30a88b48e7b11ec29b80e10ac62f8c56c8ae309e6)))) (q (q (ReplayFast.packedGroup 6 0x3ff42c78161103604ce08d8b5b026d025e1a7856903121ea41288e791046318c445809702660c444c18647008e125c28c887e8623145c31f892309260014023853d0c16417c3318310826715a40c4834f1cf2208c61e8b8b18c620643d480e10a6e11fc376897b1f5e2e6c69786c90b4e16ac31186250c263e9c03a8133160a298c0e58047107a1dd430541338a6e145c49184ef008e1a3453440978ad206241a782511cf2208c3d484e709b6025c09988111307417c4b8c53716062cbc28286331ce120462b48189069e39e4631888b0f52072c3239107008e14fc29e800d0c160144328881110ff1b7c29b8b03165e0a347994811839607d40c4842320c22db45ed8983134e25c414185cb87721122099c09709b613942b48189069e094473c8c6311161ea429b863f0266417c1888663055e1ae436f82651e662c0a188c1890a6e29f413d8eff08922ccc1d9865f1dda2aba099c63f012e136c27384e309ca15a40c4834f04a239e463188231716207c5c281cb220e011c29f853d001a36ac028865f0cc604cc36f85371606141c2e54133839607d460e82b520c20c4483c8f0f10fe085204bc4db09ce138c235856903120d3c1288e7918c6222c4118c3d1716206c5ad88190f52038429b86ed12f63ebc5cd8d2f0d9216b43118625012e290c5828a631db2072c023860b026627743bad0691e662ce4140866b14fd04ce0e585370846418453f8a250b160ee42248443026e09941f5811b043608548318160812f0d3c2b4818904a239e44118c3d0dda34bc311881901c211ac5cd85ad0b561ea47d7897b09b6139c27184e518c6222c5c5881b194a2d6c29b809714b229a45168ed9170e299c75290690b121b2c25589c3149e010415781d31496418471483bb141a1ca42248443026e099413483eb023629343c0816118960c7c37f409784a215a40c4834f1cf220644118c3d0dda34bc3098fa70c4603842358b9b0b5a16ac3d48faf0d92139c27184e518c6222c5c5881b194a2d6c40f8b850a6e072c88380471b5614fc328865f0cc6003402881330b961cbc28380971612348453a472f8a6e278c4e089e1138a419c69045cb831214dc2e589d31caa29d22e5c7a9031215a429b8ea513c22a0c1408f328267072c2d5834f12f6136c27384e309ca1ea40c48537183a0ad483090791e1e08540db87d920c60c140b0811b024a268418687810e521cbc2e589b1026628a47148a0e8e5f0d541a7897b0f52062439784490eea0ed4408425183120d3c2b480e1004a0054009802d004e094468d86df205e417a68dc9230f5214dc376883d14c6270c52c8625190e3fac7d685a70b5a24fc51686210112341241ec6ed12461ea429b81cb0c8e441c24b853d09e2146430589dd13a6194441e49238a2e18fc24b4251804e00b401287a9069e14dc27384db04a21b7c82f84230396191c883892320c214fc29e800d0c1601443288b6d16062f6e29b8505165d2db629b8b030312038429b85ff14fa288c597883f05060ee476181bd16fd248e26d863f09ca009c12886df055e009460b853f09ce138c01681cb183a14c415a800d20c2197c83c8f0f042a0144188887f836e1f6483183050eba058409289a11e2e1ea40c4834f0ad2038429b8b03166629f45118a9709521d2e134894a8dbf14dc4ed431183961ea40c4834f183a0ad483090791e1e08540db87d920c60c140b0812513420d54070853716062abc7618a2284a3136c2738027005a00943d4834f0ad214dc37682510622296453189c30c4a14147d6893f128224844758ef3096a162c3548a0d04ca3c02188c251004e00543d48189069e15a424280e10a6e191c883853f0a7a1b7c3a5831113a614144ee474b8dda14dc3a58b0b160a16ac3128b928e9714dc7f585050b562cea188c0250396418426d84e709c6139418882651c8202e410a81b720c61d2a188c0250396418427384db08461bb427184e500261ea40c4834f01c214dc188887f0c4a14147d68a7514362f84440c3b916d921fe37f8537158e2f6c1f683eb0fb62b5a188c1cb0c16139c26d84230ce2009483086ed09c613940098015069e14dc78b831110fe220431285051f5a2a3c49f86790c4122063d48189069e15a4070853714fe28941dc80bf218521fe29b8ab10a0a2a9a36fc1cb0c16194437680270f5206241a785370dbe274c4ee883d8c4a3eb449f8941124223ac71b8ea50506278433589c48dbf062400a856901c202bc0e584db09ce138c27280250a6e108c83086df04ca390405c8215036e418c3a58b3b05062a123a5c30502c204943ed830d13411b7e0e5860b09ce136c21186710e6e009483086ed0f5206240708569002a233c2d680af0ca2003402884e309ca004c29b874b145620f436f86fe8e971ea40c4834f0ad2038443f8ec30b161d2a43fc7a90a6e29d458283b90c4a434241ec53714161034218829b1057097c3ed82268e97264c85788e708ce2f8444d8faf125a1b3a36fc1cb0c16139c26d84230ce20094830865109c6139400980150f5206241a780e10a6e3c5c1888429081a3b0c1da8a8f160a19e4869440d8dda14dc512840d14210c461aa86df05f2085c18a83110e961e02214c6ed0a6e2ac4543840d8c4a19e45ee42518dda136c27384e309ca009c0168013002a003c01287a903120d3c2b480e10a6e) (q (ReplayFast.packedGroup 6 0x129c44f88a51736207c474893f1c420ca4885834915461b8c06a85470b0e388c88485df030e05f44e78a1700be2ea2711c5370c82307471189cf15d2061c8344e219cf2174c386474b81c214dc3a58775160e2ca457c81890ac613fc0178e211cf203ec1948341069602f45598a650dc6151c2c38f01166e189c75790b09e0314dc3208c1d1a92388c4ef8663167a2a043d180571cab0a044b14e21805e13fc2b18537103e208c4528b8b094e2454311862f0c4e12bc5328b371de6072c6c0c7a3167a358e36e8e208e97038429b8569069e1d2c40886ed16022bcc315802f094e229440f893f01fe3ff4385870d017a2884364879d1a43151c2d08b2a8e970d3c2b481890f521d2c4bd4bdb8b4a151a4bdc53716062bd427f8475005e39e440f8823114a2e2c24484af0bbd1d2e3d48189069e15a429b86ed12f62f6c0e5874b188e3eb44a08ce911d639e4012802f16da2bdc8308a1915da346e282858b2161311e29b911297b715a429b8a57188e29623a5c6ed0f5206241a785690a6e072c320874b16da39e44118b8b187a1c347d7862b0d922744305865f15da41a457d4b6d8a6e00bc01389d0934f1bb423f856901c239e440f88230fda30f4309870c84a314dc346869104a2079c54f474b83961bb41a7856901c214dc01f90610e96286c576862b005e3eb46178ffc8e97072c01f8641056a08540ea90611a3a0d3c4bd86ed08fe1ea40c485690902038429b8feb0b4e16ac2d6825109de2e44157808b0112197c5058a2f148e28c402c858f0e95094637685690a6e19cc3468afd0c5600bc72840978a6e025c4968ae104a22b9a496c53715c509462b4809701c214dc23f86ed15b609444d3910915ca1894282892d221629545c9890b005a39342d385ab0b5a273c5458aeb146e321c0438c74925b14dc88481cb0c8e441c023853f0a7a125c006860b0a3224b24d3c5370a2e18fc4918493000a011c020853d221629544e7860b0c5a141c32f890b0f362ba2128c537012e2b6c376856909ca138c27384db04a2442c52a802d0c5a07844d3910915ca1c34282893f1282242c65f8ce9139e080c73c804104ca40ea4d3c1e10c5a1bb42b485370c7e2d1c3868941134e33a481589ce968f14dc3c1879b0d6a26c632f8ae8934f00b449f8941197e33a443fc2031cf209940b1907884a314dc56d84850396191c88380470a7e14f4006860b00a209448848ae50c4a141443f892d939e242c194833d042e086c55c81ed047e0afa485c187205639c4411487f8a6e2b6c57285050c4a442432881cb0dda15a421190610ce2285c39b817d0b16177c85788e708ce2f8444d870d0e0a24b41a486ce84a3072c2b485370cbe198c5748a710f36162412889cf004e061c283906912c6242c85342518a6e2ba40e58c1d056a418419490791e1e085450b8163036e1f648318305078a058408d8125026e2684416835517c22a8c3658fae812f14dc04b877504a22ca23bac537166109462b18189012e14dc58382510eea2994016834b1cf2207c5c28cbf1c362cdc28b863f1246124c00280410a7a277c30582870a0e028c331805715011dd60c485370396191c88380470a7e14f44918497001a182c59b84f10a32014432887ab13be009c397c28d0887028c12ecc271c6d094623f85630312038429b84e509b60944532802d03c20d2c73c881f18c62e1465f87ed1116386c59b863f04ba277c1438507014601e402b8a9b052e2a0212ec63f069614dc02082af182e2a0429e827b1dfe07ec59e81b91c41094626d84e70ac6062429b81cb0c8e441c023853f0a7a003430580510ca2094459b87ab0a0a097471b892511d6307c779858b144e36e402f89de84bb14dc146828313be108c54042518ca2072c2b181890a6e197c3318b3d0f46162412883290436307413289df004e141c4b142518a6e2cf42c487a31502072c0fa84db09ce138c272856303120384128802713be418460e82b5144e41e47878215036e1f6483183050eba05844a5812504d2268478b8a9a84a314dc5408b3d077616243d185630312258473c881b1046318c6528b8b11161d142ec8f3d0892110c39487650e5e09a41f58b3f15361e0412e86fe812f038429b8569069e025c408825110fe297c016862d03c2260c4ec8c870082248c24b8b270c0a386c5a3877493070a1c7158cf090ff038429b81cb0c8e441c023853f1246125c0068b2709e2146402889d9004e20f60c2828d1051204629b8b2484a3136c2738097069e15a429b86ed1602094459387a70c4a1c3449f894117c232fc674888b1022297c0168e1a90231e9c1a785370396011c3ba802713b2108c8308a7b14420a0c0bd85ca8eeb0d3c2b480e10a6e33c47fe89d920c22882128c6ed09b6139c272834f0ad214dc31f825114be18b40f087750e1a1e0c3ce86b50cbe2caa3bac02d01c214dc49f8941197e33a41018e7919e209940b1907913b1094631f84db09ce138c272834f0ad2038429b81f50396441c023853f0a7a003430580510cbe198c5958a7b0f3a094401389d9183a0ad483090791e1e08545108163036e1f6483183050b1e1d740b0894b024a09a44d083119e2e2a52128c53716560eec3ce834f0ad2038412889d9030a42fc67842518a6e2cac0e5856901c2307415a906120f23c3c10a8a2102c606dc3ec9063060a) (ReplayFast.packedGroup 6 0x2b621c9c63d048211fc07085630dae14dc3a58329072629541a2833915462ae406a81d305f20bd477c90dd12a60e9c163865115d62ba456786f30f1216ac2c4872b12a2156a1c9c3290c7a11fc07085630dae14dc0e58edf039a254c33189cf15d229c40c3858907261e0c3c490e10e4e1c7c5758ad90a7e1b9434686fb15720cbc55182f905ea0b341c883970efa169c5cd88e31acd0e4e02b85890a0e061c0e5832908fe03842b185371e7a258c474826504d62e14109821b1516026c0f680030d2201d403b8ab9146e1bd41978feb154616ac17c82f515d60b34218839304bd1d2e31e824108fe03842b185370e9629540f08d530f0621fc4e781870a0e40ac40f88a50fda01e454586911d5e145c7428ad89d5f038429b82971e1e29c41328ddf80ae20a243fc63d0ac614dc68e887f093628dc56c8eab09fe18bc6d6c81f114a3f626a9c1e10c7a11fc07085630a6e258451b887f139e061c283902b103e208c63187ed17163ccc03c8f3d1b8a099413e8a8b15d22bac538866b1aa521fe0f0863d0ac614dc68e808909362b6427f862f1fb222945c6881f109621fa5bac26520f11d2e07085630dae14dc0e58edf039a254c33189cf15d229c40c38507205640942c48057103e28dc6c58829170a177c2eb826504d6026c3c187890b4e2a2c03a8aeb0d2210c42e3825f0efa03cc6d6822684831b5c29b8eaf0e960ca41a08335069609045ba87ab0f461e5c6ef8a6316762b1c59c86451aa1377e36b85370c7a2ea40e58953159643745a04ba98c7a1b5c29b8a5121ba29a2120c6d70a6e00940178b6d14ae2a9455d81cb0c8a3b7c0e6821701aa0be417a8ba904820c543388c758ea21c7a5bac74b06960cd41a083291d5e062423f80e10ac61b5c29b8ddf1dfe02bc5ba804f1386295c5278a5114d203540e990d3001a298c0288627051a32325bac18908fe158c0708eaf1dfe02bc36b85370c8a3b7c32890e50a6644345ba866b18ea189c7ec8b4f1006247c35488850506271263ac6d70a6e2cec6a88ac696eb3bfc29b8b75114a2d3c4748803123e177c2c48b3913c2189c4424b7588fe3bfc05784810a6e129c48a90a90c4e183c30984af11c62cec4ee8feb11ea2dd42d3807518ea2a62886c5630dae14dc4e88afd15ee2aec6a88e350b122bea872ceff0cc6433486f8a8500ae0a0470984af12c52a1636b8537150a434c53750df8dae14dc4f190d31395433636b853715fa434c55d4ddf88fe1b5c29b90cd14ae293c52884ff015e29a48698a630c4e3f6445288e90bbe177468d85870b1216b45068a67145a017c0c78ddea1a718f486e50cd8dae14dc0e586451dbe00fc0e682171c82419c132829b054e02bc0f986711aa22bf459d8a9f215b189c33c8cc89aa31eb437d871e8e973abc29b874b0f563544016802f16da2bdc0e68a569aa31d2c3d187ab0f063abc0c485630a6e39e440f881b197e22945ad8d511dfe430c81d90ad1cf2207c4528cbf01c214dc31e89530cbe06e40e98f2904ca42fc48a9119096620a44e150bf8a6e42fa861ce79103e22945c280e10dae14dc76f90c315ee277459c89150cd612cc53f82811051430e36b8edf039614dc4a9866313c22bec541909385023e2a6a8c7970f461eac3c18eaf0ac614dc6a8903b212642b65318e8515ed424e29b863d1a3a197c77689530f821ad40dc82650d1a29a48268ab6a07714dc5338e8515f535463d187ab0f0606242b186d70a6e072c3228edf007e0734830906715ee289459c89150b1619ac2598a7f077204e405e80bf15620dbc17c82f5042e1c7c18a82c88e973abc0c485630dae14dc6a88b6d1cf21d2c40f8823124a2e144528b8b1db23bfc2ef90a9095e24544e8903b121a3b7c52b503b8a6e194432f8af7051a38da77fc53709fe141c4e84d519d5e062407086d70a6e3bfc012802d005e295c0e586451dbe0734830865120ce2bdc50c8d1b1d8623a455289211aa2099471b4eff9d5e06242b185371cf21d2c4b0881f1046223c4528b8b212640ec002800300023bfc83385df215a12bc1d3891508922bdc1448a569dff06242b186d70a6e18f44a9860b0cc63bfc854c5370bbe12bc2c4891515f540ee2b1874b124a062429b90a920ce177c81d84b5095e418448a81d115ee444453950678a6e419a854c5630e96223c4258961031214dc31e90a90372002c00481d30c122dbc1328449074e42b427f90bf94ae413455250ad8a6e177c81d8587095e051448a818f147142a631e81890ac61b5c29b90610c16254c81d86631dff13fc5398a571dfe2bea849c537039600fc83081cd2076419e27f850515ed40ee29b85df095e162c48a8a18839b00fc0e590610c8a1b5c60e82b51a3a254c77385a501161a4405a8f0f000e0732757c18908fe03842b186d70a6e190c2be89e9220e009400280030082151c7578329066a0d2c3918a5113861bec28380af14d13abe2c386d70c16062423f80e10ac614dc73c881f1032208c6318b851716222c75787830f561e8c38e86e5173617448178a6313ba2ce448685a100aa2892817c53712a6198c53389e115063c0602b890c9d5f14dc4c985050a0e270c4ee89530cc6278469189c49c47424c224474b91d633a40c490ad020212a42aa85d8812f14dc07080970b0a1d2c496847f15b62b9c8878ae115b21bb427f907b005e))) (q (q (ReplayFast.packedGroup 6 0x22945a78b8d16b223a448f884b07a20ca419f833313de27c40e980d509fe1b5c29b8a0105f20bd416389f30ea2280c3d586eb19b6194c4f283e3140d1d4636b85371402254c8698a0714121e8c37985ab0e560fcc3b646eb8f560a2471b43d18a6e28040f086d70406386c13d8a0313d6090631e842e825314dc4fa40978a6e025c1208129004a00bc4f48af2825314dc4088ae1160211fc07086d70e060f4457986430afa27a424d8dad000a000c4ec8a5f0c16151c0c2828703c20d2c32885870dd62c9c28b842f12a6124c53d8b2b0b4a139427184e700ae3a641dd8129178e2ab403b8079147e2a543a88db1018a205449786cd19a61e0c3c590e1165a0d6421880f303e225463be816104c6241e1d087328ea31b5c40f8c6310b6222c11b8449087e08743c183eb21c2098c1ac81f08dd7194414385371c361424425884d183e249c0518e3700ae1d421e8c53710222b84580847f01c21b5c2b386eb14be072c3228edf0ca20f44593842f12a6073453d8b2b13b20a0402b83bb030a140c4148c8d01462e741948341066a183c30686130ffe20040de8ac31f4e2d6442b883921ba01e411b884f165a088c3c5872b07e61daa1e8c6d70a6e20445808ae10dd6297c76f86510ace189c28084a7169e200c48f83d113b206141468f8b1c6e1d4653d87a10cd62caa1e8c5670a6e20445808627094e229440f86970dae2b843758a5f1dbe19140e580e121ae28840bd8e7901f60ca41a08335017a39045568ac3054e0be417a867107a218ea375c56701c214dc0f0834b0c5e129c4c1889f114a2e344ec8fa7103e212c03a8e791c36080c0b190c68727015c5ce4241812e090429b892d07262c0a31dc6450dae390401f90d7054e085c1f3831518e910be0e89010872714dc1c98025005e27a457a43938a6e230c49480e10dae1c0c1c981f503963b7c6d6865115ea13fc23a842f06520d0419a86cd158a18ec59789530cc607345998a7d0dbe1624375463b8a6e2abc06a86d703960be41d382f50e06230c49486cd1b5a2bd427f8edf0ca2191446688130312158c3d5863b114a122425784b31a2a38b459986df0ea200fc38f8315042d18ee0c48563103e23a407d8d1b018910be29b8af508ea230c48381890ac639e44bd881f0f56229431d848e872706242b186d70a6e417c1a58e79103e208c6318b8517160e4c321857d13d2126c00280030dbe182c2a38507050e161c79990b10f4640bc59743938ac606241a58e79103e22945c2853715ea25ec27f8475091e1eac3d187970912188c5978b33166a12cc346890d170e147c36f4241812e14dc1208adb0726009401789e915d90e4e3f8889508d2062423f80e10ac61b5c29b8393160a18f42178329066a0d2c55e8a5921ba07346d68b0b13a62bb428680ae885f14dc3f8889508d20e4c58281890ac639e440f88a5085e29640e68dad13a62bb42868914885f158c0c48e7918c6222c40f88a5103214dc3f8889508d20e4c582863d117e11fc07081e111ea10bc278887f15da144c2be89e9130601e424980050c1e2a3c272895317360a5c5848a750ba2348a43fc62f1a0110be31e8537015e24545858aed0f6a1a3428b8b870d6a2c2433187a31a4629d21c9c18908fe03842b186d70a6e1eac1c9832906820cd41a58aa7157a296406a81d31c320bd43228dad0ca20b1c576850b0c4e312405786730c2a19e458588cf151e1bec6a885a7085a1ccc3c043938312158c29b8e79103e32fc4528e1b14b236b46d78aec8483158c04b86d70a6e09042ad839315ca14144a8832916a6273c0c3887f0f061e4c3cf90e115d62ba456c86271aa622945a788e91006247c2178a551dbe19ac53882851f1521fe29b8b53139e14142b186d71a3e295476f887f1aa62b646d6c57d220d354e3138fd890ff061c2b18537114a2d3c474887e9a3f061c19485050ac614dc1a2862905162a8c6048f9b01aa074c17c8ae907c6285a5a9c3290a0a158c36b853709362b643138fd9114a2d3c474891f16a61e0c3c9879f15d62ba42178a5503961914720803f1aa20a6c0f98216885f0ca428285630dae14dc1a2833915462ae406a81d305f21bec1f183e1142e29c40be858b04fe195c2eb8df30d46169c51b8673085e1dfa5a9c5050ac614dc6878a1716a6295468bc1cb21ad2d4e06983290a6e0d1455181d316a60be2687c17d1a3d2d4e29b83e307be2ba453886531a2d25462ad853712a229540f0862916a6273c815828b1c552d4e29b895114aa18a40f085050ab6158c24d8ad91fb22e343f2884b04062d4c4118fd70d3a1e0c3c98eab151639445758a370dca171434984310efd2d4e29b895114aa156c31481e10a0a158c24d8ad91fb22e34425820304fe29c413280e108fe227c47a8d0f037202444b0874b1c9a28dc50b805f031e2d4c40f895701fe02143fd880f018a0ba41718dad04920f9457486531aa536b629b86510cd62ba46a9c5890e91126e3218c8709352d4e29b8cbf114a080c253826515b215f460049518a0a156c07085630dae14dc76f89510f3e2ba43358a7116a6380c4e74b538396156c2b18537007e435c4f48a1715b205f43138dad1cf125460e585050ac614dc3a58a1721ae273c0c3902b1046318c5c5887f9e663cf41428ae90cd629c23a5c56302fa162c5a98e788ab714dc012802f13d2) (ReplayFast.packedGroup 6 0x1b845508ab714da1bec20d86570d4619cc30a877f0b4e2e6a63ac50508fe03842b185371506299c5a08afb2076195c317889f169e2e3448f884b0d46077c339861515962e6c37d85a70b5a2532099c0e105563c7c81d88a5103e03ec08080bd02651ff6070853704ca31d440f88a51aa640ec52b8f1f0ff931d6132853701f6040405e8329026631d45348a6714961b841368a4f149a02fc20f8a0d034e118a63ac3290a6e09fc1a28a830dc229b2099c3290a6e3c7c0994c298ac614dc397880f14ae07843148f071812080c57d886786520d143708aa4901f14143138d53114a2d3c474891f1e091cbe048853704ca1cbc0578a570ffb09fc53940af8a0a03842b186271aa6227c4528b4f103e23a448f80fb0202343c6e285dd0bbe169c2d684b50d3e19cc30c86791f4e021403a87fb0ffa203c43380c5068a02ba397c50501c2158c29b8f1f0b9e22946a990a914ae239c63180fb020202f41948345039e2a922e7c5630a6e207c47480fb0202177c05e83290b1204ce0e78a67068a2ad204fc49b0a0a158c29b816302e205f404f87830f261e7c2e981331432173c57d413388fe038429b86271aa6227c5a78b9b123e1b9437a86150c3a3e9c03a8c290d46194432b872f055604cc26e8cde985314dc1328cdf09be13744a68f1f18520d7c231846508320f745054c298a6e294413f8a6e929b14dc5a08f09148d027e0be817102c6126c282847f0a6e027c52b8a3914320784314808901a6017c6198afb0ca61d443548caf123e2bf45af87b9084217140ef841315761ccc6d34751811214dc132827304fe337c5468a7309be13743ac841d1d7a0f64760906308b5027e0be817102c6141423f80e10ac614dc3138d53113e2d3c48f809f19921aa430a86190ca2194c32b8b9b1f4e169c03a81330e5f283c54185cf81a60e0602f8c3282670aac099409f8ac6354c44f817d02e2058c29b8265013e18041688a2d141a022467684df09ba04cc2098a4b044e09b47438a4c85a3099429b81e104e609fc7d3807519be137c26e8133145e29ac5078413051f1074124c22704bd04ce29b8061048e09245fb822507b204946e98a0a813f09942b18d53171a212c5a7891f114a207c44f884111423294313817d02e2058c048847f01c21b5c29b860b0ca21a7c33986750c2a186433c8b9b1f4e169c2e78075010a1fec3fe880f10ce02bc13f809f20c202c40308a0e815f09942198537145a28345348a4d051e104c210825f0456089a04fc00100061a5c29b827f013e19c46198a0e813f194436b85370cd6027c19483450672073c5508ab70df61ee438f409f81c214dc07f9119018a0b8c17482d10e920c045a08acb14521ee420d835f1d39025e29b809713fe04a429b89f9140211fc09980250022003c3978a05221e1d444a68a030c820e044de802b0316141c4fb81c3015e145c49189eb1412139402b8281170e027c5038809171641a21c0c641039614dc50287a914021bb486b8d1d183a0ad44f28329042a060c8318feb0b4e16ac2d68a0913ce1a345c3830501123d341578a0702c202d432889eb077604940288380929b1d440e587a90026003c00880250a6e280423f86250a0a25344de802b03160a344fb8647220e14fc29e800d0c1601443288c28929b141429b8a010c4a072c3d486ed21ae27940c180af1fd6346c50485ad11d2239c4f3862117c2022433c8b9913da3c5c4f847518f5214dc50086ed00260044012847f1c4a25ac31680310052266c69789f7137a16ac49f894117c2321c5048cbf12421884475888b0ce61d44501863f170e0abc50389eb077609ec41a8b6b13ca23860dc90608ea314dc500850505121bac5b584b5037242c4830818313c91cbe0128537140227e436b89e913ee13fc2af802b006226f44b581cd03963b7c50190d70ca21eac31389e51a3e060c2c58cdb001a23a447280bd01aa22945ad89ef12fa0ed42598138826714dc4fc81290ea2281488787a911c227dc63a81cb0c8e441c023853f0a7a003430580510ca21cbc5018517124610bc32f8ee509ca138c4f58a07077604cc28389bd00be307415a89e506523c3c05c821503061f640db9063060a1d740a38161024a0e061c089a1129a30dc224826913d904ce29b8a07077616240288a050f52443c09989bd03163952099c537140e162402881cb140a017c60e82b513ca3c3c05c821503061f640db9063060a3a940b0813311c91cbe02885371402141468f89bd03161cba68fc5050a6e280402f806113ca27ac0c18283015a346a63ac53714021bb423f8e2512d618b40f08d2f127e32fc3108e1b040619cc501826504f618fc28b86b90cc627aa470c537140a1ea48878a010dda121427f862b0b0a3f6445288e9127e336c7d6870513ca442c36480d30396151c86b858711c226f23a8c537140227e436b875113ee190c2be89e9093636b40028003137a25ac2a3818b0a0e0a1c2c3876d140610bc4a989eb140e015c3d180a316e6264a3b6c507031618a448088e921611d4636b8537140211fc4fc84ff0abe1d444b581cb0c8a1db44de818b16a6280c217895313d6281c14080570f463db25a9c18b09fe1eac3138901051a23a476c8c8c8edb14dc4fc875112d6072c2af84ff1402073486b8a0313ca1eac6a98b5119b51d462af84ff0a6e28043178fd9113e)) (q (ReplayFast.packedGroup 6 0x2bdc4a98d1d0cce2bec57e85891c571bcc70cc7890b56232a433c1e108fe038436b85630c5e1cbc44f88a5171a401440f88e9109603ec08081ff03be0b7419488670f9e34747878cd50ce61b9465d48678a6e2cec55887b90dc23862201c403093614dc0b1817110ce13fc8338a39056e38aa433c17d02e2058c0f0849b08fe038436b85630a6e219c15b8af714fe290c512862f0e5e227c5c6900510962cec0ff82030f7210840dd832908be0f5455848678a6e219c720caf7147238ae044907890cf078429b862f0e5e227c5c68fa7109601d4101907906520d1455880d11449100e1558402851f11fc07085630a6e0994433828f14c6254c68fcd1d0cce299c6768a690b1228b437987890b5605c4465428f9b5213fc6d4828f08fe03842b185370e5e347c44f88a50f06207c474810106520d1419c90051c56254c716c6e1156138ae13285371c32347454286671e1e099c3488a9e9c3314dc59d8ac71672106c2c484631be6066c5214da984ca126c29b8a7315ee099c3e78d1d151a34de3488f0e9a3f078407085630c5e1cbc44f88a51f4e207c47480fb020217746878dc5068a154c0628e5110160934651c8ed0d110a3e132853702c605c40be828f09c202242768a4318eb1f3c787428f84ca14dc83c8cdf14fe290c51284df09ba099c209828f1531219e36b85370482298c201cf1f0a6e1b5c1208b390b12126c8338af700c203842b1872f114a207c4748df31486066c5ef8003080604041948345039e2ac2201c6d7048214dc78f8b390b12126c833856315ee1cbc45288e91be6290c0cd81e102fa100c51287830f120f64230842116751cbe3178fd8880705f40b881631e3e01842b18537113e22947d388e900ea41e466f8b391486289426e858908260f642ea82430b5608a459d841f02671ee4230409f88fe158c04b85370a0a027c09981b9000a07440e989e9036a100c4e18a4b14ae061c02b86271919100e2b1853703c218a40ff8d371096061c5c68d5313a106d629b81b505160a1452541b58a6e270c13f89c48267025c04f850508fe038436b85630a6e04cc0da87830f261e7c20189c314ce061c397860b0cd6292c02b88291b720ca440190e1169e354c52b472f8a6e270c31186430e26295a201c5050d2e11fc36b856303c218a420188670e5e347c87083291b4d219e29b8163030e05c40be89e313c227044df83dd0842171422f846106be0af40798ebc880718a40f0850508fe038436b85630a6e100c39783db0cd6182c3ab875b0c86150c2d0804f001a014463a89d110ce20a263ac47f01c214dc6a98c8d114a278c4df881f0e6203ec7358833817e2722397c0e10dae158c29b89e10e262bec87083291c5640aa389c4851eee3234027881f00a236a407d44038a6e058c0c3817d13c226fc1ed85a101a6328a0dac5050d2e038436b85630a6e06d44e181871e66203c6318a572056190c2be83290c16313c32886711c6e24842e741b58a0a158c31481b50806061c7f188e91db2177c6dc84b504b9100e23f862903c232bc36b853713c627143dc86571c6e249448f8b8d16be354c10189d1075f0ca487041b58a0a11fc31481e1195e038436b8563036a203c783820306520ebc3e290e110cd0ebe2b18c090a0a14dc2e78fe313c106d629b8163030e05c40be89e3138226fc3dc842107b2118422f8293065239344e34133812e027c36b853704ca04cc3c187930f3e0ebc4e18a6914ce09e41428a4d036a292a1d7c2650dae14dc139827f0516271c4e289e313c206d6349841f1e460f6c335846108ba01ac30581b50e263d92099c0e10266099428286d70ac614dc20189c304f20a145268a4b0e5e22946a98a570c8615f44f4860b00060004328866b0a8e373c53385870b4a294c79e83d911ce39ac6318a4f01f640ac1d782e11a291cbe2b1853711d2173c6878f2300d62832201c0e10266141436b85630a6e09cc13f828b138e271405789d10c8615f44f4860b0006000433585471b9e161c2d285df07b2239c7358c631d422722099c2650ac614dc0b1818702e205f44e089c3137e09cc13f89c7138a107403583d91b9e116c23089cd06520d7c3c187b91396278c2d584030c3d027e28280e10dae158c29b849b013e06e40058009000a07440e9860502661cbc3c187930f3e20cc63a8d3714ae293c5348d53114a207c0808329065e35445284d3781c214dc0f0862903fe212c6748b8d0202354c1a28aa4906714142b1853704ca2f7c0d3819b1a6e09fc52b8a4f141a354c1df858b017e01644194d378a0a14dc5398a2f141e354c2d6858b1a6d30a647485d68e5f158c29b872f101e295c0f086291e0e07fa099c49b0a0a158c29b816302fa2f7c132829f02661e0c3c9879f18ea30cc5068a1903c218a40ff8b8f1aa504ce282847f0a6e1ff40f0862903fe04cc6a58c3314311ff629b8a57215a2932099c5050a6e078431481ff109a352c4938de315f5027e24d850508fe038436b85630a6e027c61487830f261e7c3fe813318ea347c52b8a691496189c6a98657113e22945a7881f123e040435183290ce6185430c867917363e9c52685a700ea0a7c20f825f1c071df422e839b044d347e23f80e103c218a468f8d5310ce369e7158e7890cf14dc4334d1f8c5214dc44f88a5169e2e3440f891f109604040ef8329068a) (ReplayFast.packedGroup 6 0x1a2c0ec81fe875f14dc329865716663c7c53e41338a6e231c48986a30d521e4c3cf868b16663f5c19483450dc22aba08ec537118e244c139827f14fa3c7c59986530f3e162434f85d50b561a2a056c537004a00b4017802713d227447778a56813f1b5c04b8537013e0dd40e586451b5a3ab477f8867015a1f3c1598d290c9609047b581330ef60ebc0f687e708062a343ff881c815b02b41ba86451d5a11fc070853713ba061c08e8299054a2a6453f81e7175301e402b8bc6823b02b41ba86451d5a36b40e586d71822084c001811c90cf02b41ba86451d5a36b477f81cb0dae14dc1328c110426000c08e87cf1a5209047b58133075e1dec0f68403151a09ac539477b83e61c04348866709ba13843bd440388fe158c3f387ff11c6227c24484af0966400404d85ab08051f9e0ea847f01c2158c8028fa7080701e4201477b83e61c0420f8e031c65100e32286d70a6e43740f68a9e875f0dd43228ead0396084c3e78d2902661b947a48c11000611fc07086d70ac614dc4f085891c32437c4f184030d1a199c26e84e1075d100e29b82fb065e071c4e443af8dae09043e781d508fe03842b185371cf2206442090051736437c4f185ad05f60c0c4e081f307d60584719877d0742089a099c53702c6061c0b8846313821084827411d83aa3bfc240847f01c2158c29b89dd0a662bdc5e78187156204741978ac703da2a6403c87e6823b061c23f80e10ac614dc73c9025103e206452187ed200a01d403c8b3b18ee2a62056c3750c8a3ab46d68eff09021b5c76f8651039611fc07085630a6e1a5c299811d02660ebc4e880ad15f619ac3708a73154a015c4148db9065e1ffc55d90051aa22bf2056c79f015a3cf21d7c5630c4e354c1d78b4f0c3233da099c47f01c2158c29b818713a2189c6a9889f169e247c35486a30ba618545cd411d8d2e36b424083750c8a3ab436b8edf039603842b1853704ca30441098003000207545e78133075e2a944e88279050a2a3453981ed1b9e2aec56886f5065e0b1408e8e78875f11fc07085630c4e354c44f88a51f4e23a403a828f0dca154c62e8e52851f2e6c65d85a71a0904ce34b847f01c2158c29b8163030e05f44e889bf1aa630cc44f8671200a0f6487f89e2813f11fc07086d70ac6025c29b809f051e04cc4e18a63030e141c3e7863d0482292c02b83af105236e419487ff0e4e401429f8a691752434c1978a4f03a61b6a1d7c5370dae0904525863d0f9e09941358f2b149a299c34885891e1e13843b881f105f60d7c7158ba8826703842b18537026606e400281d103a627a477f83af0806350c2e78aa513a229cc1a28dde8b9f078443344039dfe14dc4ee8a7f15622bdc0c38057068a18bc3f143af83c211fc07085630a6e100c542872f113e2d3c3bd8fa71006277453f80931e8904ce07086d70a6e04cc1d787cf0c7a09042e784f10a0e3bfc4e2857d21c22dbc633871d09260ca41af84550542112c4e486e509c6139c07989cb138e06ec0af8c85080a27022e7c9530c7a1f3c0f0847f01c21b5c2b185371a86173c68f857d0a2e43845b7871d09260ca41af84550542112c37284e309ce39e4079881f1032057c3f68b9b0b5a270403c8a309a3f1b5c12085630a6e274457d8a730b12015c4b188290f120ca419c90cc96df18f468f45cf88fe03842b18b6f0b9d350e31e87cf0dae14dc0b1818702e227042e789d10afa145c870871d09260d7c27184e701e635dc38045cf83c211fc07085630c5e1cbc44f8b8d200a212c0ef82030652437a1d7c13303c211fc07086d70ac614dc4ee81870a0e2dbc57b86430afa27a430580030a8e350c33585cf075e0a4c3f68d7980f22a626a1c53714fe19c402b8c4f065220a22e7c507030e03842b185370cd616941ec83af170a1fb449e807914862a6420e819108b6118419487832056318c79943af8dae158c40f85cf02021e0c1d74b6f8c5e1c4a099c53704ca100c09984f10a0e3bfc4ee86430afa1f3c5b7413384ca11fc07086d70ac604cc3e7863d04821dec3978a851a3f15f428b8b6f892613947874a858a6e274413e8a728ef71b5c1208563113e2294802881f02020ca419c90df04fa2a12099c26508fe038436b85630a6e277413e827114fe2a643bd8af70c8615f44f4860b0006000433585471b9e16941ec8e6b15620d1481590251032290c802841d032204cc59d477b8a6e27740f0847f01c2158c242872f090214cc44f8fa7200a01d403b8b3b18ee290a201c2650dae14dc0b1818702e227744e087cf0482271413389c70d22023420e826108c60d7c0f8428f8a6e0a3c0dc8009000a07440e986050c12100c53182b71a3a35e2201c49b0ac614dc0f084030ef60adc57b906710cf18bc6a1872e8ef7158c29b8bdf16de058c0d3819b15ee419c5588a25148618bc1a2858b109237ca201c5630a6e09946d48bdf16de13fc39781a7033622945128a4311d2162c6f9428f88fe03842b18537051e100c5318953056e347a201c49b08fe03842b1853708061dec27884ff0952419c4a982b70cce2bec7158afc8ef7100c0f0849b08fe03842b1853710ce0adc14f8af7153218bc397889f114a2e347d39005103e212c03f8b3b01f604040ff81df14861ee416e8329158e10842e28ab10df60d4c37087330ef5219e201849b08fe03842b1853710ce))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc4778d4f0ba2099415b8b3714c607841a8862d1b4d17464778d4f190e11fc070856319da317c3768e0306a218b46bb8e791032208c5cd8c3d0ba21c32701c53714c628b433385ad14d236a63c78fea9aef1bb423f80e10ac614dc0f083510c5a39e440f8819104618845cd8e710ce616b43c18f0f1485317e29b8b370cce18fc59f8c5f0de62cf42c48e189a9f0104643853702c605c40be8465056e290c5128d4381123362477c5630a6e350c4778265056e2cdc5318c4703c20d446d348ef9a8614dc47784f109fe419c6768af914ae199c51c835115fa33de3c7896091df11fc07085630a6e353c4778a5715ee0d4468e86671cf22bf4802881891df158c29b862b19ee42043c788a5103e23bc73c4d4f88fe14dc5328af9166e1cbc68e8667113e401459f4d438ac614dc0be8d4304ca0adc59b8a6315ee419c623872f171e08a26a1c17102c61fec68f84ff0c561bb423f80e10ac633dc84085d3200d347e29b8e4099ef1bb423f80e10ac614dc3159081113e2294802893f0e1a23be1a88a6314d2207668e86668ff714dc5228b37015f34746764065813e025c29b850500ca072c158803f21ae02bc3238c871d5a125c676832906b6139427184e706fa1bfc67f87830f4a1e4c226877f167d02be0e590d70562141407085630a6e02bc40e87a50f3e2be45138b3d1aa6229440f8e7901f60ca405f87fa903b141423f80e10ac614dc40e86ed0c4a3fac43385a70b5a354c4778c5d811228e2477c50508fe03842b1881d0dda3fac2d585ad11de18944338d5291df14dc50c8afd14721d2c210819b1ba60ca41a4845b024a0f1c55248678ac614dc4528c7911d20ca41a48d0f1d4a284c3708a28903b14142b1853715f2289c6a98b511a1d02be0e590d7007e0ac4282847f01c2158c29b816302fa0b3c5ef8a19144e022467680611aa6189c3d284dd141e227c5a78dd30cae401448f81250d3e28ac7f4861901e63c5c20640658a0a11fc070809f0ac6025c29b80af190e0104032881d14ca1bb43d286250ea23fac2d68a2d011233f47dd8a4d149619e40f3865717b91d4623f853708ca1d4414f883b83ce293240ec47f0ac614dc0f086290ea230246d383510ffb0d143fe81d315651ff629b832906a20d1459e87fb8dc22aca3a8c041190e058c0be846505560a7c206805f1dd24182206c5050d2e14dc5138a0f0f4a195c20644658082321c67682ce80cb11fc07085630a6e09941688ced059e01945328a2d0dda10562d68fea80cb141429b827f081e25841be8065145d103e29b832906a20d145408ab30dc603540e7437d8a6e25843a58a0a859f14dc0b1817102fa2f7c02f8a0a815f141404f8563012e14dc057837d1aa6189c16788a51812203c40f87a51cf2299459e8329068a173c55981b90dc10df62b1853715f2295c37687a50c4a0d44171c1e119810b3e0be847f01c2158c29b8d530c4e227c4528b8d200a24fc425822914ca0b3c3d2829f0ff908a629b81e10b9e080c0dc832906a20d145138ab301a61b8c73b40af8a0a024404f8563012e14dc1688229015e2be452b862506a239f2114c09f0b0a025c29b816302e205f41148a3914321d4452b42d184ca14dc3d2879f14ca2cf413f8f1f150108a62b185051aa6229449f80e108fe227c802862704ca027c04b8163059e08a4004800517bd0b3e0be817102c6158c29b8a6514d228b450686ed0f4a108438683290692116c1ea8a4e845305f40b881630ac614146a98b8d1096229449f881f1142329444f862704ca1a5c048847f01c2027c04b853703c209cc13f82d111ea194430380850ff620ec1148a810dda1e941a88e21133508a6070853700c23c7c5ef80030a8e161c2d283d9048608a4194911901fe06fc16782e905c60df420784610f063ebc3a48b3c8453119422d87d5082a107c114464b8f3e3cf216ec1cb007e3042099c6531c6d027e36b8563012e14dc07080ad013e04cc36f81870a0e0b7459787cf0c7a090453e8057103a0dd40e58dad056634a43258f4915ea1b943bd8b3308ea43742c48e191669207629b8a7d0dbe1b5c82f827d10520ca41a290e10e4e2abc027853f03a60be400683d500e50b7636f8507030e02b407086d70ac614dc34b881d06ea072c76f8dad0ca22bd423a886704ca0a641528a9714fa19c403c80571f161b846cd882910022abc40f885705b303ec16c82dd0471219e29b8dad15ea11d436b8edf0c8a072c1ba86970a0e061c07085631822084c00181d5179e2abc43388ef166619ac53e8057178e20a403c832f152e07b456248ef8a0e061c3cf85891e66258c5a788ee90cf061c2b1853704f20a1454b8a7d03da19ac5628b33065e1e7c4bd481d8dbe141c0c38537119a226c40980e10dae158c82f828b0fce2bd423386430afa27a400280030c16151c3288587199a387c02a8a7d0cd62ccc3cf8f3318c640ac07d834501891f9e14580e10a6e11d431a8713191a074402b8a7c826702b4070853709362bd423a8133165e047482f840386ea072c32282b11a9d04ce36b85630a6e1f3c31e82b71a3a3cac67686671666290459a85890f1225840b883291c321b9438f411d89fe158c29b8635094e22945a78b8d11d2247c425811d04ca0aac14f8a7d152e195c0ec8cbd0265047629b88c71226158c08e83af0d461aa409987930372) (q (ReplayFast.packedGroup 6 0x191c0e5853702c6061c0b889dd13820acc491821b042a138c1ad90631d7a07ca1bec6ed039611fc07085630a6e161477f837d092e12ec57b8f4905662bec3cd85890fbe38647f58abb15fa09442d385ad06b6106c3de8667147235cc3bf877d08ba138418f8733073a058225dc6ed039611fc07085630a6e18ac7f2889f114a11942e890051736207c1948349067a1e0c3cd85a70b5a03ec05e84bb0c823d2415982511ae63ca44a68ab51596181c60a44bb8a6e38b459c44979dfe0df437681cb0ac614dc4ee89d11e9218ac4f090810f3617421bec6ed0396158c29b818702fa27744e889bf1e9218ac4f090810f36229449f837c885304ec23f80e10ac614dc59b89df0566061c214851718bd10a629b8f49167a16242838187056619040e580e10ac6161457c84970652086c00184291be63cf42eb8a450f061e242d38f29167e181c34684210a8e1df422e8e5f0b4910a623f853711d2238c6cd900500ea01dc03c8b3f0852291224bc18708fe03842b185372056409440f8819148a366c802807500f22cfc214ca9b0f7a1a342e284210b8e1bfc3bf4093812e027c032813b08fe03842b1853708521bb424b81870a0e219c049832906a20d245318a4f0a2e1b8c06a81d305f21b841ea8a67141a1e6c2c48e191f3629a41328666812712140c3847f01c2158c29b902b1032208c8028b8b20d2024c5318a6914ce145c31f88d48127158c0c3902b10462e2c83486ed01c211fc40c8b9b200a207c65f8c630a0e078431682030fda1884485897304e2024c2e686891226244444b88f308ce196c25d4867827610a429b858517520ca41a88349149e1b8c06a81d310cd2ea621484970a0e061c376847f01c2158c29b902b204a207c40c8823197e22948028b9b17163f942d3906914ae2bf451c8af715f6078431682030f7a1a34210826504e22a143bf8a8d07b61bfc62588ef861a117224bc6ed08fe03842b18537138627740f083510c5a119425389d10a2e18fc24b879b0f1e27844f188d58d1a2e1a24bc62d0dda14dc4cd870d0b5624fc4f18cbf0cce0994101446581c2158c44f88a51736207c49f8e20885311fc07085630a6e299459b89df03c2061c2148af90a2e317c13282a1055a2a6c5d48a808853141c0c385630e5e22945a7881f100640ac20782cf80ae3d1209dc47f01c2158c29b86970a0a0b3c0128013005a009c5b689df1386191c88386ed0f4a18940e5853f0a7a00345e7860b139219441a48bdd17261c3433a86790b4e16b44a089e3138e27044758421186a023468780f302c226fc09d8ebc859f141434b847f059e072c23284970f4a18942098329069223543239107008e085c29f853d043607545e7860b0532194421448d58a0a1e94312841306920ca437685630a6e16142e88d53154a1b8c06a88678dc20be42a383d50b4917462b188a510ce23a449f80d30bbe1c142c39018892f072c23f80e10a6e277c24b8647220e011c29f853d001a182c02885d10652085c10d81d504ca0a645e387fd80f22a6a2e8c50501c2158c29b8829214e0a143258a810cd62cf224bc50501c2158c29b858515f2354c452881f11d240ac07d864b065202f459e86dd0dc2151c55985a1017e289a232c1cb0d2e11fc07085630a6e058c0c3817102fa277c4e089bf0dda1e9431280d306fa24fc49b88a5124240146a989e313a210843239107008e14f4762860b0ca219c435487b307ba405a1bec0d30a6e1c34382832906921b2473b89c8859f14142b18537059e0df43d2862508260ca41a88349149e1b8c06a81d30dc2073c53381b51811104e2b18e7c86fb158c29b8a6513be0784145862918121ff46d342cf88fe03842b1853702c6061c0b8817d13be270c4e089bf0dda1e9431281e106a2266c3868e4d0b4e16ac49f89c713c632fc20e86931d7a023410184131d8209940da90631e35019623f80e1013e158c04b853700ca0094009802d005e0b3c23281cb05620df486b88ef0dda17443238c871d5a342424b8ced065213942738cff08b23c3c5128ab114861d4605f80dc8ba3072c86b82b10a6e2bdc50c8d1d0cce3d242c58afd1c322bea232c47f01c2158c29b8a6514c6295c37682b71a3a31cc6a78e02859f11fc07085630a6e0b3c0e582b121ae0df42328647190e3ab4684849719da0ca41ad84e509c6139c37f8cff089a11643bf85d10dda1e947f585ab0b5a29222e8c5050a6e289c5598b3f0f263b0a232c1cb0a0a1a5c2b1853715f2286462386ed0f4a343c47488e70c422f8433c870d151a0cf461a8aba86fb072c86b82b10a6e05f42328a18859f141423f80e10ac614dc5328a570dda1e943128c870ea23fac2d68a2d19da33f413288d51499019623f80e1013e158c04b853700ca17440e582b1007e435c16788ef06fa191c6438ead092e0ca41ad84e509c6139c73c86ff19fe20642268459200a1dfc7878b3a86fb1bb4158803f0396435c167847f01c2158c29b837d09e213fc8338ced1472199c2d68da915f90df6158803f0396435c1678c710c8234746398c1d042a0ca41ad837d03e634de3c18d3698e31bb423f80e10ac614dc57b8c472102219c44f88a50f061e3c5cd881f167616b473c8a430652066c63848ef8396435c1588537166e289c68e86671e92162c59f8e2b16790b3e29b817d059e31cc51245d18ac6) (ReplayFast.packedGroup 6 0xac401f90d718222ca4025832906923ab40498aac809714dc15881cb007e3044594856901c2012c5938d1d1e923074639866716560d6c51f8b2d158616dc3c284070c3d012e29b82b1039600fc6088b290ad2435c5108625103a00bc5798c870c8e012c6768ead1a12139427184e7147e0d6c5568cdf02ca1bfc56180bf08b2113406d877f0f1a2cb240ec5370562072c01f8c1116521894376856921ae288423f80e10e2222942538af3190e191c0258ead042a139427184e706b6075466f86ff0c42116422686750efe2cb2388c569039614dc40f893f01fe1c3405f8799155a2cac1b386e08cb7204423f85371602038401681e10cb60ca41a8834516522ab436b849b01aa074c17c86e1039e0f1c2408af3074e0f542d28a7b15aa1ccc2b3862f094e288478980591142227c5a7885711ea247c03a8711164e347466a86e5051d1c4629b8b01165629ec32c88110c5e1b5c34b850104fe19c435482370d46182c3c18787043e19cc3888b2d19c62a5232dc1e108fe038429b865b165215a4316881d164e0adc68e8ced0cce28fc5968d330b6e2a5469b899a903b14dc32d8b290c5a1bb42b481e1005a11fc3a58af3190e01043ef8a95053e022c3a880b502c601846d3827f14f51f7e1398ea88ea30a7c5f6474b8c5a1bb40f08e51094e22945c6893f10961c3434e82028cb70784016847f01c214dc24d8af30ace18bc253889f114a2e3447a881f109601d473c820302c6099466f907909be13745938fd704fe2a5453d8f1f0eb21ccc2898b2d0de6174633a8cba8a271ee46cb44bb839612ea24bd005126d0376239850d1769021606a81d305f21b840e783d500e616940068f130afa013a00ac015012e14dc581849f1222021458380dd13a6104c52c81cb092e0ca41a48aa709771b8c06a81c105f21b841ea80730b4a00342a380470b09125e29b8b0308fe03842b1902b103e206445290051616125c58282b30cce13c428b8fe515d9125e28887a50c4a242a209c187004e1bb423f856303c20d44316902b1b4e047440f828b04e21e3c344862081bb005429b8b03012e021458386ed08fe037452c81cb056200fc86b8a1b02fa125c209802f15da321c3238ced1a1228ec3a88aa6882714dc58186ed08fe03842b18e7910322e6c2d68a3b18e633b458284f10f4a189420944978396435c29b8b0706520d247568aa70127191c30180d50dc2024a08ecc311cf1037604885371606021458386ed0fe22254234849f0ff222fc23f8563005a07841a8862d08ca21fc5768c870082027c58285131a9e0adc6398d76813f0d4401680e10ac61e94386893f128232fc3f68ce900c902163f8889508d224a429b8b0308fe03842b186d7015a02144e98187013e29641ba86451b5a2bb42868489113e2294802881f161640ac07d87b9017a1c7c37d8abd038e0cbc553409f830e02b436b87030a6e2c0c23f80e10ac6027c58287cf01ba0ca41a2833919aa43845538abd0dca1bec57681d30dc22c2c2868b090b56366206ec5370dae090453a827d0f9e2c0c0f080ad08fe038473c8da7103e18bc3f68aed00f22dbc1508a8e813f14dc58181e1030e158c28886290516369c1948345154e1b3406a81d305f21b840e783a707aa2c2453a8a1b0f3e19542c68d14810b14dc042840314b1021629b849b15da024405686d70fe222542348b0308fe03842b1887f113e40145858085160a0adc40e40858a6e2c0c2b187f1112a11a443f8b8d10962294474881f01c211fc0f0889f11ea18bc24f87f90a1601941948345154e03540e982f90dc20f545848a1b0f3e05f478c40659d563f5c04240158ac6025c29b809f00ca2cc446680e11026047482f81cb002a1b7c01381870a0e03745978f4916661e6c83487df11ce2b14631835b205603ec6b98349018a07b46ea8079152d03760c381cb0ac614dc34b87a501ba0ca41a48aaf0dc603540e086e1179e29f45998623050a302206ec507030e009c2b185371cf21d2c4bd8c631446011c79980d31d8a0a1453e4015839614dc158803f21ae288c24b8015005e2bd4643864719da3ab46848a4106520d6c5578ac5017e1bc406e4497807e14dc24b8b2f1e9231cc60e8b3314820ca43cd8960892f14dc0e590d71446158c28287a50e96343c19488e91d5a22943118647094e2bd208ec5630a6e00b41a8811d0dbe061c283902b103e208c4528b8b20d22ccc2148b2f092e1e3c59a868d09762bd42e6c63f0a2e2e1a25dc4750c6e00d224bd02b18c6141c2b1890b1e66188c1328f2a88531e94319828b1fc504761a8802d0a6e047459782b71a3a33b43338a4119ee2cd208ec351005a14dc28287a50c6604743a5841312c22bd451181631482321c0208d4286fb1e941a8828b0e1a04ee5f08f328127169485b4065813e158c04b853701c211fc032813b012600b40138b6d13be270c24b86ed0975024e04b809f00ca04ec23f80e10ac614dc04981cb08521bb41be8647220e011c29f853d092e12ec28385cd1e920acc28b89230436199c27283291e1e429c3c190691b8a2d022e6c50703960034028860b0dda11fc07085630a6e2f3c55883492056409485388291032290c8348265200a2e6c59c821b042a2cec2d387b30cd60d6c831842100e61bfc832877e897714dc4ee8f490566145c4f086670b1238644f14497808e))) (q (q (ReplayFast.packedGroup 6 0x23be29b8a010c5a07843398ad514062ea44de8507005223bc4fb863f0a2e2fb413282a1055a080c4f689eb109601e402b8e9e97db14dc500862d0dda1ae478786630f0627ac3868ba312e523be29b867315aa280c5d489bd0052141c500862d03c207d4376872f114a2d3c5c688e9127e200c425870d1ba2403c4b982030f061e6c3c789e713da27ac1328a07141210842e28c4b07b61dfc47781f0975314dc500847f056e34746768f0f13ce1e0c07385ad13352b5629b8a010c5a078437687a50cf21c344f6893f197e25344fb897b137a00a4145820292f714dc500847f053e321c676875113ce058c4b0c0e708292536018874a880b14dc4ff86d7080a25ac0e586451dbe36b41ba865113ee3ab427f855f137a00ac44b844b14061f3c1208f49056634a46b989eb140e1dec02b858903da1bec18d89ed1412118c491c26b0f12058c4b1444b8a6e27dc4de802b13fe157c27f8481140211fc34b86271f8614cc4528b4f11d2200c48f8dd10d461a7c4f382790f26112a44bc5371b5a27dc32283751d5a26f401589ff0abe072c36b8a010ce6183404288a5169e23a44018dd113ce196c50187cf04820acc6948d730d7a1dec27085c70df6218e4f686831411196e240853714021a5c33a86790a66112e50480db13d9101636b8537140211fc0f0865b137a141c0148863112e280c3e782410c7a27ac13e890b192618bc4fb851721c215f45b7849306be0dac22582a108aa138c27380f313e227bc0af89ed01d606ec4f384051909242e36b85370dca1bd466a835f13e1225e01485371402078423f86290516306c64982030f261bd44258a0913e22e3475c877913ed218e29b865b137a00a428386d7140218344318a030f9e09044f5805712e609f44258b8d183e1de404e89f700f22dbc15089ec90c714dc500860d0ce600a40f081f50dae11fc14586750cf2080c50489ed1096210c3dc841f171a1de44fb8eb921c203cc4f881f101d623d403a807704c2279c22a8f908ef3157c397465b8a6e28040f0849b13ee13fc2af80310c5e1cbc4528b8d11d2212c10182650cb639442a986f30dea28244f887b908360d7c2318163034e175c2c589e48cb714dc50081e1093627dc317803104060994339865b1406347463a465b8ce614dc50081e1093627dc31780310406099488c81b903ea3f5c13f867513da27ac504808b083e09840308f1f1b9e1ee40f887330df61de225dc7ef10c6094a0a8c6d701aa074c37081cf0ce235b206dc08d18ed021623a8d828097142c3cf827f1991005604b8537002a2044580804b01b60ca40428b2906a20d2452f84bb1559021640885371602012c06d832913b2009c23f80e10dae021452f81cb1b5a2bcc0a886270c262c9c15987cf048234a46b9877b14f60c6c48541518a6e36b4579856703961b5c1948027160220440a88b2705661f3c1208d291ae61dec37286fb03aa07b47288b2d0d062a520a8c0270a6e36b457985671602129c5a7891f113e140c36b8edf0ca2204434b815104ca0a6435184078cf22a520a8c64503961b5c1948027102211fc07085371822084c00181d5179e23d45568079065e2a540f68ac2810b1b5c194853703ea0d140428aac81b714dc4ec802701b6297c0e5865b16521bb44a68b270c820acc44b862b0c262bcc02385171246086c10a866709ca138c1ad9063165a3c3c56181f308b23af451f816d00ee101c0a848978a6e3d2459582b30c821bb42b481cb004e11fc0708367114a024c57980470a2e086c10a88970cce0d6c0ea8b93165a2b0c31087671a790d9e2b481cb004e038429b881f127e39e407f870b02f202f436486cb14422ab41b38e76929b14dc59486ed0ad2036c52f81cb004e11fc07085090c4a1c440238647220e14fc0068051065628fc4a68299152a19e40f380791fdd253629b8b290396086c10a835b20c61bfc0f9841d129a1e0c3c68b2d0b8a40824a6c56901c22e4c08e85a720b91c4629b8b290ad216145798035114a207c49f871101fe1c2c3868a21017a1b243cc8d208cb7072c29b89d9004e11fc07086d706ea191476f8dad0ca2120457985030cb62c9c15987cf048234a46b98a7b0ef60c6c0ea890b80ae07b42318a9511e7058c45fc26b1b75196e2b3802701c21a5c3138d530a66227c4528b4f103e247c73c865b03aa186470482128cb711fc47a8075012a0a3c30a86a281b7009c23f80e10a6e078406d8b270cb62ca42b486ed0c5a219c0498af30a2e18fc40e889704ca0a8464880791529225e29b8f2b0cce2cac3c28b2c903b15a401380e1023a1c3449f8cbf103a1fb2433c02701c2227c4528b8d11ea207c4258e79103b0254101465b83c2009c29b86d70f9e18f41208a7b0cb618bc579857d16de438463382a106be2ab454a8ac300f240b481488428cb714dc36b824114f609f43e781e1004e11fc07089731922212c03c8b8d152a024c1508b6f15e5036e0f081f5004e11fc07085370a1218a41458c91040601d403b80791096213451f8a95171a249c61e841d01262bcc06d8b290ad21bb474d8da711a61c346498b2d02c605e42d387830ce61dfc6e98ebd144204847b58ec081b7107429b86d70c8627a4002860b0ca21a8c35486730cea1e0c59690e11d72171407981f11d7a115413040938ace129a025c5371602204432d8a5f0396) (ReplayFast.packedGroup 6 0x14dc2b386350126229440f8e7901fe05ec05e8f3114450fb636b85790ce614dc31486170c2a186433a867907da0ca424b85150936190c4f48e45004a001400184e30c16151c32885950b2e211c14585090406212c4268c1f124e38dc3c185f902c636e402a8a170f4228a2423c537139e27844df82891c361e840bd83bd174d1cae29b80e10e56260c1458a1702f2369a395c537139e26fc32dc2890c9b05ec6d3449787da0ca431486d70af214dc240821f0ace153c56c8afd005a0a2470d85bf1922212c03a8ce9183e13bc278851d13a2061407c8db9017a01542a3859714310fb636b8537080a0fb424d864313d2438401280050f061edc3058aeb13c619441448e1b0a12112e4238e3687db1014314857903ea1a5c29b8481043e159c2a78ad9151a2bf401682891c361edc2df8c91108635a403a88410df613bc55d81f10a3a40241f583ed05822b42202c5790a6e0d2c19c8aeb15721edc37d8d68843f087c18dc6290a6e0384016831b01262b644c189d0863700b43148537171a219c4258e1b139d087e640821e85f3022c277421f890218a429b802d012e227c42180931c362b6204bc0e11f4e01d414740158a6e025c00a89f913fe28042028329043e25ac0e582f90896280c32082b31862086c012804713ee157c18d8a050dda18ac728431b8a6e19040e582b30436011c4fb855f08b226f428380251e92281c2c48d730dae33543e782410ef60c6c4f581ed21a6118c02b89ed12462822225c2f9039610141948537140211fc4ff8505092e281437686250f4a112c0238647042e086c0ea82651935112e29b840506520be44ff85051402125c50286ed221e18943d2864d137a11fc4fb844b0056194c32b8e511992281c4f581d504ca387400082188c9b072c29b8a0108fe0ac475690750c8e07544fb8cbb17ba227c258897c892f0be420283290dae191476f8dad1d5a194422542f9839610141948537140227fc3068615112e281488782f9140619047a482b308b2086c50389bd004a000c023879b13ee129c45288e9127e41a438281810d921b2c56a42f98a6e225c50281cb080a0ca450089ff0a0a19e44f6829905f2125c02386470435125e29b89bd13fe1e948878a010c1a11fc4fb865b1f86279c45281750b5a43da17cc1cb065214dc01f8ead186a180c4f8833113de03540e3421f8a6e27e42028329140211fc4ff81e10c9a125c501890b140a1bb41a3862d13de32ec37180d503a60be437081cf078e0f5442a894f074e281c4f589f313ca16943cd85890cb201642a387450b0a1cac28b8a090cce09941508237043e27b2485c5371402078436b87cf0c7a242c870872713ee1574018862f1ca1125e29b8a0103c21014194847f13fe14143148497140a1bb41a387a513de2f740e986e110c7194c50344978a6e280431489ff0a0a0784202832908fe1b5c24b854d0abe27dc24d90e1137a1e0c1458c9a892f1b5c29b8a010c5227fc28281e1080a0ca423f8497137a00a414588630c8615f487087230f064352431c537137a27fc28284050652280423f89f70896394466484b90ca6195c37986f50f06323450389eb141227c40b183db1c19125e29b8a010c5214140f081f5093627dc0188e510ef21b9437986f5114a2d3c50489f111d2247c3dc841b092e07bc4f6832704e603c4351819b0cae118c15589ea8c9b14dc4fc8405065228044ff86730c1a19345018c15140a443c1a389ef0dc603540e982f90dc2073c1ea8a070b4a27ac4f2879b0a8e161443189bd0a0e00a413e8f9a90c7145c29b8a010c2a0adc4bd866710c5305629b8a0103c21b5c3e782410c7a43844f5872713ee14fc27f80310ef22d3c5c68803109623bc4de8057128a3d140dc81bb03022b564f78e7713c923be68e8ddc8c9b14dc50086150c1a27e4202832913fe19e44f6864d140a443c1a387a513de1b8c06a81d305f21b840e783d5140e16944f589e50a8e09fc2c28c0912f606044de464d8a6e280433a8a090cf227b420f89ff0a0a101419486d70f7243844fb855f00621de44528b4f11d2200c24b89bd0cb637444f344978a6e0a7c2318163034e066c4f28da513cd101629b8a0108fe27fc2028a050dda443c477896b03962b5460a8a030c823d241598a070f3630c447e862b13ee011c28b821b1a12199c1ad89ef141227c436580eb092e1932618c537140207540f48bd106b627c222cc2b30c82072c01f8c1d08b208541ad869103e5305629b8a010dda11fc28286250f4a1c3449f89371242188434f801d03d2194c32b900513e2281c4f58a0917db0f6c8054ad58a6e2814477896b14021bb4339860d15aa280c7a482b3140e1e6c2c4870d128223ac22c89bd0a0e41a42ea816302ea169c2d589e7141210843de8ba98efe39742314459856619040e5803f1a3a307410a8f0f06b611643a881f295ab14dc500860d0ce62814477896b03961bb423f85050f4a19d433c870d141227b449f8941126e0a6420f88a511d62b544de8fc313ee011c3238c3504361bfc07989f101d62e6c2d385ad0efe279c22c8d0295ab072c29b803f21ae022c61a89e501e6162c4c985d502c605ac2d3815f13cd23be29b8a010dda11fc0f0862d11de32ec7d2893710861b2438687830f4a1e6c3c78a03140e282432f868d1fc226f401489731ca227ac4fb863f085d)) (q (ReplayFast.packedGroup 6 0x15e436b86451dbe151c32885970d3e285c3c180bf0e4e0dbc5514121843e0054090892d20be1a64461c577220d1a6629b8af5005e1a6434dcb31069e18c42ab8b4901251a6629b8af50a0200bc2b384750902072c33986970af21b5c3228edf101a024c24486990d3612cc461894b86520d0419a8c4d0e462abc56289498ce20354491cf8905ea0c5611e83150425230e01785670396038429b855718c6222c42a86df1902435c511817b08920a9c1dc84eb084629f2153c03f19021b5c76f864503960be42778ee7054e0294764867090ab0614414480d8dae3b7c32886450af21c0c29b88c3125222844528ca5103e155c19483410e4e313455786cd0f062ccc7ba8f890b0e25222abc02f0ace072c07085371cf233c40bd86df21ae288a090c6730a6e183430b86150c3219d433c81210aee14548838a5514d203842ab8a650ad20d3c3d3870d128233a44068025004e305c4e186050c064184506817b01fa02f42a3800d0b0e1654028806114ce292c141894a901b15a41a7870d128233a449b853701c2047404b8ffd02c62b5450645578b7e15dc88385150a6e1b5c24d864313d21edc4e18727004a3afc2f88185051a0ca453385970f4228347f1831b911a3b2a090c31b112e120429b855702420ca4406834f06820cd457c8a65167e2a6c5598ac90a0242040e586e301aa0bd40f6842d113e0b1c04b84e10e5520361948897090214dc56c8ae714aa2bac545850121020d2419e81cb113e2a8c55c80970dc6035417a81ed085a1384163872a8243155c44b84810a6e0484406809315fa2a3457c85bf0f4e0be408e818513a120360708537113e229404b881f127e14746788ec713bd04862ab8897090214dc56c8ae714aa2bac5458501210216fc44f88a505f2025c7d3881f127e273c27080771cf21c3451b816302f21e0c218815d02be285c3bf81211ed61cae13082630522089a18dc4810aae0c6c194872b06820cd442385671019211e2bc853714ae2bf455d86450e49203607085790b921404840889f114a025c5cd8fa7103e14744238185051a323403b80fb00aa16ec062880d11b5211e29b89c91396278c4e186fb177d1cae36b85790a6e295457586450f6e1c9a2abc4810a6e00bc5b683ed95fa2a342df82f886371b5c2bc84810a6e0c6c1f6856714ae2bf454686451dbe1edc2df872705f20dbc4e88aa50a1206141468497170a3f8c051854b8f42152a24bc6d70af214dc40f888d1b62407405e8f4315f50fb607086d70af2120429b849707da024c52b8afd151a191476f87b70b7e1c9c1b78aa505f227442848185100a20a480e854b80ae2bec3358a7285f3320417c43ed81c222941f6881f19e1125e2408537051a0a0c1f6809314ae2a344e88a7319021016045842287db15e429b889f114a025c40f851d09ba39e44f1816302f61edc2fa8597137d0c6e07085790a6e2b6452a8aeb0ace140484086450b7e305444f88a50e4a147427088411f4e207c0798ab9139e01dc73c8303146e058c81e421f802a14dc10f831b125a23341a58289005a226c1f68af508ce2e9c2028b310ad21e9c3198e791bb632d2202c5770a6e1b5c24d864313d21b7c00280030a1221521f6c02d051211d42b385010c6a33243d387750af21b5c24b431b8a6e18a418d83ed06520d2c48584050dae126c379847f03c243844e788d10f060a2c48f8cb487db18a429b83ed0a9615342b4872b0aae2b9a395c3ed0a9a152c2bb86290dae126c4f480250006151c2ca8597108e078466b43ed87da0ea628a86290a6e0384016847f03c20ea414489831c36324c4258cbf0dda33a4446892313bd0ea6314853715ce1bb464987df04ca0a2c13f8a8b139e29c4045804107510fb62bb86290dae126c4f480250006151c2cb81e10e550c6e18d890b112e18a429b802d07da1bb45738af91c3614045c79080863718a429b831b06520d2c2028ad90ab61bcc0f085671ca10c6e31485370636159c2a5854d15b2155e01681e10512324a18dc3ed0c3a1bcc2ab862903ea00b418d8c81182a0a2470d8da7109621340b18b8d124e3b2481d87a1196930562bc853715d62b643db85bf0a0242042fc88a502c6207c73c43ed8c5214dc016847f03c2324c728828915b1087e00a853707da242c10f892d119a231c598828901c200b440989130ad21e9c319897b01262bd45d38da7023a0764374868a974f15dc29b8163030a05ec36f8a230a5e2b562cb8bcc92f700b44528b8d103e24fc42580ff1ffa1c3c5b582e90189087e29b86290c2e185430c8675043e15dc28a865b0a9e15a45738b3f005a0a242df8e1b109632fc6748c1f111a248c4ef8509030a24f40518a4500aa289c2cb8d7c924714dc01685770082305c302860320c2289c0bd9077017a00342a380610b2a2a048478b3c8cb714542bb8537005a196c39580d30b2e151c301849309c62f342f881630f06369c08e828915cd196e01685150aee14dc297804109c6139c60b860520c2248c573865b144d248e01689230406369c4268163187a31a42fc492384ca1a7466f81630239087e44b821e921707d429b910b06962b9a44bc5370ace15a457c43ed8a6e15e436b83ed125a2334144802d1136125c57a84670936190c4f486df000a000c284818510ab182c2a386510b0e165c66680551445125e01680e10696) (ReplayFast.packedGroup 6 0x3ff40b1816f0dbe288c520859700be170404480b70bee1ab427741f788ea159c28d834b0a6e15e436b82410c7a1f347278a7d0e3a1b9414d8093092e07dc0ee81d9158a2a5c1ac8691155e1ad478783b30ca20a8c1c986de892f1b5c31e85790f9a1c743728537048229f428d88cd1026038424b8b9b11ea152c2d3868d0d2217e459a8a970b6e01e4520819d0dbd125e13d80e1069620644218e7901fe07ec0bd83158376031214dc0e1113e22945cd881f0b4e39e40b185f8843f14dc10f849706960a6c57b847f03c2146c18a86230c5a183c57c85790dae09043e68e4f14e61c7413d86170d32152434d84e90d1a1a4475f8afd151a2bec3c583bb19111a6e28d85790f9a185c29b86d7048229cc13d871d1c9e03841a5802d09021ad4787865f15f61a6c40f888d1b62348c05e878b0a8e2bf42cb85bf143213bc2fc805900ea02945e389d08d3714dc2408cbf0fda07ec03a81bb09de2a942df83590e011a6629b86d7048229cc070802d0902040440f8819197e152c0fd868d03761c041ac8aa48c2f14dc0b1816f0bf2170451c454b91ea2e6c03a8c40862b14dc14d81e108fe2bdc1a5802d0a96225c57c86ed062a23f43c882508a9714dc0f0847f0af21b5c120863d0f9a29cc38e827b0dca324a14dc02d0a9618bc239802d090214dc07081e101260a6c44f86ed0de623d459b8b3f00ea146c2df8c648727140c0c283928a971b5c2bc862f0ace0d2c29b80e103c2024c4528b8d103e212c73c80ff040605ec05e827b0a8e165c5128241141d125e10f802d0a6e2b6457281e10ace18bc28d8e510dca1bb43798ae715d615e43468fc8843f00b4339860d0c2e185430c821f062b0d2c2408537062a225c14d8af715f2146c04b8819126e210c73c870d087a080a21bc8a5171a24fc425870d04061e0c7f843158696120429b86d705362bdc070851b048218f43e68a730d6a09ec32f907304062bec03a8cbf09de22342df85c115fa28e43c5816f1a450a6e2b3834b0a6e03842538983113e025c28e82918a36277210fc6190c2a185c30684810a6e2b64572802d0ace024c28d8097113d048600a821f02420a44496905f118614dc57a802f0d3614dc57a802f08ea14042b3848103961a5c2bc86d7101a191476f8489095e12cc4a5802f0ace038434b855710362d6c14d883d0dbd0a6e36b8edf0af2072c29b8c81007e0a9c86b8c2f09d6288c05e842302f604e41dc8a7c852314dc1488577220e2954070847f053629942b486ed069e1e9c3128ad511fa24fc4a08013124233a408e8cb519e2058c1328c0113850a6e2bb91070a6e1b5c24d864313d2270c0128005000614240c2828d0c16151c32885950b2e299c50687a100aa110a148c29b05220ca41a78341066a0c5429b889715f22acc313850121023e245a7891f086e2a041f08699167910de1418e26862b1a5c21b86d70af214dc52b8aa51576072c3228edf01aa2efc7c482f5189a0c5433844378a6e159c313850121022d3c48f872b149e3dd42ca869914cd0a4624086970a6e0a440128013005e2db452b8c810396418450c817b086e18943078af90af21b5c76f8c2f000e0a9c2d384eb18ed0a9e36b8edf0f8613b415344378a6e295c0e59061143205ec23f80e1086e225c57c86ed0f4e23f221bc53714ae072c8308a1908fe1a5c2bc86d718be3b7c63888d1185e20bc48f80bd01aa10dc55284ad09523d1a148c47f0a6e0a4431186250c4e183c3098a5715f2072c2bc86d70c1619442a58549191627442848185051a1fa47ba8547154a034c24b8a1919c72e1466bc0551b711fa614685370b2a165c57d8a190f421fa47654c8b8dae15e40e580e10d2e14dc640803f21ae28640bd8c2f017a001c6d8881f0fda01d43e18c77816a16fc2e0826515fa322c51c4c2f8a8e00342ca80610ce1152e23f80e10d2e14dc618881f103224843f68b9b00ea169c3e189d10a120a340c286510a6e20a42a58e368f87320421186710f863afa148c5370522225c63b88a50126295c57c8c31185e2b5263bc0e10a6e207c49f8e7919e205ec56a8a6513be31d668b8a2695ab1bb476342918d2e14dc2bc86d715aa295c0e586451dbe317c63a81d503ce07a45468abb06c6313410982910ce131d60708ad518e2207c36b8edf039615e423f86970a6e23444498023123e01d421b84f10a12274486b8423143219c40bd85951e2a36c2638c47f0a6e248431084370ede142401f89d098bf1bcc37a88468edf19140e5853703aa07a410b8363157510de36b8edf0ca211fc29b872b0d3e1a8c1b184370ede2aea618c1cb01c214dc73c8cf102f6274486b8a1895ab1b5c2bc80e10a6e159c2809081114a2d3c40f891f1cf203fc0bd80bd0a8e16542cb8a290d331e846b0429b8a6e2b6452a847f0ace00bc31385012102072c5a78803123e1a64194872b15ce1bb41a48e511546075400c81e71f122a2c56a89cf053641d256ac5010ace14dc56a879915d230561f083e314e2285c5a4c2851f052b56280853719921a7c142865314e20f84574472b8af21b5c3228edf0e4e194473f46998a02159c3139081169e247c452893f103e227c017847f01c214dc73c80ff02c61a6457386ed19421c347288b9b15d61e0c3cc81d503ce07a42d38ae915162ae42ca8693085a17dc3be84e10e621caa34cc0bd0a6e)))) (q (q (ReplayFast.packedGroup 6 0xa7434882131e1e088e1948c68843f14dc5728b3714c6230c0e5834f0ad214dc0708b2f15ee311c0178093114a207c6788ffd13ba435c51241f7832614dc2bc86d703ee146c31e82410f9a393c38e83290446082482f8a4b043e126c4f489331ff62dbc4e1842b004a138c273864904ca0ae40c280570b0e16542cb85f90ca2092c5338a0d03660ef40a38393104e0d646d880bf149d082636b863d0af21f3438e8e4f0482146c1e6842b0a86165c0398208843f146c3e686d70af2393c31e871d07fe03841118329048214dc115821f0856150c2cb80730ab601541048a4b14ae0a042b3850310a9082631e81cb06c6003438082091e19156e29b8a19141e159c281828100ae2152215c5470be2339406985c103650ffe31e8537005e2db41e68a56843f11fc07084810dae18f42bc87cd0e3a1b9472783290a3614dc11589d11386159c1b189cb043e1c02115c47f01c2120436b863d0af21f3438e86e51c9e0ca4120851b0a6e08ac2c3859706fe0f345258a57141a159c02c83b9053639e404988191036184c5ad854b0d1a04e438080bf06b2293a1e6c363056a3c34380437f8a6e058c0bd816f061317e42e08a0a8457146c29b85470be2339405e80070006169c2758163016a411415a856714ad088e36b863d0af21f3438e86e51c9e0ca428d8537125a29542ad80e108fe36b41b1848115b22ae43808567043f07a42df868d0bf2152c0b188191cf107de36b85790a6e2b9453181cb1b5a191476f8af703ee2774281821f0b0e150c2ca8597167219c451283bd00aa088c1948341066a1c8c5588923158d088e0c285371b5a2bdc01785670c8a072c07086d71cf2215440d826504ea2d6c54c8d4115620dbc1098f8905ea07b41e6421f8a6e27740c28dad15ee140c017856701c22cbc36b85791eea151c55880bd01a60d0407d8a252186206c02a83b50b1e2d6c6a041f78a6e36b457b802f0ace120436b8edf03962cbc23f80e10af200fc15390d7185e169c2df8a25017a2cec0bd86f32089064e29b81f70aee14540c9892d165e0d2c5d380e1005a24cc31f84e51c0e001400180410dbe0a1c10f8b310ad239e440f8c63170a32fc4458d93003201e40fd8a97052e29f40dd8aaf0dc636ac2a3865f0b2e2ccc84b8a22843f15dc31f8e070082000c002893309ce138c272851503ea14dc36b82410f9a3f244a98e4f0a8e29f45b785f91666161c2cb805705720eec51181b3092e0e4c1ac8aae832707dc10f822b061215dc31f8e070082000c012893309ce138c272846b0a2a14dc07081e10c9a088c2a086e30dba2f342f887830f760dfc0c9869b07fe18b459e8ab30b1e1ab21ffc287030a0d2c29b8983191e15a4559437f830a0d2c29b837f052e10ac316860d15022acc5228b3f076601dc1ff442b850e0784070834b0a6e260c839856900ee29121bfc185069614dc1bf862d0c1a2cf45598a9b148a2cfc1db807907ff16dc1ff437f850e0784070834b0a6e260c83985690ff9088e143818503c203842bb863f1c0e000c0028025126611ac1a581f50a6e10bc6d585470ca2197c2c385970f861a6c02a8bc700f201dc406862d15022cf45598a9b148a0e541bf842b04461e2c59f8ed3061a0c3c1318161120e1e0c3be42238776348c669888d111e2224366885b106232944948237026e38a442783890445209e40f881b18c6216c5ad888b046e04dc21f83830446047c4138852872b3e2417a83e707220b1c1ca80f302c120361438185069614dc4c182030ad2212c4228cbf15022cf454d8a451062215c44683bb026e3b2c21f823702361e2c1f5821d167e3b4c0b087e99ed6098a34dc1e1069614dc5138a290dda18b43ce881c8c9b0784271834b0a6e277c2b486ed0c5a19342a08bcd0be2058c3c1811c8c9b0d2c29b842f0a8e27142cb827b0c9a26fa184c34b0a2a15dc29b8b3701c200b40f085690dda18b44c189dd0a5e01042718c170c0a4184512817b023a1e0c3ce85f10b2a2ce2115c21f03ee14542bb81f50dae126c32189e91c8a3fec0128005000611ac27184e70c16151c32885870b2a165c11582410f9a393c7e48b6f0bf2099415c816303660e4c186835906120c3c0b082630236087429b80e103c21a6c3e18a6d1426015c1dc8b568f8714dc3568a0f00ae3a62356c3b500aa125a34dc537137e27144e480591d310e4e07981f10e0210c44a8422b8ca21b5c381834b03ea14dc4ee8a25167219c407081e1030a0a1c1de805504562f1c03c80771532290c1c981fb092e2ac40df883f125e1b3466987830e4e1c741ac81f10e021a6621886178efa0b061608732892f350405f882d18c641da1c9c3bd030a1b5c29b884b197e20c44468d41026e3b2c21f8ab102361e0c1f5872702c20d64079421f83ee14542bb853715ca00b423f81e1126618fc27284e31c0e01044e7821f12162b9c2b486ed0c5a20743c18f0f0bf209940b18da6843f14dc2bb863f1c0e01044e780031266139c27184e50a2a07d436b82410f9a19247e48ebf1c9e151c5388b6f0bf2194457483290b0e165c13e80570572058c50b81b3078a087c4178cbf10b607ec11b81bb043a2a8c1ac81f10e0210c4131421f8a6e350409b8aa302360d640798ff50e0107de29b8481005a087c4968b2f15ea0d2c070851b0ace07dc59886370126229440f8e7919e2) (q (ReplayFast.packedGroup 6 0x64c05680e10dae15e41ff8e590fa214dc2428475009e0594194834506723bec3938d690c4618143728093113e094455789c91562078465d85030455094606a81cf00e60032115c5670a6e19d40b7828b0e2605e451586fb142905be29b89cb0df6278a0b2c567032602b436b857907fe396429b816502de288c36f81790a06015419587e714822cbc0cf85c1188905be23a856701c21b5c2bc83ff0fa214dc0f0862f0126229414d8867103e1b944df80ff177220ca0b2c567032602b436b857907fe396429b84f10a36137c26e84e102ca2cbc51186df02f21f9a0b2c4750ace14dc0f0862f02de34e44528b8d10ce207c42589dd137e39e47eb81b502c605944e387591382087e0928dd2832702b407087d10af214dc0d88c8109361d447648cb90bf2169c27585c119be099415b819315ea2a3457e8a3915ee11fc0f086790de601fc3148fee8327038436b85790ace11d40c983290e4e35a431186e5200e024a0c9c53702de2cbc54b8b33166a140431a81d90cfa1e1c60d416f83c218bc1018b8f012503f600a80fd032604842e4853716061fc424f8b07112a236c234821f14b2230c576802f069e1bb42b480e108fe18ac680889f114a2e6c40f893f1cf21c340b787910b75087e0908537160e0d3c58186ed0ad2038401681e10c5a260c4e98c8103ee15dc0208c170c7e2c1432d83a883ef14dc58181e1005a11fc2408aed012e227c43f4193802a15e436b83ff01fa048429b8b030fe2286c44a892901c211a40c98aed0a2a36b424d864313d239147fd8a5913a6009400184e309ce0d2c2a385870b2a2c241de81c3160a09043e68e4f1f9229d45b785f900a60ae40d9849707260d6455341c3850e386c3d08cbf0635064e29b8b030242159c017819310fe340452c862704122c120c9c537005e159c2bc86d707fe286c0bd80e10e0622844528ca5103e39e407d832906960d0405e8a59154e1b342a386451dbe3e242c385950e4e19441d38e111611048629b8ada81fb005429b8121032607dc10f851b01fa15dc31f8ceb1c0e3fec52a905f14ca00940028003008203842b486ed069e270c0c28cf11046318c61e888b03861e0c4d3870900ee01e4364860b085e0ffc2a38651149628342c383b900b20a0441341c38a3614dc40d8f0f0d6a2834132865f212e299a07ec51b0456225c240853701c20dfc012802f16da2bd452b8af9183a0ad40e5864103860d3c10a906114e628641dc817b00b209443c187bb0f8e2bf457d858f01fa02fc5528d4906aa1aac55d81f307f20be42d3861e81fb03f45f3813884a314dc57a86ed0a361af472d869104a206745468791147216dc644437f81c2146c1158897090214dc1e6905f15ea2cc40e5864108ea0d3c2ab881f1032208c61e837f0f762cd43748f7317361b242d385b70c16290435584ef00ea022436f81851b350dfe2ab881f114a11d432080e10a6e0ff436f850309120dfc259853d10aa10bc1408a7c86ff140c5c284750a3614dc40d8a2306fe366c02a80a300f209946288a9687fb19040e5851b0a6e00fc15a8e5b042a1af40ce81d50d2229043f6807f152d0f3644b84810a3614dc1e6853b0a7a0ff43c185e30f761ff40e586410c1610bc35586b109de01d42ad86ad0dda0d3c4d381850f8627422adc6410396307401f90d7065208540ea855a87fb120428d853707fa1904217869b0d5a0d3c4178163030a05bc2fb85c113811ab623f80e1112e14dc57c89df15020614281828100ae20b464687ff0c1e184c47a854b00f21a4454d469b8c82072c23f80e1112e146c29b8c1d007e0ad41948e5b042a1af40b1869a87fb225c29b8a6514ae1ff41a7862b01261e444528a69103e16fc82a8e78879b225c240851b0a6e1ab41e687830f761f1c3fe81cb0c820ff4305842f0d560ffc40686ed069e156c309811d030a05ec4df480d88fe038444b853715f2289c4ef8b3f150205ec28180550de60a044168c8d0ffe184c2a543ff81a63cc21fec641112e1b24371860717020ff41a78faf127e25044528ce907fe30c21fec8970a6e2be459e89df15662cfc54d81850a060d041db827507fa201421f43cd8d5a146c1e68641107a1504406483d8a36190440d837f039614dc305842f0856197c2a1882f06520d3c1a0833515662b247c482f5058e0f9a417c0e1112e120429b8e79103e20645c2882d0dda20bc34882510f2204744d3862b151a01e44e8482f88fe14dc787854b04ca0a7400c81e71b26271a416c53715f22a0484989de9037146c06985970a8e20362f886071eb91ab623f80e1112e146c35687830f761ff40e58641183a00fc15a90d7065208540ea855b09da1a443558cdf0c16058c0ce86c91cf2207c41187ed187a3ebc326455b88fe038444b8481101a1bb42a58819113e3ff42ad480d88fe038429b8a27167e05ec3798e790a9620623fec8970a6e299452b86ed069e1f0e3158db501251ab623f80e1112e146c29b83cd0396190460e803f056a435c1948e5b042a1af41bf869b833a075433986911cf2207c40c87ed0c9a1bb41288cbb173616dc3158a388c9b14dc522807f1535156e29b8a19144e0ffe3158092879b11fc44b853714ca295c376834f0c560a6c049422b912e120429b892d14aa2b9c56c847f03961904376907b005e024c44f88a5012e24fc0ea81e71516) (ReplayFast.packedGroup 6 0x87e29b81d503ce29340e582b120e904760178567190206c43a8847f01c2047429d8193015a1bb43158093113e22945cd893f1b91064e3df8efc823b00bc2b38c8103621d4423f8cb9015a1bb43158093114a0a6c49f8c68815b14dc5328a9b167e11640f386830de62cdc3138e50813301fc29b802d015a064c57a8b310ad20d4410f86df023a058c0cf81a91cf22904511881f00ee01545c2809904fa0a2c53e852d165d04761a885690a2a15dc016853719722cd4374831b052204740bc8a230b2e05b42f985c114810a4628a85770a6e188c319849305222cba18dc5370f061e142fd85951665087e28a85770a6e06c43a8852f0082300465c8a9709c6381c1328b3503b217e431182030dd21e0c5d24193805a038429b847f03c2064c10f855d0a7615dc57c83510c5a0c6c0b1819f0bda0c2218dc47f0c5a0d4437681e10a6e274440e8783090200b418d80970bee20642e08e7902da28e218dc47f0c5a0d4437681e10a6e274440e8783005a038428d84df09ba138418d8af705161e343ef879920e62bf45468afb00ee107c1ee8a3902be1dfc7e3845e843f0384016847f03c2064c29b821f06520d441a2840f13be2acc13e80570dc63e241ff83c7144e04940bc8bc700ea01dc522819f0b82374a10fc0e1005a11fc0f081930a6e087c0b1819f03520c6c18486230c5a18a44ef8af9148a289c59b8ffb00ee01543e986bd04ca3eaa184c1e108fe00b40708537061215a4376811d1cf2369c3c1881f04ca1fb431086730d3a3c3c521807713b90c2629b89df15f2291403b8c91051609f459b852d1501087e070802d08fe07840c98537043e08a4311862d0c522be459b84930523138c7e942299972078423f802d01c214dc114854d0ad2225c4ef8b3f06123114148430983c211fc29b84e30b8224cc5228b3700ee0a2c64842299972078423f853704521bb418487830fa6207447e89dd0cea278a184c6ed03c211fc01680e10a6e17e42d384e913362e6c4608fe71032210c3108e7904061a7413280951e1e2772114c1e108fe00b429b89df167e1bcc11487d30523325c59b422981c214dc7cb85f9144e169c0bc8d34843f078423f802d0a6e145428d831b15f2274462385970dda33943c1881c832714dc0d88c810ea2064c29d857715f22a3437683510fbe2bdc3e982b71e1e13a46b74193990206c429b819306520d441a28af9156614bc6008f8909c6114c2fc4193843e32040d887510a6e064c2a68569112e2a6c29780410fbe139c62d8b36843f14dc311862d15f2010460b41938362320465c87510a6e064c2fc8783043e311454c8b3b166e1bcc34188fc843f14dc7268a9b153e1bb433a88fc832714dc27185c10a5e28e45468d3315f905960f0802d113e2e347d3884b00ea37e410140ad805a038429b856708ea02b44668b3110260d4431b8093113e22945c6881f109639e407f8163017a059429d81930dbe05e451180c5169a3a4453e41938a6e32043a88a9703b23f5c47a8203165e01d45ba4165805a0d44452881f1cf2058c07080ff127e14dc466881302ca1b7c0b681791482288c06285c10b3631145998f21165d05960168351114a207c73c8163171a212c29b8c810ea232e454b8b351fae1ba459787d3053502b6242848108ea159c016853703c218bc049889f1f4e01d40b281b119023c4405680970a761bb4379864d167e17043df85f682cb00b43178093171a212c5a788030ace14dc0b28351081e277c13e80570a063d140bc822882cb00b43178093113e0784242848108ea159c29b886713be1bb43a58291012d02b6242848108ea159c29b81b1190232e404b86ed0de62cfa03fc6d70af20ffc72c87d10a6e059482f8a0d08fe01fc4e18055015a295c28a86431c8a43847fd871d09c6139c1af85f914a207c43808455033e11340f48667145a098453180771f5609e452640ad9cb214dc36b857907fe0594506905f00fe270c02a817908fe02b407087d1090a159c281804f03260ca477d872714c6188c3028fc304a22294527881f1bad064e2b38e590a6e1b5c2bc83ff141a01fc4e18179015a0cac73c8a2d103e067c2e088a5188a354c531407f88fe02b40708e590fa215e429b81b11902126c3a88cb90bf2295c5268a690b4e17042b381e70de63f9c03f8a2c82cb1b5c2bc83ff1cb21f4429b819302ca087c194834521c21c9c0278aa50c0a094210fc165032602b407086d70af20ffc3e88537043e2bd451186df0a2a190c72290e102f2319c23584e306be2abc2fc8ac5017e067c0ee8db106aa290210fc165032602b436b857907fe1f4423f81e10636087c184837f0c7a393c38e835f0e0232e422a866686ff02b407086d70af20ffc3e8853715ee28943218e4502f2319c2718ab10bf202fc0cf8db114860d56813881e86131b5c3e885790a6e27444ee8e4516de438427184551fa5087e36b857907fe02b40c9816503c20c6c23f80e10fa214dc314835505161424839820300ea01dc03c884b183e0c24051805100ae01545078a0b142207446e7819f0b82087a184c53702c605e418443558d2e1b5c72c87d10af214dc4e8864313d239148708ffb0e3a001427184e706be1b9430585f91d7e07c43ef8455089a19c44e38bf51d810c6e29b84f10a2a146c50c89d115ee05e402a828b0c5208ae70b80a282cb))) (q (q (ReplayFast.packedGroup 6 0x38429b85570b36230c51c8a1900ee01547d38fe7178e1ffc2db826501362bf4284866715ed166e013847f01c214dc5168a0d00ee01547d38fe7178e1ffc2db8265013629a4284866714c5155e013853709e2145451c8a1900ee01547d387ff01350a96056829b0752009c08e86ed0ad211fc0708537054a0754309801903ce07a430c840f05221bf42ab81cb11862a3455d829906b630d420b832704260c8c00180f10c0617040468dd304b20e7c2adc22703820b2a2abc40f0a6e293452b8a510aee105c2ab85a709d617042748b9b145a09843ff816d04ca364a2abc537188a17e42f98a630f061f2c2cb850914ce2834329817900aa1a7c613809a881f14dc28a84df09c2295c5468abb07fb0a646b542a58752009c376856901c20a941fe88c3081e188c62387d305661af42748c45092f14ec6b7440f852214dc57e847f092e14ec20787ef1fce23c42d386751ade2bda207c48108fe14dc03a8077147217046b7840f0bed125e148853715fa11fc24b87ef1fce23c42d38675188a2bda24bc48108fe14dc03a80771472170462285f9081f13bc57b87830f9619cc2848bdd0ca62bea1fec2910dda11fc29b8a5714d215dc2078c4507fa1894531440f8a6e169c2e08fe700ee28b21fec537188a17e453187830f96142433a8bdd0ca6299a1d4c5371386230c4e842a58dda15a423f80e10a6e145428d89d114ae311c57b82a5151a0c6e03c86791fdd0a9626e851508fe038429b837f053228e40b680771f4e3f9c40c85b71cf22bf419487bf1dd50a6e056847f01c214dc2428567005e120414d86ed0c56024c44f88a5169e207c49f8803054a058c0cf81a91cf203ec078832906920cf405e831b012e075400c81e707fa0ea44e343fd8a6e140c04d805700aa28345098a0f0dc607021d4c5371386272c4e481cb18a61b841a986fd06ab1ccc79d431b8a6e146c2f685e70a8e1b2437186dd0e0a2ac43cc8ab4854b038414d86ed0ace11fc017862b0126227c5cd85a7169e247c40188a5127e02b429b831b0a7614fc29e835503aa00640f381e90c320a941488d6f0bee1e0c3e5870d08a6124c19483490a060ea42cd8a98875314dc14c821900020ea459d8ac7156216dc20b81c106a6290c113808d04b10ea628185370d3e125c3298de115690a9629b84f10bd60ea452689c715120d6c15284630832106c51885b7153d0a9629b8265054a027402b8a6a8753138426f84f10b4e14dc1fe829906fe098420f840e86ab02b414d831b01c21bb42b3847f005e18ac049889f1736169c24284810a6e025c7288fa70a36137c27085eb0aae01dc03c8355079a2a6451886751ba62a7c2e1842101e61df41ad8dc11ea10d5628d84df0aae01dc29b83550cea298c1bf8a4286ab138426f855b05320dfc1aa83a88ab714dc5348a2d083e3cec3bf8ebd1ba61bfc1878f6b08be0e7476045578a6e270c4ee86790cea271c4f1829906ab107c5d4431b81c21bb42b3847f005e18ac049889f1736169c5a7891f100614dc622831b03aa00640f381e90c32155c2788355138e2a642ad8ce50f061f2c2cdc69f0ca62a722adc5370b2a165c54e8799092d155e62285370bf217cc3c187cb0b2e124c2818497144a05e471c44978a06159c29b869f0972194c5da81791451124e29b89dd13c214046b044538a6e270c5318a670a0635821aac5a70a6e13c426f84e107fa0a641bf835504c2103e20b8acd0b6e28d21fec5371386294420b826104ca0a4c04e805714950c6e070856708fe00bc049889f1736169c6228485090214dc04b8e511f4e137c270831b079a0ff46bc89dc87fb14dc33c8675138e2a7c03b87bf146217d46e985c30842165c079877d024a0d6c7a743cd8a6e293403c89c28637138426f85a7188a14dc18d829906aa0dfc1d486750b6e290a1d4c53713c601dc524437f8532138426f841d1d7a09840f680f286ab138426f87bf083e3cec2fa846104be1d345aa431b988a14dc4e18a6300ee19d45168a69083a3af46e987bf17aa3cec3bf8595120e1fa214dc02f015a11fc070853714ca277c0e5829b0a7614f418d86230c4e184c3058b370cc6146c3e982b30d7a2a04274869100ae35bc4798a9a8637140c017856708fe14dc049889f169e247c1bf853706aa14dc03a807700f2291454d85c1083a3af414c80f306b607b42318bd104c21e0c3e58b370ce60c6a14dc02f08fe038429b829b0c46189c3098b370a361f4c40d82b31c7a289c35e866302f201543488a81117e2a6a14dc503005e159c23f85370126227c5a7891f05360dfe0b1819f0352291451380771ff10a6e29b829b06ab3e9c81481d503ce18645648a9b06b60a6420b846317a21e0c3e58b3706371a7c3298b3c8537072c29b807500ee01e45228a9b0b82107475e8dd3053203cc1ad81ed08b6084c12c860307320ffc09240ad88fe038429b81b119021d4414880ad023a15a4376821f053615dc883852f008230045268a6909c6139c7038c5b04ca1a0c2fc862314c63a6c65d87830956246c350429b8ea214dc52b829b08b239a4312869509d614dc2408a8d15fa13bc6998c5c853714dc52b845915ed087e29b81e703d2087c526835b1511047629b8a6511862be2056c1b119020a443a8847f090a159c0178481023a0ca410f80ad0dda18ac04b889f01250a4665c853b0325) (ReplayFast.packedGroup 6 0x2b42a68565193628143c187a11d7e281a056c50100620a2429b8a010c5211fc7ec8cc9015a1e9c50240fd8a6e2804339867905f227b2078c795195d02b62808031051214dc5008629169e2e3448f884b07a20cfc4f78f750b2a281c3d08132812f14dc50089f909e2145428e851b09be137427089f7137a280c0158627012e04a4078896b1cb228143768565015a27b40f386791ca102b629b851513ee13c4500851b1406189c28e89bd0056396450285651fb2227c37684e109be11fc07e89e700ee039c47a8b9b03aa16dc0568a0881fb13740cf837e81e314dc4fc84f109be1374270851513ee14744de851b1406025c094802b140207d4145804f01e228142b2874b0b9e0ca41a381b913de1b8c7c483d504a103c628a851d03ea013c29b851b140626f41458a0103c227e427884df09ba13844fb80970252189c015847f0af21b5c1ff89e500aa03c42a6854f02c2279c07e831b13d9058603b8167178d03f636b857907fe1f440cf8dd31d7a339409280f30a861d641af80730e4e181400640f18a6e14744de89f90dae15e41ff89e500aa13c426f84dd09c214544fb851b1406025c09487d103ea013c1458a010c4e00ac23f8fd90b9e32345a781b902c6059c4018ce513ce02742a18dd300f2003409289ed0eb201ca04bc5371402189c015847f051a025c4b581cb01e228142b287a71c7e33241948337068619d433c89f113de28244f681ed0dc603547c482f5058e10b413082630476089a078c28d0a6e2804313802b08fe15e436b86451dbe0ffc32889e502fe015464680a30a9e20044048b5b124e1a8c71b86190cea19e43c187a1178e28244f68727140e01dc392836f0b2a279c07989ef0a8e10c40b083b5017a046c80f4097805614dc50081f5012e281471280e58aca1d2a04bc537140207841468627005611fc2bc86d707fe27940bf8055191a028c2a6854f0ffe200c5e38cbb16be01dc03c867507a2279c4f68a09066610c44b686fb13e101fe03f80fd002a14dc58187f108fe225423480e514b2072c72c88c3160e120457688970dda18ac017848d113e229449f81f7012e07540f381e90c322a3c55e829901263f3c61a835b0426274c58280030c06143c0788ca10f1a0d246648aa7050a070453a40f18a6e01fc00a80fd0fe2225423480e514b2230c57681f7160600bc23f8e59160e18ac3768481112e123444f809703ce2a3c04989d31f9e2c1428781e9157a0d6c0e581d50532084c3018601082e03845cd85a7169e200c24f88db0b922c2c2dd87bf0d261df406d893d08ba096c07882850736361c53a9035059507de72c88c3112e14dc5818b070dda11fc0708aed0fe22254234802f0c56123444f8b9b114a127c46d85c90a3a146c26f84e113a62c140718abd028e07540f383fd151d051e23f8fa7197601dc33a85ba81cb14dc581802d028e039458385690dda0d44316829b03ee15dc152822902c6067c18442a58aee14dc58181e108fe06c40498c0105222a3c1328b0b0d06324a072c02d03ea14dc581847f0af21f4436b8f97143607ac14d8aed0936190c72290e113a63fec63384e309ce0ca41af8179154e17e455e81f1017e067c22684551b6228ec130881901ca2a3a14dc537160612142b3862f03ed07ae3e885790a6e2c0c37286f51ad20d7c55e41478a6e2c0c0f0802d03ea11fc27885150a3a146c57689d3009e2c142b3862f10fe0a2c43385cf06520d441a281b9160e2a9c2bc86d707fe0942071c93f103e1bb42b4833d01c63284460810102da16ea056c2991d0502660dc860a812706c43a8407f802a03f403f8537013202b4466905f1662204c0e588c30ad22bd423a802f0536075400c82a50dbe024c0b18d9b0646207c3188e79165e0ca46b94093803214dc4618af5005e11d42b480e1028e0a4459a86e90126169c2e088c1148205b46cd40938a6e0a4459a832b0dd2140c00c802f0ad214dc2ff87dd119a204c0498323114a2d3c0bc893f123e288c2cb8d6f0bee2cbc3c18d5d0e1a078e19e81ea828f14dc4618af50a06006401784750ad2233440980e10b92146c26f84dd165e18c4049889f169e247c191816d14820dfc0a38a971736078c37286e9158a2cd420d905a864700bc04988a5103e140c23a856901c22ed473c80fb00aa0d24062414789ba14dc46688df028e0dfc2dd8a970f1a3572152c1d5039614dc0d88c810ea200fc6028a9703c62b1214dc53700fe0264056905f11862bd401784751662038414d86df0a060a940b1819f03522904511807700aa1fac87642a58a6e230c57a802f08ea2cc42b480e1054a0a4437e8b350dd20c8c0118fe70fca169c049832b8c622cbc24b8fd28647072c29b807500ee01e45208a970b82107475e8dd3053203cc1ad8c3503da0c8c001821304b20e7c301855a854b14dc4618af5005e11d4070851b09ba2cbc3188093113e23d403b807914820dfc54b429b8a6e230c57a802f08ea03840d88c8108b239a459780750c62008c3f28092815b14dc056829b023a15a437683a9054a058c0cf81a901e2155c0ea81e703d2103c19588c3151a2aec14c835b082e361c19386fd0f7e1a4c79d845d1c0a0e5c1138bed0e650cae2b48537145a28345268a5100aa0d4c19585091f9e298a1a9c4170a6e0ca41a48327149e1bf40e986e106a60d522abc02708fe)) (q (ReplayFast.packedGroup 6 0x1e40ec8271097502963dd85bf0d1a04cc2fc80a509dd02b62df8128812f1b742ca807f8cd6392200ac0150a6e01fc4fc8a01012e02b407e8a030fa63f3c4f681e7049e26f40d4896b1cb2230c1598a0513ee3c3c376862b005615943398e50835314dc07e8a031f9e27b412789bd00f228040f3847f03ea07bc138802905362814376862d035232ec4498c930ffe219401183290676364c12a80d713e2058c1f5832705221bf20d4c53701fa280c12789bd00523f3c4f682711402079c3e9847f0ce61a0c7878a09055a0a444f5819f0352015c4f3829513c9093e3e981b1056e337c2768f0e81fb14dc500847f01fa26f428482a912d639644618a05090227dc376862b005615947e1889f169e200c48f82f7049e006430c809d09721a8a127c53714023944127867913d90bde29b8a010c5611fc2b28fc3169e247c44f802b0dda072c284828504f227ac4f6824f03d218644f88c350002387450386530f321a7a127c537140211fc72886730cea152c1278a08855314dc07e89bd0a12280423f81e1051600a414d8a051d362824148819f0352279c4f282a580aa0a5214dc537140211fc2bc87d11f2e279402a829513ce067c673429581ce058207ec537140211fc0d88093052227b450481e70cf21bcc07e825b12d6396446182b1140a27dc676862b0aca39444f380111a65096e33c862904e6048a07ec5370f1a1e1c5028ec9140d02b604b8537140227e44fa80ad12d6230c24089f701fa280c1048a050dda18ac2b2825b137a00ac2538b4f10060a5414d801903ce07a46c989ed13e241f4348808d0b8d0a6e01584a7169e200c44f85030c8214dc500847f1ca219cc2a58017013a015c4f582a918f50a563208537050209d44f5904b13d9096e29b88c313ee1594500862b0dda190424081cb08fe00fc60e82b5065208540ea813314121e4438688fd127e24dc34188a513da129c0458011051d04ce3dd904081fb14dc056896b118627dc24089f5012e280423f89f90c4e140407e89bd00560a340998a050dda1e9c2b28fc31992227c33986190cea19e42a58a0913da093e07380db13cd04ce1468537118627dc01585011402189c2bc86d71dbe0ffc32889e502fe01540518809124e1a8c33a8a090b7e04ca07ec537015a25ac46189f713f214045008627090227d404b847f049e281437687a70aca096c07e80130c32332207ec537140211fc0788123141216fc07e425b8a6e0a0c13b89eb080a27b2127c537015a25ac0e590d713ca230c4fb89f90a0228043138697090227d404b85790dae0a9c3228edf09d616fc2e084231412279c4f586710f2a19d40b483b9050631341948c0e815b14dc4fa8097140211fc4fc81f503c202b44de8029050e093c501825b140a1bb4712862d0406324c0fb884d197e19cc4fb8c3d111a15dc31f8c17000a0a5450487910e0e1b241ff8dab13ca197c84b8a06852b14dc3dd8b871036281c84b89e484b714dc4fc809713ea02b44de824f14060a1c0148a0103c207d423f85790dae18f412087cd1c9e0ffc38e89eb00e610ac4f280570a86165450386591d3227bc0e98359001a27c4380804f01d616fc346893316de058427382b90726279a127c287005214dc50081e103ea11fc314850901e228242df8133140a38943d3820303ee21344fb89270aee1aa409488628267142429b8a010af21b5c3db812907fe17e450389e502c61e84079c65300aa09746dc40ad8a6e28040f081f513ea02b450180f3140a3894316813303ee27dc114c577008218fc70341f7806215947e88202826714dc132827b04de27ac4f680610cc6022c34880b7016a1ae478780030c0617bc2f4854681e714dc50081e108fe15e436b849b0c7a09043e68e4f103627dc38e89eb06522794018862f0dca09ec1dc805907a2324c42588450ce62e3442b86b51e1e129c32882a30a9e08dc4f6824f192102b629b8a0103c207d44fa847f0c520a2405689f70aee126c2978041140a139427184e71c0e1bb471287a70c0a180c83089e50266153c2a48229001e07dc25584ad0952048c33a8679141203cc4f641239976246c65a40f38a6e41844f289f509c604a450383bd03ea389450086ed09ce139407989e7024605a46568bc507e2112466989f107d627cc44688890d960a5442d8ca513de27ac11b8745058e087439483a481e714dc83089e513ea138c0948a07077a139c2728a0103c20674218815f179a02cc0ae80f30a86018409289eb047606ec4f78395058e0c3c17b839d0f0108ee42c81fc83ef14dc83089e513ea28143d381f51c4a280437682890c521a5c0f0847f01e228240948a07077a194c2c788711c6e383c1f5891d12421b2c652888d13de1d1422480d50e52058c0b4800d0f02279c03086ff03ee1092114c53720c227944fa87a703ea389450086ed051218a40f0847f1926386c33a8845109a32fc5048ca5187a22340948707140e1b2c1de86530b1e27bc22484410e8a03540b1816907d61ca400689e702be1e0403080f303ef0c3c1ca41338f4e14dc50086ed09ce138c272847f11fa1c3433a893917c22824652888b0252281c1de86530b1e112422087450e92058c0b483eb0e521b2c5e689e702be1e044f7854301e60c3c7b441298b2a1ec42f840ad851214dc500862903c211fc2428501090203c450485bf01fa) (ReplayFast.packedGroup 6 0x14dc01e81a90536103c1a9831106aa0e7c5948a5f14f60a0c32b83b1080b15fc88343b18c4a1bb423f853709022bcc28085650d52249448d8b8d091e004c0088123051e19e40458a94873f0c44066803d035214dc282839f0afe2eac88386231496283414186570b161134354439f8a0a0c44066803d03520e7c1d886571c6e249448f8b8d11d62f8425683270a0a14dc50c8a270c4e157c4be86ed1f8212bc85885d502c61012256c53714ae336c5064355819a00f40d4805f17e2125a1a9c40f0536033401e81a901521a5c29b849b06a60b2452b849714be292c27f8a0d0f56195c71b83b906aa2492207c29b019a00f40d480a90d2e14dc5708a5514e2141423f81cb0cae435c50b858b05922b9c37687a50c4a1584195840f1c6e249448f891b11d62f844c985d50e1a05ac1948a37023202242aa8d250afe2ae424081e9051d103e29b826504da337c0458a8a865714dc0b1819512c228da164c0cd0dae16043228edf06f2151c72b874f0ce10a6e066803d035202a434b80f70a6e07d431481ef081e125c1648311065615fc5d584950c0a180c23584e509c6139c006854700a2161c2d2873705362ca453d8a2103c21bb41a686570772096c091823b152a19d40dd8b2d155a129c41884ad089204e444580c317c22054383892f0d9d12b629b8a21019a058c0b48119147e0d5c218815d0dfe1f6c09244a790ba223c11b8449088208740b183eb04c60464088830b03e10a6e31480cd007a06a429b8505089a1bac35386570c2a2a0414d8a0e889b14dc492891f11d62f84858816303060464513832918250cae29b844d15e61404195444d8a0a0caa164c629019a00f40d485370dae126c2c085470b0e16942268af314f6288423f81e10062140432b805901e23a645968aad0f5a074c1b890fb05921b5224bc03d0342017c0598bdf08ab022c15d444d8f56141429b8425124a1bac32b8a73141e00c42af8183101d109629b8b8d11d642c40c18a1900621de2207c0cd007a06a40f786290a6e2b84538850508fe078432b840f15ce1bb43d285611d36096c7ce8e3715d62a2c5518925123e022c37181d311d62f84830870d142e0ca419d858b05ea2ae44c985d5058e10b40b1816b0b4e04940ae8a36881f14dc066803d035229c457081ef0dae126c2c0854715b200c42af87790b9e2d3c0dc81bb123e41845518e370b4a0dc487d8f890f060b2608a82c907fb0c5c39040a98d2e033429b84f109b6137427080a90a66257c022857f1f6a27a431186050c0600342a380510b0e02ac52a8a5f13860c44146818b07a3406c4c940ab80a214dc055828906220bdc59489d900520d3470d8beb109638dc60f865301462cac0bf85a114410bde2c38537027a277c17b86ed069a16847d689e1127e194c49086ea85ef14dc4ef89bf0dda0a6e1a681831d1e3eb209ec0290ed902ae2c380510a6e2b844e78ae70ac211fc0f0802905161bb43d28f9b195e096c4b18a1715d62a2c0b18175027a28dc218815c815313c40668537007a14640d4829b05ee02ac1cf83b10cae0c4471b892511d602a45798a570396435c50c83278306346a054c519015602a4188c5370f560c9a054c62708e613c428c80cd007a06a4055839f0762195c27085371c6e249448f8921171a23ac5f083d10dda159456a8fc1091e0ca41a18013002203c464d88c10cf20ff40e58bf121ae02a42028b2d06222b0a202c0cd0a6e336c2d68a151a4a282a1fec53714be293c1aa83a71f110f4629b8b2914ca336c63a43b18a6e29ec5408a7314961eac2af862b0396435c5078cdb11d22294490897d074b12c471b439f8a6e0994141827714f62a045398a4b14d61eac2af86ed0c56072c86b8a0f19b6239c5f08ad51f820ca4537839d83da0862055c0cd007a06a42788537019e0d4c0558a5f14ae292c52787ab07660d5432b8395924a38da1aac6270abe1eac29b8b8d11d625f466d84b3141a238442f40ab807a072c5f880ab207d0d4e29b82650506292c0e5903e85ef146414d80cd007a06a4278853715c22b645388a5508fe189c32b81cb17e2435c02880a90156285c81f858b15ce1bb43d282f71516079c33c826d19350bde29b8ae115ce1e9437681cb21ae285c28c8ad90c4e29c427084dd09be13c434b82f712421a7c33a8aeb1e2e1bfc55c882b084e10c45678a37076203a217bc53715ce072c86b851915b2157c27084dd09be13c4474893f0baa1c342d585ad06522bac51b82191e2e10c40ae89a102490a6e066803d035213c40f7829b05ee0cae31481e106120cf432b832a867b18a429b891f17c20cf40188af315f215841a68ad4867b247c5af8925171a14dc1918e1b069a2be2195c5370dd638dc193c7a716510c8e29b87790e5e0c6e2b28b28861314dc5408a73069a07da17bc0cf0c52033401e81a909e214dc0f082f700622bcc5398aa50f56195c19f81bb1d9e38da17bc1e1019e160431480cd007a06a4278853705ee212c4268b8d124e0c242588657131229ca184c6290a6e1bac5798a7b155a2624154c4b31d31033e01e80cd03a60aa406742f783c218a401e8e1b03fe0ca40dc8119055302a4006429b819a00f40d481ef09e214dc5708ad914e2157c018872f0b9e195c5a781b90376247c0068aa317e602a40678ae683df14dc144827f14e106a60e88bfe81fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d44045840789be1374168439b83aa14dc54a81f30cf20c646f58bdc873314dc066803d035229ec32b9095165218940d5869703c209fc16d8c870afe2eac87880cb0c0a0ca455690611ec606ec5108051077e08ea16dc1f50a6e2ca4579864f03ee0a6c1a38aac815702a40559095035614dc23f82db190e15fc5d58c010ea2441c3118265043e299452686ed0f4a19e409142db88fe425401e81ab0a6e0e643a8821f05b61e0c3d282f714ca0dcc1588219081e118a16dc399073606ac3a88505212a033401e81a90a6e101c37686250ac2048c16d867906e639a45358c7f0112195c06b8a311c6e16b45cd891a880f141429b8af91502299454d86270abe195c0e586791c6e435c5ee8925081a154c475858b0ba90e6e0d587510a0a4254066803d035214dc1328ee319da017c206839b0dda158420a837318fe035c203826d146216b40b587a5119d105629b8a4b04da29321cdc537150209b454d4399a12a00f40d5853709be1374270839907361e0c3d282f714ca0dcc0e582b1043231fc86b846305a2103e20d81f28737141484a80cd007a06a40d5853707361bb4312856105b60dcc0e582b1043231fc86b81d501ae0b4409181f3081a19e4692840e85b718943769095019a00f40d486970a6e292c52b864f0cae0a6c71b8a4f124a247c48e8b8d17c2215c243870d0e0a12cc16f82db04710e6e2829095019a00f40d481ab0a6e2a04532865706e6072c15882191c6e31fc86b892505a2289c47581f30b16264c692816b14890e6627084dd09be00f40d5826517be002402f83990f4a0e642b086250dda09942829095019a00f40d481ab0a6e0e6c1b9821918fe075406b82d103e61034692840704da103e51885ad02d6233a203c5610c4a1bb429b8a6b145e19e42d68d2a85a330d4168439b84ca033401e81a9035614dc525865704da29343b881d503e22f741ae8417180619d422d825f063e29a4113839b0f010e661329095019a00f40d481ab0a6e2a04532826d06e6086454d8c7f03da0b4607a841d02ba116c12f8399024902ae28280a9212a00f40d580cd0156321c2bf849518021d44878846b09ca138c132835d0dfe37a417b81e105a10bde29b87a50f262cfa168c6290a6e32bc54f8acd0dea096a055c6970152033401e81a9212a07d4327829b0c5214140d5853708fe0784168855f00620c8c0558b4f0ea2247c17b85cf080e1e9409e44078a6e332435486790cae29aa17bc53704e609fc53542d18a6e2be45398aa50dda1e942b08f9c85370da437181d30dc23c72055c1e10c5214140549095019a00f40d486970a6e157c0188323114a2d3c5c6893f123e212c05585cf040606e419490f10a7a182c328867117e626b409eca8103762aca055c0310abe138426f862903ea4254066803d035206ac29b826505a209cc13f8bdf150229ac00486ed0e961c143b88329068e1b240f88c7f14da0c4c17a40a98d2e14dc14d840f027a276428480a914be010c11f8311165202ac2028af2815718945f8805100860a3423f80cd0a6e00ac2b28e3f191a0cdc0b181731586349451f40a98a6e0a6c09e89d90a12103c05480cd0c520bdc022857f1756125422680aa85ef033429b82f70f422cac20383111442168425d44078a6e2bcc240847f0a1218a414681e101e22cb4014817f00aa323405182950a9a200c51f88d101b6101a17bc53715e6120423f85090c520a340f080f1165a00a4164854d0a9e096c54a80db147e05cc03b8b6909662f1a164c02903c218a4284847f0e5e332444f8b4f0ce61854401891f0a961aa400b84b9013904f6207829b0152033429b85050f5604f4164857f1756441c302860313863d8c2a3828d031601442c383d0859312043d585050d2e14dc23f82f705922fc411f8051082a274457c828d031618946dc8809124e2e2c35484b52161105623f87ab0a0a033429b86270abe0cf44ef86ed0aae1054247880f1c7e332444f8163065219cc30c8c7f0ab7035c2a5441588fe1eac28285370022004c078812313c619e44e380db138205dc20a45578f5614dc132828304ee27144e38ec5137e0c9c4738be115aa2e64194839d13950b2623f85371386295c2af833c847f1b5c0e58bf105923b7c11f903e867b00ac5a942f78a6e009402189c314ae157c5a9413d8f5614140668629027a15fc5d5844d0c060bdc2a3413d8a0a033409e8587096a1bac19e84bb8dae16042a3413d897614dc09e85198062274225dc481051218a43d585050a6e1db44e8847f03c2157c4078cc901e205dc33c89e31382036c4e3440f853602a429b8ae1139e103c57384bb14aa010c5f88051080a158431287a50dda11fc282853709022b640158fc3113e22945a788e9127e200c3868dd1065228dc28c8cc9013a19cc30c80170a951466015853704ca09e410c8a8b03aa036c728867515d512ee29b8ae10536273c2078ae70ac218943d286ed08fe141405480cd03c200a41458e9b04b62bac54584bb008a15fc5d584950157181430184e309ce3d8c0558546897714dc2408ad901b6203c0ba8a36881f11fc06685370dae16042a3844d15b2189c015840f05160a1413c8a5514e22a2c021864506f235fa226c04513d1103e28285370abe3f0c5a7891f06a62ba42d08a17076306041cfc05519190d4e282879f1bc50a6e0548697019a) (q (ReplayFast.packedGroup 6 0x161c02885610f4a14dc4e185050b92099413c81b5149a01ac81a8a0d0b4a293c0c083db1326091447388e5044a2f845ad8a530e0a1c341d682e102710bde23f85050b921a5c06685370a660bdc4e88af914ae1bb43d286250ac20dcc0218bf100a2166c1cd810f02c6065c6dc8a390ffe039c2d68b9a8737072c240847f0a0a14dc06b839b002632bc0918afd0cf2103c546439b890211fc28285371f3628647628a730cae38dc492891b183e234c04e80190735166e0e585610c4a1e94282853704ca0a1413c821b14e62a343018ec5038230d450c8aa51576162c0c08e8f17c90bde23f85050b9214dc313855f0b3616ec3c187a50f3e0bdc53289df167a0dcc5f8802b00a232340b1818102ea289c6d08a448b7717242af859b0c4e1a5c299848108fe14142dd802b1f86332444f88a5169e18641cd88e9123e3c0c2ea45bb8b92157c2cd86970a66120428280cd0a6e277c4e186ed06e6010c2dd810f02c6065c2db45bb8396189c23f853701ae16ec0098caf0246278c33c89c7081f30d420745bb8c4e11fc66486190731166e29b82650b361e0c3d2879f05ee29944ef8b3d06e60a1413c8a8115360f6c7ef459b8c4e11fc28285370b36058c0d181970b6e00ac7e188a5169e23a440189931ba2162c50545b788fe14dc4ef89c10dda25822cdc6270d2e14cc240847f0a6e166c0158fc3114a2d3c474893f100637442db832906e639b453245b78c4e11fc7e188a511d2227c015827904ca1a5c29984810b6e010c10c8c7f03aa035c1cd88f5012a42422dbc2650d2e14cc2408537036a293451680db083a118c22d83db0fa9166e1328505019a14dc4ef89c30dda0dcc021821918fe075406b859b138a3b144df858b09b616ac2d689e31382036c69281f28b37072c29b865704da2f744e38675186a278c207c0db01e90e6623f85bb091d081609e86970a6e113411f8a570abe081211fc043047d081605480ab027a1a5c2268533040a033425d837708fe141429b862707321e0c3cf8e570c8a270c5338fc30b422d3c50688030302335a1ccc0a9015604f434b844d0a66081424080cd097616041bb85050a6e0af40b181a3101e16940158f6113850af6313847f0232045c01280d7091e332444f86730c2a18642a54205889a11fc282853704ca0af44e18a570056189c2af8205091e065c4528b4f145a23a44018dd0857b072c0218c10840b189c22684810b021b5c1bb80cd0a6e046408b80250086035c24789c3113e09e48028a4d0aae29a209ec6290a0a02ac05480cd0a6e11fc0f08399057a04f4022857f1756125430286010c06139427184e7040904f60f086290a0a033429b8481081e04f42db89d115f200a437685611f36330450c83290346166a09ec69703ea193c29b87a50f3e2be459e855f0062173c36e81b90c1626b4335813c8b370334207848103c211fc31485050a6e166c2f7811918fe157429d80d70b6e274457c80291f361bb450c825b02462a3433980db0a96049c51c87ff00a205d46dc45b7806216da2f7c40f0b3612040f0847f0c52141429b8025000216dc4e88af90dda158412d8f9b151a286406d8c3314722bec0ba8c088b6f078431485050a6e157c3bc82c9113e22945a789df073623a448f85d5096a2fca207c1f50a6e0a2c0da89df13a215844a68329068e3c2c4e442bd8732078431481f50a0a02ac0548697019a14dc1bb8581089a12ec2c3840f0b6e1e0c3c982bd02c6068c0cb85ef0a3300a428c45ef8902078423f85c70abe178e2e187788b8f14dc4e88a19054a28e22e1c89f114a0e6c61442bd8dae16041bb87210dca113424080cd0976046408b802501ae170c37d855701ea108422f8463057a0f6c1ec85a48b87120423f853713c62bf42af80850b77394444f86730a9516de1bb8581089a033425d8587081e1b5c0f0847f0c52141429b859b0f721c8437286fb04b616dc0b18197132603d44748115114a00943bc8fe313a116de36b858106ee1ee439086fb089a120406685370232045c01280050aae1b6c5448a8d150e37bc2af8d4a8b3718a423f850503c232bc240853713c62bf42af82c88aaf1ee406d87210df603d226dcb9b11c61752207c4810dae078431485050a6e0a2c4e8855f00621de444f88a511d20e6c2ea87830d3a1c843728e50873711fc2a9855520260a3a1ccc1e108fe18a428280ab01521a5c066853709b6137c26e84e10a6615fc7da844d0c0a180430182059ec6151c0288587040a1bb43d2856104b60e641cd81630346264c2d288e911ce26b45c28be11b721c341a389c8873715fc02281f5019a14dc841811906520d7438681f101ea24fc65f892104061aa40148657138e27143ac841d1d810e662b087a50dda161c0f0847f0c5207d429b8265051606d44e3806b206a16944e483db068e23f438686751282278c475841f0f66264c0b18460840b15fc06685470b0e01440f0847f0a6e277c1458029040a1e0c3cf82f7167a16840398a2707b60a543ab8a450e62065c210812502b90816014828b03c211fc31485050a6e32bc59f839902c63f8c10243998afe01140fa80cd0a6e420c08c832906ba393437f81f101ea2a6c6f48c7c815702a40668537035600f40d4909501562ca453d86ed0c4a11fc32b839914be01241b981cb056208643238c7f21ae2bcc280839b081b) (ReplayFast.packedGroup 6 0x7d42cd847f0d2e112c3c185f50bf61c840f78501006204f437286fb0b7e153c3ef8c9303e232441f6867300ea13bc30b85e7086203d408b431f858216ec0f0859b0af611fc29b8557063e10b428480290c3219345738b3d067e194c5598e370dc624941ff8c1f144e05fc66b464d8c5214dc1a68ae915b2194c30fc5651c6e228c2474619805215ec0668537008a381c08a8f7d1da2181406b81631ec601445e38077146e0d34522442d8a6e273c1a689de863f11fc31481e10b76166c2ab8427058207d42bd8697019a0c2c2258045193a381c73081151efa3b4427284e309ce180c0f783ed01ea3e3c21685e90efe0c7c30b42c18b76078431481f50b3615ec23f86970a6e0ca416086d7089a0d941ff81f108961e0c2fa81ef0b7e17ec2808031027a080c2a6854f10861f7c6498c9110820fb433980750c2e0fac1818ab90f422b2a2fdc53715b21e8457d45f58a6e1e543c38ae888970784314847f089614040188203109621345c689271b7d112e29b89d10a12112a2ddc53705120a2c4e742c18b36155c19481e10c5214dc16084f10a2a112c01881f704062cf442686531a4d112e0f086290a6e274457d80290ca6112c10142c188fe18a40f0859b0aae109c194830b0af614dc1608025008a041c101884d124e32d433985bb0b7e17be57e81f7167d16ee0f086290406212c5c6848108fe17cc277859700ea0fb4648808d0a9e34b42e3459b8dba3e4a2abc537061e2b9c3d08b3c861f14dc3d3879915d10b061878199034a0ca40f086290af611fc29b830b084e0b0424a855715f2277c5138a4500620a922abc1e10c5211fc0fb85570022171a160c1a5065207d42bd86970902139427184e71c0e180c7c785950bd20fb416081ee884f1bcc33a812283df14dc57589e3168207bc51542c185821bfc3bb877f084e1cca160c42d0efe1df418682c0861f0ca40f086290af614dc18787830bf216fc27184950b362b9c3ca8b3e8b3714dc0fb839b8f4e2b62187c0cd0af6044406b83290a6e0c2c18784950aae2be44ef8501059215341cd455783c218a423f85370dda07dc09189d10ce619d40148afd192216fc207c07509dd0c3e19481f50af61a5c27284e309ce2f342fc85950b2e1f5c18383ec8617078423f853704b63934376802913bd0c1e1e880f5061e0c1c18582c10f010fb629b8a8b138e2a7450881ef8052070a04cc4cb002a02a42bd80cd1902423401e81ad179602641ae80f50b823d5c67640998996005434b80a90156033401e81a91796423419481ad1902078431481f50af614dc0f78355013214bc60084e509c6139c5e682bb0bf202cc2c385950f0601443eb820507a203d41ab830f060e0c2c3c082630e5208742ab840f07da2a022abc53714e22ba45518a17078a155a1f6c537081e283c5368a83145e0fb41da816919a5103e20783b30aaf06ec11d440f8a6e284c55a83b91c52256c11b43ed8a6e29b43658a8287a303bc218815d0dfe07c409287810742098a102c5370ca6195c541409989960054066803d035207bc34b80a901562f2c06b908d065232040f0862908fe14dc24082050a9a02642808ad915f21e9c091825b0ce619d41f64099815232042658015211a0ca4066803d03522f2c06b8697015608142a681f50c9e12041aa81ef03c218a42bd847f0a6e0e6c0fb8e9b15b229cc50c8afd0f4e195c1dc80590b7e04a4707823b0ce21b2404c439b83c218a423f853715ce2be40788031167e324464982db8b7e01d4682420589020784314847f0a6e08142808ad915f22b5437687a7126e0a3c12d808b151908160f781e10c5211fc29b813d15b22be45398ad50f4e42aa09ec0311a6102ae066803d03522f2c0d6908d190215ec36b8f9506ca19c407a85c1011217e40598717216502a609e86970996005429b80a90156081452f837300862fc411f80511652101431286ed0a6e2764284847f0d2e12042998af30aca00ac7e1889f169e200c16d809d00ea006400b828e85b700ac284853704ca09e410c8a9503aa07b41cc80eb1585081629b813d0996005405589d90a1202a423f8697019a07d431481e1051600a417b820516521bb474d8b2d05b601142bf90830232035c194835d1922324c3ef86ff03e203d403a8673152a10842e28de904c10b6e29b8b290dda276401481e10996005406684810a662bcc16d856503ee0ca41a382e1155a14f40e7420588fe14dc4ec81e1051600a417b869706ee160422681170a66081217bc5370346065c51082a5147d0816284862903c20a2c01483770b021134240853715e61b5c10287830e421b94170854f1cae181423f80cd05ee1bec0778b2d147e19d403b8fee85ef1b9436b853715861c0436d8557155a2a5419687de85c30e6406b91051ab5081629b844d15e612042c086d706ee00a414581e10c52142423f80cd059232bc2a6854f165a096c3dc8a951cae1c8406d86050df628fc56186db00ee2ab41968c90827b132c00a85c9015602a409e8505019a14dc10282f7008a15fc70391070c4618143008603138629947b185470dda1e94028858705c20e6c0b183d0873715fc06680451c0e180c2a385870a6e441c53285610f4a1bb4311847f0a0a420c08c80d706520d7426d870d0dfe29442d385ab127e07a469e8a691242048c1f583530ce61dfc3d98a6685c3))) (q (q (ReplayFast.packedGroup 6 0x4dc0a5844484bb14dc4e88afb0a1236e4329825c861711fc29b89c314ca295c5068509005618942b2839e857f14dc01280431386299c5328a570a12194c312861e81e7166c29b8485008a230c1d48e611da2299c2848a0d02c603ca08ec59b0aae14dc194811d0616048c1b084150c4e0afc2808199084e0b2629b8011002600ac4ef89cf139627042b283f71a790afe20a83a106c20b2437f80430652166c2ab857b0d2e033429b811101ea170410387d70bf213c415f842788960a3457384271571112e29b89df1396109e2b286ee857f189c23f853700260afc015867513be159447e44158a6e2b6414689d0874314dc1d0828d04f22a2a1d0c537139e09dc4e341238a6e048c4e1430b8a6e121446183a902470a3452a411d8652166c2ab857b08fe1a5c0668537023a048c3eb82cd0616010c1b0811101ea17042fc84f1074210540f48ac9060e2aea20ac537082a2b9c57c8b3f0c4e03c220ac5371d360c1c57e43a188fe14dc00982bf084e3a6c1d042bf8a6e278c0158afc823b0ca42cd855708fe14dc0b181a5033204741858bf106da0d8402882c9057e10540f48ac915761404183441588fe14dc2e38501060e277c51383d3852a2912164c5370dda1bd456442bf8026004429b82c900562b6457d8aa515760afc51c42c98a6e27844e789c91396270415fc3b707ee2f0a08ec537090a230c08e83a914aa299c506850900aa425c5e48db8824716fc194859b0aae15ec23f8697019a14dc164830b00860db41b081110dfe03d406b820703e60f4c1c882bf024618941d0c62715f10afe0e583ff1d8a180c15f8214872314dc0f381e91511048e2ab8537082a14240918ae7167a289c5648a9b077a1bd41c841238a6e1bb40918679060e2a32103c693011a10c40ae87810e660e84131820704bd0f4e0098537082a00ac56c811d15f62a9455d83d31519105629b89df13c2273c4e489cb138e0f4e37683b707230fd45e1430b88fe14dc4e18a6514ae142401583078aca38fa164c5bf0b36155c2bd8697019a14dc24280450a2a230c64e8e0721060ea42f98a5514ce139427386050a12165c329800d1c6e28341838051124a05fc1e68c2082df026426580150152166c34b80cd1902423401e80ab179606a4338820502de0b061ae845719da03d20b7c2c10d2e08142cd816f0fad0b06066803d03522f2c0d6908d190209946118cdf082a02246674205819a00f45e581ad211a32042bd8ce5059a17e42a084eb0b8202cc07a800906c238c20b7c59b0aae033401e81a9040a2f2c0d6908d190215ec34b85370b7e17cc2a080e50902082c07a836102de1894532420b8112036c05c80b305760024105860a82df0ca429b836106ae299c5328a57149e1bb428086cb1c1d03960d68c810af616fc2f9858706aa033401e81a917964234194859b0a6e230c2978c0114aa299c5258a0d09ca139c15d8059078a0f442538a2d01ea20c40b483570272334c5bf82e9149d02662658015015215ec066862903c202640b781af01ca0ddc3e886d70b06113439083ff07da08f4380831d08c6099406685830dae15ec1bb87d10e4206bc1ff823d0e0203bc17d86e501ae166c23f8537058217ec33a8787112627847498a46847b0a4426f823c85831b5c2bd83770fa21c8437283ff019a160c0d7847f084e048c339823d0e020bec2fd423d852213843e885bf0df603d46e684211ea5039605484cb002a02640b781af03ea166c2bd86970a6e0b047688025000a01143278397047a0394164828b06160f4c3c6878716790c2e0f0862908fe0c2a072c1e10c5211fc34b853701ca0f4c3798675084e32ec145891b0926274211ec7bf19ca0e442a086ff0c16106c3388463047a117a1e9c537167e0d1c55b43979f120f4c14d40e58a6e112c14589df01ca2742160c16f035e0784314859b0af611fc194836906ba1bfc1608783059200a4166839105160c2e18f830a872316fc14884df1f0d0c7e31486f319290c2e29b85ee859b15ec0228515193a138c2fc42c98a6e277c3cc89e0858307d40f881e10c5211fc29b830b05820a2c0da89df13c2272c4e389c90dda03ac3658535127e24dc31088410ce60c041f782c513990b060f0862908fe14dc213844b0a2a32e459f89e316822adc566825b805207be3658cc282df07842cd857b08fe033429b85bb05820c7c36b844d07fe07bc1f6816f0f0617d472b87210c0a096c4e78aeb142e1bec02a8295157228dc1968199193e2a8c26f90fb1f120b341cb83910b7e1df212dc5370f420ccc5a086fb159505be18f844d07da15ec36b83ff0b760784314847f0a6e109c0b785bf0b8228ac28c89e282df11fc31481e10b76109c18f844d07da07bc240857b0dae0ffc06684bb058214dc12d81630332179c2f485c70e421b94091867309de01d416489cf066605ba164c50103c211fc16480a10a9e2eea12dc47f0c5207842dd842703de0c7c16081f50b3615ec34b8537022e186417d86f5066607c407a812304b62a2c5758673011a10c43db86168c3315ec160811708fe18a40f085bb084e0c7c22683ed0dae0ffc0fa859b0d2e14dc2fd87b70e4217e437286fb09be138412d81f101ea1a6454445fb8a6e2b3451589e301de146602a829514910fb629b851883df0c7c22684810af61b5c1ff80cd09760b042dd81e10c52) (ReplayFast.packedGroup 6 0x54024862d0dda00f4066853703c2013404c878301523ee468e848101e62b8456c85610f361e3c27f803103ee173c5748aeb07320ca40dc865f0d1a035c0068fb3014e31fa079c537069a1ea40fb8af2815314dc8848b268133078423f862d0dda00f40668537013212040548ae115ca2b642b08d1d09fe00c40fb832b0732039619480d7021d02a624081e108fe18b43768537069a07dc5798af70ac23eb468e8cc1128224dc00888d3051e16b462e409983ea033401e81a90a6e3ee46438b2715ca29fc24b834d1f5a28945f0818311010136066803d035214dc2bd859b190242345e5832901ae07dc026848115b22bec57b8a730f3a0eec0528afd00be2aec1ab8aa503761b2c5b58ba30a69017e1fc8bc2809b423419480cd007a2f2c0d68c810b3615ec0fa81a90a6e3ee42978c01059a2b9453f84971672139427184e705761f5c512865907760f4402c80f504760d5c0dd8ab08093132c00a80cd0a6e1a5c04c80a9164a1414072892d00921dd422684bb212a08fc57a86df20be18d42af803108ea0a2c6968b4f123e0d4c59985a10762288a024c09901ca24b429b80a9164a14142658015019a1e942b0804900be1b7c145828504f2417c53e8a9706e6072c021804d1d8a37f461a8af51446188c3018ac5038e00ac23a8181155e34b41988c7880bf099404c80e5125a132c00a80cd0a6e00f40d581a917be29f4004805f04fe09b482f8a9706e61d440458407021d012604c80e5125a14dc0548b2509960054079905f06e6010c02486df0246188c3188af50afe381a091cbf100a2010c0e585610f4a141429b88cd113603340b48b330dba048c49286a90ca2195c3058a7d0c8e3b1457a8a2300563e6a091c0cd0a6e2e3460f8db902c604642bf812315e905a62b085050b120d4c725892508ce2e34091c02b0109012602181cb06e615843d28505019a14dc0d580490562435c3118603075e288c354858b124a247c4758be10baa154c2d6870d1482349456281c706622aba079c0990a6e02a459285610f4a0394496850509960054066863302461b7c0148f9b1446068c0798b330dba30cc2d0854700020024035857f20da29f457a8aaf1a96052e1a38b4c81e700a431985610f4a141429b858906a6249448f8b8d11d62f8404285d515ea011407941238c6615843d28505019a14dc01e81ab035229f432b86a9124a247c4758be101e617542c5858914460e0459940f38ac2033429b85530b5a1c3452083290676043c0778ac481cb026429b80a9164a141434b84cb002a03340728775089a12ec11f8af520be18d42af803108ea0a2424788a5169e23a448f832706a6288c2d08b3281cb026429b80a9164a14142658015019a158407286df03160a34079905f17e201446dc8809124e2e2c83490b11666161c25a86dd17e6151c2bf8af481e70a340c587ab0d2e18cc1a689711b29039604c853701522c943d58505119a226c2658015019a00f40d48a7d0cae0a0c072905f03962fc486b80511446060c2c58327215e23a4233892117e503963d585050a6e18cc1a686a9124a247c4758b5f064e2dac4708a22815302642658015019a14dc2bd859b1666194c05486df0a12039449681af1cf6417c145802901e61dd436b83770fa2160c1ff8f390e42288c311823d00aa2cd4380878701de1aa4520892500ee3a7a079c1af0a6e166c59986530f3218cc3548925123e2e345af8ded158a0d74768804515ea159468640e5813202a436f85090a6e132c00a859b1666194c2bd86970f420a3407287750dae113411f83ff15ea417c511863500aa05fc74540e5851a1e8428486530a6e17fc41f80e520be230c57a856508ea18c45ec8fc281cb0a343d085090ca618cc1a686a9123e2fac5af8be100ae2dac29a86cb037d02a626580150b361a5c0668c81211a00f40558bcb035219c410282c10996005434b80ab0b36033401e81a90ce2081404c853716662cc43cc8a7d179606b48468c810ca615ec49687d7050616fc2f985410152417c07283610902082c07a40a98eba14dc066803d035229f4141859b16662cc43cc908d0652231c48984cb0c6602a457a8501006207dc2b2847503b21a2c66440a98a6e2cc431981f50b7e1d7434b8c8106aa288c066803d035229f4141859b16661e645e5908d065206b42bd88c71226132c2978c0109ca139c15d824b07a21a2c5208cb502d2248486040998d2e132c00a80cd0a6e02a42bd859b013205bc07986d7089a08fc1ff8a571386299c50686270a0200ac02a8123035e0ddc3e885830e4208f43808a6901de0c7433a8787145a118c229807702ce09946108924824714dc4e180550ca62954091811d8f4205fc22140f382de026426580150152166c23f86970a6e03cc0d78e7b1386299c53286ed0c4a1e6408e8ed1008a295c3278565072e3f0c52788a50d962eba08ec59b0a6e39ec5338a650f32189437686530a1211fc194836906ba293c37f8a510d9607a47078bdd04f219cc33a8a4d14d2107c7c240f38af6033408e80f304ca048c1d081cb0086084408a8f7d03da03d2079c59b0aae15ec23f80cd01e60afc73081151efa3b4406b816306162fc4028825d0c4e14040a5802b1b72202481c89271b79052e28085570a6e277c4f089cf137e270437685650ca6163c1de8e37124a248441888d3111a)) (q (ReplayFast.packedGroup 6 0xc2c0fb8d2d0abe2ca2185c53715f2304c579425d89960054024804d01323ee406784810a6e15ec28d825d139e2b9c56c81e107da1bb42b2850303ee0ca4170425d8b3615ec29b825d065210b41a6833f06662acc564847f03c20fb437183ff144e015414a8a4503320b060778116857f36d4696425d819e120429b847f03c20fb4101884b171a09740fb8d2d13be15342a78c93192219cc03a807709de1704522425d997e22344268c3d0a6e2be457d825d0f3a440c1ff425d8a6e274457c8afb212e2862067c5370c5a18bc57c40998a6e2cdc4ee8ae503c21bb43168029069a07dc1018af7109a32fc022857f1c0e30f444686031f5a2c9c2cd83ff1672425c512404d899600540668537007a06a40268581089a12ec2408169019e02640b781cd04222954525836504d207c40a98a4c8133132c00a8169089a120406684bb0b0200f40d4804903ea0264124821102a60d940f842498a6e2b9413d8a7e819f132c00a804d02d2113424080cd0976160401e81a90a6e033c0b78d1d0c7a07341088a551496297c194837106ca293c52881f1076603ac37a81e902a629341fa8bc30f461e5c53388d514d105be02484cb002a14dc11f8a62819f132c00a804d02d2113424080cd0976160401e80490a6e07d4067821106520d940f8815302de2a2c5708ad903ce13fc2af847f0c5e04f20b7c4cb002a033401e8581097605a402480cf02de084631e81190da206842d2416f9a3a07d42268481019a00f40d4853706520dc41b281f101b618bc307860d14e62a9455d81bb01d6054c54683f5190a402400788750fc207920a9cd1d01160a8c34884ef19be3c3c0a9826081b7078423f84810a6e036c0b78a7281b714dc01882031096210c5c688411a5a15342a7855f15860c0c1fc83f507ee2cb454a80db147d05be0f084810a6e2a9455d81bb01d61bd45b5884310820c0c1fc83f507ee2bf41858a8c819f033425d8587089a12042c0803d035214dc5938af714fe419c23f81e1006218bc2af8d2d0b9e04f40dd83291562046406781630b8505a622684810b021b5c640908d01560d94052863d0f9a1c0438e404d8092132c00a8537009a05a4091816f15ce11fc37682c082df132c00a8049009a05a40918265019a00f40d4853702de299459b8a810396190460e8d1d04d2435c1088a9a82df01242658015007a03340d4804d02d2029c091825d1a3a1bb4240853708fe05bc3158af314ae29cc2b087a90396307413490d706c22a3450c8abb01161a440c1858b01d613bc2d388ca82df01242658015007a03340d4804d02d2029c091825d1a3a12041328537057e3074525816f04d20cdc1a18a4d14a2293c04586910dc6074c17a907909de3c3c16381530491097637682650a6e2c9c57b8a6314fe02a46238561039609a486b8a99144a336c4738be117323eb456383290739048e13280cd007a06a429b8c81211a06b45e581231846337c04480f506c2292c1348a4c82d301342658015019a00f40d4853702d22a0413d8ae682d3132c00a80cd007a06a404c808b04ca308c02485370dda05a45708ae50ac211fc68e90790d22427c19541698c5a1bb429b834d04f629ec53f85611a5e3ee449f8a73114a00c427f8778813314dc04c8a7104ce2a2a04cc53704de09ec535404d8996005401e8049019a14dc026809914ca2cdc0e58641183a0ad41b082151a3a435c079825c81331bb426580150092029c24080cd007a06a429b847f01320b040b486230c2618ac6238af314ae29cc68e87a90396307415a836d06c208541948aa5157607cc1d980eb1786017c1fb8afd0617036c51c42c1807a14dc5708a5515ca15840e58641183a0ad41b08d1d042a07cc045869120f22d1c1954169899600540248099014e033401e81a90a6e05a468e82bf183a297c52589af14ae05bc2b084ff066e0d0c5288a4f0dc6074c7c482f5001a41841d382c700a228342568a530306162c47488e51716216c4528b5b112225f409b844509620e0c11b42bf9a3a132c00a8049014e00f4066832902de072c32082b506c2435c10a825d83e608460458b81021741e4303865f02162f6a0b7c47f0dda120429b8a5f135e295c2b08fad127e24dc4528d2d0022004c5c9828f0b5a02245164169814e033401e81a90a6e2c9c57b8a6314fe02a4833856103962fc486b8051144a060c2c583b919b6434447488e517160ca419b834310b622945ad8891158e2ac44be8137088a1b8c0e484b1058e08dc1c18ad6814f14dc7dc857f220e298a04cc537211a026409180a70c56311c0798a568247423429b8a5501e62b92053c0990902033401e8bcb01ae423419481ad1902166c2bd847f0dda06a429b80a7014a03cc5258a6714ae29a432c85650f3a0eec3868b9312722f842d38ca5111617cc22085870eca38a2079c03d0396190415a8361042a308c0f940a781321204066803d1796035c84683291902166c23f86ed0a6e2bdc5318b390aca0d843ce8ac701ea1c340f48089051e24da04cc5371f72230c531404d8996005401e80490a6e013459b8ae703c23ee468e848115f200c43178099165213fc2af87790b9e06e48308a270306162c2e140998a6e3ee457c862f0062120468e81e108fe00f4066857b211a06b45e580a50652035c59f8c910de601d464990790d060a8c54d404d8996) (ReplayFast.packedGroup 6 0x1bb43158565043608544ec832906c2075477f87a91f5a272c49f894101d634f445288eb086a121c257899282ef132c00a804901b6029c2408099009a14dc4ee8a6315ca05bc57b847f0a0600ac140804317e22cdc2b28a7f00a201ac376862b1a5a2894452817f127e2ed400c801700ee0e6452185330b363df459c83291ae9036e04c804d009214dc06d81770c7a1b5c2178199139e09f453841998a6e09ec14389c482ef132c00a8049009a026406d8fb904ca14dc0678177139e2b9c56c847f03c200a4138850304fa1bb42b28e51151634e45388673114a2d3c474880303322b846e88a37038a081c1a38aa31f120f841ef8ae9142e097e0c09068840f14dc5458a37011a2e3442588a5127e228443e867315ce159437681e1099610dc3869031223213743c1879b0f1e2ba457586890862244c48c877f0efa1ebc12f88f911061bfc3948acf043a1b3c17d82d305ca102c1c541c5914a24fc29b8ae7065210dc38684dd0f061e3c57584310efe3cfc6254199913e3ee4240857b0a360a5c2a584371e1e180c06b83291f1e17a408b4177819e14dc1378287138e277c21689d10d2211fc0f083ed0dda159469688a5086e24fc28d8d2f13b1036e29b89dd050e2b9204cc04d0092132c00a85370132029c06d816f02ee063452b8a5f13863bfc52a86d7048214dc0c68a4b00ae00ac2af863d019a12ec2c3818b1c26258c25887830f46395c533837112a6293c0dc83b31739063631e86d70396010c1bc8edf207e1ac472b417781b61b5c04c816f048218f426580150b0201240538481009a14dc1ff8efb0a361f340ac8a0d06ca1c7452a8a571386292c0bf8a510e0211fc0158f8b01d607a42df868d1006103c3f540db899600540248099014e0134066853701b606640bb8ae1139e29545738ad91dfe157c23f802b0396010c3208bf10dda18ac7ec8051113e2d3c646880302c605d404e8a37002e01e46928b9b15162ae42e9829d120a1bba0bbc4cb002a013404c8049014e036c0cc81c50a6e05dc311862b13be299459485030056072c5f8855f0316014470984af1b02258a0bbc4cb002a013404c8049014e036c0cc81c508e614dc0c681770a0600ac154802b0a0614dc5948a5f0aca072c021864117e234b410d8051169e0a744018cef152905de2658015019a14dc4ec89c313be157c0e580430c822fc44bc82170f52086c039829d03e63dec4e081770b6d06360e284730a6e0634281802b040e0aa62af818b1eee323447480511db22fc44d78a64840f00ac281832908e614dc5948a5f0dda15945f883611a5a0144561889f191a03ac0f486ef108210e4181418d86520714239853713b2270c4ef8eff0ac21ea41b683610dda34bc4e486ff0896272c49f8941126e004400982c91a7a2e5431088eb200a0bf41f583f50b4e19cc66d89e3139a271c4df87af031a081a0e2c53713a22be452b8af3039619045f88eff0ac21ea40c580511b7220245c58f3d1ac62bea0ccc0a70a6e2cdc4ee8a6315ca2bdc6238b2708fe15942818bf10056062c0288c8c81b7132c00a80490132029c240804d0a6e036c28d815914ca295c4e18a550c5614dc23f802b0aca34b45a78803114a24fc28186ed0b36299c2bd879d0e0a1c34364832907fe0b84506801902fe364a0acc51b0af6033402181c517e201cc7308597034a0d842f981110b8203d206dc59b014e14dc59b89dd14c62b9457b8c47167211fc37685650a06010c5f8802b0f3a34b402888a5191a24fc0b1870d06523b4204cc04d0092132c00a80cd0a6e026436b8581089a12ec240858702b2066431e824101b62b844e78ad914e23bfc2af847f03c20fb431780570ef2173c09e8c8d113e06e419481630c16395c39181170d561abc372855a81b71b5c120863d0996005406684bb0b0e11342c0853708fe07841f680db1cae1c8c36887830f6a169438082fb055218bc160833f027e2ab44e48a6d1dfe157c0c58057191904fe06684bb0b02074c87d8f89062e04fc08b42a98dae090429b89d1219a2bcc15485ab1dfe4222160c3ed0a6e080c4258b8d183e0aa4696854f0abe32444ec8a7b00ee3e2c51f816305810aa629b8af31dfe0c2206dc44d07da07d429b832906e20d9406d862f15e629cc5528eff03760c245b090be81b70fb40f085370406036c42584f1171a307c1848779131229ec55684b105510c2629b89d115e63c045394199890214dc4ee8ae50a662bdc59381e107da18bc281855f0316178a0acc4cb002a033404c84bb0b0e11342c086d7009a01241ff81590c7a090477d851b0f9a01cc1b2871d0e0216fc34685f90d6a041e08390da82b3166c29b89dd15ca2bdc59c8a2508fe07841f6862f0a0601540bf83bd052a32346dc8a430a9e1ffc40088030332170447a8b5b16be01d409b900d02360ccc0ac825d81de2b1a04cc04d0092132c00a853701323ee424080cf04ba0c2457089cf15ce2b6477f856108fe07841f686ed064604f444f88a5169e0ca41a3833b11d2200c5518ab91ba23e2451b80ef061629c41f083df15d2285c0c08ea4861711fc29b80571f1602740b18075002e01e41478a8b09ba3f72184c0cf0a6e0c2c194842d069a0cfc57c8b29156611fc0f083ed0a06157c0c58f89191a015c02a830907be289a185c0cf0a6e11fc0f083ed0406212c4268b8d187a)))) (q (q (ReplayFast.packedGroup 6 0x14dc2bd851b035e1f4c7e98f970b82289c1528a4483df198c156806b10c104162658015009a036c0e281ef0aca11cc3768fb9090237fc06781e107da07dc7288d2d06520d1c19d8673113e22945a78b8d11d224fc401884b03fe06e410382230a0604146e8829504ba0b060d1853705922a84519841905821e0c3cd845f07ba2ad2164c3d51f110b066ff80cd0a6e2a8451980ef0832045c63f853b0002051461983cb156a0b2c3998589064a175437e85a71be90976066853704ba1e6c5098a290dc626b214ac5030761097606685371f361c1450a8a1314161b247c489ad078e28a409285891abe169c2ea4105809a132c00a80cd0a6e0bdc5568ac30dc63e240e783d5135a0f1c53d8251144216940928057052a151c04e8a3f020a01d475a4223819a14dc4e489cb13b21b8c7c483d5135a3bfc1e389bf13c204942c5879b1d4a17540b585a71abe2702103c57b0a3606bc2ad811683df3ee46ff80cf019a14dc4e8847f03c20fb40f78af31dfe15841038223068e2a9437181d31f120f544d68a1915f61e6c7cd42239bfe3ee406782070ac214dc0f0847f0dda080c6498cc1109619cc3c1879b0f1e23ac60f8afb15fa374451c81970842171422f87af0efe0f740928d5f0dfd081e2b0853703c211fc376832906ba080c6498cc10dfe2aec42588430ce61e0c3c780eb11a6210457e85a71b960c0a0f7cfb90af6146c0d787d31fa63e5c2e085c6838b036c026804909960054066853713ba11fc0f08029038a120457b862f0a0607bc59b858109760ddc2c382070a662c9c2af80850b860b840b181750dea045c12e8a42840f0ddc2c086d7019a14dc3e8858307fe06bc6b48a25047a015414a870101de290a0f7c53700922bdc0fa804d0996005438181f70c9e0ca41a383971561071602480db0a6e277401481e1009a132c00a80cd008a15fc703844d0c4618143018b371ec6151c3768051038a2c9c28381ef06520d1c08c8ab1034609420f7c561005214dc1018cc110961e6c60f8b391b7216840c08a24838b14dc2268b370afe01142cd81af1da20b3459c80cb06ba1e0c55881ef158d036e02680490996005429b803d0356425406d8fb9056e316c68e80cf0cce022c127819908e60aa40e287fb167e2a6c0f081d781ce34ca0e2c4cb002a013484a80db1a3a093c02481ab1f720adc0678667007a316c0458199055201d4066847303c200c40fb8d2d0652227c71d810e833314dc57c8d1f15fa2a34579847f03c2039c2b08d3281b7132c00a80cd007a06a4026909503ea012429b8b3703c218b406d8af70c9e07dc14d83471561036e29b9095166e18b423f80cd007a06a453f81ab190e15fc7038c012106125487880cb0c02115c06b84e509c60ca41ae8ab1040a1bfc0dd8b271bd22dac2b08b3b200a210a026c049099600540668537009a2cbc4968fb915ea036c13281c520be072c0218641031a066410d8b310dbe056419483610aca0a045928ac514fa1ea43788ec5085e288c3648e8919b5071606d804d125a132c00a80cd0a6e09ec1438a7d0dbe05de01e81a881b7013429b84cb002a01245978fb915ea11d449680db20be2fc40c68051166215940cc86df02b2140c0158177164a028c3d4880312c62d3c7ed41998a6e3ee457a818d166215943208043039611d42408d1d183a0ad486b80f306c208545118b25158a07cc2c584ff0f5203ac378808b0d22310426d40db809a14dc265801500922cbc7dc8af508ea24b4066803101b61b7c281817703321dd436b84bb0c7a09042c38a7d00ae3d144018809169e2e2c0e28b250abe264c24487830962395c1b88365155e2b140ee8e98838b14dc36b824114fa015c7dc8af50a06166c77d8b3306e20eec32c8aaf03762e720ccc03108ea0d342b286371b2a1f946964177809a24b429b8049165e132c00a8163031605fc0b98811144629042bd851b1eb5036e0268537099600540248b2f1f722bd401881f508ea120449680cd007a06a468e8a7d0132036c3ba8581097605a4592821106520dc41b28aaf158a07c40dd83b301d6054c0fd8a971096075c3f78163030601d466c8a2281b70d3431b81f6813314dc0ea81d902a62a5a026c4cb002a14dc026809901b605dc0cc86d7031a090452a89c30502292a0ccc1770996005402480db014e0264132804d0a6e06644e78a5515ce2b6423f802b0396010c32081590dda18ac2b28503091e086c57088a5065224fc38687830f3626c479441998996005402480a704ca06641408275038a081c154850308e6033429b802b044629945408b29008619043318ec5031610bc7948d49144e1b2436e87831566162c66d83b5167a23a468a88a509621222111c02b0a0611cc26586ed0c56123c45288e9127e088c0c587a91e7a3eb476c8bb51b8a1c141a180190d9e39446518928844714dc52f8a7b00861904331897904463ca2154c5370abe0c6a103c0cd0a6e2be452b8af314e61bb402186411dfe062c2b087a912f23b14217832914321b242c58e8f0e1107160cc82750502132c00a8049014e120413285370af6166c28d815914ce295c5328a4b149a1e7423f85650a0600ac376862b0cc61a4469686b90d762294301893f1f1e0ffc38685e1141a10ec277805500ea2ed20ccc4cb002a012405382650a6e270c4ef89d108fe072c021864102b2) (q (ReplayFast.packedGroup 6 0x2cc47dc8af50aca11d4801905f0c6e00c46968b8d10962d3c40188a511d203346f68ac506ba026436f80cf164a0a546e88a231482068c16480ef155e31fc08b8347169a000429d8f2d14f9033e29b8dff16623ee457a86370062159423a8d2d171a212c6f68ac506ba15ec0d787d319ca31142cb82fd022e17045118a9701ae290402a81d902c1026629b8dff16623ee457a856508ea18dc0188d2d113e1204066803d03560adc83c8099180601d471d40a7809a012426580150a6e036c13280cf014e12040748dff2006299452b862b08fe15940eb89c30a0600ac0fb8d2d113e22945a788e91006047c52f8dd1145a065c0b7819908c6106420e8a51079a03ac1c888f4833314dc3de87c914d2299c2d58d1882df14dc3c1878f08c61084534411f8af6146c0d787d3188a13a478740e98996005402480cf014e120406d8265009a14dc531816f15ee11fc1b98e7b00862fc459b856504322c9c02886ed0c56075483381c513ba14cc015839901ae005c63f81631769033e06d8265009a132c00a853703ea03a46ff8fb9019e2be4018811f13be09c413e850315362a0434882fd05522ca419188a5169e23a44018dd1148a065c20e808d18961d640abc1f106ba03bc22d815707b2049208fcdff019a14dc0d58d1d02ee1d4454082671535033e265801501d2013406d80490332159423986ed1f7212046ff80cf04ca033429b81e1006234b4728889f114a2d3c33988e9100603941628207023e0d1c19d820104e209f428182211ba20b040e782231541073e06685370dc6074c0e789ad141e097c54142238a6e2a1c5198a13082e065c0c0858b08c61e0c4c942218a6e2ab47858a7a840314dc4e481d30445047e33982c5171a212c5a78803114a24fc474889f1082228443e8b5b006215940fa8265099614dc21b90310e1a0804270829b04e209f417d86cb05d20b9416982a5023e07c45448ac304c210746e88a34823f1e0c219853706061e3c6e886891222246447b8851104a220c396822108160e2c08f830908c6106420b8a30861314dc0b181a3032e407c50543038a6e29ec54a8b2b07b6361217dc1bf107220fc476892f0d121e14367429b83721e0c36480cd0a6e27643cd878f13c2278c4d689c9053606ec20d90fd13890b165c6884b169e200c452893f11d2227c42080310aca07d4132853706520da41ae843720621c3410081f10a36138414d8271058a0b4c1528a89158609843c78dd105c3107420f8a48858b14dc5508a8701d63184181429b8a6e272417089ca81cb227c7dc8481019a00f40d58d1d086e03942a541998dda3ee46ff80cf03ea0994066853708fe07840cc83ed150a27441388a8d0d220bec17e8af30ac23c2c552834705360c240cb8a3900ee039c2d68fe6853714dc0f88abb07de03ac56882c5060221d443b8b850fda23ac6e8807505350c262b0853708fe1bb420b846308b61e0c3de83c90e1a1bf457e82cb126e0c9406b900485fb146c7e742fb8a6e0ca41b4835d154a07c455d83ef01d62b44162830110ea1fb403a80770537098420e8a3883333ee46ff81ab1a3a1d441278667033103a606d8265009a01242658015019a14dc23f81e101d22cdc2c0844d097642541bb848115ee161c4ee83ed0c5e140c14d8b270a66157c3bc85c3113e058c04a8e3b022d0a6e1bb85810dae03343e88583035e0ffc6b48463047a0c7438040e98092078423f81f501b6013426580150a6e1c0c376862d01d22bdc3278565006234b444f88a5171a210449f884b0536074417b839715620d1c38586c90d96182c3358b3885ef14dc194836906ba1c2c1008ab1158e0b8616982a581d60c0214dc04d0092132c00a853714fe0a6c7588ab081d301240fa8265009a132c00a80cd0a6e01142bf8e070c0a18043018f630a8e01442c381ef13ba09c413e8029153229fc81a806b156228941a3825d164e1694283818107b609141128ad701d22b1c1ae8417023211740cb8783148601dc6ea40e9875a14dc07580e9058a290c1808197083a21e423087831ce109760228c9d035e0b3476884e509ce113c1ae81f104c107be0d58c0081b7013402484cb002a14dc06d80a7090207bc6ff900314ca295c376862b08fe15940eb89c30a0600ac0fb825d14be15ec28d8fcf10760b8212ed0030a6e37fc5328565005634b45a78803114a24fc47480cd052a37445068a2d03460b24527825d066229440778c7f000230cc533879b1d2d097629b870d0e161e0c3cd86c914ce197c2d08e1483ef14dc532856508fe18ac69688a5127e227c42086ed06520d7438686ff14a21e0c07581e906062e6c1cc83eb0ec6169c26f877f14d1075e29b900308fe00f40d582b71a3a31cc3338751145a29a4526821f03ad07be26580150092036c0538481009a033429b8a6302de2bdc23f83731cf6010c5f88b370aca2c9c02886ed0c56419c0e289dd0a6600ac6468d2d02c62d3c087880301ae027400c8398838b010c0e58373019a06ac15890d7021e08640e2840d03e507160218373019a06ac08780d70a6e072c86b8a250562086473d8b271a4a0c6452184630b5a05ac3c18fea820b072418981c681b7013426580150a6e036c0e28dff1f72033c08289df15f211fc0f083ed0a0607dc1548b29027a173c14a83290372289c1648ab3037607bc54041f79bfe) (ReplayFast.packedGroup 6 0x86c2348b01160e2bb40ea86230c061e942b0850b0dda25f444f88a5197624fc33c80f10e190136061828b04fe0132061c0490a6e2c0c01d80490996005429b80c301e6400c52c40f38132030c01d80490996005406685370fe2296444a83731cf6072c021823f080a11a45808b0715da1e942b0850b12761bb4312897d114a2d3c49f891f0e0a1a9c364867901e32a3c61a8abd038e0cc455340c3899600540788fb9090200ec6ff8049019a03dc29b87f1160e2bb44058839112a11fc0f086ed0c5a00c42b28469091a228444f8b8d16b632ec425867303fe080c07281b906520d1c4e98207154e030c0df8b010dc626b41648f891612286c1d3858d03023d9a078c0990c5200ec02484cb002a033429b87f1112a11fc0f0846901e2274c01480f3160214440858b070b02113425d837709022bb429985870abe122c2e1816303020af450d879f0b422c22085c0490a6e03cc58080f113a600a40f080990c5207d401d84cb002a1c0c37687a50ac233041948347154e1b8c0e9839705920944022864e81e714dc02480f113a600a426587f1112a11a40f0847f013218a401d8015019a15ec0d780f3160e1b5c0f5844d06ee1f442c183ff15da35a4287848b047a227c2e88b0a81e700ec2658015035e14dc02480f113a600a404c81f50e0603cc19483471da22a9c022864f072d03ce29b8049099600542cd8b090f321bb401d81af03c211fc3148cc1063e15945858aed0f7e0b32078c5370092078404c81f50076132c00a8091007a06ac84a804d160e1bb406e8b010f4a15847ce8aa706d2032c1cb857f0c9d03760668177212a00f42cd8c81211a2f2c338835d01ea081422b8cec8077012429b803b1605029e15a80430396190410a821b06c207cc34880cd1a3a435c079808b02162e4201dc03b009204840538265099600547dc85370fe22bb444a846901ba29640e580430c82063410d8b07065218ac2b280f113a605640158b011a0214340c587a918f103c629b8049024200ec05380dd14b2132c00a82650086072c320821b06c22af4075821503e63ee4576818d160e159431586ed0652075423f84810d2e048c68e808b16020a3c49b8d2e81bb09ec143804c81b7157c0c580dc814f132c00a8fb9009214dc576847f014e29645f8818d00a22c1c315856501b6274c0ac802b160214340c58c8c81b714dc26580151f72012457680a714b2063458385650c561bb43208043039611fc24f89110d2e307415a90d7065203cc1b0821514362c0455e81d503e6060c3d480eb0496405434488fc814f012426587f1112a11a429b80151f722bb4066862f0062033c58386d70b0212ec31e80a70482274c53a80db10fe2e34425897306520cfc1998efb0da21c8c5538abd01d304fc2d240db8c7a132c00a85810dae14dc7dc804915da00c431781e108fe12042a6854f0abe2c0477d851b0f9a0ca41b2871d1926324416d8700814f132c00a80cd0976160429b8fb900922bb4018862f03c21fc444a8469007a05a41088b010652157c05340cf806218bc0f0834d0aca029e1018b8f10fd00ee01d80490a6e2c0a01dc0490242026401d8283051a013602484cb002a033429b8a7502ee274a01dc04d0132012409084cb002a14dc52c847f00862fc411f8051160e18943d3840515da159401d89d30a1e00ac1838c8d0652058c0c58ed1160100ee29b8049099600540268a59047e2c1c2028aed0aca026409087a70c4a1bb45f880510fe2225423481cb125220e4066817721ae29d450d83b90076340445088a510ae24fc386870506861b3c0de8e648077012429b804d14b2072c86b84cb002a03340bb80910132048411f8b070f4e189437687f1112a11a423f89290fe603dc0088013007615940538329066e0d0c8468abd154e2c0437181c91f12142c163848707ce229439b893f0d9e1c12053c4850902159404c86250dda012426587f1112a11a429b847f1276445447e8b010b4e19cc33c82f9151d013604c804902420a240264099809214dc582404d809204842658015019a14dc3f88b051072225423f81e10c5211a402689d30052026458386d70b02113425d8aed0a1e03c44c48b0b169e2e3448f884b1c3607fc194833f066606fc5538abd1f121bec39087830ea638dc32a8b08813314dc02480290c52078426580150dda0d343d38cc11c3615742b28561197e2bb4580888d008a381c2cd860316120ffc7658a1a809b012429b8b050c52078423f812109960054066803d009a2c1c2c0844d097605a45768587160200c4285855f0ef204f4452832911d204640b190b0809b012429b8b050c52078409086ed069a1e9c0268aed0aca00c4660404d809214dc2658015019a05dc53a8121190e0d5450d83b9011a2c04026908c811b0d347d68b971069013602481210a6e132c00a80cd02ee29d4643835514360ee401e857f1c0e18147b18051092a139c27184e50c020d343818b0503ea166c0d68bcb040a2c2460087d70caa0aec11d83d1037603d41ab8aa68093132c00a8537009201340538b2f1bfe3ee48018b3115ea417c31b84750aca00c469688a5169e23a4401809904ca047c59280cf0dbe09c413e8dd1152e29f45208691083a02341308759032e055a067c0cd0a6e06ac68e81770ea229f41338a96813314dc053804d099600540248b2f1bfe))) (q (q (ReplayFast.packedGroup 6 0xffc35486a3143e1e54339867902f62c8c5498db90b7e0be44eb40ab802a045458f80b90946132c05580f5023a05bc11f89b70c621e9c0cc8b1b12ce26cc01589010ad624fc4cf41998bfa11dc58c89d70ad60cf208ec0cd0a020a2431a8031023a2c6c4b389b30d821b0c362818b12021eac49f8957027e26dc25d8587021626e42d0897500aa24344018809169e2d7c49386a90962195c245898b004237c46478329132a0f847c4413f869a1c1a08ec0310c6a0a2406685010bfa11dc0f088b91632275c46e87ab16a6062c480856b111a23a44db84bb0b0e2f5c08e8329067e0ccc5558ac103a63e2487d83a7058e111456983f107e616f208ec18b006218d4144900d1b2a212c4938c1f110903d600a81150a02166c07a816f17e208fc0218051136e18c43d3811d1636259c4dc86c10d860a3401586531c1e1aa419489251da2307c495411d8f4e18c45f880510086166c2bd85010bfa275c590828d0056194c08e86a9143e247c1ff8e6117c21b241b08cc7158103d62cd85c901ee1404144863501ea2c6c4dc86c10d8a194c3d086a9123a329439f87410b0e0edc7c786e3132903d60188635051214042fe88b71642235c32987a10d52249448f8b8d16be3f6470d834d0ae902ae06680b9002a04542808b1f090a00f40d480ab01ea05bc0e5823f21ae26dc3d381990bfa26cc4c5813f12e906663d3850114f22c6450f813f8cae0a0c2b581830b16301c5f94115963a17f44da40f58062033401e81a9002a140431a813f136e160425d819906520cfc08c8115032a068407a85a5037e071655585fd132906fe36b81d31f1243ec3a983fc83330a240cc89b313161eac32b86a9123e24845af888d16d606e483089750306172a0ccc5fd1c3629e458c884d0cae066209fc34d027d05be00a905f0bfa297209fc7a70c621404144803102462c6c4c586c10d86195c70741238a0217f423b8b190ad638fa055c0cd007a06a424084a30af6166c8468bcb190206b40558671040a1f5c2df85f30a82082c07a83610c9e182c0048ee108aa02ca05cc015094602e458f8af11eb2048c09f816f136e1b5c4f48dad0afa190c01280050006151c30585870ca206fc58d89b512ce26cc4bf86c70d821b0c3628509051a06143d5834b038a16844dc873f19a6255c4aa83a7076e2e14439899501423e241ac8019002e0c044cb41c58b4a25d43358055131636e41dc8db2838714245f78d94837f17f458e89d716322974284828d030a18a41a58d950333249c375416f9eb22c7c75b816f163626d44b389b30d821b0c3d3828d004e04ee2b7813b0e1105be58f85fd163a275c58c8ed70a120a3401381850ade38d46c684b5072904fe7ac8af1163e010424d89b71d6e04fc58d89b513661b0436187a70a0a15bc384893f128232fc4758d0f12ea034c83081a90372072c4c5897f050618cc5b5413f95e2126c4db8041163e17f40ab88bb163a2c6476b88990a0a15bc233813f14ba072c883864721ae14fc29e8a1f03520034305858b14f201443288283116104fe0c4802d05123c1c70d41239eb22c7c4618577024626dc36b89e90936190c1ff8025000a000c30585470ca2161c2ca813f163625fc4da896712ea26e4360834b051206143d083bd19a504fe2fe8b1d14ba275c50f8b210696070a091c8c31eb22c7c75b8123027e055c4bf86331369055e2fe8625163904fe09f8b1b12fe26d44b386c10d860a243d381850e0e30f46ca413f8bfa2c7452e89d70f4e00b41448509030a386c6ca884b124e307c6ab41238aee230c020852f1c0e139427386230c0a41840918b1b12fe26d44ba86c10d8600b414487a702f61c1c49f8be1197e222c1018fd71d9a11240ea898f07d60ee41d58263131608944cc41238bfa2c7452e8a1f0f4e00b40f0828902f6386c6478cbf1556223406a844903520ee453c40b9819a2c7c578857f089a101402289b71c0e188c30286031ec6151c028858701722c6c4bf89b50d821b0c3628289069a1e9c383893f12722f845c28cbf194a222c5b5810b1372166c2d089b312ea14140c188351c1e36e41188967024306a44c5410b8ca61cfa05ccaf10afe03340228e070c06151c2c386051ec60144311844d136e101458f85fd0a7222ec58e8a5d107e22643d381e105120d3423380b9163214144588e4b0cae2c8453c85a100c2287c4eb818300521f8c64781be81732c7c22689b7080a29741a68b1d051215fc06680451c0e180c2a385870c0a3d8c02886010c46166c64e851507fe2c8427284e309ce287c3298e4b077a14244eb81a9040a42345e581ad14f21f5c05c823b057606ec1e88aab06ae03d200ac015094503ce01780e10ad21bb41a7846d1cf103c6020890e81cb1a042d986ed08f6421c061c8d11182005c459409988f6008c4498553115d013633b85690dda0d3c3d38ad5172624fc2668c6c8093060c739403b8c4a1bb43d38c9a802b14dc0248b030076012426580150a6e01348018a590996005401d80c304ca013408f8fb91bfe1a5c024853708fe07843f8849f160e2bb4580889512221bb431680310aca11a4246889f114a32ec49f867301ca274c138827d151e1a2453a878f0cc607e438686c9068e40d4553404d813201340618265007601242658015019a14dc23f87f114b222541b98e7b0396010c11f84050432) (ReplayFast.packedGroup 6 0x5844b381bf136e1b5c2bc83ff12ea01540bc81c5838636546dc84b10fca200c2458b5f1be106fe28085711c1e1c1c0d0c4b12109058664081b101260a444c789bb03b219f460d4121802a04540b78045015a2c6c36286c10c6a140405584a301ba166c4b389b90ca61aa448e8beb194a12dc39f40ad806218d4280847703c2080c425884d171a249c1d2848a808b05bc00a81150156128c57880451eb200b4056904302c2068409087830f4a1e7c4db86d713d2126c2be864321c2319c00280030e3a0d7c30585470dca19442c381bf0d8e17f44dc8995132e19ac2d080df03ba262c4ba8301077e01640dd90e910e906fe28288bb13ae2c8444c81870cd6119c70f8a7883430994145827304fe068c2fe8967131e06844c541a393ae2a4c53c81a18082321c6054161815600541948351068a26dc32181510389048600a81152086141401680ab094602e458d86c70d821b0c3628121136e1b5c4f4849b0afa190c002800312ce182c2a381870b0e05843358e2f0b42262c4ca8975077e01646dc8b5d1a8105862c386510b4a19c44dc83d90e7e255c4aa8b8510e600cc49e8019002e01e44bb8301131e10740c8899705260d7c22d41218a0a18cc2b78e0f06fa194c32b80fd92ce26e44c580cb85563c7a05cc5050bfa18a40f08e4d0406306c549884b109a19d460f892716460d4c71b841f164212e432b87b314f20a4c78f83db08c2275c0b18db8815b00b457885150aee032c07e80b90f063e5c0908975015a26dc36b849b1c8a43844b3846b09c60d7c02a85f9132e067c06f81dd02c225da056c7990f1a26e405689ba82432bc42bb85150b9200b42fe862903c222dc50f820311ae212c09089b70ae6126c4eb850902f23632090c7990f1a2c840568b2281fb1454132828b04e603d42fe8967131e010461240f59526024c4eb40cb86520d444db86d70fa2438205cc5770a2a032c4db86d7093639143e883ff08d6138c87085f906be067c05c896712ea265c4bb805503ba01dc7d540b98c5202e2065c02d0c6602e458d86c10d861c1c49f8b85197e080c7eb8019131e024c4b38509013a12e470740b9805a17f40f08e4d1526080c049884b109a275c60f89270a1224f471b8cb5147a194c33a85c1164204a45914045802a2bc40b781150156128c066857f089a011470389b70c0a180c05c80f520861e940658329068e43c408c81a304a2071207ac57f04ca0a2c0f789d70bfa259a065c0cd15e215fc0228e070c06151c31180cb163626cc36086c30a0a1c1c707893f0ca6195c4dc898b0b4205dc4ba8967030200a421440cb819a2bc42bf80451c0e180c2a385870c0a3d8c02886230bfa078445d8b191132141423388b11c96195c5908a790b4205dc50f89d7030200a411540b9819a01142bf8e070c0a3d8c3018601002a128c22689b702de045405580dd035e145464e859b07fe420c1668ed1019632e4235807301ae1e0c228835d08ae091412e821d01ea17f405c828b13ad03d64b389bb131e00a433e80fc817317f44eb8b211556096c56040ab8172005458f81150a0202ac7ac802f01ea068458d89b30d821b143d5856d03ae05bc0e581bf136e1b5c76f81f702420ca41a08335132a265c06a81c91f120b1c31d89671f3625d41ef83e30ce107de0e587ab05060a344c589670cd6435c4dc89750b12343c0f5cd13021504860e5856d031200bc090897521ae259c7998c63169e33c400b801f1b36122447484af1de504860c48f9b1a1e259c4738b8b007e318c4488103089202f41dc812083af15b43d58189005e14041a582890c6a3e8478384b5095e37c440341a1805e140400a85fd08ee189c58c81890f5615b419e9081101e275c452828911d205bc68781cb023b435c50f40f5817200540558f59005e045458f84a301ea05bc0e581a116361b1c36086c5037e26dc36b86450af23b7c1ff865112ea066408e81d706520d0419a8c4d0e4626544a4899683af0ffc4ba817b03ae1e0c393836f06c626544cb80bf01be0bbc67c80f883af073c224411d84ca0a0c13b828d1316263c08e8966839f222c444886b194a1d044dc85951e26151c84e8994837f2c6c36186c103963d640178b1f1d6e15c431887a70e0a24fc4a088a519d234b400f8ffd19e225d486b89668343005425180b9163e04540558f5901ea05bc0e5802f0bfa11dc31381a1037e26dc36b86450af23b7c0e7832906820cd462687231556252456041cf802a128c08a80f502de1b5c76f857907fe287c0e3817b0ca219140d0802f0a02121424081cf0f061e843ca872716422c8c1b783630cd616fc5558ac114f20a9c05f80df13ae03e42008f8a839f303435441c7877a0ee4590866b14f106fe7ac8501163e3adc2b887a71c7d0686132828304ee0a3453c8a9313ae0476030808b007e320405a40f5805e14041a5828901ea2c6c36386c1023a26dc36b857907fe25d40bd819903421e0c3d08795137226ec2ca85bf1e26151c75f8995017a1474177896719c621b20d0c63505121404224888d197e22944908df11b7d066636b83a7077a0ee44dc898b0b2a41fa08ec6c30d8218d4144834b005e14042b887a71c1e267c66084b1127e0084452848a81eb18d4144834b005e140424284810bfa11dc0f08e1b027a212c426855d0ae22e3460f8927136e122c36b84b10966)) (q (ReplayFast.packedGroup 6 0x19141ba8f351dbe3d646a881511d5a1574335802f15822aac4eb8a79020b037c19781871bbd03f63c1862708ee14042fe8e7b1cb23d644db802f0ae21e643c68d5316422c8c44f8b4f0b2a16fc40180cb13ae24f451e819f084217dc26f837f0efe2a4c37281e71fed032e64081b1032502b600a8045012617f40e58115015602b482180cb1eb200bc2b6880f030e05f408e89d6819700540558115008a024c05690430c4e11dc28085fd0396128c26580cd17e208fc021837300a226dc2b580fd16421b8455580cb13ae00ac64681750246058c51e83311a4a2b02065c37303962c843708aab0086033445d8091034e06ac0658a1f0cae162c3548925123e23ac5f085df119205ac5608d25147903f605690430ad60dcc02180cd0c4e11dc2fe81cb0ca616241a98c09124a24740b18b8d194a046463f8fc30a7a275c15890d720ea03d450f8105078a2aac3658748815b189c23b85010bfa22dc4948e7b1cb23d644db802f0ae2354c6648e3f114a2d3c30a8349127e247c3828e370ca61b3a049c5fd117622640e5811515e2119c2028047220e230c6d686471eb214fc29e9043136e182c006850502ae1e9432880510d5222c4492858b183e287c86b89d7030e36e2022c015022a02ac0b780450a0218d40499043015a1e0c3d287930f3e26dc089828b04fe032c2fe80fc81972c844eb80cb14f1044e0188141137626e40898f5903de0ca40e241ef8ada2c6c36186c10d8e00c40d081bf132a07bc4b381871eee07de6ad8cdc83df069c06589751316072605f81bb05e1044e36b80cd212a16041bb8e570976259c39086050b421bec4d68975132e044c4ca4141806217f423b81e116462c840a08f590ada173c09e81b906520d140bbc6e11555050636b80cd212a16041bb8e570976275c39086050b421bec4d68a1f15822aac089c18100aa3a346f740ad802a024c821811502de011431a85010156128c26580ad04ca0a2c139827f01ea2c6c4b3898f13161b1c36086c503a23c7c03080b91b9e26e47ac89990e66194c2c4810b0ada255c4ac8955129e24844758be110f61a7c68785d5133e19cc4ba85a7136e144c06983d9028226ec121811b0ece08741c740f58a0217f445c89d714f2237478f8b210ca6162405c8f590ada42044528b4f11d2247c2ea85df0d3e05c433a85bc817303340bb40ad802a024c821811502de011431a80ab015a2c6c36086c501ea26e405c832902263d640e2c345038726540dfc1d30dc1044e00a80ab022a05bc0228093208602b405c83290c6a2c6c36086c501ea26e436e8485090200c428084a3019a044c4db8581212a1f1472b84bb0e4214cc4b386050b0e16844d68975132a060402a832d1fc636e44cb88e910121bec2ed89271376169c2d88cb51aba25dc3398fd5131d044e19480150e060d1c3278397132902e631a8b1b0d821b1407a89b90d86140405c89b70dae044c7ac856d0f8a06fc4ba85a107ba069c3ad89670ca2061c0e141a781a6069c1c041bf82fa212468741a186be0dac4cb899501be07746418dee81eb162407a41138c6a2c6c36086c3017226dc36280310a02033484a84bb12ce161c07a89b90b4225d40c08055038903d61a98ca9021502e628087071c1e15ac0d040ad802a024c821816f008a00c408a86350a02121405585fd08ee078405c8329015a3d641a2856d1556203c164817d143d02b619485fd02de005408a80ab019a02b44db86d70b0212ec07a8c4f0f8a181439089ad0dca2aac64d832d0cea2b0437d8b2281eb161c194801520862c842d2865306a60b2448f891d15562d7c65281ff05ae0b7c3a440ad865205bc05580150e060d1c32783971555024e022848502de005408a80ab0946024c05680f502263d640e48351068a0ca44db89950dae06fc0e982c903af013c12841c9802a128c0b780f502263d6458d86c30d82024c01886350a0212140b089b70dae15e41ff8975037e259c027817900aa1f8c6dc81b91006318c5af8203003a077407c8997017e0d7c1288994837f15e464081b11d9232e44dc878713750586018857102431c2c49f8cbf114a37c469641138f0603340d7857b0b3633944dc85970f321e1c4db89bb06ee04842c140f58f0617f407a832902263d641a88339068a26dc5608aab0af235a40e986e10df62c843c38b2282271e0c06681af0af6166c0898ce51642165c3cc8787136e2c8c090c23d1ad103d62fe88b711ae078423b87830126172401886350a02080c09e884b109a15745c68c1f124e122c25884b30d4619e406e8db902c633942ca85971642287c3cc81790ae9024e145827301ba17f44b3898f1902024a06ec0f50a3a275a056c015022a05bc02286350a0202ac056832901ba2c6c36086c502423d641a88345136e26540e98f750dc2161c4dc810b0ca632aa090c0cd035e15ec2cd81191372000432986a9123a32943a0810b074e161c2c78bb112e903760568015022a05bc02286350a0202ac2fe847703c203741a88339068a26dc5608aab17721b9437d8c9b0cea2c8a06ec0150bfa22dc46b816f03c2011423b80ad0652172401881150c6a140405584a313fa03740d7857b0b36275c08b8b2101ae194c3548925171a1fbc7ec80770aea28f419d80ef158102b60b780450062005408a86350a0202ac25180ad16361b0436181211eb2) (ReplayFast.packedGroup 6 0x22458f82b7049e199c676904301563d6401680cb0bfa1b0436186c5137625dc0b880d90b620374578856d09fe177447388e318c62d64080876906a219cc4db863d11dd037631f80410936381c4db855d06a2250c38440cb805a2c6c5918a3d03c205c42d880cb15e215b427f905916ee4202065c63f0082126c70389b70aba0d4431686e7198102ae68e824f20860adc67686671f7237fc0d58af1136e1d4427f86370ad6025c2fe86c30d8a267c4dd8977131e24dc20485b112b9025e31b803116362c8c54981e108ee1cbc37386831d7502260b78045094600540449043012e3d64016834b031202ac4db86d70c7a126c1208af10ada024c36385fd0d82262c05689530c1626e432885890776334a056c1b903a626541d98edc81272c6c82c8092815706241a5802d1a3a00842b78af10c7e03c40208ee509ca138c15780ab0bfa1b04361898b0e1225045f08ce911160404224844701ae03641dc83eb12ee25d40c7815e81572c6c45b8a790c5a07844948203109a32fc61e888d0e1e112469183b30d9d025e00a816f0112410c02284a3019a3ee401e80b909022bc40188021136e160425d821106520dc41b281f102a6025c36385fd0d82262c4ca8997131e06ec1d981dd1e5e40b204bcb1b14f22aac5498ac10766076c1fa8b7a804300c41a686370ad6024c58d86c3133e330449f8021114a34b2044c0451a3a128c00a822909022bc40448031136e1b5c31e85790f9a05a41208efb07fe029438e8f5906521c04186835902a6025c2fe86c1131625d44ca898f017e0bcc0ec88692059025e0188b1b20b2287c55581e102f6323a044c22915e20d340448f59005a18dc2b8809316361b0436181608127078423b88a681130d3468e80cd1f7215ec2cd803d035a02e45e5848115e2029406b8637011217f436086c30d8a26e44c5813f0cb20eec5fd40898c6e00c468e8b1b1646078423b86e71922324c03a868319be0a8c549407f8b7e14542bb812880c3015c0dd83c0808b02ac2518015022a01140498061011217f403f90430f4a1e7c4db89b90dae19141ba8edf1d5a19ac4b38285131501fe04485fd0f0639644db87990f1a26e44dd86dd0b2a032c4b3828500fe262a044c08920861e943cf89b716421b5c32283751dbe3ab433580ac81131e0c72c80dd136e275c3cc82851642025c53c4061812609940228015022a02ac25180fd0a0203d458d8105208601847ac856d0112259c0c3828504f204644c5898f137219ac70e806b0dba01444ba8edf206a343c4db89950692362a044c56d16361b0c3608501039600fc86b8c1112ea26dc687863117f9018600a84a301560454022809301fa03d4082904316361b0c360850103962fc411f804306e626dc318856b0e0a24fc4a088a5124223ac4be84b1095e1a7c2ea85df0ce6169c0b18c7f00c2259c1428181131601ac4ba406182c6099486b806112ea262c0b5826d12ee263c04482d0820b2c6c36286c30d8214041328e7b1cb23d644db802f0ae218c4382893f12722e144528ca5092225f469684af0036042c4dc85950f9604144b3828504f2026c4c5898f02f219ac2088974820b320401f81b11a7e30ea07ac015022a03f42808093008a072c05584a30bfa041482180f51eb200bc2b68d53114a23a46878a1f21ae275c0c382850c9629e4590806b1c3903d600a84a301560454022809301fa0414821862708ee17f413281cb019a08fc0218373136e086c2b5860301ea275c14282791f8629e454988a5038230d449f8aab17ca2b0207ac3730086041482186270bfa09940e584cb012206ac86b80f518fe09b42068a92820b189c2fe85011cf639647ac89b7005e15c46a988a5127e03744eb828504f229e454981050dca1b9c59185bf0f7e1a4c7cf41058e1a1c141a486c9155603540e040dd8122320401f8c2b00c203741368a7881fb024c1328045039602ac00a8af1080a011c8838dad0c8e3d6410d855d0a7e14f44db8bcf042a0ca41ad81d501fa2c6c4cb86c70d821b0c06f8c43060103f657880470396441c29f800d00a214f4323860b0ca2045446190430a0a36b44db855d0bfa055c45d8aab158222644648467127234ec835858b1642287c33590d7015b29e414289d68127011400a81150156128c04980ad01fa2bc4280812320861e943c9879f136e26ec4dc86d7047e19141ba8f351dbe3d640a88d511d5a1574335802f132a265c4b381051315048e07e8af10a022c6c36186c1039639ec72c8f59136e15c431887990f1a26e44dd85950196259c08e893f0e160ca41a486e1132904762b8802f170a229401a81138922006c04e40fd918636b482187a5136d02b600a809316361b0c3608045022a02ac0568af10a02044c82180fd136e1b5c11f864506ea3b7c7ac81511d5a1944017856d132a259c0c38f3318c62d3c08c89b90cd6262c02b8f8b12c6200425788570912007c16c810082331b14360858903d6192a07ec5010c6215ac07e41138a0239ec72c8f59136e15c431880fd8e0a24fc45289211b7a25f2056c01501262c6c36186c1008a072c08a80ab080a441c4618dad0c8e3d642ae853f0a7a410c4db8bcf0a0a26541a4870912822f844758d0f12ea435c4b380271e65024e0228015022a02ac25185fd0126140405680fd20861e943c9879f136e2c8c59086d7047e))))) (q (q (q (ReplayFast.packedGroup 6 0x140c2b8898b00ae02743ff880110062d646528be10ed61d0438483eb074e391a065c01501463d6401085fd008a007c0e586411ac626e436286c30d822c7c0658967004e061409190430a0e162409f89b70dae36b41208af1131615b4089413f9eb23adc09d4123802a028c7ac8b1f004217f4022801f0d821b140658967030a1b0c25188c304122bc44db85030ae23adc08ec709021736344a040cb839619046b189b9183a435c194897502f60ef42c78b7c814700842fe8015008a007c0e586411ac626e42518fb920062fc40c680a715e22c7c02889b702b2259c01585032086062c2b58f6c8043007c02284a3002a00847ac80a313ae009c0658f49164203e48218589021615742b6910715e1042e0c385071636072c7cd8f3312c6287c5a780510966034c0068915008e2bc207cc2b3004e2c6c28d87d305fa230c72c810b1b122a4c57889b70cc601e423b8503206615c453c80571769032e00a801f00423d6405189d7004e14e440a8b1b0396011458f81850196410c28380f9136e1b5c6d6895304822bc45908a790ada1624089c05712c503e62838f59163e06140138eb70ade3e6c799880518c62f8422481031f5e0b9c06240cb802a00847ac8b1f030a009c02284a31186082457889b70a0640cc2b88eb7023a07da051c015003e00847ac8b1b039601142518459183a435c58f8329143e05ec0449043039a162c4db856f014602d6578802f09fe40cc30d8d0e8147072c86b8a1f183a0ca422c8b1f056a00fc68e8539107e07d40788ee509ca108c05a853114f20144328865f038e2c845bf8cd30d9606f2044c045183a0ca415a84a308b2347400a8f591636230c104813315e226dc591802f08ee40cc2b886e7057d008600a8b1b008a128c7dc900317e206340538af1163e01444db815913ae00ac23b85032066410c0c5856b1919007e02284a3002a05bc0448021163e032c36385fd0d821b0c4b380f91eb2007c1948351068a26dc0918994803f037482181870a0e00a409d89b70dae09044c580570146200c5a7811315e215b44148963003e3f6a089c9b70dae09044c580570f9e00a434b848521c203f40d0889b121218e206ec51b05fa263c0ec811315e204fc194835101b904fe281807903b21f4c014811f136e1b5c31e85790482319c7cb898b132a25d48168b611f05047e31b816082270bf44c780790fa6146c2bb852d1266262c23584e300ae3eac2fc819f12ed03e601486c50d8217f47dc8dff15e226dc281863701f2410c2b5899f127e2e1445281131a5903e67dc8af10a061f4c17e811f035e15ec2cd898f055a33944dc80791316161c32c80570e7e329c04e40cb802a008458f808902de011425189d701963d6408c9043030e03e41948351068a26dc55581238dae1f3c0e982c921c2075a08cc0290fa60bf454980790216364c3ff880316be04641948351136e1b5c31e8f3682332c6c0f0820303b6188c308862d15e223d44db857701be1b5c393835f1581042e28d816302da05e451e8a1f0b82165c6b740cb80522c6c0f08fb91bfe2bc44db90590a060154821856b1f36024c50f8329068e0b2455540559f722bc42818b1b08ee37fc4db851b0fa60bf40d7857b1f2e2a4c1488a1f00f22c8c02a809d0dce1a0c82b4021811205bc02284a3002a00847ac802d0696032c821818901f21b1c2fe86c10d86259c283813b136e1b5c0858241111a262c5c28f0081f300b458d88bb13ae078444c850701f226dc36b824114f2015c07e811595e215b404940fd8dae121431f846713d215f400280030c16151c3288587199903e62b7862d19663cca065c34b005a032c36385fd0d821b0c4b3818501f22bc428180fd136e1b5c0858241111a262c5c282ce81f3146c31f85771ff604544c580f90032364c5c2888d0892348c1d989b9132a197c7764115852e10bc4c786e30dba01e44ca89b91b260edc6d940f98c7e15dc703800300ae03e405184ab09523a644ca86e307fe151c4ba85950772334c4dc40f990062e145af888d03f6112469181bb077226e44ca897501d31f1c32f85950e69032e1a5802d1636275c0f0818501962bc482c84770a06080c6ca884b0fca307c7b8848a8197061445b89291636078428d834b005a18fc2bb8ffb1266381c27180030196080c0fd862d136e1b5c3e686491d7e09042a38651164229e42c383bb03761b3466940cb830a14e440a884b197e33a460f888d1b26112400b807901f22a4c14b8a7907720ecc0624021811205bc02284a3002a03347dc8af10196410c27f8021136e1b5c31e85810976090408286c70bfa1b044b3898b0316015c7a28b85111a042c194833f06661c8c368899501d2265a085c6d70482262c0568d2312a626e2082c0450dae090406684bb0b0218f400a8fb915e2410c27f8b1b13ae416453c81e10316015c7a2880316be4034194833f06661c8c3688aab01d22b02065cfb915e2146c2bd859b01ea032c36385fd0d821b0c3628967137203f44db86d704820ffc4c589750cb20eec0e78eca81fb140c0188637027e24fc5c28cbf114a40346f8848b003212cc04e40cb80622c6c4eb81e108ee032a07ac329069a037688089b68197140c2cd8b2120b215ec101884b197e2e3460f888d09163b2c2598a1f0146165c0d281730be6170451e408982de011425180151a3a) (q (ReplayFast.packedGroup 6 0x2a4c76d8d9c80af005458d8045039619046b1807f003e09942518fb9031a010c0538af1136e086c0ac89d720660ca4821818b0a0e00ac2b5861b20d1008600f8265008a128c00a816f00aa410c01085fd0d821b0c02b8b1f00b23d6404589b70dae18f4120898b04fa099c4b3898f0d2223ba045c02d06a215bc384893f12822e1467488eb00c225dc05789670a0e061c0808ed9002e026a030c1711b4501662fe86c100ae2c7c3628055208609947dc80ab1bfe2bc44b389b709fe09f42b586371316267c0e8893f128224e445288eb194a25f425884af0bbe1cfc0c089b912ea01ac5b1405780aa410c132826f050e09ec4c7896713161a440458d1d055e02e403c90790c4618f47ac848115e2058c4db84ef09fe15b46ac85a7128223ac7bc402180aa410c1328021163e01647ac806113ae09c413e8a9314f201e40278057136e1b5c120405783a2061c28383510ade429c02b906900fd01e634885170c7e0a5a030c02d1636099468e8ced0cce28f4591817101b201844db86d70c7a3774120869114f2099c549406186a215bc31686e71bb101660108b1f1636078402a904304ca3ee40558dff15e2275c4db803109fe11dc138827d0ad61cbc5498a79113e2294474805700fe162479e85d502c605d404a85a7147a23d406b8ebc80af198c0e886dd0f922d8c1ed806b0eb6287c2c38df680432c6c02a904304ca09bc143827b1526275c0d1802114f21a440458d1d09022bc47ac82af09de00c427f856d20b20d2c0c4863d0b4e26dc30d8f7880ab146c02a85fd00ae2c7c17e824f131e09c44b340578a3609941378287131e259c348808b04523c3c83c84810bca0be202ac51b00aa2c7c17e824f152609c44eb40558a360994137828704f62a4c4eb81a30d22022c2408f0f09de179483c402193ae02e453c401f808a128c00a801f0f0601648218021039619046b1807f0f461e243cd8b1f136e0acc36b8d2906ea09045e8877b21ba032a010c01500b2410c00f8045094605bc01080551eb201e42fe86c10d861b1404989b70dae18f4120898b01ea01fc3c485890cb226ec34688ef12ce141c02b81871b72200442b8ca500c21d1c4ca83a706d63e2207ac63d005a254c32f8f2b1dda06e400282b7054226544f48967131e0d145788507030e07640fd856d1b1a212a049c78306a21e6c3c7811f137226ec578865f0d1a145c8284079805a2c6c45d889900f226dc36b863d048229e4049807f0f122c8c34688ef13ae141c02b818701fa2bc42b690591a99024e31e802d12a6197c7768005155627a41a2811480f300b41a8879b0f1e15bc5908b2301261a342e68af080b3007c02284a3002a146c03c8059039619046b1807f01460acc06ece59026626dc3c280cb964602962fe89ba8147005402286410396358c03f84a3163e08243ce89b680ff2c842fe89b880b3005403c8f59003e0114251816f00b2015203cc045094600840b78073814e056202cc51b049e01642fe86c10d8603744b340598a36093c08c89d680ab3d640168783163e0d2c02a86c70bfa1b0402c90430f5206243d18797136e26e44dd86d70c7a254c32f8eed0d1a09040dc8005132a1ad44c589e907660bb428f8af100fe21b202cc0550d8a1b0c36085fd163e3d6401687830a3601644db86d70c7a15e4120881b131625d40bd83b900e61204578807913721e2c32c858f0e8e26ec4ab80a500ff2e147c5896680f315e436b89530b2a002c2a340738c7a1b5c3c185790e3a206c120851b093639145b78ffb057210ac27184e70b2a17e44dc81b30f160e4c37d89ba80b30d2c3ce8791023e26e44dd807f15e101567ac8b1f069600b402a90430f521e8c4db8b2112a600144f4811480ab2c6c0f08f59163e0d2c01687830a3601544db86d70c7a15e438e824110361b9453c8a1f00b205ec1dc807309022bc482c84770406324c4258cbf183e22347c5843f13ae1d840528b2280e71b5c1208a790af218f440d8efb0e3a146c58f849b1c8a2dbc7fd82b90856138c27386490b2a17e432881b31d320e4c1ac8aaa80ab1e743c88b21164616fc03f812915e215740494021803e011425180151f722bc40108b1f1bfe26dc02a85fd0d821b0c03990430f3615ac4dc807906520d1c0e140798c6e00c409040738a3606bc2cd829113721e144dd40559f722bc46ff89b70c6e00c458d81e100aa410c3cd84ff0ad62c8404985cf06520d1c0dc817680ab146c127805513ad008600a80451f722bc4018801f0f06008436385fd0d8201cc82187a90f461e5c4db89b913761b5c31e85811cae1c744a9865f1dda1bec1208329037226544cb898b076607747a54073819a1e0c02284a3002a146c2bd859b13721e743c589b713761b5c31e81691cae1a342df824107fe1ad42fc8073020d008600f8783008a128c00a802120861ea43d18797136e2c84591863d020a197c3468d1d0d69008645b88d71f722bc401880f70b92166c07a8b2101261e742ba401f808a128c00a801f0396190401085fd0d821b0c3628d631372028c7ac80cb08b2259c01380792086141c0c38589024626dc36b87cf06ea0904393898b0aba044a091c507027615bc19483491f362654164897480f311644b380270566072c3208d631372146c3e982fd118639640998d891e1e263c57889b713761944331867300f2) (ReplayFast.packedGroup 6 0x1ae29b8ae30f4e2cba004c0dd0c9e14dc00a84a100122c4c57c8b3715ce29943d084f500620a2459e86690dba166c3058a050372159c2e740098a6e00542c980e90aca03e433486dd0b36182c88581b90012074483784c909e203f450189dd15ca01ac53140fd8aca14dc3d381b513ea273c52a80270b9d03e629b830f15ca1e7459c40e98a6e0e6c57b40dd8a6e03e408380dd01ea2cc423a85370aca03dc4668a6115c62cbc50089db2216204c31982891f9a03844bd40dd8a6e037457c8a0513be2cdc5738a6501c2159c1a580270c4e07844c140dd81d219443278537188e1bb406e910b01fa1594057870d0d9224fc3058cbf020a06e450189dd14c6009c88c410781f214dc00a85930b363e3c36486e3020e03d459884750a6e159407b8a6115c62cbc5998aaf13b60d343198fcd17423c82083c537002a128407e8b1315f2277c59b8ae714ca2acc014828709ee19dc31381e1067e306a07ec47f0a6e311c37680fd0aca1c1449f88a5015e04144ee8fcd14c50416452847f0a6e19dc7e1862103c2270a057c5650a6e00542508add162227544b280ae81fb1bb429b801509422bdc52b8ad915de27441a68c6e81f314dc00a859300c641bc328866d0c0e3e3c0748b3101d203d407c86370c62260207cc0e901ea159423a853701ee29f44668a6115c62cbc500910b04f6204c01684f501c225ec24740f78a6e00542508b0e81eb14dc57a40e98a6e005425080e916262be45028b3715ce2994317834b005e19dc14484f503c2306a074c47f0a6e311c88586ed01ba1594386893f114a248407480f501c242ec84040f58a6e25ac4fa8b9f140503a63768015094214dc8858c4715ba2c4452d89fb051200b417140dd8dda14dc8858c4713ee2bdc52b8ad9005a225c14482e281b3005425084830a42000c5f440d180f60a1c0c580a0806f0a2c28780370139006e01880d11006028400d8019027903460188b4f16be367a065c3b900a6388a05ac6e5012501663168058815f1e9c23b802b0a1e0a3471f40a586d60292055c329167a299c5148345014a2ad2053ca5f0562297c16e8b28814b074c36c80d080430ab401040a383c20a1c101409b951a30dc55d409787760ecc1dc8afb154a03a450c409582c6026a049c4770c5e0784649408b9f522a32044cbf714d501de015807702ea2da203fc9df0f4a2762039c63508ee40dc70d406b830a009c0f0862d13060a1c5c440599982185460d40578696386a00fc4770c4e0784144834d0279005600a801f134a17f457f405596a2359a023c56b008b398c7ec402183a20f640358f26803f01142518015003e09940108783008e01540b7864108b23d24794807f0cc6015c82187890f3626dc694837517a21dec0f686fb132225a4135898c80af146c06e40558f06099402a904300ae02247ac8073136e1b5c31e8b6f04823cac578807f09fe15b43c480590bfa259c13e898a80b3416402c407381123d6413280552086015c3c187030f361e3c2b7807f1e56188c31f8af109fe01ca044c26500aa410c02b87831f7237fc57889b709fe15ac3cd878f0c6e01fc039c0590bfa259c4dd827104fa1a34333898f13161374270841f07b61dfc7a0826080b300c4132869709962c6c45d89d71646078423b8fd911fe09c43468667113e1a2454984dd1976107c372877e80af1e0c68e86671e1e13b4272869120f203c40d58af11eb215b402b89b70f8201fc3c480ca80af13fc3c780a5012d011e010801f04ca01142518015163e011c821805502de01cc05140478f061ea43d189b700fe18f432f8f288043007c13280450946005401081cb0c82358c03f80470bfa1b0436186c500ae400c22c8f5912ce01648218089136e1b5c69487cf06ea09045e8898b0ef609ac0f6898e8113061c2c4856f20d2239c4728be1194a1c2439f83490ca201e66a4899480b3099417e87d3131e3ca413586631315015e02386c50d8217f400a80450042072c3208d6300fe007c2518b1f00ae3d6402c896704ea0a040c2898f13161a44331842f052e352436b851b132a26dc82183b70ade41a42c48f5e80b3005458f80571eb2011c36286c30d8217f40228021039619046b1807f0946307486b832912ea0ef42c7874312aa2f8402c9043039a26dc2b7870880b300540228021039619046b1807f008e17f486b89750b1e1b043628b1f077a1d0c4aa8be1183a0ca468e80571eb21b0c00f8265094604cc461820913762bc44db85711ee5015e02386c30d8217f400a80450042072c3208d6300fe007c13284a31f72063402180a715e226dc10d815912ce0ca4821818b0ad63a248344047802a011401081cb0c82358c03f801f04ca128c02b900308b23d644eb80f92086011c4db86d71a521f3c1ba824117a229e43bd826b03da2a4a023c1870a0e009c58d81cb0ade41a447488a500b2011c57890331fb1016610d8329214d015e00a8b1b008a00840e586411ac601fc00f84a3163e015c7ac805913ae09d41408027030a2a4c53c86910cc601e421782971a922bc436b84f10a362aac4db9043068615bc83490330c35016600a8021163e015c7ac8b1b008a072c3208d63003e128c60e8089039a435c1949043136e287c2b780b50c82072c132803f042a30748318d1d163e03c477284e509c6108c83c8f0f14f206dc3ec8269060a))) (q (q (ReplayFast.packedGroup 6 0x2c4c33b84f50c4e01ac4ef807b051a00ac07c87a1167a166c5028567030a2d9c84040f989ea1a9c66489250a921362035c015094214dc5988b130396018c85e90d717e202f45138a0501c2159c017817b09aa03ea013c537002a164c01380f5125a03dc03586610a4e341c32090b90cca29f484d8d4913b62ccc1408a23155e03ce03d802b0f3a03761a180ca80d724b403585650a6e005425280f7119a2cbc44d863109ea11a44be88a5169e24fc401891f173219fc5628a9701ba276c03d828d00561cf404e818500a22fc450040dd83960054031803f186e1804837403b8a6e0054250802f005627ec4ea806317e1009e29b81cb002a164c250847f0dda00ec3308d070c8242e46f3860b00a21b2429e802715ba2b6483d89cf0aca01ec27b802b176a03a40b18cc50e09009e0e580150cc2190430586c91a9219942c990b90dda14dc01385650c56017c06e80e90e0a1c2c3ce8343156903a623f893f126e22947ec84cf099a355431040dd8c561594376847f0a6e0044009802b13c227243ce8343012f23f4047c4d31725017e2b28537002a128425287f112ca275444a870b005611a449f88a51a01009e00a86611a0e379c00080510c82352484d86650b2642e429386ed0a6e07d42508aef14e60ea457d8a19154a0a0404b807b0f3a05fc1a1844901962234013801100262e143f089f71b72133c047805f151a07cc12a836107f63df451c405f8c82005468386610a6e0a740f686bf15761eec02f8afc811f190429b81cb042e08541b0829d15760794546403b8dda0054250847f0a6e072c2c98c4700762b745728ad90cee13d42b2808f139e01ec0158fc31a16227c4528b4f0b4e15542d985b51976207c4018fa315d628dc0ea81e915162ae421880dd0f0603e433486dd0b361d6c3aa860b13ea1cc40748349182a2a8a074c0150cd21284015853715ba072c38c8e79017a058c0bc85f7142e13046a3873502860f94106820f0596089c190815504b1037600a84a10a6e2b742b2867709ea023c4e78d0b0b6a28dc2d98aeb08fe3f0c44f802b0aaa3e8c54584310dda32ec0ea8b4f123e229449f85a70396164c664870d0e0a1a7c132828506521b24328821914e23e3c00180012132091c4fa8547099208941a485eb0bda2a8c1f083df0e6604943be825702b9023e2b28015094214dc56e8063217a42845f880bd154627d4070802f0692013626a80fe8077311c29b80af0076013404787a701f227742cd8a03030a03ca047c0c10aca1bb400a847f0a6e164c047848f114a24fc3868705069e1b247c789bd14060a3482440c18a6e13d427b89dc811f005423f8537004a00bc009802b137a2774066859b0cee13d46b289e117ba19544e2404d8aca1bb40e5801500c6428401f8bf120de1664328860101f2013406e870d01820994047821b042a07b41bd40dd8a6e0d3c1a189ee818311fc29b893f126e22944908fd91686133450180e1173501362b286ed08fe14dc01780131406281c4f7867706861b2c7d2403b988e11fc29b81f515ee03a433b80c1075201ec14684fd0d4e00ec492801d0026307c026809d13ee01445f840c18a6e072c00a80632142435c5f8906f0b322a9450c89f70ca219b457d8343076e05ec5a28a72815f00542508c470a6e12945888aef0fe225942b280af112a2b540318469127e2fc445289fb005e3402004c0d9001226dc00a80d90012164c25080dd135225fc4d1899d08e200c431b834d018219842938d072172262c6f3909b12ce09ec028800712ea01ec27b817f019632343ce855d13721b742a340c1802a12844d48b1b0d8a1b0c36086c712fe0d344d18637006211c4252864f136a1e9c27a82890e0e383c49f893917c2194465f88a5178232944458b6b091e122c0dc857108d2182c44e86e30dba20544ca89b9076e0bbc80e8743025e030206ec01501b200242c980dd0cc2341c85c909b020b17f400a84a1094a22ac45d8adf15e229744eb8a1f08fa226482c8031050e01ec27b817f08d22da206ec0d9001217f400a84a1094a22ac56f8b1d15e2297433b87a70c4a13d40f0803105120d3460d4009802a164c29b80090cc2149c68390b91bce426c028810501ba041c07a84750aca00542508b0f14c22b8c4ed8a23006218dc14384f721c5041e29b8015094211fc08385650c56045456e89cf14aa29c403d84f7005636447e641158c561594376847f0a6e033c089807b09ee00ac5da8fd9087a371a089c62b138627140f08031069a09ec09e84cf1925033e29b80150942129452d89d50fe20a1c44a8469019d041e29b80150942295c56c8aef13a228643168a8500520d340bf8bb30145041629b801509422c4c57c8ae714ca277c23d8b31144e0784018862f050e01ec27b817f178e153c64640dd802a00243308d072136164c85c85270a6e037407a801509422c3c5308ae314fa276c5118031050e0d3403d80ca81bb005400486611a0e426c2c990b90a4e14dc23f86ed01ba159431580fd127e1c34382910b0d923e3a07ec62b002a128445280fd15ba273c7e68a5481fb229465f862b01fa041427b802b1fb1041631589c3138a07841a6803104f6080a07ec0150942296c4ea896503c20a1c80640dd8a6e00542508a5715b22bbc53989d114320d34542807b0052032e0bf80ca801314dc06e80091662) (ReplayFast.packedGroup 6 0x28340bd83411b6101e629b80790146386c4ee40bb8dae00543308d072169024e29b801520de1664328866d0cc2024c057c62f0c4e298a049c06b00be14dc049896b149e292c5068a6714c605ec1a083b521d5024e03c808d05120922046c1e108fe14dc101813d1086134427a8fa7140501e629b834b067e27ba035c05f0a6e159c2a68a0313de25ac33b8289067e024a02fc02f006225aa02bc01508fe14dc52b8a1913ee0784070834b005a05ec6d8881f197e1fb402b911c803f14dc00a84a1094a296c56e8aef0fe2287455489fb0062225419f856702f636c4234881f114a21fa004c0150942120c0048069019a35c400f89b700be072c0218bf1217a35940638051098e01ac4d489b3134626744b3898b12ea11c43d4856b09e601ec015818b05022ed40658623068601e2035c015094200240348483019a35c400f89b700be2fc402881cb0086031c6b290bd094a17f457884770c5622ac58c8adf14f2287c4eb856b09e60a040bf898480bf005400484a100d2120c0668d71003e017c4d489b312fe268c4ce84710f5215ac27980310c6e2c6c679899e80bf005400484a100d2120c0668d71003e2c7c00a84a1090603346b88af10c5611dc2fe806b163229743d4856b09e607841a6846f027a275c13d803d035229e200fc0cd002a128429b801f0396010c5f890bd1aca031c02884c700be2be45738b1313be2a045138b29166211dc03d84f700560a040bf85a90abe2ed43068bbc80bf017c07a892d0aca14dc00a84a1161e2c944ed8a7d0f52062c03d802b05022eb202fc537002a128423f805f15ba2b64570907b139e285c2b284f300f600ac0c08bb480bf14dc04685650c56017c05d89d90f5202ba05dc47f0a6e01ec27b802b01b62ed40bf8a20815f14dc4df804913b1017e31586ed039602bc02f86411ea9023629b801509422bbc57989d114e615843d4807b09f6062c1408be31759007e29b80cd002a128400f8af915ce2c4c5948b3114ca157c27980310e5e2d3c5c688031096023406889de811b005429b8b31007a06a48518ef515022acc0dc827b2099007e00f80f5125a159400a84a108ea14dc2528b0f14c22c9446680310c6e0d342d487a909e6236444d848f08d2229463c8db711d2062c0c185d513b6164485186cb155d007e29b80cd002a128423f86ed003e2b7456c8ae120f629542b284f303c200c43978fed01ca227c51b8aeb1976408c33b868501ae03ac5728a8b1572198401389cf011a1e0c3cd8ae90b3a1b743ad87550a8e02ec1a38aa307c60f8450b8a7100a6041a05dc731002a128429b847f15ba00c42b286ed03c23fb451b907b113e32ec33b8ae50d0a2a2c01389cf086219cc5c6884b223210dc4b981b9098229c400683e507c2043408481250596056c3b98324811b0054250853708fe2b7401885650dda07847f68a3720f613cc397889f197619dc57286851516009c4e7902301ae135c5c6884b169e200c450887d01d216a40668e73008a1c1438681630302161c3648329068e285c63f8aa300da05140a1800507c60f7c17a83cf074e046c5748a7105862b3c39d827d128a0e34116809c804f018c01e81950a560a8c05d401f88fe14dc0668027003e03742b2862b011a26bc3d481e1069a276427b82870279023631585650dda005423f8537019e13c40468d65004a03a4247870d114a0d344748a5f219e270a046c62b0aca1bb423f853701190376376853714ae2bcc4e881e10c5a00a41a682870ac23ffa067c5650dda005423f8537019e01b42cf84c90cda023607e811311d224fc867870d069a297a00fc0cd004e14dc00a803d0352428c77a8609003e42e42cf859d011a033c3ce87a91655033e31585650dda02a4018834d01d21c32054c53714be0124506408d8dda14dc52b8af314e62a9450c862d04f60ecc046401f803e0c44054401f819e159462386ed0a6e007c531824903c200c41a68cc0803f033c2b28c470dda11fc29b84f5003e297c5258a4f0b520a0c1a19115003a32da067cc470a6e295c5798af7069a3062013c6ed0a6e00542508b0d14b62bbc4b285610f520784018862d019e330401e81a904f629da004c0d90012009c4db801501b200240138593094204544d489a3133a03744da86610a4e341c32090b90cca262c84d8d4912ce26e4140897501e6265206ec015094226a458d86c1133a03644d187a70c6213d408c8967051a03747ac8eb70ae20614085891681bb03644d18015094200ac4d4807b0396164c0668f8f0086031c6b286e312ea262c06e8994823326743d3801516361b1436081cb00c6435c5f8906f12ea3d6475b817b19a1045606c8009004e2c7c06c8af10c56005423b85fd0b26129403588bb113211a408a8b1d0cc2149c68390b914f2426c4eb8281143e01ec27b802b21cd045600a84a50bfa22ec44c846901b22bc431584770cee1e9c27a811513ae0a340158cca822b005425285fd1176226423480d915e218ac0318bf120de3d643288571005e3122035c0150942261a013c1cb002a164c2508537004e2be45738b13166211dc0358b370cc2149c683864121722a046f3909b0c1635244ef828100a20004513853d156601ec27b802b02fe045406587830d6a17c433985a71779045629b81cb06520d0410b8a0503aa3df41e9406b802a128429b8b3108ee)) (q (ReplayFast.packedGroup 6 0x14dc0058aef0c561bb40078b0d0abe12943f8889508d2127c488847f000e0784018887f113e22945a78b8d197624fc401884b00221c3410187a50f1e2c443448c6b04e22752008c015019a14dc00384a106520d1c55490a305923c2c4ea8a1d14ee14340c080531e89003e00a80cd094214dc0058aef094a1fc444a846908fe001c2c98cb11cf63acc2cd8f8f1622296c5898b150d92189401886ed0aca1e6482387048017005425084a5093e1fe4488847f0a6e120c61c849901b22c4c52d8b0d0dda0784316800913f6104c4ea809f01e22c42004c0150942120c0668d70800f0054250848300121b5c61c800700d203342c080c90976315c2c384c509862fc4005800f135226cc4d1899d12ea26e44bf84f303060ef43d18b1b0d8e1b04362874312ae256449088eb0bb6134c00889b5218a18f412089950c16262c19f827b0159004631a82890d4d003e00a80090942120c61c800700d2002c58f80150942120c0048c39000e01a40058af10bfa033425d84c517e2160462b80c91632287c590810514ba060c3d1803d0352428c0f080310c5e29e4555827b191d002e00a80cd097613145f885870b02315c06484a50a6e002c07a892d08ea03dc5928a23119a2ccc53085a90abe13cc0c1889b0f4600c42ec84691205002e29b8015019a12ec2628bf1098612f42c3858118ae032436b800b001e2b645708a5515d216a42af84f300d60784018862f008a2e343c1879f10962b9431e86bf0c16099465e400f802a0324066858118ae12ec2c384bd098613145f8800b0dae003c008801f218a18f4120860b03720014013803100921e0c72b86b50d7e1c74194867304ca02d2024c537009a015c13d8a7b0092283a02bc62f0062078429b81ff109632fc5c6888d00d6015c510406b806213cc3bc405783c211fc29b8aad067e323c765816313b2044405980d700ea1fba026c5371656012451440278a6e297c53387a30151007e29b8a63164e2ce4018862f0b52157c27987a30089004629b867709ea189c0088031051201e477b86a70f422caa008c53714be1eac054400f802a0324066858118ae12ec2c384bd098613145f8800b0a6e1b5c52b8af314322bec0f085a903061e8c1de801f15ee431431e824107d22a943058a73067e06e413d8d23111a223c4458889110e32fc42d87e1106220dc4358873194a2d6482681fd001e0044014860f0c1a27440268057004e046c0958233043a01ac16182d5070a1d0c5688729074501ae00a8537218a2a9415282ed15761ce41b287692199009e29b8015026e05341178a3904a6009c5464057877a14dc3a48b7f05aa04ac152814d157628e40778fbe809b005429b90c5154a0cfc691888716b22224652888b10d6223c418888d0fc2216c13d863d077a04e409a82f305d6013439c822f0ed2094c57e8fb715190136161811b0a6e1d1411a8729070e0874035401f8cee13e421282890c523fca005c015094211fc29b84a514b62b7457787f1143a2c3458a81e1006218bc44a81830abe1e8c234887f114a2e3447489930bb2142c2a985ab162223c458b863d0ce61ed435a4007802a1284241800918721b5c2c98579214a3e3c7ba83ff017a001c05d800b003e26a44d1899d12ea26d44b78995033213d4017817b06822c6c36386c10d8a0bbc4368b850e7a259c837859919a21e844dc401f802a002425084831872002c05d86d7214a000c2c98f8f094a17f45788477003e191476f85450cd222ac7ac88bb15be2c7453c8b21005e226433b84f50c4e0a0c3d084691995007e00a84a10906002461c800b15e217f405d86d70b263e3c252805f11563d6445d8adf163a29741a5889909ea11a4039400b8176005436b90a5000602f42bc83ff0b263dd47c78537001603d4496801f0c8a3b7c2a2866914022abc5118b2f14fa2ccc2b3802f02f60d04141901d16f239e200fc4750a6e017c07b8a0114462cbc53080e10ace41dc27a86351b85002e29b80bb002a1b5c8528003000e02f42bc83ff0b263dd47c7801f0c8a3b7c2a286510cd212fc1f4804d00162b644fa8ae501c2159c017867709ea189c03c84d50e560ca407f400b802a000c322854508fe14dc05e800b00ae022c5588a0301c2159c1a080ff1032135426684d1173618747d3408b8a6e19dc27a862700f21a7c35187a105062a0a03cc62709ea19dc23f892512362e346a9854d0a9232ec00c84d880af11fc29b802f001e004c50189eb140e19dc27a862705061e843538c9b124a154c26c400b802a000c322854503ea14dc00380bd143227dc5528af70ede317c5398afb01c205ec1a083b50cee0a0c3d0901d111a223c4458889110e216c3f0892119d220c441b886b10e632945ac8e371b6213342688b6d00ae002c096814d1472067464f82ff01162bf2005c3b50a6e02f409a874519a6046c394800b046a0bac10e8078801714dc0058003045a0b4c12982a50135015e29b8139047204c411b811b043a015c3a082ef0e5201e61c482c300d70e8c56840578e760b4c3b482a5108d013629b801509422b74577803b143a2aa44fd8b1114ee2c54070856702f60d0414180ff16f2407200fc537003e015c56c8a5513ea2a8c572805f01c2159c1a284f50099015e00f8537002a164c02b809300d60304057805f0a6e3f644528b8d103e212c03c896b149e) (ReplayFast.packedGroup 6 0x279c04dc299082e0d6c3df819f08c5025e003800f0c4e002c33b86ed002a11fc2b284f5011e123c44f8cbb003a2e6c2da80930b66169c00c8b4f100601e42c984850a6e25ac5348a2d1386013c3df819f17aa17dc29f853d097e359452581b521923e0c3cc8a0d0b46299a049c537002a14a4616821f19fa28b2047c537002a00bc015805f185a26f2042c62709ea19dc00a847f0a6e0784018807300f2007c02486510cda1a8c13f8a8080ff003c31380150b26002c29b80071cf6166c7c786c90c0e012403989c314ca299c01586ed0aca1e64074870480e7189c27a867708fe14dc0f08031003e277c029c07b0132153c2aa8d0a80930054031906e803f1bb42b288f1171a34e2007c00b0a6e001c00a84a10906003c24c801f15f21b5c72c84031dbe2bcc4e886510cd219b433085a900f613ec57d8a7315ee11e43cf82850cee246c352401f802a1284241800f0932072c005847f0a6e1bb400f8af30b52158402489f701c23dbc4608941004a2bdc33086410cca182c6a48afb0d922a943cd83490e11009633b862509f200943104049802a1284241800f093214dc00f8af30ac2002c2d486ed039611fc00380cd0086400c85e8d65018e2bdc62389d114e6286433b84f9002201ec142818100262ef200fc0150942120c00784990396002c29b80070b2639ec6168de513ee27445b68af7188e038403d84fd0cee02640ea81e703d22a3400f8aba801f002c29b8007002a1284241800f0dae30e452b804913ee0384016805315e6158c0398af71d4e431412089d1154a2a1403d83451c0101ce0f085370cee18a427c801101321bcc37a807b0102020c57e8abb13a228e454680578f720d7c20d819b18a9014e00a85370942120c0078c3914ae01244fb802d01c207840058007176e02ec4e88af700f613f433b86290131012600a85370942120c0078c3914ae1b5c005847f000e03346ff90950192429457b89d114322bcc33b807b09f600a414581810b522ef2007c00b08fe14dc0078a6514ae1bb406c800900d2297c887896b14c616a427c80e10cee189400888c1004b006445a400f80160054250847f0a6e001c24181e1001e012403980d900d2015c0128b2714062cdc2d4805301c21bb43168fe709ae022a02bc01503c214dc33b8629010a0384016808b165213e404c807b0102020c02b807e81171bb48878064810b14dc50287a513fd01ce0f0847f0a6e2be44fb86ed0c5a038444b802d00ca134c26b8fe680cb11fc3108e751fdd0126007800b0a6e001c02480d900ca01a45018b3701c20d4431686ed08fe01342d48053172501a600a84a10906148a012c537002a00940168bd31405013623f853713fe2ca402680e10ad21bb41a8808e80cb00540f085370cee18a402684f900a600443768559140a00b404c807b0102020c4ef8057948a2a6c2928cfc80a714dc2b1910f140901360f0847f0a6e27fc59485690dda0d4447e404983c211fc29b8af913ee1bb4316835101c2225c04b400f8a6e001c00a800915f201245798cb10b36003c57b879915f5012631686ed0012005406681e1001611fc29b80070b5215840088af70cc231ac4e8807b09f600a47f380e51fda035c0758afd14722aec3de819708420d740878463022e00ee00280010a7614f426486b30c1500462d4847f0cee13e431080c2801f18b43768009002a0784005847f0a6e001c2c98cb11f1e2bdc36486e30cee2a94310834721f1002e29b8007002a128425287f1112a11a40058aef001e27ec2b3802f00221b5c01d8a5b1cb2100c76f8b0d13aa1944334866d0cc2143458a8a77162224543cf828510dd00ee00a80110dae128429b800b15de003c4fd802f0ace038425287f1112a11a423f800703c218bc43f889f00922c348028b170f7200ec588850b009a1e7c58a86d30b3a19a43ad8a7707ae09fc5548345027900ee00a84a103c211fc29b8ea7218a00ea026c015094214dc0248b0d00162bbc00789fb005e159c25287f1112a11a443f8b8d10962294474881f03c2227c7d3862f0022127c3fc847f000e142c0268a1d014a2aa41a2886700c9013629b8007002a12840be8e7913260ca41a2858d155206fc58a4049802a128429b800b15de003c4fd802f0ace12943f8889508d221fc31781e1002211fc0038593176e3dd401dc9d51552009e1a2886680230054250853700162bbc00789fb005e159c25287f1112a11a424f891108fe001c58986ed0c56340444f88a5171a23a449f884b0022296c0138b0d0b0a1194194834915521b8c06a90a1037e151c4ea8b150b0e14340c38ea2804f00542508537094a127c488800f13f6002c5778567005e18ac3f8889508d2340444f88a5127e2e34425801114b6072c23f86ed01c22e6c46d80070b92164c6168de513aa2c440a380e303aa079c55f8a91003f0d6c14c8c35082e084c00180010c02180c6f385470bda17ac231401188fe1bb40708b9b03c20d4465d8fa70e1a080c3af824d0d3a1a22007c015094214dc0058aef000e03340078b0d0abe00445898dff212a160406484bb1622275462b8a1d0b0e189c285802b010a060458a88a50f3e3e32008c015094214dc0058aef001e2c342af80cd08fe001c315801114b6072c0218bf1217a00ec8018d65018e01444ea8b1114ee28742868181050a3232008c0150942)))) (q (q (ReplayFast.packedGroup 6 0x3e9c4f689bd14120a843de8f0f1a8a13043028603001a19bc06a89e513de06041a38e7312e61e6c4f58e81140d00ee2b2853713fe27641a888671f99009600a866100620784315847f21720adc01285a909e601cc339801e804b005433081e10a6e27fc02680e10f06022c3398fb2803b00c431586ed08fe14dc5938a0300d60d44232400180260194007800b002a11fc29b800700022cdc594900318d616a42af84f314ca277c0f080310c5e01ac03d8d0b113e16bc342861520462cfc54d8fed01d61ef4150841f148a2b240cb8fc4800303340098065001e002c23f8537000e1bb42b2862b00020074012807b09ee00ac247889f0076400c52f85a90b5e408c6858a6901d6039c34287bd14a228b4526841706ba065c879403b88fe003c315800700260004066801d004a00ac2b2800b09ee123c5a78803113e01ec37680650a6e2c9c531902300862fc41b980d700a2025463f40258a6e277480189c2803b14dc00a8c6b217a298a000c00f0c5615943768015019a004c032800b08fe14dc00381e100623fb400e802509ee3f3400f80e5113e134c3428b9b01ae03ac0008661007e01fc0428a3115122a7c0cb84190f7a045c63f803b08c5021603f80150cc2002c23f800f0062078431584f7003e134c339856501ca1bb47f680cd0a6e001c1508073010a3c3c35b84c10c0a180c006854702120292042c07f001e159423f86ed001600c40f0862b09ee007c2698fcd113e2e6c06b80e501d214dc00387830f7a39cc386816303020d1c63f8a2b1f322ada03fc015001e159423f86ed001600c40f0862b09ee007c2698fcd113e2e6c0758b8d109603a429b800706520d74818870d12e61b243c1879b14de3a0456540738c5600542c384bd213e011a01fc537147e2cb454a8ac3032e1ef421082a11f8900060078565002a11fc376800b00620784315800700ca004c066801d004a13dc00f84d31f9a227c5cd80d7171a212c42080e91fda121429b8b27148614cc17b8197022e31fc29d8001099219b48778a7f0f3625cc739834703022ac41648a24804b11fc2b286ed006207847f6862b0a6e27744ec89c109e601ac0cb801f01ca227c34289e32046271c3de842101d60a84231835d1395007600a80310a6e31ac01e90a3164e3bd4558806b03720d1c5c6884b2231004e032800f001614dc003867709ea189c0398025039601fc0098b29140a16a42af80e1005e4204685889f13be408c7d1803f0dea2a6c61a8ac8802701fc005800f00ca01cc01281cb0c4e13d433b8697090a005423f8537000e1bb42b280131aa6227c5a78cbb1006075400e81e703d200648118a95158627fc14c835b186a41d41098003000214cc4ec86010e2213241a4859f04422d2451040138aca1bb43138537005e004c00889fe80ff002c007806500e6009431386770a6e001c00a80cd00860dcc85e807f1652277c2d4855f1a1501fe31384f50cee11fc29b86ed0aca01fc6a9889f1976075400e81e70432408c14c8a9480ff159437686270a6e004c015801113b10096313847f0a6e299452f86ed0aca16a40088025003a2302039c00f0c4e002c27a86770d2e01942428015094211fc29b800703ea078401880730c9e007c19180631652227c45285a90abe23a423c80750102020c5228a9b03360a7c67e80b1135612fc0028003007a182c50286dd167a1e7c0258d11150220845134065801e002c29b8007002a164c03f8085011e01940448093012e29946f28b36812f13dc00a807b01c211fc29b86ed0aca18ac01a889f1f462e6c81485b30b6a025c6f28a4316762a6404d8ac6812f14dc5318a4d14d2341c3478fca812714dc00a8093185a37944ee40938a6e0054531908b1385022629b8015140637944b54065800e003c042808f00fe00542c9800b08fe14dc3178065140a2cdc2b386611a0e42e46f3909b13be0144513807b09ee05e45da40658c5e0784047847f0a6e1594032807b09ee3f3400f889f0ce61a147d389ed20a6280a032c5650dda18bc00a81e1011e14dc04484cf00ca0384501908b1379022623f856503c2023c3768fed0c5e14dc00f8d3909ae1a1444f8fa713da280c4f389bd1a0e33f2042c07f002a164c007800b0a6e001c73d8cb11f1e298c59b86c90dc600c431786ed0aca2ac407483470e1501fe007800b0a6e001c00a867709ea189c03f8085011e02245328a05185a03842b3908113be227c03d8d0b1f4640a42d985b515362b2459f809b14890226005800f000e023c03c862709ea19dc23f85370dda1594074848f113e2d3c65d8803003a079c0f480191736169c2d985b50126025c04f80a301521e0c3cc80ad01121b2437186dd0e160d2455a40ad8a6e005432886690cda1a8c1428a828113072c00a85930a6e001c250860b015a099414280af033e35ec2fb853f0982351c044820f19c102be29b8007002a291c7408a2e815b072c00a85930a6e001c250809d014201440b181791bce35ec29f8d47041a083c23180ad083a106454440ad8a6e049c50540a98396002c0078565002a11fc376862709ea123c44f8677197600745cd85b50b6600640f381d501d201e42c98537000e03e4382869f0e1a099414286c90ca20ca410c80030002151c6f380890bd617b4052c2e108c5028e29b89cb138e278c04d89c0813f14dc4f689f11412) (q (ReplayFast.packedGroup 6 0x164c00789db0906126407a86310aca1294466889b08d22c3c27a847b090e229449f816302f2288c03680d31bc230cc5578b3300230d24790400f8002005425084830a6e0034530849901ea18c42b284a5119a226c2348b0f09ea11ec24388a511d2072c0038063185a435c5f88b25144628042d4817d1cdd003634b8015094a14dc00088cd113611a42508b0f08f618cc00689db00f600a427e828b001e03d42b2898916d222945a78b8d103e23a4401891f109600dc7de8051166a004c5008011164a14cc62c40138052204c3fa80e106a205e407f8b6b062a0172008c0150b26058c0008537000e03342bd8bd51482049c0b38a22801f0054250853700022c3c03d80d900122c9450083511c0100363198015094a14dc00088cd113611a440988d909422c3c00580f509ea15940188989114a2d3c5c6881f11d224fc48f884b001a2c942d487a51cde17540078a0101c20d440be80ff0a6a164436580c4801f18cc00a80cd007a428c05c8ef5155e29f40dc83471de1003600a80630c661284587859900922ccc328866d0f322d0c13f8a7c8017005425084830a4a010467d89470c0a14fc77a40018a6e0054005800f00021b5c00e800d003e00440098017004616a4279802501c2009c7d8807b138600644ee402780021b5c00e800d00260094070800f0016005c01184f30b5200fc008801f08fe14dc003848f113e408c37286151a16270c69489dc804b14dc00a8a03003225aa011c537002a297c59380198cc23b7a00bc013001a000429b80071cb202ec53140138022003c00e800d003e000436b800b08fe14dc00381e10c5e004c01f801700d6227c5c6884b003203847d3902300f61b9437a89dd19aa0d7c4e540198a6e005450189bd218a09044f789eb0376251200bc03f0a6e27fc4ec80e100f632647e640138c5e00540f0801f08fe14dc2c980bb1eea280c06089dd1562159c0138d3880230054007801d001a007c000800b08fe14dc0038bb71d4e100c01f8a03164e298c070806b03c218bc44f87e5004600947d1900501021bd454c8b3b14862b1c14f80570f72004a006c01d00021b5c007800b08fe14dc003867709ea189c01d803f001a01140238079091e227c02585a91a1611e44e18019002e191400890050dca278c3dc8e52809714dc00a8a5f13b23b7c328866d0d460a1453d40478a6e00bc01589bc808b00fc27a870308fe14dc20180a700be25ac2d48daf01c2227c8118fa3200a11e437a8a4d14d20204528829f00ae1ee4516801386be011a006c00f003a00ec01f8627001613d433b8697002a000436b848508fe14dc00381f503c200c4009848f113e32ec37286f30dea003402789bd13b2278c4e587b906be390c38f853b0a7e18046b281b5138a0234025834513c22fe44e4400d8016003c27a80310c4e19dc0f0847f003a00ec01f848f113e32ec2ac809901023e8c37a86f3114a207c0008537000e0134029800d017a034c06a80fb01fe05f41a28a12801b01140038001003a003c313800b0cee00540f0847f09ea00c401d803f091e227c65d86f30dea15647d180990102014c026806300ea1b9436b85370a8e01545188a9f1512066c3dc842106be019438f86050c024364006405589ea00c4313867703c211fc247889f1976156404c808100ea1bcc452881f00f214dc14f805500ae01940b1819b1ce604043cf8329068a291c22e83d71465019600a8063016e30fc23184bf000a1c6c30540578a6e0b8202ac62709ea19dc00a87830e2a39cc34f81630ca230fc002860a808b001c000801d001e189c0058677002a078423f84f5006200ec01f848f113e32ec37986f50ab23e8c04c808100a601342a988a511d207d438185370b0e12f42ce85d7008a058c0be879f01560592029c537141227c44f6805713cd013629b8b2d15862a5402b8a3e808f066c231403f8a6e159c2af89fe8077002c00784f5003a005400086d70a6e001c2c98bb71cb215e485283ff011e3dd405e803b12d6270c50680e10ace13540bc80fa807713d429b8013137a2724070856709aa0d1407f401d802a000436b800f001614dc00380cd1bfe42542c080c90976315c85280c10b0e13145f8801d164e27745128a630b52157c035818100a9007629b86270076297c4e18a670b52157c015801c8077189c29b8031002627644f085a90abe00763cf8044802700c40f086270cee014a000c00f0016005423f8537000e01940098001003e007459b8b29140a19842d4855f09e6038401d8a650396190430585412172277c03d849d1f62230430a8d0a8077005423f853703c201ac44f88f51f4601ec0408a9b13be29142958cfc803b005400780130002007c032800b08fe14dc00386ed0aca18ac00e8025007616a4279848f113e408c00b80e1115a16bc4b586731d2a282201dc0150016003c03280130002007c00e847f0dda159431580250076198429b800713fe297c4ec86410cca13dc01a8d4916562294556834906cd00ee00a86610c5614dc85c85870a86167485e8a6714be1e6c2d484f3008d009629b8b27140616a427980e11151007e29b8015005e00ac02f8a03137a072c320866121721504305401d801e18ac2b2800100260194242800b002a11fc29b800703ea0784018801d004a013c01d84f300d6007c072889f171a19cc26b86851096) (ReplayFast.packedGroup 6 0x189c6654011802a128425280011156120c0028c3915e2003c4eb802b00f6003458c84f30dae22ec44c8469163611f4003862f09162e344258011163a43141208dff155629e47ac834516990046279862f0916227c33b828b115a332c2e98b68801f005425084a5000222ac241800518722bc40068b1909e61b5c38188bb113211a458d847d117a24d429c87f7000e02447538403212a2c7452e8f5900be19dc31a81e10ada4204450889f171a2d6c65d884b001e0994139827f152629e402d86d30cda426481a8b21074e0f645558a1f017e05f40a7400f8c6a332c0ef87930df1003600a84a1094a00044558483000a30e457886d7117622642348b1b08fa001c2c98bb71cb215e405d8f8f13ae29741ff8b1d1eb2017c03d84f70c5e287c145817916d1001600a84a50002128445d889908d222ac58d847d000e120c4db800514ba072c24c8af10c5600344eb802b09ee122c452893f001e15ac0088b1d0cc2400c32086651eb2182c6a48b210d922aac3cd83491f5d004600a84a1094a00044558483000a297424c8af1136e003c2b58b1b08fa18ac45d889908d200344eb802b09ee122c5a7891f114a24fc47d80070cee1e948648c49050a194432e8a7900de37ec5f88aab00223d62007c0150942129400088ab163611f4241800514ba126457889b70c5622ec44c8469001a275c01584f709162d3c48f8803114a24fc0e588b911ba001c58c8e7b1bca3d6458e85710cee342c0078265050a29e4037866d169637ec59080111555003e49e8fbd0b71003600a84a1094a00044558b1b136e120c0028a5d09322bc431581cb11762264234847d000e018c61690bd2142435c5f88b19017a2aac50f8f5909e615ac1a4817d005e33d42454005802a128400084a5115626dc45d889908d22c6c23e8539102e0784316800516320034578803109e62e0c44f8b4f171a200c425800f13ae01ec47a801300660062009c0150942129400088ab163611f40028b19001a2bc40188017163a22ec44c84690c5a2e0c45288e90ad6001c132827d14f201bc0e880711696287c59081810b1a004a00cc03100ee37b407640178ad613cc31686770f4a41c2007c015094a000425088bb113211a445589b7001a2bc4018800516322c6c3168b83114a23a42b58007001e2c743308c6b0a5642e47ac80670b0e167450f8b2102fa004e3cd8b70801f00542528001094222ec44c8469115626dc0068af10062001458c8b1b0c5a2e0c5a7891f114a24fc2b584f303ea11f434b86770f4a193c7058cc90ca209fc53c81d10172182c7ac86c906a23eba006c001000a2c6458d81e1001201a40058f59163a275c016856f06a21e94288828b00b1001600a84a1094a00044558b1b0c5a078445d889908d211f445c88dd000e172406c8af1006200144eb807b09ee122c44f8b8d11ea212c0068b1d1962149c7ac8a7906a225ca006c62d09ee122c5a7891f0cee0a2c7de88b316d205242dc4005802a12842528001115603645788031163618b445d889908d211f403180490b3219b43308b2114f22c743cc827f0cee432a000c0010a6e001c00a84a1161e00145978661001a2cc436b8ea7218a090405d8dff1dbe276c5578a7d164a2804530807b068a09f4700400d800200542508537000a2cbc03480f50cc21294466889b08d22c3c23d80070aca003453081cb1bca400c3208d49164a280400f860b155e13cc2a08349091242e445289db103e40aa006c001002a128429b8005165e01a407a8565094a233444d8469118e244c587847b006218dc24688a5169e23a4401800d164a16a4279800f13b601ec685801301423de4138878f0d0d004e00a84a10a6e00040028b2f00d203d42b284a5119a226c2348b0f08f600c431b848d114a23a45a78803001a2c9400789db171a212c00381630302288c036859f0042378453e814b155d003e0008015094214dc0028b2f00d203d458784f30b5219840038c6b217228042c3859f0bae05f4511400d802a12840188661161e01242938d0713b629f46f3807b09ee09f4028809c800b14dc00a84a100022c3c0038483001a2cc436b8c3901ea00145308e5908063b7c59289db0cd219b4263855f00f600ac5998a7d17e21e7c1428a01030e2eb2002c537002a12840008b0f090600345988c3901ea13d425288cd113611a431a8031131222945a7881f1006003c592800513b601ec14580a10066060450080c91445001600080150942120c29b800d166230e407a8635094a233444d8469161e13d40188989114a207c0078b250abe16a444f86d7118a24c423d800700c6425450080e12046004c03a80810106290454b819b053e107467e80b1000726ac25f80050006182c2a3871500c9004e45688f50cf6077437b400f800200542508483187203d436b8537000e164c5db85791f1e3dd44ed83ff14022abc51180e10ace0d147c0400d802a129429b8001119a226c23484a1161e11ec241800d14c2072c24c80f509ea15943188487114a23a400789db00262c942d487a51cde3dfc0c08a011446010c06340138002005425084830a6e0034530849901ea003c4ed802b161e01ec3188565094a233444d846909ea11ec2438b4f1006229440f889f0bfe1f740038e7b1402038447a8013020201f40f14013802a128429b8001001a29840038e7b1402))) (q (q (ReplayFast.packedGroup 5 0x142fe800b136613cc23886350006259c03d828b001a3d642b6803316ca3f32006c0150942129400088ab00f6120c00489b718722bc400285fd001626cc27980cd0b02032425d8c5712ea161c4dc81810f3e02845b98ed48007005425084a5000222ac2418009136e30e45788635000a17f400589b308e21b0400390951eb215b401c88a1194a000c1948345132a03541648f0b037e3e244ba898b13720e9c32a879f0b1a1d22001c0150942129400088ab090600244db8c3915e218d400285fd001626cc00390951eb211c42b68039171a212c452881f00621b5c0308fd712ee263c0cd841d010e0a7c67e8003187d002e00a84a1094a00044558483001226dc61c8af10dae001436085fd0d8e001c2c98bb71cb215e485280bb1f1e3dd44b3897f07fe02f44da8f5900be265403d84f7051625d431a834502f20724050898b10021b4c5e083c31371002600286c30d8217f400a84a1094a0004455800700122bc4238800b136613cc2b5800d12fe072c00789b50cc2400c32082b30cca3d646a4860b137200bc4ca85410f360d2485c870912ce25040c38ce911d604040818e6700c2037c05f89bb12ee265c4ba87bd08420d6c0c88462801f000400285fd002a128425288ab00122bc4238800b136613cc006897f0ad618c43d2899f127e22947e1848f12ce00bc0318bf11eb100362b586c30d8217f400080070c6e00c424788a5127e1c2c4cf8329068e1e6c006400b802a128425280011156002457880050bfa003c4bf800b09ea13dc4da89670cc20122007c0150942129400088ab00122bc423880050d861b042fe80071cf630b46f28f5912ce26d42b886311f86229449f870b133e0ca41a48799001b26540df89b880170054000800915e200142fe80070c6e002c4da86611962149c68380491eb2262c84d89670ae20d4413e897502f2006a005c0150942129400088ab00122bc431b8471000a1b0c36085fd0016259c0068f590ae20d442a88034801b00142fe80010016259c145801509421294455800915e200c431b85930d861b0400381af1f1e166c37189b9132a1e641a387071c1e24fc32a8cbf1242262c7eb8ded1f7a263c4cb89bb0526107c1ae8f2480170054000800915e218dc2c980050d861b042fe806300921664328866d0c0e26e44c58f8f0f3209fc7ac83511c1d002600286c30d8217f400a84a10002120c24c80d9001201a4005897f13663d644da89670ade0d440c387a50a220a2c08e4005802a128425280011156120c45d8b1b113211f423480050dae30e4578800d163213cc00789d70056004452e8edf0cd219b43308b2114f22c743cf82850cee) (ReplayFast.packedGroup 2 0x61c0508809124e2e2c87a86a48007005425084a5000222ac2418009136e30e457880050bfa002c4d984f30dae001c0188003136a198475390c50c7a09046ff8967132a182c4c58f5900f60d140dc827d0ada061c0198d8d1006212c6318d8f03f5000e00a84a1094a00044558483001226dc61c8af10062)) (q (ReplayFast.packedGroup 1 0x129445580050bfa00244db86d718722bc400589b309e6000c4bf84031dbe259c32886690cda1984263807b005626e44c589b517e21e7c1428f590ada) (ReplayFast.packedGroup 0 0x2001c00a84a10906)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok52276 : (runProg 6 (evenMask 217) (s52276,get4 s52276 0) p52276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1794 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1803 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1834 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2092 := (m.upC 40 0 [42, 56] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z4671 := (m.outerC [7, 38, 42] (by decide))
  have Z4689 := (m.outerC [7, 42, 50] (by decide))
  have Z4693 := (m.outerC [7, 42, 62] (by decide))
  have Z4767 := (m.outerC [11, 19, 50] (by decide))
  have Z4884 := (m.outerC [11, 38, 50] (by decide))
  have Z4899 := (m.outerC [11, 42, 50] (by decide))
  have Z5065 := (m.outerC [13, 37, 50] (by decide))
  have Z5071 := (m.outerC [13, 38, 42] (by decide))
  have Z5089 := (m.outerC [13, 42, 50] (by decide))
  have Z5260 := (m.outerC [14, 42, 50] (by decide))
  have Z5324 := (m.outerC [19, 25, 38] (by decide))
  have Z5363 := (m.outerC [19, 31, 38] (by decide))
  have Z5395 := (m.outerC [19, 38, 42] (by decide))
  have Z5413 := (m.outerC [19, 42, 50] (by decide))
  have Z5429 := (m.outerC [19, 50, 55] (by decide))
  have Z5525 := (m.outerC [21, 37, 50] (by decide))
  have Z5531 := (m.outerC [21, 38, 42] (by decide))
  have Z5534 := (m.outerC [21, 38, 50] (by decide))
  have Z5535 := (m.outerC [21, 38, 55] (by decide))
  have Z5549 := (m.outerC [21, 42, 50] (by decide))
  have Z5553 := (m.outerC [21, 42, 62] (by decide))
  have Z5669 := (m.outerC [22, 42, 50] (by decide))
  have Z5673 := (m.outerC [22, 42, 62] (by decide))
  have Z5756 := (m.outerC [25, 38, 42] (by decide))
  have Z5774 := (m.outerC [25, 42, 50] (by decide))
  have Z5865 := (m.outerC [26, 42, 50] (by decide))
  have Z5943 := (m.outerC [28, 42, 50] (by decide))
  have Z5992 := (m.outerC [31, 38, 47] (by decide))
  have Z6009 := (m.outerC [31, 42, 50] (by decide))
  have Z6046 := (m.outerC [35, 38, 42] (by decide))
  have Z6049 := (m.outerC [35, 38, 50] (by decide))
  have Z6064 := (m.outerC [35, 42, 50] (by decide))
  have Z6109 := (m.outerC [37, 42, 50] (by decide))
  have Z6125 := (m.outerC [37, 50, 55] (by decide))
  have Z6145 := (m.outerC [38, 42, 50] (by decide))
  have Z6146 := (m.outerC [38, 42, 55] (by decide))
  have Z6147 := (m.outerC [38, 42, 59] (by decide))
  have Z6151 := (m.outerC [38, 47, 50] (by decide))
  have Z6163 := (m.outerC [38, 50, 61] (by decide))
  have Z6200 := (m.outerC [42, 47, 50] (by decide))
  have Z6210 := (m.outerC [42, 50, 55] (by decide))
  have Z6211 := (m.outerC [42, 50, 59] (by decide))
  have Z6212 := (m.outerC [42, 50, 61] (by decide))
  have Z6213 := (m.outerC [42, 50, 62] (by decide))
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
  have Z6316 := (m.outerC [7, 42] (by decide))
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
  have Z6337 := (m.outerC [11, 42] (by decide))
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
  have Z6350 := (m.outerC [13, 26] (by decide))
  have Z6352 := (m.outerC [13, 31] (by decide))
  have Z6353 := (m.outerC [13, 35] (by decide))
  have Z6354 := (m.outerC [13, 37] (by decide))
  have Z6355 := (m.outerC [13, 38] (by decide))
  have Z6357 := (m.outerC [13, 42] (by decide))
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
  have Z6371 := (m.outerC [14, 31] (by decide))
  have Z6372 := (m.outerC [14, 35] (by decide))
  have Z6373 := (m.outerC [14, 37] (by decide))
  have Z6376 := (m.outerC [14, 42] (by decide))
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
  have Z6394 := (m.outerC [19, 42] (by decide))
  have Z6395 := (m.outerC [19, 47] (by decide))
  have Z6397 := (m.outerC [19, 50] (by decide))
  have Z6398 := (m.outerC [19, 55] (by decide))
  have Z6399 := (m.outerC [19, 59] (by decide))
  have Z6400 := (m.outerC [19, 61] (by decide))
  have Z6401 := (m.outerC [19, 62] (by decide))
  have Z6402 := (m.outerC [21, 22] (by decide))
  have Z6403 := (m.outerC [21, 25] (by decide))
  have Z6404 := (m.outerC [21, 26] (by decide))
  have Z6406 := (m.outerC [21, 31] (by decide))
  have Z6407 := (m.outerC [21, 35] (by decide))
  have Z6408 := (m.outerC [21, 37] (by decide))
  have Z6409 := (m.outerC [21, 38] (by decide))
  have Z6411 := (m.outerC [21, 42] (by decide))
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
  have Z6427 := (m.outerC [22, 42] (by decide))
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
  have Z6442 := (m.outerC [25, 42] (by decide))
  have Z6443 := (m.outerC [25, 47] (by decide))
  have Z6445 := (m.outerC [25, 50] (by decide))
  have Z6446 := (m.outerC [25, 55] (by decide))
  have Z6447 := (m.outerC [25, 59] (by decide))
  have Z6448 := (m.outerC [25, 61] (by decide))
  have Z6449 := (m.outerC [25, 62] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6453 := (m.outerC [26, 37] (by decide))
  have Z6454 := (m.outerC [26, 38] (by decide))
  have Z6456 := (m.outerC [26, 42] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6459 := (m.outerC [26, 50] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6462 := (m.outerC [26, 61] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6464 := (m.outerC [28, 31] (by decide))
  have Z6465 := (m.outerC [28, 35] (by decide))
  have Z6469 := (m.outerC [28, 42] (by decide))
  have Z6470 := (m.outerC [28, 47] (by decide))
  have Z6473 := (m.outerC [28, 55] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6478 := (m.outerC [31, 37] (by decide))
  have Z6479 := (m.outerC [31, 38] (by decide))
  have Z6481 := (m.outerC [31, 42] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6484 := (m.outerC [31, 50] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6489 := (m.outerC [35, 37] (by decide))
  have Z6490 := (m.outerC [35, 38] (by decide))
  have Z6492 := (m.outerC [35, 42] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6495 := (m.outerC [35, 50] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6498 := (m.outerC [35, 61] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
  have Z6502 := (m.outerC [37, 42] (by decide))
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
  have Z6527 := (m.outerC [42, 47] (by decide))
  have Z6529 := (m.outerC [42, 50] (by decide))
  have Z6530 := (m.outerC [42, 55] (by decide))
  have Z6531 := (m.outerC [42, 59] (by decide))
  have Z6532 := (m.outerC [42, 61] (by decide))
  have Z6533 := (m.outerC [42, 62] (by decide))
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
  intro h3 h5 h9 h45 h53 h69 h73 h81 h107 h109 h115 h117 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u106 := (R (R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u107 107) u109 109) u121 121)
  have u42 := (R u106 Z2117 106)
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u50 := (R u114 Z2522 114)
  have u98 := (R u114 (R u106 (R u66 Z1777 66) 106) 114)
  have good : Claims4 f s52276 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3393,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1013,(R (R (R (R (R (R (R (R (R (R (R (R Z6340 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1013,Z1013⟩,Z1584,(R u114 (R u113 Z2549 113) 114)⟩,⟨⟨(R u3 Z318 3),Z3611,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1215,(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1215,Z1215⟩,(R (R (R (R Z1834 u67 67) u97 97) u107 107) u115 115),Z2804⟩,⟨⟨Z590,Z3789,Z590,Z590⟩,⟨Z1384,(R (R (R (R (R (R (R (R (R (R (R Z6503 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1384,Z1384⟩,Z2042,(R (R (R Z3051 u107 107) u115 115) u121 121)⟩,⟨⟨Z792,(R Z5429 u115 115),Z792,Z792⟩,Z1466,(R u106 Z2265 106),Z3263⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3437,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z1608,Z2600⟩,⟨⟨Z378,Z3653,Z378,Z378⟩,⟨Z1236,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1236,Z1236⟩,(R u101 Z1908 101),Z2862⟩,⟨⟨Z647,Z3829,Z647,Z647⟩,⟨Z1407,(R (R (R (R (R (R (R (R (R (R (R (R Z6532 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1407,Z1407⟩,Z2067,Z3101⟩,⟨⟨Z814,(R Z6049 u115 115),Z814,Z814⟩,Z1512,(R u106 Z2374 106),Z3279⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3506,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1141,(R (R (R (R (R (R (R (R (R (R (R (R Z6379 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1141,Z1141⟩,Z1647,(R u114 Z2667 114)⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u42 42),Z3697,(R (R (R Z481 u2 2) u9 9) u42 42),(R (R (R Z481 u2 2) u9 9) u42 42)⟩,⟨Z1253,(R (R (R (R (R (R (R (R (R (R (R (R Z6456 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1253,Z1253⟩,(R u101 Z1954 101),(R u49 (R u41 Z2901 41) 49)⟩,⟨⟨Z718,Z3863,Z718,Z718⟩,⟨Z1425,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1425,Z1425⟩,(R u106 (R u105 Z2149 105) 106),Z3180⟩,⟨⟨Z920,(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z920,Z920⟩,Z1537,Z2417,Z3301⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3540,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1199,(R (R (R (R (R (R (R (R (R (R (R (R Z6397 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1199,Z1199⟩,Z1675,(R u114 Z2772 114)⟩,⟨⟨(R u3 Z521 3),Z3756,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨Z1323,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1323,Z1323⟩,(R u101 Z2007 101),(R u106 Z2991 106)⟩,⟨⟨Z776,Z3883,Z776,Z776⟩,Z1447,Z2229,Z3220⟩,⟨⟨(R u3 Z946 3),(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z946 3),(R u3 Z946 3)⟩,Z1563,Z2464,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3399,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1032,(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1032,Z1032⟩,Z1592,(R u114 (R u113 Z2555 113) 114)⟩,⟨⟨Z335,Z3615,Z335,Z335⟩,⟨Z1219,(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1219,Z1219⟩,Z1859,(R Z2811 u53 53)⟩,⟨⟨Z609,Z3799,Z609,Z609⟩,⟨Z1393,(R (R (R (R (R (R (R (R (R (R (R Z6508 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1393,Z1393⟩,Z2046,Z3075⟩,⟨⟨Z796,Z5535,Z796,Z796⟩,Z1486,Z2343,Z3267⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3451,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1614,Z2635⟩,⟨⟨Z394,Z3660,Z394,Z394⟩,⟨Z1240,(R (R (R (R (R (R (R (R (R (R (R Z6440 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1240,Z1240⟩,(R u37 Z1926 37),Z2866⟩,⟨⟨Z671,Z3842,Z671,Z671⟩,⟨Z1413,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1413,Z1413⟩,Z2071,Z3105⟩,⟨⟨Z819,(R (R Z6145 u107 107) u115 115),Z819,Z819⟩,Z1520,Z2387,Z3283⟩⟩,⟨⟨⟨Z184,Z3512,Z184,Z184⟩,⟨Z1147,(R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1147,Z1147⟩,Z1651,Z2671⟩,⟨⟨(R u106 Z498 106),Z3706,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,(R Z1976 u98 98),Z2946⟩,⟨⟨Z731,Z3868,Z731,Z731⟩,Z1429,(R u41 Z2171 41),Z3184⟩,⟨⟨(R u114 Z924 114),(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z924 114),(R u114 Z924 114)⟩,Z1547,Z2435,Z3305⟩⟩,⟨⟨⟨Z289,Z3564,Z289,Z289⟩,⟨Z1203,(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1203,Z1203⟩,(R (R (R (R Z1756 u2 2) u33 33) u42 42) u50 50),(R u114 Z2777 114)⟩,⟨⟨Z531,Z3761,Z531,Z531⟩,⟨Z1327,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1327,Z1327⟩,(R u101 Z2017 101),Z3005⟩,⟨⟨Z780,(R Z4693 u107 107),Z780,Z780⟩,Z1451,Z2233,Z3232⟩,⟨⟨(R u3 Z956 3),(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z956 3),(R u3 Z956 3)⟩,Z1571,Z2477,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3417,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1036,(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1036,Z1036⟩,Z1600,(R u49 Z2578 49)⟩,⟨⟨Z353,Z3619,Z353,Z353⟩,⟨Z1228,(R (R (R (R (R (R (R (R (R (R (R Z6425 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1228,Z1228⟩,Z1863,Z2823⟩,⟨⟨Z613,Z3820,Z613,Z613⟩,⟨Z1397,(R (R (R (R (R (R (R (R (R (R (R Z6515 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1397,Z1397⟩,Z2050,Z3086⟩,⟨⟨Z806,(R Z5673 u107 107),Z806,Z806⟩,Z1493,(R (R Z2354 u42 42) u45 45),Z3271⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3456,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1113,(R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1113,Z1113⟩,Z1618,Z2645⟩,⟨⟨Z400,Z3672,Z400,Z400⟩,⟨Z1244,(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1244,Z1244⟩,(R u37 Z1930 37),Z2881⟩,⟨⟨Z692,Z3852,Z692,Z692⟩,⟨Z1417,(R (R (R (R (R (R (R (R (R (R (R (R Z6546 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1417,Z1417⟩,Z2075,Z3135⟩,⟨⟨Z823,(R Z6163 u115 115),Z823,Z823⟩,Z1527,Z2392,Z3293⟩⟩,⟨⟨⟨Z247,Z3519,Z247,Z247⟩,⟨Z1169,(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1169,Z1169⟩,Z1664,Z2734⟩,⟨⟨(R u66 Z502 66),Z3721,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1315,(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1315,Z1315⟩,(R u37 Z1981 37),(R u114 Z2983 114)⟩,⟨⟨Z749,Z3874,Z749,Z749⟩,Z1433,(R u41 Z2181 41),Z3199⟩,⟨⟨(R u114 (R u66 Z928 66) 114),(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 (R u66 Z928 66) 114),(R u114 (R u66 Z928 66) 114)⟩,Z1552,Z2443,Z3309⟩⟩,⟨⟨⟨Z293,Z3572,Z293,Z293⟩,⟨Z1207,(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1207,Z1207⟩,(R u3 Z1791 3),(R Z2784 u117 117)⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u107 107),Z3765,(R (R (R Z560 u67 67) u73 73) u107 107),(R (R (R Z560 u67 67) u73 73) u107 107)⟩,⟨Z1331,(R (R (R (R (R (R (R (R (R (R (R (R Z6492 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1331,Z1331⟩,Z2030,Z3009⟩,⟨⟨Z784,(R Z5065 u115 115),Z784,Z784⟩,Z1455,Z2243,Z3247⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z1575,Z2482,Z3349⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3432,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1040,(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1040,Z1040⟩,Z1604,(R u49 Z2588 49)⟩,⟨⟨Z374,Z3637,Z374,Z374⟩,⟨Z1232,(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1232,Z1232⟩,(R Z1887 u98 98),Z2845⟩,⟨⟨Z617,Z3825,Z617,Z617⟩,⟨Z1403,(R (R (R (R (R (R (R (R (R (R (R (R Z6527 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1403,Z1403⟩,Z2063,Z3097⟩,⟨⟨Z810,(R (R Z5943 u107 107) u115 115),Z810,Z810⟩,Z1500,Z2369,Z3275⟩⟩,⟨⟨⟨Z161,Z3488,Z161,Z161⟩,⟨Z1121,(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1121,Z1121⟩,Z1635,(R Z2649 u50 50)⟩,⟨⟨Z404,Z3684,Z404,Z404⟩,⟨Z1248,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1248,Z1248⟩,(R u37 Z1934 37),Z2889⟩,⟨⟨Z697,Z3859,Z697,Z697⟩,⟨Z1421,(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1421,Z1421⟩,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u42 42) u45 45),Z3163⟩,⟨⟨Z883,(R (R Z6212 u107 107) u115 115),Z883,Z883⟩,Z1533,(R Z2405 u45 45),Z3297⟩⟩,⟨⟨⟨Z267,Z3530,Z267,Z267⟩,⟨Z1195,(R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1195,Z1195⟩,Z1670,Z2754⟩,⟨⟨(R u3 Z517 3),Z3747,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1319,(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1319,Z1319⟩,Z2002,(R u114 Z2987 114)⟩,⟨⟨Z772,Z3878,Z772,Z772⟩,Z1443,(R u41 Z2186 41),Z3208⟩,⟨⟨(R u3 Z942 3),(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z942 3),(R u3 Z942 3)⟩,Z1559,Z2458,Z3313⟩⟩,⟨⟨⟨(R u3 Z306 3),Z3579,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1211,(R (R (R (R (R (R (R (R (R (R (R (R Z6411 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1211,Z1211⟩,Z1801,Z2794⟩,⟨⟨Z586,Z3773,Z586,Z586⟩,⟨Z1359,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1359,Z1359⟩,Z2038,Z3022⟩,⟨⟨Z788,Z5324,Z788,Z788⟩,Z1459,(R u106 Z2261 106),Z3259⟩,⟨⟨Z1007,(R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1007,Z1007⟩,Z1579,Z2486,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3394,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1014,(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1014,Z1014⟩,Z1585,(R u114 (R u113 Z2550 113) 114)⟩,⟨⟨(R u3 Z319 3),Z3612,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1216,(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1216,Z1216⟩,(R (R (R (R Z1836 u67 67) u97 97) u107 107) u115 115),Z2805⟩,⟨⟨Z591,Z3791,Z591,Z591⟩,⟨Z1385,(R (R (R (R (R (R (R (R (R (R (R (R Z6505 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1385,Z1385⟩,Z2043,Z3052⟩,⟨⟨Z793,(R Z5525 u115 115),Z793,Z793⟩,Z1480,Z2268,Z3264⟩⟩,⟨⟨⟨(R u3 Z113 3),Z3439,(R u3 Z113 3),(R u3 Z113 3)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R (R (R (R (R (R (R (R (R (R Z6360 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z1609,Z2628⟩,⟨⟨Z379,Z3654,Z379,Z379⟩,⟨Z1237,(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1237,Z1237⟩,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2863⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z3830,(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,⟨Z1408,(R (R (R (R (R (R (R (R (R (R (R (R Z6533 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1408,Z1408⟩,Z2068,Z3102⟩,⟨⟨Z815,(R (R Z6064 u107 107) u115 115),Z815,Z815⟩,Z1517,Z2375,Z3280⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3508,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1142,(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1142,Z1142⟩,Z1648,(R u114 Z2668 114)⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u42 42),Z3701,(R (R (R Z483 u2 2) u9 9) u42 42),(R (R (R Z483 u2 2) u9 9) u42 42)⟩,⟨Z1254,(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1254,Z1254⟩,(R u101 Z1958 101),(R u49 (R u41 Z2907 41) 49)⟩,⟨⟨Z719,Z3864,Z719,Z719⟩,Z1426,(R u106 (R u105 Z2150 105) 106),Z3181⟩,⟨⟨(R u66 Z921 66),(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z921 66),(R u66 Z921 66)⟩,Z1538,Z2418,Z3302⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3542,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1200,(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1200,Z1200⟩,Z1676,(R u114 Z2773 114)⟩,⟨⟨Z522,Z3758,Z522,Z522⟩,⟨Z1324,(R (R (R (R (R (R (R (R (R (R (R (R Z6484 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1324,Z1324⟩,(R u101 Z2014 101),(R u114 (R u106 Z2992 106) 114)⟩,⟨⟨Z777,Z3886,Z777,Z777⟩,Z1448,Z2230,Z3221⟩,⟨⟨(R u3 Z953 3),(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z953 3),(R u3 Z953 3)⟩,Z1564,Z2467,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3412,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1033,(R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1033,Z1033⟩,Z1597,(R u114 (R Z2574 u98 98) 114)⟩,⟨⟨Z336,Z3616,Z336,Z336⟩,⟨Z1220,(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1220,Z1220⟩,Z1860,(R Z2813 u53 53)⟩,⟨⟨Z610,Z3811,Z610,Z610⟩,⟨Z1394,(R (R (R (R (R (R (R (R (R (R (R Z6509 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1394,Z1394⟩,Z2047,Z3076⟩,⟨⟨Z797,(R (R Z5549 u107 107) u115 115),Z797,Z797⟩,Z1488,Z2344,Z3268⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3452,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1095,(R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1095,Z1095⟩,Z1615,Z2636⟩,⟨⟨Z395,Z3661,Z395,Z395⟩,⟨Z1241,(R (R (R (R (R (R (R (R (R (R (R (R Z6442 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1241,Z1241⟩,(R u37 Z1927 37),Z2868⟩,⟨⟨Z676,Z3845,Z676,Z676⟩,⟨Z1414,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1414,Z1414⟩,Z2072,Z3109⟩,⟨⟨Z820,(R Z6146 u107 107),Z820,Z820⟩,Z1522,Z2388,Z3284⟩⟩,⟨⟨⟨Z186,Z3514,Z186,Z186⟩,⟨Z1148,(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1148,Z1148⟩,Z1656,Z2672⟩,⟨⟨(R u66 Z499 66),Z3716,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,Z1977,Z2959⟩,⟨⟨Z740,Z3870,Z740,Z740⟩,Z1430,(R u41 Z2172 41),Z3193⟩,⟨⟨(R u114 (R u66 Z925 66) 114),(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 (R u66 Z925 66) 114),(R u114 (R u66 Z925 66) 114)⟩,Z1548,Z2437,Z3306⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3566,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1204,(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1204,Z1204⟩,Z1784,(R u114 Z2778 114)⟩,⟨⟨(R u3 Z532 3),Z3762,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨Z1328,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1328,Z1328⟩,(R u101 Z2018 101),Z3006⟩,⟨⟨Z781,(R Z4767 u115 115),Z781,Z781⟩,Z1452,Z2240,Z3233⟩,⟨⟨(R Z958 u17 17),(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z958 u17 17),(R Z958 u17 17)⟩,Z1572,Z2478,Z3343⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3418,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1037,(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1037,Z1037⟩,Z1601,(R u49 Z2579 49)⟩,⟨⟨Z356,Z3620,Z356,Z356⟩,⟨Z1229,(R (R (R (R (R (R (R (R (R (R (R (R Z6427 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1229,Z1229⟩,(R Z1884 u98 98),Z2833⟩,⟨⟨Z614,Z3821,Z614,Z614⟩,⟨Z1400,(R (R (R (R (R (R (R (R (R (R (R Z6516 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1400,Z1400⟩,Z2053,Z3087⟩,⟨⟨Z807,(R Z5756 u107 107),Z807,Z807⟩,Z1497,(R u106 Z2366 106),Z3272⟩⟩,⟨⟨⟨Z158,Z3458,Z158,Z158⟩,⟨Z1116,(R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1116,Z1116⟩,Z1625,Z2646⟩,⟨⟨Z401,Z3674,Z401,Z401⟩,⟨Z1245,(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1245,Z1245⟩,(R u37 Z1931 37),Z2885⟩,⟨⟨Z693,Z3854,Z693,Z693⟩,⟨Z1418,(R (R (R (R (R (R (R (R (R (R (R (R Z6547 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1418,Z1418⟩,Z2081,(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨⟨Z824,(R (R Z6200 u107 107) u115 115),Z824,Z824⟩,Z1530,Z2399,Z3294⟩⟩,⟨⟨⟨Z261,Z3524,Z261,Z261⟩,⟨Z1171,(R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1171,Z1171⟩,Z1666,Z2748⟩,⟨⟨(R u106 (R u66 Z503 66) 106),Z3722,(R u106 (R u66 Z503 66) 106),(R u106 (R u66 Z503 66) 106)⟩,⟨Z1316,(R (R (R (R (R (R (R (R (R (R (R (R Z6469 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1316,Z1316⟩,(R u37 Z1991 37),(R u106 Z2984 106)⟩,⟨⟨Z760,Z3875,Z760,Z760⟩,Z1440,(R u41 Z2182 41),Z3200⟩,⟨⟨(R u114 (R u66 Z929 66) 114),(R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 (R u66 Z929 66) 114),(R u114 (R u66 Z929 66) 114)⟩,Z1556,Z2445,Z3310⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3575,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1208,(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1208,Z1208⟩,Z1792,Z2787⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u107 107),Z3767,(R (R (R Z562 u67 67) u73 73) u107 107),(R (R (R Z562 u67 67) u73 73) u107 107)⟩,⟨Z1333,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1333,Z1333⟩,Z2035,Z3016⟩,⟨⟨Z785,(R Z5071 u107 107),Z785,Z785⟩,Z1456,(R Z2244 u42 42),Z3249⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z1576,Z2483,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3433,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1041,(R (R (R (R (R (R (R (R (R (R (R Z6354 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1041,Z1041⟩,Z1605,(R u49 Z2589 49)⟩,⟨⟨Z375,Z3639,Z375,Z375⟩,⟨Z1233,(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1233,Z1233⟩,(R Z1889 u98 98),Z2847⟩,⟨⟨Z618,Z3826,Z618,Z618⟩,⟨Z1404,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6529 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u115 115) u117 117) u121 121),Z1404,Z1404⟩,Z2064,Z3098⟩,⟨⟨Z811,Z5992,Z811,Z811⟩,Z1501,Z2371,Z3276⟩⟩,⟨⟨⟨(R Z167 u2 2),Z3491,(R Z167 u2 2),(R Z167 u2 2)⟩,⟨Z1123,(R (R (R (R (R (R (R (R (R (R (R Z6373 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1123,Z1123⟩,Z1642,(R Z2650 u50 50)⟩,⟨⟨Z405,Z3686,Z405,Z405⟩,⟨Z1249,(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1249,Z1249⟩,Z1950,Z2890⟩,⟨⟨Z699,Z3860,Z699,Z699⟩,⟨Z1422,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1422,Z1422⟩,(R u106 (R u105 Z2144 105) 106),Z3164⟩,⟨⟨Z894,(R (R Z6213 u107 107) u115 115),Z894,Z894⟩,Z1534,(R Z2406 u45 45),Z3298⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3531,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1196,(R (R (R (R (R (R (R (R (R (R (R Z6392 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1196,Z1196⟩,Z1672,(R (R Z2756 u50 50) u53 53)⟩,⟨⟨Z518,Z3752,Z518,Z518⟩,⟨Z1320,(R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1320,Z1320⟩,(R u101 Z2004 101),(R u106 Z2988 106)⟩,⟨⟨Z773,Z3879,Z773,Z773⟩,Z1444,Z2195,Z3210⟩,⟨⟨Z943,(R (R (R (R (R (R (R (R (R (R (R (R Z6319 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z943,Z943⟩,Z1560,Z2459,Z3316⟩⟩,⟨⟨⟨(R u3 Z307 3),Z3589,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨Z1212,(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1212,Z1212⟩,(R u3 Z1802 3),Z2795⟩,⟨⟨Z587,Z3774,Z587,Z587⟩,⟨Z1360,(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1360,Z1360⟩,Z2039,Z3032⟩,⟨⟨Z789,Z5363,Z789,Z789⟩,Z1462,(R u106 Z2262 106),Z3260⟩,⟨⟨Z1010,(R (R (R (R (R (R (R (R (R (R (R Z6335 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1010,Z1010⟩,Z1580,Z2487,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3395,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1015,(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1015,Z1015⟩,Z1589,(R u114 (R u113 Z2552 113) 114)⟩,⟨⟨(R Z324 u5 5),Z3613,(R Z324 u5 5),(R Z324 u5 5)⟩,⟨Z1217,(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1217,Z1217⟩,Z1837,Z2806⟩,⟨⟨Z600,Z3792,Z600,Z600⟩,⟨Z1391,(R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1391,Z1391⟩,Z2044,Z3073⟩,⟨⟨Z794,(R Z5531 u107 107),Z794,Z794⟩,Z1483,(R Z2274 u107 107),Z3265⟩⟩,⟨⟨⟨Z141,Z3443,Z141,Z141⟩,⟨Z1070,(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1070,Z1070⟩,Z1612,Z2633⟩,⟨⟨Z387,Z3656,Z387,Z387⟩,⟨Z1238,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1238,Z1238⟩,Z1924,Z2864⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z3831,(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,⟨Z1409,(R (R (R (R (R (R (R (R (R (R (R (R Z6535 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1409,Z1409⟩,Z2069,Z3103⟩,⟨⟨Z816,(R (R Z6109 u107 107) u115 115),Z816,Z816⟩,Z1518,(R Z2379 u109 109),Z3281⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3509,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1143,(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1143,Z1143⟩,Z1649,(R u114 Z2669 114)⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u42 42),Z3703,(R (R (R Z484 u2 2) u9 9) u42 42),(R (R (R Z484 u2 2) u9 9) u42 42)⟩,⟨Z1255,(R (R (R (R (R (R (R (R (R (R (R (R Z6459 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1255,Z1255⟩,(R u101 Z1959 101),(R u49 (R u41 Z2910 41) 49)⟩,⟨⟨Z723,Z3866,Z723,Z723⟩,Z1427,(R u106 (R u105 Z2153 105) 106),Z3182⟩,⟨⟨(R u114 Z922 114),(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z922 114),(R u114 Z922 114)⟩,Z1539,Z2428,Z3303⟩⟩,⟨⟨⟨Z287,Z3543,Z287,Z287⟩,⟨Z1201,(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1201,Z1201⟩,Z1677,Z2774⟩,⟨⟨(R u3 Z529 3),Z3759,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1325,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1325,Z1325⟩,(R u101 Z2015 101),Z2999⟩,⟨⟨Z778,(R Z4671 u107 107),Z778,Z778⟩,Z1449,Z2231,Z3227⟩,⟨⟨Z954,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z954,Z954⟩,Z1565,Z2471,Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z3413,(R (R u66 Z87 66) u98 98),(R (R u66 Z87 66) u98 98)⟩,⟨Z1034,(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1034,Z1034⟩,Z1598,(R u49 Z2576 49)⟩,⟨⟨Z346,Z3617,Z346,Z346⟩,⟨Z1221,(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1221,Z1221⟩,Z1861,Z2821⟩,⟨⟨Z611,Z3814,Z611,Z611⟩,⟨Z1395,(R (R (R (R (R (R (R (R (R (R (R Z6512 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1395,Z1395⟩,Z2048,Z3077⟩,⟨⟨Z804,(R Z5553 u107 107),Z804,Z804⟩,Z1491,Z2345,Z3269⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3454,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨Z1101,(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1101,Z1101⟩,Z1616,Z2637⟩,⟨⟨Z397,Z3663,Z397,Z397⟩,⟨Z1242,(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1242,Z1242⟩,(R u37 Z1928 37),Z2875⟩,⟨⟨Z680,Z3848,Z680,Z680⟩,⟨Z1415,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1415,Z1415⟩,Z2073,(R (R Z3126 u45 45) u53 53)⟩,⟨⟨Z821,(R Z6147 u107 107),Z821,Z821⟩,Z1525,Z2389,Z3291⟩⟩,⟨⟨⟨Z187,Z3515,Z187,Z187⟩,⟨Z1158,(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1158,Z1158⟩,Z1657,Z2673⟩,⟨⟨(R u106 (R u66 Z500 66) 106),Z3718,(R u106 (R u66 Z500 66) 106),(R u106 (R u66 Z500 66) 106)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,(R u37 Z1979 37),(R (R Z2970 u42 42) u50 50)⟩,⟨⟨Z746,Z3871,Z746,Z746⟩,Z1431,(R u41 Z2173 41),Z3194⟩,⟨⟨(R u66 Z926 66),(R (R (R (R (R (R (R (R (R (R (R Z6310 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z926 66),(R u66 Z926 66)⟩,Z1550,Z2438,Z3307⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3568,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1205,(R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1205,Z1205⟩,Z1789,(R u114 Z2779 114)⟩,⟨⟨(R Z535 u9 9),Z3763,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1329,(R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1329,Z1329⟩,(R u101 Z2019 101),Z3007⟩,⟨⟨Z782,(R Z4884 u115 115),Z782,Z782⟩,Z1453,Z2241,Z3234⟩,⟨⟨Z967,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z967,Z967⟩,Z1573,Z2479,Z3345⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3420,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1038,(R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1038,Z1038⟩,Z1602,(R u49 Z2586 49)⟩,⟨⟨Z361,Z3632,Z361,Z361⟩,⟨Z1230,(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1230,Z1230⟩,(R Z1885 u98 98),(R (R Z2835 u115 115) u117 117)⟩,⟨⟨Z615,Z3822,Z615,Z615⟩,⟨Z1401,(R (R (R (R (R (R (R (R (R (R (R Z6517 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1401,Z1401⟩,Z2061,Z3095⟩,⟨⟨Z808,(R (R Z5774 u107 107) u115 115),Z808,Z808⟩,Z1498,(R u106 Z2367 106),Z3273⟩⟩,⟨⟨⟨Z159,Z3460,Z159,Z159⟩,⟨Z1117,(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1117,Z1117⟩,Z1633,Z2647⟩,⟨⟨Z402,Z3680,Z402,Z402⟩,⟨Z1246,(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1246,Z1246⟩,(R u37 Z1932 37),Z2887⟩,⟨⟨Z694,Z3856,Z694,Z694⟩,⟨Z1419,(R (R (R (R (R (R (R (R (R (R (R (R Z6548 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1419,Z1419⟩,Z2082,(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨⟨Z825,(R (R Z6210 u107 107) u115 115),Z825,Z825⟩,Z1531,Z2400,Z3295⟩⟩,⟨⟨⟨Z262,Z3527,Z262,Z262⟩,⟨Z1173,(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1173,Z1173⟩,Z1668,Z2749⟩,⟨⟨(R u106 (R u66 Z505 66) 106),Z3724,(R u106 (R u66 Z505 66) 106),(R u106 (R u66 Z505 66) 106)⟩,⟨Z1317,(R (R (R (R (R (R (R (R (R (R (R Z6470 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1317,Z1317⟩,(R u37 Z1992 37),Z2985⟩,⟨⟨Z761,Z3876,Z761,Z761⟩,Z1441,(R u41 Z2183 41),Z3205⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R Z6314 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,Z1557,Z2456,Z3311⟩⟩,⟨⟨⟨Z300,Z3577,Z300,Z300⟩,⟨Z1209,(R (R (R (R (R (R (R (R (R (R (R Z6408 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1209,Z1209⟩,(R u3 Z1793 3),Z2792⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u107 107),Z3769,(R (R (R Z564 u67 67) u73 73) u107 107),(R (R (R Z564 u67 67) u73 73) u107 107)⟩,⟨Z1357,(R (R (R (R (R (R (R (R (R (R (R (R Z6495 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1357,Z1357⟩,Z2036,Z3019⟩,⟨⟨Z786,(R (R Z5089 u107 107) u115 115),Z786,Z786⟩,Z1457,(R Z2246 u42 42),Z3251⟩,⟨⟨Z989,(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z989,Z989⟩,Z1577,Z2484,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3434,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1042,(R (R (R (R (R (R (R (R (R (R (R Z6355 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1042,Z1042⟩,Z1606,(R u49 Z2590 49)⟩,⟨⟨Z376,Z3641,Z376,Z376⟩,⟨Z1234,(R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1234,Z1234⟩,(R u37 Z1892 37),Z2849⟩,⟨⟨Z621,Z3827,Z621,Z621⟩,⟨Z1405,(R (R (R (R (R (R (R (R (R (R (R (R Z6530 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1405,Z1405⟩,Z2065,Z3099⟩,⟨⟨Z812,(R (R Z6009 u107 107) u115 115),Z812,Z812⟩,Z1502,(R u106 Z2372 106),Z3277⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3493,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨Z1136,(R (R (R (R (R (R (R (R (R (R (R (R Z6376 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1136,Z1136⟩,Z1645,(R u114 Z2665 114)⟩,⟨⟨Z459,Z3688,Z459,Z459⟩,⟨Z1250,(R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1250,Z1250⟩,(R u101 Z1952 101),Z2891⟩,⟨⟨Z706,Z3861,Z706,Z706⟩,⟨Z1423,(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1423,Z1423⟩,(R u106 (R u105 Z2146 105) 106),Z3166⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1535,(R Z2408 u45 45),Z3299⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3533,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1197,(R (R (R (R (R (R (R (R (R (R (R (R Z6394 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1197,Z1197⟩,Z1673,(R (R Z2759 u50 50) u53 53)⟩,⟨⟨Z519,Z3753,Z519,Z519⟩,⟨Z1321,(R (R (R (R (R (R (R (R (R (R (R Z6479 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1321,Z1321⟩,(R u101 Z2005 101),(R u114 (R u106 Z2989 106) 114)⟩,⟨⟨Z774,Z3880,Z774,Z774⟩,Z1445,Z2223,Z3211⟩,⟨⟨(R u3 Z944 3),(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z944 3),(R u3 Z944 3)⟩,Z1561,Z2460,Z3328⟩⟩,⟨⟨⟨Z310,Z3591,Z310,Z310⟩,⟨Z1213,(R (R (R (R (R (R (R (R (R (R (R (R Z6414 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1213,Z1213⟩,(R u3 Z1803 3),Z2796⟩,⟨⟨Z588,Z3784,Z588,Z588⟩,⟨Z1381,(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1381,Z1381⟩,Z2040,(R (R (R Z3046 u107 107) u115 115) u121 121)⟩,⟨⟨Z790,(R Z5395 u107 107),Z790,Z790⟩,Z1463,(R u106 Z2263 106),Z3261⟩,⟨⟨Z1011,(R (R (R (R (R (R (R (R (R (R (R (R Z6337 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1011,Z1011⟩,Z1581,(R u49 Z2496 49),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3397,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1020,(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1020,Z1020⟩,Z1591,(R u114 (R u113 Z2553 113) 114)⟩,⟨⟨Z334,Z3614,Z334,Z334⟩,⟨Z1218,(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1218,Z1218⟩,Z1858,(R Z2809 u53 53)⟩,⟨⟨Z608,Z3793,Z608,Z608⟩,⟨Z1392,(R (R (R (R (R (R (R (R (R (R (R Z6507 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1392,Z1392⟩,Z2045,Z3074⟩,⟨⟨Z795,(R Z5534 u115 115),Z795,Z795⟩,Z1485,Z2329,Z3266⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3447,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1613,Z2634⟩,⟨⟨Z393,Z3658,Z393,Z393⟩,⟨Z1239,(R (R (R (R (R (R (R (R (R (R (R Z6439 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1239,Z1239⟩,(R u37 Z1925 37),Z2865⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z3832,(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,⟨Z1411,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1411,Z1411⟩,Z2070,Z3104⟩,⟨⟨Z817,(R Z6125 u115 115),Z817,Z817⟩,Z1519,Z2382,Z3282⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3510,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨Z1144,(R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1144,Z1144⟩,Z1650,(R u114 Z2670 114)⟩,⟨⟨(R u66 Z496 66),Z3704,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1281,(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1281,Z1281⟩,(R u101 Z1960 101),(R u49 (R u41 Z2913 41) 49)⟩,⟨⟨Z724,Z3867,Z724,Z724⟩,Z1428,(R u106 (R Z2169 u98 98) 106),Z3183⟩,⟨⟨(R u66 Z923 66),(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z923 66),(R u66 Z923 66)⟩,Z1546,(R (R Z2431 u107 107) u109 109),Z3304⟩⟩,⟨⟨⟨Z288,Z3550,Z288,Z288⟩,⟨Z1202,(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1202,Z1202⟩,(R (R (R (R Z1755 u2 2) u33 33) u42 42) u50 50),Z2776⟩,⟨⟨(R u3 Z530 3),Z3760,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨Z1326,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1326,Z1326⟩,(R u101 Z2016 101),Z3004⟩,⟨⟨Z779,(R (R Z4689 u107 107) u115 115),Z779,Z779⟩,Z1450,Z2232,Z3231⟩,⟨⟨(R u3 Z955 3),(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z955 3),(R u3 Z955 3)⟩,Z1569,Z2476,Z3340⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3415,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1035,(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1035,Z1035⟩,Z1599,(R u49 Z2577 49)⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3618,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1222,(R (R (R (R (R (R (R (R (R (R (R Z6424 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1222,Z1222⟩,Z1862,Z2822⟩,⟨⟨Z612,Z3818,Z612,Z612⟩,⟨Z1396,(R (R (R (R (R (R (R (R (R (R (R (R Z6514 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1396,Z1396⟩,Z2049,Z3078⟩,⟨⟨Z805,(R (R Z5669 u107 107) u115 115),Z805,Z805⟩,Z1492,Z2349,Z3270⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3455,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1105,(R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1105,Z1105⟩,Z1617,Z2638⟩,⟨⟨Z398,Z3665,Z398,Z398⟩,⟨Z1243,(R (R (R (R (R (R (R (R (R (R (R (R Z6445 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1243,Z1243⟩,(R u37 Z1929 37),Z2880⟩,⟨⟨Z684,Z3849,Z684,Z684⟩,⟨Z1416,(R (R (R (R (R (R (R (R (R (R (R (R Z6545 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1416,Z1416⟩,Z2074,(R (R Z3131 u45 45) u53 53)⟩,⟨⟨Z822,(R Z6151 u115 115),Z822,Z822⟩,Z1526,Z2390,Z3292⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3517,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1164,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1164,Z1164⟩,Z1658,(R Z2679 u115 115)⟩,⟨⟨(R u106 Z501 106),Z3719,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1307,(R (R (R (R (R (R (R (R (R (R (R Z6464 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1307,Z1307⟩,(R u37 Z1980 37),(R (R Z2971 u42 42) u50 50)⟩,⟨⟨Z747,Z3873,Z747,Z747⟩,Z1432,(R u41 Z2174 41),Z3198⟩,⟨⟨(R u114 Z927 114),(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z927 114),(R u114 Z927 114)⟩,Z1551,Z2439,Z3308⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3569,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1206,(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1206,Z1206⟩,Z1790,Z2780⟩,⟨⟨Z544,Z3764,Z544,Z544⟩,⟨Z1330,(R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1330,Z1330⟩,Z2028,Z3008⟩,⟨⟨Z783,(R (R Z4899 u107 107) u115 115),Z783,Z783⟩,Z1454,Z2242,Z3236⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z1574,Z2480,Z3347⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3430,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1039,(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1039,Z1039⟩,Z1603,(R u49 Z2587 49)⟩,⟨⟨Z363,Z3635,Z363,Z363⟩,⟨Z1231,(R (R (R (R (R (R (R (R (R (R (R (R Z6430 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1231,Z1231⟩,(R Z1886 u98 98),Z2840⟩,⟨⟨Z616,Z3823,Z616,Z616⟩,⟨Z1402,(R (R (R (R (R (R (R (R (R (R (R Z6518 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1402,Z1402⟩,Z2062,Z3096⟩,⟨⟨Z809,(R (R Z5865 u107 107) u115 115),Z809,Z809⟩,Z1499,(R u106 Z2368 106),Z3274⟩⟩,⟨⟨⟨Z160,Z3465,Z160,Z160⟩,⟨Z1119,(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1119,Z1119⟩,Z1634,Z2648⟩,⟨⟨Z403,Z3683,Z403,Z403⟩,⟨Z1247,(R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1247,Z1247⟩,(R u37 Z1933 37),Z2888⟩,⟨⟨Z695,Z3858,Z695,Z695⟩,⟨Z1420,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1420,Z1420⟩,(R u41 Z2092 41),Z3158⟩,⟨⟨Z826,(R (R Z6211 u107 107) u115 115),Z826,Z826⟩,Z1532,Z2401,Z3296⟩⟩,⟨⟨⟨Z263,Z3528,Z263,Z263⟩,⟨Z1190,(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1190,Z1190⟩,Z1669,Z2750⟩,⟨⟨Z512,Z3725,Z512,Z512⟩,⟨Z1318,(R (R (R (R (R (R (R (R (R (R (R Z6473 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1318,Z1318⟩,(R u37 Z1993 37),(R u114 (R u106 Z2986 106) 114)⟩,⟨⟨Z771,Z3877,Z771,Z771⟩,Z1442,(R u41 Z2184 41),Z3206⟩,⟨⟨Z941,(R (R (R (R (R (R (R (R (R (R (R (R Z6316 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z941,Z941⟩,Z1558,Z2457,Z3312⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3578,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1210,(R (R (R (R (R (R (R (R (R (R (R Z6409 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1210,Z1210⟩,(R u3 Z1794 3),Z2793⟩,⟨⟨Z565,Z3771,Z565,Z565⟩,⟨Z1358,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1358,Z1358⟩,Z2037,Z3021⟩,⟨⟨Z787,(R (R Z5260 u107 107) u115 115),Z787,Z787⟩,Z1458,(R u106 Z2260 106),Z3258⟩,⟨⟨Z993,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z993,Z993⟩,Z1578,Z2485,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3436,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1044,(R (R (R (R (R (R (R (R (R (R (R (R Z6357 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1044,Z1044⟩,Z1607,(R u49 Z2591 49)⟩,⟨⟨Z377,Z3652,Z377,Z377⟩,⟨Z1235,(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1235,Z1235⟩,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),Z2861⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),Z3828,(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,⟨Z1406,(R (R (R (R (R (R (R (R (R (R (R (R Z6531 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1406,Z1406⟩,Z2066,Z3100⟩,⟨⟨Z813,(R Z6046 u107 107),Z813,Z813⟩,Z1509,(R u106 Z2373 106),Z3278⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3496,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1137,(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1137,Z1137⟩,Z1646,(R u114 Z2666 114)⟩,⟨⟨Z471,Z3689,Z471,Z471⟩,⟨Z1251,(R (R (R (R (R (R (R (R (R (R (R Z6454 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1251,Z1251⟩,(R u101 Z1953 101),Z2892⟩,⟨⟨Z713,Z3862,Z713,Z713⟩,⟨Z1424,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1424,Z1424⟩,(R u106 (R u105 Z2147 105) 106),Z3179⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1536,Z2416,Z3300⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3534,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1198,(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1198,Z1198⟩,Z1674,(R u114 Z2771 114)⟩,⟨⟨(R u3 Z520 3),Z3755,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨Z1322,(R (R (R (R (R (R (R (R (R (R (R (R Z6481 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1322,Z1322⟩,(R u101 Z2006 101),(R u114 Z2990 114)⟩,⟨⟨Z775,Z3881,Z775,Z775⟩,Z1446,Z2228,Z3219⟩,⟨⟨Z945,(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z945,Z945⟩,Z1562,Z2461,Z3333⟩⟩,⟨⟨⟨(R u3 Z317 3),Z3608,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1214,(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1214,Z1214⟩,(R u3 Z1804 3),Z2797⟩,⟨⟨Z589,Z3787,Z589,Z589⟩,⟨Z1382,(R (R (R (R (R (R (R (R (R (R (R (R Z6502 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1382,Z1382⟩,Z2041,(R (R (R Z3049 u107 107) u115 115) u121 121)⟩,⟨⟨Z791,(R (R Z5413 u107 107) u115 115),Z791,Z791⟩,Z1464,(R u106 Z2264 106),Z3262⟩,⟨⟨Z1012,(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1012,Z1012⟩,Z1582,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u53 53),Z3392⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p52276 ok52276)
