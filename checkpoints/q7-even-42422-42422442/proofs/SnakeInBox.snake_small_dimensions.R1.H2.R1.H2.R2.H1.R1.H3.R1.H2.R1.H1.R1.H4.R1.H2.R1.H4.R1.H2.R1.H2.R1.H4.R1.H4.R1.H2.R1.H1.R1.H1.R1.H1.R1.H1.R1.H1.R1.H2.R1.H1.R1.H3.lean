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
private def s28512 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 1008898683158921256) (lf 1155209) (lf 1155209)) (lf 35737416622125) (lf 53331750395977) (lf 70926621089857)) (node (node (lf 5301854223) (lf 105560767512640) (lf 5301854223) (lf 5301854223)) (lf 9076653869361651826838) (lf 15101272217) (lf 3457321)) (node (lf 12483543195) (lf 106115557187765) (lf 843847) (lf 3309923)) (node (lf 8265006124671624773776) (lf 178125984563269) (lf 68727597867093) (lf 918813496471814160))) (node (node (node (lf 319511) (lf 1080958476220235820) (lf 319511) (lf 319511)) (lf 97318524526761) (lf 114912724066449) (lf 141303956250849)) (node (node (lf 97317584773257) (lf 1080976068406280268) (lf 97317584773257) (lf 97317584773257)) (lf 31339638497305) (lf 51132995575837) (lf 3506487)) (node (lf 8191210140627843104918) (lf 1564735) (lf 1621361843396739112) (lf 3408249)) (node (lf 1368103) (lf 936859236700815496) (lf 17114783927) (lf 864774698989781016))) (node (node (node (lf 13490069641) (lf 1144009971320373294) (lf 13490069641) (lf 13490069641)) (lf 106114751733905) (lf 7852499029) (lf 3522823)) (node (node (lf 98966516727957) (lf 123152953557088) (lf 98966516727957) (lf 98966516727957)) (lf 106115288703145) (lf 1576329145188204574) (lf 3457353)) (node (lf 35736342732825) (lf 106115691372719) (lf 139104127393965) (lf 3383707)) (node (lf 828759099802173576) (lf 7315496973) (lf 114852675792889672658419804) (lf 900805695032066076))) (node (node (node (lf 11611021453) (lf 927841586447499318) (lf 11611021453) (lf 11611021453)) (lf 93091568007182266614972436) (lf 1108007568620961942) (lf 3473689)) (node (lf 84628054252196339615170568) (lf 138001394393267) (lf 141302345490593) (lf 3473749)) (node (lf 106113677910161) (lf 96718788228421268288176160) (lf 131957436039342) (lf 113256543453262)) (node (lf 91277957943850287122137102) (lf 7449862223) (lf 2105473) (lf 1008893185600782366)))) (node (node (node (node (lf 1220749) (lf 1134999473396531240) (lf 1220749) (lf 1220749)) (lf 35737416622097) (lf 53331750395921) (lf 141304359002353)) (node (node (lf 113811198713999) (lf 1144019866925023296) (lf 113811198713999) (lf 113811198713999)) (lf 31339772813353) (lf 136904298930377) (lf 3440941)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 8121098343) (lf 3342701)) (node (lf 160531650773029) (lf 1679557) (lf 16712114357) (lf 79172488445968))) (node (node (node (lf 1122313) (lf 810743598089142318) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 132506252353737) (lf 9482770506747171700928)) (node (node (lf 7674638247921714299016) (lf 1008919573879849038) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524816023593) (lf 123709890863261) (lf 3408193)) (node (lf 1318945) (lf 35738356211759) (lf 62129722466349) (lf 3506553)) (node (lf 3691372583) (lf 647245) (lf 1153058410315284696) (lf 83570534809624))) (node (node (node (lf 92919001391241) (lf 918833287681114164) (lf 92919001391241) (lf 92919001391241)) (lf 7084346957107568115856) (lf 7852433429) (lf 3375377)) (node (node (lf 3691241495) (lf 1144037459111067744) (lf 3691241495) (lf 3691241495)) (lf 136901614280857) (lf 140202833862815) (lf 3391821)) (node (lf 53330676293661) (lf 140200686117039) (lf 62129856897071) (lf 83569729503256)) (node (lf 163831125213227) (lf 15906513101) (lf 114852675792886373586534460) (lf 1008892086089154588))) (node (node (node (lf 13758603405) (lf 1080963973778374710) (lf 13758603405) (lf 13758603405)) (lf 134702591025301) (lf 53332287332377) (lf 3391773)) (node (lf 101715631349909) (lf 1548349) (lf 9445746397716005191840) (lf 3293535)) (node (lf 106113677893785) (lf 141300197744817) (lf 141303419117745) (lf 138546787434580)) (node (lf 131403519221927) (lf 14966989007) (lf 70927023841345) (lf 1134993975838392350)))) (node (node (node (node (lf 1613989) (lf 819749697832271916) (lf 1613989) (lf 1613989)) (lf 26941055115281) (lf 123709085573321) (lf 141304358904033)) (node (node (lf 1187857) (lf 1008916275344965704) (lf 1187857) (lf 1187857)) (lf 35737953558553) (lf 1810525) (lf 3506479)) (node (lf 121506840682645) (lf 106115557138589) (lf 8121016361) (lf 3441009)) (node (lf 11611218085) (lf 6912811079) (lf 69827109511271) (lf 1143993478645956624))) (node (node (node (lf 2751668233) (lf 918829989146230830) (lf 2751668233) (lf 2751668233)) (lf 132504104607919) (lf 8855446076609906933904) (lf 3449251)) (node (node (lf 1220629) (lf 1135020364117459022) (lf 1220629) (lf 1220629)) (lf 101717107974297) (lf 138553499295900) (lf 3522881)) (node (lf 53328528793629) (lf 69823350956079) (lf 16980517101) (lf 3219847)) (node (lf 11678318759) (lf 1679437) (lf 1153058410315055288) (lf 1116976278525591576))) (node (node (node (lf 1155085) (lf 98963697745972) (lf 1155085) (lf 1155085)) (lf 1378164162030911539) (lf 2023641) (lf 3490065)) (node (node (lf 12282175639) (lf 139646433378406) (lf 12282175639) (lf 12282175639)) (lf 136901614182553) (lf 70925010329689) (lf 3440975)) (node (lf 53330676293649) (lf 140200551833759) (lf 69826438291535) (lf 94564845781036)) (node (lf 90673421238059478307651620) (lf 14832738445) (lf 115457138711704186634747998) (lf 1134992876326764572))) (node (node (node (lf 1171471) (lf 900822187706482746) (lf 1171471) (lf 1171471)) (lf 1499191) (lf 66526963769417) (lf 3359007)) (node (lf 7969822186296669536392) (lf 68723570860085) (lf 942183) (lf 3440993)) (node (lf 123708011454621) (lf 141300197630113) (lf 9445818464107209818288) (lf 711647913612394512)) (node (lf 131403384971431) (lf 16040714383) (lf 70927023743041) (lf 810740299554258984)))) (node (node (node (node (lf 319497) (lf 927836088889360428) (lf 319497) (lf 319497)) (lf 35737416572945) (lf 123709085573265) (lf 141304224751809)) (node (node (lf 82209907429028706310520840) (lf 1135017065582575688) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 66524279136281) (lf 68725987057741) (lf 3359031)) (node (lf 1302559) (lf 103915996946589) (lf 7583899689) (lf 3539313)) (node (lf 1384613) (lf 1646665) (lf 13798732086666477846630) (lf 774702706442207256))) (node (node (node (lf 40133852274697) (lf 95665162862638) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833321) (lf 6241853525) (lf 3358983)) (node (node (lf 46732801187861) (lf 131949046661204) (lf 46732801187861) (lf 46732801187861)) (lf 136902151184567) (lf 53332689936415) (lf 3293509)) (node (lf 35736342749201) (lf 69823216607263) (lf 132507057627309) (lf 3473789)) (node (lf 6789194545579406164104) (lf 6241755205) (lf 1702429936633921594) (lf 774704905465462812))) (node (node (node (lf 42334217805837) (lf 1144013269855256628) (lf 42334217805837) (lf 42334217805837)) (lf 12483739827) (lf 1826967) (lf 3326231)) (node (node (lf 31338296188949) (lf 1135043453861691506) (lf 31338296188949) (lf 31338296188949)) (lf 67623924949019) (lf 106390194929471084095471648) (lf 3227987)) (node (lf 123705863954589) (lf 70922862534705) (lf 140203907735759) (lf 102261427175482)) (node (lf 8707709974640019669132) (lf 7449747535) (lf 9445881521099733975230) (lf 819742001250877470))) (node (node (node (lf 25840603766799) (lf 918839884750880832) (lf 25840603766799) (lf 25840603766799)) (lf 93696104730989123407757334) (lf 12691900407449987481672) (lf 3326245)) (node (lf 32437673631771) (lf 35738221912093) (lf 2007205) (lf 3539297)) (node (lf 123708011454609) (lf 9445602264933595480224) (lf 974963) (lf 810727105414725648)) (node (lf 131403384938639) (lf 44535523123217) (lf 70926889525345) (lf 900812292101832744))))) (node (node (node (node (node (lf 1220745) (lf 92366627979304) (lf 1220745) (lf 1220745)) (lf 26941189365777) (lf 62127843418185) (lf 70926620958785)) (node (node (lf 5301985295) (lf 1080969471336513600) (lf 5301985295) (lf 5301985295)) (lf 9076653868811560468630) (lf 16711885001) (lf 3506473)) (node (lf 1286173) (lf 106115557187757) (lf 843815) (lf 3342691)) (node (lf 8265006124671624741008) (lf 178126521466949) (lf 66528305913909) (lf 927820695726571536))) (node (node (node (lf 581655) (lf 1116987273641869356) (lf 581655) (lf 581655)) (lf 106114751783085) (lf 132506252353741) (lf 141303956250817)) (node (node (lf 114910844690577) (lf 1117004865827913804) (lf 114910844690577) (lf 114910844690577)) (lf 66524279119913) (lf 68725718556701) (lf 3391803)) (node (lf 8191210140627843104910) (lf 35738356244535) (lf 1941613) (lf 3424633)) (node (lf 3154452519) (lf 972888033719779464) (lf 2039929) (lf 900803496008810520))) (node (node (node (lf 11342651529) (lf 819754095878783028) (lf 11342651529) (lf 11342651529)) (lf 132504104607913) (lf 6241820693) (lf 3293449)) (node (node (lf 1237015) (lf 1080987063522558048) (lf 1237015) (lf 1237015)) (lf 136902151184565) (lf 15101321423) (lf 3162443)) (node (lf 53328528777241) (lf 106115691372703) (lf 1957999) (lf 3473791)) (node (lf 828759099802157192) (lf 100344827939109294114897932) (lf 114852675792889672658419772) (lf 918820093541580828))) (node (node (node (lf 13758505101) (lf 100063209226294) (lf 13758505101) (lf 13758505101)) (lf 93091568025198314593222676) (lf 1777753) (lf 3490073)) (node (lf 84628054252200188107210760) (lf 103916399583387) (lf 141302345474209) (lf 3178841)) (node (lf 123705863954577) (lf 96718788228421268019740704) (lf 139654017433774) (lf 123152148201556)) (node (lf 91277957943849737030778894) (lf 6375989263) (lf 70927023841401) (lf 86869069840414)))) (node (node (node (node (lf 1613965) (lf 1144006672785489960) (lf 1613965) (lf 1613965)) (lf 62126769446959) (lf 62127843418129) (lf 141304358969585)) (node (node (lf 113811198828687) (lf 918844282797391944) (lf 113811198828687) (lf 113811198828687)) (lf 31339772813337) (lf 123709622395033) (lf 3359023)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 7584145481) (lf 3285391)) (node (lf 160532187643941) (lf 1630279) (lf 16980549813) (lf 1080943083057446928))) (node (node (node (lf 1677860873) (lf 819750797343899694) (lf 1677860873) (lf 1677860873)) (lf 97318524493969) (lf 123709085524113) (lf 9482770506746634698944)) (node (node (lf 7674638256168252850316) (lf 113257348907086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 66524816023577) (lf 139103322218653) (lf 3440961)) (node (lf 18144022470681) (lf 35738356211743) (lf 68726792233005) (lf 3539321)) (node (lf 6912598055) (lf 22146564172) (lf 1153058410315284664) (lf 1008889887065899032))) (node (node (node (lf 110511187435657) (lf 927840486935871540) (lf 110511187435657) (lf 110511187435657)) (lf 8855301943827497287824) (lf 102762974726248130400518164) (lf 3408145)) (node (node (lf 1252030385236410391) (lf 131949046661222) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 106115288604825) (lf 17114587343) (lf 3457357)) (node (lf 35736342700049) (lf 140200686117023) (lf 69826572574799) (lf 85768752758812)) (node (lf 102816082665643) (lf 14027432077) (lf 9445872510601273245884) (lf 85769558212636))) (node (node (node (lf 13758734477) (lf 1116992771200008246) (lf 13758734477) (lf 13758734477)) (lf 6936804533563976614036) (lf 66526426865737) (lf 3473693)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 9445746397716005126304) (lf 3318163)) (node (lf 123705863938201) (lf 106115288670369) (lf 1153054011731837136) (lf 139646433280084)) (node (lf 131404458762415) (lf 16040730831) (lf 70927023808609) (lf 1144001175227351070)))) (node (node (node (node (lf 882795696851353736) (lf 864785694106058796) (lf 882795696851353736) (lf 882795696851353736)) (lf 35737416605713) (lf 132505178595529) (lf 141304358904001)) (node (node (lf 26939175854093) (lf 109958814023752) (lf 26939175854093) (lf 26939175854093)) (lf 66524816023607) (lf 53332555767885) (lf 3162419)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 6912811049) (lf 3457393)) (node (lf 11611218085) (lf 6912860231) (lf 69827109511223) (lf 702645112404148248))) (node (node (node (lf 4899151881) (lf 927837188400988206) (lf 4899151881) (lf 4899151881)) (lf 132503030849681) (lf 8855446076609772716176) (lf 3482023)) (node (node (lf 29139004497941) (lf 1144027563506417742) (lf 29139004497941) (lf 29139004497941)) (lf 136901614297269) (lf 138553297830044) (lf 3547567)) (node (lf 18144022437905) (lf 69823350956063) (lf 16175177933) (lf 3391869)) (node (lf 12215238823) (lf 6241787981) (lf 1153058410180837560) (lf 1134990677303509016))) (node (node (node (lf 24740957921293) (lf 1080962874266746932) (lf 24740957921293) (lf 24740957921293)) (lf 102816619602099) (lf 1777815) (lf 3522833)) (node (node (lf 12282224791) (lf 1117024657037213808) (lf 12282224791) (lf 12282224791)) (lf 7084382990303170461848) (lf 106390194929471084095537232) (lf 3457359)) (node (lf 88521357631641) (lf 1581121) (lf 69826438291503) (lf 95664357408814)) (node (lf 90673421238059478307602444) (lf 8707854109071898083468) (lf 115457138711704186634747966) (lf 1144000075715723292))) (node (node (node (lf 2080514063) (lf 102262232629306) (lf 2080514063) (lf 2080514063)) (lf 93696104730989123407855654) (lf 53332287234073) (lf 3178789)) (node (lf 7969822190145161576584) (lf 35738221977645) (lf 23757471846) (lf 3473761)) (node (lf 106113677861009) (lf 7121298999747529801888) (lf 1153054011731607728) (lf 756683909886181392)) (node (lf 131404458746027) (lf 8781650092566125265038) (lf 70927023611969) (lf 819747498809016360)))) (node (node (node (node (lf 581641) (lf 94565651087404) (lf 581641) (lf 581641)) (lf 62126769446953) (lf 132505178595473) (lf 141304224686305)) (node (node (lf 82209907429036952849072140) (lf 1144024264971534408) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737953542185) (lf 53332555702301) (lf 3408183)) (node (lf 52231030431771) (lf 139100905971869) (lf 8120770601) (lf 3211639)) (node (lf 12148121765) (lf 99135164195684672269221896) (lf 17114800375) (lf 783709905696964632))) (node (node (node (lf 9740205152083657228297) (lf 1080959575731863598) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 106114751766673) (lf 7852466261) (lf 3424519)) (node (node (lf 10537345173) (lf 136347495841876) (lf 10537345173) (lf 10537345173)) (lf 101717107875993) (lf 69825498701855) (lf 3375433)) (node (lf 53328528793617) (lf 106115691405495) (lf 16980484301) (lf 3506557)) (node (lf 828759099802173604) (lf 7315497029) (lf 140204713140411) (lf 810733702484492316))) (node (node (node (lf 1207006484530069517) (lf 864791191664197686) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1482805) (lf 2023623) (lf 3375385)) (node (node (lf 84626873552489231146975240) (lf 1144050653250650226) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 94905178124558541550665770) (lf 106390194929471083827036192) (lf 3277139)) (node (lf 88521357598865) (lf 96716463925156082222497824) (lf 140203907735727) (lf 105559962058816)) (node (lf 8707709976289488437388) (lf 5436465167) (lf 9445881521099197104318) (lf 864777997524664350))) (node (node (node (lf 43432789811215) (lf 927847084005638208) (lf 43432789811215) (lf 43432789811215)) (lf 105015642841255) (lf 12691900403601361141784) (lf 3375401)) (node (lf 155035032076315) (lf 68723839311917) (lf 134156257886372) (lf 3162467)) (node (lf 7084274890716363292816) (lf 9445602264933327044768) (lf 1007731) (lf 819734304669483024)) (node (lf 8781505959783715618958) (lf 62128917192783) (lf 70926889525313) (lf 918826690611347496))))) (node (node (node (node (node (lf 1351817) (lf 1080956277196980264) (lf 1351817) (lf 1351817)) (lf 35737416622121) (lf 44535388905489) (lf 70926084087873)) (node (node (lf 96217938927759) (lf 1116998268758147136) (lf 96217938927759) (lf 96217938927759)) (lf 1515577) (lf 14564270233) (lf 3326251)) (node (lf 33537050976269) (lf 106115557187741) (lf 7449927719) (lf 3178857)) (node (lf 1351717) (lf 13758963909) (lf 68727329169461) (lf 79172488298512))) (node (node (node (lf 581671) (lf 1135001672419786796) (lf 581671) (lf 581671)) (lf 97318524526737) (lf 123709085556881) (lf 141303956119745)) (node (node (lf 6493974569610265067656) (lf 1135019264605831244) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 66524279119897) (lf 68725718491165) (lf 3350935)) (node (lf 8191210140627843072142) (lf 35738356244527) (lf 68727060930637) (lf 3449251)) (node (lf 3691323431) (lf 972891882211819656) (lf 8658034745) (lf 918817894518325272))) (node (node (node (lf 13490135177) (lf 864790092152569908) (lf 13490135177) (lf 13490135177)) (lf 132503030800529) (lf 7852433477) (lf 3293453)) (node (node (lf 2080579607) (lf 1117015860944191584) (lf 2080579607) (lf 2080579607)) (lf 101716973658265) (lf 17114603743) (lf 3195211)) (node (lf 35736342732817) (lf 140200686117047) (lf 69826572574823) (lf 79171682992144)) (node (lf 1400875) (lf 14027432133) (lf 114852675792889672658288700) (lf 927827292796338204))) (node (node (node (lf 112711552868493) (lf 1008906379740315702) (lf 112711552868493) (lf 112711552868493)) (lf 134702322573461) (lf 53332287332425) (lf 3522841)) (node (lf 84628054252200188107194376) (lf 138001260109979) (lf 9445746397716005191888) (lf 3211615)) (node (lf 123708011454623) (lf 96718788228420168508112928) (lf 1974385) (lf 131948912361556)) (node (lf 105015240155303) (lf 100949364644900102929432590) (lf 70927023841393) (lf 1080950779638841374)))) (node (node (node (node (lf 1351829) (lf 783720900813242412) (lf 1351829) (lf 1351829)) (lf 62125695688721) (lf 53331750363153) (lf 141304358969569)) (node (node (lf 113261375783055) (lf 927851482052149320) (lf 113261375783055) (lf 113261375783055)) (lf 66524279136309) (lf 136904298930329) (lf 3440943)) (node (lf 85837127663781805736230924) (lf 139100906021037) (lf 7584145449) (lf 3375473)) (node (lf 160532187676709) (lf 56630151028807) (lf 138555110105268) (lf 1116971880479080464))) (node (node (node (lf 2751602697) (lf 864786793617686574) (lf 2751602697) (lf 2751602697)) (lf 132503030849705) (lf 132505178546321) (lf 9482761497348356702400)) (node (node (lf 7674638256168252850312) (lf 1080977167917908046) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 66524279021593) (lf 139103053652125) (lf 3473729)) (node (lf 18144022470673) (lf 69823350956087) (lf 1639378441600868396) (lf 3187075)) (node (lf 6912663591) (lf 1695949) (lf 9445854497302812229816) (lf 83570534957080))) (node (node (node (lf 110512261243017) (lf 98963697598516) (lf 110512261243017) (lf 110512261243017)) (lf 1466419) (lf 1827033) (lf 3440913)) (node (node (lf 100615985504407) (lf 136347495841894) (lf 100615985504407) (lf 100615985504407)) (lf 136902151184553) (lf 17114587295) (lf 3539277)) (node (lf 53328528744465) (lf 105015642808479) (lf 69826572574767) (lf 86868264386590)) (node (lf 12483674283) (lf 14832738501) (lf 2089087) (lf 1080949680127213596))) (node (node (node (lf 112711552966797) (lf 1135007169977925686) (lf 112711552966797) (lf 112711552966797)) (lf 9002839869819446395028) (lf 48933972287513) (lf 3490077)) (node (lf 7969714099905612644488) (lf 35738222026797) (lf 9445746397715736690848) (lf 3375457)) (node (lf 106113677893777) (lf 141300197695665) (lf 1153054011731837104) (lf 684626315848122384)) (node (lf 131403519221903) (lf 14027448463) (lf 70927023808577) (lf 774711502535229480)))) (node (node (node (node (lf 122889) (lf 900814491125088300) (lf 122889) (lf 122889)) (lf 62126769446957) (lf 114912858284177) (lf 141304224751857)) (node (node (lf 82208726765350394861289480) (lf 1080973869383024712) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 31339772715033) (lf 68725987057749) (lf 3391797)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 8121098313) (lf 3482023)) (node (lf 12148088997) (lf 13893181639) (lf 66528440279095) (lf 711652311658905624))) (node (node (node (lf 4899282953) (lf 95665162715182) (lf 4899282953) (lf 4899282953)) (lf 106114751766697) (lf 942165) (lf 3514795)) (node (node (lf 46731190542357) (lf 123152953507924) (lf 46731190542357) (lf 46731190542357)) (lf 106115288719529) (lf 1826911) (lf 3178821)) (node (lf 35736342749209) (lf 69823216705591) (lf 16175177901) (lf 3416479)) (node (lf 1384489) (lf 7315529805) (lf 2056315) (lf 1143997876692467736))) (node (node (node (lf 42333143965709) (lf 1116991671688380468) (lf 42333143965709) (lf 42333143965709)) (lf 12215287987) (lf 1827015) (lf 3162391)) (node (node (lf 1253401) (lf 1135039055815131248) (lf 1253401) (lf 1253401)) (lf 9150449853405433594024) (lf 106389051217826615441096736) (lf 3539279)) (node (lf 88521357631633) (lf 35738356260921) (lf 61029808201775) (lf 98962892292148)) (node (lf 6936768500368374268044) (lf 1695823) (lf 115457138711704186634616894) (lf 756691606467575838))) (node (node (node (lf 3154255887) (lf 1116994970223263802) (lf 3154255887) (lf 3154255887)) (lf 93696104730989123407855638) (lf 66526963769369) (lf 3195173)) (node (lf 7969822190145161560200) (lf 35738221977629) (lf 2007277) (lf 3490145)) (node (lf 123705863905425) (lf 9445602264933595545776) (lf 1153054011597390000) (lf 774698308395696144)) (node (lf 131403384971407) (lf 1712209) (lf 70926889590881) (lf 837761897318531112)))) (node (node (node (node (lf 188431) (lf 1008900882182176812) (lf 188431) (lf 188431)) (lf 62125695639569) (lf 123709085556937) (lf 141304224686273)) (node (node (lf 82209907429036952849072136) (lf 1008918474368221260) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737953542169) (lf 68725987057693) (lf 3424567)) (node (lf 52231030431767) (lf 139100905906333) (lf 1621361844068073544) (lf 3252619)) (node (lf 1417381) (lf 972891882211819716) (lf 140204444672183) (lf 810731503461236760))) (node (node (node (lf 10268844169) (lf 1116988373153497134) (lf 10268844169) (lf 10268844169)) (lf 132504104607917) (lf 5973385237) (lf 3457287)) (node (node (lf 12147957909) (lf 138546787532884) (lf 12147957909) (lf 12147957909)) (lf 136901614297257) (lf 69825364353055) (lf 3408201)) (node (lf 53330676293663) (lf 106115691405471) (lf 16980484269) (lf 3539325)) (node (lf 792726454291169416) (lf 5167947789) (lf 16913490106) (lf 819740901739249692))) (node (node (node (lf 1207006484530167821) (lf 900819988683227190) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 93091568025198314593337380) (lf 1630359) (lf 3408153)) (node (node (lf 84628054144109948558278664) (lf 1144052852273938546) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105016045559979) (lf 106390194929469984315408416) (lf 3342675)) (node (lf 106113677910169) (lf 96718788228421268288241712) (lf 132507191861423) (lf 109958008569928)) (node (lf 1433647) (lf 6375989319) (lf 9445881518900173848766) (lf 900806794543693854))) (node (node (node (lf 43433863553039) (lf 105560767365184) (lf 43433863553039) (lf 43433863553039)) (lf 9076653869361651925142) (lf 15101272265) (lf 3408169)) (node (lf 102815008792731) (lf 68723839311901) (lf 909415) (lf 3195235)) (node (lf 8264866511433774596240) (lf 1613893) (lf 942131) (lf 864770300943269904)) (node (lf 1450033) (lf 53331750412305) (lf 70926889394241) (lf 927833889866104872))))) (node (node (node (node (node (lf 1613961) (lf 1116985074618613800) (lf 1613961) (lf 1613961)) (lf 26941189333009) (lf 62128917192781) (lf 141304359002361)) (node (node (lf 113810124972175) (lf 1135012667536064576) (lf 113810124972175) (lf 113810124972175)) (lf 35737953558581) (lf 16711884953) (lf 3391789)) (node (lf 51129237020685) (lf 103916399665309) (lf 7986798663) (lf 3178861)) (node (lf 29140078370853) (lf 1646789) (lf 16980582645) (lf 1008885489019387920))) (node (node (node (lf 9666409167489918418952) (lf 1144008871808745516) (lf 9666409167489918418952) (lf 9666409167489918418952)) (lf 132503030849709) (lf 132505178579089) (lf 141303419248833)) (node (node (lf 7674566190327676371080) (lf 1144026463994789964) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737953443865) (lf 139103322218701) (lf 3375425)) (node (lf 8191210140077751713934) (lf 69823350956091) (lf 68727060930605) (lf 3473785)) (node (lf 6912548903) (lf 972891882211803272) (lf 113643749955258445950812216) (lf 927825093773082648))) (node (node (node (lf 13490266249) (lf 900818889171599412) (lf 13490266249) (lf 13490266249)) (lf 132504104607889) (lf 5704818709) (lf 3326221)) (node (node (lf 3691192343) (lf 1135030259722109024) (lf 3691192343) (lf 3691192343)) (lf 136901614280873) (lf 15101321375) (lf 3244363)) (node (lf 53328528777233) (lf 106115691307167) (lf 62129856897103) (lf 756688307127386136)) (node (lf 32438747504683) (lf 14832771277) (lf 114852675792889672121417788) (lf 85769558065180))) (node (node (node (lf 11611119757) (lf 100063209373750) (lf 11611119757) (lf 11611119757)) (lf 134702859493557) (lf 66526963769429) (lf 3162395)) (node (lf 101715094462613) (lf 7010609527555859234970) (lf 8302034753247350751392) (lf 3244383)) (node (lf 88521223381137) (lf 106115691323553) (lf 111225898279995991998988336) (lf 136347495743572)) (node (lf 97318524477583) (lf 14027448519) (lf 70927023841377) (lf 1116979577060474910)))) (node (node (node (node (lf 1613973) (lf 810742498577514540) (lf 1613973) (lf 1613973)) (lf 35737416605737) (lf 62128917192721) (lf 141304358969537)) (node (node (lf 113261375897743) (lf 109958813876296) (lf 113261375897743) (lf 113261375897743)) (lf 35737953558569) (lf 1117015867454455960) (lf 3457327)) (node (lf 103914654638229) (lf 106115557138605) (lf 8121016393) (lf 3408241)) (node (lf 99517413531813) (lf 5302198343) (lf 2023543) (lf 1134986279256997904))) (node (node (node (lf 4899086345) (lf 900815590636716078) (lf 4899086345) (lf 4899086345)) (lf 106114751783057) (lf 132506252353681) (lf 3416479)) (node (node (lf 7674638256168252833928) (lf 1117005965339541582) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107974313) (lf 138553499295948) (lf 3506497)) (node (lf 35736342749213) (lf 35738356146207) (lf 1639371844329504812) (lf 3195259)) (node (lf 100617059377319) (lf 1687756) (lf 1121531563521802424) (lf 1080947481103958040))) (node (node (node (lf 900812294652559497) (lf 1008905280228687924) (lf 900812294652559497) (lf 900812294652559497)) (lf 32439284441139) (lf 1777863) (lf 3457297)) (node (node (lf 10671562903) (lf 138546787532902) (lf 10671562903) (lf 10671562903)) (lf 136902151184537) (lf 1843297) (lf 3359055)) (node (lf 53330676293657) (lf 140200551833775) (lf 62129856700463) (lf 92365822525480)) (node (lf 1417261) (lf 15906611405) (lf 70927023595583) (lf 1116978477548847132))) (node (node (node (lf 918828892453732493) (lf 1144014369366884406) (lf 918828892453732493) (lf 918828892453732493)) (lf 9002857885867424645268) (lf 66526426865689) (lf 3522845)) (node (lf 7969822190145161576596) (lf 68723839311931) (lf 9445746396616225063072) (lf 3408225)) (node (lf 123705863938193) (lf 141300197695649) (lf 1085498367919390896) (lf 702640714357637136)) (node (lf 96218744414351) (lf 13893165199) (lf 70927023743073) (lf 783718701789986856)))) (node (node (node (node (lf 188425) (lf 918828889634603052) (lf 188425) (lf 188425)) (lf 62125695672337) (lf 132506252353743) (lf 141304224751841)) (node (node (lf 82209907356971112272592904) (lf 1117002666804658248) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 66524279136297) (lf 53332555767837) (lf 3424565)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 8121098281) (lf 3506545)) (node (lf 12148088997) (lf 13826064583) (lf 69826975162423) (lf 756688307932692504))) (node (node (node (lf 22541666230281) (lf 1008901981693804590) (lf 22541666230281) (lf 22541666230281)) (lf 97318390276241) (lf 22683730004) (lf 3547567)) (node (node (lf 46732801155093) (lf 7651246164) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719513) (lf 69825498701903) (lf 3260741)) (node (lf 53328528793625) (lf 69823216672799) (lf 139104396091597) (lf 3441021)) (node (lf 89462576903014139050622984) (lf 5436448781) (lf 69827377979451) (lf 756690506955948060))) (node (node (node (lf 42334217707533) (lf 1135006070466297908) (lf 42334217707533) (lf 42334217707533)) (lf 12483723443) (lf 2023647) (lf 3211543)) (node (node (lf 31338296188951) (lf 1144046255204089968) (lf 31338296188951) (lf 31338296188951)) (lf 1531963) (lf 106390194929471084095537184) (lf 3162451)) (node (lf 106113677910173) (lf 35738222010417) (lf 69826438094895) (lf 100062403919926)) (node (lf 8707655931444491223180) (lf 6376005711) (lf 9445881521099734106334) (lf 774706004977090590))) (node (node (node (lf 5301739535) (lf 900825486241366080) (lf 5301739535) (lf 5301739535)) (lf 93696104703966975552176150) (lf 66526426767385) (lf 3309861)) (node (lf 1269787) (lf 68723839311925) (lf 2007237) (lf 3514795)) (node (lf 123708011454617) (lf 9445602264933595545760) (lf 958579) (lf 783705507650453520)) (node (lf 131404458746023) (lf 53331750412361) (lf 70926889590849) (lf 864783495082803240)))) (node (node (node (node (lf 581647) (lf 94565651234860) (lf 581647) (lf 581647)) (lf 62126769446929) (lf 132505178579145) (lf 141304224555201)) (node (node (lf 82209907429036952849055752) (lf 112157837279308) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 66524816023605) (lf 68725718556749) (lf 3473719)) (node (lf 86441664369572614550765582) (lf 9298023808194401697948) (lf 1621361844068073512) (lf 3375481)) (node (lf 1482917) (lf 7969930299079227113608) (lf 16712130743) (lf 819738702715994136))) (node (node (node (lf 11342585993) (lf 1135002771931414574) (lf 11342585993) (lf 11342585993)) (lf 132503030833297) (lf 6241820741) (lf 3490055)) (node (node (lf 12147990677) (lf 139646433378388) (lf 12147990677) (lf 12147990677)) (lf 136901614297241) (lf 1576329145255452702) (lf 3424585)) (node (lf 18143888220177) (lf 140200686117051) (lf 15906480301) (lf 3359103)) (node (lf 828755251310133384) (lf 6241755149) (lf 2072701) (lf 864776898013036572))) (node (node (node (lf 10537279629) (lf 918834387192741942) (lf 10537279629) (lf 10537279629)) (lf 93091568025198314593337364) (lf 2023575) (lf 3424537)) (node (lf 84628054252200188107210772) (lf 103916399648923) (lf 141302345490653) (lf 3391829)) (node (lf 123705863954585) (lf 96718788228421268288241696) (lf 139654084813006) (lf 112157031825484)) (node (lf 91277957880799342247591950) (lf 5302181903) (lf 9408965512754617893054) (lf 86869069692958))) (node (node (node (lf 3154370575) (lf 1008911877298454592) (lf 3154370575) (lf 3154370575)) (lf 9076626847213796245654) (lf 16711950553) (lf 3424553)) (node (lf 12483526811) (lf 68723570810909) (lf 974951) (lf 3260771)) (node (lf 8265006124671624773784) (lf 46734412161093) (lf 2007157) (lf 900799097962299408)) (node (lf 26941189365801) (lf 62127843434513) (lf 70926621089889) (lf 92366627831848))))))
set_option maxRecDepth 524288 in
private def p28512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6440e14a5b802a026a4d6c387089d193e4d6864e94b3246c1b2438588ba0e141cf4a5781a20aec0794a5588fa294e20e83a683eb07d40ce81d694a318244f74a4f883e0e9a4bac33312e90ac615880bd01e11be62cf89108c6f1be431b80e4949b0af44f346f78d5a1abc38a86f70c9e198c04e801d1365292e179835a949303040094a478162004a1d3c385074d0c5e18b84ad022d14e629c893e948b031407147358b0e13ea351c7350d452496254892509d711342754a43819e05745114a41891a139251fc073013924fe0eb893f03b528ce519809692ab16244aa4a3d8b1209ba51dc4c702ca034c50c4a39845a28de0d781ba8bb70d242ed4a35813a0edc04a4a33877a0e6a518c09d145f00740714a2d898e0594276473d8d661cf229bc4a70a6e0f4a515c4a70a760f4a510c159144128a6263815909d10f1e27683c709d1289e3118574941f16845074a25859e188c2d84a23899a288a4cbc171132d288e1a58124944311f420e84a9098e139a50fc47f098e118250ec4c508fe118250dc243037528661a18124942f162427d4a1588fe16c2509c4830b611cce39a87330b89283e2408a0e8d7f193439286bf0735284620684d4941f13142304a0d86a2049234bc7250d2d282e0ce8012941319b439d40cd868603340904a0784f203d41ae49f7832227da502c32d050e0d7a501c9a3013d23fe47f85c4940318842ba43158a7a0c524ffc60b0ab615b24fec2c713f700fc0e143c7878e0eba38ec3af07621d84363c3ab0d8e1b6638e86d9086d1d86278876093f300f405d80ec93ef08e40e149f583fa070a1e2c3cb078a004a4f9c42712d127c61fe8151013527be2b683c90ae527b6242804501e12686202802f0786268404c49eb841201d40a8802f11f11b2639a86c9078527a647f836093cf167c2d849e58b3e278e24385b08d3b021c055468d84f2078434e87250d19278647b809e93bf04f408f84da93bb022405549db91c613524ecc3510bbd275e17d836093ab083c17d836493a71b2c26e4991846e2642343c22b0d0d274620f8413075d074617681d0939f01840544687810a02920e9c68703a525364a68566939b126c26e49cb8836109c1d7493192620d924e4c1fd0acd271e4cd86ee862b0c540ed49c581ca23ae04f865f91d6197a365c6f30c670f0c31986ca8ce31a6432d411f8ce2047a4e1c6ef09b906560ca81c293830ca41ad49bf882e108c1d749bd91f60d924ddc385089d26e613189b792261972097c12f05ea0d924b2c03d12c91b0638a86c08c6f18dc33249b580ee02724d9c14b01c526c61968278935f1bdc33140ad89de0fa427440ab8156000405649ad8c661984071463f804e18fc35d49ab80be029a4d4c32d133123ee47d865e934f172447f8364934b19f413148ff91fe1cca4d1c3c31343192c39a86c8922f061c17982628d2b245c0f0467d8d2a1cd433e466986560434334835e933f1a3c0f046818e2a1a024cec73f0c91266e39a87328c7318e4013490d80e6047c486809c933324b413c463f8e8218e231ac0270c6a18fa4cbc41d095213ba4cac73f0d4d264e20a8421075d1a2620c8425075d19fe33f868903a52646163818f0385263e23f84ec86770cec12b498d848e109c057492b85a224aa4c5c3c5074526262c485b2930f12a41e946318c62197a4c2c90709b5260e123841b015925ee031817312f5260616880f092ff029c0578233011d25f606880f092f7029c057822f011d25e630c89778b0e16ca4bac91b06c525ce0c881bc8ce319c43a086ec92e302ec259496f8c4e13b234cc7410d311b7e21f84dc8d131c9434442e783960b9a317c62f0dbe112a4b6c0ad0796029233ac7310ce91cae31b872a92d70b44079444f8742113c1d3466d8c6a19b24b4c2450ae9259e11581af037925960318175084a02ba0dcc1af0371258e05d801292c3198c37b872892bf018c2128179048202ba328c6510dee1c5a4adc41902ea256a4aec7250d39256e04480ac926f194449b836092b318d43284957817a2556137826d060209624a9c68b0c9125461d183e7074d253e04480a8929b1bcc389c7150e251a3e319868e8d171d04345494982e625224a5c1731239252615b80f2928f02a41f8856e928b0d142ee49438e461bc24a0c7330e6a1c8249fc30303991c6631b8718927b0c3c137493b84f218d435049398e46193249bc6350d5d24d6473865c922f245c345493389ba24c635786f58dee1bd2391c7250e4524be05283ed015d24b61b180f5922e1a62075c0f508a603aa334c8ff0cd124ae0ba80f292530e2400949278d161d04386492582de1094277492384860702490c3430501247e16580f2923b121c16780f29237193c38a86ac9217009c04a890b0c7124661ca84830739245e3a086a6922b1aa4489c7350d2924462c485ae921f02741f286490e821b3a486c67112171d0432443db812a0f6c04f490989b623dc04e49078c6e1be2482c6090ad5240e38a864e920308b42b741d1840207441b086878d0e23fe39a86a891fb19fc47dc7250d5523e604e84dd11ef193c38a86f291eb18d437a88f389ae0f5c26e48f18d560d92477c56907a523b635f88eb8e4a1932474c7250cfd239e39a86688e7f1d0439f48e58cbe1c9437848e38de2238639286be83a30bb40e381d091bf08dc0c8806103b5) (q (ReplayFast.packedGroup 6 0x12c41e94b4b969603ca48ec91d1697000c0774b4982ae045a554c1bf04520dc45544b439686186422885aa968f0e1c0228012968b185c4bb4b43859a25e25a0c587167f166c30385a8967b085c1bf84931405242603d84b912110dde0ab837680f304ec03c41d9839a076259cc14d16712cee0b884b2967300dc04e4a61938e1712480c55d12010f7e1fe8443088e0e6c1ee83df14c12cde179825c966b08e458e4b3382a2180c5894b318bfa2c224dbc4c70902139a130c9b704c12cbe25b84da95c7162c5714b2d863609ba595c2d115362ca622f80f0960f05dc5834b2781fa0482592c14515e9048e07e81229647126426e4b218de219340a68af9013d134e25b85e709a52c7e24a84d8930f108c4c3461d8a62187458ec57507d615b258dc53503b52c1e24082cf0c4a2c1c48e4b19892e051c5774b17833a0c52343c1610d0d07ee1a681fa962b25743784a65848e2992589c49309b92c460ba848101e513262648a0c961f033c4b5469d82c21a7226bc4bb026e135a586c5a909f224a2585c47f15b524a603189289613053c26e4b0788be16c2582c19f1607162c27d4a2b9456037a580c58b04dd2bfe0de81c3057a06ca50bc19f142d2bf60b98afb807a02ba4dbc9b701c925f6243897c95f30edc1df84dc95ef064c0ed4a87890e2a1a515c9850cc91ade1c48a2a87070e0c35b86d095eb0bf41b2430588fe2972089c30501fa01a40894af381a20ac2578c32d0b2609ca045c08b068e0492577c4670bfe1372576ca7b14f92bae21382470a66289a4edc9db07352ba633080dc8cff19fc0db493d9336170a0cdc19b12791946328856695cf090c4f749a39346025a4a1c9430b4d2b961a0856295c70c6c2e542df85be03fa036c53f046a064c0364ae1859a070a56fc627047a14d4214c4290ae92b7609483c695b718842d949bd937a039256cc47f0c4228042628ad78ad608cc2b14ad58b420d3c2ee44c5898a18442764ad385d214ec25386170b952b1617e8ac489d7108c253861b09d523b6476809e95a315fc3174acf81ca2b36248857f14bd29a62118a68959711fc1ce4ac98b3e1182563c47f0c4a0ae44f34a69848629a2562c4a3021929a62998a68958702c40864507835a0324195863b0a0e09e2560c533047215d247ec8fd06b92afe2b5822d098a158a55ec2e906420de255dc2430ae92ae61df8098956f01cc31c49898586262255ac46d09dd2ace27e856695630b2c53a48e388ca238a557c2fd02192ab616889f6955707f42f08574955329340d94aa78c0a087c4f0496b890e25aa192c68f0de5074619281d0954b12542c0872c9547120c2cd860b0b5213d42ba4a9588be2a5453d4aa18892005c06f4a9f818e02dc06f4a9d832e162c29884fa9407015c2948a0295370b442d74a99830a06da374c5870dd1296e52d809e952f29ec0784a9589ee16ba549c4dd0de218c439184ff15152a460c98314951f1624546c59f0b552a2e07284490b4d2a261bf84ee91c7137447184ee950f166c2d44a85848e289a541c197142d2a0622885b291db23b42774a7f816a297c4924a099412043252fc62f0cb9270e2378924931711fc3a04925816a03923a0c2cd0c4a16c2398c42512491cbe26e88f7012d1cb631789c28e4b262c1d34715858a03aa385c42b00820e7a381c13301391c06214839c89df14041cd44eb89d613ba216c42d07411bfe0a88219013d1bf631880e48df707f414281c28dd7120c1d146e98c2a16ca370c45108b60e8a352c5a10bb919e635286788c8f1a9432346598d4a1962342c6a50d091ae637586b88c8b1bac32246438dd6190a36ec6eb0dd11b5e38586d68d6f1c2c35b46d58e621b521d5c73107551b4e398872e8d9f1cb436946c58e5a1b3a320c72d0c81199e39686668cab1cb432a46938e5a1a4a359c6b30d890f0e35983c287cb1c541f2463b8e4a18ea361c7410d8518e63a0863889e71c0c27946db8e0213ca36bc6ff09e51b5637e84f28da71bec279444b8dc2112a21bc6dd086d1b4636d84368d9f1b5c21b43e58da60f92366c6d107c91b1636a83e48d871b3c1f243c38d9a0f0a1d5c6c50755190636183aa804f1904013463b8c76009a52ec2b30df107d611381f4943b031452f49eb844229724bdc40d13d5251e1d6897a9257166c50e441b8836251a492c16f1249245e14d8916809301244954a77809a29da0c7c235031d06e615a81b88607088c181448b82ea122a29bc4230a6d27e60b389f8941f034450740cd82ba03324afc03f12bd244616389108b7315ec2dc45998af216623b0c4350ec129f624280f293c3278426e4a7b88a611741d14a7981ca197e32f809c92c325840724a77890a295a4a0c9410b8529d611a8a5c861f161c458406d862601b40ed418f831e0c3c0ed433b80ea268213fc281067609fa539c2cb01d600342438a57038629c60df8229036529ae53683ae86db0ebc5358425090225ec0678a2d06da03ca537c0cf01d901e603c809a94db1214527498d80c62632535c42500c602ba534c6270ae9299e18880bf022d29963118572832b0b040ca4a6391ca037a530c09d11ee13520dcc229037112263128489078d297e099807301c6197c04b48eb91d6038a49dc055013d0c0e18181cb03a9029611b80610149122e215848b09cd18f638a863d004d198e49d866294bb) (ReplayFast.packedGroup 6 0x1312612c03d184923d624b814911e924a60cc803f125119f633e8bde9863109c03183d2985f1a5c48b4c2d845a158a615c0b7138930a62fc89e0984f23b421f89e086db00f41b64947807a251a612c0bd033e24a2343c0630d0d040608b811502ae04024dcc9b901c9282e0608a0a95f7109c57d496380d2258a611c72316f130861228c1f807e02ba60ec4250d6d306e115808e941701ac1c48a0a983301ac29f819d03b5305e113808c982b0b241374c138bee2c92608c91b012918b62ee85df0b7618b25f8c3e30139270610089c0968f0b2c12181c2911f1d7444748b98dae22e23c2c7450f090e361c68b46823f04dc08f4aa7881e2a9a1efc43d07bd2a2e2378a8a955b010c55646f780561bda5bfc48118212cce2338b328023010c0084a33880a28ca4f2c2bf13c901e609c807896e70e4c5bf44c981a61322518c02b14612d8e0998b72967b051c5b14b2188122c824aec407167924261fe89088a0f25742834aa58bea2a92501c217140529b60228a6c870b114c1c24bb98e921ea233fc1870cfd2e1e25d8b869657121c595491d890e247250ec02b14392ea621a8bf08e0703245dc46b380561c0a03dc07b0d6507ee0d781fa95e30a4c5784a9588a62a524e7c0d31751187e0b8861e923300fc4e7433d88262462091c33d024526de0af89b6956314c439a497d857e25f2548c235152112360268ab0814b00fc0524049891a01223aec4350eb91d1621a87448eab10d43aa46d7886a1b5a3a8c4350ea11d9621a87648ebf10d43af42518afa0942608c3ad019e057c0768b85136e02ec30d84b284e7121402280ec81eb0d8c07a827294d712144e8804516ce0e545354c0f8a1e2202606c9cb0155302e153814101b5302652f80e4980f05242fe84a305fa1abc354866d13362b1422485c8823f12ec26b80c5023d3016166804314e90c2602182d101d5096612a830904b1300e121861c980317d45914bff80561bcc37889030c6228bc04b49058a6224125fec3610d5a1aa4481899b14b60ecc2e445938bd6164c2d34a9788ce2a5a3a4c4350e912cce301815112622a5e2048b328023070c008800d152d2fee2098395070e0e825fcc80317ef10d43a74bf582a213625f9c7690ed62cfc5f8c4f10b0e1da25f7c59b0ed52fb62f085f30bfa1dac5f2876897d7143c3684be98a261b423aec4f10eb91d16278874497ab2f54330493f927e16ca5f1c2b717c50a8e14282a305420a2445d87a917c6218a5f3c2a101c92f962c38a8684ff167c15c827e8eaf13c414282a305420a243b387490eae2f8e31189e4932b0cc41b189950ba52e4e2ac86130ae529062408b92926f18845204079841201e4197893697c315745ed4bdf8536140c0db41938a6a27dc0c9823912022f7615d81b303792f6e29a82270add2f6629886150ae92f5e344862111692f5636084ee83a7074c1b24bd38ab215ca5e8c2d1038519fe14d82f3041e19fa5e7c69904e51d9627887568daf13c43b246d18dae1b425e6c32f06b51d4627887508e9313c43a4484d909a1d56278875490fb21f4278875a916b14cc4b44763916a13c43b14bcb83fe2f260c381b6978f06945dfcbbf04ed2d5e19e8b568c9f193c59c4bc585ee17ec1b2443388661ab25ddc62117752f0e194820913312f0619685f313312efe31a86a0847708ec4974bbd8a6a13ea5ddc9bf02be12342764bb980fe06a431c4bb7834a0a3c13c4bb58bc22c725d9c2e504ad2ec61b2891504bd28ce48186c114652ebe31c865a975b14d4500470380e61c0a5d5c14d09a92ea62d08351050109b60cb826c974f2dec3764ba5832e16241364ba38d560d6a5d0c16112db09044b644c98b420d4426482830bb2049c0ac8b9f85ca03fa219c903013910c621983ad0861187e30f84ab09d12e4e2618b9281df0b3c0bb848d01dd2d6610b8b5892df26fc4b74b9d899a11820e5c1db03ae072c18f4571848e15c25cdc95d04e92e660ba868917092e5e1dc839a9687161c1668b428e9f1d3c27887fe972b132c2ac860b17012e4e313841709d92e3e2ae8b8e939f08dc4e7475f89e21d7a518c9af12b228c25c8c41316cb0e542418b6512312e3e11886270ae52e363108b8b8b5213d42b54701870e1c02564c47f15912e262d5893f89ea2c720c8c191046a24fa5c3c5f30666277a4f7c60b0ab627ba5c2c4c3090213b21d1c485008a0e8a2b8c9cb0ae12e0e261847f02de10642764b3b89da2cec2724b818b3617725bfc4fd0a062df631d86cc968f0ff4232849714221bcc27e83e48f2f06745a34747890625420f1c79709e21d1a0e4c1e103c608040e442db8afa15ec16d4b7b8aa212dc3614b7989fe169a5bbc60b0b36278e16889e296eb038c21e80da96e70314015890a8d670ff425c86b296e30cc42a981e096df052c06d843d13652db61c981ab010618e2553c14d0c0a2a9c10f8b0907822dae379871315652da622380e496930c445a44b67873a2d9600383a4964f054c5934b63893601544f0411382ae044a5b0c4b508c12d7e47b88f2813f101402b809e92e708d44b94b2388122c8a19fc5d70bba0cfc2de4b5d92ba19325adc235032206ea491c923000a286a5acc05301352d5e0ab8b268247055c0914b5581d603440c0848101e12d4e23884da96a317b42d341fb845a07ea531ca6316112d3e2bf872c969b))) (q (q (ReplayFast.packedGroup 6 0x146410d4549886a213c5798864843710d43bf803d0a9207f410d8c990ff1152601e84351126121c66b87f903320b445e881bf18ba08dc11581a10fba2054417832f00fe14a42a481e1124e2aca66bc43519ab14344494cd385360a3c4238af310b9334628687f8982b116421a8c15199f145428588cc8e2b02f438a4cc989262bba60ac459086a331c5f9c8930a12225a587c58916030c6413749f9817605ac184431b86362c0249dc145127511664fc8cc7075e21f445c888f0a2a1d9c2438ccd09e21164561c5fb0be22fca22cc4f1090e223c01788b9012214643a7819900860b445e881bf161e10c43b18ac30e9602ec4be89810366116422e81e903ce0fca561c151008615ec2bb821f0936015464a864b11ce266c6528ba9165630545614b0f85a2010c0cc857b0aee13c4243821f168a2c3c3b4864b0a4a266c65285c3094a0ba417b874b0eaa02ec51e4b0f992a28243a5874d02d62c3a51fc293053e1d945798754941304e451f49f99992331c43e88b90ec61e144478605007a14643a781990a2a1d9c24382d117a206fc11b822b036603442cf8a5712fa27e454d8129016215fc66684f10af61d445d4874b0a520be402c849914121702666c50b0da127360a489cc99970a6c147875519961d9260ac2e905ea1d540cf80bd1829332e05e897c999312041d784c3198e22e43c2888f02ea2e6434484e70a321d3c66489718c2e25c41844cc98a2a1d9e45d84f10ecd331e1d78cc5870e0114661c48512a1122e24588d30c0a221265fc12902a2051c09d87bf197e1f6a660c129029204f43b78771197f02ec0678272997b067411e83131635255e0cf858912ad32ee02381c297cf02dc5f3444b8b0a02dc2254ab78056031455b4aaf893e052c05a89ad80aa2aba224c44901c910ae21589ac992f171c2e2857f192d32e60858a470211019e0ce831300ce2c6a65bc4750b4d32d60e1828518d132ce00e8096948b04dc5224bdb8aba104c5ed4cb18b4e28c43944caf80ae27825cbc023172d32b62988b049263053c63e82f9126132ae0338a90995315ec2bb84991912271c6524ca7964218c447089b3003a008c519839b0de60ee45844c9188ea32442d34ca58a4a1702216c041070e10b25c7c417171d0eee1dd839a994717f42f98809191e202a650c03d0332091415d81bd12b606ca194c329140d32560a28c94993f086c10e877c993b01143a34c9b8e2e2aca64cc19917a102ae3138179048e02ac1f8857297a718445e9412d80e604b44854c978a4613ea06fc0df126b24d40864c9580aa296a532c089123127764e58a6486df090c0cc803f17e20dbc0de82b50aba06ca1b7c243033200fc4e58bf1037a15cc15a836f036608be11789dc8bb7183c2ed4c93810e029a648c7231641323e2ac8904991b1f943e689ab810e26aa645c9cb0d3932262fc8b22990f066401f8ae0990b0b346264b6b8bf22dac5914c838fba021c60648418aba2102640c55d0ae52ef60ce8bbc98ff08ac0d981be98fb050c4e6459d8c0e16742d54c7b881e087c04d4c1198220d9263cc057104531de03b821f01392616234814f0c9a194c318890701ca110c58443e388d22dd463a866507c6261263acbaf16e931ce29d853311a931c622380dc98df30d444c4c6d98d6110c21f8bd498d70fdc23488f311c61bf637884470df931a6378863100562ffc0728a4780a2291a4d6c0411359319e109805c98cb143c631c50911292c4656d87a1055a1fda56dc2ab0552078a245c6030bfe220a03ec3ff00f90f360698920873f01141cf404b82ea10940258a7d08b2117424583cd073d292620e8423808a26b21e8c38908fe108c619862115b614cc50a856b0aea13e42cd845b08ae158c5b384e50466013c1e884a91491261e240838900c630942128c1d007a05d42c68b1101d6116400684e7079e13ea034c069130d318623e8041149d317e48d89c0985b108c3108533142a15ac2ba859b1859013602681be93af084c4eb4c5d819e056c5a54c5b96f6316637684d8968f2dec35d468782ba033c48e42df86a217140d785b50ac2177a0e0c19900862d1a066c03d02e6090434381c103660d0c066837305be09f262bc9ff03650e762c4838909060e7262ac4830b5d314e1c48c4298a30c44627c0bf04dd0e7650b85af07920e72626c24113f50b862cf86231246090c5738a4d035e158c229844d068a09f42ec837505c2095a625c70d1565312629984fa87bf188c2d54039807211cc31888e107be0392227c047089d27464e8804713752fc612289fb833227ea581c6f512b22fc426c407d841a01f404e4695865e1a541b04197832e2c0a5eac14f07ee2f521cec45b0739311e2ce860b0b5526360b9803d13193116046812498870104210844e9883119c3964af78a762c122a0c5410712067439a406580ca08dc29f8af6987f033c4fc41ef80d608fc57d40a5846e00fc05281d7037a07bc57f4ac188462b0201bc03708ea26ca133c53f047214dc58d84fb04ce163261ec19d09f52f565ea80e498771ac41b24c39898e2eea4bfc03d02ce27e4067897e986f111448b4c358712066455849338bfa12544998364986714cc1c48a168223018c2138c210a660e2449483d302220302076c481095205ac05d84e708b203b247dc36511f6037a52ac04714a910be240842f02ea) (ReplayFast.packedGroup 6 0xdfc235802f01f2143c5fc88c10332010c2498a970c061bcc377897b12061b044cd8839073608b400f81c3013a025c162821300a201541e08851103e2c6c3e58583192503e6017846b06fe04a400783af082e057c0b5850f09e62fe43f187cb0d0a010c0c980730942015440f809713460be4324864b0c9a148c295868b11ce238448088cf02160e6c41c861b01f20094197856b0a860722037c4710cd225744a88129001e29ac3fc8199008601bc4488a970de6240c12c828513ee070c40a81fd00ae296a12cca970de21c8c3018467008606644498b790afe160c42380bd058a09bc0e182e903fa2cca037c95d001e29ac3fc8043033211c4334809112a204a41d7841702be05ac0c987c1102a01bc250805504260be464a864b0ca6239c08680b1088e02e400983c3108e13dc29582c504da09bc44c8b5504b119a64ae89510252003c53583af08e219a444088930f122fe41bf846b139600f40ba816712ee064c46087cb1202207c24986030a4601644e9466994d619a44fcc50f10ed19a6535850f0efe1fe40ad828517e1056e0948a6b0efe1fe44e5803d02ea056c0b38bf1032622443ee87c1058a0aec40a84930c06211c42e82f300b202e433443bd877a296a4a8c00f14d60ebc23889f912a2308c440889317f20dfc235802f0332010c38a8851053e160c53988c10926054454b86030de61bbc396897b12061b044cd80b910720e6c3e5822d003e027404b821300a20f0440f853503b6324e174831d0b92233a539c0430e2a214420b84c30902139c5c2861b16fe064c24885e1119e1f8c539881e98470ebc007847113f225442878b2a980b010c38a4b2b94d621dc3fc80430e2a211c14f85831656224454b84670c062f7661186f0965729ac0218715108e105c261848109ce2e1430d8b7f032612442f088990fba2054539c2f70272084c29589a693f3003c1d7895d13f21e245fc85ad12ed27e653589f914df143c3bf49f994d616b44bb89ad8a1e1fe24bbc03d033209145ee8bf092bb003c4a8ca6b0a221cbe28d88928b5b08cc0448c0c8937017c64987dc88e3003c5358beb111d08ee23887628093018411d400f80920ebc00786d70936234c24382cf0b5a20142eac199008627e22d6c8cb0936234c22c85131129126e4658cc501d7143c44a400f80920ebc4ae843509e215dc2bd800f025205dc0b9815d02d21d8c3c2874d0e9601cc02a849b01d61d9c24382cf08b2223c01780970c92192c39f899b0baa16b42fc8ca48b5b13c421a8ba90ed218642d645d58af615e427884350b3e2fbc3b285ef09760cdc2ea40eb886a003c0bb876309e205a43a5849b02e61e1402a815d0e9a01cc09485ff0a2e2fdc075888f005e11c439740eb808612141c38950801f10d40078767193a116428c888e801f10d428b8bf70596010c075800f19861454447495d809226b44bb802f14de2cac539812902ee142c45b88cd17f22304602895d103d29ce4d6850b119a29cc5fc4cc7859e0b2c4034c9d8e9e1d9c539c04314e50c56006800910120c543f640ef8c4a03ba4bbca6f12ee3056021803d0ee525de0248a6f135a2cac4bb8173124d25de4bb877314e61e324bbc9ad075e25dc66c4b2b809214544d64aa9801203aa537c0490a3226b64d68cc70ff2066416580430436225c24389f999322aa453940ef859e285422f80ee935b0ebc6628cd492ef090416580eb001224ba22cc38719390e962408395008a10441d2404988b210d466380491102220c21ec50b10ed0c262cd88888093116421a8cc700920c24465889506fe00bc61f88d3090e337440282d1087a230c249815111c617f42f0897711a910f621a848719ba20140218c9903fa0b4401788cb14de2d14325864d11aa239c470849f151210f44d689f90f9926b60a289ac94df120421a8c9514121f3453787e48613012422c8cc7182a335c5958ce30bc218142fd85f106123364243843505a2278c5a2859b11b9338e017837f086a142c5fc80431932338c460849308ca05444bd895d1072088440f4ce385a2010c243821f086a2d1467188cf0ca6127c29283c300aa27e43e54b2b890e10d43fc82d1165618142fd8309168a2262595cce91126087c6728ab311221c5c0a88959165533a60cc82d1008606fc2438529102a14944f588990366161c2cf8a9a99cf22645a0889a9657010c0cc8c9514b61f0402880bb165613dc0094ce585a2224c243821f168a22642928ab30e2e256464a89f90f81335e28c8cd699c710d464a8a090f9629bc3f14ce18a2a2332537c0bb02d629ba10dc5091125012622c8435198e0ebc10d878b112a01242f08b991186122c2fe85f3090e337e46a8b4111ad012621a8c3f11a6012466e88048093121c1bf803d086a06641688c99037e08ac0d980d10b3e295c4be8049153604a405888c30afe124c232872c99bb10d466dc513119530fe21a8ad18a1e232a10dc459086a331c1d7821b0bc218141848b99124e1dfa184c4351122142c460421b88b2331c60a821b061210d4493c50b0f110c2601e8459198e305410d837f090e10d449383090a162fe4460819905a2124c2328bd1037e317411587e3036604f42cf897d09ba2a6c0588ad10ddd1a2621a87b7187e1f52184c487075e130c0ba8b990d12185c27384b301760c2466cc50b17f1249e22c8cc7182a)) (q (ReplayFast.packedGroup 6 0x12403c800f00de21f43fb888506fe010c1688aad090e04b43748c99102621fc44381fd045a015c2958493067620b2117c049001e0ebc117895d086e07f4289865911991a962438623127d1a2e3b3881b0c4614d458e443792ba0ebc007822f01ce0124124802f086e23344608487059e28945f186870b36219c3f188d108d7032409d84bb066e243221bc513009108ee235823a819f033c0a98b4a8493012400784370d1607045fc87730492143c663468b886e01e4007806f0efa1fdc0e488848cb3121c31182cf127d16663c2852d0ecd154e3c388c50a5b0b3c12444378092003c117895d09ee0b3c12483258a261e22124c1731396091c01e8aa915f908be024807903ff144c440404980f2003c53583af10ee223c44981c10ff2069c024877f005a039c44881ff112e121c31182cf144a2f8c2d986870b36217427a87dd1136032458e813b09760cdc0fe890c83ff003c5358079026304c443b41cf80a2015c02a8815197a1f0209ec3450d4904c653581c10ff203e6288889281cf05dc520404994d607043fc88931396091c01e817313062bf4055822f1726322c024807107e2017c448882f11361f7440a85730f82124c0ff8553067212ec2f0813103c20c9426c4079801e0ebc1a9806f027a039c0b3802f01f201e41bf812d039e07f410984370926054412488e317f22ab440f42498bc217f458e8531049110de4008aad1039073e007813d01ce0d4c0378167075e03e4096807906fe121c01781cf09260544232801f0de610dc26e8bf90be62ddc468443788ca0544249837f090e238c47685e10be617f402b82490b0e1ba454382d1101509264048aad1049073e1bf880100860b445568c99045a1ba440e8837118e015c03a849f0a562682096c487005e0ebc20b84c31776188449b83e713ca12ac5ec8b4503fa0b445fc87d50fe61edc1c881ad019201540964079801e0ebc1a9806f027a039c07c848702ce00bc06a86d1086e1d3c1c886590332010c1688aad16ee326408581bf0dd2206c45f81fd045a21340d081b3117a0f9c02b85e9106a0bcc1388a570ec601d403c80cb0252242a07cc167005e1d9c466880706fe073c462849302a2119447184ef0bc217f447088d90c9a14c459a8b1d01f2208a0e7c043119a0dfc017841716fe064c3f38823027201cc1098057013e23b4324864b09fa140c21c868b0d92148c480883d065e07820b3ca6b111e225c3fc84870332010c1688aad16ee326408581bf0dd2205444d81fd045a211c0d9889900ae0bec29585e9105e295c2c2833102522ff2073c13d06a601bc00783a9005a08640b380e706fe13dc0e7824909260544232801f0d3e1bcc50884dd0bc217cc4f285130db61b5436e871b09821664433832b01922eda00fc9030d8228d400f839a8493144c46041cf836a02442b283af082e130c310893703a60f9c248816b0b7e14c45ec856b0aba09240e785130d9e20e43e5870700ea015429689a089ef144c46640e782ce04f4016835300de003c53583af112e121c0738005000e2ac444c849f07ce224427b828505360a3c42386f910b913de2fe8151043213dc40a8535177a285c2bf86ff108d13de2fe815100ae13dc4ea43e79082074a073c48714d6224c10c802d19a6039c448841716fe18843ee89e500e6282442e85070c99039e53580e70bc217cc2fe889b17ca2262073c151092629ac0858847090e334c4498219005a096440a853512a60f9c1f480e711361b2c4178227163a185444c85850dff0bdc4d38365078213de35689030dfd039e29a819d14d6042c42384870b36182c54384610b622c7427b8587019e039c113801311321f74417805105ee01e24a9c8930592226c3658be1105d1b2e0d38219005a01d451a868992a62dc212cc1510432015c1798a590dfd074e20b86211709059e0078a6b17d2223a09ec35300de09640e98c15001e074c4a8813d0ee61e340cc82d1155a2ddc243810b193206fc37487750f221de40fe822d03661e3c17985e90eee295c24f85850a560cc409489e90b9104f600783af139604f4119855d0112256c2d68573015204a40b385e100a20024344848702160b2464c8bd912fa15bc3f8880b10021edc40487f30a460bd46038a048d130dfc40388c50f9e24042498465139a148c365413d801e272c1bf83af12ee1fbc5fc8807090e09b416480611002202c3f6849308ca17cc10089a311c6052409e8688934717cc0d58015002e2dc45c386910d121bd44e6495194d6225c3bf87f9039300f40e441d3801e0ebc20d803512a21e2446689cb007a121c136810b05920184460885111a2207c14d85f3041e061c17988fd03a620e247ec2f3041e0a6c0d18bcb066223f24a8c3af001e144c20d4841882e130c0b584b3126d1a162ac88408cd30dfc462849311c611c62f985fd11b6323c46c441b94d6224c44b877f090e272c01e80610216334c40a8847041e0bcc0c3826d11220b2444d85f3078620bc0e9c2330aba02242d6856f015204a4291805103a50f0e0d3833106ba1ab4340868f17be00545b842c98b3615643058b8a84db18845cc425980de003c535888f0f0a1d9c01e8be90e9e07261228c988217121c2c480bd05922ca42d740618a6a08fc030841a80df003c535806f13f2220207cc1fd013d01be238866912ba2544094800f00de) (ReplayFast.packedGroup 6 0x6f440a84ff0cfe11ac100882f0092259c028805f10ba1f0406380b505f2037a235c2ab08d60d9415782f3108d11ae155889310ba06cc2ca89010cfe14c41b282fb113100de00783af072a2fec2168029008e2b6c23586d50bda1c0c460878917f2102454b8219130a1bc459c8631003a00da381c5ed083613fc28888010ee62a5c37886ff8c621c8c54545ed882617dc30185ed118e323c46446d58da214443a7446b8f5a0d7e28881e28667105c1de87a3111e224c1af877f029613fc28887f90d4a0ccc15588930cfe105c1b2836308d6205429a823912022f4c417833111351a9610482130d2b20bc5f088148cb3031c4d4435f85560ef4449841709fe14443fc8199007e09140308bd3102a226c23585ed0cb20d7c33fc46f0d5e1aac4d7872315162a845bc4659825204d4641435f86ca0d7c100832d105e259c42e446b85f60bcc17c8899108e1f04298861b09562b8a1dec47d072a1c021cfc00f041601e41cf83bd08d6232c46087ad0f121804234814d080e3324155802b043e1bc44c28631145e28d2235c387086e142428887af11861e2c402846f0836102454b8199008e31a221bc2ab01cd106e0a5814f0f0d0ef645c83a58a121b421cfc3af06770e1c1ca804113260e82105c079075e04c623e839508222d9a073c5090f5d01e6631889280df0854105881514ca20ba007c3af001e0fd419d806f00f210d43ae84010ec501e60378079075e003c1fa833b01ce04c41cf84050802154c43f439f912221dc44b84090a5a1dfa098c3b7076a04c420284010f0e2304462803d02160184427881d073e0724400439f806a069c33f413187ea0cec448840908362542073c06f00f2003c1d780e70262100443f88c1038209b6288880082630fd419d813082cf070415840e780de003c073840102b7143c46040e780de01e41d7800f07ea0cec447889108121dfc07387f917e225dc142815b0b5903d61198c8081cf0ebc00783f5067603e2037c079075e003c1fa833b01ce10d43ae84050e8a09b43b3806f01ea2fda073c167001e039c2028481075e01e41cf87890f1a0f9c37482d10a261dca1cfc16701ce0ebc03c826d02ea23342d6897702d7144c403416781ce003c202816702d6074e287878882d7039c1d7807902ea16b44bb850f17f1059e28d80e7875e01e4073800f07ea0cec43b839f0efe074c0b3816b066717dc2f681939132323c44d416b875e01e4073800f07ea0cec43b81d30ff2010c0c98815073e1dfc449888f02ce2cac0b587c105f22dfc3ee8073042604a424084c3076e0ed419984e5096614c4480856b105e150c0d586948667184430d889b11320ccc2c08bfc83a70ebc00783f506760e7c3bf807901ce21dc449848101f2225c164862103a60f9c44d81290a621b2c2b5855d105d0e7e1d78079001e0fd419d889304da05d444b85ad12ee0ac628887f880f30ebc00783f5067601e421a82b10636100c20088c285630ebc0078079086a0fd4261848105620e7c20184050f1620140ba8b9909ce30fc4b888d2873f12041d784c3001e01e421a83f50676224c44a87f908161dfc0ba8b9909ce14244b88896867712141c38395073d0c6e44a840711210ac61d7800f00f210d4158840319b50ac61d783a5001e01e421a825d912604b6286889480f322e420384030ec60e9444740498466253a007c00f075e012421a84f10aee01e45fb81c1008621f40968767090e0b445568b77021632645f886e90ea21dac3aa81fd045a1d143b483e700ae0bcc3a985e90a561d8c198815117f904b621a81c110fa010c0cc8a6b0eba15e42bb857d01ea1d14017812d03fa084c0e181bd0ea20a1415d81a10a6a064c3b28b1d082e17843b1823b0b4e054439387290e3e240c37a869915f232cc13b412d94d61d7407a8745005e10d40e0887d033215e42bb84f1025a1d8c11d860302a22cf43a580bb02721bcc3938c010b4e1da4142829f06361d5209cc02f12060ef400f412d94d61d740178043033213c421a841709022dfc0c98a3f0e9a1d4409c8a0912061ab409681c3037e08b43a981b3065e03441ad82b105e61d52096c2bb058a1d943aa832b149503d621a81c110fa010c535875d0af615e42bb84f113962fc44bb8061050a328416289010ea21d8c11d87550a4614c417986030b4e25043b44079801e29ac024875d09e210d41d7803500f221f4073876301ea04b43b38487059e28945f186870d4a2fbc3b2874d03fa11aa124c337019204ec486412d801e01bc02440f594d61d7421a851b0b3101e60078a6b00921d7401a857b0aee13c421a83af00de1d9c24380790e8a0864096876302a22fb407a86e90ed21264117874b0176033c3a68a090c96266c2e282e905f60bdc3a88755033a28f2117cc9505fa1ccc32540f58af213c42be8435050a0afc3b281a501ea0c841968b950ed504b610c84870af213c42be8435075e105c2618bbb0c420f9c164874d13ca1ba43b58a0906661d941428649034a2f3a03cc48714d61d7401a857709e215f421a89cb007a09b403082c91996042c3b187510ed61d545f6820f05e623f40c3825d0ea61a5c2d686ab02520d92037ca6b0a361d72024c00f075e0124124802f045e01bc0e080e70e9e2fe4400839108ca2a2435d850f198e201c3528be30d0e08c43f987d50e061fba037c22f0492)))) (q (q (q (ReplayFast.packedGroup 6 0xa144fd81fd046e2acc294881486f300fc0cc837903fa2bfc4fe8967108e2a7c42e437991262acc1b285230a520ba446f881480df00fc261847f083201bc1bc84710936211c280829d082a0fc2280c4910942139c0b787c0882b11fc449857f0b0a105444c449b807e066416389fd14ba31fa238c5f10bf6339a1f8c47f11260fc444c846b8b0e105630b8b3f149a16a444d885d0b1e06b432c43f1807e14944d382fb05ee20544c8884686f304a40a0813509361f021a4c03700f20972111c62502f213b20cdc41908fe130c0188b8309da1f040b180b5181603143ee4079801e0ebc1c3839500f20cf42098bfb077a10b445d87b10f1a231436a8b67005210240a6846909261144226819b110a04f446d820b04460a8442a834913c2179c65688d886930844103882317b620f2111c469029a2ffc26e85e711b214c430e8b0503fa30ac42a420b80ae015441185ed0f9d066e20484710b2901e61c383af041619fc37f80790daa1ccc42083f507d60fa41f6841508221c0c38d814d08d2124c0cd84830e8e00140018001008e2fe41a384dd04461bbc142899b12f220242928b6b042e08343f687ef06061fd42de85db101616dc65285c70afe1614174826f0fe10d1e2f785f910162d044044223829a00ac26e86f30de22ffc389863100ae01541e08a4501c61fb43db8ab30faa030c0ab8123062607f404581cd03a9066e0a6802b070e201c0cc80470dc2066c14281bf14ea070c41181fd0452015c0d989e10bc217bc4a288da833706640a68c6909ba17842f788db0bba0d2c1a283490fce06cc50e897318f101e61d7820b0cfe1bfc1c3890507ea0fac1f4841108d60fc42418747000a000c000850103360a1414a82a112f212bc111846909260d1c434807910a50d1e018821d068e17842fc898910ad0d1e0a689e1167a13741e086f312061c4c3598ab30fc621445a487ca8447213403c886283370534018893f117211a4249819b09ba17844c48853016e2f9c33089030d02088c0fe8211040e208441d8b17060623542de85e70bb6235a111c8cb034e05340188b390d6606dc4e280750fca061c02a883b10421f341a382230626055c1bc419b80621bc45ff863100ae2f9c4108853058616240cd493f927e17bc2fc850d11a22d04467493f843a0534018850d116e11a42498b2109ba18c437980e31206007459c493786962e02235c3af120a1054235492f8bde17e43c88b410f1d24363078b80920b0ebc5b283f08dff0e1c440888511061d1c023850d0fed19fe1058387075e19fc36a841508221c0c015871b0e6611a42498841154e2fe437f88cc90830e1c46986ff10091cce1c387670dfe1d3a38dc387118a1bfc4004703870e1dcc3c686ff808e1d1a36ac39516ca0ccc403467f870e04c41f884830e8e2d9402083f508d6140433f850d0c0a165445b467f917216542fe85f319bd16562348219054e00c44c28b2116721606318801d16dd1406461850d118111ae3c5850d0f110fc6469850d119908064d7895904022dba105c387001e0ebc3d787b10e8e011c0f1800f0a1a1eb203cc5890b3e315201bc00f075e00dc03c820b0f46223c449887707e211ac44885f51132300c158446b91260ac420b8c03048622645e985e311350fc6237889308d61dfc01581cf07e222442498409029a0e9426e8285055a0a6437987f910ba240c4918097035e01d441743f188d61dfc0e7802b08de224c20b8b8f0c4e20bc0d5807501f21fe46018243157622642b985230a6a127c2c0854307e22054101859516f20a64280885d16c628ec3ee45958e4e1c84481868f133628d40f085c902522af2235c89306de0ac2105c3af08260e541de8b6706661144226820b0b2a04f4235826d0bd62344288880a88d70ebc209839516ce118c199842d077a09b423588b70f122fe42498409029a0ab426e8bff00ae015440f87cb0bdb08f4033446b875e0ef41ca842d08260ccc5fd802916ce118c228844d04da114c28887730e9e10240a68493074a137414282990de61fcc481846b0aba2f6c1f987ed00e2015c04b426d84da23022cac881074314443fb420b875e104c1ca8333001e078c00785110f5904f63098559120a0cfa03cc037041604f403c439f848200fc497413d875e0e7c1d085e10bda22e444188c308de17ac46b84cb0cfe0fac20a878b0b2a0a6409e88688b2b00ac46583870daa201402386e10bba0c841a583450fca21a40628a45035a165433146d58a22232a33fc8cb072a0ccc37f45ed8bfe142446043a1873e0e1c1d786d507ea10541d088b91196220c461878b08de124c0a6802b09ba1bcc48183a5055a0a6440288690332011c65a81b903fa20ec03a8a34874b11bc54943a18bda0a1415683a1074a11bc33f8199008e070c53a81fd0a1223043c4881f092605340158cae8bdb0e1c1d2846f0bda0664023850911821e240a68c6919911b561d7839506661b5446586ff8a22201236ac3af072a0ccc2f6467f8a122fe22f6c5090a2e2fe2235c1b10fde0a044908321068a1f54405811f80fe047a1d0c50911010e7e00787af001e14243d64333870e011c1d04201803a28d201bc00f075e0e7c19980370f46223c44988910556180c0a782010efe00ac54b86f109fe1bfa100c14f0926180c23782ab1126272c07c87f9033200fc1228bf100c2) (ReplayFast.packedGroup 6 0x9041f743f38b160fc60cf8c5087df200464388c4876f213c3e488c5060f067c2c48c5084a7002c1d78253075e00dc183439f83160ebc007800b00f2066c236837f00660d7446582531186100455a86c10cc20e7c3e683b5828624921cfc3af00160dfc236803304a6230c4658401156a1b043308a450fca058402f839f0769094e465803704a50ed6289880486932d0c1a4435d86ba062a1d9c6450ced0de6063863886bb002c1838c8503b20d2628c8bf8863712bc533811706262074412880f0926112a183c00b03b23382178c0c308c1062e005818b03a3249c3c5418b83160742111c5870b3616aa0e8c8830016142c440418b83360ebc007800b00f2062c11185e103a20a14155829d0522234c4298a8f10d1074611188cb08da0dfc01981d1118610040a785f3156a235c36084cb0cc22dd44928a450186031c3e687e510d2021c0aa8a0c84a7143c4694223919600cc0e788c304460aac153829d11a62014429847f0935088e01988cb039e230c0e8cad103a2234a0e7c37f0802073a0e8c8cb08da0dfc01984c308fe106466d8805033200fc24d808910a6208405b82f303a21b0455a83b70766088c0728c090cba161447388d5021a185c5c187cc844704a40a081351919074605b847f0cc2039409484ed09ce185c248844b11a9062e007800b00f2066c66781d90316178430285f10bf6230446888cf08fe166c2c385a8831713cc33c800b080611b41bf83af0a322fe40cc803f04460a1414e8291038621440c58867046e08ac24d881f107211fc29488c10926053c58481d10de621cc319825300b22e9405f87ca8447100c236837f0066088c4608493029e2c24176c6f30de21b04318839b00462dd2111c19908da0dfc261847f0832126c42880b70112207c10a82f3080600cc176839b0d82238433086ad0e220394070835d044604a409a80c306420fbc09287e285db0e2c01180e10cc218c438986ab0445022601f82371232022457f42238a520bcc2b383650a8604d41f980870fc50766285800a839f124c0a788e28337002c08fcccd117101e63d6806f8a161eba01bc4c308fe1064111400b801e0ebc01b80790f46223c44b806f03362244249811f0efe102400588770c46073c0ec828504021fe4121820f963a08165c484f5150108061428295054221740c9884683b3188c0a6846917fe137426a84b503b207f430e88990bce226c0fdc59b0ab20cfa0ecc02b138a23ac05b80c7108e217416181938b12167c1ef400b823e1dfc0a68409092611a400587f90332064c142829d0522211c42e85890b3e311c2d5889b0bc2185426e88990dde241c47386b1155e1f0405f826f060e0c644388815064e275a0c9c00b0ff2047c3bf814d081200ac249846903261a94104821307d60fb441788150a6a2cd42f084dd0de218c45b78a45018e1f740fd885c8327002c3fc811f0efe053420484690dee07642f085fd0be6064c44c889b07d60fa4298859b172a175c59a83210b7620541ad82ed10e107660a68409005611a44c28b210b0228d2005c11f0efe0534204802b08d2224c0d382a70432165437b8a310bc217f42f981930d06226444d83eb07d206dc2c385310b362e542eb81850ada13ec19085bb00160d6c43882e905da205411381d8823f124c23489cb040221dc31189dd048e03d42ac8bd90d3a20bc44d88990fba179c19c811e8403272c2498469029e08043fc819917e200fc12289fd050a0af45ec8aff108e217444c8049016e0bdc063805100be037c3e042019396064c1008205041e1a520c9c5fd0be6064a100c2a71126069c018814f139611a410088990a6218542b580f50ab220bc44d833106c61ab4357868f135e28bc5b84201829e124c234820112660d941da86af134e26bc224420185d20bf417d87c1102a017c0ce823f1635066e01b8079112e01bc447800f0f460ebc20b84c308fe1884276819b0efe080443b824f96761ba41b58bd8840300ac20b847f0592226c310889304021fe4526885d052206b40638597065a09e43388b6e8403105c35284c308fe188427681290592226c44981a70d960a9c417855d171a15ac2c7859f0a62217444c80c7065a17a44cc419b806e01e41d7889700de105c23f82c91136130c31084e509da224c447800f0f4605e45c180f502c621dc259882f0fba14c45ec81ab00fe25a40fe8b710ff21a444d7819a80df00dc03c88971126223c00787a3075e22541a487f9033201bc43b82cd1686313444c877f0a4a102c1008891029a11a42fc8b6b164607f410b820d0de2070c0dd8815105e1a5c0018001060606bc4aa887110ba211c12782f1016e0a2c2c2825e840300dc03c889506921fe444b83af001e1e8c447806f10ee0b34626877f081600ac5a188990a4a127c44984c308fe1d0456386250b1e166c22f885d167626242d9889b035a031c1f688470afe15142f280b70516080406d86610cb61974389869913362acc13c85c903fa0c8417483748403031c44981ad025204cc3ee808b024a20bc1908075041a1a32037c895112601bc3bf802b040222442348493154d080623f8201053a0a444238a5d10b9080623f8471043e052c205802b11260c6c44c85251566080438b431b88fe11ac449406f912a224c037831b112211a4249814f0c0a2c2437986f1120e1c4c31886b106f2)) (q (ReplayFast.packedGroup 6 0x11b407f837f00b200bc202827b0a1623042498519029a2fe45018199103e08d428a88cd16862b8446784af000600042928c890de6007c319820d00aa20e43e58303062604021a4c28511b220243e882a1060e215a13dc0ad050a01e407f800b0a1611ac4668ac710ce0a2c42881d98b12094a0eac1bb04f60dca056c19b001601e423680ff06fe01640178405075e07644658ab50d8223840e986610de619343e680ad1186124c0a68a4517562dd407287e5096a030c00e80b702ae2d5c0458097146a214c0e6805100ae07f40cf831103aa2082056c405005e11b41bf88cb156a074c3e686c10cc2130c0b88ad111a611fc3128ac70c3e02b443488d50922031c22580e110a602c4161819f12a907660cd800b00f211b407f837f00b2101423581d9119a16cc460814d01be32241a488ce8b6711ac0ec88cd0336002c03c846d01fe0dfc02c802f08fe18945638867018e14645fc8b43059a16cc4c488cf0afe214424f80b714be038225dc8c5118e0b3424f844b076d11ae28a800a882b0d0c1a287ea80f3002c007807881ff066c0058059080a003c03c846d01fe0a1420a88cb1102087c0a582ab054e0a741488139119a2fe442888670de616242cf89110b5611fc2f08b131181105603c846d06fe00bc2028ab50d821bcc0e9850f082a11262858882882b0a140a582a7053a0a4428588d30f9a20144298869033216242cf85af032616ac23f88d50bc22c8c461432591b2237443687e906a22e02180c58b0325074e470864d0d82198405a8055027e32cc06e4193817e2cb207fc46d06fe00bc20280ff1196220410f814b031704e43308b6f02c3007401186bf146903fe236837f005e101455a86c111c21984326850f0a16220c469814b16de176c072801d018e1f3405880b7146a21a44298213033e16241598b01104101861a180d302ca0dcc0908301062203fa02cc00b001e0ebc0b080590eda1e14030877d03160a140c987730486074c3c68623041d064e14282ad052a0a843c6877b03261de20c5c16100b20ebc005800f0eda1e14030877d08da0dfc0198789082a1e1c200849315121b0433083b50ede0c943b9818b040910560b08059075e002c007876d0f0a01843be8789082e130c31383250ee6300c59d847f040b143c3c6406180661e24030828505560a74148878d0ef21dec2c4859f161616ac3c385e1039d0186192877308da00cc3c482050f0e106c20081cf00c22a242f085f30bfa1e3436087910f1e19842cd858701c616ac06382bd0ef5081619287730f1200cc20b84c303a61e3423f8621059213b4526879102521dec063859716ea196c34c81ad13610166005800f075e272c02c824706de02ac6458b93082a00cc224837f08da08145fc88010faa202c1c88401092604dc25d89da840b272c2358285055a13dc1238a850c460812334c59f171111ae236837f1396091c5c98c8b0156144c46087e311a2100424981370976037c26a444980161b44289874e882b15143d640599396002c00783af089200cc02c828517e22c44176846b0fee2fe4403829d082a14063f884a18b122c2a235c2a703fd0bb643e82a70e9d016622489cb00160ebc280837f08da0164176846b110223045fc84010926053c0cc803f048a037c26e85e10c0603d457f88cc88d70bb4236837f0066272c287846b110a1fdc43f8bf1048a100424982c717b22a2442288870d82112a235c46d06fe272c20a8199048a11ac462867113fa2f64250814114fe213c2c288c688d7091401f8199139610040a781cf0cd217842354671848a00fc0cc89cb0f92231402f804915fd10564008ca3039d0bb6236837f1396144c44088c10802124c0a780df161217cc2fe88d1191e233a06fc46d00660bb2030c603039d0166224800b0a0211b401989cb075e1054338850f00b222143fb82450b8d0166005846d0066272c1d780df0b8e201c01f865900c21f3c02c882281bf130c4e58245047e201c3f6847f0c4213b42728b830252058c24887b701be1f52338c9cb075e22045fc803f00c2207c32c87cb00b3128405a814105f2016449a85da8cb3017c0b78c208bb705044924415875e130c224800b0a0211b44e5851b082a2204466847f0c42171c27684e5170608fc094816309221f2c40f87e301bf02d417c8059018a037a2e3c4c308fe18845ec84e5170612ca280c00b089200cc4e586d110fa14043b18401029e11cc289874f17e209145f58767057a2f6443188bd018e17f424c80e30b032394584450180161b444e583af0b021d3c0cc803f0a02165628788ba8b0310543684449801e11243d045458a26078a224c00b001e2ee41bf87ad075e11243d5840108ca124c1cf81e30a8a091401f8199139627f45ec8aff0f3a1ecc2d680490b0a17f4094805f0e5a02e43c944498016003c3d689cb075e11240f18199007e14042a2c50f0f611406122862108d703d457f4449801e1eb420ac51300150e7e28987ac82c305840e8800a86bb11fc3128ac70ef62624145877884a711fc31285b283172d0c166878f08960c1c3bc416183160ebc007800b00f2066c236837f00660e7c142825306ba232c46183910802124c1cd86c10cc21bcc0b08c4d1009058614282ad052a0a84469886910a616241f887cd016a050c06e84d50186031425a87e5010e058450c43ef9002) (ReplayFast.packedGroup 6 0x83a0eac20b06fe00bc2028ab5033607540fd88010fee0d640e741fb86fe082c20282a7042221fc409849311c614d45da41d586fe00bc2028ab511c21934360866108da074c04e809f003a037405880b70a261fdc148826a8337238432686c10cc21014017846d03a607f404e809f003a01d406e80b1016e066a04cc28510fa1d8c17682ab053a0a4423981990ece213443185890b3e16ac2f08615117a12644bd8a391069024e0398079001601640178405075e105c2618093171e088c0ea837f08da07ec04c883c83f7002c0ea837f00f208d404941d580f20ebc26184170126088c00585950da1024e1d784c300f2105c00f807300b2002c049816103aa07ec44088cd054e0a44310847f17f2293443341fb88da0dfc142802f080a2ad40e9837303fa07ec1cf8199038600041928885053a084c181439f850a1fdc403829d0a0107ee0fe82a7042207ea1b9c37f005e101455a88e10c9a1b04330846d03a60a14476809d013e014400e807501ba02c405b819b03f60a9c148826b03320c0c192cb0b09ea28020fdc885175a204a0cdc18b054e0a44135822d047220320c5c813044e20b20b0c2ab181d024e142887d05560a743b384a11099007e03980790016016420283af0316066c00f809306fe11b419288c1119a124c0a6862301be284426e84b502c207f430e88cf0bce07ec468416188da0dfc0178405027219840b08b74864b01cc005809308da0dfc00f819b031601e402c802f080a0ebc55a86c111c2074c330864d064a124c0a68a4511c62dd407285e1003a02c404b8a3500a2015c0fe861d163a14d418dc7b90fae055c18d432586fe00bc2028ab508da074c360827b0633144c400427b980612ea049c01f0336062c03980790016016420283af07521b4436c87670ec61b9c239814d012607f4345861d00ae22f45ff8a1d09322c8c50885e70981024e311802f080a144c09c874f0cc2090c16680e31712031c2cf8862803f066c0c5807300f2002c02c802f080a0ebc1d4809306fe11b4105827b01be1b6c44088c10dba124c50884dd0bc217cc2fe84c1119e29142988661163a07f400f427b841611b41bf802f080a2ad436088e103a61984379864d16ea039400e80c7018a02c405b8443013a025c0fe805100ae144c1358199049e284425a83190f7e211413d8812863307f410481cf0bc217cc2fe8b1d0d0a14c4192424f8f92213c13d881c8417052c0a6887e8127066c0c5807300f2002c02c802f080a0ebc368887d0ece1d8c1c8814b17d211cc3a781990416084c40d8535166a178430a88bd16461bcc5ff80931465082e239814b005e101409c86610de6038c00e809d0c9a23841cd837d07722ac458485fd1179066e0c5807300f2002c02c802f080a0ebc20b84c303362e3c11188bb107a0dfc236809981322ad4466409980ea082c47081d30c9a1f3c04c81fd0406019c41142238c4e11fc12784ec83370ebc2618079082e062c039800b00b200bc20281d5033622dc44088cd08da188423f822309da04e433085db16ea1f2c06281590fc5066e02c807900e6062c1d7841709860754005802f080a066c1bf846d156a1b0447081d30cc219345ba80e5003a031c05880b7012e0274028805703fa144c13581990606188423f8a01149a14d440843038f9e2154411827b86322c6a135c8070f6e1fcc3f887ed033e0acc58741d58252052c4428621131d066e0058391075e01e420b818b00e60164017887d0ece188423f82c9117e2fa43a78a4d10c606b4063832d0b2e09e434f863d00ea20d42ae822d0ae5062e03980790016016420283af08ee062c0cd837f04d6143c460814d01be30044678c0303a909ae005819b06fe062c03c823580b20ebc20b8b8f0c4e143c41c80750a362fe46018abb119e148c29a849f103e015c10189a0831701cc0058059080a066c1bf818b0a1e2204460814b01be2a5a0c5c00b03360dfc039847700f201640178405075e105c28788810296062c111c209042620e45f0881e83ab146c5fc419b97d6002a0b8c6230b12262422883de81b3143c0054073801e01cc3d0800b00f20ebc06c87b10c460e7c0f180ff84860b3410740d98016003c05640738016003c5dc837f0f5a01e402c802f080a01cc14280d90f56124c0a888e30bc217cc30185fd0f6a1ec411187b281b30a1405687b10c422c2c50a85890b3e1e74143879e80e7002c0078bb906fe1eb403c8059005e10141d780730f561194249815109de238c47085e10bfa19343d98531163a07f4289809f03c62cd43cc4073801e0ebc005805900f202b43d8841708fe0b243da84c30c4213b43d68391005e13fc281851303c629343cf832d01b21e4c0ac879500e6032431e869f04f10366007800b0f5a144c0f18503075e01e420b847f05921ed4261862109ca01640178405020612cc2988bd9120207f43cd893b00ea1a22056c50f0f5901e60058059005e10140cd837f01fe01e423680ad050a08d44658ab50d7a1b0447081d30de619343e680d91186124c0b888d3060e214c150844b100a2d0c46a4171829a0a141528c0110a60fcc46a40d9850a03644698ac710d20a2c0ec885281b305c414282ad054a0a64402885310d206641f880bf062215fc2c5826b11aa127c31780d904f607f40ea427b8d6602743f28071147508d60cd800b00f2))) (q (q (ReplayFast.packedGroup 6 0x1ce448186b314b61d3402b80550ea21d2c1898123020100960a6840b0af215dc278843508ea32442d38ca9043a085c394876917ee1d4437a8cab18fa1d2a011c00f000e1d2421a857b0aee13c41d7875b004a1d14015814b00e6223c20280f50ec611cc011828505560a7414882ed0ece1d543b281990b12167c2d585e100fe1b5c30a876909322c8c37986ef0272266c1ab85c480ff13c421a821f19522cf43b481930e95008e2398405029600ac2bd85790aee13c421a80fd0dae008c2f086030be617f43b3876b17de1da45d48559172a132c2d585310ada175c19081fd0b7604e437b87590cc20d6c17589b30eaa031c049402388e6008c202814b00fe169c3b487670a6218542c38b1d03fa04e437b86f306ca2c2417484910b9503f62398405029600ac10f8605194d03d600380250e8a10d4039888f080a003c3a484f10eb6052c01585790aee15f41d784c3022a03f436b841701ea1d9c23f862105921394276876b026a045c2f48ba90ed216a4255859f0e961d9464a80c7065a192434c8274826b07f41098a010a6a1d4208bc4f1086a045c3a681590e9612cc64a8587120616a4356859f06c60cb43b2411792ea282207ac4770046169c5a885f701e9008e0a5802b0e4e1ca44d789b3003a008c5194115886a13c43ad82ab053a0a443b38755060a1d9207ec745086a223c3a485150ece11fc06c847f043e10140a5857909e215f421a851917ee03f45d48769167e185c3b58a4d0eca031c196892d04e903f610f857b0aee13c421a80fd0e96045435686a91206266c52d83bf194904560cc8bc506ca1d541748589058e313a07ec4a5045d01ce0038435001e1d240128745005613c43ad85790aee0ebc1c3839502621d8c07e80730dae0cf420987670666180c5fb8219192103f615582a70e6501ce0038435075e003c3a480250e8a04c43b184f10eb6181410f8409070e052c015857b0af215dc64887670e66120c3a38005000600040398587167e13ec3b5853d0ea2015c12c8a5b0eaa240c356836506c60ba4196826f01270acc3b240738eb6181410f84090ed212bc2928499045e269c3a582e905de045408b875901fa060a012c007086a13c43ad800f0e9215ec2bb83af0676223c0398767004a0a1414e829105da1d543b2819917e200fc2c4849b13fa167c4b386d708c611fc0fe82370b561d4c20187630ea2178429480930ed2064c2ce874b0ed627342a6894c812712646528079938e2c22012c007086a0ebc007874900e61d9c2bd85790aee13c42be80790ec611cc20080930dae181428c807f17ee1da40cc803f004a1d4411b853d15fe06f446f896703420c743b2874b018e09dc58a89cc804b14645fb803f033213c421a85770af6181403f876917521004239814f006615e42be821512621d2c02f81350d82058c1cd80250046038c32d86310d321aac13b83650eca0bcc15e81930ea9058e0a7837d0772004c58480b10c6d04d60a786610d5a1bcc0728a4506ca2c24058874d05d212440aa81168127272c04985f30bfa03d63b58c8f0ed1024e0a7807f0ed214c430a8bd90ad603d40fe85430ab21d4c4ca876a80ff1004239814f0066126458486f30de21bbc36086311336038c2e08023077501e60078749086a00cc27883af0986106423f80930dae18842e382c901ea2e0c27684e503fa09143b587530e9604a40b184b317ee068c198874d0a621ba403f856b00f2150c4cf409388fe10642bd857709e215f421a851917ee066401f849b01121d543a88529042a0bcc04980d906ca1aac35486971336097c2e180b30ed21d2c30b8b8281b313c421a8ac2812704a40a081350e9626ac3a64079818a15e4330869f01b602cc3aa82b30eca0cac5db4073806615e42bb8435055611dc0398763029e100430185a70e4e1ca436089af0dea038c5cb8b0880e7145436b89cb08ee0aac01985790aee13c42be84350a362fdc0cc8bf1007e091432c81bd17a61d2c0d0876b02822d44394871f135e1a640728af101661d94157875480b30b0c183401f872a10b2005c38700821d1a003c3af0016016403c8073003e0a14049800701b2073c121819b119a188c0b88b8910a2167c14588668337073c00f828500f20ebc005805900e6024c00382430332070c00080031246068460180d9033611b41bf802f080a0e4455a86bd0d761b040e98ab704f6124c0a688e30bc22c7429185350d92015c18d41cf81b2066c1d7800b00b201e4039801f0126001c14281cf119a2fe40b882a110a1073e236837f050a00bc2028ab50d8223840e9864d039e124c0a681d50a26201c0b8861d0fe2112c1a441d5805e10140fe8231047a027404f80751019073e14283b70542200206cc0730016066c236837f075e016403c801f0126001c1428405055a0a6406c88c117f2219c0a68c030486248c0d788cf1072300455286f3016a04e43e5820300ce207a0cdc3af0016016403c8073003e024c00382850da2143c3b3862302e22134151828b0e9e218c04cc2430cd1001e2b2809902c2001c36788810e0a0a9c28f400788da0dfc1058285005e101455a86c111c2074c330819b03aa06640e18001000e07ec0e7887f110a124c4718ab10bc2221c5c485e70611073e14e83590426073c12741fb8c9a11b40178405013a027c00e80dd016e0c0c1278b210bc2) (ReplayFast.packedGroup 6 0x28c4350889f0a0613fc04f88a10016228c06382791782017e1908b95114d015e003875f075e0f54363889f00c21e9443c8099111601243c085130ff6052c00588a3013e228423680330c4211fc20b82c9114e293442f8291035a031c19685970cc6038a024c0070ebe002c4518879013e228403087a5075e0f543638099111611b401989cb010e227403987fb033200fc5f8824501120a1457f881700ae16b402f804880e7001c3af809900e5021e003875f013e22844e583af0132222c44f800b1146171c1228086813f001c3af80991116142c44f4099800e1d7c00588a3113e0ebc1c38b910e8e2284023850d0ff50186003875f0016228c44f83af08b2222c0308879010e024e16784870ba901fe583800301dd0186003875f075e002c45184591116121c1ea86c700c2228403f87810126227423280990ff6010c1688c9916ee08b437488a7106222942f9849512f50266003875f075e002c451845900e701cc4454093800e1d7c1d7800b1146116444580611142121c44f83e70dd20b44043c5130ff501fe003875f0016228c03088a1075e1164445807f03921fea03fc0070ebe01ce289889e80c3001c3af889f075e002c45184590a16222a011c143092e2bba007c12b18e9002e003875f00461fec44f83af001e2284005839508260cca02fc05f02fd015e0a789cb000e0ebc1ea875f0d8e021c60680a902aa01443e180b5076a125c17c8934801f001c3af800e8047001c3af8511113d007e062813316e9003e284889e8017143c4454007801e0ebc00384350e92008c005888f0066007c36b8057050a01843b18473080201cc3b3862302e21d54150828b17ee02643b24073850a15ec2bb84f1086a0ab414c8bf70eca0dbc60189230e8a1da40d7814d0bea12643a98c0100ea1bcc37789031336027c04b4061850a15ec2bc84f1086a130c5c78627006e105c3a98767015611dc15682a505321d145fb87550eca1014601824315761da45c9857300c214d43b585430e9a1d442f181330672080c09c87430ba5015e003801f0dae003c3a484350016223c019802309e20ebc039876700fe1d8c23984010126036c601861d03fa091c118823d0e8a06c43a8814d00ae2874475874d018e1d942cf82b90799036e31187690bce1dac5f7855909960cfa049c4f1086a024c3b48c030c3a2fdc0fe8247046208f43a287530ea22c8459e81a311d21d2c5e580590ea9024e2bd857709e210d424c80930e8a053459186ef17fe266c04fc3c10b81024e4ee82470ab2322c3b5874d148a239426b407f8986105c111407389e210d4039876300fe17d4049407f880211dc2bc857709e210d42d387290e421bd44cd8c7d0e9617b43a8807f01271da4601808b8a362fda03fc57b0aee126429585c080e711dc019857b0af215dc2788435171e189c20b875301561d1420280750a362fdc601824315761da45c985230a6a1dac3a882030bc6169c39387211206266c55c85c0803f001c21a800b111e008c00787490806007c28a8767006e1d8c239807f0bf201ca03fc28509e210d43b48ba9168618645fb8295151a1d92039c57b0aee13c421a8499194a1cec37a8c7d09ba1d2c0a680590e8a1d5464282a117ed00de1428ac70eca0a2c0ec8754803f001c21a800b111e008c27883af0a2a1d9c00f80730ec617e401b407389e210d423f8073098617843b48b3b0bca0fac3b58bef067d007e0038435001e1d24011800b111e14543b384f1003e1d8c23980250e8a0534654803780e61da2012cc850049007e0038435075e003c3a480230016223c28a87670af615e42bb84f10afa00dc56387450eca031c00f81fd043a085c5fb875103320b345a1825315c22d6c3b484f50002068429281db04ee0ba449e869a803f001c21a80230016223c28a8767003e01ce5a180258a322fda00fc007086a003c3a48023075e002c44785150ece2b1c3b280c7006e1d14312847f0986100c019857b0af215dc278857d0ed22cec1f583ed003e14645fb82cd04a628542c484f508be2fbc3aa802512061acc52d809f0e9a01443a8816501160642012c6610d3e1ce406d8275194a02cc19b84910e9628a43a6401f8c4a04a4099813f09d21d343a58491126e048c652876b0eb21cdc19a8b9a8017003c0038749086a0ebc1c38395003e002c36b833d08260092005c007086a0ebc0078749072a007c0398763050a13c400585e10bde17fc3b5876700ab166c509400b800e10d41d7800f0e920e5400f80730ec60a141c3802300fe1d9c399800b16ca120c3a3874507d20fb4001800112f2087402a407f880e0a14278843508ea0ab41528bf70eaa06640238195189a07f43a2802b029a32a459e876906021d2a039c387086a1044565802586661d9c1568bf6803f0ebc1ca83870046003c00387490af215dc2788435004a1b5c1de801f067a104c5fd87630e8a1d9c1998b6700522fdc228844d027a1dac2f58c91040e08443a98bdb0ea10096003843509e20ebc01281310ec617e42f785ff0ed21dac3b3858709062cfa012c007075e10d4007874900460cec3a2840b00560e1c2bc857d02621d8c0a680250ece1ccc5b284830e8e08741f483ed000a000c00080550b0e25e427d82b90a7a1d943a880c7034a015c13b8b5d14b501560a6840b0af615dc27884350ed212bc29284990b82)) (q (ReplayFast.packedGroup 6 0x13ec0fe8239045a04bc04e881f1072057c48182f90fc6058e3568bcc8287001c4df853307120664021857509f6070c30d82c50b1904c60038063183a143c08b8881119e30940ba89650bee214428a88cb085e04cc0f7823311a2200c40f8131107104ce0038533071230c42128063116a138c6104131806a23f2077c133000d025600383ad0ec222bc025850f1155012e0038389009603bc0a18095086a13c42bb857b0eba1b5c3b1876714aa11f420e853318c201a45fb8b67149e1d143a582ad00620e2c0008077027e1adc1e98769092204c443e81670c4e2b7c51681fd04621d443a6875300a603140d1890a826308642fb82fd11fe304a04ac0ef000e0e2404a88c51186224420f844f04d903e608985bc812b050c077804b000e025444b88d314aa11f4380880708b6117422a80f9050a0a9c14a888510d6059c098896e81f3001c3b3838911a614cc03487cf016a31843c6813f00ee233452a8807034e11f43808455149e00a41c98c75018a031c3f3886b01f222140b2896e81f3001c1c483ad11a611f452780051892107400086b70b1a096c29983d3092223642bf8c610f1a01dc4668a55100e069c03487cf0e02115401483b1043203e40db81630bc217a42b588db0307156c04681b10991058e17e8049134e063429781598cf21c2207cc007075a107423e8a4f00021adc46c83890a6601a43e782fd14aa201c630878d04320f4c248870108aa11743b386830d0219b43568ac502120d6c592805301ee0c842f08823024e305c2144095800e0e240ac888f112622542378533137e01a43e081630efe00ac07c87f9033229a427d88770afe0aac2ed86610cca18c4481872b0d5602545558b7882c7001c0ac88950a6603541c481630ff206640bfc92902e32fc4088826909f5058e07c8159800e0e241d88a5508fa10740aa815911961b6c45b88030f1214cc52780690d7211bc1568031000a00043e5838118920f4c05a813f159d05660aa847d000e295406a838902c607f428888050ffe1dcc2998a4f00d210a40b3846f005600143db861116221fdc6248159101615fc33285910e562d420b3c5330c4e10a20b1c15508fa001c52a80d50a2220143b985330e02116c22e845502c60a1458882990c4e25bc3f9842902630d9c118813082c7001c52a841d08fa293c00086b710120e2429980690f6e04fc01587ff1386198431889030d560f6c60980530fee2b7c3f64159827e270a0aacc53000d050e077804b000e0eb43b088af115222b400383890a6601a44df83ad0e3a11bc3b083b1111a19043e28a5508fa318452786b5016a1ff43c18029000a00041c082ad027e312456783d281df03bc21a875d0ec61d9c0038a550a2e2fda09ec007013a1acc09f874d14421d2a077c0ef17e504ce035853f031d03be00380ef020204cc08a4139827e197c4e1413394aa145c40140ef81de001c52a85090a1a201a06bc9590c6a035c04e40f58bf603d2098c1b1050103d60a08af48097001c07a804b022e04ac3ae8a6d0dad04ae00388cb14da224a025c00709e2012c3d187b10f5629541af404b81ea13c404280ed009604ac44a8167000e0e242998069137e0eb427884810a221fe40cc804309f604bc0af81310b1a129c30d8575157e1392098c0bd058a2d540e181bf045a06ca097c4eb0e2a163204ac00700ee0e240a28c13012a226402885368257292400340ed800e230c5368890810b001c44b8a6d11a5012e003896503fa0eb40ba836d00c630742128c2509e2012c44a8847113221dc21781ef184208cc14f82f70bee226c40a87f9105e061c1e1404b800e25940fe803d00c610940ba80a7075a0db40768c1d090230941c48a6d14aa1c2c0258385110622e442988d50f9a201422d8455050a0b542c180b90bee0f1c31480850fca023c09782250d5630bc4104123800e0eb43b087a7115a29ac44640f5800e03d408081170246001c5248892824729243ae41178e921eb208ac767086a2332080c763086a230207fc38901fb310c44940f589e203d428487b081eb13c40038509112e292446240ef8a122312042c08506a215840d881210bbe2e7c14140df8a26036e2858804815700cc01a81e2813f13f44874049828a012204cc46d006603140998ab70cb6022635d80dd088e2ad2043c8f50e2d01ce0a4849711e50186378863108da00cc5b480de80af01d4518809d0d2219340ef863100ad017e15389851671015e0108b7480930be40298c10801705d41158a570365001e02480070ebe002c45183af013e2284311807301fe1fea024c0070ebe01843d2800b1146227c1d783d50d8e21e404c888b08da027c45080490f02144c3fd819900ae227402f8285053a0a44424885f0b12167c2d585e10c2a229424a897b0111017e003875f10f2026444580490f02015c44e840d00c21e940a5800b1146027c45083af07aa1b1c2368033113e017c0fe8213102e14d458e85e10c2a229424a88e30dfa137202fc007075e0f543af86c7113e01843d288790132222c024878100ae227420685130ff606640a5800b1146027c450846d14621a44043885f057a017c044ca391061017e003875f113e140c27e80490f0221e404f88a10016228c1d7807503c22dc402f4087800e1d7c43c8099111601243c08057113a103403087a502960ebc1ea86c708da) (ReplayFast.packedGroup 6 0x21443e586dd01720bd40a2809d121e192c48184b511ce1ab4272836506b612442e78109023612fa0b5c007075a1ff2007c00f0052073c0b5816f0efd073e23f8a53000d05be00383ad001e05ac3c48033006a1db43b982d1185a05820b5c00718a6002c0b588930ff200c43d1807f014204b20b5c00b006600d4055880300fe02840b7400b88fe002a0a0c50d1155003e0078007028205ac3bf878914aa1dcc0e781d38a1a1e2a0e7c007075a107423f83a700021adc3c78b6708aa116c0028a550ee629243b687850efa0e242998c330c4201a4509857518922e343bc83c70ede0b4c0fe857f016e0bd4094817b03061e442b185e9044e0d943ba8197985e1aaa0b5c47f000e314c050889519aa1fe4005c199007e029c168800b19310506007816b0f12058400383ad001e05ac0a0876d0f12144c3b9818d85a230b20a0c00f02d61e240b08007001e05ac3c2846d0efa1e2423f83890a6630cc4df862100d215d43bc876f05ea176c0a086310d56144c3b98ac1045a29343ba877713821dea0bbc50b117105ae050816b000e11fc0bb87ad119600f44b2851910060664168800a82ef02840b5851302df142c0b74175814e078a0b7c47f000e1ebc40282d1007a25940cc800b801606fa050c007084a0eb429980a102ea2b620b5c0d5014e02840b588cb0a32200a0b5c0d5014e028406f40a7800e1094031847f075a24a401f849b018212a40b784e7183e029c2638c1a82c7030c0628a1f0fc90286003842508fe0e241d6853318662f5c31083d100d215d456c80c105a602842cf8b0c801f001c1d6800f0f062bac64288ad000e0eb445581438a1a1ff2007c62500fe2b1c23f80070286058c3bf876d0f121e143bd841d132e0e4c0d680c7145a1dbc007877082c7189403f8ac708fe001c62984250e62224c42e87a3111e28b43e08393035a031c3ee800f8102003a0a1c00702861e240b1877314d205820b1c1430f1206d40af81618a161e2a0afc62500fe11fc00383ad0a6626fc1e88a270ad60dac11884c50ac5050e0038aeb190a04ba099c545022d04be0568105900a142c40140ad8a26025628c88ca8097012c04a80ad086a1d8c3b38105026604bc43e413385520aac5fb87490086120451f412f850a04bc3a4848102ee2d2c0688765052e0a345fb8c050ea904be00382ad17ee29a40ad4105800e10d43b3857909e204140148033006a005c00c802f0e922fdc3a28481184a05d44b2813312be295c0318c1d0eaa07f411586d710fa1d943b482f70ea618041944105886a1d9c0b0874500ee0fe40b5887d02b613c421a8007071214cc034874b028a04143a4851b17ee06640a1804309f607f411c822d025e02743a8875302be240c17c81630e99041621a84f1000e0e2429980690e9605142bd85790aee11dc28d8bf7033213ec0c685a70e4e1ca43908903135e266c04b80e500a2041c08285370b8a1da20c6c43509e2001c1c4853300d21d2c0a289bf0bc217dc56085750ed21d440fe858b00a61d5405989c482d7056c0038a690115059e0d2827682c3146c5fb813302b7145436b40e9800e018c4948bf1048a03a457d40ad815a23140ad804a823b001c0358a90819b04441608bf0811f023c228844d019902b604a804b015a0474019816b0f61047646681cf000e0eb408e81610f1a0fe403b83890a6601a43e78285119a0e3c1cc839709ee201c0cc8a69110a13ec0a284fd02ce1ec40218143037e04bc0fe822d0366057c4878a0f0fce12f446d4167800e0eb40b0878d071214cc03487cf14d222140a28199137e0a143b380b5053a0a4442a886b032e23640b381fd04720274411864b00a6239c56241678aea15bc0dd8611035e158a0b0c0070a660a141d6816702661ec44038295054e21ac442862702f2063208ec1610f6204740b5c007075a0e240148035005e201c3c6819900c6109460e8c2502ea2594053858d0456023c27d83cf136d047646681cf000e05ac44281610f6223341c783890a6601a43e781d30f1a01dc1fc814509fa144c40381990086050c27d81fd047208b4097890f013a208c41e815f0c92240c17c8b6d0fce1ab408e835a83a7001c0318c1d184a05d44b2842f026607bc46c88550466236c4038823107a17a447e416b82c21ec446681cf119a07040b54161919a0e3c0b0878d00ee0fe40e98885039e001c3b388cd0a26201c0cc814b08da00cc1c48533137e01a43e785db0cc2196c481809d012e07f4109820900a2140c2ba856f104620f41e980990c72137c27181f503ae1f9c06181f30249074e46681cf000e2334534816a82c323340b081cf8a16234a0b0c8cd026605aa056c161015a012c00381cf119629a40c740fb85b203ea0b0c515009502b60258095015a05840258007012a02b40198389039e22dc44081d30f1201dc1fc8515119614cc4df80690f96146c09c880303fa084c10481990ade207c41c806b03ae099c0f881ba83a714544658133031d073e287804a8393001c1c4880500d21eda0cdcbaf01c1064e141813185ca16f2056c131015a145428788cb0382063e28d8802831b091c2b8837b068a2b92098c131015a1204287888105520a7c149880310a2219c0218af282cf261c0034131800e0e24098850f022e22043c48077005e0fe428a88cb0a6601a43e581450a36200c0cc80430286))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffc10f896308e22d143e08899028a2c9448d8c768393001c4478a550ffd048600f8007001e01dc23f85a30242062c0e48a55083a0e9c5b38803100a078c001800107160ffc10f814b0d6e07c463b88090ca6240c2fd87190d5a2acc5928bc50a4e09aa0e4c01f0242062c00383ad001e01dc1cb88930f4622541c9814b0a8e0ffc10f81f118ee243c42e864d096a18c456480c316e90486003800f00ee11fc56386250242295420e8b67132e200c3db81e30fe60e2c09f81f0824318945638007075a003c03b847f11261e8c3fc885d07261d040f8845715b9007e0038121003e292412e4121916e03d628688b8803f001c007807708fe072409088931196045c440841d074e08741ff814b0002027435b864d1206233c31886ad003e03d43f18a210f9504860e48007001e01dc23f8393034e04b420e83a716ce0014000845d08aa1adc28688830f5e23540a58c75018a1f9451087cd016a128c09081f110d1048600386b7001e143446a88830f9a0bf410c81a700ee0e240ee85e10c1a2c9402488d70d5a1abc410868f0cda14fc5b8810907a620ec07b84e3069a04820eec59f04e2001c1d6847f001e143446a88830f9a0bf410c81b500ee02441d88a150b520acc2bf84f510a6077404e83db07b20f5c029882103d6092c0f68ad511ae17a459289a70d561a9c29784ff0d2e1cfc38385d104be1a4c2db825083db157c0f481ed099107ae00383ad1832075c0e5831f05c6023416e812683bb167c17e864b1206239c48986ad0212097c592835b01ee09342f4832111ae0a0c0938b8103f206c20e4c007001e01dc23f8ac70c4a0724449811710ce10745b38997018e06941c587cb027e31d20e4c00f158e189400383ad00ee11fc1c981a7025a10745b38a2d08aa1224094818d0a1a1eba0c6c1f118ea03143ec41638236012c003816303ba06340e489d1111d07760038a4903b61fe20e4c1d50316001c1c4853300d21884007807708fe06344e88a4d11261f043d1885d072605140f8418d83aa062c0038533137e18842ba81fd0ad60e240348c330aca0eb40078077012211fc3fc81c907a20e9c38082d3000a115455883c7101205ec0c185631016089c2f480490fd9062e003887714aa1fda0b1c04b0c42001c4df85330ad607542ba838900d230cc08d800f012211fc2d183ad036a058c44786c5109a1f1c43e8a49074e1c0437182f5028a2ee41e8800508aa11e405982d318920f1c2bf817b1372060c0c38563044e206a0b1c1b50c42001c4df85330ad607542ba8c330aca003c23f83ad0712058c449812b022e22041d3870107a2001422e845505a63124558857f0315058e0038533137e18842ba81fd03aa0e240348c33001e01dc0b18a4913ca211c3e0887710ba0bd40a2818d18721f720c6c32b0a0e2e8a0b1c007075a069c0da8533137e18842ba81fd0ad607541c480691866003c03b809108fe0f44169859f0b5215fc2c38163031a1e8c3c987b30e0211541e3817b0306158c3da82270bd201243cc418d88fe003c04880071866188429989bf0aea07542b583ad034e06d41e882d30b3e16a42bf858702c60e4c03b8389029631d406180c5031611542638acb0fb9062e0a581b503fa001c1c4853300d226fc04883ad09ca0f1c248817b0306158c11381ed03d6049c07b818b0fa21eec3e987b9016e17a448b891513a9062e0a580b5023e19ac47389030d520f6c0298825104e17a45924163836a07f400383890a6601a41d688770f42221c42287bf0e020bfc05b8455078e05ec0c1856303ba062c0c389a5036d047e08482f905fa209208dc04b0236063408f818d000e0eb41cc8397001e0fe41c7807708fe0e240f7816303e6142c40188810332010c168821f12c6042c5a287cb10a2233c0a28433178907ce003800f00ee11fc1c488051106066402182d112c62f440df8b450f9a07f40d088d5028a027432489030c721ab40618b25125617a446b416383de063400783f9071e01dc0b188cb022e2204236821f02960274326863111c20394223839a82c707bc0c6850b000e0eb41cc8397001e0e3c03b87af1106052c0f888690b3e058c2818c7483e306b40638c7483df063400783f9000e0eb41c7807708fe01fc31281df1196200c08b874108da26242cd845710a223441e380b70a9604a40b280e50fc6198425e83e483bf189403f8ac7000e0eb423f80db03320b343a08457078e05940ef81a1035606b40dd82291055077e28581d987f20e3c3d780990fc9063600383ad03be22dc401818d03b1077e0ea80070a6626fc310857503fa003c1fc838f00ee11fc0ef81d9177221f43ff814b149a08b404e8863106a19240638b6c83bf07543108007137e14cc2b585430aea07f42b2800f00ee27940ed81c90fee1fcc0a2809d121e193425a850717761f520edc007075a06320ecc1d5000e14cc4df86210aea07f41c480691866003c1fc807708fe07640ed81e30f3a1e4c5608a4d045a0bd40a287990f3e1e6c62f809c83b70fe403b846d029602743268631124a039405b87ba83b3001c1c4853300d20fe43fb88450f7e1e8456080b9027e11b44098053138907560038a6902bd046e08d80ac82df11845a584e11429046e0da80070096003c1fc838f00ee11fc1c48533186626fc310806902be15d42b581fd0a86144c36d88b71102) (ReplayFast.packedGroup 6 0xec42b28533083e293c5b38005000211545588c4907a6231c258857f09220bdc08180a107b6029c40e805d0c8e1c2429789a70bc217a42ba88c9044e0d4404681b10bb2064c09340a7830e19f448b40a1800e14cc025859f036a002c3b184350c96240c48986ad122e097c1b2835b103a09342f083210aea0a0c11381b080ff142c4614037800e0eb40058763086a22a408081a70f560e4c03f8865018e007c3c3803700ee22440f88635027e1a0c3e480690016001c3b18435009601644278101034e14cc20f85ed144e20740fe8bc880ff002c3b184350202012c2cf82b9006e2244509862300d3143446140378016144c080401f800e002c3b184350202314c007c5131121002e025800f086a002c00f80370e9201fc053887d0eca0a1c147875503922fda01bc00b003e10d423f803710fa0a74148875514ba1d92005c029039e1d7401a802f17ee002c3a2401f800e0eb43b084f1086a11fc1c4801f00fe21f4053806917ee066400581db00860b4464c87450dae258c0df81fd00ee03643a581b3009227ac3a84069803e029c3b28007075a1d84524875d071e10d403f887d09e20694050874507f208640af800700ee0e2429989bf0c4201a42b5874b0a860514487809d096a19245dd863901921d32050c01f000e01fc52480a10eb9029e00383ad14920e5c15f8162803f001c1d6876109e210d423f874902362fdc52a80a70eba1d1403b83f9003e1d94063816510fa052c0b78755026a1b5c06c821f18ee240c3568bc506ca1da45d48ad2826b001c1d6876100ee29543ae838f09e210d41c48533137e18840348575158204d43a5822d0ea21d4c02981a9121505be00383ad0ec213c421a83891866244454186d717de148c06c821f18ee152c3284165800e0eb43b08a550eba0e3c2bc84f10afa10d423f862514d2262c36b845717de0f1c2a581650e9a12f419b8b9b0d99007e003811b17ee29543ae83ad0ec2029c3a283f90e9210d423f8ac7057a167c43e801f0b5e24440a586d717521d5410f8c77027b246c5e2411b8e92001c1d687610af215f421a8179111e10ac0b78745071601dc08d8765018e2f1a08dc43509e2001c1d68179111e107423f83a700021adc3b48749023621f42158745029608643b0807702de115422d81b50aee15f40c5875502f61b5c1ff8bc5123604f20bdc2f708fe001c1c483ad0a6618840348b8d078e1d2c0bd80b30306097c3b586970bd223c20c5c00705660e720bcc007075a1d841cc84350e92046c43e81b502f2062c3a2804f00ee08640a583f9013a192c489815f0eaa1d242bb84f1086a001c1c4853300d2282c3a587510166245a0c5c11b014302840af4179800e30cc0afc5190dad046e0da8007075a1d842bc857d086a2b1c0af87650dae031c0d282770d421464447842b02de1d141c580770c69003e025800f0236001c1d6828502f21e9c03f887b03162924430839702c5062e00383ad050e0a3c42581c90ff905e600383ad08fe05e443d829d0522212c52e886082f3001c1d6847f158e189443089890516212a08dc285000e0eb408d817900fe29241cb887702c62174143828f03da07243fc417988fe001c0bc81d50316077c0f6829d0f4629540f141df850a001c1ce81df0f46167c148885c83db001c4238a550fe1077e003839d12221fe20eac28508fe2b1c3128a1508b605bc3d1885d051626244234179850a001c0bc81d505360a9c0eec7a3073a1e720eac285000e21dc3d0839d054221120bcc285158e189450a845b02de1e8c14a885c82df11fc003841d16cd046e1428007075a0e641cb811b00fe058c0b7886711020a1c14788510392200a0b7c285000e0eb41cc83970236058c289816f02f20754143850b10d10756285880510a60726021810a82f3001c61981db0fe20a1c3f9416f80fe1fdc0ed844882c711fc2cf80d102dd046e23f811b0f5a058c440829d0522214452e886682c711fc563862510ce2624145885082370a1400f8177050a007c0378163050a007c08d81df08fe112414e82910a1605d64348a5d10a5058e28987ad054e0a544408ac710cd046e08d81630f121eb4440800b054e200a0b1c51302c605d43b641638236144c0b18285003e11fc14e829101b6029c3bd8a5d0ef1058e3be800b0fed046e142847f000e0eb43128a1508ae0f1c0bc835d0ed9007e00383ad185a0f42007c04b000e0eb4007801f00520054017801b005a00ac0e7888d000e0eb40e78397001e11fc1c487f90f460724449819903b60b445e8807f12c6042c44a8b45037e07f40c587c1108e151c1ff889908e20bf40a284a3164a161435689a707ca149c25a881513d606cc0688ac8803f012c00f8007075a22ac08d888d14aa05ac0b181978a1a22b20b1c007075a1c7420e847f074e000435b88b116ce115422d800514aa05ac524800f01220e242998c330c4201a42ba81d5142631245c6884b078e1f140fe887b05a615fc05c817b0306158c45982270bd220640cb8b248237001c1d688ab0236048628588ac8237001c1d688ab02361e9c0ed851302d5046e00383ad0e3a075443d800f071214cc03487c5028a30cc42580b90c4222ac2368513124a1ff432e8ac1186a239c40c88b100a62b1200fc04b001e11fc00383890236058c00f81c9024201fc524818b0ff222540cc804305a2)) (q (ReplayFast.packedGroup 6 0x42ec8157062e03e201bc00b099e001c1c481fd043a084446988230a66107c0358067162e2d3200fc01f006d031628887b0816b144c44b401f803e001c1c485130a22310c44b40af8b422d82054c5171195029e04080c5026e31d2020c0630842010405740a18a2222ba034c00b08d211d445d404b8a1a234a01bc1150f120554397401f8a221e32007c5131119002e00383ad0712012c0058763086a007c142800f005201a43d58487006e20040cc8c99012606fc4b1810b10fe213c14388650b3e03444be8a57149a06bc54d800909ea161c25883d30ad2028c2b0862b03020234266835100ff09f42ef80499766049a01bc00f000e002c3b18435006a00b4024400f803e002c3b184350096003c3d5803710fe01fc4328287051e213c0e4880080ff001c1d6800b0ec610d445480a10f0e01dc01b887f0096003c3d58487003e0a140808393071209c42cf80d10b622d2c2f0812900fe20040cc8043193206fc08d8a9b1302258c2a481af09ea161c00487c90962060441b88c705ea128c1e9855507ea15a4487809d0ac218ac25a864b06a2266c2ef85b5192d01fe00580070ec610d401b887f003e0a14080804b053601fa050c00b000e1d8c21a803710fe003c3d5801f184a02a4427828710c900de0058763086a003c3d5801f050a012c0498801006e21944ab8289109d00de00383ad00161d8c21a88a9001e1eac025801f050a1a1c3f0803700ee024c400848702020e4c5f1859f01a2230c2d8891d0a8e0ffc10e860f0252243c25e88c8801f007c142800700161d8c21a81010096003c43f829d00ff213c1ce8c3300fd003e00383ad00161d8c21a88a9014e1e1c03b801f050a04041c9804b0b46003c43281ad018e0a2c31c884f076e196c1ce813f016a224423680dc801f001c1d6800b0ec610d4454804b001e20045a188c70332029c3c38077003e0a1408083930b3e051446183ff01b202844488047142606fc53a85e10342207406b8527193502860058763086a003c4008145014103660cc801f050a002c3b1843503fa083406c4145803e0a1402580ed800e0eb461982e0801f001c0058763086a007c142810100960a84427839d001d029e00f800b0ec610d4076887f054e0a4440080a710c903b6003800b0ec610d40258c53112204042d1851307dd007e00383ad00161d8c21a88a902020e4c0258389003e00a400a80690f56121c0a28787005e00b444880ed100229ac21186e114f6151c1ff819905a23264049810b078a16c454d8b4b12c607f443f884f016217842bf8587025206043e488c70c56046417a8b250946269c2e686ad0d56149c1f28697097e098c372867503110516003800b0ec610d400f806902be1eaa03fc07f112101a6003800b0ec610d4019802b009322446298786803f001c1d6800b0ec610d445481010726012c1c4801f00d221fc0b1878700ee05bc0b288010332010c1688c99037e258c0fe81b303ca1f24116822103d20514461881d0a8e0ffc024890f0bc217c425a8b81119105be00383ad00161d8c21a88a902c61e1c03b806910fe012c00f84870712167c06882bf0b622d2c2f0812902ca20040cc804302362a6c4c0896309ea161c00487c90962231c1e98b2507ea10ca0b2c00b0ec610d400f81010a1a144c07641638016001c3b18435003e057e0808c53112201fc00380630096121c005814b87120eb4299813d884e30c44bf84b10b0e2f6430a8b3f15ad02a600580070ec610d462988910202029c18c40698096007c2438007075a002c3b18435115204041c98093059e200434381a70fc202040548865019218d4350813d144a01a209ec0c900161d8c21a804b0b1e166c13c8337119102a60058763086a0404025809310022f8c034403780161d8c21a804b0202024c40085a30aa601a200fc007075a002c3b18435115204041c9804b07121eac00f8801006e21fc0548787083601dc0f88865057a167c08d81351122113c4e8839d18aa0fd4461884f0b0e027409e88c6826b11b41fc809d0c9a18c447080e5088e13ba08dc04b057a06640058763086a07f410480d9837606bc41b40a98016001c1d68763086a22a400f88010f5604041c9806318a624a401f8891016211b40538865035a031c0cd8071010620dc115850b0152109c46140a7800e002c3b184350096314c4488101057a2fc403f40378096001c1d6800b0ec610d4454801f10021eac08083930b460e241668c8516861e1c4638077006e230c1ff80a710ca06b406381f10c6a18e409f87170cb61f241db806d016e207407082170a4e11b455988910bc2011c3708a12814f001c1d6800b0ec610d4454801f1002012c6428787006e230c1ff8b43118e0b340cc87ab02020e4c1c4859f014e22442418a13008e178439281bf15c229d453d81b908aa06840fe836906e220740468527024a2acc3f08ab70e19029e0058763086a00dc050c8c30a16040201bc007075a002c3b184351152007c400804b190a1e1c03b82cd03321eac08083931866286c4e8884f05c2068444880b710ca11b4063819a803f001c1d6800b0ec610d445487ab02020e4c02581a7006e21fc00f8787083601dc2898c751122030c06287e10a1a07c446188651866028405b884e8143002c00383ad0ec610d4454804b0316213c2cf84830f0e08640da81010712) (ReplayFast.packedGroup 6 0x7e15c859f0016133c00385331866188c00f83df0b6213e4229827f036208c41a08a2706ea0dec1e2810f02f9012e003804b10061e246298aeb015a224a025c00700961db46298aeb01be1e8a06bc1970ff9012e02580a901be001c6298cd1112902a60e98772814f22b4285888c80e312e404086c280d3114c140404b8016001c1d6853318662bac3c287830ef21dcc2348393054202dc0d380a70ee2007c3bd80c70336020c3bb851304621dfc020c41f144d007e311800715d630cc299859f05720d0c06983df142624842d8827d09f2013c0d8844d04ae08c45ab8a2701820f12001c003110a220400f80378a12220a00fc01f000e000c440888513a227e2011c00717e20abc088401f800622041d088848007002c00383ad0762007c00188ab022a1b6c45b87ad100611d4322804b10ce031c14c80370f1205341fe807701c6198432d86651206241c395809d012e01044658023042e0172020c199000e0eb4455800b071214cc27d89d10afe224c2c9838f11a218e430981a915ce156c41c4037800e0eb43d6804b10ce0a64063800b08ea22dc4558241125200dc05888cb01c20fec332890700461f2c0b680410a2a224a025c1990db61ae400383ad0f5a002c23a88b711560e241d8804b0f1205341fe807700d2232c28a88930702035c023844f054a0f1442880b101422a944674069800e0eb4455807700160ff40a682b5033211d445b8243124627440e181af1126000441c8539071e207c101809d0c9a194c4708039120e0e6c2d286de8007000c3d880e7003e000c0f180070f62274428787a28007007c0058007075a0e240348003115e22ec4038393033201c43c6814d07fa01dc054886b035a031c31e863b0c72198432686bb01ba025c058844700a22ad40098047112d02a600383ad000622bc038878d00ee002c1fe814d003e201c0cc839307120ad405488d30a8e142c44b804703721b8453d81c3011a15840fe890f096a12e425b87e711b6105409283710bb903e62858896816b06bc4e740a9800e0eb400f8003100e0ad445780710f1a01dc00583fd029a06641c988bb099e090c49189d1038606840d78397091e225c000883d0a7202642aa88230fce080c069890f096a12dc23085a111b501c600383ad003e000c40388af072602a443581ad018e01c41428c4c80e3001c49480b1007e0eb445d88af00d2002c053819b0fce01c45d040a98006007c403804b856a3132001c007075a000c05a8007075a000c00f81010ff9000e0018299003e012c05480d901f231940cc800700ee002c1fe814d07260a941428389008e113c3708a7b037e070c1e483c5034207f427d809d0c922dec55b841504fa099428488528153001c0018299003e02a43f989d10a1e2172054c007009601dc00583fd029a000c152828500d2007c1c485030a1e169405481990486248c4e881c3035e211c44780010a7220bc54e88151132080c089c49511f102a603b800b07fa05341c987ff0fe21fe40508809092a13743768b7b156e202c3ea84150151012e0258003050a044c2848c4d0f15046e01f896c8227012c00f80d88097000c14c801f00961dec01b87f28097007c033850f0095000e00f8007075a000c3fe80b5000e0eb4080c9d1018b143c44640b58a1222b201bc241007e02d4003400380d2007c062800301b200dc2818199000e01dc1c9850f18c6011c4dd83c50162066c06380f98a1221a201bc01f001603141fe800301b201dc03480d7006d0366284880481af002c0a6800703320ad402389bb03860f140fe80b114f100de6328003818a01dc00583fd029a0e4c00f80570006143c010c88f03e22172001c00b099e007c06283fd000e0eb403b8057091e0e5c0a6839300d2000c0d080210a0a038c32d866516f601ec287889b006e1f7415a89ce80af001c299800b029a0e2420f844f13761ffc00083d309220e942f085f50aea20240fe84ad02721eda001c0070a66031403b800b07fa05341c98069003e13f428787f9111e066415a8243014e248c0e187dd035e000c0008191105e205410180570272071c3e0811310e1031628780c5000e0e246318c43019b14243c540c5803e001c28780670ff203343bf40b5832a0442033c0070712055420f844f0ee5012e3fc877f056a2fc201bc80b0faa16840698b9c803f007c01b8115055a1eb201bc0c5000e0eb40d3801f050a002c15682a1052a22bc42a886b0726019c3c683fd00ee144c44b80371672192455b8b7b0fce236c20a804b0153067c00584cf000e0e242998c49083e162c4dd800107a612c4309831106ed0286003838915ed019e15681550169007e0058007075a0ec400f8067014222ac08a86db116e1eb443383fd00ee11d435c814d018e06940718c750cca0f741c7890709b6224c1c085ff01ae232a050c0c5000e0eb4050800b003e0534033839300ee144445d81f110d5019e00f80070762019c08a86db0f5a1ae428d8893070202a406bc00b029a11d400383ad115601dc1fe88b7071214cc20f89bb000a000462483d30afe124453f87cb0bda12b440f88cf042217d45af8b3880cf031400383ad0142002c00f814d00d2001c0d3839307fa01dc28888bb014e1f9c1a18513112e00dc04e84fd0a1a1924326890f11a62dec31884b5083e236c07283b51376184c2d080b10f9e))) (q (q (ReplayFast.packedGroup 6 0xc025806f1102008c224406f800e0eb4001804b10f622041c987a1001621f423487f700de21dc629818b0efa21141fe8077029a2f9c330865b12062dec59c888903fa327c103888313de20b2037c003009607fc3fb4055800607fc025c00b000e0eb4025819916860b3403a80e100b2011c02a87a3022e1ea43d387b3081a11941c98077092a04043da859b0c1e16ac27a806f059a090c62b8a1a80ab066402c8047000e0eb409f8893111a01544474059859a03b202ac3930016053409f8077028a0ff41668b43033211a406e805900aa05b426e8b2f092a04bc44c859b0c1e284a0b6c00b029a04fc1fe846903320b3403b8393028a037402c86f30dda240c5bd809d025e07f42cd860f0376284c0d0837910b9015600585e10bde17e40978055113101661668b430016001c02c80ef073a1f0440a8899092e085c0298c28828b001c61989d1108e224c42e888f05160e4c0f8413f8016053400383ad081a04fc45581210016001c1d6871d168622c424a886108e60b340cc8c330c46286c4258ae703660a2c2ad80611166179c26e413f801611cc206814d16860e3c09f8145116e219c46588cf018e12542fc88f30de61bc4360863118e20e6a0a2c007071e01dc0058473081a0ec40a2838310c613bc0d680c70c7d051609f838f00ee002c239814d059a066428580dd90d206b406381f10c7a0a2c330885301ba02c44aa413f800e0e3c03b800b029a0b340cc8c330c46090c50d8ae7034206cc2a1855b03ee0dec09f88b710ce2144063828b18e904fe003838f00ee002c239840d076204fc1c188bf168e13ba09fc38f00ee002c206814d013204bc25b86cd071a18ec06387bd02ae1f62097c86f027e2162070c07500960b3464281990016001c1d683890b3e013c07081170f4e1ebc07a87a3025e011c509812902761bac54a8ae103721e5422a8369188903d6285811681c3012c027859f00ea0b345a1800b000e0eb41d8814d01ea038438e8641115a223445884690d6a103c0c58c55092a17e41c0814510950386005814d009e167c1668b43000e0ec41fe80e10db622dc44988cb119e1ae4234818b18aa12542fc838110a205162bf80b70e590386005814d009e04bc45c846901c104be1c9813300ee002c1fe8547025e243a099c04f0b3e0b34642800b000e0eb425a84b9096e10540998229011a1584486889b0fd6284c0698371024904ce02782cd0332001c1d68ae10376011c0d7889b0ac22432097c2cd033207f41068ae10376011c0d7882e81c30e4c00583fd009e167c1668199112a03840238a130fca2b842f081fd121103d60058075029a012c0278007075a11cc07a8121115503d603a800b081a012c02782cd1686066403b80f5116e232c46784950bf213743798903013a01f40fe8a37107103d6025804f02ee142c1c7807500161034025804f01c2140c0ec40e1800e0eb403b804f0b3e0b340058343079a06bc2b0883b0aaa038448784b5096e243446b40e1800e20ec0cc81fd04062b8441080010a7e064203ac04b059a32140cc800b0f0a1db4234807501c21dfc02380ed94e22b82070c007075a3214005878508d201d43c4878307ee058400383ad190a1dec063800b0f0a11a45a1878f0f060b340cc85331866188c1218a1b0ada1de40d9855b03ee0a2c05b879106f612dc2f38129145501d60058007075a32143c28b430f1e12543c4878307260b340cc859f009e1e2c03a83fb0efe011c50981b90c1e1ddc3c880d78106040203acc8503a2013e16680ec8097012c0278075025e035c0058007075a053407088ab116e200c43388cb07fa01dc23480c7052a087432740e180160534070816b0ffe1fe43f9839300ee057c0a240e1800e0eb40cb800b029a0e4c03b813302be038407a8163801601dc1c9814d03e21434434415f800e0b0c1ce413390ba0a54010412f825e01d6027804b0122002c00383ad0a6630cc311813300ea045c3d381e30f3e1e743d1839307fa069c1448483083e2d9c513856b08b6117411e82310a86158c50987990f3602341b58bcb144619ec038879480eb001c619800b075a01d445588b71006219c428889300ee11a40638295034a02dc241841f03360e2c5b34075801605340038c330a660eb40af871d0ffa2184446884b08d2069c0638483083e2f9c5b38a270cc20e2c118863d00ea20ca0afc00b029a001c619839300ee057c00383ad00ee002c1fe8393029a188c2998091034e058c241841f16ce289c2b5845b08ba07f411885430ac6284c046890f050a0dac25c8a23031a1f7a0b1c201004104ce0038c330266002c00383ad029a058c45588b71006219c03b838f018e0a540d28c7482c7001c1d6816302cb144c3fe41638722002c0a680770a26057e3ff87f3028b1fc409fc28b03e1038614a82a11085013e0258091003e013c06bc7af022e14340f1404f8096024400f82b90016001c1d6814d009e232c45588b710060ffc10e807708d22ce4326863117ce02b4428839d1125013e0258091003e001c1d680e101ae0ae42cf800b07260ff403b804f0ffe1fe42348483142625e430781399012202c09bc49502032e9c269404f80ee002c1fe814d0a1a0e4c15c859f001622e444a84690316284c429860f17ce235c5bd865a803f0ae42cf8623003e284c02740e1809602441cc804f01be) (ReplayFast.packedGroup 6 0x1a044838b09019b17842fe8575113207f454c8ab0818b001c619800b08d2000c0a785330712120c629841f149e1de4002800117ce2ac41e986650f1e12444838b3081531e340aa889680cf019c3fc408f8f0a055444740498eda00de0aa87a2804f001c299800300160e2428780230a261ffc0f18773100e053c6188427186612443f8829d016e31ac5ea85e10bfa11142ba8809047e2ac425687ed030a1edc17c89b88047002c23984650f51000e00584cf000e0eb41c48003004621ec43e88810726009c4428487006e1df41fe807700921fdc0cc804305a232644b1810b037e07f43df88450342125c0a3809d0c92192c3298b7b0c72266c38c88890186166c5bb896b1536278c44181810afe161c2f085470ace1334443852705fe204c2e282210b6a06cc2b089d88093000c0118881009214344414049800e000c011888114da144c43b40378006001c011888118a621dc01b87f701d2112201bc0070006008c62981ff10ed009e0018023110200dc00380030046220453689f88047002c00383ad0712008c0cc8043012607041658963004e1c7445588ad115e1f1423385ff092e01243c1840f028e142c4468485091a004440c81fd00a62782024c007075a008c0498027115e22ac0aa80c4804f008c0e080930092020401388931196145408a40278046012404081c10126009c07c88d281030b2c0218199090a29c400840278a12001c1c9808100ee002c1fe80490712008c02182cb038222e44348467035a009c2878aed11290206011807d8596010c0cc81c30382024c12080808093001c1c48023008606644b181c10126002c0dc804901020ff404788b7119604543e5883908ce17fc24b814709ba23dc03e408f800e0eb4011809303820e24021819912c606e4024808100ee002c1fe808d05960e4c04788d30f9e151c0548147121e12e425b87e71486236a047c509011d02a60cc89f4811f001c1c98023012607041c480430332258c0dc8049010201dc00583fd05961f3441d81470aaa143c44a848514ee057400887e503fa12e448740818f1203343c64049808606640dc80d1000e0e244b182cb075a05cc4a4808f0235008e06a8007075a020401188ab0286048a011c0490046002c1fe80770152037440188050fe60e4c2a381ad01da201c16786870faa12e40648b7c81db036440140dd8152002c01183fd01020374095889310ce08742428517022a0b3c343804b0fc603b446840dd8152008c03b800b07fa01240d385110a1a0372076c4b7049103862438485112d03761c9800b11a621a424382cf0d0e012c3f288d7097203242a88b7c804f002c094816902ba1f3401387e48153008c03b800b07fa020402482b701a202a43ff8803100a1fe41c98547090a27b45a580bb025205743db87d5092e12e4038890f0dda07f410b84d90bf20c52054c0d1056e008c03b800b07fa020405488b70256224c10e848513da2d2c05d812902ba1f2c04e87e3092e194c25c890709b22bbc2f089e7022902a6011807700160ff402485110a1a22e41c980d1056e002c46984870b3e1a1c48e85b1009625e43f281290bc2235c46a84b916f6022624a8c588103012408280490159012e2cd860f0b61012601180d50016001c2b28a6d009204ac09187f907fa01dc025885d0102021416786870fba12e40648b7281031594288812a804f125c25c80c9004e1352025c00714da1fe42b2812b17c614440424049800e0eb40248487059e28945f186e90d0e166c0258023001610341c7807701021ffc40188091016119409b408197d20e3c00584650a26219c46787e311a2069424a80c909a6009e483802680930124289850f100d01be24a87d08047001c1d6802300de1e0c629888c80df008c003838900de03f43c4406f804601bc04088b90a1a1ffa040c393004601bc0058089090e0b3c34380810f161dfc3b8854707f6011454a84b900e224bc4bc891d0dda1e3c0948b1e81030b3c34380070726008c037800b18a600f44a387f9112a1f744a583f5034e151c25c808101862df2044c02300de02a401180070712310c158889680df001c4c68a6d0efd008e00383ad0046012e0b288aa8047008c02588030f1214b4056404b8046168c025859901bd012e011838f00160fdc23280df059e1a1c243800b000e289457586e90b361dc43c78791010204da011c0230093063c08a402381be001c4c682048007002c00383ad0712000c025887b0f4221f444084690726008c42d81ad018e01243fb819900de21dc6298047089e1df41e28077029a02c431e8ae880df001c1d6800300961e84011885b018e22040d6887b0726002c43e846907ee01bc3be8077029a18f431c8661011101be001804b00921fdc440844900ab001c61981108093000c0258007075a008c42d887b11020e4c43e87a100160a5402a887718a61df403b814d03e1008e00383ad0006012c3d0800b10fa11a443d83890b3e01bc0cc82bd004621dc6298047089e284c62a877d03860fd42f0858700ee05340fe8113110d008e001806f009622043d080230892001c1d6887b0efa01dc00583f7057a167c440839310fa11a42998c33186a221c24a81011112182c5268453089a012403ac22d13fd012600383ad0efa002c43d83f711020e4c43e882d011a06ac04c87db06a209f402485d88047)) (q (ReplayFast.packedGroup 6 0x22bc02a8120801f00140cc80030016001c1c4800f011e017c00e876d0f1a1dfc0a784690906011c22789d10dc20fd41e483c50f16244427d80b10c0a1de42c3829d0f1e039424a8580803b0014001800b000e0e24494815501621e8c44b846900aa225430283fb0a060074142829d13f6211c0fe8a83017e148c3e0808715650076002800b08d2000c0a7839301ca0f8c32d8665003a241c5bd80211612226c15e84951132161c2ce405f801e00140cc80070712017c49481550a122254299817080bf001c3bf8509007327443c5400f800a143c0078785117601540bb400f8a1e0e4c00184fd0a06142c02f80390eda1e2c14e800e80730a14011800b07ee00140018007071200e402b8bf113f61bcc37788d30f5e07f4115868f0d82266c14e883b0736214c04181e1087e111454183550a461724639405f8a16143c01180050006002c00380950eda1e343c58c35001e1e3c05b85fd00bd025601180050006002c00389290162015c02f87b100aa1eba02fc14f17aa10fc63540578332002c00383890bc217f463984fb13e6234c2c388d480730a145f880071252002c1c488d30f5e0a744298a83017e31cc3e685fd00e50016001800b000e0eb41c4800511561b3c45b88030e0a015c3c4815107fa01dc10c809d12061ab401c811700be04ac4498605008a145c08a84230792042c428829b178a0d9446782f30b0e30f440f405f800a001c1d6800b000622ac45b88030d9e1c1402b87890072045c0a8821907fa01dc04e8653120e1934470838f08ca0e6c28d843f022a284447984b70bc217f44688be5119d00e60a8821907fa01dc04e864d054e017c01c86030c0a147202bc005000e0e2407e80051006015c08b851b022a03340564057800e00141c480fd000a200c04a8005000e0eb40058003029e22dc40182a711560fdc28d811500c20e3c23483890a6630c42138c330922214458480b717ce1784330865d0aea1b04489823f073630dc40f40058006002c0038389000a035402b8151013e05ac3ff839307fa01dc06c8807090e03743fc8a6b008a201408586e114f61c9410f86050a8e31dc3f88455121e19243258903097212dc4cd86ad0faa202c281863901be0a1414385b10b5e033c3f980cb0c0e15fc3db835104fa195c404849705ea095c36985c505ae16e206fc36506c60bd417583210f6e2c9c3fa40dd800a001c1d68057013e0364403848702d601dc00583fd07261ffc0018151073211941cb80dd015219245bd880b0b3613f4281890f0c7212d417840dd800e05ac03b800b07fa0e4c3ff838903fa087c1098209100a1fb43f78533033a27fc558813881b3015c002809f0a1e1fe453580d8813f035404f85130a1a048a04fc0030a2208640058151000e0e24054864d120623a43568513013e14340428895008a108c08583c910a60a6c5ef818509f6258c2c387cd11aa17f4592409f8006144400383ad00160e4c03b8151043202a428980e1034e192431c80c307fa2dec2b28a6d010a0e5c44d859b08c212d404f40a987fa26d202bc005000e015c3b980a901b7201c62987f901b60336243800700c6002c267814a8153001c02b87730712019e62189ac80af001428880498a261434013c027000e1e2c6298894804f038400584cf000e0eb41c4853314da02a43bf80630279003e003878d18661de2002c0030016001c1d683b1001e054401386410f4e1ff435a85130702223428888af032e001c24183ad0e3a002c23483890a6630cc20f8a4f1096001400080b717ce312456683d2804f002c001800f02a20e4c03b80270092078c3fc8057100e120c03380cd053a077c3f840cd8ffe002c23481f101ca1fcc05b818b0fe1019e003807700160ff41c9800302a2198432d890316f631dc04e880b100a07f420f8aa280af009c02487f903c6003c03b800b07fa000c1a98b1100ae0362024c027000e003c03b800b07fa000c0a883890432069c04e864d120623a4356851100ce14340db8185009222e445d8c331562213445e80c58bfa0bdc1b24049800e01dc1c980030432002c1fe8151013a193447481a700ce13f448781b7030a143448186ad0712012423487b10f5e13446198ab106ca1e7417b87b280cf001c14282a7053607743d840498016000c0a8807707fa086404e864d11d218c40d3850d036e061402480670f5e04b40b18be70316214a033c0030432002c1fe8151000e0e246198ab100ce1e743d982f71265019e005800302a201dc1fe8219013a1934318805f17ce17f442b40498016000c0a8807707fa086404e864d0c621ec402f8be70bfa215405088d8804f001c007807700160ff41c9800302a2008c01385130ffe078c402850f100e30cc3f8829d016e04d407281fd0412196c3f78b7b13de202a007c00f000e0e2401380490ee6310c3fc40498a1a003a013c56501bd003e003800f0f16314c06f8894801f001c1d680270ffa1e0c0aa800e804f001c299800300160e240138049029e023c0338469034e14440548c33018a0fd40668c5313761de4002800117ce2ac41e986650f1e124448385fd11e5033606283f5000e30cc005808f08d2000c153814f0a660e243bf884718622f9c24886610cca1a0448380cd11e503160038c330016023c2348003054e053c2998389018a1dfc4238c31084e2f9c24886610cca) (ReplayFast.packedGroup 6 0x2b404e8007075a003c03b800b07fa0e4c1c4804312c605440488897010a1f3c2278a7b0746087c2a38c77092e0f1422a8b03121e192c05e86af0972239c42a87e705ea32e41b0836501ee0c841428127002206fc0f3808c8133000c0028199015a0274005800f0046001c1c4804312c6119c05a844f079213ec2bf80990a121f3205ac003000a066400e80ad013a002c00783fd0046001c1c4804312c605443e0889500e623dc63b40ad803a001c007807700160ff41c98023071200140cc804312c6000c0a8853314da01a427d87c10afe026444b8c9916ee07f444d80a781522dec324409982a2119c03986f30de2240c39180a90df62de200ec023000e0e2400281990086258c0058003001e0544232801d00ea143c28587cd11a601cc64c86f303fa240c05440758332027200ec00b08ca003c1fe8023000e0e2400281990086258c0018151099e14cc27d801d00ea0b4464c8587037e07f411684b1184e06cc02888ef13c901d6003800b000600140cc800f0046010c00e850f071214cc27d846500ee258c0a887cf092e0e344bd84b7107a236c116855b038615b416286090b19007600280070712066429984fb0046000c00585fd0be600742c38b7711b9007600580030be617f430185e1000a001c2998023071206640218963001e05443e788d911b6125c050885501720bd400e80a90c96239c086805100a6208c11c8c1903ae15b4186855b03990076003800b0c0617cc46d85e10a660072011c00b0006003c0a880050332001c1d683890762008c38e86410f4e1ad42348099111a0e04023844f13a20f141fa83c9013a02c427d857f00ea1cb44578495061d026600383ad0046002c3d38003001e0544002840d0a1e22bc0908007075a1c740058469186a30cc458884b0bfa125414e80611611008e0058003001e05440028199000e0e241fe802301322ee4447844f13a20f2445c84fb043e31dc48186ad0a1222ec50b8587109a22f404fc29d178902660118007075a003c03b800b07fa0e4c0018151000a06641a984cf0712026404e809f014e02b414280b50f5e1e8c10f854718ee011c370839d18aa243c32581bf14261e742bf8587096a12e44cd862b050e1ecc3ca879f092a0bdc16f40b5800a000c0cc809d0016003c1fe8151000e0e24234829d052202d410f8c770ca61c644838ab31612148c24a84fb142e161c42b40b5912a120c0ba40ad800a003c0118099013e029c00583fd000605440cc8007071202b43d787a3043e31dc023844f0dc2120c48183c912221ab427d879d178a161c3d940ad800a000c0cc809d001e01dc00583fd072605444c281f1015231dc43481fd112a0af465d40a7800600140cc809d00160ff40a880070712225c3d888d3008e113c2348c77078a194c4c28907053a01cc42a80bf0f9d027e0018099086e000c002819901320274005800f07fa0544073807508820e9204ec353001618142fe809509150266011800b001e0ff40018151000a066400383890a66274427d87a30afe11a40348075112e30d46198899108e125414e80b70c6e2c2203ac46905560e945bc844312c101a600389d10016180c2fe8c6f112d008e003800f00ee002c1fe8393000605441d8802300d20e0c27786bb11c22dec32688bf015231dc0fe8209117220d429989ff0b2901a628580750046003c03b800b07fa0e4c0018151000a06643d7850f11a602542fe8495020231b44bd88d7050a0a74148883b0b3621a40ba834f035e01a204ac007071231cc39a88d480eb008c003800f00ee002c1fe8393000a066400183890a6613ec04a80990b0e027404f829d0f661254080897b0f6a01d43cd409f800e0e240cc853309f6161c50b807700160ff41c98857092a04044bd885900ea20a204ec005000e0e240cc853309f602642c38a17012a008c007807700160ff41c9800302a231b43ce87b3092a0bdc080897b12661ed43cd81fd13fd02662878095000a008c007807700160ff41c9800302a21ec428180990fce31b4142829d0522215443580a111b21254080897b11b602d441e4095800a001c1c481990a6613ec00780770016000c0a885fd0be6025450b85870f66215c46e829d026a07f410489ef107d025600580030be617f430185e1000e14cc007807702a21ec446c88db0142215414e8135003b07f4104856d0ab620f2007c005000e0eb4007801d0f0603a40aa80a6803b003c0038389000a06640218963036a000c1a9800b099e0eb41d8801d011e01543bf876f090a29ac2278cc1092e1e2c3708a7b0e4a0f241e2860508aa13ec05880bd0afe1de4284878d05a232644f1896b0b0e06fc0fe862b03021e3c04182870ef606bc1a88561011a021e2ef827d0262049a041c2f506ca269c35786ab0a4e19b434b810d04c6016c02fc3b3031101560038393071206640218963001603a40aa88950f8218142a383fb092e052428480e1112e0b4462e87dd097201c462c401d801e001400e878501d205da00ec00b07ee001c0078389000a0664021896308ca143c00e878d0ede125c0b0802180863264003839300162ddc61a822d0f221e3c06b8776803b002c23283f7000e0e4c1c480050332010c4b1800301d213f428588d3003a121c16886ed18ba01c43f2401d80161f3402b8072801f001400383ad001e1e0c0aa888d0a1e)))) (q (q (q (ReplayFast.packedGroup 6 0x760068199000e0e240018029001e258c00a800b003a00bc095888f112a1f042338533038213ec43b857f0c0601cc37986f112061c8c5bc828513ee070c40a81fd00a627c200ec01d14de1e2200ec00d001e03a407588ca801f00340018007001e00bc01587af13a21e8a007c00d000e003c0aa8038801f0034001800f0022004e3b680330efd003e00187af00662252006c007075a0034001816b006200d40a08122801b001c0018019002e00a40058389001e004c017802d0ff2200c5358805006e1fdc10f8605003a201c211810b079629ec3f884ff001a02ec3cb897d13da09cc3f687f3050a054c1798a0706561f52006c0070712003c0018013005a00bc3fc801d100e0e8c22a802902161fc453d86e108460f2c1e4800b006e32fc3fb8a6b100a12143ff83fd0122005426787b7092e02e417a803f050a0a1c0788b4b0b6231543f9800d0302161c3158351139e06c4024866d12b204245ac80f70fda049c0f381ea8093004c048800b099e00dc0078007075a000c016802f0ff212141c48029003a201c53d87b7007e0a145a581810fee042c3f882870fe61b842d88a6b18aa161c31589cf101215fc078800d0ffe125c1d1845508460f2c1e488050c0a087c65f88030a8e0ff435787170e76035c2b380cb0a4e07ac3f6403f800e000c009802d001e00bc3fc801d100e00a408587f1006e1fdc17a87ff0172002c24b8423079229ac4028605043e32fc401854707fa006c00a838906ca1ab435786ab0d521a9c481866d0dea1a5c4cd807116b2042403987ed08760674131825f09f606242c386731012199c07d85c4806f000c009802d1006003c01787f914d620142a384850ffe002c1fe801b0052007440382cf0d0e2a545a5834712f21f540948809097201c4044401d8006004c016800f005e1fe453580ec8027003c00180130ee61e2401a877f14d6074a009c00f000e004c00e80db100500760018007006a012407f4013801e001c1c4801300ce200a009c003006a144428b812a801f000c007802d0056078a007c00f000e000c05580370062314c3fc400f80061dcc018876c800b068c5e540038016001c1d68389000600140da8199001e22ac36788b70e0a007402189630f96125c0a4803f07fa004c02888cb00ea2bbc03984650a4101460058007075a0e240cc804312c61f2c0a488b7092e22ac2b2812b08ca284403984b70c0623445bb81148027001c1d6800f115600fc03b800b07fa000c00e8389000a066402189630f9605242798679036a1bcc37889030d2e02a463b809703fa084c4658051103e06240098bbd183227dc05880bd0afe0ba4142826310a100fe001800b001e001c1d6801d071200140cc804312c61f2c0a488b7092e1b6c32288ab07621e24074892902aa309446580750162224c428846505ea01cc377890711ce1ac4086851500b6045410a848705a232641b08c5d04561f8c1978838803b001c1d6800f116e22ac002800300161eb40a78469003a232c03a83fb007e1e2463b8653130a241c14e8b0910a2125405088ce807f001c1d6800f1156002c00e88cb07f6000c0028075116e1eb42348199071205544498515022a019401f822b1072153c0308b09092a233c29d873480c3001c1d688ab00160fec0a788b707121bcc0308713053a159c4288523150500fe002800f0006001c1d688b70f5a002c0a7801d119601d40aa889311560e3c28a8115007e0fec0cc89fb037a0a1415e81a110ce031c1f14065800e24a4031819903fa08544fe881f0182008e29f8065021e029200ec007075a003c45b800b0f5a1b3c38286db0c8a22ac00281b500060ec42b289d1112600443c4851f00ee0fdc234814f0c060aac030898500e602a463380968023001c1c481990a6605fa007c0050332000c1a9800b099e001c1d683890762003c04881510046010c4b180110e3a0eac3e286e5092e00744568075043e103c03782d1193206fc065850b111a1b8453d83a318aa29f44f184550afe161c0c0862b116204642e684c109b21bbc483899b0d62035a037c007075a00744568509115d00760058007075a1c741c481990086258c3e2849701aa15940918465003a32645bb822d116620cc2f9897a803b001c1d6850f115d00460118007071200140cc804312c603540058003001e05441fe80110d8a1f1c371801d117201d463b86530a16241c4478509090a1b8445d847b1536161c26e849d117900760038011001e01dc00583fd07260014011804300060544536888f0a1e22ec64c8b7703fa029c45f4011800e0eb4007807700160ff41c98023071200140cc804312c60354001815101220d4c267801d015a027404c80e100220b4464c810b037e07f40d080a90c92192c32989030c72239c4cd8719120e1ab4061898112d602c40048181023202d42a38ab3121e148c25a84fb0afe161c25883d308621b844f1862b00de10e405b80cb01b21f443dd82f7019d03660cc8007075a0e2406b885705ea0a1c65c836110da03dc19081af011a049a06bc2fd019f17141b085b50642177a065c1e90ac102de005815106ca02dc3e882f70f7502de005815106ca2c9417a885680df002c039806f09b902d60058151000e0ec43e68853012a125c2c282f5158a2c942e48053050e14bc06586550e0d0046011801d0132038400180050332) (ReplayFast.packedGroup 6 0x1efc3e787c105a2326408586eb089e1b8453d81bf18aa284c07980cb0f7611541e2857f0b0e060405887d10c56125401c8053050e1ef200bc0130006001c1d68027005e008c070801d009a02440068199071200a44b1800b001e0fec2b28015099e125c0a38031043e00dc22787250dc229ec1e483c508aa13ec058857f002e0b4464c85b112d6161c0df80cb030218ac02981b303ca27ac0f3812701ee047c335866f11ce240c39e86a916b2035c41240178016001c1d68003002a006c00783fb004e00740268497006201240098029001a066401b8389089e0f1405e83c909f600bc01180e10e4a115453d86e1043e051c04889630aca006400b84cf0b1a215417a88db007621ac12a828706ca13fc35686af13322f0c481866d06420c8c41e8b59197221d441180f7061a0b9a01dc2bb14ee070c0df8181019600ea024c4b716f6012201dc35104fa18b412b4037801e009c10f800b028e004c0018007005e008c070801d009a02440068199071200a44b183fb0aca00542678431112e0b4464c810b037e211c17a8009036621741108287102a0d9448d8b588013002c26780070712167c4be85af001213d42c38b4c8063002c24b80130006001c1d68027005e008c070801d009a02440068199071200a44b1800f07f615942678877110a1bac3708a7b05a2326408585af0b6211544b581bf03fa032c42285870c56060444382ff00622acc29388130442023401f81b28063001c1d6800f0aca032c1c4800300520034013802f10ee1b840058147009a0fec0cc80150e2e1c3c4ac899b16b2325c40985b50442177c1a881b2804700740268003000e009c017800d03320e24014801312c6002c00783fb0762119c01186db0f96224c35c8497028e113c1c083c9078a13ec0588b4e803b000c0038027005e00340cc83890052004c4b1800b001e0fec00d80150126007408a87cf112e151c0a3848d0102208c53b8b5902ba192403887e6803b000c0038027005e00340cc83890052004c4b1800b001e0fec00a80230f96224c0a38b19091a1bcc00e881e804f009c00788b70a16023a013c027009a004c06a800b001e0fec00681b50006005c00a8029006e014436d8789022a2204321848705a2326401d8c5d045611943f180311071014601b8027009a00340cc80070712000c014801312c6003c2b281b50016133c1d683b100a21dbc3c6877d092e052424382d11932042c0df81fd01961de405c850b0efe2a5453e86eb0dc2060422a85af13c615fc2c3862b0f1e020c143877b00a706bc046803e80a3003c006801300a2142c02a405182aa10f4007404d8026003c2b2800b0c0a17bc2fc848b1112221c2438b40806f0034001801301aa003c0da80230db6190c28a803a804f004c03e800c8027002c00783fb0aca00340cc81b5000e0eb4001801b002a00a426783890762004c048802f00561ea408b87a30a8e113c3708a7b07920f1427d80b10afe009c3d886eb1506161c22a879d01821ecc08184950bf200dc3d08039050a0a1c50981c3037e1e7c31580cb035e023401f8795097201c4024c6ed17e900fe1a8808680730bdc0a8821f0bf2269c1b285270d5a1aac481869718f6098c02f805c806f003c00580070006004c015800d005e1e8c1c48199089e0f2427d80270f62161c3d985f900520f1454180c1022e151c1fd801b002a2b8402c806d03fa04cc3cc86c30a4e312a013c003002600ac0078509022d00764818b588027002c00783fb001a066400380030036005c00a802907120074009844f02aa0f241e287890eda13ec0588469004e1e342418a830b0e24bc3bc878f092a04043c880350efa053c14e8a62806b0b3402540278006007400981550f12008e284800e803b2ee4019808e802700340038013125202c400785650006005c005801d00461e8c449887708d2151c0a780750a12225c01387c1017e00844238815053a0bcc10a88fa804f001c494800b07f606641c4810300e603043798a8313fa1c4c29189c88047003c001803301e90086003892900c6066401140138026000a00ec00f001a321400e821b0a2a003a00ec0030f6200cc44b400f801a06640da8007075a000c00a80290016133c1c483b1001e258c00e8021012200bc04282d1193207f4013809308461bac085804d152a29ac65f88830dc202541e2845510a625ac45c87cd019601d44f185bf092a161405881810c5600d41438869035e0d44046807e806b0bd44d38b250d5a1aac481869713e2098c029852f02b20622013c00f003a000c0038021005e0214095800b07fa00340cc83890052258c00d8015111e22543e081c1092e051c5bb8877113601a425b8c5a80430074007800d0006005c00a80290016009c1fb80211172234c3c58465090e024c1688c991106015c62e822b0fca20ec018c4b9065e277a010c00b001e007401383f7001a06640038389000600a44b180e90f121e143b7878d08ca125c010401d801a06640038389000600a400789630016168c00e839914d6113c0aa812b11721f341e483c50f16119c24b814709f602f42bf88530062122c44188f3053e2f72018c007001e29ac00681550f16002c0cc8389000600a44b187cd028e113c1fa8a7b073204ac242801b002a0b2c2468081123e070c41081b902ba07f4029883b0fca026c2aa807b0ca5)) (q (ReplayFast.packedGroup 6 0x5743a986490e9a153c0384013800600140ad40118006001428b86d6801f001c1d68003000a1b5c0058761001a0ff42bc8577086a00ac0a6801110fa0aac63b8939001d004600383ad000615dc2bc800d00161d841fe80050dae17fc0a6847500222fdc01584f1086a004c152875501de1d4410b80a90ca61c6448384db07c202842b385270ed1004e00383ad000615dc2bc800d00161d841fe80050dae17fc0a6847500222fdc015807709e210d42d387270e52240c4d786f51462025c07284dd042e041c3a8806d0e95004610e82ad1961001600383ad00061d84006807700160ff42788435000a29b43ae802f071e00443b3801510fa05440098bf700862ddc64c876b03fa08b425b87530aae243a009c007075a000c21a80110ece002c00284f1002a21f45f6800d02a230cc3aa8a6d0eba00bc3b08219053602a4325890312261ab4009836505ee2ea200ac007075a000c21a80110ece30cc3aa8761000a29b43ae838f001a00bc03b857909e215f40e082cf17c62fdc34387650eae1d340d280c9177d00460068007075a000c0028a6d0eba00bc29987610af215dc27884350016133c1c4823b002221f4301851b17ee0664021896309f61d2c00a85a7050a0a7c0e18755045a162c3a98769093a25ea00ac15107fa1c9c39489030dea02a459784dd03fa08243b5849d0ea6156c52887688023001c001800514da1d740e0808a800b001c299800b075a000c3b0800d07fa10d41c48749029a001443e801517ee06644e884fb0eba11cc0088c3317521d5417b85fd053a005c37b8364802f001c1d68003086a001443e800b0a660e2400a8bf7033213ec4e88011175217f4619875505ee30d43a4875d08e600340a6876107fa13c40fe821304121d443a9806b039630640eb89ff061607143b58759165e0c9c37786a305b5004600383ad00061d741cb800b001a1d240a6802b0ec20ff421a84cf0ece123c30182ab0021005600383ad000610d4002887d001600343a4814d00561d842bc857704320a9c054864b0c9a240c48987230d5a003c3b38c330eaa004c0628ba88027001c0018c330eaa14cc2bb857d07122ef427d8751030a2cda007c603196d001600383ad001a000c3a4802b0ec201dc2bc857d000a06644e8875d071e003c61982cd009e1d5450d87650342031c1458bbe801f002c00383ad00061d2400289d10eba11cc1cb8199001a0534015876107fa13c421a84cf0ece123c0078011050a0a9414c8a1b0eaa1d9407781af0ea21d4c10180a91212194c3a6890701a62cbc5a980af0ed5004623985790aee13c421a85a70e5226bc37a80e3165e2d4c06180c70ed612d423085a10ec9003e0058007075a000c4e8875d08e61d841c7800d029a00ac03b83fd012213c421a85e10bea17ac57387690ed6150c2ad811d014202343a987510eaa080c15280a9121e193425a84b90c621d3407180e50696030c059812502ae1d2a002c00b001a001c1d680030e92053401585330ec201dc04885790afa10d45fb80050ece30cc00f87550eca0a8406381a504ee1a7c481863d01520e3c0fe80410eb90016005800d029a001c29983ad00061d842bc8577071211d4156851b0eba107c4dd800107a61244002894311e5001600383ad00061d84006800b07fa146c3ae841f055a11d40a6802b0a6613c421a85e10bea1da42ba80a103fa08c411e875514621d4c3a88683000900360038003086a0e243a2800d0dae003c01e801117ee066404789630a2a1d9c24382d1193208ac0df81b314ae028c0044011800e000c3a2800d0dae314c28c875c801f001c1d680030ec2002c00686d707f61d1427884350e92003c3b38c530eba00cc239801110fa18140a7851917ee24a405880130e9602fc01087550ea20a7417982151379004e00380030e9215ec2bb84f1086a002c1c4810301822a0c05085230ed2127403c85c08023001c0018745086a003c3b38c530eba003401286d6801f000c00686d7086a1454047400d80061d1421a808f001e03a4066800c801f001c1d68003086a003c43e800b0ec20fdc2998389186212442bd85770e9200440198473029e2fdc153851b0ece285c3aa801305ee17f45308b088027001c0018389142e1d542bb84f10afa10d45d4876909f612b40c2874b01660982007c007000610d44c68aeb0022003604587668007001c1d6800f00261e0c0058003005e00ac091840f0aca00340cc838900521e9c4b1871d099e0ec41d58641111a1f1437286b5090a113c39286e114f6125c0a3838107920f1422a84fb016202f42bf884b002a22bc04982d1193216c44b5858710f606fc0fe80cb0bc2060431582f50232173402984c110c200645fa40158bfe3102009c00d02aa001c1d6800f000622ac44680330f4e03a4090400f801a066400180290016133c00383ad0712003c2b2801301aa258c0138091005e005445b86c5111e1f1c3718485089e1c943708a7b028e0f241e2845509f602f44268017009a21f410f82f50a1222ec23d82d1193216c44b58587037e032c0c088bd0c56127402988f310c6006648382871875005e0068015002622dc00780930a1222ea00ac003004e00bc00681b50046005400b86cf0e0a148200ac0130006001c1d68027005e008c070801d012200340cc83890052258c0078565036a005400584cf0762) (ReplayFast.packedGroup 4 0x1da42fc80130eba10c4239800101522424329874d120e2cbc26d84dd17de1dac25a849d0c1e00d41a5874b08a617645ab85bc8027001c1d6800300222fdc0cc800b001a05340158435001e1d9c00286d70ec201dc1fe84f10712011c24186eb15c200d41c581fd0ed612dc2a5890e8003001c0018435001e1d9c5a18199000a1b5c006800b099e0e240fe821715c21d44000853f00da2d32008c00b001a053400383ad000610d40078767000a1b5c3b0807707fa15e4278857d043a2ce432489030d321ab428c875d0022005443e82a706ca004c3b2818b0eaa0bcc5e287510a821da200ac003000a1b5c28c875d086a003c3b3801502be0a843aa4015800e0eb40018761001a01dc00583fd000a1b5c10e8b390c921cfc34c8435001e1d9c2bd857909e215f428c875d0906004400987650572012c3b584b70a961742009c0c702cd00460018435001e1d9c24180050dae13c400585e10bde17e45f78ba90b51003e0038003000a1b5c006857709e215f421a800b071217fc007874900222fdc0cc804312c61d2c0a380130eba12142278015078a21f405880bd043e28fc3aa82f517610056006800b000e0eb4001843509e2003c3a4838900222fdc021819912c61d2c0a380050dae1d8403b83fd090a123404083a30ea2295c0dc838b16b2))) (q (q (ReplayFast.packedGroup 3 0xe241b285190eba0114085875505ea0bcc3a58751033a258a008c007075a000c21a800f0ece00043a48487000a1b5c00687610af615e4278800b01260b3c5fb8687009600b410e874d0ed612e409d85ef0a9602a44ce85d08003001c1d68003000a1b5c0058761001a0ff42bd857709e210d4015814d000221f43028c770c96266c00885230a7614fc3b4875105f6170a008c007075a00340158003000a1b5c005876107fa053421a800110fa31dc48186ad043e003c3b3801117ee06641c484fb142e2ea404f87548003001c1d6800300222fdc005800d029a00ac21a800f0ece001436b876107fa024427884cf1686) (ReplayFast.packedGroup 2 0x6bc54d8181086202342c386eb0c56115401f40158c0a054410f83650d5a1aac481869718f6291c12f4013800610d4008887d001e1d9c0008749090e004c142828f05361d9437c87548027001c1d68003086a004443e80050dae0034005876107fa05440168c7712061ab4302821f00021d24007876709e2)) (q (ReplayFast.packedGroup 1 0x24403b80050dae003c3b380010e92121c008887d00262fdc0cc804305a2258c64c810b037e1d2c3aa80cb05ea0054143876501a2167c5268a570012) (ReplayFast.packedGroup 0 0x1c1d683890016133c00184350afa13c42bb8761001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28512 : (runProg 6 (evenMask 217) (s28512,get4 s28512 0) p28512).2 = 0 := by rfl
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1794 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1803 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2088 := (m.upC 40 0 [41, 56] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z4682 := (m.outerC [7, 41, 50] (by decide))
  have Z4767 := (m.outerC [11, 19, 50] (by decide))
  have Z4892 := (m.outerC [11, 41, 50] (by decide))
  have Z5082 := (m.outerC [13, 41, 50] (by decide))
  have Z5253 := (m.outerC [14, 41, 50] (by decide))
  have Z5406 := (m.outerC [19, 41, 50] (by decide))
  have Z5542 := (m.outerC [21, 41, 50] (by decide))
  have Z5662 := (m.outerC [22, 41, 50] (by decide))
  have Z5767 := (m.outerC [25, 41, 50] (by decide))
  have Z5858 := (m.outerC [26, 41, 50] (by decide))
  have Z5936 := (m.outerC [28, 41, 50] (by decide))
  have Z6002 := (m.outerC [31, 41, 50] (by decide))
  have Z6057 := (m.outerC [35, 41, 50] (by decide))
  have Z6102 := (m.outerC [37, 41, 50] (by decide))
  have Z6138 := (m.outerC [38, 41, 50] (by decide))
  have Z6179 := (m.outerC [41, 47, 50] (by decide))
  have Z6189 := (m.outerC [41, 50, 55] (by decide))
  have Z6190 := (m.outerC [41, 50, 59] (by decide))
  have Z6191 := (m.outerC [41, 50, 61] (by decide))
  have Z6192 := (m.outerC [41, 50, 62] (by decide))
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
  have Z6349 := (m.outerC [13, 25] (by decide))
  have Z6350 := (m.outerC [13, 26] (by decide))
  have Z6352 := (m.outerC [13, 31] (by decide))
  have Z6353 := (m.outerC [13, 35] (by decide))
  have Z6354 := (m.outerC [13, 37] (by decide))
  have Z6355 := (m.outerC [13, 38] (by decide))
  have Z6356 := (m.outerC [13, 41] (by decide))
  have Z6358 := (m.outerC [13, 47] (by decide))
  have Z6360 := (m.outerC [13, 50] (by decide))
  have Z6361 := (m.outerC [13, 55] (by decide))
  have Z6362 := (m.outerC [13, 59] (by decide))
  have Z6363 := (m.outerC [13, 61] (by decide))
  have Z6364 := (m.outerC [13, 62] (by decide))
  have Z6365 := (m.outerC [14, 19] (by decide))
  have Z6366 := (m.outerC [14, 21] (by decide))
  have Z6369 := (m.outerC [14, 26] (by decide))
  have Z6371 := (m.outerC [14, 31] (by decide))
  have Z6372 := (m.outerC [14, 35] (by decide))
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
  have Z6404 := (m.outerC [21, 26] (by decide))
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
  have Z6449 := (m.outerC [25, 62] (by decide))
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
  have Z6472 := (m.outerC [28, 50] (by decide))
  have Z6474 := (m.outerC [28, 59] (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u107 (R u105 Z2101 105) 107)
  have u43 := (R u107 Z2170 107)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u33 := Z3893
  have u97 := Z3894
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u50 := (R u114 Z2522 114)
  have good : Claims4 f s28512 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1203,Z2041,Z3282⟩,⟨⟨(R u3 Z318 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6484 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u3 Z318 3),(R u3 Z318 3)⟩,Z1411,(R u107 Z2256 107),Z3512⟩,⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z1546,(R u52 (R u49 Z2578 49) 52),Z3773⟩,⟨Z827,(R (R (R Z1754 u2 2) u33 33) u50 50),Z2958,(R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,Z1228,Z2069,Z3307⟩,⟨⟨Z396,(R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z396,Z396⟩,Z1427,Z2347,Z3578⟩,⟨Z773,Z1572,(R u52 (R Z2652 u50 50) 52),Z3859⟩,⟨Z936,(R Z1886 u116 116),(R u107 Z3044 107),(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z180 66),(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z180 66),(R u66 Z180 66)⟩,Z1244,(R u41 Z2123 41),Z3349⟩,⟨⟨(R (R Z508 u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (R Z6535 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,Z1450,(R (R Z2408 u43 43) u45 45),Z3656⟩,⟨Z789,Z1603,Z2780,Z3881⟩,⟨(R Z1040 u116 116),(R u37 Z1934 37),Z3179,(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z285 66),(R (R (R (R (R (R (R (R (R (R (R Z6454 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z285 66),(R u66 Z285 66)⟩,Z1331,(R u107 Z2221 107),Z3436⟩,⟨Z589,Z1499,Z2471,Z3712⟩,⟨Z811,Z1649,(R (R Z2836 u115 115) u117 117),(R (R Z6138 u106 106) u115 115)⟩,⟨Z1173,(R u37 Z1991 37),Z3264,(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1209,Z2045,Z3292⟩,⟨⟨Z336,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z336,Z336⟩,Z1415,Z2266,Z3530⟩,⟨Z694,Z1552,(R u52 Z2633 52),Z3817⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u114 (R u66 Z1776 66) 114),(R u114 Z2987 114),(R (R (R (R (R (R (R (R (R (R (R (R Z6319 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z141,Z141⟩,Z1232,Z2073,Z3312⟩,⟨⟨Z402,(R (R (R (R (R (R (R (R (R (R (R Z6512 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z402,Z402⟩,Z1431,Z2370,Z3615⟩,⟨Z777,Z1577,Z2750,Z3863⟩,⟨(R u3 Z953 3),(R u37 Z1892 37),(R Z3099 u116 116),(R (R (R (R (R (R (R (R (R (R (R (R Z6336 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z184,(R (R (R (R (R (R (R (R (R (R (R Z6439 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z184,Z184⟩,Z1248,(R u41 Z2127 41),Z3392⟩,⟨⟨(R u3 Z529 3),(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z529 3),(R u3 Z529 3)⟩,Z1455,Z2418,Z3672⟩,⟨Z793,Z1607,Z2794,(R (R Z4892 u106 106) u115 115)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u101 Z1953 101),Z3184,(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z291 66),(R u66 Z291 66)⟩,Z1349,Z2236,Z3452⟩,⟨Z603,Z1519,Z2484,Z3755⟩,⟨Z815,Z1660,Z2886,(R (R Z6191 u106 106) u115 115)⟩,⟨Z1181,(R u101 Z2005 101),Z3268,(R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1213,Z2061,Z3298⟩,⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z353,Z353⟩,Z1419,Z2329,Z3542⟩,⟨Z710,Z1557,(R u52 Z2637 52),Z3828⟩,⟨(R u66 Z921 66),(R u3 Z1794 3),Z3004,(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z149 3),(R (R (R (R (R (R (R (R (R (R (R Z6424 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z149 3),(R u3 Z149 3)⟩,Z1236,Z2081,Z3333⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R Z6517 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,Z1442,(R (R Z2378 u106 106) u109 109),Z3619⟩,⟨Z781,Z1581,(R u114 Z2771 114),Z3868⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z1924,(R Z3103 u116 116),(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z247,(R (R (R (R (R (R (R (R (R (R (R (R Z6445 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z247,Z247⟩,(R (R Z1280 u9 9) u17 17),(R u107 (R u105 Z2199 105) 107),Z3397⟩,⟨⟨(R u107 Z548 107),(R (R (R (R (R (R (R (R (R (R (R (R Z6548 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1459,Z2441,Z3683⟩,⟨Z797,Z1617,Z2804,(R (R Z5542 u106 106) u115 115)⟩,⟨Z1117,(R u101 Z1959 101),Z3232,(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z300,Z300⟩,Z1360,Z2240,Z3460⟩,⟨Z615,Z1526,(R u49 Z2496 49),Z3760⟩,⟨Z819,Z1671,Z2890,(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1187,(R u101 Z2019 101),Z3273,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6409 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,Z1218,Z2065,Z3303⟩,⟨⟨Z376,(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z376,Z376⟩,Z1423,Z2343,Z3572⟩,⟨Z724,Z1562,(R u52 Z2647 52),Z3832⟩,⟨(R u114 (R u66 Z925 66) 114),Z1837,(R Z3020 u43 43),(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z159,(R (R (R (R (R (R (R (R (R (R (R (R Z6430 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z159,Z159⟩,Z1240,(R u41 Z2118 41),Z3340⟩,⟨⟨Z478,(R (R (R (R (R (R (R (R (R (R (R (R Z6523 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z478,Z478⟩,Z1446,Z2391,Z3639⟩,⟨Z785,Z1592,Z2776,Z3877⟩,⟨Z1036,(R u37 Z1929 37),(R (R Z3131 u45 45) u53 53),(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z267,(R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z267,Z267⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u107 (R u105 Z2209 105) 107),Z3430⟩,⟨⟨Z577,(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z577,Z577⟩,Z1485,Z2459,Z3701⟩,⟨Z807,Z1643,Z2821,(R (R Z5936 u106 106) u115 115)⟩,⟨Z1146,(R u37 Z1980 37),Z3260,(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z308,Z308⟩,Z1385,(R Z2244 u43 43),Z3496⟩,⟨Z621,Z1533,(R u114 (R u113 Z2557 113) 114),Z3764⟩,⟨Z823,Z1675,(R u49 (R u41 Z2907 41) 49),(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1193,Z2037,Z3278,(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6397 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1204,Z2042,Z3283⟩,⟨⟨(R u3 Z319 3),(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z319 3),(R u3 Z319 3)⟩,Z1412,(R u107 Z2257 107),Z3514⟩,⟨Z671,Z1547,(R u52 (R u49 Z2579 49) 52),Z3774⟩,⟨Z828,(R (R (R Z1756 u2 2) u33 33) u50 50),Z2962,(R (R (R (R (R (R (R (R (R (R (R Z6314 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,Z1229,Z2070,Z3308⟩,⟨⟨Z399,(R (R (R (R (R (R (R (R (R (R (R Z6507 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z399,Z399⟩,Z1428,Z2348,Z3591⟩,⟨Z774,Z1573,Z2734,Z3860⟩,⟨(R u3 Z942 3),(R Z1887 u116 116),Z3052,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z181 66),(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z181 66),(R u66 Z181 66)⟩,Z1245,(R u41 Z2124 41),Z3357⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z512,Z512⟩,Z1452,(R u107 Z2413 107),Z3661⟩,⟨Z790,Z1604,Z2787,Z3884⟩,⟨(R Z1041 u116 116),Z1950,Z3180,(R (R (R (R (R (R (R (R (R (R (R Z6354 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6455 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u66 Z286 66),(R u66 Z286 66)⟩,Z1333,Z2223,Z3437⟩,⟨Z590,Z1500,Z2477,Z3725⟩,⟨Z812,Z1650,(R (R Z2839 u115 115) u117 117),(R (R Z6179 u106 106) u115 115)⟩,⟨Z1174,(R u37 Z1992 37),Z3265,(R (R (R (R (R (R (R (R (R (R (R (R Z6379 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1210,Z2046,Z3295⟩,⟨⟨Z346,(R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z346,Z346⟩,Z1416,Z2267,Z3536⟩,⟨Z695,Z1553,(R u52 Z2634 52),Z3823⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z1784,(R u114 Z2990 114),(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z146 3),(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z146 3),(R u3 Z146 3)⟩,Z1233,Z2074,Z3314⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R (R Z6514 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z403,Z403⟩,Z1432,Z2371,Z3616⟩,⟨Z778,Z1578,Z2754,Z3864⟩,⟨(R u3 Z955 3),(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),(R Z3100 u116 116),(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z185,(R (R (R (R (R (R (R (R (R (R (R Z6440 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z185,Z185⟩,Z1252,Z2143,Z3393⟩,⟨⟨(R (R Z535 u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R (R Z6545 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R Z535 u9 9) u43 43),(R (R Z535 u9 9) u43 43)⟩,Z1456,(R u107 Z2425 107),Z3675⟩,⟨Z794,Z1608,Z2795,(R (R Z5082 u106 106) u115 115)⟩,⟨Z1070,(R u101 Z1954 101),Z3210,(R (R (R (R (R (R (R (R (R (R (R (R Z6360 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z292 66),(R u66 Z292 66)⟩,Z1354,Z2237,Z3455⟩,⟨Z612,Z1520,Z2485,Z3756⟩,⟨Z816,Z1668,(R Z2887 u116 116),(R (R Z6192 u106 106) u115 115)⟩,⟨Z1183,(R u101 Z2006 101),Z3270,(R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z87 66),(R u66 Z87 66)⟩,Z1215,Z2062,Z3299⟩,⟨⟨Z356,(R (R (R (R (R (R (R (R (R (R (R (R Z6495 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z356,Z356⟩,Z1420,Z2340,Z3553⟩,⟨Z718,Z1559,(R u52 Z2638 52),Z3829⟩,⟨(R u114 Z922 114),(R u3 Z1803 3),Z3006,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z150 3),(R (R (R (R (R (R (R (R (R (R (R Z6425 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z150 3),(R u3 Z150 3)⟩,Z1237,Z2082,Z3335⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R Z6518 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z471,Z471⟩,Z1443,(R (R Z2380 u106 106) u109 109),Z3620⟩,⟨Z782,Z1582,(R u114 Z2772 114),Z3874⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u37 Z1926 37),(R Z3104 u116 116),(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z261,(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z261,Z261⟩,Z1281,(R u107 (R u105 Z2200 105) 107),Z3399⟩,⟨⟨(R u107 Z557 107),(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1460,Z2456,Z3684⟩,⟨Z804,Z1625,Z2805,(R (R Z5662 u106 106) u115 115)⟩,⟨Z1121,Z1976,Z3233,(R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z305 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6472 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u3 Z305 3),(R u3 Z305 3)⟩,Z1382,Z2241,Z3488⟩,⟨Z616,Z1530,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u53 53),Z3761⟩,⟨Z820,Z1672,(R Z2891 u116 116),(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1189,Z2028,Z3274,(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6410 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,Z1219,Z2066,Z3304⟩,⟨⟨Z377,(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z377,Z377⟩,Z1424,Z2344,Z3574⟩,⟨Z740,Z1564,(R u52 Z2648 52),Z3852⟩,⟨(R u114 Z927 114),Z1859,(R u107 Z3031 107),(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R Z167 u2 2),(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z167 u2 2),(R Z167 u2 2)⟩,Z1241,(R u41 Z2120 41),Z3343⟩,⟨⟨(R u66 Z496 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6524 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u66 Z496 66),(R u66 Z496 66)⟩,Z1447,Z2392,Z3652⟩,⟨Z786,Z1599,(R u114 Z2777 114),Z3878⟩,⟨(R Z1037 u116 116),(R u37 Z1930 37),Z3135,(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1307,(R u107 (R u105 Z2210 105) 107),Z3432⟩,⟨⟨Z586,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z586,Z586⟩,Z1488,Z2460,Z3703⟩,⟨Z808,Z1646,Z2822,(R (R Z6002 u106 106) u115 115)⟩,⟨Z1147,(R u37 Z1981 37),Z3261,(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z309,(R (R (R (R (R (R (R (R (R (R (R Z6479 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z309,Z309⟩,Z1397,(R Z2247 u43 43),Z3508⟩,⟨(R (R (R Z644 u5 5) u9 9) u45 45),Z1534,(R (R u114 Z2574 114) u116 116),Z3765⟩,⟨Z824,Z1676,(R u49 (R u41 Z2910 41) 49),(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1199,Z2038,Z3279,(R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1206,Z2043,Z3284⟩,⟨⟨Z334,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z334,Z334⟩,Z1413,(R u107 Z2258 107),Z3525⟩,⟨Z688,Z1548,(R u49 Z2588 49),Z3793⟩,⟨Z883,(R u66 Z1770 66),Z2965,(R (R (R (R (R (R (R (R (R (R (R (R Z6315 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,Z1230,Z2071,Z3309⟩,⟨⟨Z400,(R (R (R (R (R (R (R (R (R (R (R Z6508 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z400,Z400⟩,Z1429,Z2349,Z3613⟩,⟨Z775,Z1574,Z2748,Z3861⟩,⟨(R u3 Z944 3),(R Z1888 u116 116),(R u52 Z3070 52),(R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z182 66),(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z182 66),(R u66 Z182 66)⟩,Z1246,(R u41 Z2125 41),Z3378⟩,⟨⟨(R u3 Z517 3),(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z517 3),(R u3 Z517 3)⟩,Z1453,(R u107 Z2414 107),Z3663⟩,⟨Z791,Z1605,Z2792,(R (R Z4682 u106 106) u115 115)⟩,⟨Z1042,(R u101 Z1951 101),Z3181,(R (R (R (R (R (R (R (R (R (R (R Z6355 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z289,(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z289,Z289⟩,Z1343,Z2234,Z3439⟩,⟨Z591,Z1511,Z2482,Z3752⟩,⟨Z813,Z1651,Z2840,(R (R Z6189 u106 106) u115 115)⟩,⟨Z1179,Z2002,Z3266,(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1211,Z2048,Z3296⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1417,Z2268,Z3539⟩,⟨Z697,Z1554,(R u52 Z2635 52),Z3826⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z1790,(R (R Z2995 u106 106) u121 121),(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z147 3),(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z147 3),(R u3 Z147 3)⟩,Z1234,Z2075,Z3316⟩,⟨⟨Z404,(R (R (R (R (R (R (R (R (R (R (R Z6515 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z404,Z404⟩,Z1433,Z2375,Z3617⟩,⟨Z779,Z1579,(R (R Z2756 u50 50) u53 53),Z3866⟩,⟨(R u3 Z956 3),(R u101 Z1908 101),Z3101,(R (R (R (R (R (R (R (R (R (R (R (R Z6340 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨Z187,(R (R (R (R (R (R (R (R (R (R (R (R Z6441 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z187,Z187⟩,Z1254,(R u107 (R u105 Z2197 105) 107),Z3394⟩,⟨⟨Z544,(R (R (R (R (R (R (R (R (R (R (R (R Z6546 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z544,Z544⟩,Z1457,(R u107 Z2427 107),Z3679⟩,⟨Z795,Z1615,Z2796,(R (R Z5253 u106 106) u115 115)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u101 Z1955 101),Z3211,(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z293,(R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z293,Z293⟩,Z1357,Z2238,Z3456⟩,⟨Z613,Z1521,Z2486,Z3758⟩,⟨Z817,Z1669,(R Z2888 u116 116),(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1184,(R u101 Z2007 101),Z3271,(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,Z1216,Z2063,Z3301⟩,⟨⟨Z374,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z374,Z374⟩,Z1421,Z2341,Z3564⟩,⟨Z722,Z1560,(R u52 Z2645 52),Z3830⟩,⟨(R u66 Z923 66),(R u107 Z1815 107),Z3008,(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z151 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6426 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u3 Z151 3),(R u3 Z151 3)⟩,Z1238,(R u41 Z2088 41),Z3337⟩,⟨⟨Z472,(R (R (R (R (R (R (R (R (R (R (R (R Z6520 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z472,Z472⟩,Z1444,Z2382,Z3632⟩,⟨Z783,Z1585,(R u114 Z2773 114),Z3875⟩,⟨Z989,(R u37 Z1927 37),Z3105,(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z262,(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z262,Z262⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u107 (R u105 Z2207 105) 107),Z3422⟩,⟨⟨Z565,(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z565,Z565⟩,Z1461,Z2457,Z3688⟩,⟨Z805,Z1626,Z2806,(R (R Z5767 u106 106) u115 115)⟩,⟨Z1142,Z1977,Z3234,(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z306 3),(R (R (R (R (R (R (R (R (R (R (R Z6474 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z306 3),(R u3 Z306 3)⟩,Z1383,Z2242,Z3489⟩,⟨Z617,Z1531,(R u114 (R u113 Z2553 113) 114),Z3762⟩,⟨Z821,Z1673,(R Z2892 u116 116),(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1190,Z2030,Z3276,(R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,Z1220,Z2067,Z3305⟩,⟨⟨Z378,(R (R (R (R (R (R (R (R (R (R (R Z6503 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z378,Z378⟩,Z1425,Z2345,Z3575⟩,⟨Z743,Z1565,(R u52 (R Z2649 u50 50) 52),Z3854⟩,⟨(R u114 (R u66 Z928 66) 114),(R Z1884 u116 116),Z3032,(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z178 66),(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z178 66),(R u66 Z178 66)⟩,Z1242,(R u41 Z2121 41),Z3345⟩,⟨⟨(R u66 Z499 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6525 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u66 Z499 66),(R u66 Z499 66)⟩,Z1448,Z2402,Z3653⟩,⟨Z787,Z1601,(R u114 Z2778 114),Z3879⟩,⟨(R Z1038 u116 116),(R u37 Z1931 37),(R (R (R Z3156 u109 109) u117 117) u121 121),(R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z1329,(R u107 (R u105 Z2211 105) 107),Z3433⟩,⟨⟨Z587,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z587,Z587⟩,Z1494,Z2461,Z3706⟩,⟨Z809,Z1647,Z2823,(R (R Z6057 u106 106) u115 115)⟩,⟨Z1148,(R u37 Z1988 37),Z3262,(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z310,(R (R (R (R (R (R (R (R (R (R (R (R Z6480 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z310,Z310⟩,Z1409,(R u107 Z2254 107),Z3509⟩,⟨Z647,Z1535,(R u52 (R u49 Z2576 49) 52),Z3767⟩,⟨Z825,Z1731,(R u49 (R u41 Z2913 41) 49),(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1201,Z2039,Z3280,(R (R (R (R (R (R (R (R (R (R (R Z6392 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1207,Z2044,Z3291⟩,⟨⟨Z335,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z335,Z335⟩,Z1414,(R u107 Z2259 107),Z3528⟩,⟨Z689,Z1551,(R u49 Z2589 49),Z3810⟩,⟨Z894,(R u114 (R u66 Z1773 66) 114),(R u114 Z2983 114),(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z113 3),(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z113 3),(R u3 Z113 3)⟩,Z1231,Z2072,Z3310⟩,⟨⟨Z401,(R (R (R (R (R (R (R (R (R (R (R Z6509 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z401,Z401⟩,Z1430,Z2369,Z3614⟩,⟨Z776,Z1576,Z2749,Z3862⟩,⟨(R u3 Z946 3),(R Z1889 u116 116),Z3075,(R (R (R (R (R (R (R (R (R (R (R Z6335 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z183 66),(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z183 66),(R u66 Z183 66)⟩,Z1247,(R u41 Z2126 41),Z3380⟩,⟨⟨(R u3 Z520 3),(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z520 3),(R u3 Z520 3)⟩,Z1454,(R u107 Z2415 107),Z3665⟩,⟨Z792,Z1606,Z2793,(R Z4767 u115 115)⟩,⟨Z1044,(R u101 Z1952 101),Z3182,(R (R (R (R (R (R (R (R (R (R (R (R Z6356 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6459 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u66 Z290 66),(R u66 Z290 66)⟩,Z1346,Z2235,Z3441⟩,⟨Z594,Z1513,Z2483,Z3753⟩,⟨Z814,Z1659,Z2864,(R (R Z6190 u106 106) u115 115)⟩,⟨Z1180,(R u101 Z2004 101),Z3267,(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1212,Z2050,Z3297⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R (R (R (R (R (R (R (R (R (R Z6491 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1418,(R Z2275 u106 106),Z3540⟩,⟨Z709,Z1556,(R u52 Z2636 52),Z3827⟩,⟨Z920,(R u3 Z1791 3),Z2999,(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z148 3),(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z148 3),(R u3 Z148 3)⟩,Z1235,Z2076,Z3331⟩,⟨⟨Z405,(R (R (R (R (R (R (R (R (R (R (R Z6516 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z405,Z405⟩,Z1441,(R (R Z2376 u106 106) u109 109),Z3618⟩,⟨Z780,Z1580,(R (R Z2757 u50 50) u53 53),Z3867⟩,⟨Z967,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),(R Z3102 u116 116),(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z192 u67 67),(R Z192 u67 67)⟩,Z1255,(R u107 (R u105 Z2198 105) 107),Z3395⟩,⟨⟨(R u107 Z545 107),(R (R (R (R (R (R (R (R (R (R (R (R Z6547 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1458,Z2435,Z3680⟩,⟨Z796,Z1616,Z2797,(R (R Z5406 u106 106) u115 115)⟩,⟨Z1095,(R u101 Z1958 101),Z3221,(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1359,Z2239,Z3458⟩,⟨Z614,Z1523,Z2487,Z3759⟩,⟨Z818,Z1670,(R Z2889 u116 116),(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1186,(R u101 Z2016 101),Z3272,(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R (R (R (R (R (R (R (R (R (R (R Z6408 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,Z1217,Z2064,Z3302⟩,⟨⟨Z375,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z375,Z375⟩,Z1422,Z2342,Z3566⟩,⟨Z723,Z1561,(R u52 Z2646 52),Z3831⟩,⟨(R u114 Z924 114),(R (R (R Z1833 u67 67) u97 97) u115 115),Z3017,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z158,(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z158,Z158⟩,Z1239,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u43 43) u45 45),Z3339⟩,⟨⟨Z475,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6522 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),Z475,Z475⟩,Z1445,Z2390,Z3637⟩,⟨Z784,Z1591,Z2774,Z3876⟩,⟨Z1010,(R u37 Z1928 37),Z3109,(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z263,(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z263,Z263⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u107 (R u105 Z2208 105) 107),Z3424⟩,⟨⟨Z571,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z571,Z571⟩,Z1466,Z2458,Z3697⟩,⟨Z806,Z1636,Z2807,(R (R Z5858 u106 106) u115 115)⟩,⟨Z1144,(R u37 Z1979 37),Z3258,(R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z307 3),(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z307 3),(R u3 Z307 3)⟩,Z1384,Z2243,Z3495⟩,⟨Z618,Z1532,(R u114 (R u113 Z2556 113) 114),Z3763⟩,⟨Z822,Z1674,(R u49 (R u41 Z2901 41) 49),(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1192,Z2035,Z3277,(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6414 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,Z1221,Z2068,Z3306⟩,⟨⟨Z379,(R (R (R (R (R (R (R (R (R (R (R (R Z6505 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z379,Z379⟩,Z1426,Z2346,Z3577⟩,⟨Z749,Z1568,(R u52 (R Z2650 u50 50) 52),Z3858⟩,⟨(R u114 (R u66 Z929 66) 114),Z1885,(R u107 Z3035 107),(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z179 66),(R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z179 66),(R u66 Z179 66)⟩,Z1243,(R u41 Z2122 41),Z3347⟩,⟨⟨(R u66 Z502 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6526 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u66 Z502 66),(R u66 Z502 66)⟩,Z1449,(R (R Z2405 u43 43) u45 45),Z3654⟩,⟨Z788,Z1602,(R u114 Z2779 114),Z3880⟩,⟨(R Z1039 u116 116),(R u37 Z1933 37),Z3158,(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z284 66),(R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z284 66),(R u66 Z284 66)⟩,Z1330,(R u107 (R u105 Z2212 105) 107),Z3434⟩,⟨Z588,Z1498,Z2464,Z3708⟩,⟨Z810,Z1648,(R (R Z2834 u115 115) u117 117),(R (R Z6102 u106 106) u115 115)⟩,⟨Z1171,(R u37 Z1990 37),Z3263,(R (R (R (R (R (R (R (R (R (R (R (R Z6375 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z317 3),(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z317 3),(R u3 Z317 3)⟩,Z1410,(R u107 Z2255 107),Z3510⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1538,(R u52 (R u49 Z2577 49) 52),Z3771⟩,⟨Z826,Z1742,Z2946,(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1202,Z2040,Z3281,(R (R (R (R (R (R (R (R (R (R (R (R Z6393 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28512 ok28512)
