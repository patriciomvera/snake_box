import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s16275 : Store4 := (node (node (node (node (node (lf 1155209) (lf 134702859460787) (lf 106390194929471083827036192) (lf 14362591262)) (node (lf 82209907429028706310520840) (lf 35738221977629) (lf 9445818464107210014928) (lf 82209907429028706310520840)) (node (lf 18144022437905) (lf 9445602264933595545776) (lf 70927023841393) (lf 18144022437905)) (node (lf 102816082665643) (lf 1761493) (lf 3440941) (lf 102816082665643))) (node (node (lf 319503) (lf 35737953558581) (lf 2023623) (lf 14228652096)) (node (lf 14295441557) (lf 139100905971869) (lf 136905775308983) (lf 14295441557)) (node (lf 88521357631641) (lf 99135754527523827993837576) (lf 70926620958785) (lf 88521357631641)) (node (lf 8781505959783715618958) (lf 14430036119) (lf 3359035) (lf 8781505959783715618958))) (node (node (lf 40134926082057) (lf 35737953443865) (lf 136905372803241) (lf 40134926082057)) (node (lf 1253401) (lf 69823216607263) (lf 9445854497302812360888) (lf 1253401)) (node (lf 106113677861009) (lf 6241755149) (lf 141304224555201) (lf 106113677861009)) (node (lf 62126769446957) (lf 136903762026697) (lf 3514795) (lf 62126769446957))) (node (node (lf 11611021453) (lf 136902151184565) (lf 1974511) (lf 11611021453)) (node (lf 6936696433977169445004) (lf 140200551833775) (lf 9445872513900345000124) (lf 6936696433977169445004)) (node (lf 12282355879) (lf 62128917192781) (lf 3522833) (lf 12282355879)) (node (lf 97318390276241) (lf 138553297895580) (lf 3416479) (lf 97318390276241)))) (node (node (node (lf 1220749) (lf 1396149973103861782) (lf 9445746397716005191888) (lf 105564659515436)) (node (lf 6493974569610265067656) (lf 68723839311901) (lf 9445818464106941382832) (lf 6493974569610265067656)) (node (lf 53328528793617) (lf 1613893) (lf 70927023808577) (lf 53328528793617)) (node (lf 130304007577741) (lf 16443449557) (lf 3457327) (lf 130304007577741))) (node (node (lf 581671) (lf 35737953558569) (lf 1908841) (lf 1736780)) (node (lf 1237015) (lf 35738356211759) (lf 16577650871) (lf 1237015)) (node (lf 88521357598865) (lf 7969930299079227113608) (lf 141304359002305) (lf 88521357598865)) (node (lf 26941189365777) (lf 53332287234073) (lf 3473729) (lf 26941189365777))) (node (node (lf 11342651529) (lf 106115288719541) (lf 1941613) (lf 11342651529)) (node (lf 84628054252200188107210760) (lf 140200686117051) (lf 9445854496202495295672) (lf 84628054252200188107210760)) (node (lf 1351717) (lf 1958097) (lf 141303419248833) (lf 1351717)) (node (lf 62125695639569) (lf 9150593986187843141784) (lf 3457393) (lf 62125695639569))) (node (node (lf 2080514063) (lf 106115288604825) (lf 16175194287) (lf 2080514063)) (node (lf 86441664234464075638292494) (lf 35738356260897) (lf 70927023595583) (lf 86441664234464075638292494)) (node (lf 89462576903014139050622984) (lf 53331750363153) (lf 3473689) (lf 89462576903014139050622984)) (node (lf 132503030833297) (lf 140202833862871) (lf 3539325) (lf 132503030833297)))) (node (node (node (lf 1613973) (lf 105015777091735) (lf 9445746397715736690848) (lf 14228504622)) (node (lf 7674638256168252850312) (lf 106115557187757) (lf 136905641074869) (lf 7674638256168252850312)) (node (lf 53328528777241) (lf 1646791) (lf 70926889590897) (lf 53328528777241)) (node (lf 1433647) (lf 16443416725) (lf 3506485) (lf 1433647))) (node (node (lf 2751602697) (lf 66524279136297) (lf 66527500509225) (lf 16644735096)) (node (lf 100615985504407) (lf 69823350956079) (lf 1693423836756508728) (lf 100615985504407)) (node (lf 123705863954577) (lf 8560262142083443753096) (lf 141304358904033) (lf 123705863954577)) (node (lf 62125695688745) (lf 136904298930391) (lf 3424585) (lf 62125695688745))) (node (node (lf 110512261177481) (lf 106115288719529) (lf 68726792233005) (lf 110512261177481)) (node (lf 7969822190145161576596) (lf 106115691307167) (lf 1711438235534458972) (lf 7969822190145161576596)) (node (lf 12148088997) (lf 1958111) (lf 3514795) (lf 12148088997)) (node (lf 97318524526737) (lf 53332555702301) (lf 3375481) (lf 97318524526737))) (node (node (lf 96217938927759) (lf 7084382990303170461848) (lf 17114718383) (lf 96217938927759)) (node (lf 8191210140627843104918) (lf 96718788228421268288241712) (lf 9445881521099734106334) (lf 8191210140627843104918)) (node (lf 89464347826477860678565896) (lf 16174948553) (lf 3359007) (lf 89464347826477860678565896)) (node (lf 132504104607889) (lf 140202833862815) (lf 3473791) (lf 132504104607889)))) (node (node (node (lf 188425) (lf 9076626847213796245654) (lf 1908935) (lf 14228570166)) (node (lf 10537345173) (lf 106115557073053) (lf 140204444672215) (lf 10537345173)) (node (lf 35736342700049) (lf 57730333745223) (lf 70926889525313) (lf 35736342700049)) (node (lf 105015240155303) (lf 16577667287) (lf 3424567) (lf 105015240155303))) (node (node (lf 4899282953) (lf 66524816023605) (lf 16712016073) (lf 16107880560)) (node (lf 100066162573463) (lf 69823216705567) (lf 13872528070709319761976) (lf 100066162573463)) (node (lf 123705863938201) (lf 6241755205) (lf 141304224751841) (lf 123705863938201)) (node (lf 35737416605737) (lf 136903762043033) (lf 3408225) (lf 35737416605737))) (node (node (lf 42333143965709) (lf 136901614297257) (lf 16913375404) (lf 42333143965709)) (node (lf 32437673631771) (lf 105015911309471) (lf 139105067245805) (lf 32437673631771)) (node (lf 3691323431) (lf 1712209) (lf 3408145) (lf 3691323431)) (node (lf 106114751783057) (lf 123709890928797) (lf 3473785) (lf 106114751783057))) (node (node (lf 95668115996815) (lf 103916399648939) (lf 111225344864161882050265136) (lf 95668115996815)) (node (lf 18144022470681) (lf 106115691323553) (lf 9445881518900173848766) (lf 18144022470681)) (node (lf 8560081976655523119240) (lf 16174948497) (lf 3424553) (lf 8560081976655523119240)) (node (lf 1387141674337476644) (lf 17114587295) (lf 14362542104) (lf 1387141674337476644))))) (node (node (node (node (lf 1220745) (lf 9002857885867424645268) (lf 106390194929469984315408416) (lf 14228455464)) (node (lf 82209907429036952849072140) (lf 68723839311925) (lf 9445818464107210014896) (lf 82209907429036952849072140)) (node (lf 35736342749209) (lf 9445602264933595545760) (lf 70927023841377) (lf 35736342749209)) (node (lf 59927477723173) (lf 1753300) (lf 3457325) (lf 59927477723173))) (node (node (lf 581647) (lf 31339772813353) (lf 2023591) (lf 14362869824)) (node (lf 12147990677) (lf 1564735) (lf 17114783959) (lf 12147990677)) (node (lf 88521357631633) (lf 99135754527527676485877768) (lf 70926084087873) (lf 88521357631633)) (node (lf 1450033) (lf 9076798002144061472918) (lf 3375425) (lf 1450033))) (node (node (lf 10268844169) (lf 66524816023593) (lf 132506789159081) (lf 10268844169)) (node (lf 84626873552489231146975240) (lf 106115691405495) (lf 9445854497302812229816) (lf 84626873552489231146975240)) (node (lf 123705863905425) (lf 7315496973) (lf 141303956250849) (lf 123705863905425)) (node (lf 62125695672337) (lf 119311307448473) (lf 3539297) (lf 62125695672337))) (node (node (lf 95118293082253) (lf 101716973658265) (lf 16175194287) (lf 95118293082253)) (node (lf 8117414157133615890572) (lf 140200551833759) (lf 9335178535360133824700) (lf 8117414157133615890572)) (node (lf 100067236446375) (lf 53331750395921) (lf 3375385) (lf 100067236446375)) (node (lf 132503030833321) (lf 1826911) (lf 3441021) (lf 132503030833321)))) (node (node (node (lf 1351821) (lf 1396146674501730326) (lf 8302034753247350751392) (lf 14228488236)) (node (lf 7674566190327676371080) (lf 33538661785629) (lf 9445818463007429755056) (lf 7674566190327676371080)) (node (lf 53330676293663) (lf 14295834821) (lf 70927023743073) (lf 53330676293663)) (node (lf 6936768500368374268044) (lf 14564368533) (lf 3391797) (lf 6936768500368374268044))) (node (node (lf 9666409167489918418952) (lf 35737953558553) (lf 66528037642313) (lf 1753164)) (node (lf 2080579607) (lf 35738356211743) (lf 2039929) (lf 2080579607)) (node (lf 106113677910169) (lf 8560226109437932765320) (lf 141304358969585) (lf 106113677910169)) (node (lf 62125695688749) (lf 66526963769369) (lf 3506497) (lf 62125695688749))) (node (node (lf 13490135177) (lf 101717107974313) (lf 68727060930637) (lf 13490135177)) (node (lf 84628054252200188107194376) (lf 106115691372719) (lf 140204713140411) (lf 84628054252200188107194376)) (node (lf 29140078370853) (lf 1712271) (lf 9482761497348356702400) (lf 29140078370853)) (node (lf 62126769446929) (lf 9150593986187708924056) (lf 3482023) (lf 62126769446929))) (node (node (lf 3154255887) (lf 136902151184553) (lf 2089199) (lf 3154255887)) (node (lf 86441664369572614550765582) (lf 70922862583857) (lf 1720445434923434046) (lf 86441664369572614550765582)) (node (lf 89464347826477860678582308) (lf 62127843385361) (lf 3490073) (lf 89464347826477860678582308)) (node (lf 106114751733905) (lf 123710025162911) (lf 3359103) (lf 106114751733905)))) (node (node (node (lf 1613989) (lf 101717107859607) (lf 9445746396616225063072) (lf 14362722350)) (node (lf 7674638256168252833928) (lf 106115557138605) (lf 139104664330421) (lf 7674638256168252833928)) (node (lf 35736342732817) (lf 14430052551) (lf 70926889590881) (lf 35736342732817)) (node (lf 61027123585067) (lf 9003002018649834291348) (lf 3522869) (lf 61027123585067))) (node (node (lf 4899086345) (lf 66524279136281) (lf 16712081641) (lf 16913170556)) (node (lf 118208171548823) (lf 69823350956063) (lf 1693423836756377656) (lf 118208171548823)) (node (lf 123708011454623) (lf 5436448837) (lf 141304358904001) (lf 123708011454623)) (node (lf 35737416622097) (lf 123709622509721) (lf 3457353) (lf 35737416622097))) (node (node (lf 900812294652559497) (lf 106115288719513) (lf 139104396091565) (lf 900812294652559497)) (node (lf 7969822186296669536392) (lf 140200686117039) (lf 1711438235534458940) (lf 7969822186296669536392)) (node (lf 12148121765) (lf 1826959) (lf 3547567) (lf 12148121765)) (node (lf 106114751783081) (lf 68725987057693) (lf 3408249) (lf 106114751783081))) (node (node (lf 10671497359) (lf 9150449853405433594024) (lf 1974385) (lf 10671497359)) (node (lf 8191210140627843072142) (lf 96718788228421268288176160) (lf 9445881521099734106302) (lf 8191210140627843072142)) (node (lf 97318121824421) (lf 14027399313) (lf 3490079) (lf 97318121824421)) (node (lf 8855301943827497287824) (lf 17114587351) (lf 14228258832) (lf 8855301943827497287824)))) (node (node (node (lf 319497) (lf 9076653869361651826838) (lf 1908903) (lf 14362787894)) (node (lf 99516339658901) (lf 139101174472877) (lf 140204444672183) (lf 99516339658901)) (node (lf 53328528744465) (lf 99135754527527676485877828) (lf 70926889394241) (lf 53328528744465)) (node (lf 97318524477583) (lf 14564384919) (lf 3473719) (lf 97318524477583))) (node (node (lf 22541666230281) (lf 31339638497305) (lf 16712016041) (lf 16644751480)) (node (lf 117658348617879) (lf 34638307647519) (lf 141303956185273) (lf 117658348617879)) (node (lf 106113677893777) (lf 7315497029) (lf 141304224751809) (lf 106113677893777)) (node (lf 26941055115281) (lf 123709622493385) (lf 3440993) (lf 26941055115281))) (node (node (lf 42334217707533) (lf 136901614297241) (lf 1957999) (lf 42334217707533)) (node (lf 102815008792731) (lf 140200551866551) (lf 139105067245789) (lf 102815008792731)) (node (lf 3691372583) (lf 53331750395977) (lf 3440913) (lf 3691372583)) (node (lf 132504104607919) (lf 139103322218653) (lf 3506553) (lf 132504104607919))) (node (node (lf 1187857) (lf 1548349) (lf 111225898279995991998988336) (lf 1187857)) (node (lf 18144022470673) (lf 141300197695665) (lf 9408965512754617893054) (lf 18144022470673)) (node (lf 8560118005452542083208) (lf 132505178546321) (lf 3457321) (lf 8560118005452542083208)) (node (lf 1387141674337476628) (lf 106389051217826615441096736) (lf 14228357148) (lf 1387141674337476628))))) (node (node (node (node (lf 1351817) (lf 1499191) (lf 141302345490593) (lf 14362673192)) (node (lf 82209907429036952849072136) (lf 35738221912093) (lf 8892402629997261095088) (lf 82209907429036952849072136)) (node (lf 53328528793625) (lf 9445602264933595480224) (lf 70927023808625) (lf 53328528793625)) (node (lf 90673421238059478307651620) (lf 14832836821) (lf 3522861) (lf 90673421238059478307651620))) (node (node (lf 319511) (lf 31339772813337) (lf 1630375) (lf 14228717640)) (node (lf 14295474325) (lf 35738356244535) (lf 17114783927) (lf 14295474325)) (node (lf 106113677910173) (lf 99135754527527676485861384) (lf 141304359002361) (lf 106113677910173)) (node (lf 26941189365801) (lf 1777753) (lf 3408193) (lf 26941189365801))) (node (node (lf 11342585993) (lf 66524816023577) (lf 136904835670185) (lf 11342585993)) (node (lf 84628054252200188107210772) (lf 106115691405487) (lf 9187586568371679461560) (lf 84628054252200188107210772)) (node (lf 123708011454617) (lf 1712327) (lf 141303956250817) (lf 123708011454617)) (node (lf 35737416572945) (lf 136903762026649) (lf 3408241) (lf 35737416572945))) (node (node (lf 11611119757) (lf 136901614280873) (lf 17114734831) (lf 11611119757)) (node (lf 1302559) (lf 140200551768223) (lf 9445872510601273245884) (lf 1302559)) (node (lf 1384489) (lf 62127843418129) (lf 3408153) (lf 1384489)) (node (lf 106114751766673) (lf 69825498701855) (lf 3473789) (lf 106114751766673)))) (node (node (node (lf 1613965) (lf 11437260579666835849238) (lf 9445746397716005191840) (lf 14362705964)) (node (lf 7674638247921714299016) (lf 68723570745373) (lf 139104933028053) (lf 7674638247921714299016)) (node (lf 18143888220177) (lf 1630279) (lf 70927023743041) (lf 18143888220177)) (node (lf 8707709974640019669132) (lf 16443482325) (lf 3424565) (lf 8707709974640019669132))) (node (node (lf 1122313) (lf 66524816023607) (lf 66528037642281) (lf 15034122336)) (node (lf 3691192343) (lf 69823350956087) (lf 70926620893241) (lf 3691192343)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 141304358969569) (lf 123705863954585)) (node (lf 35737416622121) (lf 66526426767385) (lf 3522881) (lf 35737416622121))) (node (node (lf 13490266249) (lf 101717107974297) (lf 68727060930605) (lf 13490266249)) (node (lf 6789122479188201341064) (lf 106115691372703) (lf 16913490106) (lf 6789122479188201341064)) (node (lf 99517413531813) (lf 1827015) (lf 3449251) (lf 99517413531813)) (node (lf 97318524526761) (lf 1810525) (lf 3506545) (lf 97318524526761))) (node (node (lf 25840603766799) (lf 136902151184537) (lf 17114718383) (lf 25840603766799)) (node (lf 88521357582479) (lf 35738222010417) (lf 1720445434923302974) (lf 88521357582479)) (node (lf 89464347790445215167578120) (lf 62128917192721) (lf 3522841) (lf 89464347790445215167578120)) (node (lf 132504104607913) (lf 17114603743) (lf 3383707) (lf 132504104607913)))) (node (node (node (lf 882795696851353736) (lf 9076653869361651925158) (lf 1958121) (lf 14228553780)) (node (lf 1220629) (lf 106115557138589) (lf 138554908508340) (lf 1220629)) (node (lf 53328528777233) (lf 1761479) (lf 70926889590849) (lf 53328528777233)) (node (lf 91276186993368266130636814) (lf 14967054551) (lf 3359031) (lf 91276186993368266130636814))) (node (node (lf 2751668233) (lf 35737953542185) (lf 16175145161) (lf 17047388286)) (node (lf 118209782161559) (lf 34638576148527) (lf 1693419987324829752) (lf 118209782161559)) (node (lf 88521223381137) (lf 6241787981) (lf 141304358772929) (lf 88521223381137)) (node (lf 62126769446959) (lf 136903762043081) (lf 3490121) (lf 62126769446959))) (node (node (lf 1155085) (lf 136902151184567) (lf 16913400045) (lf 1155085)) (node (lf 7969822190145161576584) (lf 140200686117023) (lf 1711438235534327868) (lf 7969822190145161576584)) (node (lf 1368103) (lf 1958031) (lf 3457287) (lf 1368103)) (node (lf 97318524493969) (lf 68725718491165) (lf 3424633) (lf 97318524493969))) (node (node (lf 11745239183) (lf 33539064422427) (lf 62129856913489) (lf 11745239183)) (node (lf 8191210140077751713934) (lf 96718788228421268019740704) (lf 9445881521099733975230) (lf 8191210140077751713934)) (node (lf 6789194545579406164104) (lf 16175079633) (lf 3375401) (lf 6789194545579406164104)) (node (lf 102816619602099) (lf 14967038111) (lf 14362476560) (lf 102816619602099)))) (node (node (node (lf 581641) (lf 9076653868811560468630) (lf 2023663) (lf 14228602938)) (node (lf 117108525703317) (lf 139101174472861) (lf 16712130775) (lf 117108525703317)) (node (lf 53330676293657) (lf 99135164195684672269221896) (lf 70926621089889) (lf 53330676293657)) (node (lf 8781505959783715651750) (lf 16577716439) (lf 3506487) (lf 8781505959783715651750))) (node (node (lf 40133852274697) (lf 66524279119913) (lf 15638012073) (lf 16913186940)) (node (lf 117659959230615) (lf 69823216672815) (lf 141303956054201) (lf 117659959230615)) (node (lf 123705863938193) (lf 5167947789) (lf 141304224686305) (lf 123705863938193)) (node (lf 62125695672361) (lf 136904298930389) (lf 3473761) (lf 62125695672361))) (node (node (lf 42334217805837) (lf 106115288703145) (lf 69826572574767) (lf 42334217805837)) (node (lf 12483526811) (lf 140200551866543) (lf 139105067049149) (lf 12483526811)) (node (lf 11745435815) (lf 62127843418185) (lf 3457297) (lf 11745435815)) (node (lf 132503030849681) (lf 139103053717661) (lf 3539321) (lf 132503030849681))) (node (node (lf 82208726765350394861289480) (lf 35738222026781) (lf 111225898279995991730552880) (lf 82208726765350394861289480)) (node (lf 35736342749213) (lf 141300197630113) (lf 2105473) (lf 35736342749213)) (node (lf 8560118009301034123400) (lf 132506252353681) (lf 3506473) (lf 8560118009301034123400)) (node (lf 1387139475112755220) (lf 106390194929471084095537184) (lf 14362574876) (lf 1387139475112755220))))) (node (node (node (node (lf 1613961) (lf 1396149973103861798) (lf 141302345375905) (lf 95669054717996)) (node (lf 82209907429036952849055752) (lf 68723839311917) (lf 9445818464107209818288) (lf 82209907429036952849055752)) (node (lf 35736342749201) (lf 9445602263833815416992) (lf 70927023808609) (lf 35736342749201)) (node (lf 90673421238059478307602444) (lf 14564368581) (lf 3359023) (lf 90673421238059478307602444))) (node (node (lf 581655) (lf 66524279136309) (lf 1108016365787725990) (lf 14362935368)) (node (lf 14295670933) (lf 35738356244511) (lf 140204310192311) (lf 14295670933)) (node (lf 123705863954589) (lf 8560262142083443769540) (lf 141304359002337) (lf 123705863954589)) (node (lf 35737416622125) (lf 66526963769417) (lf 3440961) (lf 35737416622125))) (node (node (lf 13490069641) (lf 66524279021593) (lf 1117024664621220008) (lf 13490069641)) (node (lf 84628054252196339615170568) (lf 106115691405471) (lf 9445854497302006923448) (lf 84628054252196339615170568)) (node (lf 123708011454609) (lf 1827025) (lf 141303956119745) (lf 123708011454609)) (node (lf 62126769446953) (lf 136904298930329) (lf 3441009) (lf 62126769446953))) (node (node (lf 1171471) (lf 136901614280857) (lf 140203907735727) (lf 1171471)) (node (lf 86440483642843358226989070) (lf 1581121) (lf 70927023726687) (lf 86440483642843358226989070)) (node (lf 57728186064937) (lf 62128917192777) (lf 3424537) (lf 57728186064937)) (node (lf 132504104607917) (lf 15101321431) (lf 3506557) (lf 132504104607917)))) (node (node (node (lf 1351829) (lf 1396149973036613654) (lf 9445746397716005126304) (lf 105564793733166)) (node (lf 7674638256168252850316) (lf 106115557187765) (lf 139104933028021) (lf 7674638256168252850316)) (node (lf 35736342732825) (lf 14430052551) (lf 70927023611969) (lf 35736342732825)) (node (lf 8707709976289488437388) (lf 16443416773) (lf 3473717) (lf 8707709976289488437388))) (node (node (lf 1677860873) (lf 31339772715033) (lf 62129453998121) (lf 16107864176)) (node (lf 3691241495) (lf 35738356146207) (lf 1693423836756508760) (lf 3691241495)) (node (lf 106113677910161) (lf 8560262142083443769480) (lf 141304358969537) (lf 106113677910161)) (node (lf 26941189333009) (lf 123709622509769) (lf 3547567) (lf 26941189333009))) (node (node (lf 92919001391241) (lf 136901614297269) (lf 62129722466349) (lf 92919001391241)) (node (lf 7969714099905612644488) (lf 140200686117047) (lf 17047707834) (lf 7969714099905612644488)) (node (lf 11611218085) (lf 1630351) (lf 3482023) (lf 11611218085)) (node (lf 106114751783085) (lf 68725987057741) (lf 3539313) (lf 106114751783085))) (node (node (lf 3154370575) (lf 136901614182553) (lf 1958063) (lf 3154370575)) (node (lf 8191075032088930599054) (lf 96716463925156082222497824) (lf 14093889002892771967038) (lf 8191075032088930599054)) (node (lf 89464347826477860678582280) (lf 15101206729) (lf 3391773) (lf 89464347826477860678582280)) (node (lf 132503030800529) (lf 15101321375) (lf 3441023) (lf 132503030800529)))) (node (node (node (lf 122889) (lf 9076653869361651925142) (lf 2023657) (lf 14362771508)) (node (lf 29139004497941) (lf 139101174472885) (lf 17114800375) (lf 29139004497941)) (node (lf 53330676293661) (lf 1646665) (lf 70926889525345) (lf 53330676293661)) (node (lf 91277957943850287122137102) (lf 14564384967) (lf 3408183) (lf 91277957943850287122137102))) (node (node (lf 4899151881) (lf 35737953542169) (lf 16175145129) (lf 15034138720)) (node (lf 118209782210711) (lf 34638576148511) (lf 13872528070709319761976) (lf 118209782210711)) (node (lf 106113677893785) (lf 5436448781) (lf 141304224751857) (lf 106113677893785)) (node (lf 62125695688721) (lf 119311441666201) (lf 3375457) (lf 62125695688721))) (node (node (lf 24740957921293) (lf 101717107875993) (lf 16108069036) (lf 24740957921293)) (node (lf 7969822190145161560200) (lf 105015911309487) (lf 14020102025498287898684) (lf 7969822190145161560200)) (node (lf 3154452519) (lf 1071978771065127054) (lf 3375377) (lf 3154452519)) (node (lf 132503030849705) (lf 139103322218709) (lf 3449251) (lf 132503030849705))) (node (node (lf 11745353871) (lf 1414164371881811994) (lf 111225898279995991999184944) (lf 11745353871)) (node (lf 1318945) (lf 96718788228420168508112928) (lf 9445881521099197104318) (lf 1318945)) (node (lf 8560118009301034123428) (lf 15101206673) (lf 3408169) (lf 8560118009301034123428)) (node (lf 12483723443) (lf 140202699579551) (lf 14228324376) (lf 12483723443)))) (node (node (node (lf 188431) (lf 1515577) (lf 1958055) (lf 14362820666)) (node (lf 12147957909) (lf 139100905971885) (lf 16712130743) (lf 12147957909)) (node (lf 53330676293649) (lf 99135754491495030974873608) (lf 70926621089857) (lf 53330676293649)) (node (lf 8781505959783715651726) (lf 16577650887) (lf 3522871) (lf 8781505959783715651726))) (node (node (lf 40134926016521) (lf 66524279119897) (lf 136905372803273) (lf 17047404670)) (node (lf 117659959279767) (lf 69823216672799) (lf 9445854497302812360920) (lf 117659959279767)) (node (lf 123708011454621) (lf 7315628109) (lf 141304224686273) (lf 123708011454621)) (node (lf 35737416605713) (lf 123709622493337) (lf 3490145) (lf 35737416605713))) (node (node (lf 10537279629) (lf 106115288703129) (lf 17114734831) (lf 10537279629)) (node (lf 85837127663781805736230924) (lf 105015642808479) (lf 141304224653533) (lf 85837127663781805736230924)) (node (lf 12282306727) (lf 44535388905489) (lf 3490065) (lf 12282306727)) (node (lf 106114751766697) (lf 138553499295956) (lf 3391869) (lf 106114751766697))) (node (node (lf 82209907356971112272592904) (lf 35738221977645) (lf 111225898279994892218925104) (lf 82209907356971112272592904)) (node (lf 53328528793629) (lf 7121298999747529801888) (lf 70927023841401) (lf 53328528793629)) (node (lf 8560118009301034107016) (lf 1080987069898621072) (lf 3522857) (lf 8560118009301034107016)) (node (lf 11363464596172608667668) (lf 106390194929471084095471648) (lf 14228373534) (lf 11363464596172608667668))))))
set_option maxRecDepth 524288 in
private def p16275 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe8419647598eb212d23dcc42302f91b7613486dd0d1109e613c81f68f6f14bc27846eb84361bac10c47b58b7e100a0bac17502fd1ece29d84948f6300a40b747af82b2088c0b747ad82b208c40b747ab889611fa3d4c54509111e9e01383228e4f0974393464b83a6172e0ae817c8acf040403480c90ace01fa2aac64b01910a4602c808683170a440c0818a8057172c2aa802a8f4b058421347a3802605ea3d0c53709291e7e19d847e8e93005c04146638496198a33bc67705ed170603880f2849b093404f80d28b5700940b7456b84b21d222aec5a90b56172c2e0855d0ad6021400f87168ca702ac064457b8af6194c1fd45b3872a103a14ec29d060515ee2bd85b30f3b05bc01483228f0f02cc09587868f3701a404245c38b8601fa3ccc2df04351e5e0b7802100fb021419b807c8f2b00840b745c3867a0c722d7c5bd0b86172c2d7857b0ada05bc01280c88f2702143c8c01f01911e3e1f58133082117a62d785e88c9f009c00f864f06451e361f581270819169614185a48f1709b43c4c5450866131a3c3c3f705aa03ca3c2c13101e51e0e1d883eb07451e061f483b107451bb617a86ed09d91dfe09380e28efb10dc0f681768ef71524207477987d603ca3bbc2cb03411dd61d884c68ee710cc3b8c3b5098d175e1d985d68edf0da41fd45d787d20e8a2c6c5d70b191db6106866f05e11dae0db845d08f91da6136874a8ea7096c3a945a585ee169426a47678a46047c3b2c47f0686021a3b1c52b08ce120a3b0c22905e91aa61d386a88ebf0fdc17280f28ebb10dc0f1817e8eb714b427c431b864a007418d47598cce0c923abc17d0eab00140bb4753893e131a3a8c1ef09111d3e0f484588e9b0edc02580d28e9712743a247498942131a3a3c461084d1d161dc84c68e870b6c266474180e6023a389c4690e25195632a80868e7f042c2b884008e7b06d417a473b80ea023a330c5dd040d0cce0b7866106450c86190833306451ce628286348d73112c1e786b88cb308d414086588e6f0a1c17947358162033235ec47f0d7a0bc232bc1d50cad0236030808c8caf01c404445998b32195c17747338e0a05ba398c3d108051cbe32384ec8e5b1bdc2dc41ff83fe031a395c1410d1d192e04385678c96159a394c5950ac515c62b880ea8e4f05440bf472585520bba391c05f01251c8614b830680c7018c049471f828e07ac04841ff83fe1c7633685648e3703f414082f68e33199c19145d58b9616ca2a6c54d0baa12ba38bc11901911c56168871380ee0682388c5c10ad51c3e1f784108e1b104c1a3840c811f023c00080908ccf199c2d9470b80be022a26bc4d70b4a0bda2efc1450cfd16962d285de8e13095c05f47078bd617422f0c57702e1162e141863c8aef162c2f085768e0b172c2bd4703855a18fa380c53507da104237fc2ab0de51bf6155822d05e916c62d8831e8dab1b542ef46fb8a8e09b426146f98ab21bde2f085de8deb019407146f38d1a0832378c5990bae17ba32cc2f70cb205ba377c00b01191bb62f585a28b0316542ba45798af216040c3414d84ca05340bf46eb858607da374c4a3084d1b9e0f7817c8dcb15342b346e386e60cba370c1f106f2024236fc26f01a51b76007817e8db702d40694175883605d236cc2cb04351b5e23484888bdb19dc17a45b78a7a11622b8c5710bda16da36ac5e10b891b4e05a83a28da3094c05f45dd8ba216562f6859483eb0b0c0fa82148b03175c2c0457382761a3a2a8c5510ae5154e2a985dc8cfb0ecc33e46cf87721b361e28382832b0abc0ca46cb853a038a2afc55f0b821732363c37702861b1a364c5d70b311b1e03a80908d8b15442af46c38b9e11f2360c05f0d1d1afe34885c68973148425c46bd8b9216a235dc07501191ae6201847f0b7a17262e585c88d6f09640af843b02f5162603a846f06ad153e2a785888b0f17b42c346b5859e086a357c1410d5d1ace0a0867a8d63148415782f48d5f094c06a46a986ce147435484008d5b0b3c27c46ab87ca1002354c4b70d4f1a442dd46a58bbe17842e946a3875e0eec1c146a183a2067e0c0819e8d3f123c101469d876e0f0c1c1469b84be035a34cc47f0b9f154c2e746978d22156a34ac2ab0a460bd22b7c56f0ac91a4e1d983bf070516fe2e085be8d23175c2ea468f81120d2c049468d85ea19be33785948d17097c344c0d70736033233cc1430cf11826304857a8d0f0c9c342c007065d16c623f85b10bae171a341c1ed02f91a06166821a8cff09a406a42c5858a073c0c0819c8cfb14d41f4840c8cf70ee413680d48cf30efc06746778aba172c2d446758bda15c21d8c3bd07620e0a339c3b507820e0a338c30f076a0c9a337c5ed0b4519b62f0858a81d3036402b80e900fa15c42f685568cd70f0c02583308cd315ec333c5cb0bb119960af817c8cc7057c0bd46618afa16d62e085b48cbf154c2e1465d8b96157232dc43708c6075c24245a58bc2169232cc5790caf175c2d346558aba194e2e585bc8ca3169c17b416b82d6006c0b8464d810a193418f464f810a19362d8864b8bae156a324c5d70af115be2f0856e8b4317b42d044ef89de191e2db85eb8bda17aa2c1c54f0b0519162b385d70b75190e2eb85b08c1f122c20a84868c13172c2b446078c1207040da86068c13183c0d586088c8307840a78061031d) (q (ReplayFast.packedGroup 6 0x19f2253c0b7094d103609f840c811b011404646e988d61ba2417c04910a5202622088548caf013c32b46db84b61b6a335c04b0cd51fbe0a287ee8f870df4404472183e21c82345c5350f85026e04d868a8f4b0e04059812d019e21b441780990a7a0f82337c2f50cde081a3c5c379011d1b361c08395098e12fc13084948b0b2264366878a8ae3127c3d241878b0a061a1fec3e507fa02ac2b8475582be1d52454c3ab0466227a453c04904de1a223c8c513105516ee01785bd0b761974372879100fd22961378537091a1322451c52b0fcd22860af8844913f141c25947bb82fe004c00787ba900b0dc4402489d82ba07340bc43ff823e0ffa2f0c2a9040d07f62f081fc87ef17fc1fb86348c8f13b432383fe8943128412a86ea91370acc37648198a86206216bc2d703ed226621985450ed1218e2998862912f07b4244489583de1212449c43b04de05fa2bcc23504fe06e42bc489183de11842a184889043050c410488f886212d2163c1a5029605a2078c2c701e12236141851905ed1bce15481b30de5222e156850f0de522262ec8705003907960f2868e910f06bc01fc03f02dd199e33384b48dc314ac26343558a9207c41aa86e08b8719742ea85c28f8f01a43e344a7894e0b8c10d47b1848a043c064473d8a3e1cf200ec01d0f610146028832a910b117c21b8426910708cc10546bf8d7e11fa206c54107b6103202bc1c300ad220623188728ecb19742e4876490ff071c11486948e671ccc2cd487d82860ddc436487b82ae06c40b7487987e61194295886690ef03cc07a812501b90b2624c886709e2130c16484db099921d62a48375082121ce219849d084d1fd61fa812b0fe91e4e01e83ad064502360f0808c8f0b0b7c3c246858e221b143c9467186e20c3c33986850ce121c6171884290df0dac01983229023011c1b983b510211b8e02386e28e7f143c159873e90db0f9c1d9841090d71a74025832c90d3105c2444867893213e23a2c26f0e891f5e29187d7102919c621f86708f0712743c1483b85a613e235cc5170d710a5614a883a860f0a4c0f383068cab0f4402c865490cb0a4c0a9820290c7117c42846cb87ba1b2a430c497097d217e1f183a28d6b094c35a485d84da1da43d9c7b30989216e1af805b010d216604f868890af054433148558a8a213a429c269028a202a415c3631055214627884f905921332427c26b071121360a781df04d201240ba475584a21d5433247f383a61fca3bec683000a1df2374c3150dd11f2e21d849d0f951ca639480c881070b24181405780ae020a078c12501e1212e40680809093124c101484782421cd2412c0b51049211618a84a9084d210e29884f890831424259483f82ba109a41ec83d01a919ee33d883d8006034241dc12501c520e62e4847a906f0ab41034835823600ec0424833895e059c259435188120d44240483187de102a417c3eb0766102a3bcc2df0ef11c7638e81fc85870b0c16784ce85430a8410140f181b603c2416c51108fd20ae1e78402905316ec2ad811b066e021a413c3d9072515de2bb81f88feb02cc3fa448b89160d2424145818b02082a124c2cb04922096254821a8caf04a432b4823825e195a34fc29f0d3d1dde0b087768d931b242dd48218766033a3d4c1f10f51206e1b0881a85ab0b5427c481f85360c1240ec3b30745206e2be857f0b7e173c201833f08fd1bbe1f38382869f1fdc1a786ee903310cc2444817825e1d021fec3e5020a0ff2207c3ed081d1f761d887dc86ab0d542444815823a100a361c6c30afd061613f81848e3b1c7406546db87721b6a39ac2570e6919ae33583c30616106419446af816a0ee435746d982c21b62409c4fd06011aae28586aa902310e4197480f84820bd219bc3370682100a3e8c3b90fa1203619b833d0649202e1df80a101ad183e229860e901307c42a4860e900f0ec429c8412900b0c2c188832a9007019400a40e181b603821a6c34d06a2109a400c3d7076210223ffc1eb02a205d2332c2510cc91ff6188849d0ce61fee1d18347065d1fe605a824c8fef109420c81788feb01dc16880f28fe7192c0ae87548fe3132420b84c28fdf151c13683068af315e40b447ed8dee134a3f5c05b01011fa605880d08fcf10ec24b84c68f2f00c42b0857f0f2d1f9635384b282e306ec0b847e3891a1392373c4370dcd1f7621987dc8fc3127c26247df877e04e404e80d684f309e41804389898e0e2426047dd8a8613223edc65d00f91f6625382e109f103be1f580ee80c704d403145858bd216120bdc26f02f51c860a0825f0a7e1c82277c3e5056613ba036c06d035e02123ebc241038e16ba3eac65d0b921d9a3e9c26f09891d263a480868f771eec06947d1893212fa3e7c4c107321322193c439064d1afe35f84b08f9b051c2a384128f970ec43e546fb8766127437d44ef89de10023e5c26b0a8e131a25cc24309711a2e09b868a8f93098c34447c588761f123e3c101010916ce2d984128f8b09bc3a543278ce60c9a3b3c1cb0ecd0e7e1cc839f06591f0e16783e90f83129c27c457b807215ea074c0fb01d1159e05585668b5f00d42d7464f8032193a35cc3610d711aa621586a88f0312643c046b182161ac234ac10b0d29062e0e7818a83eb09240fa466b861619aa3dfc2cb03391ef61db80d48cab195420147bb8736) (ReplayFast.packedGroup 6 0x12da396c5170e591d961af88d6876f0edc3b247a586ea1e92187c30f1021214e1dc885291630eac45847ef8a2e1fba3bcc0b70ef11cfe1d388c48e5708bc47e471d848a1c72198c30b06610d560a38354882710cc39f434f808a0d3a1dfc3bf0825013e027872a90870ef448945c185a2170235dc3790d7520ee1be88428f9301243e4444380c2110a370c4330dc113261de84c880a30dec02847ff808a1ffa0bdc43b02f51fb614187ec8e9f150c3a7453d893e186a220c3c50881104e1ec81390e190f5e29e83d708251fa612d87e88f2316fc3c8474f90761d3c244491b84da0f143f8491988d60b561fc82d492070efc0a28902922f0ef42a3826d028a1fc41c6870c922b0f64386432f888a0cba489c3d70a721c3204ec09d026a035a488c2b309d9243e29b8458921b07a4229848492170a5c29f83008fc3093c3f0490989220ef413085470fe1241e24f84970e06186a482c63d07aa23023bdc3830a0a144431f877b0c79240e2a083d70e1912de21684b689df143c277490189521a02428c545060d12de1d584b6903b0f9c40e472b83d61caa41dc37d0901204e229860c8cdf08ac08e85230cdd139637c84d2853f146c1e784511075080e14f8202889b0e14272418d831a063c0c081f286a30dd41a8411586c60452143c44d050d1a5e34b84b28eb3091c1d687588fdf0f3c460464787ca0acc323449989fe13421f0c4990a5e214214cc5470fde051414d829907c21c323eec2a304f6204a3e0c2670fb9119623283f30a661f0247fc1c510510a1e14384d291fb02b447b48c5823e071412188fc8e3b148446246a7812e1c7225cc3a90a4210c425c86a7102923f6218833291f702cc1d145c1825e170247cc3810486091430185f700920ecc3fc4667875a199a47bc159041523d614484d48f27068c04246678cce1e4a479c52f109d177e02485de8f3b197404046d783b61b5a199c36901e700e4079855b010a008c010833281e700e432186490f3903be35284d081bb02dc1d1408b86ee0f9c0988073016e03bc079808b05b2017c06e48f1879e114426848ef815a1602476c01f004e170a475c0f701910836015859b041920b6225882c8543028c15048e98066193c064484380be04f442148e78192191440a48db80be236a472c3e707620ddc2a3814708210c16092830491c714bc43348b9806a22e40b74609806a05bc304865291b707ac022868e8d77077435d48d78066197446b88da91c319742ea880d00fd237e07b82f691bb02cc090883c8f830b3c3e048db8cba175403e8023063923662df873091af0cf43a4486d86ea21b246ac157035a05ba469c1dd00ea1e2a0d0c1cf0341079603081e48b03056411185808f5f1c143d7479f8a3a1e7a468c52905a9216612980b510790026021814103d609a434480090d1d097e0a0804304be2162467c09f04ce1a223e4c09f0f910a4608982908ff308b411c86190ff218523cdc1070f351cc608b8730919b08d411486150c32027c36d48cb88f2157c3e348c9812e030a463c01f018523161d584b2866f0cdc00f807e8ca7041432948b98caa15f245bc65d0baa22dc190403f807e007418f8021067a020241dc28709ad15de2bb82c68ef70fb41b786a30ef511c6238883a916f203401180808e5b0f3c39688b88f3f0d7421583a7095e17642ea85c90f3e0c6a0fec14b03f9206e052813b116d16062c087ae8e770ddc39d46c382ae117436147bb81ee1d22396c72d118116c61d48523023a00dc1ae8241038e10bc3dd881b067e0ce400e85b09187090c2584797889e1afa34cc3650d321e5a460c44b09a11db6154876c917f044c45f433380720cca3d5c3610a2e1eaa43ac3ed0ef70f5c29384088e77051c39d47018a0a1daa2b7c875070a1dea207c701070a14d420740df818a15bc06f4827814a209a45fc0590e9122f608c85548e77076439d44b78a3a091c0e484b711771a4441448b98a2e20aa45bc05f0d9522d60aa81789167044439848b182361e42340c0b70d0122962a188a48993123426447d782861f5a39bc1bf0e6d22be00786da8cf704ac059867a8dc3125c37048ad8282010c06b43b5876a1114263477188721dc2455c545086613021e0c0a7078121260f5804502e91df621b877c87830a5c424433187820cc2164c3b30cfa0fa416448a5886612743ba46c38d8605ba448c48d09852186027886090e314e43f847e78a5a1f9a430c1d502f9104e1be841290bb11b42134171829605c238cc7190969110e0f0809280a3110c028441382861a4c20944c98a72132242ac48d10c11b3e021826d0d9e02840a080d68d37027c34d484383de024e022809288cf119c4214331808e0cc2403c4cb0a951f5e021880a8e4b0f5c40341a7834e1c920bfc26903da05fa1fec10507f91eee08e87d68abb00bc2ae47a587661e923b2c0490f75170e1af85c28d0b0d943b242c98a5e0b2232ac02f0d09045608a865490a7127442e482986c620a23fec4390ff913be08584ee8ecf0d843b346cd873a1b322bcc14b0af10d561ba83548e7f0df4448467187ca1cfa21fc43f0ce10d3e1a2834e8cf70ee433d47fb861e1fea3eac36d0fa9159e01785668dbb012436e444188822292402c43510090fde1c083f68f8f00bc3e3478580e21e121f8c3f110e109260b082488fff09743ff467d828a))) (q (q (ReplayFast.packedGroup 6 0x24f2103c2570c32087c0d3862f0a3e01241c187f7040e189421e869d09ee05e43168155084605743fd86e30c2202a42f9811f0de5081e3fb82570c32087c28f84ab05ce10ac33084b10c2217440ae859502f2105c20a81e305460aac15282ad0bfe0fdc30e8635016613e427d85d7100d078e1048025040d069e0248383086e1de40d386250da61ce431885d30ba219b42ca81d702ea05e410f825702aa057430c85e10c21075e0a4814f02a2182c30a827f047207e20d3c7790c4a16dc31684370706068c0f181d703de182c30885f300d6047c0198369010a156c32e86910b52069c318826f07721f14451853709fa18d431982b10e6d069e02483830a420e9c259821f047208b40d386150cc618623bcc9390705069e0d180490292003c0a881730d12185407b827f047207e42c685a705de069c15188250c311ce62db862d00920e0c36986310a420e9c259821f047205d40a886148da710dc024826f112605443d045b7886e0e0c221c5b70092110a2dbc383086e01240f787a50da5110e3d2846106ea1b4c24284890286110c2db4661843e09bc12b86310c3210ac28f815b0552198425845c183460afc31081cb036a17cc1cfc7230c210afe0a2826912850a66314835d007210bc14c81c9038e06f42f9862111f6182a14cc3830d2600442ff8629062a0e7c40e80a9016a18640ac82bf041e166c38285c902de1eb423e847f045218c422e844f0c42184414c860a873f1274254839f0c6208c430c439f893a12a431886190a0a12c433487ac868b0e0c43683830d2603dc0968143028a17fc2f98621006207140348315068a18a42148417086601f4318855b0c921eb41f383a3016a18621a2c5ff0be601a40e2803108c225141ba8629091201e403e819b1276155c43986190b2a18c4057822d11ed09ce28f85050c4218d40a2885909460fa43df401187d602cc09680110c4a0e7c2088345103a1e0c25186310e7209ca1cfc3eb016604b40088625085e00e441e84fd04e609b4133825b106e188430a86190b36071c3d740118626012c46783a30022105c1cf42738c6204b4059883d043e0fac0b28039085e12c44a785d90be61c14021887b019e184404f80710b821de4139483784da20dc310494f839210bc01c84b10bb21c1418a87ad01ba186241bc21f04b614b430c863502b220da4a0c38311f2091c11886210bee1864300c693128114ce22f85328bff18041c085fe929b1a7445545cb83ae172a4a5c3110ce61a1a4a4c4570fc5251e02388048da70c5423086d2928b0c541f3846106ea0d5a4a1c04901ae003c0ba4941828a216249bc1ef086e012413788930dce003c0a8815f0f4202fc1c183c50dbd1d760a7875c91cf0dbc33548bd823e071412083a901e522ae18889368c1f0dd42a4860e8fb7116c4504743893a0c5402686730d0e1fec1a488a101711c2605680370752239a2b9c05f0ae50cae022837306220c2c21e832a8797012405080cf0e12202a19ac335068222f201ec101007a03221e4c3cb07020f222b7c23b1155126e1ba856e8723126c47187430eb50e3e3ed85a8802b0e3c1c88014878f0f1c3e9493f86ba0c6a35dc35f063511a623486ba9243128c490493d8092033c00787f70746105c211817881bb12a406e4869893a10ec21346d386ea1b4c1f3883f80f20d5a369c65b02ba20fc0eb886887670f9c1d986d292770584422486982f221a40a785b692730c5434e8435126f0dc43434935829e2272466c43711410ebe1d788cc89ef0c541d7836f09ed242e1b784390d0d1dbe1d4876e919b10d4343489788c2225a455c10d11911efe23881630dd10a660e7829884f3118446641db82c2076c16587bf042a242c13c489584c2123c45547b78a8a1edc1f0889504d607b445584d9091524ce1cd84c704aa02e245cc22f117124c613587f2925f02b40178233019124b621e804d10ad24ae34e804b013204dc06b492982561b72299c4a30a660b52493c2470ca50ede13483b6819b09a402480cc919f1a7402580ce8f67050c467429580be028c14a46af80861aba222c4450ce60e043d983b491c714b427848958a5e12f42388162897b0fcc16788e2811b0c542308379124610cc24e804503de1d4444a88a10a6e116405c808d029e0d4c0ba84bd074521ce18a846110e5243e235875a91f7010c0a081e48e8b0fd447d42d7816a058416b8824829b010c18a846106f210cc43986bb029a058c05a8924829b10cc24e874504de07bc44a85370f42053422c46bb86f21aec0ee8061090a243c2444925877210cc12d824d0f41248e03983f506ad1c8e18a83e706ee162227bc43d0d0d11de0918722873b147c0da847685a70b4c29984f7073a13ca410c099008602d4410483f886e20fa490c3e909f5247e09d805f011124760218099026a1a223d4c43308c21ea248dc37903e21222041c52f01051d4621b8750922b093c26049138762238247ec4910a8a246a470c49108661f823e0c4910f811ea61bc87a890c7125c43148d783ce122a466c3750a92225e21b8896918b10d41b884888f4312741c083b90e961e8426247598366184a267c48d0a76246a0c6c18d099d04fe09f89148e0f1c1c27542d785ae08620d0c2cb03410106020875885330f1c14c481186be23823fcc381119915761c087f8896f04642ae403b8076) (ReplayFast.packedGroup 6 0xf4317842b011618840b880090b36176406f861901f212d40f184b1075a0a8c27e85110a0a17dc3198635028a09a425183e90cfa13d426e830281f308cc11385f70c2a012434981450d35037e0b8808b0c4200f431780fd0339002615f81710116188401e862f085619742ea819f004e008c314835d001217dc1d68325101a0ce413985f3028e07ac02283770ffe205c0ce81e50ae618542ff86190c1617ec11380f9012e0a2c06f42738c521754406835d0cba020440881a3036e040430885ff039b05742378714801318a41c186930b82002442685f30fd6182a0cfc5d5057e05c40458621039a18440cf83a5075a09cc2fb81eb01fa177c2f98619015201ac0ad802a857f05c40458621070600dc01985f7001217ca0e6c1710116188401e862f08560e0c0e9827310de0732139c3a5075a0afc2fb419f807a18bc21583210c5105c601e862f0856180c4a08039033e1764382887b0c2209cc00e817084e7180c4a0803d0c5e00e4215819f0bb21c1443d8611070608760e481cd8e4617ca0cfc603128200f42558317088e18bc2158383111e12c41d283ad09fa09cc2fb41718072022c310803d0c5e10ac1c187050baa1eb430c8601033a17dc0ec83ad10de17ca045c03d0c5e10ac1c188f90a3e12c42ec87050baa022c3018039038e019443d87ad003a17fc308861907d602dc3c285f310de0e944a7408b807a18bc215838311f2147c25885d10b2a17642e4862906ba022c2fb82070d2617040ef847f0c32113c0f1860b05520734308408b807a18bc314835d08560e0c47c851f096217442ca85db0e2200dc1d68719004e00a438b80c9041617cc0818619008a022c2ff403d870600f43018437033e17cc01984430bee0eb40b8862111f2046423089450c5222840338619015a24bc2b485630b861654014820a82e300f413c8602807b0e0c4a08431007200f42fb834509fa152425886210bb21c140b885f303be07143d6861883bf0c5425483b282e310c44a0803d0bee0d1427e84b10bb215241748620807b00e4218894107060eb444785d90bb6174c2e887050baa0be438886f70b2a188439585490c3200f42f9837d03be051c3e185b308920f3431484650e760c8431a8611003a12640d286330c1e182a01ec039007a0d54308816108c6092410e8615058a05c4305435582ae221a01ec0a9016e00f42ff421d82c20b2c254821d049207da17cc941075a223c2ed87110e0a00e421882e90be61c5c0e285aa85d310c44a0838305d2055c1cf42e980720e0c382816f035a0e7a0efc1a303ba05bc0ab8610833f011421b81ef107617ec1748621034e17dc01b83ad086e0e0c0cf81df0c310ba6022835483bf23e40d385f7015a1ec42b185650b2a19b410581d71169067e0af866502fa05e4310821f04ae092c0a485f70c2a043c353419d870618042fb83ad006e06742f9819f0c060114051419f88560e0c4a0888f0bb21c1443d839e833b10ac1c186010bee0dac0ce8603128207241d686671112223a0cec0330856057c12881810eaa24042fb84150bfe0eb4080868b00d218d428284af0bb2204431440fd870606042fb81eb0be600bc0af825109521a042ff810103a6184403781df0c16068c3be862f0c52113c1b2807d0ac2173c07e8625087a13dc3a188a10c5a18c422d851d08f503f61c181810bee07ac2f9802f0346057c12884a90d0217fc08081d30c2201bc314807d0ac2197c3be862f06ca077c305844f01fa18c43e5843b0c5a1ba41d486ab0c6903f6017810100de01f42b085cf06ca10ac3cf8701119618b431a845b0d15028e1c181810bee09443aa8175087a10ec0a886250c62185411f8383030217dc01b815f04a212a434085ff01561df431780fd0c5a1f2c31880a3075a12d42ed8711007a03242f980f9008a07ac2b985fa830309440af84a9009202d441286eb02a21f2417c817481fb18a41ae84a9006e04141d486530aca15b437b865f0fde1aac31986350a520b3c23583f309f103861d4865280cb028c4a084b10d22169c2e88595038e038415980650c6903861c181e305ea1864083810301fa17cc2fb88210bf50196157861107060fa425182a308da119c49084f90c5e13f429385350c66133431088f9014612c42ec85d30dee0a1c305818100ca17fc155861902c206740d181cd03a2180c2f98031020e1a143144065870623e405184b10ba61bdc143860b0546019403b819e80cb0e0c47c80a30962174c37b81a300ca0ba4269844b0c51028e1c1842d0856180c27b862480cb174c34886f70b4e0a1c17b888d0c1609ec14486150bf6019409380a301c1164e24e875a82e71a340f1400f88760e0c24e8173001e13f42638775072e18b4291850f0c5e221431a400f8706068c00781510c2a053c305827f029207e42c685a70b2617dc17882f7023204742f9862d03aa0ec43f38611056218d22c9c7c5114e13f446f4207834e18bc0248383040e18c4137889307721f1421d800f029e05444a180d309fa05f436d860b0c2a03dc05480b302aa18640e082210dfe17fa103c1a70c5e01241c1851f040e05d4007814f02a2075c344860b0c2a163407b81c104fe08e43284207834e18bc28f8383043e095c13186190c2a081c0a781d70c16164c2c681c104fe154c2d382f105ee12cc15582ad01ee0e942ff83f70166)) (q (ReplayFast.packedGroup 6 0x1c607785f7002218841c1815902d615d42ca81e304160aac15482ad015217fc3088635025201c43af416b81de17dc008862107060064318830f0c4a00e40b781c7029a18ba077c0110c420e0c00c8631061e1894004862d006a04741d480ef0c3203e639580ad0e5103be0088621003218c41c180090c5a0c5431485b10c5e10cc439837908c224ec0aa89230c2217fc0d68608802300643188383001218b43d4830f0c5e189401c8011074a0ea42fb826d04be23ec45686150c1602540de81fc802300643188383061e18943d4862f001218b4008859b01de186407c861108de076403a877681f300e43148361036221ec2be857f0b6a173c18d833b08fe11e4285845b097a18d2077c1590e56082c2fb80a900861aca008c0190c620e0c18786250072002431687a90c5e18a41b087050baa21ec00883230c2217dc0138029003a11bc0ec8075037a182c01e8619041616742cb87110dee194c06487ef0bfe03dc31982d10a76207a01ec161034100661c180090c5a0064317831508c218a40778625074e00e41ad80f90be60de449185ff01fe223c38c85d90bb6174401380290e0a17542df8595007a0c6c10583390c320fec20184a907c60f9427e85210c6a1ab431040ff848e08f412185f70c2a097c31040f98c52002431680ef0c4a0d6c01c83a707060064317873f0c4203e41238231047a17dc30c8615016a119412486350c22141c0d7806b095e176432e85d5109503e6314835b00720e9c44787190bb2008c01487051022221c08d81090c2217dc3fa85fe81df0e0c00c862f08c20c54004862d086a1de41b888ab0bee0e941cc8395048e00d42138357096a05542ec85db0e0a1c440b786530bfe248c03b85f3035e184200cc383001218b400c821f048e08c411e82430bee186430a8621016a027c12f874d0be618940e480658f3e18a200cc06507060024316851d096217442ca83f5062a03bc00d8019007200d410586250bee186434e80dc81df0e0c004862d0a3a18a403c85f306c20c5403283f5096217442ca85d90baa1c1423984ab02ca21ec308846f0b120dcc3128447074e0c8c49d80270052082c30c40798962176438281c900621e540454065801218b428e84b10bb217fc31480650be6072408480310d090196004862d0706147425885db0e2217fc03685f70bb21c1403280110c4101b61d580350ca50196004862d0a3a12c42ec87050bfe00f431483610d22169c2e481c705ea0bdc35882a702d61afc23e82a30c2218740c1845b00ea1a84305401191f6097c3058615037a004201ec383001218b4085810501fe18842fb85fb008623ec12f85730c1618540d18011829605aa004c6ef001218941b7838309ee1a8c1888603121618c41d78687128218bc214803d0c42147c25880650ba217fc2ca801101ba17dc3958618807b0024312836f06221bbc3518687082a0d5c0338383082e10a41d7862f121618c427b8603128218a401e806d0be601e40e48031011613f428284710c69022e1b284b10d7e17641a1879c80db0dbc18886870852242c3188629008e051c0f284110816182c27e8541079a113c25880ef0c6500f6004862506de0e0c35183110d0e10a41d7862f121618c427b860312821bbc3c7801101ba13f42fb861909621774395400987060f9c0048631007a0e0c036862f076210cc4528543093a0c541ba887308c225141d182130912066c0b1406d807a180c1c180090c6212741d88039085e022c31a83e90a5a01b42fb80110bfe21f42f9836b03920c54487846b03be1e041518619015205642c0820f0c2a166c133865d05921e6c310406d801218c404586350a5a00f4301838307d210bc24e83b100720c54487846b01f218a43c084f10c320d7405b82c305c208441c885ff0c421844261810302e201b426d85f306ee10220b8c2410aae156c2ca86490e56235430c861108da1f62045c03d0c06002431883830116143431085010c6623942f981c9085e12741d88039062a0f9c1d180a902e217dc30086fb0c32123c2c0861482e318a40048631007a180c1c1808b0a1a1884280863311ca17cc1d883e7081a17ec02c849d062a0e8c05481c906d613f401c80f9021a186404382550ab6130c372848f0ade1852045c03d0c0610bc1c180090c6212741d88039011617dc18a83e70c520d7407c861901ba17fc0b885f311ca1c8c3108611038e0904361417186ba10bc01c81c90f8e156c2b086430c92173c23f844b067618cc18f8539003a087c11d84c3021f123c30a40f9807a180c217838300720564395822f0b361c1443d816f043a1842045c03d0532180a01ec0090c620e0c21d849d01f214e401e8049078e12540a887c90f6605ec0968407080a109420f815d107d00f60048631007a0e0c07c85430c5e14b431a819d0a7218cc27e849d08760ec431085f7021e17fc1f5808b02e21862045c22b0116078c37884ea833b116c22e8611062a05744344171862a0372087c0e505660c541f3862907460d7422580b902be211422d846f09d618442f881b5107103e60048631007a0e0c24e843b076218843e2856b0eea12fc2fb8619043e099424a8037015a185404581e30b3a1c4406f85fb07b61e3405c83e707060c541d140df821e2322045c2a305560aa415686110c6a0fdc2368592807b1f2c1c140098706) (ReplayFast.packedGroup 6 0x118403886290be60d8c07086250ef210fc1b888ab0bee18c41ab83a50236141c1238077096618442ed81af0ca9038603885f3006218a423083f5062a006431080110852002431684310c6212742c288730bee046c1d480e10c2215c4077861881c30ea408d81550a8a12741b180310a6618d40b28191035e01ac0b1876500fa095416680b70b7a155c10b858701c2039c459882b0bf618cc092829c81cf139c274819681c310041fd850307a218cc2fd889501e207da00cc011001218b41c180190c6210c421685210486189431787790bee0eac01a871d0bb61a4438886530bfe01c431488ff0be500661c1801108520024316849d003205bc3178315087e1184314862506b600e4070893b0c2206b4073821f048217dc1dc814d016a17cc1d1879b07c6155c2f5819c81cf118449d8611055e18a41ad887302aa042c07385f7077205343a985f309fa17b43cd40e780de0abc314835b02160ea405586530ce215a42b186e50c6a153c33a85a710f2065407382ef05b609d430e40e1870605bc317843f0c4a00e42308873001218b400c810b093a00440b2861902c608a415581e30b3a1c442a8818300d217cc0a680e10bed060e0578155085203ac10683e307ca0c6431a86530a5621e42fb84f105ba06643e884cd09b21d8a0b7c0090c5a00640858383093a0044214842f038e148c31283130ce60c3c34385f306b200c43cd865d0b5221fc30c8347069224ec1d18611016a0abc40785f680330e0c24e80110852002431685ff003218bc21781c70c4a0c4c339830f0d0e17cc08f83f50e8a0d2431480dd074617dc2138619015209040aa866f054a1cac44582a30c3a165c31a84fb0dee132c3f78632803317fc1c18165003218d41fb845f0a56219c17182e502c621ca00cc383003217cc038c46102dd00660388611056206b4004862d0a1e0e0c00884290062047c03580190bee090417a838f0c5101c6004862d07060044214846300e217dc120811d030617cc0e288731276055430c80ad1115060e231838302df0c541bc892280e30e0c0088429001218b43bc8625007200640a685f280330ee4287849d023e07140cd85590cba1bdc2d48019043e096c17a82ad0c3100661dc849d0f42237426285fb091e18cc1e988f4802300243168383003218c400885f300e218840c1816f0bed067637084c70c6a13f4488416f893a00c408f81c50772066c32e85a90ac2197c2e7855b0c92155c2f583150e8a18a42ff819d0c5e10cc439815502de087c37084c70c6a13f415983e509d906761b181c50a4621fc23f8619067e02d442f83fe83370c543a286290bfe01a403e4183802217cc0388621001218b401880190c620e0c0c1857d0afe1b142e7862906c61d9c45e862f087e18920c1c0090c5a0e0c00885f300e2188408f81c50482060c2b4803101e6186400c863111aa05bc30880250e2e0ea43128313087211bc2b8418380621974382816f004201f431440f382b21ccc3954071802217cc1c180190c621274004862d030603cc31784330b0a17dc08d8071034606ec0d7860b0c22118c24484830c520dc41a38453127611c431286330c3218d41d4872b0a061b244154071830601c430a8383003218c424e80f30c5e16142fb823b001218b400885f3023610cc01888ef0c3209543b884c70c4a0e9419940f3830601c430a80110be600c400c8631039203cc13682550bee23bc30c40f3802217cc0e4818300e218540188383003218c424e80090c5a1dc431280f30bee19ec0cd85ff0c3202bc2c040f386da072408d83a9047603ca0cdc769016a106c2504183802217cc00c8631001218b429d85450c6618bc0e4816b8c5203e63f786d50f5501c600c863104c200442f9803107061274004862d0ee218941b480710c3203e431781c902d617dc1dc867b01aa17fc3198069021202142ac81718dee1fbc314416b82b20da408d83a9117103e60188383093a10cc2c284c70bee0e9408d80ef845e03e2038c0110be600243168383003218c4130849d0ee218941b480710c5e10cc2c28895098e1b342fb8633074a0e6c431811b0db218d43088503035e01ac41a85610cbe20ac31440718be618b41b48261093a1dc4018847303920dfc03886330a2e03bc2fb83b90cf621643b480b50bfe03dc20d86d900d21ad430880850c6a157c3b540ef8392046c1d480ee80e3098424e848f01aa1f3c1cb839b072a106c20a86d9120220fa008c0190c62004410f80710bee090411d822f0c42185430c816b001218b41c1830f0c4a0ea424e81d902c20b2c1248901042a07d41cd83a10bfe187406a8881020a18cc317851706ce05c429786350d560f9415c872e82e31fc4100830082d70e0c00880710bee08bc30c823b0c2a090431080090c5a0064318830f0c4a0ea410f849d0c2205c43d4862f02d614ec24782970f9e106c480821b0bfe0a8c16782c300de18d4270850b079a0ff20b5c62d075218cc0b58105022217fc2fd83df052905c61d4849d073602dc2ff810501aa18cc0b587890c5d05ae0d880ef8d7218a206ac53b091e1fc2038c011003218c41c180430ff2188412f86af0c2a088c30c401187060064318830f0c4a00e424e80090c5a004431080ef0bee0ee402180710c32096c05a891d01aa249412685fb01ee18bc30a82d7038e148c30881570cb1)))) (q (q (q (ReplayFast.packedGroup 6 0x20c2fb80ad001218b407b8077023617cc18780890c4902362ce87110b3619741c180110c0610ec0388619010617dc056826b0fe61844018862f001218b402885f30ffe0c3c30a8625044a00dc064405180d600bc0db836d010900c601583830022180c004862d086e01c430c80310bee02b40288631093a09ac2a287730fe61df426386250c22055420f83a5072a18a404680370f6e17cc31a806b02360af4408859b041d01460088603086e01c430c80310bee02b40f6802b001218b411983ab096a176c2e887110b2a078c10582a302aa006c0ad86530c221c4c2ff40318022180c1c1843700e218640f6802b001218b40248269125222643bc864b0e4e1a0c2ff86310c4a184430a8155015e0e9c15d8227096a1774107402b87060044301842900e2186401885ff015e00ac31880510bee0124134864b0c22056c15d820f0b2e19b4049862f03da024439380e0812710a40388619006217fc05783830022180c02885f704d20124325861102b60aec107859b0a9e1974037884d0c1600ac318842b035618940cb83b7125611d40f585fb0be603ec02b4091909a182c02481ed02fe1b743938149026e18540fc828b0bf501460158631006217fc21480710c320e0c004862d04660eac02886530ac615b42ca855303c622a425982bb056e18d4289851d0c221874319862f08da132c16940518022180c028825d0c2a00ac31880090c5a0eac21480710c3208cc01885ff020a02bc00d802f006e082c2f986250b3a167c0f587110aa6031425980970a3a17ec317805f02760dec0494051805618c4004862d075610a40388619046600c42ff8105015e004430187f30c22056c105859d0b3e1c442a9892f019212cc2f9802d006e14740f5884902fa18943178013084a0142015c42900e2186401885ff015e0e0c008860304d61fcc308815b00de0aec107859b0cba020c2fb8091005600dc312408384d601243a588530e4e0bf43e4402b885201c430c83830022180c13587f30c22056c01885ff015e0aec107859b00de00ac2ce85510e221974004862d020a0244075862507c60f9418c86350ca614bc23582250f9e043c1f04031885201c430c83830022180c00b8031043e1fcc30880ef01ce17dc1198225015a18c430a849d0ffe17cc078802f0c4a0c4c339804d076a0cbc393835905fa020a078c0ad006e002431683830022180c3ff85f306d212743088083024a17ec078855700fe016431440f182b6165410782bd0c6a14bc48c40838022180c3ff85f302b603c404285570b2a083c15a82bd0c3a18d4147808281e3004430187ff0be606dc0d4862f10a2182a073c21f0cf604ac07340ef843e0e0c008860301ee01dc2fb867b01cf1f2431880e1844e185203bc0110c0600243168225023618543ff85f2806310a400b80710c320e0c0088603001218b403b87f30c22056c01886310cf617dc056820b0b36167432e87110122189401b83a911d60222048c383093a004430180090c5a0c4c339830f088a17cc08d802f009a0cbc39383590f25022638880110c06002431680370752032408d81110be6236c2fd40318706004430180090c5a00c42cf855301120e941d585f7009202cc095867e806310a403886190706004430180770fe618440ad81e304160af405480ad0c6a17dc2998049025618bc3de803080ef10a403886190706004430180090c5a09a413585f70c620eac05680890bb6174438885950416006c0ad80c90c22046c0e980770be5022644f84b30c6a1474299862e80ef04bc03980110c060114048878b0c5e0dcc018c42b0c49005e0088603001218b4018821f04d209ac00b85f7075618c2018c0670022180c3f9861100d617cc0f58045025e022400cc00b1091005e00b8021003e019c03886190706004430180090c5a082c018859d0c6a1c443c385f70192046c00c40718022180c07e87548063005c010801f00ce0e0c0088603001218b4105859d0b3e1c442a9889f0c6209ac3f9867b0c2217dc03580c9003317cc08881eb008a247c2fd4011870600643108011006217cc0388631061e189421787a90c5d01c601885f300e200643108011085200243168431085a03fc312862f0ef217dc1d5806d0ada154c230891b09fa12ca018c0710032188400880090c5a00c403b8631086210b4312862f0ef217dc1d58247124e158c2b685950aa61cac25986190a0e119431a40778c52127400c8621002210a40b280e70bee01dc0708395068e0d34263894b04aa18940b1842f0dae18ba073c071001218b40848069006200643108011085209b444c874b0c5e14ec0e4863300fa1be43f740e1862a00243168363093a01c408480690062039400c8621002210a406080ab00ee24cc1d183a50ce61894217862f08c221cc3db863507ca03843e3807f02ce0d0406486450edd03861f280ab021201a401885570ab619d42ca86e501d61cac32982c10c32087c36c861080ef0024316836300e20064310853b0a8a18cc31787ef0392179432e87c680e30064310801108520594004862d0bfe01c4317842f085a18943188313093a0c3c33985f30d0e0db40e4862907ea0d243a280dd084e17dc30c816302361cac168859b0b2e197437b87490fde016c02c86330c1617ec29d81cf05360c12038c0190c42004421480090c5a14cc31a831507ea) (ReplayFast.packedGroup 6 0x1e6a00dc149029e07e413f860c802f082410582ad120e0aa40aa863f10ba184a008c4fd070210ec022800f0c46148c28686370c7e0ef424b84bf0a32123431e400f84d607ac3dc884e8013002431680110c06005c310801b0c32057c0418089006218c421d825900ca17dc00786b7009a18941d4802a801f0014007817c80cb0044301801700361864018863104b2020c044815f0c420124038820680570044301838300361864018863102be00ac439862e8057004430180170706006c30c80310c6210ec01585ff0c420024316836702be1ba4450863508b613ba018c0830112005c31080110c0600243168521011a18bc0188429087a12c431285d90bb60e9c1b385d50b7e0c6c20183390c5100c6046862f001218b401880650022180c1c1801b0c32057c189804d012217dc12b87a310d5024600b808d0c5e00c401585ff010602240088603003618640af8621001218b41d5871d0bb6174c34887110cda169c32981d70d6200bc0bc861103aa17ca046c0090c5a005c310802b0bfe020c04480110c060e0c00d861902be12a421b81a70bee02ac38e85db0e22015c3a383130c4900ae00886030706006c30c815f09520244015862f062a1d1a015c091002e188400886030036186404682590c6200ac2fb80090c5a1c742e9866d03ae1a442d385db0e2217642ea865d0a42092c30a80830112057c01882f704fe182c0498625009a05e444e81e10c2201442f94093875600dc215805706ce1e9a048c0110c060e0c00d8619011a0964318802b01060224004862d087a106421b8625079218bc35483e301b9023600b8383005617dc00d8619016e020c04480110c06057c2548621001218b425387990436086431a861105460b6428781f702a20234318871d0ba21a442f585a709d61cf422d88cd0c5d023604180890022180c00b801b0c32057c31080090c5a10ec35b8177009a01140d186250be60bd41d48369096d00ae00d86190022180c12b802a8107005c31080090c5a042c04185fe8113087c0088603002e0e0c00d861902be12a431080090c5a02242fb8245046e18c430a843b02a21adc0bb802d009a01140d186250be60ea41b4808d0bfe02dc2538799043618d430882a30a1e01ac04285570bd61f6c275408d815601a433886e90c69022600886030706006c30c815f00920224457817a8113002431680170c42004430181a70c5e081c0d18049070618c42ae869d00cb0194312402b801218b400b86210022180c0d3862f0a460e0c00d861902be209415184a9016a086402482df094e0b64308863503ee11740a8824d09d61adc33183a50bde18c4214854c8037005c1c186210022180c01585ff0106006c1168221045618c430a85f70772027c02480b30dbd020e00b83830c42004430180090c5a03dc08f811d022e17cc2fb85fb00be069c059891d0132195c31788cf0c221984312401b802e1884004862d010617dc05680890c620eac38e85db0ba21c442ca80c9003601da044c0170706020c2fb80ad0c42004430180090c5a127421d808903c6167438880570c4a0c4c3398687069222ac213862f02aa00c43374089802e0044301843b0706188415682a90c6a18440ae86e8810700ac00b83830c42004430180090c5a01240d382070c5e068c291817305460ab415482a50c6a0fdc308861d094611b427d815d09f2132c2a5826f00e3003c0bd402b802e18840088603001218b408582ab0056078c038859f0b2a18c42a985a30a421c7437e85f70346081a015c02b0852005c31082ab015e002431683830022180c10f822d044208ac31886150bee12740a88049034e0ee40bd862f098a0554247820f0c6605c42cb402b802e188415580090c5a0e0c0088603005618c424e843b00e2087c110822b0c2a17dc0d38207077218bc0d184c5091e05ac3194071802e188415580af001218b408580e5040a004430181e30b3a165438885a300e2069c103862f03461a52038c3830022180c004862d0bee02e402b8625009a1ff202bc03707520322018c0170c42004430181b50396070430885f30c16011449a402b8a4208b425885dd03c5005e0088603001218b41c1802b006218bc00b86310a3a01c42fb804904d221340c0860b0c32020c2ff80af0112089c30a81510f921ffc04d817501ee17cc2fd81d306da01a402b86110aae056c15d8595041d02261c180110c0601c42fb81810c3200ac00b8631006218bc004862d0a3a020c2ff80af04d2012425885d10b2a078c10582bb003600a4308864b087a18941d383670e31020e0c08619109a182c059812b01ce03343e484b1012a026430a85d30bf619b414581fa80e300c431780090c5a005c318851d0056004430183ab095e176c2e887110b2a01c430c80ad046601dc00d865302b603242ff8611023604442f985fb008a017c41140718706005c31880310c5e0024316851d00560eac25785d90022180c254825102be03f40388681014610f42ff802d008a18942f9806904e501de0568882802f0e0c0088603093a09ac21d80830fe601c42fb86110c3202b40ad8089041e082c15d82bd044a01dc2ff86350c2a005c29780f10ee21892044c3830022180c21d826b0fe6184404185f7006218bc004862d0b36167432e808900a202342f983a9061e1892044c3830022180c21d80710c32)) (q (ReplayFast.packedGroup 6 0x238c15183bf0bfa22fc08985570cba16842d4803f0a3218f442184cb025a187c2ff80d904fa09da01fc38105e60bd4144821f112218f2017c381000218ec48b8623078a18ac001862706be11841ba84330a861f041df87530912185c2fe861b034622fc11085570b2a078c016c2a3120e0ab431f800587da243a000c3810c56000c313835f0066001431b8693004600040d1802f0c72118401f8623037e0714306802d0c0900fe1ba83810c56240c0a28549093618f41df870d090e0fbc2fe83cd089217fc02c84d100d203ec37c807e805f0e040e481cb0c0a20bc31140018702001431b86930046028431580030c4e0d7c0008605105e0124311802f043e08e404687df0c2e10a421b85fd02a218e445f85610b9e20b423f863d089e124c101860c805f0e0400286370c560004302882f0c46012434980230142000c313835f006600bc2588429085618e41ba803f0aae19742ca85a9009a03dc09c812d05ee0bd42fe85ff050a0abc30689350c2501361ba8381105e188c024869301420f2c1f787350822186c298870303c500fe1c0862b05221e6c2fe85ff07b204e4418402f80460e04315835f006617642e8865d0b2a0a443cd85fd0bfe0f6409c884707de033c30d840b01520dd41058639004210ac04540018702001431b862b0006189c1af8033086200bc02685d90ba6197438285d50dee000401f404d870218ac0018627000a18dc01784310d26008c1af80330962230c10f823d0462000431186170c36179448181450cba172431e883d105a02c431c85ff0a920c1c03487eb0c19008e1c080230c46147c28a85090c7218f431f837510e9008e1c0802280031a4c05083810c56087c11e8243095a185c3118903028a18f44058001009a18e422588c109a60f341ea827b01c617f2026c3810c56126c2a4830707da1c34306863f079a114424c402f88620e04315835f006600ec02582430bb2188c25780239206051431e851109fe18e431f8375081d00161c0862b0006189c1af8033074e001431c8461004600bc30284310e7e188c01d821f047a08c430b861b0096176425784fd0a26141c31e863f07820a5c25282cf09e6054c18182d503b613e4265860d01ee04dc2ff861307c6187c32785fd00de03a2025c35f006622da01dc431111e222438c402f800a18e41d3835f006610dc024802f0c46148408f808d09661d942ec402f809221340f682690cca1c9c0bf860d0fe6186c30b814900b6184c113806b0102155c2ac855b0b2a19b434881e303f21f7425940238c56001431c80230c1a06a40df81bb0c26188c302815d086e09a402486828047068c31580050c7211841d38033005a1814218873f035e188c3098023043e08f411886170c360a4c01e82cb06020bfc03380f709fa20442ec883280471cfc3118431074e18ac1af8033111e1c642ec85d1004e008c01485951022082c084861b0bfe058438a402d886e053c4268049113a1d6431140058f3e07240e581c30c0a188c426860c80070e04315830b062200b431c83650006183402d844f038600142fc88e70142012c1e1886b0c6e10a421c863b0a3a1afc23f821f0b9a035c36287ba800b0e040168639000618340e1862b089e016c1b28311000a18ec048802f0c6e0eec1b7877b0d0e10a435f402f823614741d586970e9100160178381005a18e4001860d038618ac02d836506220c2c3398439064e242c19683490c6e013408d86050e92155c2ac855b0b2a1bdc324872b0fde186c31e849f0ae212342138613098a1f840aa821f058e185a001c3810c5600b431c836506220c2c001862300f217e401d863b0ce610e4193890b065a0d241a583470c6e0014000804d0c0a072402885570ab2165437b872b0fde186c31e853b00e101462fc811b0f8e01442ff86130ae20b440c580bd10ed00ee1c080790bf200b431c83110c56024401d863707760dbc3bd80988077024408d851d075600ec25986050bb2013421e814f0cba2274028861280f30e040018623005a18e4188830b0c56239c435884d0c6e10a421c86050c76072428e807901f2087c11e863d0c2e054c1e04003870200b431c8311061618ac00185f911ce21ac31b8429087a10e429186050c76090c03c4003870200b431c81cb0c560d94188830b01820464049863b0ce610e4193890b065a0d241a583470c6e00140008003009a148c30282410136186c05e872b015a05640b982a50b361bfc151861f0cba17fc07a88bf01b617f204dc3810c72148c08c81cb05ce01ec24f85710c2607cc02885590cba1bdc2d487ef05ee18f413d848d031e12fc26f8392812700bc1c0802d0c72072c188862b0122147c049863707760dbc04cc687085210f403c860481270eac45d871c805b0e04188862b086a11844a68371100a1a1c2fc894b005a01341d283bb0c76181431b80910236024c30680990c46071438e8521117502661888371086a1a1c1d284610c56079c46284fd0a7e12cc31e87910bb5024e31583630236016c0dd85670b7619542aa85ff1162176c056863d09661c7430d85070c4618fc1fc84a511a102461198247047e186c302892d0c2d023611682390113186c42b86168107124448a4071893e09541c4406581520e0405083c504da1d4c068861b025602bc2ff4031892e23ca015c1c90a320a0c11a81070cee) (ReplayFast.packedGroup 6 0x1d5408d85130c3618f449784530ad2158c306865d0b2a016c03b802100fd004e1d683810c5617640098637002a03dc08085ff07de126c31c842b0096068c0e481b70c0a073430940158bb61c442ec803311da0322009c5db0e221764019811b11da015a006c3ad0c560d7c0198119048a003431b85210e3a17642ed865d0e2216fc19b8056801b18ac006861b048a04641d6835f0066004c3b285690bb21c5c4748841015610ac31f85ff0c7211ac25283f08027068c0df81cb038a06cc30686390c0a184c2308375086e196c0af84890892114c3ab84fd0c7a092c25986170fda174a006c24502320eb449785690ac615b43b285950aa6078c17584b2800b0e0400085f90c56000c313835f0066001431b800d0c46046400f80130c3602b4115802d03c6166c2ce85950cba1c442d18087117e1f1c06182ef00aa17f42ff809504f60f643bf40138702001431b800d0c46007c00085f902320ef431580130c2e1244489824f0fc218e43f88429087613f429c86050c7a0904225869880270e040028637001a188c00f80010bf204641de862b0006189c1af8033046e004c2fe80a507b200543e380870bfe01541a08343024e210c38680e30c7a13f413d84d6802b0e0400286370c56000c313803306be00042fc800d0c46004c2fe83d9046e007c08c83bd0ab2156c32e866d0c9216a4012870d002a049c2148433087617fc31c860500d2223400e863d0c9a12341848826804b13f429c858b05ed00561c080050c6e18ac001862700660d7c00085f9001a188c00985fd07b208dc24f83bd00f61c343ba84bf024e096424685ff0c0a014c31e802b050618e40fc846106ea0d440a4848908b2062400a401f8346072c31c846106ea2062009c2370232016404b828103f6163c2c8865d0e22231c03f400d8702001431b83bd000217e431580030c4e0d7c0198547121204fc30b85fd021a016404b800d0c36127c038825508361fc4375838d017604cc386400d815a089406185690ac619742ca807f0042082a002c381000217e400186270236004c31180050c7200340e481b70c0a184c21d8930801b0e04315800d0c7a14ec08d800507520d7c3b285690b36007c4748057085202b4038861a803f14ec2468381043e1fc41c2838b003e181411d861710ca0a5c4a4401f870210ec01887f300e218fc309861b02b60af4056820e80270e0431580030c4e00042fc800d0c7a123408d83a906be00cc00986390a46072c2d88829022a1d9430286430bfa16f42018339063a009c19a821f046e185c0a882a080270e0431580030c4e00042fc800d0c7a123421985370026007c10f822b0a7a130200fc3810bf2046c31383a90eca15a4006863d091a0d7c019807b0caa15f402b80cb003e009c01280ad012a021430d855b093e020c3218389097e185c18e8259070e025c19d833d0c0a014c2fe857902d218340a488028027068c0df88130915003608d83a906be0e041e7872d0c720014311851b105616f42dc87650dee134426a834305da16ea002c38108661514038861b015a0014302872b045e001e2ce871100ad0016135877d08462022000c3810006189c019862b0142000431d83c5000a18dc0038623099e09b431e800d0026181421d8049109a1fcc06b860d0c2603dc47881a90df2216a009c381000218ec0038623099e18f400286370006189c31580130c7210bc0e480f880270e041e2826d099e18f4006862b079e10cc2a288fd00ca01c430b861b02b2088c10585970dee1344478844911ae1832006c5030a2e18fc3708638800f0e040028637000218ec1e280a10c56000c313835f0066001c31c8433001a181400984fd0a36143c31e88550c7d004e0e2811f078a0e04009863d0a6e12343a987f1097e186c10f890702e5004e0e2811f07020f3c009821f04ce169430b4013879e071408f83c507021b8431f801305221e6c03e85fd0bfe0084090801f0fd2186c114888a80270e042ac865d0dee16a426a8051050613142488616801b0e04219811f009209bc22085cb0c7a184c28d806b036602142ac86f711e21d7430640078702001431b811f000218ec1e280a10c56000c313835f006601ec239852303960dfc017863d091a001c2fe83d1117e156c2b086430c92173c32f83ff07c60034302843b009209bc3e986df01ae127c210841d017e03b41ab400d885e11fc19d844f063e1834014801d02da196410f81490d3e185a003c38101420f14017863d091a148c08f83dd0726001c0068013007e16a40268605085e019c10f82350542185a033c48d039611cc173807b07020bdc34c827b0892113c3f184e30c1a14940c64051893e241c3b0861a809b10ec3e9842302f500fe0e5811f006619743ea807d10b610a4217806b0c1a181444e8612805f072c291835f00661fbc07c844b0bca10bc026865d0c0a17f43cd804904de17fc09080d6800b0e04000863b014218ac001862706be245c311802f0c72072c002863f0a1a00fc29c863d089601342fe83d9027201442f285c908fe10bc302804904de202a028c28709a6183413d86f4809b22fc14484e4807f0e0448b8623039618ac1df85fd117e156432e86f70b5224141c083bf0bfa245c31183c5091a210c3f8812d043e099c2ff871b0c2d00161c089170c46072c1e2862b092e001423583ed0a5a))) (q (q (ReplayFast.packedGroup 6 0xf2a008c35b074e14843f28730801f010c09a86c080170e0431580010bea0cac3138043000e18ec00187d70c6e0d6c1d3800d02ea002c0a8804f0d1e185c3118135003614842fe88d90b2100360d181ef0f3e18e2003c3810c5600042fa80070c0a003400785f904de0052007c381001a188c00085f5000e1814022843b0026189c0018037001e0964132861b0c2e02b4008834f002e167438880df0bfa017c34780f7027a015c31b40118702068c0f081ef03aa183431c861304fe00440ad876c801f0e0400686230c5600042fa80070c0a011421d80130c4e000c007861b093e057c35b83890dce1d5c0a4814f02a213f431c81a303aa183430b835d0c26113c13f801b0b1e16342c185c90b4e061423d819305e1003e1c0800d0c46001c302843b000217d40098627000602b400784c90c6e047402b85630b2a005c0f1834f05520754309400f87020034311862b000e181400085f50026189c001863d001e18dc209802d0c7211540f180110896165c37b828709a6183413d8640801f0d6c08e851b079e1c22006c381000217d40038605008a10ec009862700061b3c13587ff03d6212400785f90c2e1d542b98149029e151c29d80370c3617f430686370c7a02b41468097075207fa003c3810c5600042fa80130c4e000c01c800d003e18e421780190c461b3c12a85f90c3602b439580f30b3a165c0de81b10e221bdc306861300c21cec31b83a9000e1fbc06380f7022218f404a86cb0bf900661c080010bea004c313801f0c7210bc00680390006071c00c8267049e17e4079861a80330e043158003003e18e400085f50026189c21781c7003218f4246801d001a00e430b80250bf200842d884bb0c6e0ddc392880101ee04c41f183ed0bfe18fc159850d0dd900961c080a10086096c30d8581015202bc06781290bfd008617381650bf209c42d8849f0c6e14e425f401f801a0e0431580010bea004c3138039000611843d4843306f2188c00f80210c6e00a430b80250c7a146c1e7828309aa178c2f4858d0b5a07e417b814b023a045c30685f90bfa07a40218062804b14dc48684890c1a07743098157004900a6133824f0bf2186c08e8006804b052c13f8576800f02b4003872a80430e0421983bd0a86120424481e90c1a1164246872507ae12fc07b813d0bf2127c48385fd0c360a142cc872a801b0e0400085f50026189c006863908c21ea421983790c46007c010863709921d3a010c3810c5600042fa87a90c460de421984610026189c00180210bf2028402183c501ae11a437080f70252184c31f85ff055e143c1f286ec80430d6c1c083a9023a008431e848d0a6e130424f8497120e186c31f850f02e5008608e851b079e0a7c40a860d0b7207a437b84850892134200fc3790c56068c0d681b9090a1224309860d0892114c27e854308d2234c31e8637008603dc1e784d106b617e42f383a90f6900361c0862b000217d400986270072000c00681c7037a06c4311860d0c261b3c39d846f00ea17e431b803d0752186c056872b0b3a165c38886f701921fbc088863d103617f2006c3810c5600042fa80130c4e10bc001800d0c461b3c2fc803501e6186c24f801f00e210540108637077a1fc41c683770f9900861c08035085e03cc30d835d01f20ea431e881b0bfa0f4408885af0af6100c1f1850b0d5a18fa00fc5470a7618dc07c863c80270c2c1888373064d003600183810c5600042fa801f001a189c1b98330801b0e042178019003a18f400986370b6217e4021800c803f0e0421484390c4e006431e801d0026007c31b8043004100761c083b1078a0072010c5b10bf1007e1c084290872189c00c863d001a004c00ec5f90b6218da00cc35d0072112c28c847f0b9a171c2e285b50c921bdc00e84d106720c7a009c48d10e100361c080a10fae035c31b80f70252148c07c85ff0c7a12343f885250c7e0f9444d4003870218ac00085f5043e000c2fc80a100861f5c31b800d0c46004c31d83c501ae034c04e80f7025217f42ff80bf07a2127c00a8605046a185c24888e1098a1fc431c842909fa071c1b080f90c7a1494323863e802b0e0402180a1078a034c06b8129017e127c3eb8637013a17f41e88623087624dc0af86b70fa60e2431c88610292053c24684fd0c0e183431e88c1050a0174227818680270e0400686230c5600042fa821f000617e43eb86370086090c11c86050c2e0cac04681510c4e10dc0ba863903461e7a006c3810c5600042fa821f000617e43eb863701421b3c45688fb0c760e9434e860d0c4e003430b823d0c0a0064027400d8ffe181421880050c721c8431e8513095e1a944784005837a1e7a001c21f070218ac00085f5000618ec0028605045e090411d861b0c46185c3d480a71212124431c863710ca183422b81bd001a18f407c8429085e1f843398626801b124429d80d5052e1132002c43b008a0014311823704560222002c7ff03d6185c3aa82250c35000e1238245047e181431187ff0c2d00061c0862b0006189c00085f9000a18ec1d6800d0c46004c10f8233048e08fc30d86050c2e057c0a8877d078218e431e842b0a22112c25785d90ba6175437b86bb06721342009c3810c56000c31380010bf2001431d800d0c460eb41af8033002612d4259888f085210ac27e86050c7209e40f686370916) (ReplayFast.packedGroup 4 0xb04007863903e21e2c1a9849a801f10ac282845d0e0e12d2006c3ad006e18ac0078605008a003400885ff0ca615b42a9871d096a12cc311842b09fa225c31c40118c56205c23b8623002217f2007c62b06b60eb401b8431111e00ec02085db03460ce438884b900da188c40b85fe80170e0400285f9000e18ec001862b000217d44a3830b06560c441b980470c721814194842d006a0e941dd84b50c6e17642ed851d06c21c1438885bf10f601b445986130bfe17f403a81230e1500161c080010bea001431383730cd500161c0800b0c0a00042fa80430142001c31d8003001e188c0a088fb0c1a001431b83770d261f5c33c801304a602fc17d870e800b00e4315835b074e001401d8639034a234c3094013808602841c083770fae19e440b86d0801f0e04003863b0c56002c3028431007200042fa80430006005446180130bb2003c38285fd11aa004430986c70c6d00561c080070c76148431b86930045004e0d184310072230c2ec870511aa184c0ee81d10c7218341ae879680170e04003863b000618ac00085f50656189c005826904ae098c311861b0c2e004c0d181e103de075430686390c2609fc215835d0a3e113c15486bc80270e0400582690c4618ac00085f50656189c003863b0006003c2fe80110c6e0ddc34981430e82)) (q (ReplayFast.packedGroup 3 0xde41bb86390c6e10ac28e84b50e32176c2e980270e2216fc37b80c911661fbc08e85fd0c7a206c311400d8702001c31d80050bf2002c31383ad006e000c31580010bea003431b800f0bfe04c41f78073011e068c008863908560d7425a87190076176418686050baa17242c48357008a1c7c49f861308b6188c19d839c802307bc0f881dd0c0a188c3098431111e19a446a400f8702001c31d80050bf2002c31383ad006e000c00085f50156003c3118103019215b42a984b5108212cc447842b0c7e13f4302863908d61d42007c381000217d400180070c7600142fc800b0c4e003431b83ad0e76051c309840f0c7e) (ReplayFast.packedGroup 0 0x241c0862b000217d400180070c7600142fc800b0c4e00dc1d6800d06b2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16275 : (runProg 6 (evenMask 217) (s16275,get4 s16275 0) p16275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut.1 cut.2.2.1 cut.2.2.2
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1816 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1908 := (m.upC 36 1 [37, 38] (by decide))
  have Z1916 := (m.upC 36 1 [38, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2088 := (m.upC 40 0 [41, 56] (by decide))
  have Z2092 := (m.upC 40 0 [42, 56] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z5449 := (m.outerC [21, 22, 49] (by decide))
  have Z5503 := (m.outerC [21, 31, 49] (by decide))
  have Z5541 := (m.outerC [21, 41, 49] (by decide))
  have Z5548 := (m.outerC [21, 42, 49] (by decide))
  have Z5623 := (m.outerC [22, 31, 49] (by decide))
  have Z5661 := (m.outerC [22, 41, 49] (by decide))
  have Z5668 := (m.outerC [22, 42, 49] (by decide))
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
  have Z6101 := (m.outerC [37, 41, 49] (by decide))
  have Z6108 := (m.outerC [37, 42, 49] (by decide))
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
  intro h3 h5 h9 h45 h53 h57 h73 h81 h103 h109 h115 h117 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u3 Z88 3)
  have u37 := Z1890
  have u101 := Z1891
  have u102 := (R u103 (R u101 Z1908 101) 103)
  have u69 := (R u103 (R u101 Z1916 101) 103)
  have u41 := Z2083
  have u105 := Z2084
  have u42 := (R u57 (R u41 Z2088 41) 57)
  have u43 := (R u57 (R u41 Z2092 41) 57)
  have u49 := Z2488
  have u113 := Z2489
  have u50 := (R u57 (R u49 Z2492 49) 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u58 := (R u57 (R u49 (R u41 Z2901 41) 49) 57)
  have u59 := (R u57 (R u49 (R u41 Z2907 41) 49) 57)
  have u61 := (R u57 (R u49 (R u41 Z2910 41) 49) 57)
  have u25 := (R u57 (R u49 (R u41 Z2913 41) 49) 57)
  have u97 := Z3894
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have good : Claims4 f s16275 := ⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z1340,Z2460,(R (R (R Z5259 u43 43) u50 50) u114 114)⟩,⟨Z376,Z1531,Z2887,Z376⟩,⟨Z782,Z1673,Z3266,Z782⟩,⟨Z1070,(R u105 Z2101 105),Z3530,Z1070⟩⟩,⟨⟨(R u3 (R u1 Z100 1) 3),Z1414,(R u115 (R u113 Z2615 113) 115),(R (R (R Z6001 u42 42) u50 50) u114 114)⟩,⟨(R u66 Z500 66),Z1564,Z3035,(R u66 Z500 66)⟩,⟨Z804,Z1861,Z3283,Z804⟩,⟨Z1199,(R u105 Z2211 105),Z3589,Z1199⟩⟩,⟨⟨Z161,Z1430,Z2672,Z161⟩,⟨Z565,Z1592,Z3100,Z565⟩,⟨Z820,(R u37 Z1933 37),Z3306,Z820⟩,⟨Z1216,Z2263,Z3763,Z1216⟩⟩,⟨⟨(R u66 Z285 66),Z1452,(R u115 (R u103 Z2819 103) 115),(R u66 Z285 66)⟩,⟨Z718,Z1616,Z3207,Z718⟩,⟨(R u115 Z980 115),Z2044,Z3399,(R u115 Z980 115)⟩,⟨Z1239,(R (R Z2380 u102 102) u109 109),Z3875,Z1239⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z1383 u25 25) u59 59),Z2482,(R (R Z5503 u50 50) u114 114)⟩,⟨Z400,Z1535,Z2891,Z400⟩,⟨Z786,Z1731,Z3271,Z786⟩,⟨Z1137,(R u105 Z2146 105),Z3540,Z1137⟩⟩,⟨⟨(R u3 (R u1 Z104 1) 3),Z1418,Z2628,(R (R (R (R Z6101 u42 42) u50 50) u102 102) u114 114)⟩,⟨Z512,Z1577,(R u115 Z3045 115),Z512⟩,⟨Z808,Z1885,Z3294,Z808⟩,⟨Z1204,Z2241,Z3617,Z1204⟩⟩,⟨⟨(R u66 Z181 66),Z1440,Z2734,(R u66 Z181 66)⟩,⟨Z590,Z1602,Z3104,Z590⟩,⟨Z883,(R u103 (R u101 Z2006 101) 103),Z3310,Z883⟩,⟨Z1220,Z2274,Z3829,Z1220⟩⟩,⟨⟨(R u3 Z305 3),Z1456,(R u103 Z2823 103),(R u3 Z305 3)⟩,⟨Z746,Z1628,Z3221,Z746⟩,⟨Z1010,Z2048,Z3436,Z1010⟩,⟨Z1243,Z2414,Z3879,Z1243⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1392,Z2486,(R (R (R Z5661 u42 42) u50 50) u114 114)⟩,⟨Z404,Z1547,Z2988,Z404⟩,⟨Z790,(R u115 (R u103 Z1816 103) 115),Z3275,Z790⟩,⟨Z1148,(R u105 Z2153 105),Z3569,Z1148⟩⟩,⟨⟨(R u3 Z147 3),Z1422,Z2648,(R (R (R Z6186 u42 42) u50 50) u114 114)⟩,⟨Z544,Z1581,(R (R Z3074 u58 58) u59 59),Z544⟩,⟨Z812,Z1889,Z3298,Z812⟩,⟨Z1208,Z2255,Z3654,Z1208⟩⟩,⟨⟨Z186,Z1444,Z2754,Z186⟩,⟨Z614,Z1606,(R (R Z3179 u58 58) u61 61),Z614⟩,⟨(R u66 Z923 66),(R u103 (R u101 Z2017 101) 103),Z3337,(R u66 Z923 66)⟩,⟨Z1230,Z2344,Z3858,Z1230⟩⟩,⟨⟨Z334,Z1460,(R u103 Z2833 103),Z334⟩,⟨Z773,Z1647,Z3258,Z773⟩,⟨Z1015,(R u103 Z2062 103),Z3460,Z1015⟩,⟨Z1247,Z2418,Z3884,Z1247⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z1410,(R u115 (R u113 Z2604 113) 115),(R (R (R Z5857 u42 42) u50 50) u114 114)⟩,⟨(R u66 Z496 66),Z1559,Z3031,(R u66 Z496 66)⟩,⟨Z794,Z1845,Z3279,Z794⟩,⟨Z1179,(R u105 Z2199 105),Z3575,Z1179⟩⟩,⟨⟨(R u3 Z151 3),Z1426,(R u115 Z2662 115),(R (R (R Z6206 u43 43) u50 50) u114 114)⟩,⟨(R (R Z559 u67 67) u73 73),Z1588,(R Z3078 u58 58),(R (R Z559 u67 67) u73 73)⟩,⟨Z816,(R u37 Z1929 37),Z3302,Z816⟩,⟨Z1212,Z2259,Z3759,Z1212⟩⟩,⟨⟨Z262,Z1448,(R (R (R Z2785 u102 102) u114 114) u117 117),Z262⟩,⟨Z621,Z1610,Z3189,Z621⟩,⟨(R u3 Z944 3),Z2030,Z3393,(R u3 Z944 3)⟩,⟨Z1235,Z2368,Z3862,Z1235⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1497,Z2863,(R (R Z347 u67 67) u69 69)⟩,⟨Z778,Z1659,Z3262,Z778⟩,⟨Z1038,(R u103 Z2066 103),Z3510,Z1038⟩,⟨(R (R Z1329 u25 25) u58 58),(R u103 Z2428 103),(R (R (R Z4898 u43 43) u50 50) u114 114),(R (R Z1329 u25 25) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1359,Z2461,(R (R (R Z5405 u42 42) u50 50) u114 114)⟩,⟨Z377,Z1532,Z2888,Z377⟩,⟨Z783,Z1674,Z3267,Z783⟩,⟨Z1113,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3531,Z1113⟩⟩,⟨⟨(R u3 (R u1 Z101 1) 3),Z1415,(R u115 (R u113 Z2616 113) 115),(R (R (R Z6008 u43 43) u50 50) u114 114)⟩,⟨(R u66 Z502 66),Z1572,(R u115 Z3042 115),(R u66 Z502 66)⟩,⟨Z805,Z1862,Z3284,Z805⟩,⟨Z1201,Z2221,Z3614,Z1201⟩⟩,⟨⟨(R u66 Z178 66),Z1431,Z2673,(R u66 Z178 66)⟩,⟨Z586,Z1599,Z3101,Z586⟩,⟨Z821,(R u37 Z1934 37),Z3307,Z821⟩,⟨Z1217,Z2264,Z3764,Z1217⟩⟩,⟨⟨Z287,Z1453,(R u115 Z2820 115),Z287⟩,⟨Z723,Z1617,Z3209,Z723⟩,⟨(R (R Z983 u67 67) u81 81),Z2045,Z3432,(R (R Z983 u67 67) u81 81)⟩,⟨Z1240,Z2382,Z3876,Z1240⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z1384 u25 25) u59 59),Z2483,(R (R (R Z5541 u42 42) u50 50) u114 114)⟩,⟨Z401,Z1536,Z2892,Z401⟩,⟨Z787,(R u66 Z1772 66),Z3272,Z787⟩,⟨Z1142,(R u105 Z2147 105),Z3564,Z1142⟩⟩,⟨⟨(R u3 Z113 3),Z1419,Z2645,(R (R (R (R Z6108 u43 43) u50 50) u102 102) u114 114)⟩,⟨(R u3 Z517 3),Z1578,Z3052,(R u3 Z517 3)⟩,⟨Z809,Z1886,Z3295,Z809⟩,⟨Z1205,Z2242,Z3618,Z1205⟩⟩,⟨⟨(R u66 Z182 66),Z1441,Z2748,(R u66 Z182 66)⟩,⟨Z591,Z1603,Z3135,Z591⟩,⟨Z894,(R u103 (R u101 Z2007 101) 103),Z3316,Z894⟩,⟨Z1221,Z2275,Z3830,Z1221⟩⟩,⟨⟨(R u3 Z306 3),Z1457,(R u115 (R u103 Z2830 103) 115),(R u3 Z306 3)⟩,⟨Z749,Z1634,(R (R Z3233 u59 59) u61 61),Z749⟩,⟨Z1011,Z2049,Z3437,Z1011⟩,⟨Z1244,Z2415,Z3880,Z1244⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1394,Z2487,(R (R (R Z5668 u43 43) u50 50) u114 114)⟩,⟨Z405,Z1556,Z2991,Z405⟩,⟨Z791,(R u115 Z1818 115),Z3276,Z791⟩,⟨Z1163,Z2169,Z3570,Z1163⟩⟩,⟨⟨(R u3 Z148 3),Z1423,(R u115 Z2659 115),(R (R (R Z6187 u42 42) u50 50) u114 114)⟩,⟨Z545,Z1582,(R (R Z3075 u58 58) u59 59),Z545⟩,⟨Z813,(R u37 Z1925 37),Z3299,Z813⟩,⟨Z1209,Z2256,Z3656,Z1209⟩⟩,⟨⟨(R Z192 u67 67),Z1445,Z2775,(R Z192 u67 67)⟩,⟨Z615,Z1607,(R (R Z3180 u58 58) u61 61),Z615⟩,⟨(R u66 Z926 66),(R u103 (R u101 Z2018 101) 103),Z3339,(R u66 Z926 66)⟩,⟨Z1232,Z2345,Z3859,Z1232⟩⟩,⟨⟨(R u103 Z335 103),Z1461,Z2840,(R u103 Z335 103)⟩,⟨Z775,Z1649,Z3259,Z775⟩,⟨Z1016,(R u103 Z2063 103),Z3465,Z1016⟩,⟨Z1252,(R u103 Z2425 103),(R (R (R Z4681 u42 42) u50 50) u114 114),Z1252⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z1411,(R u115 (R u113 Z2605 113) 115),(R (R (R Z5864 u43 43) u50 50) u114 114)⟩,⟨Z497,Z1560,Z3032,Z497⟩,⟨Z795,Z1858,Z3280,Z795⟩,⟨Z1180,(R u105 Z2200 105),Z3577,Z1180⟩⟩,⟨⟨Z158,Z1427,(R u115 Z2663 115),(R (R (R Z6207 u43 43) u50 50) u114 114)⟩,⟨(R (R Z560 u67 67) u73 73),Z1589,Z3096,(R (R Z560 u67 67) u73 73)⟩,⟨Z817,(R u37 Z1930 37),Z3303,Z817⟩,⟨Z1213,Z2260,Z3760,Z1213⟩⟩,⟨⟨Z263,Z1449,Z2787,Z263⟩,⟨Z647,Z1611,Z3190,Z647⟩,⟨(R u3 Z953 3),Z2041,Z3394,(R u3 Z953 3)⟩,⟨Z1236,Z2371,Z3863,Z1236⟩⟩,⟨⟨Z353,Z1519,Z2864,Z353⟩,⟨Z779,Z1669,Z3263,Z779⟩,⟨Z1039,Z2075,Z3512,Z1039⟩,⟨(R (R Z1330 u25 25) u58 58),Z2457,(R (R (R Z5081 u42 42) u50 50) u114 114),(R (R Z1330 u25 25) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1360,Z2471,(R (R (R Z5412 u43 43) u50 50) u114 114)⟩,⟨Z378,Z1533,Z2889,Z378⟩,⟨Z784,Z1675,Z3269,Z784⟩,⟨Z1117,(R u105 Z2144 105),Z3534,Z1117⟩⟩,⟨⟨(R u3 (R u1 Z102 1) 3),Z1416,(R u115 (R u113 Z2617 113) 115),(R (R (R Z6056 u42 42) u50 50) u114 114)⟩,⟨(R u66 Z503 66),Z1573,(R u115 Z3043 115),(R u66 Z503 66)⟩,⟨Z806,Z1863,Z3291,Z806⟩,⟨Z1202,Z2223,Z3615,Z1202⟩⟩,⟨⟨(R u66 Z179 66),Z1432,Z2674,(R u66 Z179 66)⟩,⟨Z588,Z1600,Z3102,Z588⟩,⟨Z822,(R u103 (R u101 Z2004 101) 103),Z3308,Z822⟩,⟨Z1218,Z2265,Z3827,Z1218⟩⟩,⟨⟨(R u66 Z290 66),Z1454,(R u103 Z2821 103),(R u66 Z290 66)⟩,⟨Z724,Z1618,Z3210,Z724⟩,⟨Z989,Z2046,Z3433,Z989⟩,⟨Z1241,Z2392,Z3877,Z1241⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z1385 u59 59),Z2484,(R (R (R Z5548 u43 43) u50 50) u114 114)⟩,⟨Z402,Z1539,Z2984,Z402⟩,⟨Z788,Z1784,Z3273,Z788⟩,⟨Z1146,(R u105 Z2149 105),Z3566,Z1146⟩⟩,⟨⟨Z141,Z1420,Z2646,(R (R (R Z6178 u42 42) u50 50) u114 114)⟩,⟨(R u3 Z520 3),Z1579,Z3071,(R u3 Z520 3)⟩,⟨Z810,Z1887,Z3296,Z810⟩,⟨Z1206,Z2243,Z3619,Z1206⟩⟩,⟨⟨(R u66 Z183 66),Z1442,Z2749,(R u66 Z183 66)⟩,⟨Z612,Z1604,(R (R (R Z3156 u109 109) u117 117) u121 121),Z612⟩,⟨Z920,(R u103 (R u101 Z2014 101) 103),Z3333,Z920⟩,⟨Z1228,Z2329,Z3831,Z1228⟩⟩,⟨⟨Z308,Z1458,(R u115 Z2831 115),Z308⟩,⟨Z755,Z1636,(R (R Z3234 u59 59) u61 61),Z755⟩,⟨Z1012,Z2050,Z3439,Z1012⟩,⟨Z1245,(R u103 Z2416 103),Z3881,Z1245⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),Z1408,(R u115 (R u113 Z2602 113) 115),(R (R (R Z5766 u42 42) u50 50) u114 114)⟩,⟨Z459,Z1557,(R (R Z2997 u114 114) u121 121),Z459⟩,⟨Z792,(R u115 (R u103 Z1827 103) 115),Z3277,Z792⟩,⟨Z1169,(R u105 Z2197 105),Z3572,Z1169⟩⟩,⟨⟨(R u3 Z149 3),Z1424,(R u115 Z2660 115),(R (R (R Z6188 u42 42) u50 50) u114 114)⟩,⟨Z548,Z1583,(R (R Z3076 u58 58) u59 59),Z548⟩,⟨Z814,(R u37 Z1926 37),Z3300,Z814⟩,⟨Z1210,Z2257,Z3658,Z1210⟩⟩,⟨⟨Z247,Z1446,(R (R (R Z2781 u102 102) u114 114) u117 117),Z247⟩,⟨Z616,Z1608,(R (R Z3181 u58 58) u61 61),Z616⟩,⟨Z936,(R u103 (R u101 Z2019 101) 103),Z3345,Z936⟩,⟨Z1233,Z2349,Z3860,Z1233⟩⟩,⟨⟨(R u103 Z336 103),Z1474,Z2846,(R u103 Z336 103)⟩,⟨Z776,Z1650,Z3260,Z776⟩,⟨Z1036,(R u103 Z2064 103),Z3508,Z1036⟩,⟨Z1281,(R u103 Z2426 103),(R (R (R Z4688 u43 43) u50 50) u114 114),Z1281⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z1412,(R u115 (R u113 Z2612 113) 115),(R (R (R Z5935 u42 42) u50 50) u114 114)⟩,⟨Z498,Z1561,(R u115 Z3033 115),Z498⟩,⟨Z796,Z1859,Z3281,Z796⟩,⟨Z1196,(R u105 Z2208 105),Z3578,Z1196⟩⟩,⟨⟨Z159,Z1428,(R u115 Z2664 115),(R (R (R Z6208 u43 43) u50 50) u114 114)⟩,⟨(R (R Z562 u67 67) u73 73),Z1590,Z3097,(R (R Z562 u67 67) u73 73)⟩,⟨Z818,(R u37 Z1931 37),Z3304,Z818⟩,⟨Z1214,Z2261,Z3761,Z1214⟩⟩,⟨⟨Z267,Z1450,Z2796,Z267⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1613,Z3194,(R (R (R Z669 u69 69) u73 73) u109 109)⟩,⟨(R u115 Z969 115),Z2042,Z3395,(R u115 Z969 115)⟩,⟨Z1237,Z2374,Z3864,Z1237⟩⟩,⟨⟨Z374,Z1522,Z2865,Z374⟩,⟨Z780,Z1671,Z3264,Z780⟩,⟨Z1040,Z2076,Z3514,Z1040⟩,⟨(R (R Z1331 u25 25) u58 58),Z2458,(R (R (R Z5088 u43 43) u50 50) u114 114),(R (R Z1331 u25 25) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z1382 u25 25) u59 59),Z2481,(R (R Z5449 u50 50) u114 114)⟩,⟨Z379,Z1534,Z2890,Z379⟩,⟨Z785,Z1677,Z3270,Z785⟩,⟨Z1121,(R u105 Z2145 105),Z3536,Z1121⟩⟩,⟨⟨(R u3 (R u1 Z103 1) 3),Z1417,(R u115 Z2626 115),(R (R (R Z6063 u43 43) u50 50) u114 114)⟩,⟨(R u66 Z505 66),Z1575,Z3044,(R u66 Z505 66)⟩,⟨Z807,Z1884,Z3293,Z807⟩,⟨Z1203,Z2240,Z3616,Z1203⟩⟩,⟨⟨(R u66 Z180 66),Z1433,(R Z2680 u114 114),(R u66 Z180 66)⟩,⟨Z589,Z1601,Z3103,Z589⟩,⟨Z823,(R u103 (R u101 Z2005 101) 103),Z3309,Z823⟩,⟨Z1219,Z2268,Z3828,Z1219⟩⟩,⟨⟨Z300,Z1455,Z2822,Z300⟩,⟨Z745,Z1625,Z3219,Z745⟩,⟨Z1007,Z2047,Z3434,Z1007⟩,⟨Z1242,(R u103 Z2413 103),Z3878,Z1242⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z1386 u25 25) u59 59),Z2485,(R (R Z5623 u50 50) u114 114)⟩,⟨Z403,Z1546,Z2985,Z403⟩,⟨Z789,(R u103 Z1815 103),Z3274,Z789⟩,⟨Z1147,(R u105 Z2151 105),Z3568,Z1147⟩⟩,⟨⟨(R u3 Z146 3),Z1421,Z2647,(R (R (R Z6185 u42 42) u50 50) u114 114)⟩,⟨(R u3 Z529 3),Z1580,(R (R Z3073 u58 58) u59 59),(R u3 Z529 3)⟩,⟨Z811,Z1888,Z3297,Z811⟩,⟨Z1207,Z2254,Z3620,Z1207⟩⟩,⟨⟨Z184,Z1443,Z2750,Z184⟩,⟨Z613,Z1605,(R (R (R Z3157 u109 109) u117 117) u121 121),Z613⟩,⟨(R u66 Z921 66),(R u103 (R u101 Z2016 101) 103),Z3335,(R u66 Z921 66)⟩,⟨Z1229,Z2343,Z3832,Z1229⟩⟩,⟨⟨(R u3 Z317 3),Z1459,(R u115 (R u103 Z2832 103) 115),(R u3 Z317 3)⟩,⟨Z772,Z1646,(R Z3235 u61 61),Z772⟩,⟨Z1014,(R u103 Z2061 103),Z3452,Z1014⟩,⟨Z1246,(R u103 Z2417 103),Z3883,Z1246⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z1409,(R u115 (R u113 Z2603 113) 115),(R (R (R Z5773 u43 43) u50 50) u114 114)⟩,⟨Z471,Z1558,(R u115 Z3030 115),Z471⟩,⟨Z793,Z1837,Z3278,Z793⟩,⟨Z1173,(R u105 Z2198 105),Z3574,Z1173⟩⟩,⟨⟨(R u3 Z150 3),Z1425,(R u115 Z2661 115),(R (R (R Z6199 u43 43) u50 50) u114 114)⟩,⟨Z557,Z1584,(R Z3077 u59 59),Z557⟩,⟨Z815,(R u37 Z1928 37),Z3301,Z815⟩,⟨Z1211,Z2258,Z3758,Z1211⟩⟩,⟨⟨Z261,Z1447,(R (R (R Z2783 u102 102) u114 114) u117 117),Z261⟩,⟨Z617,Z1609,(R Z3184 u58 58),Z617⟩,⟨(R u3 Z942 3),(R u103 Z2028 103),Z3392,(R u3 Z942 3)⟩,⟨Z1234,Z2367,Z3861,Z1234⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z1489 u25 25) u61 61),Z2862,(R u103 Z346 103)⟩,⟨Z777,Z1651,Z3261,Z777⟩,⟨Z1037,(R u103 Z2065 103),Z3509,Z1037⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z2427,(R (R (R Z4891 u42 42) u50 50) u114 114),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z1413,(R u115 (R u113 Z2614 113) 115),(R (R (R Z5942 u43 43) u50 50) u114 114)⟩,⟨(R u66 Z499 66),Z1563,(R u115 Z3034 115),(R u66 Z499 66)⟩,⟨Z797,Z1860,Z3282,Z797⟩,⟨Z1198,(R u105 Z2210 105),Z3579,Z1198⟩⟩,⟨⟨Z160,Z1429,Z2671,(R (R (R Z6209 u43 43) u50 50) u114 114)⟩,⟨(R (R Z564 u67 67) u73 73),Z1591,Z3099,(R (R Z564 u67 67) u73 73)⟩,⟨Z819,(R u37 Z1932 37),Z3305,Z819⟩,⟨Z1215,Z2262,Z3762,Z1215⟩⟩,⟨⟨(R u66 Z284 66),Z1451,(R u115 Z2818 115),(R u66 Z284 66)⟩,⟨Z697,Z1615,Z3198,Z697⟩,⟨(R u115 Z971 115),Z2043,Z3397,(R u115 Z971 115)⟩,⟨Z1238,(R (R Z2376 u102 102) u109 109),Z3874,Z1238⟩⟩,⟨⟨Z375,Z1530,Z2866,Z375⟩,⟨Z781,Z1672,Z3265,Z781⟩,⟨Z1041,(R Z2082 u102 102),Z3515,Z1041⟩,⟨(R Z1333 u58 58),Z2459,(R (R (R Z5252 u42 42) u50 50) u114 114),(R Z1333 u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16275 ok16275)
