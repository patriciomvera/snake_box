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
private def s18829 : Store4 := (node (node (node (node (node (lf 1155209) (lf 35737416622121) (lf 7852466261) (lf 69826975227999)) (node (lf 88520417992841) (lf 1515577) (lf 136904298930377) (lf 3408153)) (node (lf 33537051025421) (lf 68723839311901) (lf 1908935) (lf 3506553)) (node (lf 8265006124671624773776) (lf 141300197728433) (lf 2007157) (lf 8265006124671624773776))) (node (node (lf 581647) (lf 106114751783085) (lf 6376071255) (lf 70926889590897)) (node (lf 10537345173) (lf 66524279119897) (lf 69825498701911) (lf 3359023)) (node (lf 105014166282383) (lf 35738356244535) (lf 62129453998121) (lf 1179664)) (node (lf 29689901285415) (lf 14430052551) (lf 66528440148023) (lf 29689901285415))) (node (node (lf 10268844169) (lf 132504104607913) (lf 14430036119) (lf 141304358969537)) (node (lf 5838921751) (lf 106115288703129) (lf 1144037465621446814) (lf 3408201)) (node (lf 53330676293663) (lf 106115691405471) (lf 16913400045) (lf 1490998)) (node (lf 8560081976655523119240) (lf 8560262142083443753096) (lf 113643749955258445950943288) (lf 8560081976655523119240))) (node (node (lf 3154255887) (lf 9002857884217955877012) (lf 66526963769417) (lf 3416479)) (node (lf 101715631349911) (lf 105015911276715) (lf 9445746397716005126304) (lf 3539297)) (node (lf 106113677910169) (lf 140200551768223) (lf 17114718383) (lf 106113677910169)) (node (lf 8707709976289488437388) (lf 61578087563280) (lf 17047707834) (lf 8707709976289488437388)))) (node (node (node (lf 1220749) (lf 62126769446959) (lf 6241820693) (lf 9408965512754617893054)) (node (lf 6493974569610265067656) (lf 66524279136309) (lf 1810525) (lf 3522841)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 2023591) (lf 3383707)) (node (lf 3020234789) (lf 9445602264933595545776) (lf 8121131093) (lf 3020234789))) (node (node (lf 9666409167489918418952) (lf 97318524493969) (lf 6376054855) (lf 70926889394241)) (node (lf 117110136316053) (lf 66524279021593) (lf 69275675779158) (lf 3391797)) (node (lf 8191210140627843104910) (lf 35738356211743) (lf 16175145129) (lf 1277980)) (node (lf 100067236446375) (lf 1646665) (lf 17114800375) (lf 100067236446375))) (node (node (lf 13490135177) (lf 8855301943827497320592) (lf 53332287348809) (lf 141304224751857)) (node (lf 118209782210711) (lf 136901614280857) (lf 106389051217826615441096736) (lf 3391829)) (node (lf 35736342732817) (lf 140200686117047) (lf 69826572574767) (lf 136352327729216)) (node (lf 1400875) (lf 1712271) (lf 113643749955257345633878072) (lf 1400875))) (node (node (lf 11745239183) (lf 93696104730989123407855654) (lf 123709622509769) (lf 3547567)) (node (lf 7969822190145161576596) (lf 9224227824150620029098) (lf 958569) (lf 3375473)) (node (lf 123708011454623) (lf 96716463925156082222497824) (lf 111225898279995991999184944) (lf 123708011454623)) (node (lf 91277957943849737030778894) (lf 14027399313) (lf 139105067245789) (lf 91277957943849737030778894)))) (node (node (node (lf 1613989) (lf 62125695672361) (lf 102762974726248130400518164) (lf 70927023841377)) (node (lf 7674638256168252850312) (lf 31339772715033) (lf 52782799945756) (lf 3490079)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 8121098345) (lf 98967589650476)) (node (lf 12148088997) (lf 9445602263833815416992) (lf 136905641074869) (lf 12148088997))) (node (node (lf 4899086345) (lf 132503030849681) (lf 7986667543) (lf 70926084087873)) (node (lf 1237015) (lf 136901614297269) (lf 140202833862871) (lf 3506487)) (node (lf 18144022470673) (lf 69823350956063) (lf 136905372803273) (lf 1409068)) (node (lf 89464347790445215167578120) (lf 99135754527523827993837576) (lf 136905775308983) (lf 89464347790445215167578120))) (node (node (lf 24740957921293) (lf 102816619602099) (lf 48934106505241) (lf 141304224686273)) (node (lf 117659959279767) (lf 136901614182553) (lf 106390194929469984315408416) (lf 3473751)) (node (lf 53328528744465) (lf 105015911309471) (lf 1974511) (lf 1835104)) (node (lf 11678351531) (lf 1826959) (lf 9445854497302812360888) (lf 11678351531))) (node (node (lf 82208726765350394861289480) (lf 105015777091751) (lf 119311441666201) (lf 3490055)) (node (lf 1269787) (lf 1548349) (lf 892997) (lf 3482023)) (node (lf 106113677893777) (lf 96718788228421268019740704) (lf 111225898279994892218925104) (lf 106113677893777)) (node (lf 8781442908838841073806) (lf 132506252353737) (lf 139104664527069) (lf 8781442908838841073806)))) (node (node (node (lf 319497) (lf 62126769446953) (lf 16443482325) (lf 70927023808577)) (node (lf 46731190542357) (lf 35737953542169) (lf 139103322218653) (lf 3424553)) (node (lf 86441664369572614550765582) (lf 139100905971885) (lf 8121032745) (lf 100067638165556)) (node (lf 30239724216359) (lf 14228717765) (lf 138554908508340) (lf 30239724216359))) (node (node (lf 22541666230281) (lf 106114751766673) (lf 14564384919) (lf 141304359002337)) (node (lf 5838675991) (lf 101717107875993) (lf 140202833862815) (lf 3506497)) (node (lf 35736342749209) (lf 69823216672799) (lf 1941613) (lf 131953073193006)) (node (lf 101716705222821) (lf 7969930299079227113608) (lf 16577650871) (lf 101716705222821))) (node (node (lf 95118293082253) (lf 1482805) (lf 53332287332377) (lf 141303956119745)) (node (lf 84628054252200188107210772) (lf 9150418326558640242840) (lf 141302345375905) (lf 3440993)) (node (lf 88521357631633) (lf 140200551866527) (lf 16175194287) (lf 2080894)) (node (lf 33538393350181) (lf 62128917192777) (lf 9445854496202495295672) (lf 33538393350181))) (node (node (lf 82209907429036952849072136) (lf 9076653869361651925142) (lf 123709622493337) (lf 3457297)) (node (lf 10604478619) (lf 35738221977629) (lf 565285) (lf 3408249)) (node (lf 123705863905425) (lf 141300197744817) (lf 8892402629997261095088) (lf 123705863905425)) (node (lf 26941189365801) (lf 1761493) (lf 9445872513900345000124) (lf 26941189365801))))) (node (node (node (node (lf 1220745) (lf 26941189333009) (lf 5973385237) (lf 69826438225983)) (node (lf 97316511015049) (lf 35737953558581) (lf 136904298930329) (lf 3424537)) (node (lf 51129237069837) (lf 33538661785629) (lf 1908903) (lf 3539321)) (node (lf 8265006124671490523280) (lf 106115288670369) (lf 8389599349) (lf 8265006124671490523280))) (node (node (lf 319511) (lf 97318524526737) (lf 5973401671) (lf 70926889590849)) (node (lf 117108525703317) (lf 35737953443865) (lf 53332690001951) (lf 3440943)) (node (lf 105014032031887) (lf 35738356244511) (lf 66527500509225) (lf 131951059927056)) (node (lf 11745435815) (lf 1646791) (lf 69826975031351) (lf 11745435815))) (node (node (lf 11342585993) (lf 132503030800529) (lf 16577650839) (lf 141304358904033)) (node (lf 100615985504407) (lf 136902151184565) (lf 1843297) (lf 3424585)) (node (lf 18143888220177) (lf 140200686117051) (lf 16108069036) (lf 136351656640566)) (node (lf 8560118005452542083208) (lf 1712327) (lf 113643749955258445950812216) (lf 8560118005452542083208))) (node (node (lf 25840603766799) (lf 9002857885867424645268) (lf 53332287234073) (lf 3449251)) (node (lf 119309428072601) (lf 138001260109995) (lf 9445746397715736690848) (lf 3391845)) (node (lf 123705863954585) (lf 7084410014100092207262) (lf 1974385) (lf 123705863954585)) (node (lf 91276186993368266130636814) (lf 61579094269968) (lf 2072701) (lf 91276186993368266130636814)))) (node (node (node (lf 1351821) (lf 62125695688721) (lf 7852433477) (lf 2105473)) (node (lf 7674566190327676371080) (lf 35737953558569) (lf 68725987057749) (lf 3359007)) (node (lf 8117414157133615939732) (lf 106115557138605) (lf 1630375) (lf 105563585773596)) (node (lf 3557105701) (lf 9445602264933595545760) (lf 8121131061) (lf 3557105701))) (node (node (lf 1122313) (lf 132503030849705) (lf 7986733143) (lf 70926621089889)) (node (lf 12147990677) (lf 106115288719541) (lf 69275675779102) (lf 3359031)) (node (lf 8191210140627843072142) (lf 69823350956087) (lf 16712016073) (lf 1294366)) (node (lf 1384489) (lf 99135754527527676485877828) (lf 140204444672215) (lf 1384489))) (node (node (lf 13490266249) (lf 1466419) (lf 66526963769431) (lf 141304224751841)) (node (lf 100066162573463) (lf 106115288604825) (lf 106390194929471084095537184) (lf 3473749)) (node (lf 53328528777233) (lf 106115691307167) (lf 8456634479) (lf 1638472)) (node (lf 32438747504683) (lf 1827015) (lf 141303956185273) (lf 32438747504683))) (node (node (lf 11745353871) (lf 93696104730989123407757334) (lf 136904298930391) (lf 3358983)) (node (lf 7969822186296669536392) (lf 9224227824150620029082) (lf 860229) (lf 3408241)) (node (lf 88521223381137) (lf 96718788228421268288241712) (lf 111225344864161882050265136) (lf 88521223381137)) (node (lf 105015240155279) (lf 16175079633) (lf 139105067180253) (lf 105015240155279)))) (node (node (node (lf 882795696851353736) (lf 62126769446957) (lf 14832836821) (lf 70927023841345)) (node (lf 7674638256168252833928) (lf 66524279136297) (lf 68175962734620) (lf 3522847)) (node (lf 1302559) (lf 139101174472877) (lf 7584161865) (lf 100067101294636)) (node (lf 12148121765) (lf 1613893) (lf 139104664330421) (lf 12148121765))) (node (node (lf 2751668233) (lf 106114751766697) (lf 103367511432038939215052822) (lf 4759827492747887771712)) (node (lf 2080579607) (lf 106115288719529) (lf 123710025162911) (lf 3375425)) (node (lf 35736342749213) (lf 69823216705567) (lf 136905372803241) (lf 131952938975276)) (node (lf 89464347826474012186542088) (lf 99135754527527676485877768) (lf 17114783959) (lf 89464347826474012186542088))) (node (node (lf 2953019405) (lf 12215287987) (lf 66526426882073) (lf 141304224555201)) (node (lf 1253401) (lf 7084382990303170461848) (lf 123709890961569) (lf 3490135)) (node (lf 53330676293657) (lf 140200551866551) (lf 16175194287) (lf 1966192)) (node (lf 12483657899) (lf 1958031) (lf 9445854497302812229816) (lf 12483657899))) (node (node (lf 82209907356971112272592904) (lf 105015777091735) (lf 136903762043033) (lf 3522823)) (node (lf 32437673631771) (lf 35738222026805) (lf 892965) (lf 3506545)) (node (lf 123705863938193) (lf 96718788228420168508112928) (lf 132507057856689) (lf 123705863938193)) (node (lf 8781505959783715618958) (lf 132506252353681) (lf 139104664527037) (lf 8781505959783715618958)))) (node (node (node (lf 581641) (lf 62125695639569) (lf 16443416773) (lf 70927023743073)) (node (lf 46732801155093) (lf 66524816023605) (lf 138553499295956) (lf 3457321)) (node (lf 105014166282395) (lf 139100905971869) (lf 7047028777) (lf 131953475846196)) (node (lf 3154452519) (lf 1630279) (lf 2023543) (lf 3154452519))) (node (node (lf 40133852274697) (lf 132504104607917) (lf 16577716439) (lf 141304359002305)) (node (lf 47832447000599) (lf 136901614297257) (lf 17114587351) (lf 3522881)) (node (lf 53328528793625) (lf 69823216607263) (lf 8389533805) (lf 139649654702126)) (node (lf 128104984289445) (lf 8560226109437932765320) (lf 2039929) (lf 128104984289445))) (node (node (lf 11611119757) (lf 93091568025198314593222676) (lf 66526426865737) (lf 141303419248833)) (node (lf 84628054252196339615170568) (lf 1531963) (lf 9445746397716005191888) (lf 3473761)) (node (lf 106113677910173) (lf 105015642808479) (lf 2089199) (lf 136355548954736)) (node (lf 103915728511141) (lf 53331750363153) (lf 140204713140411) (lf 103915728511141))) (node (node (lf 82209907429036952849055752) (lf 9076626847213796245654) (lf 136903762026697) (lf 3490065)) (node (lf 12483526811) (lf 68723839311925) (lf 13134604257418583506980) (lf 3424633)) (node (lf 123708011454617) (lf 106115557171377) (lf 9445818464107209818288) (lf 123708011454617)) (node (lf 35737416622125) (lf 1753300) (lf 9445872510601273245884) (lf 35737416622125))))) (node (node (node (node (lf 1351817) (lf 62125695688745) (lf 6241820741) (lf 9445881521099734106334)) (node (lf 97317584773263) (lf 31339772813353) (lf 9150593986187843141784) (lf 3473689)) (node (lf 121508719730843) (lf 106115557187765) (lf 1958055) (lf 3391869)) (node (lf 1351717) (lf 141300197695665) (lf 68727597867093) (lf 1351717))) (node (node (lf 581655) (lf 132503030849709) (lf 7986683991) (lf 70926889525345)) (node (lf 12147957909) (lf 66524816023593) (lf 69825498701855) (lf 3457327)) (node (lf 8191075032088930599054) (lf 69823350956091) (lf 16712081641) (lf 92369177608216)) (node (lf 12282306727) (lf 14430052551) (lf 69277286588502) (lf 12282306727))) (node (node (lf 13490069641) (lf 132504104607889) (lf 9076798002144061472918) (lf 141304358904001)) (node (lf 118208171548823) (lf 101716973658265) (lf 70925010329681) (lf 3457353)) (node (lf 35736342732825) (lf 106115691372719) (lf 16913375404) (lf 1523770)) (node (lf 8560118009301034123400) (lf 1827025) (lf 113643491687329514818043960) (lf 8560118009301034123400))) (node (node (lf 3154370575) (lf 1499191) (lf 66526963769369) (lf 3482023)) (node (lf 6789122479188201341064) (lf 138001260109979) (lf 9445746396616225063072) (lf 3457381)) (node (lf 106113677910161) (lf 9371806279240076607646) (lf 70926084202577) (lf 106113677910161)) (node (lf 91277957943850287122169870) (lf 15101206729) (lf 114852675792886373586534460) (lf 91277957943850287122169870)))) (node (node (node (lf 1613965) (lf 35737416605737) (lf 5704818709) (lf 70927023841401)) (node (lf 7674638247921714299016) (lf 35737953558553) (lf 53332555767837) (lf 3440927)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 1108016365787725990) (lf 94568603549726)) (node (lf 99517413531813) (lf 9445602264933595480224) (lf 139104933028053) (lf 99517413531813))) (node (node (lf 1677860873) (lf 106114751783057) (lf 6376054807) (lf 70926621089857)) (node (lf 14295670933) (lf 101717107974313) (lf 69275608596510) (lf 3424567)) (node (lf 1318945) (lf 35738356146207) (lf 16712016041) (lf 1376296)) (node (lf 89462576903014139050622984) (lf 99135164195684672269221896) (lf 16712130775) (lf 89462576903014139050622984))) (node (node (lf 92919001391241) (lf 32439284441139) (lf 53332287348761) (lf 141304224751809)) (node (lf 117658348617879) (lf 136902151184553) (lf 106390194929471084095471648) (lf 3359063)) (node (lf 53330676293661) (lf 140200686117039) (lf 8456626222) (lf 136352864600136)) (node (lf 3892674603) (lf 1630351) (lf 141303956054201) (lf 3892674603))) (node (node (lf 95668115996815) (lf 101717107957927) (lf 123709622509721) (lf 3383707)) (node (lf 7969822190145161576584) (lf 9224227824150619963546) (lf 860197) (lf 3441009)) (node (lf 106113677893785) (lf 96718788228421268288241696) (lf 111225898279995991998988336) (lf 106113677893785)) (node (lf 105015105872015) (lf 15101206673) (lf 141304224719085) (lf 105015105872015)))) (node (node (node (lf 122889) (lf 62125695672337) (lf 16443449557) (lf 70927023808625)) (node (lf 1220629) (lf 66524279136281) (lf 139103322218709) (lf 3375401)) (node (lf 86440483642843358226989070) (lf 139101174472861) (lf 7584161833) (lf 138550143057966)) (node (lf 98967590600869) (lf 5704851525) (lf 138555110105300) (lf 98967590600869))) (node (node (lf 4899151881) (lf 97318390276241) (lf 14967054551) (lf 141304359002361)) (node (lf 30238650343447) (lf 106115288719513) (lf 17114603743) (lf 3440961)) (node (lf 53328528793629) (lf 34638307647519) (lf 136904835670185) (lf 109962840309806)) (node (lf 89464347826477860678582280) (lf 99135754527527676485861384) (lf 17114783927) (lf 89464347826477860678582280))) (node (node (lf 10537279629) (lf 12483723443) (lf 53332287332425) (lf 141303956250849)) (node (lf 84626873552489231146975240) (lf 9150449853405433594024) (lf 123709622460577) (lf 3539287)) (node (lf 53330676293649) (lf 105015911243935) (lf 17114734831) (lf 2031736)) (node (lf 12483674283) (lf 1071978771065127054) (lf 9187586568371679461560) (lf 12483674283))) (node (node (lf 82209907429028706310520840) (lf 101717107859607) (lf 123709622493385) (lf 3375377)) (node (lf 3892543515) (lf 68723839311931) (lf 958533) (lf 3539313)) (node (lf 123708011454621) (lf 106115691389105) (lf 9445818464107210014928) (lf 123708011454621)) (node (lf 8781505959233624260750) (lf 1080987069898621072) (lf 139104127525053) (lf 8781505959233624260750)))) (node (node (node (lf 188431) (lf 62126769446929) (lf 9003002018649834291348) (lf 70927023743041)) (node (lf 46732801187861) (lf 31339638497305) (lf 138553297895580) (lf 3506473)) (node (lf 88521357582479) (lf 139100905906333) (lf 66528037642313) (lf 138550545711156)) (node (lf 3691323431) (lf 5839069255) (lf 69827109511255) (lf 3691323431))) (node (node (lf 40134926016521) (lf 132503030833297) (lf 14967038103) (lf 141304358969585)) (node (lf 3691241495) (lf 136901614297241) (lf 14967038111) (lf 3547567)) (node (lf 35736342749201) (lf 106115691405495) (lf 7584194605) (lf 1474612)) (node (lf 6789194545579406164104) (lf 8560262138234951729288) (lf 66528440393785) (lf 6789194545579406164104))) (node (node (lf 1171471) (lf 6936804533563976614036) (lf 48933972287513) (lf 9482770506747171569856)) (node (lf 84628054252200188107210760) (lf 103916399648939) (lf 8302034753247350751392) (lf 3490145)) (node (lf 123705863954589) (lf 140200551833775) (lf 17114718383) (lf 123705863954589)) (node (lf 6936768500368374268044) (lf 62127843385361) (lf 17047716091) (lf 6936768500368374268044))) (node (node (lf 88520417992845) (lf 9076653869361651826838) (lf 119311307448473) (lf 3522833)) (node (lf 12483543195) (lf 35738221912093) (lf 1958121) (lf 3449251)) (node (lf 123708011454609) (lf 106115557171361) (lf 9445818464106941382832) (lf 123708011454609)) (node (lf 26941189365777) (lf 1744981) (lf 2089087) (lf 26941189365777))))) (node (node (node (node (lf 1613961) (lf 35737416622097) (lf 7852499029) (lf 9445881518900173848766)) (node (lf 97317584773261) (lf 31339772813337) (lf 9150593986187708924056) (lf 3490073)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 2023623) (lf 3416479)) (node (lf 29140078370853) (lf 141300197695649) (lf 68727597867061) (lf 29140078370853))) (node (node (lf 581671) (lf 106114751783081) (lf 5973401623) (lf 70926889525313)) (node (lf 14295441557) (lf 66524816023577) (lf 69825364418591) (lf 3506479)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 16175145161) (lf 1245208)) (node (lf 12282355879) (lf 1761479) (lf 69277286588470) (lf 12282355879))) (node (node (lf 11342651529) (lf 8855301943827497320616) (lf 1777753) (lf 141304358772929)) (node (lf 118209782161559) (lf 136901614280873) (lf 106390194929471084095537232) (lf 3490121)) (node (lf 53328528777241) (lf 106115691372703) (lf 1957999) (lf 1572928)) (node (lf 8560118009301034107016) (lf 1958097) (lf 113643749955258445145505848) (lf 8560118009301034107016))) (node (node (lf 10671497359) (lf 93694038668630720082395158) (lf 66526426767385) (lf 3514795)) (node (lf 7969714099905612644488) (lf 138001260044443) (lf 893033) (lf 3506533)) (node (lf 123705863954577) (lf 1581121) (lf 111225898279995991999184976) (lf 123705863954577)) (node (lf 91277957943850287122137102) (lf 16174948553) (lf 139105067245805) (lf 91277957943850287122137102)))) (node (node (node (lf 1613973) (lf 26941055115281) (lf 7852433429) (lf 70927023841393)) (node (lf 7674638256168252850316) (lf 66524816023607) (lf 68725987057693) (lf 3473695)) (node (lf 8117414155484147122316) (lf 139101174472885) (lf 1908841) (lf 95669054717996)) (node (lf 11611218085) (lf 9445602264933327044768) (lf 139104933028021) (lf 11611218085))) (node (node (lf 2751602697) (lf 132504104607919) (lf 5839052823) (lf 70926620958785)) (node (lf 954862087519273109) (lf 101717107974297) (lf 15101321431) (lf 3473719)) (node (lf 18144022470681) (lf 69823350956079) (lf 15638012073) (lf 95669054717996)) (node (lf 89464347826477860678582308) (lf 99135754491495030974873608) (lf 16712130743) (lf 89464347826477860678582308))) (node (node (lf 1155085) (lf 3892740147) (lf 66526426882121) (lf 141304224686305)) (node (lf 117659959230615) (lf 136902151184537) (lf 106390194929471083827036192) (lf 3424599)) (node (lf 35736342700049) (lf 140200686117023) (lf 17114734831) (lf 139651399532616)) (node (lf 102816082665643) (lf 1958111) (lf 9445854497302812360920) (lf 102816082665643))) (node (node (lf 1187857) (lf 101717107957911) (lf 136903762043081) (lf 3457287)) (node (lf 7969822190145161560200) (lf 9224218816401005428890) (lf 958573) (lf 3457393)) (node (lf 123705863938201) (lf 96718788228421268288176160) (lf 111225898279995991730552880) (lf 123705863938201)) (node (lf 8781505959783715651750) (lf 16174948497) (lf 141304224719069) (lf 8781505959783715651750)))) (node (node (node (lf 188425) (lf 35737416572945) (lf 14564368533) (lf 70927023808609)) (node (lf 29139004497941) (lf 35737953542185) (lf 123709890928797) (lf 3408169)) (node (lf 86441664234464075638292494) (lf 103915996946589) (lf 8121032777) (lf 139649654702126)) (node (lf 1368103) (lf 14295834821) (lf 136355885252788) (lf 1368103))) (node (node (lf 4899282953) (lf 132503030833321) (lf 16577667287) (lf 141304359002353)) (node (lf 3691192343) (lf 136902151184567) (lf 15101321375) (lf 3473729)) (node (lf 18144022437905) (lf 69823216672815) (lf 1117024664621220008) (lf 1425454)) (node (lf 89464347826477860678565896) (lf 8560262142083443769540) (lf 140204310192311) (lf 89464347826477860678565896))) (node (node (lf 11611021453) (lf 12483739827) (lf 66526963769429) (lf 141303956250817)) (node (lf 84628054144109948558278664) (lf 9150449853405433594008) (lf 141302345441441) (lf 3375457)) (node (lf 88521357631641) (lf 140200551866543) (lf 140203907735727) (lf 2064508)) (node (lf 1417261) (lf 1712209) (lf 9445854497302006923448) (lf 1417261))) (node (node (lf 82209907429036952849072140) (lf 9076653869361651925158) (lf 136904298930389) (lf 3440913)) (node (lf 102815008792731) (lf 35738221977645) (lf 958501) (lf 3375481)) (node (lf 106113677861009) (lf 106115691389089) (lf 9445818464107210014896) (lf 106113677861009)) (node (lf 1450033) (lf 704596) (lf 9445872513900345131196) (lf 1450033)))) (node (node (node (lf 319503) (lf 97318524526761) (lf 1761367) (lf 70927023611969)) (node (lf 46182978256917) (lf 66524279119913) (lf 1826911) (lf 3522857)) (node (lf 105014166282391) (lf 1564735) (lf 66528037642281) (lf 139650057355316)) (node (lf 3691372583) (lf 5771952199) (lf 69827109511223) (lf 3691372583))) (node (node (lf 40134926082057) (lf 106114751733905) (lf 16577650887) (lf 141304358969569)) (node (lf 5838725143) (lf 106115288703145) (lf 17114587295) (lf 3375433)) (node (lf 53328528793617) (lf 106115691405487) (lf 139104396091565) (lf 109963377180726)) (node (lf 8560118009301034123428) (lf 8560262142083443769480) (lf 113643749955258445950943320) (lf 8560118009301034123428))) (node (node (lf 2080514063) (lf 9002839869819446395028) (lf 66526426865689) (lf 9482761497348356702400)) (node (lf 84628054252200188107194376) (lf 103916399648923) (lf 9445746397716005191840) (lf 3514795)) (node (lf 88521357598865) (lf 140200551833759) (lf 1958063) (lf 88521357598865)) (node (lf 8707709974640019669132) (lf 62128917192721) (lf 16913490106) (lf 8707709974640019669132))) (node (node (lf 97316511015053) (lf 9076653868811560468630) (lf 136903762026649) (lf 3375385)) (node (lf 1286173) (lf 68723839311917) (lf 2023657) (lf 3473785)) (node (lf 8265006124671624773784) (lf 141300197728441) (lf 9445818463007429755056) (lf 8265006124671624773784)) (node (lf 62125695688749) (lf 6241853525) (lf 70927023792239) (lf 62125695688749))))))
set_option maxRecDepth 524288 in
private def p18829 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c447cc59b088923de19887aa91bf16dc46f48f5859e195c29285d691e70d3c09548f18f6612cc22248ef8a5209040df48ed868e04aa475c65b09c123a61a281f291cf1ecc2eb48e58a4a238e23785d691bf11b446f410b861a042a470c3db0991237e258844491bb19442a248db8906137a183c26b060e0daa46cc20b0a9215ba19ec345067a075246bc2cf1171231615e88c48d9b1c2436648d589421dda469c0410142039a468c529046e071a467c62d10bd233631f860691970ed400d83aa90b321641d948c9838a231e00281be918b16bc2eb48bb848615f237ec8bb0df9230e2d781a504f522ee3a385511175230611e8544917f11c402480ea8ef3081c030815500621de23dec1930f7922ee1d3828111761d542d688b90a1a1c9c151828d0e5a22f60d2874091770e9c14782a50e821cb42dc81a50a1922e62d688b2916f16c42eb48b58b6222ce23985d68dfb0ff41fd46d38da610ca356c06701211a8e35686fd0d4522c62ac88808dbb10ac36f86dd099d1a2e0a0868b099d1b3e21986cf023122be1048370915b04e41b848ab80d20242454c75f01b920b6135882d0b8d229e37e86d909a11e1e0da87870765229631785c690db21b41d948a381860392359c20d05fe0dca355c235109919b634881188adb015c04642f389ce15b2126c2f3049a0dac359866d0d56099c218826883cb1dec06e41cb83960792450c5a109d3171c27485c2913b146444e489f89de16fa44ec58b053e172244dc06100f1226600a801f03651dbe0bb87d88dcb1bc437246838ede1a0a345c68b0231225e0c881c6912b005408c489380220eea362c06b02551996332869b0d8a06cc27c8891873a0ec2447c311072122363ce83b291171bc436248878a32221a36ac86f01bd19a621986690da920d641a85709113017c03948878b16171243ac87501b922160a780dc91070d2c440c06b03e521fe36f868690fb167443dc5830b7d13ae27283c509bd0eb61d984eb07590246047800101211e763ce86c490f31e1c0db48778cca1a1406e46718122024c1e6867090eb1d740db487389ee1dd2438c055011521be1b8877b8ef61a0a354c3d10115097e164825e84b71aa412d47c182f61f02375c2b901a11b8e2b884fb0dc61baa12fc0a504bd21b63e3856e8d531aa4383869690d71e7c0da48698de21a6a433c647096a138a432c05f0231218e19487d690c306dc27d86970dc71c1c371485f86520a3c1b8485d8cb20b3c2e947058e0e1c12335c66b00511eae02f81190f5601e23ebc7d704d519c600683b88ccf06d434e80290cce19c242dc00b011921663b8807a90af1a640db4855897e0f52429c5c710a310ac267484f897e15841ea484d858e06340e3484b867a0952424c7030b91211e2d58444908b16cc28646638cc61a0a421c3e9077d1f4641487d090830c7c0f9483f85c2095a3bbc777099d1e4e3c985c8907b140c0de483b868a09f241cc6e309f520de2ac857c906b13bc2e448338c9e1512345c68b0e121b5a418c0c7088920be03481f2905b1bdc364c7090d55094619e825104ed1a4633386908cc3198436484108e0719a438147bf88da1efa415c45b0b9120a6239882788fe0fea3d7c7af06d920962e487f909a1208e2e388218d0e1b7c380481f82fa08fc049481d888e111233dc6670cf5206e131825f060a095a40cc60b06e1205e02a87d8902b1ed433f43c1877a0f0c1e046fb8cee19e433186650df61b6c40448138c5e1722408c06901191bbe37886ee901f0aec0d2852d0385203611f82b30379202e034855f07a9202622b862b09a2101c2e446a58cca1a92350c7090d41201e317832d06e1201631085850b91200e187863b071120061a486068fff12343fec5c908221be438386c88ff7129426747f98fb61b623fbc46908ea0fea3f2c7e50d151fd62c782628fe718ac2b847f188e211f41fd47ef858203ba3f6c44b0c561e3a3f5c1a90a191fa61e884448fcf15c437ac6690de91f9638486f68fc70ca431883708fc311b423c83fa8fbf103c2e447dd8dbe1b723edc6fd0df51f6604483c901251f5e1b88307860e1aaa3eac0ef08720392367c68d0dfa1b3a3dcc1790f711f4605487d08fa71a8438486e88fa30b2407747cf833a02dc0d980db0ebb1d7434d47cd876e001e00383be8f970ed43e4c5710f8f1b0c37e86ec8f8b09040e247c3868e09f23e0c2cb01d91efe32384b109bd1ef602d831703b91eee23982cf01d91ee623c80e68f6f19e437886b68f6b1c2434547b388ee11ac1fd447b88de11ec1fd47b1874211bc1db47af8d160c1e38486b282130424088830701f91eb62d4852b0bad1eae34587090ce91ea63b880728f4f01cc3b883b28f4b1ddc03c47a388fa01241e047a18322010c009479f8d361e7637886fe8d9b1b34219479b8b3a171a3ccc1a503891e5e14787958b42171a3c9c77b0df51e4614785a101821e3e2e3878d88661bdc38486cc8f1706940e14789834607023c3c69d0d8f1b7c36347858cd21b823c1c54f0c6e15d23c0c6f10cf11dfe2948553045615e23bec1b706e21a6634c877b8dfa1ad23bcc07909a21dde33c86f10db51dd60d78019036d1dce03c83af0ee31b0c3b7c6fd0ced1db629383b68ed719dc3b4c6fd0d311d9e1da87658db21d8e37e86c28ec315fc27e857a8ebf1b143aec6f10d09) (ReplayFast.packedGroup 6 0x6ca508c19b040a06d21a1c5ab13fa18142e983430bd2177a507c65b07d6138a480c5250b5a14322bfc4bd02c215fa2b6c2350ad91ec643f867b1201001e1f383a108f6001c3d84a0d86be27222d8c46b0b610bce179856e941714442ce878e94130f7401883b2940f18b414785c68dab1864153832f0da9266e02283e908de266a421c04510851a2e30f83310d152816257846d09c50ef63f880490779280e27f857c940312bc3d9817307da138a4ffc2a71209270627189c109b527f62d5860693f7003c00183b88ff318ac20784090b921fe44be49f98a6618f42d588b385a222ca201c0dd0806035244ac017112927de0a780d5080622123d8c5310f6123c62d688f093eb0d3430349f383621a641b749c7861a271a4f8c7f70f99273e0aa89ce93df0c2c0c9826293db153c4ee49eb8b52173a4f4c4250b81247648e85d493cf0e5c1de49e5814a1f524f1c1910f15278632b89da93bf0b2c0bd899693bb181430383430bbd276e166895e92ff063c11982cb008e20f2463c2b3118e1e62113c22712fd23be119818f037d1f163e2800511dd21161d3884493b314b42d6893091e705a425c88f293af014403b49b982b626e24dac15b136927560b1899693a7164c13149d18a7e08dc0f049af818e26ba4e7c62f06e1273623084ce93970e9c2dc850c9393190c30343cf83461432076c047079d03a607480ec8f771eec074c00301d1271e0ad8110938b016c0f049c388be00ec28e8824815311f405449bf82a226fa4e0c175093926fe01c8078937b125c25b84dc93770c6c13149b981ee049a4dbc30d04a926d607b8128883b125420e457f818a26022bbc57f078e15da4d9c48d029625f24d8c345055626be2dc827c91d3069c47449ad834e0d6c0f9495392a604aa02cc23900b21f623f9c51d0fe526ae23680e69227091448949a989760f524d3c34f0c0d216e23684448a17142c1e6885a934b059435649a3896a13820efc10703be03dc0ea49a182a613424cfc177133b010404948a38572228a3d1c7a308fa0e5c28083b89077069c41d47fb8c361fea4cdc52b077d2666329849909c1265e23c80a701dd265631682a706e1264e18083728f1308a43c449918f66192c272498f8c6e15f24c6c39707460eea404c69d0d3e1f743818808879f063c02d801287970f2c1e7850c931707cc0fa822103a5262624a87b309b5261e11f81911079261605287a08ce30fa4338479985661e62285c50b0a020702134c32b0b3e09a24c1c45902a203624c0c06b069604aa4bfc9110346231a4bec4570c5613424bdc8690dde24e24bcc5d909fe174a4bbc659059e0e424bac515042225ce0c4877492e314b42d485d6815302a4075496f8a360ed2276c1b509da06b24b6c34d03e525ae27a85c490a32144274496981720372429c76311161b6437f885292cf18ac267496584c60984155825692b714944ad42df85be03ea4b1c5af0ba9258616e83888ecf1d9c264495f8bae257620a85d092b719542ec49598b6e0d74303410d893204324abc3b50f3a17222d8c5b10889255634c836a881b10341d84953868203ea453c8a7036d254637682050add229e3f3869e8f8f1234453456b876a1f1c2b5494f8eba06d24a6c063040601e2437c86f01b9252e00b80d892930b442ea494786160772412c7df01bd102e22b8405081620923b5c76b036925162e884370bb1023e1228171011d1b9e29586e6928705f432c84e49283172449fc79f036d24f633086809277117c49a44fb8cf613ea498c7b31261217623685ad10b924e60db84f30ae124de18a830d0b3124d604c80de92670aac2cb4931859a19642eb492f876a1e74409492d854a204a162c2c50fa924ae31185c88e0f14b438349298166035a493c3170a82077a3b6c13700f10fc61f8876c920b18b42e44839920a1392384c22b0aa6068c0f8470785a222e2373c47b076d1b7e23d8535077910fe21b843f07791b4e1a484b10da316dc30346cb90fe1b1c06d840d07691a6e36f86d28ce71c1c41c466b8e1219aa27dc6e709f510ce368843288231b2c20840298ce600a2190c0330d350936190824c8ef30f6c3bc47cf80661f3a338c0450ce1201e0a088068fc705043f1418d84660632469c16b11a5237e06388de91870aec4614251855609423d1c3970f4524961a281ee88831f542388925001e11041dc492588e203b2341c68300f1248e2a2857883fb07f403c46c38d860ed2490c9210acd0b7616e825492431bcc36383b4831b063418581e0923f1904302484b84fa212c13d48a78fba1342372c6e509f51b0e45386c2907b20f40e3491d8c9a166246ec57911ba15f248dc027036924660ce829303691e561498794922f0e141ba8606922b0c3405581109227195c2be4897857e225a085c0ab0215244611381a303891f4e29d8570811308d402b80888de31f4c0f3466f8de219bc01447af8f5e0462487c1a70a1910c606e84310b8d243625084ce90ef19242cc478b855a1e2a33cc8770cf1242e3db837292130abc05280ea916f0aec45b46878d6e1ae437886df0cf21a1c03c801d110906e60dc8012920f02cc06e4905886a1382481c1b5004e0eca370c05f00f11af61ad827c8d371b6c37086f10d7a1a6c34481b500460372480c079003a0372424c8490d1123fe259816909c523f61ed83b291f7)) (q (ReplayFast.packedGroup 6 0x5144a54993828a264a4dfc01f137d1c9601a80370e492b1e4458890958b05e44ce47c1808e1f02497c21b07ba00f403a46c38d86102c4974ac38ef627da41bc22f106d2b061ed8902904b20940da4ab1806606d434e887f156210323cec03102aa18bc1ed840b0d86101c3ce46c388aa102c3614903806e240c33b80790042007c3c34903806e1d8c3b48902957f0fac12181670d592af606484449577192c24e440d88ba21fc363840d01bd2ae604c8052956f02cc09b84028d5f19bc357826a8feb0c6c3fa49bb815626ea495c58512552ad60a289349567051c49a4981897a2602558c02508052abe25787b307da19640be84e2955b0d3c4fe4aab8c8227f254dc033153606d23aec033036a1d7448348f9847e010c3ec476b80660184101876b137d103e22f869d0d3e21fc38180df01ba103c05888f90b892aa603480571531209634e869f10fe1c0c412481184622042529c3390f551b461a486d092ab05ec52942f785ee083414b819b030e0cbc4aa4aa7833608040da4aa5846201a447a4a3f80ae28fa551c63b134d2a8615a80c701d12a7e0208177047e0b2c3ea80090fb129560bb804113cb0b044f246c5814a0b243ea42c5814a0b121adc35b0d891b8609e86e0907f039c004808a860f0674183409b8136295219ec33d107d2a760a684d0920f04ec4834a9b8f621a7254cc04507d202324fac4b507ca1fdc54945618ac227d22c3c5870bc922ae1f688aa90db0f64224886c90b3052c42c4a97896e03424c5c7c914111e1e01b878686970d2c4c54a9588920eaa549c4950c72136a455c17d11552a46507841311d52a3e43384131347191c4d14a8d80d215b2427c06b109d2a2e30d890c91fb0e7447e48ab845a22aa411c82312d12a26033808a85cf0b9c0e9494f929e25a2543c35f0c0d0d8625f856106c2181a518ca3108052a1601a8968950703243e14a738caa29ca540c37114ff1dec2014a658b1a299250fc179143d29f627a842494f7145c409492f880e24ba0b0c161018a0a0a40dc191103528d62d48a3494f305dc02080ee88df11bc29a85d691c714ac47145d18cae14942e849d3815a274a53bc23f008620f23e2c5290f89274e18789d28adf151c2b747bf88da1efc25883428823222c2084a7585261a2a539c5250b5a239a538c59b0d9929be14a88a094db192c4bc49718c7e25c2272c3f309c929ae1a3838a94d318ac22b85c88fff18ac22b87fe94cf1d7420149ff911a1712496c82113fd08d628c892c821f126c087410d82de0432049c23501251e4e44583ac876b144c1da426783320c9c13343738ef603621b5c79306d507960f2837289cb05e43f084e48bb30b242ec4a658c9617624f5c5250b1a27aa50cc45b072a286243cc03f053a0e540c5851b10f200fc4b74829808220a23e9c6250fa520a61678829014e05dc077489f8a2e18ac4b387f30856227a3f7c0a50fdd298e1ca803d12dd295e2c18424949b090c049c043012527260c880128aaf155c4e44a4988920f642674a1f8082265a4c8c4951321282e30a8a0a9273145449c482588be2092497c461125d1a1e016868692f7109c5264957853e287a03dc28f00f522d615e88b48ff3115c3fc43438c820d0a3d8c02d0f61214e28a897a8f77112c42946cb88ba1b2a345c45b12ad14c61f98a488a17129434540078a62001a1e1c3c30a150a0e23987ba849b0a0c12647cf85221f3a506c52714ad2276198889c8edb00b43b64887853e221a25cc4b914191fce1ec87f29363069c4d84987857e261a134c28f04d11106024844093c31ac413547bf82f61efa2dbc0c90b6d12660ba84988adb010c2b649b5868226d2422c55b108901660b8805893bf011c4ef45338a6627824ccc17513311e8e02487a292ef05ec4bb408980860222369c6470da5255e28b83950b12255a3cec45b0b921e744654a4d885a10bc52648f587de024220ac5d70ba210542cc482794a2209c47a490f8b5e243a530c2a3040213b206ac2a3028a03524a3c193128d263e2aa898e927b24f406f4a5f8a3216242e248c7834a231a52cc465052a296252ec04705a21f5252dc1a51395296630b859f0b85295e1f3898c85c3077413081d505c20b8c30447b78b92170422388f880f70554103832700f61edc4e74a55853a037a45ac5251169294e2368a1c94a3149432b88d693db19144f649678896259a527c2410af9293626787650759292e1218578890314ac24083b6838f14b416881c69493090c2a88a478caa15f2522c4af0b6127a60bc89aa913b187c0a08370903b162c28c829f13d222720d6c0d501be02c440e418783f2061c0d64a43805a0544226896893730d044dc4a4190a60eca51fc2390fb128f601e81b49477120c2714a39833a0a2c135482d8b4220b251bc88b086528d631e85d694670b9412a478f8b3a18643c74a318cd619fa3b6c05f0ed928be0a884c88b6f16dc1af827c945b18ac2e4478d8f1a21ea515c2a7028a0372514c15f024922be31688ae944f114c4b4491b8036246a34dc4a30d3528962d080c1051e1e342744a23805a2212212c5c1084a1722510c54f0a52143250fc89d031624fa24cc6530932137a50ec4af141d286e337843293af08544eb486b807a25322e3c86b0b8d286628b83b4942f086414587e2942b05e41f68a04908f12ec4234a138316) (ReplayFast.packedGroup 6 0xf5427e82f30e96151c2a7875310161c2c3ac872b0e6e019419d812b03ce07dc104809102fa1d1a095c02700320ec2047c7b70e160e9c00486ef10d2023c25e854f07aa1d4c2a3812b0ea2059c04881f70a2220ac2b486150eb120ae0fb84f30a7a1dd439880890e590bce234884282570e9c25e854f0ea6115c3db83d509fa023c55b870110fe0bcc1ec874b008a210c1dd87f1001a1c9c095808a85e70e9c25e854f0ea614442c4862b0f6e0f542a3808f00121bbc179856703ee13c4048812d02b21fe43ff87288f6f002444583d707da0fa43a884570e961bc628b80a5872a232a004c009011e1bfc1d384bd0a9e1d4c052872708be162455b87ad0ea20fb43858758825705640b2872912961d1a052c3a7001212f42a78753011e1bfc06286f10b1214443db408f850212f4047874702ca1f7c39380c50e0e254a047c4bd05020a9c39380410e0e031451480fb02be031414087d5014a023c1a8812a811f0a3c14d8718801300243ef808f0e551f7e15382a905421d1c39689870e791eb628886150b91023e004845f0dfe1a1405987ad0806241c09c812f0ea21d1c39484af07da01544cc808f0eae1d4c28888048f5b0e9c01a80330e961cb41f4852f0f9a1fdc21a87510a9e2adc3a947a982720cc408c470b874e156c4d445f188be1bfc34287df01b5002637f85f10e4e0e9c3a980410de21c2c25783ed08da05e41ea808b09fa00243e687d505021c7e2c4851110561d2a385c7270be21d4c37886ff0db61624288875114d20a043838729091a1c2c09a872a8e17115c1d3897d09960f5c1ec849f0e960f543f884fd0f991c1e02080a102d61f52378c60b0c5628543a8423994aa08e40ca466d808205ac43845f18db619b41eb8727074e153c24f8435095e10f446985f1025a05dc3a884570e8e1ca4317848d099519b61d383ef0a9e127c21a84af087a1c9c46985f1025a05dc3a883ff0cda18bc385466d88ae2b322f8c041107d17a63d48a188b57062456b457b8c361524179454f8aa20fbc1ea44b18a4a15444894363852214540198a1086a71bc4179427186e207ae2f8860b03d61d4c31687550e5616ac258855b0c0e0c7c1d387b3108e18142fe841f04e2032c1a982730bbe1eb44bc89710b1e17a426d83d707ee1cb4393874b10f21cf2138c0b109861c1c50a80c70e82107c3968721033a00bc276805f095219b434e41eb8be2182c0f587b30962153c29280e1146a27f413889ca83d71d542f8860b0c460e9c1f58ad306ce107c1fb805d0a9e12c42d98607063e18142fe84c3083e1cac3ab85db09521c7c393846d11be136c1b185eb03d615ea38fc0b302321a343318403156600cc39085930e5917c638f85f111721d5238fc7530c3a1d6238dc71f0c3a1c6a2f8c5ad0f6612bc30583f914e614942e78b05056216641f585510aea17c426d4b058c16038653985ad0f660fac1d384e3088a038406548bb87de09142be45938a5222ea20ec593083910c634e869f10fe1c0c21845d98b22149423f85d890af16444b147978dfe1e5a359c20d10ae1aca49fc6230b06146449f842496071644292847f12c52c0619f80fc95ff0a74396495d8b5218f44ae8a3492270fbc4894991847615144c8838314c92bf61f5865b149f14a45274afb8a4e0f9c2be48b98c321d6243bc5ad07f211cc45c88770ba902ee22980bb0b421b32578c58d0c9a2bea56dc493098d2b063b28a48933705d457844e1896a18e4270485995be1d5a241c44910b10c4624183108ed7066c3b54687829e1a1a1dac3950769252e04c894a91fb112447e49578a32255a43cc45d10f10e861d0899a8b0f188c2c34ab78a222b6a230c461158128f601e8a3c93670f7c4d946d181921b42559c02d156d2ab63208aac94df116455942678516099a3b7c45314dd14c629285308787010c1e1404d809a1dba577c47715dd20461f78810858b011c162409380ae024a51ac5251469299623b8a64930f010c4c3493d88b224f22fdc6550bf51396327849509c9230632a84770b9d161e17d85868bf717ec460857c909716bc4254afb859e11fc4bc4af98b522bde2ad8af5897e269a56fc47902f62b7a579c4770cb20b3c0bd8979083213aa578c49709d52bbe24a864b09d5028e051816b01dd2bb622784e895d719242a24ae9847a14fc2bc4ae7861e19441c448758a36114443a4ae58b3614324b1c2b112c52b8e29f857a95c3164423b82c30cb225e256fc653092a13aa56ec2370a891dee1b8877b0359218629e886095b716245344a838b722a0a4a9c95314510ed622e83b4939b16cc51048fb87ba0ea41fc84c302a218ac24380d70b7e23ec4e6485b895e216a49ec147091a24f252bc62314ad2b6622188e68edf08fc3b745fb87e615d2240c3e50901104e20985fa9477138c20984e0867b0cf41c444b382ce12cc27144cd82f228ea1ffc4cd07fe133a4bbc5ab0c822772188c65912ee05ec1898311093a13aa56bc1f903610a1614281b295ab00742014a3d82aa0f6c361c2a50a461b0a476c28b14791b4625e88ec8d8718bc36145558aaa12ec32286d095a715544d44ac182aa085c1528ac095a305042674ac18a462b02567c0c508892b3624684c891f7127c47d45b1896603242d84acb829e240a564c13701b92ad60a1893a8d07050c341893a9327189c4c9494b956a))) (q (q (ReplayFast.packedGroup 6 0x5c046409d8e560cb440382710ea1023635b86b90d4a1a440f1811501e60732041c00900d21cdc03f872d00b21d1c10080670e560cb41e483cd00ba16ec02a80830336005c01980370e4e1d2c0b580a10e0e26743f8808d11a6091c06381d70e820b5412c8317020e03f416d81cd049e078c351826681070024034873700fe1cb402c87470402019c395832d010a14642c4805d083e066c0da869f10d21c0c35b88070ea209c409c87270082028450a89e90c1602c42e4866708b60e7a02cc08500fe1cb428c800900ce1cac034873707a20f241e9858900de0fe40cd809d0e5201540b880e302fe1c9c22f8059008a000c041874b0212061c3a980d909861d7424d81f90ca22b8c39840d98ea61d441f18999143a196c3458757086e183406c41878a32072450887510d3e266438188050ead01662c48009079201fc3968519010a027439480690e6e066c071817f0e4e117c0b8805500ce1cac1e880590fb21cc40fb824503121d744a087530ea218844cc875682ff0154396804114aa02844cf80590e7a065400981f7048a1cc40c5839310c21d4a071c17100aa1cb4015803300b21f64393873103ee091411c80a1031206bc3a980130d2e14f41c98672813b021403f872d0a3200241e483cd0b12038c0158033006e1c9c3a5817714aa1fc4220873d0ce202341dc809d070a1d4c1c98a150ffe1d42071c07f0e5a0024034873703360214033872b0b120174037841f01c61c9c020817714aa28fc39e873103160274181825b030d038e0cd85190b12117c059812f013228c449d839f0d0a0e54558888b127a08141f186f081b327743ac408580fe1cb43ef8727054a0a7c3a38a550e7901fe00483c9008605fc3a8807f05021f7c0ee883d0e4e002c562407f87f200241e6817f0ea207641cc80e30ea6010c033872b00d21cdc1e9808514b61d0419a80d90e8e18b410481bb0e3e01fc3ed86b506e204e409987270e5202840dc870681b300241e9808514b61d041e6817f0ea207643a5839508b6038c3a9804300ce1cac1e48589153e05f440f872700aa02d4394812f01320362042c009079a05fc3a881d90e960e5422d80e30ea6010c033872b07921624281808503761d1c54f817d103e1c9c0058055101a1ca43a0812f013202d406cc0d90d021a24330870309121eb44d18758837700241e6817f0ea2076407187530086019c39580690e6e18b4104832d0e3e1f6c35a8371025a04cc3ec80550e51021600483cd02fe1d440ec874b072a116c1fc839901c61d4c288804300ce1cac034873707a20f242c481f700fe08fc04281bb0e8e004c31680950e3e1ff43ed84890d6a13742368727065a22b20ecc52f05e505fe0718753001201a439b806707a6076411f874703ba2adc0e487db0a5e1ad452d817f0e81077611f8747001202143ef829b0e4e0b1439e41d981c61d4c31585110086002403487370b120764297874b03920f641ca82810fbe20f439381850322063c54f874704120a6c371853d0e2107660718753001201a439b83cd07a6296c3a081d90e8e0a3c1938ab703921f6c42187f10d6a1c9c0a988ae83b3038c3a98511008600241e483cd0b122a7c39387df03920eec1c9800d0fb205c439480990ffd072655b86ff1116115c438417f84121f8c39540e380860024034873707a2019c1e483cd07a616242dd83f9048614a42c9857914b6182c29c874103920cdc2cf817f0e96116c28b83950b7e1bfc38086f70fb61b943ee86c90d6a061441e81c10502065c284826b016211140ec8751090e038c54f874683b3193c26b80930a89038e1b382810bfa182c1fc84c3090e19740718ae90fb20154394814d091a0db41b884cb03b21294386417f839217f400483d30a52296c3a083c9048615e42c9804300ce0f342c485bb05e6210c1dd87510fe210dc0068011001e1c9c2868a4d107a29640cb838705ae1bdc3a3865d02fe0c6c36485ed04c2092c13441c980120f4c2948a5b0e820f2412185790b26182c2b1804300d21cdc1e88067079a162402e85bb07f21d642d989cd131e190c32281970b2a15143a8874700ae024c0c7812d11a2072428b874b10860eec3f8800f02fe0b5c18b82e083930a3c22b85c90dfe1f6c35286b5051e0c9c1b682f103ba07242a581e8811f18b4104856880130e9c41f87530a9e10d4004874b011b149c4214009907e1d4c415875108ae1edc2c4808f0012222c43483950a2e154438587590c2e04ac395843b0e6e0cec2d5872d0086090c294856d011a296c46e873100aa1d043a38729051e07ec17e836a8b571c2c3ac833b00ca145c09580370762009440a85ab0e6120561d3854f093e015c11e808d11ea0104096872702321f7c40a89068877145c1d3854f087610f42a8870b0eb2185c11883cf0e5a00dc41d873100ae023402087270fbe212448343cf8a520f3a41dc517006e06240d881b3041a0a04149874710761d0241fc7b70e161d6441587510c2e115c04780090dde222c35288690e5620fc438c74b07b21bc241fc511074e011441f8737101610d442183b90a5e0034396808d045a088c3a38731054a25d241fc70b0eb2019419d8549107e079c2b4819b0a7a1cb42b68730907f07dc0ff8a9900ae1cc2415c7b7011e0e9c004888b0d4a12bc2a783d50ea613f428882f30e96116c1ca83a7095e) (ReplayFast.packedGroup 6 0x2bea0cac88b0f02154403086f10eae1d2c32883e715f6293c0fb872d030f00bc03c410b88ae0d1c1a787590c2e13442448407091a122c394874102461bfc08586510ead048e2cf815b0c2e115c2e18a5905261c9c39680c501420592085c88b07f2056c1a783410bc215442dd83a70de21d5c3a5831507ce17e41ea85970246042a0b8c2a9120d0596165804701c905663f8804901cd04d60cd866a8137116404d40d982f60b3c56c8282813b0b3c05080490fa902460ce8284810b14d423d83f9123a11ba01fc4591341004e31f8604801300243aa808d07421d2c06c872708ba004c3a880850e8e12c43a983d9007e14b41668a77001623e4096816502e21cac3948099091a022c32089450b020e5428984111195022e22e83d9072a144c3ac8091119500fe04683a10e96004c3a880850e8e12c43a983d901b21c9c396803f0a42022c2a3855f0ab60ed43ac87370ec6186c4a8408b811a02143a384b10ea60e843a5872d01b21c9c01f80130ea20f6404e813509762ab4045872b02760ed43a0888b016a0a443428402826b02341d0874b01b21c9c01f80130ea202143a384b10ea60f641da8759015e222c3b186c70c361cac34286ed0d3a019c25e81650da21d041488a6f12721ca410289b506961cda04ec08d010a1d1c258875307421d2c396852101b21c9c01f80130ea20f6422e85ad032e02741e483c501aa0e541da8759015e1afc44586c70c361cac36486850db61a740b286d103521d044c08291016206cc06d84f30812248426386030c0209aa06ac641011615840d4409d811a02143a384b10ea60e843a5872d01b21c9c01f80130ea20e9c04e872b01aa01a438580ae81ab1cb401f81a9011602be09d83d908ba1d641da80918eca1fea045c4bb06922aaa042c08d00261d441d0874b01b21c9c22e83a7010a1d4c2a883ef0a4a025404e81970e5600d404589070d0a21a4048872d015e298439b40af811a036439383a10e9611740098751006a0e9c04287530aa20fbc04e872b0a4a022c48386890f0a054c4058231093e15f430586490996122c3ab4091874e15441f7809d0a4a16b402182430b26292c52d86490a8a032c2b6818f07a220f42e6844481171544140829905460a3439680430486296c41e81910e31021604683a10e96004c3a883d901b21c9c01a80850d0a222c1da4085811a0e843a580d90e4e00d400987510c620f640a9845d0b5a0e9c03e888b0db6133c268849f081212340d680d70e520a8c14680b300aa1cb439580430a5a019c0ac808b078e296c3a0407d806a0f641da4013811a0e843a580d90e4e11742d683a70f662abc25783ed01061d1c22280b101221ca404c8145010a004c140837300f9004e3d983a70b5a12bc22280d907da024404280cb07f2004c39680430a5a22dc40785d50c9606442cc407d8f660e9c2d684af088a032c03e82bb0e5902163d983f902ce0214259407d8e4e0a8c0a287b3074e16b425784450e56032c13982750562020404a8753043201f204ac3a70aa22402040c55b119901f60ca837106d20be438d4013811a036439380910e520264557874707421d2c01f87b3074e16b425784450162035433186b50d0a21a4151808307da0fe41cc8a730ea6148410c8993036e06d40c280950c96138c4bc88e70b1e13f405783d5010201f4009409583361c52048caaf0e8e020c1f684af0f66036439383a10e9616b41d383f9140201540b9860b0c9618fc0c38091012a000c05587d9011616640fb80670baa1cac2968139032a1cb401f82a30ef502460c38a010c9601543d983f907420e642d680910a5a1e842cc85d48123061c50086550c9615043a9863f0c161ecc1d385ad095e1114058808d155e1d1c04183a10e960364393845d01221cac09c872d054608640ca803f10dd0246500864b0caa05cc02a808307da2abc3d985ad074e0fe4033809d0116024427e8005048e175409a8598830f280432a864b0a8205cc02a87b3074e16b4257844501060fb455780d9035e032c033808b0006010c0c341af9402172c140863f0c1605cc02a87b3074e16b4257844501620234557874701060fb41d0874b01b21c9c22e80c904ea1cac286813907a6022c048802b03ee037433186b506e2065619683310e2d061e02a80cb05a6019c0458091000a091c09ac31703bd03662d683a707f211cc06c8751095e0fb404184cd02f2111432584dd018e127405087070cda29742e583d30fd5036604683a70b5a11cc099872b01b21d4c02083a10e960fe41cc845507b20e5428988cb11161b6c09a87470c6205042688489091a1ca43838055014205ac08882d105921f6400981db032904d604683a10e960e9c2d6847302661cac22a80d90ea60f641ca85131196222c36d86c1059e29e438380950e5204d424684d10cc2182c2c0897882ff01040bb8a3e826712f456740d980820e9c2a883ef0a4a240407981330352031c06c41338a4a16b445982d10486292c3248877109a1512079c3ef102208c402b80e38af22bac2be40d988e6149415e890910ed027603384bd07a9023620f83f6810b2aec26e4009883e00241fb4083874e12bc1f6880a80ff14bc3e6405988ca28b2004c00900ba019c03487370e5601fc3968519010a01643a3820101061ca4099809d03361adc434813304020cb427681af0312)) (q (ReplayFast.packedGroup 6 0x195c04e8727015e09042bb82cd0ba217cc1c8815b0e52160452d8099021600ec1ca8741050e24f204dc08d0e5a037c3aa85ad010a1d4c084809d0e4e042c003874b00760f6c22c8151072a1cf44b7875f01350426161858f0ba102d604680df0eaa16b404e8727015e02143a98551012a03543ac810b000e1d2c01d83db02a21cac25280b5059a042205ac08d0e56037c3aa85ad013a1c9c05780850ea6154404a80d50eb2129408580070e9600ec1ed8151016a04263968459072a146c4b78767111610243428928816b037c3aa80850ea6195c046809d0e4e02bc12085770aa2296c2d683a7079e1744395809501aa042c003874b07b605442c7853f0bce17cc12981d107120c7c1b282ef0e821cdc07880b500c6045434787810245035632b891f12ee035416682410ba2179c2bb408582c2023408583df01be1d5404e8727015e11640a885ad09860e9c1fc81090a2a1d2c396847b0f9a0b34237804b0dbe021422283c71222182c320864d001a003c44b8a5b0e6e1d6424d81f7019615ec4e386f30f8e1ca20b0c08d01be1d5404e8727015e16b408583a702121d2c23d87cd088a0f1c28681610436082c39681a30e6d058604683a701be1d542d6809d0e4e02bc23d87cd078e143404680b102160f7c06f8755013a1c9c057845902a216b401681610cee19f433186f501ba1f4c14087570c9a175a0b0c10b005a065c03c876d00c21cac39b80c903461d04396829115350426261856300120ea41fa808d013a1c9c085803b07be037c3aa80af02a20ed43b1867701fa01e410d820b0e5a1cdc166822681fb042c1d3805d07aa157c0308736815f042c0a884c3074e0024295852509fa14b43a583f50ea61cb41ed803d043602941ea805d00f219dc3b183b4814b12ec25e80af0e55027606f875509860e9c00483f9059e29440b08195087a029439480a102da02743ea83f50002042424d864d062a235c1c5810709fa03f41ea833f00d90296046810b01be1d5416781610e5604fc528875307be16b40c386770cfa1d8c3c281af11ae238c287874b08aa02920d7c08d0216037c3aa82cf02c21cac09f8a510ea60f7c305864107fe12943ac4195811a042c06f8755059e0584395813f14a21d4c1ef84730b5a0e9c1418445108e05b424f87590e52186c1ff86db0f02061a06fc41f01be0fda0b2c0b7005a0a5406e4111856a031c3f888bf088a0f144fd40df8986115c08580df025a052c09f81510e521cac39384bd0afe031405089b902b205943a5872d07b600f450c87370d8e080c34e8111035a1d042dc82b5068e09e44db8194835b0a4c0cc84ec832b0ad45354111818a02840ac874b02160594396803d1432222c37f85890a4612f44dc83f90c1629d434585bf0e820a042cd834704f21f5412a80050002271c18689650bde126a06fc10b01be0f6c3a583d7074e0f7c3a985270f9a1fc43938551086e143408880b7032a1d0428c81a50e59044608580df07b6107c1cf874b07ae0e9c1ef87530a4e1f343f88727005a154421b850d032e10d41ea805d022228c20cac10b01be0f6c3a583d7074e0f7c3a985270f9a1fc4393802d0aa210dc2868197086a0f5405980b70e561d040358555034a1cdc3ac872d0c2e080c15488248217002439040df82161d4c22b851101be1ca44d986db11160654052874a832b042c3a9862b0b12144422b80df0e5226cc36c87db0b7e166c53481af074e044439387f102661cac0c3c05f13ae1cc44bf872d0436061a088c2a9052a0a8439687410e7a14bc02589e281bf042c3a985110b1218ac22b811114d220243fc840b0dfe1c0444586ef10fe06543a581ad0e4e00b406f41ad835a0b2c396821b005e24e2088c10b0ea614442c4862b08ae0e9c14081b90e960e540ca888b0d0a1b6c37f897d0912102424581bb0e4e02840b687d500560004023891502221cb418a821b12ae1c720ddc5bb01a600ec47d41b985020e9c0d6872705520a5439687410a5e012c0d28a5b03860f1c44941af82161d4c288862b0cee19f437d87630dea1e14140897d1366101439481950e9606b439382a9052a1cb43a0852f118e296c0fb856e835b1fc402480a102da03ba0cac51108ae232a085c4570012154408581950cee19f43b1878507fe13243058617080a1d642d984bb134e1584036870b07ce1d2c28b88ca832b06540fb822f04821cdc3968061030d06562c4810b0aa2115c1d381950c1619141ff87590db61b6444586630fb61bc43a583e70a4e1f3446e84350fe2075c1ea872700ba00b452c80730e82014c52d8ab505521cb20cac10b0aa2115c57d874b072a145c37880310ece1afc445848b0f6a1b6c3ab83ff0c2e1d642d984bb0aaa2a8c30387410e560c7c05e88648217127c0ca810b0db21f6c36d888b0f021624089849f0aa2115c1d3841f0de21d2c1f38527095a0f543e6805d00d61fc439b8727005a296403c87410406296c3964195893e115c1d380090e5612943ac85b30c8a27b42b0806d15a60f9c3a58737072a145c03188cb0ec619dc435872d0a5209042bb853f024700c40fe87308217154408585b30c8a2bd2085c10b08ae1d6430b84d10912101c246848b0e52056c3ac84570b760fe40ca86ff02461d0406489b90bc21d5c3288315071624cc2fc41958aa2222c37881950eae1d2c39b8651045e) (ReplayFast.packedGroup 6 0x111405885270ea613f406486d30e561d6409b87ad1042100a01ec10b013a1cb401e80850ea2022c39389550ea60f740bd846d15420e9c3a08063018a04cc47885b30eaa1d6430a8a7480c7022c39380850ea205ec2368aa10e82042c04e872d007a25543a983a90e56018c06c87630d8e19dc34e80a50eaa14dc149809a814b1cac085805f014903663958063072a02143a8808b0e4e25543a9809d0e5a1484085803d07ba0fe450c8a630eaa100406c805f0e62029429e818909f503661108310814b0b3c042875110ba196439589550ea6042c10d803d07ba05ec1fc892f00f2013c0988729014224dc1c58b01020d018e0458727010a1d440bd846d15421d044aa8753013a1cb4290810b043600f41ee84af0e6e06640318335014a28643aa865901b2236c16784fd06861d642a4835303ce183c35387570cf612644a681310e510296042875102f611b455087410e6e06644aa87530216086c35f86c70d421a740f381b5016a151c2a482810eaa1efc3ac409d821602143a8808b0e4e25543a983dd02f611b402382cb13b21f0404e80ef0eaa0314050845b0e561ca40988395030e1dc4465408b810a1d44045872d014a037e2a88afc814b1d4c08580a5041608540fb83dd01161cb422e803b076a1cdc44587630abe068c342867711061cac09b888901662ae406b40a58ea602143a8808b0e5a27643aa80a50b6616e43ac86150e8202143a8808b0e5a042c1ee89d90eaa00ec14a868a814b02143a8808b0e5a1d4c08583dd13b21d5401d84af014a037c14a868b076a188430a888b0eae1d64342855b15462acc39540df82161d4c1ee808b0e5a00ec1da87410ec6069415986770f86037a052c753014a035608583dd00761d041da80c90ec61cac33b876c814b02c4042875101161cb404e810b07ba27643aa845d0076034c132829501961b2c2c4868b0e021eb43058af70eb1027628e809d0b5a1d5204ec50f0a3a24c43aa408b810a1d4404580a5021600ec3a9821b07ba027422e83a7072a0ed444587630d0a19dc06a82a90eaa16c406fc76d0e550356085875307ba148410d81ab00760ea41d381b5036e065c279856b0a8e272c29b8a450b6202c4564872a814b042c01d808b0ea6086c29083dd013a1d04148819d0369027634e86c70769026e08583dd0a42086c0da8197108a1d6430a868a81171174085803b010a1d4425783a700120fe42a8865b07d60f5404587550552148c04d809d0eae270421b89ed0eb2037c37f870110d221fc55a872902ea02942a287610aea07dc117850300da2a0c05ac741035a1cda052c23b111d027604d80850ea2022c3aa82a9074e12bc2a883eb07aa017432d810b001226643948143126a1a14344878110d21c0c04e80b514061d8429f80a5021215843ac40b583ee08ec05a409d8cb616e404e806d02d22a0c1a388eb0716140c2fa8574813b069c1178345124a09dc573896081370e9c0428751095e15441f583d50cb606ac069800907f2026c28184ff013a283c47f84451382136c0ba837706fa0e0c065806d01f207bc3b0826f0a7e17ac17581d2813b02143a881ab013613fc281808b0eaa0aa41d384af0aa20fac1ea805d0cb6042c00483f9087202743b080d5025a05a40ba837706fa134c03687290aae07bc49a87590d0a1a243c088690e06037c3ab853f03a60424128827f0b2e0b8c2fc40df8b0a18342e440d5810a1d441f5865b013a1d840d5809b09fe022c3aa83a7095e15441ea805d01a6042c1fc88eb01aa01ac2b0872b0eb204dc06f82d9020a048c4cc80ab0b2a1514186819312c9048e154810b07f21ca424e89350a7e1a14344878110d21c0c084c0b5041e1c4c2cf8a5e820b0cfc182838c81bf13fc2818345136224941c682dd04fd03560428751095e0fac475809d0356026c27f8503074e15441ea865b001201b406a8347071a049c13f810505bd03561d380850ea212bc2a883eb07aa0024036865b013a1d8404581ab01a60fe416c80a5093a15144dc81d50f790296042875101161d5415483a7095e15441f583d500ba042c4cc853f0e52050c49a86850f0221a405a8203041e1c3a04ec0850ea206ac04d84ff0a06022c3aa82a9074e12bc2a883eb07aa017432d80d3021600241fc81f7045e08ec2b9838306ea0dec48b806d11d6049c3ac809d05b202944cc8729028624d4342878110d202d6038805112321c4a052c755010a1d4425783f90b2a12743ab89b9015616143068965030a250204ec2ab04fe165c12a82e5137217dc24e409b874e12bc2a883eb07aa196c004857d106e15d411d838306ea0dec03681d10a8a28744758999087210dc2f581270a1a03ec0d4826d05d1022e1f5865b0aa212bc3d98a730a4a283c1c1857c810b0e9c06f808d0eaa16b404e8727015e021421a83c507961f343a5808b01361d4c32b85d7106e0adc0d4409b821600ec052408b811a037c3aa809d0e4e02bc0428435074e0f143e6874b097a1cac2d684bb0216054416685d70cae022c3a94085811a037c3aa809d0e4e02bc2d6810b010a1d4c2a88007012a195c3a580d50eb2026c3ab8611016a1cb41668241082a15dc44b81910a8a0004001830b128e0cf412e40b587b611640a8848b09a21b6c4458a62813702143a980b50136037c3aa85ad02121cf404680df0eaa001c3a585ad0aa2)))) (q (q (q (ReplayFast.packedGroup 6 0x19d433e87810f6a1e1435b811501ae217c1b780f10eb21d5417885b31166297431a810f0301022e038875307be00e43a3863100f61d0405e8329043a017c09e807d0e4e01e43d586750f0212943da86b70eb2045442f836f142e16cc3aa872d0a5a22cc31a875705ea027203dc0390e8e01c43a9821d00be04f403e8727074e16e4063885b0ea20f7c03d8445088e11cc3f887550e9600c403c86770ec61bc203dc0710ea60f7c01c87470c62087409e849f09760ffc3ac86db0dae0cc43c087b5112a1b82038c0390e8e04f403e8727074e154405a874b0062035403885b9018e296c06c872d0e6e216c3a883db0d8625343aa867d08e622d43c284450c16127c1ff407181aa154403e872702260e9c0048071008e01ec3a883eb011612bc03683d481171dfc0d183cf0456032a03dc74100721d1c03d8755051e01f439380b50e9600c41ed862f0d1501ee0388741017a01f439380b50e96017c01c87470226022c4fc87510eb211541ed850a80e31d0401c874700fa1c9c05a874b027a044c3968217051601c43aa808b0ea211541ed851b120501c601c87470516085c05e832900e2013c03e8727016a1d2c018805f027a116c51e8523123201ec3a840d580e2013c03e8727016a1d2c018805f00721d1c09e83a70a1e13fc29485250e5a1d5410b845b147a0a943a884af08da111405880c70e820ca448c807b8d3a1a7c43486910e061adc08a892b06d203c43ab82f102020434394407180fa1c9c05a874b0062017c01c8747027a0e9c03886770ed201ec28784ff0a5214943968755042e28f448c87510e820216257846d106101ee03e872700721d1c09e805f00e219f43c280b50e9600c42a883a701c203541eb83c507d61d4403d85b9018e296c222872d08e61b0c3aa407b81ea1cdc01c8747027a01f439380b50e96017c038867d0f0a038406a83eb0ea20f141eb80310e82021403d87590eaa21144fc81a881eb00e43a3813d00fa1c9c05a874b00be01c433e878501c203541f58751078a0f5c33a86c9006215441d3841f01b21d040428329017a1d642d983cf0e5a28e436185a481c301f439380390e8e04f402f80710f021adc2a88113074e00241e8806d01b21d0404283290eb216cc42283cf03da1cb4303821705162062042c741017a01f439380390e8e04f402f80710cee1f6c33a87b5016a1d2c0188113066204642528751011602143aa40d9834e272a06bc4a507fd03562a880390e8e0e9c1ea8ad3093e12bc3ac87510c3e0f6c1ff4071816a1d2c018855100721d1c1d3807100e607dc103821707ae0f6c39b872d0ea21dfc0d183cf008e14a4065c1c11406063c41940b5874e1fc429380af87ce1f32045c4af019502162c480390e8e0e9c004845b0bd2145c1eb83dd07b61d4c3a8855107aa01b4042872d008e0f3c294822b034607142cd82810b890216152821703d61722031c46900c501fe1d3846907ca01fa03ec085011a00e43a3849f083e01f418f833106520cb4191875909521d0439b87450b66156c30486070986069c2ed88450a1e02bc3aa865f054e1e74293874a80fb021404680390e8e00b4059805f026e044c20f80b50ea212943ac85b30ab6022c3aa80af108a065c06a8753043a0f7c3b686750cee19ac3b1807d073d0356042808d015e12943ac855b0b66116401c8747005a02cc1d3863d000e1bf43a589f707b61a143c0888b0eda298c06a408b811a116401c8747074e0a9c2c4808b0c5e27dc3a986890cc61c0c35a823506e203563968207079e1cda05ac08d00721d1c24f802d074e002420f84c3095202d43a9855107d60f5403680cb0eaa117c15385890c3227dc34487030b8617242cd8519079e1cb2065c009074e15441f583d500da149432a890f01c102d604680390e8e00b406983a7043a022c3aa85ad0f6611140658265014a03543a540a587ca14ac3e6408b843a0a9c5618994810b107c1fb81370166017c042811700721d1c3d487590ab612ec08c831f0b66181c305832d0e6e0c8c016808b0ea218fc2ab86390eaa1d4c3ab845f054e08740f2809d860203d2045c1370166017c04280390e8e1ea43ac855b0976046418f85b30c0e182c1968737074e116404d8753079e18f4045872d0eaa11843a5409b826e08741ef87770ed9022e09b80b300be021401c87470f521d642ad85b302320cb439b83a7079e001c293872d0eaa21141528217032e14643ae4085805a02cc09b80390d1e1a3434987810cc61e140468ab30e8e0a0415182a70e5a1d542d6808b0ea2116406b8409145e021426583df0e96182c4728752811716b429680390e8e034c08983a707f212bc3d98a7311ce11142ea87530c96032c10e8599034a1db40c881c307ba012c3a5408588c62382031c5270f9900f60d188828073107c1fb80850ea20e9c01e874b08d20f943e6850f0a5613fc293852f0eaa1d4c3968589007205ec0888049140a1104433874107722794305865305020e141bf87590726003400885410eae07842cf853b0b821bfc372818903161c4201cc03d0e9602143a88469074e0f943e685270ea6042c297872d043612bc27f8445016213f41ea852b0eaa143c39382a90072018c065806b11fe02d430588690be1018e085803d0e9602143a88469074e0f943e6852f0e5a00e429587550552117c2c484af09fe) (ReplayFast.packedGroup 6 0x19fc434888b075a0f5c1ed84c50afa1c8436681f70486169c0df872c82830fec3a9875713d61d6202ac12d02a605540a0814d0e4e1cac39487530e4201541f7804115110b2e1f686ac858f0fac523400b9022002c3c4417387da05ca159c3a3072e11d41f842ab809628320b9c055092e05cc15542b18aa214942fd423b8082029c1f687b902f211e424a823b152e1372155c6a909b907a61f584b503d10a661fd83fd07ed0a261d1852f07ca27c2101c3d707ba1d2c1d1852f13e1077e451872a83a31d2c1eb87a2836300bc10d84ec835705f40ef418787ae0f743a5852b030d041e1f58106829719342c68979082e06ac4f7854280eb0f6c28d802f040601840cd81d100ea06c40a5818900a506be0a881ae825700dc22e82a31562008c454812a84ef123454e426783121aca127c453054600cc10c851504ce10c4439423582a6113414683710fae1b7435c41618cb20582097c0db01ba04bc04f40e38a4a038a119c02f02aa085c05c844d054622143d886850d3a1e044df84ec842b0e8c24041d18406092a062c0c50e55071e0558191058e1fd20dfc19d051613b20c6c589046903de1fe81a50f8a1d4c3938755037e14bc3a581a5037e13fc12884fd0ac615044c3819108ce071c41e8001031a074c492872101ee0854105872e838f07dc11981c6837f06944c381910f1606fc477804b03ee1d2c23381c78e4203de28883dd07ee1cc43ab81010a7a18843e4405180a21cf2066c5b510010146140829905420a1c14481c70eaa0a443a3874b0e8200d4296824f044e0fe406985af034a212c46381c5126223bc06681f707020de432681d104ee177412a82ed01ee0fdc28987210ea21ca4398839d07ba014424142918a5a0e8c23d804b13cd071e0e3874703921d4a0e3c75b0e92071c3a142898eaa1d1c2968043047e1e643a0409d8c560f7c04e42858dde222c3c0851307ba01e42b8802109e20eba141c1670e5509e618086ff0df2222c382889109e2179213ac62f089e145c11c83b3029a222c36d86ff09d2295c2158ada84e718bc1ce815500620f6c11c42718a2e162c14489fe84df0e7401b888d0f2909b622484a30a2602fc1ce814114921b6c44586ef075a15c42b380150412142c2a640d7808e035a068c0e701a203ba134c02f0406018433342678546114c28f892d144d09761548033144e1a14434867f08a602e44a7891b032e2b94366425b833a171a07cc4a101f1096657a872a84a7068c464424f8b5219044af424b8062226a123c15503d5076623b865903b108ee1578a1e834f069c1ae882e8473113c5204237817e128c219422d833e09aa0fec5b506ba155a0fdc1630e5507e61f78245134907c605f869a83df00dc2918aa683db0304193819f0d5d07ae030820700f107a63218a9303c715d456e857c83c308242a641df848a23d41e8810c83bb0fa43d1416b808205ac40b41db82be1caa0ecc97908320fb44a141d7872e0e8c1f486e6839b163453641ab8b2219340d5830f0825072616687c50a1214ca040c4b50101071e1208529118d07162d782b712bd070e10d862705f60a5c09e890b0dc106ee0d18844837300d423180dc835f0184016820b07be01e20d6c8b10e5506ae326858f12f106a62af822d00d223a20ccc55d12b106560d18018810b0e9c2dc808482b30fcc56280570aa2248a007c3a500920564222800f09fe10fa0c3c3a3030b11ec3e640d1857a0342022c04507460e5c3fb83b883030114506417b874e12bc2a883eb07a905d61f287a282df11ec057c3a3015d05b60248a0c826b0fe409a4161896a156c2d489dc82b714540c582970c4e229a09bc04307d20e8c1cb852f077504d602380a701ce1bac4cb40a388fe028a026c23f009a0b2c005883c826318643cd4123826e00ec06e41158a22222c3b186ff0dda20d2088c48707f21212051c2d10145023e2a4808e821b0fac5484109894e18642ce8453054e1ea43f284e8820f19542ba89910af90276225809c820b0e742248a3702030e7401883ac81ff01a40f840f98b461b3207ac037026903ce0338854812314640c580910f3e221a078c0330336054c100894e81c314640c5881d0f3e1dd206cc0350759035e16880ee81ab05f432c894309c6106424f8a710b9d032e10b82a308a22b2a063c19b14c102f618085e4813b1e143818850811706444e9407f873a144c54a407b8b12241203bc55901e501c618e8237031e14fc4e240118b722af2006c07d00720e9c3a38727027a01c43a9821d00f61d04006875108da004403b86e107ae0f743a580a500fe1f343aa872d0a1e233c34c891880ef01f4393800d0ea211b401c874700f61d0419480710ea6087409e83a70cee1e043b486b7119e1d5403b80a50e5a1d2c290819d11d901de2d6846d00721d1c1fc80470a5a2524459860b0c960dbc3ab859906021b140b78728803316b4296850c802300c4017874b00fe1cb2006c07b0e8202f401c874700e21d4c10e805f027a01f439383a70c620f7c045802b006200bc00c874b0e5a1fc429783c10f9a0034008800f078e027403b80c7034614340e1859b0502218a063c0390e8e1d4c31884c30226031c147885f0d6a1f6c55b40c78e961fc4396852f0782003c008803900121d540e38a5d049206040eb80ff00a5027626180390e8e0ca4089800907f2)) (q (ReplayFast.packedGroup 6 0x5340a987210e521c9c02180a280ef0fec02b875305320a443a5851301961d441ec8449073a28241d980d90e42005c00a87270a1611fc0ed80e680af0a640658751094203741fd85630a4a05bc3a5839d0892015c39681c90e8e015403b872107b6243436d80310f2501de292855104860fbc2c9804301c6192400586ab0ada063c3ab87370e7a017403388d1065e0bec3958281017e1eba02bc2990a4a05bc3a585510ac6032c3a884a101ba146c01b80770e4212c408380570e8e19240cb801f033a066c0118055028a1d5c3a0873704ce08c403480ff03e61cc44d681cf063e1cac3a282f50f5d01de292816f0e9600dc28d84490aa223f41ed888b0ec61b1c36d86770d3a243403a8155027e054439b87470e561c9c11788830a12209a02bc2990a4a05bc3a580370a36032c3a884490aa2158c06e83ef09621d1c02a81070c921d5c09c80e300ae05140ad82010e6e01dc0208727017206e4332868482b7253c0da872710d2267435b815f113a1caa0a2c3fb05460a5c14587270e7a2c0c3a0413983ee08c411e87370e620cbc0c482ff13e5041e06587510ac612c43a3805507de14940b7874b006e146c2a880dd07f615f40fb8231047a1cdc398832f03120bdc3be873d0546176439340cb87f61ecc0b0874b012e1d1c06587530aa214941f58655058e15d40fb81390e5a146c0ad81450e420ac408384e50e4d056e29283fb033a066c3a087370b5e08942e7858d0a89051614c80970e8e04e4396815b0f66149432a814507f605843a580370a36154416381f707d615d41ce82690cce1cdc02f82250e56151425b898882b71ecc1fd8281052e256c2c8873c828b02e40608727118a1d0209cc5510a4a0b1c32a83eb0532025c3a383fb02c21d2c1ce87b303c614c4115858d039a1c8439b88c105020aec01880610b3607b43a040cb812e1d1c065872d0272087410982090e421cc439b83ed151904e614c80cb0e5a062c04b874707f605843a587b3028a04b40ad8727014e05e4168804702c61c84075872b0062061c058813882b7062c14c80cb0e5a051409680970e8e0fec0b0874b0f66037401a845102b62a1434286630d6a0a141b8872106620a0a0adc3fb07fa056a0a2c29907f605843a58513012e1d1c1ce87b301ba0ff457787570a76039c39380b9006a114407c872107da010c04981730e621ca417f814503ca056e146805110ae1d0207cc1871315039e05380d68197062c1fd81610e96144c04b87470f66037410c803701962bbc3ab853b01ce1c840c3857102b61bb439e87690b22258c0df874081cf0a6404b874707f605843a587b301ba03e40838727014e010450f81730fa2039c15e87290e7a02c43a082f90656168c18340cb812e1d1c10c83fb02c21d2c28987b301961c8408381790e4d032e096829907f605843a58037012e1d1c10c8513030e032c0be872683170a641fd81610e96144c04b87470a5a1cb410c803701a21c840c380cb0e4e03a4096817d82c61cac05f8139894e23da074c29907f605843a5852d0e5a144c04b874704320344390818701961c9c01b87b301ba2bbc3ab853b0ae2056c37986ed0e7a19ec3b482c90dc206fc074872b01861d02068c52d0e5a025c3a383fb02c21d2c3d983ed020e1c9c05381790082287c06885cb096e1332083c0f907da0a641fd80d5025a04e40a2872b137a1ca206ac451017200dc54288750d0a13e4563409785320fec0b0874b073a1ecc5798ae10cb21c9c39e899b017200d42288729012e041c3a9851301aa14b4396829d0316036c3e786850e82222c15b8a0903b21c8206ac29907f605843a581070ea6144c579872715c21cf43d9865913361ca404b8451006a02e41ce81c50e820a1c06d86850cfe222c06c8a0907ae035439041078aa214940834161872e085207cc3fb05020a8c50f872681bb0a6406e87510f66182c1fd80f90ea605f43ac855b096a16a4303831f02c2189c3ab89f515de16340e68a930e96173c14083d707da1c84161852d0e590b0e0968515043200dc065890308421c9c21387ab03f505863ac87510b761d1c31985e302c105f61fd80f90ea60a6406e87510f66187430787470eae2bcc57781cd0e4e04b40be8169056e0b3405c87210e561d043968187043600bc2538a5281f30a6406e87510f66182c1fd85510a4a0fac083816f058e1d1c3a5839d04421d6430980f90eae1cb42c6898914ca14c411585cf096e0a0415d87210e6e166c39587410062017c0f6422187d612d42d484db0832230207cc2990a4a05bc3a5851b0aa203743a882c703ee0fec08387470c160fac2ba87b30c261d5c2c6898914ca14fc2e784b705021cc42cd85af0e5625cc3a080bf06721a543648a3881bb182c14c83fb01ba1d1c11087530962072429287210e5a05bc0e2802f0e961d041ce84490a3623f4060819d0d7e19ac02f872b15f203e43ac422181ba0a643a3860b07f6186c31287590eae2be42d48af10e561c9c09d844d04421cb429689da8443158c0a5829907f62bc439385a90ab600cc28a89690d0a21a44ba8a110e621cdc18982210ac20d341c483d103e60b0c0cb8a130e79052e1fd8af10e4e0ff4140814b00a22bfc39e40dd85320fec30586310c52187c0a0847f0e4e11ec22380550b7602e43a987590e961544292895d073a00d414080dd0d0a) (ReplayFast.packedGroup 6 0x4b415a834701ce0e3a03ac02f08960544154882280bb004c14c87550a320fec3a9805300521c8401787590c2e16742258055054a1184411874b02da1c9a014c2990eb2128400987550c2e154422584c307f6060403b874b0e5a0e7428b803700521d1c1528057154e28943c787370e8202fc1188069135a1caa014c29907f606043a5855100ee1cb401b839d07de004c3aa87590b3a22ec0fc85010e56130405f83d5101619a402e8737033600a2029c3fb0ea6154414c80130eaa112c06b80530e4206041f780770e961cb41ce80cb00fe1afc3a388bb03f20914281872b013602fc39b806501e9014e2a8829900261d5422580750a1e13fc29485270102025c396874b006e11841ce80cb0e8e1e9c35f888b0ec62bd43da86db0cee1cac03c80bf0946083c47081170206014a03ac5510532004c3aa844b01ba1d2c06587630d8e19dc34e80e90afa0f241e280f90e5a01d423087370e8e1584284896c81f3154414c80130eaa03743a5844b01961d8c33b86c70d3a03a42be83c5111600c41ce80f10e8e03343a085a1046e09c4395873d15ea0afc28487c481e300c414c839d00261d541fd83fd04ea091c14082530e6d03a601880e70e5a09041158747048e1cda073c07508c21cdc117874681bb004c14c875507f605b415583e70e4e1cb415482330a321d1c3b588370e6d035e1fd87530aa20a64009875508960f5c06b874b07c20e8c0b682ab0a4e263457d87270e5a00ac0fb81510552146412e842b098a208a06bc3d70aa2112c1ce83db0e4201dc396803700fe1d1c45d81f9048a140c39580bf0946026c39b819b00ca03d450d867f0b4205c43a08727056a0d240bb838e813701a44b6407f8aa201dc39680370a2e0e74225862f054a015c0f78737046201a40d3857d0e8214043c8849f0a9d015e28b869d0d3e1b1c38183b109ea204a009c29907f6015c3ac855b00261d4c292863d12ba05bc140874b01361d44224807f07ae0f6c2ba857d0e4208c411e824309621cdc2a2872d0e8e178c28d814101e211fc393407f85320fec00987530a4a05bc3a580570eb2026c3a8844912ba0a0431e85a90ab6037406586bf11161b2436d807f0e562be41b084bf0e8e1cdc3038055063e0d7c2678741085a10ac11640cb873a04041d68721006e01dc396409b8c7a1ecc110407f8a4a05bc3a584490946028c2678747027e12c439040138532015c3ac85a90ab603741fd80130ea2026c39081d70e960e7422483d900fe1d1c414864115ea1c9c395813b01b2128c560407f8532004c3a883fb01361c840eb874b07b2112406e80cb0e5609b405184f10db6222c03f40cb87f60a6406b87570b1a015c3ac863501361c840eb874b0a26004c3a883d90b52156c06e8361097e032c39b86050c0e1d8c10485db063e0d7c376874504ae1d042b880c1033e14f411a824d0e621c9c39e819304bd035e14c83fb01361c840eb874b0a26004c3a883d900ae037429d826d0e56032c3b186ed0fa607842b340cb8532004c3a883fb01361c840eb874b07b211241ce80d9075a1c9c01b80a708fe057c06b872c81370a64009875100ae1d6406e81870136190431a87470eae087429d80cb0e960e74224851301f1032e14c83fb07460e5c148852b0e5a0ef4119872681370a64009875100ae1d642d4855b01ba0fec04b80cb0e56128c04d874701a21d2c1d1839708f614ac1db85cf078a16344ee40d18a2600c4524876511f9026e065872b0532015c3ac85a900261d4404b83fb030e037410e809b01a216442c6841b0e7a1d5c29d826d0e960a4429583c10e5a00ac0e1409b8532004c3a884a301ba0fec223847f01361c9a068c5cf0ba6143c296852b05021cb43a584491205032e1fd8299030e004c3a880570eb216a42ad80dd15f20d8425f87470e6e1814303821d063e0d641af87450bbe1d042c680c1033e08d412687270e7a11fc16485d2812f156c0aa813f04b21d1a009c0570eb216a41fd863f0f66004c3908081019604b407484eb0832173a040c05f00c21cac1b0873680270fec0b0874b0a26025c3a380570eb216a404084b50ab6004c3d9863f07da2a4c26d85df08320d5c2e7873704120342065c29907f605843a58513073a025c3a380dd0062061c10e80790ee619f427887e68147128c568407787de164a039c8d500e5015e14c80cb0ea203741fd83fd00ae1d4c03b872d01461d1c071874b07460e5c0eb847b0a560ef43e687210e4e0f5c11940e384321454250839d08920f6401b83b311161d8c36d86ed1516131c3e9814d0925028e1fd80570ea60a6403b872d0a2a032c3a884a101ba0ff4051872103ae20a43a587270e4a0e7422483d9076602e435f888b0ec61b3436d86ed0b462a2c2638741028e06a42498737040a1f4a051c3fb00ae1d4c14c80770e5a1454065875107be086c051874b07460e5c29583bd0e4e11340a88a8b0db60c84377814b0fa61d5a051c753043600bc1ef851501ba0a641ce8449020203e436384f30a761a740db814b0ead01de1fd80570ea60a64065875101ba0a44296874b073a144c03b8747059a089c39b854901461c84018820b10d9028e14c852d059a089c39b83fb05221d2c289839d01ba20a453b8727031e00d439881ff10d901de1fd80570ea60a64065875105221d2c1ec844900ee222c36d8a8b02aa))) (q (q (ReplayFast.packedGroup 6 0xf041ef8727082e05440398823009e27240284027853200541ce874b004e108c00d800b00261d5430a859d0a2200f42e381f7040a084410d87370e622aa4390403d87f60a6400a839d0e960e5c214801b0736004c3aa800b05020a941548293053e1d1c39387410e7a07743d183bd00921fc4054872107ae13fc28187ef0186086c128812d0e561d1419987aa803f0a641ce874b004e006c02e82890e590056005801305321d5430a859d0a22015c3a88043002a007c02e872d0512014c02a874b0e42113c101805f14120184395888b0e6e1bfc2af85bf09ea13bc3e581f7043a00f43a3405d8016004c14c87550c2a1674288802900ca1a7c38185c1103a017439e4065942206c427687370e420864455874680bb0fec056800b00260a643aa86150052167428884f70b0606cc3ab869f0e0613a457684470e960e5c20e40578016004c14c87550c2a167428883fb0896128433486cd0fda1aec37486f7050221ec2df87570b0213bc2c5873d00ae064c0c887310e5a084415485710fe60744393405787f602b400580130eaa18544e9826313761d1c178830906321ca43a28731029a0c94109836e8087002c00982990eaa18542ce851107f6010c39682890e96113c029828100aa1c84101803114121afc44587630cd61bfc37685bf11b216042c581a10e7a099450380ad10361d1a02ac28100261d541fd83fd143e1c9c1538051130e1d1a029c29900261d54144874b089e002c30a859d0a222bb450586ff094e222c377872b14121c841f681670596024c114823f0e621cdc3a3853d011d010e005801305321d5430a859d0a220fec01480430e960e8c1cb83e508ea05d41dc80450e4e00ac39084531046282c0968143093e137424b87288087002c00982990eaa18542ce8511089e00dc5768a0b0dfe1bdc2538869111619bc07a872b12ea28240ce87370e621c843a0855f00d2088c4d640298016004c14c87550a220fec14082a505521d1c3938adf143e05d43ab87210e9614ec1ee821b089e1f24080400b80260a641fd80290ea21d543a982b30e960e7428b844f00a61cac05f800b0062017c02180550e5a015c3ac859d094e1b3435f86f7112213d42e285bf054a0aa4306874710b21c9a02bc44f0a2e0e742a884b500ae19ac35f8695112213e40d982a505261d1c066874080af12d40ce819b0e8207f439b4055853200a43a880130eaa0fec3a982b30e960e7428b844f00a61cac05f80430016017c03783eb0aa214a406f8747027a078c2be85750a7e07dc11587310e6e01b419680550eb2152c25a81e907aa1f8428387270c0a0a9c09185db0d0a1d1435281ca80ab167425386ce8087182c321864f0eb21d5c2ce84a70f19002e14c80530e5602fc1fd80290ea21d4c159874b07d6154400987550e420f8c0d5874700aa1cb429485930086090c00586430c9e056439b87590e4e01940844055889e145c1ce83eb0aa200dc15283ad11161b1c37f869d14ae04c455387570eb21cdc32784b50462202c280857c80a70a64009875507f600a43a8875305661d2c2278517073a014c39083e303562afc0b382cb0e8e1cb455281f7054a1cdc0cd878680a7044c14c80130eaa0fec01487510ea60acc3a5844f0a2e0e742a8803100a61cb406f874700aa1f8439380b9054e288c342867f0d12222c3818891026213d43ac84ab0b8a02ec2cd84b90e8101561fd875300a61cb4294855100521d4402a81e90eb1015614c80290ea20fec3a980530e5a037c3a382b30e9600c425b80130eaa113c28b83eb0b3a186402a8a3b09ba193c24484970eae1ca42c1827910f5015630c859d025a058c39382a71045014e00982990eaa0fec01487510ea60acc3a5851700a604b40b481630e8e1c9c152821701a9014e00982990eaa146401780290ea212dc1fd875307d6154451d810d0c9e1d1c3ab82a5042e295c49f86ff031221a43988aa712321cdc3a0822500d626b2014c01305320fec3aa875308961544014860b00a61c840c0874b073a145c02b872d0a52010c121800b07861cdc03a805d0e8e015403b874101820a3c193819f105901de28b81a511920a0415c8727006a208a03ac59b0b4222f4286405780260a643aa83fb0ea6014c39081810e96145c1ce80290c161544225803700ea16842ce87410eb2191431b87470eae0154152805704ce2a9c3988737047a069a03ac29907f61d4c029872103021d2c01b80130eaa145c1ce80290c16112c02e874700aa0a9402b88a510462a9c38087270e6e07c40ed8aa480bb182c22581f90ca21cac3ab81f10e0221ea029c0290c160a64009875508960fec3a980530e5a146402e80750e4e05b43a583db0202118444587470dfe194443d875680bb004c14c875507f61d4c01480530e5a14642a8842b0b3a1d64322874700aa118410b874b074605b4293825d0e4d014e305829900261d5422583fb055614a43a5851707b6040444587630d8e1bfc33b869d01d203c43a386510c8a1d5c43e875880530fec3a9801305321d5402987590b3a185c25080290e42017439682ab0e960f6c0188105017202fc060897b0e4e1cac3a0812d014e011c451405d85320fec3a9805300521c843ac84a100261d5430b859d089600bc28c805d0e8e01d4393816d0e960f6c080810504de1d8c36380bf12f61d0433b869d0e56) (ReplayFast.packedGroup 6 0xff400483fa80ff14bc23883be80ef0234002403980720012007c471001d01d6295818480e7154c1e7406f806602dc53381be80db13b43cf8a5e80d70a8c0da4069874e1fa2033c0a101d9019627e83c70f99017e2af819480bb1a1c1b84059800a0e9c393800d00a9013e1fa804e80af2204395405582661caa029c5b10e550046008872a80a31af4395404f909e1caa026c35b0e550126478872a808b16dc3954043823e1caa020c11b0e5500f608e872a806f0484395403586aa1caa018c35f0e5500ae064872a80530d443954027824a1caa010c1290e55007e25e872a802f049c395401582ae1caa009c06b0e55002e0ae872a800b002c00982990eaa144400a874b073a113c00f83d900421c9c0138747000a28241d98721005600dc026872c800b0a64013874700421c9c00a874b0016007c1ec801700261d54227839d000a1d64288888b0ec61b6c37f86ed00521fcc44f87d309de14f43ab85bf0e6218ec2cd817f012e1c82014c7630dda222c37f86db0eb214440fb8029050200c42df842b0b42133c2638741025a0d241c7863b0eae14ec24785670e5215340b5820b0e4100c614085830b1616f43ab873d046e200c1a7872a8053109445085830b161d043ab873d06920ad4401402787f60a640108727014e00543a5800b003e0f6400b80130eaa113c288802704e61c8401488cb0f7604540a681f702d61ca2014c299002a1d2c1fd83fd003e0e74009875500160f6400b80210e4e029c0138275006e1cb428882730e42113c27884f504da204c39586ff00ce057c37780890fe6084c398402787b2113c1ce851105020a9414d828f0e5a1cf43a081a5008e06440de81f7004e28241d58721072613c44c2826d010e077a013c3d9089e222c3b186db0dfe1bb4051889f0e5604b44514021853200543a5800b003e0f6400b80130eaa113c1ce83fb07fa02e401a80d911161a1437f8027054e00843a3402787b2113c288823900b2036c0a3858b013d008614c801700261d5400a874b089e002c00f83d9073a036444586ff0ede1d0406983fb05020aa4150872d0e7a022c07b401f800a1d642ad80130eaa1d4425a801f00421c9c15382950e8e1d0432380cc80430a6400a874b0016004c3aa8511073a113c3a8801f002e00a439680550e4228243b1867700620fec1018281008e277c4ea87470e560874370401f85321d4400b80130eaa00543a5844f073a0014005851107f6007c3938479004200ac01b80310e5a1c840268a1f02f21d1c15c81350e82044c255879080430fec23c8299000a1d6425a801700261d5400a874b089e0e74005851100421bfc37c888b0e0a282444883b30e4213c427a83d7008205e45478a9309ba05cc3a38757091202f4394402187f611e414c80050eb212d400b80130eaa00543a5844f073a002c28884e9084a166c27a85830b160ec43ab873d0ec6125431c8adf04762a4c33b84df0e8e1c841eb812d043a020403c401f853200143ac8751096a005c0098755002a1d2c227855b001614441fd83fd017200d400f802111161bfc27484251142166c2c1858b0e821d5c0978639150e1caa010c29900261d5400a874b089e002c2888017006a007c542812d0172036c00287590ea212d41ce83fb07fa22441d984f109ea0f5c2e48a8f14761be43a386390e0a28ac3ab84910b0e027a00fc44f0d0a1a24445870314fa224200bc29900261d5400a874b089e00143ac855b001614441fd83fd0c1618b431586210e8e1d443ab8adf096a125439380cd006a1d0406785a1052a005c342868911161c0c4b58890802f0a542d080350172113c1ce8a85025a13841eb83c904e223cc097872a802b00143ac80130eaa002c1fd80150c5618843a889f50ead00561d18299000a1d64009875500160fec1fe80150e4e114c05c801f0e8216843b782950dfe1c04434887f00421cb4019801706c6024409787210e6e1cac1f4884e8043004c14c8755002a1c9c00f87410ede1c0443f829507f60a2409b875114861c8200fc3a3000a1d642ad85b5003e1cb40d2852f0a19007e00982990eaa00543938453074600143ac855b001614441fd80330552005c39083e9008a03cc3a8872b0276093c2188747142206a439b40178532005439380130eaa0aa40198453000a1d64005851107f6086c00b875113ea1d5c2c1853b0b921bfc43486ef1422006e2a68568802f0544521809d0d1100561fd83970746002c00982990eaa1444053817503ba1e8c1de80490fe21d4439083d70a5e112c396802f0436005407580ef025a005c3a080c30e56128c02f87a512cd005e2d0829304b500564ab873d0a220a0416082af10a61d1c3cb8740800b004c14c875500160fec30a8015016202e406087270e82029c00d872d000a1d2c0ee80490fe21c84075890904360a04070873c800b0a6400a8023002e006c396805d0ea20fec05c8727014e03043a0842f084e02c400580130eaa18542ce851107fa0f6407183ad12f61d1c445812d056a1bfc072888710f6001439e89d30ead006e1fd8299002a02e439380a701821d0405f872b085a02c400580130eaa185402388a305722754075812d02be1d4423e872101a21d2a00ac00b00260a643aa86150b3a14441fd83fd002a0e6c1ce801b084600843a58397003e1d44013872d026e14bc0258721077a)) (q (ReplayFast.packedGroup 6 0x13439b80170eb20cbc02887530c3a0dc435a87db0d7221fc35b878100221d544e1874b051206bc3a8401180720e9c085800d003e0044223874700a611ec014400b8072000c2cd808b000a0e9c03b87470216002c00a8727004e1d5429680950032010c3a983c7010e01d4223846b00531d2c02e8750804f000c2cd808b000a0e9c085859f011e02343ac874b07ba28843a940158072002c001859b000a0e9c03b8747021600340628055010211c442d87550e961d442cf8759108a143c3ce400b8072000c2cd808b000a0e9c03b874702160034281804300161c9c0628055010211c442d84470eaa1d2c3a889cf0d6a1f6c2c48a7a801701dc00281a30e6e140c02181970006166c04580b700721d1c0858061005a100c34286630f021a9435a807903ce0dc42b285ff0a95000e01c8001000a0e9c03b874702160034001803500161d5429680810e4e002400a87410086009c0588439010e065c13580890d61009e01c800500161d5429680150e82010c0008035001201dc085800d074e02043938003003e1d1c02484450ea2111c23d874b07b601743a98095032e1ec405b89e0802b00e40008035000a002c3aa800900ee042c00683a701021c9c001801f0e8e0694029801100560aec028827d0ea2111c23d8753063e01743a540098072001403b810b001a0e9c040872700be14b400f874700120a041468741034a00ac461805104fa296c464802907a609240ea8255004e063c07d805b038e249a005c039006a000403b80050e8e042c006801500160a04018c2a7051e1c9c3a080c5058a069413d827d004300a412a4015807201dc002810b001a007c3a3860b0c3218bc31686230eb21d443a987570ab618141f588390a5217ac3c1400b8072005401a8003000201dc002810b001a007c3a380210e8200ac0268737002e1d64197800a802f00ac0d2801f0ab6011401882ad04fe18245198016804300e400a8035000600043a380370eb2002c01c80050ab601dc085800d003e1d1c18f83270086182439b8503002607d402b821f05ce008201bc32b001500d601c8003000a1d1c2d685b30b721d543ac8741002a1864195828f001700dc1b840038072000403b80050216003400f874707fa07dc10e820701161d4c39b8437088616b42d985b909fe142405780130e1206b401387550eb21d044648399063e00d400a8619051e095c07d81d3006e019c038818f06da0b5c2ca82f101560982000c039000a01dc3a3810b001a00241fe803f0eaa0054005859b0b6616e428487590e820cac14784ff0c3200dc1b8836d03ee087410382f10ea61cdc0098709035a05ec01a804103a6063c0e080010006011c4e8810f030500de35a87db09d1002e045800a802b01dc22d84570e960a243a8400b8072001401f875500ee042c006801f074e1d1c01b8741002201443a9804b0a5e1d2c00a83dd0e4e0444153803b0016135402786830e51012e01c8077000a1d1c01f8755006e1d040288753074e042c006801f0022111c0d28a5b108a0f1c2af87590e6e0cbc048874b0512012c03f87510e4e0f7c03940918072001401b874100a21d4c1d380770216003400f8011088e00fc3aa8747002a0f743938073854e1a1c4ca40518a52154452d404f8216003400f80fc802b00e400283a700ee042c006801f0022111c01581a50e8e00540fd82b90e521d44028848d0c5e1de439b40378072001401f8755074e01dc3a3810b001a002414780370e4e00540fd80550e521d4422384710c5e1d2c1ed82770f0a1aec1b8832b064e010c3ac87370a52013a01bc039000a00fc3aa80770216003400f83a70e8e117c046808f0e960f6c01d83dd0ea21d4c005855102f601cc394803d006e01a439b809909ae1b543038758811f01dc22f80050216023c35c887f02c9023601c807708be00143a3828f021602343a58687011d0236002810b00760232047c039000a1d1c147810b051214bc3a88043139d023601c807708be00143a3828f074e042c3d881650e021a143c081eb0e6e157c0d180730a1a1d4c287807a807f00e403b8005021600341d387470b5a14b404087270116017c39b808d034a1d041468043007e111c23d846b0e961d441ed803b049602dc33c405d8c620172046c03900ee001402f87370b5a022c085800d074e0204393852d0e8e00241fe8845012a14343ac8753078e0cbc30e8075007e1d2c223843908d6060c02e8281051a23243a08249118609f40c7805b0052010440782550006071c18b810e80bb0f7402e405f874e017a045c039000a0e9c3a3810b043a081c3a980730e6d010e01c80050e8e0cac193875903761cda01fc039000a01dc085800d074e16b404087270e8e007c0088741051a111401e8043016214b401f80870a0a27f43ac808b0c3a187c3a9817b0ea1022e01c8077000a1d1c08583710d72022643f802d13ed021e01c810b001a0e9c2d680810e4e1d1c00f80110e820a3422280b1108a025428687590ea6019430e874b06e200ec53f403f8072001403b810b001a0e9c2d680810e4e1d1c00f80110e820a34222803d016214b4305803f06e2143435c806510fe1d2c01d89f6807f00e43058077000a1d1c146810b001a007c1d3850503460f541eb84d90ea200fc35c8371064e1cda01fc87f0fba260c204803e810311cc02a400980ee) (ReplayFast.packedGroup 5 0x872d00ee0ff41fd810b00ee001401780090016000c00387270eaa0a9422b8a3d0c5e06343a586ff016a21a4377875307be24e2003c0070ea1000e393800d0005002e01c8746801300e400440078072001c004c2170e8d001e00280070e4e02142368009007200bc03b80050e8e1d0402c8755051606742cd845b00d9002600280770e4e11b42578059001a1d2c22181fb001d001e03b80050b5a11ac02c400580721d1c03b8007029e042c0024007854600cc0048539000a139c27984ef0022002c2a880070a4e0f9c05785790aea111c0fb860b12821d52005c011001613cc27382a30066004c3ba869d10fe19ec201801d021601e43a983df0ea1004e0fb82170432083410087230e662aa439c4011802a1d4c27984e7054600cc2a88011093e12ec1e8801f0166100c342867f10d21ed40638775036622643d4811903ee065c420873a8023034c00584e709e6005c08883a700220a8c01980130eea103c3a64017854600cc04a819703661a7443f8403004a10343a5400b8016004610b810a8017139c279800b0021005610c801180261d2a005c4af074e0a8c01983e508d201943e6806307aa13fc03480b108061a1443480c70eea085c10c872301061ce2004c3fd07f6042c10b801107fa0fec00582a300661d4c3a8806f0aa21d042dc80130e96001c0048755032e146431788248027146c009401187fa0fec1d3800b02161d4c10b807d07d6004403187550e96148c009c3950255004600f83a702f60fac23580490caa00f4271400b8022002c30586310c3a1d441fe83fb0b5a0e9c10c82a3006612bc23580a5088a145405884030d0a21a4553806b0eea067427c812b0e6a1cfc0cc874e801700540058219002a004c15180330166100c34286ef0a2a006a00ac219054600cc00a80b3065a2a0200ac19b002208641518033018e0ff41fd801f0b5a0e9c019869d10fe100c058844508f61454558874a8027086415180330026002c0cd8549065e0dc435b86b90d4a21fc56a81e6802702cc1988a8080170ff41fd801f074e005439b801307aa0f5c10c82a30066145442985710d0a1bb42018769001500562af873680231d5410c82a30066147c316845f104a008c20186890e0601ea005c02300d500261d285270a19000e1d385ad0101000601c8077000a042c0068747000204b40a7814902aa1c9c3948751008e031405089aa800300e403b80050e8e042c00680010006166c0058281001200c43aa400b8006166c000800500ee042c006800b0e82069401580110e4e0ae416289af004209ea008c0390006166c0458077000a1d1c000810b001a007c00587410056)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18829 : (runProg 6 (evenMask 217) (s18829,get4 s18829 0) p18829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1805 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1816 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1907 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [37, 38] (by decide))
  have Z1916 := (m.upC 36 1 [38, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z5038 := (m.outerC [13, 31, 37] (by decide))
  have Z5139 := (m.outerC [14, 21, 37] (by decide))
  have Z5444 := (m.outerC [21, 22, 37] (by decide))
  have Z5459 := (m.outerC [21, 25, 37] (by decide))
  have Z5473 := (m.outerC [21, 26, 37] (by decide))
  have Z5648 := (m.outerC [22, 37, 61] (by decide))
  have Z5649 := (m.outerC [22, 37, 62] (by decide))
  have Z5698 := (m.outerC [25, 26, 37] (by decide))
  have Z5751 := (m.outerC [25, 37, 55] (by decide))
  have Z5753 := (m.outerC [25, 37, 61] (by decide))
  have Z5754 := (m.outerC [25, 37, 62] (by decide))
  have Z6268 := (m.outerC [1, 37] (by decide))
  have Z6313 := (m.outerC [7, 37] (by decide))
  have Z6320 := (m.outerC [7, 55] (by decide))
  have Z6326 := (m.outerC [11, 19] (by decide))
  have Z6334 := (m.outerC [11, 37] (by decide))
  have Z6354 := (m.outerC [13, 37] (by decide))
  have Z6373 := (m.outerC [14, 37] (by decide))
  have Z6391 := (m.outerC [19, 37] (by decide))
  have Z6402 := (m.outerC [21, 22] (by decide))
  have Z6408 := (m.outerC [21, 37] (by decide))
  have Z6415 := (m.outerC [21, 55] (by decide))
  have Z6423 := (m.outerC [22, 35] (by decide))
  have Z6424 := (m.outerC [22, 37] (by decide))
  have Z6431 := (m.outerC [22, 55] (by decide))
  have Z6434 := (m.outerC [22, 62] (by decide))
  have Z6439 := (m.outerC [25, 37] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6453 := (m.outerC [26, 37] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6466 := (m.outerC [28, 37] (by decide))
  have Z6478 := (m.outerC [31, 37] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6489 := (m.outerC [35, 37] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
  have Z6503 := (m.outerC [37, 47] (by decide))
  have Z6504 := (m.outerC [37, 49] (by decide))
  have Z6506 := (m.outerC [37, 55] (by decide))
  have Z6507 := (m.outerC [37, 59] (by decide))
  have Z6508 := (m.outerC [37, 61] (by decide))
  have Z6509 := (m.outerC [37, 62] (by decide))
  have Z6549 := (m.outerC [55, 59] (by decide))
  intro h3 h5 h9 h38 h45 h53 h57 h73 h81 h103 h109 h115 h117 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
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
  have u102 := (R u103 (R u101 Z1908 101) 103)
  have u69 := (R u103 (R u101 Z1916 101) 103)
  have u39 := (R u103 Z1977 103)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u51 := (R u115 Z2575 115)
  have u33 := Z3893
  have u97 := Z3894
  have u66 := (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6268 u2 2) u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)
  have u50 := (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6504 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u114 114) u117 117) u121 121)
  have u165 := (R (R (R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u38 38) u39 39) u45 45) u53 53)
  have u193 := (R u165 Z3661 165)
  have u195 := (R u165 Z3663 165)
  have u198 := (R u165 Z3665 165)
  have u199 := (R u165 Z3666 165)
  have u201 := (R u165 Z3668 165)
  have u202 := (R u201 Z3756 201)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3887 u194 194)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3446 u200 200)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3524 u202 202)
  have u153 := (R Z3557 u197 197)
  have u163 := (R Z3644 u196 196)
  have u168 := (R Z3689 u194 194)
  have u169 := (R Z3701 u197 197)
  have u174 := (R Z3742 u194 194)
  have u175 := (R Z3752 u196 196)
  have good : Claims4 f s18829 := ⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z1206,(R u41 Z2120 41),Z3228⟩,⟨Z384,Z1413,Z2266,Z3433⟩,⟨Z679,Z1535,(R u115 (R u113 Z2604 113) 115),Z3863⟩,⟨Z827,Z1666,Z2946,Z827⟩⟩,⟨⟨(R u3 (R u1 Z101 1) 3),Z1229,(R u41 Z2171 41),Z3275⟩,⟨(R u66 Z496 66),Z1429,Z2388,Z3536⟩,⟨Z758,Z1573,Z2647,(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R u103 Z1815 103),Z3009,(R (R (R Z958 u17 17) u51 51) u147 147)⟩⟩,⟨⟨(R u66 Z178 66),Z1245,(R u105 Z2211 105),Z3297⟩,⟨(R u3 Z532 3),Z1451,(R Z2431 u109 109),Z3653⟩,⟨Z787,Z1601,(R (R (R Z2781 u102 102) u114 114) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨Z1038,Z1889,Z3074,Z1038⟩⟩,⟨⟨(R u3 Z306 3),Z1358,Z2240,Z3331⟩,⟨Z597,Z1503,Z2485,Z3764⟩,⟨Z809,Z1618,(R u103 Z2833 103),Z809⟩,⟨Z1147,(R (R (R Z2053 u38 38) u39 39) u168 168),(R (R (R Z3157 u109 109) u117 117) u121 121),Z1147⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1210,(R u41 Z2124 41),Z3263⟩,⟨Z400,Z1417,Z2329,Z3439⟩,⟨Z719,Z1552,(R u115 (R u113 Z2616 113) 115),Z3881⟩,⟨(R u50 Z896 50),Z1673,(R u50 Z2960 50),(R u50 Z896 50)⟩⟩,⟨⟨(R u3 Z113 3),Z1233,(R u41 Z2181 41),Z3280⟩,⟨Z501,Z1433,(R (R (R Z2403 u39 39) u45 45) u175 175),Z3564⟩,⟨Z774,Z1578,(R u115 Z2661 115),(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6354 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨(R (R Z983 u67 67) u81 81),Z1837,(R u115 Z3030 115),(R (R Z983 u67 67) u81 81)⟩⟩,⟨⟨(R u66 Z182 66),Z1251,Z2228,Z3301⟩,⟨Z557,Z1455,Z2457,Z3708⟩,⟨Z791,Z1605,Z2796,(R (R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1042,(R u103 (R u101 Z2007 101) 103),Z3078,Z1042⟩⟩,⟨⟨(R u103 Z336 103),Z1382,Z2254,Z3339⟩,⟨Z614,Z1514,(R u50 (R u49 Z2524 49) 50),Z3826⟩,⟨Z813,Z1646,Z2862,Z813⟩,⟨Z1174,(R u103 Z2063 103),Z3190,Z1174⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1214,Z2143,Z3267⟩,⟨Z404,Z1421,(R (R (R Z2351 u38 38) u45 45) u174 174),Z3465⟩,⟨Z723,Z1559,(R u50 Z2639 50),(R (R Z5459 u38 38) u102 102)⟩,⟨(R u66 Z923 66),Z1677,Z2988,(R u66 Z923 66)⟩⟩,⟨⟨(R u3 Z148 3),Z1237,(R u41 Z2186 41),Z3284⟩,⟨Z512,Z1443,Z2414,Z3578⟩,⟨Z779,Z1582,Z2671,(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6408 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨Z1012,Z1861,Z3035,Z1012⟩⟩,⟨⟨Z261,Z1281,Z2232,Z3305⟩,⟨(R (R Z564 u67 67) u73 73),Z1459,Z2461,Z3721⟩,⟨Z795,Z1610,(R u115 (R u103 Z2819 103) 115),(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6503 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R u103 (R u101 Z2018 101) 103),Z3100,(R (R (R Z1091 u69 69) u81 81) u117 117)⟩⟩,⟨⟨Z374,Z1391,Z2258,Z3347⟩,⟨Z618,Z1519,(R u50 (R u49 Z2528 49) 50),Z3830⟩,⟨Z817,Z1650,Z2866,Z817⟩,⟨Z1197,Z2073,Z3201,Z1197⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z1219,(R u105 Z2149 105),Z3271⟩,⟨Z472,Z1425,Z2371,Z3510⟩,⟨Z749,Z1563,(R u50 Z2643 50),(R (R Z5698 u38 38) u102 102)⟩,⟨Z941,(R (R (R Z1778 u97 97) u102 102) u114 114),(R (R Z2997 u114 114) u121 121),Z941⟩⟩,⟨⟨Z158,Z1241,(R u105 Z2200 105),Z3293⟩,⟨(R u3 Z521 3),Z1447,Z2418,Z3618⟩,⟨Z783,Z1591,Z2734,(R (R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1026,Z1885,(R u115 Z3045 115),Z1026⟩⟩,⟨⟨Z287,Z1307,Z2236,Z3309⟩,⟨Z588,Z1463,Z2481,Z3760⟩,⟨Z805,Z1614,(R u103 Z2823 103),(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6509 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨Z1106,Z2047,Z3104,Z1106⟩⟩,⟨⟨Z378,Z1409,Z2262,Z3395⟩,⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z1531,(R u50 (R u49 Z2532 49) 50),Z3859⟩,⟨Z821,Z1660,Z2889,Z821⟩,⟨Z1202,(R u105 Z2101 105),Z3207,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1207,(R u41 Z2121 41),Z3231⟩,⟨Z385,Z1414,Z2268,Z3434⟩,⟨Z680,Z1536,(R u115 (R u113 Z2605 113) 115),Z3864⟩,⟨Z829,Z1668,(R u50 Z2957 50),Z829⟩⟩,⟨⟨(R u3 (R u1 Z102 1) 3),Z1230,(R u41 Z2172 41),Z3277⟩,⟨Z498,Z1430,Z2389,Z3539⟩,⟨Z764,Z1575,Z2648,(R (R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(R u115 Z969 115),(R u115 (R u103 Z1816 103) 115),Z3018,(R u115 Z969 115)⟩⟩,⟨⟨(R u66 Z179 66),Z1246,(R u105 Z2212 105),Z3298⟩,⟨Z544,Z1452,Z2435,Z3654⟩,⟨Z788,Z1602,(R (R (R Z2783 u102 102) u114 114) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1039,(R u103 (R u101 Z2004 101) 103),Z3075,Z1039⟩⟩,⟨⟨Z308,Z1359,Z2241,Z3333⟩,⟨Z610,Z1510,Z2486,Z3776⟩,⟨Z810,Z1619,Z2840,Z810⟩,⟨Z1169,(R (R (R Z2054 u38 38) u39 39) u168 168),Z3158,Z1169⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z1211,(R u41 Z2125 41),Z3264⟩,⟨Z401,Z1418,Z2341,Z3460⟩,⟨Z720,Z1556,(R u115 (R u113 Z2617 113) 115),(R (R Z5038 u38 38) u102 102)⟩,⟨(R u50 Z898 50),Z1674,(R u50 Z2961 50),(R u50 Z898 50)⟩⟩,⟨⟨Z141,Z1234,(R u41 Z2182 41),Z3281⟩,⟨(R u66 Z502 66),Z1440,(R (R (R Z2406 u39 39) u45 45) u175 175),Z3572⟩,⟨Z775,Z1579,(R u115 Z2662 115),(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6373 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨Z989,Z1858,Z3031,Z989⟩⟩,⟨⟨(R u66 Z183 66),Z1254,Z2229,Z3302⟩,⟨(R (R Z559 u67 67) u73 73),Z1456,Z2458,Z3712⟩,⟨Z792,Z1606,(R (R (R (R Z2808 u39 39) u51 51) u53 53) u183 183),(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨Z1044,(R u103 (R u101 Z2014 101) 103),Z3096,Z1044⟩⟩,⟨⟨(R u103 Z346 103),Z1385,Z2255,Z3340⟩,⟨Z615,Z1515,(R u50 (R u49 Z2525 49) 50),Z3827⟩,⟨Z814,Z1647,Z2863,Z814⟩,⟨Z1182,(R u103 Z2064 103),Z3192,Z1182⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),Z1216,(R u105 Z2144 105),Z3268⟩,⟨Z405,Z1422,(R (R (R Z2354 u38 38) u45 45) u174 174),Z3467⟩,⟨Z724,Z1560,(R u50 Z2640 50),(R (R Z5473 u38 38) u102 102)⟩,⟨(R u66 Z926 66),Z1731,Z2991,(R u66 Z926 66)⟩⟩,⟨⟨(R u3 Z149 3),Z1238,Z2195,(R Z3287 u192 192)⟩,⟨(R u3 Z517 3),Z1444,Z2415,Z3614⟩,⟨Z780,Z1588,Z2672,(R (R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1013,Z1862,(R u115 Z3042 115),Z1013⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R (R Z1304 u73 73) u81 81) u121 121),Z2233,Z3306⟩,⟨Z565,Z1460,Z2474,Z3722⟩,⟨Z796,Z1611,(R u115 Z2820 115),(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R u103 (R u101 Z2019 101) 103),Z3101,(R (R (R Z1093 u69 69) u81 81) u117 117)⟩⟩,⟨⟨Z375,Z1392,Z2259,Z3349⟩,⟨Z621,Z1520,(R u50 (R u49 Z2529 49) 50),Z3831⟩,⟨Z818,Z1651,Z2879,Z818⟩,⟨Z1199,Z2076,Z3202,Z1199⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z1220,(R u105 Z2151 105),Z3272⟩,⟨Z475,Z1426,(R (R Z2376 u102 102) u109 109),Z3512⟩,⟨Z753,Z1564,(R u50 Z2644 50),(R (R Z5751 u38 38) u102 102)⟩,⟨(R u3 Z942 3),Z1784,Z2999,(R u3 Z942 3)⟩⟩,⟨⟨Z159,Z1242,(R u105 Z2208 105),Z3294⟩,⟨Z522,Z1448,(R u103 Z2425 103),Z3619⟩,⟨Z784,Z1592,(R u50 Z2745 50),(R (R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1028,Z1886,Z3052,Z1028⟩⟩,⟨⟨(R u66 Z290 66),Z1333,Z2237,Z3310⟩,⟨Z589,Z1466,Z2482,Z3761⟩,⟨Z806,Z1615,(R u115 (R u103 Z2830 103) 115),(R (R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1132,Z2048,Z3135,Z1132⟩⟩,⟨⟨Z379,Z1410,Z2263,Z3397⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1532,(R u50 Z2548 50),Z3860⟩,⟨Z822,Z1662,Z2890,Z822⟩,⟨Z1203,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3210,Z1203⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1208,(R u41 Z2122 41),Z3258⟩,⟨Z387,Z1415,Z2274,Z3436⟩,⟨Z707,Z1546,(R u115 (R u113 Z2614 113) 115),Z3874⟩,⟨Z883,Z1669,Z2958,Z883⟩⟩,⟨⟨(R u3 (R u1 Z103 1) 3),Z1231,(R u41 Z2173 41),Z3278⟩,⟨(R u66 Z499 66),Z1431,Z2392,Z3540⟩,⟨Z772,Z1576,(R u115 Z2659 115),(R (R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(R u115 Z971 115),(R u115 Z1818 115),(R (R (R Z3020 u51 51) u57 57) u187 187),(R u115 Z971 115)⟩⟩,⟨⟨(R u66 Z180 66),Z1247,Z2221,Z3299⟩,⟨Z545,Z1453,Z2443,Z3656⟩,⟨Z789,Z1603,(R (R (R Z2785 u102 102) u114 114) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6466 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨Z1040,(R u103 (R u101 Z2005 101) 103),Z3076,Z1040⟩⟩,⟨⟨(R u3 Z317 3),Z1360,Z2242,Z3335⟩,⟨Z612,Z1511,Z2487,Z3780⟩,⟨Z811,Z1624,Z2848,Z811⟩,⟨Z1172,(R u103 Z2061 103),Z3184,Z1172⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z1212,(R u41 Z2126 41),Z3265⟩,⟨Z402,Z1419,Z2342,Z3463⟩,⟨Z721,Z1557,(R u115 Z2626 115),(R (R Z5139 u38 38) u102 102)⟩,⟨Z920,Z1675,Z2984,Z920⟩⟩,⟨⟨(R u3 Z146 3),Z1235,(R u41 Z2183 41),Z3282⟩,⟨(R u66 Z505 66),Z1441,(R (R (R Z2408 u39 39) u45 45) u175 175),Z3575⟩,⟨Z777,Z1580,(R u115 Z2663 115),(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨Z1010,Z1859,(R u115 Z3033 115),Z1010⟩⟩,⟨⟨Z184,Z1255,Z2230,Z3303⟩,⟨(R (R Z560 u67 67) u73 73),Z1457,Z2459,Z3716⟩,⟨Z793,Z1607,(R (R (R (R Z2813 u39 39) u51 51) u53 53) u183 183),(R (R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R u103 (R u101 Z2016 101) 103),Z3097,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1388,Z2256,Z3341⟩,⟨Z616,Z1516,(R u50 (R u49 Z2526 49) 50),Z3828⟩,⟨Z815,Z1648,Z2864,Z815⟩,⟨Z1191,(R u103 Z2065 103),Z3195,Z1191⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z1217,(R u105 Z2146 105),Z3269⟩,⟨Z459,Z1423,Z2367,Z3508⟩,⟨Z745,Z1561,(R u50 Z2641 50),(R (R Z5648 u38 38) u102 102)⟩,⟨(R (R Z931 u81 81) u114 114),(R u50 Z1745 50),(R (R Z2993 u114 114) u121 121),(R (R Z931 u81 81) u114 114)⟩⟩,⟨⟨(R u3 Z150 3),Z1239,(R u105 Z2197 105),Z3291⟩,⟨Z518,Z1445,(R u103 Z2416 103),Z3616⟩,⟨Z781,Z1589,Z2674,(R (R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1014,Z1863,(R u115 Z3043 115),Z1014⟩⟩,⟨⟨(R u66 Z284 66),(R (R (R Z1305 u73 73) u81 81) u121 121),Z2234,Z3307⟩,⟨Z586,Z1461,Z2479,Z3724⟩,⟨Z797,Z1612,(R u103 Z2821 103),(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6507 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u103 Z2028 103),Z3102,(R (R (R Z1094 u69 69) u81 81) u117 117)⟩⟩,⟨⟨Z376,Z1394,Z2260,Z3392⟩,⟨(R (R (R (R Z643 u5 5) u9 9) u45 45) u141 141),Z1523,(R u50 (R u49 Z2530 49) 50),Z3832⟩,⟨Z819,Z1656,Z2887,Z819⟩,⟨Z1200,(R Z2082 u102 102),Z3204,Z1200⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z1221,Z2169,Z3273⟩,⟨Z478,Z1427,(R (R Z2380 u102 102) u109 109),Z3514⟩,⟨Z755,Z1565,Z2645,(R (R Z5753 u38 38) u102 102)⟩,⟨(R u3 Z944 3),(R u3 Z1793 3),Z3005,(R u3 Z944 3)⟩⟩,⟨⟨Z160,Z1243,(R u105 Z2209 105),Z3295⟩,⟨(R u3 Z529 3),Z1449,(R u103 Z2426 103),Z3620⟩,⟨Z785,Z1599,(R u50 Z2747 50),(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6439 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨Z1036,Z1887,Z3056,Z1036⟩⟩,⟨⟨Z300,Z1354,Z2238,Z3313⟩,⟨Z590,Z1497,Z2483,Z3762⟩,⟨Z807,Z1616,(R u115 Z2831 115),Z807⟩,⟨Z1142,Z2049,(R (R (R Z3152 u109 109) u117 117) u121 121),Z1142⟩⟩,⟨⟨Z381,Z1411,Z2264,Z3399⟩,⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z1533,(R u115 (R u113 Z2602 113) 115),Z3861⟩,⟨Z823,Z1663,Z2891,Z823⟩,⟨Z1204,Z2117,Z3211,Z1204⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z1209,(R u41 Z2123 41),Z3262⟩,⟨Z393,Z1416,Z2275,Z3437⟩,⟨Z718,Z1548,(R u115 (R u113 Z2615 113) 115),Z3875⟩,⟨Z894,Z1670,Z2959,Z894⟩⟩,⟨⟨(R u3 (R u1 Z104 1) 3),Z1232,(R u41 Z2174 41),Z3279⟩,⟨(R u66 Z500 66),Z1432,Z2401,Z3542⟩,⟨Z773,Z1577,(R u115 Z2660 115),(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨(R u115 Z980 115),(R u115 (R u103 Z1827 103) 115),(R (R (R Z3021 u51 51) u57 57) u187 187),(R u115 Z980 115)⟩⟩,⟨⟨(R u66 Z181 66),Z1249,Z2223,Z3300⟩,⟨Z548,Z1454,Z2456,Z3658⟩,⟨Z790,Z1604,Z2787,(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨Z1041,(R u103 (R u101 Z2006 101) 103),Z3077,Z1041⟩⟩,⟨⟨(R u103 Z335 103),Z1381,Z2243,Z3337⟩,⟨Z613,Z1512,(R u50 (R u49 Z2523 49) 50),Z3782⟩,⟨Z812,Z1625,Z2861,Z812⟩,⟨Z1173,(R u103 Z2062 103),Z3189,Z1173⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1213,(R u41 Z2127 41),Z3266⟩,⟨Z403,Z1420,Z2345,Z3464⟩,⟨Z722,Z1558,Z2628,(R (R Z5444 u38 38) u102 102)⟩,⟨(R u66 Z921 66),Z1676,Z2985,(R u66 Z921 66)⟩⟩,⟨⟨(R u3 Z147 3),Z1236,(R u41 Z2185 41),Z3283⟩,⟨(R Z508 u73 73),Z1442,(R u103 Z2413 103),Z3577⟩,⟨Z778,Z1581,(R u115 Z2664 115),(R (R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1011,Z1860,(R u115 Z3034 115),Z1011⟩⟩,⟨⟨Z247,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z2231,Z3304⟩,⟨(R (R Z562 u67 67) u73 73),Z1458,Z2460,Z3719⟩,⟨Z794,Z1608,(R u115 Z2818 115),(R (R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1070,(R u103 (R u101 Z2017 101) 103),Z3099,Z1070⟩⟩,⟨⟨Z353,Z1389,Z2257,Z3345⟩,⟨Z617,Z1517,(R u50 (R u49 Z2527 49) 50),Z3829⟩,⟨Z816,Z1649,Z2865,Z816⟩,⟨Z1196,(R u103 Z2066 103),Z3196,Z1196⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z1218,(R u105 Z2147 105),Z3270⟩,⟨Z471,Z1424,Z2368,Z3509⟩,⟨Z746,Z1562,(R u50 Z2642 50),(R (R Z5649 u38 38) u102 102)⟩,⟨Z936,(R u66 Z1772 66),(R (R Z2996 u114 114) u121 121),Z936⟩⟩,⟨⟨(R u3 Z151 3),Z1240,(R u105 Z2199 105),Z3292⟩,⟨(R u3 Z520 3),Z1446,(R u103 Z2417 103),Z3617⟩,⟨Z782,Z1590,(R Z2680 u114 114),(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6424 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨Z1015,Z1884,Z3044,Z1015⟩⟩,⟨⟨(R u66 Z285 66),(R (R (R Z1306 u73 73) u81 81) u121 121),Z2235,Z3308⟩,⟨Z587,Z1462,Z2480,Z3758⟩,⟨Z804,Z1613,Z2822,(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6508 u5 5) u9 9) u17 17) u38 38) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121)⟩,⟨Z1095,Z2030,Z3103,Z1095⟩⟩,⟨⟨Z377,Z1408,Z2261,Z3394⟩,⟨Z647,Z1530,(R u50 (R u49 Z2531 49) 50),Z3858⟩,⟨Z820,Z1657,Z2888,Z820⟩,⟨Z1201,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57) u169 169),Z3206,Z1201⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z1228,Z2170,Z3274⟩,⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z1428,Z2382,Z3515⟩,⟨Z756,Z1572,Z2646,(R (R Z5754 u38 38) u102 102)⟩,⟨(R u3 Z953 3),(R (R (R (R Z1805 u33 33) u39 39) u51 51) u163 163),Z3006,(R u3 Z953 3)⟩⟩,⟨⟨Z161,Z1244,(R u105 Z2210 105),Z3296⟩,⟨(R u3 Z530 3),Z1450,(R u103 Z2428 103),Z3652⟩,⟨Z786,Z1600,Z2775,(R (R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z1037,Z1888,Z3073,Z1037⟩⟩,⟨⟨(R u3 Z305 3),Z1357,Z2239,Z3316⟩,⟨Z591,Z1498,Z2484,Z3763⟩,⟨Z808,Z1617,(R u115 (R u103 Z2832 103) 115),Z808⟩,⟨Z1146,Z2050,(R (R (R Z3156 u109 109) u117 117) u121 121),Z1146⟩⟩,⟨⟨Z382,Z1412,Z2265,Z3432⟩,⟨Z671,Z1534,(R u115 (R u113 Z2603 113) 115),Z3862⟩,⟨Z826,Z1664,Z2892,Z826⟩,⟨Z1205,(R u41 Z2118 41),Z3216,Z1205⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18829 ok18829)
