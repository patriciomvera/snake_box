import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s27997 : Store4 := (node (node (node (node (node (lf 7689) (lf 25950510765) (lf 58045141) (lf 34560400093)) (node (lf 11422415381) (lf 25952612009) (lf 8741146622267544) (lf 218385)) (node (lf 25543392918) (lf 34276212411) (lf 119463) (lf 211297)) (node (lf 48062119) (lf 8177095005538440) (lf 34557239985) (lf 66649164))) (node (node (lf 19149321) (lf 32397157033) (lf 24948295) (lf 17347437153)) (node (lf 22834711) (lf 6768137019150488) (lf 114271) (lf 216361)) (node (lf 13036175903) (lf 8949980942916766) (lf 15194165801) (lf 219505)) (node (lf 8174891678910600) (lf 24945231) (lf 34022484661) (lf 8174891678910600))) (node (node (lf 10346576397) (lf 15986880039) (lf 8670640305179798) (lf 34560930529)) (node (lf 5047131659991001096) (lf 8740166173) (lf 30123338910) (lf 217399)) (node (lf 25946308249) (lf 25952608929) (lf 16806894157) (lf 37787664)) (node (lf 14914708015) (lf 13040392777) (lf 66973367) (lf 14914708015))) (node (node (lf 4902734447180520460) (lf 7664849433) (lf 30255984329) (lf 213919)) (node (lf 4436797965) (lf 34006723245) (lf 9022690990071968) (lf 215373)) (node (lf 84517) (lf 20746823) (lf 34288819887) (lf 47749174)) (node (lf 8737021481) (lf 32271082128) (lf 8777846451450040) (lf 8737021481)))) (node (node (node (lf 11791) (lf 23802499729) (lf 58043077) (lf 9024756340350174)) (node (lf 28635904661) (lf 33468804777) (lf 13043542557) (lf 214297)) (node (lf 15281267228310) (lf 25954180767) (lf 126663) (lf 218465)) (node (lf 5334235587691431944) (lf 40525) (lf 9023792653377712) (lf 51278))) (node (node (lf 9808650761) (lf 8457467243092112) (lf 31239703) (lf 17346916961)) (node (lf 28904865431) (lf 17205419931314) (lf 17071128143) (lf 212269)) (node (lf 8732817937) (lf 17331151393) (lf 63296169) (lf 214393)) (node (lf 7931189803) (lf 29138503) (lf 126583) (lf 7931189803))) (node (node (lf 6316368399) (lf 25684176535) (lf 13042495001) (lf 34560918209)) (node (lf 24870464137) (lf 25953662621) (lf 6344487631432228896) (lf 215361)) (node (lf 30249665183) (lf 9020487664492704) (lf 14656248365) (lf 40933404)) (node (lf 5444222897855679502) (lf 13040392721) (lf 17345866297) (lf 5444222897855679502))) (node (node (lf 28097979017) (lf 8739121689) (lf 29181711001) (lf 222127)) (node (lf 29577265309) (lf 8740697655) (lf 27576901) (lf 215375)) (node (lf 24338846373) (lf 56201415) (lf 17343766065) (lf 50370624)) (node (lf 15183667759) (lf 109141) (lf 17078482491) (lf 15183667759)))) (node (node (node (lf 36375) (lf 32392961681) (lf 55937685) (lf 131713)) (node (lf 8139287) (lf 33470902965) (lf 12504570397) (lf 210207)) (node (lf 4437326353) (lf 34275686063) (lf 119401) (lf 214373)) (node (lf 5335924988247821320) (lf 21273101) (lf 16808995413) (lf 66649166))) (node (node (lf 27022144137) (lf 47802547) (lf 64860887) (lf 17346904641)) (node (lf 28770385047) (lf 8740173365) (lf 12773531167) (lf 210223)) (node (lf 13027783185) (lf 5769115597764845600) (lf 33483510473) (lf 221561)) (node (lf 31859235493) (lf 6020685853485730830) (lf 17076891191) (lf 31859235493))) (node (node (lf 20725263) (lf 94777) (lf 13042494025) (lf 34560402145)) (node (lf 7612490269928596) (lf 34006726317) (lf 6345578553125412896) (lf 222127)) (node (lf 25946307217) (lf 11428729413) (lf 66181804) (lf 44079144)) (node (lf 31993716911) (lf 15192072721) (lf 6777925770117435448) (lf 31993716911))) (node (node (lf 27963499144) (lf 16255314457) (lf 30255983257) (lf 214279)) (node (lf 5154301607972187150) (lf 17062723127) (lf 28625445) (lf 212309)) (node (lf 85543) (lf 5912387393181747208) (lf 6633810031209914416) (lf 40012)) (node (lf 15179471401) (lf 23374357) (lf 6849983639570143324) (lf 15179471401)))) (node (node (node (lf 6562313) (lf 25950509713) (lf 24949335) (lf 17347443265)) (node (lf 11691373079) (lf 25952604825) (lf 34016180893) (lf 220447)) (node (lf 8732818969) (lf 34275679903) (lf 16267921993) (lf 213361)) (node (lf 24874666633) (lf 24418829) (lf 16807938645) (lf 24874666633))) (node (node (lf 26887663753) (lf 32932983477) (lf 58568343) (lf 17343758913)) (node (lf 5047130009783248904) (lf 16793237045) (lf 30257557151) (lf 212277)) (node (lf 21650815633) (lf 25954185905) (lf 121453) (lf 210303)) (node (lf 31724755620) (lf 10892382737) (lf 65400535) (lf 31724755620))) (node (node (lf 6585328137) (lf 16255315509) (lf 11967697433) (lf 34559353537)) (node (lf 7926987291) (lf 25953655453) (lf 9022690991124688) (lf 216393)) (node (lf 30241272465) (lf 102597) (lf 15195741743) (lf 45652014)) (node (lf 6589012521) (lf 32405562001) (lf 6777925769845846072) (lf 6589012521))) (node (node (lf 76309) (lf 16255308313) (lf 33479307977) (lf 211217)) (node (lf 5155429569598860302) (lf 8470158879) (lf 6417214692226533412) (lf 210263)) (node (lf 14442023) (lf 28104298121) (lf 32408720049) (lf 51276)) (node (lf 15183667753) (lf 30714437) (lf 34023008989) (lf 15183667753))))) (node (node (node (node (lf 11785) (lf 23802501777) (lf 56994501) (lf 34021432029)) (node (lf 24334643861) (lf 25952611993) (lf 113245) (lf 220433)) (node (lf 29838360214) (lf 25954184879) (lf 126703) (lf 213345)) (node (lf 24473325735) (lf 8177644761352328) (lf 9023792654438608) (lf 55617614))) (node (node (lf 19157513) (lf 32392958609) (lf 31243863) (lf 17347437121)) (node (lf 24603603607) (lf 33738816187) (lf 13044067919) (lf 219433)) (node (lf 4436800017) (lf 98881) (lf 16267907625) (lf 221553)) (node (lf 8175441434724488) (lf 29139535) (lf 33484548789) (lf 8175441434724488))) (node (node (lf 8135183) (lf 5586648824694721558) (lf 111193) (lf 34560930497)) (node (lf 20574972553) (lf 16794286637) (lf 34149870750) (lf 219447)) (node (lf 30241275545) (lf 34544640673) (lf 15195216429) (lf 37788688)) (node (lf 14911036943) (lf 15187876425) (lf 34290380471) (lf 14911036943))) (node (node (lf 4902734447180520456) (lf 16255315497) (lf 33479307991) (lf 215971)) (node (lf 12498254357) (lf 34006723229) (lf 9022690721636512) (lf 216397)) (node (lf 13567808037) (lf 22843975) (lf 66969263) (lf 47750198)) (node (lf 6589010449) (lf 44629) (lf 9024343482937528) (lf 6589010449)))) (node (node (node (lf 19983) (lf 32392961705) (lf 64338645) (lf 9024756340350142)) (node (lf 28501422229) (lf 33468804761) (lf 16802691661) (lf 217369)) (node (lf 29846224534) (lf 34276212399) (lf 126631) (lf 220075)) (node (lf 5335924988247821348) (lf 21273157) (lf 9023792384942256) (lf 62971982))) (node (node (lf 22722978441) (lf 8457467243090064) (lf 6165082517614136342) (lf 17346916929)) (node (lf 24469123223) (lf 33604335803) (lf 13044063775) (lf 215341)) (node (lf 13027785233) (lf 5766898775895334944) (lf 65393353) (lf 215971)) (node (lf 8199099917) (lf 29146703) (lf 17077431895) (lf 8199099917))) (node (node (lf 10611335695) (lf 8668436978558102) (lf 16263720521) (lf 34560406257)) (node (lf 24872563337) (lf 34007775931) (lf 6345578553394901024) (lf 217409)) (node (lf 21650289297) (lf 9020487663444128) (lf 34020383405) (lf 40934428)) (node (lf 25547595430) (lf 15187876369) (lf 17345860153) (lf 25547595430))) (node (node (lf 28097987217) (lf 16257413685) (lf 33477209753) (lf 210183)) (node (lf 29577263764) (lf 8740697647) (lf 27576869) (lf 216399)) (node (lf 45174949) (lf 102985) (lf 6633810031209926736) (lf 50371648)) (node (lf 15179472401) (lf 24425045) (lf 34291971771) (lf 15179472401)))) (node (node (node (lf 36391) (lf 25950509737) (lf 64334485) (lf 17347443321)) (node (lf 11685081623) (lf 24877814425) (lf 16801634845) (lf 215327)) (node (lf 8732818973) (lf 25683648159) (lf 16270021221) (lf 216421)) (node (lf 5335924988247820296) (lf 24418885) (lf 16271067733) (lf 26864031816))) (node (node (lf 22588498057) (lf 5552520258781471780) (lf 56995479) (lf 17345864289)) (node (lf 78361) (lf 8740173341) (lf 17070599711) (lf 216367)) (node (lf 13036175897) (lf 5769115597763797024) (lf 33483510441) (lf 211325)) (node (lf 25279158948) (lf 107089) (lf 66974455) (lf 25279158948))) (node (node (lf 20733455) (lf 8739122741) (lf 16265818709) (lf 34560402113)) (node (lf 7612489329617032) (lf 25953659565) (lf 34553052881) (lf 211273)) (node (lf 30241274513) (lf 13576213061) (lf 122479) (lf 44080168)) (node (lf 16380783058598) (lf 32405562057) (lf 6777925770117427256) (lf 16380783058598))) (node (node (lf 27963506833) (lf 8739115545) (lf 33477208777) (lf 216327)) (node (lf 5155427507879029774) (lf 8740691487) (lf 30722629) (lf 214357)) (node (lf 7394316839) (lf 5912387942937561096) (lf 6633810031208865840) (lf 55617612)) (node (lf 15183667757) (lf 24422981) (lf 6849983639570143292) (lf 15183667757)))) (node (node (node (lf 10756617) (lf 32397157037) (lf 23375431) (lf 17347441265)) (node (lf 14433815) (lf 33470902953) (lf 34015128221) (lf 211241)) (node (lf 13027786265) (lf 6768549873409182) (lf 16267921961) (lf 215409)) (node (lf 24876765833) (lf 28613133) (lf 16807938613) (lf 24876765833))) (node (node (lf 6047408653) (lf 8597930794902676) (lf 64859847) (lf 34560932593)) (node (lf 5047131659991002132) (lf 8740170285) (lf 34284617375) (lf 214325)) (node (lf 25946308253) (lf 25954185889) (lf 16806894181) (lf 211867)) (node (lf 89647) (lf 15192072783) (lf 65400503) (lf 89647))) (node (node (lf 4901607445747996680) (lf 8739122729) (lf 16263719449) (lf 34559345345)) (node (lf 80413) (lf 34007775917) (lf 7931769028452512) (lf 218441)) (node (lf 30249665177) (lf 108741) (lf 17074789935) (lf 45653038)) (node (lf 8737021485) (lf 32271082184) (lf 9024343486091480) (lf 8737021485))) (node (node (lf 7121154581) (lf 25952612021) (lf 30255977113) (lf 213265)) (node (lf 25677872791) (lf 17062194735) (lf 122601) (lf 214359)) (node (lf 24607806119) (lf 31327621769) (lf 34557254353) (lf 62971980)) (node (lf 15179469329) (lf 22317589) (lf 34023008957) (lf 15179469329))))) (node (node (node (node (lf 19977) (lf 32392961709) (lf 64336597) (lf 9024618093459644)) (node (lf 28629611157) (lf 33470902967) (lf 13043542605) (lf 211225)) (node (lf 15281267228310) (lf 25954184863) (lf 122567) (lf 215393)) (node (lf 86569) (lf 8177645701663880) (lf 9023792654438576) (lf 56142926))) (node (node (lf 5509489161) (lf 32397157009) (lf 24948247) (lf 17347428929)) (node (lf 28898570903) (lf 33738290867) (lf 17071128151) (lf 220457)) (node (lf 8732817945) (lf 8740692513) (lf 65397481) (lf 211321)) (node (lf 8175442375036040) (lf 21274127) (lf 34021419701) (lf 8175442375036040))) (node (node (lf 12329487) (lf 5588619561984091174) (lf 13042495049) (lf 34560926433)) (node (lf 24872563351) (lf 16794286621) (lf 115297) (lf 211265)) (node (lf 25946308241) (lf 9020487664496816) (lf 16805841485) (lf 39884824)) (node (lf 14914706983) (lf 10891858449) (lf 64859831) (lf 14914706983))) (node (node (lf 4902734447180519432) (lf 16255315481) (lf 30255984281) (lf 218023)) (node (lf 25274956436) (lf 34006719133) (lf 28627557) (lf 218445)) (node (lf 13569905189) (lf 22847047) (lf 34154340014) (lf 48797754)) (node (lf 15179472425) (lf 110293) (lf 9024343214502072) (lf 15179472425)))) (node (node (node (lf 36367) (lf 25950510737) (lf 58043029) (lf 9024756340341950)) (node (lf 28501424277) (lf 25952610985) (lf 13043538461) (lf 218393)) (node (lf 82465) (lf 34276212383) (lf 102055) (lf 221537)) (node (lf 5335924437551695880) (lf 24420941) (lf 125557) (lf 65073230))) (node (node (lf 27017945737) (lf 7933291059) (lf 58569431) (lf 17346912865)) (node (lf 28764090519) (lf 33603810994) (lf 17071128095) (lf 216365)) (node (lf 13036175901) (lf 5769115597764849712) (lf 65393321) (lf 217465)) (node (lf 5408122769615898636) (lf 24944143) (lf 17077431863) (lf 5408122769615898636))) (node (node (lf 10615529999) (lf 8668024526163094) (lf 11968221721) (lf 34560406241)) (node (lf 6484940155332744) (lf 25416264349) (lf 6345578553394896928) (lf 219457)) (node (lf 25946307225) (lf 9020487395008672) (lf 66183405) (lf 41457694)) (node (lf 16380783058598) (lf 13040390673) (lf 17345851961) (lf 16380783058598))) (node (node (lf 23664337544) (lf 7664325145) (lf 30255983305) (lf 211867)) (node (lf 15143559838356) (lf 8740695599) (lf 30726757) (lf 218447)) (node (lf 47272101) (lf 5912387943877872708) (lf 6633810031209926704) (lf 52467784)) (node (lf 8737020457) (lf 23374405) (lf 66713851) (lf 8737020457)))) (node (node (node (lf 9223120956693512) (lf 23801975441) (lf 8600134121523348) (lf 17347443313)) (node (lf 14430743) (lf 33468803753) (lf 34016180949) (lf 217375)) (node (lf 13027786269) (lf 34275684015) (lf 15194180169) (lf 219493)) (node (lf 23800925833) (lf 20220429) (lf 16271067701) (lf 23800925833))) (node (node (lf 26883465353) (lf 5552520258781464596) (lf 58568391) (lf 17345864257)) (node (lf 7659074069) (lf 16794286651) (lf 17070595615) (lf 219439)) (node (lf 13036175889) (lf 5769115597495361568) (lf 32407655081) (lf 212349)) (node (lf 31721609892) (lf 13040393801) (lf 34290921175) (lf 31721609892))) (node (node (lf 10615537167) (lf 7664855593) (lf 13042493977) (lf 34560393921)) (node (lf 7612490269928584) (lf 25953659549) (lf 34553051857) (lf 213321)) (node (lf 30249665181) (lf 13578310213) (lf 17075330639) (lf 45127724)) (node (lf 31993716390) (lf 30253879953) (lf 6777679273082794040) (lf 31993716390))) (node (node (lf 14317315498632) (lf 16257413673) (lf 29181186713) (lf 218375)) (node (lf 5155429569598862358) (lf 17062723119) (lf 30722597) (lf 217429)) (node (lf 12341799) (lf 5912387943877872648) (lf 6633810030940430384) (lf 56142924)) (node (lf 15179471377) (lf 30718549) (lf 6849983638762731580) (lf 15179471377)))) (node (node (node (lf 19145225) (lf 32392960657) (lf 31240791) (lf 17347441249)) (node (lf 22822423) (lf 33470902937) (lf 33881701076) (lf 213289)) (node (lf 8732818961) (lf 8950050334530718) (lf 14119375401) (lf 216433)) (node (lf 6486041818646664) (lf 5984586550283110412) (lf 15729994293) (lf 6486041818646664))) (node (node (lf 10342375949) (lf 8597930794895508) (lf 56462999) (lf 34560932577)) (node (lf 5047131659050690568) (lf 8740170269) (lf 34284088991) (lf 210231)) (node (lf 30241275549) (lf 34544647865) (lf 15195228749) (lf 215423)) (node (lf 8468586023) (lf 13040393745) (lf 33485074103) (lf 8468586023))) (node (node (lf 4902733345654839304) (lf 8739122713) (lf 16265818697) (lf 34557248193)) (node (lf 3899402765) (lf 34007775901) (lf 9022690991124640) (lf 221513)) (node (lf 30249665169) (lf 101959) (lf 66970351) (lf 47224884)) (node (lf 6589012497) (lf 30119661712) (lf 9024343486091448) (lf 6589012497))) (node (node (lf 11416121877) (lf 24878344873) (lf 33479307929) (lf 215313)) (node (lf 29980705439) (lf 17062190623) (lf 126697) (lf 217431)) (node (lf 45961895) (lf 8177645701663940) (lf 34557254321) (lf 65073228)) (node (lf 15183667729) (lf 30714389) (lf 34023004893) (lf 15183667729))))) (node (node (node (node (lf 36361) (lf 25950510761) (lf 56994453) (lf 6886012573489609790)) (node (lf 28635902613) (lf 24878338713) (lf 16802691669) (lf 213273)) (node (lf 29846225055) (lf 34276212407) (lf 122535) (lf 217441)) (node (lf 7663276583) (lf 8177645701662856) (lf 8495820645179568) (lf 58769486))) (node (node (lf 9804456457) (lf 8457467243092136) (lf 31239751) (lf 17346916977)) (node (lf 28904862359) (lf 25550747314) (lf 13044067871) (lf 211245)) (node (lf 13027785241) (lf 17331155489) (lf 63296201) (lf 213369)) (node (lf 8175442375035016) (lf 24944199) (lf 33887201460) (lf 8175442375035016))) (node (node (lf 20718095) (lf 5588619561984085014) (lf 16265818711) (lf 34560926401)) (node (lf 24870465161) (lf 16793233949) (lf 6345578553394901072) (lf 213313)) (node (lf 30241275537) (lf 9020487664496800) (lf 16805841453) (lf 39885848)) (node (lf 5442533085787212814) (lf 15192072781) (lf 17345867321) (lf 5442533085787212814))) (node (node (lf 23798817417) (lf 8739121705) (lf 33477209801) (lf 220075)) (node (lf 29569923732) (lf 97855) (lf 30724709) (lf 210255)) (node (lf 13569907237) (lf 56464071) (lf 123505) (lf 48798778)) (node (lf 8737021457) (lf 109780) (lf 128635) (lf 8737021457)))) (node (node (node (lf 19991) (lf 32397157039) (lf 64334533) (lf 9024755801373886)) (node (lf 77335) (lf 25952610969) (lf 16801638989) (lf 220441)) (node (lf 4437326361) (lf 34275686071) (lf 16936996015270) (lf 212325)) (node (lf 5335924987307509768) (lf 28615245) (lf 16808995429) (lf 66123854))) (node (node (lf 27022140041) (lf 25146780339) (lf 56995527) (lf 17346912833)) (node (lf 28770381975) (lf 96829) (lf 17070599759) (lf 219437)) (node (lf 8732815889) (lf 5769115597764849696) (lf 61182633) (lf 219513)) (node (lf 5408123594653059084) (lf 29138447) (lf 16271584823) (lf 5408123594653059084))) (node (node (lf 12336655) (lf 8668436978551958) (lf 16263720473) (lf 34560406209)) (node (lf 7610840062175368) (lf 25416260253) (lf 6345578553393848352) (lf 220481)) (node (lf 30241274521) (lf 100933) (lf 63036076) (lf 41458718)) (node (lf 31990046374) (lf 15187874321) (lf 6777925770117435480) (lf 31990046374))) (node (node (lf 27959304840) (lf 16255314473) (lf 33479307989) (lf 213255)) (node (lf 81439) (lf 8740695583) (lf 28625477) (lf 221519)) (node (lf 47274149) (lf 5911824443228325896) (lf 6633282059200667696) (lf 52468808)) (node (lf 6588486161) (lf 30716501) (lf 66188986) (lf 6588486161)))) (node (node (node (lf 70153) (lf 32392960681) (lf 110167) (lf 17347443297)) (node (lf 22819351) (lf 33468803737) (lf 30257031837) (lf 218399)) (node (lf 4437324305) (lf 34275683999) (lf 15194180137) (lf 211313)) (node (lf 24874667657) (lf 28621389) (lf 16271059509) (lf 24874667657))) (node (node (lf 26887659657) (lf 32930883237) (lf 64863959) (lf 17345856065)) (node (lf 5046004109876406280) (lf 8202775069) (lf 34284617431) (lf 220463)) (node (lf 21650815641) (lf 34544647869) (lf 33481396905) (lf 213919)) (node (lf 31724757165) (lf 15187877449) (lf 34290921143) (lf 31724757165))) (node (node (lf 74257) (lf 7664855577) (lf 16263719497) (lf 34559353569)) (node (lf 7612490269927560) (lf 34007775925) (lf 34553045665) (lf 214345)) (node (lf 25946305169) (lf 13578312261) (lf 17075330607) (lf 45128748)) (node (lf 90673) (lf 32401363601) (lf 6777925770114281528) (lf 90673))) (node (node (lf 14317315498632) (lf 16257413657) (lf 33477208729) (lf 220423)) (node (lf 5155429569598862350) (lf 17062723103) (lf 26511909) (lf 218453)) (node (lf 14438951) (lf 5912387943877871624) (lf 34557255345) (lf 58769484)) (node (lf 8737018385) (lf 24422933) (lf 34023009005) (lf 8737018385)))) (node (node (node (lf 10760713) (lf 25950507665) (lf 23375383) (lf 17347441217)) (node (lf 11691376151) (lf 33468797593) (lf 33880909980) (lf 214313)) (node (lf 13027786257) (lf 8950050333482142) (lf 16270021161) (lf 218023)) (node (lf 8175442375036068) (lf 21274183) (lf 34022484693) (lf 8175442375036068))) (node (node (lf 10346570253) (lf 93751) (lf 64859799) (lf 34560930545)) (node (lf 5047131659991002120) (lf 16794286645) (lf 34150137558) (lf 214327)) (node (lf 21650813585) (lf 34544646841) (lf 15195228717) (lf 221567)) (node (lf 14911036967) (lf 15187877393) (lf 66973399) (lf 14911036967))) (node (node (lf 4902734445166467080) (lf 16257413687) (lf 16265818649) (lf 9059872261923008)) (node (lf 8194897421) (lf 25414687389) (lf 9022690991120544) (lf 212301)) (node (lf 7894515137984664) (lf 11697689159) (lf 63299247) (lf 47225908)) (node (lf 15179472429) (lf 32267145360) (lf 9024343486083256) (lf 15179472429))) (node (node (lf 11422413333) (lf 33468804789) (lf 33477202585) (lf 216337)) (node (lf 29980704407) (lf 25954186935) (lf 119495) (lf 218455)) (node (lf 48059047) (lf 7614145052117128) (lf 34557252273) (lf 66123852)) (node (lf 23802501801) (lf 6128983214411515924) (lf 34023004861) (lf 23802501801))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3078c121878bdd37cc85637c899537fcdfe2154e732528e722674f873e180c9384c8463858e122675137215899e37cd13637c522709092262675067215906607c4e7b2158c0e39e8df5417c09a0f587624178ae549fcf4205f512712391262eb527b3958e0a26852773d2899149cc3223eb86e949bcc6e2eb526b1b992671c586e9434ca8224590d148ad22a1d851b346c86e9498ca2a1b186d904fc5de04f81f1497caea4358659496c412036507f267907e1994d7b2ac8f2e336c9ca2b8448b158845a1968d8a3368d7a1218852122525736686653e6cf9a0d74f9317682e60f083123e48655494cf8e05f520315e80f6480524f2d7924b2eb89ce2e9523f28d923d491d0e62b552432b589da2e7523f2ca84de2ec523b2fa918e3815207481817948dc08a031523304b84da00f817d48bc08e00e87621ba922b3738e763694dbb211898d334ccd236e4e2738f8e253dac0ca371cf6a3444ccb1ce8cca371522744e81f1488ce06268521f0058319486c52a2ee521700081f1484c5ae1a6520f1b186e5480c46a4808175482ca7e3cc40eb0ae843e03a520711a920335c8d0d47fccba1a54db338f8db1398ce6205f8cd234751fb02380c547dc25e05f4d1b3858d1947ccc462aa8ae547bc3d602480c547ac6be1d291e71ba89d21b751e30ba91df0b1831946ec73a46e8da93f4cfd236c51db139817d475cfae0c9517f00a917e3694e532cd9195331ca2a1a9878629e8aea38d8cc636b8e521b6884e2eb51d32d89071473c1f2348cd220d751cb27a8f79471c03e4718325447cae634080c53e5d11e0e44f8f3e38d1139acbea3e58669330ccc21578e6a2fa51c73cf816d466c9f24668f793e5cf9639a51c31ce91bf33d91bb39b8dbd44cd1322fa51972ba89f24658e3134fd04634f51b71b891b34128ae546bcc2227151ab3f58321469ce3e35051a329d8b36467c32627c919b34e919739b8e1d464cc9a24c89c544cd13239a518f39b8e69462c6a63dd505f4178dcd335ccd600a51870218ff707c8ff6031507341c848d35fcd7e07c4e7b3958e79460d17a0c8517f39d8cd545ecd46333c02a3338ce945dcf6e032419b066880e06a51732eb916f211899d201c8061c0516b14a82d20d351673968e3a2b951632898f11457d1162ec515b1178ecd455c92e27151531118349453ccc6344511327d839d416d112416514b3e9899d451c53e06951432cf88293efcfbe2ec513f3308a76446ce1e27c4d234468d2144ecd2244dce76380513339b8e3144bc88e267512b4078e2d449ce4a448ce7635e511f3588d35446ce763534d7735d8e563554d2f3338d2d378ccc237887fd445ccd23985113235910f23b87cd442c53e06a510741386d9440d00a19750ff2ec90fb42b89a143dd0e62ba41db16e81d943ccd1a3858e5d340cd023858e4135fcd263958d7d43bccce34050eb3918ae5439d07638d50e34078d09437cc6e2ec50db2b990d738e8d95434c9a22ba90cf3838e3b38f8e39432c5120bf8a5a0d150c72298c6626887ea2ec4d673328d65358ce763584e7f3348e7d430cc6e179866542cd0b226750bf1838c1d42ec9122ec87fe42dce4e39b8de142ccbae42bd07638250ab23088da1f3509f4278d21429c8d223a87cd0c1c30628750a32ba8e473348e45427ce76392509b1ad86fd425c5a611e50931478eb9423c6fe27f870d422cd2e1958cce366508723288e21f350831fe8bb141fcd9a41ece1638450773958e5141cc666401d00635e506f147906b06b886606650673498e5637d505b0439059418cd62417ce7638b505b14b81ad415c2ee04a831e05e8f3f3cf8d41414c6aa1e78a2a1bb904f2ba904b36b90473958e35410c5c62d08c0940fc4420d2503b182849d40dc53206a5033297902f1c0870a20186b540acc9225b89b9175c5d60d4838d409c5be0d95023235853a06a4cff33f8e3e365501f39d8d21406c8de23187cd405c8ce23987cd404c02a02d8ff33fc8cd5403c13e17781f2199900b348900739d8d89400cb662958bc53ffc46a3638d7339b8d713fec0c61d88cf239d8dcd3fdcd223fcce7633c4fef2d18cb62378bbd3fac0ba3db86e93f9c0b61d280c93f8c2aa0764fdf251877a3f6c99e3e180c53cecf3a1f34fd73508fd338f8e593f3c3f22b64fcb0d78cf6354ce6e3544fc737c88553f0c2fe0d24fbf3e38e513eec8563928e7637c4fb70bf83453ecc01e001831d3ebcd463eace1636d4e7339c8c0d3e9ccd23864c772ae8c762c14fa338f8cfd3e7ca522af84162c34f9b3548f9739b8d8d3e4cd3e3e3ce563644f8b03189a23e1ccfe38f8e0d3e0c9961d089a13dfcca22714f7b0c5800a0c94f770318f6e1b84f730318f6f36b8f6b3958cf93d9ca4e1be4f630c68f5f33e8f5b3958d3d39cce0239d8e71356ccca3564f572658f533448e563824f4f1bb8f4b3828f473958dad3cecb263ce4f4336c8f3f38f8d153cec7ca3cdc7123b94f330f98adb2ba87462b64f2f0f48f2b2ac8ae5) (ReplayFast.packedGroup 6 0x1e390d1417c77e4174cc72258cc5415c03e415433b22d833942dcb6a4c74f9312d8f9135ec3d235e4fef09090c1175c3b6175446f146846d3e1c51e4c94bdb05392fd082c2820824b2f1488fed0cecb2e138833a42d8bb10e6c6060e6416b05a8bb119fc612080467b23481a915bcf86268455b10f80d9154c86621e87050d0cdc603140ef03b83424eb8442294834a283929e0368cb21ee8b110d0cf063b780ee11093ca14c850214681164a98e8e294846203687ba1548b162c48a0e2ae83420b082de0d88a960728bda156856d154cf0614685021188a5214c8e8e4a981161108c8e329867a19f8bda24e855207593ce0b0856d4f3c3420d98a0e2a88b0d4f2cf063b780ee1108a521f380da0d3834a1ee82c20bf8a0e2c492a62c38c8e3298bda2a8893a0b4836211881d2156811a41a8e8e15bc4ca22b928e3af8ece3a58b2604a804203f856e4814de71ff873a4f28de54ebc5364a74daf32c8bc90cecb2e03f87fd03bcf060ce8f1603b8ede3c38e8e46e88a24a38e861a88ee21aa804209884262428a7a1bb8dae3958dc2382873a268807a3088c663a5929e16c93ad4f0d27a1bb504736b90462b54c034f08ad52a1c2ce481433b3c58f0603b8a8614c906a0ce8c021a891bb3b78a2a4a34c031098c020d3433b3c180ee2a1853241a8a2228086a2109833a300c2d204685b21a6836e0748c022a64a871f18f091a8cede3c388a23b78ee23c38eae3a1803a1a8890a2a1807e46e86ed4f2ce5637053c73ab83ea3a153c33908faa1bb40ef10f87b603b4e1f1108a5240f8cba3874e2738989f149ed27a36b53bf3278b4d4eec2ee12a83214edc2ee13183214eccc221a541ef34a81ed2a0ca822ba53af14d86994eac1223478d3205f800207953a710382fa0d253a308b808605f8dc602e539f0838206182815d3dacf6a05f539b1e4808625380ba1cc89914e5c07a0325393186820d4e3c2d2045538b0c98fae1bb4db729d8ae933ac3223518e1633a8db600a883e1ba53874188391339ce3e3398029440d10207c4f57224894e3d5817d4e0c302287537f05f88522eb537b252899d4ddcc962d353730bb848d4dbc0020304fb715781d513ec4fa3ed4cff33f8669344cd123958cfa4d3536b060883e05b500b40286612dec5122de50e3438816d4d9c7b2039520f1b1920d499c12205f520f499920d26fc85a26f53630c880261ba535f0528282084535b02180c53fccff200a531725c829205493154d5c3224d4c0164d3c0c61c880b5386c0160c84d433838e1a38f8da23508d1e0c8801e05f534b031801205f53472948b154d0d15e347533f1e686e94cecb522204f7300880123dc86e94cdc5de461533325c827a26e532f25b89c14bfcb864bf446f109846d4cac53a32c8a4a2f153270a68106068421325e861a08453234068972220531f25b901a220531b29484420cf531718282114c4d01a2f1530f29288cf2338bc54bfc8ca4bf530b1e689914c1c60e140849d4c0c8c24bfc96e22052fb18b82114bdc8fa26e52f316c81d1082c60a05182094bbc48e40186594bac3d62ab8ae54b9d0ae2ec52e314e9299432c51643252df17884a619752db2a2892601e825200e878a1a992d747080c94b4cc7209a92cf2ba87360324fc739d8fc54b2c5ae11e52c725e863208452c3266883226852bf1bb92bb20d86e14adca5210b834d4accc8230752ab1bb800e1b6517745d86e94a0cabe2c450cb2dd8bc5387ca0e2c447d31118b1107ec1fa1f4446f0b4833d07ed28e4a584a207e929e2dc929a2f1885a21988ce2178e1e1c484a22ee8e8e13984ba1348ea64a9846e3af4e1f1288bba3a284e612e84d23a892a63ae846f0bf849a2d08a1e127845e11b92822af863a432833e08180ce01a41fb12884ee12f84d613a8e1e4a98aa62838aba2828abe28192aa3a88ee23a28eba3c08eb2053915230f80a6126849e3a0845e18e83ce4ac826e0a181fa3a48eee22089121de88a62348f8a3b652b33b88206250885a25c81aa3bb802e018877a09a8eda1b08ff94aac7123a98e8e3af8f223ad814e4548c3e126849e3a1845e18e92b2081885a25c81aa3c38062242879222992a94acc71209b828607e8e963c38882248879222988d24aacf8a3b7529f3be87123c64e1f12884ee12f84ea4a992b21ab87122e28b263a98e8e0bf8a1e45486ce3a18ede1e2803a28c88ae1bb8daa39b8e1e4aa83ae105842e3ad8eae022807e4a752b32e28b263a88ee23a282fe0538a1e1ae86ce21a8eda28c86aa22b91523a0808e1dc803a1bb8daa39b8e1e4aa83ae3dd821a08e92af0818e99454c05645452ab2c2833e29c82c227c52a73b187123b052a31e28a3a00d91be02f89e23d851bf1e2803a1ce91be02f529f28c88ae00e929e02f4f8b0f3808a09a803a3e2529f3db86ed36fce6e36f87394a6cb724a152973b487123b552932f188c623387b92decb7a2f1522f1b0922d4a3cef21c48f114a2cb7a4a1c8d62f147d31f487cd4a0caba)) (q (ReplayFast.packedGroup 6 0x3c80fa3a5816a37a82c21a080d60d5468331980da0d38e3e12892e505ace06393816a26841c32898de23758e323938e262ba931e2ec40ef3c18f0e3b8890a3c486ae3b780ee00b868201c806e3a98a3a1bb8daa3d18de233e8e0a03c86a23c587b629e8dbe37a82ca0b18ebe3ab8e2a3a581c22688c723b582ae10c80e538ac29616f81c91a8cf063c48ee21ab8f0e2428de203c8ea639b8dbe37a82c20b282c63af8eae0ed843a3a5836a0d981c22a585a64b4468303b802e3c18ede3c38ee22428f121ab87ce1a08f1646e8a7a1bb8daa3d18de236f8dea33e8e0a38d82c23e28e861a88e2a01e8ed63a5842645ac5b20d94f8b03c8f063b8890a0158e8e03e80fe3a58ebe0d58e3f08682a24f589a11a0c02e3c18ede3c38ee22428f121ab8a521a0806a3a187ba38f8a323c68b72235853e2f1932a3088ed63e28eb6446c416409cabe3e7c2fa0e74e3f1bb8daa3d1918e3e7873601e807e37a8e963ab82c210b836a0d98a9615785b23c78e3e3b546833c18a5200b8f0e3b8890a3c486ae01584463a390261bb86de28c89ca0088f1a2dc86824638de203c80fa03f8e963af852a39d8eae44682a2385511b3b8890a3b5826644689a2382914e05f81fa3258f1e1618be9446cc223188bba2d08f1d1a0cb723c18f0e34393e61a0817205e826608d84a23b58e9e32c8bc6219885a08150273c18f0e3b8890a3c486ae36a93ca378868303c80fa03f8e963af835707381ca171893903bcf063b78f0e3b8890a3c486ae03b8e8e01083563a98a3a1bb8daa3d18de233e8e3603c80fa03f8e963af83b63c587b629e8dea0b082c63ab93e216f8e860dc836607581ca38a8a9a3018ed61a084790edcea63c18f0e3b8890a3c486ae0e38e864f48dbe37a807e0b0911a3ab438f3a98f1239b8dea0b082c63ab85be10e83650d5cf063b780ee3a380423c38ee22428f121ab83563c587b646e8a7a1bb8daa3d18de237a8cfa38d80fa03f82c23a58ebe0e38e861a88e2a16f8ed610983650e3c0e20eb843e4f643573b78f0e3b8890a3c486ae29483563a187ba098838e28c89ca3c683b63788dbe03f807e3af93ce3ab43b70108cf63438daa1b7801a00880ba031817201f83ae03f8eae45a8ebd0e3c04224286ae1bb8daa3d18de23e780fa03f873601f8e963af8dea3ab82c210b90250d5ca520108ee22428f121ab8446036821a4f286ee1b78a32272801a00880263c693e63788dbe03e80fe3a58ebe09c82a245a852a3a78ed63ab834a0bf82fa3b18eb612e85de0ed817e345914e3598d920e3835619553e70868ee22428d0e381817205f89a203e8c223a582a207e53cb0868ee22428f121ab8daa3d18db23788e0a34580fa2688e9630882720a881fa4998e9d03bcf063b78f0e3b8890a3c486ae03b8ea628e80461bb8daa3d18de233e8e0a38d80f24f28f161ed8a7a37a8dbe0b282c63af8eae4f88e8638a807a3b58e223a553e303893df0eb84324f6caea4f5cc723b553cb3c18f123b886ae3c3890a37880f23a993ca3a193d237a8dbe0b082ca0b1807a3af8eae3a5911b16f81d644683714f4ca721cd8a8a2a48f1e3ab93a23b585b610d836d4f2cea63c48e6e37a82c20b18eae10e80da0da821a0ab8a964b4c9a23b58c623c74e6f3c48a722a28a923c78eae10e836e0da85c20b640ef3c18ede3c38ee22428f121ab87ce39b92d23c587b646e8a7a36f93ca3a1803a01e86ee3a58f4633e8e3638a8ed60a680ed4f2c0e2037842a0a58eae0208e954b4cf063c48ee21ab8f0e2428de23b78a524b48e861ee93ca28c89ca3c68dbe2dc88d614f929a01f8bc23258eae2d393cf10b91694f2c03a1bb8f4636c8e5a3e7873601f8dea3ab82c24ad84a214c8ed614f90de4a74f9f33e8cee29c8a8a2a48f9e3c78eae3ad842e0db808a16d80ba09a8ed54b4cf06294890a1ab84464b480da38382963a581023af85260d382d23ab8a920208cc939bcf121f38daa39b8f1646e92a939bce0636a8a524b48e8600e86ee28c8f1a2dc88d614f932a4a68ed63088e6d4b4ca524b484463b580da08689a23088c6e3c693af14f92994e8c26a0fb80c94e6d0161be532745381814c7c2c20eb84a20d352ff4058a6e1c152d30ab80ed446ca9624e4e770b4902539bc26a2684e5704581d538fcc622fa4e2b0fe92d1388c29a385c5aa07248770528205218c86221d870537fc03a43b8faa031801a1ba4dfb2328df705381a9372c60e25b8b863074da33688dc937bce1637f47ff38587fd1d8ce161d8473b3858739374ce3e3744ddf3958ddd376ce563764ce33958ce137ace6e4464dc339d8dc1335ce7633549f338a89f1377ce2227c485737e8855376cdf621547ff37b87fd375cdea1ff47633768761374cdd61d84dcf3748761372cdde1d84dc337387611cecdca1ce4cef370873900accee00a4cdf3378029338cce200a52a31a992a1434c23e4e64f7304893a13d5c1263d54d4300f8d41174c0063dc448b17484893e2c79a3e250c3) (ReplayFast.packedGroup 6 0x36a86ee1b78a2228e8a320088ea63c68cae4068b722f184a214f817a3a345c300e86ae29c87362728a8a2a492aa3c78eae36a8f463788cfa03c89be3a581023af85c20db83ae10d80ca0948ed526fc93217281d503bcf063b78f123b886ae03587ce26f80ee3c591ba29e92aa36a8f4637a8e3639b8e8e38f890624789223c78e960a981d207391db171811538fd18e38f8de139bc2c23b88f123c58a7a0ac88ca0158ea60b282c63af8eae1a083ae03484322ba8ed63088c46270896e3c84e3f03c80fa03f8e963af82a6072855e17185aa3c78e273b58c5e2fa40ef3c486ae1ec8b16389890624789223c780ee3a54e271ec802e3898a2228e8a323a98f1a11180563508cae4068b7a0398e8e3788ec60868d0e04a8171389c7b24aa8daa3788dea3508ea601c82c60ac8eae10e80e5350c7b211180560398e8e0a980fa3a54b171ec8f1229c8a8a39b8f1e1118a523288b1526fcede3c48ee21ab890a3c591ba29e92aa36a8dea26f890624789223c78e960a981d21718ccb1728ebe0b38ead26fcee23c4890a3c58a7a1ab92aa36a8dea0b08faa3518f4638d8de236f80f226f8cca3a982ca0b18ebe3ab86820eb84321018aea3b58eb63088c5e31a82ea3c78f1a0c8901a2dc8b421288bbd332c0f23b88f123c58a7a3328e9602081023ab8ebe10a8681332c2a6073855a03689323b583ae3c78c5e2ba49bf01080463a38ea60ac88ca06b855a036853e3b583ae4a78c6a2ba490b1ec80de038821a0ae828e0a982b20eb843a1118ed63a78e963a38eae3a984e603e81220b18a3a47146a30eb81d208680c90edcc6a2ec416b29a805e1c340ef32882a626f89c5035cf061f386b63c38f123b886ae24280ee1b380d63a9816a3a183b63c587c228b8a7a0fd86a201988d21be8a564a78c662ba919639082ca43b873a3af807a1548e951a8c6ce3c18ee224287024268a562348866216929e3a3931e31984f235089a10edc0d63a9816a3a180363c187ce03b86ce3c38ee22428f121ab86b629383b601988d21be8cca03c86a24b48eae3898e9601e810236f8ebe29c89ca2788a8a4f48f1e33e85c23d6836e0eb84362c081fa3de4e273c18ee22428e3e4768ebe24e819609b8e9e0218e260a68ed5389c2ca00d83ee13380c633e8d063d68fa63de89a228d8c22389493b07381ca1728939476cf0638f8ee224285520d58e2234181963b58fa62688c2231b8e274a68f191a8c0363b88f0e33d86a23a5807a09593a203280ba3b583ae0f180863ad8e9e1848abe0e846a33818cf63c18f0e3b8890a3c485523af82ca38f89a230886a20a681ce38981c91a8cd3a33d80363b581fa0fb86a138fc21a09a81ce0728ed6389c5ba24e4ccb00d8f063b8890a1ab8de23758cf634e93d2332807a3a585523af82ca3898a363c68b724ca8ed60fb826a13386a303180160c4455300d81060d58e22086826e3b58e9e0fb93590edcf0603b8a4e0358ea605a8e8600d87ce1b38f123c386b6154870640588d2216929e3a3931e28d84f21a880f203e80fe3a58ebe0d591da0ed8cfa453907638f51db3438e4e38fc17e43781223b582763a7416b0358ea603b8f063c38ee224287ce1ad92fe00b805a3a3816a3c592e603c80fa03f8e963af83560868e3e09c82a23828e9e3b5914e04891d905acea61b38ee22428f121ab8a4e1eb86fa4058866216929e28d84f24c786a203e80fe3a58ebe0e38d0e393816a05f90de30e81223b58f223a782a2084531f08682360818e9d4bfc0d63a98f061f380ee1b38f0e3b8890a3c486ae1ad81c23c58a2e29e92e603c92fe37a82c20b282c63af8eae1a093de10c8e423b5907a31c89a2099825a3a38e2a3a552ff28b8d3a3818e3238f80da0eb93de2ba8eae3088c660b18f1a3de90162dc8a561288bc538fc21a38f89a23a58c7203e8ed60ab8e8d4b9cee23c48a7a28b890a1ab8de23758e3238982c20b282c63af8eae4f786830da83661708a99070ca4e1eb8701035cf061f380ee1b38f0e3b8890a3c486ae1ad8a5e0358e861a0802e0188e8e09892e63c587c229e86fa4058866216929e0708a2631980fa03f89a205a8e963af8e0e4b48e3a3ab8aea0eb8e754b9c2623b8890a3c486ae1a880fa03f8e963af8bfa33d92d23ab842e39d52d301f8a9236f4bfb2fe83ae10b80ca3e2c07e3ab4bfb39d8eae01f80ca218c3ba4098eb51a8cee22428f121ab8de23438e0605c81822688992047812204a8c222508e9e3b181fa18282151a0ce8629786ce3b8890a1ab92fe40c855221887064a787c2234885a3a3803209881c203c80fa03f8e963af86822688e0e3828fa245390761a88bb205f89ca0048cca031807e0eb8e763ab46a312884ee1328ed63b182fe40f46833088c6e30e8c523b58f223c7844216a8aba30481d62fe8b09070cde23438e0605c8182268812213b8c3a3a78ed63c8861a08540d73c18a5e1f386ce3b8890a1ab805e4bf90321c1929e1eb88d23c58e8e29e8a26319833a3af81c2))) (q (q (ReplayFast.packedGroup 6 0x39932a07e8a3a0eb843a46781930b18ead045cee23c180d61f587da22187ce1ad8e860458f0e22988aa2288f1a3a38ede2dc8a561b386fa1c187c200b80624ca8ea63b583ee09a832a4b5807a01f8e963ab81924a68bc23258b022bd8b4e16f836d064c19206589390caced60fb8ee23c489ca2788a8a4f48f1e33e8c963d681fa0c941173a18ee23c48f0603587d61f688861f386b61cd8ede1b385c23c581164a788b63a3832a3a98a5e01887050caca2629e80360fd832a01e807e3a58eae0a783360b28ebe16f81060724337289919e2e691950cac3f600d8dbe33d8d3a38c80be2ba80162e68321045cee23c486b61b385c23c58a7a3a18b7229586fa1c1802e0dc8e8e01986a23b5825e0fe92d601e807e3a58eae0ca86ae39d83320458bc226f8b4d0cacb720ff832a0cd8a1e4a48c822b246a314d8cb64a4437300b8a563b88f123c58a7a0188ea628b83f61a882c20b182ca3ab8ebe14b929a3088c9a2ba8f1e2a68e3233083711cdce863b88f123c180d61f587da22187ce1b588b222b8e8e3c68b721cd89a63c587be46e8bfa3a98a5a14f929a2f08c223268cb62d38f1e2a68ed60fe89aa46592da01f82c23a58eae16f83712fecf1600e8ee23c483f626a807a01f8e963ab829e4648a9a2be82c20b2837216f8ebd2becdea34e8daa0c680261b849ab00e8dbe46f8daa00686e1269cb723c48cae292932a07e929a3b5853e14b8ea63af8a3a0fb82ca46647371f38b723c48a7229e87362a48f163ab8cae292932a432929a3b58ec614f852e3a982da0fb82ee0da92a210289230228eb5247c8b64a747ff0418e291abc36a0d985ca2a646a337a8e322ba919e30884a24a640ef0f78319035cf061f386b60358f123b886ae03b88c21b385c23c58a7a1ff89061fb891e24887323c78e962698e861a889aa2888a2e28987063a98f1a00b80622dc8c9a3a38bc64cc84a23dc8e9d26acdea26a46a33a18f120b08afa3a380322fe8ea601982c61c18eae29585ca1a8929e0748cfa13c821a4c94bfb3c48afa3a380320b085c23c58a5e1be8bfa3ab8a9e0b38ebe17181d20aa827a26b8ed63a790423dc84ee4a74bfb00c8bfa1728cfa074914e086827a2bcc1720488e9d26ac8c22698e861708f1633d8e3226a8ea600d83f62ba80be30880862bc49ab38c8cf623089a63a185c23c58a5e1c1802e0188e8e26a93c63328ae92bcd3323a749ab2fe938e26f49a71ea82a61bf81ce074805a47647ff23086ce1708f163c48ee21ab87fe2888a2e28986fa1c18ea63c687aa00b80622dc8e863a389a64b48de23ab80f203e80fe3a58ebe26f82d216f8a9a0dc49a733d8d0e2bc8cb626b89aa2698ed622083fa097811e032817201e80f20738e952bccb7a2f18ec6128853604a91f63b547ff3b88f1223086ce1708f1629e86ae1cb8e861ff918e37a92d23788dbe0b08eae03c807a3a589be3c78a9a0dc855e16c8e251ffce863b88f1223086ce1708f1629e86ae38c8af23c78a9a37283ae0fe93c60db8ed60da85a616c82c23af8e9627c81021ff4dcb1b38aea2b78c223138c2a3178aa63c68f223b58b72295896e3728c1e42d92e218681552bcce3233d8e8623085c23c58a7a3798ea600d83f62ba8c222bc8e9601e80ca08682220918e9e3a3897221d4af31ab89322bc933227c8e9e2be80863a38e3f08b80c5379ce8623085c23c58a7a1ab8a5e1c1802e0188e8e38f8e9601e80fa3794e3f38c8cf63a18a7a1ab89322bc89f20b08bfa4f18eae2ba807e332cc22032933208b8e9d2fec932172836607483fe086827a3ad91ee3a74af31ff873a03c807e26f8ead1cbc8c21b385c23c587aa1bf86fa017805a2958ea63a3929e38f84f23938bb23088c6a30d8ed63c882ba4cb45c31e98f6503bcf123c18ee21ab80d61f38ede03b8e8600e85c23c591ba29e92aa36a8f4637a8cfa0b0872e241891e24887323c78e961a893c63ab80ca0b3821a3af85c607446a317286a20d9472f3b88f123c58a7a1ab92d23788dbe3ab80f201e8e9626f8f1e2a6836a0dc83ae16c90523178ed5170ce863b78f123b886ae1cb85c22bc806e01a8a522fe8a323c68cae4eb4bfb4aa8daa46392d237a8dbe3ab82c201e842e3328e960d98f1e157859e16c8bea2f78ed63088c323c8896e2df8aba304472f00e86ae241891e24887321cb8f1e3a58ca22fe8a2228e8a323a98f1a4068b724cc8bc63a784a214f8f723a34bfb00e92aa36a8f4637a8cfa0b08bfa3a982ca0b18ebe3ab85c62a583712fec2c23328eae0b38ebe2fe85c608681d1332c42e2a583692bec29e07381d20418cc92bcc03a3c48ee21ab92e62bc8a2228e8a323a98f1a32b901a2dc8bc614a853e3af80fe3a34af303c8f123b885c200e86ae4aa8daa36c918e4b48dea36f8d163ab82c201e8e9626f8f1e4ad8ea60b28ebe16f83720d981ca2bc8afa0eb8436086829e07e85d205f8e8d4adc42e4ad8e760d98ebe15785b203f8bea3b58e8e315853e3c652e73788d0e) (ReplayFast.packedGroup 6 0x4d553eb14e8cb60ad8bca20589c54f9cf1229e8f0a03590d23a793de2ba8c223168bca4f8cb3e3c753df0eb83d64f6ceb618482fa0e553d714e8f0a0358cb2292932a4328bca2d48b663b188163c8814221589422528f0e0ad89b90e9c6160e953d327a8ba94c2c9e62ea49233b580d62218f0a3a189223c58e264c28ede23688ea4058f0e3a3929e31980324f291624f3d096347530b4c28f112b0cac20e849230358e863b888863c28f124c28ede23688ea4058a4e3c38e8e4a78de600c93ca3458d1e3e88fa644590d23a7916e3088c3a3148f223c78aba18693ce0eb841e248934d4f3cb0a0e88a963ad8eae02283ba4d3516f45b92494c2ce863b880d6200880e2218f0a37e803a1b186a61b78f4636c8cfa3828d164f28e8e23888ee3c3929e4348a323a791720a08c3a0738f223a5861a246820e25093094f2c12e05f51733d18db23828e5a45c53af16b8f1d425cfa64459171146c51a0b490954e8cc66267539b2ec8b1e3c4538f28d8f1148ed23a4b0536f04388294b5ca4a4b5536727189b20a489853c2c0d61f28f094d1cb464cccb762f050db43686694cbc8e20a7932704281ad4c8cb460b7531f16485ba2f752ff0d1834a10982dd3d3cf4e26452e72f192db2028bb94b5ccae2f252b711293654a8c0da03987aa01c529336286612e1cb8618a8c1d49ec96e32289c1488c5ba07447370418735486c6ee3f48bb147bc5823ab51db25c82051fdc7f61b9471f45390761c751bf1109345466c7aa38a51130158559442c6060e550ff0a482aa3a78e96021807a02e508332d8bc941bc08a3354e170aa8e15410d0420c943570418355414c8d644250434288d4940ec6ee4128add147c2ae1478fd732992113d9cf3e0c8409302483c60314e7703980da01687b539bc7ae38ac05a0374d4311187ae01780e1343c53e2f0490b4db80c91fcc20a3a747e716983651cbc4f24a7471f4208181154c8a61f987f243f438f31b88a61fb87fa26890ae437433b3d78321035cf060ce8f0e0358ee21c5871e1c68e2a3c487ce1ad87660e38f161e18ede1b388c237286fe1be929e0168a222c98e8e22d872d0e3cf123438ede242838e00b8e8e0ac80560398ea60eb842210e8a3a3ad8eae0ba82c60c68d3a37a8b1a2c98b3a4a78ebe2dc8cae1544d0f1b38b1723085c10e3c1661b588b2242804201c8a521118d42039821a0a38e9e04881723438de22c68b262ce929e3af8b7232b92190cec0d63b887161c68e2a3c48f061f386b61d9878e1e08f163b78a4e1b381c237286fa00b805e016929e22188662168e8e2c9931e3a98a3613c8b163a58e323b5837231b8e4e0ce838e3af4e3311282a20394b1703e8b162694e2b1f386b60358de63c38dfa3b786ce23085c23c58e273b887963a14dfb3b8878a3a14de73b887923a14dcb2959399332c2ba330ccb62714bfb2ec8b9b3f583252c5cde23434b0322d89a52bed01a2474af733e80c52bccaba3c84acb0c989ab2788ae9269c0fa060493b28f8c662b5491f14d87ff32d8bc51cdc8d614b81a11abc6ee3f490dd1a8cde2488437313a90dd0cac29a41b41973158bb1045ca5a4eb40d71ad8f061f380d62c687de1fa87fa1fc8f122c989da2738b3a2cc89ea3c68ebe3c78b720658f0e0458ea6296852a2f08bba405886621688d63088ede3a392aa4c79279045c7ce2dc81960ca83723b786ce4058a561c18bc201684a213f81150dccb724aa80463d18db23ea8e363458d460dc85523a386a212884c21398bbe2ee8ec63b588662168a0240e931e2bc46a33ec8179154c52e2358bbd0dccc223278c963b58f160fc8ae90cac7ce2dc8e8600d832a1bb8ede1b3901629586fa2ed8c961f0432b00d8ee236a8f4636c8dbe33e8e0a345807a3a585523a38262268818205c8c2212884c2139811e0488bba3b18ed63a78a0240e41974068c9a2ed8bbe29684a214b84fe3a981173a390563b140d73c187ce1ad80d622181160658f0e22988aa2288f1a3a38ede295805a1b38705065c886065832a1b387aa1bf86fa0168a562478e8d0cacee23c48f1629e87d61f688863b791ba22c88ae3a38f1a0ac832a3a98056296853e036855a4a683ae10a8ed63088c9a3ab8aea3c7858644c43374638be90cacee23c48f1629e832a0cd83720eb83ca0fc8eb63b58cb64b8868328091110dcc0462dc8ee23c48f1629e8afa0b08e6e0b182ca3908e363ab8ebe34b8faa3d687fe1a086e23a5843210186ba00680220098ed63ad832212d8ec60538bda22093223c889423a785ea08981f10cdc0460ac80da0eb8afa0b182ca3ab8ebe10c840614b87fe3b58eb606a8dfa3a582ea047814a3b18e9e12d85da02782260c88d463d68d2e36481e206f86550cac0460ac8ee23c48f1629e8dbe33b8d3a36a8e3237786e239b82c60b280260368eae3af83ae10c852e0c88ed637e84b63b1419722181963b786ce17041973b88b161ec8f121f6888622c88ae2428e8e3c6802e01582b22dc8cae2928ea6)) (q (ReplayFast.packedGroup 6 0x3a58f0e16c8fe14d5c0ca33e8f464af4d7f0b68369344c9c620681ad2b0c6162b04af31f287a64d949232a587ff16d836d1cacaf22488ed635f8d123a98f163a183f63898ee23c48a2e5018a7a3ad87fe3ab84021ca929e3d78e462b78aea2a98c360e886163c84f5f00d8d0635293551ffc07e0b1890a3d78f791caca563b88e863c494063ad8f1629e8a2e0fd803638980d640b87fe3cf8f0e32d8b2e2ed8ebe2c682ca4678f7a1ca8d46506d0ee2424f3f3c288322248e8e14e8bc63088c9e2ba8f1e390891641e89991ffca563c48a2e3a183f600d8f3e1ff93b140bca06285839d3cfcf0a14e850a1488e8e3b18ebe4f28f3e4ee4d1335f8a5e3c58e263a18ee23c280d63c48a7a344929e458902e0eb84263ab807e2428cfa341914e3918aea3198f0e40d8e8e22780324f2503714c80620ad81ae208810e1c182de286834540bcd124a78e86035941a40d802e00c8e8e14c834a286902e1c187c220882b606b541b3c280d6223889e3c38e8e14c80620ad834a06b8a1a208870540dcf16344929e4588ee23c48a7a3898e863c280d61f2941a4918eb602283d64d38cfa341914e39193ca2ba8e8e3088c3614c80620ad8f220d2869640d82fe1868161491d1623c48f0a0be839e0e58aa62b186063c88ec630d9246493541b4588e263c28f0e1f08c664258d1e4f28e8e14c80620d28a1a40c4d133c58e263a18ee20358d120eb840e1098eb63ab808a01f890a33e86863a380323c2812e45393ca20d8892338940b3c382f22478b763b1468714d80621a187c232d82b62f28f7320981ad1a1d0fa1c3868620881ad344c536344802e0d28a1a285902e2be87c1344c5363c58e863b88f0a344883620f940a3ad808a0f5934e33c8cd60b882f20d28ec60188b763dc540b14d8f0a0be93a60e780622818f733a38afa2248f0d344c5363c58e263a18ee23c28f724ec891e2818a160d2839e0188eb63a3808a34493c94eccf1229e8e263a18f0a0358f0e1f090fa3088c9e3c78a9a24590c215b89ce01f923a3ab855e0db50fb2f28bc62078a121be4f7314d8f0a4f783d63a78eb60be93a60e780622818e8e2be8bc63dc8f0e30887323d54d7f3a18ee2502929e43e8ea63c28f125018eb61078abe45b83a20b8830217393fa18486163b18e9e3c8814212380862598d7d43eca4e38784423b880d6503941643e4e1f3c2888e2278f0e3a387a614c806238750fb3b890fa4ec541703587ca00b80323a3853240f8a1a0bf870620881ae0698282058540f1f287661e48f0e4d9ccba2c48a0a2ae86fa20493654eccf121108f0a50382e20bf82fa3b18eb60508b5e022934e33c8cfa448914e41d848e4f2924e17385f23a38e9e14c82824ec540f1108f0a45b8eb6022934e33e914e4f2941543ecf1211090fa2ca8b1e3af8f1e329941a28382fa2c28eb62a5940d506c44245b846e3ad940f0ee8ead43ecee23c290fa3088cba3298c8e3c38f1e3c889162d589a242b8ba543ecf121108ee23c2940e0bf8a0e0be8ec62c48b0a3ad87a60ee8f0e3ab8a963c78c5224590fa493540f3c4844245b8eb60ee8eae50394173a3941314c806240f540f02284423b88f0a04b93ca3458d1e3e8911602e807a3a585b20d9836e2a58f1e50385020cc8ec649382f23148ce63c386ba1e9902d503c69a1a282aa4fe8f0e3148ba5502cee24fc8ea63a180d63c494025018eb6107916d501c03602283c60ba934e33e8f5a0c4c3222758311500ccb22938a1a285932a2ed806620787054fcccb20358a4e3b88f0a11085362f28bc62c6881e20988162d18b3e3c48ebe3c790022818a122858a8a3c88b122c285c24c687662a88f0e0d88c2e24581d648e858e3a553ef2ae8b1145bcabe0e751572928cb211085362f18a062858b1240f87ba07f80692bcc9223b580d63c28ede1b18e8600e8dfa3b88f121a98af222688962228e8e4a78f0e07f8f161ef91ba4fa86e229693ee3a941ff0ad8cb614e87ca29292d6432882620581a206b89ba058806e07f84421a54af33b78ee23c486a63c286c63a1803a37e86de36a8f4636c8cfa3828e363458e5a4f28e8e4fc929e28c8af23c587be29e93ee3a9853245b8f0e0ad91560eb83d650086823ad5157035890a2ba807a30891563a554033c48e860eb93c60f58eb60be833e11b82c23af8b2a37a516f319916d2bccede3c48a323a1803a3b886a63c286c637e86de3ea8d4636c8e5a3d18cfa2bc8ea64ff93d23ad808a0f1934d4f4cf122af839e0e882e24fe93d20c753ff0eb84364ebcf8a2424af33b78f1228c8f0a3a1803a3b886a61b18dfa1b78db234593ca3a38e5a3d18e0a294844214c8af23c38cba0ad869a1a593fa2ea8b2a2c793ae3af53fb3c28b5e2d58ec64fdc60e3c84af33c48ede37e8f0a262916e1ee8c2230e8af22c453f33c280d63a18ede00e8ee23c486a61b18dfa1b78db234593ca3a38f4638d8e0a33e853a4f58f161ef91ba4fb8ea629693e64fa8f0d4fbcfaa3518f4633e83f6) (ReplayFast.packedGroup 6 0x4b808a20d88925029011071c55e24180f207181d63a543530eb8f0a3b783523a98a3a0148ee21b18fb61a986e20228f463ad8cfa10093ad0d4c3ae110840e2e58f150c3ca5a2d98bc5064c0ba0c38ee23a184a203583523a9835a0648f1629e8a2e12c929e24084de3a38ebe0438e223a5807a2428d063918aea3088c663138f0e3c782b648444b302e8f163a180363b884a229584ae3b18b762f18cb63c38f3e4ec44af3b884a203584c212a8e8e3af810e2d18e222f28e96308807a41b8ae9064cea600d8ee23c280d62938af23c3839a4a7890213184de28d888e3a38ec63af915a0438e223ad8e9602282ea01e891a031856e33e8c523d68f1e0c68922064439b12880d632c8bc62f28b762d18ec612a8ebd0d6cea63a180d60fd83c63c58eb645b915a5008ec6131929d0d4c0ba0c38e8612880d629785560d68f1612b929e0d48e8e01885fe0d2834e0bf82d23b184b23af43532898ee229e84a213884ca3af8ec60bf833e11b8eae01f890a33d8d063548e460d48ade3ad8aa60e644af02e8f162978ee23a184a23c284ae37f8eb6210802e0188e8e15c8ec62dd891e3c388924ec48430d28a1a285903224787c115cc08a00c85722bd44af3b884a20358eae01f890a33e85fe3a384ae3b182fe2dd833e4c88bc112bcf163b884a203584ae15c8ebe3ad8b4640b8bc117fc06240d834a1f08a1a1c245730bc808a3c2814212880d600c84ae3388ebe20d8b4642093b10d6c0d629784a240994164fc8af23ad929e3c3808a38780c633d8cfa3418d523e985723b182fe4c6903e0188e8e0d4846e1388ebd0d4c2c23b88eae01f8a920b7835a0d783521578ece17f845e15345733b88f0a03581420bc84ca12c8ce23a38ebe210810e38889922468e95155c0d60c38a5e02e8ee23a18f0a1e78dfe3ad83d63c593f22bc89224a78f0e3c78a8a2c78c5224592c248e8e06157918e0d98be20b48bce3af84b215c8ec63b385fe1554dff12882fa4e9839611b80621818ebe3a384ae3b1486304381a50c3cee202e8e863c28ede00e86c61a98dfe3a98a3a1b88f463ea8cd233e8d460c38fb6032801601e807e0c68e962188ead0c3cf0a0fd83c60c38f163ad8abe45683a23b186120508e9e021802937fcede3b88e863c28dfe3c98fb6021808a4f68e9d3c9cede03591ba28c8f164558f1937fcee23b786a63c286c63a1803a1e78dfe3c591ba0f593de1b88eb63a78da60be8396021813a40785ce18581f22598f2137fcee23b786a63c286c63a1803a035902645589223ad929e3c7808a2258a322a28b1e1bb8fea36a807a37a8e96218c2c245a479f4f18eae2188f15146ccb22928bc62818b0902ecf1202e8e86035879e14683ae02e80d63a18f0a37f88da4058f163c3929e3b88a263198a7a2ba8e4243b907a4b0873224249032408ea537fc51a02e88863a18f1637f8ee20eb8f0a3a98ede46e8b9600d86c61008f8a45d4dff0eb840e2e5cee23c28ede46e8eb60228fb5146cf1202e8e86035851a1e7cf161e787a23c388da1e58f25146c0ba3a1851a3c58ee222180d63a98b960fd8a2e3b191c229e8f0a37f8fb639080860228ade3a78eb62a9860a0e8490313c8f19146c0ba035880a2038e863c58ee229e890223688ea4058f0e3a3929e31984e24588ebe14693c63ab90d32ba807e41bd41a390490302e8f163b88a7a2218e861288f0a0358ede46e803a1a992623698f4633e8e0a38d906e4a789022388f0e31990d243fcaea4f78e9d240cede00e80d6202880220387ca3a3890213890fe3af81ce1468e964f1939541bcf0a3b786c63a1803a03588ee2968e8e01a93a604b834a3ad82e241b40bb3c48e8602e84424d980d620284a25018ea54d9ce863b884363ab841e11083ae2218f0a3a98eb60b182ea4ff803633e8f5a3d1831a4628a363b790163c640bb3c480ba4d9541f28e86ed4d9c0d620284a23a99366501d4063a384f21308f1a3b18cb22928b762ee540703588ea2388ede1e68f0d4d9c8863c280d63b880362e58ec64568eb602283c60318cfa3d1918a470cede23a90161cb8e8d462ca3a483515b0c0916d2e5c0d613084c63a388ee4a740bb03591c202e80d6294880a20384a23c28ee24098fe23ad929e0228b963ed8ede23a8e8e00c84e2132934e3af8ec633d851a0bf8d523ab931a01f8a920b0835e0d6855e0d4915a11d4fb700e86c64624b97035880a200880e3c289ca2758b9628c8ede23688ea3c38e8e00c84e24d38ebe33d8d061468d523e98eae4b0807e246835e3ed8e9502ec0ba03591c33798dfa3c388da3b740bb12880ba0358a52202880e2218f0a3b890263ad83ba3ab851a2488ebe3c78b362a28fe24a784e212c8e8e3b188ea0bf8ede4c686a60b089f23ea803a4834fe3406901623b8cb21ee806a2c48a0e40f40bb03580ba00c803a3a388ea3b740bb27489ca03588022038ee24098eb602283ba3ab89223c78fe202e807a3a585b207540bb47080b93f8c0d6200880e2498916)))) (q (q (q (ReplayFast.packedGroup 6 0x3c280d61f28ede3a586a628c891a3d38942253939e3a7436310f87ca14d8a5a12b880a2cf80e61ed8cb211a869a2f18aa228583620cf44af14d843e03987b64098cb22ee86961a68a062dd8b662858b0a25f833e4e7836219085962a843370a883360d4c05e15643373c480d60cd82a23c3843e0d4890624d881a3b880e607287661ed855e16c85aa3ab8aa22a4846a4a78f0a3af8f1e2ca8c5248e446b14d85190d4c0d60cd82a23c38f0a22483520e680f2044855a4a792f2074802e0f7ceae1578f0a3af812e2ca84e22a1439b0a881cd0d4c2a210f853629681ce039882636b87b50cdc2a2203880207340bf25089b902ec0ba02f8ed5082c9764e441ff051820102fc0d63b88f120e68e860868ea600d81fe0828f0e23683de3c58e260fd8a7a28b80be12881c63a3879e3a582220cd8e9e4a784de1318ebe3b1810e0d640bf3c48a2e0358ee229e83f60828f0e236803608683523a58246088807a3a38e9e0cd929e02f8aea3088c4e30d8f1e3c8897624a89b902fc0363908e3643b8f5a38680bd0cdc0d62368a5614e8cb62f290ca4008b1a2d18b3e3b18f223af8f1e4ee858e2498c2a0cd8d390f7c8da1e98cba29381932718572204892a10d81910d4c0d63b8892e07381d203c811215785ba16c8ebe3c78eae0b28a8a2cd807e0f78469082c0360358ee2086879209882563a38e960428e2207381ca3af890624d855e16c82ca3c78eae2a2807e0f7835e3578d5643b873a3d680be274921d07fc39a3a98e8600d80d63b88f120868f0a01b8ede37e86a61098daa12b8f0e07f84a20718e8e1e788e20668e9606b82220438e9e3af814612a8ec5071cea6035890213684c23af81c63b141ff0358e863c48ede37e8ee21a98f0a0e68ea600d842636a84ae3c38faa3518db23968d16369806e08684b23a3879e2388e960888e9e0828f1a14e8cb607f8351082d1223c286c628e8896155820e082820617393fa3b1811e4dc45573c2894225d8f222d58baa3f189ea3ec44af0358ee208682620958e8e3a5810a07381ca24185b24b48ead109ca3a4ae941d0e6ce8615b839a29780d6128821a12b8f0e23685563a3806240d81ae10988220d28a1a1c14557128821a03582463a5892e07388260448ebe13890823c644af08685fd0e6c39a0358ee23c4856e1288e860868f0a3b786a600e86c612b8f161ef8a7a46e86e23d18cfa3828e361558e8e1a1929e1a38f0e238879e3a5822201e8e9e33b93de24191ae2ba479f042872b24b81cd1a3cc6608f90fd155c21a035826208b82463c38e9e3a593de24b81ce2ba880e46b44af3b78f0a1b18e8600e8f120358ee21a9844212b90264a78eb62258a32022920e36a8f463348cfa15589223c78a8a2c78dea0b0931a0b882fe00a81423b1456f3a180d615b868e2978ee237987963c38f1623684422bc468f0e6856f3a1821a035856e1a38a5e3c5872a3a388ea14c806206b88221c1870e28687c20d2842640d472b086826208b82463c38f120358ee229e8e9e3a593de24b81d2073855e16a85ba16c80f23af8f1e3ab82ce2cd807e11ac35e35d84691a3cf1215b8f163b88a7a1ef8e860868f0a3b791ba1a9803a1b186e236a8f4636c8cfa3828e3634584b23a385321a18f1a225868e10992463ad83d60228cc602f8c22313807a1a68f1e16e8e951a3c0d63b886a63c28eae4f192d233189063088c663c388e2271468714c8f0a0358a5a23b93ea3c3888a4f944b300e8f0a22684b115bce8608680d6294844215b85723c385ff09882560358e8e3a588ea14c80624c945732368af115bce8603584ae4a78ee211090263c4821a3c28ede3ad889628c803a483808a3d18db233e8d1639684b23a3853215589223c78b1e4e68baa30893fa1a545573b8879e3ab807e02f44b30868f0a0358262091812e3c38e9605e892e03c81cd12bc44229485363f8915502ec72a02e8ed50e6cdfa3b7435b05181a10d4c7be34440bb02e8f11064caa21708a0a2c140bb06480ba3a183520eb8e263c5844210d841e3a98eae3ad82c637e8ede293839a3b8929e00d808a0ba872228d8f6202d43533a180d637e8ede3b88e263c58a4e50341c72dd8b2d064c0ba3a181920d48ee20eb84a203581c63a980360d68f1628b8a7a12b929e24084c61378e8e3b18ebe0438e223a5807a0328d063918aea3088c363198c4e3c88f0e3c7860e0ad85ae1a344af3b884a20358a5612b8ec62dd8bc22f18b3e3088cb63c78f0e3cf90c10d6c35200d8ee20eb93fe29384361078cfa0e68eae3ad8f5a4a782c60ba8a360c641c702e8e8606483523b883ae12880d61108a5e10384263c58eb63ab8a9e29e808a01f80c23418e46071929e2898aea3088c663138f0e3c7903624a8e8e1388ebe16b8b4a30241c70eb8ee21098eae01f840e3ad808a0308d063918cfa4538cf61108f1629e8f0a03586863a3812e00c835a05c81c62b78aea2ab8c224008f21071cd523b8807e27489d64b481c60d7435b00c8f0a) (ReplayFast.packedGroup 6 0x1280c5203cc4a200c95226747f317383951f9c2520e6447b14984791cfce0a33e826215c80c91cec95230e899d1ccc7ea437472309f925906ac2b223281a902ac0aa25881f11a3c9764be412708c812607c45a7179894e41f459740692d5163d0ea3524177347817515cc7221cc89a115bcfae0c7455b1db8ab22b745573918add147c2ba4ad451b31a84ee19944f73d683190f7c0aa25887610e6c58a19a43874068c9a27143631cf86e50d4cd46352907a44590c50b5c92a40689b1071c5023f041bb2298c6626840bf06e821a3c280d602f88860718f0e0b5919a1ea8e8e2278f1a32d8cca20488162958dca0cdca122ed42d70718f0e3c280be3b7889a0d88335071c0be03581ba0868f0a222888e2248ede3c6858e3a340bf06e821a0e180be0d4919a3a392a210c8eae3a9803e1ea80d623692b63c5851e3c281c63c482d612b8a2e3518d4a346911605e80f20e6929e0f78bb248f924e4e68b1a3af8ec63c784f64b243df0358c2231389c624a8f1d0e6c7aa03588da332868e24b8ebe03d8e9502fc38602f83371698ea502fcede035836201083363c286c606e821a0e192b63c5851e3b88f1246e920e36980be4a7851a3a7821e3a5892e0e692f207480f204483dd146c0d61478f0a1f2939e25d89423c88b563f140bf14d80bd0e1c1ba0868f0e14683520358ee208685723c5878e3a9855a0e18f1229e8a2e155858e39d929e0eb8c662ba90ce26345573a980d608685723c58f1228b8ee229e878e15683861f28e8e08d803e3a7939e15b897e4a789021868c662638e0e4698e3a19c855624e83ca2a983a23ad455b3c28942253894a3a793923c8451f3c2811e04e81423a785963b1451b06e821a146873a01c8ea600b8ede3b88f0a3c4918a1a98a3a36c8faa3968d461558e76156929e1f987f21378ebe1478f1e2a28b1e27c47f33c487e64f4831e0ba8eb51f9c2c20b282c63af87e63ab473b0358f0e06e821a1f2843e0d8833603982361ed8e9e4e7897e323861a0808696140815d19cd1a638e8ac9165c60a08043873b88906245859506ec1ba0ae83861ea85723c4919a03780e63c5802e017841a10c86723ab468f2368cb6295852243e46733a380d62368f0a1f28ea60718eb604b84ae0ba8d4634d8d1a4f288362278cd63c6809e32d8a563a790fa142867205782010e1c5a60e146872f289fa2ef45a70ae92b63c58f1228b830a3b88a7a1ac8f0a0358ede01186a61b187861b88daa3d18faa3548e3635185564a8879e3a585a617f929e1a18eae0f882c612b8aea2e48de91a1c8e20db83662a682da24a8b4a4db45ff32d853a1a645a70c28f123b88a7a15785a63ab83e20b180820d745a716d85a62a68d7d12bca2e0f882c63de43873c48ee20ae92b63c58a7a0358f0a3a98ede46e843e0d886a601086c61e1812e22686e63698f4636c8e3634593ca12880be4a784ca3b182fe4428eb612b8c022ba837e0e18cd512bcc2230d93f61a540bf4068cb6296891e2f28b5220580be3f141bb06e84ad163ca56405868515bd0161f2939e25f8c861869002080850a05744af3b88f123c38f0a3a9856e4a7888e4e384ae16382ae0a8828a3a38e963a7803e240891a4f28f563458c223198c3a4698f163c885561eb8a4e4fb458f3a9929e4e38f0a2238ee215c8f161e38a7a319858e3a38e760eb84322ba8eae3908e360b1907a3d68f7a26784c6250894e1fc8ec5163cea64e38f0a223803e24093ce4f244af3a9938e3c2888e3b88f123b780461a987824aa8faa351855612b8f0a3b88ede1e08f4638285fe3c78ea6011851a03980721ed851e16384de3af45ff2458c524b0458f3ea8d4636c8e5a4e38f0a22391724f48c523ad8f1e0ba89220c883b23ab456f3a98ee23c380d63c2856e4058a5616382ae0a8828a3a38e963a7889200f891a253868e3c5878e17f89911a3ca5640587ae1128cb22c48a0a2818dca2078bb5163ca56035901615c8f161638e8e1a1c53a01681ae20888261c186432848bc1163cee23c280d6224803e16385ff382914e4f2923212884c23af93463b1458f3c28892059878e03587ca163939e3a7894e26789923168906165c91a3c792223a5458f03587ca250897e2678c862d98c5a4f88bb515cc7ae11280e515bcea63b88f123c38f0a3b7804628e888a1a987824aa8db23ea8d46155855a12bc2ae0a8828a12b8e8d156cf0a3b786c6035851a03980721ed88ee4f545570eb841a10c8eb64788ead146c0de036844a1ed41bb06e83633a383370ab911106ecf0e035843e0cd83620178a5e0d4828a35080e23c48ee23c5876629e84b24a78c66289851a3c288923a58e9e04b891a25389a23828e063e9914e41d81764ea8bb206e89e636f451b12884ca0d282fe3b144b340585360d28a1a28587062078bc10d8c3363c383620a284af3c48ee23c288923b78e963a786a61e080421b1846b246894e49d86dd0d8c3363c38f0a224816610f80d60d8855a4a78f123b880e600b8766)) (q (ReplayFast.packedGroup 6 0x46dc38e1c7409b1df809946bccae4eb47db46d87da46c4a6f29b91ad29aca6a46bc0620d14bcb2cf8bc9239ca562394fcf29d8fcd3fdce5a2e747eb28e93891abc7ea1ab4b970528b95375c912375409702585ee3fd515f25186be22291ad420cb6642048cf38e8ad922fca56233471f22f81821c78d1e1fa915d4ecc43e07150fb13190f94ebca4a2dc9311026c3d602680c54d1c60a4d1458f16383214eac0560a580dd48ec06229792393d4cf523e0482306b8822043870628692fd4e9cb0610d8aa12e4cb92492524f1df83d62ac809a0318d033408cd9398c89e04c84ca398924d03ac05e1ea80e94e8c4060e7525b01582b249649cb3838e0a38e90762728fcd4e6c2fa4e046431c286421c3539732b87a6239539320786f94e3cc820c3464320786414e0c05e10483494dcc60e1a552d71ec92d54dbcc662298bb142ecc6622990b94d9c2ba1ea80e50b6c2da0d946a322986a14d2c26e07250f343c83b50dcca360dc534705482011ccc8a631b8fa644587323e053231b387aa372531f1b387ae37252fb2b183a14bcc0560ac80d91bbca2a1bb4d7f1de8d7d475c05a1eb80e1439d0e62b64f3347592bd240d01a4b243e70f989023cc46ff1eb86ce1bf436328c8362389525323287b20ac92793efcfbe1964f8b494866937aca6a3e24d131ec844634445c724d85c637a46ff01686fd4b5c2b242189c54b4cc724b052cf24b8deb04481d52f2cc9a2f2447b0b484792a2ca8a2cd8de949dc892346907a49d49973829076492471b1c689954b2cb3e2bc5277099899e212817d389c8ae1aa8e2536dcc5a36d526f2c78f55486cc822db85122f147e731587e50e1c92a0e1508f236908d0d3c532110834d0cfca5a14d833d484ca3a47591e522ed27603545a709085a51abc8ba1ab4f2b1378f29480c516484411b01581190d0c2620d04e1f1e58e1d06ec8a606e4de700c8de53ecc13a3ec4acb2dc8ac91cfc7921cf48431de884119cca2e19c5097223909545cc88e45c512f092920143ec8ae4864ba70f88ba535fcc6e44b495b2568d7d12cca5612c48e723990f9122c4a6122522f1dc922d415c4c241550d7299926d3dfc1364354e3f00c8e3d2b7c3e22b748e325d88e12eec6be2ee4f272368f7d0aac2aa3c94a9f2998a9d1c8c0561c8492310d89212b0c41e2b0420b0a4820917fc2b617f519b0a892f10cac2b2466416b1eb8169041c1060ca4e1b1f28e194aec7ca03552b70c092a32b183a94a2c152085521b28c86aa2c992193f4c8ae2ec8fd24aa456f0bb856d17dcb6217d848d443d1e244393294a1cb764e050df13983c20c44ba728b82c62b78d3e0c649cb27289da43749a322f84ca2e9427709d869a16c85aa0b7471f268871e3825277086825209a8e961e78f0d3dfc92a1e98f7d49bc53e3258b3e2f252631c68be92e9cc3a2d68ba5491ca2a1b84ba32ec8ba2221933948ed0a644452331d8922335a8391487c50e0d2521715e8655484ca4a4a251f330f8c0d478ca4a32c92e13f2cfca3f94b4b3238b49470c88e4e851bb1108b1144bc26a251912d46bc99e3d291e546acb660a38985462cab637048f329588f21be5177345817945ac5ce0e84f9b3e68669451c43a3444fc31dd8fc1414c42a0b7411b2359052451829604651630d886ed049c5e6049515b36986e9455c432344512700c826222493c9422c6ca2518fc5078d08a07851131ad87053cdcf3619550ff17683ce41c50eb09a888e31b8fdd23ec8fa27050d702790cf0bc8cd5431c2ee12d848d430cb5e44950af36c8855420cc7e2f14f8f3e3816d41fccd63424e3f0218e3d41bc262264505f2938b1140dc4ee092817d40bc27e081500313b8feb22793c93f8cd360c6434300c88921de83424f24fdb14c93a53eecb5e05084be3ee92493f0cc722ac8d7a3edcdc238b4e7b2d88e7923dc8f61704fb302889623c14faf0a2867d3e2c05e1c04f6300c91f53d5cba220e8bb13cfcaba2948a1d3cdcd9646983113cad23e0b28b993c9ccaa24c89b93c1cce621540c30fa80c1024c0520244e7715886552ebd1aa2eb4e2728c86ed388cabe37f4e1f3e88e3a4b341eb0f28f29078c1ea1d681e1386cf363c14e070ba83ca0c848ff23f932937fca4a2dc8a1d37ec5ce07c4de734690ee4d241e730281e5238c62e2384adf28b8a7e2b74cdb3368ae536fcaaa30d8ae536bcc462aa8cda47c4d7f31285ee48946930a8931e1a443b713b83b535dcb6a3074d573388dcd06ecc661fe87ee2ec90ae06e4d130a980e533bc88e49b4ccb312879209a8e71331ca6631f8b6a14f9285302cce234947e305f87e205b412725881252f8c0064854bcf097816e1f891f52eec9461da8da12e5c10609b81a12e4c85205f4b4b2ae8a852cbc92e0aa89c5076c9360764af32d98bb52b2c53a4b893be2f04a9f32c89e52a1cc1230786022f749e714d92e5030c076030493b09b8161240d0d619a48e33228c1d218cab2417484302589563f6481b23a8861012c262) (ReplayFast.packedGroup 6 0x22f4543118896e3088e1a3a68b7e2ae8c1e3048ee217385423be8c563bf8bd63b3856604781224c094623b6925228c88ae51e877217445670288e1a078947224c856622190aa2328eda3a2804249f8361159ce1a26c89ba1d987b21e9829e51e8eda3a2804e1b086aa28c8f75150ce9a3b880a22df896e2ae8c1e1738c12191901a29291ae2ed8b7a4a9813615986222f78ece2d08bee2fc81e22c289ba51c84160a78541159ce9a04d87ca3868eb218d82f22f58b4e14b852a3a281563a890b600f85652ded01a386896e480921a2e184923a28ea23ac90b6048803e0ba85671ae93b9078c56606c81e1118c54e118863f3c08c3e3be454f3bd84ff311945d118d01a30891ae118920229984fe3868e9a3c08e8a3a88eba17b8ee204880fe00f896a02890e207c44632dc8c224068a4a2ed8f0230c8efe2d08eba11892a63a685de3c086463b8813625a80a207c901e362865639d855e15d8ece516854e2a5836e102863d299ca662de480720187091f4ca521f4537f3518d4a34691164df541b2d18a4a3ce4f572d18f392e6cb4650645972d1852a1654b1f3158b1e28d8b9a3d5537717980a94b6cc3649049cb28f8c66272513f2cc913d490ca262aa8b5649051bb2d98c7e4b69081459ca5246e4fef2dc87ca235929a4dd8bc13f3c3c22298fee0dc8d9d04cc89e04c8b5e3f14f531998d963668e3a34b942e3364c9f2cf8c9e51149a72ac9165244ca2e3178fcd093c912269824e3d4536f28a876e2288c724db9161520c776459543f308924d4dbcf4638d8cd9439d0e63d5516731991664db51c308691c102fc64602f409725a8095413c786413503b1a990390cec2ea0ce51731a991711bbc6aa1bb53bf1df93bd4cfc88a4cf515f1da915d3caca363ca411b1f281192b2c8d62b2484308f884144bc4d244b53d3289943d0efca2a0ef4ddf2238ddd0d8c6aa0d84d773218d754e5c0424f449a722a89a5234ca624e546ff23486fd4c0c6ce4c051471ec91454e6ca5e4e6508329290812f2c8de2f24deb1eb8de94adc62a4ad547f3bb87123c3546b51a8ed951ece821c48e8551dcefe1c48f1d51bd46e3ac4e9f3a78e9951cce921c48e9551bc7123ad4ecf3b38ec951ac7123b754673a887123a954633a287123a3545f3c087123c8545b3aa87123ab4e9f1c48e9d515ceba1c48ebd3b3c7123b354531358c6a3d552d71df826a4b551a328b91a14b5cc7245750d723b90d5328cca224a92d52dbc5162db435b1458359513ccae2378bb54decc4a4de544b0eb8b114c9c4c205f429b0a69325511c53a23b868529bc53e29b51430429141510c10a0a581ad394cc5e39453930a989c5414c346414834940ec26631b8a3213b9039413ca7a413533310e8a962c351731e184252e4c4ee31a8b91329c5ae32986891c6c71a4de503b1e091724af480b20293913cec4fe4cc4aa32d188de2a84ddf30e93792a8c5221f7ccb61a146a32ac8a7e28a876e0ef903a38d87de377463b10b8aa1127c91208a87761a843734458f3a0dc449b127849a117863950fcb264db469b0348699268cb261ce8e0a41d89a11bbc8b21bb543b2df8f3d50dc52232d88bd4c0cb7e4c04dd72298dd5413ca2a41392bd0efca7e0ef85594d5ca2a0fe935543dc3ae0da4cef31a8cee1e390f50d8c8ae0d8526f315926d11dc55e11d54333e5831949dd0a60169099495c7b22c14bbf31c826649d92552dbcb6e2ef53571e2935502fc0be02e511f0a38972270499b1df808e00d83f644748fb0ac88f91f5c99a1f5899d50bc74a50ac74207c46931a48c19509cf161c48ef5508c21a0364f4f1da8f4d506c52e16543b30ec83193b9c96a3704a4712a831d1abc4ea2918c6e1ab47c73b987c63ba46a331986a1505cae65028e2d503c5e648951fb1de91f91fbc8aa255812208d81721fb8991502c956501c0a2370471f319871d500c12a4ee401b09780194ffcaaa25a922d0e6cc5e09283994fec77e00d858d012c01601249e732189e54fbc5021a553c329083f22b95363005876146cc76e2b991b239088321d84f8309689123e051b713b91b51abd36215486ad060c03e0c88d4634693ee06050634188ae14d8c8a215493c1006c0464d88cfa031801a00592714d8c0463d18f5a4d847f73d693b5060c8b23468faa1fd81811c7c1ba1c751b731b826646d53f73878d152c8cce6360848d065cb2206549a709389a54fcc12a1f853ef00887e135dc61a35d433b00f808a0f1833a012533b22d8d463528d1a445818205f87fa047933a2ea53eb176848d4d6c23a4d6416f03d816d499c23649950a31e590a23d753e717892ed4f5c2524f5527301192714f8c4aa46053df22286d92a0c78e3168a814b4c25a4b4507f0bb907d4f6c92a31e89b10e9c40e0e952eb30d92e94f5c07a242533f1b1933d4f4c89a48353cf453873d37ccc2e2528df13d9cf664f252d31e3891a4b453c709891264258d1d4efc08e0fe80c54eed07e1f853af39080021d8538b01093c9))) (q (q (ReplayFast.packedGroup 6 0x418e8a3868eda22c821a0108ee20558ef60618eb213687661dc822651e844601c80dd136cef23b880a61b0887a04791e63698cd60b882f20ba8ec23a8815250e8e9a3c0896a46242271d987720399479061ceda0558ef63868ef23b886c20418e8a01088b21aa811e0868abe089839e06182fa3698ea228e86e5089c4221078e820978ed1061c39e0b882fa335807202380da51e41573868ef23b886c20418e8a01088b21aa8872219811e2b38a2a1db86ee36a8da636c8f463458e360558ec20548e9a08c822e08d80a20878ed251e8eee33594720b882aa51d8a9a29d913e0b0818651b86061068395061ca2a0ef855a43d9459055cee20418872047821a11f815608381863ac80a643341870418e8a0478ef218c86123c08ed23118aaa09984ba092920a2b58eee05e94725168a7603c89be3bf4107047821a3868ef2053814a4a98e9a3b880a204181863bd822651e832a3b686aa1b0876e12a8ea201580da0eb843e104842a3b48eb251685de0bc83be3918ab235b839112ac0460bb917e49142270618ef604187ca3bc8ee20528e9a028814e4a98872219887e21e811e08e82221df8ed251c82aa51d8a760898eda48e8ea20bb8a2e0fd803612a83224608d4a1d4855512ac4c612a8efa50d8eb9089ce1a3bc886621c814a3a6823a3b4810608894720aa94762cc81863bd8ee21df80a21aa86c228a803a08986e23c08da60c1caaa3b9418704187ca3868ef23b8814a3a6814e4a98872219887e21e821a1ad85c23b681863a0803a1dc823a0888ed251c932a0aa8efa51d8b4a2c98a3222b8e263c08db23098b5a3fd41871ec89c203984462bf8aee1088305041c14a3a687ca3868ef205392a621c886621f821a1ad8eee08f824208a947a3b49472041932a1bf844a38c81863be8eda03687663c08c3a00b805643e8ea1041ceee1f28e1a3bc8ee20528e9a05392a6219887a3bd8776136923a0168ea244480da0418a2e29583ae1068eba3be8eb22ce84de26944db3bb8ef23b688a21aa84d9061cb4a11285ba036818607244db3b88eee3b6876a1b08ef61ed8a2a03980de4aa841a00b8da63df8eb1089c7ca3bc8ee20528e9a028814e4a98872219887a047821a1ad818e3be84da27089ba0898eda23d87aa48e8ef63a08ea2289803608882ee13183f651c918224c875251d8c4e4fe4227219821a21c84da26e890627087663868ef20638efa3b8814a3a680a205392a604786d628c88ae1b086da36a8da636c8de239680f215182263f48b9e128848241a802e33545473b886c20528e9a05392a64948e8200e823a3df8ed2150cac251b422703c821a21c8866270814a3a68e1a3bd87be31a8c4e3b48efe0aa947204082263ae906a16b8699136ce1a3bc818e3be8ee20528e9a05392a63088c8a3248ef63b48a2608e84be51e832a3b6876e3f444933b88ef2386818e3be8b264c08eda1aa8a321198c223228fd21db8ef5119cef20638efa38693023b688ae28c86aa2328b7e25b888228286ba08688763a68b2627089ba3078c121d989061b68daa37880f2068822651c893207285462f7422708981024248ed1063c96e1f28b7e4068c8212494623b8818e42d89fe28293122ed8c12128852e1198b4e0868bf226e449340687ca1ad8e1a2df816613684923b693224c08a561b391123a0811e170802e3bd80663b8891e3b4825e2f38dc64ef44931368c82406896e124821a27089ba1d985422418e1a22c896e2df80423b886c24798daa36c918e345817a03c80fa1fe80fe51c8eba24c81ca51d855e16a85be1668ed25168bde2a38c122fa8aba3178ef5158ce9a08c8ed1150c11e04892ad124c4920478465136cc82406896e2df84a24c486864e389f63a884da1398eba3b48b422a1449338688b21aa8c820108ee21f886c23458db21b786e61d9876e1dc8a3a3bd947a3a88aba1f4418f0478c824068116053814a3a892a63a682ee028818e3b68046124418f21e8b721f288be295818e44444933868c8225b86c21aa8a3a3358da61b887661dc88fa51e44671f28c8225b8b7240690b64c089fe2828eda4c48bb63048b1a1248ed2150946204590ca14b8ea24a98eba2d38a3a01182ee0b28bd60c78ece34e85621168d7211945432dc8c8225b90b62828c1e17393023b686ba3b88e1a01088b20788e9a15980a21f88d163428db2407942a479449325b8c123078a8619d8bf240a41e3386862e18c92a63ac812a02982f24ee418b1188c221508ef631a8c5e3be8b6a4068ef625b87ca3a68efe3b885661248c1e30689f62828ac62f593122ed90b63ac8ece2d08bf62fc85e607889ba51c818a3954567406811e048813642d94623b089fe43244931738ee23a68b6a406896e12490b64c089fe2828bb63048bf22f589b226e8ece1ef81e20a99471124c5ce3a68ee20288b6a25b849251c81e23b386222f5861e3ac8c124a981562ac82f227d83924a68d6614b8d964858eb9124d01a24c89b226e829e0a981561ef8492) (ReplayFast.packedGroup 6 0x4ad8eaa3a892a612d84ad087c11a3b48e1a3bc876e1aa8a2a06a92aa3d18e362ac8f2e4db8c6a055411b3868ef21db86aa28a81aa4aa8f4638d8cfa041811a0eb82123a081eb023803a031411b3868ef21db86aa28a81aa4aa8f4638d8da61b083563ac80a62ac8dc225081ea0c583d60f28e823a8811a3a6828a083411b502811a3bb8ec232482ba4fb41eb0d58eb21b0861a1838e9a4a98f7e046803a3a041ab3868ef222888ae055ceee0638ef9046d40a3df8eee00b82ba03641073868ef208681060558eda1aa81ea3a08ee21b0811a3bd876e08a8eee4768e9a02881aa3b48236036802e4918da60c18f022df8c9225b84663a283560878eb23a48f7e1a4860e3b0435718592f90c5ca2a15683be29c8a763aa87fe3bf42373bc86aa0eb843e10c841a3a88eaa3ac80460b186a106ace1a3bc8ee2041821a08a8eee4768e9a02881563b6811a3bd876e1b081ea3a086aa08c94620c581aa03684a20eb82361248eb23c08ab625a8fb636b43173868ef2041821a08a8eee4768e9a08c94620558eda3b8811a3bd876e1b081ea3a086aa00b80564918ea23d183f238d891236b8efe3c08c7a11942371db8a2a1b084061048eaa3a880464918f463ea8e36351920a19384ad08ac1563b68ee20468ef61db8e1a3bc8a2a07a8e821aa8106086898a22887b64aa80e63d183ae38d82123b4824231c8dae3a68d7a3c092c651b421310c841a3aa83be3ac411b0558eda3868ef23b886c2041821a0468e8a22c804208a8eee08d82661da8e9a3b491e6081821219f8da62508f023ac8ab60298dc108ac11a3a281ea3a0810608691da1478561046cef23b881ea3a081563b68106086811a3bb88ca476851e1ec927a3a68ed203980de3c080a20eb842210e844600b85ee3ac8eaa3a882ea2ad82c628e9431046ce1a3bc8ee207a8e820558eda1aa810608688a21da822a3b482420968e9a3a4820625e8f0231283163be87362928fee3ae811a12885163a892a60118a3a50782ca15b43173868ef2041821a081885a0558eda1aa8b2628c8fd212884d62e58eb908acee20558eda1da8e1a3bc81ea3a0821a478844a3be80da00b80563a8822a3a6935e4d18f024a98c3a43e422b1f28e1a3bc81563b688a21aa8ee21da91e23be8a324aa8da607a8e82086844a03680563a8898a1b0822a5028e920c583563ae43173868ef20558eda22886aa3b8876a28c92aa3ea8d4636c8e5a07a8e82086844a036802e0b2923e13787ea30e831e0df85423c041eb07a8eee09a8ed208f8e9a0558eda1e68e1a22881060868ef23b886c2023803a084820619f91e63c089423ac918a36941eb07a80ae0558eda041821a1f28ee24768e9a08b823a08894623b48e923e183163c085463be90222b28a5a01b454725a803a1dc808e1b08e1a3bc8a3222b8e2636993fe48b8ef62a98ab651b841e0e782e20c08cd604d92a50c5c106324846507ac10608681ea3bb88ca3a2822e4768e9907ac85a041821a08f92ad055c1563a081ea42a90a63bb82623a241eb07a8ef60558e821f28ef21b381060868ee2023877e0c58eee4c091da3c08e9a2aa896a08b823a08894623b48e9248e8f863a88eba00d83f628b82ca0098dbe3be8a562b240273908e361d88f5a00983190c5c7ca3868ef207a8ef60558e821b3810608686b6262826208f826a09587c25188e9a3b48e924268dca1be923a4d18f8600b8efa2888ea24a98eba2c988a631983f613182ca2fe41eb0558e821f28e1a3bc86ce041821a1ad85c22938eee1c1826208f826a095802e5188e9a3b48e9248e91e23e18ea23be8eba4d1821219f8a3622984de4a98f023ac82ee2d68c3a0f18bad055c7ca1b386b607a859a0558ef507ac10608690aa429885a3bb8e8a08d92ad061c77607a41571f28e1a3bc86ce041821a1598ea228b81561d987aa3bb8ee20619462016911219e80da29584a20eb8efa4f48b262298c6639681524698e3a00289aa0c541871f28ef20558ee21ea8eee1b385663a88106086826608d8ed23a6867e4d182023ac92a61738545055c7ca3868ef21b385663a8810608686b64268dca1be927600b8efa27e8e8a2c988b613c88820398ee20eb81523198c363bb896e3c0415328b8bb22fe8e5a27888cd041c21a1f28e1a3bc86b621e886621c81063a281560618e821598ea200f859a3bd8a2e0548e9a08c82360878ed23bb8e924c887aa27091563be80e63088eaa2c988b613c83ae0b18bf9054c7ca1ad8ef221e886605581863a0859a3bd85663a88ee20418e8a21c821a054820e4a985ce151946e18486323b482660928eee3a493221ea89c226d893232f459b29387ae1be45470bc80a62ac85463e58555159c05e2979111155c4c228b803e38145470eb83ca036805e3a842ab4e18cd9061c7ca3bc8ee205581063a28872219887a08686b6023825e091822e0988ed23a48e9a3bb93160aa820e08285c24a98efe17386123c08ef629d8c2a3ac8aaa1df82f20f590620e44157)) (q (ReplayFast.packedGroup 4 0x46cc422ab8cd9040ce1a3bc8a2a2b3876e1b0811a3c08aaa0408eb202981563b4854e0f485ea1f6800a0aa41573bc81023ac80a60468f022aa86c21db8a2a07b8da60c18dc20878e9a25089521828eee4a982920bc820621d811e3a2804233541030468f022aa8ef21b0876e28a81560408ed206a81ee369821e028808e3a68e823eb828a21c820d087caaa0c18dc23a68942254820e0a48eed07bce1a3bc86aa4aa86e222888b222b80463bb94623be8ea232d811506ac10617386121818e9a4a980a204d896a3748d2a07c41570468f023868ef21b0876e28a86aa3908e2e3ea92aa1b888b2000803a01194620c18e823a887223a64103386811a2b38ef21538f022aa86c21db8a2a0418dae48293c22b583ae3aa8ea229c89e22768a760be836a0db8efe0e582d215785a217285ce3ae8eca51c81020558ec21898e9a028896a06c8dd207b41574b784a63ff411b3868ef21b0876e28a86aa06a92aa3d18e360468ed2087815635e946e4ad8ac64a983a20e786320be8e9a3a880a204d84a9055cef231a8c72055421f0468ed23868ef21db86aa28a81aa4aa8faa3518f4638d8cfa04183ae07a8e8208a8eb20ef821e3aa804610a8ea108acef21018412) (ReplayFast.packedGroup 3 0x10f80da3a2828a0a884ca3a6947206e855212741ef3bc8a2631988a62c984c60d48bb212b81ba1548e4e3aa8de242e89064668e91054cc6638688a63bc8b263b8898a2b38e821f081ee3a880360fd84c605441ef1f28e1a3bc8a260408eda1b3810648e90323a2802e132871d06acef22898c663b8898a0408eda1b38ace04192b63ac8ab207b802e06a8e821f0899a40c8ea106acab23868ef22898b260408eda0558ea20f281aa52041ef3bc8a263198ee20408eda041924e3a081563a8818638d8f5a38181ab12884f251890a601682ae37d41570178a5e4ec410304092b9))))) (q (ReplayFast.packedGroup 1 0x4b8850a14d85223a292a63a88eba22a8a2e0b280fe41541531f28e1a3bc8ee20408eda1b381062c98c6628981aa4a9815207b8ea2017923a) (ReplayFast.packedGroup 0 0x3fce1a3bc8b7e0408eda0548efa4058a563218bc6)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(6,251872877917440275621622289),(9,457066330171175664513864178696),(10,15134095467617288),(18,2510507408733733925393),(36,2510200917599746801169),(37,307445677319763249686127112),(38,4903897663780430344),(42,2639454439043110026774),(46,37788736),(47,98894),(48,2510795638902516621838),(53,108622),(58,15488910709393),(59,2731993206473352028680),(63,4601249537968087116),(64,28886472777),(65,56399905),(69,17625662706329),(70,3396492720961015013423),(73,2639454439249268191758),(76,7444210364764941849),(79,2639580821514885283342),(85,13838566904465),(90,8494304109613713),(91,2583554843610511059976),(93,7749291436413299732),(96,491911417866295835115545),(97,3396510735565682662953),(98,545033387240598186116538400),(99,8989156287760972),(100,620110253848228426477306528),(101,3470243950138762756664),(102,7506937153662088),(112,8493272914797192),(113,8176061791687304),(118,8916309333064340),(120,316195451560146458918961295880),(121,444548771107503550766088),(122,4902736582995361809),(126,9023791837522489),(127,13081304448665),(130,34284602015),(132,1739614170157191419172937),(135,999485898465374495172496398),(137,12116124016201),(147,605359165158066325041672),(157,4618489270289907357),(166,3898617636899336840),(170,310019653627106658946403342),(181,4620604805972863696),(182,12943467043496),(193,3811544461173952364046),(195,9024756198240425),(196,5335819435131554824),(197,890682445320225492761337903),(202,30251758225),(205,9024343214502087),(206,960980907092693234193),(207,8774195175836836),(208,896237123665372914190),(211,4349646100694643336),(213,34276204719),(214,4493197650413040276),(216,5912986972229243400),(220,2037297492291149149012521),(225,8918787543113888),(227,572367325511893311832085),(230,2953734831915554322969),(233,8988396068098726),(236,2731993277117377300488),(237,3470171717243487945241),(239,6633281436824919597),(247,3958811254195293281823),(249,310019635234370804164614688),(265,3027088548885569753608),(280,615198834698684194617319456),(282,61590203566119688177341528029704),(283,8176061522465446),(285,8597655513540669),(286,4402140359755641492),(290,1182161164433767030822),(294,615297792727549157049973910),(299,10422353009859113),(300,4493093338681004680),(310,1140076070635415726743048),(317,7587724251236943880),(318,8175374326646920),(319,34125177409),(326,2953662774322321702937),(327,32405553809),(337,1017091196711445477998097),(339,17486993201217),(341,5336244740914172441),(342,3396240343663762497583),(345,7614419930010257),(348,6345578552585633805),(355,310019653681149442156416008),(357,8777500298930857),(358,8494304110151825),(361,309943892596994561917607455),(368,8494924599495876),(369,34013014685),(373,5442639394818509838),(381,2861536224931741453334),(383,8776396485779609),(398,17349716828841),(399,17488066943041),(400,2300806592120628801672),(412,2008188386026474866496008),(416,61169839),(417,17625670332600),(419,8987501368786582),(427,572302545558450313904136),(447,8494235390128785),(454,1663455884838798788172320),(458,15490512665236),(459,33300959769),(460,2036457859049457369509920),(462,3248919049570229460512),(463,1984576264924146413347336),(472,7732053711886519310),(487,15490512665241),(497,56207436),(501,6345578553393061920),(503,8777706458153656),(504,5047026106874735624),(505,2953735113390531033617),(507,1664857296533269669229064),(508,23668280383),(509,7588326235734823432),(512,3248937275074971475488),(513,8177439543233672),(514,8636142723371718),(515,3248918204525750026784),(518,3844151610026830984),(520,561963579667428981824631432),(528,1182342119032864121352),(533,7642263195391659030),(536,1182630913393932394001),(558,10524565979665),(564,8777500298941112),(568,4602343568848547487),(569,9024339047453368),(572,8776398502464708),(573,8494922585442457),(575,8777846040658585),(576,4620675452818801365),(578,9575653217149452),(583,4494256557569180329),(584,34020360877),(590,7541984222065303),(598,1173118747067010526222),(613,6363594604395409464),(614,1182631125187352084497),(616,157511422892860155830185246745),(626,854074079056268780487602217),(633,4602449464753750697),(636,7714251384909236260),(657,2731993559142109825032),(665,4620463517518884521),(666,4348554766685128857),(667,8774743991339161),(672,6633704477285456432),(673,4620675383698242753),(674,3848401605307843766820),(679,8777846043804329),(680,17141404631733),(688,34288796335),(690,4493762806377965721),(694,6633810030940429872),(695,6633282058254834217),(700,9024756205605080),(701,7568865426583854088),(702,8777844838990505),(704,2584726907063205376520),(709,8494924465278148),(711,302803794378203752334379016),(712,557885999888015071648776),(715,4619617374197351069),(731,4620675177265589913),(740,466143025680695199553095217672),(742,8777500298930841),(744,910162568306523497447870520),(745,1044226183125822360584),(750,7768082716003439118),(751,273676108658554888515498504),(754,8918788485786296),(758,8987505673727641),(760,10069198378122761),(768,310019653754053664451102728),(770,10102730258914312),(797,8989433318723792),(807,17419503764121),(808,8918237787271825),(809,4566135544981056176),(816,4493516859911537312),(817,8989158435279513),(818,307625413748517351645805585),(819,15098911095528456),(820,221001),(821,14535961142107144),(822,6633810031208079408),(823,14641514258373640),(824,14817436118817800),(825,14958173607173128),(826,128956495642180263852472015880),(827,150076585872373726316274675760),(831,4922438867549708320),(832,4922442172807290928),(835,4494257383142412953),(836,16591637265041),(838,219929),(840,5173936414029793292),(843,219935),(847,189225),(848,32399250065),(852,213805),(853,520328754023386945428488),(854,217901),(856,211759),(857,217903),(861,4602448913656283807),(862,3396510735357242540591),(863,6345332261847335441),(872,7768082508905483278),(875,3396492720958733058608),(876,217929),(877,3396456692370695823408),(878,3248936993600533737040),(879,3396493003261564984880),(880,7443823335734807566),(882,17139119787204),(883,7569924125301181454),(884,7659996117848591374),(885,3912893573910450158100),(886,7588219999863213078),(887,6345545018691592224),(889,3958414689484041892369),(890,8493272914809489),(891,7732335187939068950),(892,307658544101014541551812630),(894,5158844652714732558),(895,8777502044294310),(897,5336244947206820360),(900,3959136640437814337568),(901,15487833815700),(902,110164),(903,2008188386131820746383880),(904,8777498952818342),(906,14320670945937),(910,217969),(911,9575653216891409),(913,221041),(916,155016233122538555991341162532),(920,1182774922544624448008),(922,310076377491656525620469792),(923,16588413678225),(924,310085840707572641677999136),(926,310085766632049240333381142),(927,221055),(935,80926),(947,95290),(961,558107830283007159704584),(962,44110),(969,8918237787296416),(970,1182774922613079691784),(972,251868155551062959092680712),(973,244510542315445444679319560),(974,8777707397672629),(975,8988952272392870),(976,168729),(977,215881),(978,181065),(979,251915508686079014544097288),(980,81269792080415079167205662801430),(981,8776880615681717),(982,215849),(983,3967926186343934476305),(984,5047132281687518225),(985,251872942174200592481661448),(986,213149250945457119538976776),(987,168721),(988,4421142121180902024),(989,251835034368034866154707976),(990,10421728492671524),(991,14535963430370824),(992,3248936218924930597405),(994,309901178673857531306322952),(995,5784594448765167624),(996,600601984681922019336),(998,309995626003514925958316044),(999,31990046377),(1000,217873),(1001,221025),(1002,219977),(1004,1089946233896313568776),(1006,605580760591413458534967),(1007,310057487953526715782819888),(1008,534560723849416888573454),(1009,7444104811787357206),(1010,261501598257505718394689544),(1011,262736326232063223860968575519),(1013,4566135544174960800),(1014,8176060716102280),(1015,309943892596958206085045256),(1016,7425594664651606024),(1017,4902699262808430600),(1018,5048294877796774408),(1020,9610149049670664),(1022,266408322059974804597120008),(1024,5048294879004733960),(1025,164663),(1026,5174640446951940128),(1027,309929715877012035715743246),(1028,331009061333201575221256),(1029,65385161),(1030,65389273),(1031,211743),(1033,32392699561),(1035,15277104639121),(1036,14320680915592),(1037,2584727013234393230344),(1038,572339655465946409349640),(1039,4349646102709226632),(1040,310019635234405368446863368),(1041,5931248489340129360),(1042,189257),(1043,605506973368070221881352),(1044,4185826770896364168),(1046,8775570234094216),(1047,9023792647082672),(1049,285751209104901316382829582),(1051,3248377667293301191185),(1052,310042849704372900868931606),(1053,215929),(1054,220001),(1055,5064512672290577416),(1056,17556950069432),(1057,59093657),(1058,7444105017945792022),(1059,7931148938610824),(1061,2036522729145606330150944),(1062,7614420870335624),(1063,193311),(1064,310019635234299815330594833),(1065,56988313),(1066,59093705),(1067,5930895336990870550),(1068,310057506400589445200900128),(1071,4620674970303431351),(1072,310057376984796506036653078),(1073,5588619768947823126),(1074,9024341599678105),(1076,310019635234406811556921361),(1077,8918789690577561),(1078,310019653681150062246256672),(1079,2731939867377985401352),(1081,310057488116362673229951024),(1082,572302581551510916963336),(1083,219921),(1084,2593951373742284243481),(1087,310042849596250774340381713),(1088,309929512908924833442311182),(1089,310019635234688496054077488),(1090,13287467081382),(1091,17144230544025),(1092,8177646238534792),(1093,221049),(1094,63266473),(1095,4619617374465769105),(1096,211767),(1097,9858301665751569),(1098,189215),(1099,1071498713975145902614),(1100,6651825255158429756),(1101,310043145429866935758635030),(1102,181023),(1104,2338006465987025648281),(1105,16591638313617),(1106,7768716035642925088),(1107,215833),(1108,4349645482219877009),(1110,7425597418674359304),(1111,1182414493840178429960),(1112,5912387943743653896),(1113,9023792647078569),(1114,31990046271),(1115,32392699558),(1116,3027305214730467299848),(1117,7641205044416096264),(1118,10454573979802632),(1119,11580473886645256),(1120,491772760759011932380168),(1121,444641437736455670080008),(1123,213885),(1124,4566419222476963997),(1125,310033848523619277302947876),(1127,280981766783286364615231496),(1128,302766015103750357985282056),(1129,217897),(1130,4494291260635955857),(1131,17143555272376),(1132,158730062684875426136091270152),(1133,1117904932640416608776),(1134,8989158439758520),(1135,9023792378643113),(1136,3249531540220275109456),(1137,491643489188672883141652),(1138,5336385690737336361),(1139,68569648966604368387401408060428),(1140,158763803633232849870605795350),(1141,16588417872529),(1142,15490781101718),(1143,2731995177280166185992),(1144,17143552639641),(1145,5912282390761606152),(1146,3027088584551784783368),(1147,11830236051997),(1148,3525620212121938199102),(1149,2584131728224009331208),(1150,4903334713961226760),(1151,4349399812913848480),(1153,280886912814082274111268872),(1154,3396510735566219543085),(1155,5912387944818446856),(1156,244619322999928422433835016),(1158,4602448501742333609),(1159,4185791311646372488),(1160,7714037110050409486),(1161,309943947955241182356581390),(1162,5930613860938320910),(1163,1985249482202976785),(1164,266408322059975768825154574),(1165,4902734449197720072),(1166,14595558822553),(1168,466355829811001131435992850511),(1170,6777925770113495096),(1171,1182630806805719032328),(1173,4620181839072576145),(1174,15485414748817),(1175,310019635234405988806193200),(1176,3507191623046515694140),(1177,5047450521585857032),(1178,5912387943475219464),(1179,3470243950140508111416),(1180,491939214682844135707174),(1181,7473407563739793),(1184,9023791841763503),(1185,8777295076093615),(1186,15284630548127),(1187,100),(1188,7426440260637188128),(1189,98368),(1191,127096),(1192,34275417766),(1193,93238),(1194,11547632702886468),(1196,4602449465562217662),(1197,66940591),(1198,110158),(1199,5912387875158394888),(1200,6345578553125150752),(1202,4620675452818796757),(1203,15490520017565),(1204,6345050786870100509),(1205,534560723603126686589448),(1206,910851220767870855568728143),(1209,9024343482935992),(1210,3396493003261564968465),(1211,310042849704513708018912278),(1212,15485548966545),(1213,4620462418813862041),(1215,4186143706600262792),(1217,4602340262917000342),(1218,3470171786993354181176),(1219,4620463864471720632),(1220,9024343482942136),(1222,8492721272868004),(1223,8777498953615505),(1224,8776399441987729),(1225,2584131375350436604936),(1227,7931145705829000),(1228,4566138643000941201),(1229,227656443917845223093838344),(1230,188521460095704698950605495874056),(1231,5912388563292660232),(1232,5066557911445057592),(1234,12940643480212),(1235,4902628894064253960),(1236,4902628895007711752),(1237,140131839012211230753402656776),(1238,4902735617562780168),(1240,7732053711886519335),(1241,15488910712977),(1242,5047096475618912264),(1244,4620671320913174688),(1245,2639454439249268456982),(1246,3248918204526689813024),(1247,718707517665513159639708168),(1248,4186425180905884817),(1250,5047133795805839385),(1251,8989156288065705),(1252,4619617649477892753),(1253,11547632567882265),(1254,13837356847761),(1255,7825662517788312),(1256,16378769001617),(1257,2365731365679314076337),(1258,14316375192209),(1259,6651189801317600265),(1261,5336526422049575432),(1262,402047797232024732310536),(1263,4903897666196349448),(1265,605580814740092440556049),(1266,5047133793517842952),(1267,1328167323805265728643592),(1268,6777678927470307896),(1269,4902736444482664977),(1270,4602588757791714000),(1271,3027142944406796274756),(1272,251787644375560563983916040),(1273,310085839895620683657399318),(1274,2861373321288970161174),(1276,5047026109963579912),(1277,1328167612598591835611656),(1280,402047797830572314991624),(1281,7443823335734807583),(1282,7443823541893237791),(1283,309943947955241180343315470),(1284,4349646653673000089),(1285,310019653681749229917724703),(1286,8777499090972341),(1288,23660400673),(1289,122992),(1293,4494256075186733749),(1294,8988605185348262),(1295,2372445799559985111560),(1296,3898617014799114888),(1297,9024343209509529),(1298,9023792653377585),(1299,4494257384354595541),(1300,3470171717243487683125),(1301,92212),(1302,88108),(1303,130174),(1304,77848),(1305,86056),(1306,102472),(1307,89134),(1308,79900),(1309,129148),(1310,73744),(1311,114784),(1312,293108887085042991672094768)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27997,get4 s27997 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27997 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7b818e3bb88a20548db238382263088c7e2008f01089c7ca3868ef20408eda0528ee21ae818e3bb81523ea8d463d18cfa36c8d160268ef62dc8a4a21a8a0a07b81062f184a206a822a3a882260c482ea51b84220e742273868ef205281023b68ee21ae818e3bb815236c8d1608a8ea22dc809a3bd8a4a2f18faa3518a0a0eb822608dc39e51b422b3868b720268ef62928bc6128810614f8a663a293f24a942271288a3a0ba83c20c78ed20b285223ae41ab3b88eda3a087ba51281e9063c7ca0268ef62dc8a4a0408eda052886a2828ee207b86ba04191ae32b818e2ed8f4633e81aa3a081ea03f83ae3b4839e2478eb20f18ea106ac7b249589c206a89b107bc7661dc876a3a08eee32b925627089b22ed81ab0a98c0624f414b0408eda0268ef60418e1a3bc8dfe3888aa62ae8eb23b88f021b080a606e8eee46b8cae12881aa0eb814a1d987720898e820ac911e0388e8a01c8e9a04893ba29982f24a9414b3868ef20268ef60408eda06e8eee46b84a22dc81060638da636c8dc2345894225a88823a6811e05287e23a241bb1da895248a815106ac4a20268ef63b880a60408eda1b08aba3c08aa604181aa3698db23d18d9633e81ba37081ea254896a3a08eee3a687b244741bb0268ef62ae8f023b881061d987721da8e823bb851e4478ed23a685ee118866506ac4a202981023b686c23c0809a3bd81063868ef20548eee06387661dc87423a0851e4478ed23a685ee11886663658d9a3598d2e0e4801e07c418f3868ef20408eda1aa86e21b78a3a22c8ea2055c53e5184153228876a47941030268ef61f28e1a3bc8a4a2dc81061ad86ce4c790163728e823b88706170876600b8eee023810247e8cf233e8d064538f5a3e981521f58c224c384a20558dfe2a98aba3708f020088c4a1f88ed223f9461055c4a200b82e20cb83123a841531f286ce1ad809a3bd90161708eee292870600b8ee24c78e82041810247e8cf20238b72250874e25488823c0811e2ae8cd60b88dfd040c7ca1ad809a3bd8a4a1b390161c1931e3a08b720eb80fe3b488fe32c80664c383320cb833d03fc3ae0268ef60f383ee51b90263a8409b04187ca3bc86b62b381023b686ce03f8eee2308ee2026886e25b8f022aa815200b81563be932229588f207b8e821d98ed206e854e0fe8d01055c15200b87ca3868ef21ad81023b680fe3bb8ee2026896e3c08aaa25c8e9a23086ce0418b262898c3605586fa2978ea22668e8249d8e8a22d84f204893421f8415703f8eee026896e3c08c36054802e3868ef20408eda3b889723a680a225081061d987aa3a081564938e8a019946e04882fa06a8cfa34980c607c83ae1fc41531f281023b680fe3bb8ee2026896e3c08aaa23086ce041909a44487aa2888a562978e823be8ea230d8999026c7ca38681023b680fe3bb8ee223086ce041809a42691121d987aa2958a5e27e8e823be8ea2220808e00d83f604781560318e8a06a8cf9026cef20408eda03f8eee3b888c2041802e05487661ea86f63a0809a3be8b720638f0206e8d0639181ee3b483fa36b41ef2dc88c21f294362478aca01941bb02393be0318ed20fd891e3a8409b3868ef20408eda03f8eee3b881521ea8e82023876600b81062c98a260558e8a22d81ba4a984ca04a87e206a8d1e33e91164ef80c60268bb23b483ae51b8c360d58f0106ec02e05487660408eda03f8eee1ea8e820558e8a3868ee202388c21b381062e2888204781aa33e93be031809a3b483ae05d946d06ac8b63bc8a262c9914e41d87e205c83b613880f203e8ed23ae8e163a441571f28ef228981023b680fe3bb8ee202386ce041923a3a883f60318cfa3418f5a39193b636f8ec22f68f01054c02e1f286b60408eda03f8eee3b888c21b3810637286fa3be8a2229789fa3a888820548e82019808e1df83f605380c64a987f633e41530408eda1f28e1a3bc86b603f8eee23086ce1be8a5e3a889f62808a223728efa04192763a284f24ce84ae3818eaa4e8946d03fc0fe1dd92b903fc98a1f28e1a3bc81023b686ce2b381061ad80fe3c08c4205492a63b889521f58e0a45390760558efa4058a5637287061f0802e01685663a28ea222a812a4c941573108b262298a262d68b9d054c0fe3c08c420408eda0418e1a3bc8ee22aa89521f58e0e38e8cda0eb81523b481763ac83d60f28e820558ea105dc302442415303f8f023108e1a3bc8ee22aa810625487d63838e3a3368e0a41d81023b68d7a0fc83fa51b8ea23a0939a12885124f48ef903fc1063868ef23b880fe3b48c720548ec24ad8eb235e8e4241e87d625089563a6862e4a2415303f8ed21f28e1a3bc8ee226281023b686ce2b381061ad81523a8923a3a284ba04a81763be901637285661f0417722a8a260e3873205d415303f8ed231c8ee226281063868ef228b83f212d81523be8b2622989ca52087561f541531f28e1a3bc81023b686ce2b381061ad90162958dca1c187c200b805a19c8e8a34593f1) (ReplayFast.packedGroup 6 0x9c828e3a294723bb80fa375412b1f28e1a3bc809a3bd80ce3a880223b8911a3ac80a603f844604581023be81061ad8dea3b688ae0d884da1b08da636c8e0e0538f0250e82e20bf8cd64a9812a04d94623a6827e25e8205053cab61ce8dc23bb896a1ec8e9a052c28e03940ff1d9809a3bd80ce3a8802211181160408efa0418e1a3bc8ee203880560178e8a3b6876a0d88eee36c8d121478d1651c8ed213b8b01008c09a3bd87ca1ad8e820528eda1b38b163bb8ee21de87ca38686b60268ef60528eda1b38b163bb81023be80ce3a8923a3a288b63a081160418ee2023911a3ac80220b882fe4a9812a13287e24ee8d16347874e3e88fa641b899e47e890e31b83ba3bf8ed22488ea9008cee21f28e1a0268ef60338ea24468eb20528eda1b3943a3c08ab63a0808e0408efa48e8e8a22d8a5204581061ce89523838e0a3808dc23e8914e00891fa1f880fe0ee84e23b48eaa11b8eb9052ce820338ea204581023be809a3bd81063868ef24ae87720d88f4633e81ea0eb814a409946d052c1060268ef60408efa38688ae3bc8e824ae8772045836236c8e0e3d18cfa07a80fe3b4814e0eb86c23968faa3698a321aa86d60338ea22c984da0ee8eaa2488efe05287ba0548e9a3df85463b08f022e282fe4c141530a491d9053ccba3238eee1ce8f01052ca5246f8b1229c8a0e2ae89f23c082c2309931a1288bb1033ce1a3bc81023be8a360458b260268ef60418ee20338eda22b836236c8faa3968d460538eee0528ed213a8bb22ea863e2d48aba05493b606288e23b041530268ef63868ef20528ed204081163be8ee20338eda0d88db239688ae28d8b2613a8bb218f8aba0658efe0538eee0eb83c20fb83da51b8e823aa839e1ec8a962808b0d052c14e3bb81160408efa3868ef23b880ce3b683623d18cfa0268ef6041851e3a0877207a814a0eb946e2af83a22b086123c085463a6414f04581023be8e1a3bc8ee20338eda0d88faa3518db238388ae28d809a3bd81061da86ae1ce8ed23c08b7e2ae8ac23238eb20ba814e2488eaa0b183b1053cef21aa8efe2a1890e2508f4d052c3c607a40cf1f28ef23b881023be8a36045809a3bd81061ad86ce0338e82052946223d8eee0608ed205383ae107843647e8eb23aa8cfa0ba82c613d414f0608ed21f286b63bc809a3bd8a4e1b3814a51890a61be876623d8eee0338e820408efa28d814e0f1946e054817613192a5053c1823b487ca38681023be86b63bc86ce0268ef6052946223d8eee2298a4e42986fa1d980ce3a08ee228d811604191fa33e8d063d68fa64ed873a3b08f022e2814e1418aba1838c8e1a284963058b0a1528bfe2f741831f28e1a0408efa1ad8ef21b3809a3bd814a51888f63bb88a60338e823b88116041837203f8d0647e415338681023be88a63b8809a3bd81062b081763c092a630e89522d690b1052c0ce3a087ca3868ef20268ef629386ce3b881023be8a360c2811604186b605988b613c80661c087661e98eee0ce91b651b8ed22b0841e3c0817626892a5033c7ca3868ef21b38ee20408efa28d809a3bd86b61bf81c21668e8a42a886621684f23bb814a108844a0338eb23b482063f38e99052c7ca38686b63bc86ce0268ef616690aa3bb885a21988861bf8e8a1eb8a4e3b881160408efa2c980e6052824e2e88e92397827234692663a6414b3088c3a2c48aba3c041170268ef61f286b600b81163a8804600d8eda3a086ce07041171f2802e0268ef61ad81163b686ce070923a3a080323a241173868ef23b8802e0408efa0268ef61aa8a3222b803a0108e82518844603680e20ac82ae0a587663bb8ed251c92aa31b8f4a3e041030268ef63868a4a0408eda052802e001800200e80420118e825188ea23b884464788cc6045853e45482fa03680e23b48f023088cae3ac827e1d985ea3bb8e9a2288952489414b3868ef20408eda1aa8b7205282e228681523b886c20638ea228e818225087421d688821b8811e45f418f0408eda3b88e1a3bc86c2052809a3bd82fa3ac80a60638c7e32b8f023bb8ab606e418f3b88e1a05282fa3ac80a60bf92a60408eda1b081520b8809a3bd8a4a2dc81062f1811612894023a241830408eda3b88e1a3bc86c2054814a0b886aa0268ef62928b720418a3a0638bc62ed84a206087661b88faa35183120c783ae0b082ca0b18eba3aa84720d941830268ef63868ef22928b720548bb62c68bc612881023b68a3a0528a0e0b886aa0418b122c183ae29c919e06082ca518852e3ae418f3bc86aa32b8c963bb8efe228890e3d341532318eee2358e8a21688662218e1a3bc814a28381023b6809a3bd8a4a0418ee21da86c24798db23d18d163838cfa1fb8e9a08582060548f0231f8d7607e81e1054ceee3b68ee21da88022038c223b4828a06a414b0408eda0268ef63868ef2052885e2318dfe3888eee2a98aba3ac8ee23c086c202981b9052c1023b6809a3bd87ca3868ef22928b72041814a1ae886a2828ee2)) (q (ReplayFast.packedGroup 6 0x1ca40bb44694264a3815651e80222898466518803222780ba09783fa13b8c6a0bd93ca4fd8ee102ec0221199462227812e44694260be81564a580ba10383561b2839605d849651785ce4a98c362578e79119ca5e01884663f69295119c0624a3911a5098a260be815651e8a5e008882e1f383fa31a84663b8818222e8a7a2018a0a0e783fe51687964344467446942631a815651e83fa4a38a260be80220308472128852611994561258b2a0ff90e629f94590c7d11a509928e0be815651e8a5e008882e1f3947e1f087a20c7929e2238c66289849e51880622018a0a0e783ae10383fe4a5945a29f8aea09c8e423b8907a35f449f008888e4a3947a04b80320988e624a992b6517894a3778b5642c8e0213b908a02e431f4469426055947a51f87a21f082fa297802220b87ce405831e127864200b806251884da2f08b462029456282839e0ea83ae10385ce4a584d22ef44db44694260be80222dd8a064a9839e0ea83ae10385ce4a584ba2ef44cb008882e1f38032224873e453912612ac4ba13492a63d59455127d11a509815651e8022128853614f929651882f60fe803222491264f38ee10c7c02220b87ce3088c7223985364a54157017841203887ae50987aa51f8766036821a00882fa4e6928e0e783961288aa62b185ce19d945e4a58c461248e720c78892055929d124cb562d8929e14492a50bdc02204b8a5e1b284920eb83fa51e805e03680e208687661ea947e2518c72224899e3838e0a4538496374800205f84a212e834a0bd92a5125caa63e74493008812e1248aa61d187562aa945e0be92b60e783aa4a9841218c947a3a780320979335124c0221b2812e124947a1df808e1198032097847203182e23fc4493008841201780da038821a1d987aa51f894631c88922678e0e38e8495119c0221b2877e0238dc238b8466518803209781e1119c2fa4a380c2336853e31a929d030ca5e008882e1f3938251e877e0308aa61d58aaa0e783aa51783fe18c862a3a792a6058813a08e933600b80320d1946220682dd030ca5e4e0947a023877e00886ca20b87ce119834a0ff945a12484723708ffa33c8e2e00c80c251894724cb947e31c8497336928d11cc02225784725174493097826a094946251f932e51c447300889623a786324a84467023877e29780221b2882e1f3802e018946209781e2031894220c8946257896233e947e5178e9e45388da18c82164f2815e13b921a4a7446314d8a5a0be839e0e58a0619b8bc510dc89e22394620ca947d0edc53e5104183509876602f8ed6008882e1f3838e3908e3641d928e06094560ec9472171947649b84a213b94624298062510932e1f043b343b907a1d980be3b58ee200892d24f5947e1ea94790e3c0be3b58c6a3b88aea29e8f110b3c76602f8ed63b880221b586c64a386a60e380da0eb844610a94261ed945a29e8a2a0b3929e2258c6a44142cf4a3802220b87ce14f905a2968bca51594760b38e510e3cee2008882e4a386a61b186d61d980be3b587ce51e87ba1ef803a22e9086446946e02283ce3dd8a324a7853e32b8f721a14373008882e1f384ea133929e41694550d6c02220b87ce13a84ce12d929e51592a623b810e0d6414b1ec81490dac7661da80e60ac947d0d9c0a204e896235543630eb803e008812e0fb83f20f083da51e942651b945a29387ae0d893ca342914e4488d922af8b120e8839e4cc8c22173830251d865e4a9856a4318ece2d8862251743632938022224889e51f929e32b92810d4c2e245b40233c287120088ee90afc21a09780de51e40531a9878a28e80523cc41b7191816606d912e0af8596515433f22680424a394261a98a2a1e192be36c8d164f2833e13994650cfd4261e1928e28a8a7a1a980422268712296833e3c38c720ce8c020eb83d22a98f9e3ad433f010889a1c487ce4a3942640686a628a87864af8db234593ca13484ba3af8f563b140fb1398a2e29e8c5e16289260e68e6a36589ea03e433b1a9904d0ccc96630f8b5622784ee026909e492432f1b18a3249a419731b826a1e483ee28d81950c7c88e2658ddd0b9c6c622290ae0a8c6c600e91e509cc79209a83fa2ba8e4241e90ee15c8909093ca2e0bb83f200f8f6508ac05a51041170118115089cf4207ec04247941ef0bb93e1078c08e0fe8ff9070ca323f18da6392930a45841bb3d18cfa07a401b0fb84e6226801906ac2ea43741974258f5d063c7aa423418b2a0891644c41832ca945105bcd5e0d741531b18a2a4f7414f4d4831104dc24605b412b13182e60c4412313c9265045c2ea33541070bb8a45040c00a0e440ff160910103ed1a63de40cf0bf8f3d026c23217b81f1008ce1a3bc81060268ef60408efa04580ce3a88a520088ee203f911a3ac812a1ae86ce2868eda0d88da636c8d1638380fa3a68f7e3b08122518850e454412304887ee1f88eee13b851e3b440fb04581023be8e1a3bc80223b8812a1b38eda0d88db21aa887a21a8b26081902e) (ReplayFast.packedGroup 6 0x2d18479069c0d600880be3b580ba3ad83d20608f0e3b8878e31c818e3b181420bc85da08a8e8e42980624ae810a0aa84a206b893a06942ab035802202f8ed602e8eb60f481823c38ee21e38c720638ec605082f2176822a3a3810a429806229e85a63a7826e06b81ca14f855e3c68a26497422b099889212e866641c8e12366418f02f8ed60608f0e31c8ee21e380ba3ad83d22978a7a008818e3a38266224822a3c68a260e384ee3908e1233b422b0bf80d640585122dd8bc21328b463a1805e414418f0bf81822978ace0358062429850e063929e2dd8d0e1908b4641487c1063c0d642980be3b581823c38c723b8878e02e8eb60f48a7a0088a26223838e09c8e423a1907a08a92d23a5418302f8ed60638f1a06084be13b92a61458e8d060c0d60088ee20638f1a02f8ed602e8eb60f48ace289818229788da1658a7a0aa92a61458e8e22784723a1805e03780e20af82a60a3842a3a58e9e3ab808217985823e689ea3ef45170bf80d63b8818e3c680be3b580ba3ad83d22b38a260608a5e236859629e80620ca850e423834a0d18e861a784520b0879646582d22ca8ebd0aac02202f8ed60508b5e0bc85da41c90c210d889e3a188ba3a3418f29780d6236859602f8ed602e8eb60f480221668f1e16b82aa3c885164868b6632084a214f8ec62ed8e8e05082f2176881e19692ee366883a3468f623a1805e06342ab02f8ed6035802229780ba3ad83d223685961668f1e16b852a0aa85a22f08b522848b763b181420bc85aa4f945af035855e162857e3a592ce3af45ab03584ba1298e8e3af806241689ae40c45a303580ba3ad80be3b583d2297859614a85ea2ab8ee229e8b1a2d188263af857e1688662196821a1278e8e01881ad168cd963638e3a46392622b842ab03580ba3ad80be3b583d229788da165859a3c7852a0aa8bc514ac02202f8ed614484923b181420bc85290aac0d602e8eb602f8ed617a8aae0088a5e0f488da165859a3c78b522dd8ec605082f214a88e61d987aa0aa808a3a1452b128852a4f9857e3af459b035802202f8ed6326892a2f28b3e128851214a8bb63b18ebe2d48b6605082f21768f224f99072157857a08681d23a5459703580be3b58c223178c6a31194764a792ca3c845734af8a2a509456f2cd920515acc2231994464a7414f00d8fa2469814d012c03609a83ee04b889213991f63798d163518fa20128311159c3ee158c2ee12d8311154cb5622389461b287762aa85524908e4237b80121d845531b28e5a3978dd20048ded131c7762aa8ade4eb8ba5070c6c22d7814213181c1153cb8242f452713984f21308ed64a785263b144d31348ebd152c2ca46845470a38e9d0f8c8de330423b0f89041021c13a021823a404454329291b914bc4e62278a3e43c8fe9149ccb20ec452332192e5145cb6632092e5142c03a48d44ff0a18e9d13dc14217682f22c844df02283ce03144db32293da12acb0618e8b11119c27e3a743b725d8e9d0eccb7614292e50dacb66279432701186ca0fb808e33a43233a780864d341530548f4a4b440ef0b180ed04fc89a1dc82a23d18cfa369808e1b2813e25182623708ad207a431f2968af90bdca2e0b284ce31790410a0c8ee0ed41ff23b8906245891a51d914251c41ef0ba80460458fe1014c02220b87ce01186c60758d3644881fe221883e20e888a225889a51f929e5188a4a32b8b9a43294564a982ca0bb81ee12385ce0a0946e2af83a2108947a014808e3b8428302985da02f929507fc04600881d634d8d623518faa1b1830a07f827a51e926a3b8876a1d2874651f8282108946e0ba81160e4811e04b813a17394623a782b208042831d986d6038836a01c41d70c981d60c8427b1e287723b841ff011921249c81d70b182ea516946e102835105bd29613a928e28c88960eb83c251b8abe0e783a21b180460d48a020c085ce4a98b5e05090c64308d823088db22c48766479412b0f18129055cda62578dc104fc262013915d04dc60a0a081fd030c2ae03640bb008882e1f38a5e0be831e23680ba4a780c24a5840e2478a060e740c302e929e44694260be815651e83fa04d946214f80c205b4137055947a44694260fe80ba4a7802220b87ce0c788da297803209782f61278ee21e5813634690ee119936904dd11a509815651e82f63b887960fe928e0be8d9a390813601f945a0ff839e2a98ac613f8cd904dd11a509815651e82f63b88796297802220b87ce0c788da02e929e127825e00c812e0fe890a3da8cf233e8832407914e4da80f204d947224b81ce075827a1578e9e19a808604f8c460e6d2a64ad945d04dc032008812e0fe882e1f3839a04d9476515852a2f2416f44694264a38ee229e815651e83fa02e929e008882e1f3831e23682fa297806214f8a6e190834a2f2932e0b083fe51d947251683b2162808205b449f008882e12a87cd11cc25e00c802204b87960fe882e1f38aea3878e4234590ee05c84674f58e3e03c94723a7827a))) (q (q (ReplayFast.packedGroup 6 0x2dd941a3c38ebe32b944e03d88164e48e9505ec07a3a980be3b5831206a8eb61088351020c7ae0438a4e01e8ea60358ee200880be3b5880603880de1ae83ae108843a3ad8eae0ba8a920b180823a3852606a8d463468cce4f2809e2248e9e0a38f0d054c0d602f8ed616085761618e963af85c651d40830a5827e3a58e9e1608082027835e3548cdd043c07a3a98ee202f8ed6008802e00d800200f8e863a387ae0ca80e20378f0e0eb842210e829609f8eb63ab8e963a78a920b1808216085e625391cd01fc07a3a980be3b582ee12d816a01f831200b80363a187ae03884223ad85da0439006054407f02f8ed601e8ea612d816a29380d63b88d4634e8d3643b8d52448810e17385da3ad8abe0ea83a228684221028e863ab8a920b1807e242835e1d9879216088063c38e96069806505ac07a3a980be3b583ae0fb83623a191d63a3415300b803600f8e863a387ae03880de0eb843a0a5822a195410f02f8ed601e8ea612d80d60bb8a4e00890c61218b522d78b624a78f224058aba31f8bb62d18b3e2078ebe3c782ca15f845a3b3810e00b80361c387ae3a1410f02f8ed601e8ea612d82ee3e48f363ad83ae18883a101ecee200880be3b5807a3c5911a3ad81523a3810e0608e8622e83ce022934e33c8cf64488d5205e8ede018816a3b181420bc8cd621393ea0088ee201e8f164468eb60608e86022810e02f8ed60f381523a388ba4d38cf6354817a3b7806205a8ec60508cf20bc8cd620d8d063e98a5212884be063929d05ec0223b8807a3c5911a3ad81823a1808a04380be3b583ce0548e8e22e934e33c8a521b1817a221883e225888a335929e3c382f232b90ca4a9418304381523a380223b8807a3c580561118d4203680e23b7821a0ac829609f87661a986c63c38e963a7888a11a410f0548e8e0088ee201e8f164468eb602f8ed600b810e3a1844635080da0388ede08682b20a5827e1d98f0e3a58e9e222891a179894e264913a2f8410f0358002001802e0548e8e0088ee201e8f164468eb629480be3b5803a22e83ce3b790a6043929e14f90d623491ba1908f1e3c38f221d98916318894a17a92c23838e023e98fa24078d9e4f581f21988e963a7855e0429349043c0d60548e8e00e8ede42980223b8807a3c5911a3ad80be3b583ce22e8002002802e294810e12884d612f8ebe4a9881a13e82d205a81463ab8d5e3538e9e01f90ee34b8d621798be22428392250894e25987662a98f0e1368f21043c0d600e8ede008807a3c5911a3ad80be3b583ce0548e8e22e800a0018a520438ec61768b5e06090fe4488c6e30f8c563628f0e3c8947619581a61e98c762a5822b47b8e95043c0d60548e8e00e8ede4298ee201e8f164468eb602f8ed60f388ba000800a00b8a520bf850e05a83460d28d5e3538d5a10b90ee3588d963ab82de01f85d6043881a2428ece05187661178e9e1c385e62078476195418317681b505ac0d63b8807a3c5911a3ad80be3b583ce0548e8e29482fe14383460d282c210b8eae0b78a9201f835e161858251d85c63a5415301e8f160608ede3508e8600c80223b8807a3c5911a3ad81823b78d423a1808a02f8ed60f381524d38cfa453816a4008f1905ac0d60088ee201e8f164468eb60608ede3508e860228a5202f8ed6405816a127883620e889213d8f0e4a9851223441b70bc8b5e123416b035815204b911a3ad9016127817e3428d1e4488fa606385123b182f2176848e17d8b522138f223358c7e0228bb63a1881e05a418f03588d246e8f0e3c88c4a2528719060c0be3b580d60088ee201e8f16054812e4468eb6010889a05e8e8611181823c38d121ec814a3a580e6063832e483929e27389d606d418f03580223b8807a3c5911a3ad80be3b58152010889a05e8e8611181823c3814a3a785e60278d123a5812e2948da636c901e34581f24f2903625984a24a791ba3c84183008889a03580421b180be3b58ee201e8f160548a521e0903a07e929e36c8d1638393ca12891ba4de8f2105ec78a1378f6e0a84153099825e0928f0e3a18d123a5407b0358ee200880be3b58ace0608ede1b1878601e8e8e010812e22681fa36c8d160548e96063821a0998f0e24b81ce03c81121348179063c0221b18ee21e1889a07e8db23968d160108ace02f8ed64ae833e2e48f19054c022226812e0108ee202f8ed64ae824a40d833e4a7407b0608ede28a8ee21e186a629e80be3b580220638e9601e8e8608a82b20548f0d08ac0560b380dd01ecee21a980be3b5802200e88ba01e9355063c0d60638f0e069c29e1e7418f3b78ace3b88022262888a31c87b609c93aa3a141832b380d63b8802202f8ed629780ba3ad83d20608f0e1e38c720638ec605082f2176822a3a3806242982aa3a581a6223929e14f86420a087c10aac0d600880be3b580ba3ad83d20608f0e3b8878e31c818e3b181420bc85da08a8e8e29e825a4b48e0e3e98e3a3678aea199866228984a615785824a78ebe3ab810e) (ReplayFast.packedGroup 6 0x3c18ce22d48cfa2a784de4a5404b00c928e01e833e1f3802204b808e1b28a4a1de804a4a58cb20ec92a641f82a90e3ca261df8ad50d7d28e01e80222d5945e2d487122888a3228d8a2651a94663bd80ce14082fe110903e2ae8c8e1bc8b110d6c02204e812e04d94610cfc82e008433b0a0840e0e5432f31f8a622c4432306086950bdc0360f182d50b6c5e60b5ccce48842cf02284f50b2c07a3c442ab1309125089c88a1b1804208982910a7c5e6461429322482664f2428f0d68e9d04dc1363a7414b0528e9d077c1de126427709d8e9d0a2d02e3a742871a38e9d082c20a3a741f707d8e9d0a0c6123a7415b077815909fc2923a74273077863509bc62e3a7424f1828e9d081c2063a742170858e9d083c20e3a7423b077898508ac1de26042030808e9d07fc6323a741d71898e9d065c28a3a741630778161063ca5a240418b0bf921d060c61a3a7417b2d5896641941470518e9d05ac8e23a74153285910d053c2c608e410f00d83f60c440fb23787dd035ccba020c7a62c4407f4e78e9d01ec02202f8ed63b8807a3a9807e3c583f20208e8e00f814e0ce8ede05a929e4058ee2035807a3a980823a3803e00880be3b5807e3c583f2053833a3b7816a4a78a5629e8a2e043812e13992ba05488923c3817a4288e861ea81823a580fa51d8c9a0e182d646a8bb5060c2a624b81ce03c811247182ca3af417b03580823a3802205488923c38ee205a929e01e8ea600f80be3b5807e3c583f2053833a3b784e629e821a097824a3a18e961ea892e46481ce3c781123af82f61c58549054c0823a380be3b58152092817a3a541533b880d601e8ea60208e8e00f802202f8ed601f8f160fc814e0ce8ede05a929e2958a7a28b810e04b84e63d990a23e2824e0ba8e8615781524a98eb63ab8f3a10182d905ec0220358ee205a929e01e8ea60208e8e00f80be3b5807e3c583f2053833a3b7812e139821a099825e3c38e8624b87aa07381d246480f2044855e3c78ebe0b2856d05ac14e035807a3a980823a3803e02f8ed601f8f160fc80222278f2a3af816a08682660928f0e3a5892e04481cd05ac89e139803e0fc8a2e14b937e472414f03580220208e8e04b807a3a980be3b584e600f807e3c58ee23178c6a31c94764a78f0e2cf901a24a85962958ede1ac9172226882a36c80f245d408301f8f1602f8ed60208ede429814e31a8596295929d053c0823b780be3b5807a3a9807e3c583f228b8ee229e8022053947605e8e861e5816a2ba417b035832a3c3878e2ba8e4241e92d23a5810a0a5816f24d81cd053c0823b780be3b5807a3a9807e3c583f228b8ee229e80d6008814e3908e3641e8f5a05a8e86016832a3c392d23a5810a0a581ca0dc855e3de89ea062416b39090ee39180be3b5807a3a9807e3c583f228b8ee200d879622e93d64d68f5e3a58e9e09b8359053ca822ba8f0e1e5832a3a1410f2c68b462cf8ebe3c782ca133857e3de8d3a4638a8a1c98be9020c0be3b5807a3a9807e3c583f20358ee2008804645c833a3ea8c223178c6a3118d4651d929e3c885622cf88ee2db92a501fc07a3a98ee200880be3b592ba01f8ede1b48a3a1b1810e02080520eb83ee05b83da0f0814e3a1929e3ab8eb62928abe4a18ec6050816a0398b124cc82b231f8f1e3c38f22245888a2d88df105ac0d600892ba01f86d23b880be01e8ea63b78a3a020805205b929e2928ed60f08eb62af92863b181420eb83a217383ee3a1814e04380461a986b21d987b21098f0e3698db222281fe4488e0e26488464314083043807a3a980d602f8ed612d84ea4a9929e23b8081053c0d604380be3b588ba3a1821a01e8ea601f8ede0118ee21a992ba1b486b200883ae05b83c2194864a039929e3ad87661ec8a4a2af84263c392863698db222281fe3b19122383814236e90c5043c07a3a9807e3b78a3a3b8802202f8ed63a38072139889a4e5805236c83ae0fb8d163a194224e2407f01e8ea6035802202f8ed6293807e086810e3a3803e099825e08c824a3c38e863a78e9623687a60528f26451892e0eb8f1e3ab89c60b18cae3c685262c7410f08688ba39b8e8501fc07a3a98ee2008807e04b813a001801200781423a38e9e4a990a6020816a0c48d4643b934e3a187ae016827e037408301e8ea603580be3b584ea133929e5068ebd01fca4e01e8ea603580be3b5807e4a9808214984ea1338e8e4a78ebe4299419020c07a3a980be3b580823a183ee3b8802201f92a6293814e383817a429810e3c38792065929e4328c2232592c22458f1d043c0d605e90a60208e860438ee201f92a6293807a3a980be3b581a63a581824a78cae43241830fb814e3658a361f981d651d8d463c990ee0a1832105ec07a3a980be3b580823a183ee3b880d60538d16043802201f92a62938e8e0198fea449929e3c38b761e9908e207944d020c10e035802201f92a6293807a3a980be3b587ae020805a3a385260d8817a3518d1a3fa93ca4da929e2218892)) (q (ReplayFast.packedGroup 6 0x1b5882e1b486be3d1898a1da894603091e607e929600b800605b94620368dda34a8d3208684662d48dd23e9822a2568aa6267945e3088c620338c1230794762f58271084c2124a5807a00886be1dc8f46023803a0a881c2221883e226889651f8ce2518929e32b8a4a43292a60bb82f25198237446946d084c07a00886be1dc8f46084808e00e82a2110841e20f946651b82270ba8ce1084c07a00886be1dc8f46023803a0a8883e226889633894624a782e24438a062dd839e4a982f251b41f751e807a00e833e1f380221dc86d650987be28a81f63d182a24cf889a225947e518929e0ad8cb60f8881651141f701e808e00886be1dc871238d81f6517835651b83d60c541f72578aaa37341db1c4844a0849425071c0220b289464a386c626281c200e8002011816e51e9466104844651b8fc250941c30b2876a00889464a3888a1b1882e1f391e636c8e0e070821a096826651c946204281ce24189362638c6251d41c34a382ca1da80221b1888a4798db2383882e1f3915e4de8c2231c8c6e318945e509929e51d8b6629291ba2cf8bb612888ee089946105bc6d600b804200e8046518947a51980e203687b608684664468be2179946d04fc0220b289464a3888a04d80564a9946605081c2422929e2d4910d030c0221b181fa479946200b80c1046c2ca028802204e876a4a3882e1b586d222286c6502908a2a9812a51980460468cd2479412b2d4882e1f38a522a78a1e4a782fe0ec411b00886c6011811600a835251b406b046806a008882e1c487c6251808e1b2877a26280ae00b800600c803a518946a29780ba429946e4a3812a50987c23f08ab21c39296370881e38b856a336412b4a380ba51b90a62978022109929e223812a04f92a62d78fba44d929609585320a6947104fc2fe143903e0d28a6a4a5842e0b7881a503814504aca5e008882e3148c6e51d9296248844214c834e07182de3f58ca6206816207d411b4a3806a008882e1c487c6251808e1b2877a0469426294911a04a946e5188262224812e0d091fa3fe8fde1288cf22ad908a5178b8e46e929d046c06a008894602386ca1de811a518826204f8ffa51a8ab202e946d046c06a008882e1c487c6251808e1b2877a046816e51b8fc22ac92963fe8dc2086825638b9472336810a31681da51d416f008871210380ba4a592d63b6411b00889461c4811a51b80ba1258eda2228a2a48b411b01a8022251808e1b2877a3f08ab24a58ffa3708532086823e38b811a336945e3088321054d28e01a802220b87121f1894602386ca1de8036054946e01294262ac8a2e3fe886208682560988c5a51c946251d810a05b404b00d928e01a808e008877a04a94620d0804a1cb415300d928e01a8022251808e1b2877a08d92960d5817651792a605081520bb802a5098aaa368423700d928e023877a09a91fa3fe8cfa2a98f5a0e785620c092a501ac06a51b82364a583fa0fb9426446946508dc06a51b83ae00889461de835605d928e51792a62d8814208d82e600d946a02cc0ba519406b0eb802225186ca1de83c60f583ce0ee946650992965168a5224894764a3806a51882aa4a7888e314835e00b800602c81c644d83b32d792a50d7c3ce4a583d650987120ee945a24894760f194664a3806a51882aa4a78c5229483ae00882364a981c604d806208f915e3b6406b0f392960f194664a383d650983ba516892251d8a520eb802225186ca1de80ae0598262224812e00c82364a982fe071846e01a94560f6929e1388c524f1835e44d42370eb808e00889461de814208d929e0aa946209888920fa946e0f183d60bc94660ec94250fac1421b283565178b622158f0637482e22a9839d0aac3ae0cf87ce23b82aa32794262a683f60fa83d6519945a51b84620db423705086ca251888e2d788563c18dd20b882f22a9823504ac0220aa929e223808e1b2894643a929611692a62d7812a05082e63c1946651a82e22949411116c33e00890ea4a5888e251898a04d822a08f88423fe8c2230e8aa6153945d0aac08e0cf87ce00886ca29288ee109946600d81524a98b76432941a4438c2232594564a5947609a84ce0fb857e33f91f9054c0360bb812a0508cd64a58d36159412b4a3807a1de833e1f3802225187121b2814200d82ee3398ce23358d163738d360aa9462054945e2b0946e0f1812a0c48efa1288541054caa6050928e01e86ca25187122d88ab63c1946e223841e3be81520e744274a3833e1f388ee01e877a008894614f908251784264a98b6202381420b9845a51a9296018844212c445b178928e01e877a00889461b2911a51b8ab60f382f248c44274a3807a0cf87ce435947623b853e420945e30b877a00889462dd941a44394564a5857e09a86ca023911a51b8ab617a83ce37092910f6d28e01e833e1f3808e4058a4a0088262224812e00c804a51980ba51b83b20bc92a62dd85122a78bc64a58c220f38fdd0ecd28e01e808e0cf87ce00886ca1de8946) (ReplayFast.packedGroup 6 0xeb83d203680e250987661eb87b204a946a51f8042312888a5189226119422b00a85ea00280020e482ca35a8d2e35b800200b802225787621d980de0868be2151846651f94622ee877600f946a5098d425194217517802220b802a17a800a00080121f382f600e83ce519946a0e48d6e0808e7e0b2929e2578b5647c42034058a5a4a3807a00880ba1b2808e51b83ce0808216004945e17a802a257822a00280320e4946235a853e1d88766190422b4a3807a01a947e02e946e02380221b28a5a0b582f24a985122dd88d24b9942602c943d085c2024a3807a02e946e0f3806a51f808e00886ca4058a5a4e38b66320921a14f8bb64a9946220781420bc8032097870e33887662bd42034a3807a01a947e02e946e02380221b29016296802e018946204b849e080945e48692a60b382f220e8cd63428f61080ca5a405928e01e8062518849e097802e02e946e0f3806a51f808e00886ca00a895e3fe877e50988d212485120b392a5061c0ba51b8a5a20b87ce14d80be0da86ca029928e517802a257818651e806a51f88d20c78aa202c9426285877e0f592fe00b8ff9061c05e10f84b105dc20e09b815d052c88a07182ca34c89461da914904ac0222528966052947d03bcc3e30c8c464a7947650987b20e14013008882e517811e04e814204b92a651880ee17381d6004802a51b40ef080821613f897d00acab60b24013008813a04b946204d929620f8852517802a51e801251f826a3128cca39c877a3b8401300a947a008813a04b946204d9296214884a001801e004811e20b87ce51781a613f94720808252075946e0f3839235a8d6e43b8e7e4d380c6303863e1d98c320e1947500ac02204e812e51881364a58852212801e004811e20b87ce51784660a2820225f81d651b802a0e48d6e39f8c0e30c8c4651d8ca2509402b0eb83d20529425009d28e01e87761c4802225181865198a2e03b92a600a946e05d86060c083ae10684020ea947a3aa8aa602380360b180262b7402b4a3807a1c4818651980ee4a9835a28b80221b2882e1f189461dd80a60ba8ab20f28da204a802a2b98db600f8c6651d9462327929d061c0224a3807a1c486ca20b87c6251877601a947a10f80f6060945e31085524a7818651b80a63738f46030946a01784b1061d28e01e806a51e843e00886ca02e82fa0ce946a5028da603040ef008928e01e81421b28a2e0bb812a061946e08a875e2aa945e0d5841a03b947a3518036333422b4a38a2e01e87762b7945a10083565178c422b58a7229d836e16d9475061d28e01e87120bb812a28b80221b2882e1f189461dd80a60618ab23198c5a368929e51d8d4a3278556518412b008928e01e86ca2518776390812a51b80a62ac876104ace363d68e2e4a38a2e008807a1b2882e1dd898a03b81520d5947a517897e2aa940a065828208340ef4a3807a1c4841a100947a3aa803603b40f701e812a50987761c4802208a882e25187c61b281823738dd23d18e0e098946e3f09296030946a01784b203691c24a740c303d80c1098cac63e7418301e8ab2125946d04ac07a2ae802220b894635086ca51a86d2033876a03d8d260719296030812a369811a3f18196060811e0804257008882e01e87121f1822208b9472069946108fc07a00880ba44692b62b182fa51a94264a983a60e783aa1db81424a5841217381fe070947a258918602c947d08ac07a02380a6028947a51b81fe2b184120e8421301e802204b86ca0fc8a2e00f84e6077945e05b91821d780a6028858e51b81fe31c8c6a2b183aa51f929e28583b64ac41df28b83f21b2895e2aa8c4636b858e4d88e4105cc07a008877e51e877651f876e51a832a518812e1d286ca0fc8a2e139918205bc2ea0bb946e056d2b64a9411329d807a1b287122aa8c2a044946a03a9366519841a10c803e51b8eaa0ba8ba5044ca2a226904607e40b3008807a1c486ca20b87c6509821a023877e02c9462091825e08b94724a5820a24b81ce074859201f945e044855e16c85ba3b389422aa94563aa94762f48dc22cd8a7e30a8e662f940b3509807a1df871202380221b2882e1f1821a42181a651c82520889296082945e2aa895e1d88e4202c947630a8a76336838e0eb83f60f5929e17f9466118946d02cc07a1c4808e008895e509877e1b28aaa1d88e4242180ae20b87c624a8c9e32a929e2718a261ef8dbe4ba83f602c946d03dc88a00840cf008821251e8f5a0338886226888a225946251f929e0ac87b21478a4a32b80e6037929643283ae111802e4a9856251940cf01e86be084947a3d68f4645380ce519804628e91e645887661da89ee51f851e4a580f651882b203983ae108831a0ba946d03dd4661b5816613980720af9389033c07a1b5882e1b486be084947a4538446446946e02980ce51f87b2052851e34480e2039896204e947200b80560868dda338946205681724e28b520b8848203d84a23cf92a60779455033c07a446946e029821251e8446)))) (q (q (q (ReplayFast.packedGroup 6 0x1a947e069947209480ba51b800e04a8a5e001802e020811e06292a5047c4be2d790fd020cc2231a94262ae8081030c2ca4a3802220b87ce06994720499296094805251b82624ad946603092a612d814201e40531b280520ed84fe0f3808e081820e04785ce33582d633c874613740530f3808e1b2813a25880521d1829d049c2ca02380221b2928e20b87ce06994720ad820a324835604e825625881e651b8ce606c8d2a3b381f218085f21a585064a940c3030811b0ca81070069469030d4660eb947a0fb83c60fd929651b94262af801a0e7946a28080d5025c02220b87ce097803204b810651a809651b808a0b286ca03084de33c8cfa335914e0ba94660808119030c022041946a20b87ce0309466080929e13b8125030c10651a809651b82ea0304127008810651a809651b82ca1df94261de947e1d086ca022812e00c825e2278fea342901e3f181322d48b564a9945e2ae812605a411b400929d041c106519811a0fe83ce08d9425046c27a008889a097928e0b281ba0a841070c28019025c02200c825e02e946613983ee025947e0a48d163e891fa0b2409702e946602b8166019802204b882e1f382ca1c4808e02587661df908e3bd881e29380c24a388060b882ee05b8abe28492a651783aa51381d60cc929d025c08e00886ca0fb84e604b803209780c633c8cfa3418cd645382e20bb93ca4a988324ad8da25178aa602581d60ea40d302286c609e8ff214240c3008812e00c84e60fb928e01ec07a0c486ca0239179013c0c23088c6e31c8c4a318929e0089426517947620b804e29287ce5188b3e23b8af1030c26a0528021013c04e070406f13d92a5014c13a0b6401b0b2806e509801a4a580521dc876a51e8093147947d014c01a4a5928e01b94260338d2633e82ca51980221b1805204e89620288dce2a9807251e804a51f825602481ea07c946e0eb916901cc0ce38d81da147947e030811a369405300692964a3806e50980ce38d82ca519804600886c61b5805251e8196076851e036947e01c80c204f8da5014c2ca008808e012947e082945e2578dce2a9802a51b841e0a083a1006d28e01b94260338cfa5198a3a0b2804600881c251f81ee51e877202383ee006935a0318052518821a0a3406f519928e28e82ca01180221db806e0349296070821251f946207b84fe0a3947a07781760c940d301b82ca1db8ace4a3946601180221b1802651f820a517895e2aa80d251e808e0fd80fb02c8ff9034c06e009947e09f82ca1db94664a38a3a01180221b186d6034946201c889a03686ea41281d9034c2ca009947e082945e2aa8022257801209f876e4a380461b181364a98b620bb8ba651684320348fc63708896029929e51b853a32d82821a540d34a38a3a011802220b87ce1b18da634d91e64af889627b929e0418aa2515406f0b2876e4a39466011802220b87ce1b186d60608da607191e64a58886222889a225947e518929e0ad853a03e8cb6209881606b81a24bd89c601b816208e80d24dc41ef4a38a3a0b2815e00886c602681fa50987b203983ae10e8422014945a51b828e0b180a604e81ed07ec09a0b2928e011815e00886c61db81c6060828e077945e0ed826e05b820e0478cd607f80a651b41c70b2876e0fc928e28e80460088e2e3698d3636b92be51789ee05b8319060c2ca028802204e8306335817705b945d057c2ba0ac809a4a541130b2928e00886c60408056518809a2269296147843e509876e06081fa3698db23d18e5a38d81122589405044c51e5098022518812e0b2928e20b87ce082807e51789424b681123f1929e51d84922968bc9040c2ca4a380221b180da03783ae104844610a876651b942651680a628a8ab20ef8e4238b8faa1d883de358894220c820e1ba85ce04041571b5802251f81c6070928e349802e01180ce51994260558c720868149055c0da03784461ed409b518804202681c251f409b00894622268042057945e055809a13984ee519929e296901a127409b08c896604b93ca342901e0a28099055c15e518854605594621b5946601c80de1d987b250982124a3415f518802220b822a05785460ed817609b422b13984ee12e94664a7822a4a9415f5188232008889a010812e1b193ca34582724a9815e51982ee339828b02882c909cc042008889a08c93ca342901e04b92b60b2937651b415f518802220b847e12e815e09b82324f28d0a3df946e104826109bc5460ed820508aca5a4069219055c022226804204b86c6517815608a928e0b2895e02980a247a946e36982fa3f183962d881d64a9422b055841251b821702982c9055d45e008889a01086c620b87ce08580ee055826e104844651b942600a928e08a82c909bc0e61ec9426008928e0b2818208aca2a46c415700886c6010889a51782160eb80e61d987b2509928e0b281fa0608155085c02204b821a15185ee259809a05e8d264a7914e296901a12793c904ac00200b945e004802217a821651e822a) (ReplayFast.packedGroup 6 0x51891820288465003d466002821a001947a00383ee01194264a382ca4ef877e33e8d063d68e461588dae0e6404751e800e025946251983ee002821a0018016008882e1f3928e0b2801a01286ca023946a51f8a4e06984fe1e9947204e8962011840a51680763f9808633c82e24078dfa0ea404704e83ee0d4804607981be021400f51e92960038105002c00600580224a382ca1b2800a51a801a44682fa509839e28a83ae104840e08f947a4a5945e0238aaa31191b1002c00a51e800e4a580820259461020c0ba51982ca4a38006020942603293be02c826a51f40cb0b2877e0fb80221b2928e33c8cfa34181823d68e460a38dae05d810d020c0ba51983ee0b2928e0018016008882e1f38a4e012947e1e981a63c9947251d82521628046102945a0b180762a38fc9011c3a20d48b121738cae3cd84ea4a7400f02e94660b2801600394261078a4e01280d651f400f0b2808e00886ca1c4928e0018ace0fd80261df947e02c80c633c81820a0820a087945d002c0ba519928e00280da039805a1d987aa1eb946251f942608480264a5400b02e94660b2928e001802220b87ce0eb841a10884064a594265168a2e29f800a0169462139821212b877605c8d4a51f945e39180ee2b6400b29f8a2e03787661ea821251f946231c8372053400700b800651f804651a80ba519803600f808251e946210684221019296509945a31c800a0dc928e0b28a2e12b8d3e482400b011946a02e9466020803651e841a4a58406516803e518829651c8582008800651f8466253821a108942631c800e002928e0b28a2e29f84c60f9945e12d8159011c02e010803a011946251e946610480c9005c01600b80fe020946602e946a010803a518947a032c0da04a82ae4a540172a98022032946603e83ae2af8ac627d8a0a4a382ca006942651786ca51a895e005947a023877e3fe876202c8e4251f8c423364017008895e28b86ca0eb882e1f3841a10192965168c460b1920a38d8e2e3d6831a12b80161398dc25188766016880503ec11e51e80ca5198aa60088abe2b1928e0b2942651786ca02381520fd877e25780fa51f411f0329466047946a04c947e2a980222af8ac64a382ca509945e1b2877600992960fc821236b946238b805a50284660364133047946a03294662a980224d9832a1ea929651880e6139812e08685460d88abe2b1928e0b294265178c4617b8f51047c01a032c0ba51a80ca047812a4a5911a509802604f947d04ac09a4bc8155047c0ca2a980ba51a947a09e80221b1928e0b28262446806a517942607d947e257929602c81e1032c0ba51a802220b87ce0eb841210384160ff947a4a594265168096013827a518947e069947209480760328d063918ac64a382ca36b945d03fc0fe51980ba104946a00e947903fc03651e84221019426516800651f800e00280224a382ca2b18946131945d020c03e518804651a803651e800651f800e00b80da03882ae11987661eb92965098c720fc928e0b28a2e0208aa65054083001947e00f946200d947a00b80da0ab9296011946a03887ae50983f231c821a00283a20e785ce0c0811e4a94007001946600d804600f947a51a832a518400702e946a010803a518925a51e4003002802e020947a00080061ea946a011815e51981320364007000800a020947a00b80e203781320ac946600f9461000c00a020947a003812a001802e008815651a80025098d421eb946603880de0f0803e03f843a086946251684660a582ca17980aa51c901e1609291000d47e0038002008928e04982c904cc00a020947a04c946a055813f057811104cc00a020947a1119426003812a03f83ae000800600b80224a382ca2ac812651f832a1ea9462037822a0af85461798f51049c9463f0411f000800600b802212d804600f866641c946a5188d9a20e88460ca907a403947e119899e1d980dd03fc02e008882e1f38c2203f9466011803e51a946223a832a51f8c7231b8c62509929e51d8a4e1eb8b3e0cd880503fcc22008882e1f384465098c6a3178c724a79476063947d020c006008882e1f3803200d803a0209462519946a080929e0b2806a51f81a651c825203f92a617684be04781b63158c6a36194765098d2e3c980aa13f40ff00c9462008882e1f38036519803a51a82ca01a947e069947209482024a78a5e0f3800e04a800600b850e0bf83460b080fe3088c5631a94765098f262ae87a610b84fe2c1945a17980aa29c858201d8d2103fc0365198032518802220b87ce00e946a0bf802e297850e0d182ca01a947e069947209482024a783ce00180fe13594560b4881a516814616085e640280a903fc0365198032518802220b87ce00e946a0bf802e297850e0d182ca01a947e0699472094928e080929e0f380ae0dd864603f94261148a261df8ab243682d215e945503fc00e04a8b820b2800200180222ae842e05a945a25885e603f408300d946600e946a00c9462008882e1f382024a782ca)) (q (ReplayFast.packedGroup 6 0x249425004c022002946204b800651b80024a580be02986ca20b87ce004821a0ae819651f88921dd94263508a4e519803e0ba8fb23388ce62d48d2634580aa05f812217e84a24a7852251740131d98022002946204b800651b80024a580be02986ca03780e600b805e0eb8432112946651694260ba8cce351928e28b91dd002c0024a5800a51a80121d9802a51e82ae38a402b0048766008882e1f3800a51a88ea000929602f877e1de942651f8a4e32e82b60644013000929602f801251f802a51e806a5198026012942500ac0024a5801251f800a51a82ae01680de1eb80170099425004c02220b87ce002946a23a80024a582b60ca947a004802e00d946614c8a5e2084013002946a0ca947a008882e1f381a651c80024a582b623a800651b80be02986ca0048222258800e5098a4e1e98f2632e89c208e8aba4e980d5004c00651b80024a580be02980221b2813608292a651780120bc8029002c00651b80024a580be02980221b2800a51e803a09e928e006806a51f8016011820a517801200ac02a2578d55011c27a00e800651b80024a580be02980221b2813a095836633880d20e0801f34980a9005c0024a580be002947a09e801a01a947e0ad85324a3803a001946e02980221b2801e0bc92a604d8256258800e50984420338cba1a58d2617380a9003c3d62ac8ff9002c0024a582ae00680560404003002800e51e80460468046005800e51e800651b800a51982ea000802251f815651a805a4a382ca1b280a62518126509808e037846604e85e60204047001946e0029466000802251884e6013947e0a48046345404f003947a518800a519800651b8002008804e151809e04b82ea4a382ca06a86ca45e404f008882e1f3800651b800200294660f0800e51e8016518812e139809a51a87aa42a804e51c806251d858a0148c223178c5627194264a788122058a4e1708a125134063003947a026946a1ea800a51994621398016001946e0ba83c2000802220b87ce3c98386509929e10d8a3e3d94053002946651884e6008812e005800651b82ea0f080023e2866a20d8d920858ce1013c2a624b81d227181ce1578c2203c8f8e19a4017003947a001946e00294660f08002008882e1f3821a005946202684e6099824a08c946a51f94721ea90aa24b81d227189b61578c220ed945e17a865a365804746981aa4a34017086800e51e800651b800a51982ea0f08646008882e1f3801651f8156096824251a947201688ea04281ca07380da037819e24d87ae0519476509844e4a98c5a16785be3b3848a5154017003947a0028119003c096518800651b808a02b800a51982ea0008646008882e1f382ca1b2800e0058456012947e06980520949471005c00651b808a00882ca1b2800e025946200294660ba800205480c251f400f001946e00294660ba83c2000800d002c00651b8002008882e1f3800a013947a025808a0058046518946a297806228382020b2834a4a786ca128850e4a98b5e13d404f002800651b802204a946a350805e50980e24a382ca1ea86ca029812651f4047001946e000802220b87ce0259462005946a080928e0b2929e01a947e069947209480465098c6a49340470088096518801651a82ca01a947e1b28062297800651b808a00280021e990322c48a1a322834a51784a2143849201b40170259462001946e0f38002008882e1f3827a013947e0699472094850a33e8d063918f46001946e008928e0b280ce15c942627789d2156400b0eb800651b80224a382ca1b280a6002947a111842a509945a049947e005821a05782b215182a651a946204e85e651c8a5e42a80aa160901e362851a195849e4a74017044946a1ea805e037400b001946e02980221b283ae000882e1f3809601a946251f81a651c82520028052003d45e00485ea00a82d5002c096518802220b87ce01a947e0699472094800651b80a61b283ae000801e0bc92a6143800a13f814606682060a18062250945e51a802a09e8ff9002c096518802220b87ce01a947e0699472094800651b80a60eb8002179896202a918634a877e3e8942602d842e01d9459001c02220b87ce0058006002821a00380ba51a86c6011929602883ae10484160ff947a509945a09e804e025947e51881a642184fe51c813a4d680761608fa20218d960b883aa173918619886562598c2231a84a2517830e4a740a300380163e7404700380161038f9d003c00a0868006005802200380464a580be10681961b283a20e7813a028896217382e2020cc0a07c40470039466002821a0018016008804650984220e7808e038928e00686820c0946a2c492a60168c2205084b65188e620d8929e020832e517408f1eb87b20559469011d4660fc800e002821a00580224a382ca28b80465178012311895e02092a60c083aa0e785ce0758406028945a07c912a48240830bb85e212d91d1011c0220b286ca519928e28b83f2003800a00192b605c816e4a9821205084b6) (ReplayFast.packedGroup 4 0x4b80a61b2822e00580c64618cf20e28cd5005c0a61b2837e0e08ce2007400f0029462004947a00c802204b800651b80024a580be02986ca005946601a947e4a3801a0b882f24a985020098dc23688cf234c802a003824602c947232e844209d9319003c00651b8022000929602f80a6002946204b801251e8032005946601a947e00682f24a986ca0098dc233c8da234c802a093802e140800e03194260eb91fd00ac12e08b802a38f402f086827e031802b0de80a9009c82e250896209f807d006c6ca20b8ce20d98dce09f8029005c0a61b2882e0ba83c6338836633e8dce0318942086807d004c022002946204b800651b80024a580be02986ca20b8012006946a009801651f80ea0ae946600f82ea3388366373802b250807d005c0260048022002946204b800651b80024a580be02986ca2518016373946600f8225009c01a51a80024a580be001946e2a98ab62ac945e5098c8e11287ae4174017006946a00092963508015006c01200280024a580be008882e00a947e006843e009928e50980f601c897e065807d00ac02200294622268042004812e001946e000929602f80a61b2851e509813e51981162909159004c0024a580be004946a1db876a))) (ReplayFast.packedGroup 3 0x8800651b80024a580be002946204b801251e8032003876609e877e1de946a509947e42a8a4e32e928e005946601982ea0f1807a1c284a213c8a124c4929d005c0024a5801251e80be003877a51f802220b87ce002876609e946a1df942642a8a4e32e801609f94622cb9472091812e001946e02986ca45981862ae929e517889e17e8179005c9c63c988121be908e28284aa019400f004947a0029462000929602f800651b80220038ab62ac945e5098016082947e01a804a51940171d58032)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  intro h3 h5 h9 h45 h53 h73 h81 h102 h103 h109 h115 h117 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u2 := (R u3 (R u1 (zu 0 0 [1,2] (by decide)) 1) 3)
  have u67 := (R u3 (m.sepC 2 (by decide)) 3)
  have u37 := (m.pinC 36 0 (by decide))
  have u101 := (m.pinC 36 1 (by decide))
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u114 := (R u115 (R u113 (zu 48 1 [49,50] (by decide)) 113) 115)
  have u97 := (m.missC 1 (by decide))
  have u69 := (R (R (R (R (R u101 (R (zl 36 1 [37,38,32,44,52,4] (by decide)) u97 97) 101) u102 102) u103 103) u109 109) u117 117)
  have u66 := (R u69 (R u65 (zu 0 1 [1,4] (by decide)) 65) 69)
  have u70 := (R u101 (R u69 (R u65 (zu 4 1 [5,0,36] (by decide)) 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 (zu 4 1 [6,0,36] (by decide)) 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 (zu 4 1 [0,12,36] (by decide)) 65) 69) 101)
  have u85 := (R u101 (R u69 (R u65 (zu 4 1 [0,20,36] (by decide)) 65) 69) 101)
  have bk1 := C4Bank424224421x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk37 := C4Bank424224421x37 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u37 (@R f) m.upC
  have bk41 := C4Bank424224421x41 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u41 (@R f) m.upC
  have bk49 := C4Bank424224421x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk105 := C4Bank424224421x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have bk113 := C4Bank424224421x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27997 := ⟨⟨⟨⟨⟨(R u3 bk1.2.2.2.2.2 3),(zu 23 1 [22,21,31] (by decide)),bk105.1.1.2.2.2,(zu 61 1 [63,53,45] (by decide))⟩,⟨(zu 9 0 [13,25,41] (by decide)),(zu 27 1 [26,31,19] (by decide)),(zl 43 1 [42,47,35,59,11] (by decide)),(zb 7 4 (by decide))⟩,⟨(R (R (zl 14 1 [15,12,10,6,30] (by decide)) u71 71) u77 77),(zu 30 1 [31,28,62] (by decide)),(R u115 bk113.2.2.1.2.2 115),(zb 47 0 (by decide))⟩,⟨(R u115 (zu 18 1 [22,26,50] (by decide)) 115),(zl 35 1 [34,33,39,51,3] (by decide)),(zu 55 1 [63,39,23] (by decide)),(R (R (R (m.outerC [1,37,62] (by decide)) u2 2) u66 66) u102 102)⟩⟩,⟨⟨(R u3 (zu 3 0 [2,11,35] (by decide)) 3),(zu 23 1 [19,31,55] (by decide)),bk41.2.1.1.2.2,(zu 63 0 [62,55,47] (by decide))⟩,⟨(R u3 (zu 10 0 [2,26,42] (by decide)) 3),(zl 27 1 [26,25,31,19,11] (by decide)),(m.sepC 46 (by decide)),(zb 19 3 (by decide))⟩,⟨(zu 15 0 [14,31,47] (by decide)),(zl 30 1 [28,26,22,14,62] (by decide)),(zu 51 0 [55,35,19] (by decide)),(zb 55 4 (by decide))⟩,⟨Z1038,bk37.2.2.2.1,(zu 57 1 [59,61,25] (by decide)),Z1038⟩⟩,⟨⟨(zu 5 0 [13,21,37] (by decide)),(zu 26 0 [27,18,58] (by decide)),(zl 42 1 [43,46,34,58,10] (by decide)),(zu 63 1 [62,59,47] (by decide))⟩,⟨(zl 11 0 [9,15,3,27,43] (by decide)),(zu 29 0 [31,21,13] (by decide)),(R (R (zl 46 1 [47,44,42,38,14] (by decide)) u103 103) u109 109),(zb 26 3 (by decide))⟩,⟨(zu 15 1 [14,11,31] (by decide)),(zu 31 1 [27,23,15] (by decide)),(zu 53 0 [55,61,37] (by decide)),(R (R (R (m.outerC [1,7,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1157,(zu 39 0 [37,35,47] (by decide)),(R u115 (zu 58 1 [62,50,26] (by decide)) 115),Z1157⟩⟩,⟨⟨(zl 7 0 [6,5,15,23,39] (by decide)),(zu 27 0 [26,19,11] (by decide)),(zu 43 1 [42,47,35] (by decide)),(m.conC 7 (by decide))⟩,⟨(zu 13 0 [15,9,5] (by decide)),(zu 29 1 [25,21,61] (by decide)),(zl 47 1 [46,43,39,63,15] (by decide)),(zb 37 2 (by decide))⟩,⟨(m.sepC 17 (by decide)),(R u3 (zu 34 0 [35,38,2] (by decide)) 3),(zu 54 1 [55,62,22] (by decide)),(R (R (R (m.outerC [1,26,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1206,(R (R (zl 39 1 [38,37,47,55,7] (by decide)) u102 102) u103 103),(zl 59 1 [58,57,51,43,27] (by decide)),Z1206⟩⟩⟩,⟨⟨⟨(R u3 bk1.2.2.1.1 3),(zu 23 1 [22,19,7] (by decide)),bk105.1.2.2.1,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨(zu 9 1 [13,25,41] (by decide)),(zu 27 1 [26,19,59] (by decide)),(zu 45 0 [47,41,13] (by decide)),(zb 11 2 (by decide))⟩,⟨(R (zl 14 1 [15,10,6,30,46] (by decide)) u71 71),(zu 30 1 [31,22,14] (by decide)),(R u115 bk113.2.2.1.2.1 115),(zb 47 4 (by decide))⟩,⟨(zl 19 0 [18,17,23,27,3] (by decide)),bk37.1.1.1.1,(zl 55 1 [54,51,63,39,23] (by decide)),(R (R (R (R (m.outerC [1,38,49] (by decide)) u2 2) u66 66) u103 103) u114 114)⟩⟩,⟨⟨(zu 3 0 [7,19,35] (by decide)),(zl 23 1 [22,21,31,7,55] (by decide)),bk41.2.1.2.2.1,(zu 63 0 [61,59,47] (by decide))⟩,⟨(zu 10 1 [14,26,42] (by decide)),(R (zl 28 1 [29,30,24,20,60] (by decide)) u85 85),(zu 46 0 [47,38,62] (by decide)),(zb 21 1 (by decide))⟩,⟨(zu 15 0 [13,7,31] (by decide)),(zu 31 0 [23,15,63] (by decide)),(R u115 (zu 51 1 [50,55,19] (by decide)) 115),(zb 59 2 (by decide))⟩,⟨Z1044,bk37.2.1.2.1,(m.sepC 58 (by decide)),Z1044⟩⟩,⟨⟨(zu 6 0 [7,14,22] (by decide)),(zu 26 1 [27,30,10] (by decide)),(zu 43 0 [42,47,11] (by decide)),(zu 63 1 [62,47,31] (by decide))⟩,⟨(zu 11 1 [9,3,27] (by decide)),(zu 29 1 [28,31,13] (by decide)),(zl 47 0 [46,45,43,39,15] (by decide)),(zb 31 2 (by decide))⟩,⟨(zu 15 1 [14,31,47] (by decide)),(zl 31 1 [30,29,23,15,63] (by decide)),(zu 53 0 [49,37,21] (by decide)),(R (R (R (m.outerC [1,13,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1173,(zu 39 0 [37,47,7] (by decide)),(zu 59 0 [57,63,27] (by decide)),Z1173⟩⟩,⟨⟨(zu 7 1 [3,23,39] (by decide)),(zu 27 0 [25,31,11] (by decide)),(zu 43 1 [42,35,11] (by decide)),(m.conC 11 (by decide))⟩,⟨(R (R (zl 13 1 [12,15,5,29,45] (by decide)) u70 70) u77 77),(zu 30 0 [31,28,26] (by decide)),bk49.1.2.1.1,(zb 38 2 (by decide))⟩,⟨(zu 17 1 [19,21,25] (by decide)),(R (R (R (zl 34 1 [35,32,38,42,2] (by decide)) u67 67) u97 97) u103 103),(zu 55 0 [54,63,23] (by decide)),(R (R (R (m.outerC [1,31,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1210,(m.sepC 41 (by decide)),(zu 60 0 [61,62,28] (by decide)),Z1210⟩⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.2.1 3),(zu 23 1 [22,7,55] (by decide)),bk105.1.1.2.1,(m.sepC 63 (by decide))⟩,⟨(R u3 (zu 10 0 [11,14,2] (by decide)) 3),(zu 27 1 [25,31,59] (by decide)),(zu 45 0 [41,37,13] (by decide)),(zb 14 0 (by decide))⟩,⟨(zu 15 0 [14,13,7] (by decide)),(zu 30 1 [28,22,62] (by decide)),(m.sepC 51 (by decide)),(zb 49 2 (by decide))⟩,⟨(zl 19 0 [18,23,27,3,51] (by decide)),bk37.1.2.2.1,(zu 57 0 [59,61,41] (by decide)),(R (R (R (m.outerC [1,38,62] (by decide)) u2 2) u66 66) u103 103)⟩⟩,⟨⟨(zu 3 1 [11,19,35] (by decide)),(R (R (R (zl 24 1 [25,26,16,8,56] (by decide)) u73 73) u81 81) u121 121),bk105.2.2.2.2.2,(zu 63 0 [61,47,31] (by decide))⟩,⟨(R (R (zl 10 1 [8,14,2,26,42] (by decide)) u67 67) u73 73),(zu 29 0 [28,31,25] (by decide)),(zu 46 0 [42,38,14] (by decide)),(zb 22 0 (by decide))⟩,⟨(zu 15 0 [11,7,47] (by decide)),(zl 31 0 [30,29,23,15,63] (by decide)),(zu 51 1 [55,59,35] (by decide)),(zb 59 5 (by decide))⟩,⟨Z1139,(zl 38 0 [39,34,46,54,6] (by decide)),(zu 58 0 [62,42,26] (by decide)),Z1139⟩⟩,⟨⟨(R u3 (zu 6 0 [2,14,38] (by decide)) 3),(m.sepC 27 (by decide)),(zu 43 0 [41,47,35] (by decide)),(zu 63 1 [61,55,47] (by decide))⟩,⟨(zl 11 1 [10,9,15,27,43] (by decide)),(zu 29 1 [28,21,61] (by decide)),(zl 47 0 [45,43,39,63,15] (by decide)),(m.conC 11 (by decide))⟩,⟨(zu 15 1 [13,7,31] (by decide)),(zu 33 0 [35,37,41] (by decide)),(R (R (R (zl 53 1 [52,49,61,37,21] (by decide)) u102 102) u114 114) u117 117),(R (R (R (m.outerC [1,19,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨(R (R Z1198 u71 71) u85 85),(zu 39 0 [47,55,7] (by decide)),(zl 59 0 [58,57,63,51,27] (by decide)),(R (R Z1198 u71 71) u85 85)⟩⟩,⟨⟨(R (R (zl 7 1 [6,5,3,23,39] (by decide)) u70 70) u71 71),(zu 27 0 [25,11,59] (by decide)),(zu 43 1 [41,47,11] (by decide)),(zb 2 2 (by decide))⟩,⟨(zl 14 0 [15,12,10,6,30] (by decide)),(zu 30 0 [31,26,62] (by decide)),bk49.1.2.2.1,(zb 41 1 (by decide))⟩,⟨(m.sepC 18 (by decide)),(zl 35 0 [34,33,39,51,3] (by decide)),(zl 55 0 [54,53,63,39,23] (by decide)),(R (R (R (R (m.outerC [1,37,38] (by decide)) u2 2) u66 66) u102 102) u103 103)⟩,⟨Z1214,bk41.1.2.1.2.1,(zl 61 0 [60,63,57,53,45] (by decide)),Z1214⟩⟩⟩,⟨⟨⟨(R u3 (zu 3 0 [2,7,11] (by decide)) 3),(zu 23 1 [21,31,7] (by decide)),bk41.2.2.1.2.1,(zu 63 0 [62,61,31] (by decide))⟩,⟨(zu 10 0 [11,26,42] (by decide)),(zu 27 1 [31,19,11] (by decide)),(zu 45 1 [47,61,13] (by decide)),(zb 14 5 (by decide))⟩,⟨(zu 15 0 [14,11,31] (by decide)),(zu 30 1 [22,14,62] (by decide)),(zu 51 0 [49,59,35] (by decide)),(zb 55 1 (by decide))⟩,⟨Z1029,bk37.1.2.2.2.2,(zu 57 0 [61,49,41] (by decide)),Z1029⟩⟩,⟨⟨(R (R (zl 3 1 [2,1,11,19,35] (by decide)) u66 66) u67 67),(zu 25 1 [27,29,57] (by decide)),bk105.2.1.2.2.1,(zu 63 0 [55,47,31] (by decide))⟩,⟨(zl 11 0 [10,9,15,3,43] (by decide)),(zu 29 0 [28,25,61] (by decide)),(zu 46 1 [47,42,14] (by decide)),(zb 25 1 (by decide))⟩,⟨(zu 15 1 [14,13,7] (by decide)),(zu 31 1 [30,27,23] (by decide)),(m.sepC 53 (by decide)),(zb 62 0 (by decide))⟩,⟨(R (R Z1146 u70 70) u85 85),(zu 39 0 [38,35,7] (by decide)),(R u115 (zu 58 1 [59,50,42] (by decide)) 115),(R (R Z1146 u70 70) u85 85)⟩⟩,⟨⟨(zu 7 0 [3,15,23] (by decide)),(zu 27 0 [26,25,59] (by decide)),(zu 43 0 [41,35,11] (by decide)),(zu 63 1 [59,55,31] (by decide))⟩,⟨(zu 12 0 [13,14,28] (by decide)),(zu 29 1 [31,21,13] (by decide)),(zl 47 1 [46,45,43,39,63] (by decide)),(zb 35 3 (by decide))⟩,⟨(zu 15 1 [11,7,47] (by decide)),(R (R (R (R (zl 33 1 [32,35,37,49,1] (by decide)) u66 66) u97 97) u102 102) u114 114),(zu 54 0 [55,38,22] (by decide)),(R (R (R (m.outerC [1,22,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1202,(zu 39 1 [47,55,7] (by decide)),(zl 59 0 [57,63,51,43,27] (by decide)),Z1202⟩⟩,⟨⟨(m.sepC 9 (by decide)),(zu 27 0 [19,11,59] (by decide)),(zu 43 1 [47,35,59] (by decide)),(zb 7 0 (by decide))⟩,⟨(zl 14 0 [15,10,6,30,46] (by decide)),(zu 30 0 [26,22,14] (by decide)),(zl 49 0 [51,53,57,33,17] (by decide)),(zb 42 0 (by decide))⟩,⟨(R u3 (zu 18 0 [22,26,2] (by decide)) 3),(zu 35 1 [34,39,3] (by decide)),(zu 55 1 [53,51,23] (by decide)),(R (R (R (R (m.outerC [1,37,49] (by decide)) u2 2) u66 66) u102 102) u114 114)⟩,⟨Z1219,bk41.1.1.1.2.2,(zu 61 1 [60,57,45] (by decide)),Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.1.1 3),(zu 23 1 [22,21,7] (by decide)),bk105.1.1.2.2.1,(zu 61 1 [57,53,45] (by decide))⟩,⟨(zu 9 1 [11,13,25] (by decide)),(zu 27 1 [26,31,11] (by decide)),(m.sepC 45 (by decide)),(zb 7 5 (by decide))⟩,⟨(R (R (zl 14 1 [15,12,10,6,46] (by decide)) u71 71) u77 77),(zu 30 1 [31,26,22] (by decide)),(R u115 bk113.2.1.2.2.2 115),(zb 47 1 (by decide))⟩,⟨(R (R (zl 18 1 [19,16,22,26,2] (by decide)) u67 67) u81 81),(zl 35 1 [34,33,43,51,3] (by decide)),(zl 55 1 [54,53,51,63,39] (by decide)),(R (R (R (m.outerC [1,38,41] (by decide)) u2 2) u66 66) u103 103)⟩⟩,⟨⟨(R u3 (zu 3 0 [2,19,35] (by decide)) 3),(zu 23 1 [19,7,55] (by decide)),bk41.2.1.2.1,(zu 63 0 [62,55,31] (by decide))⟩,⟨(zu 10 1 [11,14,26] (by decide)),(zu 28 1 [29,30,60] (by decide)),(zu 46 0 [47,42,38] (by decide)),(zb 19 4 (by decide))⟩,⟨(zu 15 0 [13,11,7] (by decide)),(m.sepC 31 (by decide)),(zu 51 0 [59,35,19] (by decide)),(zb 55 5 (by decide))⟩,⟨Z1039,bk37.2.2.2.2.1,(zu 57 1 [59,41,25] (by decide)),Z1039⟩⟩,⟨⟨(R u3 (zu 6 0 [7,2,14] (by decide)) 3),(zl 26 0 [27,24,30,18,10] (by decide)),(m.sepC 43 (by decide)),(zu 63 1 [62,59,31] (by decide))⟩,⟨(zu 11 1 [10,9,3] (by decide)),(zu 29 0 [31,21,61] (by decide)),(R (R (zl 46 1 [44,42,38,62,14] (by decide)) u103 103) u109 109),(zb 26 4 (by decide))⟩,⟨(zu 15 1 [14,11,47] (by decide)),(zu 31 1 [23,15,63] (by decide)),(zu 53 0 [55,37,21] (by decide)),(R (R (R (m.outerC [1,7,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1158,(zu 39 0 [37,35,55] (by decide)),(zu 58 1 [62,42,26] (by decide)),Z1158⟩⟩,⟨⟨(zl 7 0 [6,3,15,23,39] (by decide)),(zu 27 0 [26,19,59] (by decide)),(zu 43 1 [42,47,59] (by decide)),(m.conC 8 (by decide))⟩,⟨(zu 13 0 [9,29,45] (by decide)),(zu 29 1 [25,13,61] (by decide)),(zl 47 1 [45,43,39,63,15] (by decide)),(zb 37 3 (by decide))⟩,⟨(zu 17 0 [19,21,49] (by decide)),(R u3 (zu 34 0 [35,42,2] (by decide)) 3),(R u115 (zu 54 1 [50,62,22] (by decide)) 115),(R (R (R (m.outerC [1,26,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1207,bk41.1.1.1.1,(zl 59 1 [58,63,51,43,27] (by decide)),Z1207⟩⟩⟩,⟨⟨⟨(R u3 bk1.2.2.1.2.1 3),(zu 23 1 [22,19,55] (by decide)),bk105.1.2.2.2.1,(zl 62 1 [63,60,58,54,30] (by decide))⟩,⟨(R (R (zl 9 1 [8,11,1,25,41] (by decide)) u66 66) u73 73),(zu 27 1 [26,11,59] (by decide)),(zu 45 0 [47,37,61] (by decide)),(zb 11 3 (by decide))⟩,⟨(R (R (zl 14 1 [12,10,6,30,46] (by decide)) u71 71) u77 77),(zu 30 1 [31,22,62] (by decide)),(R u115 bk113.2.2.1.1 115),(m.conC 10 (by decide))⟩,⟨(zl 19 0 [18,17,23,27,51] (by decide)),bk37.1.1.2.2.2,(zl 55 1 [53,51,63,39,23] (by decide)),(R (R (R (m.outerC [1,38,55] (by decide)) u2 2) u66 66) u103 103)⟩⟩,⟨⟨(zu 3 1 [7,11,19] (by decide)),(zl 23 1 [22,19,31,7,55] (by decide)),(zl 42 0 [43,46,34,58,10] (by decide)),(zu 63 0 [61,59,31] (by decide))⟩,⟨(R (R (zl 10 1 [11,8,14,2,26] (by decide)) u67 67) u73 73),(R (R (zl 28 1 [29,30,20,12,60] (by decide)) u77 77) u85 85),(zu 46 0 [47,38,14] (by decide)),(zb 21 2 (by decide))⟩,⟨(zu 15 0 [13,7,47] (by decide)),(zl 31 0 [30,29,27,23,15] (by decide)),(R u115 (zu 51 1 [50,59,35] (by decide)) 115),(m.conC 8 (by decide))⟩,⟨Z1103,bk37.2.1.2.2.2,(zu 58 0 [59,62,42] (by decide)),Z1103⟩⟩,⟨⟨(zu 6 0 [7,14,38] (by decide)),(zl 26 1 [27,24,30,10,58] (by decide)),(zu 43 0 [42,35,59] (by decide)),(zu 63 1 [61,59,55] (by decide))⟩,⟨(zu 11 1 [15,3,27] (by decide)),(zu 29 1 [28,31,61] (by decide)),(zl 47 0 [46,45,43,63,15] (by decide)),(zb 31 3 (by decide))⟩,⟨(zu 15 1 [13,11,7] (by decide)),(zl 31 1 [30,27,23,15,63] (by decide)),(zu 53 1 [55,61,21] (by decide)),(R (R (R (m.outerC [1,13,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨(R (R Z1195 u71 71) u85 85),(zu 39 0 [37,55,7] (by decide)),(zu 59 0 [63,51,27] (by decide)),(R (R Z1195 u71 71) u85 85)⟩⟩,⟨⟨(zu 7 1 [15,23,39] (by decide)),(zu 27 0 [25,31,59] (by decide)),(zu 43 1 [42,59,11] (by decide)),(zb 2 0 (by decide))⟩,⟨(R (R (zl 13 1 [12,9,5,29,45] (by decide)) u70 70) u77 77),(zu 30 0 [31,28,22] (by decide)),bk49.1.1.2.2.2,(zb 38 3 (by decide))⟩,⟨(R (R (R (zl 17 1 [16,19,21,1,49] (by decide)) u66 66) u81 81) u114 114),(m.sepC 35 (by decide)),(zl 55 0 [54,53,51,63,39] (by decide)),(R (R (R (m.outerC [1,31,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1211,bk41.1.1.2.2.2,(zu 60 1 [61,62,28] (by decide)),Z1211⟩⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.2.2 3),(zu 23 1 [21,19,31] (by decide)),bk105.2.1.1.1,(zu 63 0 [62,61,59] (by decide))⟩,⟨(zu 10 0 [11,14,42] (by decide)),(zu 27 1 [25,19,11] (by decide)),(zu 45 0 [37,61,13] (by decide)),(zb 14 2 (by decide))⟩,⟨(zu 15 0 [14,13,31] (by decide)),(zu 30 1 [26,22,14] (by decide)),(zu 51 0 [49,55,59] (by decide)),(zb 49 3 (by decide))⟩,⟨(zl 19 0 [17,23,27,3,51] (by decide)),bk37.1.1.1.2,(zu 57 0 [59,49,41] (by decide)),(R (R (m.outerC [35,37,38] (by decide)) u102 102) u103 103)⟩⟩,⟨⟨(R (R (zl 3 1 [2,1,7,11,19] (by decide)) u66 66) u67 67),(zl 25 0 [24,27,29,17,57] (by decide)),bk105.2.2.1.2.2,(zu 63 0 [59,55,47] (by decide))⟩,⟨(m.sepC 11 (by decide)),(zu 29 0 [28,31,13] (by decide)),(zu 46 0 [42,62,14] (by decide)),(zb 22 3 (by decide))⟩,⟨(zu 15 0 [11,31,47] (by decide)),(zl 31 0 [30,27,23,15,63] (by decide)),(zu 51 1 [55,59,19] (by decide)),(zb 61 0 (by decide))⟩,⟨(R (R Z1142 u70 70) u85 85),(m.sepC 39 (by decide)),(R u115 (zu 58 1 [59,62,50] (by decide)) 115),(R (R Z1142 u70 70) u85 85)⟩⟩,⟨⟨(R u3 (zu 6 0 [2,22,38] (by decide)) 3),(zu 27 0 [26,25,31] (by decide)),(zu 43 0 [41,47,59] (by decide)),(zu 63 1 [61,55,31] (by decide))⟩,⟨(zl 11 1 [10,9,3,27,43] (by decide)),(zu 29 1 [31,25,21] (by decide)),(zu 47 1 [46,39,63] (by decide)),(zb 35 0 (by decide))⟩,⟨(zu 15 1 [13,7,47] (by decide)),(zu 33 0 [35,37,49] (by decide)),(m.sepC 54 (by decide)),(R (R (R (m.outerC [1,19,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨(R Z1199 u71 71),(zu 39 1 [35,47,55] (by decide)),(zl 59 0 [58,57,63,43,27] (by decide)),(R Z1199 u71 71)⟩⟩,⟨⟨(R (R (zl 7 1 [6,5,15,23,39] (by decide)) u70 70) u71 71),(zu 27 0 [31,19,11] (by decide)),(zu 43 1 [41,35,59] (by decide)),(zb 2 3 (by decide))⟩,⟨(zl 14 0 [15,12,10,6,46] (by decide)),(zu 30 0 [31,22,14] (by decide)),bk49.2.1.1.2.1,(zb 41 2 (by decide))⟩,⟨(zu 18 0 [19,22,26] (by decide)),(zl 35 0 [34,33,43,51,3] (by decide)),(zl 55 0 [54,51,63,39,23] (by decide)),(R (R (R (m.outerC [1,37,41] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1216,bk41.1.2.1.2.2,(zl 61 0 [60,63,57,53,29] (by decide)),Z1216⟩⟩⟩,⟨⟨⟨(R u3 (zu 3 0 [2,7,19] (by decide)) 3),(zu 23 1 [21,31,55] (by decide)),bk41.2.2.1.1,(zu 63 0 [62,59,55] (by decide))⟩,⟨(R u3 (zu 10 0 [14,2,26] (by decide)) 3),(zu 27 1 [31,19,59] (by decide)),(zu 45 1 [41,61,13] (by decide)),(zb 19 0 (by decide))⟩,⟨(zu 15 0 [14,11,47] (by decide)),(zl 30 1 [31,28,26,22,14] (by decide)),(zu 51 0 [49,59,19] (by decide)),(zb 55 2 (by decide))⟩,⟨Z1032,bk37.2.1.1.1,(zu 57 0 [61,49,25] (by decide)),Z1032⟩⟩,⟨⟨(zu 5 0 [7,13,21] (by decide)),(zl 25 1 [24,27,29,9,57] (by decide)),bk105.2.1.2.1,(zu 63 1 [62,61,55] (by decide))⟩,⟨(zl 11 0 [10,9,15,27,43] (by decide)),(zu 29 0 [31,25,21] (by decide)),(zu 46 1 [47,62,14] (by decide)),(zb 25 2 (by decide))⟩,⟨(zu 15 1 [14,13,31] (by decide)),(zu 31 1 [30,27,15] (by decide)),(zu 53 0 [55,49,61] (by decide)),(m.conC 6 (by decide))⟩,⟨Z1148,(zu 39 0 [38,47,55] (by decide)),(R u115 (zu 58 1 [59,50,26] (by decide)) 115),Z1148⟩⟩,⟨⟨(zl 7 0 [6,5,3,15,23] (by decide)),(zu 27 0 [26,31,19] (by decide)),(zu 43 0 [41,59,11] (by decide)),(zu 63 1 [59,47,31] (by decide))⟩,⟨(m.sepC 13 (by decide)),(zu 29 1 [31,21,61] (by decide)),(zl 47 1 [46,45,43,39,15] (by decide)),(zb 35 4 (by decide))⟩,⟨(zu 15 1 [11,31,47] (by decide)),(R (R (R (R (zl 33 1 [32,37,41,49,1] (by decide)) u66 66) u97 97) u102 102) u114 114),(zu 54 0 [62,38,22] (by decide)),(R (R (R (m.outerC [1,22,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1203,(R (R (zl 39 1 [38,37,35,47,55] (by decide)) u102 102) u103 103),(zl 59 1 [58,57,63,51,43] (by decide)),Z1203⟩⟩,⟨⟨(zu 9 0 [11,13,25] (by decide)),(zu 27 1 [26,25,31] (by decide)),(zu 43 1 [47,35,11] (by decide)),(zb 7 1 (by decide))⟩,⟨(zu 14 1 [15,10,30] (by decide)),(zu 30 0 [26,22,62] (by decide)),(R u115 bk113.2.2.2.2.1 115),(zb 42 2 (by decide))⟩,⟨(zu 18 1 [19,22,26] (by decide)),(zu 35 1 [39,51,3] (by decide)),(zu 55 1 [53,63,39] (by decide)),(R (R (R (m.outerC [1,37,55] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1220,bk41.1.1.2.1,(zu 61 1 [60,57,29] (by decide)),Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.1.2 3),(zu 23 1 [22,21,55] (by decide)),bk105.1.2.1.1,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨(zu 9 1 [11,13,41] (by decide)),(zu 27 1 [26,31,59] (by decide)),(zu 45 0 [47,41,37] (by decide)),(zb 11 0 (by decide))⟩,⟨(R (zl 14 1 [15,12,10,30,46] (by decide)) u77 77),(zu 30 1 [31,26,14] (by decide)),(R u115 bk113.2.1.2.2.1 115),(zb 47 2 (by decide))⟩,⟨(m.sepC 19 (by decide)),(zl 35 1 [34,39,43,51,3] (by decide)),(zl 55 1 [54,53,51,63,23] (by decide)),(R (R (R (m.outerC [1,38,42] (by decide)) u2 2) u66 66) u103 103)⟩⟩,⟨⟨(zu 3 0 [7,11,19] (by decide)),(zu 23 1 [31,7,55] (by decide)),bk41.2.1.1.2.1,(zu 63 0 [62,47,31] (by decide))⟩,⟨(zu 10 1 [11,14,42] (by decide)),(zu 28 1 [29,24,60] (by decide)),(zu 46 0 [47,42,62] (by decide)),(zb 19 5 (by decide))⟩,⟨(zu 15 0 [13,11,31] (by decide)),(zu 31 0 [30,23,15] (by decide)),(R u115 (zu 51 1 [50,55,59] (by decide)) 115),(zb 59 0 (by decide))⟩,⟨Z1040,bk37.2.2.2.2.2,(zu 57 1 [61,41,25] (by decide)),Z1040⟩⟩,⟨⟨(R u3 (zu 6 0 [7,2,22] (by decide)) 3),(zl 26 0 [27,24,30,18,58] (by decide)),(zu 43 0 [42,47,35] (by decide)),(zu 63 1 [62,55,47] (by decide))⟩,⟨(zu 11 1 [10,15,27] (by decide)),(zu 29 0 [31,13,61] (by decide)),(m.sepC 47 (by decide)),(zb 31 0 (by decide))⟩,⟨(zu 15 1 [14,7,31] (by decide)),(zl 31 1 [30,29,27,23,63] (by decide)),(zu 53 0 [49,61,37] (by decide)),(R (R (R (m.outerC [1,11,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1166,(zu 39 0 [37,35,7] (by decide)),(R u115 (zu 58 1 [50,42,26] (by decide)) 115),Z1166⟩⟩,⟨⟨(zl 7 0 [5,3,15,23,39] (by decide)),(zu 27 0 [26,11,59] (by decide)),(zu 43 1 [42,47,11] (by decide)),(m.conC 9 (by decide))⟩,⟨(R (R (zl 13 1 [12,15,9,5,29] (by decide)) u70 70) u77 77),(zu 29 1 [21,13,61] (by decide)),bk49.1.2.1.2.1,(zb 37 4 (by decide))⟩,⟨(zu 17 0 [19,25,49] (by decide)),(R u3 (zu 34 0 [38,42,2] (by decide)) 3),(R (R (zl 54 1 [55,52,62,38,22] (by decide)) u103 103) u117 117),(R (R (R (m.outerC [1,28,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1208,bk105.1.1.1.1,(zl 59 1 [57,63,51,43,27] (by decide)),Z1208⟩⟩⟩,⟨⟨⟨(R u3 bk1.2.2.1.2.2 3),(zu 23 1 [22,31,7] (by decide)),bk105.1.2.2.2.2,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨(R (R (zl 9 1 [8,13,1,25,41] (by decide)) u66 66) u73 73),(zu 27 1 [25,31,19] (by decide)),(zu 45 0 [47,37,13] (by decide)),(zb 11 4 (by decide))⟩,⟨(m.sepC 15 (by decide)),(zu 30 1 [31,14,62] (by decide)),(R u115 bk113.2.1.1.2 115),(zb 47 5 (by decide))⟩,⟨(zl 19 0 [18,17,23,3,51] (by decide)),bk37.1.2.1.1,(m.sepC 57 (by decide)),(R (R (R (m.outerC [1,38,59] (by decide)) u2 2) u66 66) u103 103)⟩⟩,⟨⟨(zu 3 1 [7,11,35] (by decide)),(zu 24 0 [25,26,28] (by decide)),bk105.2.2.2.2.1,(zu 63 0 [61,55,47] (by decide))⟩,⟨(R (R (zl 10 1 [11,8,14,2,42] (by decide)) u67 67) u73 73),(R (R (zl 28 1 [29,24,20,12,60] (by decide)) u77 77) u85 85),(zu 46 0 [47,62,14] (by decide)),(zb 21 3 (by decide))⟩,⟨(zu 15 0 [13,31,47] (by decide)),(zl 31 0 [30,29,27,23,63] (by decide)),(R u115 (zu 51 1 [50,59,19] (by decide)) 115),(zb 59 3 (by decide))⟩,⟨Z1118,bk37.2.2.1.1,(zu 58 0 [59,62,26] (by decide)),Z1118⟩⟩,⟨⟨(zu 6 0 [7,22,38] (by decide)),(zl 26 1 [27,24,18,10,58] (by decide)),(zu 43 0 [42,35,11] (by decide)),(zu 63 1 [61,59,47] (by decide))⟩,⟨(zl 11 1 [10,9,15,3,27] (by decide)),(zu 29 1 [28,25,13] (by decide)),(zl 47 0 [46,45,39,63,15] (by decide)),(zb 31 4 (by decide))⟩,⟨(zu 15 1 [13,11,31] (by decide)),(zl 31 1 [29,27,23,15,63] (by decide)),(R (R (R (zl 53 1 [52,55,49,61,37] (by decide)) u102 102) u114 114) u117 117),(R (R (R (m.outerC [1,14,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨(R Z1196 u85 85),(zu 39 0 [35,47,7] (by decide)),(zu 59 0 [63,43,27] (by decide)),(R Z1196 u85 85)⟩⟩,⟨⟨(R (R (zl 7 1 [6,5,3,15,23] (by decide)) u70 70) u71 71),(zu 27 0 [25,19,11] (by decide)),(zu 43 1 [41,47,35] (by decide)),(m.conC 6 (by decide))⟩,⟨(R (zl 13 1 [15,9,5,29,45] (by decide)) u70 70),(zu 30 0 [31,26,22] (by decide)),bk49.1.2.2.2.2,(zb 38 4 (by decide))⟩,⟨(R (R (R (zl 17 1 [16,19,25,1,49] (by decide)) u66 66) u81 81) u114 114),(zl 35 0 [34,33,39,43,51] (by decide)),(zl 55 0 [54,53,51,63,23] (by decide)),(R (R (R (m.outerC [1,35,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1212,bk41.1.1.2.2.1,(R (R (R (zl 60 1 [61,62,56,52,44] (by decide)) u109 109) u117 117) u121 121),Z1212⟩⟩⟩,⟨⟨⟨(R u3 (zl 2 0 [3,6,10,18,34] (by decide)) 3),(zu 23 1 [21,19,7] (by decide)),(zl 41 1 [43,45,33,57,9] (by decide)),(zu 63 0 [62,61,55] (by decide))⟩,⟨(R u3 (zu 10 0 [11,2,26] (by decide)) 3),(zu 27 1 [25,19,59] (by decide)),(zu 45 1 [47,41,61] (by decide)),(zb 14 3 (by decide))⟩,⟨(zu 15 0 [14,13,47] (by decide)),(zu 30 1 [26,22,62] (by decide)),(zu 51 0 [49,55,35] (by decide)),(zb 49 4 (by decide))⟩,⟨Z1021,bk37.1.1.2.2.1,(zu 57 0 [59,49,25] (by decide)),Z1021⟩⟩,⟨⟨(R (R (zl 3 1 [2,1,7,11,35] (by decide)) u66 66) u67 67),(zl 25 0 [27,29,17,9,57] (by decide)),bk105.2.1.2.2.2,(zu 63 0 [59,55,31] (by decide))⟩,⟨(zu 11 0 [9,15,27] (by decide)),(zu 29 0 [28,31,61] (by decide)),(zu 46 0 [38,62,14] (by decide)),(zb 22 4 (by decide))⟩,⟨(zu 15 0 [7,31,47] (by decide)),(zl 31 0 [29,27,23,15,63] (by decide)),(zu 51 1 [55,35,19] (by decide)),(zb 61 1 (by decide))⟩,⟨(R (R Z1144 u70 70) u85 85),(zu 39 0 [38,35,47] (by decide)),(zu 58 1 [59,62,42] (by decide)),(R (R Z1144 u70 70) u85 85)⟩⟩,⟨⟨(zu 6 0 [14,22,38] (by decide)),(zu 27 0 [26,25,19] (by decide)),(zu 43 0 [41,47,11] (by decide)),(zu 63 1 [61,47,31] (by decide))⟩,⟨(zl 11 1 [10,15,3,27,43] (by decide)),(zu 29 1 [31,25,13] (by decide)),(zu 47 1 [45,39,63] (by decide)),(zb 35 1 (by decide))⟩,⟨(zu 15 1 [13,31,47] (by decide)),(zu 33 0 [35,41,49] (by decide)),(zu 54 0 [55,62,38] (by decide)),(R (R (R (m.outerC [1,21,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨(R (R Z1200 u71 71) u85 85),(zu 39 1 [35,47,7] (by decide)),(zl 59 0 [58,57,51,43,27] (by decide)),(R (R Z1200 u71 71) u85 85)⟩⟩,⟨⟨(R (zl 7 1 [6,3,15,23,39] (by decide)) u71 71),(zu 27 0 [31,19,59] (by decide)),(zu 43 1 [41,35,11] (by decide)),(zb 2 4 (by decide))⟩,⟨(zl 14 0 [15,12,10,30,46] (by decide)),(zu 30 0 [31,22,62] (by decide)),bk49.2.1.1.1,(zb 41 3 (by decide))⟩,⟨(R u3 (zu 18 0 [19,22,2] (by decide)) 3),(zl 35 0 [34,39,43,51,3] (by decide)),(zl 55 0 [53,51,63,39,23] (by decide)),(R (R (R (m.outerC [1,37,42] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1217,bk41.1.2.2.1.1,(zl 61 0 [63,57,53,45,29] (by decide)),Z1217⟩⟩⟩,⟨⟨⟨(R u3 (zu 3 0 [2,7,35] (by decide)) 3),(zu 23 1 [21,7,55] (by decide)),bk41.2.2.1.2.2,(zu 63 0 [62,59,47] (by decide))⟩,⟨(R u3 (zu 10 0 [14,2,42] (by decide)) 3),(zu 27 1 [31,11,59] (by decide)),(R (R (zl 45 1 [44,47,41,37,61] (by decide)) u102 102) u109 109),(zb 19 1 (by decide))⟩,⟨(zu 15 0 [14,7,31] (by decide)),(zl 30 1 [31,28,22,14,62] (by decide)),(zu 51 0 [49,35,19] (by decide)),(zb 55 3 (by decide))⟩,⟨Z1036,(zl 37 0 [39,33,45,53,5] (by decide)),(zu 57 0 [49,41,25] (by decide)),Z1036⟩⟩,⟨⟨(zu 5 0 [7,13,37] (by decide)),(zl 25 1 [27,29,17,9,57] (by decide)),bk105.2.1.1.2,(zu 63 1 [62,61,47] (by decide))⟩,⟨(zl 11 0 [10,9,3,27,43] (by decide)),(zu 29 0 [31,25,13] (by decide)),(zu 46 1 [42,62,14] (by decide)),(zb 26 0 (by decide))⟩,⟨(zu 15 1 [14,13,47] (by decide)),(zu 31 1 [30,27,63] (by decide)),(zu 53 0 [55,49,37] (by decide)),(zb 62 2 (by decide))⟩,⟨Z1153,(zu 39 0 [38,47,7] (by decide)),(zu 58 1 [59,42,26] (by decide)),Z1153⟩⟩,⟨⟨(zl 7 0 [6,5,3,15,39] (by decide)),(zu 27 0 [26,31,11] (by decide)),(zu 43 0 [47,35,59] (by decide)),(zu 63 1 [55,47,31] (by decide))⟩,⟨(zu 13 0 [12,9,5] (by decide)),(zu 29 1 [31,13,61] (by decide)),(zl 47 1 [46,45,43,63,15] (by decide)),(zb 35 5 (by decide))⟩,⟨(zu 15 1 [7,31,47] (by decide)),(m.sepC 34 (by decide)),(R u115 (zu 54 1 [55,50,62] (by decide)) 115),(R (R (R (m.outerC [1,25,37] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1204,(R (R (zl 39 1 [38,37,35,47,7] (by decide)) u102 102) u103 103),(zl 59 1 [58,57,63,51,27] (by decide)),Z1204⟩⟩,⟨⟨(zu 9 0 [11,13,41] (by decide)),(zu 27 1 [26,25,19] (by decide)),(zu 43 1 [47,59,11] (by decide)),(zb 7 2 (by decide))⟩,⟨(zu 14 1 [15,30,46] (by decide)),(zu 30 0 [22,14,62] (by decide)),(R u115 bk113.2.2.2.2.2 115),(zb 42 3 (by decide))⟩,⟨(R u115 (zu 18 1 [19,22,50] (by decide)) 115),(zl 35 1 [34,33,39,43,51] (by decide)),(zu 55 1 [53,63,23] (by decide)),(R (R (R (m.outerC [1,37,59] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1221,bk41.1.2.2.2.1,(zu 61 1 [60,53,45] (by decide)),Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.2.1 3),(zu 23 1 [22,19,31] (by decide)),bk105.1.2.1.2,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨(zu 9 1 [11,25,41] (by decide)),(zu 27 1 [26,19,11] (by decide)),(zu 45 0 [47,41,61] (by decide)),(zb 11 1 (by decide))⟩,⟨(R (R (zl 14 1 [15,12,6,30,46] (by decide)) u71 71) u77 77),(zu 30 1 [31,26,62] (by decide)),(R u115 bk113.2.1.2.1 115),(zb 47 3 (by decide))⟩,⟨(zu 19 0 [18,23,27] (by decide)),(zl 35 1 [33,39,43,51,3] (by decide)),(zl 55 1 [54,53,51,39,23] (by decide)),(R (R (R (m.outerC [1,38,47] (by decide)) u2 2) u66 66) u103 103)⟩⟩,⟨⟨(zu 3 0 [7,11,35] (by decide)),(zl 23 1 [22,21,19,31,55] (by decide)),bk41.2.1.1.1,(zu 63 0 [61,59,55] (by decide))⟩,⟨(zu 10 1 [11,26,42] (by decide)),(R (R (zl 28 1 [29,30,24,20,12] (by decide)) u77 77) u85 85),(zu 46 0 [47,42,14] (by decide)),(zb 21 0 (by decide))⟩,⟨(zu 15 0 [13,11,47] (by decide)),(zu 31 0 [27,15,63] (by decide)),(R u115 (zu 51 1 [50,55,35] (by decide)) 115),(zb 59 1 (by decide))⟩,⟨Z1041,bk37.2.1.1.2,(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u114 114) u121 121),Z1041⟩⟩,⟨⟨(R u3 (zu 6 0 [7,2,38] (by decide)) 3),(zl 26 0 [27,30,18,10,58] (by decide)),(zu 43 0 [42,47,59] (by decide)),(zu 63 1 [62,55,31] (by decide))⟩,⟨(zu 11 1 [10,3,27] (by decide)),(zu 29 0 [25,13,61] (by decide)),(zl 47 0 [46,45,43,39,63] (by decide)),(zb 31 1 (by decide))⟩,⟨(zu 15 1 [14,7,47] (by decide)),(zl 31 1 [30,29,27,15,63] (by decide)),(zu 53 0 [49,61,21] (by decide)),(R (R (R (m.outerC [1,11,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1169,(zu 39 0 [37,47,55] (by decide)),(zu 59 0 [58,63,27] (by decide)),Z1169⟩⟩,⟨⟨(zu 7 1 [3,15,23] (by decide)),(zu 27 0 [25,31,19] (by decide)),(zu 43 1 [42,35,59] (by decide)),(m.conC 10 (by decide))⟩,⟨(R (R (zl 13 1 [12,15,9,5,45] (by decide)) u70 70) u77 77),(m.sepC 30 (by decide)),bk49.1.2.1.2.2,(zb 38 0 (by decide))⟩,⟨(zu 17 0 [21,25,49] (by decide)),(R u115 (zu 34 1 [35,42,50] (by decide)) 115),(m.sepC 55 (by decide)),(R (R (R (m.outerC [1,28,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1209,(R (R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u109 109) u121 121),(m.sepC 60 (by decide)),Z1209⟩⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.1 3),(zu 23 1 [22,31,55] (by decide)),bk105.1.1.1.2,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨(m.sepC 10 (by decide)),(zu 27 1 [25,31,11] (by decide)),(zu 45 0 [41,37,61] (by decide)),(zb 11 5 (by decide))⟩,⟨(zu 15 0 [14,13,11] (by decide)),(zu 30 1 [28,26,62] (by decide)),(R u115 (zl 50 1 [51,54,58,34,18] (by decide)) 115),(zb 49 1 (by decide))⟩,⟨(zl 19 0 [18,17,27,3,51] (by decide)),bk37.1.2.1.2,(zu 57 0 [59,61,49] (by decide)),(R (R (R (m.outerC [1,38,61] (by decide)) u2 2) u66 66) u103 103)⟩⟩,⟨⟨(zu 3 1 [7,19,35] (by decide)),(zu 24 1 [25,26,28] (by decide)),bk105.2.2.2.1,(zu 63 0 [61,55,31] (by decide))⟩,⟨(R (R (zl 10 1 [11,8,2,26,42] (by decide)) u67 67) u73 73),(m.sepC 29 (by decide)),(zu 46 0 [42,38,62] (by decide)),(zb 21 4 (by decide))⟩,⟨(zu 15 0 [11,7,31] (by decide)),(zl 31 0 [30,29,27,15,63] (by decide)),(R u115 (zu 51 1 [50,35,19] (by decide)) 115),(zb 59 4 (by decide))⟩,⟨Z1121,bk37.2.2.1.2.1,(zu 58 0 [59,42,26] (by decide)),Z1121⟩⟩,⟨⟨(R u3 (zu 6 0 [2,14,22] (by decide)) 3),(zl 26 1 [27,30,18,10,58] (by decide)),(zu 43 0 [42,59,11] (by decide)),(zu 63 1 [61,59,31] (by decide))⟩,⟨(zl 11 1 [10,9,15,3,43] (by decide)),(zu 29 1 [28,21,13] (by decide)),(zl 47 0 [46,43,39,63,15] (by decide)),(zb 31 5 (by decide))⟩,⟨(zu 15 1 [13,11,47] (by decide)),(m.sepC 33 (by decide)),(R (R (R (zl 53 1 [52,55,49,37,21] (by decide)) u102 102) u114 114) u117 117),(R (R (R (m.outerC [1,14,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨(R (R Z1197 u71 71) u85 85),(zu 39 0 [35,55,7] (by decide)),(zl 59 0 [58,57,63,51,43] (by decide)),(R (R Z1197 u71 71) u85 85)⟩⟩,⟨⟨(R (R (zl 7 1 [6,5,3,15,39] (by decide)) u70 70) u71 71),(zu 27 0 [25,19,59] (by decide)),(zu 43 1 [41,47,59] (by decide)),(zb 2 1 (by decide))⟩,⟨(m.sepC 14 (by decide)),(zu 30 0 [31,26,14] (by decide)),bk49.1.2.2.2.1,(zb 38 5 (by decide))⟩,⟨(R (R (R (zl 17 1 [16,21,25,1,49] (by decide)) u66 66) u81 81) u114 114),(zl 35 0 [34,33,39,43,3] (by decide)),(zl 55 0 [54,53,51,39,23] (by decide)),(R (R (R (m.outerC [1,35,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1213,bk41.1.2.1.1,(R (R (R (zl 60 1 [61,56,52,44,28] (by decide)) u109 109) u117 117) u121 121),Z1213⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(zu 23 1 [21,19,55] (by decide)),(m.sepC 42 (by decide)),(zu 63 0 [62,61,47] (by decide))⟩,⟨(R u3 (zu 10 0 [11,2,42] (by decide)) 3),(zu 27 1 [25,11,59] (by decide)),(zu 45 1 [47,41,13] (by decide)),(zb 14 4 (by decide))⟩,⟨(zu 15 0 [14,11,7] (by decide)),(zu 30 1 [26,14,62] (by decide)),(zu 51 0 [49,55,19] (by decide)),(zb 55 0 (by decide))⟩,⟨Z1023,bk37.1.2.2.2.1,(zu 57 0 [59,41,25] (by decide)),Z1023⟩⟩,⟨⟨(R (R (zl 3 1 [2,1,7,19,35] (by decide)) u66 66) u67 67),(zu 25 1 [24,17,57] (by decide)),bk105.2.2.1.1,(zu 63 0 [59,47,31] (by decide))⟩,⟨(zl 11 0 [10,9,15,3,27] (by decide)),(zu 29 0 [28,25,13] (by decide)),(zu 46 1 [47,42,62] (by decide)),(zb 22 5 (by decide))⟩,⟨(zu 15 1 [14,13,11] (by decide)),(zu 31 1 [30,29,63] (by decide)),(zu 51 1 [59,35,19] (by decide)),(m.conC 7 (by decide))⟩,⟨(R (R Z1145 u70 70) u85 85),(zu 39 0 [38,35,55] (by decide)),(zu 58 1 [59,62,26] (by decide)),(R (R Z1145 u70 70) u85 85)⟩⟩,⟨⟨(m.sepC 7 (by decide)),(zu 27 0 [26,25,11] (by decide)),(zu 43 0 [41,35,59] (by decide)),(zu 63 1 [59,55,47] (by decide))⟩,⟨(zl 11 1 [9,15,3,27,43] (by decide)),(zu 29 1 [31,25,61] (by decide)),(zu 47 1 [39,63,15] (by decide)),(zb 35 2 (by decide))⟩,⟨(zu 15 1 [11,7,31] (by decide)),(zu 33 0 [37,41,49] (by decide)),(zu 54 0 [55,62,22] (by decide)),(R (R (R (m.outerC [1,21,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1201,(zu 39 1 [35,55,7] (by decide)),(zl 59 0 [58,63,51,43,27] (by decide)),Z1201⟩⟩,⟨⟨(R (zl 7 1 [5,3,15,23,39] (by decide)) u70 70),(zu 27 0 [31,11,59] (by decide)),(zu 43 1 [41,59,11] (by decide)),(zb 2 5 (by decide))⟩,⟨(zl 14 0 [15,12,6,30,46] (by decide)),(zu 30 0 [31,14,62] (by decide)),bk49.1.1.2.2.1,(zb 41 4 (by decide))⟩,⟨(R u3 (zu 18 0 [19,26,2] (by decide)) 3),(zl 35 0 [33,39,43,51,3] (by decide)),(zu 55 1 [54,63,23] (by decide)),(R (R (R (m.outerC [1,37,47] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1218,bk41.1.2.2.1.2,(zu 61 1 [60,57,53] (by decide)),Z1218⟩⟩⟩,⟨⟨⟨(R u3 (zu 3 0 [2,11,19] (by decide)) 3),(zu 23 1 [19,31,7] (by decide)),bk41.2.1.2.2.2,(zu 63 0 [62,59,31] (by decide))⟩,⟨(zu 10 0 [14,26,42] (by decide)),(zu 27 1 [19,11,59] (by decide)),(R (R (zl 45 1 [44,41,37,61,13] (by decide)) u102 102) u109 109),(zb 19 2 (by decide))⟩,⟨(zu 15 0 [14,7,47] (by decide)),(zl 30 1 [31,26,22,14,62] (by decide)),(zu 51 0 [55,59,19] (by decide)),(m.conC 9 (by decide))⟩,⟨Z1037,bk37.2.2.1.2.2,(zu 57 1 [59,61,41] (by decide)),Z1037⟩⟩,⟨⟨(zu 5 0 [7,21,37] (by decide)),(m.sepC 26 (by decide)),bk105.2.2.1.2.1,(zu 63 1 [62,59,55] (by decide))⟩,⟨(zl 11 0 [10,15,3,27,43] (by decide)),(zu 29 0 [31,25,61] (by decide)),(R (R (zl 46 1 [47,44,42,38,62] (by decide)) u103 103) u109 109),(zb 26 2 (by decide))⟩,⟨(zu 15 1 [14,11,7] (by decide)),(zu 31 1 [29,27,63] (by decide)),(zu 53 0 [55,49,21] (by decide)),(zb 62 5 (by decide))⟩,⟨Z1155,(zu 39 0 [38,55,7] (by decide)),(R u115 (zu 58 1 [62,50,42] (by decide)) 115),Z1155⟩⟩,⟨⟨(zl 7 0 [6,5,3,23,39] (by decide)),(zu 27 0 [26,31,59] (by decide)),(zu 43 0 [47,59,11] (by decide)),(zl 63 1 [62,61,59,55,31] (by decide))⟩,⟨(zu 13 0 [12,5,29] (by decide)),(zu 29 1 [25,21,13] (by decide)),(zl 47 1 [46,45,39,63,15] (by decide)),(zb 37 1 (by decide))⟩,⟨(zl 15 1 [14,13,11,31,47] (by decide)),(zu 34 0 [35,38,42] (by decide)),(R u115 (zu 54 1 [55,50,22] (by decide)) 115),(R (R (R (m.outerC [1,25,38] (by decide)) u2 2) u66 66) u103 103)⟩,⟨Z1205,(R (R (zl 39 1 [38,37,35,55,7] (by decide)) u102 102) u103 103),(zl 59 1 [58,57,63,43,27] (by decide)),Z1205⟩⟩,⟨⟨(zu 9 0 [11,25,41] (by decide)),(zu 27 1 [26,25,59] (by decide)),(zu 43 1 [35,59,11] (by decide)),(zb 7 3 (by decide))⟩,⟨(zu 14 1 [10,30,46] (by decide)),(zu 30 1 [31,28,26] (by decide)),(R u115 bk113.2.2.2.1 115),(zb 42 4 (by decide))⟩,⟨(R u115 (zu 18 1 [19,26,50] (by decide)) 115),(zl 35 1 [34,33,39,43,3] (by decide)),(zu 55 1 [51,63,23] (by decide)),(R (R (R (m.outerC [1,37,61] (by decide)) u2 2) u66 66) u102 102)⟩,⟨Z1228,(zl 41 0 [43,45,33,57,9] (by decide)),(zu 61 1 [60,53,29] (by decide)),Z1228⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
