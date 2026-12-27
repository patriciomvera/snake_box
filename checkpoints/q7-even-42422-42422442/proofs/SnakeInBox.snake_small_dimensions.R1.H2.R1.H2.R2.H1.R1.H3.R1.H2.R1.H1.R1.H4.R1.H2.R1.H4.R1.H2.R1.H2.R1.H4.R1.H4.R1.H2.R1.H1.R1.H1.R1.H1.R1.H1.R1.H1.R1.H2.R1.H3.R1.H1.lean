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
private def s27997 : Store4 := (node (node (node (node (node (lf 122889) (lf 106114751783085) (lf 14832836821) (lf 141304224653533)) (node (lf 46732801187861) (lf 106115288719529) (lf 9150593986187843141784) (lf 3490065)) (node (lf 104464343359638) (lf 140200686117051) (lf 1908903) (lf 3375457)) (node (lf 12282355879) (lf 8560226109437932765320) (lf 141303419117745) (lf 17046683724))) (node (node (lf 4899151881) (lf 132504104607913) (lf 6376054855) (lf 70927023743073)) (node (lf 5838921751) (lf 7084382990303170461848) (lf 1826911) (lf 3457321)) (node (lf 53330676293663) (lf 9371806279240076607646) (lf 62129453998121) (lf 3506545)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 139104933028021) (lf 8560081976655523119240))) (node (node (lf 42334217805837) (lf 65424767508519) (lf 9076798002144061472918) (lf 141304358969569)) (node (lf 84628054252200188107194376) (lf 35738221912093) (lf 123160269340830) (lf 3473719)) (node (lf 106113677910169) (lf 106115288670369) (lf 68727060930637) (lf 9664299024)) (node (lf 61027123601455) (lf 53331750395977) (lf 17114783927) (lf 61027123601455))) (node (node (lf 82209907429036952849072140) (lf 31339772715033) (lf 123709622509769) (lf 3416479)) (node (lf 18143888187405) (lf 139100905971885) (lf 9445746397715736690848) (lf 3440973)) (node (lf 1351717) (lf 5302198343) (lf 140203907735727) (lf 12214435894)) (node (lf 35737416622121) (lf 131956429430928) (lf 9187586568371679461560) (lf 35737416622121)))) (node (node (node (lf 188431) (lf 97318524493969) (lf 14832804037) (lf 9445881521099734106334)) (node (lf 117110136348821) (lf 136901614297257) (lf 53332555767837) (lf 3424537)) (node (lf 999903581619609750) (lf 106115691307167) (lf 2023623) (lf 3490145)) (node (lf 89462576903014139050622984) (lf 647245) (lf 9445818464106941382832) (lf 819278))) (node (node (lf 40134926016521) (lf 8855301943827497320592) (lf 7986667543) (lf 70926889590881)) (node (lf 118209782210711) (lf 1126004373065261234) (lf 69825498701903) (lf 3391789)) (node (lf 35736342732817) (lf 70922862469153) (lf 16175145129) (lf 3424633)) (node (lf 32438747504683) (lf 7449731143) (lf 2023543) (lf 32438747504683))) (node (node (lf 25840603766799) (lf 105015777091735) (lf 53332287348761) (lf 141304358772929)) (node (lf 101715094446217) (lf 106115557187741) (lf 106389051217826615441096736) (lf 3440961)) (node (lf 123708011454623) (lf 9445602264933595480224) (lf 59930162339885) (lf 10469605404)) (node (lf 91277957943850287122137102) (lf 53331750395921) (lf 70926621122617) (lf 91277957943850287122137102))) (node (node (lf 114910844559497) (lf 35737953542169) (lf 119311441666201) (lf 3547567)) (node (lf 120958896832669) (lf 35738356244535) (lf 7047258181) (lf 3440975)) (node (lf 99517413531813) (lf 14362935495) (lf 70926084202545) (lf 12885524544)) (node (lf 62126769446959) (lf 1744981) (lf 69827377979451) (lf 62126769446959)))) (node (node (node (lf 581655) (lf 132503030849681) (lf 14295802005) (lf 2105473)) (node (lf 2080579607) (lf 136902151184565) (lf 51132995575837) (lf 3359007)) (node (lf 18144022470673) (lf 140200551866543) (lf 1908841) (lf 3424613)) (node (lf 89464347826477860678582280) (lf 5436448781) (lf 68727597867093) (lf 17046683726))) (node (node (lf 110512261243017) (lf 12215287987) (lf 16577667287) (lf 70926889394241)) (node (lf 117659959279767) (lf 35738222026805) (lf 52232641437727) (lf 3359023)) (node (lf 53328528744465) (lf 96718788228421268288176160) (lf 136905372803273) (lf 3539321)) (node (lf 130304812884133) (lf 100949364644900102929432590) (lf 69826975031351) (lf 130304812884133))) (node (node (lf 5301854223) (lf 1515577) (lf 53332287332425) (lf 141304224686305)) (node (lf 7969822190145161576596) (lf 139100906021037) (lf 106390194929469984315408416) (lf 3547567)) (node (lf 106113677893777) (lf 46734412161093) (lf 16913375404) (lf 11274911784)) (node (lf 130854635831471) (lf 62128917192721) (lf 113643749955258445950943288) (lf 130854635831471))) (node (node (lf 114361021636744) (lf 66524279119897) (lf 123709622493337) (lf 3424519)) (node (lf 86440483642843358226989070) (lf 69823350956087) (lf 7315693605) (lf 3391829)) (node (lf 1368103) (lf 99135754491495030974873608) (lf 111225898279995991998988336) (lf 639052)) (node (lf 62125695672361) (lf 5973385237) (lf 114852675792889672658419804) (lf 62125695672361)))) (node (node (node (lf 1677860873) (lf 106114751766673) (lf 6376071255) (lf 70927023841345)) (node (lf 47832447000599) (lf 106115288604825) (lf 139103322218653) (lf 3522847)) (node (lf 35736342749209) (lf 140200551768223) (lf 66527500738633) (lf 3408241)) (node (lf 101716168319113) (lf 6241755149) (lf 68727329300565) (lf 101716168319113))) (node (node (lf 109962438312073) (lf 134702859493557) (lf 14967038103) (lf 70926084087873)) (node (lf 84628054144109948558278664) (lf 68723570860085) (lf 123710025162911) (lf 3391797)) (node (lf 88521357631633) (lf 106115691389105) (lf 1941613) (lf 3359103)) (node (lf 129754989961380) (lf 44535523123217) (lf 16712130775) (lf 129754989961380))) (node (node (lf 26940249612297) (lf 66524279136309) (lf 48933972287513) (lf 141303956250817)) (node (lf 32437673631771) (lf 106115557073053) (lf 9445746397716005191888) (lf 3457353)) (node (lf 123705863905425) (lf 1638597) (lf 62129856700463) (lf 11677564974)) (node (lf 26941189365801) (lf 132506252353681) (lf 113643749955257345633878072) (lf 26941189365801))) (node (node (lf 1220629) (lf 66524279021593) (lf 136904298930377) (lf 3375377)) (node (lf 86441664369572614550765582) (lf 34638307647519) (lf 107598678076773038304034852) (lf 3359063)) (node (lf 3691372583) (lf 114912455614601) (lf 132507057856689) (lf 819276)) (node (lf 62126769446953) (lf 7852433477) (lf 139105067245789) (lf 62126769446953))))) (node (node (node (node (lf 188425) (lf 97318524526737) (lf 14564368581) (lf 139104664527069)) (node (lf 99516339658901) (lf 106115288719513) (lf 1810525) (lf 3522833)) (node (lf 122056529404054) (lf 106115691372719) (lf 2023663) (lf 3408225)) (node (lf 100067236446375) (lf 8560262138234951729288) (lf 9445818464107210014928) (lf 14227767374))) (node (node (lf 4899282953) (lf 132503030800529) (lf 7986733143) (lf 70927023743041)) (node (lf 100615985504407) (lf 138001528627387) (lf 53332690001999) (lf 3506473)) (node (lf 18143888220177) (lf 1581121) (lf 66527500509225) (lf 3539313)) (node (lf 8560118005452542083208) (lf 7449747535) (lf 136905641074869) (lf 8560118005452542083208))) (node (node (lf 2080514063) (lf 93694038668630720082395158) (lf 1777753) (lf 141304358969537)) (node (lf 84122774184073) (lf 68723839311917) (lf 139652943757470) (lf 3506487)) (node (lf 123705863954585) (lf 141300197630113) (lf 62129722466349) (lf 9664315408)) (node (lf 61026184060943) (lf 62127843418185) (lf 140204310192311) (lf 61026184060943))) (node (node (lf 82209907429036952849072136) (lf 66524279136297) (lf 136904298930391) (lf 3449251)) (node (lf 51131384569877) (lf 139100905971869) (lf 9445746396616225063072) (lf 3457357)) (node (lf 55528357437477) (lf 5839069255) (lf 17114718383) (lf 12214452278)) (node (lf 26941189333009) (lf 712789) (lf 9445854497302006923448) (lf 26941189333009)))) (node (node (node (lf 319503) (lf 132503030849705) (lf 16443482325) (lf 9445881521099734106302)) (node (lf 116560313385109) (lf 136901614297241) (lf 68725987057741) (lf 3473689)) (node (lf 122058542669974) (lf 140200686117039) (lf 2023591) (lf 3514795)) (node (lf 89464347826477860678582308) (lf 5436448837) (lf 9445818463007429755056) (lf 16107044942))) (node (node (lf 92919001391241) (lf 8855301943827497287824) (lf 103367511432038939215052822) (lf 70926889590849)) (node (lf 100066162573463) (lf 137451705696443) (lf 53332689936415) (lf 3440941)) (node (lf 53328528777233) (lf 96716463925156082222497824) (lf 16712016073) (lf 3449251)) (node (lf 33538124898317) (lf 7449862223) (lf 69827109511255) (lf 33538124898317))) (node (node (lf 43432789811215) (lf 9076653869361651925142) (lf 66526426882121) (lf 141304224751857)) (node (lf 101715631349897) (lf 139101174472891) (lf 106390194929471084095537184) (lf 3473729)) (node (lf 88521223381137) (lf 9445602264933327044768) (lf 139104396091565) (lf 10469621788)) (node (lf 104465417232550) (lf 62127843418129) (lf 70926621024313) (lf 104465417232550))) (node (node (lf 114910844690577) (lf 66524816023605) (lf 136903762043033) (lf 3358983)) (node (lf 120958896808084) (lf 35738356244527) (lf 7047258149) (lf 3457359)) (node (lf 11544101029) (lf 1646665) (lf 111225898279995991999184976) (lf 12885540928)) (node (lf 62125695688721) (lf 6241853525) (lf 140204713140411) (lf 62125695688721)))) (node (node (node (lf 581671) (lf 106114751766697) (lf 16443416725) (lf 70927023841401)) (node (lf 47830836387863) (lf 101716973658265) (lf 68725718491165) (lf 3440927)) (node (lf 35736342749213) (lf 105015642808479) (lf 66528037642341) (lf 3457381)) (node (lf 89464347826477860678565896) (lf 6241755205) (lf 66528306045013) (lf 109956397891656))) (node (node (lf 92369178460297) (lf 93091568025198314593337380) (lf 14564384919) (lf 70926621089889)) (node (lf 1253401) (lf 35738222026781) (lf 69825364418591) (lf 3457327)) (node (lf 53330676293657) (lf 96718788228421268019740704) (lf 136905372803241) (lf 3375485)) (node (lf 103365905588388) (lf 1712209) (lf 17114800375) (lf 103365905588388))) (node (node (lf 5301985295) (lf 35737953558581) (lf 66526963769429) (lf 141304224686273)) (node (lf 7969822186296669536392) (lf 106115557138605) (lf 141302345490641) (lf 3375433)) (node (lf 123705863938193) (lf 55530505183301) (lf 1957999) (lf 11274928168)) (node (lf 1071961176731410598) (lf 132506252353737) (lf 113643749955258445950812216) (lf 1071961176731410598))) (node (node (lf 114361021759633) (lf 35737953443865) (lf 136903762026697) (lf 3457287)) (node (lf 86441664234464075638292494) (lf 35738356146207) (lf 7852564549) (lf 3424597)) (node (lf 30239724216359) (lf 99135754527523827993837576) (lf 111225898279995991730552880) (lf 14227767372)) (node (lf 62126769446957) (lf 6241820741) (lf 114852675792889672658419772) (lf 62126769446957)))) (node (node (node (lf 2751602697) (lf 132504104607917) (lf 5973401671) (lf 70927023808625)) (node (lf 3691241495) (lf 136902151184553) (lf 139103053717661) (lf 3375401)) (node (lf 53328528793625) (lf 7084410014100092207262) (lf 66527500738601) (lf 3441009)) (node (lf 101716705222793) (lf 7315496973) (lf 68727329300533) (lf 101716705222793))) (node (node (lf 24740957921293) (lf 9002857885867424759956) (lf 16577650887) (lf 141304359002353)) (node (lf 84628054252200188107210772) (lf 35738221977645) (lf 140202833862815) (lf 3424565)) (node (lf 106113677910173) (lf 106115691389089) (lf 68727060930661) (lf 3383707)) (node (lf 1433647) (lf 62128917192783) (lf 16712130743) (lf 1433647))) (node (node (lf 82208726765350394861289480) (lf 35737953558569) (lf 66526426865689) (lf 141303956119745)) (node (lf 1286173) (lf 139101174472877) (lf 8302034753247350751392) (lf 3490121)) (node (lf 123708011454617) (lf 1736901) (lf 69826438094895) (lf 11677581358)) (node (lf 35737416622125) (lf 131956429430984) (lf 9445854497302812360920) (lf 35737416622125))) (node (node (lf 29139004497941) (lf 106115288719541) (lf 123709622395033) (lf 3408145)) (node (lf 105014166282391) (lf 69823216672815) (lf 1958121) (lf 3424599)) (node (lf 100617059377319) (lf 128107132035209) (lf 141303419347153) (lf 16107044940)) (node (lf 62125695639569) (lf 5704818709) (lf 139105067245757) (lf 62125695639569))))) (node (node (node (node (lf 319497) (lf 132503030849709) (lf 16443449557) (lf 9445872510601273245884)) (node (lf 117108525703317) (lf 136902151184567) (lf 53332555767885) (lf 3375385)) (node (lf 999903581619609750) (lf 106115691372703) (lf 1958087) (lf 3440993)) (node (lf 1384489) (lf 8560262142083443769480) (lf 9445818464107210014896) (lf 14362001486))) (node (node (lf 22541666230281) (lf 132504104607889) (lf 6376054807) (lf 70927023611969)) (node (lf 118208171548823) (lf 138001394393267) (lf 69825498701911) (lf 3522857)) (node (lf 35736342732825) (lf 35738356162593) (lf 16712081641) (lf 3375481)) (node (lf 8560118009301034123400) (lf 5436465167) (lf 139104664330421) (lf 8560118009301034123400))) (node (node (lf 3154255887) (lf 93696104730989123407855654) (lf 53332287348809) (lf 141304358904033)) (node (lf 101715631349911) (lf 68723839311901) (lf 1843297) (lf 3375425)) (node (lf 106113677910161) (lf 9445602264933595545776) (lf 68726792429645) (lf 10201169944)) (node (lf 61027123585063) (lf 44535388905489) (lf 16577650871) (lf 61027123585063))) (node (node (lf 82209907429036952849055752) (lf 66524279136281) (lf 123709622509721) (lf 3482023)) (node (lf 103364831715476) (lf 139100905906333) (lf 7315726437) (lf 3490125)) (node (lf 55528894308389) (lf 5839118407) (lf 139654084812974) (lf 12482871354)) (node (lf 62125695688745) (lf 1761493) (lf 9445854496202495295672) (lf 62125695688745)))) (node (node (node (lf 581647) (lf 106114751783057) (lf 14832803989) (lf 9445881521099733975230)) (node (lf 116560313417877) (lf 106115288703145) (lf 53332555702301) (lf 3490073)) (node (lf 1318945) (lf 140200686117023) (lf 1630375) (lf 3539297)) (node (lf 89464347790445215167578120) (lf 6241787981) (lf 2007157) (lf 16643981390))) (node (node (lf 110511187435657) (lf 32439284441139) (lf 14967054551) (lf 70926889525345)) (node (lf 117658348617879) (lf 137451571470514) (lf 69825498701855) (lf 3457325)) (node (lf 53330676293661) (lf 96718788228421268288241712) (lf 16712016041) (lf 3473785)) (node (lf 90673421184014633310388236) (lf 6375989263) (lf 69827109511223) (lf 90673421184014633310388236))) (node (node (lf 43433863553039) (lf 9076626847213796245654) (lf 48934106505241) (lf 141304224751841)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 106390194929471084095471648) (lf 3506497)) (node (lf 106113677893785) (lf 9445602263833815416992) (lf 16913400045) (lf 10603823134)) (node (lf 1071961176731410598) (lf 53331750363153) (lf 70926620893241) (lf 1071961176731410598))) (node (node (lf 96767761850504) (lf 31339638497305) (lf 123709622493385) (lf 3383707)) (node (lf 990895282853224596) (lf 35738356211759) (lf 7852630117) (lf 3490127)) (node (lf 12080971941) (lf 99135754527527676485877828) (lf 111225898279995991999184944) (lf 13422395464)) (node (lf 35737416605737) (lf 5973385285) (lf 17047716091) (lf 35737416605737)))) (node (node (node (lf 9666409167489918418952) (lf 97318390276241) (lf 9003002018649834291348) (lf 70927023841393)) (node (lf 3691192343) (lf 136901614280873) (lf 139103322218709) (lf 3473695)) (node (lf 53328528793629) (lf 140200551833775) (lf 62129454227529) (lf 3506533)) (node (lf 97318121824393) (lf 5167947789) (lf 66528306044981) (lf 97318121824393))) (node (node (lf 109961364504713) (lf 93091568025198314593222676) (lf 14967038151) (lf 70926621089857)) (node (lf 31338296188949) (lf 68723839311931) (lf 69825364353055) (lf 3506479)) (node (lf 53330676293649) (lf 96718788228420168508112928) (lf 132506789159081) (lf 3391869)) (node (lf 129754184655012) (lf 53331750412361) (lf 140204444672215) (lf 129754184655012))) (node (node (lf 43433863667727) (lf 31339772813353) (lf 53332287332377) (lf 141304224555201)) (node (lf 7969822190145161576584) (lf 106115557138589) (lf 141302345474257) (lf 3408201)) (node (lf 123708011454621) (lf 55531042054213) (lf 69826572574799) (lf 11543347244)) (node (lf 130854635823270) (lf 123709085524113) (lf 113643491687329514818043960) (lf 130854635823270))) (node (node (lf 936845490254913672) (lf 66524816023593) (lf 119311307448473) (lf 3490055)) (node (lf 86441664369572614550798358) (lf 69823350956079) (lf 7852564517) (lf 3473749)) (node (lf 3154452519) (lf 99135754527527676485877768) (lf 111225898279994892218925104) (lf 14362001484)) (node (lf 62125695672337) (lf 7852499029) (lf 114852675792886373586534460) (lf 62125695672337)))) (node (node (node (lf 4899086345) (lf 132503030833297) (lf 7986683991) (lf 70927023808609)) (node (lf 5838725143) (lf 136902151184537) (lf 138553499295956) (lf 3408169)) (node (lf 35736342749201) (lf 9371810785588751483038) (lf 57731139051561) (lf 3457393)) (node (lf 6789194545579406164104) (lf 100344827939109294114897932) (lf 64328208916533) (lf 6789194545579406164104))) (node (node (lf 42333143965709) (lf 9002857885867424645268) (lf 14430036119) (lf 141304359002337)) (node (lf 84628054252196339615170568) (lf 35738221977629) (lf 140202699579551) (lf 3359031)) (node (lf 123705863954589) (lf 141300197744825) (lf 62129722662989) (lf 3441023)) (node (lf 34637904994343) (lf 53331750412305) (lf 136905775308983) (lf 34637904994343))) (node (node (lf 82209907356971112272592904) (lf 35737953558553) (lf 66526963769417) (lf 141303419248833)) (node (lf 15944730714125) (lf 139101174472861) (lf 9445746397716005191840) (lf 3539273)) (node (lf 123708011454609) (lf 1630279) (lf 17114734831) (lf 12080218164)) (node (lf 26941189365777) (lf 123159329702032) (lf 9445854497302812360888) (lf 26941189365777))) (node (node (lf 46731190542357) (lf 101717107974313) (lf 136904298930329) (lf 3440913)) (node (lf 122608365609119) (lf 69823216607263) (lf 2023657) (lf 3473751)) (node (lf 11745435815) (lf 8560262142083443769540) (lf 141303419347121) (lf 16643981388)) (node (lf 62126769446929) (lf 7852433429) (lf 139105067180253) (lf 62126769446929))))) (node (node (node (node (lf 581641) (lf 106114751783081) (lf 14564368533) (lf 115457138711701987074490430)) (node (lf 117110136316053) (lf 101717107875993) (lf 68725987057749) (lf 3408153)) (node (lf 122058542678175) (lf 140200686117047) (lf 1958055) (lf 3473761)) (node (lf 31339370061863) (lf 8560262142083443753096) (lf 8892402629997261095088) (lf 15033172046))) (node (node (lf 40133852274697) (lf 8855301943827497320616) (lf 7986667591) (lf 70926889590897)) (node (lf 118209782161559) (lf 104466222637234) (lf 53332690001951) (lf 3375405)) (node (lf 53328528777241) (lf 70922862534689) (lf 16175145161) (lf 3408249)) (node (lf 8560118009301034107016) (lf 6375989319) (lf 138554908508340) (lf 8560118009301034107016))) (node (node (lf 5301739535) (lf 93696104730989123407757334) (lf 66526963769431) (lf 141304358904001)) (node (lf 101715094462601) (lf 68723570810909) (lf 106390194929471084095537232) (lf 3408193)) (node (lf 123705863954577) (lf 9445602264933595545760) (lf 68726792429613) (lf 10201186328)) (node (lf 91276186993368266130636814) (lf 62128917192781) (lf 70926621139001) (lf 91276186993368266130636814))) (node (node (lf 97317584773257) (lf 35737953542185) (lf 136903762043081) (lf 3514795)) (node (lf 120957017759892) (lf 1564735) (lf 7852597349) (lf 3359055)) (node (lf 55528894341157) (lf 14430052551) (lf 1974385) (lf 12482887738)) (node (lf 35737416622097) (lf 1753300) (lf 2056315) (lf 35737416622097)))) (node (node (node (lf 319511) (lf 132504104607919) (lf 16443416773) (lf 9445881518900173848766)) (node (lf 1237015) (lf 106115288703129) (lf 68725718556749) (lf 3522841)) (node (lf 18144022470681) (lf 140200551866551) (lf 1108016365787725990) (lf 3391845)) (node (lf 89464347826474012186542088) (lf 7315529805) (lf 68727597867109) (lf 16912449614))) (node (node (lf 110512261177481) (lf 102816619602099) (lf 14564384967) (lf 70926889525313)) (node (lf 117659959230615) (lf 1548349) (lf 69825364418639) (lf 3506477)) (node (lf 35736342700049) (lf 96718788228421268288241696) (lf 15638012073) (lf 3506553)) (node (lf 90673421238059478307602444) (lf 7449731087) (lf 66528440148023) (lf 90673421238059478307602444))) (node (node (lf 3154370575) (lf 9076653869361651826838) (lf 66526426882073) (lf 141304224751809)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 106390194929471083827036192) (lf 3522881)) (node (lf 123705863938201) (lf 1613893) (lf 16108069036) (lf 10603839518)) (node (lf 130853696299174) (lf 62127843385361) (lf 113643749955258445950943320) (lf 130853696299174))) (node (node (lf 114359947894920) (lf 66524279119913) (lf 136904298930389) (lf 3408135)) (node (lf 1302559) (lf 35738356211743) (lf 7315693637) (lf 3539279)) (node (lf 12081004709) (lf 99135164195684672269221896) (lf 111225344864161882050265136) (lf 13422411848)) (node (lf 26941055115281) (lf 7852466261) (lf 16913490106) (lf 26941055115281)))) (node (node (node (lf 1122313) (lf 132503030833321) (lf 1761367) (lf 70927023841377)) (node (lf 5838675991) (lf 136901614280857) (lf 123709890928797) (lf 3490079)) (node (lf 18144022437905) (lf 140200551833759) (lf 62129454227497) (lf 3375473)) (node (lf 101716168335497) (lf 7315628109) (lf 66528305913909) (lf 101716168335497))) (node (node (lf 109962438246537) (lf 134702322573477) (lf 16577716439) (lf 70926620958785)) (node (lf 84626873552489231146975240) (lf 33539064504349) (lf 140202833862871) (lf 3522863)) (node (lf 88521357631641) (lf 141300197744829) (lf 136904835670185) (lf 3416479)) (node (lf 129754989985965) (lf 62127843434569) (lf 140204444672183) (lf 129754989985965))) (node (node (lf 1187857) (lf 31339772813337) (lf 66526426865737) (lf 141303956250849)) (node (lf 7969822190145161560200) (lf 139101174472885) (lf 141302345375905) (lf 3424585)) (node (lf 106113677861009) (lf 55531042086981) (lf 69826572574767) (lf 11543363628)) (node (lf 1450033) (lf 132505178546321) (lf 113643749955258445145505848) (lf 1450033))) (node (node (lf 936845490254913672) (lf 66524816023577) (lf 136903762026649) (lf 3522823)) (node (lf 86441664369572614550798350) (lf 69823350956063) (lf 6778560549) (lf 3490133)) (node (lf 3691323431) (lf 99135754527527676485861384) (lf 141303419363505) (lf 15033172044)) (node (lf 35737416572945) (lf 6241820693) (lf 139105067245805) (lf 35737416572945)))) (node (node (node (lf 2751668233) (lf 106114751733905) (lf 5973401623) (lf 70927023808577)) (node (lf 47832447049751) (lf 136901614182553) (lf 138553297895580) (lf 3424553)) (node (lf 53328528793617) (lf 9371810785588483047582) (lf 66528037642281) (lf 3482023)) (node (lf 8560118009301034123428) (lf 5436465223) (lf 139104933028053) (lf 8560118009301034123428))) (node (node (lf 42334217707533) (lf 1499191) (lf 16577650839) (lf 141304358969585)) (node (lf 84628054252200188107210760) (lf 68723839311925) (lf 139653010940118) (lf 3424567)) (node (lf 88521357598865) (lf 141300197728441) (lf 62129722662957) (lf 3539327)) (node (lf 61026184060967) (lf 62127843434513) (lf 17114783959) (lf 61026184060967))) (node (node (lf 82209907429028706310520840) (lf 66524816023607) (lf 66526963769369) (lf 9482770506747171700928)) (node (lf 33537051025421) (lf 103915996946589) (lf 9445746397716005126304) (lf 3391821)) (node (lf 8265006124671624773784) (lf 47834058006599) (lf 16175194287) (lf 12080234548)) (node (lf 62125695688749) (lf 131955422724240) (lf 9445854497302812229816) (lf 62125695688749))) (node (node (lf 46732801155093) (lf 136901614297269) (lf 136903761928345) (lf 3457297)) (node (lf 122608365592727) (lf 106115691405495) (lf 1908935) (lf 3490135)) (node (lf 12282306727) (lf 7969930299079227113608) (lf 141303419314353) (lf 16912449612)) (node (lf 97318524526761) (lf 102762974726248130400518164) (lf 139105067180221) (lf 97318524526761))))))
set_option maxRecDepth 524288 in
private def p27997 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183c304830f0bdd1be621586f909951bfe37f842a8e73129439c84ce8f871f0c032470988461c2c38484ce913710ac26786f991361be2489c1211226133a419c42b106603e239ec42b0c0e1cf437d482f809a07ac1d8882f0ae524fe3d080be9127091c44985d6927b1cac38284d092771e94264493983221f5c1ba49378c6e175a49ac37312670e2c1ba48698a82122c4344915922a0ec246cc8d906e924c628a836306d9027e177809f01f124be2ba886b065924b6104806c907f133c41f83328d7b15643cb866d89ca15c2122c2b1045a0cb4362866d0d7a090c214824492571b3419947cd8f9a06ba3e4c2ed02e607840c487c9065524a63e380be92030af403d8900924f16bc492c5d709ce174a48fc51b123d248e439856a924315ac27685ce923f165413785d8923b17d446387029207240c05e491b808a018a48cc09704da007c05f4917808e00741d88375122b1b9c39d86d28dbb108c26346698cd21b72389c71f0e251ed603286e38f6a1a22332c39d0cca1b8a489c89d01f1244638184d0921f002c0c6490d852a1772485c00101f1242616b834c920f0d8c1b94901846a240405d49058a7e1e6203ac15d043e01d2481c23512031ae434348ff8cba0d2a36cc71f0db11cc639880bf0cd21a3a47ec04700c523ee09780be8d1b1c2c34648f98c4615542b948f783d6012403148f586be0e94479c37509d20dba478c17511df058c0c648dd873a237436a47e98fd21b62476c273017d23ae3eb8192917f005445f86d28e53166c46546638a2a0d4c1e1853d0aea1c6c33186d70e520db421385d691d316c441c48e781f21a4634881ae91cb13d43de48e3803e238c0c9488f8ae61a0403147cb911e07223e3c7c70d111cd62fa87cb0669198633082af0e6a17d2471c79f016d233627c88cd0f791f2e3e5873491c30e7446fc67b11bb1cdc36f4899913217d2465c57509f2232c38c469f90461a7a46dc37111b320942b948d78c22138a46ac7eb0321234e38f86a091a314ec2cd88cf832613e4466c69d11971cdc38748c98c9a1264271489991321cd2463c7370e6923161a987ba905f20bc373466b8cd60052461c0430ff703e43fd8062907320e412346bf8d7e03e239ec72b0e79230645e8190917f1cec33548bd8d46199e00a86670ce922ee3db8064819b033420380d49173175c45bc423099d100e2018380916b0a540b481a691671cb438e85729163144c3c448af91161762456c22f0ecd22ae24b84e29153088c0d248a78cc61a22444c4fb039d20b6444882c914b1f4c26748a3853e034a450c59f08291f7e3ef85d8913f198429d888d8e1e13e2348c88d0d212276348889b8e761c0244cc7370e31225e22384ce912b203c38b48938e4a224639d86bc911f1ac434d488d8e761a9a35dc6bb0e561aaa34bc6670d2d1bc633086f107fd222e3348730911311ac443c47707cd221614f80d49107209c1b64881900a0cba43fc5d910fb215c268487b90e615d2076c2dd01d921e6346870b0e5d1a06340870b0e411afe349872b0d7d21de333868090eb1c8c2b9487390761c6a438c80f0d0921be31b85d890db15cc435c71d0d9521a6268857510cf1c1c38ec71f0e392196144817f0a5a068a431c4530c6613441fa85d88d67199435946b18e761ac239fc6690e7d218631b82f30665216642c84ce90bf0c1c307485d891217641ff885b8e4e1cdc37848598bae215e41d870490ab118423683e6909f213c348485388d211d41f341838306143a428c5750e4719a4391484f8e761c92426c35b06fd212e169823c90930a3c3ae484786fe13fc1c348458d2e0cac33386cc9087119423883e690830ff42ec483f8d9a20f6385870890771cac39448398666200e40186bc906f0a3c41ac0d708660332419c6930e561bea416c087105920c6358882f8e761c5a416c29701ad20ae0bb8095031e02f43cfc79f0d4120a61aa83cf0a2a0ddc413c575104b1b5c411c72b0e35208617185a10c09207e11081a4903b0c14127481b8532035240cc52f102f0e041c2840306b5205632484b709b90bae17581a9038d204e16f81b2902311ac14e80d48cff19fc38f86ca901f1cec348480d88de118c1f3480b88ce11cc1f34809802a016c3fcc7f90cd5201e04f82ef01f20ccc402c69110071cec36248018b6614ac2f147ff846a1b1c35cc7370d711ff603183b10cf21cec37347fb8d221fe639d86788fef168c32d846f0bbd1fd602e87b706e91fce02d83a500c91fc60aa80ec8fdf128c1de87ed899e1f0c031479d8f3a0f9a3f5c6a10fd31c7c39647e783f215b23f2c1af0cf61aa639b86a88fc71be421547e182fe06923efc7c70e511f7621587250e761be23edc17f03451f660078003031d1f5e35187d58e161b6a39cc7390c0d1f4e334870c8c77157431d85828fa31c7c33f47cf8a52157c10585868f9b1aa43e5c7370d8d1f2634f87c78e561b223e2c06309a21f0e33f871f0e0d1f0626583a109a11efe32884e28f7b062c00281928f77018c3db83708f73018c3dbc6d70f6b1cac33e47b38a4e0df23d8c18d0f5f19f43d6c72b0d3d1ce6380873b0e711ab633286ac8f57132c3d4c6890e561c123d3c3770f4b1c143d1c72b0dad1e762c9879c8f431b643cfc71f0d151e761f2879b87121dca3ccc1f30adb15d41d1856c8f2f07a43cac5590ae5) (q (ReplayFast.packedGroup 6 0xf1c434482f877e20ba331c44b0cc520ae00f882a833b116c0ce485b8b6a263a3e4c25b0f911af60f486bc8fef048443042eb83b60baa11bc28d046d1f0e14789928bdb029c4bf4105828204122cbc2910fed06762cb8271033a216c2ec41cd8606073205ac0b50bb10cfe1848100867b11a406a42b78f861342156c21f00d90aa6219843d07050686371806280ef01dc0d089d7044214a40d28507129e01b432c83dd0b1106863c1876f00ee08844f2829905020a3404589530e8e14a4118806d07ba0aa42c585890a0e15740d0816102de06c42a580e50bda0ab415b42a98f060a3414082310a520a643a38953011608843238653067a0cfc2f6849d055203ac4f38161056d279e0d081b30a0e15442c349e58f061dbc03b82210a520f9c03681a7034a0f740b0817f0a0e16244a985870c8e194c2f68551093a05a40d8823101d20ab404688350e8e0ade1328457128e1d7c3b3874b0b260254010807f056e240a379c3ff073a279437949d78536253a36bc6590bc906762cb807f07fd01de3c1819d0f1601dc3b787870e8e237422889470e860d443b88355004204c410984850a7a0ddc36b872b0dc21c141ce84d1007a1844319874b129e0b644eb49e1927a0dda411c6d7104615aa300c9e10ad5150e0b38902833b1e2c3c180770a860a6441a819d0c020d4446ec76f0a2a251a300c2130c02069a0cec78300ee150c14c88350a2214041a88213033a18060b4808d05b20d340db80e90c0215322a1c3e30f090d463b7878708a21dbc3b887870eae1d0c00e8351090a150c01f88dd06ed279639586e093c71d5c0fa874293c31c843ea837680ef087c1ed80768e1f0884294881f0cba1c3a389c71309f124f649e86d693bf193c2d349dd82ee09540c849db82ee098c0c849d98c220d2a07bc69501ed15062a0857493af0a6c1a649d581221a3c34c80bf000203ca4e9c20702fa06924e8c117008602fc371805c939f041c0818305015d1ed63da80be939b0f2402184a700ba0e6426449cb807a01924e4c30d020d271e0b4808a938b064c3eb83768db714ec2ba467583221a8c38586750db6005420f8374938720c40e446738e3e19cc00a4881910203e23d5c449094e1eac05f49c18302143a4dfc0bf0852175a4dec4a5099d26ee32585a6937305dc12349b7800201823edc2af01d509f613e87da8cff19fc19a46898d121cac33e89a6936b030420f80b6900b201419845bd851216f2438c871016d26ce1ec8072920f0d8c4834933812202fa483c933120d137e21684de936306440098374935f02940a08108935b010c03147f98ff200524c5c4b9029202a44c549ab832226a600589a780c60e4402d470d80160642350c7070e1a1c7c36886a10d1e064400780be934b018c00480be934714a42c549a1915e1a3a4cfc3cd06e926762d484408f73004400487b906e9266e17788c2933312e409e84dc932f12dc270497f8b8625fa11bc213046d265614e86590a4a178a4c9c14d01060342084c4bd061a04224c8c80d097211024c7c4b7101a11024c6c5290442067a4c5c3050211262640685e2930f1494233c4670bc525fe232897e930b0f342644983860e0a04127498188c225fe25b844092fb0c5c084497b88fa13724bcc2d901d1041618280a3020925de1238803065925d60f585570ae525ce42b85d892e30a744a64865851621924b7c2f104a60cba4b6c545092600f4094801d078a0d4c4b5c8e100c925a631c813512cf15d41cd80648fc71cec3f1496585ae08f24b1c4bd063204224b0c4cd083213424afc37712bb106c1b8495b8a52085c0d349598c82183a4aac377000e0db245dc8bb06e925062af858890cb16ec2f1470f8a0e16221f4c2230b1103f607e83e8846f05a40cf40fd928e252c12880fd129e16e44a685e3085a10cc233842f0e1e0e2412885dd0e8e09cc12e82690ea6254c11b875e8e1f09442ee874504e60974134875112a61d7411bc17f049a1684287824f045e08dc4a0855f063a21940cf810300ce00d207ec25104ee097c13582750e1e254c2a985070aba14142af850312aa1d443b887450eba1e043ac80a71152187c029824d049e1d04117831d03ce256409b814301fa1d243bb844109120ef422984690f8a1db24acc7710206128421684b901aa1ddc00b8031077a04d43b683610ff925561c487530e8e1d7c3c8875b014e22a430f824d049e1d0c117831d12b2040c21684b901aa1e1c01884850792114c4aa4959871204dc0a180fd0e961e1c22084910792114c23489558f8a1dba4a7c77d07121e32387c25104ee097c13a895312b20d5c1c485c50b261d4c3a3817f0a1e22a41b387430ede0f1400e851908ae0ddc36a87370e1e25540eb820b042e1d6c3ab8045007e253a4acc5c50b261d443b8874502fe029c287835d06ce10d43b6851906aa115c4548741008e0ee400e83770daa1cdc387895503ae1eec086811d12af040c3a648a9805622a24aac585033e14e40b084f892a71d8c1c4876092a30f1428e801b11be017c27887b091bf0f1400e839d11be017a4a7c51908ae00744a7805e8f8b079c0228135003a1f124a7c7b706ed1b7e39b86df073925362dc894292971da41c4876a9293178c231846707b916f62de85e2922f0d8448b49478ef20e243c449458b7a250e23585e287d30fa41f349418aba) (ReplayFast.packedGroup 6 0x1e403e874b016a1bd40b0834100d606aa1a0c63300da069c38f825112e502d63818727016a1342070c5130de21bac38c87270e2615d44c785d880ef1e0c3c38771090a1e241ab876f00ee005c1a08039006e1d4c28e83770daa1e8c378867d0e0a01e41a8878b07b614f436f86f502ca058c3af87570e2a1d2c07084d10c721dac0ab821900e51c560a582df01c90d463c187890ee20d5c3c384850de201e43a987370dbe1bd40b0816502c61d7c3ab81db043a1d2c0da81b301c2152c1698968868301dc00b87830ede1e1c3b884850f120d5c1f383410f16237429e83770daa1e8c37886df0dea19f4382871b02c21f143a183510e2a00f43b5874b042622d616c81b28f8b01e43c18771090a00ac3a3807d00fe1d2c3af81ab0e3f04340a889eb09a10d0600b87830ede1e1c3b884850f120d5c2948341006a1d0c1ee871f0a321e342dc846b053e178c4ca86110ed61f143ad888d8416204e2af87cf82fa073a38fc3770daa1e8c46387cf073600f401f86f50e961d5c0b08217036a06cc2a582af05b21e3c38f876a86831e0c29480170f0e1dc4242878906ae00ac111874710260ddc1b7851909ca00443c685b90682231c378807900fa01fc3a5875f052a1cec3ab888d02a21c2a446c771090a1dac099888d09a21c1445380bf01fa192c3c782c30be9223630886310bba16843c743418b721e0c3c3868713e60d0405c80bd0266046c128876b0e9e19642f18433085a040a409c7830f0e1dc4242878906ae1b544f286f1068301e403e807f0e961d7c0d5c0e701ca0b8c24e40778f061dbc3c38771090a1e241ab80770e8e00840d587530a3a0ddc36a87a30de219f438d807900fa01fc3a5875f03b61e2c1ed853d0dea05840b1875713e20b7c3a181b9036603ac07287150a9a180c3b583410479076e3a987830f0e1dc4242878906ae071c3a189e90dbe1bd401f8161111a1d5a0e3c7530f121cdc37a816102c61d5c16f821d036506ae3c1876f00ee1d1c01087870ee212143c4835703561e2c1ed88dd0a7a0ddc36a87a30de21bd433e871b00fa01fc0b0874b0ebe071c3a183510e2a0b7c3b582130365071e03881d7043e27b20d5c76f0f0e1dc4242878906ae14a40d5874307ba04c40e3851909ca1e340ed86f10dbe01fc01f875f13ce1d5a0edc0210cf61a1c36a836f001a004402e8063017200fc0eb807f0eae22d43af41c7804212141ab83770daa1e8c37887cf00fa01fc1cd803f0e961d7c37a875702c2085c40941ab8a5200843b884850f120d5c111806d021a27941bb836f0a321394006801100261e344f986f10dbe01f403f874b0ebe04e40a888b5052a1d3c3b58757034a05fc0be87630eb6097417781db017e1a2c45386b30d92071c0d5832a93e704343b884850d0e1c0c05c80bf09a201f4308874b02a203f24f2c10d0ee212143c483570daa1e8c36c86f10e0a1a2c03e84d10e96184409c815101fa24cc3a740778f061dbc3c38771090a1e241ab80770ea6147401183770daa1e8c378867d0e0a1c6c03c89e50f160f6c29e86f50dbe05940b1875f0eae27c43a18715007a1dac388874a93e301c44f7c1d7043227b62ba89eb8c721daa4f2c7830f121dc41ab8787090a1bc403c875313ca1d0c4f486f50dbe05840b28163007a1d7c3ab874b111b0b7c075888d037127a629c839b0a8a15243c7875713a21dac16d821b036d27963a987890e6e1bd40b081630eae087403681b5021a055c2a5896989a21dac318878e8e6f1e2429c85450a921e3c3ab821d036e06d4170816c80ef1e0c3b787870ee212143c4835707ce1cdc4b4878b07b6237429e86df13ca1d0c00e803d06ee1d2c3d1867d0e361c543b5814d00ed2796038806f042a052c3ab80410e9525a63c187890ee20d5c3c384850de21dbc29489690e860f744f2851909ca1e3436f85b908d60a7c4a6803f0bc2192c3ab85a713cf085c45a49e5803a0ddc3d186d90e5a1f3c1cd803f0dea1d5c0b0895b04a20a643b5829f10de253a3e7c67d0cee14e42a285490f9e1e3c3ab875b042e06dc02282db00ba04d43b549698f0614a42428357044625a4036870702961d2c040875f0526069c0b487570a92010433247378f120f9c36a87370f1623744aa47378e061b5429489690e8600741bb85190f1a16e4235829f132a25343b586110e6d25a6294896904461dac036810d09a2184431b878d13af0a7c4a649d1826a07dc03249cd90160df24c9c8a70181263e0b081d704a2069a4bfc80b0a6e0e0a4b4c15700ed22362a5849c8e7705a44094737826a1342395c08b01d51c7e31885f48e2b07f44b44711829a1c2e16a80e4887702940814431886210ec1c146ff803a21dc3ea8063001a0dd237ec4650df7029c06a46e5860e12dc2e1860e8da31b4437246f78e161bfa1ffc70b07fd0ec638583b0873b1c2c1ce46e98e3e1ba2377c72b0ddd1bb639586ec8ce31cac33846f58e6e2232370c73b0dc119ae39d866a89f31c5427c46ef8e2213e2215c6fd08551bb637d842a87ff1bdc1ff46eb8dea0ffa1d8c6ed07611ba637583b08dcf1ba41d846e58dde0ec2370c6e707610e76372839c8cef1b841ce40158cee0052337c66f002919c6338801492a30d4c4a84869823e27323dcc09113a11eae04987aa8d43007c35042e980061ee2122c2e904891f161e687c490c3))) (q (q (ReplayFast.packedGroup 6 0x1b541bb836f0a22147428c80110ea61e3432b880d0b72178c128829f017a1d1a170c01d06ae14e41cd84e50a8a15244aa878f0eae1b543d186f10cfa01e426f874b01021d7c17081b703ae086c03281290ed5137e24c82e501d501de3c1876f0f121dc41ab806b07ce137c03b878b11ba14f44aa86d50f461bd438d87370e8e1c7c241848f09221e3c3a5815301d2039c476c2e301151c7e463871f0de11cde0b087710f121e2c29e815908ca00ac3a9816502c61d7c3ab834103ae01a410c85750ed6184431184e1096e1e4238fc07900fa01fc3a5875f02a6039415782e305aa1e3c389c76b0c5e17d203bc78906ae0f642c587130906123c248878f00ee1d2a389c3d9002e1c4c288851d0a321d4c3c6822300561a8432b880d0b7a01cc3a386f10ec60434343809501711c4e1ec89550daa1bc437a86a10ea600e40b181590eae087403946a187b2088c01580730e8e054c03e874a8b170f643c485390a8a1cdc3c782230a5219442c544df8ede1e243b88357090a1e2c46e853d12aa1b5437a84df0906123c248878f0e96054c07482e30ccb0b943af81670ead137e3b88789090a1e2c29e835712aa1b5437a81610faa1a8c3d1871b0de21b7c03c84df0cca1d4c0b281630ebe1d5c1a081d70432080c2ba876b0eb61844317863502ea1e3c3c68191101a16e42d082510bbd199603c87710f121e2c29e86650e96010404087570ebe08541a0466582a6039c156806d09321dac0eb878f0c5e15d226fc02100461d1c3a9815908ca035c156806d053e1dac0eb894f0c6a15d2242c3d900de01c4086815d028e054c0ac81d7043a088c3b5874f0e961d1c3ab875304e601f404881630a3a238a1a8c1d701d2043403241db8c6a176205ac535005e0e1a03bc65102a6137c271406b8f060f9c1ad87870f121dc41ab848500ee0d9c0358753016a1d0c0ed878b07c2145c29e81fb06a200cc234837d0a56253c319857511961c840b28877073a1d7c01e82a90e950d461b387830ee212141c0884d0a5611a4219842d129e1d1c4c7863304f21a8426841db80d61d4c05a874300361e0c1f3807706ce1e1c3b884850f120d5c1ad852703b600cc234837d0cca01e41a889690eae1c4c3a5803d01021b7c3af853909ca13c42a289e90f1e19f417087ad036e075c10d858101fa1ef2389c7830ee2121438f88ed0ebe127406581370e9e010c389814d0ed51c4e0b2801b03ee099c031867d0d061eb43e987bd09a2146c3088712893b039c07282e5093923b63c1871f0ee2121415481ab0e221a0c065876b0fa6134430886370e2725343c6435180361dc43c3867b06a21d2c01e812b13a2019402e876b03ae078c021875b0e9e0c242af81d086a31c0c33d87830f0e1dc4242878905521d7c0b2871f09a218441a8814d01ce1c4c07243518d3a19ec00d876b01fa07dc1a8471f821a04d407380e50ed61c4e16e849c8ccb006c3c18771090a0d5c37886eb0cf61a744f48665007a1d2c154875f02ca1c4c28d878d0b7226543b581f7026a099c1a8c06300160622154c01b010606ac388810d026e1dac3a781f71359076e3c180770a4e01ac3a980b50e86006c1f383670f121e1c1ad82a90706202c234842d129e1d1c4c7851b04f20d4403c807d00fe1d2c3af81ab11da076c33e88a710761c7a476c6870e4e1c7e05f886f01221dac09d874e816b01ac3a980770f061e1c3b8848507ce0d6c4bf8017005a1d1c05a878b12e601e403e807f0e961d7c0d5810d0e3e04e40a887050e9e1dac453809111d902d63a983670ee212143c483570a4e0f5c1be880b086610b44a7851b04f2263c1a8807d00fe1d2c3af81c70d0e1c9c05a80bf10de1874048876b0f221d3c0a88108931f043408d81030e9d25fe03587530f060f9c03b83670f0e1dc4242878906ae0d6c070878b0a2e14f44b9807912fe1bd40b0816502c61d7c3ab834113de0864390876b107a18e42688133025a1d1c38a874a92ff145c34e87030e321c7c03681d713de15d43ab86110c66058c3c687bd101616e429582510bc51c7e086871f09a21d2c31c807d0ed6055c3a349738ee21e2429e8517090a0d5c37886eb0e321c4c0b0816502c61d7c3ab89ef068306d40d982e10a99038629383d7070101ae3c183e700ee0d9c3c38771090a1e241ab835b0a5e01ac3a18341002e00c43a3813112e61e2c1f0853d06fa202c219842d129e0384289863300fa01fc26880b50e961d7c38389690e3a1d5c2ba81d70e7525ce0988771090a1e241ab835100fa01fc3a5875f0bfa19ec4b48757042e1cea4b4c03f0a921b7a2fec5fd03ae085c03287c5807e1d5a2fec73b0eae00fc032843183ba204c3ad43518ee212143c483570de21a1c38180b901821344264808f0122025430884a10e9e1d8c07e830502150d063a1852f06ce1dc4242835712fe206415484310706253c1f08469085a1d1c00c813101c201e403e807f0e961d7c1a084d10e0e1c143e888a710760d442ec80bf09ca00243328063007e075c39d875686a3094413b82650ed61d8c0bf881e8683184431b861d0c521dac3c8878f04420b542ae860901d617f42c240e18de21a1c38180b90182134404882770c3a1d3c3b58791061a042a035c7830a5e0f9c1b38771090a0d5c017897f10320e0c4a783d708d21e2c3a3853d0a2618cc0ce875f01c2) (ReplayFast.packedGroup 6 0x1cc4ca80fd0a3a075c10e88cf0193058c3ab408b8ee21e0c03583eb07da110c1f3835b0e86022c3c3845308aa11443c687470ede16e4295836706fa0e0c1f08017006226543a9876b03ee04d40ca896b007a00fc3a58757019225342f0864b0b0215ec2d382df036d032606480cb093906563b581f70ee21e2427284f10a8a27a43c7867d0c961eb407e819281171d0c3b887890f0601ac1f583ed08860f9c1ad839b0ede0d9c170878b0116253c22d8747032a1d4c297803107050656289853d003607ec0ca803d007e1d2c3ab814f033605943af82df010603920cdc513119e1734465419583f6006c36f867b0d3a1c6402f8575001617340c8408b8ee21e241ad836705c21e2c29e87430b7214ac1be8383002e06e43a3803306a21dac09781fd12d600f401f874b0eae06541ab873b0332022c2f084df0b4d06562dc81ff032a066c28789490c8215921a8c29b0cb625220dcc0170a561dc43c4878b0a7a00c43a9851703f60d440b0816302ca1d5c3af8297129a184432685750f1e153438c866103710e6e3a187710f121e0c03583eb07da110c1f3836b08b2115c3a3878d0b720e6c269878b07be23742fe87530a5a0a7c4a685e10c22193432d85a70f1e15343b581fd09aa232c4b6803f02c21d2c3ab82df037117f63c5801d0ee21e240fd84d5007a00fc3a58757029e23242a6857d02c205940dc82df0ebd15f637a869d0daa0634009837089ab007436f88df0daa00341b844d38b721e2432b8525132a03f44a6876b053e0a5c3a9875f0a3a07dc0b288cc87370f9c2dc87890a7214f41cd85490f161d5c32b8525132a21944a6876b0ec60a7c14b875302da07dc0bb81b512a20814248c0450eb5123e22d894e87ff020c38a4357836a06cc172854c86a31bd438c8575119e1844128894c80ef07bc0c6406b8f060f9c1ad806b0f121dc41ab807708c20d9c170878b0a7a0ffc24183f7091e12441cc878f0e96134c3a1835109aa144428b851307061d4c3c68017006216e432687470bc6266412887b90e9d135637a84d486a31d0c3c481610afa1d1c00c85fd0ea600cc0b183830eae14ac1728351129e03a433e8279021a264a2fec7890afa1d1c00c816105c21e2c297837d0bfa1d5c2a781670ebe0b8c0748155027a135c3b5874f10421ee413b894e8bfb00642fe82e50cfa03a4453810d027a15e605c80910e9d135623084d30e860b843c5867b0e3213543a9801b03f615d402f8611008615e226ac7190cf61184269874305c21e2c2978383002e00c43a384d513c619942ba457993321d3a26ac5fd138e137a269c3d502a60dfc07380e9005a23b21ffc46106ce0b843c587890ee20d5c1ff85110a2e144c1be83830ea61e341ea8017006216e43a1874709a625a4378875700f201f403f874b0ebe137c0b482df0a9a06e2269c67b0d0e15e432d84d709aa134c3b5844103fa04bc0478065017200f403c80e70e9515e62de85e30ec6094414d809511f61daa1ffc7710f1211841b382e10f1614f41ab83970e860ffc46386f512d21bc436f81610eae01e401e874b09be1e3c2a681b9055e0b6438943ff8e861dc43c4846106ce0b843c5853d06ae1c642bc878f0a9a1b940eb81fd13c606dc3b581b505a60b640b0875f0e9613e404083fe8dcb0d9c2ba856f0c22189c30a862f0aa61e343c8876b0b7214ac25b86e50c1e216c4b8830d015515e638c867b0e861184170878b0a7a1bcc3a9801b03f615d430885790e9600f4032810d0222048c3a78747097210ea2bcc357093215e44cc84f90e9e15f402187470e3f045c03146f38e861184170878b0a7a0d5c2978383002e00c43a3871f0e9600f403e86f28e3f1c6433d87430a7a0d5c24c857909f205842fe89e30eae15d401f86658c2201944cc81170e9d17f624c82e5036603a40ff810d027a1d6c47b874e8af30ffc1ce8079007e137c3ab439788c20d9c170878b07aa0dfc1be802f005a14ac3a98747129e1c7c13c87270bb2184431a861b0ed61e440ae899685c30f4c3d940778f121e0c3b8835700d60f9c3b780770e860074170878b11ba14f44aa86d50f461bd433e8161072e120c247849107321e3c3a5835113c61d5c0328167021a1d7c17180e886a30b941a881b2872f1dc43c4878b0a7a0d5c4b486f10dbe1d5c03c803d0e96137c3c7854d036a06e40eb82d9105218bc3b542e18e861dbc3c4877106ae0e5c1708579006e00d429485fd0a321e3432b89d68bfb255436a88c712d21bd436f875702c200f410b86650e9606cc3c782af059e0b642fa85ef0ed6184430c8791096e16fc2ae8608872f00741ab8483091e12441cc83970f1e1d2c32885fd0a22147428c87530f1a20342dc89990bc61d3c128829f0f721d1a2fec01d12aa1b543d186f50cfa05842fe875302ca058c3af875705c6152c0dc45fd82c219943ab81670ebe17f4171810d01d1199610b854b036915f60a780e701d2020c3324579803a1e243b8835712e615e4288851d0a321d4c3c68657101a16e42f18295053e1d7c03f87468af301e43c4877105c200741ab89550daa1b6446389690dea1b7c345875702c200f43a584df0f1e256c3a981650ebe0b7c0dc81b301ca15e42be81d7043604340a780fd05d202fc3a3495b842e256c39d81b30ebe0abc16c807f0bea1dac3a3862b053e1e324b9c6f10d0e)) (q (ReplayFast.packedGroup 6 0x26aa4fac29d0cb6056c2f2840b09c527ce3c4853d0f0a01ac434874f13de15d4308862d0bca27c62cf878e93df075c0f589ed8eb60c240be81ca93d70a743c2806b0cb214944ca88650bca16a42d9876308161e44050842b094212943c3815b09b9074e18581d293d313d42ea498589e61752248c76b00d6110c3c2874309221e2c38989850ede11b423a880b0f0e1d1c4a786330032279445889e790961a3a4c2c9850f1115862b081d0892301ac3a1877108861e143c489850ede11b423a880b0a4e1e1c3a3894f0de600644f2868b0d1e1f443e9888b10d21d3c45b86110c3a18a43c8878f0aba0c344f381d7041e12444d349e78b0a07442a5875b0eae01140ee89a6916f22dc49249858e861dc40358401080e110c3c286fd003a0d8c1a9836f0f461b6433e87050d1627943a3847108ee1e1c4a788690a321d3c45c81410c3a039c3c8874b061a123408384a11309279604b80be91731e8c36c87050e5a22e24ebc2d70f1d212e3e9888b11710a3614681691095274631984ce939b17642c78788938f146c3c4491d923a25824dbc087082925ae292896a9367138c26c814909851e1603583e50f09268e2d189998b761782436c86d0669265e238814f1327021406b49918b4605ba4c7c2c905ba17ba4bfc1a3034a084c0b747a78f4e13224b9c5e312db10142ee496b8cae17924adc22513652546036807307aa00e24a4c6c50661170e2e183150c1d24f625b864509c1244616e80e88737020c1cd490d86ee1fa42ec48f785821d5a476c4b902050fee1fd8372871f229c41d838e91bf08844d148cd87aa1c52444c02b0559221618181ca90ff05240aa874f0e96010c01e805c9083196c2f24837808a19aa385c1550e15208641081928357020c0d5482988d62212410c8510d4920761bb88250add0a3e0ab828f0fd7194c48447b38f3e0642024c04903c6018a39dc07300da00b41ed473787ae1c56016806e8d43088c1eb802f00e11a1e14f85e0890b26dc03243f9820a1d3a1f9c2d303650e5e13c894e871f210406042a988a60fcc1fc887e838f18dc22983f707fa134442b886e833b1ebc0c8406b8f0606743c3806b0ee20e2c1c7838d0e2a1e241f3835b0766071c3c583c30ede0d9c23086e506fe0df44a7802d0a22164c3a3845b072d071e3c486870ede12140e380170e8e056401580730ea6075c108821d0a3a1d6c3ab817502c6063434e86f50b1a164c2ce894f0ebe16e432b82a88d0f0d9c2c5c46105c1071e059836b08b2121401080390a52088c3508073021a051c3a7809101721a1c378858d0b2616744a7875f0b72195c486419d80d61dc41c5838d0e2a1e243c183e706b60ecc1e383c10f161dbc293836701c21b941be8017005e00b44a78443086610b43a38593131e1d4c28d82790b161d2c38c876b037218dc393819d038e1d7a38cc22502a201ca2c5c07d0b16134a38ac3e706b601ac37987870dfa1dbc1b3846105c21e2c389c77107961d0a37ec771078a1d0a379c77107921d0a372c52b139919960ae86618cb6138a2fec5d90b9b1fac0c9458b8de21a1a2c0c45b09a515f6406848e8af719f403145798aba1e422b2c19309ab13c42ba44d380fa030224ec51f0c6615aa247c29b07ff196c2f1439b88d60a5c068435786ee1fa443743518de224420dcc27510dd06560a68836819718ac2ec408b8a5a275a035c35b0f060f9c035858d07de0fd41fe83f90f12164c27684e70b3a166427a878d0ebe1e3c2dc80cb0f0e022c3a9852d052a17842ee880b086610b423586110ede1d1c4aa898f1279022e1f385b9019606540dc876f06ce202c29583830bc200b4128827f011506e62dc895500461e8c36c87d50e361a2c35181b905521d1c1a8825104c209cc2ef85dd0ec61dac219842d0a0220744c7857886a31f6405e42a9852e11ac2ef41b98c22193c325876b0f1607e42ba419587ce16e43a1801b032a0ddc3b78367101614ac1be85db0c960f820cac01b0ee21b543d186d90dbe19f4382868b007a1d2c15487470262134406080b90c2209441308273011e02442ee87630ed61d3c280881c8197203432685db0bbe14b4128829704fe1d4c045c74710561d8a035c78307ce0d6c03584430116032c3c3845308aa11443c687470ede14ac01683670705032e22180cb032a0d9c1ea837f06fa00b4295848f0e8d06563b887890f1614f41f583ed08861dbc46e845908ae1d1c3c68159032a1d4c015852d053e01b4156894d03ae08543b586110c9a1d5c2ba878f058622620cdc8c70be906563b887890f1614f40ca819b0372075c0f281f90eb61dac32d89710683140444441b9804616e43b887890f1614f42be81610e6e058c0b287210e361d5c3af86970faa1eb41ff834106e21d2c10c820306ba003400880130ed61d6c0c8825b0ec6029c2f6844113221e44250874f05ea044c07c419b8046056403681d70afa058c0b287570ebe0864101829707fe1dac3ad80d50dfa1d2c0ba808f014a1d8c3a7825b05da013c08981910d461eb434b86c901e2037c1954195804605643b887890f1614f436f86770d3a1b5438c86ef06e21cdc0b18165002601b43ab875f03ae086414b81910ed61bf412d87628197110c065876f06ce0b82065c7710b160f643c483ed0886116422b84850e8e1e3400b802b02b216e432b85250ea6) (ReplayFast.packedGroup 6 0x1d2c3c382d90fe126ae032867d0f46257a35fc16d03691a26271840d01ad158618585608af30f941e989b28923152c1ffc2db036d0e562bc84910ed61afc34487530f161d0c0fd87130ee21e2428b8a030a7a1d6c1ff875704020e544a787af0e4615bc2ba85530c36074418587908f5f006c34186a513550ffe01f8163090a1ebc3de43958a561dc43a1878914061d6c3c5853d0a2e07ec00d871300d6205c1ff879f0f0e196c2cb85db0ebe16340b288cf0f7a0e543518a0d90ee12123cfc785083211243a3829d0bc6184432785750f1e1c84245883d09990ffe29587890a2e1d0c0fd801b0f3e0ffc4ec48178a06142c0e7479f8f0a0a7414282910e8e1d8c3af89e50f3e2772344c6bf0a5e1e2c38987430ee21e1403587890a7a1a244a788b1102e075c1098757007e121433e8683114e1c8c2ba86330f0e206c3a3844f0032279240dc2990062056c06b8411010e0e0c0b7850d0345205e344894f0e8601ac506881b002e00643a38299034a143440b838307c210440ad80d6941b1e140358447089e1e1c3a382990062056c0d280d70a1a10441c1481b8f161a244a788b10ee21e2429e87130e861e1403583e5141a248c3ad804503d6269c33e8683114e1c8c4f285750e8e184430d82990062056c3c881a50696206c0bf830d0161248e45887890f0a05f40e781cb0aa6158c18187910ec6186c4918926941b22c438987850f0e0f84319884b0d1e27943a382990062069428688188d131e2c38987430ee201ac34481d7040e084c3ad8757008a00fc242867d06861d1c00c8785012e229c4f2841b089219c4502c78702f2123c2dd876286870a6c018834307c2196c0ad85e50f73104c06b434390fa0e1c1a1841101ad1a2614d8689002e0694286850b102e15f41f0468985361e2c3a187710f0a1a2420d841f140a1d6c02281eb134e19e4335817102f206943b180310b761ee2502c29b0f0a05f44e981cf0062140c3dcc7470afa11243c3468985361e2c38987430ee21e143dc89d9091e140c28581a5039e00c43ad8747008a1a244f249d98f1214f438987430f0a01ac3c383e110fa1844327878f0a9a122c43082b709ce00fc48e8757055e06da43ec5e50bc6103c284837c8f730a6c3c289ef03d61d3c3ad817d13a6073c01885030e8e15f42f187b90f0e18441cc87aa8d7f1d0c3b88a05129e21f43a987850f12280c3ad820f0abe22dc0e8817103020b9c4fe830906161d8c3a787910142091c02184b30d7d21f6293870f04421dc40358a07141621f2387c785088e113c3c3874707a60a64018870e90fb1dc443e89d8941701ac1f2801700321d1c14c881f0a1a05fc1c1841101ae034c0a080b0940f0f941d983c90f0e26ce32e85890a0a15741be8409136527663c482210f0a281c0b8817f02fa1d8c3ad80a10b5e01144d386790cfa2244453883b048e279449382e705f21d1c3a7829902822762503c2210f0a22dc3ad8045134e19f445389e5141521f63c4822110fa16542c7875f0f1e194c506850702fa16143ad854b140d283611088b7046e1d6c503c1dd0ead21f63b8878510fa184432e86530c8e1e1c3c78791091616ac26888570ba521f63c482210ee21e14503817f0a0e05f43b185890b0a1d6c1e981dd0f0e1d5c2a5878f0c52122c43e8926940f1e2411088b70eb607743ab8a0714171d1c504c2990062207a503c04504421dc43c2809713ca1a2c34787d11116017401e874b05b206cc0db854b0f1e281c14081990ec6249c0bc86290ce61e1c1ae83d3102d281e1a6834502aa27f43c386290ba528163b889f90ea61d0c03587891402280c3ad820f116d280e00d804503c605d44d3867d0f5a06260c884eb0311280632c85270a1a142c4ca85db0066103c1c149f98cb201ac29387710f0a088414d85e50bc6163420784130816168c2cf87890ebe1e3c40085030a12142c2a287910b121614170898d076615443c381b10c2e122c075891d058e1d2a4fbc55d0b1122de2af81ce9157149432c82210536178c281850b0b12207c1ee80ff006915e6248876b00d61e143b783630e86007437e87710f120d4c2bc844d089611143a3894f0f0e03fc3c583df11ba27d41b8852d13ee1d4a07fc15b0cb60a741f2852512d62194209840b01a2035c26e80b1006e03fc110834a8af31dbc3b8878906a61e141b18743003a1bf41b786d50f461b6433e87050e361a2c39689e50e8e27e44a785190af21e2c1ef853d13ee1d4c14c88b70f0e056c45581d703d628041a0875a915701ac2428575007a1844455874a94031e243a181d713c607ac3ad817d033e08dc0b0875f0b2a1bd245bc633116d15e63b787890a321d0c00e877106a61e141b186fd06de1f5435186d90e5a1e8c33e85790ea627fc4f4875b008a078c4d349e98f12157c0e781d102e227f44f4818e93ff075c10d89d78f8a12122bcc76f0f1214643c28743003a1dc41a983630dfa0dbc36c868b13ca1d1c39687a30e0a14a411082990af21e1c32e815b069a0d2c4fe85d50b2a163c4eb875e93fb1e142d785ab0ec627ee18387908af31e243b786fd0f0a131445b83dd0c2218742bc858893f31e1403587430ede00743b8878906a60d8c37e836f0db21a2c4f287470f461c6c382867d053a27ac3c583df11ba27dc3a9852d13e627d43c349f78faa1a8c3d1867d03f6)))) (q (q (ReplayFast.packedGroup 6 0x25c022841b0892281440440e3855e120c03c80e301d61d2a0d4c1d70f0a1dbc0d487530a3a00a43b883630fb60d4c1b880450f461d6c33e820113ad06a60eb8221040e172c3c541878a5a16cc2f140c980ba061c3b8874304a201ac0d48753035a03243c5853d0a2e09644a7848104de1d1c3af80870e221d2c01e84850d061c8c2ba86110c66189c3c3878f02b6242212cc05d0f161d0c00d877104a214ac12b87630b76178c32d87870f3e276212bc77104a201ac13082550e8e1d7c04385a30e2217943a58611007a20dc2ba40c98ea6006c3b8878500d6149c2bc8787039a253c240826304de146c22387470ec61d7c45680870e221d6c3a5804502ea00f42468063056e19f431487ad0f1e063424880c8839b094403586590bc617942dd85a30ec609543af41ad8ea61d0c03581fb03c61e2c3ad88b7115a28043b18263129d06a602e81870e860944035852f055606b43c58257129e06a43a3803105fe06940d3817f02d21d8c12c875e8353144c3b8853d04a209c4132875f0ec605fc0cf82370eae00fc242867b0d061aa439181a90ade1d6c2a981cc84af01743c5852f0ee21d0c128878504ae1bfc3ad8421002e00c43a382b90ec616ec247878708922762210c1a50a1a142c40c848f07c10ae60228019057215ea12bc77104a201ac3ab803f090a19f417f874704ae1d8c0bf85bb033e26442f042578f161dc4128806b04ae0ae43af875b0b46205c2f042ff8062206c0d283e10a1a0e1215cc179008a1e14050825100d6006412b86710ebe106c2d1884113b106b6035852f04a2204c50589f90af21d6c4a78787008a1c3c031867b0cfa1a0c35487d305721d8c0bf898d103e00c43a381a9046e09c43af41a982c21dc43ab803f0a9205bc0d681af03520abc3b382ff045e0a9a15cc7710f0a01ac050817904ca096433887470ebe10840438711099212343a542ab80d6061c297805d0ee21d0c3c283cf0dfe1d6c0f5878b13f215e4248894f0f0e1e3c2a2858f0c52122c4b0891d0e060abc46381b30be205a42f3875f04b20ae43b1876705fe0aaa37fc25102fa274c0e5823700620c0c3af874704ae1d8a218c08701a5061e3b8805d0e861e143b7801d06c60d4c37f87530a3a0dc43d187d50cd219f435181870fb60194005803d007e06343a584310ead061e3c281fb03c6061c3c5875b0abe22b40e88763061202843a7804300291bfe3b787710e861e1437f87930fb6010c02289ed0e9d1e4e3b7806b11ba14643c588ab0f191bfe3b8876f06a61e141b18743003a0f3c37f878b11ba07ac4f783710eb61d3c369817d0396010c04e880f05ce0c2c07c84b30f211bfe3b8876f06a61e141b18743003a01ac40988ab09221d6c4a7878f008a112c28c85450b1e0ddc3fa86d5007a1bd43a5843182c222d21e7c9e30eae10c43c5428d8cb214942f185030b0901763c4805d0e8601ac1e7828d03ae017403587430f0a1bfc236880b0f161e1c4a787710a2618cc29e85750e4221dc41e896107321212240c4810ea51bfe146805d08861d0c3c586ff0ee2075c3c287530ede23742e5801b06c608043e288ba8dff075c10385cb8ee21e143b788dd0eb601143ed428d8f1201743a1806b051a0f3e3c583cf07a21e1c23683cb0f250a3602e8743051a1e2c3b8844300d61d4c2e581fb0a2e1d8c470853d0f0a1bfc3ed8721008601142b7874f0eb6154c18281d0890309e43c6428d80ba01ac20284070e861e2c3b8853d090211b423a880b0f0e1d1c4a7863304e222c43af828d13c61d5c434c575007e20de5068720890301743c587710a7a110c3a182510f0a01ac3b788dd003a0d4c49886d30f4619f4382871b106e253c24084710f0e18cc434887f8aea27bc3a744818ede007403584050802101c1f28747090209c443f875f01ce0a343a589e3139520de3c2876f06c61d0c00e806b08ee14b43a3803513a6025c0d2875b02e220da02ec7890e86017411089b300d610141288a030ea526ce3a1877104361d5c107822103ae110c3c287530eb6058c0ba89ff003619f43d687a3031a231428d876f10161e3202ec78900ba26ca507c51d06ed26ce035840504a21d4c4d98a0394061d1c13c82610f1a1d8c32c85250b761772501c06b08ea11c43b783cd0f0d26ce221878500d61dc400d85cb0ec622b43ad804503c6018c33e87a3118a23863b7847510160e5c3a348c58a3a241a456c181116d172e035826104c61d1c23b894e80bb01ac470805d00d614a4202840704a21e143b888130fe21d6c4a780450b961f6c3b784750e8e00641388265134e1d7c3b1867b051a05fc3548757131a00fc2a48161035e06b415781a9115a08ea3edc01d06c623122e5c06b080a1004203878509ca13ac2e585190ede11b423a87870e8e006413889a70ebe19ec341828d0d521f4c3ab8961007e12340d787db0e95017602e806b11c31bcc37e878708da1dba02ec25100ba01ac2948405080e110c3c2877110261d6c0ee8757051a12443af878f0b3615143f8894f04e209643a3876308ea05fc3b7898d06a6058427c87d5003a241a3f8c80d101611dc32c83dd006a1624283881e80bb01ac02e8019003a1d1c23a876e80bb13a4272806b0802101c3b888130eb601140ee875709221e3c3f8805d007a1d2c16c80ea80bb238402e47f180d6100420384930916) (q (ReplayFast.packedGroup 6 0x1e1403583e50ede1d2c1a98519091a1e9c25084a7139e1d3a0d8c21f07ca0a6c2968257080a167c03983db0cb208d41a685e30aa2142c0d8819e84af0a6c10f807307b6204c32c85dd06960d3428185bb0b66142c2c284bf033e273c0d88321059615420cdc151033606a601782ac83371e24035819b02a21e1c10f81a90906126c206877100e603941d983db055e0b6416a87570aa2152411a894f0f0a1d7c3c785950c52247211ac29b051906a6035819b02a21e1c3c284490352073403c8089055a253c4bc80e9002e07be3ab82af0f0a1d7c04b859504e2150a0e6c15101cd06a60a8821f053614b4073807308261b5c1ed419b82a2101c20080e680bf128426e405d80ba017c3b541058976272207fc0a30201017e03587710f1207343a1810d0ea6006c07f81050f0e11b40f7878b0e2607ec29e851700be09440718747079e1d2c088819b0e9e253c13782630ebe1d8c04381ac80bf1e2428b806b0ee214f40fd81050f0e11b400d810d03521d2c0918111007a1d1c3a7819b129e017c2ba86110c4e186c3c787910976125426e405f80361c8438d88770f5a1c3402f419b80d611b4295829d0cb6179443288010b1a168c2cf87630f221d7c3c789dd058e124c30a819b0d3907be23683d30cba149c064c4e30572102424a821b019106a60358771092e039c074807901120abc16e82d90ebe1e3c3ab81650a8a166c01f81ef0469041600d806b0ee204341e4813102561d1c3a580850e22039c072875f0906126c15782d902ca1e3c3ab8545007e07bc0d786af0d5621dc1ce87ad00be13a448740ff839a1d4c3a1801b00d61dc43c4810d0f0a00dc3b786fd06a6084c36a82570f0e03fc12880e30e8e0f3c23880cd0e96035c08880870e9e1d7c05182550ec5038e3a9806b090209b4130875f01c61d8a07fc06b0e861e243b786fd0ee20d4c3c281cd0ea6006c10986d504ae1e1c3ea86a30db21cb434586d3006e043412c8747079e11c43a581110e9e04143c6829d0cb603fc0d4410591221e141b1851d08960aac083810502060b9c4fe8763011e26e2155c785094212ec3c885ab0baa1f8c27a87d884af01ac3b8810d026204ac3a3874b010a039c072848305b225a43ab42138a3a257450741cd8e860adc0e6852f00d6094408682570f0e11b415587470062206c06b821308220694286838285570944086806b02461d2c24b80e7082602243af827110821e3212bc10d05fd07360e6806b0ee21e2415b82510e8604343c2876f06a600741b182570f160f7c29e88dd06e21e8c33e87050e360aac3a38343129e0d1c3c38471079e1d2c088803d0e9e19dc4f7848311ae15d21e7c085072b125c07343478c66047c43f42ab821a01ac098811702461e1c3a7874b13de125c0738575080e235a12bc76f0f0a0d8c3a1801d0f1201ac3b883530442095c409894f0eb6112c28c8045120e1b543d186690cfa0aac248878f0a8a163c37a8161131a05c40bf801501421d8a15bc74300d60adc1a3852f0ee21bcc1e587870f1611b41108578868f073415bc743021a01ac15b83470a5e1e2c1ca874708ea0a6401880d708220e0c1c3850d07c20694109881a872b0434098811702461e1c3c4806b0ee214f43a7874b13de125c07480e7055e0b5416e82d900f21d7c3c7875702ce166c01f8235835e1aec11a43478f120adc3c587710a7a0f7c3a1810d0f0a1dbc46e8353003a0d8c1b886d50f461b6433e87050e361a2c12c874705320d0c3c6844b068e084c491875b03d60114331805f0c22189c01e834d0f1e0b743a5434780d61dc41a987850eae278c4b4866309061844319878708e2138a1a1c2990f0a01ac296847713ea1e1c22289f284b300743c2844d04b10ade3a1810d00d614a411082b705721e1c17fc131025601ac3a3874b08ea0a640188992857311b42bc42b78e8601ac12b894f0ee208844098789021a1e143b7875b0896146400e8907008a1e8c36c867d0d161cb412c874705320aac248878f0b1e27342ea861113fa0d2a155c771079e1d5c01f805e84b304343c2806b0262048c04b87870e9602f424b807901cd095e110852905361fc4455405d872a01743b541cd8dfa1dba0d6c0a301a106a61ef868880bb01743c440c98aa20b84282858280bb032402e87430352075c389878b0442086c10787530eae1d6c0b186fd0ede149c0e68771129e006c02281750722146c3d8805a83531d0c03586fd0ede1dc4389878b0a4e281a071c5bb0b2d032602e8743019206a43b881d704a201ac0718753003606b43c585170a7a095c4a7848104c609bc3a387630ebe021c388874b007a019434187230aea184430d86330c4e1e443c3878f060e056c16b834684af1dc4128806b0a56095c3b185bb0bc2178c2cf86110cb61e3c3c3879f10c106b60d4801b0ee2075c4ff85270436083c33e81cd0eae1d6c3d6894f02c605d428d818c81c701743a180c903521dc40eb825100d60884297820704261e2c3ad87570a9e14f4022803f00c21a0c39180e3129e144c2ba86110c66189c3c3878f103612543a382710ebe0b5c2d2860481c7075c3b882130eae00fc103875b008a018434187230cfa229c33d82210f1614f43c2806b06861d1c04b8019035a02e4071856f0aea155c30888010f21038e3548771007e13a4275896901c606ba0d6c0190f0a) (ReplayFast.packedGroup 6 0x9403144078c4a100625484ce87f30b9c0e543f38252073211ec29304790e7e382867d02620ae4032439d89521874267439987ea21ba1c8c13f125903560ac846501a9015602a84b101f10d1e25d897c8127046404980f885a70bcc253883e859720344b542c790ea1a9205dc68f01750ae61c8839909a10ade3eb818e855b0edc2ac856e85571c8c2b7428f82ba256a146c63504ee0cca13dc7ad031907be02a84b10761073616283348387203432684e283630e7c1b941a98d461a9441e888b10c505ae24a880d09b1038e14087e081bb114c31984d080bf0374086878500d6017c22180e30f0e05ac46683d50e8e113c3c6865b0cca1024205852b0dca066e28485da82d7038c3c3878500be1dbc22681b10335038e02f806b01ba04343c28445088e11243b7878d058e1d1a02fc0dd021a070c02f81a9119a1d1c4a882190eae1d4c00f83d500d611b44ad878b051e1e14071878902d6095c28b86a30d4a1a3444580bd00f207344a781ef0bb2247c49389cd0b1a1d7c3b1878f04f625920f7c06b0c22189c27184950f1d07361ea806b08da19941a384970ebe01ec3a5405f8386017c0cdc2d30ea5017e3b7806b036200840cd878506c6037408681c312b61e2c14787710f12237448386d300be253c146874f021e1d2c24b81cd12f203a403c808903dd0a36035828f0f0a0f944e784bb09421e442d587e280bf0a6c02f41c381ba04343c3828d035201ac3b8810d05721e2c1e38753055a070c3c4853d0a2e0aac163873b129e075c319857510ce131a155c75300d6043415c878b0f12145c3b8853d078e0ab40e183e50e8e046c00f874f139e0adc25f894f09020c3431984c70e0e234c38e8339055612740f2855303a21d6a156c7850942129c252874f13921e42147c785011e0274050874f05961d8a146c0dd021a0a341ce80390ea6005c3b787710f0a1e2446283530a3a1b643ea872d0d460aac39d82ad129e0fcc1fc826f0ebe0a3c3c785450b1e13e21fcc78907e627a40c781750eb50fce0b0816502c61d7c1f98756873b01ac3c380dd021a0f9410f81b1033601cc08d83db0e9e273c25f8647061a04041a58281015d0ce6469871d0ac90b2e182810083871dc4241848b0595037606e815d03860f5415c8789119a01bc039878b002e00bc106821906721d5a1a3c46d0cb614ac148887c86731d1c035846d0f0a0f943a980e30eb6025c12b81750d461a6c34689e50836113c335878d009e196c295874f10fa0a1419c80af0201070e16981c28687179427e85de85a705744ad878b0f12145c0c287710a7a0d643c2806b0ede008c1a9836307860dc436a87a30faa1aa438d86a3055625441e7874b05a60bfc4a783430eae07c40b182570aea172437a434388e206dc0d9854d02da12542d289b685ff196c14e834c85a706143c487710a7a0abc169875703e2058c02081ae85a70b6c169854d0d7d095e28b81f102c61ef20e1c7890ee205744ad878b0a7a01ac3c287530ede237410f81b106a600841b183c3012e11341b986d30f461b6438d868b13ca094402f894f04ca1d8c0bf88850eb6095c3008575037e070c33542578c22186c4fd834a80bf203432d852d091e17942d4840b00be1f8a06ec0dd04ad0b1e295880b06850ade40583e5139e12fc321830d1002040414280ae84af1dc43c487870f0a1d4c15b894f088e271c12b82c702ae05440a287470e961d3c00f8481091a27943d5868b0c2218cc30e88d30f161e4415583d70a4e27da163c753129e271c3c284470ee20ae43c583c70a7a18cc16387470e76075c10c85750eae1c8438d8163107a1eb43de84cf04c6128425383f90ec50b1e3a989c70f0a111c00f848113ce279212bc753138e1e1422387710f121dbc0118353078225543ea86a30556095c3c287710ede0f043d1870505fe1e3c3a98023051a01cc01c83db051e0b1c137875e85ff122c3148960858f1f5435186d90e5a271c3c28447117227a4314875b0f1e05d4248819103b21d5a15bc7530ee21e1c0358785056e202c29582c702ae05440a287470e961d3c224801f091a129c1a3878b078e0bfc26443478a56202c1eb82250cb2162428285030dca103c2ed42c78a5601ac40582b90f160b1c3a38343853a00b406b841108260e0c190c5090bc10b1e3b8878500d6112400f82c705ff1c1445389e512320944130875f13461d8a163c785089202cc1e3806b07ca0b1c4e7874f094e133c264862d09060b2e246878f12221d2a163c06b07ca128425f84cf0c8616cc31689f10bb50ae61eb822500e50ade3a987710f121e1c3c2876f0046147422283530782255436c87d50d460aac156825782ae05440a282570e8d0ab63c2876f06c601ac146807300720f6c23b89ea8557075c10682190eb623c43ab428d80de01b411283da81bb03740d8c7470337055c44440dd8f0e01ac10f819b036200bc29781a9028a1a8403887890ee21e2c1d9853d04b2253c3198513051a1e14224874b0e9e025c24684a709a21c1438187d3114e20ec05d89d50bb2037427986de851b094413281a502fe1d8a12cc80b05360694286850b0706103c2f041b183361e1c0d8814504af1e243b8878508921dbc3a5874f06a60f040108363046b1234253893b06dd06c60cd87870f0a1124059821f00d606c4156894f0f121dc403980170766))) (q (q (ReplayFast.packedGroup 6 0x236e0e3838e809b0efc02648d78cae275a1f6c8db07da236229bc53711ad14d629a88d78062068a2f2c59f0bc911ce29584728fcf14ec3f347fb8e5a173a1fac51d13890d5e1fa83568b9702942e546eb89121baa025c04b05ee1fea457c4a306be111446b48418b662102233c71d0ad9117e2958466871f117c060838f0d1e0fd445749d9843e038a43ec26310f9275e29285b9131101360f5804d00c5268e18289a2858f0b1c0c849d58056052c037491d806214bc48e47a98f521f02208c0d70822021c1c1850d12fd274e2c1821b0aa117262e48924924f0efc0f58559009a018c340c6810cd91cc6227809904ca1cc44934075805e0f5403a49d18406073a496c02b02b224b2272c7070e0a1c7441d84e50fcd27360be89c086430e1419083869397195c1e984729393103c1be49c78c82061a190c40f064127060178209034926e6183834a92d70f644b549b78c66114c2ec485d8c66114c42e49b382ba0f54039416d82da06ca1a8c45306a1269609b80e490f321e40ed41b98a3606e24d1c0a902010e6622986370fa6222c1cc87c093230d9c1ea86e4931f0d9c1eb86e492fb158c0e849798056056403643778a2a0dda35fc3bd0d7d23ae01683d700e121ce439856c8f3323ac4af4481901a25920f9c1f309021e621bfc3d706ce0dfa0d8c51903621c4a494c46507b2056449e47df8fbe0cb23e2c92906691bd629a87c48d130f64111868885c7126c17186f486ff00b41bf496b82b2210c27149698c7225824b3c4970deb022407545e58c9a179211ec169047915162a2859b0de924ee224868d107a24ea265c705107624921c6c38d099525962cf8578927704cc2678425017d1c4e22b83550e251b6e31686da926f163c3d5490d8c8216dc14485e287e718ac1f941c3892a070a423c46d108d069e14c8221034d067e296829b033d242628e88eb11e5117649d806a85a70484169435788ba0d5a3cac26f0f2924061458908811b00ac04641a182620682387c3cb0e1d037622980dc8de7006437947d9813a1f622b2c5b90ac90e7e1e4839e88430ef421043398a2e0ce2425c447109522e622388b8912f0494480487d88ae24322e9c1f10ba51afe31b8896895b12b435f42598a560962239c47310f909161298244922f0ee448b482b84c220aa435c533126d1efe04d886a8e3f006438f456f83e215ba238c4bb08e117761af85dc8f2711b43df415582aa1e4a2a7c5330a9d0e4601583908923086c2484561841e1582082c14902090bfe0ad82fe919b05444bc419582b2233205ac3d70169020e04181948e1b0f94386495d87ca01aa4adc18112a3158c0ea49458152042a486c51906aa164c48647e988ae17643f48954856f05dc15b42fb8b620bec123488791e2221c4ca49438b762702437c27303c206222e9c51702c615bc34f818c89cb1394276886e89a3117c13285d2827704ec1a682d905aa05ba1c7c4d1071e1c1249dc10d025204d43a583cf0f0d1efe24a83d30f7d24de14f864b0b3e1792498c38d0be9174e30e85ad0ba5248e28a83708ba317642e8844313392476429888892330ec4488c6b50391243e14381a492170af419549098a4a251247cc61f0c0d23c6292865912e11f963f287f28b4b191c2d248e1888e274246ec2210b11225e09a84a3112d235e26787a511e523562d98147098523162ad86e088f314ac23c837c91771a2c05e48b585ce07423e6c7cd0669228e10e86888fc30eec3f04829842a05ba046c46b1052228c0a5808c916306c41bb409385e6024a456c6d306e922ae10c868891270064098844913c921161b284a30fc503c642280f091130d6c1c1479b8f360caa43fc2ed03ce20e243ac135088e18dc3f7447d88fa1382435c04f10cf05e4335486382ee096c12348618b5e224a42bc6d90855210631f85e28f8f1f1c05b483f8cd61a1238fc0430e3d20de09884c8905f149c2c4481b84ee049405f4817827e040a400c2770feb113c4f247f18d3606320d0c01908920ef40d089e48fdb0a644e947dd8b5e028412f87dd12491f8631c85590d7a1f6e37087168e7b16c439e447b88f60b823ecc05109621e0a3ebc145067d1f1601783808f63006447d47ab8ba210742ec479f8aba14a4287479b8d96234c0c44795923e05942e647938caa126426e47838ce610aa030c1f500c1012601480488e770ac419545d791aa175a389c51906ed1c462af86fe8e1f1f4438e896681eb07943ca40f181ea0eb4078470d8f361e0a381c17503ca064223fc47f13291bfe29285b90a1d1bf617380f88de71a3443b89a481e718140794471862e11c22b7c5170a7e15ba336c66d0ae51b7e2aa861b0ae51b5e31185550cda23e235fc62505ee244a1a4c151131e0d220edc27703b51aee2da860e8d5719c437340dd8c660ff41fb85d910ae0372344c15300e519de22389368ccb18941e481350e71198e299863f0b6a0a7c4a146058ce21a4a1f8c0bf07e202da049c4b1012517c6001890a8bcf04bc05b83f111f5177625183b50da1172e041813701a1172621480be8b4b15742a14597892e055427140ed893603b22bcc5b30bb5159614e897113be17822a7c65909e5150e304860f060217ba279c29b12e5018601d8060893b04dc058448190d60cd2238c6450c1d10c62ac882e8843012c25587ec881b11d421840258262) (ReplayFast.packedGroup 6 0x117a150c231096e1844386874d0b7e157430786090ee20b9c150877d0c561dfc2f587670566023c048898114621db4494851908ae28f41dc82e88567014438680f114721264159844310aa11943b68745004224fc0d842b38e1a136426e83b307b20f4c0a78a3d0eda1d14013836106aa14643dd42a18e9a1dc402885bf096e157430782e70c120c8c406852511ae176c2de895301360acc18885ef0ece16842fb85f901e2161426e8a390416053c15042b38e9a026c1f2870d0eb20c6c0bc85eb0b4e0a5c14a874501561d4442d801f056516f6406870d096e240448685c304921d143a8875910b6024400f817505670d744ee40f1856603640784231854e08c418fc7810c3e1df2153c77b04ff188c5174231901a184446b8231120214cc13f870d0e9a1e043a287510eba0bdc3b8809100fe007c25a805110e203e2118c5b90c22203429285db0f0218643bf85a10eba08c44a9874d05de1e041918771013612d402880f9101e1b14195873b055e0aec3b38a2d054e152c0db8205063d14ce29985bc8807100c1c243e98a520fa24dfc6a30d4a1a3444589be941b168c292879c8f57168c3ce45cd8b462832165c5a3052a0b2a2c7c62b0b1e146c2e687aa93770bcc02a496d8c362482272c51f0c66139244fc599113d248628985550b56248246ec5b30c7e25b442048b38a5223723fbc5b907ca11ac4a689bb0bc11f9e0f084530fee06e43674099889e02642d787e28f530ccc36586cd0e3a1a5c50b866c8c9f167c3278a2289a7156445944898a2e18bc3f341278912134c09387a8936f14541db84510c7226dc4584a41877622ca50fc611124d26de3d1871b0cd921ce43987aa916718cc45989b691c30434470405f8646017a025c4b50095209e1e18826903b0d4c40e419d82ea067245cc35311710dde1aa837693bf0efc4ef499f888a267a457c3b5115d1e5628d8794811b0f94046456588d61592210c11f0841225e134889693d3144c50f41df8a2a077a377c4470ddd06c61aa81b08d77190c35d49cb804227a2269c45509a511a629889ca86ff11a41bf498186ce2602451c3d91145273629789cc9083149442045e588de179237ac3d70de9256e18a895a947f1ddc1c48786946b28d43b64a3d8e820e243a14a3b8efe0e243c74a37946e1d623a7c74f0e9928e63a483890e9528de1c4875a8ecf1d9c3b24a3587121dba519c75107121d4a518c74507121d1a517c78107121e42516c75507121d5a3a7c3890e9d28ae3ae83890ebd1d9e1c48766945309ac31a87aa92d70efc09a896a91a3145c468496b8c7222ba435c47710d51946328849512d516de14585b6835b0a2c0d64a278cae11bc2ed49bd8c4a26f2512c1d70b11264e13080be829b05344c94a23853a11dc1a14537853e14da450c08511412886042814b01ad1ca631787289393054c2714829834620a40d2481d826618dc28c82771039209e29e8826933308742a5858691730f0c10945c984ee18d42e4465385ae194c1a2438d871a26f240ec3c11172257a202c40513911e7613f89988aa3168c23785508ddf18744de455185220fbe32d834286a3156429f8515076e077c40e871b07de1bba18ec2170aa1093e244811507760d420dcc88b0f3a06e2126c24f049a08bc18e4a1f8b2626da1a6c069069913462c9839d0e0a20ec268437788b20dda50ec5bf0f3d286e148865b08bd26062df89808dd7114c37548278a2a209c4af41df8a7e077c15649ab8a2a07f44d5487b83ae06d233bc6350cee0f1c43d41b188ae06c249bc62b126d08ee157823a94331f2c0c6493b90a600b4426492b87b2160a2efc639026624ec49545b78b6e177a4d5c3c51355017e02f805c911f051c25c84e0899b0efc023801b03f6223a23ec15908f90fae26683eb099d285e1d28a15874203e21a4c3490c19284e3c583890ef52846086806c8f4f0ed43d34a0d852e0b2a0ecc1d903191dce25a86e08a4709540c7435784ea148c31b835687c71dcc1f1877486a318cc1a84a0b8ae6281438b4a0785e6244a47ec3bd11f90fde22a84ab0122046c05c83f7099128162558a0380a21b821c7c633071d280604a89dc801b04bc00649ff8aaa12d448b41cd8c5e04940e649fd877e006c163402580160092279c64309e527de140834a93c314840fc85729363002c1d848d9876e15cc46c872108320ec23e0c12d09121f0246dc27711b50d5e4d882a906ad030600f81910d461a344fb80c0906320c42b849b188a20aa44f0400d804626c433e8063001a002c49c49b180461e8c3d689b087f71eb44ed40c188b21a343ea83fb01810e3e06e838e91b718dc09988da93f71c3c34545918ce61b0412340cb8b22032a269c12709a527e604a83f093ef00441f846bb861a1aea0cec01f008a078c0ce8024933b116c35186a50d1a222c06080bf07fa023c4ce85d493eb0bb412349ad823a26b205bc07b016d24ce08d893290a30f2c42887ae93e70bc44bb49eb825227aa49cc023127127c612a88c093df11141b64541878e18b42a04969825a25a241fc177107d27b624a863d09b1074e10381d292eb186c4ba49eb807a12124cfc363133d27a6226890693cf229c1cf46f98c2e129437c47b38f6627924b4c3c7091a25a24f1c1311126212c34749df808e07f403149dd907e0fc24ebc72100020ec24e2c02113c9)) (q (ReplayFast.packedGroup 6 0x20c3a2870d0eda116408680210ee202ac3bd80c30eb209b41d983b9022628f4111803900dd09b63bc877100a60d8421e808f11e61b4c335817102f205d43b08751015228743a68781096a2312089c3b3077201cc51e40c38eda02ac3bd870d0ef21dc41b080830e8a008422c8355011e04342af8113039e030c0be86d30ea214741b941138422083c3a0812f0ed1030e0e7817102fa19ac01c804700da28f2055c70d0ef21dc41b080830e8a008422c8355087210cc04785670a2a0edc1bb86d50da61b643d1868b0e3602ac3b080a90e9a046408b811b00a2043c3b48a3d0eee19ac51c817102aa28ec2a6853b113e05840618a37060608340e540c38a2a077c156887b145902ae3b880830872023c086823f0156041c061875900a6219a061c0830e8a023c3bc831906121e043b486230aaa04cc12e8125120a15ac3bb80bd147228b429d807909be1dfa041c08f021a1c343bc80a7014a254c3a6877100a2020c061877b022628f40ca876d06aa0d841db82550ea200ac03681d7043e082410a87690eb228b4177817903be1c8c2ac86b7039109560118177117e248a089c0c30ef6020c1f287790ee202943a68051014e254c21c8433087e10f4047811d02220efc3b48a3902aa28ec29d81130eda24743a881770a2e07ec00d82550322230435283a90555095613182550efa286c3ae41138e1a1de42198439014a1d3408e87690106044451c815514761664061877b0ee20efc028835506c2145400e811306e21e0436981838aaa1dca061c08307ca1c343bc8771014a1d340538953087210cc21f843d021a0d6c170876d01861d0400e83b9023a04443b48a39132a05543be8a3b0b4a164c28c84570e261e0436c86130b5a1fea061c3d909c201cc111857f0aee08440c14083814a1d341f2870d0ef2029c4a98439086610fc086835b0eee047c0908115147a1da451c8083132a0dfc112871901861df43b6806d07661e0430e8017005621f43a840838eee0f9438687790ee202943a680a712a610cc21e877b077609b448e802d0ea2222403680830a2e14ac0eb820d0eba1df43ac859d04de134a136c7770ef21db4228835504d9030e2d2822505ba01b406180e484db1dc43bb876d076a0d843bd83db0a2a01cc0378955041a005c36987bf0eb1044e1f287790ee202943a68051014e254c21c8433087a023c086835b018e1df413684e109ba044c3b6847b07aa24743bd87410ea2144c00d811102ee098c0fd8a39118212641d48a3b0c4e27f2089c433021a10e413684dd090613841d9870d0ef2031c3be8771014a1d3402880a712a6023c1b5851908ae0d841b686d50da61b64378872d00f20a8c08987e90b9e09441208835002e19aa151c77106c202943a680a712a624a43a0801d023a1efc3b482a18ac228da089c079021a10e421984e1014a1d34386877b07be18d431387690efe055451c808102261d7441a82d7069909b63868779018e1df43b880a50e9a029c4a986110c8a19243bd87690a26047412f8a3d032a1db41db87e884931dc43bc870d018e1df42c989810eda0d5428c82330c2219143f483b70ef508ce3bc80c70efa1c344c0876d08ae14641aa84650b7e12dc220850506ba043421d874d0b26138426e860f0c120ecc241836d0daa1bc403c80d1022628e424c80e5054617ba089c113010221243b440c7896e0f942df880d0c8209245188771018e216c27f85051312176c3048251052e08cc2d3810d0bf21372124c80d07ca0d6c38685bf016609b4124876d13222604295836711121d0404782e1002e1dec0198771091e1da409785e70dc6277a124c26d0c82203425b8249021a138426e83b30542120c3868459096e16fc010877106c223cc36a86d9118e1a2c05e807900fa0ff403f8a390eba12640728a3b055e0b5416f82cd0ed228b42f785470c1217d42ae862f0ef50ac63a681190ed10a86047809112ad0926124808f046509b6320880d096e16fc12889890686271c27d875104da09cc3ae87690b42150a124c70d08b20d5432080210ee20fc41b0868b0db20dbc1b983b3076e0ee428e877b147a1d442ae83e8818f023c320880d0116029c052875112a61d340bb8051018e1db40118248818f10f42dc83e508be14ac063888884931c3432084b706c20d5428e866b0da60dc41d983b908fa28f2119c3e50c8212dc2dc880d10b6260427f85050eda26242ed86090b1a09243b482a11462022c43282970ea2254c3ae85a70a3a008c0bb81650bd6063c3b3869d056208b435c8232854316e432084b710b6141430782e713021db41ae87710e1a008422c80f10e9a0acc02883f10d161a1436c880f142a23ca124c4b70c12183c2a1833b0bf22052078c70d062e0c644a98759012a014c0bc89dc818b08c430882a10ef618d4317877d0b6a20343bd84b707ca1d343bf877105660924307860d09f614142b185eb1312176c42d87590ece16842fd85f905e603c426e8a39018a1caa159c80d011e024404d885b14621d8427f886484930b9c3b8874d0b6a203425b824910b6260427f85050bb618242fc85eb09b213743b383df01e2054c51c424985ce1d343b880510b6a12dc1248a3901e21d9c18885eb061e1d643048953015615640bc84fb0392253435982970d96242c3ae4249901a126426c84dd029e054c05583df0492) (ReplayFast.packedGroup 6 0x256c3aa875112a6096c12b410f811a1da43868779076e0d5428a80d512aa1e8c38d85590f2e26dc31a80aa811b1c343bc83b706aa145406a89550f461c6c33e8083011a075c084874101eb011c00e8062811b1c343bc83b706aa145406a89550f461c6c369836103561d6402985590dc2128407a818b03d607943a08751011a1d340a28106811b281404687770ec219240ae89f681eb06ac3ac8361061a0c1c3a689530f7e023400e874081ab1c343bc845108ae02ae3bb80c70ef9023650287bf0eee005c0ae806c81071c343bc810d010602ac3b6835501ea1d043b88361011a1dec1db81150eee23b43a6805101aa1da408d806d002e248c36981830f0216fc32484b704661d140d5810f0eb21d243df8349060e1d820d5c30b12f9062e28a82ad03be14e429d875507fe1dfa08dc77906aa075c10f8219041a1d443aa87590046058c1a840d58e1a1de43b88083021a04543bb88ed0e9a0144055876d011a1dec1db836101ea1d041aa81191462062c06a806d04a2075c08d82490eb21e042ad84b50fb61b5a0c5c70d0ef2020c08681150eee23b43a68119146202ac3b68771011a1dec1db836101ea1d041aa80170056248c3a887a303f21c6c24486d70efe1e0431e823282370edc28a8361040608243aa87510046248c3d187d50e361a8c482832704ad0456055876d0ee202343bd83b70e1a1de428a80f50e820d54041810d098a11441ed895500e61e8c0eb871b02121da409086390dae1d3435e878112c628da084c219041a1d540ef8758811b02ac3b6870d0ef21dc41b08083021a02343a28459004204543bb811b02660ed43a6876911e6040c084833f0da612843c087590ab6014c3704115811a1d1407a874101060434476828f056102363bc877101ea1d04055876d01060434046877708ca23b414783d9127a1d343b4807300de1e0402881d704220874111801705ee1d643aa875102ea156c0b1851d1431023638687790ee203d43a080ab0eda0d54041810d08a20ed408a8769024204b43a68749020612f43c0862503161df41cd85250fee1d74046825105161d444a980230a3a283c0b282b683171c343bc8083021a040c21680ab0eda0d542c985190fd2094413585cb0eb904563b880ab0eda0ed4386877901ea1d0408688f1044a1df4036801700561d4408a874d135e268c3c089530c3a21f208ac3e50e1a1de4055876d08a20d543b883b511e21df428c89550da603d43a0810d044a01b40158751098a0d8408a8a050e92062c0d5875c83171c343bc80ab0eda11441aa8771076a14644aa87d50d461b6439680f50e820434112806d002e059448f826f07ea18740c781bf05421e0207ac0f50eee04d43b4811f0e9a02ac3b683cd0e1a1144041810d0ef21dc41b08047003a0424081833f11e61e042508759118a1b4a07ac0f500ae02ac3b68083021a0f943b888ed0e9a045c08e811114621da43a487c303161e04151877d102215942968036854712d400e83b9008e0d8438687790a32115c38986d313fe245c3bd85530ab628dc10781cf02e20604335809b12a5062e0418649046503d6041810d01ea1ddc2328745022e23b43a640f5885a020c086811f12ad02ae055874101ea2154429877702621d1207ac0f50ef602ac3a083e50ef20d9c041810d0ee2011c1df818b0eee260447687810e9a155425a8117023a044451887690e9224743e187510eba006c0fd851702ca004c36f877d0a561592009c7210e360ec43d680130319062e1f2870d0ef203d43bd80ab0e820d9c041810d06b61314098811f026a04ac1f08a310e9a1da43a4884d0dca0df448e89a30f86005c3be85110ea2254c3ae859308a618cc0fd826302ca17f207ac0ab0e820f94386877906ce020c086835b05c2149c3bb83830262047c09a812b002e28c43a687690e92247447887c30ea21df43ae89a302120cfc28d845304de254c3c0875902ee16b430e81e30bad02ae1f2836706b603d416680ab0ef503d6041810d10aa214c21687770e8a046c4ab40c3877603d2055c3e50e1a1de41b38083021a0acc3a8851701560ecc1ea87770ee2030c518802d11120cf4036852b04a2075c3be89e90b26114c319872d0152234c38e800509aa062a061c3e50ef202ac3b883d50eee0d9c159875101060434099811b0ed21d3419f89a302021d644a982e7054502ae1f2870d0ef20d9c1598751010604341ad884d0dca0df449d80170efa13f43a2859308b609e422080730ee2075c05486330c361ddc25b87808153145c2ec85fd0e5a13c42334083821a0f94386877906b610f4219843901061d1405580c30e820acc3a8801f059a1dec28b80a90e9a046408d810f0ed21ddc3a4899107aa1384455877d00e618443aa859308b609e40eb81630bf902a61f2835b0ef210f421980ab01861d04166877b05661d443b880830e8a10e408680a9020e254c17382a3146e0c2418c8769026604943bb874913220f5427084db0932197a166c52707ae0df2151c17900a6156415187cb05550ace017852f11110aae1308517003e1c0a151c1d703ca01b4017875082ab270c33640c387ca1de43b880ab01061d1421c8433087a04341ad8047025e048c08b81310ed21d243a6877713160554083810505c2254c3bf82e706121e043bd853b0c2a1d642aa83bf02f207ac41881c88157))))) (q (q (q (ReplayFast.packedGroup 6 0x75c03f876908fe196401989870332065c0cf407f83ae01343bd81e703ee28dc4098750809b020c1f2877906b6159c040876d06ce01fc3bb84610ee2013421b84b70f021554054801701561df44c8852b08f203dc3a083b30ed2037415381fd0d0102ae054801707ca1c343bc835b01021db403f87770ee2013425b87810aaa12e43a6846106ce020c2c985130c3602ac1be852f0ea213343a0893b0e8a116c13c809113420fc2055c07f0eee013425b87810c3602a400b870d0ef202043b6877109721d3402884a101060ecc1ea87410156249c3a28033146e02440be80d50cfa1a4c03180f903ae0fe2054c3e501021db403f87770ee2013425b87810aaa11841b38083109a22241ea85110a5614bc3a0877d0ea2186c266404d87ca1c34040876d00fe1ddc3b8846106ce020c026884d11120ecc1ea852b0a5e13f43a0877d0ea21104023801b03f6023c05580630e8a035433e404d8ef202043b6807f0eee1dc42308083002e02a41d983d506f61d04026877d0b72031c3c080dd0d061c8c07b876903fa1b5a07bc5b908c20f9450d848f0aca00ca06ec04713be018c3b481fb091e1d42026c70d0ef202043b6807f0eee1dc405483d50e82011c1d980170106164c28980ab0e8a116c06e895304ca02541f880d50d1e19f444589df00c601342ec876903ae28dc30d81ab0f01037600b80a9076602043b6807f0eee0f543a080ab0e8a1c343b8804708c20d9c04185c50882023c06a867d13be018c026876903ae02ec51b40d588b61de42898593114e20ec1f880b903b609c403c807d0ed21d74385874881570f943bc851301021db403f87770ee2011c1b38083123a1d440fd80630cfa1a0c3d6872313b61b7c3b085ed0f0102a600b83e506b602043b6807f0eee1dc4230836701061b941be877d0a2214bc27e8751088202a43a08033008e0efc0fd80a700c6254c1fd867c815302043b683e50e1a1de41ad807f0eee11841b3837d0a5e1d4427d85010a221b943be808312761d1413c899d04ae1c0c3aa89d1146d01fe03f83bb12b901fe26283e50e1a1de4040876d06ce159c041835b00fe1e0431080a912a61dc425483eb0e0a229c41d80ab0efa202c29586e507060f8400b802d05661d143a88455012a264a055c6210b26114c28985ad0b9d02a603f87810c4202043b680830e1a1de43b8855509520fac383871d0cda075c054876901761d640f581e50e8202ac3a840bb83022212054c07f0f02188438687790ee2155404184a907d61c1c38e866d0e0a20ec040876d0d7a07e40fe8a370ea21d044e68251051227a43be407f81061c343bc877100fe1da431c80a90ec2256c3ac86bd0e4220f41f584a109561d3418b8944815301fc3b483e50e1a1de43b884c501021db41b3856701060d6c0548751123a1d1412e809501761df440586e505660f8205dc4550a26071c1cc80ba815301fc3b486390ee21314041870d0ef2145c0fc825b01521df42c9845309ca29041d583ea81530f94386877901021db41b3856701060d6c405852b0dca0e0c1f08017005a0ce43a2868b13f101fe38687790b7e02043b680a90efa202c29586430bc625c4142829b05221d144a987510eba115428b816500fe20aa054c3e50e1a1de43b880810eda0d9c04185930c66144c06a8953015203dc3a8802f123a087c0368745028a0544132874d14720374154824e81ef1de4289863308a6164c13181a90bb2095c06e82a90e4e1d54378885d090623343a440a98c661c3422987790b261dc426285670e820f8407b8751003607ec13180a881ef0f9438687790a2602043b683670106247440c8745002e09941c740d58ef2144c3198771098a02043b683670ace020c4ad87590ab203dc00b80d50e820f8426688190ea103562ac870d0ef2144c2c980810eda02ac3a881e501aa290207bc7790a2618cc3b880810eda020c493874101561d44061871b0f5a1c0c06ac25104f228c4429802d02ae1bea055c02f0a5e2762040c08112b9023631085570cd9020638687790a2a159c1db8361011a1e042aa80810eb2014c0558769054e07a417a83ed000a0552055c77901021d64029808d0f0215541b083b70a2a03dc36981830dc2043c3a684a109520c143bb8953029205e4081843b011e1d14010866a810302343c085550ef20d841db8515015602043b480d501ee1b4c0878051008e1d343a087d7028a10e4083410f8aaa060c370874d094212a408381490eed03de386877906aa25541b8845108b2115c011877714621df43a8865b0115035604182e706120c0c3a6895300a2026c25a86e90d2a03e2055c08d0f021c343bc8361076e14541aa87210e2e1f544aa837108b2000400e80231462060c3a0875107221d32040c70d011a159c3bc82a70f0215541b083b70a2a020c36b890513c215ac0eb87550ea214e427884ed0a7605f40da81b70efe072c0b482af05a20b94173875d0eca28e404080ab0ec20c4c3a68051096a036437480f6815725bc12987fe811b1c343bc8361076e14541aa80d512aa1e8c38d808d0ed2043c05586bd146e256c2b1895303a2073c18c817d0e9a1d44028809b04a902ae3bc86350c7202aa087c08d0ed21c343bc83b706aa145406a89550faa1a8c3d1871b0cfa020c0eb80f50e8204543ac81df021e1d5401182150ea104563bc82030412) (q (ReplayFast.packedGroup 6 0x58c0ec40a78ef20d543bf8543090e12843d340a583c603d2033c3e50ef21dc4040877d0a36022c026877b01060d6c1b380670e820294518847b0eee03043b480a703ae083c10d88fd0eb21d5433e817502c609ea053c0c10ed20f941ad8779009a1dec2938367014a28c4429837d076611ec3bb80670e8202043be851b014e078c51b80a90176098c4a940a781821da41f2870d01021df41ad877906ce01343bd80a5146211ec3bb84530a4e214c1be83b300ce1d043b8851b0116020c47e867d0d061eb43e989db073a1d843c085c5014e0a0c2ae83070c8e0d14125860b0b0a0a942ff85ee81830f9438680810efa0d6c3bc8367009a1dec0528a3108f61ddc22980670e821dc40458083037201fc34188fc81531c34040877d08a61dc4026877b0106158405d878112a6187425485ad10b10296033874107ca1c343bc804d0ef6149c1b3877101021df428d81850116020c1ad80b308b609e4019838107660f4c3bb819d11b628dc3b48561041e1e0405d84d112a5019e1f2870d0ef20d9c3b880810efa146c026877b06b60dfc07082cd0e8a2154219842d04f21ddc0528211044a019c3ac876902061f9c3a640a587ca1c341ad877906ce01343bd82cd10aa1ddc216843308860dfc3a283d70a4e1dc404580810efa164c03980a5024e17443a4872f02721a34499874c814b184430e85890aba1e02045c04d0ef60f941ad801701161d44011801b0eda1d041b380e081170f9400b804d0ef60d6c045876d06ce038448e874100321d12045c70d0ef21dc400b80810efa01343bd83550a32115c00e80210e8228c4111806d00e205640ab814b07661ddc3b48a3912aa18dc3d287c0810301343bd870d0a4a02043b680a5002e000c000801d0042008c3a08a310ea21dc411188f10cc6022c14f88a902fa01b403887690f02184432b8759027e0ecc17a87770e9a11442548912814b1c343bc80810eda0d542dc80a502e21434054877106c2031c3a8851d018212841d083ad08820dc404788be818f02043b687710e1a1de41b080a5009a1dec0be875900a6031c31f86570f021ddc2ad80dc818f1dc438680a502fa1d64029817f12a602043b68361015205c4026877b0a4a16e404185e3011609445008744818302043b687710e1a1de41b080a9014a05c41aa804d0ef614942dc80830a3a031c2f185db04a203041d983710faa1a8c0c4818f03ae05840b281630eba1d5411c81b2818301343bd870d0ef214942dc80a90bb616342f1825101021db428e80a50a0e05c41aa80830b12160c0eb8539119e03040b28a31052e1d72063c77906aa195c32587770efe114424387a68153118c3bb846b0e8a10b421984430e1a1de4052850701021db4026877b0a4a020c3b883b506c223cc36c87a30d161c1c33e83f70e9a042c08180a90f0218fc35d80fd01e102a63bb876d0ee20ed420084070c221da40a280d4814b02043b6804d0ef61c343bc80a5085e118c37f87110eee154c2ae87590ee21e041b0805301b90296040876d009a1dec1f2870d0ef214942dc8083014a0d7421a85050ee203dc063877708a202a436c87070226184431f84010f01044e1f2870d0ef202043b680a50ee20d74063877701521f5435187a30cfa1b64345804d0ef616e429284350a0a03dc04185e304a2035408a8751022606240ba8a370422073a089c70d0ef20294040876d0ee20d74063877701521b6434581150ea216e4026877b0a4a178c3ea86a30a0a075c089811b839e28da08ac70d0b7201343bd85250bc60944041829f0a661d144fc89528227094428e817503c2063c3b4816505221d7206ac7710eda1d041ee8a2501e9031e1f2804d0ef616e429280810eda029421a85050ee203dc1ae808311ae195c06385db0f4619f406a874101ea01fc0eb8769039e123c3ac81e30ea103561ec892b09c2035426c40f787660ee41da87410eee195c49584e109b2176c06ac1530c06127a052c0810eda01343bd80830e1a1de437f87110aa615743ac87710f020d8402980dd0eee235c32b825101aa075c05283b30772044c3a08159111e01c43a280390e9a02444ee853302f2254a052c70d0ef201343bd80810eda03743bb88d704a216e404180c70da61b64370868b094212d4220874d011e02941f8874481bb0ed4254891501510356128804d0ef61dc402980810eda0d842ae87810aa6020c06a86d30db21e8c365867d01ba1b8407a84a9096a1d043bb874d07b2223a06ec04d0ef615743c0877101060ecc1dc83b50e821ddc147888f0ed21d3417b823106650356128805301021db41b08781009a1dec041870d0ef202a43bb80c707660ee41d08741051e223c3b4874d05ee08c419986cb0d9a1acc34b81c9001e03e2063c70d0ef202043b6835506e20dbc28e84590ea202ae14f8a30815311441da88f2810301343bd83e50e1a1de429285b901060d6c1b3898f10161b943a0877107060b841d980170eee011c04088fd0cf219f434188a70f5a1f4c05483eb0c22261c12880ab0dfe154c2ae86e10f02004431283f10ed211fc51840ab84a2005c0b8819703121d42054c3e506ce0d6c026877b10160b843bb85250706005c3b8898f0e82020c04088fd0cf2011c2dc84a1074e12a42208781011e157433581710dfd02061f2835b009a1dec292836710160e0c4c787410b72) (ReplayFast.packedGroup 6 0x270451e8047077e00441b2841707ce08cc0d281ff145a092411c86e10ffa19e438b801900c228c451c8997147e18e4125c66d128d08e600884af047228ba124c12f026a04a45188a3f132e28e211cc01109621d3c18c89508467011c1df852f00220d9420b83e7002e00c4518812f01e2018c2508419094612bc258867d147e28bc3a788a708da0c6408589e5015e09dc486894e84630a6c296817d039e072c28183370bc5086e22784471462065451f41db853e2882060ca130766017c3b58011082e0f9c0e387210e3620ec4a380c11456076451c82e3147624dc12882771462214c0188a21132e0f820ecc877107a0ecc02f876b0ee200444b489eb147e0f5451e41c780be1dac31a87710aea14f43c441678766017c3b5877100220dac1b1894706a6071c03681d70446085450983db145a14f428a8167129e112c31a888282cf251c008841707ce0a7c416852d0bca28ac51d81670e51071e3b88011082e251c1a9836306d60ecc02f876b07ce28f41ee83df003a1174421888d146e01140f387bb0a32253c14f86570f720d0a0dcc011082e0f9c13a8267129e20b451541ad8022105c1f3827504ce096c4a78a2b12a611dc04381ac814b0f6405241b587660ed40398159147d06ce028809d09621aaa0d8c1d7003e004404b81f703f207840f68a3d142628dc516852707ae06c44f28685114e2244364855f0b1207440e789990c220b9c0c08a3b065e254c15a88630ece16c41888a2e8363149c0088449089e28fc4a78657128106a60b888b680231e141c480110ee9057e086812f00de28f2014c353078a1474014879881b70c8c05980db112e057c1658a2a833f1134010894714260d4c28a83c312be1b6434589e5033e09cc519419f94260f0c4a385150a7a0d4c010844d071214b40cf87870c72067430081d703d2154c3e7875a833f0084226838907ce251c509880d06a614541e1895f0db21a2c4f2826904ba1d7c3d5876280fb09cc28b853d0c5e0b1424981cd0e6a1b2c27a807c833b0d4c41341998966187c2d5844f04ee01344278924832f0d8c28c8934819718dc09a83c903ee146c065418f888e132c377417386c6111442b815186c600744794139879204d40fe85750e4220f443b82b90909049e28b817703f2007c3d94115805a2882045c0230115044e3d080fd804223ca07bc17713e103c602381fd0ff9038628c87e30da61c944c288b081bb1e8c33e80f4801b07dc139844d001903560ba886e8197212c3d740c787aa211a062c54109162262060c595145102de35781ae81530d8c28a89ee814f26a40c4409b824602da04ac26302e60622048c2791265022e0ba866a810705dc2914081800a072203fc2c1110101f646987bc80cf05fc3cf404d82320bdc07c40118e1a1de4041804d0ef602043be808b00ce1d4429480110ee201fc4468759012a0d741b3850d0eda06c436986d90d161c1c03e874d0f7e1d840488a31050e22a2048c09107ee0fc43bb8277051e1da203ec08b01021df4386877900221dc404a83670eda06c436c8355087a10d42c98103102e04e40a3874514721ddc03e86ea812b0f943868779009a1dec033875100221dc4446875900a601fc111808b01021df4041835b0dea1db422b81b104da0d8436986d90e0e029c3c08a1d02e205fc3358953012a026c518874d027e12f408140a78ab60e743708777096a0f643a680a5828e01ca03fc3b3009a1dec03387510022088c04580810efa020c38687790ee201c4015802f0e8a1db41da81b10eee1b64344828f0d1628e43b482770b010046026877b07ca0d6c3a080a50eda0d9c2c587770ee20ef41f2870d06b601343bd80a50eda0d9c2c5877701021df40338751123a1d1422d87410116020c3b88047111a1d64008817102fe254c04a826507e22774345868f074e1f443e98837099e23f4243863703ba1dfc3b484910ea900463b883e50e1a01343bd80670ea222343ac80a50eda0d9c50e87810ab61d0402380810efa24743a2845b0a52022c041839d09521c1c38287010dc21f44453801111fa0fc403f81dd04e21da43aa82370eb902963a080670ea2022c040877d009a1dec041870d0ef225741dc81b10f4619f407a81d7014a204c51b40a5810601343bd80810efa1c3422b87790e8225741dc808b03621b6438387a30cfa03d403f8769014e075c1b0872d0faa1b4c28c835506d6019c3a8859304da07743aa84910efe02941ee80a90e9a1efc15187610f0217140bf89828153052447640a78cba191c3bb839d0f01029629488df0b1214e4283855d09f21e040b08613131a09442ec40678e1a1de4040877d0a36022c2c9804d0ef6020c3b880670eda115c0d886d90faa1cb435180a70eee02943b482750bb2175418f85a90aba02a44ed80c508e21d82054c04d0ef61c343bc80a50ed20204045877d0ee2019c3b681b10db21cb422b851b0b2609d42ec831f0aba032c3bf80a70eee075c0f081f703da28dc3a08755039e0f642a585010b0d02960538777011602043be870d0ef21dc4033876d03621e8c33e804d0ef6020c1478741077203d405281d7146e157c0e8856106121e04151874c814f022c040877d0e1a1de43b880670eda06c43ea86a30db21c1c22b851b009a1dec04183b506ae0e743b487810b7e15742b086470eb205d405384910eaa))) (q (q (ReplayFast.packedGroup 6 0x1ac008805f0ed6193424a85e50b3e094414482950bb61d8c3af85a90b6602840bc82ed0f2227cc41c82af057a0434074874a859701ac02f876b0c2218bc31a86231476253c4b287908573257c28a8a12856f166c48142b58c2218cc511894e814f006c3e888d3014d009600d813503ee025c224827311f61bcc34586a30fa200940c442b383ee0ac60bb825b03110aa62d5844709460d941dd85550552248439086f700120ec2154c3650e5a1cbc37480090ded098e1dd85550ade275c2e940e186c216bc050826301c10a9e2e0885e852709cc13c82610ed6253c149876284d309a43af42a582ca2342151c1470e9d07c62378660823b07c44104043813a010c08e88088543149446e429784e6113c28f88790fe90a4e32c81d88523190c4b9428b8b6619044b94285803a246a13fc1430e9d09ee05082ed02f21642137c04503ce018a136c64513da09562c1831d0b1108ce09f874e83b712ec3a741d98b760a144b941b58b6613ca0c9c02306ca07dc023867483231d3c02189a6815302a43d2896880ef058c03b409f889a0ee40a887a30cfa1b4c0238365013e128c09886e10ad203d20c7c52d0af905ee28b816504ce18bc410414188ee076a07fc4770906122c2468a3b114228e207bc1750046022c3f840298022105c1f3802306c603ac34d889101fe110c20f841d088a112c2268a3f129e28c429286570b9a2194515895302ca05dc07b824705ce050451b855f03a2084451e8029008e1dc20a0c05305da017c4a540ff80460044075869b0d621a8c3ea8363030a03fc09e8a3d126a1dc41da83a5074628fc0a08211146e05d404581c9011e025c04e82e714621d3c0ac810082830ecc1b58071036a00e2075c19301d6064209ec3c507721dc207fc023121224e4075c16302ea28b451b8205035102de4a58275128e146422581d703c228dc2af81cf03a20d8c01181a90a02060417389530b5e028443188610d82184436c8589076623ca04ac1e3012902ae36984af0dc1027e0988027115d026e182814101fd01860ab806c80bb004420b83e70a5e05f40c7846d00ba253c030894b040e123c28181ce80c301744a7888d142605f40558a3d03fa026c518829f00c202da04dc0ab147a223450981fd00ba253c008841707ce063c236852f003204bc0bd824f0ee20f2c04d868d10ee08cc4da409b911a284c0558a3d02f61dc41e581fd128e05f43668721013600fc51681ff039e154c2b1827f0cd9026e4468a13015628f40bd8771079614bc008841707ce063c236805d129e093c0978019012e07f424287b50cf219f420c880f114e26d403c809b1472125c07380eb027a0abc3a783350086027c31181cd92a6256c517409b8032004404b81fd082e0f9c0e6809b147628ac14a85e4816f223450989470ee214f40558a3d03fa01744a78011082e0f9c0c7846d02fa14bc018829f0a6e0c840d285e5132e05840ff8a3b147228b40ec82c5008202da127c011082e09541f34239825e00640088097079607f420b83e70aea1c3c390868b10ee02e4119c9eb0e3e01e451c874f027a0e5202ec88d1426251c0558a3d0022144c1198a310032113c02e812f03fa09dc31a817b13ca27ec3b8405d802208cc518844f012e2234509817d0156252c02e820703560d940e580bb049628bc17389530c3612bc39e42338a5e00c411987ed129508ce0188947111a284c289817d015628f42978011082e0f9c0fe863504661dc4060845d0a7a100c28281cf03fe28b41e58868846722345098635015628f40fe89470a2605f400880610472094414982331456092c2ca81ff10e614fc516418f911a284c4a3817d015628f42978011082e0f9c51f83e107a2063c4a784470c66144c1278a310062100c28281cf03ae081c0ff894b145a14fc2ba81390e421dc441e86be849f00442238947147a025c00c81310e62254c4ad8a2f094a1bbc2d588590e0209dc422805c831f223450980ab147a28fc1e883e102fa14bc008841707ce202c0c7824f0642005c0188a3104da17842d18405145614140e781d503ae081c173894b04d2177a136c88d142605f400885bb0a06254c0e781d503ae081c173894b04ba177a132c011082e0f9c00c8449073e229c449825584ba09a44a987ab1455093e4468a13015628f4008825105360a7c4a58a3102f607f400c84491126279c3b8418f8022105c1f386110c7211cc14d894a815700bc104807107ae284c1ea8a3f076601b4086801102fa27344a381cf039609442a9856305ce0cec517894b0c46092439c818f089202ac4a742498b5616c44a7828912a505ee00880970a5e0d9412481d703fa28f4017806d00e204341d983d5147e128c31c8449099e1c1c38288a704961ba400080bf04a209740d2817b12a5092e2a987ce8493004404b82490aa60e8c1d58555145e05f44ad81cf03aa254c1048319147a1d3c00c812f133509260088365012e092451e83bf008e08cc00c812f0472018c0b887f884930044104802f00da01c408683b307aa28fc25186390892133c383871d049508ce0088365077e011c3708717046628c400c812f01e108ce0be894700c219b414f8635129d01862978011082e0f9c4e08a3d077e01842a983ab0aaa073c0ea8a2f03fe0c6418a874f12a602c404e811d1336005c00c81a3146210340b740618a5e) (ReplayFast.packedGroup 6 0x1dbc4298087129e0a7c435846911ba0c843c787870f220ecc2458631094a0bd44b087070e021f4c3e8880f0d9e27ac07c83310e961d3c15780851349021e03580a90e8e00743b7885300221dc401e878b111a1d6c02f876b03ce11740008005002e14a4043825104d6097c3af8953081a09f40b480b501461d5c35786a70e9e00fc43b86970d620bcc2f884850392128425384b30766154c3c3826d0f21021e035801d0ede004401e878b111a1d6c02f876b03ce02a43a3845d000a000c29480870ec60bb42d780c110fe224431b861f0c561b143c3879114760cac06983d30c76152c08ac8f70e95021e03580a90e8e00743b788530ee200f43c5888d0eb6017c3b581e708ba000400280170a5205fc14380b50346069435786a70d5a085c43b86b10d961d5c0b7803f05d6021c20684850ece028c1d9822f0e9e0e1c179840f04760caa060c2ed01b502d60358771007a1e2c446875b00be1dac0f380a90e8e14a40bf8287034606940b082170eae05bc2a4803f035e0b0c1608a3b05c61d2a054c03d0f1603043b786a10e8600640088771007a1e2c446875b01821dbc3508743008a017c3b581e70152269c33e88a7016a20043c640b580d600443b8803d0f1622343ad80c10ede1a843a180450a52017c3b5880b016a093c20d841d089209ec3c38953051211a206dc1790b5e091a05ac06b0152025c446875b1016093c05f86850d1e22443e980c705121d8c0bc82ed048e0bec2d484270f2219ac31f80450bb61d0c20780b4818f01ac23488dd0f0e1e4431284a50719030602f876b00d600443b8803d0f1602a404b888d0eb6008422680bd0e86088c06087870d120f64052874b00e6031c0cb8907129e139c27580da818f01ac0088771007a1e2c446875b00be1dac0548021089a02f43a1822301821e1c052874f05e6013c344874b012e14a436986d9101e1a2c07c89e5103612cc128894f11ba1e42060c011089a01ac010836300be1dac3b8803d0f1602a429483c1103a03f44a786d90d161c1c4f2825111ba26f43c840bd878a09bc3db8150815304cc09781250f0e1d0c344874a807b01ac3b8801100be1dac2b380c10ede0d8c1e1803d0e8e008404b844d01fa1b6434580a90e96031c08681330f0e125c0738079011209a405e40c780220d8c3b883c3089a03f436c872d0d1600842b3805f0ed625740cf85c90f1902a6008844d012e00843b8805f0ed62574092881b033e253a01ec0c10ede14543b883c306a614f402f876b0022031c3a5803d0e8604540ac80a90f0d0456015816700dd00f63b8835300be1dac008801d08ba00f44d540c780d6031c3c380d3829e0f3a063c76f0ace1dc400884c5088a18e41ed813913aa1d0a060c56700d61dc4008805f0ed614bc02e875b03d203043c383c70c72031c3b180a102f20bb408a87470062214c0aa874b01a6111c4a7829f064205041f0415580d6004402f876b00ba1d6c0f480c10f0e1dc41e38639018e1d8c050817905da04543a3853d025a25a438387d30e3a1b3c2ba83330662144c12982af0582253c3af8757010e168c11e40d380d6004402f876b00ba1d6c0f480c10f0e1dc41e38639018e1d8c050817905da04543a3885300622574042815504a2035c24e80d282ab01ac008805f0ed601743ad81e901821e1c3b883c70c72031c3b180a102f20bb408a8747010a214c018853d05a61d3c09b80d701ca0a7c157878d0a2624ba08ac1330892097419988390e121b32063c05f0ed603043c386390ee20f1c02e875b03d214bc29e8011018e1d1c0998449022a1e3428981c704ee1c843848676822b05fc035880b051216ec2f082650b461d0c0178828818f05fc060852f0ace01ac0188853050e031c4a785bb0d0e0c842d1882907c1031e035885300be1dac06087870c721dc41e3805d0eb607a429e80110a26111c0e381390e421d0c41e811512d21d2a060c05f0ed6031c3c680c104be09dc4a9828b0e8d030603580110ee2031c3c6805f0ed601743ad81e90ace144c060852f08da0b2c29e815512a60a2c3a3844f04721d0c017806f00e2057c0a98147042a1d2c3a7875700820bcc16087cd09ea1f7a145c17f00d61dc4063878d00be1dac02e875b03d2159c28980c10a5e11b4165853d006206541438847034a068c3a1834f045205841e588cb02d216543af41558022017c3b580a10b5e05e4176883910c2086c227874308ba1d1a063c52f00d611b4165805f0ed601743ad81e900220b343c782d702aa1e44145890d0b661904128829f0ec6176c3a380a102f20bb4207832d12ee1b3420e868d0f621d0c01780c682ab017c3b5806b002214bc02e875b03d211b416582cd0f1e0b5c14a815505a217842d485090b761d8c050817905aa27ca16bc06b055e0b1415f874b12ce1d7a16ac06b04ba094c3a3875f006220b426b881885a301ac02e875b00be1dac0f4852f05960a5417a85570ee214f42c685a308261d7c15f82d106620cb4086824f0e8e00c406b42d18d961b1c38e88c7126215c20aac06b00ba1d6c02f876b03d214bc23682cb059a1e3c14a81550bc50a56008805f0ed60a241248763014205e414a415580d601743ad805f0ed60bd42ab80110a5e07a423682cb059a1e3c2d485bb0ec602840bc829508e60ecc1ea8155008a1d0a14ac251052a27cc15f875e859b)) (q (ReplayFast.packedGroup 6 0x113c3ca875f016a043409981250f0e1d2c24b808901cd02d62278273003e07e428b8297137e2392053c06b002201043a38097007a1d4c02f876b04e6007c01f878b0ee218bc31a86391476253c3c3859f101a1254165852b0ede0d6445c844d082a1b6403c88ba808300fc3c5805f0ed601043b78853014e18d4165852b129d029e020876f00be1dac01e8753007e1e2c0fc85170ee214f400880a7147602f43a183cb016a15d205ec06b032a1e1c1e385750e4220f44b4874b010a052c05bc49b01cd029e020876f00be1dac01e8753007e1e2c0fc85170ee214f40358011014e1c8438d883d0f5a02d43a1802d032a1e1c4b4874b010a052c07281b9055e1ef427a80c4816b1c8443b872300be1dac01e8753007e1e2c0fc85170ee2006c1e5845d13d626b43d7874b0e9e04dc0d640a78a8215d43c383cb032a1d0a043c58d0b46167c3af878f02ca099c15f87bd0d3a231c2a283930be9010602f876b007a1d4c01f878b03f201ac3b88011004622e40ce87d50c2218bc31a86230d4628ec4a787910562167c23b85b712a500fe01e87530ee2004402f876b12ba00fc3b783690a3a0d8c04380410052075c0fb80b703da07840538743129e1d5c3ad85250abe250c3b180a1016a01cc2c4899902b218fc3c787870f22122c22285b10df102d6035801112ba00fc1b4877100be00f43a9876f0a3a010401480b7129e14943b581e10eb6157c4a187630142075c0e882e703ee1d0c053808700460d4c1ac83b307b2084c3c386d30db2111407f88910e0e132421188628083021c01e875300d6017c3b5825b04ea254c4a784770081029e035808700be1dac22e8743021a00f43a9803f0ede008c3b8835312ba0da41ac801103ae02dc0f08329064a01cc4a7875b07660f64292855f04261e1c4a186d30db2111407f876311221c1c05086dd10c5021e01e8753007e1dbc28e87710022017c3b58747007209cc22689cb00521b640eb81f70d161d0c50889c4807f00f43a9806b0022017c3b58527007e04340438747003e04cc0978119024a1e1c3a1874f0e9611b41e980a50f26228c24b81d70f1e1d5c27181630cae1e34149858e810f043422e87370e8500fe01e87530ee2004401f8097013a000c004800f01421d1c3a7895310a6010405a81890d4621dc4d3874307ae00b409f806e808300f43a9806b00be1dac13a8267129e28343af403f8a4e00f43a9806b00be1dac01f895300820a4c13a82670e8e253c3af88531419010601e875300be1dac020874303ee1dc4008803f12a6149c0538707017a214c04387870792032c4a788650c22192c4b0848b0f1d021e03580bd10a601043a180870ee200fc4a98527007a1d4c02f876b01a61d2c060894f0cae2192060c1f7014e1b2c28d83f301d628ec351879310ee050c0c840bd807a1d4c02f876b00821d0c0fb877100d6029c3458087002200fc4a985270e8e00cc3fa8893129e1e1c2dd83d3108e103c5134041810e01ac008803f12a6149c01e875300be1dac1eb8041005a1d1c14981b1017a1a8c34687f513ca26d44a78443089216ec50687870ebe195c513807b081627243a540bd807a1d4c02f876b031203543ad8211035101061eb80870a4e00f43a9806b0ee2004402f876b080601c4037835d03ae084410e875b0eae05d42a4816300821d1c14980d50d461a3433389e5009e11243a781470f0d02a6035805f0ed60b0415d82c30e961d7c1718a3a8083052c09f874b0e9e0b04020804f035e1aa43374087807a1d4c3b8805f0ed6004400b801b0002007c3a1874707ae0654038806f0f0e075c108821d029604fc3ad87570e961d3c2a4816300820b0417984a711cd00fe01e875300be1dac0bb825b016a00fc0c4801700361d0c1eb807104221d6c1768087100602a201fc05f0ed600f43a9825b016a149c03587710d461a7434d88770d52224404382e705da1d6c2af81d503a2143410882050e861d5c2a48163007e12140d783b307920b0420187870e96034c01940b5807a1d4c02f876b03ae07dc0d8874311d61d1a054c0170036007c3a1874707ae01c403781d7043a052c08a832a810f017c3b5803d0ea6096c03581770a4e004443182430b5216bc2d8894f0f22202c2ae863f0bb6168c2cf840f0ebe1e3c0b282bf045a1d9c043801700360e1c1eb8742810f017c3b5803d0ea6096c0bb87c90f361d6c0eb831103a100f63b8801100be1dac01e878b111a1d6c0548747010e03043a1845d03ce01144d386790cf6224435480bd0ede00c405a8763014205e4335842713ea00443b8803d0f1622343ad80c10e860114043805f0ed6079c054874708ba269c33d86a9017a1dbc01880b50ec6028433c81790cd6106c34187d30a52094412f80c7129d02f60088771007a1e2c446875b01821d0c022808700be1dac0f380a90e8e11744d386790a520d8c05e8443083e112c222866b129e1e1c0bc865710ca254a060c08701521d1c0088771007a1e2c01582230d4201b4038876f021a05640a5813f07660d4c1b187870e961d3c2228234810f02a43a380110ee200f43c5888d0eb6017c3b58017010e1d0c11186a100da01c43b7810d02b2052c09f83b30f0e1d2c3a78445091a0bcc25384c9113a17c2043c06b0002000c00b80a90e8e00443b8803d0f1622343ad852900be1dac00e845d03ce) (ReplayFast.packedGroup 6 0x94433c855b108a28bc2e388dd129d023601a80110946011c1b283bd011a28c4098809f0ffa28d42ac805d146d023601a8011082e0e241f184a3008e0d941de808d016e28dc3f0855912961ff4370810d02561c5c51c866d010a18b40768a3a816f00441c4820700ba252c4b5876c811b00442518389011a28dc02e824b0eda111428a8916811b00d400884a3008e0d941de87e10ab2252c3fe86e10532043408f8717011a19b45178611032102a64a380350022105c1c483e30946011c1b283bd003602a451b80251426156428b87fd0862043409581310c5a28e45188a3b010a02da012c01b128e00d40238011077a025451881a1004a0e5a054c01b128e00d400884a3008e0d941de811b129606ac05d8a2f12a602840548177002a284c2aa86d08237006c4a38047077a04d447e87fd0cfa154c3d681cf056206044a94035806a28dc08d894b03fa07dc509888d1465046e01a8a3703ae004425183bd035602ec4a38a2f12a616c4050811b02e6006c51a805980ba28ca01ac1d70022128c1b283bd03c607ac0f381dd1466284c4a58a2d0a52124451d8947006a28c40aa894f088e18a40d7801700060164071889b03b316bc4a941af83ce252c0f58a130712077451684911476078c5198947006a28c40aa894f0c5214a40eb80110236254c071809b0062047c457876c806b079c4a581e31466251c0f58a1303ba28b42488a3b0a52075c00884a306ca0ef402b80b30262112404b80190236254c0bf80e3046e00d451581ed129e09c431489e3035e226a08dc1d7008e004425183bd0142046c4a78155146204c422481f5146e078c0f581791466076450941f581420d940d58a2f0b6210ac3c186e902e2154c0e7415583ae067c1f3847702aa193c509854d03f607d40f58a33145a28dc11881b6823702841b284a3088e16bc21587830dd205c40bc8553023502560088155129e111c0238365094621d44a5822d12a616bc04a80a102e61e0c5198a3502e214a4504422d833e004443a894b088e128c262809b022a047c21087fd0c2218742a982a7145d0556023819f07ce00441b2852508ee084c519801b0152254c2dd8865141a221c308864b1456252c51d813504ce07dc15f867f11f902a600d8177012a0284335894b0d360aca04ac947007a0ef40cf83e70022128c1c483650142006c0bb86730ce219ac34586e70d36055451880a9145e158451b81e3012a06243be8251054102a62a980a1128e00f41b284a3071216c42ad8783146e111c107877d0152073a109c947033e0f9c23b803d077a0044251829f108228bc10989530b62011c0508173045a28d44a5803104420962116c2f1128e00f41de801109460d944468a370ab6079c0bc89188427251c01e819f07ce21ac51d8477053e21045178617077a004425185bb141a221c515894b057e04d41b28047111a28dc2ad82f503ce1b844a441ed928e00f40cf83e7008e202c29280110262112404b8019004a28cc02e8a3703b205e44a985bb0512153c2f1894b0c22079c3f741d9928e00f4023819f07ce00441b283bd09461e0c33885a90cfa153c137894a804b00644a3803d033e0f9c0088097008e0d9429283bd004a252c32c81d912a620fc0aa41c78a260efc2b541af928e00f400885ab145e16a41c485110a32146c2898a3514661dec033828102fe088440f855d0c8e0de42c441ad8022027404b809b1461067e20b8010833b050410381ca832f18fc2988588832303041a5417b8036078c0b5416d85e605ae333891082cf011413d4165807a1e220aac2611125044e22283630042044c0a4414f85e6230a0a4c449026627920a3c1ad0e9d026e04d874e814b02943a740ef81de093209dc13b0e9d051640b874e82870d1c3a74105820a1d3a07dc0fb0e9d0506184874e815b03bc056413f82921d3a09cc0ef063504de18b874e824f0c143a7410382061d3a085c10b0e9d041e083874e823b03bc261411581de1302080c1010e9d03fe18c874e81d70c4c3a740cb828a1d3a058c0ef0161031e2968480818b05fc48740c1861a1d3a05ec5ab096620ca051c0a30e9d02d6238874e8153142c44340a782c60472043c01b03f6062203ec46f07dd01ae32e804187a6162201fc9cf0e9d00f6008805f0ed61dc401e8753007e1e2c0fc80410e8e007c053819d0ede02d44a7880b0ee201ac01e875300821d1c00f801100be1dac01f878b03f2029c0ce876f016a253c295853d0a2e021c04b827312ba02a42248787017a21443a183d501821d2c03e8a3b0c9a070c0b588d50bb503060a9849701ce01e404488e302ca1d7a05ec06b00821d1c00880a908921e1c3b880b5129e00f43a9801f00be1dac01f878b03f2029c0ce876f04e614f4086812f024a1d0c3a583d5092e2324073878f01121d7c0bd838b054902a6020874700be1dac0548125017a1d2a054c77100d600f43a980410e8e007c008805f0ed600fc3c581f9014e06743b780b5129e14ac29e8517010e025c13987b310a21f1409381750e860abc05489530eb61d5c3ce820302d902f6008806b0ee202d44a7803d0ea601043a3801f00be1dac01f878b03f2029c0ce876f012e09cc0868133025e1e1c3a1849707aa039c07488c900f20224157878f0ebe059415b40b5814e01ac01e875300821d1c00f805f0ed600fc3c581f90022)))) (q (q (ReplayFast.packedGroup 6 0xf8c25183bb00a605d42ac81e50da2025400a85730db6007c3198a3b1462193c4a740c38022251c01e838906ca105c1f184a3077600d451e821f00f6030451786210552253c0618a3700a61b9c3d18061146a00bc12c40c3928e00f401a8a3d043e00441b2805d02fa067451a8a050da6018203bc011128e00f405083650a2e05dc04a80c3146e04541d78555145e06ac1068077147a1a8c00d8666822b251c28b803d077615bc5168201035628bc310856b0a7214ec0db82db1475030e4a3803d071205dc04a851700220d9420b83e309460eec02980c30ab218cc31686d1129e28ec352864f055628c204ac011128e00f41b284a307761c8404a8a3700a615641d840958e361eb438b89470a2e004401e8365082e0eec2628077015206ac51e8a2f097e155450280cb0282041a03bc947007a0e241068201147a1d5400d807680f700f404a8a1307760e240088115082e128c1f1836501821b9c37487a30e0e04c451b87e11296018451a802f04b201b4470894e80c301ec03041318ac61f3a060c03d0ab2092c51b4095807a1574008841709461a841b28a3506d2019c1da807b0d26038c4a58061012a1b4c04687e30196030404781008257004420b803d07120f8c08881171472034c518411f807a004402e888d12b6158c0be8a351426254c0e981cf03aa0edc050894b04120b9c07f80e1147a12c44618059147d045601e804700a6014451e8a3701fe158c10481d0821300f4008809706ca07e428b801f04e603bc51780b711820ebc0298051058e28dc07f86390c6a158c0ea8a3f129e142c0ed895881df145c0fc8365095e155431186d7058e26c439040b9807a00441df8a3d077628fc1db8a35032a28c404b83a506ca07e428b8273118202de0ba8177146e02b64ad8952811314ec01e83650712155430a8089146a01d44d98a33041a086400f8a370eaa05d42e940898a2a113441180fc80b3004401e838906ca105c1f18a13021a011c1df80591462048c09781171472252c082849701ce03a4164803f145e022415782d905ba1d9c250855514561d5451d85e90dc2166c29f86150e6617ca02cca13007a0efc1c4804700220d9420b83e3021a210c0698a39025204444a58105145e155425783b10e42016451d86150a7619b40e381d703f607ac4a782ff146608c451b4059807a0e240238011095e284c1df83650aaa0ec4390884300ae105c1f184950c9e19544a784e30a260f7c36f897503f6016451b407b888a0042033c011021228f43d6806708861134222844b146228fc4a7815907b20a3c292865700e601bc4a5886503ae088c00b8953056228ca033c03d06be042451e87ad0f46229c0338a330046147447988b107660ed427b8a3f051e252c03d8a3102b201cc0eb8211031a05d451b407b94660dac05982730072057c4e24067807a0dac20b836906be042451e88a70446223451b805300ce28fc1ec80a5051e1a2403880730962027451c8017005604343768671146202b405c89c50b5205c4120807b04a21e7c4a980ef1455019e01e888d146e014c0848a3d04460dac20b836906be1e8c26283b50946018447980fd1296005c00180b7146201b437686950d32043411985a90dd21f4c08a84ad0aa6133c51786110c62019c304860f147617ac09c41098212252c01e801106be0ee43d18047003a05440708443083e11342258a3f0ce228c44a786570a4a21944a9817702f228cc08dc88d146d042601e801106be0ee43d18109008e00740a88221041e107c5198a37022705d43384109807a00441af83b90f46011c00e8151083e113422586711462253c0b888870a0616ec0e7895302f228da07dca3d007a00740cf83e700220ee41b58a1307be145407d87a302a2267c226844b147e28c44a7815b0cb607c42058a2281f700f4023801106be0ee41c4871b01f628bc0d58a3703d6062a07dc4af0aaa1b9a076c389044a042450940e380220594251894706c61314070801d0002008c05b8a3d146608241118a370fc2284a070c165076a00442518947088a0d8c20b83e711e61b6438380e1021a04b40998a391462021407384830936131c3188a3a81c3251c0b283b500220d8c22288f30db21c1c20b83e7115e26f430886390c6e18c45178a13129e28ec2d9852511ba167c2ed825108ee044c51840b786d6005c010801d004628c451e8a3300e201b41ed810d046622342f882f3146d027e00881650946251c222809b0056254c51980a101c221144a785a9110d0186008836301fa23cc518801700c102360b28051002202741da8947082e0dac1b4844506c628144228553012a28cc011808d0cd223ca04ac5a9082e0f9c294854f0a1e253c0bf81d8811b00441b18023011600540d48a36806b023401a8011082e0e241f184a3008e0d941de84c500ae005c0018019003a28c451a852f00ba214c51b8947012a284c1f087e10ab20e1c4a586e1081e1c5c15a866c812b251c02e8a3710a614bc0088213129e111c04a809f12a616bc3ee889b129604ac14c814d1471027e0bf8287103e069429a894b042e05bc2068a07014502562978011082e18a431b8a3b129612441108299034e038c0b787eb0ca6103405880fa811b251c01a8011082e0e241f184a3008e0d941de808d142614a44468095146e28c40988449012e068447e87fd0fde) (q (ReplayFast.packedGroup 6 0x440238025147e041451784af0dce154c00a8a37041e05040e8400d928e00dc50980670cfa28cc28e8165004600440708a3f01ee28f41dc804703ee00344d68063005228c40868146806f28cc4a3851d02ca008c00883b7006e01a44a580e1021228fc51880f704fe051c51e80ef0176064a034c03702ca0edc2b389471466008c0088363002628fc0828a2f095e15540348a3d008e07ec03ec0590ff901a601b8013147e04fc0b283b71466251c28e802300220d8c1b58069146200e4226806d06ea2094076406982ca004c51f8105145e155400884af001204fc1db894700460d8c04d89530b6205dc2e98a2d043201a43f186e10896014c4a78a37053a196c0a0834a80d3251c28e80230022105c1f383630da61a6c479895f089613dc4a780830aa228aa01bc165076e251c51980230022105c1f3836306d6030436980e311e6252c2218445089a112c51f8a31129e056c14e807d0cb6104c20580d701a225ec27180370162047403489b881ef251c28e8165015e00441b1804d01fa284c1ec807303ae08741088029145a28dc0a3816300a6027407b40fd809a05944a38023015e00441b183b701c603040a380ef145e076c09b80b7020e023c33580ff00a628da071c165076e07e44a3851d0046004438b86d30d361b5c4af8a2f09ee02dc0c640c182ca0144008809d030619ac05dc0b7145d02be0ae8159009a252a044c165128e00441b18081005628c4026844d12960a3c10f8a13076e030407e86d30db21e8c396871b011212c45014089851e284c0088a31012e05944a3841707ce041401f8a2f094225b404487e3129e28ec124852d0bc902060b2894700220d8c036806f03ae08241118215076628dc5098a2d00a614542ac81df0e421c5c3ea83b103de1ac42508419020e0dd4173808081570dac0088a3f01c603844a38693002e008c0338a33142602ac31c810d014902ae036806f04460f6a026ca31004201340708a3e809b0044518844d004202bc51780ab009a09cc13b8a33129e14b4406824e809b0464259809713ca1a144078145009902ae0578a31054602ac518836b146600e403783b307b2284c0848946815f28c40088417022a02bc15181db017604da08ac27304ee0974519894f022a254a057ca31023200442268021012e0d8c4f2868b0272254c0578a3302ee19cc0a2c05102c904e60108011089a04644f28685101e025c4ad8165137628da057ca310022105c11f825d015e04dc08c89e50d0a1efc51b8209026104de15181db02050456296880d121902ae008844d0042025c1b18a2f015604544a38165095e014c02888f5146e1b4c0be87e3039616c40758952822b02ac1048a370217014c0b240ab945e0044226802106c6105c1f3810b00ee02ac09b8209044628dc5098015128e04540b2413780e60f645098011128e059406081158a2a2362055c01106c600842268a2f0216075c03983b307b2284c4a3816501fa0304055410b8022025c08682a305ee12cc02680bd0d26253c453852d101a093c4f240958002005c517800900220bd40858a3d022a075c0f4806d00e2284c1d983d707b2025451a8a3f004218942228a31122608ca08ac01505ea001400081c902ca1ad434b86b70002005c00884af07620ecc037810d0be20a8c1198a3f146217741dd801f146a284c3508a32821728bc0088417002a0bd4002800100120f9c0bd801d03ce28cc51a81c90d6e040439f8165129e12bc2d588f88203202c2968947007a004402e8365008e28dc0f381010216002451782f5002a12bc08a80050032072451886b5053e0ec41d98320822b251c01e8035147e017451b804700220d94296816b02f2254c14485bb08d225cc5098059143d042e0808947007a017451b81e7006a28fc023801106ca202c29689c70b661904486829f0bb6254c518840f014205e400c812f070e19c41d9857a8203251c01e8035147e017451b804700220d94405852d002e00c45188097049e0404517890d12a6059c0bc841d0cd61a143d841018a5a202c4a3803d006228c4127812f002e017451b81e7006a28fc023801106ca005425787fd077e284c23482490512059c4a940c380ba28dc296841707ce0a6c02f81b506ca014c4a38a2f002a12bc0618a3d006a28fc234818f0aa20164509850b077e07ac4bf80170ff9030e017821f04b102ee0838137015d029622280e302ca1a6425183b51149025600884a50966029451f40778c3e1864311894f1476284c1ec81c28013004420b8a2f011e0274050809712a628c403b82e701d6002400a8a3680ef0404085827f097d00562ad81648013004404e80971462026c4a5841f085228bc00a8a3d001228fc09a86250cca1ce41de87708013005451e8011013a025c518809b129610a42128003001e0024047841707ce28bc069827f1472040409480eb146e079c0e486b50d6e21dc39f89a700c6181c18f83b30c32070c51d40158022027404b8a310136252c2148425001e0024047841707ce28bc1198145020212fc0758a37002a072435b873f0c0e18643118a3b0ca2284a00ac1d703d202945094013928e00f41dd83890022128c0618a330a2e01dc4a98015146e02ec181818103ae083410081d5147a1d542a980470036058c009856e802b251c01e8389018628cc03b8953035a145c0088365082e) (ReplayFast.packedGroup 6 0x442af8563128e05945098a2f06ca011c05481fb077e12bc03e8a3e811f0194519808f146a026451f85530022157c2b1894702ca284c51783650776004c4a581f902121b5c5188717005a2814119806c8133023c51a80651466154c00889b3032a0f544a58a3100e609cc04b810d054606c42af8563128e05945098a2f0c460bdc3d4408f801a019602e8a3500ca023c04a894b111a284c009809f147d025602689790155023e032855300ba28d451e813d00220d8c4a381650262223401a8a2f142603ec51f84af12960164078406580ba28d4008841707ce075c1048207041607fc51e894b142628b40258027027a28c451f80d3147204a401d80650d061c8c2b1894702ca1b5c517407f80fe28cc02e8209146a007451e407f803628f41088203142628b40018a3f000e0014008894702ca158c2518263145d010600f8a31004628d400d8a3d000628fc003801700da01c40ab823307660f5c4a58a130c7207e44a381650a2e01042a98a0a8083000c51f801f1462006c51e801700da055c4a58023146a01c41eb8a1303f218e4086800503a2073c1738181011e254a001c0031466006c011801f147a28d40ca8a308007017451a8021003a28c44968a3c8003001400b8041147a000400183d5146a008c0578a33013201b2001c001000a010451e801700e201bc04c81591466007c5184001800a010451e8007012a000c00b8011015628d40008a130d420f5c519807100de078400f807f043a04345188a2d0466052c0b282f300aa28e440782c11291000651f8007000200444a3809302c902660028041147a026451a80ab013f02bc0444099800a010451e82231426001c04a807f03ae000400180170022251c0b28559012628fc0ca83d5146201bc08a815f05460bcc3d4409389461f82047c0010006005c008825b0046007c1998839146a28c4366841d0846065441e8807147e08cc26783b300dd01fe00b8011082e0f9c308807f1466008c00f8a35146211d40ca8a3f0c7218dc3188a13129e28ec29383d70b3e066c201407f8c22004420b83e70446284c31a862f0c72253c51d80c7147d01060018011082e0f9c00c801b003a01045188a33146a04044a78165006a28fc0698a39025201fc4a982ed04be023c06d862b0c6a1b0c51d8a130d2e1e4c02a827e80ff00645188011082e0f9c00d8a33003a28d40b28035147e034c51c81290202253c29781e7000e02540018017050e05fc0d1816100fe184431586351476284c3c9855d07a6085c13f8583145a0bcc02a8539058200ec348407f803628cc00c8a310022105c1f3801d146a05fc00b852f050e068c0b28035147e034c51c81290202253c0f3800300fe09ac5158169081a28b405182c105e6201402a407f803628cc00c8a310022105c1f3801d146a05fc00b852f050e068c0b28035147e034c51c8129128e04044a781e700ae06ec191807f142608a428983bf0ab221b40b482bd145501fe00380950b82059400080030022157410b80b5145a12c4179807e8083006c519801d146a00645188011082e0f9c080894f02ca00d451f80d3147204a402e8a37000e02542978003002e010404780c512a5023e12f85af10fd0106308863514261574020406182ca251c008841707ce034c51c8093129604a40148a370262256c519806112a6096c050803c80530d9401481db04fe079c0238103020e023c173866b02d619e41d1826e8053079c0238365013a12c401483a3029d024e0b2804700220d944a3841707ce034c51c815b020a19240d5809d025612c40798a370ce6036434a876701f20c0417c834b0506254a030c061011b0654041c00d1469018651981d7147a07dc0f181fb129628dc509855f001a073c51a850100d5012e008841707ce04bc00c8097010628d40258a37008a05941b2806104de19e433e866b114e05d45198101011901860088083146a105c1f38061146604044a78277012501860418a35009628dc0ba8060812700440418a35009628dc0b283bf14260ef451f83a106ca011404b8019025e113c3fa8685101e1f8c04c85a90b56254c517855d012602d2046c801129d020e0418a33011a07f40f3811b1425023609e8011089a04bc4a3816501ba0542041c1850019012e0088019025e0174519827303ee012c51f81490d161f4447e8164809701745198057016600cc0088097082e0f9c0b28389008e012c1d983bf108e1dec207852700c2251c201817102ee02dc2af850912a628bc0ea8a2701d606644a7404b808e00441b281f704e6025c00c812f00c619e433e86830cd6229c0b8817713ca254c20c895b0da228bc2a9804b01d60752034c04506c604f43fc828480c3004404b801904e607dc4a3803d807a06241b280471179009e03086110c6e18e43128631129e00445098a2f1476105c013852507ce28c42cf84770af1018609a80a50021009e01380e0806f09ec4a94029813a05b2006c165006e284c006894b00520ee41da8a3d00930a3c51f4029801a252c4a380371426019c349867d02ca28cc00883630052027425880510dce154c01c8a3d004a28fc095804901ea03e451b81d7116900e6033871b01da0a3c51f8061011a1b4a014c00d1296251c01b8a1300ce1c6c0b28a33004600441b1836b005228f406580ed051e01b451f803900c2027c369402982ca))) (q (q (ReplayFast.packedGroup 6 0x2c0018a3702ea078400087c5066a106c364810b0ce1009e0a9849701d2138c07382af0c2201e43e383348017001c51e8003146e001451981e10002004420b83e7021a002c518804d04e604cc0928119146a28fc51c83d510aa125c07484e309b60abc30881db145e0bd419686cb0047234c06a8946801704340038a3d000628dc0028a3302ea07841918011082e0f9c0058a3f015604b40908a35147200b423a808501ca039c036806f019e126c1eb80a31476284c11389530c5a0b3c16f8767048a28aa005c007147a00140464007809628c40018a37008a015c0028a3302ea00041918011082e0f9c0b28365000e002c1158025147e034c01481291471002e0018a37008a00440b28365000e012c5188005146605d400080a900c228fa003c003146e0014519817503c200040034005800628dc0008011082e0f9c0028027147a012c022800b004628c451a852f0062141c0808165034a253c1b28251050e254c2d7827a804f00140018a370022025451a86a1005e284c038894702ca0f541b28053012628fa011c003146e0004008841707ce012c518800b146a04044a38165129e00d451f80d3147204a40118a130c6a249a011c011009628c40058a3502ca00d451f8365006214bc0018a37008a001400083d3103216242868645034a28bc1288287049200da005c04b1462000c51b81e70002004420b83e7027a009c51f80d3147204a4142867d0d061c8c3d18003146e00444a3816500ce0ae450984ef09d20ab2002c1d7000628dc008894702ca0d940298005147a088c10a8a13145a024c51f800b021a02bc0ac82a302a628d4518809d05e628e4297885500aa0b0440786c5051a0cac127894e8017022451a83d5005e01ba002c003146e014c008836503ae000420b83e7009600d45188a3f01a628e409480050052001e517800905ea00540b54005809628c4008841707ce00d451f80d3147204a40018a3700a60d940eb8001001e05e44a98287000a09fc05180cd0206050c01884a1145e28d400a813d0ff900160258a310022105c1f38035147e034c51c8129000628dc02981d700020bcc258805511861a541df87d11426016c10b803b1459000e008841707ce002c0018005021a001c02e8a3506c6008c4a5805103ae082410581ff147a284c516813d004e012c51f8a3101a6210c13f8a39013a26b401d82c10fa2010c365817103aa0b9c4618331065612cc308863504a228bc0c3894e80a3001c00587ce8047001c00582070f9d001e002810d0006002c00880070046252c02f820d01960d940e881cf013a014425882e702e2010630280f88047001c5198005021a000c00580110046284c10881cf008e01c44a3800d0682060451a858912a600b430880a104b628c439881b1129e01040cb8a2e808f0f5c1ec80ab1469008e51981f9000e0014086800b0022251c0b28517004628bc0048623095e01044a9818103aa073c17380eb0406014451680f9112a2412020c17705e2096c4744023802205941b28a33128e145c0fc8007000a000c4ad80b9016e254c08480a104b628c446080510465001e5198005021a000c51e800703ee008c509894702ca277c1df867d0d061eb439182b10dae0732011ca3d000e012c5188a3303ee001408680030016004420b83e7128e0594006802506ca011c51a8a3f0a4e034c13f83d3147202742588023040a28b401d87f3008619e40b8880f0dfa0752011c09d03ee06a401180f301be010a003ca3d1296001c04140058006002c008894702ca0d940028a35001a22340be8a13039e14540eb8209040e047c51e894b145e011c2aa862311b100160028a3d000e252c020804b1461010602e8a3302ca251c0018041142601944ef8059026a28fa032c165077e07dc0088365128e19e433e868301821eb439181470dae02ec043404180ba28cc0fb8165128e000c0058011082e0f9c2938025147e0f4c0698793147228ec09482c50046081451681630076151c3f2402383a206a42c482e70cae1e6c13a894e800f017451981650016001c509820f0a4e00940358a3e800f0594023801106ca0e244a380030ace07ec00983bf147e0164031867901820504082810f145d001602e8a33128e00140368073005a0ecc1ea83d7146228fc50981090026252a002c05d146605944a380030022105c1f381d7041a0844101894b142628b428b853f000a00b451882730212095c1dd80b90d4a28fc517872300ee15b2002c53f0a2e01bc1d983d5021228fc51886390372029a001c017000628fc0118a3500ba28cc00d801f008228f4518820d0422080c4a58a13145a18e400281b9128e059428b82570d3e2412002c023146a01745198041003628f4106894b040628b400f8a31029628e41608011000628fc11984a7021a08445098639000e00144a381650a2e14fc13181f3145e096c0564023802e008400e8023146228f4519820900c9002e005801700fe0104519805d146a008400e8a31147a0196036809502ae252a005c55300220194519807d03ae157c2b184fb0a0a251c0b2800d142628bc1b28a35095e002c51e8047077e1ff41d880590e4228fc310866c80170044257851706ca075c20b83e7041a080c4a58a2d0c46058c482871b0e2e1eb40c68257001609cc3708a31076600b4201407d811e28f40328a330aa6) (ReplayFast.packedGroup 5 0x252c02f805306ca128c00586e71466007c0894013801a28d4000894b00be000c51b85530ab615645178a130c8e08941eb882e8017003451a800112961a84005400d80120014000894b00be004420b8015147e003410f8013128e284c03d8039097e032c01f401580220014518844d0042002404b8003146e00044a5805f00a60d941478a13013e28cc045852111590026000894b00be002451a83b7076a01245094009802200145188097000628dc000894b00be014c1b2841707ce0024086815d019628fc22483bb14261a842938a33003e05d43ec86710ce616a4349868b00aa02fc04882fd04a2253c1488a2e80130ecc00880051462025c0018a370002252c02f805306ca01bc0398017005e075c10c8225146628b450981750cce1a8c4a3851711dd0016000894b000a28d400483b3002a28f40ab8714802b00241d98011082e0f9c0028a3508ea00044a5805f077e0ef45098a3f0a4e19740ad80c8801300044a5805f001228fc00a8a3d006a28cc009802514250056000894b001228fc0028a3502ae00b403783d70017004c50940098022105c1f38005146a11d4000894b02b6065451e8009002e006c51982990a5e1042004c005146a065451e8011082e0f9c0698a390002252c0ad8475000628dc02f805306ca002408884b1000e284c29383d30f261974270811d0aba274c0354009800628dc000894b00be014c0088365013604144a98a2f001205e400a4005800628dc000894b00be014c0088365000a28f400e813d128e003401a8a3f0016008c0828a2f0012005600a84af0d55008e09e801d000628dc000894b00be014c0088365013a04ac0d9867100d20704007c69300a9002e000894b00be001451e813d001a00d451f815b0532251c00e8003146e014c0088365001e05e44a9809b025612c40038a130442019c32e834b0d260b9c02a400783d615643fe40058002252c0ab800d00560202000c005000e28f4011808d0046002c0038a3d000628dc0028a3302ea00040088a3f015628d4016894702ca0d9402984a30126284c023806f0466027417980408047000c51b8005146600040088a3104e6009c51f814900461a2a013c007147a28c40028a33000628dc0008011004e0a8c027809702ea251c0b280d506ca22f2013c011082e0f9c0018a370002001451981e1000e28f40058a31012e09cc0268a3507aa21540138a39006228ec16280290c2218bc31584e31426253c204840b0a4e0b842848a268063001c51e804d146a0f540028a33146209cc0058003146e05d40f080010022105c1f387930386284c4a7821b0a3e1eca014c005146628c41398011012e)) (q (ReplayFast.packedGroup 4 0xcc0ba81e3007a0e1412882790a1226244a7400b8002252c0048a3d00be001c1de8a3f0022105c1f38005076604f451a83bf14262154293865d001604fc51885971472048c04b8003146e014c1b288b3018615744a78a2f089e0bf405e400b89c61e4c204837d108e141412a8032800f002451e8005146200044a5805f000628dc00880070ab615645178a130016041451f8035004a28ca005c3ab0032025c0298365022e002c03188c30cf20714335400b80a60d940df81c10ce2003a003c0051462002451e80190022025c0018a370002252c02f805306ca002c5198035147e251c006817102f2254c14080130dc21b4433c8699002a001c091805914721974110813b1319001e0018a37002200044a5805f00a600145188097001228f400c800b146600d451f800d02f2254c1b280130dc219e43688699002a049c00b8281000e018c50981d711fd005604b8117002a1c7a00bc10d027e018c00ac1bd00a9004e20b84a1096204fc01f400d86ca105c33881b30dce04fc00a400b80a60d9420b817503c619c40d9867d0dce018c250810d007d002600880051462025c0018a370002252c02f805306ca105c004800d146a004c0058a3f00ea0574519801f02ea19c40d986e7002b128401f400b8026002400880051462025c0018a370002) (ReplayFast.packedGroup 1 0x11000628dc000894b00be00145188097001228f400c8007076604f41df83bd146a284c51f88550a4e19744a3800b1466))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27997 : (runProg 6 (evenMask 217) (s27997,get4 s27997 0) p27997).2 = 0 := by rfl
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
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38] (by decide))
  have Z1923 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3989 := (m.outerC [1, 7, 37] (by decide))
  have Z3990 := (m.outerC [1, 7, 38] (by decide))
  have Z4010 := (m.outerC [1, 11, 37] (by decide))
  have Z4011 := (m.outerC [1, 11, 38] (by decide))
  have Z4030 := (m.outerC [1, 13, 37] (by decide))
  have Z4031 := (m.outerC [1, 13, 38] (by decide))
  have Z4049 := (m.outerC [1, 14, 37] (by decide))
  have Z4050 := (m.outerC [1, 14, 38] (by decide))
  have Z4067 := (m.outerC [1, 19, 37] (by decide))
  have Z4068 := (m.outerC [1, 19, 38] (by decide))
  have Z4084 := (m.outerC [1, 21, 37] (by decide))
  have Z4085 := (m.outerC [1, 21, 38] (by decide))
  have Z4100 := (m.outerC [1, 22, 37] (by decide))
  have Z4101 := (m.outerC [1, 22, 38] (by decide))
  have Z4115 := (m.outerC [1, 25, 37] (by decide))
  have Z4116 := (m.outerC [1, 25, 38] (by decide))
  have Z4129 := (m.outerC [1, 26, 37] (by decide))
  have Z4130 := (m.outerC [1, 26, 38] (by decide))
  have Z4142 := (m.outerC [1, 28, 37] (by decide))
  have Z4143 := (m.outerC [1, 28, 38] (by decide))
  have Z4154 := (m.outerC [1, 31, 37] (by decide))
  have Z4155 := (m.outerC [1, 31, 38] (by decide))
  have Z4165 := (m.outerC [1, 35, 37] (by decide))
  have Z4166 := (m.outerC [1, 35, 38] (by decide))
  have Z4176 := (m.outerC [1, 37, 38] (by decide))
  have Z4177 := (m.outerC [1, 37, 41] (by decide))
  have Z4178 := (m.outerC [1, 37, 42] (by decide))
  have Z4179 := (m.outerC [1, 37, 47] (by decide))
  have Z4180 := (m.outerC [1, 37, 49] (by decide))
  have Z4182 := (m.outerC [1, 37, 55] (by decide))
  have Z4183 := (m.outerC [1, 37, 59] (by decide))
  have Z4184 := (m.outerC [1, 37, 61] (by decide))
  have Z4185 := (m.outerC [1, 37, 62] (by decide))
  have Z4186 := (m.outerC [1, 38, 41] (by decide))
  have Z4187 := (m.outerC [1, 38, 42] (by decide))
  have Z4188 := (m.outerC [1, 38, 47] (by decide))
  have Z4189 := (m.outerC [1, 38, 49] (by decide))
  have Z4191 := (m.outerC [1, 38, 55] (by decide))
  have Z4192 := (m.outerC [1, 38, 59] (by decide))
  have Z4193 := (m.outerC [1, 38, 61] (by decide))
  have Z4194 := (m.outerC [1, 38, 62] (by decide))
  have Z6035 := (m.outerC [35, 37, 38] (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u67 := (R u3 Z88 3)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u97 := Z3894
  have u69 := (R (R (R (R (R u101 (R Z1923 u97 97) 101) u102 102) u103 103) u109 109) u117 117)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 Z238 65) 69) 101)
  have u85 := (R u101 (R u69 (R u65 Z239 65) 69) 101)
  have good : Claims4 f s27997 := ⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z1229,(R u105 Z2144 105),Z3198⟩,⟨Z478,Z1444,Z2274,Z3397⟩,⟨(R (R Z771 u71 71) u77 77),Z1602,(R u115 (R u113 Z2605 113) 115),Z3758⟩,⟨(R u115 Z980 115),Z1886,Z2886,(R (R (R Z4185 u2 2) u66 66) u102 102)⟩⟩,⟨⟨(R u3 Z150 3),Z1245,(R u41 Z2181 41),Z3272⟩,⟨(R u3 Z532 3),Z1460,Z2382,Z3512⟩,⟨Z787,Z1624,Z2647,Z3831⟩,⟨Z1038,(R u37 Z1979 37),Z2985,Z1038⟩⟩,⟨⟨Z267,Z1369,Z2221,Z3296⟩,⟨Z591,Z1533,(R (R Z2430 u103 103) u109 109),Z3577⟩,⟨Z809,Z1668,Z2748,(R (R (R Z3989 u2 2) u66 66) u102 102)⟩,⟨Z1157,Z2041,(R u115 Z3043 115),Z1157⟩⟩,⟨⟨Z377,Z1421,Z2254,Z3331⟩,⟨Z682,Z1563,Z2486,Z3674⟩,⟨Z883,(R u3 Z1791 3),Z2822,(R (R (R Z4129 u2 2) u66 66) u102 102)⟩,⟨Z1206,(R (R Z2080 u102 102) u103 103),Z3102,Z1206⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z1233,(R u105 Z2148 105),Z3258⟩,⟨Z504,Z1448,Z2342,Z3434⟩,⟨(R Z775 u71 71),Z1606,(R u115 (R u113 Z2615 113) 115),Z3762⟩,⟨Z1010,(R u37 Z1892 37),Z2891,(R (R (R (R Z4189 u2 2) u66 66) u103 103) u114 114)⟩⟩,⟨⟨Z160,Z1251,(R u41 Z2186 41),Z3276⟩,⟨Z557,(R Z1514 u85 85),Z2390,Z3528⟩,⟨Z791,Z1645,(R u115 Z2661 115),Z3860⟩,⟨Z1044,(R u37 Z1989 37),Z2999,Z1044⟩⟩,⟨⟨Z308,Z1392,Z2230,Z3300⟩,⟨Z605,Z1548,Z2457,Z3616⟩,⟨Z813,Z1675,Z2753,(R (R (R Z4030 u2 2) u66 66) u102 102)⟩,⟨Z1173,Z2045,Z3065,Z1173⟩⟩,⟨⟨Z398,Z1425,Z2258,Z3339⟩,⟨(R (R Z721 u70 70) u77 77),Z1573,(R u49 Z2525 49),Z3683⟩,⟨Z920,(R (R (R Z1832 u67 67) u97 97) u103 103),Z2849,(R (R (R Z4154 u2 2) u66 66) u102 102)⟩,⟨Z1210,Z2117,Z3109,Z1210⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z1237,(R u105 Z2152 105),Z3264⟩,⟨(R u3 Z517 3),Z1452,Z2347,Z3460⟩,⟨Z779,Z1613,Z2628,Z3778⟩,⟨Z1014,(R u37 Z1928 37),Z2958,(R (R (R Z4194 u2 2) u66 66) u103 103)⟩⟩,⟨⟨Z187,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u105 Z2199 105),Z3280⟩,⟨(R (R Z564 u67 67) u73 73),Z1520,Z2400,Z3536⟩,⟨Z795,Z1649,Z2671,Z3864⟩,⟨Z1139,Z2002,Z3018,Z1139⟩⟩,⟨⟨(R u3 Z318 3),Z1413,Z2234,Z3304⟩,⟨Z614,Z1554,Z2461,Z3620⟩,⟨Z817,Z1742,(R (R (R Z2785 u102 102) u114 114) u117 117),(R (R (R Z4067 u2 2) u66 66) u102 102)⟩,⟨(R (R Z1198 u71 71) u85 85),Z2050,Z3074,(R (R Z1198 u71 71) u85 85)⟩⟩,⟨⟨(R (R Z402 u70 70) u71 71),Z1429,Z2262,Z3343⟩,⟨Z745,Z1579,(R u49 Z2529 49),Z3708⟩,⟨Z936,Z1860,Z2864,(R (R (R (R Z4176 u2 2) u66 66) u102 102) u103 103)⟩,⟨Z1214,(R u41 Z2121 41),Z3179,Z1214⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z1241,(R u41 Z2171 41),Z3268⟩,⟨Z522,Z1456,Z2371,Z3467⟩,⟨Z783,Z1618,Z2642,Z3827⟩,⟨Z1029,(R u37 Z1933 37),Z2963,Z1029⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1346,(R u105 Z2209 105),Z3284⟩,⟨Z587,Z1526,Z2415,Z3564⟩,⟨Z805,Z1656,Z2734,Z3880⟩,⟨(R (R Z1146 u70 70) u85 85),Z2037,(R u115 Z3033 115),(R (R Z1146 u70 70) u85 85)⟩⟩,⟨⟨Z370,Z1417,Z2238,Z3308⟩,⟨Z621,Z1559,Z2482,Z3656⟩,⟨Z821,(R (R (R (R Z1780 u66 66) u97 97) u102 102) u114 114),Z2797,(R (R (R Z4100 u2 2) u66 66) u102 102)⟩,⟨Z1202,Z2076,Z3078,Z1202⟩⟩,⟨⟨Z459,Z1433,Z2266,Z3392⟩,⟨Z749,Z1589,Z2548,Z3716⟩,⟨(R u3 Z953 3),Z1870,Z2879,(R (R (R (R Z4180 u2 2) u66 66) u102 102) u114 114)⟩,⟨Z1219,(R u41 Z2125 41),Z3190,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z1230,(R u105 Z2145 105),Z3201⟩,⟨Z497,Z1445,Z2329,Z3399⟩,⟨(R (R Z772 u71 71) u77 77),Z1603,(R u115 (R u113 Z2612 113) 115),Z3759⟩,⟨(R (R Z983 u67 67) u81 81),Z1887,Z2887,(R (R (R Z4186 u2 2) u66 66) u103 103)⟩⟩,⟨⟨(R u3 Z151 3),Z1246,(R u41 Z2182 41),Z3273⟩,⟨Z544,Z1496,Z2387,Z3514⟩,⟨Z788,Z1625,Z2648,Z3832⟩,⟨Z1039,(R u37 Z1980 37),Z2988,Z1039⟩⟩,⟨⟨(R u3 Z305 3),Z1381,Z2223,Z3297⟩,⟨Z593,Z1534,(R (R Z2434 u103 103) u109 109),Z3578⟩,⟨Z810,Z1671,Z2750,(R (R (R Z3990 u2 2) u66 66) u103 103)⟩,⟨Z1158,Z2042,Z3044,Z1158⟩⟩,⟨⟨Z378,Z1422,Z2255,Z3333⟩,⟨Z690,Z1564,Z2487,Z3675⟩,⟨Z896,(R u3 Z1793 3),(R u115 Z2831 115),(R (R (R Z4130 u2 2) u66 66) u103 103)⟩,⟨Z1207,(R u41 Z2085 41),Z3103,Z1207⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z1234,(R u105 Z2149 105),Z3259⟩,⟨(R (R Z509 u66 66) u73 73),Z1449,Z2343,Z3436⟩,⟨(R (R Z776 u71 71) u77 77),Z1607,(R u115 (R u113 Z2616 113) 115),Z3763⟩,⟨Z1011,(R u37 Z1925 37),Z2892,(R (R (R Z4191 u2 2) u66 66) u103 103)⟩⟩,⟨⟨Z184,Z1252,Z2195,Z3277⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1516 u77 77) u85 85),Z2391,Z3530⟩,⟨Z792,Z1646,(R u115 Z2662 115),Z3861⟩,⟨Z1103,(R u37 Z1991 37),Z3005,Z1103⟩⟩,⟨⟨Z309,Z1409,Z2231,Z3301⟩,⟨Z608,Z1549,Z2458,Z3617⟩,⟨Z814,Z1676,Z2775,(R (R (R Z4031 u2 2) u66 66) u103 103)⟩,⟨(R (R Z1195 u71 71) u85 85),Z2046,Z3070,(R (R Z1195 u71 71) u85 85)⟩⟩,⟨⟨Z399,Z1426,Z2259,Z3340⟩,⟨(R (R Z722 u70 70) u77 77),Z1574,(R u49 Z2526 49),Z3684⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z1837,Z2861,(R (R (R Z4155 u2 2) u66 66) u103 103)⟩,⟨Z1211,(R u41 Z2118 41),Z3135,Z1211⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z1238,(R u105 Z2153 105),Z3265⟩,⟨Z519,Z1453,Z2349,Z3463⟩,⟨Z780,Z1615,Z2639,Z3780⟩,⟨Z1015,(R u37 Z1929 37),Z2960,(R (R Z6035 u102 102) u103 103)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1329,(R u105 Z2200 105),Z3281⟩,⟨Z565,Z1522,Z2401,Z3540⟩,⟨Z796,Z1650,Z2672,Z3873⟩,⟨(R (R Z1142 u70 70) u85 85),Z2030,(R u115 Z3030 115),(R (R Z1142 u70 70) u85 85)⟩⟩,⟨⟨(R u3 Z319 3),Z1414,Z2235,Z3305⟩,⟨Z615,Z1556,Z2469,Z3652⟩,⟨Z818,Z1743,Z2787,(R (R (R Z4068 u2 2) u66 66) u103 103)⟩,⟨(R Z1199 u71 71),Z2073,Z3075,(R Z1199 u71 71)⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z1430,Z2263,Z3345⟩,⟨Z746,Z1580,(R u49 Z2530 49),Z3710⟩,⟨Z941,Z1861,Z2865,(R (R (R Z4177 u2 2) u66 66) u102 102)⟩,⟨Z1216,(R u41 Z2122 41),Z3180,Z1216⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z1242,(R u41 Z2172 41),Z3269⟩,⟨(R u3 Z529 3),Z1457,Z2374,Z3508⟩,⟨Z784,Z1619,Z2643,Z3828⟩,⟨Z1032,(R u37 Z1934 37),Z2964,Z1032⟩⟩,⟨⟨Z261,Z1356,(R u105 Z2210 105),Z3292⟩,⟨Z588,Z1530,Z2418,Z3566⟩,⟨Z806,Z1657,Z2745,Z3881⟩,⟨Z1148,Z2038,(R u115 Z3034 115),Z1148⟩⟩,⟨⟨Z374,Z1418,Z2239,Z3309⟩,⟨Z671,Z1560,Z2483,Z3658⟩,⟨Z822,(R (R (R (R Z1782 u66 66) u97 97) u102 102) u114 114),Z2807,(R (R (R Z4101 u2 2) u66 66) u103 103)⟩,⟨Z1203,(R (R Z2077 u102 102) u103 103),Z3099,Z1203⟩⟩,⟨⟨Z471,Z1440,Z2267,Z3393⟩,⟨Z756,Z1590,(R u115 (R u113 Z2602 113) 115),Z3719⟩,⟨Z967,Z1882,Z2880,(R (R (R Z4182 u2 2) u66 66) u102 102)⟩,⟨Z1220,(R u41 Z2126 41),Z3191,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z1231,(R u105 Z2146 105),Z3210⟩,⟨Z498,Z1446,Z2340,Z3432⟩,⟨(R Z773 u77 77),Z1604,(R u115 (R u113 Z2613 113) 115),Z3760⟩,⟨Z989,Z1888,Z2888,(R (R (R Z4187 u2 2) u66 66) u103 103)⟩⟩,⟨⟨Z158,Z1247,(R u41 Z2183 41),Z3274⟩,⟨Z545,Z1499,Z2388,Z3515⟩,⟨Z789,Z1633,(R u115 Z2659 115),Z3858⟩,⟨Z1040,(R u37 Z1981 37),Z2991,Z1040⟩⟩,⟨⟨(R u3 Z306 3),Z1382,Z2228,Z3298⟩,⟨Z597,Z1535,Z2435,Z3614⟩,⟨Z811,Z1673,Z2751,(R (R (R Z4010 u2 2) u66 66) u102 102)⟩,⟨Z1166,Z2043,(R u115 Z3045 115),Z1166⟩⟩,⟨⟨Z379,Z1423,Z2256,Z3335⟩,⟨(R (R Z718 u70 70) u77 77),Z1565,(R u49 Z2523 49),Z3677⟩,⟨Z898,(R u3 Z1802 3),(R (R Z2837 u103 103) u117 117),(R (R (R Z4142 u2 2) u66 66) u102 102)⟩,⟨Z1208,(R u105 Z2101 105),Z3104,Z1208⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z1235,(R u105 Z2150 105),Z3260⟩,⟨(R (R Z510 u66 66) u73 73),Z1450,Z2344,Z3437⟩,⟨Z777,Z1608,(R u115 (R u113 Z2617 113) 115),Z3764⟩,⟨Z1012,(R u37 Z1926 37),Z2946,(R (R (R Z4192 u2 2) u66 66) u103 103)⟩⟩,⟨⟨Z185,Z1255,(R u105 Z2197 105),Z3278⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1517 u77 77) u85 85),Z2392,Z3531⟩,⟨Z793,Z1647,(R u115 Z2663 115),Z3862⟩,⟨Z1118,(R u37 Z1992 37),Z3006,Z1118⟩⟩,⟨⟨Z310,Z1410,Z2232,Z3302⟩,⟨Z612,Z1551,Z2459,Z3618⟩,⟨Z815,Z1677,(R (R (R Z2781 u102 102) u114 114) u117 117),(R (R (R Z4049 u2 2) u66 66) u102 102)⟩,⟨(R Z1196 u85 85),Z2048,Z3071,(R Z1196 u85 85)⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z1427,Z2260,Z3341⟩,⟨(R Z723 u70 70),Z1577,(R u49 Z2527 49),Z3686⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z1858,Z2862,(R (R (R Z4165 u2 2) u66 66) u102 102)⟩,⟨Z1212,(R u41 Z2119 41),(R (R (R Z3152 u109 109) u117 117) u121 121),Z1212⟩⟩⟩,⟨⟨⟨(R u3 Z113 3),Z1239,Z2169,Z3266⟩,⟨(R u3 Z520 3),Z1454,Z2367,Z3464⟩,⟨Z781,Z1616,Z2640,Z3782⟩,⟨Z1021,(R u37 Z1931 37),Z2961,Z1021⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1333,(R u105 Z2207 105),Z3282⟩,⟨Z577,Z1523,Z2402,Z3542⟩,⟨Z797,Z1651,Z2673,Z3874⟩,⟨(R (R Z1144 u70 70) u85 85),Z2035,Z3031,(R (R Z1144 u70 70) u85 85)⟩⟩,⟨⟨Z320,Z1415,Z2236,Z3306⟩,⟨Z616,Z1557,Z2475,Z3653⟩,⟨Z819,Z1745,Z2795,(R (R (R Z4084 u2 2) u66 66) u102 102)⟩,⟨(R (R Z1200 u71 71) u85 85),Z2074,Z3076,(R (R Z1200 u71 71) u85 85)⟩⟩,⟨⟨(R Z404 u71 71),Z1431,Z2264,Z3347⟩,⟨Z747,Z1581,(R u49 Z2531 49),Z3712⟩,⟨(R u3 Z942 3),Z1862,Z2866,(R (R (R Z4178 u2 2) u66 66) u102 102)⟩,⟨Z1217,(R u41 Z2123 41),Z3184,Z1217⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z1243,(R u41 Z2173 41),Z3270⟩,⟨(R u3 Z530 3),Z1458,(R (R Z2376 u102 102) u109 109),Z3509⟩,⟨Z785,Z1622,Z2644,Z3829⟩,⟨Z1036,Z1950,Z2966,Z1036⟩⟩,⟨⟨Z262,Z1359,(R u105 Z2211 105),Z3293⟩,⟨Z589,Z1531,Z2427,Z3572⟩,⟨Z807,Z1658,Z2746,Z3883⟩,⟨Z1153,Z2039,Z3035,Z1153⟩⟩,⟨⟨Z375,Z1419,Z2240,Z3310⟩,⟨Z676,Z1561,Z2484,Z3660⟩,⟨Z823,Z1784,(R u115 Z2818 115),(R (R (R Z4115 u2 2) u66 66) u102 102)⟩,⟨Z1204,(R (R Z2078 u102 102) u103 103),Z3100,Z1204⟩⟩,⟨⟨Z472,Z1441,Z2268,Z3394⟩,⟨Z760,Z1592,(R u115 (R u113 Z2603 113) 115),Z3721⟩,⟨(R u115 Z969 115),Z1884,Z2881,(R (R (R Z4183 u2 2) u66 66) u102 102)⟩,⟨Z1221,(R u41 Z2127 41),Z3192,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z1232,(R u105 Z2147 105),Z3236⟩,⟨Z501,Z1447,Z2341,Z3433⟩,⟨(R (R Z774 u71 71) u77 77),Z1605,(R u115 (R u113 Z2614 113) 115),Z3761⟩,⟨Z994,Z1889,Z2889,(R (R (R Z4188 u2 2) u66 66) u103 103)⟩⟩,⟨⟨Z159,Z1249,(R u41 Z2184 41),Z3275⟩,⟨Z548,(R (R Z1513 u77 77) u85 85),Z2389,Z3527⟩,⟨Z790,Z1644,(R u115 Z2660 115),Z3859⟩,⟨Z1041,(R u37 Z1988 37),(R (R Z2997 u114 114) u121 121),Z1041⟩⟩,⟨⟨(R u3 Z307 3),Z1385,Z2229,Z3299⟩,⟨Z599,Z1538,Z2456,Z3615⟩,⟨Z812,Z1674,Z2752,(R (R (R Z4011 u2 2) u66 66) u103 103)⟩,⟨Z1169,Z2044,Z3059,Z1169⟩⟩,⟨⟨Z396,Z1424,Z2257,Z3337⟩,⟨(R (R Z719 u70 70) u77 77),Z1572,(R u49 Z2524 49),Z3680⟩,⟨Z901,(R u115 Z1818 115),Z2840,(R (R (R Z4143 u2 2) u66 66) u103 103)⟩,⟨Z1209,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3105,Z1209⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z1236,(R u105 Z2151 105),Z3262⟩,⟨Z512,Z1451,Z2346,Z3439⟩,⟨Z778,Z1611,(R u115 Z2626 115),Z3776⟩,⟨Z1013,(R u37 Z1927 37),Z2957,(R (R (R Z4193 u2 2) u66 66) u103 103)⟩⟩,⟨⟨Z186,Z1281,(R u105 Z2198 105),Z3279⟩,⟨(R (R Z562 u67 67) u73 73),Z1519,Z2399,Z3533⟩,⟨Z794,Z1648,(R u115 Z2664 115),Z3863⟩,⟨Z1121,(R u37 Z1993 37),Z3009,Z1121⟩⟩,⟨⟨(R u3 Z317 3),Z1411,Z2233,Z3303⟩,⟨Z613,Z1553,Z2460,Z3619⟩,⟨Z816,Z1731,(R (R (R Z2783 u102 102) u114 114) u117 117),(R (R (R Z4050 u2 2) u66 66) u103 103)⟩,⟨(R (R Z1197 u71 71) u85 85),Z2049,Z3073,(R (R Z1197 u71 71) u85 85)⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),Z1428,Z2261,Z3342⟩,⟨Z724,Z1578,(R u49 Z2528 49),Z3688⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z1859,Z2863,(R (R (R Z4166 u2 2) u66 66) u103 103)⟩,⟨Z1213,(R u41 Z2120 41),(R (R (R Z3156 u109 109) u117 117) u121 121),Z1213⟩⟩⟩,⟨⟨⟨Z141,Z1240,Z2170,Z3267⟩,⟨(R u3 Z521 3),Z1455,Z2368,Z3465⟩,⟨Z782,Z1617,Z2641,Z3826⟩,⟨Z1023,(R u37 Z1932 37),Z2962,Z1023⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1342,(R u105 Z2208 105),Z3283⟩,⟨Z586,Z1525,Z2414,Z3543⟩,⟨Z804,Z1655,Z2674,Z3875⟩,⟨(R (R Z1145 u70 70) u85 85),Z2036,Z3032,(R (R Z1145 u70 70) u85 85)⟩⟩,⟨⟨Z353,Z1416,Z2237,Z3307⟩,⟨Z617,Z1558,Z2481,Z3654⟩,⟨Z820,Z1748,Z2796,(R (R (R Z4085 u2 2) u66 66) u103 103)⟩,⟨Z1201,Z2075,Z3077,Z1201⟩⟩,⟨⟨(R Z405 u70 70),Z1432,Z2265,Z3349⟩,⟨Z748,Z1582,(R u49 Z2532 49),Z3713⟩,⟨(R u3 Z944 3),Z1863,Z2875,(R (R (R Z4179 u2 2) u66 66) u102 102)⟩,⟨Z1218,(R u41 Z2124 41),Z3189,Z1218⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z1244,(R u41 Z2174 41),Z3271⟩,⟨Z531,Z1459,(R (R Z2380 u102 102) u109 109),Z3510⟩,⟨Z786,Z1623,Z2646,Z3830⟩,⟨Z1037,(R u37 Z1978 37),Z2984,Z1037⟩⟩,⟨⟨Z263,Z1360,(R u105 Z2212 105),Z3295⟩,⟨Z590,Z1532,(R (R Z2429 u103 103) u109 109),Z3575⟩,⟨Z808,Z1664,Z2747,Z3886⟩,⟨Z1155,Z2040,(R u115 Z3042 115),Z1155⟩⟩,⟨⟨Z376,Z1420,Z2242,Z3312⟩,⟨Z679,Z1562,Z2485,Z3672⟩,⟨Z826,Z1789,(R u115 Z2820 115),(R (R (R Z4116 u2 2) u66 66) u103 103)⟩,⟨Z1205,(R (R Z2079 u102 102) u103 103),Z3101,Z1205⟩⟩,⟨⟨Z475,Z1443,Z2269,Z3395⟩,⟨Z769,Z1599,(R u115 (R u113 Z2604 113) 115),Z3722⟩,⟨(R u115 Z971 115),Z1885,Z2884,(R (R (R Z4184 u2 2) u66 66) u102 102)⟩,⟨Z1228,Z2143,Z3193,Z1228⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27997 ok27997)
