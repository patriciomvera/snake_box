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
private def s15520 : Store4 := (node (node (node (node (node (lf 1155209) (lf 132504104607919) (lf 66526963769417) (lf 3490073)) (node (lf 82209907429036952849072140) (lf 136901614297241) (lf 7047258181) (lf 3441021)) (node (lf 86441664369572614550765582) (lf 106115691372719) (lf 141303419363505) (lf 86441664369572614550765582)) (node (lf 12282306727) (lf 61579094270024) (lf 9445872513899808129212) (lf 12282306727))) (node (node (lf 581647) (lf 12483723443) (lf 136904298930329) (lf 3473717)) (node (lf 10537345173) (lf 67623924949035) (lf 2023623) (lf 10604134430)) (node (lf 18143888220177) (lf 96718788228420168508112928) (lf 66528305913909) (lf 18143888220177)) (node (lf 1400875) (lf 7651115092) (lf 70927023743041) (lf 1400875))) (node (node (lf 11342585993) (lf 9076626847213796245654) (lf 14832803997) (lf 3473749)) (node (lf 5838725143) (lf 68723570810925) (lf 16175145161) (lf 16912449650)) (node (lf 123705863954585) (lf 1745093) (lf 69826975031351) (lf 123705863954585)) (node (lf 61027123601455) (lf 16443449557) (lf 141304358969537) (lf 61027123601455))) (node (node (lf 10537279629) (lf 31339638497305) (lf 106389051217826615441096736) (lf 3539301)) (node (lf 7969714099905612644488) (lf 139100905971869) (lf 1957999) (lf 7969714099905612644488)) (node (lf 29140078370853) (lf 8560262138234951729288) (lf 9445854497302812360920) (lf 29140078370853)) (node (lf 62125695672361) (lf 16577650887) (lf 3449251) (lf 62125695672361)))) (node (node (node (lf 1220749) (lf 132503030833321) (lf 136904298930391) (lf 3375401)) (node (lf 7674566190327676371080) (lf 101716973658265) (lf 7315693605) (lf 10201366552)) (node (lf 8191210140627843072142) (lf 140200686117023) (lf 8892402629997261095088) (lf 8191210140627843072142)) (node (lf 89462576903014139050622984) (lf 16174948553) (lf 9445881521099734106302) (lf 89462576903014139050622984))) (node (node (lf 9666409167489918418952) (lf 93091568007182266614972436) (lf 68725987057693) (lf 3408193)) (node (lf 14295441557) (lf 138001260109995) (lf 1908841) (lf 11677876270)) (node (lf 53328528777233) (lf 141300197695649) (lf 64328208916533) (lf 53328528777233)) (node (lf 12483674283) (lf 5973385285) (lf 70926889590849) (lf 12483674283))) (node (node (lf 13490266249) (lf 31339772813353) (lf 69825498701911) (lf 3473751)) (node (lf 118209782161559) (lf 106115557187765) (lf 15638012073) (lf 118209782161559)) (node (lf 88521223381137) (lf 14430052551) (lf 16712130743) (lf 88521223381137)) (node (lf 8781505959233624260750) (lf 1761367) (lf 141304224751857) (lf 8781505959233624260750))) (node (node (lf 11611119757) (lf 66524816023593) (lf 106390194929469984315408416) (lf 3482023)) (node (lf 7969822190145161560200) (lf 35738356244511) (lf 16175194287) (lf 7969822190145161560200)) (node (lf 28590255439909) (lf 1810641) (lf 9445854497302006923448) (lf 28590255439909)) (node (lf 35737416572945) (lf 53332287348809) (lf 3358983) (lf 35737416572945)))) (node (node (node (lf 1613989) (lf 106114751733905) (lf 136903762043033) (lf 3506473)) (node (lf 7674638256168252833928) (lf 136902151184553) (lf 107598678076773038304034852) (lf 136353669906516)) (node (lf 35736342749213) (lf 140200551768223) (lf 1007731) (lf 35736342749213)) (node (lf 89464347826477860678582280) (lf 16174948497) (lf 70927023841401) (lf 89464347826477860678582280))) (node (node (lf 2751668233) (lf 6936804533563976614036) (lf 68175962734620) (lf 3522881)) (node (lf 117110136348821) (lf 33539064438813) (lf 66527500738633) (lf 12885835840)) (node (lf 53330676293657) (lf 9445602264933595480224) (lf 139104664330421) (lf 53330676293657)) (node (lf 90673421238059478307602444) (lf 7852499029) (lf 70926621089889) (lf 90673421238059478307602444))) (node (node (lf 24740957921293) (lf 35737953558553) (lf 123710025162911) (lf 3440993)) (node (lf 1253401) (lf 106115557138605) (lf 1941613) (lf 1253401)) (node (lf 123705863938193) (lf 99135164195684672269221896) (lf 16577650871) (lf 123705863938193)) (node (lf 35737416622121) (lf 7986667591) (lf 141304224686273) (lf 35737416622121))) (node (node (lf 96217938927759) (lf 101717107974313) (lf 9445746397716005191840) (lf 3408249)) (node (lf 12483543195) (lf 69823350956079) (lf 70926083956785) (lf 12483543195)) (node (lf 12148121765) (lf 1941701) (lf 16913490106) (lf 12148121765)) (node (lf 97318524526761) (lf 48934106505241) (lf 3440913) (lf 97318524526761)))) (node (node (node (lf 319497) (lf 7084346957107568115856) (lf 136903762026697) (lf 3457325)) (node (lf 46732801155093) (lf 9150449853405433594008) (lf 1908903) (lf 864774698989781016)) (node (lf 53328528793625) (lf 96718788228421268288241712) (lf 68727597867093) (lf 53328528793625)) (node (lf 8560081976655523119240) (lf 1080987069898621072) (lf 70927023808625) (lf 8560081976655523119240))) (node (node (lf 40133852274697) (lf 1499191) (lf 16980386013) (lf 3457353)) (node (lf 2080579607) (lf 35738221912093) (lf 66528037642281) (lf 15033319520)) (node (lf 106113677910173) (lf 5637734469) (lf 2023543) (lf 106113677910173)) (node (lf 8707655931444491223180) (lf 7852433429) (lf 141304359002361) (lf 8707655931444491223180))) (node (node (lf 10537279629) (lf 66524279136281) (lf 139652943757470) (lf 3539297)) (node (lf 84628054252196339615170568) (lf 139101174472877) (lf 16980517101) (lf 84628054252196339615170568)) (node (lf 123708011454617) (lf 99135754527527676485861384) (lf 113643749955258445950812216) (lf 123708011454617)) (node (lf 62126769446959) (lf 16577667287) (lf 141303956119745) (lf 62126769446959))) (node (node (lf 1187857) (lf 106115288719513) (lf 942181) (lf 3506553)) (node (lf 8117288054694580748428) (lf 106115691405495) (lf 111225898279995991998988336) (lf 8117288054694580748428)) (node (lf 3154452519) (lf 62128917192777) (lf 114852565098911132447113276) (lf 3154452519)) (node (lf 106114751783081) (lf 53332287332377) (lf 3375385) (lf 106114751783081))))) (node (node (node (node (lf 1220745) (lf 132503030849681) (lf 53332287234073) (lf 3522841)) (node (lf 82209907429036952849072136) (lf 106115288703145) (lf 7047258149) (lf 3473789)) (node (lf 122606218076311) (lf 106115691372703) (lf 141303419347121) (lf 122606218076311)) (node (lf 12282355879) (lf 61578087563280) (lf 9445872510601273245884) (lf 12282355879))) (node (node (lf 319511) (lf 12483739827) (lf 1810525) (lf 3522869)) (node (lf 99516339658901) (lf 138001394393267) (lf 2023591) (lf 11275223080)) (node (lf 35736342732825) (lf 141300197728441) (lf 68727329300565) (lf 35736342732825)) (node (lf 32438747504683) (lf 1761493) (lf 70927023611969) (lf 32438747504683))) (node (node (lf 13490069641) (lf 9076653869361651826838) (lf 139103053717661) (lf 3490133)) (node (lf 5838921751) (lf 68723570810909) (lf 16175145129) (lf 17046683762)) (node (lf 106113677910161) (lf 1630279) (lf 17114800375) (lf 106113677910161)) (node (lf 91277957943850287122137102) (lf 14564368533) (lf 141304358904033) (lf 91277957943850287122137102))) (node (node (lf 11611021453) (lf 66524279119913) (lf 106390194929471084095537184) (lf 3408241)) (node (lf 7969822190145161576596) (lf 139100905906333) (lf 69826572574767) (lf 7969822190145161576596)) (node (lf 55528357437477) (lf 8560262142083443769480) (lf 9445854497302812360888) (lf 55528357437477)) (node (lf 35737416605713) (lf 14430036119) (lf 3482023) (lf 35737416605713)))) (node (node (node (lf 1613965) (lf 106114751766673) (lf 123709622509721) (lf 3408169)) (node (lf 7674638247921714299016) (lf 136901614280873) (lf 7852564549) (lf 954849989132714014)) (node (lf 1318945) (lf 105015911309487) (lf 9445818464107209818288) (lf 1318945)) (node (lf 89464347826477860678582308) (lf 14027399313) (lf 9445881518900173848766) (lf 89464347826477860678582308))) (node (node (lf 1677860873) (lf 93091568025198314593222676) (lf 68725718556701) (lf 3440961)) (node (lf 117110136316053) (lf 1548349) (lf 66528037642341) (lf 12080529460)) (node (lf 53330676293661) (lf 7121298999747529801888) (lf 139104933028053) (lf 53330676293661)) (node (lf 90673421238059478307651620) (lf 7852466261) (lf 70926889525345) (lf 90673421238059478307651620))) (node (node (lf 92919001391241) (lf 31339772813337) (lf 53332690001951) (lf 3490135)) (node (lf 118209782210711) (lf 106115557187757) (lf 136905372803273) (lf 118209782210711)) (node (lf 106113677893785) (lf 14362935495) (lf 136905775308983) (lf 106113677893785)) (node (lf 1450033) (lf 6376071255) (lf 141304224751841) (lf 1450033))) (node (node (lf 2080514063) (lf 66524816023577) (lf 141302345375905) (lf 3506545)) (node (lf 32437673631771) (lf 35738356211759) (lf 140203907735727) (lf 32437673631771)) (node (lf 99517413531813) (lf 1941713) (lf 9445854496202495295672) (lf 99517413531813)) (node (lf 62126769446953) (lf 66526963769431) (lf 3490055) (lf 62126769446953)))) (node (node (node (lf 882795696851353736) (lf 132504104607913) (lf 123709622493385) (lf 3522857)) (node (lf 1220629) (lf 136902151184537) (lf 1958121) (lf 14362116182)) (node (lf 53328528793629) (lf 1581121) (lf 942131) (lf 53328528793629)) (node (lf 89464347826477860678565896) (lf 132506252353737) (lf 70927023841393) (lf 89464347826477860678565896))) (node (node (lf 4899151881) (lf 9002839869819446395028) (lf 15101305045) (lf 3547567)) (node (lf 14295670933) (lf 35738221977645) (lf 66527500738601) (lf 13422706760)) (node (lf 53330676293649) (lf 9445602264933327044768) (lf 138555110105300) (lf 53330676293649)) (node (lf 103915728511141) (lf 6241820693) (lf 70926621089857) (lf 103915728511141))) (node (node (lf 1879179277) (lf 66524816023607) (lf 140202833862815) (lf 3473761)) (node (lf 84626873552489231146975240) (lf 106115557138589) (lf 68727060930661) (lf 84626873552489231146975240)) (node (lf 123708011454621) (lf 99135754491495030974873608) (lf 2039929) (lf 123708011454621)) (node (lf 26941189333009) (lf 7986667543) (lf 141304224555201) (lf 26941189333009))) (node (node (lf 10604380303) (lf 101717107974297) (lf 9445746397716005126304) (lf 3424633)) (node (lf 1286173) (lf 69823350956063) (lf 111225898279995991999184976) (lf 1286173)) (node (lf 98967590600869) (lf 1941725) (lf 17047707834) (lf 98967590600869)) (node (lf 106114751783085) (lf 66526426882073) (lf 3457297) (lf 106114751783085)))) (node (node (node (lf 581641) (lf 8855301943827497320592) (lf 119311307448473) (lf 3522861)) (node (lf 46732801187861) (lf 1531963) (lf 2023663) (lf 10201481240)) (node (lf 35736342749201) (lf 96718788228421268288241696) (lf 68727597867061) (lf 35736342749201)) (node (lf 8560118005452542083208) (lf 712789) (lf 70927023808609) (lf 8560118005452542083208))) (node (node (lf 40134926016521) (lf 93696104730989123407757334) (lf 15101304989) (lf 3490121)) (node (lf 3691192343) (lf 68723839311917) (lf 62129453998121) (lf 933988)) (node (lf 123705863954589) (lf 14295834821) (lf 69827109511255) (lf 123705863954589)) (node (lf 8707709974640019669132) (lf 102762974726248130400518164) (lf 141304359002353) (lf 8707709974640019669132))) (node (node (lf 11611021453) (lf 35737953542185) (lf 1843297) (lf 3391845)) (node (lf 84628054252200188107210760) (lf 139101174472861) (lf 16175177901) (lf 84628054252200188107210760)) (node (lf 123708011454609) (lf 8560262142083443769540) (lf 113643491687329514818043960) (lf 123708011454609)) (node (lf 62125695688721) (lf 14564384919) (lf 141303419248833) (lf 62125695688721))) (node (node (lf 82208726765350394861289480) (lf 136902151184567) (lf 933988) (lf 3539321)) (node (lf 8117414155484147122316) (lf 106115691405487) (lf 111225898279995991730552880) (lf 8117414155484147122316)) (node (lf 3691323431) (lf 53331750363153) (lf 114852675792886373586534460) (lf 3691323431)) (node (lf 97318524493969) (lf 66526426865737) (lf 3408153) (lf 97318524493969))))) (node (node (node (node (lf 1351817) (lf 106114751766697) (lf 66526963769369) (lf 3490077)) (node (lf 82209907429036952849055752) (lf 106115288703129) (lf 7852630117) (lf 3383707)) (node (lf 122606218076303) (lf 140200686117047) (lf 9445818464107210014928) (lf 122606218076303)) (node (lf 1384489) (lf 61579094269968) (lf 115457138711701987074490430) (lf 1384489))) (node (node (lf 581655) (lf 1482805) (lf 68725987057749) (lf 3359031)) (node (lf 117108525703317) (lf 105015911276715) (lf 1630375) (lf 1080956277196980264)) (node (lf 53328528777241) (lf 106115288670369) (lf 68727329300533) (lf 53328528777241)) (node (lf 102816082665643) (lf 1753300) (lf 70926889590897) (lf 102816082665643))) (node (node (lf 11342651529) (lf 9076653868811560468630) (lf 16980353181) (lf 3359063)) (node (lf 100615985504407) (lf 68723570745373) (lf 16712016073) (lf 100615985504407)) (node (lf 123705863954577) (lf 5839069255) (lf 140204444672215) (lf 123705863954577)) (node (lf 8781505959783715651750) (lf 16443482325) (lf 141304358904001) (lf 8781505959783715651750))) (node (node (lf 1286285) (lf 66524279119897) (lf 106390194929471084095471648) (lf 3441009)) (node (lf 7969822186296669536392) (lf 1564735) (lf 8456626222) (lf 7969822186296669536392)) (node (lf 55528894308389) (lf 8560262142083443753096) (lf 9445854497302812229816) (lf 55528894308389)) (node (lf 62126769446957) (lf 9076798002144061472918) (lf 3514795) (lf 62126769446957)))) (node (node (node (lf 1351829) (lf 132504104607917) (lf 136903762043081) (lf 3424553)) (node (lf 7674638256168252850316) (lf 136901614280857) (lf 7852564517) (lf 963857188387471390)) (node (lf 18144022470681) (lf 140200551833775) (lf 9445818464106941382832) (lf 18144022470681)) (node (lf 89464347790445215167578120) (lf 16175079633) (lf 9408965512754617893054) (lf 89464347790445215167578120))) (node (node (lf 2751602697) (lf 103916265447573) (lf 52782799945756) (lf 3473729)) (node (lf 12147990677) (lf 35738222026797) (lf 62129454227529) (lf 12214747190)) (node (lf 35736342700049) (lf 9445602264933595545776) (lf 139104933028021) (lf 35736342700049)) (node (lf 90673421184014633310388236) (lf 5973385237) (lf 70926889525313) (lf 90673421184014633310388236))) (node (node (lf 110512261177481) (lf 66524279136309) (lf 69825498701855) (lf 3375457)) (node (lf 117658348617879) (lf 106115557187741) (lf 136905372803241) (lf 117658348617879)) (node (lf 123705863938201) (lf 1646665) (lf 17114783959) (lf 123705863938201)) (node (lf 35737416622125) (lf 7986683991) (lf 141304224751809) (lf 35737416622125))) (node (node (lf 3154255887) (lf 66524279021593) (lf 9445746397716005191888) (lf 3539313)) (node (lf 102815008792731) (lf 35738356211743) (lf 17114718383) (lf 102815008792731)) (node (lf 11611218085) (lf 1712269) (lf 69277487874106) (lf 11611218085)) (node (lf 62125695639569) (lf 53332287348761) (lf 3375377) (lf 62125695639569)))) (node (node (node (lf 122889) (lf 132503030800529) (lf 136904298930389) (lf 3391789)) (node (lf 29139004497941) (lf 136901614182553) (lf 2023657) (lf 136353804124246)) (node (lf 18144022437905) (lf 70922862567481) (lf 2007157) (lf 18144022437905)) (node (lf 6789194545579406164104) (lf 132505178546321) (lf 70927023841377) (lf 6789194545579406164104))) (node (node (lf 4899282953) (lf 9002857884217955877012) (lf 139103322218709) (lf 3408201)) (node (lf 954862087519273109) (lf 35738221977629) (lf 57731139051561) (lf 14228013140)) (node (lf 88521357631641) (lf 9445602263833815416992) (lf 138555110105268) (lf 88521357631641)) (node (lf 130304007577765) (lf 7852433477) (lf 70926620958785) (lf 130304007577765))) (node (node (lf 2952921101) (lf 31339772715033) (lf 140202699579551) (lf 3490145)) (node (lf 84628054144109948558278664) (lf 139101174472885) (lf 62129722662957) (lf 84628054144109948558278664)) (node (lf 106113677861009) (lf 99135754527523827993837576) (lf 113643749955258445950943320) (lf 106113677861009)) (node (lf 62125695688745) (lf 103367511432038939215052822) (lf 141303956250849) (lf 62125695688745))) (node (node (lf 11678122127) (lf 136901614297269) (lf 9445746397715736690848) (lf 3449251)) (node (lf 85837127663781805736230924) (lf 69823216672815) (lf 111225898279995991999184944) (lf 85837127663781805736230924)) (node (lf 1368103) (lf 1062970472298741900) (lf 2072701) (lf 1368103)) (node (lf 97318524526737) (lf 53332287332425) (lf 3490065) (lf 97318524526737)))) (node (node (node (lf 188431) (lf 62676055539763) (lf 136903762026649) (lf 3359023)) (node (lf 46181367611413) (lf 34638576115755) (lf 1958087) (lf 1116976278525591576)) (node (lf 53328528793617) (lf 96718788228421268288176160) (lf 66528306045013) (lf 53328528793617)) (node (lf 8560118009301034123400) (lf 942165) (lf 70927023808577) (lf 8560118009301034123400))) (node (node (lf 40134926082057) (lf 9076653869361651925158) (lf 139103322218653) (lf 3391829)) (node (lf 5838675991) (lf 68723839311901) (lf 66527500509225) (lf 16107061360)) (node (lf 88521357598865) (lf 1646789) (lf 69827109511223) (lf 88521357598865)) (node (lf 8707709976289488437388) (lf 14832836821) (lf 141304358969585) (lf 8707709976289488437388))) (node (node (lf 1187981) (lf 35737953542169) (lf 70925010313297) (lf 3457381)) (node (lf 84628054252200188107194376) (lf 103915996946589) (lf 16980484269) (lf 84628054252200188107194376)) (node (lf 8265006124671624741008) (lf 7969930299079227113608) (lf 113643749955258445145505848) (lf 8265006124671624741008)) (node (lf 35737416605737) (lf 16577716439) (lf 9482770506746634698944) (lf 35737416605737))) (node (node (lf 82209907356971112272592904) (lf 101717107875993) (lf 7315726437) (lf 3391869)) (node (lf 8117414157133615890572) (lf 106115691405471) (lf 111225898279994892218925104) (lf 8117414157133615890572)) (node (lf 3691372583) (lf 62127843385361) (lf 141304224719085) (lf 3691372583)) (node (lf 132503030849705) (lf 48933972287513) (lf 3424537) (lf 132503030849705))))) (node (node (node (node (lf 1613961) (lf 97318390276241) (lf 123709622509769) (lf 3359007)) (node (lf 6493974569610265067656) (lf 136902151184565) (lf 7315693637) (lf 3441023)) (node (lf 8191075032088930599054) (lf 106115691307167) (lf 9445818464107210014896) (lf 8191075032088930599054)) (node (lf 31339370061861) (lf 15101206729) (lf 9445881521099734106334) (lf 31339370061861))) (node (node (lf 581671) (lf 93091568025198314593337380) (lf 53332555767837) (lf 3522871)) (node (lf 12147957909) (lf 138001528610995) (lf 1108016365787725990) (lf 11543658540)) (node (lf 35736342732817) (lf 141300197695665) (lf 68727329169461) (lf 35736342732817)) (node (lf 12483657899) (lf 1744981) (lf 70926889590881) (lf 12483657899))) (node (node (lf 13490135177) (lf 1515577) (lf 1826911) (lf 3424599)) (node (lf 118208171548823) (lf 4575080794195117899804) (lf 16712016041) (lf 118208171548823)) (node (lf 123708011454623) (lf 5771952199) (lf 16712130775) (lf 123708011454623)) (node (lf 8781505959783715618958) (lf 9003002018649834291348) (lf 141304358772929) (lf 8781505959783715618958))) (node (node (lf 1417357) (lf 35737953443865) (lf 106390194929471083827036192) (lf 3457393)) (node (lf 7969822190145161576584) (lf 35738356244535) (lf 17114734831) (lf 7969822190145161576584)) (node (lf 55528894341157) (lf 1712325) (lf 9187586568371679461560) (lf 55528894341157)) (node (lf 62125695672337) (lf 1777753) (lf 3547567) (lf 62125695672337)))) (node (node (node (lf 1613973) (lf 132503030833297) (lf 119311441666201) (lf 3457321)) (node (lf 7674638256168252850312) (lf 106115288604825) (lf 6778560549) (lf 14227898452)) (node (lf 18144022470673) (lf 140200551833759) (lf 9445818463007429755056) (lf 18144022470673)) (node (lf 89464347826474012186542088) (lf 15101206673) (lf 2105473) (lf 89464347826474012186542088))) (node (node (lf 4899086345) (lf 134702859493557) (lf 68176164134940) (lf 3506497)) (node (lf 14295474325) (lf 68723839311931) (lf 62129454227497) (lf 12483182650)) (node (lf 53328528744465) (lf 9445602264933595545760) (lf 136905641074869) (lf 53328528744465)) (node (lf 90673421238057828838834188) (lf 6241820741) (lf 70926889394241) (lf 90673421238057828838834188))) (node (node (lf 1155085) (lf 35737953558569) (lf 140202833862871) (lf 3408225)) (node (lf 117659959279767) (lf 103916399599773) (lf 132506789159081) (lf 117659959279767)) (node (lf 106113677893777) (lf 99135754527527676485877828) (lf 17114783927) (lf 106113677893777)) (node (lf 62125695688749) (lf 7986733143) (lf 141304224686305) (lf 62125695688749))) (node (node (lf 25840603766799) (lf 106115288719541) (lf 8302034753247350751392) (lf 3375481)) (node (lf 12483526811) (lf 69823350956087) (lf 1974385) (lf 12483526811)) (node (lf 12148088997) (lf 1810629) (lf 140204713140411) (lf 12148088997)) (node (lf 62126769446929) (lf 66526426882121) (lf 3408145) (lf 62126769446929)))) (node (node (node (lf 188425) (lf 132504104607889) (lf 123709622493337) (lf 3440941)) (node (lf 46731190542357) (lf 7084382990303170461848) (lf 1908935) (lf 9664610320)) (node (lf 35736342749209) (lf 96716463925156082222497824) (lf 68727597867109) (lf 35736342749209)) (node (lf 8560118009301034123428) (lf 132506252353681) (lf 70927023841345) (lf 8560118009301034123428))) (node (node (lf 22541666230281) (lf 9002857885867424645268) (lf 123709890928797) (lf 3424585)) (node (lf 1237015) (lf 68723839311925) (lf 66528037642313) (lf 14362230870)) (node (lf 88521357631633) (lf 55531042054213) (lf 138554908508340) (lf 88521357631633)) (node (lf 6936768500368374268044) (lf 5704818709) (lf 70926084087873) (lf 6936768500368374268044))) (node (node (lf 2953019405) (lf 66524279136297) (lf 123160269340830) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 106115557073053) (lf 68726792429613) (lf 84628054252200188107210772)) (node (lf 123705863905425) (lf 99135754527527676485877768) (lf 113643749955258445950943288) (lf 123705863905425)) (node (lf 35737416622097) (lf 14967054551) (lf 141303956250817) (lf 35737416622097))) (node (node (lf 11678236815) (lf 106115288719529) (lf 9445746396616225063072) (lf 3473785)) (node (lf 6936696433977169445004) (lf 4648867771589467750446) (lf 111225344864161882050265136) (lf 6936696433977169445004)) (node (lf 30239724216359) (lf 1712209) (lf 114852675792889672658419772) (lf 30239724216359)) (node (lf 132503030849709) (lf 66526963769429) (lf 3522833) (lf 132503030849709)))) (node (node (node (lf 319503) (lf 102816619602099) (lf 136904298930377) (lf 3391797)) (node (lf 46182978256917) (lf 67624193450027) (lf 1958055) (lf 10469916700)) (node (lf 53330676293663) (lf 96718788228421268019740704) (lf 66528306044981) (lf 53330676293663)) (node (lf 8560118009301034107016) (lf 942167) (lf 70927023743073) (lf 8560118009301034107016))) (node (node (lf 10268844169) (lf 9076653869361651925142) (lf 16980353237) (lf 3424597)) (node (lf 47832447000599) (lf 33538661785629) (lf 16712081641) (lf 16643981426)) (node (lf 106113677910169) (lf 14295834821) (lf 66528440148023) (lf 106113677910169)) (node (lf 1433647) (lf 14564368581) (lf 141304358969569) (lf 1433647))) (node (node (lf 95118293082253) (lf 66524816023605) (lf 106390194929471084095537232) (lf 3506533)) (node (lf 6789122479188201341064) (lf 139100905971885) (lf 138554573168812) (lf 6789122479188201341064)) (node (lf 1351717) (lf 8560226109437932765320) (lf 113643749955257345633878072) (lf 1351717)) (node (lf 26941055115281) (lf 14967038103) (lf 3416479) (lf 26941055115281))) (node (node (lf 82209907429028706310520840) (lf 136901614297257) (lf 7852597349) (lf 3416479)) (node (lf 86441664234464075638292494) (lf 140200686117051) (lf 141303419363565) (lf 86441664234464075638292494)) (node (lf 11745435815) (lf 62128917192721) (lf 141304224653501) (lf 11745435815)) (node (lf 106114751783057) (lf 66526426865689) (lf 3473689) (lf 106114751783057))))))
set_option maxRecDepth 524288 in
private def p15520 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e32347c2810ff51a26342870c8cdb022c36b809087970e9420783c9867a0d6a18ec31d07420f241d2431d88f21a3a129c03f014203820ddc465079611a20cdc5bf0b150656123869104d6094c12f82690d1206ec34a839f074a02a41a086ab0d461ab4022816f0302004c0cd8195009e017403284a9098613240e586970d3e1af4359812706fa0fbc1a2802f0dc106ee1d181bb0d1e0b7e1ce86ba855b0d6400d834e83770e8c23c86b508f2147435686ab0d4603242a880a7008a05bc0c080df01ca1fe40cd81950482090c085840b0d6612a426181cb043e0b9435c83370d7a1abc2da8379037613f4331866d02d218cc1568631063906ee0b7847909a2135426986a70d8207c403382df03751a5634984790d6d1a2634d84790d111a46402869107461a541cf86be8dc31b841ab4805873a1afa401c36d06ce004a400c1fd09d2141e283836b0a191ffe0ce87fd800a065a3fdc5490ad11fe6207804701c91bae0eb806d026600bc37541bb835206ea3c6c5470f19152e2a585688f1b10442b446e9874e0e92325c64b07a9161617a85848c8f17142c446458dd20212303c3d508ce1e3432245eb823e181c233458587aa16142f586468fef1b2406d47f58b1e11a23f9c6750ca211a23eec14f0fb91fc60c886fd06ad1ee63dc83568fdf077415d832082d7081c0b5408783f6021a377c47d09f1021e038808682ef0bac0bb81d103121bbc18b46ed8dda036a3ebc2b5012a1f5a3f6c53f0fd7157423f85588fd312cc28f82630abd1f9e2bd85e90c9d1d6e3ec80d88dbf01b40414669824a10a4231465b8eb6196a32ec6690cb917f636f85fc8c0f181c08047e585d60c5a3f1c01502011f8602c80908fbf0d141aa47dd80be02423ebc22b0fae035a3edc1ff00e2023a3ecc22b0faf1c942fd41078d920372077c0ef020d1e0601f87808fab1c4c1ab46398cd218e23c7c4b30fa91bd637a80dc8cf71e3c27e45e78cf6036c2f386028fab147c2ad47c18f82036a3e9c12d01b51f4626d81bc8f9f133c02483648c03195c3004617871a185a3e6c5170aa91f2e23a836908e11f260ed806f010512061ab848106a1023e0468001011d1f1e2aa87138e2618e23e2c6fd03251f0e245857a8f831b1c0c947bf80b20222391c5f501051bd618f86ed8dda17f233ec57b0cfa0c8230fc61f045519f637a867c8cc713f424887230cc51ef630f81928eab19ec3aa83208f770d4c3dcc73b09f5187e30f867f0c15183e334860e8f6f176c23b47b589a614943d9c1930922182c391c67f0cb510f62e5843d08ed17a633f867c805317a4014468780d6040439180828bd719d434345e5805217942f546e18dc2021230bc43b08ed1836306861703611ec637781928f5f037c1e180e68f5b15743d5c3cf08cd0efe1df835e82d70a2c0b5819e8f53085c1c880908f4f1e242af47a586ce0d823d1c215033917862f085fc81571e1c05542a5854a088a3c9c05d02aa1e4a3d0c4db06e91e7e14a80e48f3b0a4c074479b88761cda3ccc52b078d1e5e26883748f2b12640ca4793811202440ff80768bbf177c26987918cb612423c7c4850abd06b626a81ac8c0f181c3c6c6850c99189634286248f170be410f823c8c2f19d430b463d8bbe18f41dd47898bce19ea3c3c4110f0b10741d24783889e11b237dc4d90df518162f286048f0301740ab838f01211dfe2af875f08d11df616d80fc8ef701741c7815b0ef3084404845f58bea195c33547778bca17d2119c23704660b2411147758e9613ea3b9c58f063d1dc633986648edf16d42af476d8c5a199e33486668ed709fc0c084c703351876342861c8ed3055413c80de8ecf169428c855e8ecb0c142c547638abe0eec3b0c6710cfe18f23afc6730ca11d762bd855f0cfa1d6e33f86708eb30b2c0d44757880e104c1d247558bce18c23a9c5b109f91d46207841b07491d3e14280e88e9b13f43a5c5e70cd91d261ae8747892e0d9239cc4d9088a1ce23a2c40b082e0e923a1c3b90abd195632b86548ce719d4339474181d20f6c06f40ab81560a3407446c78d8e183a39fc3590e7b13f439dc6370cea199239cc2e10a5a160a39bc151071e11da39ac45308e11cce109819c8e630c0c121472f85f607cc0d281c48e5b104414980e68be717cc334862c8e571a143034729882a10241d24727881a10641d240f181f203f416680f08e4b19fc30f47238c0e1a142f64721871e10cc20a847680fb01f437083568e3f054c07e471d8866104c1e3471b8836011c1b2471982de0104009471783261bbc19047158c1e1c4e33486768d9b1374366471183c602140d8870f8bde185633f86148e1b19141ea470b8a761572384c18103391c1e29f855c8e0b1574381c3d50cde1a1432247018302066a37fc17f03311bf6308863b8cae18ea32cc5e70cb11bee27385bb0a091be633485f28def130c27481fd0a111bd633f86288de70b542e885828de3064c18f86ef8c1a1bb633a862a8dd7020c23486e98be619a432946e789b2083c366418b831600640c946e581061b841a946e381061b8631b86df8cea17c236ec4c106b51b6e2f886198cea18322f1c5e30c311b660cc849f0a111b5e09e80768dab0d64369c6510da319d431b46cf8a1e124c28546cd80ce05c416f81bc8d9713740de46c98c721b1e33485fe8d8b081c0b6805b0379) (q (ReplayFast.packedGroup 6 0x14fc38187ec8ebf003c001835c855316c41dc83b30abe1d7c41d42a785520a9c0e447e381b60eb40694017802e1f8a465c5d50e4122ee1db80dc8147028c09a80e28efb0b4c45d43b5876a157a11bc2d102e208da07bc13901ed0bfe27382fe8887110c3be48c98a861582463c3cd0aad23160548417078d230e19f8360913f029c3a0458b86921112280c501094d161e1478159113d0bfe2c3858b05fe15c2413c29110cd1ff60b68205051e01143ca427784ee1ff4384473383f2209a36bc733000a1b5a41fc4c70a8e20fa040c051010123060a0889e917f14c411b42438192090a3b6c76d064122f62e1858a8e3f10ec032871e81cf22f4073472d8e5a22f600180e2917704e407e4797809e1e5a45cc139065d22de0978037010522d6228840b08dd0b8617082369137049c44d40858076021221bc437078d22ce21484649163169428d855e915f0c0413782438aa2090a043c13d010d22b60a18086915714bc1e348a985a2069a25bc4b70ea520ae10b882a86130c242c548a7826211a23bac7750c25229615981aa8e3700fc04846d982da136c36c44978e36106c19f849706b9228e10b888a9143136c44c489f882e02a407442e985d20c6a44ec5db0d9d226e15e832091330d0421983748dff07ec37f48978e52172c23b482d85c220b207bc2cd01da019407b4895842205bc3ca470984ee1c22449c4a5092e06620a2c145105d209e413817f0ff920ee1fb85b108d11b563078667107515ae22086d48acb15ac24a8564912312bc0f0888f82c6062a446c15b0bb21c82445c4d90ba21b3a39ac6c901a9171e2e387349113031407145fd810a17f406a48878426130c2834885898e150c2b441ad82c606b2441c4b506b1220616b871e83130644241818890b310fc42c487f82b21ede21987b6903704e4220881a8f571eac3f5487d817a036a43dc1df03251eb636886390ca219dc3d648798cb21e243d648778b62119a42ec85d0c2108d611b823504de088a387c70f03611f9e3f381ba90eb0184220837490e712fc27385068f47130c3d14871829a11dc07e858f05560c82432c4bf10c91ede1c687b690df11b40a3845890370b5c40d486d8a92159a052c417029a0294074486b859a15c236ac2d301f9118636a846090d3175c10982910a0e126c433c5690782158a432c5d50ad5218e394881690c31db427a4475889e170c23a40f5857a03d242fc38d0872173c32f485d8eee01ea42dc3590e26157a42cc2d90b0503d621580f490af0edc1aa46818bc219cc3a1402980d600a20a9c5db071a10ec0a9865e8c7f18fc340857a8e9b1d340c948558d0615ea3a6c74d0c25214e363819080df01bc0e980828eff108c23440d7802e035a380c2950acd0f8e380808481cb0f8c07241b785a206da3a1c74301b90ebe1fb83af076a1dfa428c5b507ee0ecc1dc84690ebe1dba36dc6db032119d61a484070ce9213e04b884710250f8626283e08ee31dc42ab420d89b60834367484d8abe212e38a819288bb11742af484989ae190a423c63d0bf52116021844490870ffc409484189ce129a41fc7290f411c3e387807a85fb12fc17e483d8712130437d44458e4e1314222483b8326122427e4813812e03723d0c2910bb215a2034c0690f411cde1c78736901f174c1c682131013136440447a584d21dba222c7a50889201614487408f2316a42af4633898e18ca36ec2ab0af51a1601083528cff0e4c2ea84cb0a09045608a80828ceb0e4c36e44918922186c0d8405f80be0b740de46618b66157a32fc81308ed195e260839506bd18ce14a878c87c31c9c1ad43d987b20f841b044918c661242325c6570c950eee32b83ba8c7f19d431f46498cfe1e42014c6850051124633084908c87197c24843d58c920f521ddc6430775190632083ba8c7f18fc1dd46e3802e1b8a375c37b0dd514861ff85209003102c4074177849e05da39bc1510e6d0b2e0f982ca8fbb0e3440242538292094a3edc20b0fb91e2e26188008ef7050c3ed476184de1e2a2b6c0410ef51446288856c8e3b0cec38e471b867e1c6a32ec3bb0922197432045218a42099441d87610abd1916322846887c70f6c1f183609077148404c83ba907318dc1ac47238e4613f23f9c65d092118de3f986368f2b1e540cf4837804e064241ac17b04920642419c17b04ae0642383c2570e0d20c602e87a8905f0e3c02e8090905b02b407e482b8bae1432414c02501b1209e0fc819d82fe0672165c2cb034a06da412c2d706d606f237ec1930dfa0d6232dc4d309f9157632d849087a7036c1e9855c9047112423348218b9214da380c015010109c61388700903f1144386481d880e0e1c222481b80d203f230bc5d50c2d152e13f854a9033019c0b68012902f10e43c14445867a0d9216dc2db088a03f240ac0b901b51cde21d873710270f5c23948118322009c1ab423f829a185a10fc21f047d203e0ac80e307be1f2a406c06b01051d660dc87590379202e041801d01b52026261850e900f0dec1ab4805887213641ba47fb887604ec23947f98a720f92371c025003a1b8c1ab470d887604ec23742fd8bae143a077c451028e1c3408482fd01dd1ece14985d7097e15a2386c407070e10ec228846e8daf130c10981968d6f1ca42b446b580c210ec0a880fc8d2b12cc3d942f986020be40d446918526) (ReplayFast.packedGroup 6 0x2426018890903211b6e018806d03a61b6c45b49118c22184c30087890e85243e0bc81d10321227e0aa803f050a227a486c0a7051a1d02402c0a71009239620882810192038a406c11b1019002607080090111149e04c88e4854b0be415240b98a4e02643204029805602e4014490b825611a2069c09501a5205608c881492131bbc30849078dde19e246cc0430716022a221c0af029e110a404c61910111cee39d83528edb1db427e47f1806a1fc21a7c3e9069d10de057843691ab167c4114807868a201a429c17910a621f2221c059088517ce2f98320917f07a442987d290a30fe409885f10bee178432c80dd0766229a3f6c03310f91cc642883b08197032c39847bb88160e1c19e8349008e0d723dcc183048519fe2ea87ec880f0e3c203834910dd185e0a686168af31eec1d487b8881313242bc43dd881210e42e5846d07ba1ada19ac15b04160cd220fc4c5083e0e1c2ea85690936128433f837111b100f60b28261007922f603382d8807b00f445e4503886623ac46a85030f011f4612d81928f4f12d437e472d827e031c39642338a5e08ca265c44109951c2616887d08d0305bc11944cb85a623f224fc14f06691016265849f110d0ec620280dd0d02180c1d887a68de7084438445318a621bca16ac0b305a9228e1c888a28daf132439944cb89861b5a16ac2d5117d106619d83890832132c1ad4365898a0e2c20c8364910b095c2f547ed897e151c35b47758eea06422f3c2590fd902fe1f980bf04b2179c3f645bf8b7e221246ac39711a924162d883f70abd20c60aa803f1061197621284d30cb9240621c85d3071e2402481c2d30e3d24060ad865e90f71c9c26288c282c3058443d48ff8faa156a46ec51711b903f6030814901f923f603280fc8f4b12cc3d247f980821fe2129c0c704a51e0e10388a08a1f019c10788b4899b0e1c3c1420989b60824266838d0baa143a478c33d069223c2206c40d06920e241e448fb82e2029c40148f9899207c247bc42b0c7923d60f583210daa18b23ccc43f0f3123ce2568358833f0e240cf44458692012422248f1870e2362467c38b119d23be219838f11a922f61f8885a903b102c21d814d014211bc1ef80e08ceb0cf433a46ed89ae19222bcc049103911d6205839702ae11d2288c6ed06410a7e2bc829f0a211f3e3ab87ce899f133c45e423f8e8a08fa476c33b08360f1a475c39100ba0dd2474c4c30df523560ab874508ed1b2e10586ca90170fec19b880a8f8b00f4130833702ca12d43e288d491cf091c19a48d5807a220a412c3df01cd1e1e01f87868b0f173429585868cb716ac32d47db8e5210cc1e3478785261e1c054815501d11d3e053874e8f2700fc3c9471981660d0402e87188fb302643ec80dc8d9720943ed42d985b21b2a45ac3910e3521c60508870915f145c1e646d984121b62455c2151143010404848958e5221fe05988aa8b8f0e342e345f38be601ea1b2c04306c921e61f4837908cd1ce62e4873890df0cf4021835c886b10d444b47e5839a1f923a4c4130e9102160ef808490b712d43e284808ebb145c3ae47b78b321eda3a1c3ff0e852166131886e81cb0114072469582ca1a52154c3f705511bbe01586ee8e070fcc38146d989861b6236ac4af0da91f5e1f588788e27048c3eb45eb87f61c4a0cfc049033d113622685ea8e5b10443964785871e1e12423c2f311a9045601581148f1f098c3c7430f88a60c3a25bc379096d20be0c188ae8f670a0c44a41ad83c206b22e3c0671141161e26e88588a27050445a4087808a161a025c04b010d051e0a385c6882f105c43f4497808e125a10ec513043907260c184ed03911e160a8843b041e01a4003882e8ebb12c426b875c8e2712c419b851d10b51a461fd855f0e260ab2047c391011d0c961c6832485eb150417a823a8c531a443c287b28c0b099c0e88188836f05c40db43b9908e037207ac12b0b5e10ac15e862f0c5218142f480f5077215ea13bc18104ed1a0623486810ca11fe6057805900251ef62cd853d0ab1067e2618509093a127c1af8011033103960cf8011001a03920f8c17f03e206622abc55f0aae0f9c3fc42298f7a08a234ac51f0d29239613080dc86170c2c1104691897e175c34842ff8b8a0bfa43bc3eb10ed238e0fb850891c31b4c24048df8b921e2a46ec4b30ab5236e33b863906a92366262841f06b5235e2638295033d21563f9885491ab168c08f831e918f12f42ad47e98a3e12cc13188c70fd1234e0af818e91a300ac09783ed10f91eb63d68356906f00ec0c843d58c720f523b9c2e50ee5045603581149013006c41b45bb872216ec40448cf899222f6026835e90e700ac3e943cd8aae0f342af486f8fd2059442547718ee213f2432c29302b21084071408183ce0202420c54d1081202e258835883ab05e40ea81908ddf18043bb880a861f0c3c45e44fb8dde13ea3dbc4ab0a761c123acc37d005e0d5a286c16d040a1d62192c5db097e1ca428688650ad20a1c3db83a30a6e10e44458325112d1ede39485db074a10cc3db846d064a051c439845890cb1ca42ed849b0a86151c28283a506e621bc3db450d8e5212fc2ed856110ca126c2868547064a1edc1d248cd81da15c22f5c5a305e617aa275c5bd09d6141a422c34910890d863a8804706c1143624a850c907709ac330470384b2))) (q (ReplayFast.packedGroup 6 0x1c2e2ce870a924f076c272467b895618e436886770cca19ea492c38f01111c361f5870c87ab0d141f483d5122924860168848922b0d14017848091ef00d40bc81650319224e25781650e9921262598165113a1c543c747f3896605943f4871503151b2636487498066120223bc38d0baa11da19dc33b070e1d223d5c29501d11d8e0f4826707e22452302c1790c091c3632c87890f550cfe19f80430e911c063f986770edd097e28f825e869f0d14256834e8d4b1dec354460d91220784306466182ce1922210c4210e01187e01a860b0c6a06da2bcc09b11ed128e28e866088f7026c115432782ca2272173c16310910b7e13681d4824f0e3444540a187f61d8a004c2df0216102c22887cb018e039c17383270f760e7435986b107ca00241c6838f0141002616f839d0f761acc0858451018e0f94351803508161f2c07382e7064e1ac40e5824708de1c3421c869f0d82049c29182bd0d2e00fc00480e100e2024c05386a90d5605e40b2861f03110f9619b840b01ce091c3e5858f073a0114402829501c21aac35f80930a520fec25887630d22108c1bb846e85cf042c20584510f961e0417385db071a1c341ce86970d62049c34f42e78216102c22880c70f02039c12387cb0f760b9c16f858f073a1a5c35986bd0d6200bc1be85eb0bb21afa173c10b0816114406382e70f020282173c04501c2003444983e5092a128c0cc40a182161eec1ce8921024e028423d40ed897615e2050c39d014207bc0f486a48143102c06380e7048e11443e5858f073a1acc34f86bd0d4600bc1be85eb0876028403286d50d7e23f407c862d05020aac07683190d5a0b9c3574921873a1a5a48dc547098e129a486c16d03e117ce1be85f28613153418440d38242034a27cc37f07f204bc27c866b0c0219543bb801d076611a2479c2910e65232605d802b04b2036a005c00b00020d7a00ec02b003a035245fc751008e02840a580e8902b09b440a40e5851e039206fc28f008a037a44ec17b123515160ab890c83371514227819a85e30a3438b424187f2229a0e1c2f10385032606481830482090a0dbc019031d04de09b87e080b7016c0db4019804e00641aa47bf89620cdc156474184d6035a38bc03f014205243a04641884619021dfc03f02921efa004c03f0011013602684c90de50d8e1df836284d316d425982690e2d158e13a856287a7184430986010f120f4a376c5170dd921b629784bf10d91ec6223846c893707743d887ee882b0e342ea849b082922262d78668909716a428b84b310960f32298c4d9087e14c234cc133025e1a62437c4e90402141a2efc5230bbd21a630a88a49043151c1d184110f1a20842b343cb89820e241e5465f871a176c32f85b88d3b0fdc1fc869c90b3158424dc49b0a09201e0e886a70d52136c47147cf898621a22dcc38d1139117e2dc88c8886310c422f430b8a3e20ea120c30b0481190e26985250c851976291865c806f00dc45f46db82f21b6a2ddc2150b7517ce19b88f2875f078c2f940d7812e035a01cc039075d1f161f488068e2712cc42c40e5881e03922f3c3fd0f89140e12e8712880312ac49043b188020ec2265c3f30bcd02c605884ca881b0d042814397897e10321c9c3930f9d01661cb8058900b0114402478380b61e0a1b2c33b06c9185e2108616899f0e2c4374395872a133a0e4c30d03911ece02087b28ecf12ac3b3410787fa041c47946cb86e20dac1f0406180c21b2a3b3c4d30aba1d9a1dcc3f907711f9617186b484bf097c2d983cc8f6b12bc3da422984b607ac114406380c6082c16c47af8502222220ac5d5082a15823c8c2b30fc9146e28d879082ab05543d7469584c61a523e8c1eb0fa10a96152832a8f8312d41f887c090db09d443649238a5e105414385d90ac9248628e89048e6312cc39848f387fa23ca48fc4d10c9122ce2d588b291c713a447144cd88721d5c26643b9824a109c1dc43358bb20cd2457c5a9115d127e169849e8ad701840a780b10ad522a61bc86b885f70c0417d8222866b0b4419a42c9859222a2154c26d055124761ff883a923709240c74919873a0fec1fe869c897b042c42f43b1826607a41348918875f09b409784bd06f60ec41d983ae923312f441c48b580ba22d2322c0510c890a8e1518570855316c415448b985a622e248bc05d0716010c0484915825a1d0a481c04f00f5204e056890281af204c09180d68cbf0dcc32f401d803a020a489c2651161209e2e0882691b704a4042c051010922ee02e803f027a0e4410180908be7049c2f948b78b661af21dac26b0769215e0ab871a807707b41be803b00fd1cc6135873086a319442f083fd006622ec1a8483986f61d0a408c91103211fc6377866a81bb00c40c886110c02244c06e477584ce214445b43af87ea0ebc41c4743806a1d0c2f880830042007c3f84743806a1b4430c88108be70ae402885f28af315e401387748dd71b2437140dd87fa180431d885701b90ede21286ea85530aa41d843b587fe0edc2ff86030c720ed21dbc3ff01ba1d0c1db88da8e6316d40988730876b1e241da8354901320242f8415d81da05723fac6530fe90b8605682e08dc700bc37180da8f23169c2af45198a321e421a8c3fd00660d4202cc05902a222aa409c12310250d4632986510c7217841a88913804a1f8a199c1cb0665) (q (ReplayFast.packedGroup 6 0x1a5c47684ab0b6221dc03585150ca6194432686f90ce61cac0408555020203fc353853b0a7e03ac40c82f70d4600b43e44015847e11e41d0844b0182003435f80150d7a20c434b83d50a7214ec29f86c30d5a17142738764802b0d14258844b01820fac2d888770c0e194c326853b0c72199c395834f0902121c00b84b709e60704272400d863a02a411f834108f210743cc80ab0d1604d41d086c100fa003435e84ad027a033c35c844b0b560054358878701e21a5c34f802f023a1f1436988b2802b0fa422584ad01820d1408f88790ca618e4333848109fa13cc00a81d9089a1392067c13d047e04d423c831d0746003435e84ad00fa02a41a0841d0f321b04055868b077e1a5c017806b019e1ac408d814a819f05642ec829310ca1f2c06784590a921a3c182849909260a8a0a5c1ef0b5a1c8a09ec23f08f20c7400686bd026a0de41be86b9077e1a5a006c07d047e0c741d1847901520d0420e87990d820e8409a80ab0d1604f40a586b908960fa41bd8697007e1e1c006809105021ac4351869f021616bc25a803508520af423186530c9e18e42f487c30fbd052e09e84ef00fa08fc18e847901520d0420e87990d8204d4055868b08b610cc44a83250b8e185c1c284770d561ac4353869f005e01ac08582b703c601440b3870e827b01f411f831d08f202a41a0841d0f321b0409a814b0d7210cc1df8895064a171c30b84770d2e1aac35886a7027a1a7a0a5c0ab0d160c7420e80a9047e0e8c23c814b02160474140803f0d2d052e11f831d08f20e8409a83e901561a2c22580c101520d0420e87990d82052c34b83d5122a14e431c86290ca61ac42d78466829708fc18e8479074204d41f480ab0d16112c1a280a9068210743cc86c10f0e003404886b10d461a7c2d7803508522384232407d847e0c7409a847907420d140548341083a1e6436080ab0d16134423e848709a6135c35e86a7097e171c0a386b90d2e112c08e83e9005e01ac1bd807d08c210a402b414780ce00fc1c8820f11c619b209ec10b005e0adc02881670e2104d6055831d015208fc1d18341083a1e6423c83a10d821acc24b83c506ca011c262833906ee0e1c1b488030d7a230c14086b911da21fc0af85ab09a61294250849d0216145435581350d62052c34f842905861f9a09ac23f063a0e8c23c80a9068210743cc86c10d7a134c35c85ab0156115c0398697062607bc33184af0d460a5440c879f0ffe15a4067821b0bba072418681a70b1a0a9c11e40ab847e0c7423c813d01561acc1b2869681570c74054841d047e0d043cc813d028e04d420684790d821acc3518497078a011c0f4802d06ee1af405584d311de1aaa09ac31d015208fc23c810b028204d41d086c10d721acc34f85af092e0f1421482bd06ee0da435e88ed09a614543f34147827a08fc23c8147027e1ac20a3c31d083a02a411f84790d661ac4023879c827b0c7420e80a9047e11e40a3824907d204f434b802f06f6245431d861103761ac4149813f01d21ebc20680050d5a1a8c11984b5064e1aaa0ddc14704920fa411f831d08f204f434b837b122a1b442f886390ca600bc0548341083a1e6436085af0266170c0dd846710461aa42118429088e1b0c34f8543062213b4032813501f223342c6413d847e0c7423c80a9068210743cc86c1028e00fc3c3805d027a02ac00986b1081a1aac0af81730d46143c25a80350d7a0de40f584d3119d092611f84790741051e18e80a9047e0d0420e879908f21b0435c8433077e050444a84770d2e1ebc20686ab0d7a00bc35686a302ca0924256837d03da134c3a688cf0b261ac40a386c2881b01143d543bf871e0efa087c10f01050a06070828101d10efe1a080a9007e01742068781002622640da83be8973150422485950b090e7e2d482bb0a2108fe18e823f073e1aea16fc4b900620b7a36fc5d711e117062a185c110cd1a4e01786de8b8704cc20144cf87de1eb2237c21304ed100e03681d7010508fe1d18692845f131c479414d8c02100a081c043099e0e2c3a340a388660d044628745071a02a41d18065029a23f407c823f0fba11bc2e1853508b2040c11780a280170e24260850506ea12740054859898609da1e2c389092d0dce1e283bd06e621622b1c52f0ac523c62a4827b10cd0a8e2c4832f054608f2413c049067520862a18826897712ec0f0873e880700cc20180da8d4301b401581db06fe020a1afc33d06bd197e2e6852d0ac9091647883a482b7056c32f422183060c042a88245105e0882047c08f0d1b01c434543cb874a0d241e544558986011414a88d702de2082184c4e708aa1714184468b924a1a341d186a108f20e743454925873e1a82346c68d08f21a820cec1fd03390a0614080ce8a9b0a5433f400d842a130c022829511ae1e8c006816f0302208406783a5083a1e7a1adc077124902460328391012103c6054814b0882019407842ff8a9a0d241c484c105fe0f5c1ad42ff907a0bfa483c3d3112123be2578165119f096c2d6874c8f5321141b283a48cc31354330432980ba084402083910f52130c04580770f160ca4399457d867a0d24467426b83de09ac09683ff120e24721dfc34100ba23bc1c78433113223142be84de812300fc0a483bf0122080c03b47518ea20d24267447b856a0594294847a925312d412d81650df9) (ReplayFast.packedGroup 6 0x1a6c1f980bd068200c425980870e1622bc36186c1087e136441e88eb0d661a5c3b1812d0fa600dc0f483770bfe007c1ba86f91205021e11f8479001a092434d8031017a19dc33c860f0c0218143e980db0d521a5c08581170406023a042c23f08f20034124869b07e602f404286a30966021c2c785db0ba2171435c86c10d86145c29d8449079a1c1433b80270c1e0222043c23f08f2092418e83a3010a1a8c259800d0d360fcc04386ad01220254355853104de1b0428b88dd079a14e429d85a70d861ae427383050b120c3c2b880cd043d025611f8479001a0c74124869b07e6021435184b3010e1ab4048803109de05943c7853907a214ec36184e7060a162404a85ff0c1e18e40c981cb0a0e1304359874906ee222c10686c10d4e146c0b08384812b092411f8479001a0c7434d80bd01b603640858093012a1a7c220806505b621ac47e4091847e11e400682490d3600c405e86770cf2183c31c860101b60364085808902ea009c0bc86a9040213a418081c510de0cc426082c90d661aac3a4809506ee1a7c10682cd034d022611f8479001a1a6c018818f0312057c0b1816503961a9c35580670e11021e259803107e602f423c853f02f6212435585310d82237433b86790cde183c30086251066063c06d823b0396058c08582e50d4e0b441984085847e11e4006831d04921a6c1f980bd0682130c23786ad0a7e0214443878b080a139c35482830d8605f435582f50a3e189c3c484cb0f7a164435c880f0d8102161f980bd08f2163c2ed85c50fd61ae436186790892180432588d106860d1434b83950d65020e33386390df212b41be808309fa0084243835280fb07942d982b30eaa0c2a025c653002f18e43a44015815e0d0402e8013088203e447e838f028a226404481b309be04142bf87fa801b003418e80a9047e0d0423c83a10d7e00540ca804b0d660ce424b83c5008e106c00b837707160da440186bd078e1ae434b815f095616cc0f785150266198c3eb84d50c261a9c0c588190d45012e006823f063a00540ca84790d7e0e8405480d1068212c41f7807d0d7216d40408697007e0174009815f010a00d4351871910321aac353851f05661dbc33886730e4a18ac115809d02560c8418d81e5039a1af435484c300960674345827d05da1ab2042c23f063a11e41d0800d0d7e00540ca84b100fa1ae4040869700ba16d41f78345068202141bb83790d7a021c34f809106ea136c26c86a70d820ae4214875c81230fbc2588479084610fc3608517115e0af433b86710c7217a43ef84870af5021e043823f08f20c7403e86b90742003435f8015032a0d1404283790d7a0ddc05483410962020434b803f00ba004c0af84410292024407e813711560aac0e582690d45021e11f8479063a01f435c83a1001a1afc00a8195068a02141bc86bd06ee02a41a084b101021a5c01f805d0026057c085812b0e3622ac287869f03961a8c0b98441109620b436040858b6a0fbc25884cf06ae04ac31c86530cee1fac45783cf086102062da8345026600bc1bd84ce80fb08fc23c800d063a1afc1d083ef068a12c400a819506821d1421983bf118a1a5c28a802f00fa1a8c042828904fa1aac29a86ad0a7e030c040855b06ee0df433c86bd0c96173c3d84085847e0c7423c83bf0d2e0054054834100fa1a8c02288190d4e078c0178745001a1afc1d083ef068a12c40ca88c101d20294345810b0d3e01ac1d780510b6616a42ce86e10d7a1b04361837711d101f611f831d08f20efc34b802f068210cc46285150e8a003435f84b1002a06541d080a903d201f43458141010a1ab406280e701c209cc00086ab0a6a1fcc3ee88b6810b0fbc29f88330e2a231a03ec015047e0c7423c83bf0d2e07a4017800d0d7e0e841f784b1032a01ac08d874306fa1af405185c70d3e1a9c028885d111d005611f8479001a0c7435f83a101521ac400a8745077e105c0ac80870d2e1af435184ab005a07b400b86b3068a0fbc3ac837d0da218ec2f8861110661ab413c80e3018a1a2c078806b021e1a7a00bc387092d005611f8479063a1ac400686bf074202a435c83eb002a04fc00b86b3092e011c20d838b0e9e038407486970d56031414786ad0d4614fc4904017802e04fc11f8479001a0c7435f83a107d602a4258834500fa1a5c01787c50c721b4433b85f1010a1ab413c80c50606039c06f83c10d4602ac35582630fd2059442d858f066502ae11f831d08f202c411b869f11b61a9a042c23f063a11e41d0800d0d7e12c401787c50da217c431c8677068a005c1f580a9047214fc04086ab050a02c434f81290156145411b86810d4e021435140ab847e11e41d0853f068a12c41f588ff0aaa095c2c785b10d46101435e40818962147c12688fe80fb08fc23c800d063a1afc2588017027e0e841f5803f1062017435e85b100fa0314356853f01021a8c3fe8719115a1a9c35586a909aa147c12681cf0ee102061a280350faa1c1a03ec03f047e11e4006831d0d7e0e8405481550ed2037c14286ad0d461aac29f80351091005e11f831d08f20ddc24b86b306f20dec35e88310d2d005611f8479063a0e8c35c86b10d1603c422b869f002a0ddc24b87930d660dec34b4015822608fc18e84790742112c060800d0d7e0fac35880a9068200543598497078a011c1c583690d7a)))) (q (q (ReplayFast.packedGroup 6 0x78c15d84d70a4a059c2ff85fb0bc2144428185e30bd218ac2cb842d114a0a7c18b4013800208fc18e824908f2003434d80790f521acc1a283f100261af400d86c1002a1ae41c288cb0e92042c31c85ff0fd9006e1a0843f09b223aa00ac249047e11e418e83a300021ea4359800d0d360fc400986bd002a1ac409887ed0bc218ac30186590bf20e4425f8345069602f41a085af003616f4361844911121a24231869f0a721504211806910ea1ab435384ff0fde129c0c086a28037092411f8479063a00043d486b3001a1a6c1f887ed0bc218ac00986bd002a1ac41c884bf006602f41a0837311d6136c35387ef05761a8c288878b039a1aa200ac23f063a0e4425f824908f2003434d87a90d660fc41a280bd11460c942eb882b0d821ae443788f109c2139c35486ad09721b0a009c23f08f2003418e82490d3600043d486b300660fc402e80bd068212b400a815f091a122424787df0c6a18e42f485ff10fa0364049801b00261ac4020888d0d461ae40b28125013d005611f824908f20c7400087a90d6612b4006869b00660fc402e80bd0682005428a848b0fbe18e431d85ff10fa036408580930fb61ae409881250d621a7c04f82db0c861b0200ac23f08f2003418e82490d3600043d486b300660fc405e8341002a17fc43e80d90126013426984d50d821a9c29585870fb61ac409886b8809b08fc23c800d063a092434d80010f521acc01980bd07e200542ff80d9012621f408586830c4212b41a2805d00f2006c358888d0d72046409283790d161a7c029809f06ae03dc40d844105b623f431a86af0d4e1b041558615035e16ac11382a10aed006e085831d0262048c35c869f085a0e3c39084350d6a163c36e86c0802b08fc1248479063a1ea435984ad09de003434d803307e20d1402e80bd0682183c31c874906ee0de435c8433112a223444c87290d561ac43e885030d461a7c3fc816d02a210f426f4001849208fc23c800d0d3602f435f83f301021af425580010d2e005400d834500661fb42ff86030c721e243a487df06f2123c24586b910760f3435884f10ada1f04351401b847e0c74124847900021a5c02e86bf01021af4255800d0d360fcc1a086b30672040c021838b077a0f0c009837502be134400d86a709ba05c436086ab0a2e1574458401b849208fc23c831d01021af435f80010d2e0e2c19f86b90b620054255800d0d360fcc00d86b100fa1aac38c86a30062241a00dc249047e11e418e80810d7a1afc000869707160cfc35c85b1002a003434d80bd010a050c345844b00e2013400d80310e061a8c35684c904ed013625583f308f202fc1e986ad112201343514071802a08fc124847900021a5c35f80810d7a12ac006869b07e6072c1088070810b08fc124847900021a5c1c58043002a017435f80810d7a12ac006869b07e6245c3bc81cb00e307fc35186a90062214a00ac23f063a11e4000869700ba0204006869b0682042c00a86b30206010c1c5833f122e0ef41e1801306ea1ae40da8131024a137c35884430d3d005611f847904920c7435f80810d7a12ac006869b07e602f41a28033002a024c05980af01b21aac34f860302461e2435888b1010a1b0200ac249068a042c11f831d08f2000434b805d01021af4006869b00e210fc04286b10262048c08b86b90d3e014c345838f113220b43f288fd002a134435586a7055601040b3860d0d45021618e823f087e042c124847900021a5c04086bd001a1a6c35f83f3017a110c34f8125021a1ae4345838f0ba611cc22384530f6e1b0a038c23f08f2003418e82490d3600cc1a2810b00021a5c02e86bf01021af425583f30d82145c2d283cd0cee183c31c87490fbe0ddc1bc848f0d7210cc44c84df0f061a8c16f884d0d52072c0f5808d0d6201c4440868b021a1a7a000c23f08f2092435f80810d7a12ac006869b07e602f401580850d62000435983450eb218e42ff867710fa036408581210126027c34f88b100ca0b6c3604001847e11e418e80850d62003434d83410002042c09781210d721a7c20980af00ca02c416d8535086d000611f8479001a0c74124869b00561afc04086bd09560fcc05e834101b617fc301860f0f12021c35c8433104e0cec1c384130d460004001889911220f1c353851509ba157c2d286c0810f16c41bf870c810b08fc23c800d063a092434d802b0d7e020435e84ab07e602f42d9812d03de21cc2ff86030cce020c3c486b304be20ec3558515090a02cc38e84fd06fe1ae2040c23f08f2003418e82490d361afc1f980bd0682021435880870d46130c040847f09621acc1c9838900921ae436c81310b6a1a9c044802b11a2078c301839f0f121b042ac86fb0a761b0a044c23f08f20c7412486bf010212c43598389010e1a8c02486d90d4e0214358834107261ae42da800d0d3604c42618363094a120c23e847f09de0fcc05e869707061c643d1870d0d560a64311861b0c62140c159823900a6089c18d821d053a06ba040c23f08f2092418e80870d460214358800d0d360fcc05e80810cf219c430088730d2e01741c882150e32010445086ab0db2042c28f86a70fda059c3598339123e067a040c23f08f2092404386a3010a1ac4006869b07e61c2c45786c30d8223a42dd883d071a1a5c35980810d71021e11f847904920c7404286b1001a) (q (ReplayFast.packedGroup 6 0x1241af408988f2000435e85b7074e0e941bb8367010e022435384d5011a1acc1a4844509920e2c1b086bf0d2e1a6c28e84ab04d5023619b84ad07ea1cf4156408986da0d9c1b5845b08f2000435e83a7074a05b404486bf098e11141cc80410d8a081c0b5881911ae07c40dc80b5059e06a2044c16d0b6e021c1b3837700020e9c1d2831308f2154c28e83f709560654482867b0cee1efc37c86b306921324024838b06c207c434b869b0d321a84354408786ce0dac1bb800108f2072c0f781e503b21a5c35386a900820e2c362816d10321acc0f88795045a0cdc25684c7048e1aac35f85290d2102162cf84e48107061c2ef40818c92187a03ec3050a9e191a038c1d30d2501a608d868a809b00fc2a2404b82a21f8201ec1571009005e1fa8882802b14743d2400d8a9e1d92005c1810f45000611f8479063a003434d8001002a1af40058697002e00f435184c70e321afc13286aa807b08fc18e801709321254254824908f2005435e800b0d2e0004123800d0d36099c136826104aa1ac435f86ab0d5a22343d480b30ad614bc3b086b90d661a7c11b86af07da0de41a281250d4e0ac43a484d502c6078431a86390da2185432986650356235427b81a309c9005e11f831d049211e400a86bd00161a5c0008247001a1a6c00b86a304ce09b413082550d621afc35586ad111a170447887a90ad61ae4361858f0b9a1acc34f83ed06f211243608345009619a200bc23f063a11e400a86bd00161a5c000800d0d361c6402086ab04ba092c35886f30d590056000823f08f2003418e869b002a005c351803d032a1afc358825908de1ab201ec23f08f20c741d1800d0d36000400a80170d46091c3e786b104ba094435586ad02de15242b1886d03021c9c0cb834b0a01005e133826d04aa1ac435f86df0d590056000823f08f2003434d84bf0986004e35f826d0d45002e0008247047e0c741248479001a1a6c00581950d7e1ac41f9826d04ca12ac35186ab02de0b5436085a509a6004c26486b3068a0df43a486390da219dc33287cd09fa13cc29d8926802708fc18e847904920004123800b032a1ac4006869b0d7e0994355826d0d4605bc16a86c109a6169412c86ad09560fcc13b827103960124359834506fa1cf43a4400b800208fc23c800d063a1a6c1a0800b08661ca444a86ab04ba098412586b10d461ab426385490f41002e277823f08f2003418e82490d3600ac00080bd06821ae41f6812f06fe002c3598727098a004c36188d50ca6194437c85e10d4203543548093002e1e6400a4017800208fc23c800d063a1a6c2a484a10d5a21ec12a80490d45005611f8479063a003434d80010026091c2b485670bba14bc39986ab04c21a8a009c2470a8617042b386b10a5e0974355400b88f21ae41bf812f07da13bc0158079069a0d142568749073218e436886530be2199446a86a109ca002c36084d30b5613ca005c43f007a1b843cb84f6800308fc23c800d063a092434d800100261a5c00a86c10a56002c35e80170d720fb41bf88d1009a17fc2628639122a1aca00bc249047e11e418e800b0d7a000400a86c10a5610fc006869b00261a5c01580bd06821ca444a87db086e1aac001869f0676034c35985ff068a0fc41be8016809b11e41f6812f06fe23442ff86030c72196448a88d50d661b0c393845e80170c74000823f08f2092400a86c10a5610fc0098697001a1a6c1a084bf09b2172420a800b0d721acc1f488d1068a0dec364403d83de079c35885870d4d005611f847900261a5c00080150d7a01a4358803d03da076c351822f0d5100f611f847904920c7403486b1002a1af426980130d2e0004006869b009a01c435c89230d5601f41a2837d122a12b401e86d10d461994263882109fa164c361407d847e0c7423c8249000201a4358800d0d36004c34b80150d7a013403886b912461aac01586b30672209c00d86a280e304bc1bf88d10b561bbc2ff86030cd61be432c84fb0d4223542724069849208fc23c831d002a1af4006869b00261a5c0158001017a0d0409681ef0b5a013443985110bfe0adc15e80830d561a7c35980b30a5e110439383c6809b092411f8479063a005435e800d0d36004c34b802b00020d041f883ed0d660ce435c88270866225435186ab003705943da4015847e11e4006831d0746092434d80130d2e00ac000834109de12fc00a83e707e20fb435983810d72107c20c8389104e10cc19285c7112a175424e85050d4611dc35886a70d560a5c236850709a207a408582bb02c6086438880510d3e04ec345807308b220340e485ef034221a200ac23f063a092423c80130d2e003434d801508b604bc46885ff0bc2183c315804d00361ac4038889b00d2110434f4071847e11e412480130d2e003434d88d10bfe183c00d86b10c0619640978001097e072c0f181d70d4e1aa426d84eb11c61b0c1bb882280d308fc23c8249063a1ac4006869b00261a5c01580bd1136144434f82ab055e02bc03288fd01f60574357401b847e000418e84bf08f2003434d80130d2e00ac2eb801a809b092411f831d08f2004c34b800d0d3623442ff860f000212fc015858f0b5e1ac400dc7cf10de1a8c354817903a6062200ac23f08f2003418e82490d36004c34b802b000202f41a086b908660c942e388950d621a9c355812d10e6) (ReplayFast.packedGroup 6 0xddc494401d801e104400384bf0a8e000423c83a707961acc25a803507ea0cdc00e869706f61d0c00b82470c721fd42b4401d800e12fc0008479074e0f2c35984b5066e0e4400886c10a4616bc42a84d109ae051c3534011801e104400384bf000211e41d383cb0d6612d401a84d90df6172428286c300221a3c27485a30d5a1aa417586f0801f1ba40004007800211e435e80070d4612bc0f5800f0d7216dc00f86b3066e00d41fa8379011a005c494801d0912134c26a86390d561bf436086a70ca6091c296817101260b8434f401f80020e9c1d28479003e00b401886970ea21a6a00fc33d00020e9c1d2834908f2003c35c85b703d612bc18980210b1621141f080470d2e0ddc34d869907f2099c3ba801f121100860008479001e1ae42db81eb095e1afc0ca851d07ee100442686770ce612240b1860f0cce1b5431586a703aa13d41bf80670d52139434b81f5108e1a3446c400f83d612bc00083a7074a11e400786bf032a14742d9801b0d661eec203869b0d2e0ffc48e8031025a19e44088601004621ca00dc51d066e00d41fd855f0cee183c31c80190311003e0f584af00020e9c1d28479048a1acc19b8035001e1b04269801b0d56013434b8021025a046c34d80090d1501360008479074e091435983370e520e940438089009a1a6a00dc1eb04b6006a044c03507fa099c06e80230fee0062043c38f00020e9c1d28479007a1a6c09181170d3e207c345403d871e00041d383a508f200fc004881d0d16044434f40218b5a0df40a584fd00421cea007c00108f20e9c12286b3006a0cdc39481eb095e0e9421c85cb001e0ddc1b5838f0d2e004401e874307fa0eb41d5869b010e1684361844f08e20504345806b101a202437240878e52172c008803503d612bc00083a7074a11e407686d509c218b447a831f05560b942c08583033615cc29686c305361aac1778165043a08a201ec10b023611c4228868a802311e4123825b0aca14b4355400f8b9610e40008479074e09143598035066e1ca40f584af074a225c236810b088e113c22886c30d161684179800f0d2e0df40358687004a1b92007c10b006a00041d383a508f21cdc0ab869f0d360ff404b82670de9001e23c80010d7a0e9c1d2800f0d72001c1bb80110b1e16cc2d685a10d7e1b0443186c28023000423c86b9000e0ddc1d383a508121acc1be8697002201042568337010e1afc28e83fb094619dc33c86710c72180404486c10ece00f4355857902ce1a7c3538207009500f60008479074e0e9420486b307f60cdc0c28225007a05a434d82bb00661d741aa83b3105102260008479074e0e9435c84090d660fec02e83370aea10e4044869b0e821a7c21781510a4220b4355408980ba01043c081570a2607ec1ad4087800e0ddc0008479074e0e9420486b306fa1a5c00880410e52131c044808708720f742e58897052a0a2c13f879b02161a6c35586ad0d3e0ff401980bb0a060ad4288815f0129021e26380890e5200041d383a50a8e11e420486b3066e1b0426980870d5614dc15b84210ace1a6c13f83fd00660264356863f017610ac3ad869f02ce05443c186a6810f134c26387290082000423c83a7074a102435984ad02de0a2c0b58271012a1e542df86a70d5a07ec36182bb05de1aa418c84e310c100460208001074e0e9423c8247032a151c39484c70ace0f7429b816f007a09c434d82510d59001e0008479074e0e9420486b3095a0cdc00e85470e52131c0448007048e1adc2b3858f0b961b0429b84d300220ab41fe869b008a15144028697021600bc342814a800f000423c83a7074a1024359801d098e1ca42a38337000e163c2d685a10c66158436086c30d3614b421c844f00661aac23880990216041a003c00108f20e9c1d284090d6600742638089010e001a044c72900020e9c1d2854708f2145429185610b961b02043c00108f20e9c1d284090d660074256838f010e1a5c01780890d3617cc1fe812d0dd5022626385470c6610842e5846b100a14da003c00108f20e9c1d284090d6600742638547095a001c1fe869b008a18cc210881d0b961a7c3608537057a134c0b78805012a042c3b64007800211e41d383a508121acc00e84c7095a0cdc15686390bfe004426884d309aa1b04353843907ba019c1ba8295000e1a6c06b869e80231b44332863508f213f432481ef02be1a5c0208094800f10ec36886650c7217fc0008479074e0e9420486b3003a131c25680070022207404a876b0d3613f4356803309a602ec36087e30216225a00ec4ad00020cdc23c86bf032a14742d98690801f11e400086bd074e0e94044808f0d660cdc25683f506f20ab431c8677001e131c35f81950945003e00084790b6e0e9c1d2808f0d660fd41bc84ad066e0ab431c865301261a7c2ff86d10be2007433280910022025432d800f0d81025623c81cb03b206640bf86a8801f0044256837900020fd419b82ad0da217c423c808d09aa1a9c0f8800f0d51024e213890a801f0dc41b7800f08f20b8c47e86c502161a4c34b401d8b6e000423c804500821a6c34b8131114e07bc1d9801c8123000423c83a7074a023c35984ad06f20fd419b82ad0c7216dc048808d03ca0764353890d0d5102460008479074e0e9404786b3066e134424284d50d4e019c40c837501261902047c3490992))) (q (q (ReplayFast.packedGroup 6 0x135c0404009842e056a003c479000e003c00586b90cea1acc00a80110d36002400c86970f0211d40ab8215041e1b0c42f86a30d4e1b0401a84b502c6165c24d4019800211e4007800b0d72004434d840b000e005433a86b30032031c22881410f960f942c785d50d461afc25a81e9003500660078479000e002c35c86750d661a2c035801f0d4612d400c401f801e11e4003800b0d7219d4359802f00221a6c00a838d0986011436c854d103a1a9c35f869f075e16742d486c30df61b0200cc68b00d601e4039800f000211e4003800b0d7219d4359802f0012004434d840b071a07a400f86a709b600943bb801900f60fec02b86bf097e175401088e30d1e1aac35486ad02ca0ad40bb4025800e003c26d800908f2002c35c8015071a1844317890f03121aa40ba84e903ee071c3b9850a8033007c0f4800f000211e4003800b0d7219d4359802f0012004434d840b002a0cdc1c6863b0eee006403d883700ae182c30987250f1211ec35580210d7e146400d86c10b1e167440b86c280430a3433f401f83d2003c23c800700161ae433a86b3005e0024008869b081600541c6888f0c22183c3bb862d00f6013c028869f087621c2004c4790002003c008869b00161ae401e800900d21a5a008c007001e000423c800b0d72005433a86b3066e13bc1fe801f0022042c096812310be1a5c1c2869f0d820ab43c280590a4618ec35382e70d45007e007800108f2001c00586b90cea1acc01983fd002a12a423f8483096212d435f86a30baa19fc39482090a960a2c35386ad0d5602ec15980990eb50056123867f03290046000800f08f2001c00586b90cea1acc19b838d002a1afc008858f0b3a16a436186c109b223a436786a30396022200ac00f000211e4003800b0d7219d4359803307fa0cdc33f8015004a02ec1aa86ad0c7209fc13a85ff0d46149c3554015800211e4007800b0d721ca4003867f0baa12fc33a86b300660ff419b84ef01b617fc2f086390c560d6400c8385006e1a8c104878b0a960a2c35386a90d5a1e443554011801e000423c800700161ae433a86b300660ff4277851d0bd6157c1da83850cf2009430088728017003c003800108f2004434d813107f2002c35f81950a3a16d400a86a3003a1acc2588033076a1dbc012814d0cf100761c4808e802b000423c800b0d7e16d40ca80110d360fe4098800709de00c439880150966244433c86010fc6009401183b5032207a41c1400b88f2000400780110d3604c40038397097e1acc19b801d0d2e0e4400586a3096a02240ee8806801711e4000800f00221a6c00e86970016001c1c883970d6600cc1fc813100821b64353801f05161aac29482b302ce1f6200fc00108f2007434b804100ba001c1c88215011612fc008869b07f21e8c0ce8795030201dc0af816f0d5a04dc35580bb0d3e14a4281400b800e11e4123826704a21a8c35680410015007623c8001001e004434d8007072e1acc01984bf07f204c41bd801d0d46007c123825d04a21aac356816f0302065c0e581fd0d5201b420185ed0be2187436884810686009c48d884109c2070c361401f801e000423c80110d3604c41fc8007072e1acc1bd801d0d4600cc00f858f0f161aa420185f10bc21b443e980250901007e007800108f2004434d813107f2001c1cb86b306f60074351803306a221441208403084a1aa446f86c0803b12d413381e90e850046007800700020e9c23c83cb0d660cdc1fa801d0d4600d425a8011003e1a5c099837b03d20ec400b87430d7e18e41238315097e194c3c684690b921094360401f88f20074351801100ba008435f85b5003d0086007800708f212fc010820f0d4e0acc15c86ab05e21a7a010c03f000e0e4402e8479116a19b40a484e90d3e142415c84db0d4d007e0008479003a1a8c00882ab000e0e9c1e586b3096a00d41fa83370d7e065400a801b0cee072c0ee860f0c721a9c00c84db11a606f200ec001001e11e400383a707961acc1fa83370986011400e8021003e1a5c02e8391042a19b422a86ff0dee1afc0af84d10a3a12c43804021801e11e42c785b50c661afa00fc00f000211e400383a707961acc1bd802f003a011426183f50bd61afc31982950b92067436083b70d5100760228007098600040078479074e0f2c35983f5048e06540ce878d08aa1aa42c785c9042a1b041db8696802300040078479000e0e9c1e586b307ea0cdc01a801102c6059435386ab09b6029c00e8247032a093c2a384bf08221ab42b4814711ca163c2e4869702161b041bd84250c6e005a00ec01d000211e400383a707961acc25a83f5003e1a5c0998838803f0074003800108f200440b186a709b605943558489091a057c1c8820f0a1e017c37386cf02161a7c360858f084e19f200ec007000211e400881630d4e136c03381650d5612240af81cb03d2061c0e881b9037a1b3434b80550d52069416e86c1116a22ec357869f0b5e03d408582e90d1500460008479000e0e9c1e586b3096a00d41fa8337002207a40ee81d10d2e1a9c354839109b6238c25f86bf032a005433b860f0c7206da008c00108f2001c1d383cb0d6612d400886bf032a16d400d4011801e11e42088011026604ac08f86970d3e094c3454011800211e400383a707961acc01a83f5066e007421384250d3e1b0439c80110d56) (ReplayFast.packedGroup 6 0xe6c004834708f21acc1d383a5000e1ac4014868b01de1ae4007c12f0d41002e23c86a9001e1a8c257800a801f000c0f384d5000211e400486b3067a0e9c1d28349000e1ac42048445009213240fc817f0d721afc1ec80e5094e16c434d84e109f1002e0008479001e1aac00181e709aa002435983a7074a0064009800b0d7e09142c586b9008e04bc34d4019800600b400083a7074a11e41d480170d2a1a6c35f80470b15002e0008479001e1aac00181e709aa0024359833d074e0e941a480130d7e09142c583e10d72011c34d826106ee1fc40054013800600b4000847900121acc1d383a50e2616942cc858f0b621b0436184cd0d71003e00084790d52000c0f380090d660e9c1d280070d62004c351802d001e1a6c3dd8047081e1ae43a7858b06fe042c35f83f70b62006414288bf0d3d00662138644801f000c0008479000e1ac400486b30d52004c351802d002a004400787e30d8e2242009c2830dad003e000847900121acc00b833d074e0e941a48247001e0ddc04783e10025005e00083a708f20ffc1fc86bf048a1ae2007c00108f21aa40088015000600ac0f3800f0d3e025c02885fc802300041d383a5000e11e435880b7017620bc356400f802a11e4354800303ce135400386b100ca02b440982d30d72002c33586550eee0454345830702721df4197858f0efd002e27b808509f900260018001000e11e43588337095a0df400786350c721b4400485ff0be2199426a81e709fa163c005869b07fa045434580110d5600541f186e30d260144354869f060e091c45c40158006001c23c86b1024204bc34f88130d71004629486608017003c31d86110012001c23c86b10016091c14788910d45002e001800f0012079c368866506fa12b426a84fd0b1e13dc2f88001074e0e9400384790d62002c35c84b70b3e1afc272872d0d260474345400b82b2102c005400f80060df4256802f00020cdc1d383a5000e11e435885f306b2202c34d83e707ea1afc35c85d905260564005c8250f95002600084790d4e12b419b80070d6218d400486ab00161a8c0b482050bbe1b34360400b800e11e435886a700121aac16881710da219942f8806700060df425681ed00161a6c00786a903e61b340de86c109a213f427b859309c9003e1be807100da048402b803a8017000c0f68001000e11e435886a700121aac16881710c76184436886650be2019c1be84ad005e0e9c1d28285014e08c400586a902f201c4036818d0076122402b84fd0252163c40086b880170b2c17d87b90445002631d86110c72000c1be84ad005e00041d383a5000e11e4358822500121a8c0f688350bce23dc356869b0d52154413c80c8801319dc03384ad00020cdc1d383a5000e11e4358820502da1ff416c869b0d820ff405c84250d7220fc48986be800700041d383a5000e11e4358869700061a8c2b680410f661ae435585290afa1acc19b83f500121af42568379055a18d431c86610d4e05b43fe806300c21a6c360869f085602e2004c05d07220ca40a188aa800700041d383a508f2000c25784b509661af435983970d7d000e00084790d2e0e9c1d280070d62000c3598349067a010c3a884070716211432b869b0d721afc34e86bd006209b420086770cf2183c30081d5102a1aa43bd868a8007000423c8697074e0e9400386b1066e00d400486bd00161a9c26a816303c2000c34f800f111e0634123817502f605e401380230d5a1aa42a883010196090c345869b021a0ff404b873506a9003e0008337074e0e9400384790d621844305863b0c92177c1d586c106b22404454400388f2000434b80090d7a002c35381e102c6135401a8337000e1ac40798053001e000c0ff86a902f2063430586150c92177c0d681b10a52068c163400f8002001c23c86b105560b4c24885290d55000e000800708f21ac40a781e102c6135401a833700061ae41fa837909761e9c2c788e68017001c23c86b10416002c34f82d7001e1ae4001c38f0e3e000c025400f800211e4005869f001e001c35882d70416002435e8035066e0de400b86390c7619dc308840103aa1afc35480110d56059444e86430d5a1b04180827b0b9a0cb2008c14f05ae082c143805b015a05c41528230801f000400384790d62053c16b820b074e0e94123871706561a6c12a82610d5a1aac17c805a801711e400080090d7a00d419b800b001e1b0426980110d720fd41bc85ab002e1cfc04186348023091c00384790d62082c02e838f10ae1a6c13682610d7e0cd4355400f8002001c23c86b1041600d419b83a7074a1b3448086ab0d7214a404d83f506f2109c31e8635002d002e000800708f21ac4105833700ba0e9c1d2800b0d821b3416c89010d56057c35c852901360fd4213863d0c3d002e23c800100121af419b83a7074a001c358800b0d36227c3c086ab0d72026c0b283f50cb9002e000842b0a4611e400486bd006a0cdc00386b107fa025c42783bb0772043430886b90d1607541c786a48013000419b83a7074a001c23c86b11062228c10b83910d361b0429180090d72109400586a709b6083417e858f0d7e09b429080a10d56025c0b8805f0d3d002e0008479000e1ac445186c1074e0e9400486b9084a148c418869b07fa085c19b82e700160eec123826d04c2025c35f86ab0d3e175c24f400b82c6)) (q (ReplayFast.packedGroup 5 0x1a7c02883250d7e147425a8337024e16e436084d1058a1242005c00108f2002435184b5066e001435e8003000e1ac41bd83f5055a1b4431d85f10c22003c354800b0d7e175c25f886e8017000423c800300121a8c25a833707ea0dec15686d10be218ec308800f0d5200b41d383a5000e1ac400586ad001a0c040c180390bd61a6c1238242801f0dec25a802d03a601b40bc807100fe0634094816300ad0036001800108f20024351802d000a1af41d383a5000e1ac42c785a70b361b04361830909ce01f4006868b0ade0f7c08e806f04421aa2005c00108f2002435184b5066e0fd4001837b055a18ec308802d000e1ac4442817b1066095c2d381cb03be063c36086a702be22f2004c4790002001435e8003074e0e9400386b10426007442c86b30d5a00bc00484050b1e176c2eb85c50d721afc361837b0a3a12c429e83f50f8e202a004c00108f2001c35880050d7a130c00486a700060e9c1d2801d0d6600bc19b821310b21ab4123828f05060a4434d89190d561afc05d852902ce026425880d90eb617fc2fd860305820afc31c863d0f120d6422e842e8013084c03384db02da14340de878b06461cca002c47900121acc00586a7001e1aa400286a302da012447c40058002001c23c86b100161a9c00786a903e6019c00486b3067a0e9c1d28349000607b400a869b002e006435c8387048a1d5c1e4835d0ebe1afc24c8493000a004c39782d90d5614cc1688234803311e400080150d36000c0f684af005a001c358800b0d4e003c35481f300ce0e9c1d280090d660d241bf812f05521afc2c586cb000a0b640dc81bd0d820b2426985ab0d5609844494015800607b4000847900161a9c00486b3067a0e9c1d283490029003e000847900161a9c00486b3067a0e9c1d283490006001c35881bf03b60064351800f0d3600563dd8047081e1ae42c5835d0d7e0fdc00988fb0d55003e0008479000e1ac41d383a500121acc00586a7037e0064351800303b600ac00b800f0d72091435f801305be09b43558611002a204c30088430d3d003e000847900121acc00b80030056001c35883a7074a002c35381bf00321a8c25781db06fe003c09785f10bee178430c874b05be1b6c293865b0d7e091c35586c10e4e197a00cc067011e0dac286400b800211e400486b3067a0e9c1d28349000613540f3800b00321a8c2048445011e132435c86bf06ee0d8425585b10d3613f42fa800e8033000c005806d03ce1354000839b00120d1c23c86b3074e0e9401684af02c605e40c686110c12184c3bb85e50e9602dc00c869b0f76011c35c858b06fe1d4c35f4019800601e40df80750002) (ReplayFast.packedGroup 3 0x21aec1ce8479047d00060038001074e11e435883a5000601e400286bd00121a8c016800b0d660d2419e83cb09820e5c33a838905fe1a6c35f86b907921b0c00b812f04da147425983db07ae166c2ab86790c02232440a852710861f8c356868b0d561a7c18181390212004403a400b8006000423c80090d4600b400286bd074e0e9400386b1066e12d400586b90bb60e341928153041a1afc34f86a700a2077c0b1800d04021aa40368179031a184430587770dda01ec25e86c0801b000423c80090d46001435e80070d62002c35c85db071a083435381630006077c1d383a502a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15520 : (runProg 6 (evenMask 217) (s15520,get4 s15520 0) p15520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1805 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1832 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1912 := (m.upC 36 1 [37, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2088 := (m.upC 40 0 [41, 56] (by decide))
  have Z2092 := (m.upC 40 0 [42, 56] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z4883 := (m.outerC [11, 38, 49] (by decide))
  have Z5252 := (m.outerC [14, 41, 49] (by decide))
  have Z5259 := (m.outerC [14, 42, 49] (by decide))
  have Z6137 := (m.outerC [38, 41, 49] (by decide))
  have Z6140 := (m.outerC [38, 41, 59] (by decide))
  have Z6144 := (m.outerC [38, 42, 49] (by decide))
  have Z6147 := (m.outerC [38, 42, 59] (by decide))
  have Z6314 := (m.outerC [7, 38] (by decide))
  have Z6332 := (m.outerC [11, 31] (by decide))
  have Z6335 := (m.outerC [11, 38] (by decide))
  have Z6342 := (m.outerC [11, 59] (by decide))
  have Z6355 := (m.outerC [13, 38] (by decide))
  have Z6374 := (m.outerC [14, 38] (by decide))
  have Z6392 := (m.outerC [19, 38] (by decide))
  have Z6398 := (m.outerC [19, 55] (by decide))
  have Z6409 := (m.outerC [21, 38] (by decide))
  have Z6425 := (m.outerC [22, 38] (by decide))
  have Z6440 := (m.outerC [25, 38] (by decide))
  have Z6454 := (m.outerC [26, 38] (by decide))
  have Z6467 := (m.outerC [28, 38] (by decide))
  have Z6479 := (m.outerC [31, 38] (by decide))
  have Z6490 := (m.outerC [35, 38] (by decide))
  have Z6510 := (m.outerC [38, 41] (by decide))
  have Z6511 := (m.outerC [38, 42] (by decide))
  have Z6512 := (m.outerC [38, 47] (by decide))
  have Z6513 := (m.outerC [38, 49] (by decide))
  have Z6515 := (m.outerC [38, 55] (by decide))
  have Z6516 := (m.outerC [38, 59] (by decide))
  have Z6517 := (m.outerC [38, 61] (by decide))
  have Z6518 := (m.outerC [38, 62] (by decide))
  intro h3 h5 h9 h39 h45 h53 h73 h81 h102 h103 h109 h115 h117 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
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
  have u69 := (R u102 (R u101 Z1912 101) 102)
  have u38 := (R u102 Z1924 102)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u51 := (R u115 Z2575 115)
  have u33 := Z3893
  have u97 := Z3894
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u165 := (R (R (R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u38 38) u39 39) u45 45) u53 53)
  have u193 := (R u165 Z3661 165)
  have u195 := (R u165 Z3663 165)
  have u198 := (R u165 Z3665 165)
  have u199 := (R u165 Z3666 165)
  have u201 := (R u165 Z3668 165)
  have u202 := (R u201 Z3756 201)
  have u177 := (R Z3773 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3870 u200 200)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u146 := (R Z3488 u194 194)
  have u153 := (R Z3557 u197 197)
  have u158 := (R Z3598 u194 194)
  have u159 := (R Z3608 u196 196)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u168 := (R Z3689 u194 194)
  have u169 := (R Z3701 u197 197)
  have u174 := (R Z3742 u194 194)
  have good : Claims4 f s15520 := ⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z1236,Z2240,Z3437⟩,⟨Z377,Z1449,(R u49 Z2525 49),Z3876⟩,⟨Z749,Z1603,Z2875,Z749⟩,⟨(R u115 Z971 115),(R (R (R Z2051 u38 38) u39 39) u168 168),Z3208,(R u115 Z971 115)⟩⟩,⟨⟨(R u3 (R u1 Z101 1) 3),(R (R (R Z1305 u73 73) u81 81) u121 121),Z2268,Z3568⟩,⟨(R u66 Z496 66),Z1484,(R u115 (R u113 Z2615 113) 115),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6374 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z788,Z1651,Z2962,Z788⟩,⟨Z1042,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u169 169),Z3273,Z1042⟩⟩,⟨⟨(R u66 Z179 66),Z1410,(R u102 Z2373 102),Z3712⟩,⟨(R u3 Z530 3),Z1537,(R u115 Z2660 115),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6517 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z810,(R u102 (R u66 Z1775 66) 102),Z3018,Z810⟩,⟨Z1157,(R u105 Z2146 105),Z3297,Z1157⟩⟩,⟨⟨(R u102 Z288 102),Z1427,Z2457,Z3783⟩,⟨Z613,Z1564,Z2787,Z613⟩,⟨Z894,Z1887,Z3099,Z894⟩,⟨Z1214,(R u105 Z2210 105),Z3333,Z1214⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1240,Z2255,Z3508⟩,⟨Z401,Z1453,(R u49 Z2529 49),(R (R (R Z4883 u39 39) u103 103) u114 114)⟩,⟨Z775,Z1608,Z2889,Z775⟩,⟨Z1010,(R u102 Z2068 102),Z3259,Z1010⟩⟩,⟨⟨(R u3 Z113 3),Z1331,Z2345,Z3615⟩,⟨(R u66 Z500 66),Z1510,Z2628,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6425 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z792,Z1670,Z2966,Z792⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u41 Z2119 41),Z3277,(R (R (R Z1094 u69 69) u81 81) u117 117)⟩⟩,⟨⟨(R u66 Z183 66),Z1415,Z2388,Z3721⟩,⟨Z548,Z1546,(R u115 Z2664 115),Z548⟩,⟨Z814,(R u115 Z1818 115),(R u115 Z3034 115),Z814⟩,⟨Z1200,Z2170,Z3301,Z1200⟩⟩,⟨⟨(R u102 Z293 102),Z1431,Z2461,Z3830⟩,⟨Z617,Z1575,(R u115 Z2820 115),Z617⟩,⟨(R (R (R Z904 u2 2) u17 17) u146 146),(R u102 (R u101 Z1952 101) 102),Z3103,(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨Z1218,Z2228,Z3340,Z1218⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1244,Z2259,Z3514⟩,⟨Z405,Z1457,Z2548,(R (R Z6140 u39 39) u103 103)⟩,⟨Z780,Z1618,(R u49 (R u41 Z2910 41) 49),Z780⟩,⟨Z1014,(R u102 Z2072 102),Z3265,Z1014⟩⟩,⟨⟨(R u3 Z149 3),Z1354,(R (R (R Z2354 u38 38) u45 45) u174 174),Z3619⟩,⟨Z504,Z1527,Z2642,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6479 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z796,Z1675,Z2991,Z796⟩,⟨Z1121,(R u41 Z2123 41),Z3281,Z1121⟩⟩,⟨⟨Z261,Z1419,Z2415,Z3760⟩,⟨Z565,Z1556,Z2734,Z565⟩,⟨Z818,Z1859,(R u115 Z3045 115),Z818⟩,⟨Z1206,(R u41 Z2184 41),Z3305,Z1206⟩⟩,⟨⟨Z334,Z1441,Z2484,Z3859⟩,⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z1581,Z2860,(R (R (R Z670 u69 69) u73 73) u109 109)⟩,⟨(R u66 Z926 66),(R u102 (R u101 Z1956 101) 102),(R (R (R Z3156 u109 109) u117 117) u121 121),(R u66 Z926 66)⟩,⟨Z1228,Z2232,Z3394,Z1228⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z1248,Z2263,Z3531⟩,⟨Z475,Z1462,(R u115 (R u113 Z2605 113) 115),(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z784,Z1647,Z2958,Z784⟩,⟨Z1038,(R Z2081 u103 103),Z3269,Z1038⟩⟩,⟨⟨Z159,Z1360,(R u102 Z2369 102),Z3656⟩,⟨(R u3 Z517 3),Z1533,Z2646,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6512 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z806,(R (R (R (R Z1753 u2 2) u33 33) u38 38) u162 162),Z2999,Z806⟩,⟨Z1144,(R u41 Z2127 41),Z3291,Z1144⟩⟩,⟨⟨(R u66 Z284 66),Z1423,(R (R Z2434 u103 103) u109 109),Z3764⟩,⟨Z589,Z1560,(R u102 Z2774 102),Z589⟩,⟨Z822,Z1863,Z3075,Z822⟩,⟨Z1210,(R u105 Z2199 105),Z3309,Z1210⟩⟩,⟨⟨Z353,Z1445,(R u49 Z2492 49),Z3863⟩,⟨Z719,Z1599,Z2864,Z719⟩,⟨(R u3 Z942 3),Z2047,Z3183,(R u3 Z942 3)⟩,⟨Z1232,Z2236,Z3432,Z1232⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1237,Z2241,Z3439⟩,⟨Z378,Z1450,(R u49 Z2526 49),Z3877⟩,⟨Z763,Z1604,Z2881,Z763⟩,⟨(R u115 Z980 115),(R (R (R Z2053 u38 38) u39 39) u168 168),Z3210,(R u115 Z980 115)⟩⟩,⟨⟨(R u3 (R u1 Z102 1) 3),(R (R (R Z1306 u73 73) u81 81) u121 121),Z2329,Z3570⟩,⟨Z497,Z1499,(R u115 (R u113 Z2616 113) 115),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6392 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z789,Z1664,Z2963,Z789⟩,⟨Z1044,(R u105 Z2101 105),Z3274,Z1044⟩⟩,⟨⟨(R u66 Z180 66),Z1411,Z2374,Z3713⟩,⟨(R u3 Z532 3),Z1538,(R u115 Z2661 115),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6518 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z811,Z1784,(R u115 Z3030 115),Z811⟩,⟨Z1173,(R u105 Z2147 105),Z3298,Z1173⟩⟩,⟨⟨(R u102 Z289 102),Z1428,Z2458,Z3827⟩,⟨Z614,Z1565,Z2796,Z614⟩,⟨Z896,Z1888,Z3100,Z896⟩,⟨Z1215,(R u105 Z2211 105),Z3335,Z1215⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z1241,Z2256,Z3509⟩,⟨Z402,Z1454,(R u49 Z2530 49),(R Z5252 u114 114)⟩,⟨Z777,Z1609,Z2890,Z777⟩,⟨Z1011,(R u102 Z2069 102),Z3262,Z1011⟩⟩,⟨⟨(R u3 Z146 3),Z1333,Z2348,Z3616⟩,⟨Z501,Z1519,Z2639,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6440 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z793,Z1672,Z2984,Z793⟩,⟨Z1117,(R u41 Z2120 41),Z3278,Z1117⟩⟩,⟨⟨Z184,Z1416,Z2389,Z3722⟩,⟨Z557,Z1547,Z2671,Z557⟩,⟨Z815,(R (R (R Z1832 u67 67) u97 97) u103 103),Z3035,Z815⟩,⟨Z1201,(R u41 Z2171 41),Z3302,Z1201⟩⟩,⟨⟨(R u3 Z305 3),Z1432,Z2481,Z3831⟩,⟨Z621,Z1577,Z2822,Z621⟩,⟨Z920,(R u102 (R u101 Z1953 101) 102),Z3104,Z920⟩,⟨Z1219,Z2229,Z3347,Z1219⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),Z1245,Z2260,Z3515⟩,⟨Z459,Z1458,(R u115 (R u113 Z2602 113) 115),(R (R (R Z6144 u39 39) u103 103) u114 114)⟩,⟨Z781,Z1625,(R u49 (R u41 Z2913 41) 49),Z781⟩,⟨Z1015,Z2073,Z3266,Z1015⟩⟩,⟨⟨(R u3 Z150 3),Z1357,(R u102 Z2366 102),Z3620⟩,⟨(R u66 Z505 66),Z1530,Z2643,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z797,Z1676,(R (R Z2993 u114 114) u121 121),Z797⟩,⟨Z1132,(R u41 Z2124 41),Z3282,Z1132⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u38 38) u134 134),Z1420,Z2418,Z3761⟩,⟨Z586,Z1557,Z2745,Z586⟩,⟨Z819,Z1860,Z3052,Z819⟩,⟨Z1207,(R u41 Z2186 41),Z3306,Z1207⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),Z1442,Z2485,Z3860⟩,⟨Z671,Z1582,Z2861,Z671⟩,⟨(R (R Z931 u81 81) u114 114),(R u102 (R u101 Z1958 101) 102),(R (R (R Z3157 u109 109) u117 117) u121 121),(R (R Z931 u81 81) u114 114)⟩,⟨Z1229,Z2233,Z3395,Z1229⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z1251,Z2264,Z3534⟩,⟨Z478,Z1466,(R u115 (R u113 Z2612 113) 115),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6335 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z785,Z1648,Z2959,Z785⟩,⟨Z1039,(R u41 Z2085 41),Z3270,Z1039⟩⟩,⟨⟨Z160,Z1385,(R u102 Z2370 102),Z3658⟩,⟨(R u3 Z520 3),Z1534,Z2647,(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6513 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u114 114) u117 117) u121 121)⟩,⟨Z807,(R u102 Z1768 102),Z3005,Z807⟩,⟨Z1146,Z2143,Z3292,Z1146⟩⟩,⟨⟨(R u66 Z285 66),Z1424,Z2435,Z3776⟩,⟨Z590,Z1561,(R u102 Z2776 102),Z590⟩,⟨Z823,Z1884,Z3076,Z823⟩,⟨Z1211,(R u105 Z2200 105),Z3310,Z1211⟩⟩,⟨⟨Z374,Z1446,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u51 51) u53 53) u177 177),Z3864⟩,⟨Z722,Z1600,Z2865,Z722⟩,⟨(R u3 Z944 3),Z2048,Z3184,(R u3 Z944 3)⟩,⟨Z1233,Z2237,Z3433,Z1233⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1238,Z2242,Z3456⟩,⟨Z379,Z1451,(R u49 Z2527 49),Z3881⟩,⟨Z765,Z1605,Z2887,Z765⟩,⟨Z989,(R (R (R Z2054 u38 38) u39 39) u168 168),Z3236,Z989⟩⟩,⟨⟨(R u3 (R u1 Z103 1) 3),Z1307,Z2341,Z3572⟩,⟨Z498,Z1503,(R u115 (R u113 Z2617 113) 115),(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z790,Z1668,Z2964,Z790⟩,⟨Z1070,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3275,Z1070⟩⟩,⟨⟨(R u66 Z181 66),Z1412,(R u102 Z2375 102),Z3716⟩,⟨Z544,Z1539,(R u115 Z2662 115),Z544⟩,⟨Z812,(R u3 Z1793 3),Z3031,Z812⟩,⟨Z1196,(R u105 Z2149 105),Z3299,Z1196⟩⟩,⟨⟨(R u102 (R u66 Z291 66) 102),Z1429,Z2459,Z3828⟩,⟨Z615,Z1572,(R (R (R (R Z2813 u39 39) u51 51) u53 53) u183 183),Z615⟩,⟨Z898,Z1889,Z3101,Z898⟩,⟨Z1216,Z2221,Z3337,Z1216⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1242,Z2257,Z3510⟩,⟨Z403,Z1455,(R u49 Z2531 49),(R Z5259 u114 114)⟩,⟨Z778,Z1616,Z2891,Z778⟩,⟨Z1012,(R u102 Z2070 102),Z3263,Z1012⟩⟩,⟨⟨(R u3 Z147 3),Z1345,(R (R (R Z2351 u38 38) u45 45) u174 174),Z3617⟩,⟨(R u66 Z502 66),Z1521,Z2640,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6454 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z794,Z1673,Z2985,Z794⟩,⟨Z1118,(R u41 Z2121 41),Z3279,Z1118⟩⟩,⟨⟨Z186,Z1417,Z2392,Z3758⟩,⟨(R (R Z560 u67 67) u73 73),Z1548,Z2672,(R (R Z560 u67 67) u73 73)⟩,⟨Z816,Z1837,(R u115 Z3042 115),Z816⟩,⟨Z1203,(R u41 Z2173 41),Z3303,Z1203⟩⟩,⟨⟨(R u3 Z306 3),Z1433,Z2482,Z3832⟩,⟨Z647,Z1578,(R u115 Z2831 115),Z647⟩,⟨(R u66 Z921 66),(R u102 (R u101 Z1954 101) 102),(R (R (R Z3131 u45 45) u53 53) u189 189),(R u66 Z921 66)⟩,⟨Z1220,Z2230,Z3392,Z1220⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z1246,Z2261,Z3528⟩,⟨Z471,Z1459,(R u115 (R u113 Z2603 113) 115),(R (R Z6147 u39 39) u103 103)⟩,⟨Z782,Z1638,Z2946,Z782⟩,⟨Z1036,Z2075,Z3267,Z1036⟩⟩,⟨⟨(R u3 Z151 3),Z1358,Z2367,Z3653⟩,⟨(R Z508 u73 73),Z1531,Z2644,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6510 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z804,Z1677,(R (R Z2994 u114 114) u121 121),Z804⟩,⟨Z1134,(R u41 Z2125 41),Z3283,Z1134⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u38 38) u134 134),Z1421,Z2427,Z3762⟩,⟨Z587,Z1558,Z2747,Z587⟩,⟨Z820,Z1861,Z3073,Z820⟩,⟨Z1208,Z2195,Z3307,Z1208⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z1443,Z2486,Z3861⟩,⟨Z697,Z1590,Z2862,Z697⟩,⟨Z936,(R u102 Z1976 102),Z3158,Z936⟩,⟨Z1230,Z2234,Z3397,Z1230⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R (R (R Z1280 u9 9) u17 17) u153 153),Z2265,Z3536⟩,⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z1477,(R u115 (R u113 Z2613 113) 115),(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨Z786,Z1649,Z2960,Z786⟩,⟨Z1040,(R u41 Z2088 41),Z3271,Z1040⟩⟩,⟨⟨Z161,Z1408,Z2371,Z3708⟩,⟨(R u3 Z521 3),Z1535,Z2648,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6515 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z808,(R u102 (R u66 Z1770 66) 102),Z3006,Z808⟩,⟨Z1147,(R u105 Z2144 105),Z3295,Z1147⟩⟩,⟨⟨(R u102 (R u66 Z286 66) 102),Z1425,Z2449,Z3780⟩,⟨Z591,Z1562,(R u102 Z2780 102),Z591⟩,⟨Z828,Z1885,Z3077,Z828⟩,⟨Z1212,(R u105 Z2208 105),Z3314,Z1212⟩⟩,⟨⟨Z375,Z1447,(R u49 Z2523 49),Z3874⟩,⟨Z723,Z1601,Z2866,Z723⟩,⟨(R u3 Z953 3),Z2049,Z3195,(R u3 Z953 3)⟩,⟨Z1234,Z2238,Z3434,Z1234⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z1239,Z2254,Z3460⟩,⟨Z400,Z1452,(R u49 Z2528 49),Z3883⟩,⟨Z772,Z1606,Z2888,Z772⟩,⟨Z1000,(R u102 Z2067 102),Z3258,Z1000⟩⟩,⟨⟨(R u3 (R u1 Z104 1) 3),Z1329,Z2342,Z3579⟩,⟨(R u66 Z499 66),Z1505,(R u115 Z2626 115),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6409 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z791,Z1669,Z2965,Z791⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z2117,Z3276,(R (R (R Z1093 u69 69) u81 81) u117 117)⟩⟩,⟨⟨(R u66 Z182 66),Z1413,Z2382,Z3719⟩,⟨Z545,(R Z1542 u158 158),(R u115 Z2663 115),Z545⟩,⟨Z813,(R (R (R (R Z1805 u33 33) u39 39) u51 51) u163 163),(R u115 Z3033 115),Z813⟩,⟨Z1199,Z2169,Z3300,Z1199⟩⟩,⟨⟨(R u102 (R u66 Z292 66) 102),Z1430,Z2460,Z3829⟩,⟨Z616,Z1573,(R u115 Z2818 115),Z616⟩,⟨Z901,(R u102 (R u101 Z1951 101) 102),Z3102,Z901⟩,⟨Z1217,Z2223,Z3339,Z1217⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1243,Z2258,Z3512⟩,⟨Z404,Z1456,(R u49 Z2532 49),(R (R (R Z6137 u39 39) u103 103) u114 114)⟩,⟨Z779,Z1617,Z2892,Z779⟩,⟨Z1013,(R u102 Z2071 102),Z3264,Z1013⟩⟩,⟨⟨(R u3 Z148 3),Z1346,(R (R (R Z2353 u38 38) u45 45) u174 174),Z3618⟩,⟨(R u66 Z503 66),Z1523,Z2641,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6467 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z795,Z1674,Z2988,Z795⟩,⟨Z1120,(R u41 Z2122 41),Z3280,Z1120⟩⟩,⟨⟨Z247,Z1418,Z2414,Z3759⟩,⟨(R (R Z564 u67 67) u73 73),Z1553,Z2673,(R (R Z564 u67 67) u73 73)⟩,⟨Z817,Z1858,(R u115 Z3043 115),Z817⟩,⟨Z1205,(R u41 Z2182 41),Z3304,Z1205⟩⟩,⟨⟨Z308,Z1440,Z2483,Z3858⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1579,Z2840,(R (R (R Z669 u69 69) u73 73) u109 109)⟩,⟨(R u66 Z923 66),(R u102 (R u101 Z1955 101) 102),Z3135,(R u66 Z923 66)⟩,⟨Z1221,Z2231,Z3393,Z1221⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z1247,Z2262,Z3530⟩,⟨Z472,Z1460,(R u115 (R u113 Z2604 113) 115),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6314 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z783,Z1646,Z2957,Z783⟩,⟨Z1037,Z2076,Z3268,Z1037⟩⟩,⟨⟨Z158,Z1359,Z2368,Z3654⟩,⟨Z512,Z1532,Z2645,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6511 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z805,Z1745,(R (R Z2997 u114 114) u121 121),Z805⟩,⟨Z1142,(R u41 Z2126 41),Z3284,Z1142⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),Z1422,(R (R Z2430 u103 103) u109 109),Z3763⟩,⟨Z588,Z1559,Z2752,Z588⟩,⟨Z821,Z1862,Z3074,Z821⟩,⟨Z1209,(R u105 Z2197 105),Z3308,Z1209⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z1444,Z2487,Z3862⟩,⟨Z718,(R Z1594 u159 159),Z2863,Z718⟩,⟨Z941,Z2030,Z3180,Z941⟩,⟨Z1231,Z2235,Z3399,Z1231⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z1281,Z2266,Z3564⟩,⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z1481,(R u115 (R u113 Z2614 113) 115),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6355 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z787,Z1650,Z2961,Z787⟩,⟨Z1041,(R u41 Z2092 41),Z3272,Z1041⟩⟩,⟨⟨(R u66 Z178 66),Z1409,(R u102 Z2372 102),Z3710⟩,⟨Z522,Z1536,(R u115 Z2659 115),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6516 u5 5) u9 9) u17 17) u39 39) u45 45) u53 53) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩,⟨Z809,(R u66 Z1772 66),Z3009,Z809⟩,⟨Z1148,(R u105 Z2145 105),Z3296,Z1148⟩⟩,⟨⟨Z287,Z1426,Z2456,Z3782⟩,⟨Z612,Z1563,(R (R Z2782 u114 114) u117 117),Z612⟩,⟨Z883,Z1886,Z3078,Z883⟩,⟨Z1213,(R u105 Z2209 105),Z3331,Z1213⟩⟩,⟨⟨Z376,Z1448,(R u49 Z2524 49),Z3875⟩,⟨Z746,Z1602,Z2868,Z746⟩,⟨(R u115 Z969 115),Z2050,Z3199,(R u115 Z969 115)⟩,⟨Z1235,Z2239,Z3436,Z1235⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15520 ok15520)
