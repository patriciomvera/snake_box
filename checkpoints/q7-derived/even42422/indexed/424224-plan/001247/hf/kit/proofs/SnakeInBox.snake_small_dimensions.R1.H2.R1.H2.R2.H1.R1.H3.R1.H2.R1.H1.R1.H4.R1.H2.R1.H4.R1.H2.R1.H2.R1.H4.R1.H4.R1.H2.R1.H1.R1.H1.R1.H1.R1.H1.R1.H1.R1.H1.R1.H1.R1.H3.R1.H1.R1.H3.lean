import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38148 : Store4 := (node (node (node (node (node (node (lf 17925) (lf 210255) (lf 17925) (lf 17925)) (node (lf 24876765863) (lf 15418957791266) (lf 24876765863) (lf 24876765863)) (lf 25954184863) (lf 62233261)) (node (node (lf 73231) (lf 20964718596) (lf 73231) (lf 73231)) (lf 15179471401) (lf 15970888682632) (lf 34559355577)) (node (node (lf 5046004109876406280) (lf 19349390352) (lf 5046004109876406280) (lf 5046004109876406280)) (lf 5588619561848556566) (lf 114327) (lf 34560930545)) (node (node (lf 8732817937) (lf 13766462820386) (lf 8732817937) (lf 8732817937)) (lf 25684694683) (lf 9022690991120544) (lf 198949))) (node (node (node (lf 77455) (lf 213345) (lf 77455) (lf 77455)) (node (lf 88621) (lf 15420568410146) (lf 88621) (lf 88621)) (lf 5766898775895334944) (lf 34288279215)) (node (node (lf 4901607445747996680) (lf 15420836846596) (lf 4901607445747996680) (lf 4901607445747996680)) (lf 32397157039) (lf 62235341) (lf 6849983638762731580)) (node (node (lf 80413) (lf 13764315333656) (lf 80413) (lf 80413)) (lf 8739122713) (lf 23652406956056) (lf 9059872261923040)) (node (node (lf 30249665183) (lf 15416273426466) (lf 30249665183) (lf 30249665183)) (lf 8740170285) (lf 29151847) (lf 216365))) (node (node (node (lf 9808650761) (lf 199017) (lf 9808650761) (lf 9808650761)) (node (lf 8316454742345868) (lf 33855416354) (lf 8316454742345868) (lf 8316454742345868)) (lf 34544644769) (lf 8495820645179568)) (node (node (lf 7330465535302796) (lf 20410019844) (lf 7330465535302796) (lf 7330465535302796)) (lf 8457467243090064) (lf 62758599) (lf 34560931551)) (node (node (lf 29703350925) (lf 13215094293532) (lf 29703350925) (lf 29703350925)) (lf 24878344857) (lf 30257027741) (lf 211867)) (node (node (lf 22051) (lf 17065815596066) (lf 22051) (lf 22051)) (lf 34006726301) (lf 16270021193) (lf 214327))) (node (node (node (lf 10342375949) (lf 215971) (lf 10342375949) (lf 10342375949)) (node (lf 8386960926004366) (lf 17488603052066) (lf 8386960926004366) (lf 8386960926004366)) (lf 53579973) (lf 126583)) (node (node (lf 47263893) (lf 33317471236) (lf 47263893) (lf 47263893)) (lf 5552519983500118036) (lf 32401365649) (lf 17347437153)) (node (node (lf 7821947101064334) (lf 13215362728990) (lf 7821947101064334) (lf 7821947101064334)) (lf 33470902937) (lf 34284617423) (lf 211225)) (node (node (lf 13838864935) (lf 13768341875746) (lf 13838864935) (lf 13838864935)) (lf 8740695599) (lf 121453) (lf 204103)))) (node (node (node (node (lf 9703941) (lf 221519) (lf 9703941) (lf 9703941)) (node (lf 8174891678910600) (lf 17343110479906) (lf 8174891678910600) (lf 8174891678910600)) (lf 34276212383) (lf 15195754063)) (node (node (lf 10615537167) (lf 17338547059716) (lf 10615537167) (lf 10615537167)) (lf 8737018385) (lf 106189) (lf 17144231350456)) (node (node (lf 11015690987656) (lf 17061789058064) (lf 11015690987656) (lf 11015690987656)) (lf 33199842983) (lf 33075858582) (lf 34560926401)) (node (node (lf 13027783185) (lf 15415736553506) (lf 13027783185) (lf 13027783185)) (lf 33737762475) (lf 92851234) (lf 211241))) (node (node (node (lf 102039) (lf 220075) (lf 102039) (lf 102039)) (node (lf 5406433919755634700) (lf 17344721098786) (lf 5406433919755634700) (lf 5406433919755634700)) (lf 5769115597763797024) (lf 123505)) (node (node (lf 9573452042476552) (lf 30091558916) (lf 9573452042476552) (lf 9573452042476552)) (lf 32392960681) (lf 58038925) (lf 9024618900871356)) (node (node (lf 5119328341847451660) (lf 15413589066776) (lf 5119328341847451660) (lf 5119328341847451660)) (lf 8739121705) (lf 13043542605) (lf 201987)) (node (node (lf 25946307217) (lf 17340426115106) (lf 25946307217) (lf 25946307217)) (lf 16794286637) (lf 29150759) (lf 213295))) (node (node (node (lf 44376713) (lf 205711) (lf 44376713) (lf 44376713)) (node (lf 5444222897855681574) (lf 17072526508066) (lf 5444222897855681574) (lf 5444222897855681574)) (lf 9020487664496800) (lf 125557)) (node (node (lf 3898878469) (lf 23097000964) (lf 3898878469) (lf 3898878469)) (lf 21035958167074) (lf 8389164252630158) (lf 9024756340350174)) (node (node (lf 7751578088450188) (lf 20960003100) (lf 7751578088450188) (lf 7751578088450188)) (lf 33470902967) (lf 30122809500) (lf 208141)) (node (node (lf 6050564613) (lf 13218315528226) (lf 6050564613) (lf 6050564613)) (lf 25953655453) (lf 12674635349150792) (lf 217403))) (node (node (node (lf 10346568197) (lf 201607) (lf 10346568197) (lf 10346568197)) (lf 6589012521) (lf 43781758023) (lf 17076899383)) (node (node (lf 37320405015) (lf 10739574650896) (lf 37320405015) (lf 37320405015)) (lf 8597930794902692) (lf 32405562001) (lf 17346916929)) (node (node (lf 7824008685366414) (lf 21228438558) (lf 7824008685366414) (lf 7824008685366414)) (lf 8202774059) (lf 58564255) (lf 218393)) (node (node (lf 48059047) (lf 24454392866) (lf 48059047) (lf 48059047)) (lf 17062723119) (lf 16805829165) (lf 213321)))) (node (node (node (node (lf 9710085) (lf 206163) (lf 9710085) (lf 9710085)) (node (lf 87595) (lf 26865602594) (lf 87595) (lf 87595)) (lf 34275679903) (lf 15195741743)) (node (node (lf 54338191) (lf 23112210436) (lf 54338191) (lf 54338191)) (lf 23802501801) (lf 28613189) (lf 17078482491)) (node (node (lf 12665898739848) (lf 10878087347224) (lf 12665898739848) (lf 12665898739848)) (lf 8668436978551958) (lf 31763017) (lf 34560406209)) (node (node (lf 21650815633) (lf 17339889242146) (lf 21650815633) (lf 21650815633)) (lf 8740173365) (lf 119461) (lf 219433))) (node (node (node (lf 3359904261) (lf 204131) (lf 3359904261) (lf 3359904261)) (node (lf 5408123594653059084) (lf 16520352668706) (lf 5408123594653059084) (lf 5408123594653059084)) (lf 34544647865) (lf 12956660217204784)) (node (node (lf 28093784719) (lf 34124385284) (lf 28093784719) (lf 28093784719)) (lf 25950507665) (lf 20745743) (lf 9024618093459644)) (node (node (lf 21650290325) (lf 17337741755416) (lf 21650290325) (lf 21650290325)) (lf 16255314473) (lf 13043538461) (lf 214277)) (node (node (lf 30241272465) (lf 13217510218786) (lf 30241272465) (lf 30241272465)) (lf 16793233949) (lf 6453313995429153830) (lf 220463))) (node (node (node (lf 52777609) (lf 216433) (lf 52777609) (lf 52777609)) (node (lf 5444222897720151054) (lf 33317506082) (lf 5444222897720151054) (lf 5444222897720151054)) (lf 100933) (lf 16807930421)) (node (node (lf 11415071237) (lf 25786598404) (lf 11415071237) (lf 11415071237)) (lf 48852147) (lf 32405562063) (lf 131713)) (node (node (lf 7753502637238412) (lf 17063399670812) (lf 7753502637238412) (lf 7753502637238412)) (lf 25952610985) (lf 13044063775) (lf 215313)) (node (node (lf 10277415978025988) (lf 24181237794) (lf 10277415978025988) (lf 10277415978025988)) (lf 34006723245) (lf 63296169) (lf 213313))) (node (node (node (lf 23260897933) (lf 221565) (lf 23260897933) (lf 23260897933)) (lf 8737021481) (lf 106183) (lf 66973367)) (node (node (lf 48050839) (lf 11976528380944) (lf 48050839) (lf 48050839)) (lf 8597930794895508) (lf 47701) (lf 17345864289)) (node (node (lf 4437324305) (lf 17063668106270) (lf 4437324305) (lf 4437324305)) (lf 5660817894048293930) (lf 17339563553) (lf 215325)) (node (node (lf 6587436581) (lf 17479207775266) (lf 6587436581) (lf 6587436581)) (lf 17062194735) (lf 25030561142828) (lf 221513)))) (node (node (node (node (lf 73353) (lf 201055) (lf 73353) (lf 73353)) (node (lf 25144679083) (lf 17069305270306) (lf 25144679083) (lf 25144679083)) (lf 8740698681) (lf 17074789935)) (node (node (lf 54353551) (lf 24991265796) (lf 54353551) (lf 54353551)) (lf 25950510761) (lf 28613133) (lf 66713274)) (node (node (lf 37864619035) (lf 12389920556056) (lf 37864619035) (lf 37864619035)) (lf 7664855593) (lf 25465369) (lf 34559353569)) (node (node (lf 25946308249) (lf 13217241782306) (lf 25946308249) (lf 25946308249)) (lf 8202775085) (lf 125637) (lf 204075))) (node (node (node (lf 9804452357) (lf 214375) (lf 9804452357) (lf 9804452357)) (node (lf 8316454742348964) (lf 30089979938) (lf 8316454742348964) (lf 8316454742348964)) (lf 25953657505) (lf 32409232049)) (node (node (lf 28097987217) (lf 14043759810618) (lf 28097987217) (lf 28097987217)) (lf 6767586187497616) (lf 54894279) (lf 6886012574028586046)) (node (node (lf 25409436309) (lf 11840699515932) (lf 25409436309) (lf 25409436309)) (lf 16257413657) (lf 16801638941) (lf 218373)) (node (node (lf 7894515137984664) (lf 23375928354) (lf 7894515137984664) (lf 7894515137984664)) (lf 25953662621) (lf 15194181161) (lf 214325))) (node (node (node (lf 3896777221) (lf 207221) (lf 3896777221) (lf 3896777221)) (node (lf 32124526223) (lf 17349552955426) (lf 32124526223) (lf 32124526223)) (lf 11428727301) (lf 34022484661)) (node (node (lf 11422415381) (lf 22037508) (lf 11422415381) (lf 11422415381)) (lf 15719492133) (lf 32401365705) (lf 17347443265)) (node (node (lf 12758822415) (lf 11840967951390) (lf 12758822415) (lf 12758822415)) (lf 33468803753) (lf 24068753234974) (lf 197911)) (node (node (lf 24204365989) (lf 17066620905506) (lf 24204365989) (lf 24204365989)) (lf 8740697655) (lf 33483510473) (lf 220481))) (node (node (node (lf 23126417549) (lf 219519) (lf 23126417549) (lf 23126417549)) (lf 15183667759) (lf 15970888682692) (lf 33485089465)) (node (node (lf 81559) (lf 13213483680784) (lf 81559) (lf 81559)) (lf 5588619561984091174) (lf 24422933) (lf 34560932601)) (node (node (lf 13027786257) (lf 12392068042786) (lf 13027786257) (lf 13027786257)) (lf 25685227163) (lf 34553051857) (lf 210207)) (node (node (lf 5335924437551695880) (lf 13769684058146) (lf 5335924437551695880) (lf 5335924437551695880)) (lf 25954186927) (lf 34020383405) (lf 215373))))) (node (node (node (node (node (lf 67650564) (lf 215375) (lf 67650564) (lf 67650564)) (node (lf 24876765861) (lf 25796575266) (lf 24876765861) (lf 24876765861)) (lf 34276212407) (lf 17349582624940)) (node (node (lf 6316368399) (lf 17063399667716) (lf 6316368399) (lf 6316368399)) (lf 8737020433) (lf 15970888681608) (lf 17625670871272)) (node (node (lf 24870464137) (lf 15412515324944) (lf 24870464137) (lf 24870464137)) (lf 33200369331) (lf 126663) (lf 34560930529)) (node (node (lf 13027785233) (lf 14041341775906) (lf 13027785233) (lf 13027785233)) (lf 33738815147) (lf 17622443335840) (lf 202021))) (node (node (node (lf 85647) (lf 215393) (lf 85647) (lf 85647)) (node (lf 14641550885) (lf 27407194146) (lf 14641550885) (lf 14641550885)) (lf 5769115597764849712) (lf 34154340046)) (node (node (lf 9572350516795400) (lf 27675630596) (lf 9572350516795400) (lf 9572350516795400)) (lf 32392961681) (lf 54893197) (lf 34023008989)) (node (node (lf 8194897421) (lf 14039194289176) (lf 8194897421) (lf 8194897421)) (lf 16257413687) (lf 23655631333400) (lf 9059872259817664)) (node (node (lf 21650289297) (lf 23112210466) (lf 21650289297) (lf 21650289297)) (lf 8740170269) (lf 31248999) (lf 219437))) (node (node (node (lf 9808654857) (lf 199021) (lf 9808654857) (lf 9808654857)) (node (lf 89647) (lf 34124376098) (lf 89647) (lf 89647)) (lf 34544640673) (lf 9023792654426288)) (node (node (lf 7330465535302792) (lf 20946892804) (lf 7330465535302792) (lf 7330465535302792)) (lf 8457467242565776) (lf 62766799) (lf 34560929519)) (node (node (lf 29711743637) (lf 13764852204572) (lf 29711743637) (lf 29711743637)) (lf 33468804789) (lf 34016180893) (lf 198921)) (node (node (lf 26147) (lf 17340694551586) (lf 26147) (lf 26147)) (lf 25953659565) (lf 16270021161) (lf 217399))) (node (node (node (lf 10346570253) (lf 217465) (lf 10346570253) (lf 10346570253)) (lf 8386960926002318) (lf 101959) (lf 17077431911)) (node (node (lf 47265941) (lf 33855390724) (lf 47265941) (lf 47265941)) (lf 5552520258378024980) (lf 32405562057) (lf 17347437121)) (node (node (lf 7824008820896918) (lf 13765120640030) (lf 7824008820896918) (lf 7824008820896918)) (lf 33468797593) (lf 30257553055) (lf 213273)) (node (node (lf 13838868007) (lf 14043220831266) (lf 13838868007) (lf 13838868007)) (lf 8740695583) (lf 16806894157) (lf 206151)))) (node (node (node (node (lf 5511685) (lf 200019) (lf 5511685) (lf 5511685)) (node (lf 8175441434724488) (lf 17480549957666) (lf 8175441434724488) (lf 8175441434724488)) (lf 34275686063) (lf 15195754031)) (node (node (lf 18564739775503) (lf 17475986537476) (lf 18564739775503) (lf 18564739775503)) (lf 15183667753) (lf 105676) (lf 17625670865080)) (node (node (lf 12665898740884) (lf 17336668013584) (lf 12665898740884) (lf 12665898740884)) (lf 33201942183) (lf 25471561) (lf 34560918209)) (node (node (lf 13036175897) (lf 22575337506) (lf 13036175897) (lf 13036175897)) (lf 33737762459) (lf 121577) (lf 213289))) (node (node (node (lf 102055) (lf 221537) (lf 102055) (lf 102055)) (node (lf 5408123594653062180) (lf 17482160576546) (lf 5408123594653062180) (lf 5408123594653062180)) (lf 5769115597495361568) (lf 12956660217206888)) (node (node (lf 9573452042475528) (lf 32241667076) (lf 9573452042475528) (lf 9573452042475528)) (lf 25950509713) (lf 8318658068973708) (lf 9024618900863164)) (node (node (lf 5119330266396242964) (lf 20427850776) (lf 5119330266396242964) (lf 5119330266396242964)) (lf 8739121689) (lf 16802691669) (lf 208131)) (node (node (lf 30241274513) (lf 17477865592866) (lf 30241274513) (lf 30241274513)) (lf 16794286621) (lf 31247943) (lf 215343))) (node (node (node (lf 52765321) (lf 211313) (lf 52765321) (lf 52765321)) (node (lf 5444221935647476750) (lf 17347405463586) (lf 5444221935647476750) (lf 5444221935647476750)) (lf 9020487664492704) (lf 16808995413)) (node (node (lf 7121154581) (lf 23365960708) (lf 7121154581) (lf 7121154581)) (lf 25146780339) (lf 30253883081) (lf 9024756340341950)) (node (node (lf 7753502637241492) (lf 15414125937692) (lf 7753502637241492) (lf 7753502637241492)) (lf 24878338713) (lf 33880905884) (lf 203023)) (node (node (lf 7124306437) (lf 13768073439266) (lf 7124306437) (lf 7124306437)) (lf 34007775917) (lf 12674634408824872) (lf 219451))) (node (node (node (lf 10346576397) (lf 203131) (lf 10346576397) (lf 10346576397)) (lf 8737021485) (lf 54366919) (lf 66974455)) (node (node (lf 41759383) (lf 10877013605392) (lf 41759383) (lf 41759383)) (lf 8597930794902676) (lf 8459670569717904) (lf 17346912865)) (node (node (lf 82465) (lf 15414394373150) (lf 82465) (lf 82465)) (lf 8202774043) (lf 66961055) (lf 199963)) (node (node (lf 48062119) (lf 16517131430946) (lf 48062119) (lf 48062119)) (lf 17062723103) (lf 25030561946188) (lf 214345)))) (node (node (node (node (lf 18098693) (lf 209235) (lf 18098693) (lf 18098693)) (node (lf 7931189803) (lf 15420031537186) (lf 7931189803) (lf 7931189803)) (lf 8950050334534830) (lf 17074802255)) (node (node (lf 27829019279) (lf 23380646916) (lf 27829019279) (lf 27829019279)) (lf 25950510765) (lf 20220429) (lf 50766870074)) (node (node (lf 79387) (lf 11565283689496) (lf 79387) (lf 79387)) (lf 8668436843023510) (lf 22319641) (lf 34560402145)) (node (node (lf 25946308253) (lf 17477328719906) (lf 25946308253) (lf 25946308253)) (lf 8740173357) (lf 125677) (lf 220457))) (node (node (node (lf 5507387909) (lf 207203) (lf 5507387909) (lf 5507387909)) (node (lf 25413638821) (lf 17070110579746) (lf 25413638821) (lf 25413638821)) (lf 34544647857) (lf 12956660216680496)) (node (node (lf 28097979023) (lf 8948808670534684) (lf 28097979023) (lf 28097979023)) (lf 32397157033) (lf 24944143) (lf 130687)) (node (node (lf 29704403611) (lf 17475181233176) (lf 29704403611) (lf 29704403611)) (lf 16255314457) (lf 16802691613) (lf 215971)) (node (node (lf 30249665177) (lf 13767268129826) (lf 30249665177) (lf 30249665177)) (lf 16793229853) (lf 119401) (lf 205107))) (node (node (node (lf 22722978441) (lf 218023) (lf 22722978441) (lf 22722978441)) (node (lf 23802500775) (lf 33855425570) (lf 23802500775) (lf 23802500775)) (lf 11428729413) (lf 25580319861332)) (node (node (lf 11422413333) (lf 26862437380) (lf 11422413333) (lf 11422413333)) (lf 92725) (lf 30253883025) (lf 17347443321)) (node (node (lf 81439) (lf 17338278626332) (lf 81439) (lf 81439)) (lf 25952610969) (lf 17071128095) (lf 216337)) (node (node (lf 45437605) (lf 15417347172386) (lf 45437605) (lf 45437605)) (lf 34006723229) (lf 65393353) (lf 215361))) (node (node (node (lf 27555865229) (lf 210303) (lf 27555865229) (lf 27555865229)) (lf 6589010449) (lf 102985) (lf 34156441270)) (node (node (lf 78487) (lf 12388846814224) (lf 78487) (lf 78487)) (lf 8470160919) (lf 43589) (lf 17345864257)) (node (node (lf 8732818969) (lf 17475986539550) (lf 8732818969) (lf 8732818969)) (lf 5660817894048293914) (lf 33866273) (lf 217373)) (node (node (lf 14107824649) (lf 13768878748706) (lf 14107824649) (lf 14107824649)) (lf 17062194719) (lf 66446061) (lf 197963)))) (node (node (node (node (lf 77449) (lf 203103) (lf 77449) (lf 77449)) (node (lf 45701291) (lf 17344184225826) (lf 45701291) (lf 45701291)) (lf 8740696609) (lf 34288819919)) (node (node (lf 27829026447) (lf 25796575236) (lf 27829026447) (lf 27829026447)) (lf 23802499729) (lf 11688645605230604) (lf 129661)) (node (node (lf 25140476571) (lf 12527360033816) (lf 25140476571) (lf 25140476571)) (lf 7664855577) (lf 31769113) (lf 34559353537)) (node (node (lf 30241275545) (lf 13766999693346) (lf 30241275545) (lf 30241275545)) (lf 16793237045) (lf 125605) (lf 211245))) (node (node (node (lf 9808646661) (lf 216423) (lf 9808646661) (lf 9808646661)) (node (lf 8315629705185420) (lf 26781730) (lf 8315629705185420) (lf 8315629705185420)) (lf 34544646817) (lf 34557254321)) (node (node (lf 6203464102779016) (lf 17482160580684) (lf 6203464102779016) (lf 6203464102779016)) (lf 8457467243092136) (lf 58565327) (lf 6886012574028577854)) (node (node (lf 29704403605) (lf 11978138993692) (lf 29704403605) (lf 29704403605)) (lf 16255308313) (lf 16801634845) (lf 220075)) (node (node (lf 7894515137458320) (lf 15416541862946) (lf 7894515137458320) (lf 7894515137458320)) (lf 34007775931) (lf 16267923017) (lf 217397))) (node (node (node (lf 6044260869) (lf 203659) (lf 6044260869) (lf 6044260869)) (node (lf 6697148857535630) (lf 17486992433186) (lf 6697148857535630) (lf 6697148857535630)) (lf 22276404711493) (lf 65399477)) (node (node (lf 11422411269) (lf 30089954308) (lf 11422411269) (lf 11422411269)) (lf 5550549658663143444) (lf 28105347729) (lf 17347441265)) (node (node (lf 5155429569598862350) (lf 11978407429150) (lf 5155429569598862350) (lf 5155429569598862350)) (lf 33468803737) (lf 59096783) (lf 200983)) (node (node (lf 85543) (lf 17341499861026) (lf 85543) (lf 85543)) (lf 8740697647) (lf 33483510441) (lf 222127))) (node (node (node (lf 27421384845) (lf 221567) (lf 27421384845) (lf 27421384845)) (lf 15179472401) (lf 14320680929416) (lf 34559356649)) (node (node (lf 48053911) (lf 13763241591824) (lf 48053911) (lf 48053911)) (lf 5588619561984091158) (lf 30714389) (lf 34560932593)) (node (node (lf 13036175903) (lf 12529507520546) (lf 13036175903) (lf 13036175903)) (lf 25684698795) (lf 17622443342032) (lf 215327)) (node (node (lf 5335924987307509768) (lf 14044563013666) (lf 5335924987307509768) (lf 5335924987307509768)) (lf 25954186911) (lf 32408705709) (lf 216397))))) (node (node (node (node (node (lf 3412485) (lf 216399) (lf 3412485) (lf 3412485)) (node (lf 6486041818646664) (lf 16518473613346) (lf 6486041818646664) (lf 6486041818646664)) (lf 25954180767) (lf 122479)) (node (node (lf 10611335695) (lf 12528165338116) (lf 10611335695) (lf 10611335695)) (lf 15183667757) (lf 40525) (lf 9024343486091448)) (node (node (lf 24872563337) (lf 19354108944) (lf 24872563337) (lf 24872563337)) (lf 33201943223) (lf 102039) (lf 34560930497)) (node (node (lf 13036175901) (lf 14178781253666) (lf 13036175901) (lf 13036175901)) (lf 33738815131) (lf 17622442811552) (lf 208165))) (node (node (node (lf 102031) (lf 217441) (lf 102031) (lf 102031)) (node (lf 14642600461) (lf 16520084232226) (lf 14642600461) (lf 14642600461)) (lf 5769115597764849696) (lf 34154340014)) (node (node (lf 9573450028423176) (lf 16520352668676) (lf 9573450028423176) (lf 9573450028423176)) (lf 25950509737) (lf 58038981) (lf 34022996669)) (node (node (lf 12489864717) (lf 14176633766936) (lf 12489864717) (lf 12489864717)) (lf 7664849433) (lf 23655628181528) (lf 197891)) (node (node (lf 25946307225) (lf 16515789248546) (lf 25946307225) (lf 25946307225)) (lf 16794286645) (lf 27577895) (lf 220461))) (node (node (node (lf 9293627408781828) (lf 203117) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 14914706959) (lf 30091558946) (lf 14914706959) (lf 14914706959)) (lf 6803665794982048) (lf 9023792653377712)) (node (node (lf 7330465535301768) (lf 21215329284) (lf 7330465535301768) (lf 7330465535301768)) (lf 91699) (lf 58564239) (lf 34560929471)) (node (node (lf 29711743629) (lf 14039731160092) (lf 29711743629) (lf 29711743629)) (lf 25952612009) (lf 34015124125) (lf 198925)) (node (node (lf 84517) (lf 17478134029346) (lf 84517) (lf 84517)) (lf 25953659549) (lf 15194165801) (lf 210235))) (node (node (node (lf 6047406597) (lf 221561) (lf 6047406597) (lf 6047406597)) (lf 8386960790473870) (lf 13845172807) (lf 17077431863)) (node (node (lf 77335) (lf 34124350468) (lf 77335) (lf 77335)) (lf 5552520258781464596) (lf 30253879953) (lf 17347428929)) (node (node (lf 7824008820896910) (lf 14039999595550) (lf 7824008820896910) (lf 7824008820896910)) (lf 6768137019150488) (lf 34284617375) (lf 214297)) (node (node (lf 10351222039006754) (lf 24449674274) (lf 10351222039006754) (lf 10351222039006754)) (lf 17062723127) (lf 16806894125) (lf 209223)))) (node (node (node (node (lf 9705989) (lf 202067) (lf 9705989) (lf 9705989)) (node (lf 8175442375036040) (lf 14045636759586) (lf 8175442375036040) (lf 8175442375036040)) (lf 34275686047) (lf 17075330639)) (node (node (lf 41755279) (lf 22575337476) (lf 41755279) (lf 41755279)) (lf 15179469329) (lf 105037) (lf 17625670340792)) (node (node (lf 12664958429320) (lf 17474107491344) (lf 12664958429320) (lf 12664958429320)) (lf 6697699689188502) (lf 31769173) (lf 34560406257)) (node (node (lf 13036175889) (lf 16515252375586) (lf 13036175889) (lf 13036175889)) (lf 6697975103968410) (lf 125673) (lf 214313))) (node (node (node (lf 13628775931016) (lf 197987) (lf 13628775931016) (lf 13628775931016)) (node (lf 5408122769615898636) (lf 15420836846626) (lf 5408122769615898636) (lf 5408122769615898636)) (lf 25954187953) (lf 12955629021876272)) (node (node (lf 23794622093) (lf 33317506052) (lf 23794622093) (lf 23794622093)) (lf 32397157037) (lf 106063) (lf 9024618898766012)) (node (node (lf 5119330266396242956) (lf 16513104888856) (lf 5119330266396242956) (lf 5119330266396242956)) (lf 16257413685) (lf 13043542557) (lf 212229)) (node (node (lf 30249665181) (lf 12392873352226) (lf 30249665181) (lf 30249665181)) (lf 8201198109) (lf 31247911) (lf 216367))) (node (node (node (lf 44380809) (lf 213361) (lf 44380809) (lf 44380809)) (node (lf 5444222897855681550) (lf 17484844941346) (lf 5444222897855681550) (lf 5444222897855681550)) (lf 9020487663444128) (lf 16808995381)) (node (node (lf 11416121877) (lf 24172839940) (lf 11416121877) (lf 11416121877)) (lf 47802547) (lf 32401366729) (lf 9024756338244798)) (node (node (lf 7753502637241484) (lf 20964721692) (lf 7753502637241484) (lf 7753502637241484)) (lf 33468804777) (lf 114271) (lf 211217)) (node (node (lf 7125355013) (lf 14042952394786) (lf 7125355013) (lf 7125355013)) (lf 34007775901) (lf 65397481) (lf 209815))) (node (node (node (lf 9434640309819908) (lf 213919) (lf 9434640309819908) (lf 9434640309819908)) (lf 6589012497) (lf 54366919) (lf 34290921143)) (node (node (lf 24603603607) (lf 11564209947664) (lf 24603603607) (lf 24603603607)) (lf 8597655513548948) (lf 8459670569193616) (lf 17346912833)) (node (node (lf 4437326353) (lf 21233157150) (lf 4437326353) (lf 4437326353)) (lf 16524269083) (lf 17484870425758) (lf 203035)) (node (node (lf 24473325735) (lf 17066889341986) (lf 24473325735) (lf 24473325735)) (lf 17062196767) (lf 25030561946156) (lf 216393)))) (node (node (node (node (lf 18106885) (lf 201049) (lf 18106885) (lf 18106885)) (node (lf 20486200251938) (lf 26870321186) (lf 20486200251938) (lf 20486200251938)) (lf 8950050333482142) (lf 17074802223)) (node (node (lf 45956751) (lf 24185956356) (lf 45956751) (lf 45956751)) (lf 23802501777) (lf 28621389) (lf 34291971771)) (node (node (lf 7926987291) (lf 11840162645016) (lf 7926987291) (lf 7926987291)) (lf 94777) (lf 31762969) (lf 34560402113)) (node (node (lf 30241275549) (lf 11980286482466) (lf 30241275549) (lf 30241275549)) (lf 8740173341) (lf 121541) (lf 199979))) (node (node (node (lf 9802355205) (lf 209251) (lf 9802355205) (lf 9802355205)) (node (lf 31859237549) (lf 17344989535266) (lf 31859237549) (lf 31859237549)) (lf 25953661617) (lf 32409244337)) (node (node (lf 23798817421) (lf 14041880762412) (lf 23798817421) (lf 23798817421)) (lf 32392958609) (lf 29138447) (lf 17077952095)) (node (node (lf 29703354005) (lf 10878624218140) (lf 29703354005) (lf 29703354005)) (lf 8739115545) (lf 16801638989) (lf 216325)) (node (node (lf 30249665169) (lf 14042147085346) (lf 30249665169) (lf 30249665169)) (lf 25953662645) (lf 16270021223) (lf 211253))) (node (node (node (lf 13766483845257) (lf 219505) (lf 13766483845257) (lf 13766483845257)) (node (lf 32124526251) (lf 34124385314) (lf 32124526251) (lf 32124526251)) (lf 10353936901) (lf 25580319057972)) (node (node (lf 7121152517) (lf 27400356868) (lf 7121152517) (lf 7121152517)) (lf 8202250789) (lf 32401366673) (lf 17347443313)) (node (node (lf 4437323279) (lf 17475718104092) (lf 4437323279) (lf 4437323279)) (lf 33470902965) (lf 17070595615) (lf 218385)) (node (node (lf 47534757) (lf 24185956386) (lf 47534757) (lf 47534757)) (lf 34006719133) (lf 65393321) (lf 217409))) (node (node (node (lf 27560059533) (lf 211867) (lf 27560059533) (lf 27560059533)) (lf 15179472425) (lf 11547630686996488) (lf 127609)) (node (node (lf 48050839) (lf 12526286291984) (lf 48050839) (lf 48050839)) (lf 15986353687) (lf 59989) (lf 17345856065)) (node (node (lf 13027786265) (lf 11842310131746) (lf 13027786265) (lf 13027786265)) (lf 5660817756472759322) (lf 12393708112099360) (lf 218397)) (node (node (lf 5334235587691431944) (lf 24986547234) (lf 5334235587691431944) (lf 5334235587691431944)) (lf 17062190623) (lf 63298253) (lf 203083)))) (node (node (node (node (lf 85641) (lf 207763) (lf 85641) (lf 85641)) (node (lf 48847019) (lf 17481623703586) (lf 48847019) (lf 48847019)) (lf 8740172321) (lf 34288819887)) (node (node (lf 74257) (lf 26870321156) (lf 74257) (lf 74257)) (lf 32392961705) (lf 54893253) (lf 17346914925)) (node (node (lf 48838811) (lf 12802238989336) (lf 48838811) (lf 48838811)) (lf 16255315509) (lf 31756825) (lf 34559345345)) (node (node (lf 25946308241) (lf 14179318126626) (lf 25946308241) (lf 25946308241)) (lf 8202770973) (lf 101029) (lf 212269))) (node (node (node (lf 5509489161) (lf 219495) (lf 5509489161) (lf 5509489161)) (node (lf 8316454742348940) (lf 32241657890) (lf 8316454742348940) (lf 8316454742348940)) (lf 25952608929) (lf 9023792654438608)) (node (node (lf 7329364009621640) (lf 17488603052116) (lf 7329364009621640) (lf 7329364009621640)) (lf 8456436047761552) (lf 62759631) (lf 6886012574026480702)) (node (node (lf 29704403597) (lf 12390457426972) (lf 29704403597) (lf 29704403597)) (lf 25952612021) (lf 12252695611353164) (lf 220421)) (node (node (lf 18979) (lf 23380646946) (lf 18979) (lf 18979)) (lf 25416264365) (lf 16267922985) (lf 219445))) (node (node (node (lf 10339228165) (lf 213369) (lf 10339228165) (lf 10339228165)) (node (lf 8386960926004390) (lf 17350626701346) (lf 8386960926004390) (lf 8386960926004390)) (lf 22276404709892) (lf 66448053)) (node (node (lf 24334643861) (lf 26756100) (lf 24334643861) (lf 24334643861)) (lf 5552520258781471780) (lf 32405562061) (lf 17347441249)) (node (node (lf 5155429569598860302) (lf 12390725862430) (lf 5155429569598860302) (lf 5155429569598860302)) (lf 25952604825) (lf 66962143) (lf 202007)) (node (node (lf 7394316839) (lf 17478939338786) (lf 7394316839) (lf 7394316839)) (lf 8740697631) (lf 33481396905) (lf 204101))) (node (node (node (lf 27425579149) (lf 19354099716) (lf 27425579149) (lf 27425579149)) (lf 8737020457) (lf 8177095005538440) (lf 34559356601)) (node (node (lf 93847) (lf 14038120547344) (lf 93847) (lf 93847)) (lf 5588619149531696150) (lf 114375) (lf 34560932577)) (node (node (lf 4436800017) (lf 12804386476066) (lf 4436800017) (lf 4436800017)) (lf 25684698779) (lf 15491736379552) (lf 217375)) (node (node (lf 5335924988247821320) (lf 14182002491426) (lf 5335924988247821320) (lf 5335924988247821320)) (lf 34276212411) (lf 66443981) (lf 218445))))) (node (node (node (node (node (lf 5509637) (lf 218447) (lf 5509637) (lf 5509637)) (node (lf 8175442375036068) (lf 17068231524386) (lf 8175442375036068) (lf 8175442375036068)) (lf 34276212399) (lf 17075330663)) (node (node (lf 10615529999) (lf 21233155076) (lf 10615529999) (lf 10615529999)) (lf 15179471377) (lf 86547532) (lf 17625670871224)) (node (node (lf 6484940155332744) (lf 16512031147024) (lf 6484940155332744) (lf 6484940155332744)) (lf 33200369319) (lf 126615) (lf 34560926433)) (node (node (lf 8732815889) (lf 22570618914) (lf 8732815889) (lf 8732815889)) (lf 25145726619) (lf 52771) (lf 207143))) (node (node (node (lf 85655) (lf 218465) (lf 85655) (lf 85655)) (node (lf 14645746189) (lf 17069842143266) (lf 14645746189) (lf 14645746189)) (lf 5769115597764845600) (lf 34154060974)) (node (node (lf 9573452042476556) (lf 26781700) (lf 9573452042476556) (lf 9573452042476556)) (lf 23801975441) (lf 53840525) (lf 9024618900871388)) (node (node (lf 5118202441940609036) (lf 20423132184) (lf 5118202441940609036) (lf 5118202441940609036)) (lf 16255315497) (lf 113245) (lf 199939)) (node (node (lf 30241274521) (lf 17065547159586) (lf 30241274521) (lf 30241274521)) (lf 8740166173) (lf 29150791) (lf 210223))) (node (node (node (lf 40182409) (lf 209261) (lf 40182409) (lf 40182409)) (node (lf 5442533085787212814) (lf 16522768597026) (lf 5442533085787212814) (lf 5442533085787212814)) (lf 9020487664496816) (lf 9023792384942256)) (node (node (lf 76309) (lf 22559081476) (lf 76309) (lf 76309)) (lf 7933291059) (lf 62758543) (lf 34560925407)) (node (node (lf 6625678181607564) (lf 14177170637852) (lf 6625678181607564) (lf 6625678181607564)) (lf 25952611993) (lf 33881701068) (lf 206093)) (node (node (lf 7125357093) (lf 12531118139426) (lf 7125357093) (lf 7125357093)) (lf 34007775925) (lf 16267907625) (lf 215355))) (node (node (node (lf 10342373893) (lf 199555) (lf 10342373893) (lf 10342373893)) (lf 90673) (lf 43775463495) (lf 16271593015)) (node (node (lf 7390114327) (lf 10464696741904) (lf 7390114327) (lf 7390114327)) (lf 25414690453) (lf 32401363601) (lf 17346916977)) (node (node (lf 7824008820894862) (lf 14177439073310) (lf 7824008820894862) (lf 7824008820894862)) (lf 95803) (lf 66961103) (lf 217369)) (node (node (lf 45961895) (lf 15417615608866) (lf 45961895) (lf 45961895)) (lf 8740691487) (lf 15195216429) (lf 211273)))) (node (node (node (node (lf 18094597) (lf 205139) (lf 18094597) (lf 18094597)) (node (lf 8175442375035016) (lf 14183076237346) (lf 8175442375035016) (lf 8175442375035016)) (lf 25683648159) (lf 17075330607)) (node (node (lf 45949583) (lf 14179318126596) (lf 45949583) (lf 45949583)) (lf 15183667729) (lf 24418885) (lf 128635)) (node (node (lf 12665898740872) (lf 10740648392728) (lf 12665898740872) (lf 12665898740872)) (lf 8668024526163094) (lf 25471513) (lf 34560406241)) (node (node (lf 21650815641) (lf 17065010286626) (lf 21650815641) (lf 21650815641)) (lf 96829) (lf 119493) (lf 216361))) (node (node (node (lf 70153) (lf 202083) (lf 70153) (lf 70153)) (node (lf 5408123594249619468) (lf 27675630626) (lf 5408123594249619468) (lf 5408123594249619468)) (lf 25954185905) (lf 12956660217206832)) (node (node (lf 23798817423) (lf 33855425540) (lf 23798817423) (lf 23798817423)) (lf 32392960657) (lf 29138503) (lf 8918858818762940)) (node (node (lf 5119330266396239884) (lf 17062862799896) (lf 5119330266396239884) (lf 5119330266396239884)) (lf 7664325145) (lf 16802691661) (lf 213919)) (node (node (lf 25946305169) (lf 12530312829986) (lf 25946305169) (lf 25946305169)) (lf 16793233965) (lf 27037223) (lf 219439))) (node (node (node (lf 52769417) (lf 215409) (lf 52769417) (lf 52769417)) (node (lf 5444222897855679502) (lf 32241667106) (lf 5444222897855679502) (lf 5444222897855679502)) (lf 9020487395008672) (lf 16271059509)) (node (node (lf 7120103941) (lf 24441799684) (lf 7120103941) (lf 7120103941)) (lf 48851123) (lf 28105872017) (lf 9024755801373886)) (node (node (lf 7753502233798796) (lf 16513641759772) (lf 7753502233798796) (lf 7753502233798796)) (lf 33468804761) (lf 17071128143) (lf 213265)) (node (node (lf 10277415978813986) (lf 14180391872546) (lf 10277415978813986) (lf 10277415978813986)) (lf 25414687389) (lf 63296201) (lf 211265))) (node (node (node (lf 9434640312967181) (lf 215421) (lf 9434640312967181) (lf 9434640312967181)) (lf 15179472429) (lf 103111) (lf 65400503)) (node (node (lf 41759383) (lf 11839088903184) (lf 41759383) (lf 41759383)) (lf 8597930391455892) (lf 173140) (lf 17346904641)) (node (node (lf 8732818973) (lf 16513910195230) (lf 8732818973) (lf 8732818973)) (lf 5658706694147429402) (lf 115297) (lf 212253)) (node (node (lf 86569) (lf 17341768297506) (lf 86569) (lf 86569)) (lf 8470158879) (lf 25028950530092) (lf 218441)))) (node (node (node (node (lf 4686138626356023301) (lf 203101) (lf 4686138626356023301) (lf 4686138626356023301)) (node (lf 20486200776226) (lf 16519547359266) (lf 20486200776226) (lf 20486200776226)) (lf 98881) (lf 14925209135)) (node (node (lf 54345359) (lf 24454392836) (lf 54345359) (lf 54345359)) (lf 32392961709) (lf 24418829) (lf 66188986)) (node (node (lf 37864618011) (lf 11977602122776) (lf 37864618011) (lf 37864618011)) (lf 8739122741) (lf 31769161) (lf 34560393921)) (node (node (lf 21650813585) (lf 12530044393506) (lf 21650813585) (lf 21650813585)) (lf 16794286651) (lf 121509) (lf 203051))) (node (node (node (lf 5509485061) (lf 210279) (lf 5509485061) (lf 5509485061)) (node (lf 6626779844921484) (lf 17482429013026) (lf 6626779844921484) (lf 6626779844921484)) (lf 25953661601) (lf 34557255345)) (node (node (lf 23798817417) (lf 14042149197870) (lf 23798817417) (lf 23798817417)) (lf 32397157009) (lf 11759152057322510) (lf 6886012574028586078)) (node (node (lf 21650287245) (lf 11565820560412) (lf 21650287245) (lf 21650287245)) (lf 16257413673) (lf 12504570397) (lf 218023)) (node (node (lf 6766484524183696) (lf 14179586563106) (lf 6766484524183696) (lf 6766484524183696)) (lf 25953662637) (lf 15194181193) (lf 212277))) (node (node (node (lf 72205) (lf 221553) (lf 72205) (lf 72205)) (node (lf 32124526247) (lf 17074673999906) (lf 32124526247) (lf 32124526247)) (lf 11427678725) (lf 66450165)) (node (node (lf 11416119813) (lf 27669316612) (lf 11416119813) (lf 11416119813)) (lf 8202250773) (lf 30253882057) (lf 17347443297)) (node (node (lf 8463857175) (lf 11566088995870) (lf 8463857175) (lf 8463857175)) (lf 24877814425) (lf 24064726703134) (lf 220433)) (node (node (lf 47536805) (lf 16516862994466) (lf 47536805) (lf 47536805)) (lf 97855) (lf 61182633) (lf 219457))) (node (node (node (lf 27560065677) (lf 215423) (lf 27560065677) (lf 27560065677)) (lf 8737021457) (lf 31327621769) (lf 6777925770117435448)) (node (node (lf 48053911) (lf 12801165247504) (lf 48053911) (lf 48053911)) (lf 5586648824694721558) (lf 43541) (lf 17343758913)) (node (node (lf 8732818961) (lf 11979749609506) (lf 8732818961) (lf 8732818961)) (lf 5660817893911712794) (lf 34553052833) (lf 220445)) (node (node (lf 5335924988247821348) (lf 15418152481826) (lf 5335924988247821348) (lf 5335924988247821348)) (lf 25954186935) (lf 63298221) (lf 212301)))) (node (node (node (node (lf 102025) (lf 211297) (lf 102025) (lf 102025)) (node (lf 48848043) (lf 27402475554) (lf 48848043) (lf 48848043)) (lf 17331157561) (lf 32409231023)) (node (node (lf 6585328141) (lf 27407194116) (lf 6585328141) (lf 6585328141)) (lf 25950510737) (lf 58041037) (lf 6849983639570143324)) (node (node (lf 48839835) (lf 13214557422616) (lf 48839835) (lf 48839835)) (lf 8739122729) (lf 23655631333448) (lf 34557248193)) (node (node (lf 30241275537) (lf 23107491874) (lf 30241275537) (lf 30241275537)) (lf 16793237037) (lf 16799288625316) (lf 215341))) (node (node (node (lf 9804456457) (lf 221543) (lf 9804456457) (lf 9804456457)) (node (lf 8316454338906252) (lf 33317496866) (lf 8316454338906252) (lf 8316454338906252)) (lf 34544644785) (lf 9023792654438576)) (node (node (lf 7330463521249416) (lf 19336273924) (lf 7330463521249416) (lf 7330463521249416)) (lf 8457467243092112) (lf 54894223) (lf 6886012573489609790)) (node (node (lf 25408383629) (lf 12527896904732) (lf 25408383629) (lf 25408383629)) (lf 24878344873) (lf 34016180941) (lf 222127)) (node (node (lf 20003) (lf 16516057685026) (lf 20003) (lf 20003)) (lf 34006726317) (lf 14119899689) (lf 210231))) (node (node (node (lf 6047408653) (lf 214393) (lf 6047408653) (lf 6047408653)) (node (lf 8385998717799566) (lf 17488066179106) (lf 8385998717799566) (lf 8385998717799566)) (lf 53842629) (lf 33888004788)) (node (node (lf 40972437) (lf 32241632260) (lf 40972437) (lf 40972437)) (lf 5552520258781471764) (lf 30253882001) (lf 17347441217)) (node (node (lf 6696047194221710) (lf 12528165340190) (lf 6696047194221710) (lf 6696047194221710)) (lf 33470902953) (lf 59096735) (lf 208151)) (node (node (lf 13836767783) (lf 13218583964706) (lf 13836767783) (lf 13836767783)) (lf 17062723131) (lf 17074703667368) (lf 202055))) (node (node (node (lf 27425585293) (lf 20427845636) (lf 27425585293) (lf 27425585293)) (lf 6588486161) (lf 15969948371080) (lf 33485083321)) (node (node (lf 78361) (lf 14175560025104) (lf 78361) (lf 78361)) (lf 5588619561984085014) (lf 126687) (lf 34560932545)) (node (node (lf 8732817945) (lf 13216704909346) (lf 8732817945) (lf 8732817945)) (lf 33738815155) (lf 17622443341984) (lf 218399)) (node (node (lf 5335924988247820296) (lf 25791856674) (lf 5335924988247820296) (lf 5335924988247820296)) (lf 25954184879) (lf 66443949) (lf 221517))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x538d5ca21350db4368fee24d4ea73a9875629c94e2097584f3378d15612c85255e976d5f7c12e23697dd611c56a061584317f849e3e0cf824308f5560fc3ce04a84c560ecc3e245507717f8b6241d8f8560dc196097583313c885160bc3ce04c84c560ac1d6609c80a04a82cd608c97a24550774299075607cc2a35f581b3788c61605cb520fc58131d4884d603cc4e320580b011817d083c1ba083580726c899a245580356a83fd5ffd0ee35f57fb54784615fdc9aa27089155fcc0be11457ef1e584813f8c9b22454e7f39f8fe13fdc0e25e74e6f24d8e6e3fd57eb0ed80595f9c7c221057e326889ba24557df2b189915f6c1360b357d71588185397c2de1d18855396ce5e396802d5f4c04200d81855f3c23a0b04fdb4298fd954bc02e54b8f155f2c3360b357c71f285fd5f0c6820854ed34148ed15d0c9ba5d057bf2c1893e2bf57bb2c289762bf57b73718c1a31857b313d810605457af3c783fd535c06e06794d60ff4f1b37187d65cf88513aac0ea5e74e7754d8f15399d09e42a8e6639d8f1a3aa83fe00681555eac3fa5e9d67e12754d753582015e8c9363a790da3fb579f047852a05f579b3db83fd5e5c38e1d085c956ad5aa3c64fd723a8fd6318579303881753dbcf6e4368f153b7c25e3b788495c7c51e5c7578f333864633b571f2da8c125c78ced54fcb7a33383c233b953e0fe4f1f4298f1d5e2cfa63998f1a5e1c3fa00483ed5e0c69e5dfc1e2087560f2a98aea5838c6141bd0e635f4e833a0906e2d8577b3858ac22c157532d8975231555af3038c61439d5ae43957770f0863e1f195bd5dcca7e2c2576f053800a054576b3878a862c257672a28d5d17dc58e1c885b617d8f7e3da57633aa83fe39d8f215d7d57221255bf56f85fd5d6c9ae26589155d5cb62318975356b906d5d3c3fa5d2cb623c490ea41b574726b97432a08b095cfcd7e5ced4e63e7573726789b6245573326989be245567b3c6967a118572f54483fd5cac80a13157272fb8c815c8c33e061571f43190a2318571b07896a95c5c7ee167571303995415c3cc823238e1231356075818ad95c1c0ea5c1570b26d9542061894e01288f95c1c5565505703047853e573894606156ff14c96fb0f384195bdc6c656d56f324e88fd5bbccd628456eb32d8d195b9c0e605e56e32a089555b7c0ea153817d5b6c74211456d730d89915b4c56a1064ecb3998ec95b3c99e24056cb38a8c8d5b1c56e26a81855b0c4721bd85a15afc3ce10256bb07e96095adcb3a23e56b32fd89555abc6c608655a32a095a15aac7fe1884f3b3ce84595a9cc3e32256a3388969f32b8d195a6d57a214568b1d096895a5cda23224f3b3ce969343690995a3c74e5a2c8565a1d51e114568338f8b053dfd0ea3df567f3d38f1159ed0c23cf565f14e965d59dca7e2bd4eff39d8efd59cce0e313566f22f890559ac1862518175599c3d2105566314d965f0f38411432ce7e432565b2a18d61595c12215896530da89a6061564f1b1821d592c7ce12356472ae8af5543c8525438ced3bace763ba564315a8c8d58fc36a58ec56206256373aa905242a562b269836258a56334308f8158bc9a60da962b0498185575ceaa575884d589ce763aa476b17885da1da85a1588c496587cf4e3a6561b23f897224156172ea841d584cc624288fa9583d04a428d0a6428560b04783d60164f5b39b8f593d3d0ea3d356072018621580c35e1a3820d43dce7e43d55ff0d7957d57ecdea1f3885157dc35e08355f31db843d57bc4321304cb332c85e157acde231955e731990af39f90ad577d5de23d55e31e185e1577cb1e24055db1f18dee21455d739d8fad569ca8a56955d323788f5573c11e14f8175572cfae571d05241350bf43090bd55dcf5a55d8851570c17625f818956fc85255cd5723df551b1a982213b7d51a3b755bb1d2884556dc36208755b33d395af43a9095535d4d63c74fd73f595ab430909d569c7a632c8d61568c35626f8b09567c32a566caca2bf559726c959322f88f9563c802188558b1ae821d12ec7f2149843212e55873858aba2bf55830a882921e0823d55fc6c2087557b3a995774298fa9553d54e0ad4ef343a8ef1235c8d623c557343a8f9d55bcfa255ad0da3db55672ea956332d8d11557cd122cd8415556c3d21885557054955325b8e9a43a9001553cef243a8e99552c35a0a8554719b80660ff55430628032060553f3c790a6431553b1458c6554dd0da3ce5533055802e3a7952f4368e59543d50e42f552b3c88fdf4148fdd415ce7e4154df737d8c79549d0a63a950433b790da410552314e8c81547cf3a546d0da3e855171e38e2a35855133c6950f4308fa5542c0a223e55070c2866e21555033898b0953fc15223a8fd64308ea153ec3f253dcea253cd0c23c654ef4368edd53ac71234c4f8b43a8f89539d0ea4394f4339b8f41538d0a63b954df4308fd5536c7a212054d74298ecd534c4c61fc8439533c95a24554cb1428c65531c4f23088c61) (ReplayFast.packedGroup 6 0x38e8b09083c3460835a3f03a9541682c1e60d8808e08781e60d8808e1ad9a0968eca825ac5a230d49a21663c33e6635a37046832205e5a33079808e57f5a2f1f0848d5cac12a5ca5a2b5878499689c4e65db5a230399a1f270856e5505a1b1af8e3a34556b303b96b1685c0e66555a131ad8215655c9c215a9541546c34a54656f35bc9955683c94a24f99fd682c1c608442930a582921ea80f9627c6b634355d302481e60d890eb1ab821d434c55e32150cf034839239650c307996f52bccd522bc8d5d42dd52605550a70288bb9424c9c638c8bb231e507f1f099f112fc03200e84bd41ec4fe0fc50732718b9e23c49cb2728096574506b0c6851205550673958fe52eecbba23f50633868d19417c51e627505b37095ad414c66a0ff503b0f083f9405c1de0b04f9b28188fd001cf9a0014f0b3e68f093a4cf9a3a44ebf3e68ebd402d03a4024e8f40e8e8d3f1d03a3f1501342490153eed0923ee4fc34248fc13ccd0923cc500f42d9011394d0b63944f0742d8f053aed0b63ae4fbf42d8fbd400d0d24004e4f4348e4d3b5d0d23b54f2b4348f293edd0ce4034e734338e71392d0ce3924eb34338eb12d8cfb62d84ff33ed8ff139ecfb639e496f414896d24dd05224d4e634148e613ffd0a63ff4e6b4298e69408d0c24084e574308e553fad0ea3fa4b6341f8b61409d07a2d8502341c8b612c4d06a2c4501f4198b11405d0622c450134178b11403d05a2c449df40989dd402d022277500740789dd400d016277496f403896d3ffd00a25b4ffb401896d3fcd01225b4feb400896d24dcffa24d4fe73fc893539ecffe24d490f3fa890d39ccfe6243402f39e802d398ce7200b4e57398802d001ce560014e533948005393ce4e0014e4b392800521fc36621f56071a496055bec5225be571f379971d535c65e53545f71ec85f5681ccd662f55fb0bd95f9576c2f6576550737a9505551c512551579719497955bdc0a65bd570b02597095c6c68e5c659cf02399cd66dc36a66d446f149846d62ec1e662e59071a99905680c1ea643582b0cc98295f7c9965f7562f14f962d565cb9e56559ff02795d1598c09259856570249655559c6b255943cb0df83c90e8c37a0e8439f0de839d0afc80a0af59fb22f88de23f51ff51691fd56cd5b21244a0b28288fd67dce36346580f2fa89c25c0980d67cc10661d51af51691ad67bc54a0e9841d5a4d69245059eb5169465102c40a2c884195a4ca1e621541f516941d588d6220544fef24d8c665a48fed679c30605359e3079821d516c0022c39145450d1420009459677c792518c0ee120514b245914a00094614cec04659a511f44780024ce59db1e18481675ce0a3645717188971618759d36598915673c1e25825043410825121fc9be08782121a981c603995a221f8189672cda241359c721f885e36759c3041814d66fc1aa09759bb38f993966dce3e2748b01439cd7e4398c5d5adc04a01196b566cd04a2ba59a314999a166bc0c2055446f1db843211b59ab331974d0b2c8120b259a72af81f260959a31af8baa5be56b75ad84115e4c54e5e44e6b39a802d667c922319599b02b814d665cba623f599324a825d663c9be2af811a2be895205e598b2af9929661cba20e9965d5d9cd2a5d959832ae904d65fc1ea1a5821d65ec9ae65559672e7996565dc0ee0a8597306382a165bce325d0596b0ea81c5659c9b265557ab1f397a9557c69a55759631a6984d657c3d2016595b2e8853a5978b2e323564729f9645655c8de24059531e6994f2a282a1652c9d2060594732b8b3d650cfaa210593f077833264057bf0d9821628097bd57cc47657c84811daccb61da41f72af834207d98e564ecba232359372af83422c15933149878619e87fe22350e33ed90e164bccc228458f70ca98f564aca820ca8af9646cabe0ca8afd581ccde284958e581504f2c1988a2bf4d6f413991a35b592738d8c8d648ccd6647ccae34157cf2af834263d82ce1fd97cd646d05243c59173c583fd644c01a0ff590f33898bd642c6c238d8b9a34558d30d98e162ae98d256159070d281ba08559032b598fd5d1c35a5d158ff20482cd63ec7f608e58f726b98f32a098ef2af8af963acfaa2144d77214973a35d58e720082cd638cabe0b358df0eb8bee2e698db32d8b3d635c7fe13158d324f8b05633c43216758cb2d483f9631c0e62a083560a858c32e78c8d62fcaba2844f734308f7162ec8de284586f0e9986d62dc80a22258b313d8c1e31858af1f2862e21258ab5e88155629ce32628cb9a32357ef2ff97ed627cdee0c6989b319893205558973808c3a31f58931ac8092107588f18f8851622c93e2455887245891a620c90e3fa901b42d901a277587f2b588220b3587b1c7847d61dd76e587849d5afc5225af58731f0885161bcba2154841d61ac0a226b88de577586702c8251618c2e25db585f1ca884d518c912518585b244928d4e7c9124e758571d3825d614c7261b756432709641572cc7e2508c89)) (q (ReplayFast.packedGroup 6 0x6d596723205a9b300854a0e999dd67ac3aa6b0594b0f19875632c3d219f84155eac9d22e8856a2c08186383804604784123138b2e32056171af9615519d8ca318539f29a939d450ce3e1568bee271cb9e2718c8d447ce323464f07621945a3c1914244783626d78915517c0922e883a605f941f01184114fecb5e0fc536f2dc83be305930b0fe92cf56a8c61492c56e652514b4339b09447cf0646b9142516988624589ca507911e01c807649294664c2511f62199ea45291ae24591423c189ca50788ae26f945a6a693fa6b79b6e079808e084821e663818e18a92ce6da930a2e2936e447839264580ae550817a04785754dbc91603a8eaa05e8102517936e30583be5ea5b6b6db98863c191425168916272941e519d0c25195b5f2729b7a5075adf67a914a4508f0624589be133850a55080ea4475a9b62189164508f06272941e5169b3a6de59eb24598864508f06272941e51689be2fa9466616ce322e698a65438c7a1518c4d543caba3838b0551accc61f5950d4e7cbc63738fed4a3cbc641951ff1b0908738e9b922c14f074509b6e46b945a621891647f9b36246941e22b806a3c1930a4a382d60d983360d393fa1449ade4529a9a39c985a42181ae02c815627a89e22888e9e6ee99ea53b939e51b825e32d946a1c78bfa29f8e1e3585adf46b806a62188ae245945a4b3985a51991ae02c988606b914224589ba2fa85125168e322e698a66d78ee651b9ade51a5b5f46b945a5498e6a0508392041911e14b936d6b7ca7e32b8af627f8d0551bc7566da528f621945a46b89163c1930a4509b3650781e66b7914a6eb93fa6a6946e0bb83024b3928e2af904e5198916246988639c908622b9bb2387939e51a81b63289bb951bc916246988639c90862e2851a01a88ae27a89ee6ee939e51981e624586b66ec821e616803e02c9a06055946e3ab8dc66d75bbb2e2851a01a839619483fe3c88f163c98fde398956a42b88ea02d85ca2d3874a6edcbe23165bb306e9a116ebd4661b09bab38e9b9f4139b9327f9b7d6b7c91626e9b9e4fe9ade0bb83024b3998a4a35adf2459ba201a988622b946a51989ba65b8b9a6169b9206b80b229c875632d825e4e79ade3b95ba326e950329f95016e7c91626e8bea6219a825194f0746b891662191426cd941e01a88ae246945a0f79b9e0b583660d393fa6e8914a147890e6168f0606b80b227881563a794ee396825e1d387460e75ba3621945a4509b9e0d3809a2459b3650781e62e89ba2519ca225195ba758981416e8c6c638c821a3468cb60715b9f02689164509b36079945a59394666218a225075b6f6db89156e6c1ce0805b972f190d96e4ce3234189fe2c15b8f0e99ac16e2cd621e580f16d9c9ba6d95b872e988f141cc8de22f90716dcccde2845b6f621945a4929b6e6e1941e23788be23c8ba66dc5b8728998856dbd88645089ae6db5b8338e86923379b7f3458b1a3435b671599b656deca264925b7727f8d156dcca2a5195b6f289941d6daca720975b672fa99b96d8cc0e3f55b5f42b95ad6d6cb5617f5b572fa855264e5b532af82c16d3d51221157130d597116d2c7ae2255b4715999396d0cb4e3165b3f1aa96e96cec1e6023887d6cdc8be26b99fd562c09a5625b3326f9b2f0da9705272c8be2725b2b38f89ba0da8b0a2549a1d6c9ce3e26e8a820d68b096c8c0d21428bce6c7d0da4269b1b3198b423175b1739e8f495adccba35749cf2738b9e023856a5ad817e061834603f83a6104805624058930ea98916c4cbce0e490656c3c3924338f160fa514345089156c2c3923c583f16c1cba61aa96a16c0cba65a85aff1d5825d6bec6c661b5af70f386c61025af30879aef086834a0715aeb1ae85666b05ae71e8847d6b8c38e2f490656a0cb9a6498e3664285426a08c796b7c39639a5adb22f9aa32eb88fd5a4c4ea3185143621945a45096922869465579d5e63c956936219142516969249299966a857af00697ad6b5ccae3889a59665c8de22f809e6655ad358d97b16b3c71210f5acb23788be26d8bae5425ac72c884816b0c41e00e840d6afc3465c45a170d19a156aecb5a0fe5ab70e984116acc08e0d781856abc10613981516aac9463235aa739a8ee60975a2b13b81061f39a2a0545aa3285941d6a7c3be0fc5a9b516945d6a5c8de0279595649cb9a6495a93077990143dcf6243d981d6a0ccd63134a0b2e98a0e6a08a096a1cbae6a1841d699c0a615a86c6699841e2838b366a25a8f0318bce62a505f54990a24175a8b1b18d11418ccae4185a872ce83aa0718a0a0865a832cc8d1169fccde5595a7b0e997ed69dc8be26d99fd39dce761145a730248baa69bc3aa5995a6b0e9966140ec64a40e5a5b1e69a59699cb9a15a86c6107996a086580f3618a115bfc56e2fa8ba202496423208e12313980e22096fd698c8de0259595697ccd63415a5b2a28d61695c8de22f89b223c5a530ea98d9693c56e0d48181692cdce34f5a470e499173969915690c36a) (ReplayFast.packedGroup 6 0x59954226d8e7328c8e89059c0022c391560df837a05985621559166448815e31683f20fb9c060218676197913a4569b0644a415f2c380022d98b8a5649139036c0ae2c380025cc80da39c977a04081220478916516912605791360da963e687818a45991561339bee3d594f270590fe703862a19d90864565c176ce8915057cb0e000811e449973205784ce13c84e21359156446945e448415f2c380025cc9c1e443811e44987ce048891644f9c163d58f5a53c8faa05795420b583620d590fe69c91027038852709911a36891226d5908e455415f44f8f6242b8f5653c8b0e000811e4498122516891601297320df837a0579c4a4559c4615a959645691663a29c4f19b8b8e0fb5c4b308979e3175c3322f9b095e7cb0e0008de6376915a70e915d5decb0e00080ae5cc8e72707910e0df837a05f817a13382d60da83620d5913643f910269c9c4a448979e153855e449916645587ce4238faa3c78f5a0fa9c0e021891644e88da5de508f2c38002210908e214871e1d5872a1d1915a3688dc6457913244a8cb670c9115712c0ae39c973205e835644080022c3836a44d817e13380da7124b0338b8a862c05c3334a8bfe3545c0b70c884139cc09245980963a28e720da9c0a05b83560d897322c3800244d915643f910271391222fb98a6714ca3a4565c4f03680ae13e9c4b0359c2670591113a2cb0e000913939cce72036973202b8b0e0e0837a0009c0a44d915655084ce157964a4488f1654d84561c787521d0915e44a8e263a28cba2f98d61711d7322448bea6165c0b01780da2c3800244d803600f9c0a0de8b8a0df83f63c990ae1458b0e0009c36319915a3719a064454e73025809201780da5cc80ae2c3837e0de800200c9542459913a49284ce14f91564498b8a0fc8f2642b9c463c18c5a3078e71711cc2231650875cc908522ec00223a8a2622e8fba4015c4323a8a2670fc8d23f0900570eca7e6fe5c37145837e0de8de62e18c6656a83ed70ccfa63dc85b570bc36a4925c2b2ad8991705cf3e3cd94f23d39c15709c3820de874e115577b0e0837e1f384925dccc0a30789922b09115423cde619c88513a4c9124444e8b29f8a8644480d64404e735de9115036c0da24c911202b8bdf5cc8b0e00091360da9a1e5c19122701844b38b9771036c9325cc80ae04e8b0e000844a0368e8a3a4908e2f78be239c851613c911a4499c230249c1939ccdda39c9112507d7322c3800244889ca44e9c223d58f6253c90ae592979e44994c62d98b8a446854e5b783a65075c235cc913e70883620238179708cb0e00090fe272914e28991396fbc3820df9bed441c756215444b24c911202b844a4418f1e3d69c15707c11a0cf8179706c11e14d817d704c3820df9c11705d64a244800246b97322c383820df913e05e817e0d8833e69c90fe4589c0e44685364499c131f381121235c0f2c3837e0de80020fa83ee0218b6659b9139592c37e0de805e0249c0a0fa916544fcb0e0e0837e0008102047811a449964a45851132c3800244f51073ea844a11380ae44197322c380027029112703817a047811a45887ce4495113702862a4449c0f0d89a7318a8b0e00090fe19c865619a8642456912a4469a7244b51135cc911205e811a4585c0b2c38002024808e459866a43f51672c3800244651135cc9112368884e0b98b0e00090fe02399e1444cb0a2a08a7e44291020b7884e36c9165440cb0e0009101442cb0e000915d441c9123ea844a1139732000910a211884236882d62c28a82700904e2af8aba682916244582de36f9105442cfaa112844e44282d62158da20cf87ae45887ce1f587c61ee91162ae8b0e000911244991323658d9e30e8d2a70151132c38002338912d442c44a11380ae4429c0a4449115702ce0e37e9c072c380024578bca45551131eb97321f59162046817a00d98e1442c9123ea97322c28a8229f910a21587ae5cc911204681f263851130009112459d1162ae8b05458cb0e000910d444cdb21f59111445cb0e0009161442d7320009c024138abe2ae8a02023817a084821e04781c61a0910a0b787ce1f59165442d10a1f29115700cb0e00090fe0bf91016ffd7326905bfb3878b0968bc3820df9a2d6fdc3820de8bce1165bf313184ca14984396fbcc2212541a70de838606985c16fad6f22459be728489762405be302596f2240899e2455bdf1f28ccb33285f104dc13620282cd588c10e308837e0e096216f6c10e0df8382125536f13a936d6f5c79a1e580fd6f4cfde4095bcf38e86c22275bcb270856e2fa99255bfc9c25bf5bc70f083f56f0c9ae6c242cb2b282c9566ce165665a9f2dc9a9d6efc38a54c55e30eb95e16eec3c23a05baf3e28f696e9c75e1174f676e98f2119ec5e2177867a1684f333cc8f655b4cba25b457d702497d56e4cb9a4475b7b1e98d611ddcd62353877634c5b6f6008c616dac3925d8d7620555b5f26c8b9e6c2c90600f88f165dc79265d5adf085803608859871549986))) (q (q (ReplayFast.packedGroup 6 0xa991620cb90fe0669d023688dde0dc9939740cb0e00088522678fae3028eea320946e0dccbe645742a72b7837e0e180920008b0e73e913615a9ce244987c20b59cee2e896960a98372699915a37a9bde26795764458c0a4518ace0489cff23889915a5c3820df8f863df8f5a3e784922148c0a5a55cfb2c3800273dc36a0d79cf358f9151602c5620248ba26d18b2e2fa8bee10480fe6025cef0008b0e73ad732739dc6a4545ce32c3800218a840a0f4912e191862e456912a67acbaa67a5cdf2988e91736dc8644557230469721735cc0a70a5cd30399a35733c1de5935ccb2b08991731c1026fb5cc330883820de845a3d290ae3165cbf2ad8b0572ec3820df848e25a849172dcb9a3225cb30e0837a2f4845972bcb663195cab3818d154b3dc7e2e292cd729c0962415c9f30883820de9c9d728ca0e6df5c9f2f2845a3d290ae31755e70df837a01780963a28b8a57983f1726cfde22e49072e98905725c37e0de805e02480964598e8a2e283f156cc3820df95b231755ff07995fd724cf5a128420f078820d723c11e151817d722c4e255d5c872b3899155dc7ce55d9c11720c6965565c7f1458efd058c37e0de85160fb40db0368b0e0009152058963d71bca2a453499f0e0837e091d576124416326780da0008b0e4548246455816244d80ae0239c720489c6d71ec3a671dc6c66b05c73023945a7119c6f05f9c6b5cd9c25715cb0e0008856213862a1eb87c644b99ce07883d62818621711cdee2c383820df8002040804a047811a449910e13c87ce1238f6242b94c66a48b666f89139707c3a6120499f03680022c3915270790fe267862a0239c46079821e05c95de7095c4702b80da0008b0e454816244d824670790fe26794e22388915538c62a02384ce0008b0e4558dee244945a711912614d852a459912219b865218f915a44a912e67381e20f5820e440830a1d397820cb910e2a8914e2818a5a1888aea1eb94e1711c912516808e13380022c3915637b8c2271194c63178b6659b8bc2446854e4489c5670181725cd893a3a28b824568cae2cf83aa44a862e65f912d711c62a02384ce4258f4e7049c46458817270dc1d6087499f2c3800270790fe02380da454816244d80ae26782d60bd9162046817a5cd8e8a03680022c389b76a49151267cb0e00080da454816244d824645589b645189124448932267916670d915a6a49c6744e9c632379c5f2e99be1716cc6a44e499f0008b0e26d914624491120489c1e43f808e036915202b854e44880d6440834605e899e709ce8a6a4cb0e0009c5926dcb0e0009c1e43f808e13380da454816244d82464558dee02b890a4449c26446854e14d91224499c5626d9a91716ca164535c27242911213380da0008b0e4548dee0df837a59b83ee3c98f1e42b8faa31994c62159126113852a448566f2c380022d98b8a44e89b659b4eff0df837a2e283ed31ac99e092c8da57742470008b0e036915202b97f670982462459112048817e05e855e44880d6440834658f424770997f60008b0e0589136036915202b891246b8bea31a817e0628102047811a0b591264438aa21f39c1e43f9abe4409c5a45984e244f8f5e3d695c63bf8faa0ad824a0918aea5418da26289159716cb0e00097f605f811e449945e64e912236884d67154c6b03680022c3915224480ae70997f60589136133855e15191224499c5a31b8c6a313963e244800246b8b0e7158dea377915a648915d716cb0e0008546449855e44884ce24491ae2fa97f656490fe7158da237a8c7a2e69159715dc463d68faa2c38002712817a046804244382f61f3885218a821d712cb0e00082d60cb834644391021f3874e2135c4744f9c1205e832e4585c270008b0e0368e736069151058c0da0008b0e454816239c91565fd856e6ac963d39cc0da0008b0e4548e72606c0960238e8a28c90fd573c1126fb4e7305880da0008b0e45480ae60695ce05f817a155853e0ce835e0d49122449910e43f9102035911224491ae3088aa20448e726fb88c625b8f5d573d5ce18a80022c39c1e43f835e6785a934538a163a255cf0008b0e05880ae70790fe0d781761589166573912660680da454837e0de9a92245911226789323a28b8a0fb8f2642b8c66378915a079957d6a4c35e0df837a000891246b89b63088e8a2e283ee3c48f263d390ae6fb8c620448dc24589a924455c1f03680022c39c0f5649151687c68a0f48409606c16203680022c3915202b84ce05d977b0d7963f43f95932c38002287914d421c4ce2c3800213784ea448911a0e9961628d9159058c0ae03680022c39152059835e43f8162012803239cd5de39c41672c38002048945a0479126245804200c8102687915630890866fb81663d890fe42b959269d9139564cb0e000957e4568b8260650870008b0e04889166879156047912613384de13a9542448911a25083a657c41672c38002048945a2459a1e455811e4498c2201280320409bee3d58f6253c90ae) (ReplayFast.packedGroup 6 0x2e383221cecb0e0e0837e0de80023d58f5253c95360fb845218a864e1c7873a222912e1fb91315b1c3820de9c121d38f5254d8451363d696244945a2fa97f60658b0e00091260248ba215a96fe6559642320818644d89523688c4e363811a73897aa44391520bd95755a5d7f60658b0e00089160489696446809261156972458b0e000969643f96c64549c2602397f609256d70df837a71356c7245812206597f62c380025a590fe023817a061855e03f91225b1913644480da0df837a3e496863a28f3e53c96d62c28e3271391595b5c28207982115a5c91604891125fd81962c3800244980da0e0837e0de95924548f923a296965b5913615b8e3e49296da44880fe6288bc22c5845a3228f3630289863d399b6124828a6d258a32c380026499c515b6c91604880022c39592454819644497f65a596d644d924a38f856e44983820df837a2fb80e26498c8e321915a2d98c0a26186760fb99b63c48f4e2a584926f59b495b5d7f60368b0e000964a3c595365a191222fb855e62996d371b91595a1cb0e0e0837a000845a114908e72c8bc21c7874e44a915e5a191015a5d7f624580022c395924548f923a28086048911206580da0e0837e0de96c6061817a44d855e19a912203f83ea3c5953611684524239cb22f0871e44a915e5a1ccba3899659065cb0e000819673d9135434c8a64534f9302582490c8dcba12587ea30291163848c850acc8e25b542a744e8ba62369be1065c19645982d62c3800244982a644890d23e482b21f391620cf832245491025a18f1e3ea88565418da25b48dee45691565fd855e62856872c380023e48196459837e0de964a0fb968644e973631a891622f9a6224191563e5cb8645642b33e490d20b58b0e00091262108faa3c78f5a592968672e82b244e4f9343480022c382a6448819645982d644980da0e0838618a9a7219b863e19483620cb8346456912e44a915244391020eb8cb61f395fa44c822a1b78f923e58f5a3ba9cba0969cde45155fb165877a17450d30008b0e0a9912206591661c790d218a9a7219b863e1948346456912e44a91020eb8cb61ca85d21659131434c0022c382a644896da57e90d23ea969644e56db1c78b0e00091261f087ce1ed912e45891320c8832e44087461d5912a45783ae32e859606f85dd5a5d7360008b0e0a991220b588525b68da25b4915615798c1434d5fa3ea80022c382a644882d644983820df96863c48f4e5a584922148c0a36896d25b691565fd90d15b6c2d62148b0e0008dee45483560d891020dc90fd5b4cb0e0008bee2ff915637691095a5cb0e00091261f391620cf89b55a2c7d244556870008b0e06591660df837a5a183e957ec0022c38196459837e0de8f1e3d6964a0fb83ea2d995fa3a2968702190fe0d889b557ed13e1c780022c382a6448819657e91620c8832e44087461ca912a44c96861d591095a1c3ae2ff8cba2cf88be24581be23681f2177805a16583d957ecb0e000912670482b331a91450a9cb0e00082a61d391020d5834673c42a706591660b58b0e000912603683820df837a1148f3e3d094f23ea82a621588420fa8da21f387b61f4916244c91160cf83220cb915243f8dee3778dea0219156457915a44e97f62f98cae34a9ca635388be2a442a73d08faa3cd8f4e06591662c380024499a7219b83620cb9c4a45691524438da23778dca37b9c12457911645591462f98c365fd8b9a31e41970b58b0e00091260249cee73e91360a9912e0ac9156065968657e9a72738836215391524488dee71256870f480922c380021c795da44883a6153840a104867e2c5912a1208746038910157ec2d673b80022c39cfa44d82a644b81960ac915644988562108dee1f391520cf9161576cb0e000871e1d087521c9912a576915d065c2b20368b0e0e0837a0008faa3d08196153912211684524239c061c7872644a95db32e91320ea867e16585d1065cfaa3d6913e3eb8eea4288f420008b0e0ac91560f48092036840a05f869a1a5867e45690fe44a8de642391220e996de0388412444910272b81961d19991423c3820de96d90acc3d202480da2c383820de80022e8856a5b49ce2104867e2cb83a644a993a4488da25a242a70008b0e73e913673b82d6449837e0e187c20a983560c88346454910e43f9a7207385ee3df8f9e57e95da45691562e6856a5a542a70008b0e73e9136024912603683820de91020a991560ac9a72738836215391524488dee712874e5a142b30008b0e0a99156440912673e91361f09cee0b583820df838642390fe0d8832e454910e5768dee3ea8fae3e995763d695c658c914612385ee24482b24448a622ba508f2c3800244987c20e0837e0dc8faa3d6913e72e84924518c0a30788e273643732c38002210908e1d391210a9cb0e000912673e91361f09cee02482d60df83862e8856a738969617b82a645497220d8910e07390fd0a9cb0e000912673e91361f0809215a9ce20b59cee2e8914e44080da)) (q (ReplayFast.packedGroup 6 0x15d418b05780022c38322455819637b8dda3799152457915a5cc9769056c15e0008b0e0c89156065818a73b815a37b8dda3799152457976a456415b05680022c3809224582a64548c6a70942a773b815a44480022c3832245580da0658092245812206297924489bf63d290ae2f3912631788e25dc418b056891604880920008b0e065818a448854e73a8185062c15a245812202480022c3819611080fe73a8179056c09205781962c3800244980da244945a73b815a59a818a04680ea039910e44896c6440415b244945a05783220658b0e000912603683820de854e44882a6046913e056910e3d496c654d9102423845a114912a2f09c061c78cba2a2958235881ba36890fe69c82e655d42a773b8912516809205780022c3819644980da0e0837a05e80e644096c61d391621148f363d39cba1eb87c244b83d207b805a27e82cd083c15e0c894e269c416707b912d057c1962c3800244d815e0a980e6083911a024856258e966a5cc8166454420f0a98912516891a0008b0e0c8915644989063c88f123f78f4e6fb8962083805e025808e3a290fe2e288b9083cb0e00091260a98912516832245589063c48f4e6fb810257391623c59536083915a05780e644d819603683820de9a3605d894215591221169ad670149072c38002083915a0a991360c8915672595fe44e973622f8905083c15e0008b0e0c891560df837a2e18bde725820d2f7c0022c3832245591260a989125168c2205780e63c990ae3168c622f78de245442a705780022c391360c8915606580da245911204882a6025808e7258e8a43f8f1654d9bf6448855603881821d9d73228c91510a9d112245815e0008b0e44d83224558196036837e0de87664598efe4489bf63cf94f20a9915a2e1820f0fb862a1938676198912e43f820e44a42a72c3800257f82a53bfc55603895c11d9c916048911205780022c391360c89156065912603685625f596565e4973645491223a29bf62f38f4a42b873a45696161af8baa2cd87663178c1e4458e0a34647672c380023688dd6227879a457473b2e095e9057c0022c391360c8915606580da1d98f563d494f254d9c96057891644481225b69bf63a298a2448415f0008b0e44d87663d4953606580da0e0837a1ce815e155815a44881661168bde454473b0008b0e0c8915644989125168c221d98f5653c9c963d890ae3d49536440819603683820de966a1558562448916611684527018bc21c7875a44a8cba1ce913a5cd9b0605e915a2548b863588da2318473b0de83823d4953603680022c3855644884521c78562459832245591263088f6242b8f5653c81962e295fe3bf915a318862a1938da236d889244b8806445415f0008b0e0c8915644989125168c221d98f6242b8f5658c94f20df837a00c811a011910e61191660578e8a2e295fe0fc915a318808637895a5057cb0e00091261d98f5658c8032011811a4439846459804a4408322455819603697365c297060578ba6448873a45658472c3837e0e18002687840a44b862a1ae87de43f81ce17b47670008b0e0c8915606591261d9911a0248562611891259a9cc651658472c38002065876644689165b69656363c9b63a247674408b0e00087664569c6657f8f2642b8f1654d8f223f780022c383224558b8a06591260368d8e44489125168c2272e9bee31887ae04089623689846448855659a805e02388ba43f58472c383820de8002114871e1d688921aa912957fc0022c383224558b8a0df837a0fc805e02195fe43f4d8f0008b0e26d891a24581965cc8e3a72f476744080022c381963638f065b68e8a611808e1d9584724480022c3832245581965b68e8a0488b8661198a3155965226d584744480022c383224558196036912203f9bf62f3817a3d2973242b95ea45456db04889120259736061817a15580fd363c0022c383224558b86065912603683820df837a2428c226fb91120408d8e59a85564489cc22f09c065b6913a5cd817a2549a7643f86760fb8f163c9953642b8452318871e1d68da244a97ab32e8d615b6c95a5a5cb0e0009a9228e95a74549c1643f4d8f2c38002025808e3a2876728e90fd0c8c1962c3800244980da0e0837e0de97f65a589125168d8e459832201780963a295a644d856e6f29a225c1915a44091222e3873a0fc9cba3c587ae54d84521c787662258e2a45755a72c380020c8803600c9696244945a06591265928f123d39c1272e91621eb87d20b38ad644547ef33686250c8d696244945a5fd81962c3800244980da0e0837a0c8966a05e856e15780e644d912244096c61d391621148f363d39cba1eb87c21f4912e44581ee2b582cd0c8cd8e4599696244945a2fa8b0e000912603683820de8102012811a565910e3a2832215b855e44d912270496c63d58f5244094f254d96d6114908e456875244a915e38695a50c8cd8e4599696244945a2fa97f60658b0e000912603683820df954203a80e644891025b191366f2915a) (ReplayFast.packedGroup 6 0x7f815a04780020628b0e455808644e809606597360b596e6700419722e80022c3818a455891a244945a2419166021913a22f8096056811e036894e448819644080e62bb817a7298356456895f28d9151021c5162e2808671f92ce3c8895e7264aef0008b0e273d732703494f2419166000818a2c3915614588ba244945a11080ea5079c0d241c15a0f580022c3890522ec15a0f580022c388ba446890714d8092102869a5b448bb245815a0008b0e22e913a02588da5ae48bb245895a44480020628b0e455837e0de8b8a02188830fd8f223f790d215dcb0e71044bf056853e5cc836a06141b30e0837a1428f3a532418b0628ba2024815a15197f62c3837a0e180020479c1a0f39662061840a0ea8b2e0e982d618a912a64e8c824488da22208c3a30f913644589161d080e644084be1f5884a3e98f7216d81b245344bf2c38002458833e0cb9cf1065c3820de84fa5a3418b459815a04785465fd8b0e000818a44d819645484be44e809605f857631a891515dc09605680da2c383820de80023aa894e0399122729910213e874e4568452547950512fc0022c389b6065c0022c3815a04785465fd819630f815e38c915a12f818600f9c2912fc15a0478b0e00083622bb90fe2648a3a2369139065c0022c3815a15197f62458bea629915a065836243f8a3a44e82a72e79c31065c0022c3818a44d866e056811e15197f603683820df837a59a9542017809603980ea3a291024488b8e1d384fa39d83f5062cb0e000818a24581966ca9151065c18a2458b0e0009a926989139062cb0e000815a15197f630f815e38f91520628bee3208b9e709418b0008b0e5fd815a1518c3e0578e3e4548912047818a0d4818600e94d212f418b056811e15197f62c3800203f981a05f415f3218b16322415b2c38002449815a133818a05789120658da20a991525cc857645588ba45984e21349136448836a2fb924a3238c860388b222c6898666d8a966f5870711c8896354870610f48bb0008b0e15d91560a991525cc8196368815e05684ce449965664e91362fb84d644845770008b0e0a99152057815a44984f213a913659591190a9c19605684ce2c38002449857644680920a9915613c84de3789136448915a0e996150a9c2a644580022c385764468196368815e05684ce5fd8ba230d8c890a9c0022c3857644681963708dca45582a644d45770658da2057815a1338b0e000912613884d213a913644891562fb97f6321992630d915a36e9115065c18a05684ce2c38002449819613884ea44d91565fd9ab243f9c0e2c38002056912606584e244d84ea45597f613384d24488bee649915a0629ab243f8e3e271832328e8e89065c15e062815a1338b0e00091260df8386446809206591565fd8ba2061817e0b582a644d84d673891222fb83a6038993a32084124408c360f4911644b87d20c8915238c8e26456910a6f787565d743230008b0e4468196455815e24483222739c250c8c0022c3963d0a9c18a05684ce02497f605f818605789120d4980a03f888261b420f63e82cd065c15e0008b0e024818a05684ce44984f244d965245484de4488196038820e5b69c25083cb0e0009779065c15e0008b0e062815a133912613c9136594915205d835e083415f062815a1338b0e0009126245815e44d819644680925bf966a455836a0d79152083d08643f41970008b0e245815e44d815a133912613484ea44891562fb80ea5fd95f22c8970d062c15a2c38002449812200c804a245815e44d818a45984ea45595966f28e8a5a59159062c0022c38122245815e44d811a443945a0118032040815a13391260e0837e68796fe611912e4558f861f78c22724415f05684ce2c3800244984f213584e2455912244697f603a945d056cb0e0009126036815e05691660629102065820e048811a44f945a4438f5a1f396c60b78faa213912272287461ca862a19b863e44a9132456912e32d83ae57e419705780022c3832245581963688dee45497325e79cbe245420f056815e20b80022c38322065820e44e80965cd817a061857603a824a245420f0a98f2642b815a45980022c383224558b8a0838c610a9c15a45980022c383224558b8a0578196058964a5b59a7218f915a5e0912d083c0022c38322455912630891462449112307911605691662e281963c990ae3198bc64579a9245497322b08dfa2c1418b0008b0e22e915271a80022c388ba454818a05691660578322455819644982a64448912039945a5508c2208392ce3a2809671181790a9c15a057882e0c88196246891604882a60008b0e39c88bb062815a459815e0008b0e0c891560659126036837e0de973222e915e5da915a2e1866e0fb8f163c48f2654d8f4e42b913e531914624491126fd8c624489772038803e05e48bb5cc818a05780022c38322455912603688ba4448912039945a727941d22ec18a0569166057882e0008b0e0c89156065891a2f1891657981220a9c17a06180e2)))) (q (q (q (ReplayFast.packedGroup 6 0x18a98d206990fd44fc0860008b0e43e82da0be916243f8aca60a4bdf2fe80860008b0e43e8f3e3a883820de8cae696910202f8162114912a1c79b063588e8a29f80824548306055458702180022c39122314882e161913e02680a22f790fd44fcb0e0008f5602190fa3cf818a444891251694c644983ce3e9913e2cd8b1a32e8cae105912a456862a1d08de621588460b582ee0c6830e1eb9162454959643f513f3cf80860008b0e43e818a444816a4408a8a3d5891251694c64498bfa3e383820e1913e3688dc637b8d4e35891164548d1e1c7878244c959e1b887ba443513f3cf80860008b0e43e816a44083ce55d8a8a2fe8fa6560913e43f830e21588521c795da1c98d5e44b9132573c7ca34a911544fcf3e02180022c390fa05a9102569871e1d0912a06e913d569c0860008b0e43e8fa621588460b582ee0c687ae4589152565c12a07598e1560c0860008b0e43e8fa610183aa44a874221582d60bb830e4589c3643f55772c380025478b220ea912a195862e19690fe44b915a3379a89547c62a2c380021058baa456867219690fe44a81ba1e985e1541cbae586477b1de85a1036c36603654e30178155534c75e11554cb3248b3d531c10e6fb545f16e8f6e0fa541f0208e890b1c2360b152cf0c09105492cbd222e49f72e389f5421c37e0de8b662e783ee4218e8944fc6ae17850870208efd3fdc0820554f3b2e699453bfd52a27d4e77265824939cc2fa60d4e2b0e0837a14187521144dbb0e0837a14187521154aef3738c6527dcb0e23a8a2270f49cf2b0880e3108d9922ec3820de88b9253c1de04d490726e96e122ec0c611648831f484911cecbe638a81b10c8cc8e6088c7d06ccc8e25e8c7d062c0c66fd416b0e0837a1d397f1058c3820de80be1d68451056ccc217c40db1b08e3a728957d021c18a05680da2c383820de8002455811e02190fe0238322133853e14d852a44d91664488162245966e05a91525cc836205e979e039895206c9102701874e6fe84524568f3e53c876505ac0020628b0e455808643f808e056832214d9166058891659b852a448853e44d84ce03683820df837a37b81b2701816a0fb8f1654d8452423871e1d3912a44081ba0398346653416b05880020628b0e245815a0c88536459853e44d808643f808e18f866e538912e456816a5e041630008b0e056832214a912214d916614f9136133808643f818a45580da24488824449bf63cf94f205843231ce80022c3832244d808643f808e056811e062915622e891659a80ea0d89c7245448bb0008b0e02190fe02388ba7164163058863e44b88e267348bb0008b0e056808643f808e58a89b5220cb0e000808643f808e06291562e29c591d9cb8619b81611cec0022c3832244d808643f808e062915605680da448850a1d9891258a91124548bce6fd8dee3d290ae3198c6a3a28b8a1ce911a6bd91591d9c0022c3832244d818a455850a02190fe023815a04780da0e0837a245966a0b583620d1832e45491024438dee1d384523d08faa71544bf1fc95ed0c8cb0e000808643f815a023811e6ac84be739408705680022c381fe021862a69c913614f8322459864a19d912e45683d61d9803633796a91d9c0022c3815a04781fe0219a7244d84be70343230568092065c3ce10240870008b0e2738b0e0009c0e05680022c38196446853604780920619c1a021835603f83a65988baa2eb8322456457727d914d065c0022c3876644d8086245895a444815a047818a45585162bb8196017809600f964a3a28f223c98b8a3f790ae15d89225798c5a3718dee30291167329151065caee0008b0e1d9913602191122458196000818a2c39156145815a04780da061852a4489bf63cf94f271f83730929139065c0022c3876644d818a45585160b58aee06591620cf9c0d065c0022c3876644d8086444819644b818a455815a036837e0e187c607385ee3e18f7e3d08f9e6fd83724488ff644047672c380027038086245895a4448b0e000818a455815a0df837a58b965601780964598e8a2e28881021c15a0008b0e021876625488ba5c080963a28a324549bfe71448bb0218b0e000894d1d9c0862c38002253815a14f80022c3970255080961d98e89021c9062c3800244d808644689ce056811e024853659a82d6000818a2c3915603683820de9c1a5b780e64489102142968d021c906244945a2468b0e000819644b818a455815a03683820df837a0e18516021913a025973622f8eaa72991224568b8605881b23c58f122f09c0654d8f7e114908e6f7871e1c9874e44a911644c910232e9765065c19622e89070008b0e2bb89062f7ce8a289914d241c15a04780020628b0e455809622f9ca64568de6378913612f9151065c0022c3819644d8906253c36a7034907056811e0f580022c3819644d853e1ff84c6302890645988ba06291560df837a5c0805e0258e8a28c8b8a45483f65cc8f265c190ae44885023184197241916622e8912516891a) (ReplayFast.packedGroup 6 0x44b429720b80f22ff8c5202180022c390fa3e98ea210e8296113885621485d644087461ca912a44c83ae1bb8a7e245911203d88e2030848211f814e0558432040805e44985821f087ce44b916207b995d1bbc0022c391525649a9243f913a6838a91175c44e29380022c390462a191524538aea2868a9a45695926a490fe44e98ba3378cd644b87ca445444f02180022c390fa0c0831a4408a86454443b1c787aa2158302440429703c8bfe3148fa60218b0e000829621588521eb843a44087461ca912a44c83ae32e8d5e34a91161f487ca1f5912644b916204a84320f584ca11f8c4624480f510ec7ae03c8bfe2c3800211391321ee87221ed87be1ec916244a9126445912e32e958210e812a07b8d5e36082d209882cd113c0f22ff8c520008b0e1138d2a3568df237e9596456444f1eb8b0e00091161f487ca1f5912644b916204a84320f581ee08d84ca0b48986311443b03c8bfe0008b0e0eb8cba56085e21778d5e10e8682165868643f8d324568dfa257443b2c3800244b95ce168429703c8bfe02180022c390fa3e98f8e0e083860b583020bb831a0c39102458915243f81d610e88320a8829644c80ee089891604b8ac60b387ae21186ee1c88d1e5ad912910ecb0e000808643e830e43f831a45482ee458830244082d60df837a0e1818e06e912a4538abe2bf8e1e37e915a4458c9e1708f763da8f1e3df87666f7911a44b81a7026997d03ccc5202180022c390fa43b909e3d58f3e3a8912206291122448bfa51694c644980f2069913605a91022a2843a3688d4e44a8cba1e98d5e34785d61c9913234a91163118c1a317844e1c5883a0c3959a20c483b02180022c390fa3e98ea2214814e1eb87ca040912e0f584c520cc2d60bb829608d91611c5c83220e8d7a259814d175cf3e02180022c390fa05a91023e983820de84521dd80ae18a95a621387ae57695e643f81ba0c7829e175871608f55e718a8b0e000866a19c911a67a9159576c62a3478f8e2c383820e180020a8829a06e822643f86ea19a864244c911a44b87160f381fa18655a702180022c390fa0b5830e0a8959b06e90fd353cda21d08bdf1dd87832c38002194865644690fe0269ce11ddc0860008b0e43e8fa621595a61b8c30e43f443b3cf80860008b0e43e91220629112069913605a91022a280f23d5891251694c64498bfa3e383820e1958244a87421dd9166194959a3588d4e1e08d1e44c8d3210e86e22f787b21ee912e45883d604a84b5566c6522c3837a0e180023248cae16e915a3dd8f1e1d9558332e9b791ddc0022c381a644d80f244887421dd9ce2195809a43f47773cf80860008b0e43e91220629112069913605a91022a280f23d5891251694c64498bfa3148fa61dd91163118dc621187ae1f5983e45847770f38f3e02180022c390fa448816a4408fa61dd878244c843a2f784b604a910e0bb87ba2104bdf02180022c390fa3e987ae208884223ec2ee44347770f38f8e2c383820e180023588d5a2cd8b1a3478d2a104913210e80321b887ae12d41a703c8b0e0008f5602190fa3cf91220629112244945a53191262fe81a644683ce2f788fa456877620395824408a8a16195973e59151560c0860008b0e43e8f3e0e0837a02f8162114912a1c786a222348fb2fe80860008b0e43e8f3e32b8baa1af9a5a10391020ea816244a47773cf80860008b0e43e91220629112244945a4458f565319126069911a0f380f23148c465ca910e2aa8c1a0428ffa2318bde2fe909e36d8c622d98b8244e80a222f841223e8b3624f87752f7cb0e0008f5602190fa3cf91220629112244945a5319126069911a0f380f2314909e3688e2e3888dfe454915a4458c462a78c1a5ca8c624438b662e0810a44e8ffa02888be23188fd069c0860008b0e43e8f3e448818a4448912516909e2f7915a2e181a63688dfe3188c1a44541a703c8b0e0008f5602190fa3cf91220629112244945a53191262fe83820de81a64548a7e161910202f8162114912a1c797a9161c79a0d68d5a22587f22038d31069cb0e00091223cf808643e818a4448bde4568b8603c8f56244945a53191264278de20698c624408c1a1e69116203914e2258a2a0d290fd03ccb0e0008f5602190fa3cf91220629112244945a5319126161913614c916603c91522f795774568f97286914d2f7ce222f741a702180022c390fa3cf818a4448912516909e3a880be058830644a8156053808225a913a3189b063e540f30698b0e0008f5602190fa3cf91220629112244945a5319126161913614c91662fe909e29f8e2e2f7915a2e18c6230680f244541a72c380023d5808643e8f3e448818a444891251694c6449858644d85324598bfa3688bde4568b863788db6454911629f80f3069913a22f89ae255974603c41a729f891251680860008b0e43e8ea20df837a020907a3c5956a069815605480be0429102458835a56641a72038bfa2c380020b5913e4409a5a1e68c9232e889244a914e)) (q (ReplayFast.packedGroup 6 0x1c5cb0e0008f5602190fa244945a53191260a580f24428c5242787161ee8c5a3188bc27018da236a8dce448911645685262ae8cd61fb904e3438d06254886e6b147bb0008b0e24482962d987ba4568e3a3418d1a28189fe1af87ee459893e2528b8a23c91391c5c0860008b0e43e89125168ea23028c1a25a9116054843a1c598d22ae805e36790fe1fb8a0601f893e57791391eecb661ee429703c910a0a5911636a8c9202180022c390fa437909e3cf914e21c8f0624491120628bc629a91223178d3e3028c1e348912644c813212fc52612f48732c3800245380f244282964458daa02190fa314909e4118f5624294c630691124498c5e3189c06448852621c91522958a9e2ba48732cc8b1a2cd8b0e00087ba4569bc23a28b8a44686be6b047bb2c380022e08b8644e911a02899790a5c0022c380f244282961c587ba454887225747ef516891602180022c390fa3a88af641389ae0d083663a2910e43f807e1fb495f2c38002456891645398d228a90fd17ec1ce3df85f921cd45a2458b1a02180022c390fa3a898d22ae8cd643f904e6868342459910e01e87ef04281511eed0462c38002375914e2958a1a2ba915a1ecd5926a48a9a33590fe62e91391c5cb0e00087150a5c0022c382961c5ce0a38587b10b2c7264544297244911210e8c920008b0e03c910a1c591520a582ca17547172f190de42790463758a5e2ba8d3e3178a9a3478c0a36645d70008b0e3cf808643e818a4488ea22238892152852645985d6449443b02180022c390fa3d5871620391250b2c29638580022c38f3e02190fa2449112062912203c910a2cd8b263b88ea21c7876e1e1879234b912a44080f62738a760308e7257c815609790fe21c805e06382210a5ce160008b0e3cf808643e8912444818a4488b362c980f20a5876e1e4886a34b80f627395f10a5c0860008b0e43e80f244289124448bc63858ac23cf818a4488b362c98c9243782960d697ba2c18a4e25e89964538e8a2298fe602b848221799c63668cf23479a4a456429724491122cc8b1a2cd8b2602180022c390fa3a8910203d80c21208156152805e459961a50740f302180022c380f22ff829644d879610e87ba4458dfe1fb8916444895e45482ca3608d622cd8d4621e835a03d97ed360c0860008b0e43e8ea22a1910203081560178e763a2807e02090fe1ae91190b2c91637f87962ff80860008b0e43e82d63518d623548a8634a910208e82da458812e0b24d472458bfe0218b362b08dfe1e595862c18a86351897a03d8d9a2178481257c0022c3829644d843a2c380024538a1a2579159353c27a03d495f2c380021b0963d1fbc0022c3829644d808643e87ba4458dfe03c87962ff8f56244945a5319126149880e22587ee454895e358895245384822868b226979159257cb0e0008cae55d483328691591fbc2d6244945a1e58bfe02180022c390fa3a88a7e0d08d624438b36042999a5fb47bb10e80f20008b0e0a591361e58bfe02190fa3a887ba4568cae38886be1b08d6245990fe01e9c0e2a18a7e440911203082fa05547bb35980f20008b0e0a591361e58bfe427808636d87ba44985261c9915238b87ee4598b863188c1a3c1891220c80f6120847a2cd883b10c8d32354483338b85872a185851fbce2e14987962ff83a669e847210c8d3235689522a180f51eecdb610e80022c3829644d808643e909e3d583820df8c1e62c84922e187e2446868a44b443b0008b0e0a5913610e8e2e38887b345487a745687272c380023e546ef02799e110ec0f20008b0e0a591361e58bfe02190fa3d586ee1c5912614987f2203889e34c8d5a3548b365fb827a10e47171eb83820df848e1248106307916220491151bbc0f20008b0e0a591361e5808643e8f563a8888e224854a14982d645991265318f062449112175c5d643f807a05597b203091620c99101175c2d602180022c390fa3a8834a0cc910244380c2670444f286915110ec95203d429703c8f562c383820df80020a5862a10e912e18f8642191911a43f915a2ea809a32b96fa44987c21248d1a3078df2445443b0a5862a03c8c5202180022c390fa3e9843a4568de619b865a19c911a44a90fe0ea83d232e809a57e951e5af913244091260c0872a1ed884d10ec44e18a882e2ff80862c3800232b843a44a83ae57e84660f483d6160843e11c44670008b0e18a843a44a83ae57e9132178808643e8fa6119916619a90fe07881ba44083021ca8cde188989e1eb8da221344672ea9ac21058b3e148809a02881be10f88c203b847d10ec62a2c38002194865644690fe0e98439113c62a2c380021e8912a1e08652195865a18b846644690fe456912e10ec09a2ea96650a5c0f22ff80860008b0e43e8fa60a58da23798dc637b915a445915210e871e1e8877e1ea859e44c91020c088421eb87ba1ed87b2458912644b83d607b87ed10eccae3e98b0e0008d62354844e29f8a8634a89164409132238872a681884207e87b2) (ReplayFast.packedGroup 6 0xa5c29618a80f244280022c3823e44d8dda02190fa3e9843a454831a215874a564912a1ad90fd10ec29603c910a04a91122f1909e0008b0e08f91363768c5e3028c66245808643e848a0bb830e45890fe5f786c63a28b8a459429742780f2442812a4448bc60008b0e08f91363768c662d9891610e91525649a9223890fe44e809e23f87262cc915a0a58d1910ec0f2442812a4448bc642780022c3823e44d8dda3178c0a319891602190fa12282d60bb830e45890fe5f781d63a2821e2e2809a446429703c910a0008b0e08f9136376812a4448c5202190fa4119152391831a29787b22ba423f0008b0e3cf808643e812a444818a44880f24428bc642782960b5843a3688c5e08f915a38e8e0a45491160c183120bc8c1e44090fe45891261e486c214998b510ec2960b580022c3812a03c910a245846636a8dd63739116454915a10e8ac22c1897a130ccd636744670a580022c38f3e02190fa04a9112062912203c910a2f189164278c663178b66302823e45682be4598b8a44e846643f86c20278d1a2cc9619119c0860008b0e43e83120b891525f791610afc3a61af854a6b0423f42780f2442812a4448bc63198b660a580022c38f3e02190fa062912224585d62e1915244683120e9854a6b086ba43f412b03c910a31480860008b0e43e909e3d58f3e0e0837a244945a531912611982d61c5913608f912a04a912270184561c7873e44c87f20af853245984c222486aa4568dce2e18c65130cb0e0008f5602190fa244945a53191261c591360af853245980f2314846608f912a04a9122701909e3688c663178b86306915a38291150afc0022c3871644d8f5602190fa244945a531912603c910a314846608f912a04a91220de83823cf9c06115873e44c87f21c782d642788962228da21aa86a2319915a2e1916504ac912300852604a83ae1e1946108fc0022c3871644d84660b58f5602190fa244945a531912603c910a3148f8e1cb9122300852604a80ee1e4847a10c91321cd823e45483120bc90fe458982a202889622286c22b58e4108fc3820e18a820a6822608f86ea2028d222258e16445412b14982d602180022c390fa44083060be82da45490fe458913e04a880a0758c460af84c210c82391cbd10a3cf83820de9c0653447171198b0e0008f5602190fa244945a531912603c910a3148dda1c583020c6912244091522a080ee1db912a1d2872e44685222f7472f2c380021198c5203c8716448808643e831a45483024408a8203b876e44a86521cb476f02180022c390fa0c091021e795a51cbc0022c380f202190fa4428dda3d5891251694c6449874a1dd44672c380023d5808643e891251694c644980f24428c520a5913637687164488c021cb84660e983ae459865244a446718a80860008b0e43e8fa63a8893e456876e459865218f866a44a912e43f8cb60f581e211995fa1c7913221387ae1ef862233691151dbcbaa1db493f18a8b0e000866e19c911a1fb90fd122c0022c38c5203c829644d8716448910a376808643e8f56122915a175891651694c6449872e18a866e19c911a43f83a61fbc09a5af472f30080860008b0e43e8fa621592ce1c7872e1d2910244c912a03b84320eb847d1dbc3a60f385226b0841218a805e21581561c780ae12045d703c910a42789124448bc624f8c65122c0022c38c5203c829644d8716448910a376808643e909e3d58ea21758b661db815204087ee3a28b8a44683a62529ac2148912612294c631791462f18e91122c0f244280022c3829644d8dda3e9848a307884e445874a381895f5ba9129252cfa62c3800218a86b2215874a44a47ef17e891644489962368bc67358c5d1dbcb0e000805e1db913a17e891626587bb23689011dbc05e02180022c390fa3d5808201f911a43f86c60e996fa105912601383d2087912e0cd9a2e041910d1c5d10a02180022c390fa3cf9c0636e45d703c910a0008b0e0a591363768c5202190fa4278f563a88c623199c062f19122444891251694c625a9126054805e17585fa3a2808201f911a43f83a61b196bd17ec8be6f045d702180022c390fa2ea8ba650791650a5c0f244280860008b0e43e909e3cf82961c58916444818a2f191221ee915217e8da236a8dce445915a10e8ac26978b663168c0a3678d9a33f8d2e1db85d517ec0860008b0e43e80f244287164448bc61ee91522458296427837e0de83863198c5e2d98c0a1fb90fe24f915a38e8d063468cc218a86be1a4916644b8b8a01e913a0fa97de3c485fa443493f2c380022e08b8644e911a26588da21cc0a257747ef0008b0e42780f244287164448bc631987ba45489160d98b0e00081e656291662e18b8a456913a26591fd1eec0f244287164448bc60008b0e437909e4118dd62978c5e2ba8a9a5649a921c990fe44e915a45398ba27a8cd634f8d6a445471702180022c390fa03c910a4118f56244945a531912645387164548dd62958aea2a68aa2564916260a90fd))) (q (q (ReplayFast.packedGroup 6 0x8b0e03c91566a4913a22f9b5d058c5ba44a40bf0008b0e03c91560588b1e02f891224e945a17583b102fc0022c382be45481622c78b3202f80022c380f2455872667d91590afd11224581622c780be0af916610e80022c380f2455808643e8f563cf83820df837a5f88e3e31e81b23028c3630f84ce1569116449912212480c61eb87ea11491621c7834222443234929121058c0022c380f24558322456848a2c380020c8915a03c915605897e20b241630008b0e03c9156058891251683b22e78e8a0008b0e0c8915a119ca2245343b30af916610e80022c380f2455808643e8f5631e872e32341632c380020c8915a02f82be459843a03c915602190fa3d58f3e0e0837e0de8916444846631e8c8e3028c3e133855a44991221258492041924a03187ae458915e11483b21c78cba224912a0c98161119c91602f82be459843a0008b0e03c915602190fa3d58f3e0e0837e2d98b222e78e8a1199122156815e3028c3e44995f21398496124810603d87ae45883261e488890eccb0e000832245680be0af916610e80f2455808643e8f3e0ec8b662c88b9e3a28466448855a1e597ee2278d4e35844674448082245895a0df837a13f88ba41e89223bf43b3444891602f82be459843a0008b0e03c915602190fa3d58ea20e0837e31e8c8e2cf8c0a30f84ce15683b244991221e3849612480c604187ae45888920b58332055845f01e90fd0c8c0be0af916610e80022c380f2455808643e8f563cf8b9a38d832231e992630284ce156854244891266f68f06244911249296a245743230008b0e03c915638d8b9a02f82be459843a02190fa3cf8ea20e0837a5f891520c8891644481b226684ce1568e8a448808249280c645781561148cae0b582f21c788924588d521fd881234c43230008b0e03c91565f8846645440bf0af916610e80022c380f245586ea0c880be45686aa11789121cd988a26c893a3a287164578f3a32b8d621e583b11cdc2be459843a117891251680022c380f2455832202f915a2e686ea02190fa3d58c7a649872f30284ce1509bda44947170008b0e0af916610e832202f915a1aa80f24558b9a1ba862a1c5855a32397e226d47172c3800244a916602190fa44883b2532871510ec0022c380f24558be610e9109117c91611791122c380020c880be45686aa03c91562e686ea0af808643e8f3e06c84ce15691220ec924a45788c23ce445f2c380020c880be456869244b80f24558b9a1ba8f560e0837e236899a23c8b2a06c8c7a13385423028c3644991161f884910c8c2be45980022c380f2455808643e805e020913a2e7996624588da2668901059c98e01640bf1ba862a0af91660008b0e03c91560df837a0c8915e2f980be1cb83f63c88fde059845e29f82c9117c0022c380f24558be6245911225681b22e78e8a43489f5059c37a0af916618a837e1ba80022c380f245583224578be602f872e0fd8f223f78f3e0e08166245911225681b22e78b1a3a28d6227d871e1e58922249845e448416702f80022c380f245583224578be61ba816644887963588b362c69aaa12041670de82be459862a0df86ea0008b0e03c91560c8915e2f980be1cb83f63c5956a0e181663248cba44a914e27b85c1059c0860008b0e43e82be45984fe03c91562f98f3e5459a5a44a8163058910102fc0022c380f245583224578be61ba862a0af916602190fa3d58f3e0df837a0e184ce217886a21e855a15083ea44891263c5956a059891202f945a3589bda3248b1a32e8c0a44a8c7a05885c2251997244041670df837a0fa8f223f780022c380f2455808643e8f563cf8ea20e08916444895a22e80c6248814a42189f6040810644e91622668c7a3028c36261849244582ce1f8816502fc0860008b0e43e8ea22448a7e2a2945a454910204380be67943230008b0e0c8912a1a990fe2c3800271b443b0008b0e03c915602190fa3cf8bee2fa912244484fe49243231ba862a0af91660008b0e03c915602190fa3a8837e0de838632687164488bee156872e0fd8f1655a85ba1c787361d89132440832210c9126139843a2c8848202b815605282d604188961fd91610c8cbee11c847a2c880ee0c8472f0008b0e03c91562d98b8e32381b23f891391c5c37e0de838613f875e51746eb0008b0e03c9156175ce36456848b38f82c90afc0022c380f245582be08f91521228e361e9448b0008b0e03c91560af823e45485662e89b4606c8916119c9b270942bf0008b0e0af912203c91561598ba202190fa3cf83820de8bc22cb8be62fa9ac244291121a880c66e9912910ec0022c380f2455808643e8f5631f81b23029bda51642bf0008b0e03c91562fb829645682ca08fc5665f899b903cc0860008b0e43e80f2147850e1469136448911a08f82972ea82bd08fc0022c3808643e80f21439122146911a13d912614791364568b0e00083a604a9c6e43f412b1ae87ed03cc0022c380f2442812a245823e44d8dda0a5915a17582c9) (ReplayFast.packedGroup 1 0x10e97e22fa98a61338e32244945a3cf8ea214e852e4599122020816a054910204297420ca916110ec2d60c0996e44043b32c3800211942bf)) (ReplayFast.packedGroup 0 0x43b02180022c390fa03c915602f91360af915241c8e8a0ec915a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,107234308),(11,7748586372967960581),(33,74275),(47,110199331),(54,17141399368328),(60,110158371),(74,6802632985626777),(77,4006492920516525718),(86,5593158345983550502),(87,17624595013808),(88,1456151176953648336357380),(89,8423316479618184),(90,5406609841614240273),(98,5408300684744607249),(101,12668052001416),(105,24606228633),(108,9023792384941744),(125,15487834341006),(131,2051071011540999941262),(143,16593128358569),(145,310005070772509462537718816),(146,27971654280),(164,2337483481624479344784),(165,33470896809),(169,32401103561),(172,8988606127513230),(175,56425234979),(177,4005894371860626070),(178,15409429890564),(200,1418298620245150075200004),(220,7332592606547972),(231,20073078083621),(232,20073078082052),(236,31756835),(242,20217230544935),(258,12668050427016),(270,56425274915),(274,8917135991866016),(275,15409429916164),(279,5355039451517444),(283,6803457888831628),(302,8387168560831142),(303,8387168560831118),(304,9024756204027070),(349,15730223620),(353,2365749203257367027357),(381,557839828984637286263828),(382,31197600457),(414,4402316764400404628),(440,5355042676941316),(443,27026079897),(449,317525520959403379320046307488),(462,8918238725243568),(473,10422904378642979),(474,4492388481533036692),(478,13012456269485),(480,12103367027235),(489,17056145884676),(494,15970890257032),(524,17056145910276),(526,1211273122356043051784875),(540,27970079913),(543,4060465744345375368),(544,2787750058494997058598),(565,15970890257092),(574,5566148909474308),(577,4349789042046483084),(579,103849036),(589,15101529697847308),(595,4006492920516525721),(599,4620462894718937092),(603,15101667405761550),(615,605478653852557544015392),(621,15406872151556),(625,9023792383103664),(626,30252831377),(631,208980),(637,3027448519714696087048),(642,17138175782536),(699,6633705028252127280),(700,4566455715207946940),(704,4565574590310727837),(708,107007010),(728,7768365086621338662),(750,8774747891520136),(794,27835835016),(812,4566416675554281620),(818,2861537421612845655078),(859,6363595017253608542),(861,310085877745068840146984992),(867,15420033091076),(878,5408725029795153425),(893,4602589859456078032),(906,5408722072170668556),(914,101991428),(915,103040004),(916,104088580),(917,7586456786382622725),(918,7514399192344694789),(919,2953787185642344562205),(920,7730571974458478597),(921,1743513473368720169766917),(922,7658514380420550661),(923,14960792209491980),(926,15171898442024972),(927,221001),(928,7444105913450662950),(930,52465699),(931,207629),(937,2520235361017735161868),(938,7332460420735624),(940,199447),(942,203543),(943,209687),(946,215833),(948,219929),(949,201499),(951,309920068175959094151358476),(954,219933),(956,211743),(961,105550),(962,209701),(966,307625441653030234414399519),(967,217897),(970,201515),(972,157483),(974,8918789696620708),(976,217901),(979,211759),(982,217903),(985,5351967408485046280),(987,158505),(988,215861),(991,211767),(992,159535),(994,211771),(996,27971654289),(998,17004902058120),(1005,102026274),(1006,205637),(1007,203591),(1008,205639),(1009,207687),(1013,605507136095515852169224),(1014,217929),(1015,219977),(1017,14784870349047820),(1018,14538717452340238),(1019,605507100068025442787340),(1020,15172036149939214),(1021,4902488157787791884),(1022,14785008056962062),(1023,14960929917406222),(1024,201300),(1025,204884),(1026,207444),(1027,104123426),(1028,105172002),(1029,7821947101065870),(1030,203348),(1031,105958434),(1032,7588221101526518822),(1033,7714321891092892710),(1038,2731995248130349347336),(1040,6362321839001708556),(1043,17622443334816),(1044,2731993910642232799752),(1045,221025),(1046,6633774846031217200),(1047,3921972408545689477640),(1048,17419511124152),(1049,510865519881011443273733),(1050,4903333750945093640),(1051,6651825392866343998),(1052,32405560009),(1053,285826914830810199761898518),(1054,2731993206473352028680),(1055,266271142288414381973447173),(1059,5406610185616901644),(1060,8777502049813193),(1064,217969),(1065,17138179475625),(1067,221041),(1069,14956660972066824),(1071,215929),(1072,17141393076881),(1074,221049),(1075,3847535643688858292229),(1078,14679317232781324),(1080,221053),(1081,605636407738426971421744),(1082,6380006454668424),(1085,2796992046714213399599),(1088,40912412),(1089,2953789297323547836445),(1090,66123811),(1092,53516323),(1093,66649123),(1095,8777708609847992),(1104,16591645672109),(1106,251820820754599584948293637),(1112,41436702),(1113,44060707),(1131,54041604),(1151,8776398500348057),(1170,5408722897209673233),(1187,302765932255952653345886213),(1218,605507136094344661191688),(1230,7224913362494088),(1243,2309825928894370312),(1255,591413877667222856425484),(1278,2731995249229860980744),(1287,13749407457801),(1302,54041635),(1305,891168406346210496881906184),(1306,158763964664843500409294176287),(1307,2621692453423137695756),(1331,104527),(1333,491615819072562318814213),(1334,4565958796604950668),(1335,215881),(1336,9579570227323404),(1337,211839),(1338,34157192875),(1339,213789),(1340,215849),(1341,152337),(1342,4921593271833610248),(1343,491800683780869300952072),(1344,8918237785987744),(1345,14251960914568),(1346,8177095005538473),(1347,17555872129184),(1348,164649),(1350,6803043150801032),(1352,4349860170331938473),(1353,217873),(1354,168745),(1355,5352671371206856709),(1356,321564292338527826350085),(1357,213805),(1358,6633810030940422697),(1359,605581031121847125561864),(1360,14317315498636),(1361,2732301528775636558341),(1362,4060993514626164876),(1363,4921242388975596558),(1364,9612905359903758),(1365,520328735690816452041736),(1366,8668436978553494),(1367,4494256551919701128),(1368,17144228180149),(1369,33484794537),(1370,213813),(1371,164661),(1372,164663),(1374,164625),(1375,8774193024150664),(1376,9024617015503517),(1378,13285583827606),(1379,4438345286134873750),(1383,9024752978050717),(1384,17622438853265),(1386,189225),(1387,6633810993684205104),(1388,1182631125459950132771),(1389,7929148678414984),(1390,2953789297324355250736),(1391,310042849704372900868931606),(1392,7295281163212936),(1393,220001),(1394,9023792653376176),(1396,15486220055185),(1397,4922438867819192352),(1399,27970079880),(1400,8598274392283796),(1405,3483263371045839496),(1406,4402105382887316132),(1408,3483228186673750664),(1409,2300662124056021912726),(1410,6979104865329800),(1411,310085794590959367146717215),(1412,11302994729029680),(1413,8774195175835784),(1414,15970754463880),(1415,155409),(1416,1043665869731220431368),(1417,219921),(1418,4060534947812024968),(1419,7930734601642632),(1420,215863),(1421,189201),(1423,10459076118020),(1424,4620181701089645201),(1425,9024756737482957),(1427,8772543756709000),(1429,15489716015761),(1430,4620604463852648605),(1431,8495400124500104),(1432,15966451091601),(1434,7224912419036296),(1436,9058977157848238),(1437,9024615539646669),(1438,5354080399124613132),(1439,155433),(1440,8494925406634656),(1441,1418936833475110069618188),(1442,17463487782435),(1444,6633810031208848937),(1446,4922438867818143776),(1447,17626208522424),(1448,17419508744888),(1449,4620181422991040687),(1451,8772542816397448),(1452,4349224923861965469),(1456,2180163178006006815396),(1458,4566138505561998000),(1459,8177026286035592),(1461,5336524293087973923),(1466,17625667170485),(1467,17556945079446),(1468,15970486029448),(1469,8776393255365777),(1470,8175442241868424),(1471,8493617450930833),(1473,7332462836662417),(1476,7930804932000401),(1477,4438345286138547350),(1478,8668643000667289),(1479,572496795980725806723089),(1480,7930801035223688),(1481,8495820102000813),(1483,5786284950984869896),(1484,59089553),(1485,54891153),(1486,196417),(1487,5787134264411208766),(1489,9022688704430749),(1490,5354435686350752806),(1491,285826914830809786367626248),(1492,605553307212411641302054),(1493,605553307212136620515366),(1494,59089609),(1496,491643489188672881039368),(1498,8918787541778589),(1499,9573452042476549),(1501,310043200246517830529334806),(1503,12668987585160),(1504,17135753573000),(1505,5335924988247821317),(1506,5786284950984870917),(1507,3470297994161077125687),(1508,3122448117249940616),(1509,5552520601974100500),(1510,5570112168871086088),(1512,9612767651989516),(1513,5354150905308269582),(1514,9024617015507125),(1515,3921808586737144041477),(1516,4903895462743646728),(1517,6633774846024909360),(1518,17622442811040),(1519,4619616615592440468),(1520,6451199832566932),(1521,2861537316265887812630),(1522,4061063673318550670),(1523,4060466299472260238),(1524,14317315501713),(1525,7331634978300558),(1526,4006492714358095510),(1527,16385488818847),(1528,63292113),(1529,2952652102614655196704),(1530,13626626347047),(1531,8914932665239692),(1533,63283857),(1534,5786425963352180748),(1535,7570559716849925182),(1536,6650976079440005128),(1537,63283913),(1539,9059939229731990),(1540,2953789297324353149472),(1541,2732121387402822699016),(1543,3525638437625740688431),(1545,7824216992857750),(1546,15281673813657),(1547,8388131036421801),(1548,2953788875111890181664),(1550,32409229487),(1552,285826526601979193049230350),(1554,605063547856045406952453),(1555,17625667170487),(1556,2897311940967757272090),(1557,2621097273210493478924),(1558,2300969426219290935441),(1559,2953787186055466729501),(1560,4901607378103049221),(1561,2621096111025895252485),(1562,30252831401),(1563,16586135392904),(1564,2953787185642613005856),(1565,520033028529355552463877),(1566,8315423142516797),(1567,8984062307675278),(1568,22060108),(1569,54044750),(1571,2953787186054929863200),(1572,8776875908354705),(1573,4602449121698209967),(1574,891055069550619837612433928),(1575,9024343486065305),(1577,8777501778485424),(1578,510865519881837688920072),(1579,2953789367692830730784),(1580,6633810993684176401),(1582,33075860121),(1583,17556543212694),(1585,7930596486883473),(1586,8175374326646920),(1587,12393576749739),(1588,17553719394969),(1589,4294230028402379918),(1590,8777157636614820),(1591,17143547652781),(1593,4005999650098982030),(1594,7642613042749923360),(1595,15491464773791),(1596,7930804927807133),(1597,15489449672349),(1599,4601495834897230990),(1600,8985299258256526),(1601,13287193653910),(1602,17144230544025),(1603,17553717554838),(1604,2731993593982877962245),(1605,251778208775648232380305413),(1606,17622442786461),(1607,17626208529640),(1608,17626478015208),(1609,8777501774021296),(1610,7931767414931101),(1611,29848317047),(1612,9020486723133101),(1613,17622439658143),(1614,9023792378634409),(1615,17549412348558),(1616,7640396220881461280),(1617,8918789024483492),(1618,266450656904504278885080069),(1620,4564868903552231564),(1622,9023788611883656),(1623,6979104060021896),(1624,17625667169961),(1625,32400315016),(1626,22726129813),(1627,8777500296822941),(1629,3970393754484947604),(1631,12598389060232),(1632,17626470653088),(1633,583818867427093246586999432),(1634,15489853374109),(1635,15489438655112),(1637,33474056857),(1639,6633810030396475952),(1640,8774195042669192),(1641,15487832244383),(1642,157511465458991792473604639752),(1643,4902628894067401224),(1644,14926982902495264),(1645,8494925409780369),(1647,2621097097838388844549),(1648,4901608478557872652),(1650,15491732684929),(1651,13631064191633),(1652,32400577160),(1653,4602484857169886401),(1654,4258201093943937164),(1655,4258624131042723997),(1656,24738083464),(1659,8176061925118600),(1660,520033028529355556135429),(1662,31192355464),(1663,27970078873),(1664,17553717554841),(1665,17556945865878),(1666,17141389669009),(1667,29715960473),(1668,8773368390429844),(1669,8493543890170513),(1670,8777844838990505),(1671,13287467078280),(1673,4901572881865251845),(1674,1015743516513150968328),(1676,33470886545),(1677,7329296901544072),(1678,4349400845722409629),(1679,7332460554961041),(1680,8776400114909841),(1681,251778208775789313466044421),(1683,4348801674148912268),(1684,8777157636614825),(1685,32407395017),(1686,4620604463847408285),(1688,32400315025),(1689,4494080628176794257),(1690,15966452142737),(1691,8175443317707400),(1693,27567403665),(1694,8914932665242252),(1695,33468279465),(1696,4494080908302320281),(1697,3627380142221898376),(1698,8777846451425945),(1699,534477352296187663753736),(1701,32400315033),(1702,14113442189981),(1703,2732157377235764135944),(1704,13839241400968),(1705,222764025781895357107539973),(1707,4901572881868923400),(1708,7331635915989646),(1709,8174892216568968),(1710,2732265502591974134280),(1711,7332460550763153),(1712,15967660888740),(1714,27567411857),(1715,33735662763),(1716,6651292118163399176),(1718,14114522485384),(1719,24738083476),(1720,154965311511846454837275267077),(1721,4565958796201511052),(1722,8495402540419225),(1723,3483265227949419656),(1724,6803252396240008),(1726,8777493308060296),(1727,2621692699713742317580),(1728,17419500618424),(1730,31193141956),(1731,186496214516599340449927173),(1732,273652404375542254235815941),(1733,10597930070476812),(1734,12956660216679984),(1735,605507100032841070698508),(1736,605507009572788429412869),(1737,16591646720669),(1738,16591646720657),(1739,7930804936465041),(1740,15489447582353),(1741,30252831385),(1742,15489447572113),(1743,17625667175093),(1744,6633281921224576560),(1747,5354784432046764080),(1748,7927500217330830),(1749,9023788619750057),(1750,2861103316830013639702),(1752,310085794482836139502755848),(1753,16591646720681),(1754,251721466536834030990528517),(1755,605507136094344661190664),(1756,17140998041238),(1757,17625667190456),(1759,34425138360),(1760,33479295671),(1761,17139119787204),(1762,1211263736571845789425805),(1763,15967660890793),(1764,17143962124984),(1765,7516410002634213388),(1766,2583554913979523672072),(1767,9024340657533088),(1768,17418433174176),(1770,8776398231924896),(1771,161589),(1772,8773368391479958),(1773,1741190410886266919870508),(1774,3811382227686739439145),(1775,779818524790402621378565),(1777,2731995248200008353800),(1778,17143550018193),(1779,4493515000719163545),(1780,5930896438654176294),(1781,17413458721421),(1782,5444224066086782481),(1783,2861537421819004085286),(1785,4439719059618606216),(1786,8671325482200200),(1788,4294230510780894350),(1793,17349548988963),(1794,157453697684836452679041044),(1799,8316454742348428),(1800,14317183640204),(1801,52478499),(1803,8494921497779340),(1804,31193144009),(1806,8918787541801632),(1815,33473006737),(1816,65376913),(1821,8776875235428505),(1822,8776875236479641),(1824,8668436840657558),(1825,8988398089768078),(1827,8493750850754696),(1834,8989159110853304),(1837,9024342813417648),(1839,17622439665312),(1843,8772543758283400),(1844,7332458269057672),(1855,16385086430862)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s38148,get4 s38148 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s38148 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fa912224584da175416b0008b0e03c913602190fa02f94f205a862a08f916619d864e43f912e0d981e20c8913a027821d0c8c37e0de8b8e092c0820fc423f159823e2cb9ac105ac24a05a8915092c0022c380f244d808643e80be53c837e0de9c326d98e8a45980820fa416b0008b0e03c913638f80be58c837e0e18162446856608f815e2cb8c3e30d9ac244991161a2912e1f88cc9058c0860008b0e43e80be53c837e0de83ea01780820dc40f302f94f22c3837e0de800217b97e205a91222fb848a0588c8e31e84ce1549166092891626080f245683225b583ea44e805e57740f3122816209280f2245424b0008b0e05a91222fb848a17b97e20588c8e1548762459416312285ee5f880860008b0e43e80be53c8e32456824a2459c323a2816245985125b541631b785ee389910a122824a245843a44087562c3800238391160e1837e38c915a02f96320c89bde44b816a4488bee3dc837a15483a66b08b3e19f8c9205846df17b8e26442848a092891610e91021d58b0e0008e0e44583860df8e3245680be58c83226f7912e05a91223dc837a2ce914e1d88c9644685ba154912a19f9ac1122c0860008b0e43e8ba21228512459424b2c3800217b8e3245697e202190fa02f94f20df837a0c886de45985125b583ea44e805e09246df2c3800217b8e0e44583860df8e3245680be58c83226f7912e368816a4488bee5f8808643e87f215483a64499ac232084ee1f4869630290fe0c3899d10ecb0e00085ee38c915a05a91225f88a825ac88be4538a223a2416b17b80860008b0e43e8506122843a05a91021cf91122fa86de02b890645388be3a287ee38c8a2245647ef02180022c390fa17b8506122843a1cf911205a91022fa86de02b890622f8e8a1d8911a2a097e20e0993a31e8b0a14e8c0a0b5834e0ca912643f910e01f9a291b7c0860008b0e43e8506122843a05a910217b873e4448a822fa86dd1cfc50603196851b7d08e38a912a4578e26560448b02180022c390fa2e8873e459443b1b78f423ea8f363e28f4e02180022c390fa14185ee5f8848a245945a1d887ee446881210e9939122c6de3d08faa3cd8f8a3d380860008b0e43e850617b97e21c588121228c79204c0860008b0e43e850617b8da23898e32442915a1d4832221547f330f95211fbc0860008b0e43e85ee5f882d60c082ee44091621c598f224547172c3800202190fa0c390fe0bb9162075830244082d60e083862b1812e0b382c21eb822608d985244c46df3cd8f8a02180022c390fa14185ee0e083862cb8b162ca8be62fa910a24591121d480c61c582d60c082ee0c3910245890fe0758ac604b82ce0b087ae08982361b791311c5cf423ea8f363d38f4658985ee5f880860008b0e43e8156053805e040961a3a2808201f911a43f965e449871604191620cd81d62b182ce26487ae015884218a8415065c53a06545ef0008b0e45485ee4448762446877670947b30de83861d085b51ddcba222f98061dbc8de542476302180022c390fa02f94f20df837a144873e1cd83ea020807a44e9a9643f473f02f94f20df837a2d98b9e50783f117bcb0e000914e02190fa02f94de24285ee2e78ba22e68e8a459915a229808227d45ef246891623880860008b0e43e80be53c837e0de85ee45985121cd83ea017808244e980657747372c3800218a866e18f86521cbd15a44b912a1c9ccde55845ef24689162388b0e00091521149c25119c5526e3445360188710c8cb0e000862a19b8672196864644690fe44a912e0269a6d03cc0be58c8b0e0df838600080f244582be3308cde44b87ca17c862a18b895d0afc0be3dc8b0e0de83860008d16341862a3248cb632b912a442874a16e40f323880be58c8b0e0df83860008c362b38cd62848d1636781ca07e862a1eb85ee44b40bf2c380021148e8a26d82be24588e20c880022c380be44d80f2455808643e8ea25f88ab61198726264810204b88fa05447270af89160008b0e02f913603c91563d5848b30f8716449446711982be24580022c380be44d80f2455808643e84ce13b8512449911a30f8ba232043230008b0e3d580f245580be44d82be24584523a2808643e8082446805e2e8848a597912613b87160c889b51c5c3820df8c0a30d968a12443230008b0e03c91565f880be44d808643e84523a28082446805e2e8848a597912613b84660af91123cf8c7a3208e26154832244246eb15481b1175cc3e449448b0af91120008b0e02f913602190fa3cf83aa0e9912a4488506031908d119c2be44480022c380be44d80f2455808643e8f3e2fb8be6448910a1419249114c0022c382be114915224588da03c915660195de027963d114c2be24588da0008b0e03c915660180be44d808643e8f560e0837e577803202891662ad85122648c0a30d8c3e4458882449443b14e84510afc0022c380f245582be45497e2244945a2fa808643e8f5641c8e8a0ec915a38c98a6133843a2e6845331e91263029bd9) (ReplayFast.packedGroup 6 0x92915208f911a2ea80be3dc837a0e184563878cae346862a1ac912a1d085ba15d87b1115c0022c380f2455808643e844e44d851e08f911a4429c061d48dba3d08faa115862a1b186e221544570008b0e03c9156701808643e844e44d851e4428dba3d290ae3178f363e28f46589823e4468baa09291520c891163068c1e1159146449912a24487160f383aa444841603194e1115c0022c380f24559c0602190fa147910a36e8f4a42b8c5e3d08faa3cd8f8a1d4824a4548c1a307914644981321c5884e21598ae1eb87d6195912e45890fe0788ac65f2444f0008b0e092915208f911a2ea80f2455808643e80be3dc83820de83861af82960f99a1a38e914e34691224429c063359b3e324850e445912a36a875e11585c63d289f24388d410f9cbaa1af96a10ecccae096ccd637c8d05092c15a709418b0bc99c1056c0022c3823e44680a22eb88de5bc95de245899645487a62c38002453823e44680a22eb88de5bc911224595de265915229488fe2ce88a2092912a02f96320df83860969136062878210784121a6804e0f3912e6f991261f08159062c0022c3808643e80f2455914e08f911a0288bae23796f2444891657789964548a5223f88a22ce825a44d851e062912214891260ec86c628790fd0ecc0022c380f2455823e44680a22eb88de5bc89165778996454911223f88a22ce914e294825a44d8dee02190fa0c6851e2cc824a44a841634483d2335912e445862e1f28c1e267425b0008b0e08f911a03c915602190fa0a5961644884ce062424b0008b0e08f911a0288bae09299fa245424b09680022c3823e44680a223695de265914e454824a44588320dcccd6559425b0008b0e08f911a0ea80a22eb80f2455808643e84ce147841e1a89135092cb0e000823e44680a22eb961a453891244488da57789964548a5222880f2455808643e824a448818b0628bce0319b15092c0022c3823e44680a223695de265915203c91563708bae24491120ea88e602190fa02f96320e0837e0e1825a44d831a0dc96fa105912601383d230787d26f9912e12495b22678cc23d7893209286025898156053808a0418e863ac81d10dcc0022c3823e44680be58c837e0e1862a1ac867e4569bde44b425b1a899ed092c0022c3823e44680a22eb862a10599ee0f49136190912d08fc0022c380f2455808643e80be53c837e0de851a08f90fe01e83f20fa8b662e1862a197864a1cb423f0008b0e02f94f202190fa03c9156092913a08f91361d9915a0968ba602780be58c8b0e0df838600081e62379bea3308cd6337911644b87ca17c425b0008b0e02f94f202190fa03c9156092913a08f91361d9915a2e98735092c51a0df837a2e2824908fc0022c380f2455808643e851a096915a08f809e0dc83b20789aee5e043b32c380020dc912a096915a2e980f2455808643e851a08f96a2442809e44b863202f8f722c3837a0e1800245381e6328821a06385c10dccb0e000825a4568ba603c915602190fa146823e5a8910a02780be58c837e0e19b3e32d8da238e8e0a34491524458cc2337912e07999e26658f9a45399060b5833244488a229591024438bc603087e63fb98aa0f985f1096cb0e000837a03c915602190fa14680be53c837e2e183ee0fc805e18a914e6788366113416b25180f503cc0022c380f22e78b9a3a281630ec915903cc0022c380f244d816a4568e36058911a15981ef1af85d66b041630008b0e03c913605a915a38d808643e80be53c837e0de81ee133823e05898063a280820fa8d166cf8cde096423f02180022c390fa02f94f20df837a18a86c211783e9058cb0e00080f244d81ee1509126133816a4568e3602190fa08f8c7a3028162244945a313810e6f68f5e589848a45483726a090fd0dcc3120dc448b2c3800205a915a0c8ccd672a41630008b0e03c913605a915a38d823e31e891626181624548b062bd96a20b2c35a2a541630008b0e03c913607b808643e911205a915a38d823e31e8916261898e13380be53c837e0de81620b290fe01e83ea1979b3e44a42cb02180022c390fa03c913607b855a44880c6133816a456843a4538e8a2298a5202096a262a8bd244241630008b0e03c913602190fa0b583060bc8312440916243f81d60b388020589906096d12e18c912908fc0022c380f244d816a4568e3617b41ef0008b0e03c913605a915a38d808643e83820df848a323815e0c882ca2fb8bea08f8c0a449910a4488916444898e2618c36031924a4458f463cd8eea3d3849612481061eb87e2458912e07b82ce1a482d20b583260d0888e0899102454871e2988259122c0022c3848917bcb2634645d72cd8d1905ac0022c3816a122d7e26018d8d10ec09e65987ba245437301e81510c8cc8e0578bea60e42cb2f996c905ac0022c3816a0b2423f13380022c380f244d808643e8b2e2fb8bea448891613f84da44691266b08c3e60b8862057416b0008b0e03c913602190fa38f816a1338c8e0578bee)) (q (ReplayFast.packedGroup 6 0x37998314d8c36208449db3fa90950cec33a1589669275c9da24489d54d7c0a24c4535b14690394d5c7f60b353530eb8b3d4d3ce2e2a18afd4c1cab64c1504329880c24108ae94d2c6c20d982150c8c8e20c853470cd97e254353431f083c6127460f23881222ad805a1838a114cfd7e25a053370ef8b7e0fe53332b58a114cbd52642898991fccba22fb87f14cacabe07c8a114c9caf21bf85a14c8c3625cc9cbd4c7cace5bb51af24491ad4c6c6c2085531753398854c4c1fa657530f2b38c3638084c10c9c2d20c982394c1ce3e2688b05253cad20cc894d2c9cd062c98c794c0cb2606c52ff024995d4becbae02884154bdc0965b352f33068db63184c3b3808c3a57252ef07999e208486a607152eb2ad83562698b050b2cb060b28af5404cba6586400300090113edc0023ed4b130008b11393c0023934e4b0008e49001c002001500f000900d394c002394501f000901d10ac00210a442f000842d4b9c0024d552e300093514a9c0024a95273000927149dc00249d52df00093714b6c0024e152d70009359478c00247851e700091e5485c00248552d300094354b3c0024f952cb000936947ec00247e52c7000943d481c00248152c300093754afc00251052bb00092f14adc0024c852b300093014abc0024c4526f000926d4aac0024bb5283000928147cc00247c52a300094014a7c0024cc52670009265498c002498522700092254a6c0024e0521300092114a5c0025245293000947d4a2c0025035287000944d495c002495527f0009379482c002482527b000948949ac00250a525f00094a5461c0024615197000919546cc00246c5183000918146ac00246a519b0009199463c00246351c300091c1471c00247151bb00091b946dc00246d45930008591496c0024fa523b0009239494c0024be524f00093ed47bc00247b524b00092d9462c00246252230009221491c0024ab524300092bd48fc0024b9523700092d548cc0024ac522f00092c9475c002475522b00092b5487c00249a521b00092b9483c0024b0520300092e147dc0024b451eb00092dd477c00251451db0009495474c0024f751cf00094b9472c00252051bf00094b1469c0024f651a3000931d467c002530519300093b945fc0024f8516700091c9458c002521515f00094bd456c00252a51570009415454c0024e2514f0009455451c002486513f00094b544ec002496513700093d544cc00252b512f000948d44ac00246f512700093c5448c002512511b00093b5445c00248c5113000938d443c0024e8510b00093b1440c0024ea50ff000939943ec0024eb50ef000933d438c0024ba50df0009229434c002477508f000932d421c0024ca4fe300091913e5c0024d34f8f00093453e2c0024d24f8300092913dac00249e4f4b00092a93d0c0024a54f3f000921d3cdc00249f4eff00092993b8c0024a24eb300091d13a4c0024a84e8b000929d39dc00248d4e73000922d390c0024974e2b0009251388c0024914dff000923d37ec0024734dbb000937d367c0024d74d9b0009361363c0024834d8300091e935ac00245f4d4f0009335351c00250b4d43000924134fc0025064cf30009421336c0024e54ccb000943131fc00250e4c5f00092852f7c0024f04bb300092c52c7c00247d4b0f00091a52c2c0024d94acb00093f12b1c0025094ac300093a527dc00252649f30009341273c0024f349b70009479267c00249349830009471257c0024f2494b000920124fc002504492700093f5241c0024ff48fb0009391235c00246848bb00092fd220c0024ef4873000940921ac0024c94863000930d20cc0024c1481300092f51fbc00247647bb00093151ecc0024c647a700094051e0c00251d476700094a11d8c002511473f00093d11cdc002527472f000919d060c35603881811c5c4d61d0839a70244a3000849e12884d610a46e302e90691b7cbb63808cd61a2c6c6345467f27b8201175cdc62948aa60bd8ae9171c7d230a849d16ecbb223545772038d9d125c1ba0c78215056c31a056448b1e1855a22741db076958d117ca9a284445753d83e9113c0c605543873648d9e1fe8d2d0e0c4923e085f10dfc3422b298fd0dec1ba08842c70c982c50c8c1320164163075812e016415b37a8851021cbd262a40032c380020568e8a0218161092ca7e2fe823f1e397a903cc36602fc1e656240870008b0e092915208f911a03c91562ea844e44d80be0c891160af8dc602191090afce1e5a740870008b0e092915208f911a2ea80be0c8911603c915611591220e99ac21489126307808643e844e44d851e0e0837e1f484923d68faa56c815a3a28bc6444891251682be43f807e0c396210afc09a105804e08782d60d3884e1d5910102fc0022c3844e44d823e44680be3dc837a0e1862a1ac912a0af910a1d285ba328914d0afcb0e000823e446869a44b862a113913609291522ea80be58c837e0e18e1e32b82be33085f21f2825a44544570008b0e1139136) (ReplayFast.packedGroup 6 0x33c8dee01d88aa4f6c3fe3c88f263f790ae4f1c8ea2d38c6114fc8e2244812214f97325cd898233c8a322679a324e5ca2e4a4453f4b1853e3e4d36a33c453f1f783960f7807622a8f92267808e0799a320d79ab2016929205e84ce14f83da19880ae580818e6454f9322a80760e5819e1978f923c883fe0fd84ce2d788ea3f48e5a02b80ce55083523e04f9322a8e6203480ce28c90ee3e0804a260418346c800223887de443839624492c604897f606089064e5899e067865e01b93c60fd8f223e48cf222a8e6202b80ce6938f813e4d7f63e4418300088e21f793c606047df2de8b7e1f753c75fd88e20f083be25792de07e960a4de99ce025933b260833a2674fff37282f6214418300091b244386525fd83960f789124b188e2048936a33c807622a83f63c581822608a3228b899e4a4808e0798b9a046805a0f6854630f9c8e0618c820d18bee03f418319497f60e589124b181224de92de1388f6264590ce03390ee3e0855e0604f63063819e267808e079936121fc9124b188e22d08b522d3936a33c807622a83f6078d52a23a400346c988644380020e5891607887822679a7633c80762328b7e21f89061948f624a4811a25783c20fd8f223c58f123c98fde55a90ae3ff88ea009907626d97f62fa8b9a4ce8e823028c2e32085464b7533b2e697f63308cd24588e023418c8e324855e5e590ed41dcc121458dee3184fff400902a2914f6346c910e00098862458782078899e21f89061949a7633c8b7e2328076079808e0e58a2e26097320d8821207180e65c48a8205e84ce2be811e0ff8aba4b78f264588c2e0ef8cc62d8487f69d8cf2079808e68c887e4a48efb28b8981078d1b200081fe070878244389160788cf23be89b63d889066ca8ff13d8c9164438efa26d8bea5fd81e233c8b7e01b865e0f783963d883fe1338a3226098a624b4f633d88ff328c89813d8cf1655a882e2458bea5fd910e06781fe41d85ca324892e2e68e326299b9231e8d0615186ca3388c4d3bed88624581e233c8b7e40290b201b865e0e58c123be929228c89823d883fe3c58f2642b8c5a3188da25688f823fc89063768ca655a93d53fcd7320da9a425c18a7e43b8bca4724f635cc850214590ee6cb89053bec1e223dca3a33c41e323780965cd88be23d40430ef8041046c69e078808e5e0811a086484736b82f61f5973e0b1404330b87ce1388b623ec8845000d10e010800221844a359396ae046c34607140032458092443899e07993c6241811a133856a14d854e26d92de43b874200091f60cb964e4a49a7633c8a2e6638981000d8863089006079809224587ce00089820d896f656d986a4a4862a33c93da2e0961221140031f3811230882f62a88dee2138faa3d68ffe1278b5e000411b62189164f189064068f2e024811a0ed83ce4ce83d24b787820b583460d8832e2578c2e69d8f8226091f61f18cf22a881122328ffe3fc8efa3d882b608a84a1046c91607993c62418092443811a0d1836207189824f293d35ab92914f2da764d9ca2e33c411b621901a3cb90060798092245966a5938102046811e4a491f64b7865a1f393ca1a5895e4f493da4d98faa3e980023d696323338c2e0f184a216385f14f6cdea36f8de6260916226d973254353d71d181aa1725367196936621289b61d19a163e053d324582de0bd8f8226097326af53cb02484094f1c0924c5c5620d786ba0aed33a102404307f81c246c819e0ae9316218890601091626b28cf201c98861e08c266b28cf202493c61958a3228e89824a4973241d998e47d87d62aa93ca2128fae3e78ed2539820235f81ce330895e4f3c3d24df53cb3688dc64f089b51f7ccf27179291010c09206786566b28cf201c93c628c8a3a26092925cc8aba6638e0633591f64f08af601087de26d895229f8eca05f91ca3e984ce4ef53c70c582fe0b989823e091f65cc9cd14f0cbea15a993941dc71e1d198c63e04ef708081ca284492f28e92911f7c2020738a3a25792920f48ce24df433b28c8cf10b1c74a37788490aec916218809215882ba0b1966a0da856202492de26083ce10286be28d92910b1c2ba04792dd0aec56202489160ae8102011811a5bf9a1e102862a1af82c610483a662191f625792921e089b643b81ce1f783c63338c2e13798410b1d8862d98bae47d895e4a4878233c81ce1f783c63338c2e23290750aed88624580920ce856259a836a0b5898247d8aa20449a1e1e0895e30b83c618d81ce1f782ba3be8ef63ff96326d6404b1558181010c0420128a11095c7f60b1424f093892e09553bf1d28dda21553bb02395f54e2ce324e253b70f680594ecc7c213b95bd4ebc52e62542830a0847d4eac68e079861a00e9af14e9c1e602693a30f383214e6c6ba1528889186c68e186539715b9ab14e4c4e64e3c0820fe538b5f883362c153875d695dd4e0c3ce0478092016537f2ea955d4decab630f813273f537755b85bd4dcc102302896a73f98854dac0965775367))) (q (q (ReplayFast.packedGroup 6 0x73f82d23308c0a30d87ae35c91610f2d5263ea8e9a3d384ee1f3810668a8852123865218b8b520f242b713b94ce620901a3b680ba2458a9a2b38ad2299916247d815637287d20418e9a2d18ef21d1872208b82b516ad4ce62089161db80ba238813230f9cfe2a68ace2b4916247d8dca1f587f229981563a88eae54990563ea8aea2138ffe24785ae16a8e551fcc51214188621fc90ed093d8821db874a3778a5e09392de04c8c3e73f8a9a2b38ad22ba916247d90561f58fb2213884a144865621893a6267424f6208a5e377874a1db901a40d80ba13b824e2d191f62b4812e73f8c3666f91623e087d229d884e2678faa01890b52d1c4ee06287ce5754a77079876e2388ad204b831e0b387ae2138faa5498156299c05e01a95de33c424f13b8ee63bb94ee54990563e8818a2ba884e1f48ab1050c9161db94ce62080ba4de8ab64b784ee0508f8206a8746093899e2998a964728af62be8a763688e320cd825e4a491f653b865a3e88e5d299c74606a8ab602e8e262bd8a4e0978ee62f98a6664e87b70198861093c1423e0874606a937a4b784ee1db901a3b6988219580622998ece3b98faa080824e21082ae1ed8231299c0ba42d41432ad9882299899e05091ca3898a862bd41430188656067937a4b78ab62b7876e406903662080ba238874a05091622b6ce0e3d8414313b8db21f488563ea8fae3e795263b494e60508ef604193723308aae35f4a674de92de13b8ade1db900240a80ba07f834e72f950e3688e2638c916247292921f4874a196884a3ea9526290896f01a81551dbc8e220b82d60c383020bb831a2678f8247d89820798ad24d1812e63b82c24de932a0b3826a08d82161828825014c00246c90260148905106c31a0a989810b1c8563ea8fa65498f72172800e00581550a9c2d60c082ee3e098f247d41d7549976d014d10e25280520a98cf1014c9120b198861e0896e260831a2fa80522d98b462d0876e2df8c8e32092922188da23868e0231391ca458874a2a7884628c841a10291f6267895e075881e720405324498861e088ca25b89820c68bea0148a2e4a48b9a3238c823688e1a3808c0a31391ca458874a2a78a3226781e6106840a25783d61a78622284881e2b6440b62b8cd2102441b3308cde25798ae102c7ca5cf42c718a8656194862e26788622578ba202683d210640532fa803e015805218a86521028861014c06a0c689126218a2e4a48b9a3238da23868e0247291622a780523ea8fae5498fda57193e223a8aea43b88a22938a665ac8f81014c74a2818052015831a0b1885662b87ae144895e188869a218496f2fa891262198a64a4865a1db907233c806a2328a3a267940a25b89fa50093fe5018e2638391ca458874a3268cc642e540b27f940a4ffc2d60c08afa2a08f8125bc1e6284932a62f93fe2a691f645890f20428c2625b540b629929228e899e196806a33089fe500940638991ca1d28c9a42eccee43190ba3f6956a23a802a00985c9501d8a64a4865a64e8b06218834e0e585123e080b25d854033688dd22bd8a7e47253ff0798a124ca98be2a691f64588cc630987d636f8d7d4fdce6a3dd85c9409d0262fa99264a450271e093f638f891262180022fa9b66057876e25289c62188c0a6c98cf207188ca21f8e3e244988663483665ef99364cf91621a391f62a68cc6257810a0f0896e40953f72608bea649929228b8a3633c9a96267476f2d98b762de8cf221888be1db53f32fd99dd30ec54230e53ef19483ea2d283fd118c39a11853eb2fb852e32053e70e586520198b726db53e302d850605553df14497614f0cbe63868c8d4dac56a32044631d084614c3d73238c93c145dd7fa2154f9313587d2213973a6074f6330d815d3b1cbaa1b1841d361c55e5c94d03335917524ccab66dc453f3618ce5060c9121eb87ca4c39175000c53e000973226093960009732260853e060886218e87df28c899d18ec09207984a1000c002244853e23988c246c92c622a8122060886202488e24c4895e443863a26d8ba215a817e06180ae0b587de24c8d0226783466994d03067863601c8e5a3b18a320808982073972247d49332e8838a0e6841e43b8bee2cf8d0264e47df024856a06192921f7887f28e899d1f7c3623be463b14f800246c8122060886202488e24c4895e2778ebe44387de26793a607992de128805a4a483b618e8b821e08cce30582aa241835e5f542ab37987c213c8c62427909642896323d38faa17f849e21482aa07447df24492c622a812202488e24c4895e067863601c8a3a4a48c520488092238931225787822db8a3226096562ad890673f87de0b5833e47d81ce1f182023b38ec23f68f7e23a8b562d785fd1f7c1862c185363818c4914fc0022388cf25cd9369060c1821e041e314581e20ff418300091b2443839624492c623887de06089b614f890619493de21f8f9214586520e5807622a83fe3c990ae3188c5a37b89322608f6264553df14597325cd8982) (ReplayFast.packedGroup 6 0x3828c6230691612d1c94a0798a665628861299cb8201a8912621839614686620ff8f2642b92f245898d23be484729981e62d189126218f8225289b60d2806a088931a21892920e584b614686620ff8f2642b92f245898d221189812d1ca663e0834a0888862079931a4a48b8e19880760e594ce24592c622a894a26d90061468fc20ff8f223c98fde42b88ea21188d22608b4e2ad8c624d38dce4724a774e98861299c1e633c8f82027834a08449b3237938525cc09a6b645c35e685c10dfc12e0df48db2a0959d20ac1f24cc440b2ff8e1e596415b3379715014c55a4fc4023008891201489b226e91b244380022528cf2056890626098860c687f2102886117bc09a6be440b621878228b8a324a4899e1b785ee02691626be8c262a78dca43b874210247f301a8396194851212d97620ff801e3c88fde58988ea258976d12dcb7e1e0415b056802201489b233c89ba1f78981106c56638d81ed056d10e079841a056802201489b233c89ba26081e600c9af21b09395056c1e60568862118c09a1ae9af1056c022244988601489b233c89ba26087822328b7e0568f2628b9292050990a2578cc233583c22d88c26458415b008805226c91b233c910e000894a1e08b7e0e5806a20a83fe0fd8c7213f84e60ed83c243b92de25787fe12d98ce4ea402301491b244380024b1890a621897225f89a2266933a118894a242988633c806a22a80ba1fc8906260831a008884a21893a602692de4c484ee2579532056839a4a49afa43b484b0e5851254c40230c6878201a818e008884a2188b7e4f7484b07993a602692de4c4895e05693d11fcccf201a80ba26081e61fc818e06a8f820d28845088c09a1ae822120acb7e20a484728b82161b0929120ac3fe0fd84ce13983b60f092de635895d1fcc78222a87f221883962df8e623968f223f483f6200cb5e23a47f324298862e885666ba873a0e283a64728e5643b8a5e2f48fe5056c31a13b87c2055957a05647171f28dca63a44634b1890a621910e01489a2266933a1188906194865a18b87f1118d10e01492c62429886268899a4ce81e6106c62a11888620269af1060d30234641431a38141014d10e01484ce00091b2060841a24498862418566150855a1e0894a218839601984624b790ee04383be02d8456052441b1e0891613392c625280ba24185662188396019846215092de0ef841a0fa8f223c596261c588e20b593062608312062899e05291f607981021dbcad2640871b28482ce2008ce51c5c2d638d87161b0899e0c4930626047172e680660e580ba1c58cf222a8e5a063819e6b7899d1c5c5ba2cc8d19106c5662188066133841a0ef8455118c62a19886324a48142257441b02e84ce15988620f2c06605541831e08052133800246c818221883ca24588e25338396620894a299876e4fb84363c843cb0e584ce244988625280664fb8f22589841a133976e4f8810e43b852e4b7418321280521338c5200091b214e8552060846224483ca621899e6a5894a4b790ee33c810e30b80b61d0806a232814a28b8e9a54989823fa8faa0a98a9a5008855118cba2154853a133891653388e2620894a4b790ee299876e02e8462113459b0289385118c7423a7952654d8faa11888422158bc21f48da24588c3631e4183014855221284ce314800246c9292060899e06783ca24588e25339882252900a43b8a661db80ba42c839a1d084363d18f7a11885ca2f48ca510dc0ba109d62605543cb067891a252901a43b80620c3908a02d839a1d093e23a7952654d956a3ea8462172885634e8bd5060cb9a014855214e8436212882e133800246c81e602685ee16b86c61b7964e086859a0b5818e071826e09d826209c834e0c7882a1c68d3206089122608bea25598862cc8d1235791624b791f633091ca30c8a9e211418324588e2060894a40291624b790ee26091f6299925a3c38dca11384260f2418345b916a45c81821638715212c656194865a18b899e1fcd29221885ef25785af02685ab33793cd136ccde1a49715123cb9a61341432e68e366134053014800246c814216b910e2528906242988617b88da2398b9e29990063f088ce16a9292236848e1e0916233184da38f898228d899e182c09e57744db1e08b9e2368c8a3238c0a30f8b2a2fb92de67f950a43b899e21884da19983be2de974d16ace3616a85b917bc90a6218cf217b899e3fc892e2ad8e3e2e6873a0b245ef17b890a621898238f836672f45ef33c8a2e4a48b9a38d86c217b8c8d16bc0524b145ab2ca8c8d123cc36384815d0adce322bd42b3554976d050c05200091b2050910d093c60a085414324588e2533988225280ba1db8142260824e16a92de13b82b616b8a66055848e5498faa13b876e2d1884e47d87d204b82b245845af3688dca37a91624a48c3672d448f472901a4358f2e1d187221d08f824968d2610a90ee2fc848e3688dca3218c36458448f3a694e61db900a3c388e20f291f607c812e08d8a12)) (q (ReplayFast.packedGroup 6 0x3ee819e088953222d8a3228e89824a4904e6e0834225791f618d9b99088c782406908a0e6839643b88620a592923738b6a6ed4207244988601882d60c4830e0be82e226089063e091f62a099a665d98f62af92de43b8cf213d8c2204380b60528eae42b87822db99ca318415b00091b225292c602e94ce2458022443819e018815a241820633089b627f8a0e406903608882d60c482fa0b889822ab8f8247d837e669934e04b82ce45892de47287ae30784f62f18daa4394223018819e02e842e218822222a892e33586be2ea91625a8829647290ee36a850e2e0844d088d0063f08a0e2388cc233c88ce0288bae2408f9a25f88a201687820ed83ce4b784f6305815654c8e9a0e68e8243b8b6a16c420724588e208191f607c8ad2284420700091b225292c600889b6443891602e819e018815a24182e210b886208181ca07e8036013895e18d82023b3952605597b2133850e4b790ee668929223d8bae6ad420724588e2284800246c894a0b892c600889b6443891602e819e018815a2418a9a2ad89862628ace260916237082063e09042298822a2ba925a412952605597b214392de12f90ed081d2c646c89162ad898200889b62b39162370898a2618a9a443800225282e210b886202e819e018815a24180260708242081822e496828e4b784f630797b204182223a68f4e539849a1b68d7910bc06202e8396197851a5d88b721e0428f0f38322028833908bd01a3b68f2e02e86ce08b82224b7842e12f90ee0e6850e2f3845a10d8f45088d7b2041954d081c9162b3916226289861eb87e61fa87da25792de49683d612e84c61328772188862603e887a1c3828d056c6560c389b6238851e0558ea25498eca3ea8202072861621588521c887464968f820568ef62b38ad245887d647d415b1eb81ca27f815a47d81ce1f581ab2578ce2458415b04b82360b4412b3358829045c39a1cc85b66eb86e5009c02226d802646c800225280b20798242071910e06a8116081806a241822204a8462218839629984b64a486c24c69af20b5803a5d8815a18c895d118d1b2443802609081c6000811624181e6118412b46c8002443802609081c6045894a24184f6143851a4b790ee21883a604a4223245822213d851a29d42234b188aa01a82220b5836625b95322608b820e6839637890ee21885b30a59291088c1e6088931a21892920e5866212d9915081d1b2000910e0098242071811616c8206133851a218809a2418cf21ae9a8516cc2420b5890633c848702792ed081c2063a894f246c8002443802609081c604581e62418cf20279af218a86ba1b088624a483960198b860ff420700991b202c800244382420718116079890633c815602780666bc86ba21841171d181e606a894a02c8302147811633c806a0558e9e54994ee3ea825e08198861fc886202696ae086929218a8de6215420724488e24b186162478b81045c51e07988de0278616086862a2158faa549811624485b24b14117237891605589721ed402700891b2443800208181e6045891262189063e0894a26d851e0098cf2237809e25c96f218588622d9839619480660ff8f2642b8b8d009c1e60098da237b861626089fa109c34e413402701a9886400902a2778ebe14781fe10982d60c682ee26091f60748abe1e08c122db88ca31893e63f590aa218802a00780262919626026997e196814a257810233385f64058236496442714798861e081e301a8c122db88ca3188fd642a801e109411700891b2000910e0818f824b1894a26d890653389160458cf202785b1045c1e6238890618590063f0901a3a5851e02e806a22a8b82055814a12182ee0268116218839619484b64db88d207846173798dee37192922609a0645844874068e9624188e2079815605282d60c682ee040821226091f6045805a2ad901608d82ce4ca848609a86165ee8d8a2094b831e08a4b3ab90ae3a894de2db93c516cd00240a851e02e891623881e607f88e6577897e25d89962848982330831a37b87822e08ea23ab952653c90be42b8faa292851e1968b6a33b885631885b2305954629dca764b74b8307988e201683b62778ebe07f8156053806621893a665792de257810618b81d24ec4b470c68ae9211d92e33b420746c8002443802221181c60d2818e0798b4608192921b0957e56286ee017803a218815a0e5894a26d92c633c895e02e851a22a84b6248c63264542070d281e6063894a26d92c602e82061bb8cf201a8b8222a958a21883961468662645420702e818e18a86ba08188620e5851a0198b860ff99163c9892222a90ae3198cf226c8de22604b47079834a4438912621894a26d8b4633c88de02799e225c96f255f862a2188b664a4839614680660ff8f2642b92f245898d22608de22e3cc622d8cc121e04b47244988625289b6079834a443806a2d192921b0957e562803a218839612d851a056895e18c83fe3c48f2642b8b626df8cc233591621e08c1a2329bb92d8cda2) (ReplayFast.packedGroup 6 0x4e4540b32b94071ea84094f1ce3e2e693c62c14d9338d8b9a6cf4aef3318e81205cbc62bb44c32ad8cd63818c4234184c23648cae205540330391614ffccb66e453f32ad8e3216d93e72bd92ea2a553df38e8baa34653d32b481354f3cc165a4539732d8ac14b8d9464b849a72ad89a64e553c70b2906221e85b5223c4ce1eb871e22353c319586423369a7e2f753ab0ec92d14e5ce3a0da8b054dfce0a130534718a865e4d191094decdc2375937349983b24984f672de84e63d9535f58d8c614d3c78e2a55347178878a1e38a960b288762be53332a195814c0c30e0c59205406c33640652ef02083be6ab94f64e441832e68e360604efb2888ef947fc3664c1516b45a916d45cc15258785c545bc9a238c9cbd45ac9a22ad834e2a582b52c9cb9a3358c363808b25443ce324c850e70c79235435c6822f750bb1a3977d410c6c21ae91a140bc2da491502738e86c26df8a0e4d2501b20797d93ffc30266b419b29a830e06680c26bf4ffb3039309266cc3e2668b9e4fa457731085753fdc66e33b4ff336a8c613f9cf5a4d04fdb3ab8a4a42b999d3eed1f213c91e134bc51e22e48172058d2d3e6cbc62f392e1263c98e0574f9359e83ed3d9cf660fe4f7b2f192b53ddcc6e2644f6f1d48f913d8ccc25d341275cc81253d1c5162b2412704989913cecbc64984f2f05596366c64f0f3c38dfe19d88b93c3c67219b92253bccdaa35f4eef0d3996d3b6d03a0f08cd25d24ebf2798fd52f5c0662f54e9729f8e1e6dd8af537dcaaa0428fe922acbaa26e8e322fa9b7e31e993a33588a937ac10a5db4ddf19b8c9e35ec3964f54d3b2d69309349c10a1f198490dec3460de45e7299810e1794967259976d125c50660441df0778495338c396329c6326f14c9b0e680b6396441f2e8841d322cba63454c87192930931cc5620d4889d319c5da174878a06f4c572e98d1130cc78e1744c230d38a95307c6324c2470f57196261c38ae92fdcba66cf4bf32db851629d4be314781e12f5c3924f894f65514bb70428ff9274c86e358444b0da89be112475b1d689d12e3cc0270745e758d976d16fcece3dd8faa080884217989ea16f4b872fd85522ed89ba38c8c8d2d2c06614495263c78b8641a8b4a6444b8701985125498f1e41a801a0fa4b8355a90992d9c3965d8485701985122158faa5498f1e2d8c15600695452c0c7a23584acf02c83020554aaf0ed97512a2cc6256a903929ec3c20fb8f2642b8a6529dcc1222b88ca01d8fd522dc39203289e622d4a673048b6a3184a5f3c889e63f788e928fcabe4e249df14180b6018830e0e481a226249d30329aa5262c1563a789e6396496b2748362543492f14182ee210491f3db93ed22dc06e064991522ac53a313484b0e593ed20acb6e01d85161fcc3c218f88ea54a97851facdc66d847b72f190da4268c551ccc5165e18b5231847233c797851c3c96605446eb13597e5107c6ba159841d1b9c4fe3fd46e302799d11b6c066212466714793e5128cdbe51a448f1a7848d029c0a6128460f07e860d196c50e6a34637193953d106cbaa106462701986e117dc4ea6a745bb0d991fd16dcb9a4f045b30d099a5132c9a24de44c7237935d12fc35a4d344bb26f9711126c99a16e41db1a381d9118c33663b445b2f98f39113cbaa694443b0d68b0110bc3666f3437f1529a790a7c1ba546428f0f5971908bcbc629790d9009c3ce00942230278211081c85255c85f107acb9e6018439072c66a0bf8201067cba21ba415b07a97c100fcbe637d40271488411008c91a245400346c8026267815a24680022528062443819e070802226d901a40b82060888906195851e0a78e9e3a88eae54994ee3b290ae3ea82024ef81ca00f81ce47d837e3e080b21d1842e0978dee29e403f26d851e2449886400902a257822e0a38de637b86164a48a3e00f805628187f24df88610dfc912621844e0df429f147891262181565db80ae02c896a0428f8247d81f2113828e4288faa4ef8856472871e1c88a8a49682360a7444f3688dee185898227e832a413422346c845a4a48026267815a2449886000894a08880b643b801e006910e070802226d8206400902a406908a24680620a5844e218865e1e08c122dc83fe3c88f263f7962642b976e3188c5a2588be223a8dd628f445b46c8026267815a000894a08880b643b80b23e0801a44381c200889b6081844e1169a9a218445b199891262180622e18a3a53583fe33c81ca3c896265db8a36040810a26097ce47d422346c80260708002252899e056802226d8206088844f00889b6000894a1468862009899e056850e43b82964a488f610dc8de22f80a26a8422324489b62468062443822210bc91262181563ab90ae0dfcb620a3cc621e08b6e2dc8b6a33c88624a4822b23788be429422362189b601881563ab90ae4018fba067822a2a6822e1e0822254c88b623282b228c810a2608abe47d422f26d8b62621422b6218b6236880620558eae42b8ea23b29006)))) (q (q (q (ReplayFast.packedGroup 6 0x515c0b61b953471ff83d66fc52f72b498e5093c26a09344532ad8e262c1440f484831a4a2417f1039255021c08605f89aa15a8ba223889124bd84524fc93073c38d4245cca1e2b14f0f2898a1638a4453308845105fc9aa2388122513809215a817e4c4818624483463c380fe17b8ce53c3c9aa024856a048817e0618ba22388912079834603f8d862618a11101cba23868be611681b21019061395ca2a4954c3707a819b2889269021c086106819a30d84532388d0a1148cc9342c8e228a8a1a38a859a3504c3706680861068c2328886572898e41107c1a206d9115066c086079809a1ae841e0ea9af1021cba2244819a07a80862b286561b1906245a8a164a8465707a8aca181ca224a2449749a84472888765021c19a4e981ea02681e62e8891211186c616b85ee1b7964e41882d645a84960218a16481408722b806a18180ba2788a164b089f247684ee02146072448a164af44972448b1e34f8ac62c28d4e2f78c7e4b488b202e8a521f08dae2f4849639e8fb1111c19a111803f02681e62e888e22ad8a1200f8ce60f4869665f8416086834e65a403f2ad97e22448e0e30d950e2bd803e308444706681ea1118a2218144472b1819f2868cc9066cba22448f0e3f0819a3508dfa4958e2237f88ae01a80ba2858e2a5f884ca2ad8e326588af62c98e722c18e76293926613b87d230a82d60f1815662a8e9a3a88bc227b8f4e395819e1248446437419b3f0819a103ca2649a419b3f0819a450862a195864228989123f088c22e88bde33683d233783aa32d844e1038c76342419b3f0819a450ca262b2419b3f0856e24488c22e891425f884ca38c8b2665889e62898b1e2c28c7e2f783c6334819a36c92d211682be10185b5066c91234f80ba2c28ab65f88e322c182d62bd8b2606888c206693b23ea81ce39a8bb20e2832a1168a95066cb0a31f84ee066514328790072898ac53f0c8e21144f0f3c38e422388a1a38a8f6316694553c3ca2a51f88e2166947531bcc9e2888cd9268d4ea177473b24587761ce9456390473b245877628a9475181ca164a5456f01880722c744d3511804a4a4899e21889b61348606252856e4018fc213488e2256867601b87822de8ab613289a24b783be1398a3a33c88ce1ce89b22e7dcfe00d8a123028f61181c56e238944a23d44d3134856f28d8981134c91641c88f510ecbfe2cf404b01291320a2ca2a44e404b5118f0e390804a51f419b1f48851012ce42468806e068945a244928622c87662388ab613289a24a683be012928a138828a484830e2898cca2e789b200d80326c28a1251389922ca8b3a2cc8ce64578c0a1f489e2066857231b8b0610e832a480810645c443b4a1921202e8e420c384e219a87660ef806e06f80f63a4843a3d48fa21248842108987910ed4ee396825e0e5871e44285e218185dd066c76622c806e19a8a2633280ba0c384e20ef81a22718da238988524738faa3eb8fa23d68e6a3ba90ce12483960668f96108910a3a4879e11c428b5129475012c4ca4a689a22ad8e4201b81a2244928622c88e201292120a28a263328b9e4c19b0a0d68b3a2cc81be4d1428b13987660ef806e06888b22898cca4509b0e3e5404b38f929a26887662448122512836a66d9c2e15b8cca02b843a2df8a96012828a3e5889e0e484d218a99153c3ca1a3c354933478d5141ec3be13983f93c3d44651688e228a92264958e2a2de8ab613289a239c83be41e8f0e37f84e25e18f264328a2235089b200d8032513926636f948727a884541ec91249584ca39c83be38888b22de948637e80662888d424509306437835a0e48f3e41e948f06b948b4338f15521c8e25129455520c5121398d991cec6760188912040803204b93862ec8d3e2c282e202e873951ec5de6b38d51516c9165168e4251e947f287929551ed07251dca2633254733f78f225378ea2019810e0ef84e60fc946b006814900bc8ae01997e249589162fa8e3e6c981be3cf81ae02c802e0e283960e49116437855a1e18c8e11c8b1a578867a18a84324e48e71519d2a241c8ac9518cac66c98c5d517cf4248785b249d545b2458a1a28a8e2a41c94572888d4122dc4fa22d456715986a26b0536b598964259c9369514cbee0674adb2688ab623889122e8809215a81222b6818605f93120d580fe33983a6104804e284544751191b1513cc36721544b0259385511c71a470473b0ef8f651c6ca2a46047072b4871910ece3e2f9873a10e9bd62c88b1a1c180fd510c6be1dc50772dc907550fd93e45747733358e0a6df459f1dc859d247c6322b0438f0e3891e5e5543b1b188a950dc86a37188b950cc362616542f2df851253f4aef3098aed333ccce3a0542b2de8c2666a510737682fe4414b832f297962e095392b8cb7e23a8fce304851a3fa8fd62b894fd509cb8a1458c61508cc123af541f3a88eae53c90ae503541b214951240e541715096a5504ccd63818d062bd8cae2a5540f14594654f1cab626893c54e4c3be) (ReplayFast.packedGroup 6 0x2848af60b584ce15c8c0a36086ca0ef87d23308442169947a164832a19f81ce47541b311681820218c5205984d22e688e224481b24ac88ba489980612695de018830e2c98b3a2cc8b2a00d886a1028a1e4ab84ca2ad8e3245b9b92271909224c92aa2848af618a857230288121b287d233084420f185a651e85920ca867e0739245102c4ce13b8c8230f92a906cc45a060808631481661348b9a23889123e493964fa81b234f92be249980612693861328ab638c916e2c98b3a2cc8b2a00d92ca2bd914e6e489c624c83be30a87d215c86ca61d947a041832a48b41b30218c5205984d2060845a4e58b9a3e493ea5208066238891222c80ba06c97e21328ab638c916e2c98af6099849a4e18b3a2cc8b2a00d9b9234189c6424893218a8cc215c8c0a1b28442169947a1e7832a102827a09d847e177842216286f21c083be20987d21248f5e3d5962658c815217c8106490482745f923e1f18592073867d1c0d2da4548d9e36c83c21f282051bccd9a455888248383be1f886d20738ec219f42670688b9a24488c22b28b0a19a83be505838a0e483963538cda2fb98d906cc0ba0218c5205984d2060845a4e58b9a3e493ea52081a201988e24a88ac619a980612695de2c98b3a2cc8b2a00c803627d81b23688e1a47682664b0899a27c83921d48bd245d426736880ba22c806623883be1f48c2a50588520e483963ea8fae27c8ac25498f5a3ba8152124946e04184223d092361e78ad23dd847106ccc521348b2627d92a219a8b9a24481b231e8d1a3418c0a2618c3e3308cde4b0857227386ca0ef87d211085a6164867e073923608d83761e786d23e7885236c91da5608d5209e826609d8d3211f82d21bd85dd1b4c79e3d38f7e12485f2108858a11f826e17742370b382c2209870208d86f203d847d164cece3b08eca3d68f7e3e9849217c88421b4842a3cc8591520cc521348b9a238891237f8e2a35097e21328ab66e18e3245b8b2639c8b3a2cc8b2a2bd81b23468d0649983be1f4857218a8cc23378e761b2947a1e782762a185de498858a36c820551eca9603d81be1e8947a11f54173988f220fa53eb0b5916e4a8830e38a53972448be63d9808631484d22e68f9201988e222c80ba29481563a78eae54990563ea89ee28790ce37f8d424379806577899a2c9803639c926637287d22ba88522a6863e2848cde39d4f93520851213f8c3e2b2929e60193e93d9c3120c68dfd116c1820218c5205984d22e6891238d8d92107845a1fb91fa2c78dfa479806e22c9806126865e0e594162ca91e264983be133855a0fa948a434445b0218c521348d921078e3624493c62e6845a2b18e2a4af92ae2b0980601e88b202e865e0e5941639892c23c883be13983e9116c08611688472879225116c08631484d211689122118be72878e21211c066364841e22c80ba2878d42445980612683962ca95321339925116ce362e682d60c482f23509222601849a07c8ad204b82ce2cc8b2a346885e64941830598182082ca2637e41830608166021820a114ca26489420b244820a093ca26388420b01a891223988c222b808631484d22e680ba27889ee2898f0e37f97e22ad8e321448b060b586da54c98aa2f99115060c086314816613489124f18f0d059c086238891207981ea27a820a34f8b1e4ac80ba01981822b2824e2b197e213284523328b9a05944531328b0a0ef8ab65f888e22de866e41e8f2643288463688dbe3d98b05093c512019891234f80ba27b89e227988c2286831a33286da62a95322e68be6336418301981ea2448d3e02e89ee27889e647f8ac62868cca2e686c25a8818236492d21568cda6b88d4d082c9ee27889e624481ea23080862888a16082824e1fb91fa47c921248180762df8b9a132916e45a91e20d3845a0af84e23ac838a18a80ce645424f24481ea230808601a824e114883222e92ae02e84ca45b916a4aa82d611684ee6ef44532e6806a24481ea2308b7e11492be249916e45a85120d3845a0af8ee20e2862a02c9915114cb9a01a891207a88c202e84523e484ca45a94826ef84593e4c0ba4a885121b698aa54c8ac22f9cbc21d7c38a636445302e8b9a01a891207a88c20b5949645b8f2224d8e622f0838a0e593962cf424f01a8086238891246892864a5928a02e97e213285124a683be09381561b68e9a3a8910a3d394f24cd862a18f91a6680915e1718106480833611881de1148a95093c1e62388ab628497e20b582ee0c08afa54392023a48ce604b82ce09382c1082ca16288808624491fe4a592be4ab92062e686c205080ba2df96a20608d9227391da133855a2b083c227c839618c8bd21d78f91059ce3245b916a24c83da2f982be31e820a05951ef07988e20b5830a0bd8eb24758ad204b82ce0b08a121eb82363308cde47b8d820f0863e17c858e47986b607754972df81e623882d645b92a214482ee48d8ad22848cde273947f0f0863e4e3544f2448a5229591dd3d9cc7e0b5944e0408f65)) (q (ReplayFast.packedGroup 6 0x4f9b2600b82fa167413f38a8ac2068865e0e58e5a04f83fd0f8cb9a01f891630e92c22ae933d050c07e24581160a3927a4ab81422b1428f5f885b9050c07e05086c21dc990a33089fe36481e66bc805e22b828e3c18e362e689162fa88ca2df88ea3f394de51c8ea25158d2264995ca26e8c0a6ee89cd0a3c07e3c182d6295933e2328b7e27d89ce23a8c260f09bd1051c07e245945a1b883e23328ac64ac926a5188b7a63497e238f83664cf9ba202c8c7e64d8a9a27f92d23318bb236982da051415f0f087e640897fd051c07e3c1810a1b8926a31f8c2601981461568e9a05794e63138d7e0a387e62f743e301f945a2f6889a261844601f8f0622b88ca2df88ea3f48fce537947255a8ea25158d22150880e16780b206b81460558e5a04283e20e5888e2bb880a0d9833248d4aef4428aee464480f01f8916634860d150c34a2038541226c07e5168916295889a4ab9b265f88e3e49b993640b4a5701f891649e9b265f88e3e3bf99360b69249226c2d601f8f0622b88ca2df88ea3f48fce51c956a203854216782da02c81ae39683920e58d22223880a2b092d616c9219202c6a61e1848a2228e3e4b0880a48d488f27c923216c9085167cf4a5178c2637d4543079807e2458f066c9929627d92c22bb85420ed83c2273868e1ff861a2229906167480f01f891638498d24a592c2150880e225889a1c7862a1a98c362b0405301f891636c811601482572858b1d014c07e2458db20458052089ca162b2405301f89160458d9228592b2336806606d83960148c3e01f8f063648cda49a8e362e681421b0990a1dc8d1a5a88bde3308c7e32492d20f086322a78c262958dae2ba904a411903e3c78f7253983ea172888e35f405301f891604582d60c482f20c1805235041172e69a55014ce363648b9a01f891607986e205086c24c6957e4ac8cda2ec8c5e642877234696a22f7818e00c89fe31f8b364b4863209590160b380524b382261eb811536cc07e51686e2367ca16067455b019807e3c1926a13385421568b0a35383be361839253e41db49a83b60f083be2f78b0a07689fe60a4d870439a25348c542156908530dc1b60e58c9e1724bdb01a80761fb49ab0ef83920fc440769691cd059d52616f40871aa8c6501fc166238807e71780862c389aa46d910e0e8ca2646040c768c8f0d01fc08624491aa05980862448d6a2f688d626a91b65f884ca2ad8e3245b91962bd82d613b8a4e0e88fc251488c22c38fe210188a6031916a47191822f4807e62a43a302191ba059891235a89aa46d97e22c99166132919630a8bda23587d213b8e322ad8af645b8e4a3c08b9a238918e0ef8d2230d918201e8a262c39b864e18b3a2cc8b2a00d9b9234198a624c8cc215c872e1b2844251e85a61b483a23c483e9348c16602191ba24489aa46d916e0b584ca4658ab62e681ea45a938a2c382be4628b7e18a92ed26ac086348808626a4bdb059808624493c646d8bda348ca1e4604bdb021891205993c646d89ab07a86f32858b0d059c08651181ea2c380d728891c1021c08605980d626a86f249a49ab2388c5207a9c5e13446f328580d6059808649e899a099ca2649540d702181662388c521bc84d271780d611492b1035c166238808631486f21349c5e26a89122f68d4234f806e22c8d222b184ca4f193f238c84ce15792ea0998d4e0358c5d348c166238808631486f21349c5e2f68c3f2878d41045cd4e1638d220454bdb1bc89120938a261bc808631484d22858bda30d80762df88ae05989aa2448e2a13293f238c8e72133855e4ba83be5e190de5238f3d30dc62a19a865238a93fe4454bdb2f686f22fbca2637f4bdb285808631486f213481662698b932898e29271d2b2261ca2246846f3021816626681ea1bc89862b1499b04881e6238808e01684ca16483d9261c16607a8086102819d1bcc08605986f2102c12207988e2023805a26a89122e6840a0d188260f68c3e7238d8603f48271a78cde55881191c9c62a194863e2b0872627346f32858166048808e26a80861bc81861c0c36218346f304881e6238808e01685460f68592183ca224a5459302381e618395b5102c08e061978215183d90eec7ca35f42b732d9351059c40a0598086238891231487ba1e987623ed920a019851222c80ba42082b6134925633a8b9a068866a164927a5f884ca2ad8e3245b8b2649f8af645687d2289926a2e4849a57799162ce8b322ca80360e48396341909224c8f8e4408cc2302873e51e83ba1b48f120fe459328593950adc166403908a48289121d880ba22c80861ee840a1e985120198c5207a926a30d8766285927a5f884ca2ad916e45a85b60ad82d634d857229398aa1108bd9102c1660218912314840a13492564f1845b2879279102c1ea47f81b349a81832859279059c08623889123148166134818211681b21fb91f22c78dfa01b866a601849a5778b262ce8b322ca80364518a1e48184ca2ad8e3245b9b92271909224c91e2) (ReplayFast.packedGroup 6 0x4f89c22fa985a2e4449706c807e245813e69884632858c3d0b7c9c21579a3d06cc14601f891604f9a622708bea50c81b201f89162fa813e270814650c9a620b78ac601f8f06245802e04f89c20b7838e0518b9a20988ae23280762df84620d887f2273446301f8f06245802e04f89c20b7838e0518b9a209808e0798bea616814218184ae27380e60e586524b083c268d83ea30b92363c48f4e12842df01f81462e6813e209808e2459a62270802e3c18a162f783c218f82de0b5832e0d18bb231787c606b84621258faa3eb8f1e3d68eea5e18b421288b0a1519c8e16d80ae51b92d1128c1124d0449701f89162708bea2148842368874e323855e353446313e84e23538eaa2c242df01f8f062e688262459a622f7863e0f0808e07989c20509bb211884ae0399abe3368b0a68d817a1578c2e1f08bb20408d4e12782f61d08f5a650414701f891604f9a62271807e04f8916698849601f891600b813e270945a051838e0239a620b7852e3328ac62de866e0d8896a6e88c7e66384a24b4452f01f813e51681461c0852d197c9f202b9a4514bc07601f8f06245802e04f89c251681460e3808e07984ae183896a56d998e18a8a22480929a45783be044933659f85c50e3c08e13e84e211883624b08eaa27c42df051807e04f945a0238916698802e0b5838e14b8ac631782de6638bb114bc07e04f8916516808e0b5802e0e38146183998e2888e920b7920112bc11e1518185118c4ce13e84e2550818603a811e421438f01f813e516808e2459a62270802e3c180e66af9a36723817a13381020e38cca2ec8b0a2de866e30b83be1f397a65e1438f04f807e24589c25169abe15784ce0238146079802e01d860e6e8821206381ba2888f96473910a328838d051c07e245813e6988d9d04fc07e245813e04584ae4ac845201f89162fa814612b92ae5f8813e62984ce1fb81164ac8bda2e6802e3bb846249b80b22b381ae3a789e253b825e51b87464ad86e64ae44af01f891604f8116051802e19780aa05f807e245811612b820a2c744af01f89160458b9a2fa8f06144806612b84b220297e238c98a631e884a3508c5e06880b22b389de3a78d4e53b852e51b93aa313484b019851222b88ca2df88ea5378ea22b3880f2898f3d12cc3020c38f3d12bc07e24581162e68bea20297e238c98a62a08c7a2bd8aba27e8a0231384b212b8059202cb922b1465f01f891604f8116051802e197920a49a927a22b8eee3bf830202c81ae1b6910232d86b66e4465f04f807e24581162e6814600b8bea3c1865e2c792062f688ca2df97e23bb8e326298eb21238c7a1338d8230283c218f974e0fe8cc23c58d16341956a1ad8c9235e91e5197c07e24581162e68512019865e2b197e23bb854231780b22b381ae3a78ea253b94f251b859e4b48cda1b9c6b63a5465f019851201f81e63c188ae2328b7e23a94de3f78ea23c88ace16786e650b810a197807e2458eee43986051b9c2d60bb8606197cf4228f921d181c07e245996e6ec8ac1167c066144884904fc07e51686e2125807e51686e204f89c5156ca224ac44630c082ee49b998a491413f01f945a1b8814600b89162fa813e2c78cca2b185120198b7a19b97e21508bd6353846231780b22b381ae3a794ee55a946e37792d23368a7e3898cba2c044635f8807e1b889160d38a826e8950e11892d231f84a32ec8c9612845430c082ee317998a2ec413f051802e2f6813e2df807e3c188ca22b891614488ea5378fde3a88f222b3855a50b8156042801a5518541156c07e3c185122df88ca22b88ea5378ea22b389160bb8a22150d2963a49202115d7e2662414701f891636c811605183bb2859269051c07e2458db2045802e2858b1e4ac8c3e019831a01f8f0614489160458b9a27881463368cb61ad8d1a3448da23808cc2337870e31f8bde43c8a9e30983b9051c9ee27a89e2019831a01f8f0614489160458b9a2fa83960e393ee3538f22589870e3618dca2c293ae31f40530c6831637e402f01f89162fa802e270805211588ba4a8946601d88ae1508e3262995a215781464a0929e3c881ae0e480ca398454301f891601484561819465115c05201f891600b9a626f29b2a4a583e32888ac5014c07e245802e6988052089414701f87a62459a622b28b7e01d84ce151855e36689aa4a74143084821e1ad81c5014c07e2459a626f28d9d00bc07e245805200b91f248190722c781420a38209050c07e24590722c7813f288921100bc05201f89162fa8f0600b87a622e92a251988ca2df80665f888ae23a94723f494de3668ea218198a614b929e0e480b61b98e5a0b581ae65b928100bc07e2458bea0518116364814200b8ac64ac926a5188cda35097e26e098a601982fa02c83961978bde13381560f0845500bc1460508bda114826601f8f0622b89162fa88ca2df88ea53794723a8802e5158d2264989ba2e4402f2df88ae01f8f0623288ea3f78f2251c8e7e3f38fd236489160b583e2))) (q (q (ReplayFast.packedGroup 5 0x106817e01f891600b877604f8b1e2b1814650e8cc9051c07e245802e1dd809a5f88146353850615081b218a86961ab8bde33681b6327839a1d082c61728da23dc995a3e986ea2c241b301f8f06245802e1dd809a5f88146353850649a81e62e88196087821a2c2834e0cd810e30b8c5e0718bb21d383aa1f384160ed83d21278bde3d686463ea892d04fc17e00b807e245813e4818a2250e921104fc17e00b807e245813e49e943a01f813e245802e026817e49e97e20518f8e02d806a22b841a1d9846618a86ae44081b6327839a11541472e88bea661413f01f8f0600b809a079841a05f891604f86c616b85ee59388aa06582d64b089ce06c810e30b87c2652413f01a88ae00b809a106817e2e8846618a86ae04f8146597838a27a89ee2888f9644280b6115c7424fd414705f807e3c188ca119802e1a5813e1ab806a22b841a06c814623a89ee2888b423e5929a469910a0438c9a3d49341051c07e3c1841a05f846600b869604f81b201a89163f394de3a88ace05180b64f8814a0bb810e48a92c2115927504fc07e00b809a2e889162fa83a6154965e04f9b563208c4e383860d119c06a00b809a079841a05f846606581b211d8e9e53b89e227b8a220878f964a582d60d380b66158e9111dcace11d93e20b5821d11dc9f249c834e087441b05f802e01f84d611d873a1068bed11dc17e135849611d44d701f891600b87765199b662b1449700b807e245841a1b188aa4a8447705f8a2200b807e245928a6d9929505fc07e245802e1dd817e11844672e884650eed14237f417f01f891600b87760ee817e00b807e02689161dd8ba23c18a162c7831a2868cca1b786c616b85ee31f90620658bde3538dca2a78cd24b48f6e2c2414705190860f1908d06cc1b243484ee42141b314184d6478417f00b807e245877605f841a089417f00b807e245877636741472328f96421908e2dd8c2e333413f251893a2e88bea0e9986e2e384762cf86ae10f877e32f402f01f89162fa813e2709a62051802e4ac817e4ab9432114417f01f891604f9a6200b80cb28592b100bc07e245813e69881b205f81b2051807e245813e69889c200b8bea12584fa2b18d42629985a0d581a201b866a13385461578c5e2c28d4e03283be0e489e650544fb12581b20518b9a01f891604f9a622708bea22b807613e82d62028e32629835631e85461578c4e3358aba3418af632d8a4e28991163cf90de06d83961d644fb06c814601f8916) (ReplayFast.packedGroup 3 0x2878dfd059c07e245802e04f809215a87762e881e668581460598cca2868ac657481c64d8416701f802e2e8813e15a81e60518916685809228581661ab81c64d8860d059c1e6051809256d860d051d892029413f01f891600b87762fa817e106813e1ce81462c78ac635097e222a8b8662981a2018830e18a86b21a68d4e13393e23368bde1d08165051c13e082813e099802e01f8f0604f873a051869a1ac806a22b841a05f8ba22458bea2898e2a4458e765f88b8638c98a606d90de31e84ce14e8c9a3028e723d481b30439341051c07e00b813e1ce817e24588aa2e4413f)) (q (ReplayFast.packedGroup 2 0x35c02e01f89162fa8a1646d97e2035813e35a94320e8413f00b83a201f8f0600b813e23589162fa8a1646d97e203598a61338e3246e848e1cb816650e918d059c8ca2df80820f0863e297938d04fc02e28591b6035828e0e840d7035802f01f891600b877604f81661ce930e4c1417f) (ReplayFast.packedGroup 0 0x2f00b813e51180d601f89160458b0d04fc0d600b807e1b88b0d)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,92244),(1,209412),(8,105549),(9,8174823497091208),(11,123477),(15,8742315925263001),(16,81275967282946493836590971638303),(18,17065018712149),(20,10464713277985),(33,4494183502849853592),(41,8773300878912657),(47,25948405913),(49,8776327754984009),(50,13766469397032),(60,30249669273),(69,33483496137),(70,17135758815889),(73,4295358612535598737),(74,34290896031),(80,8771924744547464),(81,4493760120536509585),(86,12599999672980),(87,158763950442403821573975593503),(88,7296793800684168),(89,487189160069121685082641),(90,28092473485),(95,13214566099520),(96,30091553353),(98,4903332583522968076),(101,16586135917192),(102,26875317333),(103,17069299247688),(106,33184852022),(108,1427171107017772912107025),(114,2583716550777935243272),(117,14956660972067845),(118,3609681232660550183),(119,12668718889625),(120,605507009115114021331461),(122,63279769),(123,9024341593645225),(129,310042849704372901139991584),(130,10464710136336),(136,13834129845396),(137,13769690622528),(138,33474056873),(139,7516410003305302028),(141,42279716207055949613318747685140373646),(143,9024617015509685),(146,9024615535182517),(147,14039196670025),(149,13763248171536),(150,17557489051880),(153,20427876937),(160,2180703609341604870805),(162,16513107288149),(167,13287193653896),(169,4060572112811999761),(170,176353510017614706150398561635352),(172,520328735690816452041733),(173,8777157636614829),(174,3699437736260870792),(175,17419508761272),(177,158737103326913652285471990277),(178,4620567971927005377),(183,16588953960593),(200,14248463379592),(201,2051072068928260615310),(206,26869016601),(220,34290887337),(222,6486383802000008),(223,17411977073292),(224,285826526601979330624771110),(225,4620675383698242753),(227,1922159728546392859177),(236,34291970792),(238,13769705040448),(242,4901608066237339653),(248,15420038103125),(249,34022458025),(257,1211217619710630723647608),(258,8777497871200913),(259,8738937776423457),(263,12389929200133),(265,9022690987424409),(266,40012109867),(267,8776396485779609),(269,53842601),(270,8918444880779940),(273,33312778825),(274,17416280441489),(275,17142876564137),(276,11565295505960),(278,30091553305),(279,33069542495),(280,26883441237),(289,13838560868505),(290,4620178739703405216),(294,17143550546628),(296,1427171107017772912107039),(299,8493750854689416),(300,10740656521745),(301,14114918953),(302,15489443117713),(303,17416284897949),(304,8989157229960879),(305,27025822350),(306,32405561007),(308,33330114672),(310,8774196118244502),(335,17694256389814),(342,13766475688488),(345,8495402543567524),(347,13763229258245),(349,4620674968152015535),(356,15489713386129),(358,30251781289),(359,5335890423022100997),(362,33468273288),(363,33468273305),(364,30249672351),(366,17141403320985),(367,268847309595939930808695375800328),(368,280962433730172119155746824),(369,2787749812204392434702),(373,3248918768094849303071),(377,310057460265078377108480517),(381,5336244877277808648),(386,27970079897),(389,6976830938851393),(390,3483476542625493654),(393,4903334578806333957),(397,1182775451409721610760),(398,17135353279121),(405,17062862826057),(406,1043901078703085462024),(407,142190134321412694587049361018885),(409,605507136059779435471365),(415,5047026106874735624),(418,9024343482913433),(436,18009483540364257235095389749370999084703270),(438,321721396225413405218821),(444,26869017092),(449,1201772218874311380642958),(451,2027077563410848149414408),(453,3913000989595518394400),(454,20432857604),(456,7659782395970997253),(457,4493763409250382377),(459,47737860),(460,891168406346210498091962885),(461,62972006),(463,47762486),(471,8777157636614693),(472,53529676),(473,65073254),(475,2291132225421496364174),(476,34290893496),(477,32400315049),(480,52308),(489,50383936),(492,32256352296),(493,605617870816393129396236),(494,44092456),(503,20426565705),(506,307601746683428238327570440),(507,22586347536),(512,5912388973729173000),(514,15420046229589),(515,10740661785116),(516,24471694376),(517,6633705028251064880),(521,17142336270993),(522,534578737402744852468229),(524,27424495656),(529,11565298657832),(533,310057376569514947936002565),(536,44083240),(538,34135407656),(540,32262643776),(543,20432857161),(544,25817546806),(557,491911273750901598466565),(558,25813876776),(565,50364420),(566,9024752974118557),(573,26875308057),(574,25817022516),(577,50374720),(583,7893681753583145),(584,128910438217008550105358274565),(585,27430787136),(588,8776398367452822),(591,33873262656),(594,37791760),(595,14250881662617),(599,47753270),(601,4903264345217049093),(602,17555872101009),(603,4902488156575897605),(604,14114522485401),(608,58769492),(610,401844522547311794982917),(611,9023788620275855),(614,8494923382862481),(615,39888920),(616,2347266709317382654100),(617,17141403058833),(620,59085448),(621,62971988),(627,30112530486),(628,2365749485491886322337),(629,16522794078352),(630,12990605080431630),(631,1533513955377684997),(636,30109909036),(637,34150087776),(658,2520290391992535375880),(665,6633810581367070256),(669,310019598323080328283968005),(670,158749419665376938017729565220),(674,310019653681958613994975752),(683,789817923942379992174150),(688,30112006196),(689,30117249096),(690,26893914176),(691,4902206681196531717),(694,8742315925262993),(696,140136721957601332616373738504),(704,4620604463851334317),(706,26889195566),(707,52465668),(708,208998),(711,26881331216),(713,17556950065359),(721,6345578553394889233),(722,3921792016068141916677),(728,367088479641090666275923038213),(729,251721512707737410792853509),(736,310076377582150729690534420),(740,15413589092937),(743,36953708189485602490567241181042068488),(748,26885001246),(749,7569924125164584465),(757,1117903803986487550469),(758,11564218585605),(759,26891292726),(760,605507009115116303032837),(761,14039199820364),(763,13214562947648),(764,605507009326635934831109),(765,17625659048629),(775,310019653680269626695765000),(776,33325886025),(780,4566241097291228324),(783,13764321913416),(789,17144231334584),(791,26884476956),(793,4402316488850622616),(795,13768086317653),(796,4618489546242603665),(799,34143796296),(801,310019653680269282158064136),(802,17625670849208),(806,3847372986333872263173),(809,2731995248131020441608),(818,33338486856),(822,26890768436),(824,2731995248131020427269),(828,52471880),(832,8777909774362700),(834,7294799046814280),(841,309858677303418926090953221),(843,6766959492616209),(846,310048015659096817470034440),(847,27432884296),(848,26883428376),(849,32264740936),(851,26888671276),(858,37756932),(864,24465402896),(867,32250060816),(868,33483489973),(870,25815449646),(878,32257925166),(890,4902699262812103173),(894,20438855696),(895,25809682456),(904,27420301336),(906,30104666136),(912,33325903896),(914,199172),(915,201220),(916,203268),(917,20432866389),(924,23393754136),(925,24467500056),(930,32253206556),(932,33326952476),(940,20975728656),(943,605507136096340889067528),(945,8773026003890824),(950,307587579583873042792854024),(952,27421349916),(956,3525620352859833416766),(957,1324535570891394305501192),(958,58782281),(959,40946716),(963,30104660553),(971,605507100029811360536584),(973,24468548636),(974,8876922322065944),(975,20977825816),(976,30105714716),(977,7050083742802473),(978,34132261916),(984,4060217804331461144),(985,13214566072849),(986,24200112156),(990,8878021833693736),(992,40937500),(994,32257400876),(995,45141036),(997,33331146796),(998,17340423264845),(1005,199270),(1006,6767375987008016),(1008,32400839337),(1014,1290388680737425283375112),(1016,45111300),(1017,3921918327963808456206),(1020,6633775671874736176),(1021,3470297994300126954025),(1022,310085794482834968311778312),(1023,4902630064445989384),(1025,15420031543833),(1027,203366),(1028,17138985568392),(1030,2079265200525646049942),(1031,206950),(1033,17141399368340),(1040,13287729459240),(1053,6633281576681374249),(1054,2731995248198934602248),(1057,23398997036),(1070,13287462875784),(1076,23123220496),(1077,7049611854516278),(1079,23125317656),(1080,23129511976),(1083,45131820),(1086,32259498036),(1087,27427641396),(1088,47238196),(1089,2953734831915554322969),(1090,33333243956),(1092,24474840116),(1093,24199063576),(1094,33870116916),(1096,32265789516),(1097,27428165686),(1098,62971908),(1099,32271032416),(1100,33348972656),(1101,32260022326),(1102,32252157976),(1103,34154282096),(1105,34129116176),(1107,34144844876),(1108,34136980526),(1109,34141699136),(1110,66649190),(1111,34156379256),(1112,66649172),(1113,66649092),(1116,15420028653593),(1119,34139077686),(1120,39858180),(1121,40908804),(1122,41434116),(1123,44060676),(1124,34138553396),(1125,45636612),(1126,47212548),(1127,34157427836),(1128,33330098216),(1129,33333768246),(1130,53516292),(1131,53779460),(1132,43012),(1133,58769412),(1134,52228),(1135,33885845616),(1136,65073156),(1137,66123780),(1138,66123860),(1139,33887942776),(1140,33870641206),(1141,21244165136),(1142,33881651296),(1143,33876408396),(1144,23391656976),(1145,24196966416),(1146,32253730846),(1147,384364436180271550253286834704),(1148,25807585296),(1149,41461790),(1150,27418204176),(1151,16591647244953),(1152,33327476766),(1153,30102568976),(1154,37800976),(1155,25811255326),(1156,33323806736),(1157,33860679696),(1158,24200636446),(1160,21246262296),(1161,22588444696),(1162,23395327006),(1163,27421874206),(1164,23126890526),(1165,30106239006),(1166,25004373016),(1167,34132786206),(1168,24469072926),(1169,22590017566),(1170,41471006),(1171,30113579066),(1172,25008567336),(1173,39898136),(1174,48801850),(1175,66123878),(1176,33862776856),(1177,34131213336),(1178,52481096),(1179,22589493276),(1180,23126366236),(1182,58772576),(1183,45665326),(1184,25810731036),(1185,33339535436),(1186,33336389696),(1188,65073236),(1189,33344778336),(1190,33331671086),(1191,25814925356),(1192,30115151936),(1193,33863825436),(1194,23397948456),(1195,30108860456),(1196,26887622696),(1197,33866971176),(1198,24203257896),(1199,30118297676),(1200,30110433326),(1201,53520460),(1202,27426068526),(1204,33875359816),(1207,45656110),(1208,2300879211491547478060),(1209,34136456236),(1210,17622439377553),(1212,6633775396995243568),(1213,3735783672456752270),(1214,13837355273380),(1215,6979104060023438),(1216,15412507197977),(1220,13631062613128),(1221,7226081860199048),(1222,8774193024150676),(1223,17556941147286),(1224,17622439375505),(1225,1197013482271932817697971),(1226,33076645023),(1227,2008188386131820746383880),(1228,9024617016814237),(1229,2731976178269398258184),(1230,30117277780),(1232,2787443567430671031822),(1233,8387168428711566),(1234,8776396476591252),(1235,7789790958545564),(1237,4005999924976888974),(1238,1398864597094799964905992),(1239,9614144868765744),(1240,7927017971458696),(1241,26875314772),(1242,583818867427093246585948305),(1244,8776872002910232),(1245,5786707439404737556),(1246,4493758465889845784),(1247,8989158034473662),(1248,13629988875409),(1249,30251781256),(1251,2731994192667906165777),(1252,2731995249368375251473),(1254,3483476885552578713),(1256,14248464166024),(1257,27829031577),(1260,310042849596250774340381713),(1261,3573266440374525064),(1262,6803248771573905),(1263,2953734831915555643424),(1264,4492633726551093785),(1266,7223329851490900),(1267,6633810030403280425),(1268,7296451411525270),(1269,2842890548417970321925),(1270,158730034341200567102953768968),(1271,8777706452119721),(1273,2365730801626627545233),(1276,2300969038022832119953),(1280,17469942845012),(1281,8918790096378525),(1282,17419506899613),(1283,891168406346210498091962888),(1284,2356453632892886685852),(1285,164678807452417858538049541),(1286,81258633524937883055561480614408),(1287,1290388680737423668302344),(1288,310019598323080328289738760),(1289,6633810031200731689),(1290,307639515959467076527344648),(1293,8950047232549416),(1295,4474372361134079096),(1296,34290893481),(1298,30251781265),(1299,17345116682837),(1306,4901607789345378309),(1308,3036366526995690168837),(1309,17069305276953),(1310,162561905857313681633455306256528),(1311,1398781567677227679633937),(1313,1777660958288541412010552),(1316,9024618093443195)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c88b1a42797ce42f848633b45273859981121cc122da862a19d864e19891164888e76319990e165926648e8cc636d92f22aa87da41b437f0a2827f0b589123c1802e07980be6ce98d26cd8c4604d89ea28892b23518b1e31f8b721468cc636d92f218d90aa4278bde58994f242f90ba1018cee00c803a2c286624d187fe336859618641372f692b20198b1d02fd2ae02f920669d83e102fc02e44b806614689ea2888ac6237809e1bb95de12196f21a389422c689ce18d8da23739a5a4764097067809602f8472067809602f92a21c3813502fc27e02f837e28a8525155c65a353452724588e23d8437f09f828a02fc91600b80f24e9912e4b08b6a02f834a0cc92360d792be3d08a6e22c802e44b920602e84f64e791da03d837e04189f25db8bce5e8427f245827e1348b6a197828a181836a155899626c805e1498a2a37e45270da835a03d89162ad88b202e89e227b8a2a196922616190de1468e2e2ff95322bd838a0e597ee445852632e9479197ca2a388460709f8916238828a181944a0a64607245827e134828a2ad8b6a15589962c18e2e28a85871d19225155c27e0a6ca221c1427f00b827e0d783660d2920644b92be4ab8a9203d8f4202e80662da88b21468a6e06b939e19698aa54c91da27c8bc20e283965fb8ac2221823d09fc91600b829a0128b6a1c48bbe230827e152ca2234f427f2da87022ad88b228892b22c7851a02e80664e792d238b84be5ee8c5e29381ae62a95322f0838a0e58b3e32e8cd9012c02e012827d0a6c02e44b8b6a1c483e1025c19e02592a20a689b2027847328a8dfd0a6c09604dca222b240970b58916067809604d88e602f8d0904dc2d624580be04d96560a2ca2a38a41370b5828a02f891615581360a4c24e34f41372458ab62da82d622c8a222c78d4202e82e20be8bb231781f204d82922c292d213d939d0a4ce2e1e68a860a48b362cb8d610a4ce2e1e6829a1a881c20a4954a03e854a2ff88961618d5a11c870a10f429b38b879a227889215280fa552829a0708cba174860635586fa34c45570b58e2a481860e0b892350a2c02e44b80f20a240970b58916238819e1ba804a2da87121ce812251280965cd92be4ab8e2a1b9818605e88b2068806e1338556197473b0b5804a2da8712245873a2ad89961838b0638b875a1d391fa38882e248b475b1fb92260b892451d3ca2a1d1c8b237e926202e851a4e7473b0b5891648192ae38a86e601982e248d81f22b4812e04d99024b089f636d936d1c4c91623881e60e8809e08886ee121938606381ba18a92064af92ae2b088b202e80661468396645404b00b912e012870f02789b11bac91606786ea2888ac61c0870728a8d4101cc07601c92251c0c8e204881e6023805a164962e0f646eb24586de2da8a224ac8d3e2b18b1e14688b202e939e4b48ab60b5860e12f8bb20b68c5d1b9d2ae19d8e291b8cbc24cc46df00b827f2888d45067c28e067827e2458a1a13985ca15445e713d85e5172c8de25c44df00b913a0c48d8d0aec5620ae427f0678a1a4a284e600b9132244928629488b223883de079809a4e990424a686de04885620e8835e4bf93ba5708cca172827e2db84dd1b7c02e44c928629488b248480ba13d80be0d2833203d92020628e9e436822e2f391ce0df8f951aec60e48044df5e48c723e58da2137456f15b8dfa01a8d41184c61237e82ea47546130bc8312488460f23881f204b876d181c6a20ea8cba2248c3220187fa16845f71749ace35745ef29297b1137c0d22f384de3fb45cb1ae80fe07183a667b87864e68b1a2c596c217445472c782f22ec44fb04b993e04f419f06784f9115ccba4424407146810e51a85f5067c28e06784061518455157c48243845472568916286928a157802e44c8b72304895a07989161518cca2379a0e02796f22c68b1616d8da237591ce696823e358848621b9af116dc51a0198c62278870e42a4547019802e44c88ae23285462b8852f0429201101c19e115895a245852e286928a101855f4849a76154ca1633244072dc8c120b5895a24580660bc830614692023a4854633288de02786ee5bc862a1a38b1a2c591a60f0930a3688dd6101454714680662dc88ae2328a762b88dc2040943d150cb7225689162b28a7613384ea59a811e366452f00b8a1a44c419f06784fb28684e72878e41135c2d623889122498d3e38883120ba91fa48b812202581f22b492f660993b5125c06601b8df9123cf6647c447707c93d1106cd420c48b1d067c19e0a3ca1a1d9419f1158f06285841a3c18a160a381e623889122b7802e067809e577897625f98ba01683b628691324a192124a28b7222c8a5201980ba146865a62a81563e58bc22f18ea247394f21e583f25e1838a0e5862a442829e32e85d22a480f63578612119c5a21c4847d115ca1a468428f0a3841b06783a30238c690a3ca1a0b581e623892124a282f2480812e64f870504fcc4a73f40d700b851a1398db901fc3aa1ab9ac1) (ReplayFast.packedGroup 6 0xd8b7219a903a50391a6371990e457419b245813205392962ad88e20798a12066837e484419b00b813244c814e4a5870e3328b6e4a181e62458ab6238809614780ba01a819a4e9929a30581de25b8e9a3f68f4e3688dc6376915e4739a024699342040810648083366d482ce5ee881a2a18239077c09a2ad81e62388a1202582d60c082ee65f82123a49202339812e6d482ce362826a5ee419b04c814e4a5870e332806a4a180ba00b91322db88b202591a211583020bb8e92480819a3c88f163c98fde42b88ea27889ee2d390da39694262f08bc60e58da24739332442419b025802e44c851e2db859e44281de18a86824e383c2469414f04c84e604c8916053819a484414f00b813244c891605393a64a68c1602584f202681e607f928622c8dee2949b223e583a6238895a04e80ba0c68a163328bae54195de6fa8b2a25f8cc2016995e0ed91a633987c2359987604192020c88b462ac89ee40c90363b58eba07493b218a862e087910a0c780f63a482323d68e6e1248bc61089ae647342333b98f86619825e18086d608c432341290563d68fb21248852213842218a871e11f821e0c780f5053c13213981320539212245819b0e88551053c02e04c913202591a22dc928637b89160c686261158ea23ab8a1e53c90ae39087324f381e6027863e4a683220f591a504cc132053819a24588e21668ab600b8a222c797320489cfe3428ab623881e64e993226038c49066c14e04c891602580be288853e0668a22342419b1218096286819914fc50a13c819e1528a3648189f24b0853e2b1454b37e8d4239c90de14fcbae69a419f4e98b0a0e891e1053c13224588e2025802e04e819e166853e017800a01a856e35193a63798b6a1478b0a3058c6242a909e58990be0538bde27a978d053d97e4c482d6040814d14fc13224588e2067859a152809614f8de61478a223428b6a02e88e21668ab6079809a4e98a122c28cc23058c6242a909e58990be05582d6087862a1ab8c6e33b453f238859a1b744872868ac5067c132245809602f8a2206743e325f97ea5d5419f1478a1a2b1828a066cb6a37988e2079809a4e995de4b0897625f8c161318c62273909e19190be521413324588e2066813206787ee5128559067c132245819a2ad88e20f8805e01b80764e1852e2c781e65cc812216493220678a110f8ca2a0f841272ad88e22c78b0a31f8c4204943e3025866e04c83e2379819a24588e2288852e4db848514bcd425128df9121cab623881e61c38a122c78b0a164932214f812511cc53e284413304c847228a922511cc132066870e156413328a83e2245819a04c8e221c3854904cc066025866e1478b6a37980ba4db8a2204c941e055413304e8ab602582d60bb81321618d4212c8a862658af904ccab623881e61c38a122c28bb204c901a61f8ce50f8c19a012cade012437f5cc81221649322067c53e73f419b28a89160668a1a38a92060e883e1066c09602f8de6245851e28692ae38a866e01981e6288936e2b192c202783220f589ce27a863502fc02e286912d025c0961d98e560258766067927a1c38199025c19e025928a4a580be0df91a24a5986a33280f2308437f02f848611c802e44c8b7202f89123c18c1204e8066146837e390852e33288de22f89ae26c85fa00c80362c68b165f3920204281523a88eae53c90ae4d68c624698da264397464578daa4738a7e6e2895514bc6560dfc0be0d9837d11cc0be11c848748489ca6ce827d11cc2d602f837e39082e20be92023a498f651d437f00b913214680662448f062dc8c126cd8cca22b88ca29d88ea3688fce4138a9a2af852e3fa40bf24588e202f80f2166827d02fc916238837e02f802e44c91a22dc928622c89162ad88e202e806614681563a78ea23ab94f242b845626589b21c3803200d8e4226481a24d68c0a54c90ce4698c620e58f966438da2442993231244574a180ba468806600b913214681563a788b22ef88c227889ee43695322f08bc60e2839647384562cf40bf468891623880be0dfd212512870209fcc2233240bf0b5891602f8e420b886b902fc0664a180ba00b91320b588b22458ab6079860e48082da3a4990612f910a47381b60e58a6a4a34097067809602f92a22888aca6cd847102fc0be09f837e61a82990dfc28a09fc0f217283e102fc9123c1827e02f84d22da837e2888a2a4898d42237944a26c85fa37e849600c80362c88b1a14697ce121922204281523a88eae53c90ae5e192f20f092666438e75179c06e4ac437f0a280bf2448f0602f9b3a6349b361b78a222c78c7e4ac8db614685e62998b0a42a85b2589835f37a8bb102fc1e62448f0600b912e4ab80be2da8c120d7834a4818f42019851a02c81563ab90ae3188c5a3688dce2f091da2888ac6237809e68396f208f8b1a2749af109fc27e134837e1818a2228a8d4237e88de51246072da82d62448f0627a8a2228a85264898d42499851a23789b217e8cc636d92f200c8036)) (q (ReplayFast.packedGroup 6 0x7988b2012802e02e8ffe0558e8a0b589ee6ec835e43e443700b84ce14484e23638dba023962905ac02e44b814e012802e2459122035887244b816a1ec8baa07986c602693a60878436363814604880a605c95660dc813f27f813d10dc02e0358872245912244b816a1ec804a16b91364e98dba1f083c6079809a1b1821e0b596ae23884362ea813a2858d462ee80be2ce8b322ca8cd66b08d1a44f857e3918c2a61d810647a84470c78a9203d81c61e885d21198d5d10dc04a238802e0df913a10384133639c5e0fe440f133804a2ea802e13b850636e8f8a0f383a610480a20feca26351437f133804a2ea802e07993a60518dba13b8d8d05ac02e05388e2012802e05a837e012802e0c6862628595263518faa02f8cde335913644f863e37287ca214437f238804a00b851205acd8e717828d035c02e24588e205a80d61ec859a03c8d460a0ca2644e40d7035802e4488916012816a2698d8e02e9b8244d8e3a22c80660f0837e44e81a2192835e50590fa0e283921aa8cb61da8c666cf8f8a06f85ce1688b160d688921bd82825ee437f00b804a05a9b8244d83c224589a63638066035912202e8e3a22c88e207990261c38366681818e35197ba2df835e43e829a4528f890d7c39618c94150a6c5ba1b0836638e8cb66ec83ae6cf87862a58b162248af217486fe34c40d700b804a05a8e3a13381ee03587b107bcbaa07b40d7133802e4488916012816a2698d8e02e9b8244d8e3a22c806603584fe16c8f8a47a829a44e81a219282e207382023b38e6a28983963518bf643e429b38e842e0d987961e48a965ee416b00b912222c8916238804a44b8a5205a87b22ea86be0f9829646f8f8a0348bd239e8eae0a69ac2133856214c8d8e36e818a47a832244e84de01881550c8c1f20cc95890a6c04a00b8b3a429828f2858d4505ac916238802e448912e012816a0a38d8e7179a323c38d450a3c02e44b806605380ba00b912e294804a1b0877244f828e28581563518eae2e986ee41596a20cc91be47a8aa636b8ae90a3c04a1b0813a00b912e0b582f21bb91ea0a2c9d6069cad225384f905ac02e05384ce00b9122245804a68c86c2363877203584fe44f894e3e291ea0bc8aa605a8da236b91be5a88bfe1e58b2222784820d280f505ac02e0129a3236380ba1b081e629488b22388aea285904a3518e6e2e9809e1bb8bc258689026bc834a2ce816a676404b01291c20128a222c38a1a46d870e1c641330f0864e4e340ef00b912902fc8e202798ba25d95dd012c04a1d980be49e80ee49a870e39540ef012844502fc04a0a3409700b8735012c09600b81320129132069929603b92125cc80be3688dc60a240bf0a6804a02f91a203b921202481322448f0600b9132069929661a8cca2db8c120258c62308909666381e64d895d256d86963d3920207191a612e84a214d92990a6c04a02f91a203b921202481a64a5973200b913204c809614284f23e58eaa4a640ef04c89123c1802e012913202f91a2069929661a8cca2328b6e22b8c12025851e01a87ea3f588ea4578da23768fd253791ce3a88bfa29f8ace3a4958244281b63268f960e980ee1ea8d5a120847e34a852210f41a701280be468813206992126b28551069c1322448f0600b804a44c809637b80be468831a2f8843633240bf04c89123c1802e012913230480962dc851602f92960698cca6cd89ae26c89ca390805e484866a0c38e6631897b6368828b376915e59191cd069c9e601280be4a5802e44c80961458b7204c89123c18c2229d88ca01d8da23718dda23a915e47394de3f78aba29f8ea23c88afe0698362484427f19a8ef5069c1322fe804a02f929600b913202585161678ace44293323a440bf00b804a44c8b7204c89123c18c12025882e37b8bf23328a1e3909a76484840e16d404b04c809602f804a61a81a60a641df4378eaa39c41a72448f060778c122da8de661a81e602689ea28881a62c797324d88362574997e0718bde12e80e65e384ce14d817a4318b0a0408fe5069cc122da8de61478c6242a909e58990be5e381a508cc54e35341a72f781a60b583360d741df61a86dd012c0be04c89123c1809601289ea2888a2a08c829a48988de077852d08cca2227a8b6a37989123c181e61c392b219b85160778b1e5cc808e4d8836256d82320048a7a2f786820718a820398afa05e8a9a2ae81020478c7e2c28cc61f483be43d85c508cc70e18d819a2f78f261a090ca0718cee2a08cc62be8aba31f41df145866e3048b6a379971e0198d39066c3fe0fe83960f090d6336404b01280bf04c80be06684360a6419b1728a22121414f287913902fc13202580be286828902fc9123c180be2888a1a4819a762b140bf02f8de62da851e299909e53c90be27a8a1a4ab866e0199aba3fd413324588e204c814e4a5819a0779212512827d077c1320668e4205392964a1802e44c8916238809614780ba0c3806228981563328ea23ab859a26c94f242b91a2) (ReplayFast.packedGroup 6 0x42a962608888b201d87ea2d78b56278930a0fc9b2218a865218f87260e2801a27c8ac22738b1a05595fa33792064938a1267387be2a6981e4b04223031817e4a88916238804a0888e2a4c09c5e40142230b580c605f92a205a80d62dc8916238804a079931e27d8c0e3718c6242794f20888ac671786ee48186b61678ac1088c0d6031817e4a8804a24588e2079931e27d8dc62dc816a3038c6242594e622c80761fa8b5e2d5930a18f88362738d7e337845d05fc0c605a89162388486135817e04e84ed05fc486088849605f848e3c89626287862637e448f24588e213b80d637b8b721898eae28790ae123873207e863e39d44e736884db3359b7d135c16a0318f0e121c0d62dc8916238804a079931e0d28a161219c5e048808e2b28c7e0168c0e0ed8c6242a909e57194f217597862ec862a0cb821d121c0d6088804a24588e2079931e0d28a162dc84d6017801201991f245184862c78c0e05880be31883b6337909e36094f218f83ed135c0d6088804a24588e2079931e0d28a162dc845612391461218b1e303812e02780be318805a337909e0ed8d8253c863e5e1448f0128916238931e0358a522dc86264178ea23ab904a53c90ae2ba940e3188a9a18f8c0e2848cde45f445747c915602e8c0e4d781550d2cdc237b9155088c916238804a0888f660148a16717834a0cac3162b24053014848d088c2d60358b7224588e201281e64c782227178122023805a08783b618a97863c990ae2858aca31f8dee56b422301281e60b580d62dc89162388a160ba809e1bb8222577862a1ad818e25f805a0ed97863c58f123df84560198329115c04a47b91f10cac8b202e831a396839623e42eb2b2831a2c740c705a80c64af82ea2f980d62dc804a0799a321b0877247e914e0198dc23038c6242a909e58994f2055801a02c83f23b883b60f0990613691250bac0c64af882e0f789160ba8e2228984d50bac2d64af8916012802e68c86c247e86ee0bc89d6069922d031c916238804a0ba9c5e68c880a01282ea68c89162389c5e30f804a03182eb0ba88b205a80d62dc804a0ca920602e80660558ea253c845638a81a2289935a54c8ac627383962e9869233795622b04457035832a48182ea05a806602e81563ab90ae3a894f22dc804a07986c21dc89f63038c623168da236a8bc22f39b7e47689f23378cae1e589ce35883c22a49786641891d0cac2ea05a8916238832a12584e611584ef2878349115c0d62dc80ba0558ea253c84562878435139cf0e0cac2ea05a80d62dc891601286c21dc8a160ca83321218066115448729491464758dc211dcc0e583445729488b202e98aa0558bc63ab90ae416837f012877231f9b02467432b01286c21dc81e6294802e55f86ee01789d60698b1e31f8bb23708aa64cb99b10bac916238804a0ca9c5e68c880a245832a048804a68c88e2717813a0b580d6115834a0df806e0ba8bb207c92f66408bde31f864a370936d115c32a031804910dc04a18a86925e184130f08e750cac2d622c816a0358b720f7891601284121258436068845648180ba0b8923607c8ad204b93564bd93d216889ce0f6864a0ca991632d838a021445712582d60358b72245861205d831207c812e4bd9902478914636083be3058dc2321443710484960b588b205a80d62dc83de24588e2012802e37e8e2a02e8a52184817607c8ad204b92f66408e720f68c4a49983be305805a73f8dc24c280aa23b8fee18a96a23ce44130b5816a0358b72245804a00b86c21bb89d606984122858545104c1e60b5804a4c6818e55f803a01788b2481923602e82da0ca9bb23d0432b0128ac2136839624889cd05ac16a035851a24588e2012832a0d284127179171104c916035851a05a832a238834a0feca1e481437f238834a01282d60df9c5e2b18b0a0ba84762ec437f4818176478434b0128d427178df90cac16a3c341770b58476184416b035851a1458916238804a05a92a247c9c5e089414305d80e2050416b01281e6035850214684ce2459a321b092064348a162c7809e40486ee6bc8b3a2ca834a1e180f612040d724588e200b9122035887205a837e44e832a1ec859a0fe432b00b891644880d621c816a0df913a01288e2104891600b9122035887205a837e44e843619a806e0688ab601288b2238813a02e830e2898d462e989b2265803623c89326818a122ce8b322ca913644f8cc20f087ca0d7941643e83923e28456121820207391ea0ca80f606f84de33e8af62a587a235489a211f44df176877a178448700b913a3b08eca3df8fa617f85f221081ce162871e47a85de0ca81bd115ccc22be8b063688e1e33e82062a5858a1e785d110dc8e2012802e14484110dfcab601288e200b81e624c9a06284913644f87ca1198d8e10d87b202693a60df964e36e82d60cd83c630a99f247a443700b804a2388ab60798a121198d8e24c91361c38d4610d8455119c1e6023932233e95b5115cb7e0f0863e5e18f225898076))) (q (q (ReplayFast.packedGroup 6 0xa1934e07140c724588e201280fa4af80c67178a1634f40a70248122238804a00b81e64e980a659383ca4c7956605c813d031c0fa4af8be603e891603591fa01280c620c8baa238802e07986c602693a616b96ae05f931e4b291260b5914e3128c160f184f61f89876040810648b8ad20c8816103ec916238804a03e814206980fa05192a20508e2a06880c64ab80d624588e201292064c080ba147806228981562b18ea254980a25778eca3ea897625f84c627386423bd8cd627d87ca3718851051c0fa0508916238804a0519206069dc5e202414703e804a03192ae0a589f203483e64768a6a0358f9a0508e2a0688baa22c8062143893641990aa0e69b1a2b08da26cf414301280c603e92ae2ea80d624588e200b81e64e985ae05f931e4b089ce3128c160f1814204880a6051956605c89fe73f414324593a64b0804a16b89ce23881e64c789f61f881424a884f200b8c4a05f82d602696ae1b18baa4819876040810648d8ad2058c31e26481c62758cb601f83aa4298d1a15f8b2a1218e45050c04a079817e0b59a320c8920648d84f667c40fb012814203e8916238816103ec14203180d601281a62118baa03e8da23758dee0d2992224f40fb01280d6031814206988462ea80fa24588e22858c3e42980a22ce8b322ca95de25d897e131824608c8bc62f38a1e37f8dfa39d9262437825a009926639c8c0e1f28cd20f19876041922207c82360168a120dd87aa0a884020b08f9e09c862e4458cb2174826e09885a211f86f60b442c31ea8f4e539849235c8422347847e09e8d5d0a8c7aa6b0848233e827a358427337f8e7261c8e75091ca1e08ecdfe1478df9069c0fa05080d629480c624588e201288462ea86be0f98296069822e42980a22ce8b325858d1a1338f9a368823329488b26c690aa24d80ba2878df908bc8b22c7856e15541a70508f0d03ec14224588e201280fa0149c5e3c38169067c04a2f08bc62f392e105ac32a35040fb05080c624588e201280fa058dc5e3c38c3d03ec2d6245804a184816205a81f22b4812e4d582c20b38baa0f9829608e88662168a8e03e82a26cf81c105dccd6382838505ac2d6238804a00b861205d81f22b4812e6408c4a26489d62e981621af90a62ce9ac1058c7ee0c49225050c0d629488b20318916238804a079931e06981620d28a160509c5e4ac8aca0f29b2208c414303581a6050804a24588e2079931e03181620d28a1600b816a2c791f21fb91461178ba602780be1b193a616b96ae067817e2ee857e3308d821f08b3a2cc8b2a3468e4612181ba0c7827209d91e64758d5e18b8aa63478d7505ac0d60698142012891623881e64c780c6058834a285802e05a8ba602780be40495de3308cde2ce8b322ca897e01683b60bd822e1b193a65ab817e3b18d1a15f8e46121826e06e831e09c8276357847e34784221298c0e09185d62a98d6d091d21a490922a18b87ca09144a745f915248f8c1641f44872a481c612387a217d422f29488b2035804a24588e2079931e03181a605081620d28a1605a8ba602780be33790122ce8b322ca95de25f805a0ed82f66c880ba00b886a0f690e2303822e087821a3468e4612184a6123826e09c847d123c0f66b981c5121c44609b8272120444703d94da071422f0128cde20487ca33088b218a86b633e885208192ba3e88f9e163822e53992524ad8d721df94910bdc04a24588e2079931e03180d600b88ba45588821b193a65ab817e3b18c0e3468d9a15f8e461f898760418446483416b012891623881e64c780c6035802e4ac8aca31f89d64e985ae3038b0a3128bde0f187c261d81020419cfe2b48bb1058c04a07980d622c8cea4109a3228581622e9809e1bb96a26bc9b3e221807e1fb92b602e8bc608b909a3689b19058c04a079802e23092b20f982960268c061139af1050c04a24588e2079931e0358a5222c80c60b5817e21a8dc205a88ba6c8831a0bd90e21fb9246048808e05881425e0852a0f6416b0b5804a33a8169069c04a24588e2079931e03180d613381a60d28a160f8845e71783ca4ac445f29488b247c9b2208843e314784f622e93a636643cb2ea8145088c04a1fb90d22ea9c79069c4ce012891607980d633a904268c8a160698ba602786ee6bc829e404807e6cf80f62ce8b2a1fb8876143855d069c04a4ac8b1e0a5850e353416b41086ee05a417f026964d05ac2d601281e600b958a68c87ee27582f20699245031c0d605a80c605f89264af8dee2f98916256890e3ef80d62dc88e201281e64c7914e3038a1634f88ce02780be5778cc20f8417f031816a0358b7224588e201288b205f92a208883ca38a81a201b866a2898ac6717920602e81561b68ea23ab8ac253c90ae40e87322738da2337868632243cb08880c605f92a205a80d62dc8916238804a079931e27d8c0e3718c6242a96261178ac6717920602e83c9117c0d605f804a24588e2079931e27d8c0e2dc816a03192a23718c6242594e642794f2) (ReplayFast.packedGroup 6 0x8b80f60db81f224c9a0606b82162e989965f782be23c8c4a1b28b3a1e8848212a847d08bc04a32b8ab62a18af635889961ea822d0adc0d614680ba24580c609c8d3609b81563a894f236888b22898dfe278859e62a82b61b8911509fc0d614680ba24580c609c8d3609b81563a88eca3688ab601288e22c197ba2658a4e2a182b606b8aca3508cd6068827d0adc51a02e81563a894f25378e9e53b8b7222c8a2623a8f3e37f89ee2d7825e20f978509cc0d61468b7202e88b224580c62ad88e201281460558ea23b282a206d926209c8cd60688ef50a8ca6a2f198a9051cda203580ba22c89160318ab60b581462c18a6a2f18dda26581622b2424704f814236880d614684962dc80ba22c89160318ab60129b820ad81563a894f209184be06f823610795320e5911640e9111091c0c60129b8236880d61468b7202e88b22458ab60b282a2265897a0d6817606f82360918a6a0a142b7031804a6e0813e0508da2035851a1258b7202e88b22458ab623882d62c1899625f80aa0a884be06f823610782b664583963da82fa44542b7012862a6df8a0e01683b60ad82fa1928f350adce760d791150a8c916368804a03197ba2938ab62c1897a26580d61468b7205d82860a6d26228992d10a1c0ba22c8bc636a816231f4143035851a1258b7202e88b201280c62458262050826e0558ea23ab8fda53c90ae3188b52303978618a827232b8e1e0af8d0e2e98cd631f4273498866a24f426f01282d60518e1e5ee8a8612c92820be8dfd051d2620c3893d050c0d622c8b7214680ba098849605081563a88eae3f694f242b8c622d48c0e5e1862a0df4143031804a38e80d622c8b7214680ba09884962458ab60b58b065ee899625e8a4e3fb8bc22f381420518d424b482fa12f8c5d051c0c60128e3a6e080d61468b722458ab605184be06f8236107826e3038c6242a8e622898396445426f49982fa3d242371aa9b3e2c88769051ca264984143031804a38e89162ad80d633581761dc99d64df857612f862a2178d2a35280f64db843e11e908504fc0c60358916238804a0799a0604f814650d814247c8dc6451414303580c61c3804a24588e20799a0604f814606b806a02e8da208c893222c851a050896e27889ee3a78ea219698aa39694de53c8bc22f1838a0e588ea2d7938e18a81b6085823623e8dc6464423700b8cb64cc823613742174a78dc64b941b724f8dc64674143035851a031870e012891623881e6681813e05181ae01a80ba368823222c82d605097ba293816106bcaca3718c7d050c9160518da201280c60b597ba01980d614680ba04f870e08c88c22ad88e20798a1224c88b22f08bc6050824632b8a8607181ad058d0da3f4909a6d088e9051c0d6031870e04f8232012891623881e6681893205191f206d87ed051c0d6031870e04f823222c891601280ba05892b20f888ba01a8fda05182623ff8bce4ad926e50290e1058c0ba03580c61c3813e08c804a24588e20799a0624c8162146806605584563a88eae3f694f242b8bde18f8731058c13e03580c61c38232012891623881e6681893205891f206dcb1e3609146145807618f83c23fe41630b580d6031870e08c88c22458ab6238804a0798a1224c88b202e851a0198162098824632b8e1e5ee8a4e2a18fee0718bc206bc21618a8cfe2cf838a64581ae06d8f69098ca6a2f18fed091d1d244683c206d835d058c0ba04f80d6031870e08c88b2051814307982d60129a126ec86b632d89162389a0600b8bc22f3814238782be2c8816208dc44612387a220e8581058d29e0c09271050c04a0799bb21c388c22458ab62388a122a5814233d8afd051c9e23fb41430128bc20ad8f9904fc04a031891623881e6681893222c8ab603590260d985ba03686c238e805e5ee8a4e03e842e22484ce0698a966ec814204f823602e98aa0588f7904fc14201281e603183662458e3a5ee8ab6238893240985ba1b080fa22481a62a59bb210b84ce29380da01780d61c38232681813e1fb92b202e8fda25b413f035813e02e8d8245191e60f08c0e307413f22c80d63fb8bc604f414301280c62458ab623881e624c902616e86c20d98e3a5ee80fa22481a6035870e08c9a060518236050886a36a92b508dd14636a921508ccb6e2dc92b1069ccae12f82be0718b222c5932630c414302e80c60129026245836638e97ba03e842e1338a4e036805e06381e622c80d60589b120504163063804a03189162389a0624c88b2035813e2f18daa41983964644147031804a40989160d98e3a5ee80fa10b84ce036805e06388e20799a0624c88b203581461fb8d8245183c2303930a318863242691e6433829a4344147031804a40989160d98e3a5ee80fa10b84ce29380da01788e2079893222c8ab603580ba3fb8bc62f38142071813e12f92b5050c04a40989160d98e3a5ee80fa10b88e20799a0600b829a641857a49c85b20b6923104fc18e24580c62ad81c612f91d244683c20d740fb)) (q (ReplayFast.packedGroup 6 0x3382322448f061b0877204d88ae23288ea3f380d204eca164ab40d302b89123c188ca304804a1468a763689b7e3308cde3a083c22738dc245f40cf01280ae66580c700b828e44b40af012891623880c602b80ce1668d3e03491fa03d824d049da064e08c49034c0ae24580c623880ce1668d3e034824d035c8e207e8931034c0d602b80d2249851e24588e203180ce1668d3e01a88ae01281e64e99a0605f92ca45382d60cd8dc617b922d034c0ae24588e203180ce1668d3e03c824d033c0ae20c804a031891623880d224980ce47e9c5e03d8291033c0c602b8066033803607989b20a440cf03580c602b80ce2dc8916238804a24c9a06449914e0f0863e3038dc64c240d303580c602b88320338b722458ab601289a66e08e3a47e912601983c2034801e00680b20fc8ee23c88f260d684be3f790ae2c191de265897a34f817623a914e2d38ff1034c0ae20c80c60129b8244983c224589a647e806638e80d60338b722ad88e20348e224d68f22589815605282d60b881022c1922e26581f216c80aa4ed40d3245804a26991fa0199b824498e3a2ad81e61c390260d985ba1b08d3e06397ba22b835e03e90fe22499060698a95033c916012851a14591fa269892502bc9160318ab601288e200b80d2048973226480ae32b8e1e4ba80ce2ea94123418c4a2839381033c0c6034804a24580ae38792ea03d88e27178126033880e3174127051891623880c6034813a0129c5e03d81ca03582325cc8ab602b8e1e2c182d6269819e058852e4ac8aca06b81a219a8dc633581263bd83be1c88ecd058c91623880c6034813a0129c5e03d81ca067814603582322ad973202b8e1e2bd8a4e4ba81be26988b20588bc22f38a260128e1e32b8dfe4378dc64998cd6681825a6df81fa2c886ca1e885de3548d2a16841cb01c85e614b419f03589160318ab623880d204897322648c0a0129c5e08c814631890a23ea909e53c90aa3ba8fde3b480ae3878af62938b060cf82d64ba80f6269813a22c819e14b92b22b28bb231781a219a885207282ae094419f06f804a3af8a260678b5e4898f3e27b838a0e59786097911618a871e32c414701280c624580d203d89a62389c5e035814606dcf464ac414711480ff1458bed02bc9160318ab623880d20489732264804a00b81b63818c4a02b85364e09c222ea97d259883560e980fd02bc0d6012891623880d27178232031973206d8da203d8ab6048899230289a604e88b202b8c6242a909e3f794f20a68146006800a067852e4ac90522b2419f28988ea4fe922502bc8b206780ae05141b72ad93e502bc4ce5cc80ae03395420d5926e1459281067d2b6145893d051ca6a1ed40f72ad88e2079846628440d301280c624588e20348baa16680f62c781460af86c60824147035891623880c6034859a03d8b1e22c804a485814606791f237681b60338a263ac8dfa0d38217079817d067c0f624588e203180d21668b1e03c8209051c0d624588e2031859a2c7804a133813e3ee93a6082413f38e81ed03dc0d624588e203180d216688c20128baa22c80ba03d8d3632b83e60af86b21b1841e15b826e04f814254c838a06789e262a4143147850e4a7413f0e9843903dc0ba035891623880c6034859a0f788b203d806a15b92d203c83e206d8dda2b240f702e80d624588e203180d216688b203d813e050829a0a881b60518dda2db8ac906dca6a2f19b1d050c13e03d80ba035891623880c6034859a22c804a0799a0605f82d60a8815606d8a4a4b4413f03d80d624588e203180d216683de14783e20ee40f702e80d624588e203180d216688b201280f20a58e3a5108f9a07b84ce03d90aa6c6813e2938a6a29b97ba0d692a504fc29a36a82862db8c7d03dd62624d815629382d65ee40d322c80c6035804a04f814237e87ee068806e2dc821647c851619a822e4858cae03d991603480ce43494063ac40f70128e1e32b838a0e4839643491e62ff93321e880f606f8d6211f85e2177947a10c8686168422f04f814237e87ee08591f219a80d61458b7201b88b229a8bc63768fee6c6801a600421703581421fb8b7204f8dfa01b81a222c89160318ab60129b8238e8d8208584be06f8eb208d80ce479839654b8ca5085c13e0508dfa031804a38e89162ad82ca2658a262c7414304f88b201280c603580ba0509226018821622e830e1478a260a881564ac92b65498ba632b8e1e3ea82be341825a18a8cde21a943621487ca204421704f8142489806206880d602e88b224580c62ad804a38e821632b84be03d926e29b82fa19690e22ff8796354822e28995324ac838a2e989965fb96a221e8b0508bc04a13384f6120847a4aa8b2210c84c234c4217031804a38e89162ad82ca2658a264ac414303580ba04f89160318ab62dc84961468142368824609c8d3609b81563a88eae53c90ae09f82b60858a4e24a8af631689962d48aca350866a5e142172458d3609b8da202e88b201288e200b865a62a8bc2) (ReplayFast.packedGroup 6 0x3c8803a0318fd6368805202a814a18a80ca0828da200280ae2448f06055815200680b204283fe49b92462369435052c05202b89123c1800e3048b6e239813623288ae00e80c63f58da223a8fce012813b6df8cc23378cd63a094362898411014c0ae2448f060038c122db88e604d88ca22b803a0318fd636888ea3f78f225378ea23f3800a04e80521fb88ba50d8ace2ae842649b4053012869e18a9786052805104ecda203180ae2448f06304804a0029b7e6e78cc23378cd60d38e8250d83c236088822b38f35031c0c61fb851647c40c71468d2d00ec0ae2448f06239813622b800e2328b6e23a8fde3c8804a0028e3a0319b7e00e811b289804a1b0843648940cb00280ae2448f060b5904e2a68abe27e8a023fa875a04097ea5e1403b012800a38e80c66df86c200e800d031c00a0128e3a6e080ae2448f06239813622b800e2328b6e23a8fce3048cc227f8a062838e8241383b60b5836602a805a040803a53f87ee014c3c2360403b28992261468df9003c0ae2448f06239813623288ae012800a00b87b23638b7e23a8fce5378fde51c8f2236e800e21c8512167816643e91361a181fa33783d66df8622381881e44f91ea3098aaa2ed400f002804a00b9b8244d83c2003862a1aa83f60e590f9003c00a0128e3a02b89123c1802e6df8772330913e3098e81002c0ae012803a08a80522b180ca481800a368811a2e4400b01480ca48180ae2448f06031804a00e822a2b188ca2db88ae3048baa04e92a20588fd62898c62002800e38a90aa27886c60858eea04482d60d189f26158f41058c04a2ea84f214292c269a89f104ec03a01480ca481809201280ae08a8ac64c58b91032c0ae2448f06031804a00e822a0148ac62328b6e22b8c122ea806a23a94de42780ca3f58c5a368813a4a887ea27d8cd61a28b9104ec04a0f982964768bca27c40cb012850e14789f20a592a1014c0c601280ae00e822a0148a160328da237b813a2b240cb00e805228580ae012822a0328c3d051c04a2ea84f21428b0a69a8d4d044c3a61539ac1032c0ca024804a02b822a2ea89123c181e61b19a32085863a0f28aca0cb81620ea837213385362ec904a1058c7e2c281123d683b617140cb024804a02b822a0b58216032816904ec04a15881ed046cbaa1b196ea18e405302b804a00e822a2858c3e01280ae00e822a2858b1e031811a2b2851e37b80522448f063048baa1b1809a16b8bde27889ea04e8f5e06c8b0a0f396fa1058d4e0e283aa336862e1d082c504ed5c658989662d1411b02b804a00e822a11880d31af8baa079809a0859af201f88866cf405300e804a0b580d20858051034c2d601280ae00e822a0348a1610640d3079809a55f40c701280ae00e822a03140cb1af82b900ec04a00e9c6203480ca4ab40d3034804a00e9c6202b89123c1813a0518ac64a888ae2328bf220a8da237689ce4768cae2028cde6278119051ca1e034813a012803a718814605d8dee089417702b89123c1804a71882322858d422b281b6079808e41d90aa42795c653c81625e0821e2f7862a0f09785058c04a71880ae2448f060d1832e3178bb22968aa22ba414f18a8199051c13a034804a00e9c6208c8ae60b5804a71880ae2448f06051851641d8bf20c2909e3508c5e53c81e60239bb25e0821e3368bde18a83960f083ed051c04a71880ae2448f0637f808e150413b012803a7189a322028a1e0129a327188a1635040d3012803a71880c5033c08e01281e600b9c6235180762df83466ec978243e8ce244d403b033803a0fe8df900ec0d2033803a21192ad00ec0ae2448f06304804a2dc851a125803a051813a2878ac64a88ba619a830e3998c625ed8dda27d83b2476413b2dc80ae2448f063048e2a37f813a0c685b5051c03a1468b7202b89123c18a76289813b38a8dee37f403b1468b7202b89123c18c12012813a05181a22878ac62e988de22f88fe23c803600e894658189ce0f0864a4d6930a3c88da23b496266cf81c22b08396053867e5db89ea25885c217a974d053c0ae01282d60b882fa48d8f4204a995227d8daa47641472dc89123c18c120128e2a3508ba623788be23f88f200d803a250960639d83c24de804a318930a427863253c91161d783f104ec51a2dc80ae2448f0622b88ca29d88ea51c8a2636888ca0128e2a39c8ae23708dd6040810a49992624888cd62088ad636581f26098d2a0c940d3033802e053912d033c0d2033814601280ae66589123c192062c787ee47c8dee2fc40d301280ae66580ce08c89123c18c1205181360348ac60ba92b22b28dee16d40d301280ae66582322448f0622b88ca23a8fce3f78f2204e804a02b89123c1851a29d8da205284da034414b012862a1a786b60ff938e0e583c2444414701280ae66581460959205051c04a02b999603382322448f0630486c21dc813607981462b192b231f851a37085b631882d60bc8306427931a2ec8c5e53c81ba0768cda0e583f1051c04a02b9996)))) (q (q (q (ReplayFast.packedGroup 6 0x4b48cda32488521d29375046c04a02b800a014803a01c8aca00b8d460038baa36881ae3768cd664792d103ac04a02b800a014803a01c8aca4f0800d032c04a02b800a014803a01c8aca00b8d4614789123c1800e2ea81e61b1809a5ab82160af818e0b5834e0cd92d23178bb202c946e04281d63b9407301280ae002805200e800e2ea891203c86be0a58e3a04f9b3e03a856e3509b9e35384ce3368b1e06882d602d839a262403b003800a02b89123c188ca01c80ca024998e00e8b6e04d8a26304804a02485aa43097322ea8e76488813a0478dda3718119047c7c6304809231890964288f4e3ea84a22148e720b5811e14d818504ec04a02485aa4308e762ea862a18b82be044911649890de0ea95663768bca1058cc22ab4137012800a00380ca03a90c22fb403b012800a003803a03240eb158813d032c07202b89123c188ca22b804a0038baa00280520328c122db80ea03f856e50887ea3768a26046d37201240ff2ea81e61b1809a5ab82160d381c632d83aa5598d1a1058cc236883b65d540eb02b89123c180ca2db8072232800e012800a01480ea15b9422289804a37f83e6510926236a926503ac0ae2448f060328b6e01c88ca22b800e002804a03c821647c82d60cd806a53f810a48340cb01c802e363806a03288720a0804a0038baa002802e07986c602696ae08582be06382d60d391be3a280e72b380b23a940cb003800a00b80f20a04073012800e00280ae01c9732430809203280e613c850a28981dd039c04a00384ce01c800a430813e2fb40cb012800e01c800a00ed0c200e407301c800e13383de032851e142822208240cb01c804a002800e133813e2ea91f205083a66b086c6289823901cc04a002800e133813e2ea802e21c8d8e1418f8a10383a671d9139003c04a02b800a014802e0038d464ac823201c80ca2b280e603f8d42068806e19a811a3688e1e38192d231f80ea0b583560cf8c5e2ec910629c87561f58faa5eb8edd03ac13600280e65cc800e01280ae01480ea2be8a82317413701280ae0028052003811a3818c7e36880ca2b292b203f8d4219a807200b8d4608c89123c18c122a68abe2ec82e61f58f1a2148b5a5e2411b00280e65cc804a02b805200380ca2b2802e351811a06b8dda2ae96764b4411b003804a02b800a01480e65688c5e03a833e2ec80ca2b280fe35082fe4ac866a01b807200b8d4608c811a6df813633686862f787c650641370e5972e397411b003804a02b800a01480e603a833e2ec80ca2b280fe35082fe01c92b23308cde2f781ce5dd40eb02b80e6012800a014800e0328aca4ac80fe350866a00b8d4608c88b635380ea5cc807270e95424b4852a4418b0a3ea83be1c840ff00280e65cc804a02b805200380ca2b2807200b8d4608c92b2079808e6828362084998e5e095b656881ba5da8bb22f7862a3688cda4b483c21f1874a6d39785039c04a02b800a014800e0328aca01c802e35182322448f0630492b204d8b1e0398d420c3866a2778e663538c623008da237692d232b8a7e5018d6231787a202c8b6633640e7003802e01280ae002805235189123c18b1e04d80ca2b2807208c8c124ac80e60d38c5e2b38ea23ab94f242b814e5ed8c621398c7d039c1e6003802e01280ae002805235189123c18b1e04d80ca2b2807208c8c124ac80e63688c6219990aa33696266ec8ace31740e7003802e01280ae002805235189123c180ca2b28c124ac9b9e41386b62ae8cda06b8665032c07201280ae0028052003802e35182322448f0630492b26e08e3a2f780c635080ca01b903a5cc844a0da8f1264d92d2149904e5398bb231f8a9a1f98cd23bc40cb01280ae00280520039b822f792b224480c6350864a01c802e351823204d903a3c88ed203282d60d0867e0738bb1032c04a02b800a014800e00b8d4608c80726e08bde4ac89123c181360318d4240e8f225898b1e38e8c12149904e31f8abe3b68bb22589861031ce3a1b083666e74073003804a02b800a01492b200b8d4606d851a1408b1e6cc8d4d014cba617e400f012800a02b89123c188ca00397320318c122db80ca0338072014845218a80ae2448f0622b8b6e23288ea3f78f22304804a002973203397860ff83c20e58a2639d8686445405302b89123c180c622b8b6e232804a002800e5cc8c1203280ce01c88ea3f38ebe368805204e40cf2448f060239a0a0d88a8256880e62be8da205e8a9a318810227640cb02b80c6002804a00384ce12e9a0a014845202b800a01284ce12e9a0a03f40c7014800e00b87b221c80c60a0800a5cc804a02b802e079808e682836256d9362663978256880ce06e976a18a91ea44d8da23c790fa46f87c63ea95b9031c00a5cc80ae2b7802e0e38281014c00a003973202b89123c188ca22b804a38e836a68c9a426e78072254954213380522db88ea3f78f220464053003804a68c803b00b8281003c0ae2448f0623288ae23981360038c122db88ea3f394de3f78ea2) (ReplayFast.packedGroup 6 0x3859a0af834e2c391c646188a62db80c2098400f0028006012918216b872e00888e2079931e4598cd203488d603b8dc64e991961f083c630580a635a851e2468e4a3a182160b5809a5ab86c62ea83de00b91b62948a162c3808a42988a22ce8b322ca865a3468fe239184860c782c2462903e175400700d800a012808246d800601e91a9001c0362898026002804a02091b600880d61cb83c22ad88e224280063f2800e00d866a03b85162dc8b0e23389b2265805e00c8b9d020ca1e00dc03600280ee00380261458b72012918246a91ae6658c122c388ca28591b602594220208d6a5cc80cd025c00a46b804a6658b0e28591b603b800e00985163688dda37191c64598cae29f8cd62ae8d0e2bf869e0d8872e0598d6900dc00a03b800e00985162dc804a2428f0646081e6238931e4598c0e3718c6242a909e57194f200d85d646d80d61c380f61cb8b0e51f8d6900dc00a03b890a3c1804a2389182079931e4598c0e00380261458b723718c6242796323938eb646281d22b48a123308cde1cb83c218f97c5003c0260038036002804a46a8a1e46d807b014807100dc00a03b8b72012890a3c188d623880063f28a1e46d9b822ad89a61cb8d6a146807a2898b0e23389b2265803200d89926818c0a3b6916501cca262c3403b1aa8771009c00a463400f003802600e800a012918246a89120314027012800a03b8b72246890a3c18ab623591820799a3223880d638e85ba409836603686c26818d6a1cb8afe017916614683c203e8c0e22481a64718a9636a99064c28632466400f002800e009918100ec00a2354027012800a46d91aa66586f1003c00a03b8b72012890a3c188d646091b623881e668c86c2294931e35a91661468c0e3708c6242a95c60038aea2858aa62c3918a0cc86ed003c00a0129a3235a86c246d802e0b582f21bb828a462400b003800a025804a33a8fb649a90822e988de718920a00e87a614780721ee8b96166822a42980a216a927a1d888a22ce8b322ca873e37b831a02e8a520988fee4978bce0968f8e45680261f2927e62c90aa42895c63ea85d62148a1e492862a49581f2733821a0c7848501cc00a012800e49a9c62482809600e87a614788de2e9806601c92560c3866a287927a26c85fa00d8762245893268180ba1cf915a0558dc61f2969901cc00a012800e49a9c62482809600e87a614788de2e981e61c39996027927a1d889166fa8dee0c686264c78cde549915a1cf8faa1f2988d00ec00a012800e49a9c6248288de3ed90820258cea00e87ba2e5859a08a83e60a590a649e8762245925e5138f8e3e688a202e8dd61438fed00ec00a012800e49a9c624828ba6025851a019803a49581a201c8e3a17e9b3e1d8891644088b202e89962ad83962c182d654c4073002803a116925500ec00a012800e49a9c624828066025851a2e981e666586c202787625a8821e22c80ba49782d60a8400f0028266003800a00e87ba01290c2060400f0028266002800e482806a00e87ba22b804a079809a5ab821601c85a6071834e0604073012800a1ee82160b581e602696ae06386c61e98096482851e2ea8b123c2802e44083aa01f81ba1058efe0f380b215f9532110839d00ec00a099800a00e920a025800e1e9851601d8b8a4078e8e22b804a079808e285927a5cc9a0a0d880f64d895b65da82426ec8022063862a4979102376839632899162e080dd00ec00a099800a025901e00387a6285927a14580762e28fc622b804a079803a006839644080720558ea23ab94de42b88ea23188d268197b64564073079800a01282d60c09bb23bf403b27b81e600e800a025800e1e98a1649e851601d8b8a40388ae01283fe6458f223c980ba3f790ae24388ea5ed88c6681915900ec00a025800e1e98a1649e851601d8b8a22b804a18a863e1cf8cde0359b7e3c18da2381915a5ed8c1a42a8fd658988c6258932a5db82ee492400f002804a0039a32099400f002804a00387ba0348265003c00a48280962e2800e099804a38e9b8201a800a025901e3f188ae1b085ba409836603189765ee89122568a4e03e8762234889202e88ea0698fd26e5925d004ca9603e81a6224400f060800b012802e02b89123c1800a014800e2ea803a3518c1201c8aca04680ca43080920518d4266385aa03a8bb22f782e607387c62148faa3eb8fa63d68ed23dc84a219f8b0a27a801214d989212e8cda4f58c5d032c11a01280ae002805200e80722b2802e351800e2ea89123c18b1e14780ca15b8d42068830e03a811e2f78d262ec80e64b48bfa32b8a7e38782be358991a1ac871e3178cda16f95262b340e7002803a01280ae01489123c18b1e01c8aca00b8d46147811a0328d420c380ea0478bde3498bb22af81a215b800e0398c5e64a893a250844e33693be328874a0b18faa00690b5047c03a01280ae00280520328d4203a80722b2830e068802e351851e046800e2ea83d207e869a337955a18782be5598d121eb858a)) (q (ReplayFast.packedGroup 6 0x1b8b720018a3202092c601c862600d8ea253c935901fc006267807e2529c6202080061f7409f02290ee00180021e183ae57885d206f8352038888a11b87fe168407f00180021aa806e00b8b721468a320208ba601c87726cf803636883c2192809d012c8e22448006009929200b8b72003800207986b64c7804a252808e68c821e0de80220b5832e3e0851637b803e00b80064b191622988475012c006009929223881e64c7891200b8b72003851a019807e0088dee012808201c80360f0863e027d4024c2404b00b8dee019851a25689122dc8006016804901fc02e00381e600180026418f822a4830602c81563ab90ae01f9402318407f00180023688dd63709b3e45e8b1608f405b00b80063f692c5009c00e00180260258006245805a4f28949016c02e3c18de22dc8006146806629990aa5898a2e33c805a008866e0c68e65016c1e600180021a986ee64182d63e080b205540270038006009804302583a228b8081009c91200b800e3788b720018002169894a1468a362678042008866e0098b4a02f90c640292c63308ff642c862632a8eae42b8815010c02e0038006252806614688e23788b72314800207986a6010897e27580be02786ee641805a0b58f820ed80b20558ea23ab94f242b9786318864e30381a9010c8e228b860a020403f00191f500bc00601089b600b807e00f878101fcba2001800232d86b2447403f001800201083aa26d8ba200b97e200f894a2b689162fa936900fc04200189b64a4803e267807e245877623d407f010802e238859a01eca3a020403f010800626d80022e883aa159802200b809a07986ae00f807e6328196105821e3c184ce25792de0ed82d61f0810e30b9875010c0061e0800626d802e5f8800221880422e68cb638c8d1a34186b61a18cd6267806e01e8f06245895e4588bea0458c266298cf21338b7e2328ed901ec00626d802e5f8804238c800232d8b9a34189fe2c18a0e2818d1a1a1891213283da01e81224fc816e016407b001886200089b60108d92008891200b84ca02284e238c8cb62e68d1a1a180361f083c20f697e234189fe2c182d62bd8a0e2818cc21ad862a01e88421c780a61268b3a2ca98a64248572302947a09e827611f85de108858a0e040a7244800600088c202a98de0168572263407b001894a218800226d80423648022244802e132808a1388e3232d8b9a346868600d87c20f086b6267806e5f88d0627f8af62c18cc218a8faa3e78f1e41e93360fa8b42020838a1268b2a62985721b49479010c00621889b600b97e2134929207a8b7a01e8f062458cf223280a6008866e02b894a25a836202391620b7950266384ae3318dbe43b91ca47d92de1d4804102bc0a6008866e2de800626d802e5f880020a98bd643b80ae2cc8cba4728dd2215875668e8f8102bc00602980222de89b600b97e20a98bd643b866e2fa800202b88563688dd24728a7e2c040af001800202980222de89b600b97e20a98bd643b83ae144866e07a8cf223280761c780ae458942a0f0895e1a095fa178925a06e872a3e040af00b800626d97e23838aba5438af60d38a7e3e0875647240a700189b607a8cf2232807600b97e200098d26ca9b2638f83661a991622528f8264d8b061228c2647d8a9a43b810a0b684fe555407b00188624a48b7a13481e600b89b607a97e2000891223884ca2ad91fe2668022020808a284894a19b807613893923c892c658980ba3ff81563e082d606e950e0568ce500bc00626d802e1e0800e00180022e883aa159802201e8cb61ac9ac2133853a15a894a0c68d1a3808c7611380a63c189164b79162045810e30b8a9e33c88ca0ac40a72448fc2230407b001929201e80064a4809728d899d022c0064b740830018cf101ec00607a9365017c00600083aa18a8672191899e02684160f4803500bc0061e0800626d886200b805e2529c6201e898233c87de0019c6233c8b7e232800232d8b9a07986b6209808e0878d1a344895e0cb8da23808cc247d91622a88c26057407b0018862017894a71898861029339017c006017899e01e94ce26081160ce407b001805e2678002364988600380220c5851219a8a3233c988260180721898b2600d95261c5916101cc0060008cb63378686315405f01980060008d9232d8b9a07a86b63448cc23378cd60178cf2241895e45884b623285120f0863e309974d017c006003802200d83c218f8cf21448b7e5e18f22589804b189988100dc006257402f00189b6134802e4a44027001802500bc00607a80273be8cf1008c006241400f0018981002cc12316909e42590223d38962127400700291ba003804a001800a00891aa08a8071008c00a003800600888e200991b61668071009ca1e003c00600280ee0129182394800e46a890e6658c122c38b6e232802628580fe46d4027002804a03488d607980ee133851e0f28d69003c00a012800646080d223582161b181e62ea80ee00888e2029931e35a91661478dc6) (ReplayFast.packedGroup 6 0x58c8f4e30587c24d083c616285a217c860212481061b38642074842a3ca8eb5006c00625280120058baa00083aa1ac9ac21338cb63468da200b800e0068f06245822a33c81e20b58312085899d006c00e001894a00480162ea80020ea86b26b084ce32d8d1a368802e3148912238801a008831a007808202890a601c8a0a31592fa0dc8b2a00d93a233083b6391808a15f87a21f084de12185d206e858a2678642081401f244801a008831a256802e00480162ea800600083aa1ac9ac21338cb63468da22db806a0168031006c02e00480162ea800600083aa1ac9ac21338cb63468da20f98296034801e006899e02d8bca01883123cb4017001878200192920048002005802600395d2267809226c8079009c01200180262459aca4d940270018041005c0064a4801200b800225280160098f06245986a33c802a0088de628e8be226782d602681e643a402b001801261a8cf203c887d009c00625280064a480160098012238859a023402700488e2166808201a802e2da8006000809a07980f21ab93a6087802202282d60cd8de61478c1600f9ad2318401700192920038096001801200589161729365005c00600080121ab81fe00b8de22da83aa4e9808a30584f631890aa5898016008831a28b976e020900204080be2eb92fa3ad84c6330805e0ed82aa00d401700b80124e9808a13d8de22da8c1631890aa589800602680020a78f8202c818a0c8803d004c0061e080262b7802e00188620048f06245900240a801625289be2728cf200e802200a8da23718dda4589646472402b14588ca01d8c122dc94263f5909e00a94f20ff866e19a8a4500ec006245801625289ca33c80020da9b3a2678a3a4a486aa6ea401700189163c1802e2dc800214680660058da200e80223798dc6376929245891ca32d8cd62ae8bfa29f9b7e4139332358862a0b58f821e880b26da90ed00ecda200b8006000824a4728dce36a929200e9161005c02e019851a001900240a8c122dc8ade31890aa427962653c84064b78016008804a4a4805233c806f078830e291404b1468b72318909e53c90aa3f7806619b807e551930a0c38a4200a8801005c00600085b247d810a05482e20b6899e3e081e6641401300b80062188b7200988e22ad80125cc81225129cfe0208c0a01d801603589a603d8036008899e145866a40e8f223c98ed242b804a36892ea2c18f820b5833e0649b9a00f404b318802d005c006238944a02081222ad973273f9292005887d007c006472401b00190ed005cab623881e64c8859211c40130098ab6238891200b80062188b72252851a019801a03580360078012267935a192804a3c88ed2589806e0088dc6055801602e8d023bd401336880d6238802e00181e60048616008401300180021ad8ab624485ba4d299060d980122bf401f0358036019802e14688e22dc8006007899e4d6864a3c88f1e3b48faa012806e00888521f187ca00f812a458406f001800232d86aa38e8236346818e06f8b22080835a1e28086073889216887f600f404b0358ab600180020b582e20be830e00f8f8200881f204b9b5238e823609a8afd007c02e146895a001870e020804a007803325b80ba620401f00180021ad81e62ad82d66ec821e3e080320c082da008803e0839b51006c006218894a0098ab6244802e0009292007899e19d801a3688de6008809e265806e0b28cba12f878e3e081be02c806600b851a2dc800600081565d88ea20e294f2177867a4d6859600d409f00192920098862252801e023c07a267401b0019292007899e00b8ab62dc8a3a02089b2265803273f8c0a00680220c3807f019851a31890aa427962653c8b61006c0064a4801e2678a3a02089b200c8ab62659cfe3028676006406f0b582e2183803d006c06600b851a2dc8c624c290aa42783c258994f200d83fe07d801a00f82e2055401f0019292019802e14688e22dc870e020801e3798db6008806e3a894f204c80366809161007c02e1c380820019292019851a2ad8b72012806e008866e01f896e007801a4f6407f001929219b88e20798a12019802e1468b7200082d60bb830200f8f8204b82ce06e815a00d8ce60f088224c28c16022406f079800600099060d9860e3e0803e02c82da055404b019851a2dc8ea23ab8a4a53c90ae00a981631840270018782003802e00188622dc80264a4804a3c1891601f899e01b808e008851641d831619a8a323998cf27188949023c00601f899e00b8c120008cb61aa808e0ce806e00b8b7200180022e980726cf895e3688a89023c02e00184ce146850213a809e252407f00b8c122dc800600081e666586b633c8076232807e008851641d8dee3f590aa42790a2007802a58994f23ea83f241a83b60f0894a257808e33797820de861e18882d63e085961eb985e496407f00180021ad81e600b9a321dc990625291623e0851a3708306078404b00180264a4800e244804a267807e00880a62529c6228c8081029c02e))) (q (ReplayFast.packedGroup 3 0x1f08bca002401f001800200483aa0058baa1ac801a02484160ed9c626b084ce32d8d1a368802e0078f063048cf22db88ca5d58cc2559401f001800200483aa0058baa1ac801a024841601580466b081125989c6232d8d1a00b8c5224488c2020844e3018df231287de0859a8a05c89fe264401b0018782001894a00480162ea80020ea86b26b084ce32d8d1a3688cea00b801a2b793de38795660088cc22818cde166801e2448f064008cf240a806d007c0120058baa00180020ea86b26b084ce32d8d1a368802e3148036230844e2f08c066c68442148846a427909602285d2) (ReplayFast.packedGroup 2 0x800646c40030018782001800200483aa0058baa1ac801a0248416015804e01183b66b0856200898ca044966271884ce32d8d1a00b8c52007800e5cc8e1e049956633089fe73f8f0633c92de43b895e4728b6e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z61:=zl 1 0 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z153:=zu 3 0 [1,7,19] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z155:=zu 3 0 [1,11,19] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z473:=zu 9 0 [11,1,25] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z518:=zu 10 0 [11,14,26] (by decide)
  have Z534:=zl 10 0 [11,8,14,2,42] (by decide)
  have Z543:=zu 10 1 [11,14,2] (by decide)
  have Z544:=zu 10 1 [11,14,26] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z546:=zu 10 1 [11,2,26] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z555:=zu 10 1 [14,2,26] (by decide)
  have Z556:=zu 10 1 [14,2,42] (by decide)
  have Z557:=zu 10 1 [14,26,42] (by decide)
  have Z558:=zu 10 1 [2,26,42] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z621:=zu 12 0 [13,14,28] (by decide)
  have Z643:=zl 12 0 [13,8,4,28,44] (by decide)
  have Z644:=zl 12 0 [14,8,4,28,44] (by decide)
  have Z647:=zu 12 1 [13,14,28] (by decide)
  have Z669:=zl 12 1 [13,8,4,28,44] (by decide)
  have Z670:=zl 12 1 [14,8,4,28,44] (by decide)
  have Z671:=m.sepC 13 (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z680:=zu 13 0 [12,5,45] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z701:=zu 13 1 [12,15,45] (by decide)
  have Z704:=zu 13 1 [12,9,45] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z736:=zu 14 0 [12,10,30] (by decide)
  have Z742:=zu 14 0 [10,6,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z771:=zl 14 1 [15,12,10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z777:=m.sepC 15 (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z943:=zu 18 0 [19,22,50] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1012:=zl 19 0 [18,17,23,3,51] (by decide)
  have Z1013:=zl 19 0 [18,17,27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  intro h3 h5 h9 h40 h44 h45 h53 h57 h67 h69 h73 h81 h106 h109 h115 h117 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u66 := (R u67 (R u65 (zu 0 1 [1,2] (by decide)) 65) 67)
  have u37 := (m.pinC 36 0 (by decide))
  have u101 := (m.pinC 36 1 (by decide))
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u108 := (R u44 (m.sepC 43 (by decide)) 44)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u33 := (m.missC 0 (by decide))
  have u97 := (m.missC 1 (by decide))
  have u107 := (R (R (R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u106 106) u109 109) u121 121)
  have u43 := (R u107 (m.sepC 42 (by decide)) 107)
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
  have good : Claims4 f s38148 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1,(zb 38 0 (by decide)),bk1.1.1.1.1,bk1.1.1.1.1⟩,⟨Z1020,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1020,Z1020⟩,(zu 30 1 [31,26,14] (by decide)),(R u114 (zu 53 1 [49,37,21] (by decide)) 114)⟩,⟨⟨Z300,(R (R (m.outerC [1,13,50] (by decide)) u66 66) u115 115),Z300,Z300⟩,(zu 23 0 [21,19,55] (by decide)),(R (zl 35 1 [34,39,43,51,3] (by decide)) u108 108),(zu 59 1 [57,63,27] (by decide))⟩,⟨⟨Z586,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z586,Z586⟩,(zl 26 0 [24,30,18,10,58] (by decide)),(R u107 bk105.2.1.2.2.1 107),(zu 63 1 [62,59,55] (by decide))⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z791,Z791⟩,(zu 28 1 [30,20,12] (by decide)),(zl 47 1 [46,45,39,63,15] (by decide)),(zb 17 0 (by decide))⟩⟩,⟨⟨⟨(R u67 bk65.2.1.2.2.2 67),(zb 47 1 (by decide)),(R u67 bk65.2.1.2.2.2 67),(R u67 bk65.2.1.2.2.2 67)⟩,⟨Z1095,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1095,Z1095⟩,(zl 31 0 [30,29,27,23,15] (by decide)),(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z374,(R (m.outerC [1,38,47] (by decide)) u66 66),Z374,Z374⟩,(zu 23 1 [22,31,55] (by decide)),bk101.1.2.1.2,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨Z671,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z671,Z671⟩,(zu 27 0 [26,31,11] (by decide)),(R u44 (R (zl 43 0 [42,41,47,35,11] (by decide)) u43 43) 44),(zl 63 1 [62,61,59,55,47] (by decide))⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z813,Z813⟩,(zu 29 0 [31,25,21] (by decide)),bk49.2.2.2.2.1,(zb 21 3 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 51 0 (by decide)),Z160,Z160⟩,⟨Z1147,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1147,Z1147⟩,(zu 31 1 [27,15,63] (by decide)),(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,11] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z403,Z403⟩,(zl 23 1 [22,19,31,7,55] (by decide)),bk101.2.1.2.1,(zu 62 1 [63,60,46] (by decide))⟩,⟨⟨Z715,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z715,Z715⟩,(zu 27 1 [26,25,11] (by decide)),(zu 45 1 [47,37,13] (by decide)),(m.conC 6 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.2.1 49),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 bk1.2.1.1.2.1 49),(R u49 bk1.2.1.1.2.1 49)⟩,(zu 29 1 [28,13,61] (by decide)),(zu 51 0 [55,59,35] (by decide)),(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z262,(m.conC 8 (by decide)),Z262,Z262⟩,⟨Z1198,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [61,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1198,Z1198⟩,(R (R (R (zl 33 1 [32,35,37,41,1] (by decide)) u66 66) u97 97) u106 106),(m.sepC 58 (by decide))⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,(zl 25 0 [24,27,17,9,57] (by decide)),(zu 39 1 [37,55,7] (by decide)),(zu 63 0 [62,55,47] (by decide))⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z772,Z772⟩,(zu 27 1 [31,11,59] (by decide)),(zu 46 1 [47,38,62] (by decide)),(zb 11 0 (by decide))⟩,⟨⟨Z945,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z945,Z945⟩,(zu 30 0 [31,26,22] (by decide)),(m.sepC 53 (by decide)),(zb 34 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1,(zb 38 5 (by decide)),bk1.1.1.2.1,bk1.1.1.2.1⟩,⟨Z1038,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1038,Z1038⟩,(zu 30 1 [31,14,62] (by decide)),(zu 54 0 [55,50,38] (by decide))⟩,⟨⟨Z320,(R (m.outerC [1,14,61] (by decide)) u66 66),Z320,Z320⟩,(zu 23 0 [19,31,7] (by decide)),bk101.1.1.1.1,(R (zl 59 1 [58,57,51,43,27] (by decide)) u108 108)⟩,⟨⟨(R Z613 u108 108),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z613 u108 108),(R Z613 u108 108)⟩,(zu 26 1 [24,18,58] (by decide)),(R (R u107 (zl 42 1 [43,46,34,58,10] (by decide)) 107) u108 108),(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z795,Z795⟩,(zu 28 1 [24,20,60] (by decide)),(R (R (R (R u49 (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u33 33) 49) u50 50) u53 53) u57 57),(zb 19 0 (by decide))⟩⟩,⟨⟨⟨(R u67 bk65.2.1.2.1 67),(m.conC 10 (by decide)),(R u67 bk65.2.1.2.1 67),(R u67 bk65.2.1.2.1 67)⟩,⟨Z1116,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1116,Z1116⟩,(zl 31 0 [30,27,23,15,63] (by decide)),(m.sepC 55 (by decide))⟩,⟨⟨(R Z378 u40 40),(R (R (m.outerC [1,47,50] (by decide)) u66 66) u115 115),(R Z378 u40 40),(R Z378 u40 40)⟩,(zu 23 1 [21,19,55] (by decide)),bk101.1.2.2.2.2,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨Z693,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z693,Z693⟩,(zu 27 0 [25,31,19] (by decide)),(zu 45 0 [47,41,37] (by decide)),(zb 0 2 (by decide))⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z817,Z817⟩,(zu 29 0 [31,21,61] (by decide)),bk49.2.1.2.1,(zb 22 1 (by decide))⟩⟩,⟨⟨⟨(R u67 Z173 67),(m.conC 3 (by decide)),(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1170,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1170,Z1170⟩,(zl 31 1 [30,29,27,15,63] (by decide)),(m.sepC 57 (by decide))⟩,⟨⟨Z470,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z470,Z470⟩,(R (R (zl 24 0 [25,28,16,8,56] (by decide)) u9 9) u57 57),(zl 38 1 [39,34,46,54,6] (by decide)),(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z719,Z719⟩,(zu 27 1 [26,31,59] (by decide)),(R (R (zl 45 1 [44,47,41,37,13] (by decide)) u106 106) u109 109),(zb 5 5 (by decide))⟩,⟨⟨Z895,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z895,Z895⟩,(zu 29 1 [31,21,13] (by decide)),(R (zl 51 0 [50,49,55,59,35] (by decide)) u50 50),(zb 28 3 (by decide))⟩⟩,⟨⟨⟨Z266,(m.conC 1 (by decide)),Z266,Z266⟩,(zu 23 0 [22,21,19] (by decide)),(R (R (R (zl 34 0 [32,38,42,50,2] (by decide)) u3 3) u33 33) u43 43),(zu 58 0 [62,50,26] (by decide))⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,13] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,(zl 25 1 [24,27,29,17,57] (by decide)),(zu 39 1 [47,55,7] (by decide)),(zu 63 0 [61,59,31] (by decide))⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z776,Z776⟩,(zu 28 0 [29,24,20] (by decide)),(R u107 (zu 46 1 [42,38,14] (by decide)) 107),(zb 11 4 (by decide))⟩,⟨⟨(R u67 Z970 67),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u67 Z970 67),(R u67 Z970 67)⟩,(zu 30 0 [31,22,62] (by decide)),(zu 53 0 [61,37,21] (by decide)),(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2,(zb 40 4 (by decide)),bk1.1.2.2.1.2,bk1.1.2.2.1.2⟩,⟨Z1042,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1042,Z1042⟩,(zu 30 1 [22,14,62] (by decide)),(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨(R u67 Z333 67),(R (R (m.outerC [1,21,50] (by decide)) u66 66) u115 115),(R u67 Z333 67),(R u67 Z333 67)⟩,(zu 23 1 [22,21,19] (by decide)),bk37.1.1.2.1,(zu 60 0 [61,62,28] (by decide))⟩,⟨⟨(R Z617 u108 108),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,14] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z617 u108 108),(R Z617 u108 108)⟩,(zl 26 1 [27,30,18,10,58] (by decide)),(R u44 (zu 43 0 [41,35,59] (by decide)) 44),(zu 63 1 [61,59,31] (by decide))⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z805,Z805⟩,(zu 29 0 [28,31,25] (by decide)),(R u114 bk113.1.1.2.1 114),(zb 19 4 (by decide))⟩⟩,⟨⟨⟨Z152,(zb 48 3 (by decide)),Z152,Z152⟩,⟨Z1121,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1121,Z1121⟩,(zu 31 1 [30,27,63] (by decide)),(R (zl 55 0 [54,51,63,39,23] (by decide)) u40 40)⟩,⟨⟨Z388,(R (R (m.outerC [1,50,62] (by decide)) u66 66) u115 115),Z388,Z388⟩,(zu 23 1 [19,31,7] (by decide)),bk37.2.1.2.2.1,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨Z698,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z698,Z698⟩,(zu 27 0 [25,19,59] (by decide)),(zu 45 0 [47,37,13] (by decide)),(zb 1 2 (by decide))⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,(zu 29 0 [25,13,61] (by decide)),(zl 50 0 [51,54,58,34,18] (by decide)),(zb 22 5 (by decide))⟩⟩,⟨⟨⟨(R u67 Z177 67),(zb 55 3 (by decide)),(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1174,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1174,Z1174⟩,(m.sepC 33 (by decide)),(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨Z474,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z474,Z474⟩,(R (R (R (zl 24 1 [26,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zu 39 1 [38,47,55] (by decide)),(m.sepC 63 (by decide))⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,(zu 27 1 [25,31,19] (by decide)),(zu 46 0 [47,38,14] (by decide)),(zb 7 2 (by decide))⟩,⟨⟨(R Z908 u50 50),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R Z908 u50 50),(R Z908 u50 50)⟩,(zu 29 1 [25,21,61] (by decide)),(R u114 (zu 51 1 [49,55,19] (by decide)) 114),(zb 31 1 (by decide))⟩⟩,⟨⟨⟨Z287,(zb 61 5 (by decide)),Z287,Z287⟩,(zu 23 0 [22,19,31] (by decide)),(R u107 (R u67 (zu 34 1 [38,42,2] (by decide)) 67) 107),(R u107 (zu 58 1 [62,42,26] (by decide)) 107)⟩,⟨⟨(R u67 Z546 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z546 67),(R u67 Z546 67)⟩,(zl 25 1 [27,29,17,9,57] (by decide)),(R u44 bk41.1.1.2.2.2 44),(zu 63 0 [59,55,47] (by decide))⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z782,Z782⟩,(zl 28 0 [29,30,24,20,60] (by decide)),(zu 47 0 [46,63,15] (by decide)),(zb 13 2 (by decide))⟩,⟨⟨Z990,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z990,Z990⟩,(zu 30 0 [26,22,62] (by decide)),(R (R (zl 53 0 [52,49,61,37,21] (by decide)) u50 50) u53 53),(zb 35 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.2.2.2.2 67),(zb 46 1 (by decide)),(R u67 bk65.2.2.2.2.2 67),(R u67 bk65.2.2.2.2.2 67)⟩,⟨Z1070,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1070,Z1070⟩,(zu 31 0 [30,29,27] (by decide)),(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨(R u67 Z345 67),(R (R (m.outerC [1,28,50] (by decide)) u66 66) u115 115),(R u67 Z345 67),(R u67 Z345 67)⟩,(zu 23 1 [22,19,31] (by decide)),bk37.2.1.1.1,(R (R (R (zl 60 1 [62,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,(zu 27 0 [26,25,19] (by decide)),(R u44 (zu 43 0 [47,35,11] (by decide)) 44),(zu 63 1 [59,55,47] (by decide))⟩,⟨⟨Z809,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z809,Z809⟩,(zu 29 0 [28,25,21] (by decide)),(R u114 bk113.2.1.1.1 114),(zb 20 3 (by decide))⟩⟩,⟨⟨⟨Z156,(zb 50 2 (by decide)),Z156,Z156⟩,⟨Z1143,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1143,Z1143⟩,(zu 31 1 [29,23,15] (by decide)),(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨Z399,(R (m.outerC [28,37,41] (by decide)) u106 106),Z399,Z399⟩,(zl 23 1 [22,21,19,31,7] (by decide)),bk101.2.2.1.2.2,(zl 62 0 [63,60,58,54,30] (by decide))⟩,⟨⟨Z709,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z709,Z709⟩,(zu 27 0 [31,11,59] (by decide)),(zu 45 0 [41,61,13] (by decide)),(zb 1 4 (by decide))⟩,⟨⟨Z826,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z826,Z826⟩,(zu 29 1 [28,31,13] (by decide)),(zu 51 0 [50,55,19] (by decide)),(zb 25 2 (by decide))⟩⟩,⟨⟨⟨Z258,(zb 57 4 (by decide)),Z258,Z258⟩,⟨Z1184,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1184,Z1184⟩,(zu 33 0 [37,41,1] (by decide)),(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨Z478,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z478,Z478⟩,(zu 25 0 [29,17,57] (by decide)),(zu 39 1 [37,35,55] (by decide)),(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨Z742,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z742,Z742⟩,(zu 27 1 [25,19,59] (by decide)),(R (R (zl 46 0 [44,42,38,62,14] (by decide)) u43 43) u45 45),(zb 10 0 (by decide))⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(zu 30 0 [31,28,26] (by decide)),(zu 51 1 [55,59,35] (by decide)),(zb 31 5 (by decide))⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(zb 62 4 (by decide)),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(zu 23 0 [22,31,55] (by decide)),(R (zl 35 1 [34,33,39,43,51] (by decide)) u108 108),(zu 59 1 [58,57,27] (by decide))⟩,⟨⟨(R u107 (R u67 Z556 67) 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z556 67) 107),(R u107 (R u67 Z556 67) 107)⟩,(zl 26 0 [27,24,30,18,58] (by decide)),bk41.1.2.2.1.2,(zu 63 1 [62,61,59] (by decide))⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z786,Z786⟩,(zu 28 1 [29,30,12] (by decide)),(zu 47 1 [45,39,63] (by decide)),(zb 14 0 (by decide))⟩,⟨⟨Z1012,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1012,Z1012⟩,(zu 30 1 [31,28,22] (by decide)),(zu 53 1 [55,61,21] (by decide)),(zb 37 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(zb 38 2 (by decide)),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z1026,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1026,Z1026⟩,(zu 30 1 [31,26,62] (by decide)),(R (zl 53 1 [52,55,61,37,21] (by decide)) u117 117)⟩,⟨⟨Z308,(R (m.outerC [1,13,59] (by decide)) u66 66),Z308,Z308⟩,(zu 23 0 [21,31,7] (by decide)),(R (zl 35 1 [33,39,43,51,3] (by decide)) u108 108),(R (zl 59 1 [58,57,63,51,43] (by decide)) u108 108)⟩,⟨⟨Z605,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z605,Z605⟩,(zu 26 1 [27,24,58] (by decide)),(R u107 bk105.2.1.2.1 107),(zu 63 1 [62,59,47] (by decide))⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z792,Z792⟩,(zu 28 1 [30,20,60] (by decide)),(R (zl 47 1 [46,43,39,63,15] (by decide)) u108 108),(zb 17 2 (by decide))⟩⟩,⟨⟨⟨(R u67 bk65.2.2.1.1 67),(zb 47 2 (by decide)),(R u67 bk65.2.2.1.1 67),(R u67 bk65.2.2.1.1 67)⟩,⟨Z1102,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1102,Z1102⟩,(zl 31 0 [30,29,27,23,63] (by decide)),(R (R (zl 54 1 [55,52,50,62,38] (by decide)) u115 115) u117 117)⟩,⟨⟨(R Z375 u40 40),(R (R (m.outerC [1,38,50] (by decide)) u66 66) u115 115),(R Z375 u40 40),(R Z375 u40 40)⟩,(zu 23 1 [22,7,55] (by decide)),bk101.1.2.2.1,(zu 61 1 [60,57,45] (by decide))⟩,⟨⟨Z679,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z679,Z679⟩,(zu 27 0 [26,31,59] (by decide)),(R u44 (R (zl 43 0 [42,41,47,59,11] (by decide)) u43 43) 44),(zl 63 1 [62,61,55,47,31] (by decide))⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z814,Z814⟩,(zu 29 0 [31,25,13] (by decide)),bk49.2.2.2.2.2,(zb 21 4 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 53 0 (by decide)),Z161,Z161⟩,⟨Z1148,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1148,Z1148⟩,(zu 31 1 [23,15,63] (by decide)),(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨⟨Z404,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,13] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z404,Z404⟩,(zl 23 1 [21,19,31,7,55] (by decide)),bk101.2.1.2.2.2,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨Z716,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z716,Z716⟩,(zu 27 1 [26,25,59] (by decide)),(zu 45 1 [47,61,13] (by decide)),(zb 3 0 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.2.2 49),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 bk1.2.1.1.2.2 49),(R u49 bk1.2.1.1.2.2 49)⟩,(zu 29 1 [31,25,21] (by decide)),(zu 51 0 [55,59,19] (by decide)),(zb 26 3 (by decide))⟩⟩,⟨⟨⟨Z263,(zb 59 3 (by decide)),Z263,Z263⟩,(zl 22 1 [23,18,30,6,54] (by decide)),(m.sepC 34 (by decide)),(zu 58 0 [59,62,50] (by decide))⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,(zl 25 0 [24,29,17,9,57] (by decide)),(zu 39 1 [35,47,55] (by decide)),(zu 63 0 [62,55,31] (by decide))⟩,⟨⟨Z773,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z773,Z773⟩,(zu 27 1 [19,11,59] (by decide)),(zu 46 1 [47,38,14] (by decide)),(zb 11 1 (by decide))⟩,⟨⟨Z954,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z954,Z954⟩,(zu 30 0 [31,26,14] (by decide)),(zu 53 0 [55,61,37] (by decide)),(zb 34 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.1,(zb 40 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1039,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1039,Z1039⟩,(zu 30 1 [28,22,62] (by decide)),(zu 54 0 [55,50,22] (by decide))⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (m.outerC [1,14,62] (by decide)) u66 66),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(zu 23 0 [19,31,55] (by decide)),(R (R (R u101 (R (R (zl 36 1 [37,38,32,44,52,4] (by decide)) u69 69) u97 97) 101) u109 109) u117 117),(R (zl 59 1 [58,63,51,43,27] (by decide)) u108 108)⟩,⟨⟨(R Z614 u108 108),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z614 u108 108),(R Z614 u108 108)⟩,(zu 26 1 [30,18,58] (by decide)),(R u44 (zu 43 0 [41,47,35] (by decide)) 44),(zu 63 1 [62,47,31] (by decide))⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z796,Z796⟩,(zu 28 1 [24,12,60] (by decide)),(R u114 bk113.1.1.2.2.2 114),(zb 19 1 (by decide))⟩⟩,⟨⟨⟨(R u67 bk65.2.1.2.2.1 67),(zb 47 5 (by decide)),(R u67 bk65.2.1.2.2.1 67),(R u67 bk65.2.1.2.2.1 67)⟩,⟨Z1117,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1117,Z1117⟩,(zl 31 0 [29,27,23,15,63] (by decide)),(R (zl 55 0 [54,53,51,63,39] (by decide)) u40 40)⟩,⟨⟨(R Z379 u40 40),(R (R (m.outerC [1,50,55] (by decide)) u66 66) u115 115),(R Z379 u40 40),(R Z379 u40 40)⟩,(zu 23 1 [21,31,7] (by decide)),(zl 37 1 [39,33,45,53,5] (by decide)),(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨Z694,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z694,Z694⟩,(zu 27 0 [25,31,11] (by decide)),(zu 45 0 [47,41,61] (by decide)),(zb 0 5 (by decide))⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,(zu 29 0 [31,13,61] (by decide)),bk49.2.2.1.2.1,(zb 22 2 (by decide))⟩⟩,⟨⟨⟨(R u67 Z174 67),(zb 55 0 (by decide)),(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1171,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1171,Z1171⟩,(zl 31 1 [30,29,23,15,63] (by decide)),(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z471,Z471⟩,(zu 24 1 [25,26,28] (by decide)),(zu 39 1 [38,35,47] (by decide)),(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨Z720,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z720,Z720⟩,(zu 27 1 [26,19,11] (by decide)),(R (R (zl 45 1 [44,41,37,61,13] (by decide)) u106 106) u109 109),(zb 6 2 (by decide))⟩,⟨⟨Z897,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z897,Z897⟩,(zu 29 1 [31,21,61] (by decide)),(R (zl 51 0 [50,49,59,35,19] (by decide)) u50 50),(zb 28 4 (by decide))⟩⟩,⟨⟨⟨Z267,(zb 60 2 (by decide)),Z267,Z267⟩,(zu 23 0 [22,21,31] (by decide)),(R u107 (zu 34 1 [35,38,42] (by decide)) 107),(R u107 (zu 58 1 [59,62,42] (by decide)) 107)⟩,⟨⟨(R u67 Z543 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,14] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z543 67),(R u67 Z543 67)⟩,(zl 25 1 [24,27,29,9,57] (by decide)),(zl 39 1 [38,35,47,55,7] (by decide)),(zu 63 0 [61,55,47] (by decide))⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z777,Z777⟩,(zu 28 0 [29,24,12] (by decide)),(R u107 (zu 46 1 [42,62,14] (by decide)) 107),(zb 12 1 (by decide))⟩,⟨⟨(R u67 Z979 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z979 67),(R u67 Z979 67)⟩,(zu 30 0 [31,14,62] (by decide)),(R (R (zl 53 0 [52,55,49,61,37] (by decide)) u50 50) u53 53),(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.2.1,(zb 40 5 (by decide)),bk1.1.2.2.2.1,bk1.1.2.2.2.1⟩,⟨Z1044,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1044,Z1044⟩,(zl 30 1 [31,28,26,22,62] (by decide)),(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨Z336,(R (R (m.outerC [1,22,50] (by decide)) u66 66) u115 115),Z336,Z336⟩,(zu 23 1 [22,21,31] (by decide)),bk37.1.1.2.2.1,(R (R (R (zl 60 0 [61,56,52,44,28] (by decide)) u45 45) u53 53) u57 57)⟩,⟨⟨Z618,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z618,Z618⟩,(zl 26 1 [24,30,18,10,58] (by decide)),(R u44 (zu 43 0 [41,35,11] (by decide)) 44),(zu 63 1 [61,55,47] (by decide))⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z806,Z806⟩,(zu 29 0 [28,31,21] (by decide)),(R u114 bk113.1.2.2.2.1 114),(zb 19 5 (by decide))⟩⟩,⟨⟨⟨Z153,(zb 48 4 (by decide)),Z153,Z153⟩,⟨Z1132,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1132,Z1132⟩,(zu 31 1 [30,23,63] (by decide)),(R (zl 55 0 [53,51,63,39,23] (by decide)) u40 40)⟩,⟨⟨Z389,(m.outerC [13,22,62] (by decide)),Z389,Z389⟩,(zu 23 1 [19,31,55] (by decide)),bk37.2.2.1.1,(m.sepC 62 (by decide))⟩,⟨⟨Z701,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z701,Z701⟩,(zu 27 0 [25,11,59] (by decide)),(zu 45 0 [47,61,13] (by decide)),(m.conC 8 (by decide))⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z822,Z822⟩,(zu 29 0 [21,13,61] (by decide)),(m.sepC 51 (by decide)),(zb 24 3 (by decide))⟩⟩,⟨⟨⟨Z184,(m.conC 9 (by decide)),Z184,Z184⟩,⟨Z1175,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1175,Z1175⟩,(zu 33 0 [35,37,41] (by decide)),(R (R (zl 57 0 [56,59,61,49,41] (by decide)) u50 50) u57 57)⟩,⟨⟨Z475,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z475,Z475⟩,(m.sepC 25 (by decide)),(zu 39 1 [38,47,7] (by decide)),(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z724,Z724⟩,(zu 27 1 [25,31,11] (by decide)),(zu 46 0 [47,62,14] (by decide)),(zb 7 3 (by decide))⟩,⟨⟨(R u114 Z922 114),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z922 114),(R u114 Z922 114)⟩,(zu 29 1 [25,13,61] (by decide)),(R u114 (zu 51 1 [49,59,35] (by decide)) 114),(zb 31 2 (by decide))⟩⟩,⟨⟨⟨Z288,(zb 62 0 (by decide)),Z288,Z288⟩,(zu 23 0 [22,19,7] (by decide)),(m.sepC 35 (by decide)),(R (R (zl 58 1 [59,56,62,50,26] (by decide)) u115 115) u121 121)⟩,⟨⟨(R u107 (R u67 Z547 67) 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z547 67) 107),(R u107 (R u67 Z547 67) 107)⟩,(zu 26 0 [24,30,10] (by decide)),(R u44 bk41.1.1.2.2.1 44),(zu 63 0 [59,55,31] (by decide))⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z783,Z783⟩,(zl 28 0 [29,30,24,12,60] (by decide)),(R u44 (zu 47 0 [43,63,15] (by decide)) 44),(zb 13 3 (by decide))⟩,⟨⟨Z1009,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1009,Z1009⟩,(zu 30 0 [26,14,62] (by decide)),(R u114 (zu 53 1 [55,49,61] (by decide)) 114),(zb 36 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.2.1.2.2 67),(zb 46 2 (by decide)),(R u67 bk65.2.2.1.2.2 67),(R u67 bk65.2.2.1.2.2 67)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,(zu 31 0 [30,27,15] (by decide)),(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨Z346,(R (R (m.outerC [1,31,50] (by decide)) u66 66) u115 115),Z346,Z346⟩,(zu 23 1 [22,19,7] (by decide)),(R (zl 37 0 [39,33,45,53,5] (by decide)) u40 40),(m.sepC 61 (by decide))⟩,⟨⟨Z647,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z647,Z647⟩,(zu 27 0 [26,25,11] (by decide)),(R u44 (zu 43 0 [47,59,11] (by decide)) 44),(zu 63 1 [59,55,31] (by decide))⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z810,Z810⟩,(zu 29 0 [28,25,61] (by decide)),(R u114 bk113.1.2.2.2.2 114),(zb 21 0 (by decide))⟩⟩,⟨⟨⟨Z157,(zb 50 3 (by decide)),Z157,Z157⟩,⟨Z1144,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),Z1144,Z1144⟩,(zu 31 1 [29,15,63] (by decide)),(zu 55 1 [53,63,23] (by decide))⟩,⟨⟨Z400,(R (m.outerC [37,41,62] (by decide)) u106 106),Z400,Z400⟩,(zl 23 1 [22,21,19,31,55] (by decide)),bk101.2.2.2.1,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨Z710,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z710,Z710⟩,(zu 27 0 [19,11,59] (by decide)),(zu 45 0 [37,61,13] (by decide)),(m.conC 10 (by decide))⟩,⟨⟨Z829,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z829,Z829⟩,(zu 29 1 [28,31,61] (by decide)),(zu 51 0 [50,59,35] (by decide)),(zb 25 3 (by decide))⟩⟩,⟨⟨⟨Z259,(m.conC 2 (by decide)),Z259,Z259⟩,⟨Z1195,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1195,Z1195⟩,(R (R (zl 33 0 [32,35,37,41,49] (by decide)) u33 33) u50 50),(R u114 (zu 57 1 [59,49,25] (by decide)) 114)⟩,⟨⟨Z479,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z479,Z479⟩,(zl 25 0 [24,27,29,17,9] (by decide)),(zu 39 1 [37,35,7] (by decide)),(zu 63 0 [62,59,55] (by decide))⟩,⟨⟨Z748,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z748,Z748⟩,(zu 27 1 [25,11,59] (by decide)),(R u107 (zu 46 1 [47,42,38] (by decide)) 107),(zb 10 1 (by decide))⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,(zu 30 0 [31,28,22] (by decide)),(zu 51 1 [55,59,19] (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(zb 62 5 (by decide)),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(zu 23 0 [22,7,55] (by decide)),(R (zl 35 1 [34,33,39,43,3] (by decide)) u108 108),(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨(R u107 Z557 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,35] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z557 107),(R u107 Z557 107)⟩,(zl 26 0 [27,24,30,10,58] (by decide)),bk41.1.2.2.2.1,(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z787,Z787⟩,(zu 28 1 [30,24,20] (by decide)),(R (zl 47 1 [46,45,43,39,63] (by decide)) u108 108),(zb 14 2 (by decide))⟩,⟨⟨Z1013,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1013,Z1013⟩,(zu 30 1 [31,28,14] (by decide)),(zu 53 1 [55,37,21] (by decide)),(zb 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2,(zb 38 3 (by decide)),bk1.1.1.2.2.2,bk1.1.1.2.2.2⟩,⟨Z1036,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1036,Z1036⟩,(zu 30 1 [31,22,14] (by decide)),(m.sepC 54 (by decide))⟩,⟨⟨Z309,(R (m.outerC [1,14,26] (by decide)) u66 66),Z309,Z309⟩,(zu 23 0 [21,31,55] (by decide)),bk37.1.1.1.1,(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨⟨Z608,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z608,Z608⟩,(zu 26 1 [27,30,58] (by decide)),(R u107 bk105.2.1.1.2 107),(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z793,Z793⟩,(zu 28 1 [30,12,60] (by decide)),(R (zl 47 1 [45,43,39,63,15] (by decide)) u108 108),(zb 17 5 (by decide))⟩⟩,⟨⟨⟨(R u67 bk65.2.2.1.2.1 67),(zb 47 3 (by decide)),(R u67 bk65.2.2.1.2.1 67),(R u67 bk65.2.2.1.2.1 67)⟩,⟨Z1111,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1111,Z1111⟩,(zl 31 0 [30,29,27,15,63] (by decide)),(R (R (zl 54 1 [55,52,50,62,22] (by decide)) u115 115) u117 117)⟩,⟨⟨(R Z376 u40 40),(R (m.outerC [1,38,55] (by decide)) u66 66),(R Z376 u40 40),(R Z376 u40 40)⟩,(zu 23 1 [21,19,31] (by decide)),bk101.1.1.1.2,(zu 61 1 [60,45,29] (by decide))⟩,⟨⟨Z680,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z680,Z680⟩,(zu 27 0 [26,19,11] (by decide)),(R u44 (R (zl 43 0 [42,41,35,59,11] (by decide)) u43 43) 44),(zb 0 0 (by decide))⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z815,Z815⟩,(zu 29 0 [31,25,61] (by decide)),bk49.2.2.1.2.2,(zb 21 5 (by decide))⟩⟩,⟨⟨⟨(R Z165 u3 3),(zb 53 2 (by decide)),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1168,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1168,Z1168⟩,(zl 31 1 [30,29,27,23,15] (by decide)),(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨⟨Z405,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,14] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z405,Z405⟩,(m.sepC 24 (by decide)),bk101.2.2.1.1,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨Z717,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z717,Z717⟩,(zu 27 1 [26,31,19] (by decide)),(zu 45 1 [37,61,13] (by decide)),(zb 5 0 (by decide))⟩,⟨⟨Z883,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z883,Z883⟩,(zu 29 1 [31,25,13] (by decide)),(zu 51 0 [55,35,19] (by decide)),(zb 28 0 (by decide))⟩⟩,⟨⟨⟨Z264,(zb 59 5 (by decide)),Z264,Z264⟩,(zl 22 1 [20,18,30,6,54] (by decide)),(zu 34 0 [35,38,50] (by decide)),(zu 58 0 [59,62,26] (by decide))⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z512,Z512⟩,(zl 25 0 [27,29,17,9,57] (by decide)),(zu 39 1 [35,47,7] (by decide)),(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨Z774,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z774,Z774⟩,(zl 27 1 [26,25,31,19,11] (by decide)),(zu 46 1 [47,62,14] (by decide)),(zb 11 2 (by decide))⟩,⟨⟨(R Z960 u3 3),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R Z960 u3 3),(R Z960 u3 3)⟩,(zu 30 0 [31,26,62] (by decide)),(zu 53 0 [55,61,21] (by decide)),(zb 34 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1,(zb 40 2 (by decide)),bk1.1.2.1.2.1,bk1.1.2.1.2.1⟩,⟨Z1040,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1040,Z1040⟩,(zu 30 1 [28,14,62] (by decide)),(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨(R u67 Z331 67),(R (R (m.outerC [1,19,50] (by decide)) u66 66) u115 115),(R u67 Z331 67),(R u67 Z331 67)⟩,(zu 23 0 [19,7,55] (by decide)),(m.sepC 37 (by decide)),(R (zl 59 1 [57,63,51,43,27] (by decide)) u108 108)⟩,⟨⟨(R Z615 u108 108),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z615 u108 108),(R Z615 u108 108)⟩,(zl 26 1 [27,24,30,18,10] (by decide)),(R u44 (zu 43 0 [41,47,59] (by decide)) 44),(zu 63 1 [61,59,55] (by decide))⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z797,Z797⟩,(zl 28 1 [29,30,24,20,12] (by decide)),(R u114 bk113.1.2.1.1 114),(zb 19 2 (by decide))⟩⟩,⟨⟨⟨(R u67 Z139 67),(zb 48 0 (by decide)),(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1118,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1118,Z1118⟩,(zu 31 1 [30,29,23] (by decide)),(R (zl 55 0 [54,53,51,39,23] (by decide)) u40 40)⟩,⟨⟨Z382,(R (R (m.outerC [1,50,59] (by decide)) u66 66) u115 115),Z382,Z382⟩,(zu 23 1 [21,31,55] (by decide)),(m.sepC 38 (by decide)),(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨Z695,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z695,Z695⟩,(zu 27 0 [25,31,59] (by decide)),(zu 45 0 [47,41,13] (by decide)),(zb 1 1 (by decide))⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z819,Z819⟩,(zu 29 0 [25,21,13] (by decide)),bk49.2.2.1.1,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨(R u67 Z175 67),(zb 55 1 (by decide)),(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1172,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1172,Z1172⟩,(zl 31 1 [30,27,23,15,63] (by decide)),(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨Z472,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z472,Z472⟩,(R (R (R (zl 24 1 [25,26,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zu 39 1 [38,35,55] (by decide)),(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z721,Z721⟩,(zu 27 1 [26,19,59] (by decide)),(m.sepC 46 (by decide)),(zb 7 0 (by decide))⟩,⟨⟨Z900,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z900,Z900⟩,(zu 29 1 [31,13,61] (by decide)),(R u114 (zu 51 1 [49,55,59] (by decide)) 114),(m.conC 5 (by decide))⟩⟩,⟨⟨⟨(R Z270 u5 5),(m.conC 7 (by decide)),(R Z270 u5 5),(R Z270 u5 5)⟩,(zu 23 0 [22,21,7] (by decide)),(R u67 (zu 34 1 [35,38,2] (by decide)) 67),(zu 58 1 [59,62,26] (by decide))⟩,⟨⟨Z544,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z544,Z544⟩,(zl 25 1 [24,27,17,9,57] (by decide)),(zl 39 1 [37,35,47,55,7] (by decide)),(zu 63 0 [61,55,31] (by decide))⟩,⟨⟨Z779,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z779,Z779⟩,(zu 28 0 [20,12,60] (by decide)),(R (zl 46 1 [47,44,38,62,14] (by decide)) u109 109),(zb 12 2 (by decide))⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(zu 30 0 [28,14,62] (by decide)),(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u50 50) u53 53),(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.1.2.2,(zb 43 1 (by decide)),bk1.1.1.1.2.2,bk1.1.1.1.2.2⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,(zl 30 1 [31,26,22,14,62] (by decide)),(zu 54 0 [50,62,22] (by decide))⟩,⟨⟨(R u67 Z343 67),(R (R (m.outerC [1,25,50] (by decide)) u66 66) u115 115),(R u67 Z343 67),(R u67 Z343 67)⟩,(zu 23 1 [22,21,7] (by decide)),bk37.1.2.2.2.1,(zu 60 1 [61,62,28] (by decide))⟩,⟨⟨Z621,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z621,Z621⟩,(m.sepC 27 (by decide)),(R u44 (zu 43 0 [41,59,11] (by decide)) 44),(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z807,Z807⟩,(zu 29 0 [28,31,13] (by decide)),(R u114 bk113.1.2.2.1 114),(zb 20 1 (by decide))⟩⟩,⟨⟨⟨Z154,(zb 48 5 (by decide)),Z154,Z154⟩,⟨Z1136,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1136,Z1136⟩,(zu 31 1 [29,27,23] (by decide)),(zu 55 1 [54,51,23] (by decide))⟩,⟨⟨Z393,(R (m.outerC [21,37,41] (by decide)) u106 106),Z393,Z393⟩,(zu 23 1 [19,7,55] (by decide)),bk37.2.2.1.2.1,(zu 62 0 [60,54,46] (by decide))⟩,⟨⟨Z704,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,14] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z704,Z704⟩,(zu 27 0 [31,19,11] (by decide)),(zu 45 0 [41,37,61] (by decide)),(zb 1 3 (by decide))⟩,⟨⟨Z823,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z823,Z823⟩,(zu 29 1 [28,31,25] (by decide)),(zu 51 0 [50,55,59] (by decide)),(zb 25 0 (by decide))⟩⟩,⟨⟨⟨(R Z193 u66 66),(zb 55 4 (by decide)),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1178,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1178,Z1178⟩,(zu 33 0 [35,37,1] (by decide)),(R (R (zl 57 0 [56,61,49,41,25] (by decide)) u50 50) u57 57)⟩,⟨⟨Z476,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z476,Z476⟩,(zu 25 0 [27,29,17] (by decide)),(zu 39 1 [38,55,7] (by decide)),(zu 63 0 [62,61,55] (by decide))⟩,⟨⟨Z729,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z729,Z729⟩,(zu 27 1 [25,31,59] (by decide)),(zu 46 0 [38,62,14] (by decide)),(zb 7 4 (by decide))⟩,⟨⟨(R u114 Z924 114),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u114 Z924 114),(R u114 Z924 114)⟩,(zu 29 1 [21,13,61] (by decide)),(R u114 (zu 51 1 [49,59,19] (by decide)) 114),(zb 31 3 (by decide))⟩⟩,⟨⟨⟨Z289,(m.conC 6 (by decide)),Z289,Z289⟩,(zu 23 0 [22,19,55] (by decide)),(R (zl 35 0 [34,33,39,51,3] (by decide)) u40 40),(m.sepC 59 (by decide))⟩,⟨⟨(R u107 Z548 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z548 107),(R u107 Z548 107)⟩,(zu 26 0 [24,10,58] (by decide)),(R u44 bk41.1.2.1.1 44),(zu 63 0 [59,47,31] (by decide))⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z784,Z784⟩,(zl 28 0 [29,24,20,12,60] (by decide)),(R (zl 47 0 [46,45,39,63,15] (by decide)) u40 40),(zb 13 4 (by decide))⟩,⟨⟨Z1010,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1010,Z1010⟩,(zu 30 0 [22,14,62] (by decide)),(R u114 (zu 53 1 [55,49,37] (by decide)) 114),(zb 36 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.2.2.1 67),(m.conC 4 (by decide)),(R u67 bk65.2.2.2.1 67),(R u67 bk65.2.2.2.1 67)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,(zu 31 0 [29,27,15] (by decide)),(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z353,(R (R (m.outerC [1,35,50] (by decide)) u66 66) u115 115),Z353,Z353⟩,(zu 23 1 [22,19,55] (by decide)),bk101.1.1.2.2.2,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,28] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,(zu 27 0 [26,25,59] (by decide)),(R u44 (zu 43 0 [35,59,11] (by decide)) 44),(zu 63 1 [59,47,31] (by decide))⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z811,Z811⟩,(zu 29 0 [28,21,13] (by decide)),(R u114 bk113.1.1.1.2 114),(zb 21 1 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 50 4 (by decide)),Z158,Z158⟩,⟨Z1145,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1145,Z1145⟩,(zu 31 1 [27,23,15] (by decide)),(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨⟨Z401,(R (m.outerC [41,61,62] (by decide)) u106 106),Z401,Z401⟩,(zl 23 1 [22,21,19,7,55] (by decide)),bk101.2.2.2.2.1,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨Z712,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z712,Z712⟩,(zu 27 1 [26,25,31] (by decide)),(R (zl 45 0 [44,47,41,37,61] (by decide)) u45 45),(zb 1 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2 49),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u49 bk1.1.2.2.2.2 49),(R u49 bk1.1.2.2.2.2 49)⟩,(zu 29 1 [28,25,21] (by decide)),(zu 51 0 [50,59,19] (by decide)),(zb 25 4 (by decide))⟩⟩,⟨⟨⟨Z260,(zb 59 1 (by decide)),Z260,Z260⟩,⟨Z1196,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [59,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1196,Z1196⟩,(R (R (zl 33 0 [32,37,41,49,1] (by decide)) u33 33) u50 50),(R u114 (zu 57 1 [61,49,25] (by decide)) 114)⟩,⟨⟨Z497,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z497,Z497⟩,(zl 25 0 [24,27,29,17,57] (by decide)),(zu 39 1 [37,47,55] (by decide)),(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨Z749,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,25] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z749,Z749⟩,(zu 27 1 [31,19,11] (by decide)),(R u107 (zu 46 1 [47,42,62] (by decide)) 107),(zb 10 2 (by decide))⟩,⟨⟨Z941,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z941,Z941⟩,(zu 30 0 [31,28,14] (by decide)),(zu 51 1 [59,35,19] (by decide)),(zb 33 3 (by decide))⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (m.outerC [1,7,50] (by decide)) u66 66) u115 115),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(zu 23 0 [21,19,31] (by decide)),(zl 35 1 [34,33,39,51,3] (by decide)),(zu 59 1 [58,63,27] (by decide))⟩,⟨⟨(R u107 (R u67 Z558 67) 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,37] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z558 67) 107),(R u107 (R u67 Z558 67) 107)⟩,(zl 26 0 [27,24,18,10,58] (by decide)),(R u107 bk105.2.1.2.2.2 107),(zu 63 1 [62,61,47] (by decide))⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,28] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z788,Z788⟩,(zu 28 1 [30,24,12] (by decide)),(R (zl 47 1 [46,45,43,39,15] (by decide)) u108 108),(zb 14 3 (by decide))⟩,⟨⟨Z1014,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1014,Z1014⟩,(zu 30 1 [31,28,62] (by decide)),(R u114 (zu 53 1 [49,61,37] (by decide)) 114),(zb 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1,(zb 38 4 (by decide)),bk1.1.2.1.1,bk1.1.2.1.1⟩,⟨Z1037,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1037,Z1037⟩,(zu 30 1 [31,22,62] (by decide)),(zu 54 0 [55,50,62] (by decide))⟩,⟨⟨Z310,(R (R (m.outerC [1,14,50] (by decide)) u66 66) u115 115),Z310,Z310⟩,(zu 23 0 [21,7,55] (by decide)),(R (R (R u37 (R (R (zl 36 0 [37,38,32,44,52,4] (by decide)) u5 5) u33 33) 37) u45 45) u53 53),(R (zl 59 1 [58,57,63,43,27] (by decide)) u108 108)⟩,⟨⟨Z612,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z612,Z612⟩,(zu 26 1 [27,18,58] (by decide)),(R u107 bk105.2.2.1.2.1 107),(zu 63 1 [62,55,47] (by decide))⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z794,Z794⟩,(zu 28 1 [24,20,12] (by decide)),bk49.1.1.1.2,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨(R u67 bk65.2.1.1.2 67),(zb 47 4 (by decide)),(R u67 bk65.2.1.1.2 67),(R u67 bk65.2.1.1.2 67)⟩,⟨Z1115,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1115,Z1115⟩,(zl 31 0 [30,29,23,15,63] (by decide)),(R (R (zl 54 1 [52,50,62,38,22] (by decide)) u115 115) u117 117)⟩,⟨⟨(R Z377 u40 40),(R (R (R (m.outerC [1,41,50] (by decide)) u66 66) u106 106) u115 115),(R Z377 u40 40),(R Z377 u40 40)⟩,(zu 23 1 [21,19,7] (by decide)),bk101.1.1.2.2.1,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨Z692,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z692,Z692⟩,(zu 27 0 [26,19,59] (by decide)),(m.sepC 45 (by decide)),(zb 0 1 (by decide))⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z816,Z816⟩,(zu 29 0 [31,21,13] (by decide)),bk49.2.1.2.2.1,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨(R u67 Z172 67),(zb 53 5 (by decide)),(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1169,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1169,Z1169⟩,(zl 31 1 [30,29,27,23,63] (by decide)),(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,(zu 24 0 [25,26,28] (by decide)),bk101.2.2.1.2.1,(zu 62 1 [63,54,46] (by decide))⟩,⟨⟨Z718,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z718,Z718⟩,(zu 27 1 [26,31,11] (by decide)),(R (R (zl 45 1 [44,47,41,37,61] (by decide)) u106 106) u109 109),(zb 5 4 (by decide))⟩,⟨⟨Z894,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z894,Z894⟩,(zu 29 1 [31,25,61] (by decide)),(zu 51 0 [59,35,19] (by decide)),(zb 28 2 (by decide))⟩⟩,⟨⟨⟨Z265,(m.conC 0 (by decide)),Z265,Z265⟩,(m.sepC 23 (by decide)),(R (R (R (zl 34 0 [35,32,38,42,2] (by decide)) u3 3) u33 33) u43 43),(zu 58 0 [59,50,26] (by decide))⟩,⟨⟨Z518,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,11] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z518,Z518⟩,(zu 25 1 [24,29,9] (by decide)),(zu 39 1 [35,55,7] (by decide)),(zu 63 0 [61,59,55] (by decide))⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z775,Z775⟩,(m.sepC 28 (by decide)),(R u107 (zu 46 1 [42,38,62] (by decide)) 107),(zb 11 3 (by decide))⟩,⟨⟨(R u67 Z968 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z968 67),(R u67 Z968 67)⟩,(zu 30 0 [31,22,14] (by decide)),(zu 53 0 [55,37,21] (by decide)),(zb 35 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2,(zb 40 3 (by decide)),bk1.1.2.1.2.2,bk1.1.2.1.2.2⟩,⟨Z1041,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1041,Z1041⟩,(zu 30 1 [26,22,14] (by decide)),(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨(R u67 Z332 67),(R (m.outerC [1,21,38] (by decide)) u66 66),(R u67 Z332 67),(R u67 Z332 67)⟩,(zu 23 0 [31,7,55] (by decide)),bk37.1.1.1.2,(m.sepC 60 (by decide))⟩,⟨⟨(R Z616 u108 108),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,13] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z616 u108 108),(R Z616 u108 108)⟩,(zl 26 1 [27,24,18,10,58] (by decide)),(R u44 (zu 43 0 [41,47,11] (by decide)) 44),(zu 63 1 [61,59,47] (by decide))⟩,⟨⟨Z804,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z804,Z804⟩,(m.sepC 29 (by decide)),(R u114 bk113.1.1.2.2.1 114),(zb 19 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 48 2 (by decide)),Z141,Z141⟩,⟨Z1120,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,50] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1120,Z1120⟩,(zu 31 1 [30,27,23] (by decide)),(R (zl 55 0 [54,53,63,39,23] (by decide)) u40 40)⟩,⟨⟨Z387,(R (R (m.outerC [1,50,61] (by decide)) u66 66) u115 115),Z387,Z387⟩,(zu 23 1 [21,7,55] (by decide)),bk37.2.1.2.1,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨Z697,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z697,Z697⟩,(zu 27 0 [25,19,11] (by decide)),(zu 45 0 [47,37,61] (by decide)),(m.conC 7 (by decide))⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z820,Z820⟩,(zu 29 0 [25,21,61] (by decide)),bk49.2.1.1.2.2,(zb 22 4 (by decide))⟩⟩,⟨⟨⟨(R u67 Z176 67),(zb 55 2 (by decide)),(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1173,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1173,Z1173⟩,(zl 31 1 [29,27,23,15,63] (by decide)),(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z473,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z473,Z473⟩,(R (R (R (zl 24 1 [25,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(zu 39 1 [38,35,7] (by decide)),(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨Z722,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z722,Z722⟩,(zu 27 1 [26,11,59] (by decide)),(zu 46 0 [47,38,62] (by decide)),(zb 7 1 (by decide))⟩,⟨⟨(R Z905 u50 50),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z905 u50 50),(R Z905 u50 50)⟩,(zu 29 1 [25,21,13] (by decide)),(R u114 (zu 51 1 [49,55,35] (by decide)) 114),(zb 31 0 (by decide))⟩⟩,⟨⟨⟨(R Z271 u5 5),(zb 61 2 (by decide)),(R Z271 u5 5),(R Z271 u5 5)⟩,(zu 23 0 [22,21,55] (by decide)),(R u107 (R u67 (zu 34 1 [35,42,2] (by decide)) 67) 107),(R u107 (zu 58 1 [59,42,26] (by decide)) 107)⟩,⟨⟨(R u107 Z545 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,21] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z545 107),(R u107 Z545 107)⟩,(zl 25 1 [24,29,17,9,57] (by decide)),(R (R (R (R u41 (R (R (zl 40 0 [41,42,44,32,56,8] (by decide)) u9 9) u33 33) 41) u43 43) u45 45) u57 57),(zu 63 0 [61,47,31] (by decide))⟩,⟨⟨Z780,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z780,Z780⟩,(zl 28 0 [29,30,24,20,12] (by decide)),(m.sepC 47 (by decide)),(zb 13 1 (by decide))⟩,⟨⟨Z989,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,61] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z989,Z989⟩,(zu 30 0 [26,22,14] (by decide)),(R (R (zl 53 0 [52,55,49,37,21] (by decide)) u50 50) u53 53),(zb 35 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z61,(zb 45 2 (by decide)),Z61,Z61⟩,⟨(R (R Z1068 u5 5) u53 53),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,(m.sepC 31 (by decide)),(zu 54 0 [50,38,22] (by decide))⟩,⟨⟨(R u67 Z344 67),(R (R (m.outerC [1,26,50] (by decide)) u66 66) u115 115),(R u67 Z344 67),(R u67 Z344 67)⟩,(zu 23 1 [22,21,55] (by decide)),bk37.1.2.2.2.2,(R (R (R (zl 60 1 [61,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,(zu 27 0 [26,25,31] (by decide)),(R u44 (zu 43 0 [47,35,59] (by decide)) 44),(zu 63 1 [61,47,31] (by decide))⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z808,Z808⟩,(zu 29 0 [28,31,61] (by decide)),(R u114 bk113.1.2.1.2 114),(zb 20 2 (by decide))⟩⟩,⟨⟨⟨Z155,(zb 50 0 (by decide)),Z155,Z155⟩,⟨Z1142,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1142,Z1142⟩,(zu 31 1 [29,27,15] (by decide)),(zu 55 1 [54,63,23] (by decide))⟩,⟨⟨Z396,(R (m.outerC [22,37,41] (by decide)) u106 106),Z396,Z396⟩,(zu 23 1 [31,7,55] (by decide)),(R (zl 38 0 [39,34,46,54,6] (by decide)) u40 40),(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z708,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z708,Z708⟩,(zu 27 0 [31,19,59] (by decide)),(zu 45 0 [41,37,13] (by decide)),(m.conC 9 (by decide))⟩,⟨⟨Z824,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z824,Z824⟩,(zu 29 1 [28,31,21] (by decide)),(zu 51 0 [50,55,35] (by decide)),(zb 25 1 (by decide))⟩⟩,⟨⟨⟨Z247,(zb 55 5 (by decide)),Z247,Z247⟩,⟨Z1181,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1181,Z1181⟩,(zu 33 0 [35,41,1] (by decide)),(R u114 (zu 57 1 [59,61,49] (by decide)) 114)⟩,⟨⟨Z477,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z477,Z477⟩,(zu 25 0 [27,29,9] (by decide)),(zu 39 1 [37,35,47] (by decide)),(zu 63 0 [62,61,47] (by decide))⟩,⟨⟨Z736,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,19] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z736,Z736⟩,(zu 27 1 [25,19,11] (by decide)),(R (R (zl 46 0 [47,44,42,38,14] (by decide)) u43 43) u45 45),(zb 7 5 (by decide))⟩,⟨⟨(R u114 Z927 114),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z927 114),(R u114 Z927 114)⟩,(m.sepC 30 (by decide)),(R u114 (zu 51 1 [49,35,19] (by decide)) 114),(zb 31 4 (by decide))⟩⟩,⟨⟨⟨Z293,(zb 62 2 (by decide)),Z293,Z293⟩,(zu 23 0 [22,31,7] (by decide)),(zu 35 1 [39,51,3] (by decide)),(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨(R u67 Z555 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,28] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z555 67),(R u67 Z555 67)⟩,(zl 26 0 [27,24,30,18,10] (by decide)),(R u44 bk41.1.2.1.2.1 44),(zu 63 0 [55,47,31] (by decide))⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,22] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z785,Z785⟩,(zl 28 0 [30,24,20,12,60] (by decide)),(zu 47 1 [46,63,15] (by decide)),(zb 13 5 (by decide))⟩,⟨⟨Z1011,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,47] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1011,Z1011⟩,(zu 30 1 [31,28,26] (by decide)),(R u114 (zu 53 1 [55,49,21] (by decide)) 114),(zb 37 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u67 bk65.2.2.2.2.1 67),(zb 47 0 (by decide)),(R u67 bk65.2.2.2.2.1 67),(R u67 bk65.2.2.2.2.1 67)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,(zu 31 0 [29,27,63] (by decide)),(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z367,(R (R (m.outerC [1,37,50] (by decide)) u66 66) u115 115),Z367,Z367⟩,(zu 23 1 [22,31,7] (by decide)),bk101.1.2.1.1,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,(zu 27 0 [26,31,19] (by decide)),(R u44 (R (zl 43 0 [42,41,47,35,59] (by decide)) u43 43) 44),(zu 63 1 [55,47,31] (by decide))⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z812,Z812⟩,(zu 29 0 [28,21,61] (by decide)),(R u114 (zl 49 1 [51,53,57,33,17] (by decide)) 114),(zb 21 2 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 50 5 (by decide)),Z159,Z159⟩,⟨Z1146,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,59] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1146,Z1146⟩,(zu 31 1 [27,23,63] (by decide)),(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨⟨Z402,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,7] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z402,Z402⟩,(zl 23 1 [22,21,31,7,55] (by decide)),bk101.2.2.2.2.2,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨Z714,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z714,Z714⟩,(zu 27 1 [26,25,19] (by decide)),(zu 45 1 [47,37,61] (by decide)),(m.conC 11 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1 49),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 bk1.2.1.1.1 49),(R u49 bk1.2.1.1.1 49)⟩,(zu 29 1 [28,21,61] (by decide)),(zu 51 0 [50,35,19] (by decide)),(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z261,(zb 59 2 (by decide)),Z261,Z261⟩,⟨Z1197,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [59,62] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1197,Z1197⟩,(R u114 (zu 33 1 [35,37,49] (by decide)) 114),(R (R (zl 57 1 [56,59,61,41,25] (by decide)) u106 106) u121 121)⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [1,55] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R Z507 u66 66) u73 73) u106 106)⟩,(zl 25 0 [24,27,29,9,57] (by decide)),(zu 39 1 [37,47,7] (by decide)),(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨Z771,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,26] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z771,Z771⟩,(zu 27 1 [31,19,59] (by decide)),(R u107 (zu 46 1 [47,42,14] (by decide)) 107),(zb 10 5 (by decide))⟩,⟨⟨Z943,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z943,Z943⟩,(zu 30 0 [31,28,62] (by decide)),(R (zl 51 1 [50,55,59,35,19] (by decide)) u115 115),(zb 34 2 (by decide))⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R (m.outerC [1,11,50] (by decide)) u66 66) u115 115),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(zu 23 0 [21,19,7] (by decide)),(R (zl 35 1 [34,33,43,51,3] (by decide)) u108 108),(zu 59 1 [58,51,27] (by decide))⟩,⟨⟨Z565,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,38] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z565,Z565⟩,(zl 26 0 [27,30,18,10,58] (by decide)),(R u107 bk105.2.2.1.1 107),(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,31] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z789,Z789⟩,(zu 28 1 [30,24,60] (by decide)),(R (zl 47 1 [46,45,43,63,15] (by decide)) u108 108),(zb 14 4 (by decide))⟩,⟨⟨Z1015,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,41] (by decide)) u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1015,Z1015⟩,(zu 30 1 [31,26,22] (by decide)),(R u114 (zu 53 1 [49,61,21] (by decide)) 114),(zb 37 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
